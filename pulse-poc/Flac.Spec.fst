module Flac.Spec

open FStar.Seq
module Seq = FStar.Seq
module Int = FStar.Int

(**
 * Pure mathematical specifications for FLAC (RFC 9639) prediction & restoration.
 * Zero side effects, zero runtime dependency, auditable directly against RFC 9639 §9.2.
 *)

(* ========================================================================= *)
(* 1. Fixed Predictor (RFC 9639 §9.2.2, orders 0..4)                         *)
(* ========================================================================= *)

let fixed_order = n:nat{n <= 4}

let fixed_predict (order: fixed_order) (s: seq int) (i: nat{order <= i /\ i <= length s}) : Tot int =
  match order with
  | 0 -> 0
  | 1 -> index s (i - 1)
  | 2 -> 2 * index s (i - 1) - index s (i - 2)
  | 3 -> 3 * index s (i - 1) - 3 * index s (i - 2) + index s (i - 3)
  | 4 -> 4 * index s (i - 1) - 6 * index s (i - 2) + 4 * index s (i - 3) - index s (i - 4)

(** Pure RFC 9639 Fixed residual encoder: residual[k] = orig[order + k] - predict(orig, order + k) *)
let spec_fixed_residual (order: fixed_order) (orig: seq int{length orig >= order})
  : Tot (r: seq int{length r == length orig - order}) =
  let data_len = length orig - order in
  init data_len (fun (k: nat{k < data_len}) ->
    index orig (order + k) - fixed_predict order orig (order + k))

(** Pure RFC 9639 Fixed signal restorer: prefix of length (order + step) restored from warmup + residual *)
let rec spec_fixed_restore_prefix
  (order: fixed_order)
  (warmup: seq int{length warmup == order})
  (residual: seq int)
  (step: nat{step <= length residual})
  : Tot (s: seq int{length s == order + step})
  (decreases step) =
  if step = 0 then warmup
  else
    let prev = spec_fixed_restore_prefix order warmup residual (step - 1) in
    let idx = order + (step - 1) in
    let sample = index residual (step - 1) + fixed_predict order prev idx in
    snoc prev sample

let spec_fixed_restore
  (order: fixed_order)
  (warmup: seq int{length warmup == order})
  (residual: seq int)
  : Tot (s: seq int{length s == order + length residual}) =
  spec_fixed_restore_prefix order warmup residual (length residual)

(** Helper: fixed_predict only depends on elements strictly before i *)
let lemma_fixed_predict_prefix
  (order: fixed_order)
  (s1 s2: seq int)
  (i: nat{order <= i /\ i <= length s1 /\ i <= length s2})
  : Lemma
    (requires forall (k: nat). k < i ==> index s1 k == index s2 k)
    (ensures fixed_predict order s1 i == fixed_predict order s2 i) =
  ()

(** Theorem 1: Fixed predictor roundtrip invertibility (lossless guarantee) *)
let rec lemma_fixed_roundtrip_prefix
  (order: fixed_order)
  (orig: seq int{length orig >= order})
  (step: nat{step <= length orig - order})
  : Lemma
    (ensures
      spec_fixed_restore_prefix order (slice orig 0 order) (spec_fixed_residual order orig) step
      `equal` slice orig 0 (order + step))
    (decreases step) =
  if step = 0 then ()
  else begin
    let warmup = slice orig 0 order in
    let res = spec_fixed_residual order orig in
    lemma_fixed_roundtrip_prefix order orig (step - 1);
    let prev = spec_fixed_restore_prefix order warmup res (step - 1) in
    let idx = order + (step - 1) in
    lemma_fixed_predict_prefix order prev orig idx;
    let out = spec_fixed_restore_prefix order warmup res step in
    let target = slice orig 0 (order + step) in
    assert (length out == length target);
    assert (forall (k: nat). k < order + step - 1 ==> index out k == index prev k);
    assert (index out (order + step - 1) == index orig (order + step - 1));
    assert (equal out target)
  end

let lemma_fixed_roundtrip (order: fixed_order) (orig: seq int{length orig >= order})
  : Lemma
    (ensures
      spec_fixed_restore order (slice orig 0 order) (spec_fixed_residual order orig)
      `equal` orig) =
  lemma_fixed_roundtrip_prefix order orig (length orig - order);
  assert (slice orig 0 (length orig) `equal` orig)


(* ========================================================================= *)
(* 2. LPC Predictor (RFC 9639 §9.2.3, arbitrary order 1..32)                 *)
(* ========================================================================= *)

let lpc_order = n:nat{1 <= n /\ n <= 32}

(** Exact mathematical dot product: sum_{j=0}^{k-1} coeffs[j] * s[pos - 1 - j] *)
let rec lpc_dot
  (coeffs: seq int)
  (s: seq int)
  (pos: nat)
  (k: nat{k <= length coeffs /\ k <= pos /\ pos <= length s})
  : Tot int
  (decreases k) =
  if k = 0 then 0
  else
    lpc_dot coeffs s pos (k - 1) + index coeffs (k - 1) * index s (pos - k)

(** Dot product only depends on s[0..pos-1] *)
let rec lemma_lpc_dot_prefix
  (coeffs: seq int)
  (s1 s2: seq int)
  (pos: nat)
  (k: nat{k <= length coeffs /\ k <= pos /\ pos <= length s1 /\ pos <= length s2})
  : Lemma
    (requires forall (i: nat). i < pos ==> index s1 i == index s2 i)
    (ensures lpc_dot coeffs s1 pos k == lpc_dot coeffs s2 pos k)
    (decreases k) =
  if k = 0 then ()
  else lemma_lpc_dot_prefix coeffs s1 s2 pos (k - 1)

(** Absolute value helper *)
let iabs (x: int) : Tot nat = if x >= 0 then x else -x

(** Overflow bound theorem: if |coeffs[j]| <= bc and |s[p]| <= bs, then |dot| <= k * bc * bs *)
let rec lemma_lpc_dot_bound
  (coeffs: seq int)
  (s: seq int)
  (pos: nat)
  (k: nat{k <= length coeffs /\ k <= pos /\ pos <= length s})
  (bc: nat)
  (bs: nat)
  : Lemma
    (requires
      (forall (j: nat). j < k ==> iabs (index coeffs j) <= bc) /\
      (forall (p: nat). p < pos ==> iabs (index s p) <= bs))
    (ensures iabs (lpc_dot coeffs s pos k) <= k * (bc * bs))
    (decreases k) =
  if k = 0 then ()
  else begin
    lemma_lpc_dot_bound coeffs s pos (k - 1) bc bs;
    let c = index coeffs (k - 1) in
    let x = index s (pos - k) in
    assert (iabs c <= bc);
    assert (iabs x <= bs);
    FStar.Math.Lemmas.lemma_mult_le_left (iabs c) (iabs x) bs;
    FStar.Math.Lemmas.lemma_mult_le_right bs (iabs c) bc;
    assert (iabs (c * x) == iabs c * iabs x);
    assert (iabs (c * x) <= bc * bs);
    assert ((k - 1) * (bc * bs) + bc * bs == k * (bc * bs))
  end

(** Predicate: all partial sums of lpc_dot fit in signed n-bit integer *)
let lpc_dot_fits (n: pos) (coeffs: seq int) (s: seq int) (pos: nat{length coeffs <= pos /\ pos <= length s}) : prop =
  forall (k: nat). k <= length coeffs ==>
    Int.fits (lpc_dot coeffs s pos k) n /\
    (k < length coeffs ==> Int.fits (index coeffs k * index s (pos - 1 - k)) n)

(** Arithmetic right shift prediction matching RFC 9639 §9.2.3 (64-bit accumulator) *)
let lpc_predict64
  (coeffs: seq int)
  (shift: nat{shift < 64})
  (s: seq int)
  (pos: nat{length coeffs <= pos /\ pos <= length s /\ Int.fits (lpc_dot coeffs s pos (length coeffs)) 64})
  : Tot (Int.int_t 64) =
  Int.shift_arithmetic_right #64 (lpc_dot coeffs s pos (length coeffs)) shift

(** Arithmetic right shift prediction matching RFC 9639 §9.2.3 (32-bit fast-path accumulator) *)
let lpc_predict32
  (coeffs: seq int)
  (shift: nat{shift < 32})
  (s: seq int)
  (pos: nat{length coeffs <= pos /\ pos <= length s /\ Int.fits (lpc_dot coeffs s pos (length coeffs)) 32})
  : Tot (Int.int_t 32) =
  Int.shift_arithmetic_right #32 (lpc_dot coeffs s pos (length coeffs)) shift

(** Pure RFC 9639 LPC residual encoder (32-bit fast path, used for AVX2 SIMD equivalence theorem!) *)
let spec_lpc_residual32
  (coeffs: seq int{1 <= length coeffs /\ length coeffs <= 32})
  (shift: nat{shift < 32})
  (orig: seq int{
    length orig >= length coeffs /\
    (forall (k: nat). k < length orig - length coeffs ==>
      Int.fits (lpc_dot coeffs orig (length coeffs + k) (length coeffs)) 32)
  })
  : Tot (r: seq int{length r == length orig - length coeffs}) =
  let order = length coeffs in
  let data_len = length orig - order in
  init data_len (fun (k: nat{k < data_len}) ->
    index orig (order + k) - lpc_predict32 coeffs shift orig (order + k))

(** Pure RFC 9639 LPC signal restorer (64-bit wide accumulator, matching FLAC__lpc_restore_signal_wide) *)
let lpc_restore_valid64
  (coeffs: seq int{1 <= length coeffs /\ length coeffs <= 32})
  (shift: nat{shift < 64})
  (warmup: seq int{length warmup == length coeffs})
  (residual: seq int)
  (step: nat{step <= length residual})
  : Tot prop (decreases step) =
  True

let rec spec_lpc_restore64_prefix
  (coeffs: seq int{1 <= length coeffs /\ length coeffs <= 32})
  (shift: nat{shift < 64})
  (warmup: seq int{length warmup == length coeffs})
  (residual: seq int)
  (step: nat{step <= length residual})
  : Tot (option (s: seq int{length s == length coeffs + step}))
  (decreases step) =
  if step = 0 then Some warmup
  else
    match spec_lpc_restore64_prefix coeffs shift warmup residual (step - 1) with
    | None -> None
    | Some prev ->
      let idx = length coeffs + (step - 1) in
      let dot = lpc_dot coeffs prev idx (length coeffs) in
      if Int.min_int 64 <= dot && dot <= Int.max_int 64 then
        let pred = Int.shift_arithmetic_right #64 dot shift in
        Some (snoc prev (index residual (step - 1) + pred))
      else None

(** Pure RFC 9639 LPC residual encoder (64-bit accumulator) *)
let spec_lpc_residual64
  (coeffs: seq int{1 <= length coeffs /\ length coeffs <= 32})
  (shift: nat{shift < 64})
  (orig: seq int{
    length orig >= length coeffs /\
    (forall (k: nat). k < length orig - length coeffs ==>
      Int.fits (lpc_dot coeffs orig (length coeffs + k) (length coeffs)) 64)
  })
  : Tot (r: seq int{length r == length orig - length coeffs}) =
  let order = length coeffs in
  let data_len = length orig - order in
  init data_len (fun (k: nat{k < data_len}) ->
    index orig (order + k) - lpc_predict64 coeffs shift orig (order + k))

(** Theorem 2: LPC 64-bit roundtrip invertibility (lossless guarantee) *)
#push-options "--fuel 1 --ifuel 1 --z3rlimit 20"
let rec lemma_lpc_roundtrip64_prefix
  (coeffs: seq int{1 <= length coeffs /\ length coeffs <= 32})
  (shift: nat{shift < 64})
  (orig: seq int{
    length orig >= length coeffs /\
    (forall (k: nat). k < length orig - length coeffs ==>
      Int.fits (lpc_dot coeffs orig (length coeffs + k) (length coeffs)) 64)
  })
  (step: nat{step <= length orig - length coeffs})
  : Lemma
    (ensures (
      let order = length coeffs in
      let warmup = slice orig 0 order in
      let res = spec_lpc_residual64 coeffs shift orig in
      match spec_lpc_restore64_prefix coeffs shift warmup res step with
      | Some out -> out `equal` slice orig 0 (order + step)
      | None -> False))
    (decreases step) =
  let order = length coeffs in
  if step = 0 then ()
  else begin
    let warmup = slice orig 0 order in
    let res = spec_lpc_residual64 coeffs shift orig in
    lemma_lpc_roundtrip64_prefix coeffs shift orig (step - 1);
    let Some prev = spec_lpc_restore64_prefix coeffs shift warmup res (step - 1) in
    let idx = order + (step - 1) in
    lemma_lpc_dot_prefix coeffs prev orig idx order;
    assert (lpc_dot coeffs prev idx order == lpc_dot coeffs orig idx order);
    assert (Int.fits (lpc_dot coeffs prev idx order) 64);
    let dot = lpc_dot coeffs prev idx order in
    let pred = Int.shift_arithmetic_right #64 dot shift in
    assert (pred == lpc_predict64 coeffs shift orig idx);
    assert (index res (step - 1) + pred == index orig idx);
    let out = snoc prev (index orig idx) in
    assert (spec_lpc_restore64_prefix coeffs shift warmup res step == Some out);
    assert (out `equal` slice orig 0 (order + step))
  end
#pop-options

#push-options "--fuel 0 --ifuel 1"
let lemma_lpc_roundtrip64
  (coeffs: seq int{1 <= length coeffs /\ length coeffs <= 32})
  (shift: nat{shift < 64})
  (orig: seq int{
    length orig >= length coeffs /\
    (forall (k: nat). k < length orig - length coeffs ==>
      Int.fits (lpc_dot coeffs orig (length coeffs + k) (length coeffs)) 64)
  })
  : Lemma
    (ensures (
      let order = length coeffs in
      let warmup = slice orig 0 order in
      let res = spec_lpc_residual64 coeffs shift orig in
      match spec_lpc_restore64_prefix coeffs shift warmup res (length orig - order) with
      | Some out -> out `equal` orig
      | None -> False)) =
  let order = length coeffs in
  lemma_lpc_roundtrip64_prefix coeffs shift orig (length orig - order);
  let Some out = spec_lpc_restore64_prefix coeffs shift (slice orig 0 order) (spec_lpc_residual64 coeffs shift orig) (length orig - order) in
  assert (out `equal` slice orig 0 (length orig));
  assert (slice orig 0 (length orig) `equal` orig)
#pop-options

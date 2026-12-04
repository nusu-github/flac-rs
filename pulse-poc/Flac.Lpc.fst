module Flac.Lpc
#lang-pulse
open Pulse.Lib.Pervasives
module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module U32 = FStar.UInt32
module I32 = FStar.Int32
module I64 = FStar.Int64
module Cast = FStar.Int.Cast
module Int = FStar.Int
module Seq = FStar.Seq
module S = Flac.Spec

let seq_i32_to_int (s: Seq.seq I32.t) : Tot (Seq.seq int) =
  Seq.init (Seq.length s) (fun i -> (I32.v (Seq.index s i) <: int))

(** RFC 9639 §9.2.3: quantized LPC coefficients have precision <= 15 bits, so |c| <= 2^15 *)
let coeffs_in_rfc_range (coeffs: Seq.seq I32.t) : prop =
  forall (j: nat). j < Seq.length coeffs ==> S.iabs (I32.v (Seq.index coeffs j)) <= pow2 15

(** Automatic theorem: for any RFC-bounded coefficients (order <= 32) and ANY int32 samples,
    every intermediate product and partial sum fits strictly inside signed 64-bit integer! *)
#push-options "--fuel 1 --ifuel 0 --z3rlimit 20"
let lemma_rfc_lpc_dot_fits64
  (coeffs: Seq.seq I32.t{1 <= Seq.length coeffs /\ Seq.length coeffs <= 32})
  (s: Seq.seq I32.t)
  (pos: nat{Seq.length coeffs <= pos /\ pos <= Seq.length s})
  (k: nat{k <= Seq.length coeffs})
  : Lemma
    (requires coeffs_in_rfc_range coeffs)
    (ensures
      Int.fits (S.lpc_dot (seq_i32_to_int coeffs) (seq_i32_to_int s) pos k) 64 /\
      (k < Seq.length coeffs ==>
        Int.fits (I32.v (Seq.index coeffs k) * I32.v (Seq.index s (pos - 1 - k))) 64)) =
  let ci = seq_i32_to_int coeffs in
  let si = seq_i32_to_int s in
  assert_norm (pow2 31 == 2147483648);
  assert_norm (pow2 15 == 32768);
  assert_norm (pow2 63 == 9223372036854775808);
  assert (forall (p: nat). p < pos ==> S.iabs (Seq.index si p) <= pow2 31);
  assert (forall (j: nat). j < k ==> S.iabs (Seq.index ci j) <= pow2 15);
  S.lemma_lpc_dot_bound ci si pos k (pow2 15) (pow2 31);
  if k < Seq.length coeffs then begin
    let c = Seq.index ci k in
    let x = Seq.index si (pos - 1 - k) in
    FStar.Math.Lemmas.lemma_mult_le_left (S.iabs c) (S.iabs x) (pow2 31);
    FStar.Math.Lemmas.lemma_mult_le_right (pow2 31) (S.iabs c) (pow2 15);
    assert (S.iabs (c * x) <= pow2 15 * pow2 31)
  end
#pop-options

let lemma_i64_to_i32_exact (x: I64.t{Int.fits (I64.v x) 32})
  : Lemma (I32.v (Cast.int64_to_int32 x) == I64.v x) =
  let v = I64.v x in
  assert_norm (pow2 31 == 2147483648);
  assert_norm (pow2 32 == 4294967296);
  if v >= 0 then
    FStar.Math.Lemmas.small_mod v (pow2 32)
  else begin
    FStar.Math.Lemmas.lemma_mod_plus v 1 (pow2 32);
    FStar.Math.Lemmas.small_mod (v + pow2 32) (pow2 32)
  end

inline_for_extraction
let i64_to_i32_safe (x: I64.t{Int.fits (I64.v x) 32}) : Tot (y: I32.t{I32.v y == I64.v x}) =
  lemma_i64_to_i32_exact x;
  Cast.int64_to_int32 x

let lpc_restore_fits32
  (coeffs: Seq.seq int{1 <= Seq.length coeffs /\ Seq.length coeffs <= 32})
  (shift: nat{shift < 64})
  (warmup: Seq.seq int{Seq.length warmup == Seq.length coeffs})
  (res: Seq.seq int)
  : prop =
  match S.spec_lpc_restore64_prefix coeffs shift warmup res (Seq.length res) with
  | Some full -> forall (k: nat). k < Seq.length full ==> Int.fits (Seq.index full k) 32
  | None -> False

let rec lemma_lpc_restore_prefix_some
  (coeffs: Seq.seq int{1 <= Seq.length coeffs /\ Seq.length coeffs <= 32})
  (shift: nat{shift < 64})
  (warmup: Seq.seq int{Seq.length warmup == Seq.length coeffs})
  (res: Seq.seq int)
  (step1 step2: nat)
  : Lemma
    (requires
      step1 <= step2 /\ step2 <= Seq.length res /\
      Some? (S.spec_lpc_restore64_prefix coeffs shift warmup res step2))
    (ensures (
      Some? (S.spec_lpc_restore64_prefix coeffs shift warmup res step1) /\
      (let Some s1 = S.spec_lpc_restore64_prefix coeffs shift warmup res step1 in
       let Some s2 = S.spec_lpc_restore64_prefix coeffs shift warmup res step2 in
       forall (k: nat). k < Seq.length coeffs + step1 ==> Seq.index s1 k == Seq.index s2 k)))
    (decreases step2 - step1) =
  if step1 = step2 then ()
  else lemma_lpc_restore_prefix_some coeffs shift warmup res step1 (step2 - 1)

let lpc_outer_inv
  (coeffs: Seq.seq I32.t{1 <= Seq.length coeffs /\ Seq.length coeffs <= 32})
  (shift: nat{shift < 64})
  (d0: Seq.seq I32.t)
  (res: Seq.seq I32.t)
  (cur: Seq.seq I32.t)
  (i: nat)
  : prop =
  let order = Seq.length coeffs in
  Seq.length d0 == order + Seq.length res /\
  Seq.length cur == Seq.length d0 /\
  i <= Seq.length res /\
  (let ci = seq_i32_to_int coeffs in
   let warmup = seq_i32_to_int (Seq.slice d0 0 order) in
   let rint = seq_i32_to_int res in
   match S.spec_lpc_restore64_prefix ci shift warmup rint i with
   | Some pref -> forall (k: nat). k < order + i ==> I32.v (Seq.index cur k) == Seq.index pref k
   | None -> False)

#push-options "--fuel 1 --ifuel 1 --z3rlimit 30"
let lemma_lpc_step_advance
  (coeffs: Seq.seq I32.t{1 <= Seq.length coeffs /\ Seq.length coeffs <= 32})
  (shift: nat{shift < 64})
  (d0 res cur: Seq.seq I32.t)
  (i: nat)
  (dot64: I64.t)
  : Lemma
    (requires
      lpc_outer_inv coeffs shift d0 res cur i /\
      i < Seq.length res /\
      lpc_restore_fits32 (seq_i32_to_int coeffs) shift (seq_i32_to_int (Seq.slice d0 0 (Seq.length coeffs))) (seq_i32_to_int res) /\
      I64.v dot64 == S.lpc_dot (seq_i32_to_int coeffs) (seq_i32_to_int cur) (Seq.length coeffs + i) (Seq.length coeffs))
    (ensures (
      let pred = Int.shift_arithmetic_right #64 (I64.v dot64) shift in
      let next_val = I32.v (Seq.index res i) + pred in
      Int.fits next_val 32 /\
      lpc_outer_inv coeffs shift d0 res (Seq.upd cur (Seq.length coeffs + i) (I32.int_to_t next_val)) (i + 1))) =
  let order = Seq.length coeffs in
  let ci = seq_i32_to_int coeffs in
  let warmup = seq_i32_to_int (Seq.slice d0 0 order) in
  let rint = seq_i32_to_int res in
  lemma_lpc_restore_prefix_some ci shift warmup rint (i + 1) (Seq.length res);
  let Some prev = S.spec_lpc_restore64_prefix ci shift warmup rint i in
  let Some next = S.spec_lpc_restore64_prefix ci shift warmup rint (i + 1) in
  let Some full = S.spec_lpc_restore64_prefix ci shift warmup rint (Seq.length res) in
  S.lemma_lpc_dot_prefix ci (seq_i32_to_int cur) prev (order + i) order;
  assert (I64.v dot64 == S.lpc_dot ci prev (order + i) order);
  let pred = Int.shift_arithmetic_right #64 (I64.v dot64) shift in
  let next_val = I32.v (Seq.index res i) + pred in
  assert (next_val == Seq.index next (order + i));
  assert (Seq.index next (order + i) == Seq.index full (order + i));
  assert (Int.fits next_val 32);
  let cur' = Seq.upd cur (order + i) (I32.int_to_t next_val) in
  assert (forall (k: nat). k < order + i ==> I32.v (Seq.index cur' k) == Seq.index prev k);
  assert (forall (k: nat). k < order + i ==> Seq.index next k == Seq.index prev k);
  assert (forall (k: nat). k < order + (i + 1) ==> I32.v (Seq.index cur' k) == Seq.index next k)
#pop-options

(**
 * Formally verified FLAC LPC Signal Restoration (64-bit wide accumulator, RFC 9639 §9.2.3).
 * Matches FLAC__lpc_restore_signal_wide for any order in [1..32] and shift in [0..31].
 *
 * Guarantees proved by F* + Pulse:
 *   1. Memory safety (all array accesses in-bounds, no aliasing UB)
 *   2. Arithmetic safety (no signed 64-bit or 32-bit overflow UB)
 *   3. Exact functional equivalence to RFC 9639 specification (Flac.Spec.spec_lpc_restore64_prefix)
 *)
#push-options "--z3rlimit 40 --fuel 1 --ifuel 1"
fn lpc_restore_signal_wide
  (residual: A.array I32.t)
  (data_len: SZ.t)
  (qlp_coeff: A.array I32.t)
  (order: U32.t{1 <= U32.v order /\ U32.v order <= 32})
  (lp_quantization: U32.t{U32.v lp_quantization < 32})
  (data: A.array I32.t)
  (#p_r #p_c: perm)
  (#res: erased (Seq.seq I32.t){Seq.length res == SZ.v data_len})
  (#coeffs: erased (Seq.seq I32.t){Seq.length coeffs == U32.v order})
  (#d0: erased (Seq.seq I32.t){Seq.length d0 == U32.v order + SZ.v data_len})
requires
  A.pts_to residual #p_r res **
  A.pts_to qlp_coeff #p_c coeffs **
  A.pts_to data d0 **
  pure (
    SZ.fits (U32.v order + SZ.v data_len) /\
    coeffs_in_rfc_range coeffs /\
    lpc_restore_fits32 (seq_i32_to_int coeffs) (U32.v lp_quantization)
      (seq_i32_to_int (Seq.slice d0 0 (U32.v order))) (seq_i32_to_int res)
  )
ensures exists* d'.
  A.pts_to residual #p_r res **
  A.pts_to qlp_coeff #p_c coeffs **
  A.pts_to data d' **
  pure (
    Seq.length d' == Seq.length d0 /\
    (match S.spec_lpc_restore64_prefix (seq_i32_to_int coeffs) (U32.v lp_quantization)
             (seq_i32_to_int (Seq.slice d0 0 (U32.v order))) (seq_i32_to_int res) (SZ.v data_len) with
     | Some expected -> seq_i32_to_int d' `Seq.equal` expected
     | None -> False)
  )
{
  let ord = SZ.uint32_to_sizet order;
  let mut i = 0sz;
  while (SZ.lt !i data_len)
    invariant live i
    invariant live data
    invariant A.pts_to residual #p_r res
    invariant A.pts_to qlp_coeff #p_c coeffs
    invariant pure (lpc_outer_inv coeffs (U32.v lp_quantization) d0 res (value_of data) (SZ.v !i))
    decreases (SZ.v data_len - SZ.v !i)
  {
    let vi = !i;
    let pos = SZ.add ord vi;
    let mut sum = 0L;
    let mut j = 0sz;
    with cur. assert (A.pts_to data cur);
    while (SZ.lt !j ord)
      invariant live j
      invariant live sum
      invariant A.pts_to data cur
      invariant A.pts_to qlp_coeff #p_c coeffs
      invariant pure (
        SZ.v !j <= U32.v order /\
        I64.v !sum == S.lpc_dot (seq_i32_to_int coeffs) (seq_i32_to_int cur) (SZ.v pos) (SZ.v !j)
      )
      decreases (U32.v order - SZ.v !j)
    {
      let vj = !j;
      let vsum = !sum;
      lemma_rfc_lpc_dot_fits64 coeffs cur (SZ.v pos) (SZ.v vj);
      lemma_rfc_lpc_dot_fits64 coeffs cur (SZ.v pos) (SZ.v vj + 1);
      let c = Cast.int32_to_int64 (qlp_coeff.(vj));
      let s_idx = SZ.sub (SZ.sub pos vj) 1sz;
      let d_val = Cast.int32_to_int64 (data.(s_idx));
      let prod = I64.mul c d_val;
      sum := I64.add vsum prod;
      j := SZ.add vj 1sz;
    };
    let final_sum = !sum;
    lemma_lpc_step_advance coeffs (U32.v lp_quantization) d0 res cur (SZ.v vi) final_sum;
    let pred = I64.shift_arithmetic_right final_sum lp_quantization;
    let r = Cast.int32_to_int64 (residual.(vi));
    let out64 = I64.add r pred;
    let out32 = i64_to_i32_safe out64;
    data.(pos) <- out32;
    i := SZ.add vi 1sz;
  };
  with d'. assert (A.pts_to data d');
  lemma_lpc_restore_prefix_some (seq_i32_to_int coeffs) (U32.v lp_quantization)
    (seq_i32_to_int (Seq.slice d0 0 (U32.v order))) (seq_i32_to_int res) (SZ.v data_len) (SZ.v data_len);
  assert pure (
    match S.spec_lpc_restore64_prefix (seq_i32_to_int coeffs) (U32.v lp_quantization)
            (seq_i32_to_int (Seq.slice d0 0 (U32.v order))) (seq_i32_to_int res) (SZ.v data_len) with
    | Some expected -> seq_i32_to_int d' `Seq.equal` expected
    | None -> False);
}
#pop-options

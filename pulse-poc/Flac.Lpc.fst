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

type rfc_c64 = x:I64.t{S.iabs (I64.v x) <= 32768}
type sample64 = x:I64.t{S.iabs (I64.v x) <= 2147483648}
type prod64 = x:I64.t{S.iabs (I64.v x) <= 70368744177664}

#push-options "--fuel 0 --ifuel 0 --z3rlimit 15"
let lemma_mul_rfc_sample_bound (c: int) (v: int)
  : Lemma
    (requires S.iabs c <= 32768 /\ S.iabs v <= 2147483648)
    (ensures S.iabs (c * v) <= 70368744177664) =
  FStar.Math.Lemmas.lemma_mult_le_left (S.iabs c) (S.iabs v) 2147483648;
  FStar.Math.Lemmas.lemma_mult_le_right 2147483648 (S.iabs c) 32768

inline_for_extraction
let mul_rfc_sample (c: rfc_c64) (v: sample64)
  : Tot (p:prod64{I64.v p == I64.v c * I64.v v}) =
  assert_norm (pow2 63 == 9223372036854775808);
  lemma_mul_rfc_sample_bound (I64.v c) (I64.v v);
  I64.mul c v

inline_for_extraction
let lpc_dot8_tree
  (c0 c1 c2 c3 c4 c5 c6 c7: rfc_c64)
  (v0 v1 v2 v3 v4 v5 v6 v7: sample64)
  : Tot (s:I64.t{
      I64.v s ==
        I64.v c0 * I64.v v0 + I64.v c1 * I64.v v1 + I64.v c2 * I64.v v2 + I64.v c3 * I64.v v3 +
        I64.v c4 * I64.v v4 + I64.v c5 * I64.v v5 + I64.v c6 * I64.v v6 + I64.v c7 * I64.v v7}) =
  assert_norm (pow2 63 == 9223372036854775808);
  let p0  = mul_rfc_sample c0 v0 in
  let p1  = mul_rfc_sample c1 v1 in
  let p2  = mul_rfc_sample c2 v2 in
  let p3  = mul_rfc_sample c3 v3 in
  let p4  = mul_rfc_sample c4 v4 in
  let p5  = mul_rfc_sample c5 v5 in
  let p6  = mul_rfc_sample c6 v6 in
  let p7  = mul_rfc_sample c7 v7 in
  let s12 = I64.add p1 p2 in
  let s34 = I64.add p3 p4 in
  let s56 = I64.add p5 p6 in
  let t1  = I64.add s12 s34 in
  let t2  = I64.add s56 p7 in
  let old = I64.add t1 t2 in
  I64.add old p0

inline_for_extraction
let lpc_dot12_tree
  (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11: rfc_c64)
  (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11: sample64)
  : Tot (s:I64.t{
      I64.v s ==
        I64.v c0 * I64.v v0 + I64.v c1 * I64.v v1 + I64.v c2 * I64.v v2 + I64.v c3 * I64.v v3 +
        I64.v c4 * I64.v v4 + I64.v c5 * I64.v v5 + I64.v c6 * I64.v v6 + I64.v c7 * I64.v v7 +
        I64.v c8 * I64.v v8 + I64.v c9 * I64.v v9 + I64.v c10 * I64.v v10 + I64.v c11 * I64.v v11}) =
  assert_norm (pow2 63 == 9223372036854775808);
  let p0  = mul_rfc_sample c0  v0  in
  let p1  = mul_rfc_sample c1  v1  in
  let p2  = mul_rfc_sample c2  v2  in
  let p3  = mul_rfc_sample c3  v3  in
  let p4  = mul_rfc_sample c4  v4  in
  let p5  = mul_rfc_sample c5  v5  in
  let p6  = mul_rfc_sample c6  v6  in
  let p7  = mul_rfc_sample c7  v7  in
  let p8  = mul_rfc_sample c8  v8  in
  let p9  = mul_rfc_sample c9  v9  in
  let p10 = mul_rfc_sample c10 v10 in
  let p11 = mul_rfc_sample c11 v11 in
  let s12 = I64.add p1 p2 in
  let s34 = I64.add p3 p4 in
  let s56 = I64.add p5 p6 in
  let s78 = I64.add p7 p8 in
  let s9a = I64.add p9 p10 in
  let t1  = I64.add s12 s34 in
  let t2  = I64.add s56 s78 in
  let t3  = I64.add s9a p11 in
  let old = I64.add (I64.add t1 t2) t3 in
  I64.add old p0
#pop-options

#push-options "--fuel 1 --ifuel 0 --z3rlimit 15"
let lemma_lpc_dot_step (ci: Seq.seq int) (di: Seq.seq int) (p: nat) (k: pos{k <= Seq.length ci /\ k <= p /\ p <= Seq.length di})
  : Lemma (S.lpc_dot ci di p k == S.lpc_dot ci di p (k - 1) + Seq.index ci (k - 1) * Seq.index di (p - k)) = ()
#pop-options

#push-options "--fuel 0 --ifuel 0 --z3rlimit 20"
let lemma_lpc_dot8_eq (ci: Seq.seq int{Seq.length ci == 8}) (di: Seq.seq int) (pos: nat{8 <= pos /\ pos <= Seq.length di})
  : Lemma (
      S.lpc_dot ci di pos 8 ==
        Seq.index ci 0 * Seq.index di (pos - 1) + Seq.index ci 1 * Seq.index di (pos - 2) +
        Seq.index ci 2 * Seq.index di (pos - 3) + Seq.index ci 3 * Seq.index di (pos - 4) +
        Seq.index ci 4 * Seq.index di (pos - 5) + Seq.index ci 5 * Seq.index di (pos - 6) +
        Seq.index ci 6 * Seq.index di (pos - 7) + Seq.index ci 7 * Seq.index di (pos - 8)) =
  assert_norm (S.lpc_dot ci di pos 0 == 0);
  lemma_lpc_dot_step ci di pos 1; lemma_lpc_dot_step ci di pos 2;
  lemma_lpc_dot_step ci di pos 3; lemma_lpc_dot_step ci di pos 4;
  lemma_lpc_dot_step ci di pos 5; lemma_lpc_dot_step ci di pos 6;
  lemma_lpc_dot_step ci di pos 7; lemma_lpc_dot_step ci di pos 8

let lemma_lpc_dot12_eq (ci: Seq.seq int{Seq.length ci == 12}) (di: Seq.seq int) (pos: nat{12 <= pos /\ pos <= Seq.length di})
  : Lemma (
      S.lpc_dot ci di pos 12 ==
        Seq.index ci 0 * Seq.index di (pos - 1) + Seq.index ci 1 * Seq.index di (pos - 2) +
        Seq.index ci 2 * Seq.index di (pos - 3) + Seq.index ci 3 * Seq.index di (pos - 4) +
        Seq.index ci 4 * Seq.index di (pos - 5) + Seq.index ci 5 * Seq.index di (pos - 6) +
        Seq.index ci 6 * Seq.index di (pos - 7) + Seq.index ci 7 * Seq.index di (pos - 8) +
        Seq.index ci 8 * Seq.index di (pos - 9) + Seq.index ci 9 * Seq.index di (pos - 10) +
        Seq.index ci 10 * Seq.index di (pos - 11) + Seq.index ci 11 * Seq.index di (pos - 12)) =
  assert_norm (S.lpc_dot ci di pos 0 == 0);
  lemma_lpc_dot_step ci di pos 1; lemma_lpc_dot_step ci di pos 2;
  lemma_lpc_dot_step ci di pos 3; lemma_lpc_dot_step ci di pos 4;
  lemma_lpc_dot_step ci di pos 5; lemma_lpc_dot_step ci di pos 6;
  lemma_lpc_dot_step ci di pos 7; lemma_lpc_dot_step ci di pos 8;
  lemma_lpc_dot_step ci di pos 9; lemma_lpc_dot_step ci di pos 10;
  lemma_lpc_dot_step ci di pos 11; lemma_lpc_dot_step ci di pos 12

let lemma_rfc_c64 (coeffs: Seq.seq I32.t) (j: nat{j < Seq.length coeffs})
  : Lemma
    (requires coeffs_in_rfc_range coeffs)
    (ensures S.iabs (I64.v (Cast.int32_to_int64 (Seq.index coeffs j))) <= 32768) =
  assert_norm (pow2 15 == 32768)

inline_for_extraction
let to_sample64 (x: I32.t) : Tot (y:sample64{I64.v y == I32.v x}) =
  assert_norm (pow2 31 == 2147483648);
  Cast.int32_to_int64 x
#pop-options

#push-options "--z3rlimit 30 --fuel 1 --ifuel 1"
fn lpc_restore_order12
  (residual: A.array I32.t)
  (data_len: SZ.t)
  (qlp_coeff: A.array I32.t)
  (lp_quantization: U32.t{U32.v lp_quantization < 32})
  (data: A.array I32.t)
  (#p_r #p_c: perm)
  (#res: erased (Seq.seq I32.t){Seq.length res == SZ.v data_len})
  (#coeffs: erased (Seq.seq I32.t){Seq.length coeffs == 12})
  (#d0: erased (Seq.seq I32.t){Seq.length d0 == 12 + SZ.v data_len})
requires
  A.pts_to residual #p_r res **
  A.pts_to qlp_coeff #p_c coeffs **
  A.pts_to data d0 **
  pure (
    SZ.fits (12 + SZ.v data_len) /\
    coeffs_in_rfc_range coeffs /\
    lpc_restore_fits32 (seq_i32_to_int coeffs) (U32.v lp_quantization)
      (seq_i32_to_int (Seq.slice d0 0 12)) (seq_i32_to_int res)
  )
ensures exists* d'.
  A.pts_to residual #p_r res **
  A.pts_to qlp_coeff #p_c coeffs **
  A.pts_to data d' **
  pure (
    lpc_outer_inv coeffs (U32.v lp_quantization) d0 res d' (SZ.v data_len)
  )
{
  lemma_rfc_c64 coeffs 0;  lemma_rfc_c64 coeffs 1;  lemma_rfc_c64 coeffs 2;  lemma_rfc_c64 coeffs 3;
  lemma_rfc_c64 coeffs 4;  lemma_rfc_c64 coeffs 5;  lemma_rfc_c64 coeffs 6;  lemma_rfc_c64 coeffs 7;
  lemma_rfc_c64 coeffs 8;  lemma_rfc_c64 coeffs 9;  lemma_rfc_c64 coeffs 10; lemma_rfc_c64 coeffs 11;
  let c0  : rfc_c64 = Cast.int32_to_int64 (qlp_coeff.(0sz));
  let c1  : rfc_c64 = Cast.int32_to_int64 (qlp_coeff.(1sz));
  let c2  : rfc_c64 = Cast.int32_to_int64 (qlp_coeff.(2sz));
  let c3  : rfc_c64 = Cast.int32_to_int64 (qlp_coeff.(3sz));
  let c4  : rfc_c64 = Cast.int32_to_int64 (qlp_coeff.(4sz));
  let c5  : rfc_c64 = Cast.int32_to_int64 (qlp_coeff.(5sz));
  let c6  : rfc_c64 = Cast.int32_to_int64 (qlp_coeff.(6sz));
  let c7  : rfc_c64 = Cast.int32_to_int64 (qlp_coeff.(7sz));
  let c8  : rfc_c64 = Cast.int32_to_int64 (qlp_coeff.(8sz));
  let c9  : rfc_c64 = Cast.int32_to_int64 (qlp_coeff.(9sz));
  let c10 : rfc_c64 = Cast.int32_to_int64 (qlp_coeff.(10sz));
  let c11 : rfc_c64 = Cast.int32_to_int64 (qlp_coeff.(11sz));

  let mut s0 : I64.t = to_sample64 (data.(11sz));
  let mut s1 : I64.t = to_sample64 (data.(10sz));
  let mut i = 0sz;

  while (SZ.lt !i data_len)
    invariant live i
    invariant live s0
    invariant live s1
    invariant live data
    invariant A.pts_to residual #p_r res
    invariant A.pts_to qlp_coeff #p_c coeffs
    invariant pure (
      lpc_outer_inv coeffs (U32.v lp_quantization) d0 res (value_of data) (SZ.v !i) /\
      I64.v !s0 == I32.v (Seq.index (value_of data) (SZ.v !i + 11)) /\
      I64.v !s1 == I32.v (Seq.index (value_of data) (SZ.v !i + 10))
    )
    decreases (SZ.v data_len - SZ.v !i)
  {
    let vi = !i;
    let pos = SZ.add 12sz vi;
    with cur. assert (A.pts_to data cur);
    assert_norm (pow2 31 == 2147483648);
    let v0  = !s0;
    let v1  = !s1;
    let v2  = to_sample64 (data.(SZ.add vi 9sz));
    let v3  = to_sample64 (data.(SZ.add vi 8sz));
    let v4  = to_sample64 (data.(SZ.add vi 7sz));
    let v5  = to_sample64 (data.(SZ.add vi 6sz));
    let v6  = to_sample64 (data.(SZ.add vi 5sz));
    let v7  = to_sample64 (data.(SZ.add vi 4sz));
    let v8  = to_sample64 (data.(SZ.add vi 3sz));
    let v9  = to_sample64 (data.(SZ.add vi 2sz));
    let v10 = to_sample64 (data.(SZ.add vi 1sz));
    let v11 = to_sample64 (data.(vi));
    let final_sum = lpc_dot12_tree c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11;
    lemma_lpc_dot12_eq (seq_i32_to_int coeffs) (seq_i32_to_int cur) (SZ.v pos);
    lemma_lpc_step_advance coeffs (U32.v lp_quantization) d0 res cur (SZ.v vi) final_sum;
    let pred = I64.shift_arithmetic_right final_sum lp_quantization;
    let r = Cast.int32_to_int64 (residual.(vi));
    let out64 = I64.add r pred;
    let out32 = i64_to_i32_safe out64;
    data.(pos) <- out32;
    s1 := v0;
    s0 := out64;
    i := SZ.add vi 1sz;
  };
}

fn lpc_restore_order8
  (residual: A.array I32.t)
  (data_len: SZ.t)
  (qlp_coeff: A.array I32.t)
  (lp_quantization: U32.t{U32.v lp_quantization < 32})
  (data: A.array I32.t)
  (#p_r #p_c: perm)
  (#res: erased (Seq.seq I32.t){Seq.length res == SZ.v data_len})
  (#coeffs: erased (Seq.seq I32.t){Seq.length coeffs == 8})
  (#d0: erased (Seq.seq I32.t){Seq.length d0 == 8 + SZ.v data_len})
requires
  A.pts_to residual #p_r res **
  A.pts_to qlp_coeff #p_c coeffs **
  A.pts_to data d0 **
  pure (
    SZ.fits (8 + SZ.v data_len) /\
    coeffs_in_rfc_range coeffs /\
    lpc_restore_fits32 (seq_i32_to_int coeffs) (U32.v lp_quantization)
      (seq_i32_to_int (Seq.slice d0 0 8)) (seq_i32_to_int res)
  )
ensures exists* d'.
  A.pts_to residual #p_r res **
  A.pts_to qlp_coeff #p_c coeffs **
  A.pts_to data d' **
  pure (
    lpc_outer_inv coeffs (U32.v lp_quantization) d0 res d' (SZ.v data_len)
  )
{
  lemma_rfc_c64 coeffs 0; lemma_rfc_c64 coeffs 1; lemma_rfc_c64 coeffs 2; lemma_rfc_c64 coeffs 3;
  lemma_rfc_c64 coeffs 4; lemma_rfc_c64 coeffs 5; lemma_rfc_c64 coeffs 6; lemma_rfc_c64 coeffs 7;
  let c0 : rfc_c64 = Cast.int32_to_int64 (qlp_coeff.(0sz));
  let c1 : rfc_c64 = Cast.int32_to_int64 (qlp_coeff.(1sz));
  let c2 : rfc_c64 = Cast.int32_to_int64 (qlp_coeff.(2sz));
  let c3 : rfc_c64 = Cast.int32_to_int64 (qlp_coeff.(3sz));
  let c4 : rfc_c64 = Cast.int32_to_int64 (qlp_coeff.(4sz));
  let c5 : rfc_c64 = Cast.int32_to_int64 (qlp_coeff.(5sz));
  let c6 : rfc_c64 = Cast.int32_to_int64 (qlp_coeff.(6sz));
  let c7 : rfc_c64 = Cast.int32_to_int64 (qlp_coeff.(7sz));

  let mut s0 : I64.t = to_sample64 (data.(7sz));
  let mut s1 : I64.t = to_sample64 (data.(6sz));
  let mut i = 0sz;

  while (SZ.lt !i data_len)
    invariant live i
    invariant live s0
    invariant live s1
    invariant live data
    invariant A.pts_to residual #p_r res
    invariant A.pts_to qlp_coeff #p_c coeffs
    invariant pure (
      lpc_outer_inv coeffs (U32.v lp_quantization) d0 res (value_of data) (SZ.v !i) /\
      I64.v !s0 == I32.v (Seq.index (value_of data) (SZ.v !i + 7)) /\
      I64.v !s1 == I32.v (Seq.index (value_of data) (SZ.v !i + 6))
    )
    decreases (SZ.v data_len - SZ.v !i)
  {
    let vi = !i;
    let pos = SZ.add 8sz vi;
    with cur. assert (A.pts_to data cur);
    assert_norm (pow2 31 == 2147483648);
    let v0 = !s0;
    let v1 = !s1;
    let v2 = to_sample64 (data.(SZ.add vi 5sz));
    let v3 = to_sample64 (data.(SZ.add vi 4sz));
    let v4 = to_sample64 (data.(SZ.add vi 3sz));
    let v5 = to_sample64 (data.(SZ.add vi 2sz));
    let v6 = to_sample64 (data.(SZ.add vi 1sz));
    let v7 = to_sample64 (data.(vi));
    let final_sum = lpc_dot8_tree c0 c1 c2 c3 c4 c5 c6 c7 v0 v1 v2 v3 v4 v5 v6 v7;
    lemma_lpc_dot8_eq (seq_i32_to_int coeffs) (seq_i32_to_int cur) (SZ.v pos);
    lemma_lpc_step_advance coeffs (U32.v lp_quantization) d0 res cur (SZ.v vi) final_sum;
    let pred = I64.shift_arithmetic_right final_sum lp_quantization;
    let r = Cast.int32_to_int64 (residual.(vi));
    let out64 = I64.add r pred;
    let out32 = i64_to_i32_safe out64;
    data.(pos) <- out32;
    s1 := v0;
    s0 := out64;
    i := SZ.add vi 1sz;
  };
}
fn lpc_restore_generic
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
    lpc_outer_inv coeffs (U32.v lp_quantization) d0 res d' (SZ.v data_len)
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
}
#pop-options

let lemma_lpc_outer_done
  (coeffs: Seq.seq I32.t{1 <= Seq.length coeffs /\ Seq.length coeffs <= 32})
  (shift: nat{shift < 64})
  (d0 res d': Seq.seq I32.t)
  : Lemma
    (requires lpc_outer_inv coeffs shift d0 res d' (Seq.length res))
    (ensures
      Seq.length d' == Seq.length d0 /\
      (match S.spec_lpc_restore64_prefix (seq_i32_to_int coeffs) shift
               (seq_i32_to_int (Seq.slice d0 0 (Seq.length coeffs))) (seq_i32_to_int res) (Seq.length res) with
       | Some expected -> seq_i32_to_int d' `Seq.equal` expected
       | None -> False)) =
  ()

(**
 * Formally verified FLAC LPC Signal Restoration (64-bit wide accumulator, RFC 9639 §9.2.3).
 * Matches FLAC__lpc_restore_signal_wide for any order in [1..32] and shift in [0..31].
 *
 * Dispatches to specialized balanced-tree, register-forwarded fast paths for
 * order=12 (FLAC -8 / subset limit) and order=8 (FLAC -5 default), plus generic loop.
 *)
#push-options "--z3rlimit 30 --fuel 1 --ifuel 1"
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
  if (order = 12ul) {
    lpc_restore_order12 residual data_len qlp_coeff lp_quantization data;
    with d'. assert (A.pts_to data d');
    lemma_lpc_outer_done coeffs (U32.v lp_quantization) d0 res d';
  } else if (order = 8ul) {
    lpc_restore_order8 residual data_len qlp_coeff lp_quantization data;
    with d'. assert (A.pts_to data d');
    lemma_lpc_outer_done coeffs (U32.v lp_quantization) d0 res d';
  } else {
    lpc_restore_generic residual data_len qlp_coeff order lp_quantization data;
    with d'. assert (A.pts_to data d');
    lemma_lpc_outer_done coeffs (U32.v lp_quantization) d0 res d';
  }
}
#pop-options

module Flac.LpcSimd
#lang-pulse
open Pulse.Lib.Pervasives
module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module U32 = FStar.UInt32
module I32 = FStar.Int32
module Int = FStar.Int
module Seq = FStar.Seq
module S = Flac.Spec
module V = Flac.Simd

let seq_i32_to_int (s: Seq.seq I32.t) : Tot (Seq.seq int) =
  Seq.init (Seq.length s) (fun i -> (I32.v (Seq.index s i) <: int))

(**
 * Exact 32-bit fast-path overflow precondition (matching libFLAC's 32-bit AVX2 path):
 * all partial dot sums, products, and final residuals fit in signed 32-bit int.
 * Marked opaque_to_smt so Z3 never spins on the nested quantifier inside Pulse loops.
 *)
[@@"opaque_to_smt"]
let lpc_residual32_safe
  (coeffs: Seq.seq I32.t{1 <= Seq.length coeffs /\ Seq.length coeffs <= 32})
  (shift: nat{shift < 32})
  (data: Seq.seq I32.t{Seq.length data >= Seq.length coeffs})
  : prop =
  let ci = seq_i32_to_int coeffs in
  let di = seq_i32_to_int data in
  let order = Seq.length coeffs in
  let data_len = Seq.length data - order in
  (forall (k: nat). k < data_len ==>
    S.lpc_dot_fits 32 ci di (order + k) /\
    Int.fits (Seq.index di (order + k) - S.lpc_predict32 ci shift di (order + k)) 32)

(** Helper: 16-bit PCM (|x| <= 2^15) + 11-bit coeff (|c| <= 2^10) with order <= 32
    automatically guarantees every 32-bit dot sum fits without overflow! *)
#push-options "--fuel 1 --ifuel 0 --z3rlimit 20"
let lemma_16bit_fits32
  (coeffs: Seq.seq I32.t{1 <= Seq.length coeffs /\ Seq.length coeffs <= 32})
  (data: Seq.seq I32.t{Seq.length data >= Seq.length coeffs})
  (pos: nat{Seq.length coeffs <= pos /\ pos <= Seq.length data})
  (k: nat{k <= Seq.length coeffs})
  : Lemma
    (requires
      (forall (j: nat). j < Seq.length coeffs ==> S.iabs (I32.v (Seq.index coeffs j)) <= pow2 10) /\
      (forall (p: nat). p < Seq.length data ==> S.iabs (I32.v (Seq.index data p)) <= pow2 15))
    (ensures
      Int.fits (S.lpc_dot (seq_i32_to_int coeffs) (seq_i32_to_int data) pos k) 32 /\
      (k < Seq.length coeffs ==>
        Int.fits (I32.v (Seq.index coeffs k) * I32.v (Seq.index data (pos - 1 - k))) 32)) =
  let ci = seq_i32_to_int coeffs in
  let di = seq_i32_to_int data in
  assert_norm (pow2 10 == 1024);
  assert_norm (pow2 15 == 32768);
  assert_norm (pow2 31 == 2147483648);
  S.lemma_lpc_dot_bound ci di pos k (pow2 10) (pow2 15);
  if k < Seq.length coeffs then begin
    let c = Seq.index ci k in
    let x = Seq.index di (pos - 1 - k) in
    FStar.Math.Lemmas.lemma_mult_le_left (S.iabs c) (S.iabs x) (pow2 15);
    FStar.Math.Lemmas.lemma_mult_le_right (pow2 15) (S.iabs c) (pow2 10);
    assert (S.iabs (c * x) <= pow2 10 * pow2 15)
  end
#pop-options

#push-options "--fuel 1 --ifuel 0 --z3rlimit 15"
let lemma_lpc_dot_fits_full
  (coeffs: Seq.seq I32.t{1 <= Seq.length coeffs /\ Seq.length coeffs <= 32})
  (shift: nat{shift < 32})
  (d: Seq.seq I32.t{Seq.length d >= Seq.length coeffs})
  : Lemma
    (requires lpc_residual32_safe coeffs shift d)
    (ensures
      forall (k: nat). k < Seq.length d - Seq.length coeffs ==>
        Int.fits (S.lpc_dot (seq_i32_to_int coeffs) (seq_i32_to_int d) (Seq.length coeffs + k) (Seq.length coeffs)) 32) =
  reveal_opaque (`%lpc_residual32_safe) (lpc_residual32_safe coeffs shift d)

let lemma_scalar_dot_step
  (coeffs: Seq.seq I32.t{1 <= Seq.length coeffs /\ Seq.length coeffs <= 32})
  (shift: nat{shift < 32})
  (d: Seq.seq I32.t{Seq.length d >= Seq.length coeffs})
  (k: nat{k < Seq.length d - Seq.length coeffs})
  (j: nat{j < Seq.length coeffs})
  : Lemma
    (requires lpc_residual32_safe coeffs shift d)
    (ensures (
      let order = Seq.length coeffs in
      let pos = order + k in
      let ci = seq_i32_to_int coeffs in
      let di = seq_i32_to_int d in
      let prod = I32.v (Seq.index coeffs j) * I32.v (Seq.index d (pos - 1 - j)) in
      Int.fits prod 32 /\
      Int.fits (S.lpc_dot ci di pos j + prod) 32 /\
      S.lpc_dot ci di pos (j + 1) == S.lpc_dot ci di pos j + prod)) =
  reveal_opaque (`%lpc_residual32_safe) (lpc_residual32_safe coeffs shift d);
  let order = Seq.length coeffs in
  let pos = order + k in
  let ci = seq_i32_to_int coeffs in
  let di = seq_i32_to_int d in
  assert (S.lpc_dot_fits 32 ci di pos);
  assert (Int.fits (S.lpc_dot ci di pos (j + 1)) 32);
  assert (Int.fits (Seq.index ci j * Seq.index di (pos - 1 - j)) 32);
  assert (S.lpc_dot ci di pos (j + 1) == S.lpc_dot ci di pos j + Seq.index ci j * Seq.index di (pos - 1 - j))

let lemma_scalar_finish_step
  (coeffs: Seq.seq I32.t{1 <= Seq.length coeffs /\ Seq.length coeffs <= 32})
  (shift: nat{shift < 32})
  (d: Seq.seq I32.t{
    Seq.length d >= Seq.length coeffs /\
    (forall (k': nat). k' < Seq.length d - Seq.length coeffs ==>
      Int.fits (S.lpc_dot (seq_i32_to_int coeffs) (seq_i32_to_int d) (Seq.length coeffs + k') (Seq.length coeffs)) 32)
  })
  (k: nat{k < Seq.length d - Seq.length coeffs})
  : Lemma
    (requires lpc_residual32_safe coeffs shift d)
    (ensures (
      let order = Seq.length coeffs in
      let ci = seq_i32_to_int coeffs in
      let di = seq_i32_to_int d in
      Int.fits (S.lpc_dot ci di (order + k) order) 32 /\
      (let pred = Int.shift_arithmetic_right #32 (S.lpc_dot ci di (order + k) order) shift in
       Int.fits (I32.v (Seq.index d (order + k)) - pred) 32 /\
       I32.v (Seq.index d (order + k)) - pred ==
         Seq.index (S.spec_lpc_residual32 ci shift di) k))) =
  reveal_opaque (`%lpc_residual32_safe) (lpc_residual32_safe coeffs shift d)
#pop-options

#push-options "--fuel 0 --ifuel 0 --z3rlimit 15"
#restart-solver
let lemma_simd_dot_step
  (coeffs: Seq.seq I32.t{1 <= Seq.length coeffs /\ Seq.length coeffs <= 32})
  (shift: nat{shift < 32})
  (d: Seq.seq I32.t{Seq.length d >= Seq.length coeffs})
  (vi: nat{vi + 8 <= Seq.length d - Seq.length coeffs})
  (vj: nat{vj < Seq.length coeffs})
  (cur_sum vc vd: V.vec8_i32)
  : Lemma
    (requires
      lpc_residual32_safe coeffs shift d /\
      (forall (l: nat). l < 8 ==>
        I32.v (Seq.index (V.v8 cur_sum) l) ==
          S.lpc_dot (seq_i32_to_int coeffs) (seq_i32_to_int d) (Seq.length coeffs + vi + l) vj) /\
      (forall (l: nat). l < 8 ==> Seq.index (V.v8 vc) l == Seq.index coeffs vj) /\
      (forall (l: nat). l < 8 ==> Seq.index (V.v8 vd) l == Seq.index d (Seq.length coeffs + vi - vj - 1 + l)))
    (ensures
      (forall (l: nat). l < 8 ==>
        Int.fits (I32.v (Seq.index (V.v8 vc) l) * I32.v (Seq.index (V.v8 vd) l)) 32 /\
        Int.fits (I32.v (Seq.index (V.v8 cur_sum) l) + I32.v (Seq.index (V.v8 vc) l) * I32.v (Seq.index (V.v8 vd) l)) 32 /\
        I32.v (Seq.index (V.v8 cur_sum) l) + I32.v (Seq.index (V.v8 vc) l) * I32.v (Seq.index (V.v8 vd) l) ==
          S.lpc_dot (seq_i32_to_int coeffs) (seq_i32_to_int d) (Seq.length coeffs + vi + l) (vj + 1))) =
  let aux (l: nat{l < 8}) : Lemma (
      Int.fits (I32.v (Seq.index (V.v8 vc) l) * I32.v (Seq.index (V.v8 vd) l)) 32 /\
      Int.fits (I32.v (Seq.index (V.v8 cur_sum) l) + I32.v (Seq.index (V.v8 vc) l) * I32.v (Seq.index (V.v8 vd) l)) 32 /\
      I32.v (Seq.index (V.v8 cur_sum) l) + I32.v (Seq.index (V.v8 vc) l) * I32.v (Seq.index (V.v8 vd) l) ==
        S.lpc_dot (seq_i32_to_int coeffs) (seq_i32_to_int d) (Seq.length coeffs + vi + l) (vj + 1)) =
    lemma_scalar_dot_step coeffs shift d (vi + l) vj
  in
  FStar.Classical.forall_intro aux

let lemma_simd_finish_step
  (coeffs: Seq.seq I32.t{1 <= Seq.length coeffs /\ Seq.length coeffs <= 32})
  (shift: nat{shift < 32})
  (d: Seq.seq I32.t{
    Seq.length d >= Seq.length coeffs /\
    (forall (k': nat). k' < Seq.length d - Seq.length coeffs ==>
      Int.fits (S.lpc_dot (seq_i32_to_int coeffs) (seq_i32_to_int d) (Seq.length coeffs + k') (Seq.length coeffs)) 32)
  })
  (vi: nat{vi + 8 <= Seq.length d - Seq.length coeffs})
  (final_vsum vpred vcur: V.vec8_i32)
  : Lemma
    (requires
      lpc_residual32_safe coeffs shift d /\
      (forall (l: nat). l < 8 ==>
        I32.v (Seq.index (V.v8 final_vsum) l) ==
          S.lpc_dot (seq_i32_to_int coeffs) (seq_i32_to_int d) (Seq.length coeffs + vi + l) (Seq.length coeffs)) /\
      (forall (l: nat). l < 8 ==>
        I32.v (Seq.index (V.v8 vpred) l) ==
          Int.shift_arithmetic_right #32 (I32.v (Seq.index (V.v8 final_vsum) l)) shift) /\
      (forall (l: nat). l < 8 ==> Seq.index (V.v8 vcur) l == Seq.index d (Seq.length coeffs + vi + l)))
    (ensures
      (forall (l: nat). l < 8 ==>
        Int.fits (I32.v (Seq.index (V.v8 vcur) l) - I32.v (Seq.index (V.v8 vpred) l)) 32 /\
        I32.v (Seq.index (V.v8 vcur) l) - I32.v (Seq.index (V.v8 vpred) l) ==
          Seq.index (S.spec_lpc_residual32 (seq_i32_to_int coeffs) shift (seq_i32_to_int d)) (vi + l))) =
  let aux (l: nat{l < 8}) : Lemma (
      Int.fits (I32.v (Seq.index (V.v8 vcur) l) - I32.v (Seq.index (V.v8 vpred) l)) 32 /\
      I32.v (Seq.index (V.v8 vcur) l) - I32.v (Seq.index (V.v8 vpred) l) ==
        Seq.index (S.spec_lpc_residual32 (seq_i32_to_int coeffs) shift (seq_i32_to_int d)) (vi + l)) =
    lemma_scalar_finish_step coeffs shift d (vi + l)
  in
  FStar.Classical.forall_intro aux

let lemma_simd_store_advance
  (expected: Seq.seq int)
  (r_prev r_next: Seq.seq I32.t)
  (vi: nat)
  (vres: V.vec8_i32)
  : Lemma
    (requires
      Seq.length r_prev == Seq.length expected /\
      Seq.length r_next == Seq.length expected /\
      vi + 8 <= Seq.length expected /\
      (forall (k: nat). k < vi ==> I32.v (Seq.index r_prev k) == Seq.index expected k) /\
      (forall (l: nat). l < 8 ==> I32.v (Seq.index (V.v8 vres) l) == Seq.index expected (vi + l)) /\
      (forall (k: nat). k < Seq.length expected ==>
        (if vi <= k && k < vi + 8
         then Seq.index r_next k == Seq.index (V.v8 vres) (k - vi)
         else Seq.index r_next k == Seq.index r_prev k)))
    (ensures
      forall (k: nat). k < vi + 8 ==> I32.v (Seq.index r_next k) == Seq.index expected k) =
  let aux (k: nat{k < vi + 8}) : Lemma (I32.v (Seq.index r_next k) == Seq.index expected k) =
    if k < vi then ()
    else begin
      let l : nat = k - vi in
      assert (l < 8);
      assert (vi + l == k);
      assert (Seq.index r_next k == Seq.index (V.v8 vres) l)
    end
  in
  FStar.Classical.forall_intro aux
#pop-options

(**
 * Formally verified AVX2 SIMD FLAC LPC Residual Computation (RFC 9639 §9.2.3).
 *
 * Processes 8 samples per vector iteration using abstract 256-bit SIMD (`Flac.Simd.vec8_i32`),
 * followed by a verified scalar tail loop for the remaining `data_len % 8` samples.
 *
 * THEOREM PROVED BY F* + PULSE:
 *   The SIMD implementation produces a sequence BIT-IDENTICAL to the pure scalar
 *   RFC 9639 specification `Flac.Spec.spec_lpc_residual32`, with ZERO out-of-bounds
 *   accesses and ZERO signed 32-bit integer overflows.
 *)
#push-options "--z3rlimit 20 --fuel 0 --ifuel 0"
fn lpc_compute_residual_simd
  (data: A.array I32.t)
  (data_len: SZ.t)
  (qlp_coeff: A.array I32.t)
  (order: U32.t{1 <= U32.v order /\ U32.v order <= 32})
  (lp_quantization: U32.t{U32.v lp_quantization < 32})
  (residual: A.array I32.t)
  (#p_d #p_c: perm)
  (#coeffs: erased (Seq.seq I32.t){Seq.length coeffs == U32.v order})
  (#d: erased (Seq.seq I32.t){
    Seq.length d == U32.v order + SZ.v data_len /\
    lpc_residual32_safe coeffs (U32.v lp_quantization) d /\
    (forall (k: nat). k < SZ.v data_len ==>
      Int.fits (S.lpc_dot (seq_i32_to_int coeffs) (seq_i32_to_int d) (U32.v order + k) (U32.v order)) 32)
  })
  (#r0: erased (Seq.seq I32.t){Seq.length r0 == SZ.v data_len})
requires
  A.pts_to data #p_d d **
  A.pts_to qlp_coeff #p_c coeffs **
  A.pts_to residual r0 **
  pure (SZ.fits (U32.v order + SZ.v data_len))
ensures exists* r'.
  A.pts_to data #p_d d **
  A.pts_to qlp_coeff #p_c coeffs **
  A.pts_to residual r' **
  pure (
    Seq.length r' == SZ.v data_len /\
    seq_i32_to_int r' `Seq.equal`
      S.spec_lpc_residual32 (seq_i32_to_int coeffs) (U32.v lp_quantization) (seq_i32_to_int d)
  )
{
  let ord = SZ.uint32_to_sizet order;
  let mut i = 0sz;
  let vec_limit = if SZ.gte data_len 8sz then SZ.sub data_len 7sz else 0sz;

  (* --- Main AVX2 vectorized loop: 8 samples per iteration --- *)
  while (SZ.lt !i vec_limit)
    invariant live i
    invariant live residual
    invariant A.pts_to data #p_d d
    invariant A.pts_to qlp_coeff #p_c coeffs
    invariant pure (
      SZ.v !i <= SZ.v data_len /\
      Seq.length (value_of residual) == SZ.v data_len /\
      (forall (k: nat). k < SZ.v !i ==>
        I32.v (Seq.index (value_of residual) k) ==
          Seq.index (S.spec_lpc_residual32 (seq_i32_to_int coeffs) (U32.v lp_quantization) (seq_i32_to_int d)) k)
    )
    decreases (SZ.v data_len - SZ.v !i)
  {
    let vi = !i;
    let base_pos = SZ.add ord vi;
    let mut vsum = V.v8_zero ();
    let mut j = 0sz;
    assert_norm (forall (ci di: Seq.seq int) (p: nat). p <= Seq.length di ==> S.lpc_dot ci di p 0 == 0);

    while (SZ.lt !j ord)
      invariant live j
      invariant live vsum
      invariant A.pts_to data #p_d d
      invariant A.pts_to qlp_coeff #p_c coeffs
      invariant pure (
        SZ.v !j <= U32.v order /\
        (forall (l: nat). l < 8 ==>
          I32.v (Seq.index (V.v8 !vsum) l) ==
            S.lpc_dot (seq_i32_to_int coeffs) (seq_i32_to_int d) (SZ.v base_pos + l) (SZ.v !j))
      )
      decreases (U32.v order - SZ.v !j)
    {
      let vj = !j;
      let cur_sum = !vsum;
      let c = qlp_coeff.(vj);
      let vc = V.v8_splat c;
      let load_off = SZ.sub (SZ.sub base_pos vj) 1sz;
      let vd = V.v8_load data load_off;
      lemma_simd_dot_step coeffs (U32.v lp_quantization) d (SZ.v vi) (SZ.v vj) cur_sum vc vd;
      let vprod = V.v8_mul vc vd;
      vsum := V.v8_add cur_sum vprod;
      j := SZ.add vj 1sz;
    };

    let final_vsum = !vsum;
    let vpred = V.v8_sra final_vsum lp_quantization;
    let vcur = V.v8_load data base_pos;
    lemma_simd_finish_step coeffs (U32.v lp_quantization) d (SZ.v vi) final_vsum vpred vcur;
    let vres = V.v8_sub vcur vpred;
    with r_prev. assert (A.pts_to residual r_prev);
    V.v8_store residual vi vres;
    with r_next. assert (A.pts_to residual r_next);
    lemma_simd_store_advance
      (S.spec_lpc_residual32 (seq_i32_to_int coeffs) (U32.v lp_quantization) (seq_i32_to_int d))
      r_prev r_next (SZ.v vi) vres;
    i := SZ.add vi 8sz;
  };

  (* --- Scalar tail loop: remaining < 8 samples --- *)
  while (SZ.lt !i data_len)
    invariant live i
    invariant live residual
    invariant A.pts_to data #p_d d
    invariant A.pts_to qlp_coeff #p_c coeffs
    invariant pure (
      SZ.v !i <= SZ.v data_len /\
      Seq.length (value_of residual) == SZ.v data_len /\
      (forall (k: nat). k < SZ.v !i ==>
        I32.v (Seq.index (value_of residual) k) ==
          Seq.index (S.spec_lpc_residual32 (seq_i32_to_int coeffs) (U32.v lp_quantization) (seq_i32_to_int d)) k)
    )
    decreases (SZ.v data_len - SZ.v !i)
  {
    let vi = !i;
    let pos = SZ.add ord vi;
    let mut sum = 0l;
    let mut j = 0sz;
    assert_norm (forall (ci di: Seq.seq int) (p: nat). p <= Seq.length di ==> S.lpc_dot ci di p 0 == 0);

    while (SZ.lt !j ord)
      invariant live j
      invariant live sum
      invariant A.pts_to data #p_d d
      invariant A.pts_to qlp_coeff #p_c coeffs
      invariant pure (
        SZ.v !j <= U32.v order /\
        I32.v !sum == S.lpc_dot (seq_i32_to_int coeffs) (seq_i32_to_int d) (SZ.v pos) (SZ.v !j)
      )
      decreases (U32.v order - SZ.v !j)
    {
      let vj = !j;
      let cur_sum = !sum;
      lemma_scalar_dot_step coeffs (U32.v lp_quantization) d (SZ.v vi) (SZ.v vj);
      let c = qlp_coeff.(vj);
      let s_idx = SZ.sub (SZ.sub pos vj) 1sz;
      let x = data.(s_idx);
      let prod = I32.mul c x;
      sum := I32.add cur_sum prod;
      j := SZ.add vj 1sz;
    };

    let final_sum = !sum;
    lemma_scalar_finish_step coeffs (U32.v lp_quantization) d (SZ.v vi);
    let pred = I32.shift_arithmetic_right final_sum lp_quantization;
    let cur_sample = data.(pos);
    residual.(vi) <- I32.sub cur_sample pred;
    i := SZ.add vi 1sz;
  };

  with r'. assert (A.pts_to residual r');
  assert pure (seq_i32_to_int r' `Seq.equal`
    S.spec_lpc_residual32 (seq_i32_to_int coeffs) (U32.v lp_quantization) (seq_i32_to_int d));
}
#pop-options

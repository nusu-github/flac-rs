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

[@@"opaque_to_smt"]
let simd_lane_inv
  (coeffs: Seq.seq I32.t{1 <= Seq.length coeffs /\ Seq.length coeffs <= 32})
  (d: Seq.seq I32.t{Seq.length d >= Seq.length coeffs})
  (vi: nat{vi + 8 <= Seq.length d - Seq.length coeffs})
  (j: nat{j <= Seq.length coeffs})
  (s: V.vec8_i32)
  : prop =
  forall (l: nat). l < 8 ==>
    I32.v (Seq.index (V.v8 s) l) ==
      S.lpc_dot (seq_i32_to_int coeffs) (seq_i32_to_int d) (Seq.length coeffs + vi + l) j

#push-options "--fuel 0 --ifuel 0 --z3rlimit 15"
let lemma_simd_lane_init
  (coeffs: Seq.seq I32.t{1 <= Seq.length coeffs /\ Seq.length coeffs <= 32})
  (d: Seq.seq I32.t{Seq.length d >= Seq.length coeffs})
  (vi: nat{vi + 8 <= Seq.length d - Seq.length coeffs})
  (z: V.vec8_i32)
  : Lemma
    (requires forall (l: nat). l < 8 ==> I32.v (Seq.index (V.v8 z) l) == 0)
    (ensures simd_lane_inv coeffs d vi 0 z) =
  assert_norm (forall (ci di: Seq.seq int) (p: nat). p <= Seq.length di ==> S.lpc_dot ci di p 0 == 0);
  reveal_opaque (`%simd_lane_inv) (simd_lane_inv coeffs d vi 0 z)

let lemma_simd_lane_reveal
  (coeffs: Seq.seq I32.t{1 <= Seq.length coeffs /\ Seq.length coeffs <= 32})
  (d: Seq.seq I32.t{Seq.length d >= Seq.length coeffs})
  (vi: nat{vi + 8 <= Seq.length d - Seq.length coeffs})
  (s: V.vec8_i32)
  : Lemma
    (requires simd_lane_inv coeffs d vi (Seq.length coeffs) s)
    (ensures forall (l: nat). l < 8 ==>
      I32.v (Seq.index (V.v8 s) l) ==
        S.lpc_dot (seq_i32_to_int coeffs) (seq_i32_to_int d) (Seq.length coeffs + vi + l) (Seq.length coeffs)) =
  reveal_opaque (`%simd_lane_inv) (simd_lane_inv coeffs d vi (Seq.length coeffs) s)

inline_for_extraction
let v8_mac_lane
  (coeffs: erased (Seq.seq I32.t){1 <= Seq.length coeffs /\ Seq.length coeffs <= 32})
  (shift: erased nat{reveal shift < 32})
  (d: erased (Seq.seq I32.t){Seq.length d >= Seq.length coeffs})
  (vi: erased nat{reveal vi + 8 <= Seq.length d - Seq.length coeffs})
  (vj: erased nat{reveal vj < Seq.length coeffs})
  (s vc vd: V.vec8_i32)
  : Pure (r:V.vec8_i32{simd_lane_inv coeffs d vi (reveal vj + 1) r})
      (requires
        lpc_residual32_safe coeffs shift d /\
        simd_lane_inv coeffs d vi vj s /\
        (forall (l: nat). l < 8 ==> Seq.index (V.v8 vc) l == Seq.index coeffs vj) /\
        (forall (l: nat). l < 8 ==> Seq.index (V.v8 vd) l == Seq.index d (Seq.length coeffs + vi - vj - 1 + l)))
      (ensures fun _ -> True) =
  reveal_opaque (`%simd_lane_inv) (simd_lane_inv coeffs d vi vj s);
  lemma_simd_dot_step coeffs shift d vi vj s vc vd;
  let p = V.v8_mul vc vd in
  let r = V.v8_add s p in
  reveal_opaque (`%simd_lane_inv) (simd_lane_inv coeffs d vi (reveal vj + 1) r);
  r
#pop-options

#push-options "--z3rlimit 20 --fuel 0 --ifuel 0"
fn simd_finish_store_8
  (data: A.array I32.t)
  (lp_quantization: U32.t{U32.v lp_quantization < 32})
  (residual: A.array I32.t)
  (vi: SZ.t)
  (bp: SZ.t)
  (f: V.vec8_i32)
  (#p_d: perm)
  (#coeffs: erased (Seq.seq I32.t){1 <= Seq.length coeffs /\ Seq.length coeffs <= 32})
  (#d: erased (Seq.seq I32.t){
    Seq.length d >= Seq.length coeffs + SZ.v vi + 8 /\
    lpc_residual32_safe coeffs (U32.v lp_quantization) d /\
    (forall (k: nat). k < Seq.length d - Seq.length coeffs ==>
      Int.fits (S.lpc_dot (seq_i32_to_int coeffs) (seq_i32_to_int d) (Seq.length coeffs + k) (Seq.length coeffs)) 32)
  })
  (#r_in: erased (Seq.seq I32.t){Seq.length r_in == Seq.length d - Seq.length coeffs})
requires
  A.pts_to data #p_d d **
  A.pts_to residual r_in **
  pure (
    SZ.v bp == Seq.length coeffs + SZ.v vi /\
    simd_lane_inv coeffs d (SZ.v vi) (Seq.length coeffs) f /\
    (forall (k: nat). k < SZ.v vi ==>
      I32.v (Seq.index r_in k) ==
        Seq.index (S.spec_lpc_residual32 (seq_i32_to_int coeffs) (U32.v lp_quantization) (seq_i32_to_int d)) k)
  )
ensures exists* r_out.
  A.pts_to data #p_d d **
  A.pts_to residual r_out **
  pure (
    Seq.length r_out == Seq.length r_in /\
    (forall (k: nat). k < SZ.v vi + 8 ==>
      I32.v (Seq.index r_out k) ==
        Seq.index (S.spec_lpc_residual32 (seq_i32_to_int coeffs) (U32.v lp_quantization) (seq_i32_to_int d)) k)
  )
{
  lemma_simd_lane_reveal coeffs d (SZ.v vi) f;
  let p = V.v8_sra f lp_quantization;
  let cur = V.v8_load data bp;
  lemma_simd_finish_step coeffs (U32.v lp_quantization) d (SZ.v vi) f p cur;
  let rv = V.v8_sub cur p;
  V.v8_store residual vi rv;
  with r_out. assert (A.pts_to residual r_out);
  lemma_simd_store_advance
    (S.spec_lpc_residual32 (seq_i32_to_int coeffs) (U32.v lp_quantization) (seq_i32_to_int d))
    r_in r_out (SZ.v vi) rv;
}

fn simd_compute_32_step
  (data: A.array I32.t)
  (qlp_coeff: A.array I32.t)
  (order: U32.t{1 <= U32.v order /\ U32.v order <= 32})
  (lp_quantization: U32.t{U32.v lp_quantization < 32})
  (residual: A.array I32.t)
  (vi: SZ.t)
  (#p_d #p_c: perm)
  (#coeffs: erased (Seq.seq I32.t){Seq.length coeffs == U32.v order})
  (#d: erased (Seq.seq I32.t){
    Seq.length d >= U32.v order + SZ.v vi + 32 /\
    lpc_residual32_safe coeffs (U32.v lp_quantization) d /\
    (forall (k: nat). k < Seq.length d - U32.v order ==>
      Int.fits (S.lpc_dot (seq_i32_to_int coeffs) (seq_i32_to_int d) (U32.v order + k) (U32.v order)) 32)
  })
  (#r_in: erased (Seq.seq I32.t){Seq.length r_in == Seq.length d - U32.v order})
requires
  A.pts_to data #p_d d **
  A.pts_to qlp_coeff #p_c coeffs **
  A.pts_to residual r_in **
  pure (
    SZ.fits (U32.v order + SZ.v vi + 32) /\
    (forall (k: nat). k < SZ.v vi ==>
      I32.v (Seq.index r_in k) ==
        Seq.index (S.spec_lpc_residual32 (seq_i32_to_int coeffs) (U32.v lp_quantization) (seq_i32_to_int d)) k)
  )
ensures exists* r_out.
  A.pts_to data #p_d d **
  A.pts_to qlp_coeff #p_c coeffs **
  A.pts_to residual r_out **
  pure (
    Seq.length r_out == Seq.length r_in /\
    (forall (k: nat). k < SZ.v vi + 32 ==>
      I32.v (Seq.index r_out k) ==
        Seq.index (S.spec_lpc_residual32 (seq_i32_to_int coeffs) (U32.v lp_quantization) (seq_i32_to_int d)) k)
  )
{
  let ord = SZ.uint32_to_sizet order;
  let vi1 = SZ.add vi 8sz;
  let vi2 = SZ.add vi 16sz;
  let vi3 = SZ.add vi 24sz;
  let bp0 = SZ.add ord vi;
  let bp1 = SZ.add ord vi1;
  let bp2 = SZ.add ord vi2;
  let bp3 = SZ.add ord vi3;
  let z0 = V.v8_zero ();
  let z1 = V.v8_zero ();
  let z2 = V.v8_zero ();
  let z3 = V.v8_zero ();
  lemma_simd_lane_init coeffs d (SZ.v vi)  z0;
  lemma_simd_lane_init coeffs d (SZ.v vi1) z1;
  lemma_simd_lane_init coeffs d (SZ.v vi2) z2;
  lemma_simd_lane_init coeffs d (SZ.v vi3) z3;
  let mut vsum0 = z0;
  let mut vsum1 = z1;
  let mut vsum2 = z2;
  let mut vsum3 = z3;
  let mut j = 0sz;

  while (SZ.lt !j ord)
    invariant live j
    invariant live vsum0
    invariant live vsum1
    invariant live vsum2
    invariant live vsum3
    invariant A.pts_to data #p_d d
    invariant A.pts_to qlp_coeff #p_c coeffs
    invariant pure (
      SZ.v !j <= U32.v order /\
      simd_lane_inv coeffs d (SZ.v vi)  (SZ.v !j) !vsum0 /\
      simd_lane_inv coeffs d (SZ.v vi1) (SZ.v !j) !vsum1 /\
      simd_lane_inv coeffs d (SZ.v vi2) (SZ.v !j) !vsum2 /\
      simd_lane_inv coeffs d (SZ.v vi3) (SZ.v !j) !vsum3
    )
    decreases (U32.v order - SZ.v !j)
  {
    let vj = !j;
    let s0 = !vsum0; let s1 = !vsum1; let s2 = !vsum2; let s3 = !vsum3;
    let c = qlp_coeff.(vj);
    let vc = V.v8_splat c;
    let off0 = SZ.sub (SZ.sub bp0 vj) 1sz;
    let off1 = SZ.sub (SZ.sub bp1 vj) 1sz;
    let off2 = SZ.sub (SZ.sub bp2 vj) 1sz;
    let off3 = SZ.sub (SZ.sub bp3 vj) 1sz;
    let vd0 = V.v8_load data off0;
    let n0 = v8_mac_lane coeffs (hide (U32.v lp_quantization)) d (hide (SZ.v vi))  (hide (SZ.v vj)) s0 vc vd0;
    let vd1 = V.v8_load data off1;
    let n1 = v8_mac_lane coeffs (hide (U32.v lp_quantization)) d (hide (SZ.v vi1)) (hide (SZ.v vj)) s1 vc vd1;
    let vd2 = V.v8_load data off2;
    let n2 = v8_mac_lane coeffs (hide (U32.v lp_quantization)) d (hide (SZ.v vi2)) (hide (SZ.v vj)) s2 vc vd2;
    let vd3 = V.v8_load data off3;
    let n3 = v8_mac_lane coeffs (hide (U32.v lp_quantization)) d (hide (SZ.v vi3)) (hide (SZ.v vj)) s3 vc vd3;
    vsum0 := n0;
    vsum1 := n1;
    vsum2 := n2;
    vsum3 := n3;
    j := SZ.add vj 1sz;
  };

  let f0 = !vsum0; let f1 = !vsum1; let f2 = !vsum2; let f3 = !vsum3;
  simd_finish_store_8 data lp_quantization residual vi  bp0 f0 #p_d #coeffs #d;
  simd_finish_store_8 data lp_quantization residual vi1 bp1 f1 #p_d #coeffs #d;
  simd_finish_store_8 data lp_quantization residual vi2 bp2 f2 #p_d #coeffs #d;
  simd_finish_store_8 data lp_quantization residual vi3 bp3 f3 #p_d #coeffs #d;
}

fn simd_compute_8_step
  (data: A.array I32.t)
  (qlp_coeff: A.array I32.t)
  (order: U32.t{1 <= U32.v order /\ U32.v order <= 32})
  (lp_quantization: U32.t{U32.v lp_quantization < 32})
  (residual: A.array I32.t)
  (vi: SZ.t)
  (#p_d #p_c: perm)
  (#coeffs: erased (Seq.seq I32.t){Seq.length coeffs == U32.v order})
  (#d: erased (Seq.seq I32.t){
    Seq.length d >= U32.v order + SZ.v vi + 8 /\
    lpc_residual32_safe coeffs (U32.v lp_quantization) d /\
    (forall (k: nat). k < Seq.length d - U32.v order ==>
      Int.fits (S.lpc_dot (seq_i32_to_int coeffs) (seq_i32_to_int d) (U32.v order + k) (U32.v order)) 32)
  })
  (#r_in: erased (Seq.seq I32.t){Seq.length r_in == Seq.length d - U32.v order})
requires
  A.pts_to data #p_d d **
  A.pts_to qlp_coeff #p_c coeffs **
  A.pts_to residual r_in **
  pure (
    SZ.fits (U32.v order + SZ.v vi + 8) /\
    (forall (k: nat). k < SZ.v vi ==>
      I32.v (Seq.index r_in k) ==
        Seq.index (S.spec_lpc_residual32 (seq_i32_to_int coeffs) (U32.v lp_quantization) (seq_i32_to_int d)) k)
  )
ensures exists* r_out.
  A.pts_to data #p_d d **
  A.pts_to qlp_coeff #p_c coeffs **
  A.pts_to residual r_out **
  pure (
    Seq.length r_out == Seq.length r_in /\
    (forall (k: nat). k < SZ.v vi + 8 ==>
      I32.v (Seq.index r_out k) ==
        Seq.index (S.spec_lpc_residual32 (seq_i32_to_int coeffs) (U32.v lp_quantization) (seq_i32_to_int d)) k)
  )
{
  let ord = SZ.uint32_to_sizet order;
  let bp = SZ.add ord vi;
  let z = V.v8_zero ();
  lemma_simd_lane_init coeffs d (SZ.v vi) z;
  let mut vsum = z;
  let mut j = 0sz;

  while (SZ.lt !j ord)
    invariant live j
    invariant live vsum
    invariant A.pts_to data #p_d d
    invariant A.pts_to qlp_coeff #p_c coeffs
    invariant pure (
      SZ.v !j <= U32.v order /\
      simd_lane_inv coeffs d (SZ.v vi) (SZ.v !j) !vsum
    )
    decreases (U32.v order - SZ.v !j)
  {
    let vj = !j;
    let s = !vsum;
    let c = qlp_coeff.(vj);
    let vc = V.v8_splat c;
    let off = SZ.sub (SZ.sub bp vj) 1sz;
    let vd = V.v8_load data off;
    let n = v8_mac_lane coeffs (hide (U32.v lp_quantization)) d (hide (SZ.v vi)) (hide (SZ.v vj)) s vc vd;
    vsum := n;
    j := SZ.add vj 1sz;
  };

  let f = !vsum;
  simd_finish_store_8 data lp_quantization residual vi bp f #p_d #coeffs #d;
}

[@@"opaque_to_smt"]
let simd_coeff_splat
  (coeffs: Seq.seq I32.t)
  (j: nat{j < Seq.length coeffs})
  (vc: V.vec8_i32)
  : prop =
  forall (l: nat). l < 8 ==> Seq.index (V.v8 vc) l == Seq.index coeffs j

#push-options "--fuel 0 --ifuel 0 --z3rlimit 15"
inline_for_extraction
let v8_splat_coeff
  (coeffs: erased (Seq.seq I32.t))
  (j: erased nat{reveal j < Seq.length coeffs})
  (c: I32.t{c == Seq.index coeffs j})
  : Tot (vc:V.vec8_i32{simd_coeff_splat coeffs j vc}) =
  let vc = V.v8_splat c in
  reveal_opaque (`%simd_coeff_splat) (simd_coeff_splat coeffs j vc);
  vc
#pop-options

#push-options "--z3rlimit 20 --fuel 0 --ifuel 0"
fn simd_tap_load_mac
  (data: A.array I32.t)
  (off: SZ.t)
  (s: V.vec8_i32)
  (vc: V.vec8_i32)
  (#p_d: perm)
  (#coeffs: erased (Seq.seq I32.t){1 <= Seq.length coeffs /\ Seq.length coeffs <= 32})
  (#shift: erased nat{reveal shift < 32})
  (#d: erased (Seq.seq I32.t){Seq.length d >= Seq.length coeffs})
  (#vi: erased nat{reveal vi + 8 <= Seq.length d - Seq.length coeffs})
  (#vj: erased nat{reveal vj < Seq.length coeffs})
requires
  A.pts_to data #p_d d **
  pure (
    SZ.v off == Seq.length coeffs + reveal vi - reveal vj - 1 /\
    lpc_residual32_safe coeffs shift d /\
    simd_lane_inv coeffs d vi vj s /\
    simd_coeff_splat coeffs vj vc
  )
returns r: V.vec8_i32
ensures
  A.pts_to data #p_d d **
  pure (simd_lane_inv coeffs d vi (reveal vj + 1) r)
{
  reveal_opaque (`%simd_coeff_splat) (simd_coeff_splat coeffs vj vc);
  let vd = V.v8_load data off;
  v8_mac_lane coeffs shift d vi vj s vc vd
}

fn simd_tail_8_and_scalar
  (data: A.array I32.t)
  (data_len: SZ.t)
  (qlp_coeff: A.array I32.t)
  (order: U32.t{1 <= U32.v order /\ U32.v order <= 32})
  (lp_quantization: U32.t{U32.v lp_quantization < 32})
  (residual: A.array I32.t)
  (start_i: SZ.t)
  (#p_d #p_c: perm)
  (#coeffs: erased (Seq.seq I32.t){Seq.length coeffs == U32.v order})
  (#d: erased (Seq.seq I32.t){
    Seq.length d == U32.v order + SZ.v data_len /\
    lpc_residual32_safe coeffs (U32.v lp_quantization) d /\
    (forall (k: nat). k < SZ.v data_len ==>
      Int.fits (S.lpc_dot (seq_i32_to_int coeffs) (seq_i32_to_int d) (U32.v order + k) (U32.v order)) 32)
  })
  (#r_in: erased (Seq.seq I32.t){Seq.length r_in == SZ.v data_len})
requires
  A.pts_to data #p_d d **
  A.pts_to qlp_coeff #p_c coeffs **
  A.pts_to residual r_in **
  pure (
    SZ.fits (U32.v order + SZ.v data_len) /\
    SZ.v start_i <= SZ.v data_len /\
    (forall (k: nat). k < SZ.v start_i ==>
      I32.v (Seq.index r_in k) ==
        Seq.index (S.spec_lpc_residual32 (seq_i32_to_int coeffs) (U32.v lp_quantization) (seq_i32_to_int d)) k)
  )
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
  let mut i = start_i;
  let vec_limit = if SZ.gte data_len 8sz then SZ.sub data_len 7sz else 0sz;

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
    simd_compute_8_step data qlp_coeff order lp_quantization residual vi;
    i := SZ.add vi 8sz;
  };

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

fn simd_residual_order12
  (data: A.array I32.t)
  (data_len: SZ.t)
  (qlp_coeff: A.array I32.t)
  (lp_quantization: U32.t{U32.v lp_quantization < 32})
  (residual: A.array I32.t)
  (#p_d #p_c: perm)
  (#coeffs: erased (Seq.seq I32.t){Seq.length coeffs == 12})
  (#d: erased (Seq.seq I32.t){
    Seq.length d == 12 + SZ.v data_len /\
    lpc_residual32_safe coeffs (U32.v lp_quantization) d /\
    (forall (k: nat). k < SZ.v data_len ==>
      Int.fits (S.lpc_dot (seq_i32_to_int coeffs) (seq_i32_to_int d) (12 + k) 12) 32)
  })
  (#r0: erased (Seq.seq I32.t){Seq.length r0 == SZ.v data_len})
requires
  A.pts_to data #p_d d **
  A.pts_to qlp_coeff #p_c coeffs **
  A.pts_to residual r0 **
  pure (SZ.fits (12 + SZ.v data_len))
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
  let q0  = v8_splat_coeff coeffs (hide 0)  (qlp_coeff.(0sz));
  let q1  = v8_splat_coeff coeffs (hide 1)  (qlp_coeff.(1sz));
  let q2  = v8_splat_coeff coeffs (hide 2)  (qlp_coeff.(2sz));
  let q3  = v8_splat_coeff coeffs (hide 3)  (qlp_coeff.(3sz));
  let q4  = v8_splat_coeff coeffs (hide 4)  (qlp_coeff.(4sz));
  let q5  = v8_splat_coeff coeffs (hide 5)  (qlp_coeff.(5sz));
  let q6  = v8_splat_coeff coeffs (hide 6)  (qlp_coeff.(6sz));
  let q7  = v8_splat_coeff coeffs (hide 7)  (qlp_coeff.(7sz));
  let q8  = v8_splat_coeff coeffs (hide 8)  (qlp_coeff.(8sz));
  let q9  = v8_splat_coeff coeffs (hide 9)  (qlp_coeff.(9sz));
  let q10 = v8_splat_coeff coeffs (hide 10) (qlp_coeff.(10sz));
  let q11 = v8_splat_coeff coeffs (hide 11) (qlp_coeff.(11sz));

  let sh : erased nat = hide (U32.v lp_quantization <: nat);
  let mut i = 0sz;
  let vec8_limit = if SZ.gte data_len 8sz then SZ.sub data_len 7sz else 0sz;

  while (SZ.lt !i vec8_limit)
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
    let g_vi : erased nat = hide (SZ.v vi <: nat);
    let z0 = V.v8_zero ();
    lemma_simd_lane_init coeffs d (SZ.v vi) z0;

    let s0 = simd_tap_load_mac data (SZ.add vi 11sz) z0 q0  #p_d #coeffs #sh #d #g_vi #(hide 0);
    let s0 = simd_tap_load_mac data (SZ.add vi 10sz) s0 q1  #p_d #coeffs #sh #d #g_vi #(hide 1);
    let s0 = simd_tap_load_mac data (SZ.add vi 9sz)  s0 q2  #p_d #coeffs #sh #d #g_vi #(hide 2);
    let s0 = simd_tap_load_mac data (SZ.add vi 8sz)  s0 q3  #p_d #coeffs #sh #d #g_vi #(hide 3);
    let s0 = simd_tap_load_mac data (SZ.add vi 7sz)  s0 q4  #p_d #coeffs #sh #d #g_vi #(hide 4);
    let s0 = simd_tap_load_mac data (SZ.add vi 6sz)  s0 q5  #p_d #coeffs #sh #d #g_vi #(hide 5);
    let s0 = simd_tap_load_mac data (SZ.add vi 5sz)  s0 q6  #p_d #coeffs #sh #d #g_vi #(hide 6);
    let s0 = simd_tap_load_mac data (SZ.add vi 4sz)  s0 q7  #p_d #coeffs #sh #d #g_vi #(hide 7);
    let s0 = simd_tap_load_mac data (SZ.add vi 3sz)  s0 q8  #p_d #coeffs #sh #d #g_vi #(hide 8);
    let s0 = simd_tap_load_mac data (SZ.add vi 2sz)  s0 q9  #p_d #coeffs #sh #d #g_vi #(hide 9);
    let s0 = simd_tap_load_mac data (SZ.add vi 1sz)  s0 q10 #p_d #coeffs #sh #d #g_vi #(hide 10);
    let s0 = simd_tap_load_mac data vi               s0 q11 #p_d #coeffs #sh #d #g_vi #(hide 11);

    simd_finish_store_8 data lp_quantization residual vi (SZ.add 12sz vi) s0 #p_d #coeffs #d;
    i := SZ.add vi 8sz;
  };

  let cur_i = !i;
  simd_tail_8_and_scalar data data_len qlp_coeff 12ul lp_quantization residual cur_i;
}

fn simd_residual_generic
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
  let mut i = 0sz;
  let vec32_limit = if SZ.gte data_len 32sz then SZ.sub data_len 31sz else 0sz;

  while (SZ.lt !i vec32_limit)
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
    simd_compute_32_step data qlp_coeff order lp_quantization residual vi;
    i := SZ.add vi 32sz;
  };

  let cur_i = !i;
  simd_tail_8_and_scalar data data_len qlp_coeff order lp_quantization residual cur_i;
}

(**
 * Formally verified AVX2 SIMD FLAC LPC Residual Computation (RFC 9639 §9.2.3).
 *
 * Dispatches to:
 *   - order=12: 8-sample AVX2 loop with q0..q11 preloaded in 12 YMM registers (zero spills, zero inner loop)
 *   - generic orders 1..32: 32-sample 4x-unrolled AVX2 loop + 8-sample cleanup + scalar tail
 *
 * THEOREM PROVED BY F* + PULSE:
 *   The SIMD implementation produces a sequence BIT-IDENTICAL to the pure scalar
 *   RFC 9639 specification `Flac.Spec.spec_lpc_residual32`, with ZERO out-of-bounds
 *   accesses and ZERO signed 32-bit integer overflows.
 *)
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
  if (order = 12ul) {
    simd_residual_order12 data data_len qlp_coeff lp_quantization residual;
  } else {
    simd_residual_generic data data_len qlp_coeff order lp_quantization residual;
  }
}
#pop-options
#pop-options

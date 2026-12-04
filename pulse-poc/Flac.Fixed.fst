module Flac.Fixed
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

let fixed_results_fit32
  (order: S.fixed_order)
  (warmup: Seq.seq int{Seq.length warmup == order})
  (res: Seq.seq int)
  : prop =
  let full = S.spec_fixed_restore order warmup res in
  forall (k: nat). k < Seq.length full ==> Int.fits (Seq.index full k) 32

let rec lemma_fixed_restore_prefix_agrees
  (order: S.fixed_order)
  (warmup: Seq.seq int{Seq.length warmup == order})
  (res: Seq.seq int)
  (step1 step2: nat)
  (k: nat)
  : Lemma
    (requires step1 <= step2 /\ step2 <= Seq.length res /\ k < order + step1)
    (ensures
      Seq.index (S.spec_fixed_restore_prefix order warmup res step1) k ==
      Seq.index (S.spec_fixed_restore_prefix order warmup res step2) k)
    (decreases step2 - step1) =
  if step1 = step2 then ()
  else lemma_fixed_restore_prefix_agrees order warmup res step1 (step2 - 1) k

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

let fixed_step_inv
  (order: S.fixed_order)
  (d0: Seq.seq I32.t)
  (res: Seq.seq I32.t)
  (cur: Seq.seq I32.t)
  (i: nat)
  : prop =
  Seq.length d0 == order + Seq.length res /\
  Seq.length cur == Seq.length d0 /\
  i <= Seq.length res /\
  (let warmup = seq_i32_to_int (Seq.slice d0 0 order) in
   let rint = seq_i32_to_int res in
   let pref = S.spec_fixed_restore_prefix order warmup rint i in
   forall (k: nat). k < order + i ==> I32.v (Seq.index cur k) == Seq.index pref k)

let lemma_fixed_step_advance
  (order: S.fixed_order)
  (d0 res cur: Seq.seq I32.t)
  (i: nat)
  (v_out: I32.t)
  : Lemma
    (requires
      fixed_step_inv order d0 res cur i /\
      i < Seq.length res /\
      I32.v v_out == I32.v (Seq.index res i) + S.fixed_predict order (seq_i32_to_int cur) (order + i))
    (ensures
      fixed_step_inv order d0 res (Seq.upd cur (order + i) v_out) (i + 1)) =
  let warmup = seq_i32_to_int (Seq.slice d0 0 order) in
  let rint = seq_i32_to_int res in
  let prev = S.spec_fixed_restore_prefix order warmup rint i in
  let next = S.spec_fixed_restore_prefix order warmup rint (i + 1) in
  S.lemma_fixed_predict_prefix order (seq_i32_to_int cur) prev (order + i);
  assert (I32.v v_out == Seq.index next (order + i));
  let cur' = Seq.upd cur (order + i) v_out in
  assert (forall (k: nat). k < order + i ==> I32.v (Seq.index cur' k) == Seq.index prev k);
  assert (forall (k: nat). k < order + i ==> Seq.index next k == Seq.index prev k);
  assert (forall (k: nat). k < order + (i + 1) ==> I32.v (Seq.index cur' k) == Seq.index next k)

let lemma_fixed_next_fits32
  (order: S.fixed_order)
  (d0 res cur: Seq.seq I32.t)
  (i: nat)
  : Lemma
    (requires
      fixed_step_inv order d0 res cur i /\
      i < Seq.length res /\
      fixed_results_fit32 order (seq_i32_to_int (Seq.slice d0 0 order)) (seq_i32_to_int res))
    (ensures
      Int.fits (I32.v (Seq.index res i) + S.fixed_predict order (seq_i32_to_int cur) (order + i)) 32) =
  let warmup = seq_i32_to_int (Seq.slice d0 0 order) in
  let rint = seq_i32_to_int res in
  let prev = S.spec_fixed_restore_prefix order warmup rint i in
  let next = S.spec_fixed_restore_prefix order warmup rint (i + 1) in
  S.lemma_fixed_predict_prefix order (seq_i32_to_int cur) prev (order + i);
  lemma_fixed_restore_prefix_agrees order warmup rint (i + 1) (Seq.length res) (order + i);
  assert (Seq.index next (order + i) == Seq.index (S.spec_fixed_restore order warmup rint) (order + i))

(**
 * Formally verified FLAC Fixed Predictor Signal Restoration (orders 0..4).
 * Uses 64-bit intermediate arithmetic (like FLAC__fixed_restore_signal_wide)
 * so signed overflow UB is mathematically impossible.
 *
 * Layout:
 *   residual[0 .. data_len-1]
 *   data[0 .. order-1]            = warmup samples (preserved)
 *   data[order .. order+data_len-1] = restored output samples
 *)
let lemma_fixed_inv_done
  (order: S.fixed_order)
  (d0 res cur: Seq.seq I32.t)
  : Lemma
    (requires fixed_step_inv order d0 res cur (Seq.length res))
    (ensures
      Seq.length cur == Seq.length d0 /\
      seq_i32_to_int cur `Seq.equal`
        S.spec_fixed_restore order (seq_i32_to_int (Seq.slice d0 0 order)) (seq_i32_to_int res)) =
  ()

#push-options "--z3rlimit 20 --fuel 1 --ifuel 1"
fn fixed_restore_signal_wide
  (residual: A.array I32.t)
  (data_len: SZ.t)
  (order: U32.t{U32.v order <= 4})
  (data: A.array I32.t)
  (#p_r: perm)
  (#res: erased (Seq.seq I32.t){Seq.length res == SZ.v data_len})
  (#d0: erased (Seq.seq I32.t){Seq.length d0 == U32.v order + SZ.v data_len})
requires
  A.pts_to residual #p_r res **
  A.pts_to data d0 **
  pure (
    SZ.fits (U32.v order + SZ.v data_len) /\
    fixed_results_fit32 (U32.v order) (seq_i32_to_int (Seq.slice d0 0 (U32.v order))) (seq_i32_to_int res)
  )
ensures exists* d'.
  A.pts_to residual #p_r res **
  A.pts_to data d' **
  pure (
    Seq.length d' == Seq.length d0 /\
    seq_i32_to_int d' `Seq.equal`
      S.spec_fixed_restore (U32.v order) (seq_i32_to_int (Seq.slice d0 0 (U32.v order))) (seq_i32_to_int res)
  )
{
  let ord = SZ.uint32_to_sizet order;
  let mut i = 0sz;
  if (order = 0ul) {
    while (SZ.lt !i data_len)
      invariant live i
      invariant live data
      invariant A.pts_to residual #p_r res
      invariant pure (fixed_step_inv 0 d0 res (value_of data) (SZ.v !i))
      decreases (SZ.v data_len - SZ.v !i)
    {
      let vi = !i;
      with cur. assert (A.pts_to data cur);
      let r = residual.(vi);
      lemma_fixed_step_advance 0 d0 res cur (SZ.v vi) r;
      data.(vi) <- r;
      i := SZ.add vi 1sz;
    };
    with d'. assert (A.pts_to data d');
    lemma_fixed_inv_done 0 d0 res d';
  } else if (order = 1ul) {
    while (SZ.lt !i data_len)
      invariant live i
      invariant live data
      invariant A.pts_to residual #p_r res
      invariant pure (fixed_step_inv 1 d0 res (value_of data) (SZ.v !i))
      decreases (SZ.v data_len - SZ.v !i)
    {
      let vi = !i;
      let idx = SZ.add ord vi;
      with cur. assert (A.pts_to data cur);
      lemma_fixed_next_fits32 1 d0 res cur (SZ.v vi);
      let r = Cast.int32_to_int64 (residual.(vi));
      let d1 = Cast.int32_to_int64 (data.(SZ.sub idx 1sz));
      let s64 = I64.add r d1;
      let out = i64_to_i32_safe s64;
      lemma_fixed_step_advance 1 d0 res cur (SZ.v vi) out;
      data.(idx) <- out;
      i := SZ.add vi 1sz;
    };
    with d'. assert (A.pts_to data d');
    lemma_fixed_inv_done 1 d0 res d';
  } else if (order = 2ul) {
    while (SZ.lt !i data_len)
      invariant live i
      invariant live data
      invariant A.pts_to residual #p_r res
      invariant pure (fixed_step_inv 2 d0 res (value_of data) (SZ.v !i))
      decreases (SZ.v data_len - SZ.v !i)
    {
      let vi = !i;
      let idx = SZ.add ord vi;
      with cur. assert (A.pts_to data cur);
      lemma_fixed_next_fits32 2 d0 res cur (SZ.v vi);
      let r = Cast.int32_to_int64 (residual.(vi));
      let d1 = Cast.int32_to_int64 (data.(SZ.sub idx 1sz));
      let d2 = Cast.int32_to_int64 (data.(SZ.sub idx 2sz));
      let pred = I64.sub (I64.mul 2L d1) d2;
      let s64 = I64.add r pred;
      let out = i64_to_i32_safe s64;
      lemma_fixed_step_advance 2 d0 res cur (SZ.v vi) out;
      data.(idx) <- out;
      i := SZ.add vi 1sz;
    };
    with d'. assert (A.pts_to data d');
    lemma_fixed_inv_done 2 d0 res d';
  } else if (order = 3ul) {
    while (SZ.lt !i data_len)
      invariant live i
      invariant live data
      invariant A.pts_to residual #p_r res
      invariant pure (fixed_step_inv 3 d0 res (value_of data) (SZ.v !i))
      decreases (SZ.v data_len - SZ.v !i)
    {
      let vi = !i;
      let idx = SZ.add ord vi;
      with cur. assert (A.pts_to data cur);
      lemma_fixed_next_fits32 3 d0 res cur (SZ.v vi);
      let r = Cast.int32_to_int64 (residual.(vi));
      let d1 = Cast.int32_to_int64 (data.(SZ.sub idx 1sz));
      let d2 = Cast.int32_to_int64 (data.(SZ.sub idx 2sz));
      let d3 = Cast.int32_to_int64 (data.(SZ.sub idx 3sz));
      let pred = I64.add (I64.sub (I64.mul 3L d1) (I64.mul 3L d2)) d3;
      let s64 = I64.add r pred;
      let out = i64_to_i32_safe s64;
      lemma_fixed_step_advance 3 d0 res cur (SZ.v vi) out;
      data.(idx) <- out;
      i := SZ.add vi 1sz;
    };
    with d'. assert (A.pts_to data d');
    lemma_fixed_inv_done 3 d0 res d';
  } else {
    while (SZ.lt !i data_len)
      invariant live i
      invariant live data
      invariant A.pts_to residual #p_r res
      invariant pure (fixed_step_inv 4 d0 res (value_of data) (SZ.v !i))
      decreases (SZ.v data_len - SZ.v !i)
    {
      let vi = !i;
      let idx = SZ.add ord vi;
      with cur. assert (A.pts_to data cur);
      lemma_fixed_next_fits32 4 d0 res cur (SZ.v vi);
      let r = Cast.int32_to_int64 (residual.(vi));
      let d1 = Cast.int32_to_int64 (data.(SZ.sub idx 1sz));
      let d2 = Cast.int32_to_int64 (data.(SZ.sub idx 2sz));
      let d3 = Cast.int32_to_int64 (data.(SZ.sub idx 3sz));
      let d4 = Cast.int32_to_int64 (data.(SZ.sub idx 4sz));
      let pred = I64.sub (I64.add (I64.sub (I64.mul 4L d1) (I64.mul 6L d2)) (I64.mul 4L d3)) d4;
      let s64 = I64.add r pred;
      let out = i64_to_i32_safe s64;
      lemma_fixed_step_advance 4 d0 res cur (SZ.v vi) out;
      data.(idx) <- out;
      i := SZ.add vi 1sz;
    };
    with d'. assert (A.pts_to data d');
    lemma_fixed_inv_done 4 d0 res d';
  };
}
#pop-options

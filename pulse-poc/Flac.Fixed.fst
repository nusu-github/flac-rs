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

[@@"opaque_to_smt"]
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

let lemma_fixed_inv_init
  (order: S.fixed_order)
  (d0 res: Seq.seq I32.t)
  : Lemma
    (requires Seq.length d0 == order + Seq.length res)
    (ensures fixed_step_inv order d0 res d0 0) =
  reveal_opaque (`%fixed_step_inv) (fixed_step_inv order d0 res d0 0)

let lemma_fixed_step_advance
  (order: S.fixed_order)
  (d0 res cur: Seq.seq I32.t)
  (i: nat)
  (v_out: I32.t)
  : Lemma
    (requires
      Seq.length d0 == order + Seq.length res /\
      Seq.length cur == Seq.length d0 /\
      fixed_step_inv order d0 res cur i /\
      i < Seq.length res /\
      I32.v v_out == I32.v (Seq.index res i) + S.fixed_predict order (seq_i32_to_int cur) (order + i))
    (ensures
      fixed_step_inv order d0 res (Seq.upd cur (order + i) v_out) (i + 1)) =
  reveal_opaque (`%fixed_step_inv) (fixed_step_inv order d0 res cur i);
  let warmup = seq_i32_to_int (Seq.slice d0 0 order) in
  let rint = seq_i32_to_int res in
  let prev = S.spec_fixed_restore_prefix order warmup rint i in
  let next = S.spec_fixed_restore_prefix order warmup rint (i + 1) in
  S.lemma_fixed_predict_prefix order (seq_i32_to_int cur) prev (order + i);
  assert (I32.v v_out == Seq.index next (order + i));
  let cur' = Seq.upd cur (order + i) v_out in
  assert (forall (k: nat). k < order + i ==> I32.v (Seq.index cur' k) == Seq.index prev k);
  assert (forall (k: nat). k < order + i ==> Seq.index next k == Seq.index prev k);
  assert (forall (k: nat). k < order + (i + 1) ==> I32.v (Seq.index cur' k) == Seq.index next k);
  reveal_opaque (`%fixed_step_inv) (fixed_step_inv order d0 res cur' (i + 1))

let lemma_fixed_next_fits32
  (order: S.fixed_order)
  (d0 res cur: Seq.seq I32.t)
  (i: nat)
  : Lemma
    (requires
      Seq.length d0 == order + Seq.length res /\
      Seq.length cur == Seq.length d0 /\
      fixed_step_inv order d0 res cur i /\
      i < Seq.length res /\
      fixed_results_fit32 order (seq_i32_to_int (Seq.slice d0 0 order)) (seq_i32_to_int res))
    (ensures
      Int.fits (I32.v (Seq.index res i) + S.fixed_predict order (seq_i32_to_int cur) (order + i)) 32) =
  reveal_opaque (`%fixed_step_inv) (fixed_step_inv order d0 res cur i);
  let warmup = seq_i32_to_int (Seq.slice d0 0 order) in
  let rint = seq_i32_to_int res in
  let prev = S.spec_fixed_restore_prefix order warmup rint i in
  let next = S.spec_fixed_restore_prefix order warmup rint (i + 1) in
  S.lemma_fixed_predict_prefix order (seq_i32_to_int cur) prev (order + i);
  lemma_fixed_restore_prefix_agrees order warmup rint (i + 1) (Seq.length res) (order + i);
  assert (Seq.index next (order + i) == Seq.index (S.spec_fixed_restore order warmup rint) (order + i))

let lemma_fixed_predict_eval
  (order: S.fixed_order)
  (cur: Seq.seq I32.t)
  (i: nat{order + i <= Seq.length cur})
  : Lemma (
      S.fixed_predict order (seq_i32_to_int cur) (order + i) ==
      (match order with
       | 0 -> 0
       | 1 -> I32.v (Seq.index cur i)
       | 2 -> 2 * I32.v (Seq.index cur (i + 1)) - I32.v (Seq.index cur i)
       | 3 -> 3 * I32.v (Seq.index cur (i + 2)) - 3 * I32.v (Seq.index cur (i + 1)) + I32.v (Seq.index cur i)
       | 4 -> 4 * I32.v (Seq.index cur (i + 3)) - 6 * I32.v (Seq.index cur (i + 2))
              + 4 * I32.v (Seq.index cur (i + 1)) - I32.v (Seq.index cur i))) =
  ()

let lemma_fixed_inv_done
  (order: S.fixed_order)
  (d0 res cur: Seq.seq I32.t)
  : Lemma
    (requires
      Seq.length d0 == order + Seq.length res /\
      fixed_step_inv order d0 res cur (Seq.length res))
    (ensures
      Seq.length cur == Seq.length d0 /\
      seq_i32_to_int cur `Seq.equal`
        S.spec_fixed_restore order (seq_i32_to_int (Seq.slice d0 0 order)) (seq_i32_to_int res)) =
  reveal_opaque (`%fixed_step_inv) (fixed_step_inv order d0 res cur (Seq.length res))

#push-options "--z3rlimit 20 --fuel 0 --ifuel 0"
fn fixed_restore_order0
  (residual: A.array I32.t) (data_len: SZ.t) (data: A.array I32.t)
  (#p_r: perm)
  (#res: erased (Seq.seq I32.t){Seq.length res == SZ.v data_len})
  (#d0: erased (Seq.seq I32.t){Seq.length d0 == SZ.v data_len})
requires
  A.pts_to residual #p_r res ** A.pts_to data d0
ensures exists* d'.
  A.pts_to residual #p_r res ** A.pts_to data d' **
  pure (fixed_step_inv 0 d0 res d' (SZ.v data_len))
{
  lemma_fixed_inv_init 0 d0 res;
  let mut i = 0sz;
  while (SZ.lt !i data_len)
    invariant live i invariant live data invariant A.pts_to residual #p_r res
    invariant pure (
      SZ.v !i <= SZ.v data_len /\
      Seq.length (value_of data) == SZ.v data_len /\
      fixed_step_inv 0 d0 res (value_of data) (SZ.v !i)
    )
    decreases (SZ.v data_len - SZ.v !i)
  {
    let vi = !i;
    with cur. assert (A.pts_to data cur);
    let r = residual.(vi);
    lemma_fixed_predict_eval 0 cur (SZ.v vi);
    lemma_fixed_step_advance 0 d0 res cur (SZ.v vi) r;
    data.(vi) <- r;
    i := SZ.add vi 1sz;
  };
}

fn fixed_restore_order1
  (residual: A.array I32.t) (data_len: SZ.t) (data: A.array I32.t)
  (#p_r: perm)
  (#res: erased (Seq.seq I32.t){Seq.length res == SZ.v data_len})
  (#d0: erased (Seq.seq I32.t){Seq.length d0 == 1 + SZ.v data_len})
requires
  A.pts_to residual #p_r res ** A.pts_to data d0 **
  pure (SZ.fits (1 + SZ.v data_len) /\
        fixed_results_fit32 1 (seq_i32_to_int (Seq.slice d0 0 1)) (seq_i32_to_int res))
ensures exists* d'.
  A.pts_to residual #p_r res ** A.pts_to data d' **
  pure (fixed_step_inv 1 d0 res d' (SZ.v data_len))
{
  assert_norm (pow2 31 == 2147483648);
  assert_norm (pow2 63 == 9223372036854775808);
  lemma_fixed_inv_init 1 d0 res;
  let mut s0 = Cast.int32_to_int64 (data.(0sz));
  let mut i = 0sz;
  while (SZ.lt !i data_len)
    invariant live i invariant live s0 invariant live data invariant A.pts_to residual #p_r res
    invariant pure (
      SZ.v !i <= SZ.v data_len /\
      Seq.length (value_of data) == 1 + SZ.v data_len /\
      fixed_step_inv 1 d0 res (value_of data) (SZ.v !i) /\
      I64.v !s0 == I32.v (Seq.index (value_of data) (SZ.v !i))
    )
    decreases (SZ.v data_len - SZ.v !i)
  {
    let vi = !i;
    let idx = SZ.add 1sz vi;
    with cur. assert (A.pts_to data cur);
    lemma_fixed_predict_eval 1 cur (SZ.v vi);
    lemma_fixed_next_fits32 1 d0 res cur (SZ.v vi);
    let r = Cast.int32_to_int64 (residual.(vi));
    let n0 = I64.add !s0 r;
    let out = i64_to_i32_safe n0;
    lemma_fixed_step_advance 1 d0 res cur (SZ.v vi) out;
    data.(idx) <- out;
    s0 := n0;
    i := SZ.add vi 1sz;
  };
}

fn fixed_restore_order2
  (residual: A.array I32.t) (data_len: SZ.t) (data: A.array I32.t)
  (#p_r: perm)
  (#res: erased (Seq.seq I32.t){Seq.length res == SZ.v data_len})
  (#d0: erased (Seq.seq I32.t){Seq.length d0 == 2 + SZ.v data_len})
requires
  A.pts_to residual #p_r res ** A.pts_to data d0 **
  pure (SZ.fits (2 + SZ.v data_len) /\
        fixed_results_fit32 2 (seq_i32_to_int (Seq.slice d0 0 2)) (seq_i32_to_int res))
ensures exists* d'.
  A.pts_to residual #p_r res ** A.pts_to data d' **
  pure (fixed_step_inv 2 d0 res d' (SZ.v data_len))
{
  assert_norm (pow2 31 == 2147483648);
  assert_norm (pow2 63 == 9223372036854775808);
  lemma_fixed_inv_init 2 d0 res;
  let w0 = Cast.int32_to_int64 (data.(0sz));
  let w1 = Cast.int32_to_int64 (data.(1sz));
  let mut s0 = w1;
  let mut s1 = I64.sub w1 w0;
  let mut i = 0sz;
  while (SZ.lt !i data_len)
    invariant live i invariant live s0 invariant live s1 invariant live data invariant A.pts_to residual #p_r res
    invariant pure (
      SZ.v !i <= SZ.v data_len /\
      Seq.length (value_of data) == 2 + SZ.v data_len /\
      fixed_step_inv 2 d0 res (value_of data) (SZ.v !i) /\
      I64.v !s0 == I32.v (Seq.index (value_of data) (SZ.v !i + 1)) /\
      I64.v !s1 == I32.v (Seq.index (value_of data) (SZ.v !i + 1)) - I32.v (Seq.index (value_of data) (SZ.v !i))
    )
    decreases (SZ.v data_len - SZ.v !i)
  {
    let vi = !i;
    let idx = SZ.add 2sz vi;
    with cur. assert (A.pts_to data cur);
    lemma_fixed_predict_eval 2 cur (SZ.v vi);
    lemma_fixed_next_fits32 2 d0 res cur (SZ.v vi);
    let r = Cast.int32_to_int64 (residual.(vi));
    let n1 = I64.add !s1 r;
    let n0 = I64.add !s0 n1;
    let out = i64_to_i32_safe n0;
    lemma_fixed_step_advance 2 d0 res cur (SZ.v vi) out;
    data.(idx) <- out;
    s1 := n1;
    s0 := n0;
    i := SZ.add vi 1sz;
  };
}

fn fixed_restore_order3
  (residual: A.array I32.t) (data_len: SZ.t) (data: A.array I32.t)
  (#p_r: perm)
  (#res: erased (Seq.seq I32.t){Seq.length res == SZ.v data_len})
  (#d0: erased (Seq.seq I32.t){Seq.length d0 == 3 + SZ.v data_len})
requires
  A.pts_to residual #p_r res ** A.pts_to data d0 **
  pure (SZ.fits (3 + SZ.v data_len) /\
        fixed_results_fit32 3 (seq_i32_to_int (Seq.slice d0 0 3)) (seq_i32_to_int res))
ensures exists* d'.
  A.pts_to residual #p_r res ** A.pts_to data d' **
  pure (fixed_step_inv 3 d0 res d' (SZ.v data_len))
{
  assert_norm (pow2 31 == 2147483648);
  assert_norm (pow2 63 == 9223372036854775808);
  lemma_fixed_inv_init 3 d0 res;
  let w0 = Cast.int32_to_int64 (data.(0sz));
  let w1 = Cast.int32_to_int64 (data.(1sz));
  let w2 = Cast.int32_to_int64 (data.(2sz));
  let d10 = I64.sub w1 w0;
  let d21 = I64.sub w2 w1;
  let mut s0 = w2;
  let mut s1 = d21;
  let mut s2 = I64.sub d21 d10;
  let mut i = 0sz;
  while (SZ.lt !i data_len)
    invariant live i invariant live s0 invariant live s1 invariant live s2
    invariant live data invariant A.pts_to residual #p_r res
    invariant pure (
      SZ.v !i <= SZ.v data_len /\
      Seq.length (value_of data) == 3 + SZ.v data_len /\
      fixed_step_inv 3 d0 res (value_of data) (SZ.v !i) /\
      I64.v !s0 == I32.v (Seq.index (value_of data) (SZ.v !i + 2)) /\
      I64.v !s1 == I32.v (Seq.index (value_of data) (SZ.v !i + 2)) - I32.v (Seq.index (value_of data) (SZ.v !i + 1)) /\
      I64.v !s2 == I32.v (Seq.index (value_of data) (SZ.v !i + 2)) - 2 * I32.v (Seq.index (value_of data) (SZ.v !i + 1))
                   + I32.v (Seq.index (value_of data) (SZ.v !i))
    )
    decreases (SZ.v data_len - SZ.v !i)
  {
    let vi = !i;
    let idx = SZ.add 3sz vi;
    with cur. assert (A.pts_to data cur);
    lemma_fixed_predict_eval 3 cur (SZ.v vi);
    lemma_fixed_next_fits32 3 d0 res cur (SZ.v vi);
    let r = Cast.int32_to_int64 (residual.(vi));
    let n2 = I64.add !s2 r;
    let n1 = I64.add !s1 n2;
    let n0 = I64.add !s0 n1;
    let out = i64_to_i32_safe n0;
    lemma_fixed_step_advance 3 d0 res cur (SZ.v vi) out;
    data.(idx) <- out;
    s2 := n2;
    s1 := n1;
    s0 := n0;
    i := SZ.add vi 1sz;
  };
}

fn fixed_restore_order4
  (residual: A.array I32.t) (data_len: SZ.t) (data: A.array I32.t)
  (#p_r: perm)
  (#res: erased (Seq.seq I32.t){Seq.length res == SZ.v data_len})
  (#d0: erased (Seq.seq I32.t){Seq.length d0 == 4 + SZ.v data_len})
requires
  A.pts_to residual #p_r res ** A.pts_to data d0 **
  pure (SZ.fits (4 + SZ.v data_len) /\
        fixed_results_fit32 4 (seq_i32_to_int (Seq.slice d0 0 4)) (seq_i32_to_int res))
ensures exists* d'.
  A.pts_to residual #p_r res ** A.pts_to data d' **
  pure (fixed_step_inv 4 d0 res d' (SZ.v data_len))
{
  assert_norm (pow2 31 == 2147483648);
  assert_norm (pow2 63 == 9223372036854775808);
  lemma_fixed_inv_init 4 d0 res;
  let w0 = Cast.int32_to_int64 (data.(0sz));
  let w1 = Cast.int32_to_int64 (data.(1sz));
  let w2 = Cast.int32_to_int64 (data.(2sz));
  let w3 = Cast.int32_to_int64 (data.(3sz));
  let d10 = I64.sub w1 w0;
  let d21 = I64.sub w2 w1;
  let d32 = I64.sub w3 w2;
  let dd1 = I64.sub d21 d10;
  let dd2 = I64.sub d32 d21;
  let mut s0 = w3;
  let mut s1 = d32;
  let mut s2 = dd2;
  let mut s3 = I64.sub dd2 dd1;
  let mut i = 0sz;
  while (SZ.lt !i data_len)
    invariant live i invariant live s0 invariant live s1 invariant live s2 invariant live s3
    invariant live data invariant A.pts_to residual #p_r res
    invariant pure (
      SZ.v !i <= SZ.v data_len /\
      Seq.length (value_of data) == 4 + SZ.v data_len /\
      fixed_step_inv 4 d0 res (value_of data) (SZ.v !i) /\
      I64.v !s0 == I32.v (Seq.index (value_of data) (SZ.v !i + 3)) /\
      I64.v !s1 == I32.v (Seq.index (value_of data) (SZ.v !i + 3)) - I32.v (Seq.index (value_of data) (SZ.v !i + 2)) /\
      I64.v !s2 == I32.v (Seq.index (value_of data) (SZ.v !i + 3)) - 2 * I32.v (Seq.index (value_of data) (SZ.v !i + 2))
                   + I32.v (Seq.index (value_of data) (SZ.v !i + 1)) /\
      I64.v !s3 == I32.v (Seq.index (value_of data) (SZ.v !i + 3)) - 3 * I32.v (Seq.index (value_of data) (SZ.v !i + 2))
                   + 3 * I32.v (Seq.index (value_of data) (SZ.v !i + 1)) - I32.v (Seq.index (value_of data) (SZ.v !i))
    )
    decreases (SZ.v data_len - SZ.v !i)
  {
    let vi = !i;
    let idx = SZ.add 4sz vi;
    with cur. assert (A.pts_to data cur);
    lemma_fixed_predict_eval 4 cur (SZ.v vi);
    lemma_fixed_next_fits32 4 d0 res cur (SZ.v vi);
    let r = Cast.int32_to_int64 (residual.(vi));
    let n3 = I64.add !s3 r;
    let n2 = I64.add !s2 n3;
    let n1 = I64.add !s1 n2;
    let n0 = I64.add !s0 n1;
    let out = i64_to_i32_safe n0;
    lemma_fixed_step_advance 4 d0 res cur (SZ.v vi) out;
    data.(idx) <- out;
    s3 := n3;
    s2 := n2;
    s1 := n1;
    s0 := n0;
    i := SZ.add vi 1sz;
  };
}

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
  if (order = 0ul) {
    fixed_restore_order0 residual data_len data;
    with d'. assert (A.pts_to data d');
    lemma_fixed_inv_done 0 d0 res d';
    ();
  } else if (order = 1ul) {
    fixed_restore_order1 residual data_len data;
    with d'. assert (A.pts_to data d');
    lemma_fixed_inv_done 1 d0 res d';
    ();
  } else if (order = 2ul) {
    fixed_restore_order2 residual data_len data;
    with d'. assert (A.pts_to data d');
    lemma_fixed_inv_done 2 d0 res d';
    ();
  } else if (order = 3ul) {
    fixed_restore_order3 residual data_len data;
    with d'. assert (A.pts_to data d');
    lemma_fixed_inv_done 3 d0 res d';
    ();
  } else {
    fixed_restore_order4 residual data_len data;
    with d'. assert (A.pts_to data d');
    lemma_fixed_inv_done 4 d0 res d';
    ();
  }
}
#pop-options

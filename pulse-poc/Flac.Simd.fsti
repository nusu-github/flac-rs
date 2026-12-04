module Flac.Simd
#lang-pulse
open Pulse.Lib.Pervasives
module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module U32 = FStar.UInt32
module I32 = FStar.Int32
module Int = FStar.Int
module Seq = FStar.Seq

(**
 * Abstract 256-bit SIMD integer vector interface (8 x int32_t lanes).
 *
 * Modeled after HACL*'s Lib.IntVector.Intrinsics, adapted for F* (fstar2) + Pulse + Custard:
 *   - `vec8_i32` is an abstract value type mapped via --custard_extern_type to `__m256i` (AVX2).
 *   - `v8` is a ghost mathematical view into a length-8 sequence of `I32.t`.
 *   - Every operation has a lane-wise functional specification + overflow-freedom precondition.
 *   - Zero runtime overhead: C99 inline intrinsics compile directly to single AVX2 instructions.
 *)

val vec8_i32 : Type0

val v8 (v: vec8_i32) : GTot (s: Seq.seq I32.t{Seq.length s == 8})

val v8_zero (_: unit) : Pure vec8_i32
  (requires True)
  (ensures fun r -> forall (l: nat). l < 8 ==> I32.v (Seq.index (v8 r) l) == 0)

val v8_splat (x: I32.t) : Pure vec8_i32
  (requires True)
  (ensures fun r -> forall (l: nat). l < 8 ==> Seq.index (v8 r) l == x)

val v8_add (a b: vec8_i32) : Pure vec8_i32
  (requires forall (l: nat). l < 8 ==> Int.fits (I32.v (Seq.index (v8 a) l) + I32.v (Seq.index (v8 b) l)) 32)
  (ensures fun r -> forall (l: nat). l < 8 ==>
    I32.v (Seq.index (v8 r) l) == I32.v (Seq.index (v8 a) l) + I32.v (Seq.index (v8 b) l))

val v8_sub (a b: vec8_i32) : Pure vec8_i32
  (requires forall (l: nat). l < 8 ==> Int.fits (I32.v (Seq.index (v8 a) l) - I32.v (Seq.index (v8 b) l)) 32)
  (ensures fun r -> forall (l: nat). l < 8 ==>
    I32.v (Seq.index (v8 r) l) == I32.v (Seq.index (v8 a) l) - I32.v (Seq.index (v8 b) l))

val v8_mul (a b: vec8_i32) : Pure vec8_i32
  (requires forall (l: nat). l < 8 ==> Int.fits (I32.v (Seq.index (v8 a) l) * I32.v (Seq.index (v8 b) l)) 32)
  (ensures fun r -> forall (l: nat). l < 8 ==>
    I32.v (Seq.index (v8 r) l) == I32.v (Seq.index (v8 a) l) * I32.v (Seq.index (v8 b) l))

val v8_sra (a: vec8_i32) (shift: U32.t{U32.v shift < 32}) : Pure vec8_i32
  (requires True)
  (ensures fun r -> forall (l: nat). l < 8 ==>
    I32.v (Seq.index (v8 r) l) == Int.shift_arithmetic_right #32 (I32.v (Seq.index (v8 a) l)) (U32.v shift))

val v8_load
  (a: A.array I32.t)
  (off: SZ.t)
  (#p: perm)
  (#s: erased (Seq.seq I32.t){SZ.v off + 8 <= Seq.length s})
  : stt vec8_i32
      (requires A.pts_to a #p s)
      (ensures fun r ->
        A.pts_to a #p s **
        pure (forall (l: nat). l < 8 ==> Seq.index (v8 r) l == Seq.index s (SZ.v off + l)))

val v8_store
  (a: A.array I32.t)
  (off: SZ.t)
  (v: vec8_i32)
  (#s: erased (Seq.seq I32.t){SZ.v off + 8 <= Seq.length s})
  : stt unit
      (requires A.pts_to a s)
      (ensures fun _ -> exists* s'.
        A.pts_to a s' **
        pure (
          Seq.length s' == Seq.length s /\
          (forall (k: nat). k < Seq.length s ==>
            (if SZ.v off <= k && k < SZ.v off + 8
             then Seq.index s' k == Seq.index (v8 v) (k - SZ.v off)
             else Seq.index s' k == Seq.index s k))
        ))

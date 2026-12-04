module Flac.BitOps
#lang-pulse
open Pulse.Lib.Pervasives
module A   = Pulse.Lib.Array
module SZ  = FStar.SizeT
module U8  = FStar.UInt8
module U32 = FStar.UInt32
module U64 = FStar.UInt64
module Seq = FStar.Seq
module BS  = Flac.BitSpec

(**
 * Trusted hardware bit-manipulation intrinsics for the 64-bit bit reservoir:
 *   1. `clz64`: count leading zero bits in a non-zero uint64_t (`__builtin_clzll` -> `lzcnt`/`bsr`)
 *   2. `load_be64`: unaligned big-endian 64-bit load (`memcpy` + `__builtin_bswap64` -> `movbe`/`bswap`)
 *)

val clz64 (w: U64.t{U64.v w > 0}) : Pure U32.t
  (requires True)
  (ensures fun z ->
    U32.v z < 64 /\
    pow2 (63 - U32.v z) <= U64.v w /\
    U64.v w < pow2 (64 - U32.v z))

val load_be64
  (buf: A.array U8.t)
  (byte_off: SZ.t)
  (#p: perm)
  (#s: erased (Seq.seq U8.t){SZ.v byte_off + 8 <= Seq.length s})
  : stt U64.t
      (requires A.pts_to buf #p s)
      (ensures fun w ->
        A.pts_to buf #p s **
        pure (U64.v w == BS.bits_val s (8 * SZ.v byte_off) 64))

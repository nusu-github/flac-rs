module Flac.BitReader
#lang-pulse
open Pulse.Lib.Pervasives
module A    = Pulse.Lib.Array
module R    = Pulse.Lib.Reference
module SZ   = FStar.SizeT
module U8   = FStar.UInt8
module U32  = FStar.UInt32
module U64  = FStar.UInt64
module I32  = FStar.Int32
module Int  = FStar.Int
module Cast = FStar.Int.Cast
module Seq  = FStar.Seq
module M    = FStar.Math.Lemmas
module BS   = Flac.BitSpec
module BO   = Flac.BitOps

(**
 * Formally Verified High-Speed FLAC BitReader & Rice Block Decoder (RFC 9639 §9.2.5).
 *
 * Uses a 64-bit left-aligned register bit-reservoir with lazy refill,
 * hardware `clz64` (`__builtin_clzll`) for single-instruction unary decoding,
 * and big-endian 64-bit word loads (`load_be64`).
 *
 * Guarantees proved by F* + Pulse (zero admits/assumes):
 *   1. Memory safety: never reads past `byte_len`, never writes past `nvals`
 *   2. Arithmetic safety: zero integer overflow UB (including INT32_MIN ZigZag & malicious unary DoS)
 *   3. Exact functional equivalence (both success AND failure/EOF!) to pure RFC 9639 spec
 *      `Flac.BitSpec.spec_read_rice_block`
 *)

(* ========================================================================= *)
(* 1. Bit-reservoir invariant & pure bridge lemmas                           *)
(* ========================================================================= *)

[@@"opaque_to_smt"]
let reservoir_inv
  (s: Seq.seq U8.t)
  (byte_pos: SZ.t)
  (bit_buf: U64.t)
  (bit_cnt: U32.t)
  (logical_pos: nat)
  : prop =
  SZ.v byte_pos <= Seq.length s /\
  U32.v bit_cnt <= 64 /\
  U32.v bit_cnt <= 8 * SZ.v byte_pos /\
  logical_pos == 8 * SZ.v byte_pos - U32.v bit_cnt /\
  logical_pos + U32.v bit_cnt <= BS.total_bits s /\
  U64.v bit_buf == BS.bits_val s logical_pos (U32.v bit_cnt) * pow2 (64 - U32.v bit_cnt)

#push-options "--fuel 0 --ifuel 0 --z3rlimit 20"
let lemma_reservoir_empty (s: Seq.seq U8.t) (byte_pos: SZ.t{SZ.v byte_pos <= Seq.length s})
  : Lemma (reservoir_inv s byte_pos 0UL 0ul (8 * SZ.v byte_pos)) =
  reveal_opaque (`%reservoir_inv) (reservoir_inv s byte_pos 0UL 0ul (8 * SZ.v byte_pos));
  assert_norm (BS.bits_val s (8 * SZ.v byte_pos) 0 == 0)

let lemma_reservoir_init_be64
  (s: Seq.seq U8.t{SZ.fits (Seq.length s)})
  (byte_pos: SZ.t{SZ.v byte_pos + 8 <= Seq.length s})
  (w: U64.t{U64.v w == BS.bits_val s (8 * SZ.v byte_pos) 64})
  (skip: U32.t{U32.v skip < 8})
  : Lemma (
      let w' = U64.shift_left w skip in
      let cnt' = U32.sub 64ul skip in
      reservoir_inv s (SZ.add byte_pos 8sz) w' cnt' (8 * SZ.v byte_pos + U32.v skip)) =
  reveal_opaque (`%reservoir_inv) (reservoir_inv s (SZ.add byte_pos 8sz) (U64.shift_left w skip) (U32.sub 64ul skip) (8 * SZ.v byte_pos + U32.v skip));
  assert_norm (pow2 0 == 1);
  if U32.v skip = 0 then begin
    M.small_mod (U64.v w) (pow2 64)
  end else begin
    BS.lemma_reservoir_read_top s (8 * SZ.v byte_pos) 64 (U32.v skip)
  end

let lemma_reservoir_init_byte
  (s: Seq.seq U8.t{SZ.fits (Seq.length s)})
  (byte_pos: SZ.t{SZ.v byte_pos < Seq.length s})
  (skip: U32.t{U32.v skip < 8})
  : Lemma (
      let b64 = Cast.uint8_to_uint64 (Seq.index s (SZ.v byte_pos)) in
      let sh = U32.add 56ul skip in
      let w' = U64.shift_left b64 sh in
      let cnt' = U32.sub 8ul skip in
      reservoir_inv s (SZ.add byte_pos 1sz) w' cnt' (8 * SZ.v byte_pos + U32.v skip)) =
  let b64 = Cast.uint8_to_uint64 (Seq.index s (SZ.v byte_pos)) in
  let sh = U32.add 56ul skip in
  let w' = U64.shift_left b64 sh in
  let cnt' = U32.sub 8ul skip in
  reveal_opaque (`%reservoir_inv) (reservoir_inv s (SZ.add byte_pos 1sz) w' cnt' (8 * SZ.v byte_pos + U32.v skip));
  BS.lemma_bits_val_byte s (SZ.v byte_pos);
  let w0 = U64.v b64 * pow2 56 in
  M.pow2_plus 8 56;
  assert (w0 == BS.bits_val s (8 * SZ.v byte_pos) 8 * pow2 (64 - 8));
  if U32.v skip = 0 then begin
    M.small_mod w0 (pow2 64)
  end else begin
    BS.lemma_reservoir_read_top s (8 * SZ.v byte_pos) 8 (U32.v skip);
    M.pow2_plus 56 (U32.v skip);
    assert (U64.v b64 * pow2 (U32.v sh) == w0 * pow2 (U32.v skip))
  end

let lemma_reservoir_refill_one_byte
  (s: Seq.seq U8.t{SZ.fits (Seq.length s)})
  (byte_pos: SZ.t)
  (bit_buf: U64.t)
  (bit_cnt: U32.t)
  (pos: nat)
  : Lemma
    (requires
      reservoir_inv s byte_pos bit_buf bit_cnt pos /\
      U32.v bit_cnt <= 56 /\
      SZ.v byte_pos < Seq.length s)
    (ensures (
      let b64 = Cast.uint8_to_uint64 (Seq.index s (SZ.v byte_pos)) in
      let sh = U32.sub 56ul bit_cnt in
      let shifted = U64.shift_left b64 sh in
      U64.v bit_buf + U64.v shifted < pow2 64 /\
      reservoir_inv s (SZ.add byte_pos 1sz) (U64.add bit_buf shifted) (U32.add bit_cnt 8ul) pos)) =
  reveal_opaque (`%reservoir_inv) (reservoir_inv s byte_pos bit_buf bit_cnt pos);
  let b64 = Cast.uint8_to_uint64 (Seq.index s (SZ.v byte_pos)) in
  let sh = U32.sub 56ul bit_cnt in
  let shifted = U64.shift_left b64 sh in
  BS.lemma_reservoir_refill_byte s pos (U32.v bit_cnt) (SZ.v byte_pos);
  M.small_mod (U64.v b64 * pow2 (56 - U32.v bit_cnt)) (pow2 64);
  reveal_opaque (`%reservoir_inv) (reservoir_inv s (SZ.add byte_pos 1sz) (U64.add bit_buf shifted) (U32.add bit_cnt 8ul) pos)

let lemma_reservoir_refill_be64
  (s: Seq.seq U8.t{SZ.fits (Seq.length s)})
  (byte_pos: SZ.t)
  (bit_buf: U64.t)
  (pos: nat)
  (w: U64.t)
  : Lemma
    (requires
      reservoir_inv s byte_pos bit_buf 0ul pos /\
      SZ.v byte_pos + 8 <= Seq.length s /\
      U64.v w == BS.bits_val s (8 * SZ.v byte_pos) 64)
    (ensures reservoir_inv s (SZ.add byte_pos 8sz) w 64ul pos) =
  reveal_opaque (`%reservoir_inv) (reservoir_inv s byte_pos bit_buf 0ul pos);
  reveal_opaque (`%reservoir_inv) (reservoir_inv s (SZ.add byte_pos 8sz) w 64ul pos);
  assert_norm (pow2 0 == 1)

let lemma_reservoir_read_bits
  (s: Seq.seq U8.t)
  (byte_pos: SZ.t)
  (bit_buf: U64.t)
  (bit_cnt: U32.t)
  (pos: nat)
  (n: U32.t{1 <= U32.v n /\ U32.v n <= 32})
  : Lemma
    (requires
      reservoir_inv s byte_pos bit_buf bit_cnt pos /\
      U32.v n <= U32.v bit_cnt)
    (ensures (
      let v64 = U64.shift_right bit_buf (U32.sub 64ul n) in
      let v32 = Cast.uint64_to_uint32 v64 in
      let buf' = U64.shift_left bit_buf n in
      let cnt' = U32.sub bit_cnt n in
      U32.v v32 < pow2 (U32.v n) /\
      BS.spec_read_bits s pos (U32.v n) == Some (v32, pos + U32.v n) /\
      reservoir_inv s byte_pos buf' cnt' (pos + U32.v n))) =
  reveal_opaque (`%reservoir_inv) (reservoir_inv s byte_pos bit_buf bit_cnt pos);
  BS.lemma_reservoir_read_top s pos (U32.v bit_cnt) (U32.v n);
  let v64 = U64.shift_right bit_buf (U32.sub 64ul n) in
  BS.lemma_bits_val_bound s pos (U32.v n);
  M.pow2_le_compat 32 (U32.v n);
  M.small_mod (U64.v v64) (pow2 32);
  let v32 = Cast.uint64_to_uint32 v64 in
  assert (U32.v v32 == BS.bits_val s pos (U32.v n));
  assert (U32.v v32 < pow2 (U32.v n));
  assert (pos + U32.v n <= BS.total_bits s);
  U32.v_inj v32 (BS.bits_val_u32 s pos (U32.v n));
  assert (BS.spec_read_bits s pos (U32.v n) == Some (v32, pos + U32.v n));
  reveal_opaque (`%reservoir_inv) (reservoir_inv s byte_pos (U64.shift_left bit_buf n) (U32.sub bit_cnt n) (pos + U32.v n))

let lemma_reservoir_eof_bits
  (s: Seq.seq U8.t)
  (byte_pos: SZ.t)
  (bit_buf: U64.t)
  (bit_cnt: U32.t)
  (pos: nat)
  (n: U32.t{U32.v n <= 32})
  : Lemma
    (requires
      reservoir_inv s byte_pos bit_buf bit_cnt pos /\
      SZ.v byte_pos == Seq.length s /\
      U32.v bit_cnt < U32.v n)
    (ensures BS.spec_read_bits s pos (U32.v n) == None) =
  reveal_opaque (`%reservoir_inv) (reservoir_inv s byte_pos bit_buf bit_cnt pos)

let lemma_reservoir_shift_left
  (s: Seq.seq U8.t)
  (byte_pos: SZ.t)
  (bit_buf: U64.t)
  (bit_cnt: U32.t)
  (pos: nat)
  (step: U32.t{1 <= U32.v step /\ U32.v step <= U32.v bit_cnt})
  : Lemma
    (requires reservoir_inv s byte_pos bit_buf bit_cnt pos)
    (ensures
      (U32.v step == 64 ==>
        U32.v bit_cnt == 64 /\
        reservoir_inv s byte_pos 0UL 0ul (pos + 64)) /\
      (U32.v step < 64 ==>
        reservoir_inv s byte_pos (U64.shift_left bit_buf step) (U32.sub bit_cnt step) (pos + U32.v step))) =
  reveal_opaque (`%reservoir_inv) (reservoir_inv s byte_pos bit_buf bit_cnt pos);
  if U32.v step < 64 then begin
    BS.lemma_reservoir_read_top s pos (U32.v bit_cnt) (U32.v step);
    let buf' = U64.shift_left bit_buf step in
    let cnt' = U32.sub bit_cnt step in
    assert (U64.v buf' == (U64.v bit_buf * pow2 (U32.v step)) % pow2 64);
    reveal_opaque (`%reservoir_inv) (reservoir_inv s byte_pos buf' cnt' (pos + U32.v step))
  end else begin
    assert (U32.v step == 64);
    assert (U32.v bit_cnt == 64);
    assert_norm (BS.bits_val s (pos + 64) 0 == 0);
    reveal_opaque (`%reservoir_inv) (reservoir_inv s byte_pos 0UL 0ul (pos + 64))
  end

#restart-solver
let lemma_reservoir_clz_found
  (s: Seq.seq U8.t)
  (byte_pos: SZ.t)
  (bit_buf: U64.t{U64.v bit_buf > 0})
  (bit_cnt: U32.t)
  (pos: nat)
  (acc: nat)
  (lim: nat)
  (z: U32.t)
  : Lemma
    (requires
      reservoir_inv s byte_pos bit_buf bit_cnt pos /\
      acc <= lim /\
      U32.v z < 64 /\
      pow2 (63 - U32.v z) <= U64.v bit_buf /\
      U64.v bit_buf < pow2 (64 - U32.v z))
    (ensures (
      U32.v z < U32.v bit_cnt /\
      (U32.v z == 63 ==>
        U32.v bit_cnt == 64 /\
        reservoir_inv s byte_pos 0UL 0ul (pos + 64)) /\
      (U32.v z < 63 ==>
        reservoir_inv s byte_pos (U64.shift_left bit_buf (U32.add z 1ul)) (U32.sub bit_cnt (U32.add z 1ul)) (pos + U32.v z + 1)) /\
      (if acc + U32.v z <= lim
       then BS.spec_read_unary_aux s pos acc lim == Some (acc + U32.v z, pos + U32.v z + 1)
       else BS.spec_read_unary_aux s pos acc lim == None))) =
  reveal_opaque (`%reservoir_inv) (reservoir_inv s byte_pos bit_buf bit_cnt pos);
  BS.lemma_clz_bits_spec s pos (U32.v bit_cnt) (U32.v z);
  lemma_reservoir_shift_left s byte_pos bit_buf bit_cnt pos (U32.add z 1ul);
  if acc + U32.v z <= lim then begin
    BS.lemma_unary_skip_zeros s pos (U32.v z) acc lim;
    BS.lemma_unary_stop s (pos + U32.v z) (acc + U32.v z) lim
  end else begin
    let k : nat = lim - acc + 1 in
    assert (k <= U32.v z);
    BS.lemma_unary_skip_zeros s pos k acc lim;
    BS.lemma_unary_over_limit s (pos + k) (lim + 1) lim
  end

let lemma_reservoir_all_zeros
  (s: Seq.seq U8.t)
  (byte_pos: SZ.t)
  (bit_cnt: U32.t)
  (pos: nat)
  (acc: nat)
  (lim: nat)
  : Lemma
    (requires
      reservoir_inv s byte_pos 0UL bit_cnt pos /\
      acc <= lim)
    (ensures (
      reservoir_inv s byte_pos 0UL 0ul (pos + U32.v bit_cnt) /\
      (if acc + U32.v bit_cnt <= lim
       then BS.spec_read_unary_aux s pos acc lim == BS.spec_read_unary_aux s (pos + U32.v bit_cnt) (acc + U32.v bit_cnt) lim
       else BS.spec_read_unary_aux s pos acc lim == None))) =
  reveal_opaque (`%reservoir_inv) (reservoir_inv s byte_pos 0UL bit_cnt pos);
  reveal_opaque (`%reservoir_inv) (reservoir_inv s byte_pos 0UL 0ul (pos + U32.v bit_cnt));
  assert_norm (BS.bits_val s (pos + U32.v bit_cnt) 0 == 0);
  assert (BS.bits_val s pos (U32.v bit_cnt) == 0);
  BS.lemma_bits_val_zero_iff s pos (U32.v bit_cnt);
  if acc + U32.v bit_cnt <= lim then
    BS.lemma_unary_skip_zeros s pos (U32.v bit_cnt) acc lim
  else begin
    let k : nat = lim - acc + 1 in
    assert (k <= U32.v bit_cnt);
    BS.lemma_unary_skip_zeros s pos k acc lim;
    BS.lemma_unary_over_limit s (pos + k) (lim + 1) lim
  end

let lemma_reservoir_unary_eof
  (s: Seq.seq U8.t)
  (byte_pos: SZ.t)
  (pos: nat)
  (acc: nat)
  (lim: nat)
  : Lemma
    (requires
      reservoir_inv s byte_pos 0UL 0ul pos /\
      SZ.v byte_pos == Seq.length s)
    (ensures BS.spec_read_unary_aux s pos acc lim == None) =
  reveal_opaque (`%reservoir_inv) (reservoir_inv s byte_pos 0UL 0ul pos);
  BS.lemma_unary_eof s pos acc lim

let lemma_reservoir_pos_bounds
  (s: Seq.seq U8.t)
  (byte_pos: SZ.t)
  (bit_buf: U64.t)
  (bit_cnt: U32.t)
  (pos: nat)
  : Lemma
    (requires reservoir_inv s byte_pos bit_buf bit_cnt pos)
    (ensures
      SZ.v byte_pos <= Seq.length s /\
      U32.v bit_cnt <= 64 /\
      U32.v bit_cnt <= 8 * SZ.v byte_pos /\
      pos == 8 * SZ.v byte_pos - U32.v bit_cnt /\
      pos <= BS.total_bits s) =
  reveal_opaque (`%reservoir_inv) (reservoir_inv s byte_pos bit_buf bit_cnt pos)
#pop-options

(* ========================================================================= *)
(* 2. Fast UB-free ZigZag decode + Rice composition helpers                  *)
(* ========================================================================= *)

#push-options "--fuel 0 --ifuel 0 --z3rlimit 15"
inline_for_extraction
let fast_zigzag_decode (u: U32.t) : Tot (r: I32.t{r == BS.zigzag_decode u}) =
  assert_norm (pow2 31 == 2147483648);
  assert_norm (pow2 32 == 4294967296);
  let half = U32.shift_right u 1ul in
  let half_i = Cast.uint32_to_int32 half in
  let rem = U32.rem u 2ul in
  if U32.eq rem 0ul then begin
    I32.v_inj half_i (BS.zigzag_decode u);
    half_i
  end else begin
    let res = I32.sub (I32.sub 0l half_i) 1l in
    I32.v_inj res (BS.zigzag_decode u);
    res
  end

let lemma_rice_compose
  (param: U32.t{U32.v param < 32})
  (q: U32.t{U32.v q <= BS.rice_limit (U32.v param)})
  (r: U32.t{U32.v r < pow2 (U32.v param)})
  : Lemma (
      U32.v q * pow2 (U32.v param) < pow2 32 /\
      U32.v (U32.shift_left q param) == U32.v q * pow2 (U32.v param) /\
      U32.v (U32.shift_left q param) + U32.v r < pow2 32 /\
      U32.v (U32.add (U32.shift_left q param) r) == U32.v q * pow2 (U32.v param) + U32.v r /\
      U32.add (U32.shift_left q param) r == BS.rice_compose_u32 (U32.v param) (U32.v q) (U32.v r)) =
  let p = pow2 (U32.v param) in
  BS.lemma_rice_u32_bound (U32.v param) (U32.v q) (U32.v r);
  M.small_mod (U32.v q * p) (pow2 32);
  U32.v_inj (U32.add (U32.shift_left q param) r) (BS.rice_compose_u32 (U32.v param) (U32.v q) (U32.v r))
#pop-options

(* ========================================================================= *)
(* 3. Spec-linking helper for Rice block loop                                *)
(* ========================================================================= *)

let lemma_rice_limit_u32 (param: U32.t{U32.v param < 32})
  : Lemma (U32.v (U32.shift_right 0xfffffffful param) == BS.rice_limit (U32.v param)) =
  assert_norm (pow2 32 - 1 == 0xffffffff)

#push-options "--fuel 1 --ifuel 1 --z3rlimit 15"
let lemma_rice_block_split
  (s: Seq.seq U8.t)
  (pos0 pos1: nat)
  (param: nat{param < 32})
  (n: pos)
  (v: I32.t)
  : Lemma
    (requires BS.spec_read_rice_signed s pos0 param == Some (v, pos1))
    (ensures (
      match BS.spec_read_rice_block s pos0 param n, BS.spec_read_rice_block s pos1 param (n - 1) with
      | Some (full, end0), Some (rest, end1) ->
        end0 == end1 /\
        Seq.index full 0 == v /\
        (forall (j: nat). j < n - 1 ==> Seq.index full (j + 1) == Seq.index rest j)
      | None, None -> True
      | _, _ -> False)) = ()

let lemma_rice_block_none
  (s: Seq.seq U8.t)
  (pos0: nat)
  (param: nat{param < 32})
  (n: pos)
  : Lemma
    (requires BS.spec_read_rice_signed s pos0 param == None)
    (ensures BS.spec_read_rice_block s pos0 param n == None) = ()
#pop-options

(* ========================================================================= *)
(* 4. Verified Pulse BitReader + Rice Block Decoder                          *)
(* ========================================================================= *)

(** Refill reservoir to >= 57 bits (or until EOF), using fast 64-bit BE load when empty *)
#push-options "--z3rlimit 20 --fuel 0 --ifuel 0"
fn br_refill
  (buf: A.array U8.t)
  (byte_len: SZ.t)
  (byte_pos: R.ref SZ.t)
  (bit_buf: R.ref U64.t)
  (bit_cnt: R.ref U32.t)
  (#p_b: perm)
  (#s: erased (Seq.seq U8.t){Seq.length s == SZ.v byte_len})
  (#pos: erased nat)
requires
  A.pts_to buf #p_b s **
  (exists* bp bb bc.
    R.pts_to byte_pos bp **
    R.pts_to bit_buf bb **
    R.pts_to bit_cnt bc **
    pure (reservoir_inv s bp bb bc pos))
ensures
  A.pts_to buf #p_b s **
  (exists* bp' bb' bc'.
    R.pts_to byte_pos bp' **
    R.pts_to bit_buf bb' **
    R.pts_to bit_cnt bc' **
    pure (
      reservoir_inv s bp' bb' bc' pos /\
      (U32.v bc' > 56 \/ SZ.v bp' == SZ.v byte_len)
    ))
{
  let cur_cnt = !bit_cnt;
  let cur_bp = !byte_pos;
  with bb0. assert (R.pts_to bit_buf bb0);
  lemma_reservoir_pos_bounds s cur_bp bb0 cur_cnt pos;
  if (U32.eq cur_cnt 0ul && SZ.lte 8sz (SZ.sub byte_len cur_bp)) {
    let w = BO.load_be64 buf cur_bp;
    lemma_reservoir_refill_be64 s cur_bp bb0 pos w;
    bit_buf := w;
    byte_pos := SZ.add cur_bp 8sz;
    bit_cnt := 64ul;
  } else {
    while (U32.lte !bit_cnt 56ul && SZ.lt !byte_pos byte_len)
      invariant A.pts_to buf #p_b s
      invariant live byte_pos
      invariant live bit_buf
      invariant live bit_cnt
      invariant pure (
        SZ.v (value_of byte_pos) <= SZ.v byte_len /\
        reservoir_inv s (value_of byte_pos) (value_of bit_buf) (value_of bit_cnt) pos
      )
      decreases (SZ.v byte_len - SZ.v !byte_pos)
    {
      let bp = !byte_pos;
      let bb = !bit_buf;
      let bc = !bit_cnt;
      lemma_reservoir_refill_one_byte s bp bb bc pos;
      let b = buf.(bp);
      let b64 = Cast.uint8_to_uint64 b;
      let sh = U32.sub 56ul bc;
      bit_buf := U64.add bb (U64.shift_left b64 sh);
      bit_cnt := U32.add bc 8ul;
      byte_pos := SZ.add bp 1sz;
    };
  };
}
#pop-options

(** Read `n` bits (0 <= n <= 32) from the 64-bit reservoir with lazy refill *)
#push-options "--z3rlimit 20 --fuel 0 --ifuel 0"
fn br_read_bits
  (buf: A.array U8.t)
  (byte_len: SZ.t)
  (byte_pos: R.ref SZ.t)
  (bit_buf: R.ref U64.t)
  (bit_cnt: R.ref U32.t)
  (n: U32.t{U32.v n <= 32})
  (out_val: R.ref U32.t)
  (#p_b: perm)
  (#s: erased (Seq.seq U8.t){Seq.length s == SZ.v byte_len})
  (#pos: erased nat)
requires
  A.pts_to buf #p_b s **
  (exists* bp bb bc.
    R.pts_to byte_pos bp **
    R.pts_to bit_buf bb **
    R.pts_to bit_cnt bc **
    pure (reservoir_inv s bp bb bc pos)) **
  (exists* ov. R.pts_to out_val ov)
returns ok: bool
ensures
  A.pts_to buf #p_b s **
  (exists* bp' bb' bc' v.
    R.pts_to byte_pos bp' **
    R.pts_to bit_buf bb' **
    R.pts_to bit_cnt bc' **
    R.pts_to out_val v **
    pure (
      if ok then (
        U32.v v < pow2 (U32.v n) /\
        BS.spec_read_bits s pos (U32.v n) == Some (v, pos + U32.v n) /\
        reservoir_inv s bp' bb' bc' (pos + U32.v n)
      ) else (
        BS.spec_read_bits s pos (U32.v n) == None
      )
    ))
{
  if (U32.eq n 0ul) {
    with bp bb bc. assert (R.pts_to byte_pos bp ** R.pts_to bit_buf bb ** R.pts_to bit_cnt bc);
    lemma_reservoir_pos_bounds s bp bb bc pos;
    assert_norm (BS.bits_val s pos 0 == 0);
    assert_norm (pow2 0 == 1);
    U32.v_inj 0ul (BS.bits_val_u32 s pos 0);
    out_val := 0ul;
    true
  } else {
    let bc0 = !bit_cnt;
    if (U32.gte bc0 n) {
      let bp = !byte_pos;
      let bb = !bit_buf;
      lemma_reservoir_read_bits s bp bb bc0 pos n;
      let v64 = U64.shift_right bb (U32.sub 64ul n);
      let v32 = Cast.uint64_to_uint32 v64;
      bit_buf := U64.shift_left bb n;
      bit_cnt := U32.sub bc0 n;
      out_val := v32;
      true
    } else {
      br_refill buf byte_len byte_pos bit_buf bit_cnt #p_b #s #pos;
      let bc = !bit_cnt;
      let bp = !byte_pos;
      let bb = !bit_buf;
      if (U32.lt bc n) {
        lemma_reservoir_eof_bits s bp bb bc pos n;
        false
      } else {
        lemma_reservoir_read_bits s bp bb bc pos n;
        let v64 = U64.shift_right bb (U32.sub 64ul n);
        let v32 = Cast.uint64_to_uint32 v64;
        bit_buf := U64.shift_left bb n;
        bit_cnt := U32.sub bc n;
        out_val := v32;
        true
      }
    }
  }
}
#pop-options

(** Fast hardware-clz64 unary decoder with overflow limit & exact EOF handling *)
#push-options "--z3rlimit 25 --fuel 0 --ifuel 0"
fn br_read_unary
  (buf: A.array U8.t)
  (byte_len: SZ.t)
  (byte_pos: R.ref SZ.t)
  (bit_buf: R.ref U64.t)
  (bit_cnt: R.ref U32.t)
  (limit: U32.t)
  (out_q: R.ref U32.t)
  (#p_b: perm)
  (#s: erased (Seq.seq U8.t){Seq.length s == SZ.v byte_len})
  (#pos: erased nat)
requires
  A.pts_to buf #p_b s **
  (exists* bp bb bc.
    R.pts_to byte_pos bp **
    R.pts_to bit_buf bb **
    R.pts_to bit_cnt bc **
    pure (reservoir_inv s bp bb bc pos)) **
  (exists* oq. R.pts_to out_q oq)
returns ok: bool
ensures
  A.pts_to buf #p_b s **
  (exists* bp' bb' bc' q.
    R.pts_to byte_pos bp' **
    R.pts_to bit_buf bb' **
    R.pts_to bit_cnt bc' **
    R.pts_to out_q q **
    pure (
      if ok then (
        U32.v q <= U32.v limit /\
        BS.spec_read_unary s pos (U32.v limit) == Some (U32.v q, pos + U32.v q + 1) /\
        reservoir_inv s bp' bb' bc' (pos + U32.v q + 1)
      ) else (
        BS.spec_read_unary s pos (U32.v limit) == None
      )
    ))
{
  let mut acc = 0ul;
  let mut done = false;
  let mut failed = false;

  while (not !done && not !failed)
    invariant A.pts_to buf #p_b s
    invariant live byte_pos
    invariant live bit_buf
    invariant live bit_cnt
    invariant live acc
    invariant live done
    invariant live failed
    invariant live out_q
    invariant pure (
      if !done then (
        not !failed /\
        U32.v !out_q <= U32.v limit /\
        BS.spec_read_unary s pos (U32.v limit) == Some (U32.v !out_q, pos + U32.v !out_q + 1) /\
        reservoir_inv s (value_of byte_pos) (value_of bit_buf) (value_of bit_cnt) (pos + U32.v !out_q + 1)
      ) else if !failed then (
        BS.spec_read_unary s pos (U32.v limit) == None
      ) else (
        U32.v !acc <= U32.v limit /\
        reservoir_inv s (value_of byte_pos) (value_of bit_buf) (value_of bit_cnt) (pos + U32.v !acc) /\
        BS.spec_read_unary s pos (U32.v limit) ==
          BS.spec_read_unary_aux s (pos + U32.v !acc) (U32.v !acc) (U32.v limit)
      )
    )
    decreases (
      if !done || !failed then 0
      else 2 * (if U32.v !acc <= U32.v limit then U32.v limit - U32.v !acc else 0) + (if U32.v !bit_cnt > 0 then 1 else 2)
    )
  {
    let bb = !bit_buf;
    if (U64.gt bb 0UL) {
      (* Fast path: stop bit '1' is ALREADY inside the 64-bit register -> single clz64 instruction! *)
      let bp = !byte_pos;
      let bc = !bit_cnt;
      let a = !acc;
      let z = BO.clz64 bb;
      lemma_reservoir_clz_found s bp bb bc (pos + U32.v a) (U32.v a) (U32.v limit) z;
      let rem_lim = U32.sub limit a;
      if (U32.gt z rem_lim) {
        failed := true;
      } else {
        let q = U32.add a z;
        let step = U32.add z 1ul;
        bit_cnt := U32.sub bc step;
        if (U32.eq z 63ul) {
          bit_buf := 0UL;
        } else {
          bit_buf := U64.shift_left bb step;
        };
        out_q := q;
        done := true;
      };
    } else {
      (* All buffered bits are 0: consume them, then refill *)
      let bp = !byte_pos;
      let bc = !bit_cnt;
      let a = !acc;
      lemma_reservoir_pos_bounds s bp bb bc (pos + U32.v a);
      if (U32.gt bc 0ul) {
        lemma_reservoir_all_zeros s bp bc (pos + U32.v a) (U32.v a) (U32.v limit);
        let rem_lim = U32.sub limit a;
        if (U32.gt bc rem_lim) {
          failed := true;
        } else {
          acc := U32.add a bc;
          bit_cnt := 0ul;
          (* Now bit_buf == 0 and bit_cnt == 0; refill immediately if bytes remain *)
          if (SZ.lt bp byte_len) {
            br_refill buf byte_len byte_pos bit_buf bit_cnt #p_b #s #(hide (reveal pos + U32.v a + U32.v bc));
          } else {
            lemma_reservoir_unary_eof s bp (pos + U32.v a + U32.v bc) (U32.v a + U32.v bc) (U32.v limit);
            failed := true;
          };
        };
      } else {
        (* bit_cnt == 0 *)
        if (SZ.lt bp byte_len) {
          br_refill buf byte_len byte_pos bit_buf bit_cnt #p_b #s #(hide (reveal pos + U32.v a));
          let bc_after = !bit_cnt;
          let bp_after = !byte_pos;
          let bb_after = !bit_buf;
          lemma_reservoir_pos_bounds s bp_after bb_after bc_after (pos + U32.v a);
          if (U32.eq bc_after 0ul) {
            (* Impossible since bp < byte_len and refill guarantees bc' > 56 \/ bp' == byte_len *)
            assert pure False;
            failed := true;
          };
        } else {
          lemma_reservoir_unary_eof s bp (pos + U32.v a) (U32.v a) (U32.v limit);
          failed := true;
        };
      };
    };
  };
  !done
}
#pop-options

(** Initialize 64-bit left-aligned reservoir from an arbitrary bit cursor `sp` *)
#push-options "--z3rlimit 20 --fuel 0 --ifuel 0"
fn br_init
  (buf: A.array U8.t)
  (byte_len: SZ.t)
  (sp: SZ.t)
  (byte_pos: R.ref SZ.t)
  (bit_buf: R.ref U64.t)
  (bit_cnt: R.ref U32.t)
  (#p_b: perm)
  (#s: erased (Seq.seq U8.t){Seq.length s == SZ.v byte_len /\ SZ.v sp <= BS.total_bits s})
requires
  A.pts_to buf #p_b s **
  (exists* bp0 bb0 bc0.
    R.pts_to byte_pos bp0 **
    R.pts_to bit_buf bb0 **
    R.pts_to bit_cnt bc0)
ensures
  A.pts_to buf #p_b s **
  (exists* bp bb bc.
    R.pts_to byte_pos bp **
    R.pts_to bit_buf bb **
    R.pts_to bit_cnt bc **
    pure (reservoir_inv s bp bb bc (SZ.v sp)))
{
  let init_byte = SZ.div sp 8sz;
  let skip_sz = SZ.rem sp 8sz;
  let skip_u32 = SZ.sizet_to_uint32 skip_sz;

  if (SZ.lt init_byte byte_len) {
    if (SZ.lte 8sz (SZ.sub byte_len init_byte)) {
      let w = BO.load_be64 buf init_byte;
      lemma_reservoir_init_be64 s init_byte w skip_u32;
      bit_buf := U64.shift_left w skip_u32;
      byte_pos := SZ.add init_byte 8sz;
      bit_cnt := U32.sub 64ul skip_u32;
    } else {
      lemma_reservoir_init_byte s init_byte skip_u32;
      let b = buf.(init_byte);
      let b64 = Cast.uint8_to_uint64 b;
      bit_buf := U64.shift_left b64 (U32.add 56ul skip_u32);
      byte_pos := SZ.add init_byte 1sz;
      bit_cnt := U32.sub 8ul skip_u32;
    };
  } else {
    lemma_reservoir_empty s init_byte;
    byte_pos := init_byte;
    bit_buf := 0UL;
    bit_cnt := 0ul;
  };
}
#pop-options

[@@"opaque_to_smt"]
let rice_loop_inv
  (s: Seq.seq U8.t)
  (start_pos: nat)
  (param: nat{param < 32})
  (nvals: nat)
  (vi: nat)
  (ok: bool)
  (cur_pos: nat)
  (out_seq: Seq.seq I32.t)
  : prop =
  vi <= nvals /\
  Seq.length out_seq == nvals /\
  (if ok then (
    match BS.spec_read_rice_block s start_pos param nvals,
          BS.spec_read_rice_block s cur_pos param (nvals - vi) with
    | Some (full, end0), Some (rem, end1) ->
      end0 == end1 /\
      (forall (k: nat). k < vi ==> Seq.index out_seq k == Seq.index full k) /\
      (forall (k: nat). k < nvals - vi ==> Seq.index full (vi + k) == Seq.index rem k)
    | None, None -> True
    | _, _ -> False
  ) else (
    BS.spec_read_rice_block s start_pos param nvals == None
  ))

#push-options "--fuel 0 --ifuel 1 --z3rlimit 15"
let lemma_rice_inv_init
  (s: Seq.seq U8.t)
  (start_pos: nat)
  (param: nat{param < 32})
  (nvals: nat)
  (out_seq: Seq.seq I32.t{Seq.length out_seq == nvals})
  : Lemma (rice_loop_inv s start_pos param nvals 0 true start_pos out_seq) =
  reveal_opaque (`%rice_loop_inv) (rice_loop_inv s start_pos param nvals 0 true start_pos out_seq)

let lemma_rice_inv_fail
  (s: Seq.seq U8.t)
  (start_pos: nat)
  (param: nat{param < 32})
  (nvals: nat)
  (vi: nat{vi < nvals})
  (cur_pos: nat)
  (out_seq: Seq.seq I32.t)
  : Lemma
    (requires
      rice_loop_inv s start_pos param nvals vi true cur_pos out_seq /\
      BS.spec_read_rice_signed s cur_pos param == None)
    (ensures rice_loop_inv s start_pos param nvals vi false cur_pos out_seq) =
  reveal_opaque (`%rice_loop_inv) (rice_loop_inv s start_pos param nvals vi true cur_pos out_seq);
  reveal_opaque (`%rice_loop_inv) (rice_loop_inv s start_pos param nvals vi false cur_pos out_seq);
  lemma_rice_block_none s cur_pos param (nvals - vi)

let lemma_rice_inv_step
  (s: Seq.seq U8.t)
  (start_pos: nat)
  (param: nat{param < 32})
  (nvals: nat)
  (vi: nat{vi < nvals})
  (cur_pos pos2: nat)
  (out_seq: Seq.seq I32.t)
  (signed_val: I32.t)
  : Lemma
    (requires
      rice_loop_inv s start_pos param nvals vi true cur_pos out_seq /\
      BS.spec_read_rice_signed s cur_pos param == Some (signed_val, pos2))
    (ensures
      vi < Seq.length out_seq /\
      rice_loop_inv s start_pos param nvals (vi + 1) true pos2 (Seq.upd out_seq vi signed_val)) =
  reveal_opaque (`%rice_loop_inv) (rice_loop_inv s start_pos param nvals vi true cur_pos out_seq);
  reveal_opaque (`%rice_loop_inv) (rice_loop_inv s start_pos param nvals (vi + 1) true pos2 (Seq.upd out_seq vi signed_val));
  lemma_rice_block_split s cur_pos pos2 param (nvals - vi) signed_val

let lemma_rice_inv_done
  (s: Seq.seq U8.t)
  (start_pos: nat)
  (param: nat{param < 32})
  (nvals: nat)
  (vi: nat)
  (ok: bool)
  (cur_pos: nat)
  (out_seq: Seq.seq I32.t)
  : Lemma
    (requires
      rice_loop_inv s start_pos param nvals vi ok cur_pos out_seq /\
      (not ok \/ vi == nvals))
    (ensures
      Seq.length out_seq == nvals /\
      (if ok then (
        match BS.spec_read_rice_block s start_pos param nvals with
        | Some (expected, final_pos) ->
          cur_pos == final_pos /\
          out_seq `Seq.equal` expected
        | None -> False
      ) else (
        BS.spec_read_rice_block s start_pos param nvals == None
      ))) =
  reveal_opaque (`%rice_loop_inv) (rice_loop_inv s start_pos param nvals vi ok cur_pos out_seq);
  if ok then
    assert_norm (BS.spec_read_rice_block s cur_pos param 0 == Some (Seq.empty, cur_pos))
#pop-options

(**
 * Top-level verified FLAC Rice Signed Block Decoder (RFC 9639 §9.2.5).
 *
 * Reads `nvals` Rice-encoded signed 32-bit residuals starting at bit cursor `*bit_pos_ref`,
 * writing decoded samples into `out[0 .. nvals-1]` and updating `*bit_pos_ref` to the
 * exact bit position after the block.
 *
 * Returns `true` iff the bitstream contains `nvals` valid Rice symbols without EOF or
 * 32-bit overflow, and guarantees `out` is BIT-IDENTICAL to `Flac.BitSpec.spec_read_rice_block`.
 *)
#push-options "--z3rlimit 30 --fuel 0 --ifuel 0"
fn read_rice_signed_block
  (buf: A.array U8.t)
  (byte_len: SZ.t)
  (bit_pos_ref: R.ref SZ.t)
  (param: U32.t{U32.v param < 32})
  (nvals: SZ.t)
  (out: A.array I32.t)
  (#p_b: perm)
  (#s: erased (Seq.seq U8.t){Seq.length s == SZ.v byte_len})
  (#start_pos: erased SZ.t{SZ.v start_pos <= BS.total_bits s})
  (#o0: erased (Seq.seq I32.t){Seq.length o0 == SZ.v nvals})
requires
  A.pts_to buf #p_b s **
  R.pts_to bit_pos_ref start_pos **
  A.pts_to out o0 **
  pure (SZ.fits (BS.total_bits s))
returns ok: bool
ensures
  A.pts_to buf #p_b s **
  (exists* end_pos o'.
    R.pts_to bit_pos_ref end_pos **
    A.pts_to out o' **
    pure (
      Seq.length o' == SZ.v nvals /\
      (if ok then (
        match BS.spec_read_rice_block s (SZ.v start_pos) (U32.v param) (SZ.v nvals) with
        | Some (expected, final_pos) ->
          SZ.v end_pos == final_pos /\
          o' `Seq.equal` expected
        | None -> False
      ) else (
        BS.spec_read_rice_block s (SZ.v start_pos) (U32.v param) (SZ.v nvals) == None
      ))
    ))
{
  (* Initialize 64-bit register reservoir from exact bit cursor *bit_pos_ref *)
  let sp = !bit_pos_ref;
  let mut byte_pos = 0sz;
  let mut bit_buf = 0UL;
  let mut bit_cnt = 0ul;
  br_init buf byte_len sp byte_pos bit_buf bit_cnt #p_b #s;

  lemma_rice_limit_u32 param;
  let limit = U32.shift_right 0xfffffffful param;
  let mut q_ref = 0ul;
  let mut r_ref = 0ul;
  let mut idx = 0sz;
  let mut ok_flag = true;

  let init_pos_nat : erased nat = hide (SZ.v start_pos <: nat);
  let mut g_pos = init_pos_nat;
  lemma_rice_inv_init s (SZ.v start_pos) (U32.v param) (SZ.v nvals) o0;

  while (!ok_flag && SZ.lt !idx nvals)
    invariant A.pts_to buf #p_b s
    invariant live byte_pos
    invariant live bit_buf
    invariant live bit_cnt
    invariant live q_ref
    invariant live r_ref
    invariant live idx
    invariant live ok_flag
    invariant live g_pos
    invariant live out
    invariant pure (
      SZ.v (value_of idx) <= SZ.v nvals /\
      Seq.length (value_of out) == SZ.v nvals /\
      (!ok_flag ==> reservoir_inv s (value_of byte_pos) (value_of bit_buf) (value_of bit_cnt) (reveal (value_of g_pos))) /\
      rice_loop_inv s (SZ.v start_pos) (U32.v param) (SZ.v nvals) (SZ.v (value_of idx)) !ok_flag (reveal (value_of g_pos)) (value_of out)
    )
    decreases (if !ok_flag then SZ.v nvals - SZ.v !idx + 1 else 0)
  {
    let vi = !idx;
    let cur_pos = !g_pos;
    with cur_out. assert (A.pts_to out cur_out);
    let u_ok = br_read_unary buf byte_len byte_pos bit_buf bit_cnt limit q_ref #p_b #s #cur_pos;
    if (not u_ok) {
      lemma_rice_inv_fail s (SZ.v start_pos) (U32.v param) (SZ.v nvals) (SZ.v vi) (reveal cur_pos) cur_out;
      ok_flag := false;
    } else {
      let q = !q_ref;
      let pos1 : erased nat = hide ((reveal cur_pos + U32.v q + 1) <: nat);
      let b_ok = br_read_bits buf byte_len byte_pos bit_buf bit_cnt param r_ref #p_b #s #pos1;
      if (not b_ok) {
        lemma_rice_inv_fail s (SZ.v start_pos) (U32.v param) (SZ.v nvals) (SZ.v vi) (reveal cur_pos) cur_out;
        ok_flag := false;
      } else {
        let r = !r_ref;
        let pos2 : erased nat = hide ((reveal pos1 + U32.v param) <: nat);
        lemma_rice_compose param q r;
        let u = U32.add (U32.shift_left q param) r;
        let signed_val = fast_zigzag_decode u;
        lemma_rice_inv_step s (SZ.v start_pos) (U32.v param) (SZ.v nvals) (SZ.v vi) (reveal cur_pos) (reveal pos2) cur_out signed_val;
        out.(vi) <- signed_val;
        g_pos := pos2;
        idx := SZ.add vi 1sz;
      };
    };
  };

  let res_ok = !ok_flag;
  let final_i = !idx;
  let final_g = !g_pos;
  with o'. assert (A.pts_to out o');
  lemma_rice_inv_done s (SZ.v start_pos) (U32.v param) (SZ.v nvals) (SZ.v final_i) res_ok (reveal final_g) o';
  if (res_ok) {
    let bp = !byte_pos;
    let bb = !bit_buf;
    let bc = !bit_cnt;
    lemma_reservoir_pos_bounds s bp bb bc (reveal final_g);
    let final_bit_pos = SZ.sub (SZ.mul 8sz bp) (SZ.uint32_to_sizet bc);
    bit_pos_ref := final_bit_pos;
    true
  } else {
    false
  }
}
#pop-options

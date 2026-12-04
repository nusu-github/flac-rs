module Flac.BitSpec

open FStar.Seq
module Seq = FStar.Seq
module U8  = FStar.UInt8
module U32 = FStar.UInt32
module U64 = FStar.UInt64
module I32 = FStar.Int32
module Int = FStar.Int
module M   = FStar.Math.Lemmas

(**
 * Pure mathematical RFC 9639 §9.2.5 Bitstream & Rice Coding Specification.
 *
 * All definitions are pure, total, and directly auditable against RFC 9639:
 *   - MSB-first bit indexing over a byte buffer `seq U8.t`
 *   - Big-endian `n`-bit integer extraction (`bits_val`)
 *   - Unary decoding with overflow limit (`spec_read_unary`)
 *   - Signed ZigZag bijection (`zigzag_decode` / `zigzag_encode`) over all 2^32 values
 *   - Rice signed residual & Rice block decoding (`spec_read_rice_block`)
 *   - Algebraic splitting/merging/clz lemmas connecting the pure bit spec to a 64-bit bit reservoir
 *)

(* ========================================================================= *)
(* 1. MSB-first bitstream model                                              *)
(* ========================================================================= *)

let total_bits (buf: seq U8.t) : Tot nat = 8 * length buf

(** MSB-first bit at logical bit index `pos`: bit 0 is MSB (bit 7) of buf[0] *)
let bit_at (buf: seq U8.t) (pos: nat{pos < total_bits buf}) : Tot bool =
  let b = U8.v (index buf (pos / 8)) in
  let shift : nat = 7 - (pos % 8) in
  ((b / pow2 shift) % 2) = 1

let bit_to_nat (b: bool) : Tot (x:nat{x < 2}) = if b then 1 else 0

(** Big-endian unsigned integer formed by `len` bits starting at `pos` *)
let rec bits_val (buf: seq U8.t) (pos: nat) (len: nat{pos + len <= total_bits buf})
  : Tot nat (decreases len) =
  if len = 0 then 0
  else
    2 * bits_val buf pos (len - 1) + bit_to_nat (bit_at buf (pos + len - 1))

(** Upper bound: `bits_val buf pos len < pow2 len` *)
let rec lemma_bits_val_bound (buf: seq U8.t) (pos: nat) (len: nat{pos + len <= total_bits buf})
  : Lemma (ensures bits_val buf pos len < pow2 len) (decreases len) =
  if len = 0 then ()
  else lemma_bits_val_bound buf pos (len - 1)

(** Concatenation / splitting theorem:
    bits_val buf pos (n + m) == bits_val buf pos n * pow2 m + bits_val buf (pos + n) m *)
let rec lemma_bits_val_split
  (buf: seq U8.t)
  (pos: nat)
  (n: nat)
  (m: nat{pos + n + m <= total_bits buf})
  : Lemma
    (ensures bits_val buf pos (n + m) == bits_val buf pos n * pow2 m + bits_val buf (pos + n) m)
    (decreases m) =
  if m = 0 then ()
  else begin
    lemma_bits_val_split buf pos n (m - 1);
    assert (pos + (n + m) - 1 == pos + n + (m - 1));
    assert (2 * (bits_val buf pos n * pow2 (m - 1)) == bits_val buf pos n * pow2 m)
  end

(** Single byte alignment theorem: 8 bits starting at byte boundary `8 * byte_idx` equal `U8.v buf[byte_idx]` *)
#push-options "--fuel 1 --ifuel 0 --z3rlimit 20"
private let rec byte_prefix_val (b: nat{b < 256}) (k: nat{k <= 8}) : Tot nat (decreases k) =
  if k = 0 then 0
  else 2 * byte_prefix_val b (k - 1) + ((b / pow2 (8 - k)) % 2)

private let rec lemma_byte_prefix_eq (b: nat{b < 256}) (k: nat{k <= 8})
  : Lemma
    (ensures byte_prefix_val b k == b / pow2 (8 - k))
    (decreases k) =
  if k = 0 then begin
    assert_norm (pow2 8 == 256);
    M.small_div b 256
  end else begin
    lemma_byte_prefix_eq b (k - 1);
    let p : pos = pow2 (8 - k) in
    assert (pow2 (8 - (k - 1)) == 2 * p);
    M.division_multiplication_lemma b p 2;
    assert ((b / p) / 2 == b / (2 * p));
    M.lemma_div_mod (b / p) 2
  end

private let rec lemma_bits_val_matches_byte_prefix
  (buf: seq U8.t)
  (byte_idx: nat{byte_idx < length buf})
  (k: nat{k <= 8})
  : Lemma
    (ensures bits_val buf (8 * byte_idx) k == byte_prefix_val (U8.v (index buf byte_idx)) k)
    (decreases k) =
  if k = 0 then ()
  else begin
    lemma_bits_val_matches_byte_prefix buf byte_idx (k - 1);
    let pos = 8 * byte_idx + (k - 1) in
    M.lemma_div_plus (k - 1) byte_idx 8;
    M.small_div (k - 1) 8;
    M.lemma_mod_plus (k - 1) byte_idx 8;
    M.small_mod (k - 1) 8;
    assert (pos / 8 == byte_idx);
    assert (pos % 8 == k - 1);
    assert (7 - (pos % 8) == 8 - k)
  end

let lemma_bits_val_byte (buf: seq U8.t) (byte_idx: nat{byte_idx < length buf})
  : Lemma (ensures bits_val buf (8 * byte_idx) 8 == U8.v (index buf byte_idx)) =
  lemma_bits_val_matches_byte_prefix buf byte_idx 8;
  lemma_byte_prefix_eq (U8.v (index buf byte_idx)) 8;
  assert_norm (pow2 0 == 1)
#pop-options

(** Zero equivalence: `bits_val buf pos len == 0` iff all `len` bits at `[pos .. pos+len)` are false *)
#push-options "--fuel 1 --ifuel 0 --z3rlimit 15"
let rec lemma_bits_val_zero_iff
  (buf: seq U8.t)
  (pos: nat)
  (len: nat{pos + len <= total_bits buf})
  : Lemma
    (ensures (bits_val buf pos len == 0 <==> (forall (k: nat). k < len ==> bit_at buf (pos + k) == false)))
    (decreases len) =
  if len = 0 then ()
  else begin
    lemma_bits_val_zero_iff buf pos (len - 1);
    assert (bits_val buf pos len == 2 * bits_val buf pos (len - 1) + bit_to_nat (bit_at buf (pos + (len - 1))));
    let aux_fwd () : Lemma (requires bits_val buf pos len == 0)
                           (ensures forall (k: nat). k < len ==> bit_at buf (pos + k) == false) =
      assert (bits_val buf pos (len - 1) == 0);
      assert (bit_at buf (pos + (len - 1)) == false)
    in
    let aux_bwd () : Lemma (requires forall (k: nat). k < len ==> bit_at buf (pos + k) == false)
                           (ensures bits_val buf pos len == 0) =
      assert (bit_at buf (pos + (len - 1)) == false);
      assert (forall (k: nat). k < len - 1 ==> bit_at buf (pos + k) == false)
    in
    FStar.Classical.move_requires aux_fwd ();
    FStar.Classical.move_requires aux_bwd ()
  end
#pop-options

(** CLZ arithmetic bridge theorem:
    If `w = bits_val buf pos cnt * pow2 (64 - cnt)` and `pow2 (63 - z) <= w < pow2 (64 - z)` (i.e. z = clz64(w)),
    then:
      1. `z < cnt` (stop bit is guaranteed to be within the `cnt` buffered bits)
      2. all `z` bits at `[pos .. pos + z)` are `false`
      3. bit at `pos + z` is `true` (the unary stop bit!)
      4. shifting `w` left by `z + 1` leaves exact reservoir for `[pos + z + 1 .. pos + cnt)` *)
#push-options "--fuel 1 --ifuel 0 --z3rlimit 30"
let lemma_clz_bits_spec
  (buf: seq U8.t)
  (pos: nat)
  (cnt: nat{cnt <= 64 /\ pos + cnt <= total_bits buf})
  (z: nat{z < 64})
  : Lemma
    (requires (
      let w = bits_val buf pos cnt * pow2 (64 - cnt) in
      pow2 (63 - z) <= w /\ w < pow2 (64 - z)))
    (ensures (
      z < cnt /\
      (forall (k: nat). k < z ==> bit_at buf (pos + k) == false) /\
      bit_at buf (pos + z) == true)) =
  let w = bits_val buf pos cnt * pow2 (64 - cnt) in
  assert (bits_val buf pos cnt > 0);
  assert (w >= pow2 (64 - cnt));
  (* Prove z < cnt: if z >= cnt then 64 - z <= 64 - cnt so pow2 (64 - z) <= pow2 (64 - cnt) <= w, contradiction *)
  if z >= cnt then begin
    M.pow2_le_compat (64 - cnt) (64 - z);
    assert False
  end;
  assert (z < cnt);
  let rem_cnt : nat = cnt - (z + 1) in
  lemma_bits_val_split buf pos (z + 1) rem_cnt;
  let head = bits_val buf pos (z + 1) in
  let tail = bits_val buf (pos + z + 1) rem_cnt in
  lemma_bits_val_bound buf (pos + z + 1) rem_cnt;
  M.pow2_plus rem_cnt (64 - cnt);
  assert (pow2 rem_cnt * pow2 (64 - cnt) == pow2 (63 - z));
  assert (w == head * pow2 (63 - z) + tail * pow2 (64 - cnt));
  assert (tail * pow2 (64 - cnt) < pow2 (63 - z));
  (* Therefore head must be 1! *)
  assert (head >= 1);
  assert (head < 2);
  assert (head == 1);
  assert (head == 2 * bits_val buf pos z + bit_to_nat (bit_at buf (pos + z)));
  assert (bits_val buf pos z == 0);
  assert (bit_at buf (pos + z) == true);
  lemma_bits_val_zero_iff buf pos z
#pop-options

(* ========================================================================= *)
(* 2. Reservoir arithmetic lemmas (read_bits, shift_left, refill_byte)       *)
(* ========================================================================= *)

#push-options "--fuel 1 --ifuel 0 --z3rlimit 25"
let lemma_reservoir_read_top
  (buf: seq U8.t)
  (pos: nat)
  (cnt: nat{cnt <= 64 /\ pos + cnt <= total_bits buf})
  (n: nat{1 <= n /\ n <= cnt})
  : Lemma
    (ensures (
      let w = bits_val buf pos cnt * pow2 (64 - cnt) in
      w < pow2 64 /\
      w / pow2 (64 - n) == bits_val buf pos n /\
      (n < 64 ==> (w * pow2 n) % pow2 64 == bits_val buf (pos + n) (cnt - n) * pow2 (64 - (cnt - n))))) =
  let w = bits_val buf pos cnt * pow2 (64 - cnt) in
  lemma_bits_val_bound buf pos cnt;
  M.pow2_plus cnt (64 - cnt);
  assert (w < pow2 64);
  let rem : nat = cnt - n in
  lemma_bits_val_split buf pos n rem;
  let hi = bits_val buf pos n in
  let lo = bits_val buf (pos + n) rem in
  lemma_bits_val_bound buf (pos + n) rem;
  M.pow2_plus rem (64 - cnt);
  assert (pow2 rem * pow2 (64 - cnt) == pow2 (64 - n));
  assert (w == hi * pow2 (64 - n) + lo * pow2 (64 - cnt));
  assert (lo * pow2 (64 - cnt) < pow2 (64 - n));
  M.lemma_div_plus (lo * pow2 (64 - cnt)) hi (pow2 (64 - n));
  M.small_div (lo * pow2 (64 - cnt)) (pow2 (64 - n));
  assert (w / pow2 (64 - n) == hi);
  if n < 64 then begin
    M.pow2_plus (64 - n) n;
    M.pow2_plus (64 - cnt) n;
    M.distributivity_add_left (hi * pow2 (64 - n)) (lo * pow2 (64 - cnt)) (pow2 n);
    M.paren_mul_right hi (pow2 (64 - n)) (pow2 n);
    M.paren_mul_right lo (pow2 (64 - cnt)) (pow2 n);
    assert (w * pow2 n == hi * pow2 64 + lo * pow2 (64 - rem));
    M.lemma_mod_plus (lo * pow2 (64 - rem)) hi (pow2 64);
    M.pow2_plus rem (64 - rem);
    assert (lo * pow2 (64 - rem) < pow2 64);
    M.small_mod (lo * pow2 (64 - rem)) (pow2 64)
  end

let lemma_reservoir_refill_byte
  (buf: seq U8.t)
  (pos: nat)
  (cnt: nat{cnt <= 56})
  (byte_idx: nat{byte_idx < length buf /\ pos + cnt == 8 * byte_idx})
  : Lemma
    (ensures (
      let w = bits_val buf pos cnt * pow2 (64 - cnt) in
      let b = U8.v (index buf byte_idx) in
      w < pow2 64 /\
      b * pow2 (56 - cnt) < pow2 64 /\
      w + b * pow2 (56 - cnt) < pow2 64 /\
      w + b * pow2 (56 - cnt) == bits_val buf pos (cnt + 8) * pow2 (64 - (cnt + 8)))) =
  let w = bits_val buf pos cnt * pow2 (64 - cnt) in
  let b = U8.v (index buf byte_idx) in
  lemma_bits_val_byte buf byte_idx;
  lemma_bits_val_split buf pos cnt 8;
  assert (bits_val buf pos (cnt + 8) == bits_val buf pos cnt * pow2 8 + b);
  M.pow2_plus 8 (56 - cnt);
  assert (pow2 8 * pow2 (56 - cnt) == pow2 (64 - cnt));
  assert (w + b * pow2 (56 - cnt) == bits_val buf pos (cnt + 8) * pow2 (56 - cnt));
  lemma_bits_val_bound buf pos (cnt + 8);
  M.pow2_plus (cnt + 8) (56 - cnt);
  assert (bits_val buf pos (cnt + 8) * pow2 (56 - cnt) < pow2 64);
  M.pow2_plus 8 (56 - cnt);
  assert (b < pow2 8);
  assert (b * pow2 (56 - cnt) < pow2 (64 - cnt));
  M.pow2_le_compat 64 (64 - cnt)

let lemma_reservoir_refill_chunk
  (buf: seq U8.t)
  (pos: nat)
  (cnt: nat)
  (add_bits: nat{1 <= add_bits /\ cnt + add_bits <= 64 /\ pos + cnt + add_bits <= total_bits buf})
  : Lemma
    (ensures (
      let w = bits_val buf pos cnt * pow2 (64 - cnt) in
      let chunk = bits_val buf (pos + cnt) add_bits in
      let sh = 64 - (cnt + add_bits) in
      w < pow2 64 /\
      chunk * pow2 sh < pow2 64 /\
      w + chunk * pow2 sh < pow2 64 /\
      w + chunk * pow2 sh == bits_val buf pos (cnt + add_bits) * pow2 sh)) =
  let w = bits_val buf pos cnt * pow2 (64 - cnt) in
  let chunk = bits_val buf (pos + cnt) add_bits in
  let sh = 64 - (cnt + add_bits) in
  lemma_bits_val_split buf pos cnt add_bits;
  assert (bits_val buf pos (cnt + add_bits) == bits_val buf pos cnt * pow2 add_bits + chunk);
  M.pow2_plus add_bits sh;
  assert (pow2 add_bits * pow2 sh == pow2 (64 - cnt));
  M.distributivity_add_left (bits_val buf pos cnt * pow2 add_bits) chunk (pow2 sh);
  M.paren_mul_right (bits_val buf pos cnt) (pow2 add_bits) (pow2 sh);
  assert (w + chunk * pow2 sh == bits_val buf pos (cnt + add_bits) * pow2 sh);
  lemma_bits_val_bound buf pos (cnt + add_bits);
  M.pow2_plus (cnt + add_bits) sh;
  assert (bits_val buf pos (cnt + add_bits) * pow2 sh < pow2 64);
  lemma_bits_val_bound buf (pos + cnt) add_bits;
  M.pow2_plus add_bits sh;
  assert (chunk * pow2 sh < pow2 (64 - cnt));
  M.pow2_le_compat 64 (64 - cnt)
#pop-options

(* ========================================================================= *)
(* 3. RFC 9639 §9.2.5 Unary, ZigZag, and Rice Coding Specifications          *)
(* ========================================================================= *)

let bits_val_u32 (buf: seq U8.t) (pos: nat) (n: nat{n <= 32 /\ pos + n <= total_bits buf})
  : Tot (r:U32.t{U32.v r == bits_val buf pos n /\ U32.v r < pow2 n}) =
  lemma_bits_val_bound buf pos n;
  M.pow2_le_compat 32 n;
  U32.uint_to_t (bits_val buf pos n)

(** Read `n` bits (0 <= n <= 32) big-endian; returns None on EOF *)
let spec_read_bits (buf: seq U8.t) (pos: nat) (n: nat{n <= 32})
  : Tot (o:option (U32.t & nat){Some? o ==> U32.v (fst (Some?.v o)) < pow2 n}) =
  if pos + n <= total_bits buf then
    Some (bits_val_u32 buf pos n, pos + n)
  else None

(** Unary decoding: count consecutive `false` bits up to `limit`, followed by a `true` stop bit.
    Returns `Some (q, pos + q + 1)` with `q <= limit`, or `None` on EOF or `q > limit`. *)
let rec spec_read_unary_aux
  (buf: seq U8.t)
  (pos: nat)
  (acc: nat)
  (limit: nat)
  : Tot (o:option (nat & nat){Some? o ==> fst (Some?.v o) <= limit})
  (decreases (if acc <= limit then limit - acc + 1 else 0)) =
  if acc > limit then None
  else if pos >= total_bits buf then None
  else if bit_at buf pos then Some (acc, pos + 1)
  else spec_read_unary_aux buf (pos + 1) (acc + 1) limit

let spec_read_unary (buf: seq U8.t) (pos: nat) (limit: nat)
  : Tot (o:option (nat & nat){Some? o ==> fst (Some?.v o) <= limit}) =
  spec_read_unary_aux buf pos 0 limit

(** Skipping `k` verified zero bits advances `spec_read_unary_aux` cleanly *)
#restart-solver
#push-options "--fuel 1 --ifuel 0 --z3rlimit 10"
let lemma_unary_step (buf: seq U8.t) (pos acc limit: nat)
  : Lemma
    (requires acc <= limit /\ pos < total_bits buf /\ bit_at buf pos == false)
    (ensures spec_read_unary_aux buf pos acc limit == spec_read_unary_aux buf (pos + 1) (acc + 1) limit) =
  ()

let lemma_unary_stop (buf: seq U8.t) (pos acc limit: nat)
  : Lemma
    (requires acc <= limit /\ pos < total_bits buf /\ bit_at buf pos == true)
    (ensures spec_read_unary_aux buf pos acc limit == Some (acc, pos + 1)) =
  ()

let lemma_unary_over_limit (buf: seq U8.t) (pos acc limit: nat)
  : Lemma
    (requires acc > limit)
    (ensures spec_read_unary_aux buf pos acc limit == None) =
  ()

let lemma_unary_eof (buf: seq U8.t) (pos acc limit: nat)
  : Lemma
    (requires pos >= total_bits buf)
    (ensures spec_read_unary_aux buf pos acc limit == None) =
  ()
#pop-options

#restart-solver
#push-options "--fuel 0 --ifuel 0 --z3rlimit 15"
let rec lemma_unary_skip_zeros
  (buf: seq U8.t)
  (pos: nat)
  (k: nat{pos + k <= total_bits buf})
  (acc: nat)
  (limit: nat)
  : Lemma
    (requires
      acc + k <= limit + 1 /\
      (forall (j: nat). j < k ==> bit_at buf (pos + j) == false))
    (ensures
      spec_read_unary_aux buf pos acc limit ==
      spec_read_unary_aux buf (pos + k) (acc + k) limit)
    (decreases k) =
  if k = 0 then ()
  else begin
    assert (bit_at buf (pos + 0) == false);
    lemma_unary_step buf pos acc limit;
    let aux (j: nat{j < k - 1}) : Lemma (bit_at buf (pos + 1 + j) == false) =
      assert (pos + 1 + j == pos + (j + 1))
    in
    FStar.Classical.forall_intro aux;
    lemma_unary_skip_zeros buf (pos + 1) (k - 1) (acc + 1) limit;
    assert (pos + 1 + (k - 1) == pos + k);
    assert (acc + 1 + (k - 1) == acc + k)
  end
#pop-options

(** RFC 9639 §9.2.5 ZigZag decoding: unsigned 32-bit -> signed 32-bit
    0 -> 0, 1 -> -1, 2 -> 1, 3 -> -2, ..., 0xFFFFFFFE -> 2^31-1, 0xFFFFFFFF -> -2^31 *)
let zigzag_decode_math (u: nat{u < pow2 32}) : Tot (Int.int_t 32) =
  assert_norm (pow2 31 == 2147483648);
  assert_norm (pow2 32 == 4294967296);
  if u % 2 = 0 then (u / 2)
  else -((u / 2) + 1)

let zigzag_decode (u: U32.t) : Tot I32.t =
  I32.int_to_t (zigzag_decode_math (U32.v u))

let zigzag_encode_math (s: Int.int_t 32) : Tot (x:nat{x < pow2 32}) =
  assert_norm (pow2 31 == 2147483648);
  assert_norm (pow2 32 == 4294967296);
  if s >= 0 then 2 * s
  else 2 * (-s) - 1

let zigzag_encode (s: I32.t) : Tot U32.t =
  U32.uint_to_t (zigzag_encode_math (I32.v s))

(** Theorem: ZigZag is an exact bijection over all 2^32 values (including INT32_MIN) *)
let lemma_zigzag_bijection_1 (s: I32.t)
  : Lemma (ensures zigzag_decode (zigzag_encode s) == s) =
  assert_norm (pow2 31 == 2147483648);
  assert_norm (pow2 32 == 4294967296);
  I32.v_inj (zigzag_decode (zigzag_encode s)) s

let lemma_zigzag_bijection_2 (u: U32.t)
  : Lemma (ensures zigzag_encode (zigzag_decode u) == u) =
  assert_norm (pow2 31 == 2147483648);
  assert_norm (pow2 32 == 4294967296);
  U32.v_inj (zigzag_encode (zigzag_decode u)) u

(** RFC 9639 Rice signed residual:
    1. Read unary quotient `q` with `q <= (2^32 - 1) / 2^param` (so `q * 2^param + r < 2^32`)
    2. Read `param` LSB bits `r`
    3. Fold `(q << param) | r` via ZigZag into `I32.t` *)
let rice_limit (param: nat{param < 32}) : Tot nat =
  (pow2 32 - 1) / pow2 param

#push-options "--fuel 0 --ifuel 0 --z3rlimit 15"
let lemma_rice_u32_bound
  (param: nat{param < 32})
  (q: nat{q <= rice_limit param})
  (r: nat{r < pow2 param})
  : Lemma (q * pow2 param + r < pow2 32) =
  let p = pow2 param in
  let hi : pos = pow2 (32 - param) in
  M.pow2_plus param (32 - param);
  assert (pow2 32 == p * hi);
  assert (pow2 32 - 1 == (p - 1) + (hi - 1) * p);
  M.lemma_div_plus (p - 1) (hi - 1) p;
  M.small_div (p - 1) p;
  assert (rice_limit param == hi - 1);
  M.lemma_mult_le_right p q (hi - 1);
  assert (q * p <= (hi - 1) * p)
#pop-options

let rice_compose_u32
  (param: nat{param < 32})
  (q: nat{q <= rice_limit param})
  (r: nat{r < pow2 param})
  : Tot (u:U32.t{U32.v u == q * pow2 param + r}) =
  lemma_rice_u32_bound param q r;
  U32.uint_to_t (q * pow2 param + r)

let spec_read_rice_signed
  (buf: seq U8.t)
  (pos: nat)
  (param: nat{param < 32})
  : Tot (option (I32.t & nat)) =
  let lim = rice_limit param in
  match spec_read_unary buf pos lim with
  | None -> None
  | Some (q, pos1) ->
    (match spec_read_bits buf pos1 param with
     | None -> None
     | Some (r, pos2) ->
       let u = rice_compose_u32 param q (U32.v r) in
       Some (zigzag_decode u, pos2))

(** Read `nvals` consecutive Rice-coded signed residuals *)
let rec spec_read_rice_block
  (buf: seq U8.t)
  (pos: nat)
  (param: nat{param < 32})
  (nvals: nat)
  : Tot (o:option (seq I32.t & nat){Some? o ==> length (fst (Some?.v o)) == nvals})
  (decreases nvals) =
  if nvals = 0 then Some (Seq.empty, pos)
  else
    match spec_read_rice_signed buf pos param with
    | None -> None
    | Some (v, pos1) ->
      (match spec_read_rice_block buf pos1 param (nvals - 1) with
       | None -> None
       | Some (rest, pos2) -> Some (cons v rest, pos2))

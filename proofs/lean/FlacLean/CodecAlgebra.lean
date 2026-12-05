/-!
# FLAC-rs Codec Algebra (`FlacLean.CodecAlgebra`)

Pure Lean 4 (`Init`-only, zero Mathlib/FloatLib imports) machine-checked proofs of
RFC 9639 / `xiph/flac` 1.5.0 integer and bitvector codec algebra:

1. **Stereo Channel Decorrelation** (`INDEPENDENT`, `LEFT_SIDE`, `RIGHT_SIDE`, `MID_SIDE`):
   - Exact round-trip bijections over `Int` using floor division (`Int.ediv · 2` / `Int.emod · 2`).
   - Bounded `4 ≤ bps ≤ 32` range preservation (including 33-bit side channel at `bps = 32`).
   - Concrete `BitVec 64` bitwise `(mid <<< 1) ||| (side &&& 1#64)` sum recovery and round-trip.
2. **FIXED (Orders `0..4`) & LPC (Orders `1..32`, arbitrary `qlp_shift ≥ 0`) Predictors**:
   - Exact finite-difference FIXED and FIR LPC encode/restore round-trip bijectivity over arbitrary
     finite signal lengths `List Int`.
   - Exact LPC accumulator overflow-freedom bounds: uniform (`|sum| ≤ 32 * 2^14 * 2^32 = 2^51 < 2^63`),
     L1-norm (`FLAC__lpc_max_prediction_value_before_shift`), and exact asymmetric two's-complement
     (`-2^51 + 2^19 ≤ sum ≤ 2^51`, strictly inside `[-2^63, 2^63 - 1]`).
3. **Rice/Rice2 Zigzag Folding & UTF-8-Like Variable-Length Coding**:
   - Exact bijections over `Int ↔ Nat` and `BitVec 32` (`i32::MIN ↔ u32::MAX`), arithmetic bridges,
     and Rice quotient/remainder split-recombine bounds.
   - Exact 1–6 byte (31-bit, `< 2^31`) and 1–7 byte (36-bit, `< 2^36`) canonical UTF-8-like
     encode/decode round-trip, injectivity, length bounds, compatibility, and invalid-lead rejection.
4. **CRC-8 (`0x07`) & CRC-16 (`0x8005`) Algebraic Specification**:
   - Bitwise GF(2) MSB-first 8-bit step specification, pure-kernel XOR-linearity (zero external
     SAT/compiler trust), single-byte lookup-table equivalence, stream concatenation linearity,
     and concrete `rfl` golden checks matching `FLAC__crc8_table`, `FLAC__crc16_table[0]`,
     and `"123456789"` (`0xF4` / `0xFEE8`).

All proofs depend ONLY on subsets of Lean's standard 3 axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace FlacLean.CodecAlgebra

private theorem int_ediv_eq_div (x y : Int) : Int.ediv x y = x / y := rfl
private theorem int_emod_eq_mod (x y : Int) : Int.emod x y = x % y := rfl

/-!
## Section 1: Stereo Channel Decorrelation (RFC 9639 §9.1.1 / `channels.rs`)
-/

inductive StereoMode where
  | independent
  | leftSide
  | rightSide
  | midSide
  deriving DecidableEq, Repr

/-- Exact mathematical stereo decorrelation using floor division `Int.ediv · 2`. -/
def stereoEncode (mode : StereoMode) (l r : Int) : Int × Int :=
  match mode with
  | .independent => (l, r)
  | .leftSide    => (l, l - r)
  | .rightSide   => (l - r, r)
  | .midSide     => (Int.ediv (l + r) 2, l - r)

/-- Exact mathematical stereo restoration using floor division `Int.ediv · 2` and `Int.emod · 2`. -/
def stereoDecode (mode : StereoMode) (c0 c1 : Int) : Int × Int :=
  match mode with
  | .independent => (c0, c1)
  | .leftSide    => (c0, c0 - c1)
  | .rightSide   => (c1 + c0, c1)
  | .midSide     =>
    let midShifted := 2 * c0 + Int.emod c1 2
    (Int.ediv (midShifted + c1) 2, Int.ediv (midShifted - c1) 2)

/-- Two's-complement signed `b`-bit integer range `[-2^(b-1), 2^(b-1) - 1]`. -/
def inSignedBits (b : Nat) (x : Int) : Prop :=
  -(2 : Int) ^ (b - 1) ≤ x ∧ x ≤ (2 : Int) ^ (b - 1) - 1

/-- Exact stereo side-channel difference range `[-(2^b - 1), 2^b - 1]`. -/
def inSideRange (b : Nat) (s : Int) : Prop :=
  -((2 : Int) ^ b - 1) ≤ s ∧ s ≤ (2 : Int) ^ b - 1

/-- Bitwise `BitVec 64` MID_SIDE encode (mirrors `channels.rs` 33-bit-safe `i64` path). -/
def midSideEncodeBV64 (l r : BitVec 64) : BitVec 64 × BitVec 64 :=
  ((l + r).sshiftRight 1, l - r)

/-- Bitwise `BitVec 64` MID_SIDE decode using `(mid <<< 1) ||| (side &&& 1#64)`. -/
def midSideDecodeBV64 (mid side : BitVec 64) : BitVec 64 × BitVec 64 :=
  let midShifted := (mid <<< 1) ||| (side &&& 1#64)
  ((midShifted + side).sshiftRight 1, (midShifted - side).sshiftRight 1)

theorem stereo_decode_encode_int (mode : StereoMode) (l r : Int) :
    stereoDecode mode (stereoEncode mode l r).1 (stereoEncode mode l r).2 = (l, r) := by
  cases mode <;> simp [stereoEncode, stereoDecode, int_ediv_eq_div, int_emod_eq_mod] <;> omega

theorem stereo_encode_decode_int (mode : StereoMode) (c0 c1 : Int) :
    stereoEncode mode (stereoDecode mode c0 c1).1 (stereoDecode mode c0 c1).2 = (c0, c1) := by
  cases mode <;> simp [stereoEncode, stereoDecode, int_ediv_eq_div, int_emod_eq_mod] <;> omega

private theorem two_pow_pred_mul (b : Nat) (hb : 1 ≤ b) :
    (2 : Int) ^ b = 2 * (2 : Int) ^ (b - 1) := by
  have h : b = (b - 1) + 1 := by omega
  conv => lhs; rw [h]
  rw [Int.pow_succ]
  omega

theorem stereo_left_side_bounds (b : Nat) (hb : 4 ≤ b ∧ b ≤ 32) (l r : Int)
    (hl : inSignedBits b l) (hr : inSignedBits b r) :
    inSignedBits b (stereoEncode .leftSide l r).1 ∧
    inSideRange b (stereoEncode .leftSide l r).2 ∧
    inSignedBits (b + 1) (stereoEncode .leftSide l r).2 := by
  have hpow : (2 : Int) ^ b = 2 * (2 : Int) ^ (b - 1) := two_pow_pred_mul b (by omega)
  simp only [stereoEncode, inSignedBits, inSideRange, Nat.add_sub_cancel] at hl hr ⊢
  omega

theorem stereo_right_side_bounds (b : Nat) (hb : 4 ≤ b ∧ b ≤ 32) (l r : Int)
    (hl : inSignedBits b l) (hr : inSignedBits b r) :
    inSideRange b (stereoEncode .rightSide l r).1 ∧
    inSignedBits (b + 1) (stereoEncode .rightSide l r).1 ∧
    inSignedBits b (stereoEncode .rightSide l r).2 := by
  have hpow : (2 : Int) ^ b = 2 * (2 : Int) ^ (b - 1) := two_pow_pred_mul b (by omega)
  simp only [stereoEncode, inSignedBits, inSideRange, Nat.add_sub_cancel] at hl hr ⊢
  omega

theorem stereo_mid_side_bounds (b : Nat) (hb : 4 ≤ b ∧ b ≤ 32) (l r : Int)
    (hl : inSignedBits b l) (hr : inSignedBits b r) :
    inSignedBits b (stereoEncode .midSide l r).1 ∧
    inSideRange b (stereoEncode .midSide l r).2 ∧
    inSignedBits (b + 1) (stereoEncode .midSide l r).2 := by
  have hpow : (2 : Int) ^ b = 2 * (2 : Int) ^ (b - 1) := two_pow_pred_mul b (by omega)
  simp only [stereoEncode, inSignedBits, inSideRange, Nat.add_sub_cancel, int_ediv_eq_div] at hl hr ⊢
  omega

theorem stereo_side_bounds_32bit (l r : Int)
    (hl : inSignedBits 32 l) (hr : inSignedBits 32 r) :
    inSignedBits 32 (stereoEncode .midSide l r).1 ∧
    inSideRange 32 (stereoEncode .midSide l r).2 ∧
    inSignedBits 33 (stereoEncode .midSide l r).2 :=
  stereo_mid_side_bounds 32 ⟨by omega, by omega⟩ l r hl hr

private theorem bv64_one_getElem_succ (k : Nat) (hk : k + 1 < 64) :
    (1#64 : BitVec 64)[k + 1] = false := by
  rw [BitVec.getElem_eq_testBit_toNat]
  change (1 : Nat).testBit (k + 1) = false
  rw [Nat.testBit_succ]
  simp [Nat.testBit]

private theorem bv64_and_one_eq_ite (s : BitVec 64) :
    s &&& 1#64 = if s[0] then 1#64 else 0#64 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  cases hs : s[0]
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getElem_and, BitVec.getElem_zero]
    cases i with
    | zero => simp [hs]
    | succ k => simp [bv64_one_getElem_succ k hi]
  · simp only [↓reduceIte, BitVec.getElem_and]
    cases i with
    | zero => simp [hs]
    | succ k => simp [bv64_one_getElem_succ k hi]

private theorem bv64_and_one_toInt (s : BitVec 64) :
    (s &&& 1#64).toInt = Int.emod s.toInt 2 := by
  rw [bv64_and_one_eq_ite, int_emod_eq_mod]
  have hlsb : s[0] = decide (s.toNat % 2 = 1) := by
    simp [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
  have htoInt := BitVec.toInt_eq_toNat_cond s
  have h0 : (0#64 : BitVec 64).toInt = 0 := rfl
  have h1 : (1#64 : BitVec 64).toInt = 1 := rfl
  cases hs : s[0] <;> rw [hs] at hlsb
  · have hmod : s.toNat % 2 = 0 := by
      have : ¬ (s.toNat % 2 = 1) := by simpa using hlsb.symm
      omega
    simp only [Bool.false_eq_true, ↓reduceIte, h0]
    rw [htoInt]
    split <;> omega
  · have hmod : s.toNat % 2 = 1 := by simpa using hlsb.symm
    simp only [↓reduceIte, h1]
    rw [htoInt]
    split <;> omega

private theorem bv64_shl1_eq_add (m : BitVec 64) : m <<< 1 = m + m := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq]
  omega

private theorem nat_or_one_of_even (a : Nat) (heven : a % 2 = 0) :
    a ||| 1 = a + 1 := by
  apply Nat.eq_of_testBit_eq
  intro k
  cases k with
  | zero =>
    rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero]
    have h01 : (a + 1) % 2 = 1 := by omega
    simp [heven, h01]
  | succ k' =>
    rw [Nat.testBit_or]
    have h1k : (1 : Nat).testBit (k' + 1) = false := by
      rw [Nat.testBit_succ]; simp [Nat.testBit]
    rw [h1k, Bool.or_false]
    have hdiv : (a + 1) / 2 = a / 2 := by omega
    rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]

private theorem bv64_shl1_or_one_eq_add (m : BitVec 64) :
    (m <<< 1) ||| 1#64 = (m <<< 1) + 1#64 := by
  apply BitVec.eq_of_toNat_eq
  have heven : (m <<< 1).toNat % 2 = 0 := by
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  have hlt : (m <<< 1).toNat < 2 ^ 64 := (m <<< 1).isLt
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  rw [BitVec.toNat_or, BitVec.toNat_add, h1, nat_or_one_of_even _ heven]
  omega

private theorem bv64_shl1_or_and1_eq_add (m s : BitVec 64) :
    (m <<< 1) ||| (s &&& 1#64) = (m + m) + (s &&& 1#64) := by
  rw [bv64_and_one_eq_ite]
  cases s[0]
  · simp [bv64_shl1_eq_add]
  · simp only [↓reduceIte]
    rw [bv64_shl1_or_one_eq_add, bv64_shl1_eq_add]

private theorem bv64_toInt_add_no_overflow (x y : BitVec 64)
    (hlo : -(2 : Int) ^ 63 ≤ x.toInt + y.toInt)
    (hhi : x.toInt + y.toInt < (2 : Int) ^ 63) :
    (x + y).toInt = x.toInt + y.toInt := by
  rw [BitVec.toInt_add]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem bv64_toInt_sub_no_overflow (x y : BitVec 64)
    (hlo : -(2 : Int) ^ 63 ≤ x.toInt - y.toInt)
    (hhi : x.toInt - y.toInt < (2 : Int) ^ 63) :
    (x - y).toInt = x.toInt - y.toInt := by
  rw [BitVec.toInt_sub]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem bv64_toInt_sshiftRight1 (x : BitVec 64) :
    (x.sshiftRight 1).toInt = Int.ediv x.toInt 2 := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  rfl

theorem mid_shifted_bitvec64_eq (mid side : BitVec 64)
    (hlo : -(2 : Int) ^ 62 ≤ mid.toInt) (hhi : mid.toInt < (2 : Int) ^ 62) :
    ((mid <<< 1) ||| (side &&& 1#64)).toInt = 2 * mid.toInt + Int.emod side.toInt 2 := by
  rw [bv64_shl1_or_and1_eq_add]
  have h1 : (mid + mid).toInt = mid.toInt + mid.toInt :=
    bv64_toInt_add_no_overflow mid mid (by omega) (by omega)
  have h2 : (side &&& 1#64).toInt = side.toInt % 2 := by
    rw [bv64_and_one_toInt, int_emod_eq_mod]
  have h3 : ((mid + mid) + (side &&& 1#64)).toInt = (mid + mid).toInt + (side &&& 1#64).toInt :=
    bv64_toInt_add_no_overflow (mid + mid) (side &&& 1#64) (by omega) (by omega)
  rw [int_emod_eq_mod]
  omega

private theorem two_pow_le_two_pow_31 (b : Nat) (hb : b ≤ 32) :
    (2 : Int) ^ (b - 1) ≤ (2 : Int) ^ 31 := by
  have h1 : b - 1 ≤ 31 := by omega
  have hnat : 2 ^ (b - 1) ≤ 2 ^ 31 := Nat.pow_le_pow_right (by omega) h1
  exact_mod_cast hnat

theorem mid_side_bitvec64_sum_recovery (b : Nat) (hb : 4 ≤ b ∧ b ≤ 32)
    (l r : BitVec 64)
    (hl : inSignedBits b l.toInt) (hr : inSignedBits b r.toInt) :
    let enc := midSideEncodeBV64 l r
    ((enc.1 <<< 1) ||| (enc.2 &&& 1#64)).toInt = l.toInt + r.toInt := by
  have hpow31 : (2 : Int) ^ (b - 1) ≤ (2 : Int) ^ 31 := two_pow_le_two_pow_31 b hb.2
  simp only [inSignedBits] at hl hr
  simp only [midSideEncodeBV64]
  have hsum : (l + r).toInt = l.toInt + r.toInt :=
    bv64_toInt_add_no_overflow l r (by omega) (by omega)
  have hmid : ((l + r).sshiftRight 1).toInt = (l.toInt + r.toInt) / 2 := by
    rw [bv64_toInt_sshiftRight1, int_ediv_eq_div, hsum]
  have hside : (l - r).toInt = l.toInt - r.toInt :=
    bv64_toInt_sub_no_overflow l r (by omega) (by omega)
  rw [mid_shifted_bitvec64_eq _ _ (by omega) (by omega), hmid, hside, int_emod_eq_mod]
  omega

theorem mid_side_bitvec64_roundtrip (b : Nat) (hb : 4 ≤ b ∧ b ≤ 32)
    (l r : BitVec 64)
    (hl : inSignedBits b l.toInt) (hr : inSignedBits b r.toInt) :
    midSideDecodeBV64 (midSideEncodeBV64 l r).1 (midSideEncodeBV64 l r).2 = (l, r) := by
  have hpow31 : (2 : Int) ^ (b - 1) ≤ (2 : Int) ^ 31 := two_pow_le_two_pow_31 b hb.2
  have hms := mid_side_bitvec64_sum_recovery b hb l r hl hr
  simp only [inSignedBits] at hl hr
  simp only [midSideEncodeBV64, midSideDecodeBV64] at hms ⊢
  have hside : (l - r).toInt = l.toInt - r.toInt :=
    bv64_toInt_sub_no_overflow l r (by omega) (by omega)
  have hadd : ((((l + r).sshiftRight 1 <<< 1) ||| ((l - r) &&& 1#64)) + (l - r)).toInt =
      (l.toInt + r.toInt) + (l.toInt - r.toInt) := by
    rw [bv64_toInt_add_no_overflow _ _ (by omega) (by omega), hms, hside]
  have hsub : ((((l + r).sshiftRight 1 <<< 1) ||| ((l - r) &&& 1#64)) - (l - r)).toInt =
      (l.toInt + r.toInt) - (l.toInt - r.toInt) := by
    rw [bv64_toInt_sub_no_overflow _ _ (by omega) (by omega), hms, hside]
  apply Prod.ext
  · apply BitVec.eq_of_toInt_eq
    simp only
    rw [bv64_toInt_sshiftRight1, int_ediv_eq_div, hadd]
    omega
  · apply BitVec.eq_of_toInt_eq
    simp only
    rw [bv64_toInt_sshiftRight1, int_ediv_eq_div, hsub]
    omega


/-!
## Section 2: FIXED (Orders `0..4`) & LPC (Orders `1..32`, `qlp_shift ≥ 0`) Predictors
-/

/-- Exact FIXED finite-difference prediction for orders `0..=4` (mirrors `predictors.rs`). -/
def fixedPred (order : Nat) (s : Nat → Int) (i : Nat) : Int :=
  match order with
  | 0 => 0
  | 1 => s (i - 1)
  | 2 => 2 * s (i - 1) - s (i - 2)
  | 3 => 3 * s (i - 1) - 3 * s (i - 2) + s (i - 3)
  | _ => 4 * s (i - 1) - 6 * s (i - 2) + 4 * s (i - 3) - s (i - 4)

/-- Encodes finite signal `sig : List Int`: warmup `[0..order-1]` + residuals `[order..n-1]`. -/
def fixedEncode (order : Nat) (sig : List Int) : List Int :=
  List.ofFn (fun (i : Fin sig.length) =>
    if i.val < order then sig[i]
    else sig[i] - fixedPred order (fun k => sig.getD k 0) i.val)

/-- Well-founded sequential FIXED restoration of sample `i` from `enc : List Int`. -/
def fixedRestoreAt (order : Nat) (enc : List Int) (i : Nat) : Int :=
  if i < order then
    enc.getD i 0
  else
    enc.getD i 0 + fixedPred order (fun k =>
      if k < i then fixedRestoreAt order enc k else 0) i
termination_by i

/-- Restores the full finite signal from FIXED warmup + residuals. -/
def fixedRestore (order : Nat) (enc : List Int) : List Int :=
  List.ofFn (fun (i : Fin enc.length) => fixedRestoreAt order enc i.val)

private theorem fixedPred_congr (order i : Nat) (hord : order ≤ 4) (hi : order ≤ i)
    (f g : Nat → Int) (hfg : ∀ k, k < i → f k = g k) :
    fixedPred order f i = fixedPred order g i := by
  match order with
  | 0 => rfl
  | 1 => simp [fixedPred, hfg (i - 1) (by omega)]
  | 2 => simp [fixedPred, hfg (i - 1) (by omega), hfg (i - 2) (by omega)]
  | 3 => simp [fixedPred, hfg (i - 1) (by omega), hfg (i - 2) (by omega), hfg (i - 3) (by omega)]
  | 4 =>
    simp [fixedPred, hfg (i - 1) (by omega), hfg (i - 2) (by omega),
          hfg (i - 3) (by omega), hfg (i - 4) (by omega)]
  | _ + 5 => omega

private theorem list_getD_eq_getElem (xs : List Int) (i : Nat) (hi : i < xs.length) :
    xs.getD i 0 = xs[i] := by
  simp [List.getD, hi]

private theorem fixedEncode_getD (order : Nat) (sig : List Int) (i : Nat) (hi : i < sig.length) :
    (fixedEncode order sig).getD i 0 =
      if i < order then sig[i]
      else sig[i] - fixedPred order (fun k => sig.getD k 0) i := by
  have hi' : i < (fixedEncode order sig).length := by simp [fixedEncode, hi]
  rw [list_getD_eq_getElem (fixedEncode order sig) i hi']
  simp [fixedEncode]

private theorem fixedRestoreAt_fixedEncode (order : Nat) (hord : order ≤ 4) (sig : List Int)
    (i : Nat) (hi : i < sig.length) :
    fixedRestoreAt order (fixedEncode order sig) i = sig[i] := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [fixedRestoreAt, fixedEncode_getD order sig i hi]
    by_cases hlt : i < order
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      have hcongr :
          fixedPred order (fun k => if k < i then fixedRestoreAt order (fixedEncode order sig) k else 0) i =
          fixedPred order (fun k => sig.getD k 0) i := by
        apply fixedPred_congr order i hord (by omega)
        intro k hk
        simp only [hk, ↓reduceIte]
        rw [ih k hk (by omega), list_getD_eq_getElem sig k (by omega)]
      rw [hcongr]
      omega

theorem fixedRestore_fixedEncode (order : Nat) (hord : order ≤ 4) (sig : List Int) :
    fixedRestore order (fixedEncode order sig) = sig := by
  apply List.ext_getElem
  · simp [fixedRestore, fixedEncode]
  · intro i h1 h2
    simp only [fixedRestore, List.getElem_ofFn]
    exact fixedRestoreAt_fixedEncode order hord sig i h2

theorem fixedEncode_fixedRestore (order : Nat) (hord : order ≤ 4) (enc : List Int) :
    fixedEncode order (fixedRestore order enc) = enc := by
  apply List.ext_getElem
  · simp [fixedEncode, fixedRestore]
  · intro i h1 h2
    have hrest_get : (fixedRestore order enc)[i]'(by simp [fixedRestore, h2]) = fixedRestoreAt order enc i := by
      simp [fixedRestore]
    have henc_get : (fixedEncode order (fixedRestore order enc))[i] =
        if i < order then (fixedRestore order enc)[i]'(by simp [fixedRestore, h2])
        else (fixedRestore order enc)[i]'(by simp [fixedRestore, h2]) -
          fixedPred order (fun k => (fixedRestore order enc).getD k 0) i := by
      simp [fixedEncode]
    rw [henc_get, hrest_get]
    by_cases hlt : i < order
    · simp only [hlt, ↓reduceIte]
      rw [fixedRestoreAt]
      simp only [hlt, ↓reduceIte]
      exact list_getD_eq_getElem enc i h2
    · simp only [hlt, ↓reduceIte]
      conv => lhs; arg 1; rw [fixedRestoreAt]
      simp only [hlt, ↓reduceIte]
      rw [list_getD_eq_getElem enc i h2]
      have hcongr :
          fixedPred order (fun k => if k < i then fixedRestoreAt order enc k else 0) i =
          fixedPred order (fun k => (fixedRestore order enc).getD k 0) i := by
        apply fixedPred_congr order i hord (by omega)
        intro k hk
        have hklen : k < (fixedRestore order enc).length := by simp [fixedRestore]; omega
        rw [list_getD_eq_getElem _ k hklen]
        simp [fixedRestore, hk]
      rw [hcongr]
      omega

/-- Exact LPC FIR dot product `∑_{j=0}^{order-1} coeffs[j] * s(i - 1 - j)`. -/
def lpcDotAux : List Int → (Nat → Int) → Nat → Nat → Int
  | [], _, _, _ => 0
  | c :: cs, s, i, j => c * s (i - 1 - j) + lpcDotAux cs s i (j + 1)

def lpcDot (coeffs : List Int) (s : Nat → Int) (i : Nat) : Int :=
  lpcDotAux coeffs s i 0

/-- Exact post-shift LPC prediction `Int.ediv (lpcDot coeffs s i) (2^shift)` (`qlp_shift ≥ 0`). -/
def lpcPred (coeffs : List Int) (shift : Nat) (s : Nat → Int) (i : Nat) : Int :=
  Int.ediv (lpcDot coeffs s i) ((2 : Int) ^ shift)

/-- Encodes finite signal `sig : List Int` with LPC warmup `[0..order-1]` + residuals `[order..n-1]`. -/
def lpcEncode (coeffs : List Int) (shift : Nat) (sig : List Int) : List Int :=
  List.ofFn (fun (i : Fin sig.length) =>
    if i.val < coeffs.length then sig[i]
    else sig[i] - lpcPred coeffs shift (fun k => sig.getD k 0) i.val)

/-- Well-founded sequential LPC restoration of sample `i` from `enc : List Int`. -/
def lpcRestoreAt (coeffs : List Int) (shift : Nat) (enc : List Int) (i : Nat) : Int :=
  if i < coeffs.length then
    enc.getD i 0
  else
    enc.getD i 0 + lpcPred coeffs shift (fun k =>
      if k < i then lpcRestoreAt coeffs shift enc k else 0) i
termination_by i

/-- Restores the full finite signal from LPC warmup + residuals. -/
def lpcRestore (coeffs : List Int) (shift : Nat) (enc : List Int) : List Int :=
  List.ofFn (fun (i : Fin enc.length) => lpcRestoreAt coeffs shift enc i.val)

private theorem lpcDotAux_congr (cs : List Int) (f g : Nat → Int) (i j : Nat)
    (hj : j + cs.length ≤ i) (hfg : ∀ k, k < i → f k = g k) :
    lpcDotAux cs f i j = lpcDotAux cs g i j := by
  induction cs generalizing j with
  | nil => rfl
  | cons c cs ih =>
    simp only [lpcDotAux, List.length_cons] at hj ⊢
    rw [hfg (i - 1 - j) (by omega), ih (j + 1) (by omega)]

private theorem lpcPred_congr (coeffs : List Int) (shift i : Nat) (hi : coeffs.length ≤ i)
    (f g : Nat → Int) (hfg : ∀ k, k < i → f k = g k) :
    lpcPred coeffs shift f i = lpcPred coeffs shift g i := by
  simp only [lpcPred, lpcDot]
  rw [lpcDotAux_congr coeffs f g i 0 (by omega) hfg]

private theorem lpcEncode_getD (coeffs : List Int) (shift : Nat) (sig : List Int)
    (i : Nat) (hi : i < sig.length) :
    (lpcEncode coeffs shift sig).getD i 0 =
      if i < coeffs.length then sig[i]
      else sig[i] - lpcPred coeffs shift (fun k => sig.getD k 0) i := by
  have hi' : i < (lpcEncode coeffs shift sig).length := by simp [lpcEncode, hi]
  rw [list_getD_eq_getElem (lpcEncode coeffs shift sig) i hi']
  simp [lpcEncode]

private theorem lpcRestoreAt_lpcEncode (coeffs : List Int) (shift : Nat) (sig : List Int)
    (i : Nat) (hi : i < sig.length) :
    lpcRestoreAt coeffs shift (lpcEncode coeffs shift sig) i = sig[i] := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [lpcRestoreAt, lpcEncode_getD coeffs shift sig i hi]
    by_cases hlt : i < coeffs.length
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      have hcongr :
          lpcPred coeffs shift (fun k => if k < i then lpcRestoreAt coeffs shift (lpcEncode coeffs shift sig) k else 0) i =
          lpcPred coeffs shift (fun k => sig.getD k 0) i := by
        apply lpcPred_congr coeffs shift i (by omega)
        intro k hk
        simp only [hk, ↓reduceIte]
        rw [ih k hk (by omega), list_getD_eq_getElem sig k (by omega)]
      rw [hcongr]
      omega

theorem lpcRestore_lpcEncode (coeffs : List Int) (shift : Nat) (sig : List Int) :
    lpcRestore coeffs shift (lpcEncode coeffs shift sig) = sig := by
  apply List.ext_getElem
  · simp [lpcRestore, lpcEncode]
  · intro i h1 h2
    simp only [lpcRestore, List.getElem_ofFn]
    exact lpcRestoreAt_lpcEncode coeffs shift sig i h2

theorem lpcEncode_lpcRestore (coeffs : List Int) (shift : Nat) (enc : List Int) :
    lpcEncode coeffs shift (lpcRestore coeffs shift enc) = enc := by
  apply List.ext_getElem
  · simp [lpcEncode, lpcRestore]
  · intro i h1 h2
    have hrest_get : (lpcRestore coeffs shift enc)[i]'(by simp [lpcRestore, h2]) =
        lpcRestoreAt coeffs shift enc i := by
      simp [lpcRestore]
    have henc_get : (lpcEncode coeffs shift (lpcRestore coeffs shift enc))[i] =
        if i < coeffs.length then (lpcRestore coeffs shift enc)[i]'(by simp [lpcRestore, h2])
        else (lpcRestore coeffs shift enc)[i]'(by simp [lpcRestore, h2]) -
          lpcPred coeffs shift (fun k => (lpcRestore coeffs shift enc).getD k 0) i := by
      simp [lpcEncode]
    rw [henc_get, hrest_get]
    by_cases hlt : i < coeffs.length
    · simp only [hlt, ↓reduceIte]
      rw [lpcRestoreAt]
      simp only [hlt, ↓reduceIte]
      exact list_getD_eq_getElem enc i h2
    · simp only [hlt, ↓reduceIte]
      conv => lhs; arg 1; rw [lpcRestoreAt]
      simp only [hlt, ↓reduceIte]
      rw [list_getD_eq_getElem enc i h2]
      have hcongr :
          lpcPred coeffs shift (fun k => if k < i then lpcRestoreAt coeffs shift enc k else 0) i =
          lpcPred coeffs shift (fun k => (lpcRestore coeffs shift enc).getD k 0) i := by
        apply lpcPred_congr coeffs shift i (by omega)
        intro k hk
        have hklen : k < (lpcRestore coeffs shift enc).length := by simp [lpcRestore]; omega
        rw [list_getD_eq_getElem _ k hklen]
        simp [lpcRestore, hk]
      rw [hcongr]
      omega

/-- Sum of absolute values of QLP coefficients (`∑ |c_j|`). -/
def coeffL1Norm : List Int → Nat
  | [] => 0
  | c :: cs => c.natAbs + coeffL1Norm cs

private theorem lpcDotAux_l1_bound (cs : List Int) (s : Nat → Int) (i j maxS : Nat)
    (hj : j + cs.length ≤ i)
    (hs : ∀ k, k < i → (s k).natAbs ≤ maxS) :
    (lpcDotAux cs s i j).natAbs ≤ coeffL1Norm cs * maxS := by
  induction cs generalizing j with
  | nil => simp [lpcDotAux, coeffL1Norm]
  | cons c cs ih =>
    simp only [lpcDotAux, coeffL1Norm, List.length_cons] at hj ⊢
    have hstep : (c * s (i - 1 - j)).natAbs ≤ c.natAbs * maxS := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul_left c.natAbs (hs (i - 1 - j) (by omega))
    have htail := ih (j + 1) (by omega)
    have htri := Int.natAbs_add_le (c * s (i - 1 - j)) (lpcDotAux cs s i (j + 1))
    rw [Nat.add_mul]
    omega

theorem lpcDot_l1_bound (coeffs : List Int) (s : Nat → Int) (i maxS : Nat)
    (hi : coeffs.length ≤ i)
    (hs : ∀ k, k < i → (s k).natAbs ≤ maxS) :
    (lpcDot coeffs s i).natAbs ≤ coeffL1Norm coeffs * maxS :=
  lpcDotAux_l1_bound coeffs s i 0 maxS (by omega) hs

private theorem coeffL1Norm_le_mul (cs : List Int) (maxC : Nat)
    (hc : ∀ c ∈ cs, c.natAbs ≤ maxC) :
    coeffL1Norm cs ≤ cs.length * maxC := by
  induction cs with
  | nil => simp [coeffL1Norm]
  | cons c cs ih =>
    simp only [coeffL1Norm, List.length_cons]
    have hc0 : c.natAbs ≤ maxC := hc c (by simp)
    have hcs : coeffL1Norm cs ≤ cs.length * maxC := ih (fun x hx => hc x (by simp [hx]))
    rw [Nat.succ_mul]
    omega

theorem lpcDot_uniform_bound (coeffs : List Int) (s : Nat → Int) (i maxC maxS : Nat)
    (hi : coeffs.length ≤ i)
    (hc : ∀ c ∈ coeffs, c.natAbs ≤ maxC)
    (hs : ∀ k, k < i → (s k).natAbs ≤ maxS) :
    (lpcDot coeffs s i).natAbs ≤ coeffs.length * (maxC * maxS) := by
  have h1 := lpcDot_l1_bound coeffs s i maxS hi hs
  have h2 := coeffL1Norm_le_mul coeffs maxC hc
  have h3 : coeffL1Norm coeffs * maxS ≤ (coeffs.length * maxC) * maxS :=
    Nat.mul_le_mul_right maxS h2
  rw [Nat.mul_assoc] at h3
  exact Nat.le_trans h1 h3

theorem lpc_accumulator_rfc9639_bound (coeffs : List Int) (s : Nat → Int) (i : Nat)
    (hord : coeffs.length ≤ 32)
    (hi : coeffs.length ≤ i)
    (hc : ∀ c ∈ coeffs, -(2 : Int) ^ 14 ≤ c ∧ c ≤ (2 : Int) ^ 14 - 1)
    (hs : ∀ k, k < i → -(2 : Int) ^ 32 ≤ s k ∧ s k ≤ (2 : Int) ^ 32 - 1) :
    (lpcDot coeffs s i).natAbs ≤ 32 * 2 ^ 14 * 2 ^ 32 ∧
    (lpcDot coeffs s i).natAbs ≤ 2 ^ 51 ∧
    -(2 : Int) ^ 63 ≤ lpcDot coeffs s i ∧
    lpcDot coeffs s i ≤ (2 : Int) ^ 63 - 1 := by
  have hcAbs : ∀ c ∈ coeffs, c.natAbs ≤ 2 ^ 14 := by
    intro c hmem
    have ⟨hlo, hhi⟩ := hc c hmem
    omega
  have hsAbs : ∀ k, k < i → (s k).natAbs ≤ 2 ^ 32 := by
    intro k hk
    have ⟨hlo, hhi⟩ := hs k hk
    omega
  have hbound := lpcDot_uniform_bound coeffs s i (2 ^ 14) (2 ^ 32) hi hcAbs hsAbs
  have hmul : coeffs.length * (2 ^ 14 * 2 ^ 32) ≤ 32 * (2 ^ 14 * 2 ^ 32) :=
    Nat.mul_le_mul_right _ hord
  have habs : (lpcDot coeffs s i).natAbs ≤ 2 ^ 51 := by omega
  refine ⟨by omega, habs, ?_, ?_⟩ <;> omega

private theorem mul_twos_complement_bounds (c s : Int)
    (hc : -(2 : Int) ^ 14 ≤ c ∧ c ≤ (2 : Int) ^ 14 - 1)
    (hs : -(2 : Int) ^ 32 ≤ s ∧ s ≤ (2 : Int) ^ 32 - 1) :
    -(2 : Int) ^ 46 + (2 : Int) ^ 14 ≤ c * s ∧ c * s ≤ (2 : Int) ^ 46 := by
  constructor
  · by_cases hcs : 0 ≤ c
    · have ha : c * (-(2 : Int) ^ 32) ≤ c * s := Int.mul_le_mul_of_nonneg_left hs.1 hcs
      have hb : c * (2 : Int) ^ 32 ≤ (2 ^ 14 - 1) * (2 : Int) ^ 32 :=
        Int.mul_le_mul_of_nonneg_right hc.2 (by decide)
      have hneg : c * (-(2 : Int) ^ 32) = -(c * (2 : Int) ^ 32) := Int.mul_neg c _
      omega
    · have ha : c * ((2 : Int) ^ 32 - 1) ≤ c * s :=
        Int.mul_le_mul_of_nonpos_left (by omega) hs.2
      have hb : (-(2 : Int) ^ 14) * ((2 : Int) ^ 32 - 1) ≤ c * ((2 : Int) ^ 32 - 1) :=
        Int.mul_le_mul_of_nonneg_right hc.1 (by decide)
      omega
  · by_cases hcs : 0 ≤ c
    · have ha : c * s ≤ c * ((2 : Int) ^ 32 - 1) := Int.mul_le_mul_of_nonneg_left hs.2 hcs
      have hb : c * ((2 : Int) ^ 32 - 1) ≤ (2 ^ 14 - 1) * ((2 : Int) ^ 32 - 1) :=
        Int.mul_le_mul_of_nonneg_right hc.2 (by decide)
      omega
    · have ha : c * s ≤ c * (-(2 : Int) ^ 32) :=
        Int.mul_le_mul_of_nonpos_left (by omega) hs.1
      have hb : c * (-(2 : Int) ^ 32) ≤ (-(2 : Int) ^ 14) * (-(2 : Int) ^ 32) :=
        Int.mul_le_mul_of_nonpos_right hc.1 (by decide)
      omega

private theorem lpcDotAux_twos_complement_bounds (cs : List Int) (s : Nat → Int) (i j : Nat)
    (hj : j + cs.length ≤ i)
    (hc : ∀ c ∈ cs, -(2 : Int) ^ 14 ≤ c ∧ c ≤ (2 : Int) ^ 14 - 1)
    (hs : ∀ k, k < i → -(2 : Int) ^ 32 ≤ s k ∧ s k ≤ (2 : Int) ^ 32 - 1) :
    (cs.length : Int) * (-(2 : Int) ^ 46 + (2 : Int) ^ 14) ≤ lpcDotAux cs s i j ∧
    lpcDotAux cs s i j ≤ (cs.length : Int) * (2 : Int) ^ 46 := by
  induction cs generalizing j with
  | nil => simp [lpcDotAux]
  | cons c cs ih =>
    simp only [lpcDotAux, List.length_cons] at hj ⊢
    have ⟨hlo, hhi⟩ := mul_twos_complement_bounds c (s (i - 1 - j)) (hc c (by simp)) (hs (i - 1 - j) (by omega))
    have ⟨tlo, thi⟩ := ih (j + 1) (by omega) (fun x hx => hc x (by simp [hx]))
    have hcast : ((cs.length + 1 : Nat) : Int) = (cs.length : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.add_mul, Int.one_mul, Int.one_mul]
    omega

theorem lpc_accumulator_exact_twos_complement_bound (coeffs : List Int) (s : Nat → Int) (i : Nat)
    (hord : coeffs.length ≤ 32)
    (hi : coeffs.length ≤ i)
    (hc : ∀ c ∈ coeffs, -(2 : Int) ^ 14 ≤ c ∧ c ≤ (2 : Int) ^ 14 - 1)
    (hs : ∀ k, k < i → -(2 : Int) ^ 32 ≤ s k ∧ s k ≤ (2 : Int) ^ 32 - 1) :
    -(2 : Int) ^ 51 + (2 : Int) ^ 19 ≤ lpcDot coeffs s i ∧
    lpcDot coeffs s i ≤ (2 : Int) ^ 51 ∧
    -(2 : Int) ^ 63 ≤ lpcDot coeffs s i ∧
    lpcDot coeffs s i ≤ (2 : Int) ^ 63 - 1 := by
  have ⟨hlo, hhi⟩ := lpcDotAux_twos_complement_bounds coeffs s i 0 (by omega) hc hs
  have hlen : (coeffs.length : Int) ≤ 32 := by omega
  have hlo32 : (32 : Int) * (-(2 : Int) ^ 46 + (2 : Int) ^ 14) ≤
      (coeffs.length : Int) * (-(2 : Int) ^ 46 + (2 : Int) ^ 14) :=
    Int.mul_le_mul_of_nonpos_right hlen (by decide)
  have hhi32 : (coeffs.length : Int) * (2 : Int) ^ 46 ≤ (32 : Int) * (2 : Int) ^ 46 :=
    Int.mul_le_mul_of_nonneg_right hlen (by decide)
  change -(2 : Int) ^ 51 + (2 : Int) ^ 19 ≤ lpcDotAux coeffs s i 0 ∧
    lpcDotAux coeffs s i 0 ≤ (2 : Int) ^ 51 ∧
    -(2 : Int) ^ 63 ≤ lpcDotAux coeffs s i 0 ∧
    lpcDotAux coeffs s i 0 ≤ (2 : Int) ^ 63 - 1
  omega


/-!
## Section 3: Rice / Rice2 Zigzag Folding & UTF-8-Like Variable-Length Coding
-/

/-- Mathematical signed-to-unsigned zigzag folding `Int → Nat`. -/
def zigzagEncodeInt (v : Int) : Nat :=
  if v ≥ 0 then 2 * v.toNat else 2 * (-v - 1).toNat + 1

/-- Mathematical unsigned-to-signed zigzag unfolding `Nat → Int`. -/
def zigzagDecodeNat (u : Nat) : Int :=
  if u % 2 = 0 then (u / 2 : Nat) else -((u / 2 : Nat) : Int) - 1

/-- Concrete 32-bit two's-complement zigzag folding (mirrors `bitmath.rs`). -/
def zigzagEncodeBV32 (v : BitVec 32) : BitVec 32 :=
  (v <<< 1) ^^^ (v.sshiftRight 31)

/-- Concrete 32-bit two's-complement zigzag unfolding (mirrors `bitmath.rs`). -/
def zigzagDecodeBV32 (u : BitVec 32) : BitVec 32 :=
  (u >>> 1) ^^^ (0#32 - (u &&& 1#32))

theorem zigzag_decode_encode_int (v : Int) :
    zigzagDecodeNat (zigzagEncodeInt v) = v := by
  unfold zigzagDecodeNat zigzagEncodeInt
  split <;> (split <;> omega)

theorem zigzag_encode_decode_nat (u : Nat) :
    zigzagEncodeInt (zigzagDecodeNat u) = u := by
  unfold zigzagEncodeInt zigzagDecodeNat
  split <;> (split <;> omega)

private theorem bv32_msb_eq_getElem (v : BitVec 32) : v[31] = v.msb := by
  rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_eq_getElem (by omega)]

private theorem bv32_one_getElem_succ (k : Nat) (hk : k + 1 < 32) :
    (1#32 : BitVec 32)[k + 1] = false := by
  rw [BitVec.getElem_eq_testBit_toNat]
  change (1 : Nat).testBit (k + 1) = false
  rw [Nat.testBit_succ]
  simp [Nat.testBit]

private theorem bv32_sshiftRight_31_eq_ite (v : BitVec 32) :
    v.sshiftRight 31 = if v.msb then BitVec.allOnes 32 else 0#32 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have h31 : v[31] = v.msb := bv32_msb_eq_getElem v
  cases hv : v.msb
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getElem_sshiftRight, BitVec.getElem_zero]
    cases i with
    | zero => simp [h31, hv]
    | succ k =>
      have hge : ¬ (31 + (k + 1) < 32) := by omega
      simp [hge, hv]
  · simp only [↓reduceIte, BitVec.getElem_sshiftRight, BitVec.getElem_allOnes]
    cases i with
    | zero => simp [h31, hv]
    | succ k =>
      have hge : ¬ (31 + (k + 1) < 32) := by omega
      simp [hge, hv]

private theorem bv32_and_one_eq_ite (u : BitVec 32) :
    u &&& 1#32 = if u[0] then 1#32 else 0#32 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  cases hu : u[0]
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getElem_and, BitVec.getElem_zero]
    cases i with
    | zero => simp [hu]
    | succ k => simp [bv32_one_getElem_succ k hi]
  · simp only [↓reduceIte, BitVec.getElem_and]
    cases i with
    | zero => simp [hu]
    | succ k => simp [bv32_one_getElem_succ k hi]

private theorem bv32_neg_and_one_eq_ite (u : BitVec 32) :
    0#32 - (u &&& 1#32) = if u[0] then BitVec.allOnes 32 else 0#32 := by
  rw [bv32_and_one_eq_ite]
  cases u[0] <;> rfl

theorem zigzag_decode_encode_bv32 (v : BitVec 32) :
    zigzagDecodeBV32 (zigzagEncodeBV32 v) = v := by
  unfold zigzagDecodeBV32 zigzagEncodeBV32
  rw [bv32_sshiftRight_31_eq_ite, bv32_neg_and_one_eq_ite]
  have h31 : v[31] = v.msb := bv32_msb_eq_getElem v
  cases hv : v.msb
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.xor_zero]
    have hlsb : (v <<< 1)[0] = false := by simp
    rw [hlsb]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.xor_zero]
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_ushiftRight]
    by_cases h31i : i = 31
    · subst h31i
      simp [h31, hv]
    · have h1i : 1 + i < 32 := by omega
      simp [h1i]
  · simp only [↓reduceIte]
    have hlsb : ((v <<< 1) ^^^ BitVec.allOnes 32)[0] = true := by simp
    rw [hlsb]
    simp only [↓reduceIte]
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_xor, BitVec.getElem_ushiftRight, BitVec.getElem_allOnes]
    by_cases h31i : i = 31
    · subst h31i
      simp [h31, hv]
    · have h1i : 1 + i < 32 := by omega
      have hge : ¬ (1 + i < 1) := by omega
      have hsub : 1 + i - 1 = i := by omega
      rw [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes]
      simp only [h1i, hge, hsub, decide_true, decide_false, Bool.not_false, Bool.true_and,
                 BitVec.getLsbD_eq_getElem hi]
      cases v[i] <;> rfl

theorem zigzag_encode_decode_bv32 (u : BitVec 32) :
    zigzagEncodeBV32 (zigzagDecodeBV32 u) = u := by
  unfold zigzagEncodeBV32 zigzagDecodeBV32
  rw [bv32_neg_and_one_eq_ite]
  cases hu : u[0]
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.xor_zero]
    rw [bv32_sshiftRight_31_eq_ite]
    have hmsb : (u >>> 1).msb = false := by
      rw [BitVec.msb_eq_getLsbD_last]
      simp
    rw [hmsb]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.xor_zero]
    apply BitVec.eq_of_getElem_eq
    intro i hi
    cases i with
    | zero => simp [hu]
    | succ k =>
      have hge : ¬ (k + 1 < 1) := by omega
      have h1k : 1 + k = k + 1 := by omega
      simp only [BitVec.getElem_shiftLeft, hge, decide_false, Bool.not_false, Bool.true_and,
                 Nat.add_sub_cancel, BitVec.getElem_ushiftRight, h1k,
                 BitVec.getLsbD_eq_getElem hi]
  · simp only [↓reduceIte]
    rw [bv32_sshiftRight_31_eq_ite]
    have hmsb : ((u >>> 1) ^^^ BitVec.allOnes 32).msb = true := by
      rw [BitVec.msb_eq_getLsbD_last]
      simp
    rw [hmsb]
    simp only [↓reduceIte]
    apply BitVec.eq_of_getElem_eq
    intro i hi
    cases i with
    | zero => simp [hu]
    | succ k =>
      have hge : ¬ (k + 1 < 1) := by omega
      have h1k : 1 + k = k + 1 := by omega
      simp only [BitVec.getElem_xor, BitVec.getElem_shiftLeft, hge, decide_false, Bool.not_false,
                 Bool.true_and, Nat.add_sub_cancel, BitVec.getElem_ushiftRight,
                 BitVec.getElem_allOnes, h1k, BitVec.getLsbD_eq_getElem hi]
      cases u[k + 1] <;> rfl

private theorem bv32_xor_allOnes_toNat (x : BitVec 32) :
    (x ^^^ BitVec.allOnes 32).toNat = 2 ^ 32 - 1 - x.toNat := by
  have hnot : x ^^^ BitVec.allOnes 32 = ~~~x := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_xor, BitVec.getElem_not, BitVec.getElem_allOnes, Bool.xor_true]
  rw [hnot, BitVec.toNat_not]

theorem zigzag_bv32_encode_spec (v : BitVec 32) :
    (zigzagEncodeBV32 v).toNat = zigzagEncodeInt v.toInt := by
  unfold zigzagEncodeBV32 zigzagEncodeInt
  rw [bv32_sshiftRight_31_eq_ite]
  have htoInt := BitVec.toInt_eq_toNat_cond v
  have hmsb_iff : v.msb = decide (2 ^ 31 ≤ v.toNat) := BitVec.msb_eq_decide v
  have hlt := v.isLt
  cases hv : v.msb <;> rw [hv] at hmsb_iff
  · have hvlt : v.toNat < 2 ^ 31 := by
      have : ¬ (2 ^ 31 ≤ v.toNat) := by simpa using hmsb_iff.symm
      omega
    have hvInt : v.toInt = (v.toNat : Int) := by
      rw [htoInt]; split <;> omega
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.xor_zero, BitVec.toNat_shiftLeft,
               Nat.shiftLeft_eq, Nat.pow_one, hvInt]
    split <;> omega
  · have hvge : 2 ^ 31 ≤ v.toNat := by simpa using hmsb_iff.symm
    have hvInt : v.toInt = (v.toNat : Int) - 2 ^ 32 := by
      rw [htoInt]; split <;> omega
    simp only [↓reduceIte, bv32_xor_allOnes_toNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
               Nat.pow_one, hvInt]
    split <;> omega

theorem zigzag_bv32_decode_spec (u : BitVec 32) :
    (zigzagDecodeBV32 u).toInt = zigzagDecodeNat u.toNat := by
  unfold zigzagDecodeBV32 zigzagDecodeNat
  rw [bv32_neg_and_one_eq_ite]
  have hlsb : u[0] = decide (u.toNat % 2 = 1) := by
    simp [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
  have hlt := u.isLt
  cases hu : u[0] <;> rw [hu] at hlsb
  · have hmod : u.toNat % 2 = 0 := by
      have : ¬ (u.toNat % 2 = 1) := by simpa using hlsb.symm
      omega
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.xor_zero, hmod]
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    split <;> omega
  · have hmod : u.toNat % 2 = 1 := by simpa using hlsb.symm
    simp only [↓reduceIte, hmod]
    rw [BitVec.toInt_eq_toNat_cond, bv32_xor_allOnes_toNat, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow]
    split <;> omega

theorem zigzag_bv32_boundaries :
    zigzagEncodeBV32 0x00000000#32 = 0x00000000#32 ∧
    zigzagEncodeBV32 0xFFFFFFFF#32 = 0x00000001#32 ∧
    zigzagEncodeBV32 0x00000001#32 = 0x00000002#32 ∧
    zigzagEncodeBV32 0x7FFFFFFF#32 = 0xFFFFFFFE#32 ∧
    zigzagEncodeBV32 0x80000000#32 = 0xFFFFFFFF#32 ∧
    zigzagDecodeBV32 0xFFFFFFFF#32 = 0x80000000#32 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Rice quotient/remainder split-recombine & 32-bit overflow limit identity. -/
theorem rice_split_recombine (u k : Nat) :
    (u / 2 ^ k) * 2 ^ k + u % 2 ^ k = u ∧
    u % 2 ^ k < 2 ^ k ∧
    (k < 32 → (u < 2 ^ 32 ↔ u / 2 ^ k ≤ (2 ^ 32 - 1) / 2 ^ k)) := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  refine ⟨?_, Nat.mod_lt u hpos, ?_⟩
  · have h := Nat.div_add_mod u (2 ^ k)
    rw [Nat.mul_comm] at h
    exact h
  · intro hk
    have hdiv : 2 ^ k ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (by omega)
    rcases hdiv with ⟨q, hq⟩
    have hqpos : 0 < q := by
      cases q with
      | zero => simp at hq
      | succ _ => exact Nat.succ_pos _
    have hqdecomp : 2 ^ k * (q - 1) + 2 ^ k = 2 ^ 32 := by
      have h1 : (q - 1) + 1 = q := Nat.sub_add_cancel hqpos
      calc 2 ^ k * (q - 1) + 2 ^ k
          = 2 ^ k * (q - 1) + 2 ^ k * 1 := by rw [Nat.mul_one]
        _ = 2 ^ k * ((q - 1) + 1) := by rw [← Nat.mul_add]
        _ = 2 ^ k * q := by rw [h1]
        _ = 2 ^ 32 := hq.symm
    have hlim : (2 ^ 32 - 1) / 2 ^ k = q - 1 := by
      have h1 : 2 ^ 32 - 1 = 2 ^ k * (q - 1) + (2 ^ k - 1) := by omega
      rw [h1, Nat.mul_add_div hpos]
      have hrem : (2 ^ k - 1) / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
      omega
    rw [hlim]
    constructor
    · intro hlt
      have hle : u ≤ 2 ^ 32 - 1 := by omega
      have hle' := Nat.div_le_div_right (c := 2 ^ k) hle
      omega
    · intro hle
      have hmul : 2 ^ k * (u / 2 ^ k) ≤ 2 ^ k * (q - 1) := Nat.mul_le_mul_left (2 ^ k) hle
      have hmod := Nat.mod_lt u hpos
      have hrec := Nat.div_add_mod u (2 ^ k)
      omega


/-!
### UTF-8-Like Variable-Length Coding (31-bit 1–6B & 36-bit 1–7B, RFC 9639 §9.1.5)
-/

/-- Canonical 1–6 byte UTF-8-like encoding for 31-bit frame numbers (`n < 2^31`). -/
def utf8Encode31 (n : Nat) : List UInt8 :=
  if n < 0x80 then
    [UInt8.ofNat n]
  else if n < 0x800 then
    [ UInt8.ofNat (0xC0 + n / 2 ^ 6),
      UInt8.ofNat (0x80 + n % 64) ]
  else if n < 0x10000 then
    [ UInt8.ofNat (0xE0 + n / 2 ^ 12),
      UInt8.ofNat (0x80 + (n / 2 ^ 6) % 64),
      UInt8.ofNat (0x80 + n % 64) ]
  else if n < 0x200000 then
    [ UInt8.ofNat (0xF0 + n / 2 ^ 18),
      UInt8.ofNat (0x80 + (n / 2 ^ 12) % 64),
      UInt8.ofNat (0x80 + (n / 2 ^ 6) % 64),
      UInt8.ofNat (0x80 + n % 64) ]
  else if n < 0x4000000 then
    [ UInt8.ofNat (0xF8 + n / 2 ^ 24),
      UInt8.ofNat (0x80 + (n / 2 ^ 18) % 64),
      UInt8.ofNat (0x80 + (n / 2 ^ 12) % 64),
      UInt8.ofNat (0x80 + (n / 2 ^ 6) % 64),
      UInt8.ofNat (0x80 + n % 64) ]
  else
    [ UInt8.ofNat (0xFC + n / 2 ^ 30),
      UInt8.ofNat (0x80 + (n / 2 ^ 24) % 64),
      UInt8.ofNat (0x80 + (n / 2 ^ 18) % 64),
      UInt8.ofNat (0x80 + (n / 2 ^ 12) % 64),
      UInt8.ofNat (0x80 + (n / 2 ^ 6) % 64),
      UInt8.ofNat (0x80 + n % 64) ]

/-- Canonical 1–7 byte UTF-8-like encoding for 36-bit sample numbers (`n < 2^36`). -/
def utf8Encode36 (n : Nat) : List UInt8 :=
  if n < 0x80000000 then
    utf8Encode31 n
  else
    [ UInt8.ofNat 0xFE,
      UInt8.ofNat (0x80 + (n / 2 ^ 30) % 64),
      UInt8.ofNat (0x80 + (n / 2 ^ 24) % 64),
      UInt8.ofNat (0x80 + (n / 2 ^ 18) % 64),
      UInt8.ofNat (0x80 + (n / 2 ^ 12) % 64),
      UInt8.ofNat (0x80 + (n / 2 ^ 6) % 64),
      UInt8.ofNat (0x80 + n % 64) ]

/-- Decodes `k` UTF-8 continuation bytes (`10xxxxxx`, i.e., `0x80 ≤ b < 0xC0`) into `acc`. -/
def utf8DecodeCont (acc : Nat) : List UInt8 → Option Nat
  | [] => some acc
  | b :: bs =>
    if 0x80 ≤ b.toNat ∧ b.toNat < 0xC0 then
      utf8DecodeCont (acc * 64 + (b.toNat - 0x80)) bs
    else
      none

/-- Decodes a 1–6 byte UTF-8-like 31-bit coded number (rejects invalid leads `0x80..0xBF`, `0xFE`, `0xFF`). -/
def utf8Decode31 : List UInt8 → Option Nat
  | [] => none
  | b0 :: rest =>
    let x := b0.toNat
    if x < 0x80 then
      if rest.length = 0 then some x else none
    else if 0xC0 ≤ x ∧ x < 0xE0 then
      if rest.length = 1 then utf8DecodeCont (x - 0xC0) rest else none
    else if 0xE0 ≤ x ∧ x < 0xF0 then
      if rest.length = 2 then utf8DecodeCont (x - 0xE0) rest else none
    else if 0xF0 ≤ x ∧ x < 0xF8 then
      if rest.length = 3 then utf8DecodeCont (x - 0xF0) rest else none
    else if 0xF8 ≤ x ∧ x < 0xFC then
      if rest.length = 4 then utf8DecodeCont (x - 0xF8) rest else none
    else if 0xFC ≤ x ∧ x < 0xFE then
      if rest.length = 5 then utf8DecodeCont (x - 0xFC) rest else none
    else
      none

/-- Decodes a 1–7 byte UTF-8-like 36-bit coded number (adds 7-byte `0xFE`; rejects `0x80..0xBF`, `0xFF`). -/
def utf8Decode36 : List UInt8 → Option Nat
  | [] => none
  | b0 :: rest =>
    if b0.toNat = 0xFE then
      if rest.length = 6 then utf8DecodeCont 0 rest else none
    else
      utf8Decode31 (b0 :: rest)

private theorem uint8_ofNat_toNat_of_lt (m : Nat) (hm : m < 256) :
    (UInt8.ofNat m).toNat = m := by
  simp [Nat.mod_eq_of_lt hm]

private theorem utf8DecodeCont_cons_ok (acc x : Nat) (hx : x < 64) (bs : List UInt8) :
    utf8DecodeCont acc (UInt8.ofNat (0x80 + x) :: bs) = utf8DecodeCont (acc * 64 + x) bs := by
  conv => lhs; unfold utf8DecodeCont
  rw [uint8_ofNat_toNat_of_lt (0x80 + x) (by omega)]
  have hcond : 0x80 ≤ 0x80 + x ∧ 0x80 + x < 0xC0 := by omega
  simp [hcond]

theorem utf8Decode31_utf8Encode31 (n : Nat) (hn : n < 2 ^ 31) :
    utf8Decode31 (utf8Encode31 n) = some n := by
  unfold utf8Encode31
  by_cases h1 : n < 0x80
  · simp [h1, utf8Decode31, uint8_ofNat_toNat_of_lt n (by omega)]
  · by_cases h2 : n < 0x800
    · simp only [h1, h2, ↓reduceIte, utf8Decode31, List.length_cons, List.length_nil, Nat.zero_add]
      rw [uint8_ofNat_toNat_of_lt (0xC0 + n / 2 ^ 6) (by omega)]
      have hc1 : ¬ (0xC0 + n / 2 ^ 6 < 0x80) := by omega
      have hc2 : 0xC0 ≤ 0xC0 + n / 2 ^ 6 ∧ 0xC0 + n / 2 ^ 6 < 0xE0 := by omega
      simp only [hc1, hc2, ↓reduceIte]
      rw [utf8DecodeCont_cons_ok _ _ (by omega)]
      simp only [utf8DecodeCont, Nat.reducePow]
      show some _ = some n
      congr 1; omega
    · by_cases h3 : n < 0x10000
      · simp only [h1, h2, h3, ↓reduceIte, utf8Decode31, List.length_cons, List.length_nil,
                   Nat.zero_add, Nat.reduceAdd]
        rw [uint8_ofNat_toNat_of_lt (0xE0 + n / 2 ^ 12) (by omega)]
        have hc1 : ¬ (0xE0 + n / 2 ^ 12 < 0x80) := by omega
        have hc2 : ¬ (0xC0 ≤ 0xE0 + n / 2 ^ 12 ∧ 0xE0 + n / 2 ^ 12 < 0xE0) := by omega
        have hc3 : 0xE0 ≤ 0xE0 + n / 2 ^ 12 ∧ 0xE0 + n / 2 ^ 12 < 0xF0 := by omega
        simp only [hc1, hc2, hc3, ↓reduceIte]
        rw [utf8DecodeCont_cons_ok _ _ (by omega),
            utf8DecodeCont_cons_ok _ _ (by omega)]
        simp only [utf8DecodeCont, Nat.reducePow]
        show some _ = some n
        congr 1; omega
      · by_cases h4 : n < 0x200000
        · simp only [h1, h2, h3, h4, ↓reduceIte, utf8Decode31, List.length_cons, List.length_nil,
                     Nat.zero_add, Nat.reduceAdd]
          rw [uint8_ofNat_toNat_of_lt (0xF0 + n / 2 ^ 18) (by omega)]
          have hc1 : ¬ (0xF0 + n / 2 ^ 18 < 0x80) := by omega
          have hc2 : ¬ (0xC0 ≤ 0xF0 + n / 2 ^ 18 ∧ 0xF0 + n / 2 ^ 18 < 0xE0) := by omega
          have hc3 : ¬ (0xE0 ≤ 0xF0 + n / 2 ^ 18 ∧ 0xF0 + n / 2 ^ 18 < 0xF0) := by omega
          have hc4 : 0xF0 ≤ 0xF0 + n / 2 ^ 18 ∧ 0xF0 + n / 2 ^ 18 < 0xF8 := by omega
          simp only [hc1, hc2, hc3, hc4, ↓reduceIte]
          rw [utf8DecodeCont_cons_ok _ _ (by omega),
              utf8DecodeCont_cons_ok _ _ (by omega),
              utf8DecodeCont_cons_ok _ _ (by omega)]
          simp only [utf8DecodeCont, Nat.reducePow]
          show some _ = some n
          congr 1; omega
        · by_cases h5 : n < 0x4000000
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte, utf8Decode31, List.length_cons,
                       List.length_nil, Nat.zero_add, Nat.reduceAdd]
            rw [uint8_ofNat_toNat_of_lt (0xF8 + n / 2 ^ 24) (by omega)]
            have hc1 : ¬ (0xF8 + n / 2 ^ 24 < 0x80) := by omega
            have hc2 : ¬ (0xC0 ≤ 0xF8 + n / 2 ^ 24 ∧ 0xF8 + n / 2 ^ 24 < 0xE0) := by omega
            have hc3 : ¬ (0xE0 ≤ 0xF8 + n / 2 ^ 24 ∧ 0xF8 + n / 2 ^ 24 < 0xF0) := by omega
            have hc4 : ¬ (0xF0 ≤ 0xF8 + n / 2 ^ 24 ∧ 0xF8 + n / 2 ^ 24 < 0xF8) := by omega
            have hc5 : 0xF8 ≤ 0xF8 + n / 2 ^ 24 ∧ 0xF8 + n / 2 ^ 24 < 0xFC := by omega
            simp only [hc1, hc2, hc3, hc4, hc5, ↓reduceIte]
            rw [utf8DecodeCont_cons_ok _ _ (by omega),
                utf8DecodeCont_cons_ok _ _ (by omega),
                utf8DecodeCont_cons_ok _ _ (by omega),
                utf8DecodeCont_cons_ok _ _ (by omega)]
            simp only [utf8DecodeCont, Nat.reducePow]
            show some _ = some n
            congr 1; omega
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte, utf8Decode31, List.length_cons,
                       List.length_nil, Nat.zero_add, Nat.reduceAdd]
            rw [uint8_ofNat_toNat_of_lt (0xFC + n / 2 ^ 30) (by omega)]
            have hc1 : ¬ (0xFC + n / 2 ^ 30 < 0x80) := by omega
            have hc2 : ¬ (0xC0 ≤ 0xFC + n / 2 ^ 30 ∧ 0xFC + n / 2 ^ 30 < 0xE0) := by omega
            have hc3 : ¬ (0xE0 ≤ 0xFC + n / 2 ^ 30 ∧ 0xFC + n / 2 ^ 30 < 0xF0) := by omega
            have hc4 : ¬ (0xF0 ≤ 0xFC + n / 2 ^ 30 ∧ 0xFC + n / 2 ^ 30 < 0xF8) := by omega
            have hc5 : ¬ (0xF8 ≤ 0xFC + n / 2 ^ 30 ∧ 0xFC + n / 2 ^ 30 < 0xFC) := by omega
            have hc6 : 0xFC ≤ 0xFC + n / 2 ^ 30 ∧ 0xFC + n / 2 ^ 30 < 0xFE := by omega
            simp only [hc1, hc2, hc3, hc4, hc5, hc6, ↓reduceIte]
            rw [utf8DecodeCont_cons_ok _ _ (by omega),
                utf8DecodeCont_cons_ok _ _ (by omega),
                utf8DecodeCont_cons_ok _ _ (by omega),
                utf8DecodeCont_cons_ok _ _ (by omega),
                utf8DecodeCont_cons_ok _ _ (by omega)]
            simp only [utf8DecodeCont, Nat.reducePow]
            show some _ = some n
            congr 1; omega

theorem utf8Encode31_injective (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31)
    (h : utf8Encode31 a = utf8Encode31 b) : a = b := by
  have h1 := utf8Decode31_utf8Encode31 a ha
  have h2 := utf8Decode31_utf8Encode31 b hb
  rw [h] at h1
  rw [h1] at h2
  exact Option.some.inj h2

theorem utf8Encode31_length_bounds (n : Nat) :
    1 ≤ (utf8Encode31 n).length ∧ (utf8Encode31 n).length ≤ 6 := by
  unfold utf8Encode31
  split
  · simp
  · split
    · simp
    · split
      · simp
      · split
        · simp
        · split <;> simp

theorem utf8Encode36_eq_utf8Encode31 (n : Nat) (hn : n < 2 ^ 31) :
    utf8Encode36 n = utf8Encode31 n := by
  have h : n < 0x80000000 := by omega
  simp [utf8Encode36, h]

private theorem utf8Encode31_head_ne_0xFE (n : Nat) (hn : n < 2 ^ 31) :
    match utf8Encode31 n with
    | [] => False
    | b0 :: _ => b0.toNat ≠ 0xFE := by
  unfold utf8Encode31
  by_cases h1 : n < 0x80
  · simp only [h1, ↓reduceIte]; rw [uint8_ofNat_toNat_of_lt n (by omega)]; omega
  · by_cases h2 : n < 0x800
    · simp only [h1, h2, ↓reduceIte]; rw [uint8_ofNat_toNat_of_lt (0xC0 + n / 2 ^ 6) (by omega)]; omega
    · by_cases h3 : n < 0x10000
      · simp only [h1, h2, h3, ↓reduceIte]; rw [uint8_ofNat_toNat_of_lt (0xE0 + n / 2 ^ 12) (by omega)]; omega
      · by_cases h4 : n < 0x200000
        · simp only [h1, h2, h3, h4, ↓reduceIte]; rw [uint8_ofNat_toNat_of_lt (0xF0 + n / 2 ^ 18) (by omega)]; omega
        · by_cases h5 : n < 0x4000000
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte]; rw [uint8_ofNat_toNat_of_lt (0xF8 + n / 2 ^ 24) (by omega)]; omega
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte]; rw [uint8_ofNat_toNat_of_lt (0xFC + n / 2 ^ 30) (by omega)]; omega

theorem utf8Decode36_utf8Encode36 (n : Nat) (hn : n < 2 ^ 36) :
    utf8Decode36 (utf8Encode36 n) = some n := by
  unfold utf8Encode36
  by_cases h31 : n < 0x80000000
  · simp only [h31, ↓reduceIte]
    have hhead := utf8Encode31_head_ne_0xFE n (by omega)
    have hdec := utf8Decode31_utf8Encode31 n (by omega)
    cases henc : utf8Encode31 n with
    | nil => rw [henc] at hhead; exact False.elim hhead
    | cons b0 rest =>
      rw [henc] at hhead hdec
      simp [utf8Decode36, hhead, hdec]
  · simp only [h31, ↓reduceIte, utf8Decode36, List.length_cons, List.length_nil,
               Nat.zero_add, Nat.reduceAdd]
    rw [uint8_ofNat_toNat_of_lt 0xFE (by omega)]
    simp only [↓reduceIte]
    rw [utf8DecodeCont_cons_ok _ _ (by omega),
        utf8DecodeCont_cons_ok _ _ (by omega),
        utf8DecodeCont_cons_ok _ _ (by omega),
        utf8DecodeCont_cons_ok _ _ (by omega),
        utf8DecodeCont_cons_ok _ _ (by omega),
        utf8DecodeCont_cons_ok _ _ (by omega)]
    simp only [utf8DecodeCont, Nat.reducePow]
    congr 1; omega

theorem utf8Encode36_injective (a b : Nat) (ha : a < 2 ^ 36) (hb : b < 2 ^ 36)
    (h : utf8Encode36 a = utf8Encode36 b) : a = b := by
  have h1 := utf8Decode36_utf8Encode36 a ha
  have h2 := utf8Decode36_utf8Encode36 b hb
  rw [h] at h1
  rw [h1] at h2
  exact Option.some.inj h2

theorem utf8Encode36_length_bounds (n : Nat) :
    1 ≤ (utf8Encode36 n).length ∧ (utf8Encode36 n).length ≤ 7 := by
  unfold utf8Encode36
  split
  · have ⟨h1, h2⟩ := utf8Encode31_length_bounds n
    omega
  · simp

theorem utf8Decode31_reject_invalid_lead (b0 : UInt8) (rest : List UInt8) :
    utf8Decode31 [] = none ∧
    ((0x80 ≤ b0.toNat ∧ b0.toNat ≤ 0xBF) → utf8Decode31 (b0 :: rest) = none) ∧
    (b0.toNat = 0xFE → utf8Decode31 (b0 :: rest) = none) ∧
    (b0.toNat = 0xFF → utf8Decode31 (b0 :: rest) = none) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro h
    unfold utf8Decode31
    have h1 : ¬ (b0.toNat < 0x80) := by omega
    have h2 : ¬ (0xC0 ≤ b0.toNat ∧ b0.toNat < 0xE0) := by omega
    have h3 : ¬ (0xE0 ≤ b0.toNat ∧ b0.toNat < 0xF0) := by omega
    have h4 : ¬ (0xF0 ≤ b0.toNat ∧ b0.toNat < 0xF8) := by omega
    have h5 : ¬ (0xF8 ≤ b0.toNat ∧ b0.toNat < 0xFC) := by omega
    have h6 : ¬ (0xFC ≤ b0.toNat ∧ b0.toNat < 0xFE) := by omega
    simp [h1, h2, h3, h4, h5, h6]
  · intro h
    unfold utf8Decode31
    simp [h]
  · intro h
    unfold utf8Decode31
    simp [h]

theorem utf8Decode36_reject_invalid_lead (b0 : UInt8) (rest : List UInt8) :
    utf8Decode36 [] = none ∧
    ((0x80 ≤ b0.toNat ∧ b0.toNat ≤ 0xBF) → utf8Decode36 (b0 :: rest) = none) ∧
    (b0.toNat = 0xFF → utf8Decode36 (b0 :: rest) = none) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro h
    have hne : b0.toNat ≠ 0xFE := by omega
    simp only [utf8Decode36, hne, ↓reduceIte]
    exact (utf8Decode31_reject_invalid_lead b0 rest).2.1 h
  · intro h
    have hne : b0.toNat ≠ 0xFE := by omega
    simp only [utf8Decode36, hne, ↓reduceIte]
    exact (utf8Decode31_reject_invalid_lead b0 rest).2.2.2 h


/-!
## Section 4: CRC-8 (`0x07`) & CRC-16 (`0x8005`) Algebraic Specification (Pure Kernel)
-/

/-- Generic MSB-first GF(2) single-bit CRC step. -/
def crcBitStep {w : Nat} (poly : BitVec w) (c : BitVec w) : BitVec w :=
  if c.msb then (c <<< 1) ^^^ poly else c <<< 1

/-- Iterated `k`-bit GF(2) CRC step. -/
def crcSteps {w : Nat} (poly : BitVec w) : Nat → BitVec w → BitVec w
  | 0, c => c
  | k + 1, c => crcBitStep poly (crcSteps poly k c)

/-- 8-iteration bitwise GF(2) step for FLAC CRC-8 (`poly = 0x07`, init `0x00`). -/
def crc8StepBitwise (c : BitVec 8) : BitVec 8 := crcSteps 0x07#8 8 c

/-- 8-iteration bitwise GF(2) step for FLAC CRC-16 (`poly = 0x8005`, init `0x0000`). -/
def crc16StepBitwise (c : BitVec 16) : BitVec 16 := crcSteps 0x8005#16 8 c

/-- Single-byte bitwise CRC-8 update. -/
def crc8ByteBitwise (crc b : BitVec 8) : BitVec 8 :=
  crc8StepBitwise (crc ^^^ b)

/-- Single-byte bitwise CRC-16 update. -/
def crc16ByteBitwise (crc : BitVec 16) (b : BitVec 8) : BitVec 16 :=
  crc16StepBitwise (crc ^^^ (b.setWidth 16 <<< 8))

/-- Single-byte CRC-8 lookup table entry (`FLAC__crc8_table[idx]`). -/
def crc8TableEntry (idx : BitVec 8) : BitVec 8 := crc8StepBitwise idx

/-- Table-driven single-byte CRC-8 update. -/
def crc8ByteTable (crc b : BitVec 8) : BitVec 8 := crc8TableEntry (crc ^^^ b)

/-- Single-byte CRC-16 lookup table entry (`FLAC__crc16_table[0][idx]`). -/
def crc16Table0Entry (idx : BitVec 8) : BitVec 16 :=
  crc16StepBitwise (idx.setWidth 16 <<< 8)

/-- Table-driven single-byte CRC-16 update (`FLAC__CRC16_UPDATE`). -/
def crc16ByteTable (crc : BitVec 16) (b : BitVec 8) : BitVec 16 :=
  let idx : BitVec 8 := (crc >>> 8).setWidth 8 ^^^ b
  (crc <<< 8) ^^^ crc16Table0Entry idx

/-- Stream CRC-8 update & full checksum (bitwise specification). -/
def crc8Update (init : BitVec 8) (data : List (BitVec 8)) : BitVec 8 :=
  data.foldl crc8ByteBitwise init

def crc8 (data : List (BitVec 8)) : BitVec 8 := crc8Update 0x00#8 data

def crc8TableStream (data : List (BitVec 8)) : BitVec 8 :=
  data.foldl crc8ByteTable 0x00#8

/-- Stream CRC-16 update & full checksum (bitwise specification). -/
def crc16Update (init : BitVec 16) (data : List (BitVec 8)) : BitVec 16 :=
  data.foldl crc16ByteBitwise init

def crc16 (data : List (BitVec 8)) : BitVec 16 := crc16Update 0x0000#16 data

def crc16TableStream (data : List (BitVec 8)) : BitVec 16 :=
  data.foldl crc16ByteTable 0x0000#16

private theorem bv_xor_shl1 {w : Nat} (a b : BitVec w) :
    (a ^^^ b) <<< 1 = (a <<< 1) ^^^ (b <<< 1) := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_shiftLeft, BitVec.getElem_xor]
  by_cases h1 : i < 1 <;> simp [h1]

theorem crcBitStep_xor {w : Nat} (poly a b : BitVec w) :
    crcBitStep poly (a ^^^ b) = crcBitStep poly a ^^^ crcBitStep poly b := by
  unfold crcBitStep
  rw [BitVec.msb_xor, bv_xor_shl1]
  cases a.msb <;> cases b.msb <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
               Bool.false_eq_true, ↓reduceIte]
  all_goals
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_xor]
    cases (a <<< 1)[i] <;> cases (b <<< 1)[i] <;> cases poly[i] <;> rfl

theorem crcSteps_xor {w : Nat} (poly : BitVec w) (k : Nat) (a b : BitVec w) :
    crcSteps poly k (a ^^^ b) = crcSteps poly k a ^^^ crcSteps poly k b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [crcSteps]
    rw [ih, crcBitStep_xor]

theorem crc8StepBitwise_xor (a b : BitVec 8) :
    crc8StepBitwise (a ^^^ b) = crc8StepBitwise a ^^^ crc8StepBitwise b :=
  crcSteps_xor 0x07#8 8 a b

theorem crc16StepBitwise_xor (a b : BitVec 16) :
    crc16StepBitwise (a ^^^ b) = crc16StepBitwise a ^^^ crc16StepBitwise b :=
  crcSteps_xor 0x8005#16 8 a b

theorem crc8ByteBitwise_xor (c1 c2 b1 b2 : BitVec 8) :
    crc8ByteBitwise (c1 ^^^ c2) (b1 ^^^ b2) =
    crc8ByteBitwise c1 b1 ^^^ crc8ByteBitwise c2 b2 := by
  unfold crc8ByteBitwise
  have hrearr : (c1 ^^^ c2) ^^^ (b1 ^^^ b2) = (c1 ^^^ b1) ^^^ (c2 ^^^ b2) := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_xor]
    cases c1[i] <;> cases c2[i] <;> cases b1[i] <;> cases b2[i] <;> rfl
  rw [hrearr, crc8StepBitwise_xor]

theorem crc16ByteBitwise_xor (c1 c2 : BitVec 16) (b1 b2 : BitVec 8) :
    crc16ByteBitwise (c1 ^^^ c2) (b1 ^^^ b2) =
    crc16ByteBitwise c1 b1 ^^^ crc16ByteBitwise c2 b2 := by
  unfold crc16ByteBitwise
  have hrearr :
      (c1 ^^^ c2) ^^^ ((b1 ^^^ b2).setWidth 16 <<< 8) =
      (c1 ^^^ (b1.setWidth 16 <<< 8)) ^^^ (c2 ^^^ (b2.setWidth 16 <<< 8)) := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_xor, BitVec.getElem_shiftLeft]
    by_cases hlt : i < 8
    · simp [hlt]
    · have hsub8 : i - 8 < 8 := by omega
      simp only [hlt, decide_false, Bool.not_false, Bool.true_and,
                 BitVec.getElem_setWidth, BitVec.getLsbD_xor]
      cases c1[i] <;> cases c2[i] <;>
        cases b1.getLsbD (i - 8) <;> cases b2.getLsbD (i - 8) <;> rfl
  rw [hrearr, crc16StepBitwise_xor]

theorem crc8ByteBitwise_eq_zero_init (crc b : BitVec 8) :
    crc8ByteBitwise crc b = crc8ByteBitwise 0x00#8 (crc ^^^ b) := by
  simp [crc8ByteBitwise]

theorem crc8ByteTable_eq_bitwise (crc b : BitVec 8) :
    crc8ByteTable crc b = crc8ByteBitwise crc b :=
  rfl

private theorem crcSteps_of_top_zero {w : Nat} (poly x : BitVec w) (k : Nat)
    (hk : k ≤ w)
    (hzero : ∀ j (hj : j < w), w - k ≤ j → x[j] = false) :
    crcSteps poly k x = x <<< k := by
  induction k with
  | zero => simp [crcSteps]
  | succ k ih =>
    simp only [crcSteps]
    have hih : crcSteps poly k x = x <<< k :=
      ih (by omega) (fun j hj hge => hzero j hj (by omega))
    rw [hih]
    unfold crcBitStep
    have hmsb : (x <<< k).msb = false := by
      rw [BitVec.msb_eq_getLsbD_last]
      simp only [BitVec.getLsbD_shiftLeft]
      have hlt : w - 1 < w := by omega
      have hge : ¬ (w - 1 < k) := by omega
      simp only [hlt, hge, decide_true, decide_false, Bool.not_false, Bool.true_and]
      have hidx : w - 1 - k < w := by omega
      rw [BitVec.getLsbD_eq_getElem hidx]
      exact hzero (w - 1 - k) hidx (by omega)
    rw [hmsb]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← BitVec.shiftLeft_add]

private theorem bv16_mask_lo (i : Nat) (hi : i < 16) :
    (0x00FF#16 : BitVec 16)[i] = decide (i < 8) := by
  rw [BitVec.getElem_eq_testBit_toNat]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => decide
  | _ + 16, h => omega

private theorem bv16_mask_hi (i : Nat) (hi : i < 16) :
    (0xFF00#16 : BitVec 16)[i] = decide (8 ≤ i) := by
  rw [BitVec.getElem_eq_testBit_toNat]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => decide
  | _ + 16, h => omega

theorem crc16ByteTable_eq_bitwise (crc : BitVec 16) (b : BitVec 8) :
    crc16ByteTable crc b = crc16ByteBitwise crc b := by
  let lo : BitVec 16 := crc &&& 0x00FF#16
  let hi : BitVec 16 := crc &&& 0xFF00#16
  have hsplit : lo ^^^ hi = crc := by
    apply BitVec.eq_of_getElem_eq
    intro i hi16
    simp only [lo, hi, BitVec.getElem_xor, BitVec.getElem_and,
               bv16_mask_lo i hi16, bv16_mask_hi i hi16]
    by_cases h8 : i < 8
    · have hnot : ¬ (8 ≤ i) := by omega
      simp [h8, hnot]
    · have hge : 8 ≤ i := by omega
      simp [h8, hge]
  have hlo_top : ∀ j (hj : j < 16), 16 - 8 ≤ j → lo[j] = false := by
    intro j hj16 hj1
    simp only [lo, BitVec.getElem_and, bv16_mask_lo j hj16]
    have hnot : ¬ (j < 8) := by omega
    simp [hnot]
  have hlo_step : crc16StepBitwise lo = crc <<< 8 := by
    unfold crc16StepBitwise
    rw [crcSteps_of_top_zero 0x8005#16 lo 8 (by omega) hlo_top]
    apply BitVec.eq_of_getElem_eq
    intro i hi16
    simp only [lo, BitVec.getElem_shiftLeft]
    by_cases hlt : i < 8
    · simp [hlt]
    · simp only [hlt, decide_false, Bool.not_false, Bool.true_and, BitVec.getElem_and,
                 bv16_mask_lo (i - 8) (by omega)]
      have hsub8 : i - 8 < 8 := by omega
      simp [hsub8]
  have hhi_eq : hi ^^^ (b.setWidth 16 <<< 8) = (((crc >>> 8).setWidth 8 ^^^ b).setWidth 16 <<< 8) := by
    apply BitVec.eq_of_getElem_eq
    intro i hi16
    simp only [hi, BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_shiftLeft,
               bv16_mask_hi i hi16]
    by_cases hlt : i < 8
    · have hnot : ¬ (8 ≤ i) := by omega
      simp [hlt, hnot]
    · have hge : 8 ≤ i := by omega
      have hsub8 : i - 8 < 8 := by omega
      have hadd : 8 + (i - 8) = i := by omega
      simp only [hlt, hge, decide_false, decide_true, Bool.not_false, Bool.true_and,
                 Bool.and_true, BitVec.getElem_setWidth]
      rw [BitVec.getLsbD_xor, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
      simp only [hsub8, decide_true, Bool.true_and, hadd, BitVec.getLsbD_eq_getElem hi16]
  unfold crc16ByteTable crc16Table0Entry crc16ByteBitwise
  conv => rhs; rw [← hsplit]
  rw [BitVec.xor_assoc, crc16StepBitwise_xor, hlo_step, hhi_eq]

theorem crc8Update_append (init : BitVec 8) (a b : List (BitVec 8)) :
    crc8Update init (a ++ b) = crc8Update (crc8Update init a) b := by
  simp [crc8Update, List.foldl_append]

theorem crc8_append (a b : List (BitVec 8)) :
    crc8 (a ++ b) = crc8Update (crc8 a) b :=
  crc8Update_append 0x00#8 a b

theorem crc16Update_append (init : BitVec 16) (a b : List (BitVec 8)) :
    crc16Update init (a ++ b) = crc16Update (crc16Update init a) b := by
  simp [crc16Update, List.foldl_append]

theorem crc16_append (a b : List (BitVec 8)) :
    crc16 (a ++ b) = crc16Update (crc16 a) b :=
  crc16Update_append 0x0000#16 a b

private theorem crc8TableStream_eq_crc8_aux (init : BitVec 8) (data : List (BitVec 8)) :
    data.foldl crc8ByteTable init = data.foldl crc8ByteBitwise init := by
  induction data generalizing init with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldl_cons, crc8ByteTable_eq_bitwise]
    exact ih (crc8ByteBitwise init b)

theorem crc8TableStream_eq_crc8 (data : List (BitVec 8)) :
    crc8TableStream data = crc8 data :=
  crc8TableStream_eq_crc8_aux 0x00#8 data

private theorem crc16TableStream_eq_crc16_aux (init : BitVec 16) (data : List (BitVec 8)) :
    data.foldl crc16ByteTable init = data.foldl crc16ByteBitwise init := by
  induction data generalizing init with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldl_cons, crc16ByteTable_eq_bitwise]
    exact ih (crc16ByteBitwise init b)

theorem crc16TableStream_eq_crc16 (data : List (BitVec 8)) :
    crc16TableStream data = crc16 data :=
  crc16TableStream_eq_crc16_aux 0x0000#16 data

/-- Concrete golden witnesses matching upstream `FLAC__crc8_table` (`src/libFLAC/crc.c:41-74`). -/
theorem crc8_table_golden :
    crc8TableEntry 0x00#8 = 0x00#8 ∧
    crc8TableEntry 0x01#8 = 0x07#8 ∧
    crc8TableEntry 0x02#8 = 0x0E#8 ∧
    crc8TableEntry 0x03#8 = 0x09#8 ∧
    crc8TableEntry 0x04#8 = 0x1C#8 ∧
    crc8TableEntry 0x05#8 = 0x1B#8 ∧
    crc8TableEntry 0x06#8 = 0x12#8 ∧
    crc8TableEntry 0x07#8 = 0x15#8 ∧
    crc8TableEntry 0x80#8 = 0x89#8 ∧
    crc8TableEntry 0xF8#8 = 0xE6#8 ∧
    crc8TableEntry 0xF9#8 = 0xE1#8 ∧
    crc8TableEntry 0xFA#8 = 0xE8#8 ∧
    crc8TableEntry 0xFB#8 = 0xEF#8 ∧
    crc8TableEntry 0xFC#8 = 0xFA#8 ∧
    crc8TableEntry 0xFD#8 = 0xFD#8 ∧
    crc8TableEntry 0xFE#8 = 0xF4#8 ∧
    crc8TableEntry 0xFF#8 = 0xF3#8 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Concrete golden witnesses matching upstream `FLAC__crc16_table[0]` (`src/libFLAC/crc.c:78-110`). -/
theorem crc16_table0_golden :
    crc16Table0Entry 0x00#8 = 0x0000#16 ∧
    crc16Table0Entry 0x01#8 = 0x8005#16 ∧
    crc16Table0Entry 0x02#8 = 0x800F#16 ∧
    crc16Table0Entry 0x03#8 = 0x000A#16 ∧
    crc16Table0Entry 0x04#8 = 0x801B#16 ∧
    crc16Table0Entry 0x05#8 = 0x001E#16 ∧
    crc16Table0Entry 0x06#8 = 0x0014#16 ∧
    crc16Table0Entry 0x07#8 = 0x8011#16 ∧
    crc16Table0Entry 0x80#8 = 0x8303#16 ∧
    crc16Table0Entry 0xF8#8 = 0x8213#16 ∧
    crc16Table0Entry 0xF9#8 = 0x0216#16 ∧
    crc16Table0Entry 0xFA#8 = 0x021C#16 ∧
    crc16Table0Entry 0xFB#8 = 0x8219#16 ∧
    crc16Table0Entry 0xFC#8 = 0x0208#16 ∧
    crc16Table0Entry 0xFD#8 = 0x820D#16 ∧
    crc16Table0Entry 0xFE#8 = 0x8207#16 ∧
    crc16Table0Entry 0xFF#8 = 0x0202#16 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Standard `"123456789"` CRC-8 check value (`0xF4`), proved by single-byte kernel `rfl`. -/
theorem crc8_test_vector_123456789 :
    crc8 [0x31#8, 0x32#8, 0x33#8, 0x34#8, 0x35#8, 0x36#8, 0x37#8, 0x38#8, 0x39#8] = 0xF4#8 := by
  have h1 : crc8ByteBitwise 0x00#8 0x31#8 = 0x97#8 := rfl
  have h2 : crc8ByteBitwise 0x97#8 0x32#8 = 0x72#8 := rfl
  have h3 : crc8ByteBitwise 0x72#8 0x33#8 = 0xC0#8 := rfl
  have h4 : crc8ByteBitwise 0xC0#8 0x34#8 = 0xC2#8 := rfl
  have h5 : crc8ByteBitwise 0xC2#8 0x35#8 = 0xCB#8 := rfl
  have h6 : crc8ByteBitwise 0xCB#8 0x36#8 = 0xFD#8 := rfl
  have h7 : crc8ByteBitwise 0xFD#8 0x37#8 = 0x78#8 := rfl
  have h8 : crc8ByteBitwise 0x78#8 0x38#8 = 0xC7#8 := rfl
  have h9 : crc8ByteBitwise 0xC7#8 0x39#8 = 0xF4#8 := rfl
  simp only [crc8, crc8Update, List.foldl_cons, List.foldl_nil, h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- Standard `"123456789"` CRC-16 check value (`0xFEE8`), proved by single-byte kernel `rfl`. -/
theorem crc16_test_vector_123456789 :
    crc16 [0x31#8, 0x32#8, 0x33#8, 0x34#8, 0x35#8, 0x36#8, 0x37#8, 0x38#8, 0x39#8] = 0xFEE8#16 := by
  have h1 : crc16ByteBitwise 0x0000#16 0x31#8 = 0x80A5#16 := rfl
  have h2 : crc16ByteBitwise 0x80A5#16 0x32#8 = 0xA6AC#16 := rfl
  have h3 : crc16ByteBitwise 0xA6AC#16 0x33#8 = 0xAF7E#16 := rfl
  have h4 : crc16ByteBitwise 0xAF7E#16 0x34#8 = 0xFD59#16 := rfl
  have h5 : crc16ByteBitwise 0xFD59#16 0x35#8 = 0xDBB3#16 := rfl
  have h6 : crc16ByteBitwise 0xDBB3#16 0x36#8 = 0xB16E#16 := rfl
  have h7 : crc16ByteBitwise 0xB16E#16 0x37#8 = 0xED17#16 := rfl
  have h8 : crc16ByteBitwise 0xED17#16 0x38#8 = 0x95FD#16 := rfl
  have h9 : crc16ByteBitwise 0x95FD#16 0x39#8 = 0xFEE8#16 := rfl
  simp only [crc16, crc16Update, List.foldl_cons, List.foldl_nil, h1, h2, h3, h4, h5, h6, h7, h8, h9]

end FlacLean.CodecAlgebra

import FloatLib.Floats.Formats.BinaryInterchange.Model.Fields.Proof
import FloatLib.Floats.Formats.IEEE754.Native
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Machine-Verified IEEE-754 Hex Constant Tables (`FlacLean.HexConstants`)

Option R1 §4 Contract #5 formal verification of all 424 IEEE-754 floating-point
constants used in `flac-rs`, derived verbatim from upstream `xiph/flac` 1.5.0:
- **8 FLAC apodization trigonometric/cosine windows** (`src/libFLAC/window.c`):
  `bartlett_hann`, `blackman`, `blackman_harris_4term_92db`, `flattop`,
  `hamming`, `hann`, `kaiser_bessel`, `nuttall` (28 coefficients × `binary64` + `binary32` = 56).
- **ReplayGain 1.0 scalar calibration constants** (`src/share/replaygain_analysis/replaygain_analysis.c`):
  `ReplayGainReferenceLoudness = 89.0` and `PINK_REF = 64.82` (`binary64` + `binary32` = 4).
- **All 13 ReplayGain 1.0 IIR filter tables** (`8000`..`48000` Hz, `yule_a[11]`,
  `yule_b[11]`, `butter_a[3]`, `butter_b[3]` — 13 × 28 = 364 `binary64` doubles).

Every constant is constructed through `FloatLib`'s `Model.ofFields`, verified for
exact `ExecFloat.Binary.toBits64` / `toBits32` bit-pattern equality, IEEE-754
finiteness (`Model.isFinite = true`), and exact half-ULP quantization error against
its rational decimal specification, followed by `Mathlib` `Real.cos` window range
and coefficient-quantization error propagation theorems.
-/

namespace FlacLean.HexConstants

open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats

/-! ## Section 1: Pure-Kernel IEEE-754 Verification Engine (`F64Entry` & `F32Entry`) -/

structure F64Entry where
  sign     : Bool
  exp      : Nat
  frac     : Nat
  bits     : UInt64
  numAbs   : Nat
  den      : Nat
  errShift : Nat
  deriving DecidableEq

def F64Entry.model (e : F64Entry) : Model FloatFormat.binary64 :=
  Model.ofFields FloatFormat.binary64 e.sign e.exp e.frac

def F64Entry.exec (e : F64Entry) : Binary64 :=
  ExecFloat.Binary.ofModel e.model

noncomputable def F64Entry.realTarget (e : F64Entry) : ℝ :=
  (if e.sign then (-1 : ℝ) else 1) * ((e.numAbs : ℝ) / (e.den : ℝ))

def F64Entry.expectedBitsNat (e : F64Entry) : Nat :=
  (if e.sign then 2 ^ 63 else 0) + e.exp * 2 ^ 52 + e.frac

def F64Entry.valid (e : F64Entry) : Bool :=
  decide (0 < e.exp) &&
  decide (e.exp < 1075) &&
  decide (e.frac < 2 ^ 52) &&
  decide (0 < e.den) &&
  decide (e.expectedBitsNat = e.bits.toNat) &&
  (let k := 1075 - e.exp
   let p := 2 ^ k
   let lhs := (2 ^ 52 + e.frac) * e.den
   let rhs := e.numAbs * p
   let diff := if lhs ≤ rhs then rhs - lhs else lhs - rhs
   decide (diff * 2 ^ e.errShift ≤ e.den * p))

structure F32Entry where
  sign     : Bool
  exp      : Nat
  frac     : Nat
  bits     : UInt32
  numAbs   : Nat
  den      : Nat
  errShift : Nat
  deriving DecidableEq

def F32Entry.model (e : F32Entry) : Model FloatFormat.binary32 :=
  Model.ofFields FloatFormat.binary32 e.sign e.exp e.frac

def F32Entry.exec (e : F32Entry) : Binary32 :=
  ExecFloat.Binary.ofModel e.model

noncomputable def F32Entry.realTarget (e : F32Entry) : ℝ :=
  (if e.sign then (-1 : ℝ) else 1) * ((e.numAbs : ℝ) / (e.den : ℝ))

def F32Entry.expectedBitsNat (e : F32Entry) : Nat :=
  (if e.sign then 2 ^ 31 else 0) + e.exp * 2 ^ 23 + e.frac

def F32Entry.valid (e : F32Entry) : Bool :=
  decide (0 < e.exp) &&
  decide (e.exp < 150) &&
  decide (e.frac < 2 ^ 23) &&
  decide (0 < e.den) &&
  decide (e.expectedBitsNat = e.bits.toNat) &&
  (let k := 150 - e.exp
   let p := 2 ^ k
   let lhs := (2 ^ 23 + e.frac) * e.den
   let rhs := e.numAbs * p
   let diff := if lhs ≤ rhs then rhs - lhs else lhs - rhs
   decide (diff * 2 ^ e.errShift ≤ e.den * p))

private theorem toNatBits_ofFields_binary64_eq
    (sign : Bool) (exp frac : Nat)
    (hexp : exp < 2 ^ 11) (hfrac : frac < 2 ^ 52) :
    (Model.ofFields FloatFormat.binary64 sign exp frac).toNatBits =
      (if sign then 2 ^ 63 else 0) + exp * 2 ^ 52 + frac := by
  have hlt1 : exp * 2 ^ 52 + frac < 2 ^ 63 := by
    have h1 : exp * 2 ^ 52 + frac < (exp + 1) * 2 ^ 52 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (exp + 1) * 2 ^ 52 ≤ 2 ^ 11 * 2 ^ 52 :=
      Nat.mul_le_mul_right (2 ^ 52) hexp
    have h3 : 2 ^ 11 * 2 ^ 52 = 2 ^ 63 := by decide
    omega
  rw [Model.ofFields, Model.toNatBits, Model.ofBits, Model.mkBits_eq_internal_apply]
  simp only [Model.Internal.mkBits, BitVec.toNat_ofNatLT]
  have hsumw : FloatFormat.binary64.expWidth + FloatFormat.binary64.fracWidth = 63 := by decide
  have hfw : FloatFormat.binary64.fracWidth = 52 := by decide
  have hexpm : FloatFormat.expAllOnesNat FloatFormat.binary64 = 2 ^ 11 - 1 := by decide
  have hfracm : FloatFormat.fracMaskNat FloatFormat.binary64 = 2 ^ 52 - 1 := by decide
  rw [hsumw, hfw, hexpm, hfracm, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt hexp, Nat.mod_eq_of_lt hfrac]
  have hinner : Nat.shiftLeft exp 52 ||| frac = exp * 2 ^ 52 + frac := by
    change (exp <<< 52) ||| frac = exp * 2 ^ 52 + frac
    rw [← Nat.shiftLeft_add_eq_or_of_lt hfrac, Nat.shiftLeft_eq]
  rw [Nat.or_assoc, hinner]
  cases sign
  · simp [Nat.zero_or]
  · simp only [↓reduceIte]
    change (1 <<< 63) ||| (exp * 2 ^ 52 + frac) = 2 ^ 63 + exp * 2 ^ 52 + frac
    rw [← Nat.shiftLeft_add_eq_or_of_lt hlt1, Nat.shiftLeft_eq, Nat.one_mul, Nat.add_assoc]

private theorem toBits64_ofFields_eq
    (sign : Bool) (exp frac : Nat)
    (hexp : exp < 2 ^ 11) (hfrac : frac < 2 ^ 52) :
    (ExecFloat.Binary.toBits64
      (ExecFloat.Binary.ofModel (Model.ofFields FloatFormat.binary64 sign exp frac))).toNat =
      (if sign then 2 ^ 63 else 0) + exp * 2 ^ 52 + frac := by
  have hlt : (Model.ofFields FloatFormat.binary64 sign exp frac).toNatBits < 2 ^ 64 := by
    simpa [FloatFormat.binary64, FloatFormat.bitWidth] using
      Model.toNatBits_lt_two_pow (Model.ofFields FloatFormat.binary64 sign exp frac)
  have hnat :
      (ExecFloat.Binary.toBits64
        (ExecFloat.Binary.ofModel (Model.ofFields FloatFormat.binary64 sign exp frac))).toNat =
        (Model.ofFields FloatFormat.binary64 sign exp frac).toNatBits := by
    change (UInt64.ofNat (Model.ofFields FloatFormat.binary64 sign exp frac).toNatBits).toNat = _
    exact UInt64.toNat_ofNat_of_lt (by simpa [UInt64.size] using hlt)
  rw [hnat]
  exact toNatBits_ofFields_binary64_eq sign exp frac hexp hfrac

private theorem toNatBits_ofFields_binary32_eq
    (sign : Bool) (exp frac : Nat)
    (hexp : exp < 2 ^ 8) (hfrac : frac < 2 ^ 23) :
    (Model.ofFields FloatFormat.binary32 sign exp frac).toNatBits =
      (if sign then 2 ^ 31 else 0) + exp * 2 ^ 23 + frac := by
  have hlt1 : exp * 2 ^ 23 + frac < 2 ^ 31 := by
    have h1 : exp * 2 ^ 23 + frac < (exp + 1) * 2 ^ 23 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (exp + 1) * 2 ^ 23 ≤ 2 ^ 8 * 2 ^ 23 :=
      Nat.mul_le_mul_right (2 ^ 23) hexp
    have h3 : 2 ^ 8 * 2 ^ 23 = 2 ^ 31 := by decide
    omega
  rw [Model.ofFields, Model.toNatBits, Model.ofBits, Model.mkBits_eq_internal_apply]
  simp only [Model.Internal.mkBits, BitVec.toNat_ofNatLT]
  have hsumw : FloatFormat.binary32.expWidth + FloatFormat.binary32.fracWidth = 31 := by decide
  have hfw : FloatFormat.binary32.fracWidth = 23 := by decide
  have hexpm : FloatFormat.expAllOnesNat FloatFormat.binary32 = 2 ^ 8 - 1 := by decide
  have hfracm : FloatFormat.fracMaskNat FloatFormat.binary32 = 2 ^ 23 - 1 := by decide
  rw [hsumw, hfw, hexpm, hfracm, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt hexp, Nat.mod_eq_of_lt hfrac]
  have hinner : Nat.shiftLeft exp 23 ||| frac = exp * 2 ^ 23 + frac := by
    change (exp <<< 23) ||| frac = exp * 2 ^ 23 + frac
    rw [← Nat.shiftLeft_add_eq_or_of_lt hfrac, Nat.shiftLeft_eq]
  rw [Nat.or_assoc, hinner]
  cases sign
  · simp [Nat.zero_or]
  · simp only [↓reduceIte]
    change (1 <<< 31) ||| (exp * 2 ^ 23 + frac) = 2 ^ 31 + exp * 2 ^ 23 + frac
    rw [← Nat.shiftLeft_add_eq_or_of_lt hlt1, Nat.shiftLeft_eq, Nat.one_mul, Nat.add_assoc]

private theorem toBits32_ofFields_eq
    (sign : Bool) (exp frac : Nat)
    (hexp : exp < 2 ^ 8) (hfrac : frac < 2 ^ 23) :
    (ExecFloat.Binary.toBits32
      (ExecFloat.Binary.ofModel (Model.ofFields FloatFormat.binary32 sign exp frac))).toNat =
      (if sign then 2 ^ 31 else 0) + exp * 2 ^ 23 + frac := by
  have hlt : (Model.ofFields FloatFormat.binary32 sign exp frac).toNatBits < 2 ^ 32 := by
    simpa [FloatFormat.binary32, FloatFormat.bitWidth] using
      Model.toNatBits_lt_two_pow (Model.ofFields FloatFormat.binary32 sign exp frac)
  have hnat :
      (ExecFloat.Binary.toBits32
        (ExecFloat.Binary.ofModel (Model.ofFields FloatFormat.binary32 sign exp frac))).toNat =
        (Model.ofFields FloatFormat.binary32 sign exp frac).toNatBits := by
    change (UInt32.ofNat (Model.ofFields FloatFormat.binary32 sign exp frac).toNatBits).toNat = _
    exact UInt32.toNat_ofNat_of_lt (by simpa [UInt32.size] using hlt)
  rw [hnat]
  exact toNatBits_ofFields_binary32_eq sign exp frac hexp hfrac

/-- Master pure-kernel soundness theorem for `F64Entry`: a valid entry has exact
IEEE-754 `binary64` interchange bits, is strictly finite, and lies within
`2 ^ (-errShift)` of its rational target. -/
theorem F64Entry.sound (e : F64Entry) (h : e.valid = true) :
    ExecFloat.Binary.toBits64 e.exec = e.bits ∧
    Model.isFinite e.model = true ∧
    |Model.toReal e.model - e.realTarget| ≤ (2 : ℝ) ^ (-(e.errShift : ℤ)) := by
  unfold F64Entry.valid at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hexp_pos, hexp_lt⟩, hfrac_lt⟩, hden_pos⟩, hbits_nat⟩, herr_nat⟩
  have hexp_ieee : e.exp < FloatFormat.binary64.expAllOnesNat := by
    have : FloatFormat.binary64.expAllOnesNat = 2047 := by decide
    omega
  have hexp_w : e.exp < 2 ^ 11 := by omega
  have hbits_eq : ExecFloat.Binary.toBits64 e.exec = e.bits := by
    apply UInt64.ext
    rw [F64Entry.exec, F64Entry.model, toBits64_ofFields_eq e.sign e.exp e.frac hexp_w hfrac_lt]
    exact hbits_nat
  have hfin : Model.isFinite e.model = true :=
    Model.isFinite_ofFields_ieee FloatFormat.binary64 (by decide) e.sign e.exp e.frac hexp_ieee
  have hreal_eq :
      Model.toReal e.model =
        (if e.sign then (-1 : ℝ) else 1) * (((2 ^ 52 + e.frac : Nat) : ℝ) / ((2 ^ (1075 - e.exp) : Nat) : ℝ)) := by
    rw [F64Entry.model]
    rw [Model.toReal_ofFields_normal FloatFormat.binary64 e.sign e.exp e.frac
      (Nat.ne_of_gt hexp_pos) (by simpa [FloatFormat.binary64] using hexp_ieee)
      (by simpa [FloatFormat.binary64] using hfrac_lt)]
    rw [FloatLib.Floats.Formats.Flocq.bpow_binaryRadix]
    have hpow2 : (Model.pow2 FloatFormat.binary64.fracWidth : Nat) = 2 ^ 52 := by decide
    have hexp_z :
        (Int.ofNat e.exp - Int.ofNat FloatFormat.binary64.exponentBias -
          Int.ofNat FloatFormat.binary64.fracWidth : ℤ) =
          -((1075 - e.exp : Nat) : ℤ) := by
      have hb : FloatFormat.binary64.exponentBias = 1023 := by decide
      have hf : FloatFormat.binary64.fracWidth = 52 := by decide
      rw [hb, hf]
      simp only [Int.ofNat_eq_natCast]
      omega
    rw [hpow2, hexp_z, zpow_neg, zpow_natCast, div_eq_mul_inv]
    simp only [Nat.cast_add, Nat.cast_pow]
    cases e.sign
    · simp
    · simp; ring
  have herr : |Model.toReal e.model - e.realTarget| ≤ (2 : ℝ) ^ (-(e.errShift : ℤ)) := by
    rw [hreal_eq, F64Entry.realTarget]
    set k : Nat := 1075 - e.exp
    set p : Nat := 2 ^ k
    set lhs : Nat := (2 ^ 52 + e.frac) * e.den
    set rhs : Nat := e.numAbs * p
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hden_rpos : (0 : ℝ) < (e.den : ℝ) := Nat.cast_pos.mpr hden_pos
    have hsign_abs : |(if e.sign then (-1 : ℝ) else 1)| = 1 := by
      cases e.sign <;> norm_num
    have hfactor :
        |(if e.sign then (-1 : ℝ) else 1) * (((2 ^ 52 + e.frac : Nat) : ℝ) / (p : ℝ)) -
         (if e.sign then (-1 : ℝ) else 1) * ((e.numAbs : ℝ) / (e.den : ℝ))| =
          |((lhs : ℝ) - (rhs : ℝ))| / ((e.den : ℝ) * (p : ℝ)) := by
      rw [← mul_sub, abs_mul, hsign_abs, one_mul]
      have hsub :
          (((2 ^ 52 + e.frac : Nat) : ℝ) / (p : ℝ)) - ((e.numAbs : ℝ) / (e.den : ℝ)) =
            ((lhs : ℝ) - (rhs : ℝ)) / ((e.den : ℝ) * (p : ℝ)) := by
        have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
        have hd_ne : (e.den : ℝ) ≠ 0 := ne_of_gt hden_rpos
        have hlhs : (lhs : ℝ) = ((2 ^ 52 + e.frac : Nat) : ℝ) * (e.den : ℝ) := by
          simp [lhs, Nat.cast_mul]
        have hrhs : (rhs : ℝ) = (e.numAbs : ℝ) * (p : ℝ) := by
          simp [rhs, Nat.cast_mul]
        rw [hlhs, hrhs]
        field_simp
      rw [hsub, abs_div, abs_of_pos (mul_pos hden_rpos hp_pos)]
    rw [hfactor]
    have hdiff_r : |((lhs : ℝ) - (rhs : ℝ))| * ((2 ^ e.errShift : Nat) : ℝ) ≤ (e.den : ℝ) * (p : ℝ) := by
      by_cases hle : lhs ≤ rhs
      · have h1 : (rhs - lhs) * 2 ^ e.errShift ≤ e.den * p := by
          change (if lhs ≤ rhs then rhs - lhs else lhs - rhs) * 2 ^ e.errShift ≤ e.den * p at herr_nat
          simpa only [hle, ↓reduceIte] using herr_nat
        have hcast : ((rhs - lhs : Nat) : ℝ) * ((2 ^ e.errShift : Nat) : ℝ) ≤ (e.den : ℝ) * (p : ℝ) := by
          exact_mod_cast h1
        have hsub : ((rhs - lhs : Nat) : ℝ) = (rhs : ℝ) - (lhs : ℝ) := Nat.cast_sub hle
        have habs : |((lhs : ℝ) - (rhs : ℝ))| = (rhs : ℝ) - (lhs : ℝ) := by
          have hle_r : (lhs : ℝ) ≤ (rhs : ℝ) := Nat.cast_le.mpr hle
          rw [abs_of_nonpos (by linarith)]; ring
        rw [habs, ← hsub]; exact hcast
      · have hge : rhs ≤ lhs := Nat.le_of_not_ge hle
        have h1 : (lhs - rhs) * 2 ^ e.errShift ≤ e.den * p := by
          change (if lhs ≤ rhs then rhs - lhs else lhs - rhs) * 2 ^ e.errShift ≤ e.den * p at herr_nat
          simpa only [hle, ↓reduceIte] using herr_nat
        have hcast : ((lhs - rhs : Nat) : ℝ) * ((2 ^ e.errShift : Nat) : ℝ) ≤ (e.den : ℝ) * (p : ℝ) := by
          exact_mod_cast h1
        have hsub : ((lhs - rhs : Nat) : ℝ) = (lhs : ℝ) - (rhs : ℝ) := Nat.cast_sub hge
        have habs : |((lhs : ℝ) - (rhs : ℝ))| = (lhs : ℝ) - (rhs : ℝ) := by
          have hge_r : (rhs : ℝ) ≤ (lhs : ℝ) := Nat.cast_le.mpr hge
          exact abs_of_nonneg (by linarith)
        rw [habs, ← hsub]; exact hcast
    rw [zpow_neg, zpow_natCast, ← one_div]
    rw [div_le_div_iff₀ (mul_pos hden_rpos hp_pos) (by positivity)]
    simpa [Nat.cast_pow, one_mul] using hdiff_r
  exact ⟨hbits_eq, hfin, herr⟩

/-- Master pure-kernel soundness theorem for `F32Entry`: a valid entry has exact
IEEE-754 `binary32` interchange bits, is strictly finite, and lies within
`2 ^ (-errShift)` of its rational target. -/
theorem F32Entry.sound (e : F32Entry) (h : e.valid = true) :
    ExecFloat.Binary.toBits32 e.exec = e.bits ∧
    Model.isFinite e.model = true ∧
    |Model.toReal e.model - e.realTarget| ≤ (2 : ℝ) ^ (-(e.errShift : ℤ)) := by
  unfold F32Entry.valid at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hexp_pos, hexp_lt⟩, hfrac_lt⟩, hden_pos⟩, hbits_nat⟩, herr_nat⟩
  have hexp_ieee : e.exp < FloatFormat.binary32.expAllOnesNat := by
    have : FloatFormat.binary32.expAllOnesNat = 255 := by decide
    omega
  have hexp_w : e.exp < 2 ^ 8 := by omega
  have hbits_eq : ExecFloat.Binary.toBits32 e.exec = e.bits := by
    apply UInt32.ext
    rw [F32Entry.exec, F32Entry.model, toBits32_ofFields_eq e.sign e.exp e.frac hexp_w hfrac_lt]
    exact hbits_nat
  have hfin : Model.isFinite e.model = true :=
    Model.isFinite_ofFields_ieee FloatFormat.binary32 (by decide) e.sign e.exp e.frac hexp_ieee
  have hreal_eq :
      Model.toReal e.model =
        (if e.sign then (-1 : ℝ) else 1) * (((2 ^ 23 + e.frac : Nat) : ℝ) / ((2 ^ (150 - e.exp) : Nat) : ℝ)) := by
    rw [F32Entry.model]
    rw [Model.toReal_ofFields_normal FloatFormat.binary32 e.sign e.exp e.frac
      (Nat.ne_of_gt hexp_pos) (by simpa [FloatFormat.binary32] using hexp_ieee)
      (by simpa [FloatFormat.binary32] using hfrac_lt)]
    rw [FloatLib.Floats.Formats.Flocq.bpow_binaryRadix]
    have hpow2 : (Model.pow2 FloatFormat.binary32.fracWidth : Nat) = 2 ^ 23 := by decide
    have hexp_z :
        (Int.ofNat e.exp - Int.ofNat FloatFormat.binary32.exponentBias -
          Int.ofNat FloatFormat.binary32.fracWidth : ℤ) =
          -((150 - e.exp : Nat) : ℤ) := by
      have hb : FloatFormat.binary32.exponentBias = 127 := by decide
      have hf : FloatFormat.binary32.fracWidth = 23 := by decide
      rw [hb, hf]
      simp only [Int.ofNat_eq_natCast]
      omega
    rw [hpow2, hexp_z, zpow_neg, zpow_natCast, div_eq_mul_inv]
    simp only [Nat.cast_add, Nat.cast_pow]
    cases e.sign
    · simp
    · simp; ring
  have herr : |Model.toReal e.model - e.realTarget| ≤ (2 : ℝ) ^ (-(e.errShift : ℤ)) := by
    rw [hreal_eq, F32Entry.realTarget]
    set k : Nat := 150 - e.exp
    set p : Nat := 2 ^ k
    set lhs : Nat := (2 ^ 23 + e.frac) * e.den
    set rhs : Nat := e.numAbs * p
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hden_rpos : (0 : ℝ) < (e.den : ℝ) := Nat.cast_pos.mpr hden_pos
    have hsign_abs : |(if e.sign then (-1 : ℝ) else 1)| = 1 := by
      cases e.sign <;> norm_num
    have hfactor :
        |(if e.sign then (-1 : ℝ) else 1) * (((2 ^ 23 + e.frac : Nat) : ℝ) / (p : ℝ)) -
         (if e.sign then (-1 : ℝ) else 1) * ((e.numAbs : ℝ) / (e.den : ℝ))| =
          |((lhs : ℝ) - (rhs : ℝ))| / ((e.den : ℝ) * (p : ℝ)) := by
      rw [← mul_sub, abs_mul, hsign_abs, one_mul]
      have hsub :
          (((2 ^ 23 + e.frac : Nat) : ℝ) / (p : ℝ)) - ((e.numAbs : ℝ) / (e.den : ℝ)) =
            ((lhs : ℝ) - (rhs : ℝ)) / ((e.den : ℝ) * (p : ℝ)) := by
        have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
        have hd_ne : (e.den : ℝ) ≠ 0 := ne_of_gt hden_rpos
        have hlhs : (lhs : ℝ) = ((2 ^ 23 + e.frac : Nat) : ℝ) * (e.den : ℝ) := by
          simp [lhs, Nat.cast_mul]
        have hrhs : (rhs : ℝ) = (e.numAbs : ℝ) * (p : ℝ) := by
          simp [rhs, Nat.cast_mul]
        rw [hlhs, hrhs]
        field_simp
      rw [hsub, abs_div, abs_of_pos (mul_pos hden_rpos hp_pos)]
    rw [hfactor]
    have hdiff_r : |((lhs : ℝ) - (rhs : ℝ))| * ((2 ^ e.errShift : Nat) : ℝ) ≤ (e.den : ℝ) * (p : ℝ) := by
      by_cases hle : lhs ≤ rhs
      · have h1 : (rhs - lhs) * 2 ^ e.errShift ≤ e.den * p := by
          change (if lhs ≤ rhs then rhs - lhs else lhs - rhs) * 2 ^ e.errShift ≤ e.den * p at herr_nat
          simpa only [hle, ↓reduceIte] using herr_nat
        have hcast : ((rhs - lhs : Nat) : ℝ) * ((2 ^ e.errShift : Nat) : ℝ) ≤ (e.den : ℝ) * (p : ℝ) := by
          exact_mod_cast h1
        have hsub : ((rhs - lhs : Nat) : ℝ) = (rhs : ℝ) - (lhs : ℝ) := Nat.cast_sub hle
        have habs : |((lhs : ℝ) - (rhs : ℝ))| = (rhs : ℝ) - (lhs : ℝ) := by
          have hle_r : (lhs : ℝ) ≤ (rhs : ℝ) := Nat.cast_le.mpr hle
          rw [abs_of_nonpos (by linarith)]; ring
        rw [habs, ← hsub]; exact hcast
      · have hge : rhs ≤ lhs := Nat.le_of_not_ge hle
        have h1 : (lhs - rhs) * 2 ^ e.errShift ≤ e.den * p := by
          change (if lhs ≤ rhs then rhs - lhs else lhs - rhs) * 2 ^ e.errShift ≤ e.den * p at herr_nat
          simpa only [hle, ↓reduceIte] using herr_nat
        have hcast : ((lhs - rhs : Nat) : ℝ) * ((2 ^ e.errShift : Nat) : ℝ) ≤ (e.den : ℝ) * (p : ℝ) := by
          exact_mod_cast h1
        have hsub : ((lhs - rhs : Nat) : ℝ) = (lhs : ℝ) - (rhs : ℝ) := Nat.cast_sub hge
        have habs : |((lhs : ℝ) - (rhs : ℝ))| = (lhs : ℝ) - (rhs : ℝ) := by
          have hge_r : (rhs : ℝ) ≤ (lhs : ℝ) := Nat.cast_le.mpr hge
          exact abs_of_nonneg (by linarith)
        rw [habs, ← hsub]; exact hcast
    rw [zpow_neg, zpow_natCast, ← one_div]
    rw [div_le_div_iff₀ (mul_pos hden_rpos hp_pos) (by positivity)]
    simpa [Nat.cast_pow, one_mul] using hdiff_r
  exact ⟨hbits_eq, hfin, herr⟩

/-! ## Section 2 & 3: Verified Hex Constant Tables (Windows + ReplayGain Scalars + 13 IIR Tables) -/

def windowEntriesF64 : List (String × F64Entry) := [
  ("bartlett_hann.a0", ⟨false, 1022, 1080863910568919, 0x3fe3d70a3d70a3d7, 62, 100, 54⟩),
  ("bartlett_hann.a1", ⟨false, 1021, 4143311657180856, 0x3fdeb851eb851eb8, 48, 100, 55⟩),
  ("bartlett_hann.a2", ⟨false, 1021, 2341871806232658, 0x3fd851eb851eb852, 38, 100, 55⟩),
  ("bartlett_hann.center", ⟨false, 1022, 0, 0x3fe0000000000000, 5, 10, 54⟩),
  ("blackman.a0", ⟨false, 1021, 3062447746611937, 0x3fdae147ae147ae1, 42, 100, 55⟩),
  ("blackman.a1", ⟨false, 1022, 0, 0x3fe0000000000000, 5, 10, 54⟩),
  ("blackman.a2", ⟨false, 1019, 1261007895663739, 0x3fb47ae147ae147b, 8, 100, 57⟩),
  ("blackman_harris_4term_92db.a0", ⟨false, 1021, 1959065837906166, 0x3fd6f5c28f5c28f6, 35875, 100000, 55⟩),
  ("blackman_harris_4term_92db.a1", ⟨false, 1021, 4292651020824462, 0x3fdf4024b33daf8e, 48829, 100000, 55⟩),
  ("blackman_harris_4term_92db.a2", ⟨false, 1020, 586548815468733, 0x3fc2157689ca18bd, 14128, 100000, 56⟩),
  ("blackman_harris_4term_92db.a3", ⟨false, 1016, 2229461959533490, 0x3f87ebaf102363b2, 1168, 100000, 60⟩),
  ("flattop.a0", ⟨false, 1020, 3263450603740886, 0x3fcb98174dfa5ed6, 21557895, 100000000, 56⟩),
  ("flattop.a1", ⟨false, 1021, 3001767686384628, 0x3fdaaa1780a52bf4, 41663158, 100000000, 55⟩),
  ("flattop.a2", ⟨false, 1021, 491129392838972, 0x3fd1beadf8ffb93c, 277263158, 1000000000, 55⟩),
  ("flattop.a3", ⟨false, 1019, 1518898205672999, 0x3fb5656e0bffc627, 83578947, 1000000000, 57⟩),
  ("flattop.a4", ⟨false, 1015, 3506170340246965, 0x3f7c74d7e5a705b5, 6947368, 1000000000, 61⟩),
  ("hamming.a0", ⟨false, 1022, 360287970189640, 0x3fe147ae147ae148, 54, 100, 54⟩),
  ("hamming.a1", ⟨false, 1021, 3783023686991217, 0x3fdd70a3d70a3d71, 46, 100, 55⟩),
  ("hann.a0", ⟨false, 1022, 0, 0x3fe0000000000000, 5, 10, 54⟩),
  ("hann.a1", ⟨false, 1022, 0, 0x3fe0000000000000, 5, 10, 54⟩),
  ("kaiser_bessel.a0", ⟨false, 1021, 2738188573441262, 0x3fd9ba5e353f7cee, 402, 1000, 55⟩),
  ("kaiser_bessel.a1", ⟨false, 1021, 4467570830351532, 0x3fdfdf3b645a1cac, 498, 1000, 55⟩),
  ("kaiser_bessel.a2", ⟨false, 1019, 2558044588346442, 0x3fb916872b020c4a, 98, 1000, 57⟩),
  ("kaiser_bessel.a3", ⟨false, 1013, 108086391056892, 0x3f50624dd2f1a9fc, 1, 1000, 63⟩),
  ("nuttall.a0", ⟨false, 1021, 2046109610064132, 0x3fd744ed047ab904, 3635819, 10000000, 55⟩),
  ("nuttall.a1", ⟨false, 1021, 4308638799501627, 0x3fdf4eaf251c193b, 4891775, 10000000, 55⟩),
  ("nuttall.a2", ⟨false, 1020, 417916031021473, 0x3fc17c17a89331a1, 1365995, 10000000, 56⟩),
  ("nuttall.a3", ⟨false, 1016, 1630576883965464, 0x3f85cb0043f29e18, 106411, 10000000, 60⟩)
]

def windowEntriesF32 : List (String × F32Entry) := [
  ("bartlett_hann.a0", ⟨false, 126, 2013266, 0x3f1eb852, 62, 100, 25⟩),
  ("bartlett_hann.a1", ⟨false, 125, 7717519, 0x3ef5c28f, 48, 100, 26⟩),
  ("bartlett_hann.a2", ⟨false, 125, 4362076, 0x3ec28f5c, 38, 100, 26⟩),
  ("bartlett_hann.center", ⟨false, 126, 0, 0x3f000000, 5, 10, 25⟩),
  ("blackman.a0", ⟨false, 125, 5704253, 0x3ed70a3d, 42, 100, 26⟩),
  ("blackman.a1", ⟨false, 126, 0, 0x3f000000, 5, 10, 25⟩),
  ("blackman.a2", ⟨false, 123, 2348810, 0x3da3d70a, 8, 100, 28⟩),
  ("blackman_harris_4term_92db.a0", ⟨false, 125, 3649044, 0x3eb7ae14, 35875, 100000, 26⟩),
  ("blackman_harris_4term_92db.a1", ⟨false, 125, 7995686, 0x3efa0126, 48829, 100000, 26⟩),
  ("blackman_harris_4term_92db.a2", ⟨false, 124, 1092532, 0x3e10abb4, 14128, 100000, 27⟩),
  ("blackman_harris_4term_92db.a3", ⟨false, 120, 4152697, 0x3c3f5d79, 1168, 100000, 31⟩),
  ("flattop.a0", ⟨false, 124, 6078650, 0x3e5cc0ba, 21557895, 100000000, 27⟩),
  ("flattop.a1", ⟨false, 125, 5591228, 0x3ed550bc, 41663158, 100000000, 26⟩),
  ("flattop.a2", ⟨false, 125, 914800, 0x3e8df570, 277263158, 1000000000, 26⟩),
  ("flattop.a3", ⟨false, 123, 2829168, 0x3dab2b70, 83578947, 1000000000, 28⟩),
  ("flattop.a4", ⟨false, 119, 6530751, 0x3be3a6bf, 6947368, 1000000000, 32⟩),
  ("hamming.a0", ⟨false, 126, 671089, 0x3f0a3d71, 54, 100, 25⟩),
  ("hamming.a1", ⟨false, 125, 7046431, 0x3eeb851f, 46, 100, 26⟩),
  ("hann.a0", ⟨false, 126, 0, 0x3f000000, 5, 10, 25⟩),
  ("hann.a1", ⟨false, 126, 0, 0x3f000000, 5, 10, 25⟩),
  ("kaiser_bessel.a0", ⟨false, 125, 5100274, 0x3ecdd2f2, 402, 1000, 26⟩),
  ("kaiser_bessel.a1", ⟨false, 125, 8321499, 0x3efef9db, 498, 1000, 26⟩),
  ("kaiser_bessel.a2", ⟨false, 123, 4764729, 0x3dc8b439, 98, 1000, 28⟩),
  ("kaiser_bessel.a3", ⟨false, 117, 201327, 0x3a83126f, 1, 1000, 34⟩),
  ("nuttall.a0", ⟨false, 125, 3811176, 0x3eba2768, 3635819, 10000000, 26⟩),
  ("nuttall.a1", ⟨false, 125, 8025465, 0x3efa7579, 4891775, 10000000, 26⟩),
  ("nuttall.a2", ⟨false, 124, 778429, 0x3e0be0bd, 1365995, 10000000, 27⟩),
  ("nuttall.a3", ⟨false, 120, 3037186, 0x3c2e5802, 106411, 10000000, 31⟩)
]

def replayGainScalarsF64 : List (String × F64Entry) := [
  ("reference_loudness_db", ⟨false, 1029, 1759218604441600, 0x4056400000000000, 890, 10, 47⟩),
  ("pink_ref", ⟨false, 1029, 57702370225684, 0x4050347ae147ae14, 6482, 100, 47⟩)
]

def replayGainScalarsF32 : List (String × F32Entry) := [
  ("reference_loudness_db", ⟨false, 133, 3276800, 0x42b20000, 890, 10, 18⟩),
  ("pink_ref", ⟨false, 133, 107479, 0x4281a3d7, 6482, 100, 18⟩)
]

-- Named window coefficient accessors (indexed directly into verified tables)
def win_bartlett_hann_a0_f64 : F64Entry := windowEntriesF64[0].2
def win_bartlett_hann_a0_f32 : F32Entry := windowEntriesF32[0].2
def win_bartlett_hann_a1_f64 : F64Entry := windowEntriesF64[1].2
def win_bartlett_hann_a1_f32 : F32Entry := windowEntriesF32[1].2
def win_bartlett_hann_a2_f64 : F64Entry := windowEntriesF64[2].2
def win_bartlett_hann_a2_f32 : F32Entry := windowEntriesF32[2].2
def win_bartlett_hann_center_f64 : F64Entry := windowEntriesF64[3].2
def win_bartlett_hann_center_f32 : F32Entry := windowEntriesF32[3].2
def win_blackman_a0_f64 : F64Entry := windowEntriesF64[4].2
def win_blackman_a0_f32 : F32Entry := windowEntriesF32[4].2
def win_blackman_a1_f64 : F64Entry := windowEntriesF64[5].2
def win_blackman_a1_f32 : F32Entry := windowEntriesF32[5].2
def win_blackman_a2_f64 : F64Entry := windowEntriesF64[6].2
def win_blackman_a2_f32 : F32Entry := windowEntriesF32[6].2
def win_blackman_harris_4term_92db_a0_f64 : F64Entry := windowEntriesF64[7].2
def win_blackman_harris_4term_92db_a0_f32 : F32Entry := windowEntriesF32[7].2
def win_blackman_harris_4term_92db_a1_f64 : F64Entry := windowEntriesF64[8].2
def win_blackman_harris_4term_92db_a1_f32 : F32Entry := windowEntriesF32[8].2
def win_blackman_harris_4term_92db_a2_f64 : F64Entry := windowEntriesF64[9].2
def win_blackman_harris_4term_92db_a2_f32 : F32Entry := windowEntriesF32[9].2
def win_blackman_harris_4term_92db_a3_f64 : F64Entry := windowEntriesF64[10].2
def win_blackman_harris_4term_92db_a3_f32 : F32Entry := windowEntriesF32[10].2
def win_flattop_a0_f64 : F64Entry := windowEntriesF64[11].2
def win_flattop_a0_f32 : F32Entry := windowEntriesF32[11].2
def win_flattop_a1_f64 : F64Entry := windowEntriesF64[12].2
def win_flattop_a1_f32 : F32Entry := windowEntriesF32[12].2
def win_flattop_a2_f64 : F64Entry := windowEntriesF64[13].2
def win_flattop_a2_f32 : F32Entry := windowEntriesF32[13].2
def win_flattop_a3_f64 : F64Entry := windowEntriesF64[14].2
def win_flattop_a3_f32 : F32Entry := windowEntriesF32[14].2
def win_flattop_a4_f64 : F64Entry := windowEntriesF64[15].2
def win_flattop_a4_f32 : F32Entry := windowEntriesF32[15].2
def win_hamming_a0_f64 : F64Entry := windowEntriesF64[16].2
def win_hamming_a0_f32 : F32Entry := windowEntriesF32[16].2
def win_hamming_a1_f64 : F64Entry := windowEntriesF64[17].2
def win_hamming_a1_f32 : F32Entry := windowEntriesF32[17].2
def win_hann_a0_f64 : F64Entry := windowEntriesF64[18].2
def win_hann_a0_f32 : F32Entry := windowEntriesF32[18].2
def win_hann_a1_f64 : F64Entry := windowEntriesF64[19].2
def win_hann_a1_f32 : F32Entry := windowEntriesF32[19].2
def win_kaiser_bessel_a0_f64 : F64Entry := windowEntriesF64[20].2
def win_kaiser_bessel_a0_f32 : F32Entry := windowEntriesF32[20].2
def win_kaiser_bessel_a1_f64 : F64Entry := windowEntriesF64[21].2
def win_kaiser_bessel_a1_f32 : F32Entry := windowEntriesF32[21].2
def win_kaiser_bessel_a2_f64 : F64Entry := windowEntriesF64[22].2
def win_kaiser_bessel_a2_f32 : F32Entry := windowEntriesF32[22].2
def win_kaiser_bessel_a3_f64 : F64Entry := windowEntriesF64[23].2
def win_kaiser_bessel_a3_f32 : F32Entry := windowEntriesF32[23].2
def win_nuttall_a0_f64 : F64Entry := windowEntriesF64[24].2
def win_nuttall_a0_f32 : F32Entry := windowEntriesF32[24].2
def win_nuttall_a1_f64 : F64Entry := windowEntriesF64[25].2
def win_nuttall_a1_f32 : F32Entry := windowEntriesF32[25].2
def win_nuttall_a2_f64 : F64Entry := windowEntriesF64[26].2
def win_nuttall_a2_f32 : F32Entry := windowEntriesF32[26].2
def win_nuttall_a3_f64 : F64Entry := windowEntriesF64[27].2
def win_nuttall_a3_f32 : F32Entry := windowEntriesF32[27].2

-- ReplayGain 1.0 filter table: 8000 Hz
def rg_8000_yule_a : List F64Entry := [
  ⟨false, 1023, 0, 0x3ff0000000000000, 100000000000000, 100000000000000, 53⟩,
  ⟨true, 1021, 8984132901916, 0xbfd0082bc80cdc1c, 25049871956020, 100000000000000, 55⟩,
  ⟨true, 1021, 3277529272509332, 0xbfdba4e540076394, 43193942311114, 100000000000000, 55⟩,
  ⟨true, 1018, 431885862249965, 0xbfa188cc436725ed, 3424681017675, 100000000000000, 58⟩,
  ⟨true, 1018, 2238582698846764, 0xbfa7f3faa690aa2c, 4678328784242, 100000000000000, 58⟩,
  ⟨false, 1021, 253696810409869, 0x3fd0e6bc6443df8d, 26408300200955, 100000000000000, 55⟩,
  ⟨false, 1020, 941479495652963, 0x3fc3584546e6d663, 15113130533216, 100000000000000, 56⟩,
  ⟨true, 1020, 1821793731275288, 0xbfc678e96834ea18, 17556493366449, 100000000000000, 56⟩,
  ⟨true, 1020, 2278104172537705, 0xbfc817ec75f72769, 18823009262115, 100000000000000, 56⟩,
  ⟨false, 1018, 3390627470682618, 0x3fac0bc1f9f4a9fa, 5477720428674, 100000000000000, 58⟩,
  ⟨false, 1018, 2276169242522427, 0x3fa81629f326333b, 4704409688120, 100000000000000, 58⟩
]
def rg_8000_yule_b : List F64Entry := [
  ⟨false, 1022, 328653718592887, 0x3fe12ae8a8269d77, 53648789255105, 100000000000000, 54⟩,
  ⟨true, 1021, 3091817404253661, 0xbfdafbfdd61745dd, 42163034350696, 100000000000000, 55⟩,
  ⟨true, 1014, 1859457441967037, 0xbf669b2aac4dabbd, 275953611929, 100000000000000, 62⟩,
  ⟨false, 1018, 1647009213920213, 0x3fa5d9f2372333d5, 4267842219415, 100000000000000, 58⟩,
  ⟨true, 1019, 2856985734746154, 0xbfba2669d3d9102a, 10214864179676, 100000000000000, 57⟩,
  ⟨false, 1020, 753280104272348, 0x3fc2ad1ab10811dc, 14590772289388, 100000000000000, 56⟩,
  ⟨true, 1017, 2586478109543373, 0xbf9930635cf04bcd, 2459864859345, 100000000000000, 59⟩,
  ⟨true, 1019, 3568519178971303, 0xbfbcad8c9e0968a7, 11202315195388, 100000000000000, 57⟩,
  ⟨true, 1018, 1347526190699487, 0xbfa4c99163ec13df, 4060034127000, 100000000000000, 58⟩,
  ⟨false, 1018, 2397594733712826, 0x3fa88499866b15ba, 4788665548180, 100000000000000, 58⟩,
  ⟨true, 1017, 1889167957345275, 0xbf96b6303104c3fb, 2217936801134, 100000000000000, 59⟩
]
def rg_8000_butter_a : List F64Entry := [
  ⟨false, 1023, 0, 0x3ff0000000000000, 100000000000000, 100000000000000, 53⟩,
  ⟨true, 1023, 4003849045081205, 0xbffe397ac010fc75, 188903307939452, 100000000000000, 53⟩,
  ⟨false, 1022, 3556711902547337, 0x3feca2cf85850d89, 89487434461664, 100000000000000, 54⟩
]
def rg_8000_butter_b : List F64Entry := [
  ⟨false, 1022, 4017002405020061, 0x3fee45714169c19d, 94597685600279, 100000000000000, 54⟩,
  ⟨true, 1023, 4017002405020061, 0xbffe45714169c19d, 189195371200558, 100000000000000, 53⟩,
  ⟨false, 1022, 4017002405020061, 0x3fee45714169c19d, 94597685600279, 100000000000000, 54⟩
]
def rg_8000_all : List F64Entry :=
  rg_8000_yule_a ++ rg_8000_yule_b ++ rg_8000_butter_a ++ rg_8000_butter_b

theorem rg_8000_verified :
    ∀ e ∈ rg_8000_all,
      ExecFloat.Binary.toBits64 e.exec = e.bits ∧
      Model.isFinite e.model = true ∧
      |Model.toReal e.model - e.realTarget| ≤ (2 : ℝ) ^ (-(e.errShift : ℤ)) := by
  have hall : rg_8000_all.all F64Entry.valid = true := by decide
  intro e he
  exact F64Entry.sound e (List.all_eq_true.mp hall e he)

-- ReplayGain 1.0 filter table: 11025 Hz
def rg_11025_yule_a : List F64Entry := [
  ⟨false, 1023, 0, 0x3ff0000000000000, 100000000000000, 100000000000000, 53⟩,
  ⟨true, 1022, 93253974401545, 0xbfe054d06204a209, 51035327095184, 100000000000000, 54⟩,
  ⟨true, 1021, 1236429649360287, 0xbfd46486b60a359f, 31863563325245, 100000000000000, 55⟩,
  ⟨true, 1020, 2794542470273769, 0xbfc9ed9f1f401ae9, 20256413484477, 100000000000000, 56⟩,
  ⟨false, 1020, 802777130327409, 0x3fc2da1f1dafdd71, 14728154134330, 100000000000000, 56⟩,
  ⟨false, 1021, 2513484168410183, 0x3fd8ee002301b447, 38952639978999, 100000000000000, 55⟩,
  ⟨true, 1020, 3895891777066639, 0xbfcdd74afd74968f, 23313271880868, 100000000000000, 56⟩,
  ⟨true, 1018, 3056710556229536, 0xbfaadc0fe2e29fa0, 5246019024463, 100000000000000, 58⟩,
  ⟨true, 1017, 2719343276085387, 0xbf99a93a71fe508b, 2505961724053, 100000000000000, 59⟩,
  ⟨false, 1017, 2536016051790503, 0x3f99027e3fe962a7, 2442357316099, 100000000000000, 59⟩,
  ⟨false, 1017, 738737657766115, 0x3f929fe0c3ac60e3, 1818801111503, 100000000000000, 59⟩
]
def rg_11025_yule_b : List F64Entry := [
  ⟨false, 1022, 729627721717261, 0x3fe29797b12bd60d, 58100494960553, 100000000000000, 54⟩,
  ⟨true, 1022, 285970385062942, 0xbfe10416ab37cc1e, 53174909058578, 100000000000000, 54⟩,
  ⟨true, 1020, 644843061098391, 0xbfc24a7b3997b797, 14289799034253, 100000000000000, 56⟩,
  ⟨false, 1020, 1808899554111530, 0x3fc66d2f3f5b702a, 17520704835522, 100000000000000, 56⟩,
  ⟨false, 1017, 2350360818042859, 0x3f9859a405a747eb, 2377945217615, 100000000000000, 59⟩,
  ⟨false, 1020, 1101922430983854, 0x3fc3ea314f119eae, 15558449135573, 100000000000000, 56⟩,
  ⟨true, 1021, 62111855312929, 0xbfd0387d8b128021, 25344790059353, 100000000000000, 55⟩,
  ⟨false, 1017, 190123691892326, 0x3f90acea9f1e5e66, 1628462406333, 100000000000000, 59⟩,
  ⟨false, 1019, 483122939508749, 0x3fb1b765d331380d, 6920467763959, 100000000000000, 57⟩,
  ⟨true, 1018, 859807635140600, 0xbfa30dfd90aaeff8, 3721611395801, 100000000000000, 58⟩,
  ⟨true, 1015, 4138916687800675, 0xbf7eb452a2ee6963, 749618797172, 100000000000000, 61⟩
]
def rg_11025_butter_a : List F64Entry := [
  ⟨false, 1023, 0, 0x3ff0000000000000, 100000000000000, 100000000000000, 53⟩,
  ⟨true, 1023, 4122690038142889, 0xbffea590933e17a9, 191542108074780, 100000000000000, 53⟩,
  ⟨false, 1022, 3772715697169655, 0x3fed6743d2f7e4f7, 91885558323625, 100000000000000, 54⟩
]
def rg_11025_butter_b : List F64Entry := [
  ⟨false, 1022, 4130423850206460, 0x3feeac993e5d04fc, 95856916599601, 100000000000000, 54⟩,
  ⟨true, 1023, 4130423850206505, 0xbffeac993e5d0529, 191713833199203, 100000000000000, 53⟩,
  ⟨false, 1022, 4130423850206460, 0x3feeac993e5d04fc, 95856916599601, 100000000000000, 54⟩
]
def rg_11025_all : List F64Entry :=
  rg_11025_yule_a ++ rg_11025_yule_b ++ rg_11025_butter_a ++ rg_11025_butter_b

theorem rg_11025_verified :
    ∀ e ∈ rg_11025_all,
      ExecFloat.Binary.toBits64 e.exec = e.bits ∧
      Model.isFinite e.model = true ∧
      |Model.toReal e.model - e.realTarget| ≤ (2 : ℝ) ^ (-(e.errShift : ℤ)) := by
  have hall : rg_11025_all.all F64Entry.valid = true := by decide
  intro e he
  exact F64Entry.sound e (List.all_eq_true.mp hall e he)

-- ReplayGain 1.0 filter table: 12000 Hz
def rg_12000_yule_a : List F64Entry := [
  ⟨false, 1023, 0, 0x3ff0000000000000, 100000000000000, 100000000000000, 53⟩,
  ⟨true, 1023, 216187874862789, 0xbff0c49f297c66c5, 104800335126349, 100000000000000, 53⟩,
  ⟨false, 1021, 748734601798101, 0x3fd2a8f85bf8a1d5, 29156311971249, 100000000000000, 55⟩,
  ⟨true, 1021, 325340224961873, 0xbfd127e52c8a3d51, 26806001042947, 100000000000000, 55⟩,
  ⟨false, 1016, 223376500027939, 0x3f80cb28e4ef7223, 819999645858, 100000000000000, 60⟩,
  ⟨false, 1021, 3612739793750730, 0x3fdcd5c488128aca, 45054734505008, 100000000000000, 55⟩,
  ⟨true, 1021, 1446989142873878, 0xbfd5240769dad716, 33032403314006, 100000000000000, 55⟩,
  ⟨false, 1019, 352627046822579, 0x3fb140b661dd32b3, 6739368333110, 100000000000000, 57⟩,
  ⟨true, 1018, 2391237352827500, 0xbfa87ed154fd2a6c, 4784254229033, 100000000000000, 58⟩,
  ⟨false, 1017, 223112897418456, 0x3f90caeb84fed4d8, 1639907836189, 100000000000000, 59⟩,
  ⟨false, 1017, 705773360895802, 0x3f9281e5aa77d73a, 1807364323573, 100000000000000, 59⟩
]
def rg_12000_yule_b : List F64Entry := [
  ⟨false, 1022, 596228920750038, 0x3fe21e445d06afd6, 56619470757641, 100000000000000, 54⟩,
  ⟨true, 1022, 2293634375660651, 0xbfe8260c5e34b46b, 75464456939302, 100000000000000, 54⟩,
  ⟨false, 1020, 1348247211318088, 0x3fc4ca3944199b48, 16242137742230, 100000000000000, 56⟩,
  ⟨false, 1020, 1529149873325670, 0x3fc56ec0f3020666, 16744243493672, 100000000000000, 56⟩,
  ⟨true, 1020, 2306420983034600, 0xbfc831ad7b6572e8, 18901604199609, 100000000000000, 56⟩,
  ⟨false, 1021, 1068574999844332, 0x3fd3cbdd014815ec, 30931782841830, 100000000000000, 55⟩,
  ⟨true, 1021, 461702185844926, 0xbfd1a3ea6ac780be, 27562961986224, 100000000000000, 55⟩,
  ⟨false, 1015, 2959384372214858, 0x3f7a838b5e427c4a, 647310677246, 100000000000000, 61⟩,
  ⟨false, 1019, 1727583541089299, 0x3fb6233a63495413, 8647503780351, 100000000000000, 57⟩,
  ⟨true, 1018, 956902590002300, 0xbfa3664c3ef6347c, 3788984554840, 100000000000000, 58⟩,
  ⟨true, 1015, 2278062713248734, 0xbf7817e2cecc9bde, 588215443421, 100000000000000, 61⟩
]
def rg_12000_butter_a : List F64Entry := [
  ⟨false, 1023, 0, 0x3ff0000000000000, 100000000000000, 100000000000000, 53⟩,
  ⟨true, 1023, 4136959466535935, 0xbffeb28aef73fbff, 191858953033784, 100000000000000, 53⟩,
  ⟨false, 1022, 3799022163373110, 0x3fed7f30c68aac36, 92177618768381, 100000000000000, 54⟩
]
def rg_12000_butter_b : List F64Entry := [
  ⟨false, 1022, 4144135180953847, 0x3feeb911a95ca8f7, 96009142950541, 100000000000000, 54⟩,
  ⟨true, 1023, 4144135180953847, 0xbffeb911a95ca8f7, 192018285901082, 100000000000000, 53⟩,
  ⟨false, 1022, 4144135180953847, 0x3feeb911a95ca8f7, 96009142950541, 100000000000000, 54⟩
]
def rg_12000_all : List F64Entry :=
  rg_12000_yule_a ++ rg_12000_yule_b ++ rg_12000_butter_a ++ rg_12000_butter_b

theorem rg_12000_verified :
    ∀ e ∈ rg_12000_all,
      ExecFloat.Binary.toBits64 e.exec = e.bits ∧
      Model.isFinite e.model = true ∧
      |Model.toReal e.model - e.realTarget| ≤ (2 : ℝ) ^ (-(e.errShift : ℤ)) := by
  have hall : rg_12000_all.all F64Entry.valid = true := by decide
  intro e he
  exact F64Entry.sound e (List.all_eq_true.mp hall e he)

-- ReplayGain 1.0 filter table: 16000 Hz
def rg_16000_yule_a : List F64Entry := [
  ⟨false, 1023, 0, 0x3ff0000000000000, 100000000000000, 100000000000000, 53⟩,
  ⟨true, 1022, 1154778720068395, 0xbfe41a43df67632b, 62820619233671, 100000000000000, 54⟩,
  ⟨false, 1021, 839792294514871, 0x3fd2fbc9616650b7, 29661783706366, 100000000000000, 55⟩,
  ⟨true, 1021, 2207911864652259, 0xbfd7d8158a6351e3, 37256372942400, 100000000000000, 55⟩,
  ⟨false, 1014, 425551562069175, 0x3f61830971b0d4b7, 213767857124, 100000000000000, 62⟩,
  ⟨true, 1021, 3067819671037314, 0xbfdae62a6dba2582, 42029820170918, 100000000000000, 55⟩,
  ⟨false, 1020, 3494667413549231, 0x3fcc6a61a9caf0af, 22199650564824, 100000000000000, 56⟩,
  ⟨false, 1015, 2568701626137200, 0x3f79203873f5ba70, 613424350682, 100000000000000, 61⟩,
  ⟨false, 1019, 358573536052190, 0x3fb1461ee83e03de, 6747620744683, 100000000000000, 57⟩,
  ⟨false, 1018, 3833205137065548, 0x3fad9e479e8bc64c, 5784820375801, 100000000000000, 58⟩,
  ⟨false, 1018, 140878464963927, 0x3fa08020d2dc5557, 3222754072173, 100000000000000, 58⟩
]
def rg_16000_yule_b : List F64Entry := [
  ⟨false, 1021, 3587613689632129, 0x3fdcbeea678fd581, 44915256608450, 100000000000000, 55⟩,
  ⟨true, 1020, 667165938185152, 0xbfc25ec8acc073c0, 14351757464547, 100000000000000, 56⟩,
  ⟨true, 1020, 3705343593723904, 0xbfcd29fd88acb800, 22784394429749, 100000000000000, 56⟩,
  ⟨true, 1016, 3677186072505359, 0xbf8d1061999fec0f, 1419140100551, 100000000000000, 60⟩,
  ⟨false, 1018, 1373796472954034, 0x3fa4e175eac39cb2, 4078262797139, 100000000000000, 58⟩,
  ⟨true, 1019, 4430218610408515, 0xbfbfbd42a68cfc43, 12398163381748, 100000000000000, 57⟩,
  ⟨false, 1018, 1401614074399318, 0x3fa4fac2b5044a56, 4097565135648, 100000000000000, 58⟩,
  ⟨false, 1019, 3046957958148033, 0x3fbad3312ebdafc1, 10478503600251, 100000000000000, 57⟩,
  ⟨true, 1017, 868691221110302, 0xbf931611efa75e1e, 1863887810927, 100000000000000, 59⟩,
  ⟨true, 1018, 98615773439724, 0xbfa059b0c62526ec, 3193428438915, 100000000000000, 58⟩,
  ⟨false, 1015, 1744171342603340, 0x3f763250894da44c, 541907748707, 100000000000000, 61⟩
]
def rg_16000_butter_a : List F64Entry := [
  ⟨false, 1023, 0, 0x3ff0000000000000, 100000000000000, 100000000000000, 53⟩,
  ⟨true, 1023, 4178587766559891, 0xbffed867477d1493, 192783286977036, 100000000000000, 53⟩,
  ⟨false, 1022, 3876227954180448, 0x3fedc568a6470160, 93034775234268, 100000000000000, 54⟩
]
def rg_16000_butter_b : List F64Entry := [
  ⟨false, 1022, 4184250778667682, 0x3feedd8dcd504aa2, 96454515552826, 100000000000000, 54⟩,
  ⟨true, 1023, 4184250778667682, 0xbffedd8dcd504aa2, 192909031105652, 100000000000000, 53⟩,
  ⟨false, 1022, 4184250778667682, 0x3feedd8dcd504aa2, 96454515552826, 100000000000000, 54⟩
]
def rg_16000_all : List F64Entry :=
  rg_16000_yule_a ++ rg_16000_yule_b ++ rg_16000_butter_a ++ rg_16000_butter_b

theorem rg_16000_verified :
    ∀ e ∈ rg_16000_all,
      ExecFloat.Binary.toBits64 e.exec = e.bits ∧
      Model.isFinite e.model = true ∧
      |Model.toReal e.model - e.realTarget| ≤ (2 : ℝ) ^ (-(e.errShift : ℤ)) := by
  have hall : rg_16000_all.all F64Entry.valid = true := by decide
  intro e he
  exact F64Entry.sound e (List.all_eq_true.mp hall e he)

-- ReplayGain 1.0 filter table: 18900 Hz
def rg_18900_yule_a : List F64Entry := [
  ⟨false, 1023, 0, 0x3ff0000000000000, 100000000000000, 100000000000000, 53⟩,
  ⟨true, 1023, 3350854465067004, 0xbffbe7959a1597fc, 174403915585708, 100000000000000, 53⟩,
  ⟨false, 1023, 4354354651631506, 0x3fff7843323c8f92, 196686095832499, 100000000000000, 53⟩,
  ⟨true, 1024, 227014138562042, 0xc000ce77d91685fa, 210081452941881, 100000000000000, 52⟩,
  ⟨false, 1023, 4087193121106777, 0x3ffe8547ce1cab59, 190753918182846, 100000000000000, 53⟩,
  ⟨true, 1023, 3774658870127474, 0xbffd6908411a2b72, 183814263754422, 100000000000000, 53⟩,
  ⟨false, 1023, 1665041680587178, 0x3ff5ea58b9e859aa, 136971352214969, 100000000000000, 53⟩,
  ⟨true, 1022, 2511532232527092, 0xbfe8ec39aa8fccf4, 77883609116398, 100000000000000, 54⟩,
  ⟨false, 1021, 2570010194567124, 0x3fd9216920b75fd4, 39266422457649, 100000000000000, 55⟩,
  ⟨true, 1020, 10586555073804, 0xbfc009a0dfdac50c, 12529383592986, 100000000000000, 56⟩,
  ⟨false, 1018, 3314304454734530, 0x3fabc657a3b3b2c2, 5424760697665, 100000000000000, 58⟩
]
def rg_18900_yule_b : List F64Entry := [
  ⟨false, 1021, 2416209535901762, 0x3fd895879f172042, 38412657295385, 100000000000000, 55⟩,
  ⟨true, 1021, 3518883895371410, 0xbfdc80680096e692, 44533729608120, 100000000000000, 55⟩,
  ⟨false, 1020, 2855872339306695, 0x3fca2566984ee8c7, 20426638066221, 100000000000000, 56⟩,
  ⟨true, 1021, 546138204793507, 0xbfd1f0b5b5b1eaa3, 28031676047946, 100000000000000, 55⟩,
  ⟨false, 1021, 1168090099192683, 0x3fd4265f2b6d936b, 31484202614802, 100000000000000, 55⟩,
  ⟨true, 1021, 194251277318099, 0xbfd0b0aba661b7d3, 26078311203207, 100000000000000, 55⟩,
  ⟨false, 1020, 153194886222635, 0x3fc08b5476c6532b, 12925201224848, 100000000000000, 56⟩,
  ⟨true, 1016, 2074766964569585, 0xbf875efd53ea35f1, 1141164696062, 100000000000000, 60⟩,
  ⟨false, 1017, 4248579488840409, 0x3f9f180f7f3b7ad9, 3036522115769, 100000000000000, 59⟩,
  ⟨true, 1018, 938678864997830, 0xbfa355b9344e6dc6, 3776339305406, 100000000000000, 58⟩,
  ⟨false, 1015, 3475039195123336, 0x3f7c58879cce4e88, 692036603586, 100000000000000, 61⟩
]
def rg_18900_butter_a : List F64Entry := [
  ⟨false, 1023, 0, 0x3ff0000000000000, 100000000000000, 100000000000000, 53⟩,
  ⟨true, 1023, 4186121883704709, 0xbffedf4173dd5d85, 192950577983524, 100000000000000, 53⟩,
  ⟨false, 1022, 3890275045806715, 0x3fedd22f3e2f127b, 93190729279793, 100000000000000, 54⟩
]
def rg_18900_butter_b : List F64Entry := [
  ⟨false, 1022, 4191529610146635, 0x3feee42c897a734b, 96535326815829, 100000000000000, 54⟩,
  ⟨true, 1023, 4191529610146635, 0xbffee42c897a734b, 193070653631658, 100000000000000, 53⟩,
  ⟨false, 1022, 4191529610146635, 0x3feee42c897a734b, 96535326815829, 100000000000000, 54⟩
]
def rg_18900_all : List F64Entry :=
  rg_18900_yule_a ++ rg_18900_yule_b ++ rg_18900_butter_a ++ rg_18900_butter_b

theorem rg_18900_verified :
    ∀ e ∈ rg_18900_all,
      ExecFloat.Binary.toBits64 e.exec = e.bits ∧
      Model.isFinite e.model = true ∧
      |Model.toReal e.model - e.realTarget| ≤ (2 : ℝ) ^ (-(e.errShift : ℤ)) := by
  have hall : rg_18900_all.all F64Entry.valid = true := by decide
  intro e he
  exact F64Entry.sound e (List.all_eq_true.mp hall e he)

-- ReplayGain 1.0 filter table: 22050 Hz
def rg_22050_yule_a : List F64Entry := [
  ⟨false, 1023, 0, 0x3ff0000000000000, 100000000000000, 100000000000000, 53⟩,
  ⟨true, 1023, 2245448809018928, 0xbff7fa394a9f7630, 149858979367799, 100000000000000, 53⟩,
  ⟨false, 1022, 3364213368822767, 0x3febf3bbf6cc1bef, 87350271418188, 100000000000000, 54⟩,
  ⟨false, 1019, 4291045799627215, 0x3fbf3eaef49a09cf, 12205022308084, 100000000000000, 57⟩,
  ⟨true, 1022, 2771960587092716, 0xbfe9d9155e2002ec, 80774944671438, 100000000000000, 54⟩,
  ⟨false, 1021, 4117153770980824, 0x3fdea087900145d8, 47854794562326, 100000000000000, 55⟩,
  ⟨true, 1019, 4470062682847686, 0xbfbfe17f9255b9c6, 12453458140019, 100000000000000, 57⟩,
  ⟨true, 1018, 1358300343060846, 0xbfa4d35df172496e, 4067510197014, 100000000000000, 58⟩,
  ⟨false, 1019, 1501503923365694, 0x3fb5559c1ffb273e, 8333755284107, 100000000000000, 57⟩,
  ⟨true, 1018, 1603062449361918, 0xbfa5b1fa0fd8d3fe, 4237348025746, 100000000000000, 58⟩,
  ⟨false, 1017, 4077616229665628, 0x3f9e7c9202e64b5c, 2977207319925, 100000000000000, 59⟩
]
def rg_22050_yule_b : List F64Entry := [
  ⟨false, 1021, 1556859237187932, 0x3fd587f489cc415c, 33642304856132, 100000000000000, 55⟩,
  ⟨true, 1021, 103085850838521, 0xbfd05dc18b8545f9, 25572241425570, 100000000000000, 55⟩,
  ⟨true, 1019, 4019783451663498, 0xbfbe47f8c4b5dc8a, 11828570177555, 100000000000000, 57⟩,
  ⟨false, 1019, 4086493289665106, 0x3fbe84a4dce85252, 11921148675203, 100000000000000, 57⟩,
  ⟨true, 1019, 1141745090371528, 0xbfb40e693e891fc8, 7834489609479, 100000000000000, 57⟩,
  ⟨true, 1015, 914876814419279, 0xbf7340135b89654f, 469977914380, 100000000000000, 61⟩,
  ⟨true, 1015, 2292875229903892, 0xbf78255b9d97bc14, 589500224440, 100000000000000, 61⟩,
  ⟨false, 1018, 3745882522987415, 0x3fad4edc3d272b97, 5724228140351, 100000000000000, 58⟩,
  ⟨false, 1016, 292807363688892, 0x3f810a4e86e679bc, 832043980773, 100000000000000, 60⟩,
  ⟨true, 1017, 210066288804217, 0xbf90bf0dde860179, 1635381384540, 100000000000000, 59⟩,
  ⟨true, 1017, 569763915942540, 0xbf9206327fd0ca8c, 1760176568150, 100000000000000, 59⟩
]
def rg_22050_butter_a : List F64Entry := [
  ⟨false, 1023, 0, 0x3ff0000000000000, 100000000000000, 100000000000000, 53⟩,
  ⟨true, 1023, 4258649904979837, 0xbfff213832cf1f7d, 194561023566527, 100000000000000, 53⟩,
  ⟨false, 1022, 4026674770252736, 0x3fee4e3d474e93c0, 94705070426118, 100000000000000, 54⟩
]
def rg_22050_butter_b : List F64Entry := [
  ⟨false, 1022, 4261893551895704, 0x3fef242b6b3b3498, 97316523498161, 100000000000000, 54⟩,
  ⟨true, 1023, 4261893551895749, 0xbfff242b6b3b34c5, 194633046996323, 100000000000000, 53⟩,
  ⟨false, 1022, 4261893551895704, 0x3fef242b6b3b3498, 97316523498161, 100000000000000, 54⟩
]
def rg_22050_all : List F64Entry :=
  rg_22050_yule_a ++ rg_22050_yule_b ++ rg_22050_butter_a ++ rg_22050_butter_b

theorem rg_22050_verified :
    ∀ e ∈ rg_22050_all,
      ExecFloat.Binary.toBits64 e.exec = e.bits ∧
      Model.isFinite e.model = true ∧
      |Model.toReal e.model - e.realTarget| ≤ (2 : ℝ) ^ (-(e.errShift : ℤ)) := by
  have hall : rg_22050_all.all F64Entry.valid = true := by decide
  intro e he
  exact F64Entry.sound e (List.all_eq_true.mp hall e he)

-- ReplayGain 1.0 filter table: 24000 Hz
def rg_24000_yule_a : List F64Entry := [
  ⟨false, 1023, 0, 0x3ff0000000000000, 100000000000000, 100000000000000, 53⟩,
  ⟨true, 1023, 2759498036799165, 0xbff9cdbfb43de6bd, 161273165137247, 100000000000000, 53⟩,
  ⟨false, 1023, 359274311693519, 0x3ff146c211b9b4cf, 107977492259970, 100000000000000, 53⟩,
  ⟨true, 1021, 118220887067546, 0xbfd06b8571fa8b9a, 25656257754070, 100000000000000, 55⟩,
  ⟨true, 1020, 1360706465879729, 0xbfc4d58e298ad6b1, 16276719120440, 100000000000000, 56⟩,
  ⟨true, 1020, 3652921457768968, 0xbfccfa500de1fa08, 22638893773906, 100000000000000, 56⟩,
  ⟨false, 1021, 2543777326731553, 0x3fd9098d4ff29121, 39120800788284, 100000000000000, 55⟩,
  ⟨true, 1020, 3472505520475623, 0xbfcc5639b2074de7, 22138138954925, 100000000000000, 56⟩,
  ⟨false, 1018, 1981923064968060, 0x3fa70a8c6c42737c, 4500235387352, 100000000000000, 58⟩,
  ⟨false, 1017, 1277874579553242, 0x3f948a385c61bbda, 2005851806501, 100000000000000, 59⟩,
  ⟨false, 1014, 2470171118902463, 0x3f68c69b88139cbf, 302439095741, 100000000000000, 62⟩
]
def rg_24000_yule_b : List F64Entry := [
  ⟨false, 1021, 954205993181485, 0x3fd363d86544212d, 30296907319327, 100000000000000, 55⟩,
  ⟨true, 1020, 3643948452803085, 0xbfccf226dd1bf20d, 22613988682123, 100000000000000, 56⟩,
  ⟨true, 1019, 1684219245271839, 0xbfb5fbc9d9d69b1f, 8587323730772, 100000000000000, 57⟩,
  ⟨false, 1018, 227601365363248, 0x3fa0cf0092886a30, 3282930172664, 100000000000000, 58⟩,
  ⟨true, 1016, 775068391567658, 0xbf82c0ebac27f12a, 915702933434, 100000000000000, 60⟩,
  ⟨true, 1017, 2310573453416266, 0xbf9835744deb174a, 2364141202522, 100000000000000, 59⟩,
  ⟨true, 1015, 2234719741760058, 0xbf77f0773c61523a, 584456039913, 100000000000000, 61⟩,
  ⟨false, 1019, 18807984464428, 0x3fb0111b133ba22c, 6276101321749, 100000000000000, 57⟩,
  ⟨true, 1006, 384561752209157, 0xbee15dc1c2a27705, 828086748, 100000000000000, 70⟩,
  ⟨false, 1014, 243252269542493, 0x3f60dd3c951dec5d, 205861885564, 100000000000000, 62⟩,
  ⟨true, 1017, 3999585531940862, 0xbf9e359a12e14ffe, 2950134983287, 100000000000000, 59⟩
]
def rg_24000_butter_a : List F64Entry := [
  ⟨false, 1023, 0, 0x3ff0000000000000, 100000000000000, 100000000000000, 53⟩,
  ⟨true, 1023, 4278543907065595, 0xbfff335021bc8efb, 195002759149878, 100000000000000, 53⟩,
  ⟨false, 1022, 4064463866174130, 0x3fee709bbcf21ab2, 95124613669835, 100000000000000, 54⟩
]
def rg_24000_butter_b : List F64Entry := [
  ⟨false, 1022, 4281287826918932, 0x3fef35cf001ace14, 97531843204928, 100000000000000, 54⟩,
  ⟨true, 1023, 4281287826918977, 0xbfff35cf001ace41, 195063686409857, 100000000000000, 53⟩,
  ⟨false, 1022, 4281287826918932, 0x3fef35cf001ace14, 97531843204928, 100000000000000, 54⟩
]
def rg_24000_all : List F64Entry :=
  rg_24000_yule_a ++ rg_24000_yule_b ++ rg_24000_butter_a ++ rg_24000_butter_b

theorem rg_24000_verified :
    ∀ e ∈ rg_24000_all,
      ExecFloat.Binary.toBits64 e.exec = e.bits ∧
      Model.isFinite e.model = true ∧
      |Model.toReal e.model - e.realTarget| ≤ (2 : ℝ) ^ (-(e.errShift : ℤ)) := by
  have hall : rg_24000_all.all F64Entry.valid = true := by decide
  intro e he
  exact F64Entry.sound e (List.all_eq_true.mp hall e he)

-- ReplayGain 1.0 filter table: 28000 Hz
def rg_28000_yule_a : List F64Entry := [
  ⟨false, 1023, 0, 0x3ff0000000000000, 100000000000000, 100000000000000, 53⟩,
  ⟨true, 1024, 155240900842122, 0xc0008d30d6bfd28a, 206894080899139, 100000000000000, 52⟩,
  ⟨false, 1023, 3465281203440667, 0x3ffc4fa7a72d8c1b, 176944699577212, 100000000000000, 53⟩,
  ⟨true, 1022, 2828686839276293, 0xbfea0cacfa3c6305, 81404732584187, 100000000000000, 54⟩,
  ⟨false, 1021, 75351860113553, 0x3fd0448838daf091, 25418286850232, 100000000000000, 55⟩,
  ⟨true, 1021, 962111494952144, 0xbfd36b0909e414d0, 30340791669762, 100000000000000, 55⟩,
  ⟨false, 1021, 1912567805828305, 0x3fd6cb7864acdcd1, 35616884070937, 100000000000000, 55⟩,
  ⟨true, 1020, 888942324751745, 0xbfc3287d037e1d81, 14967310591258, 100000000000000, 56⟩,
  ⟨true, 1019, 557836878614818, 0xbfb1fb5984fe1122, 7024154183279, 100000000000000, 57⟩,
  ⟨false, 1019, 3479232001555154, 0x3fbc5c57d38b3ad2, 11078404345174, 100000000000000, 57⟩,
  ⟨true, 1018, 615138389974015, 0xbfa22f771138dbff, 3551838002425, 100000000000000, 58⟩
]
def rg_28000_yule_b : List F64Entry := [
  ⟨false, 1020, 4100939026093798, 0x3fce91c845e556e6, 23882392323383, 100000000000000, 56⟩,
  ⟨true, 1020, 3425542912803166, 0xbfcc2b835c7b015e, 22007791534089, 100000000000000, 56⟩,
  ⟨true, 1018, 4164326462326946, 0xbfaecb6ecf8408a2, 6014581950332, 100000000000000, 58⟩,
  ⟨false, 1018, 2708584515123793, 0x3fa99f7179de3a51, 5004458058021, 100000000000000, 58⟩,
  ⟨true, 1018, 242273851286785, 0xbfa0dc58c6d82501, 3293111254977, 100000000000000, 58⟩,
  ⟨false, 1017, 2266004353444027, 0x3f980ceb408be8bb, 2348678189717, 100000000000000, 59⟩,
  ⟨false, 1018, 1679734285913623, 0x3fa5f7b59d6dce17, 4290549799671, 100000000000000, 58⟩,
  ⟨true, 1016, 904420008991091, 0xbf833690b15d1973, 938141862174, 100000000000000, 60⟩,
  ⟨false, 1010, 1065526384762382, 0x3f23c91731a99e0e, 15095146303, 100000000000000, 66⟩,
  ⟨true, 1015, 3712136779652422, 0xbf7d302b321bdd46, 712601540885, 100000000000000, 61⟩,
  ⟨true, 1015, 2719686606295214, 0xbf79a98a621190ae, 626520210162, 100000000000000, 61⟩
]
def rg_28000_butter_a : List F64Entry := [
  ⟨false, 1023, 0, 0x3ff0000000000000, 100000000000000, 100000000000000, 53⟩,
  ⟨true, 1023, 4289256917756502, 0xbfff3d0e72eeea56, 195240635772520, 100000000000000, 53⟩,
  ⟨false, 1022, 4084881134453765, 0x3fee832d80f80405, 95351290883275, 100000000000000, 54⟩
]
def rg_28000_butter_b : List F64Entry := [
  ⟨false, 1022, 4291748649334339, 0x3fef3f5299b57643, 97647981663949, 100000000000000, 54⟩,
  ⟨true, 1023, 4291748649334294, 0xbfff3f5299b57616, 195295963327897, 100000000000000, 53⟩,
  ⟨false, 1022, 4291748649334339, 0x3fef3f5299b57643, 97647981663949, 100000000000000, 54⟩
]
def rg_28000_all : List F64Entry :=
  rg_28000_yule_a ++ rg_28000_yule_b ++ rg_28000_butter_a ++ rg_28000_butter_b

theorem rg_28000_verified :
    ∀ e ∈ rg_28000_all,
      ExecFloat.Binary.toBits64 e.exec = e.bits ∧
      Model.isFinite e.model = true ∧
      |Model.toReal e.model - e.realTarget| ≤ (2 : ℝ) ^ (-(e.errShift : ℤ)) := by
  have hall : rg_28000_all.all F64Entry.valid = true := by decide
  intro e he
  exact F64Entry.sound e (List.all_eq_true.mp hall e he)

-- ReplayGain 1.0 filter table: 32000 Hz
def rg_32000_yule_a : List F64Entry := [
  ⟨false, 1023, 0, 0x3ff0000000000000, 100000000000000, 100000000000000, 53⟩,
  ⟨true, 1024, 853405895312785, 0xc003082b0b3d4591, 237898834973084, 100000000000000, 52⟩,
  ⟨false, 1024, 1911060869616286, 0x4006ca198847129e, 284868151156327, 100000000000000, 52⟩,
  ⟨true, 1024, 1454148598918405, 0xc0052a8a5ab06d05, 264577170229825, 100000000000000, 52⟩,
  ⟨false, 1024, 533623806345442, 0x4001e553f96bc0e2, 223697657451713, 100000000000000, 52⟩,
  ⟨true, 1023, 3024083984849493, 0xbffabe636bb01a55, 167148153367602, 100000000000000, 53⟩,
  ⟨false, 1023, 26839418537019, 0x3ff018690a02043b, 100595954808547, 100000000000000, 53⟩,
  ⟨true, 1021, 3774639435541790, 0xbfdd6903bab5ed1e, 45953458054983, 100000000000000, 55⟩,
  ⟨false, 1020, 1397256144964344, 0x3fc4f6cc0c2e4af8, 16378164858596, 100000000000000, 56⟩,
  ⟨true, 1018, 2748388638796079, 0xbfa9c3a51885292f, 5032077717131, 100000000000000, 58⟩,
  ⟨false, 1017, 2263753900539536, 0x3f980adf4719be90, 2347897407020, 100000000000000, 59⟩
]
def rg_32000_yule_b : List F64Entry := [
  ⟨false, 1020, 1065479499642865, 0x3fc3c90c471777f1, 15457299681924, 100000000000000, 56⟩,
  ⟨true, 1019, 2220129821108872, 0xbfb7e3324157aa88, 9331049056315, 100000000000000, 57⟩,
  ⟨true, 1018, 4500544606820598, 0xbfaffd38b295d8f6, 6247880153653, 100000000000000, 58⟩,
  ⟨false, 1017, 1732385296911828, 0x3f962798623c8dd4, 2163541888798, 100000000000000, 59⟩,
  ⟨true, 1018, 3550123930370063, 0xbfac9cd1a3c7400f, 5588393329856, 100000000000000, 58⟩,
  ⟨false, 1018, 2387234475495083, 0x3fa87b2d56e84eab, 4781476674921, 100000000000000, 58⟩,
  ⟨false, 1014, 622579866287830, 0x3f62363babc63ed6, 222312597743, 100000000000000, 62⟩,
  ⟨false, 1018, 70749806422831, 0x3fa04058b9146b2f, 3174092540049, 100000000000000, 58⟩,
  ⟨true, 1016, 3512602615554542, 0xbf8c7ab1872321ee, 1390589421898, 100000000000000, 60⟩,
  ⟨false, 1015, 3006769337506640, 0x3f7aaea40a489b50, 651420667831, 100000000000000, 61⟩,
  ⟨true, 1016, 577110618639823, 0xbf820ce1096b8dcf, 881362733839, 100000000000000, 60⟩
]
def rg_32000_butter_a : List F64Entry := [
  ⟨false, 1023, 0, 0x3ff0000000000000, 100000000000000, 100000000000000, 53⟩,
  ⟨true, 1023, 4316041860497120, 0xbfff556acdee3ee0, 195835380975398, 100000000000000, 53⟩,
  ⟨false, 1022, 4136137419863278, 0x3feeb1cb89a734ee, 95920349965459, 100000000000000, 54⟩
]
def rg_32000_butter_b : List F64Entry := [
  ⟨false, 1022, 4317955192056981, 0x3fef57284960ec95, 97938932735214, 100000000000000, 54⟩,
  ⟨true, 1023, 4317955192056981, 0xbfff57284960ec95, 195877865470428, 100000000000000, 53⟩,
  ⟨false, 1022, 4317955192056981, 0x3fef57284960ec95, 97938932735214, 100000000000000, 54⟩
]
def rg_32000_all : List F64Entry :=
  rg_32000_yule_a ++ rg_32000_yule_b ++ rg_32000_butter_a ++ rg_32000_butter_b

theorem rg_32000_verified :
    ∀ e ∈ rg_32000_all,
      ExecFloat.Binary.toBits64 e.exec = e.bits ∧
      Model.isFinite e.model = true ∧
      |Model.toReal e.model - e.realTarget| ≤ (2 : ℝ) ^ (-(e.errShift : ℤ)) := by
  have hall : rg_32000_all.all F64Entry.valid = true := by decide
  intro e he
  exact F64Entry.sound e (List.all_eq_true.mp hall e he)

-- ReplayGain 1.0 filter table: 36000 Hz
def rg_36000_yule_a : List F64Entry := [
  ⟨false, 1023, 0, 0x3ff0000000000000, 100000000000000, 100000000000000, 53⟩,
  ⟨true, 1024, 981937904674467, 0xc0037d113bffe6a3, 243606802820871, 100000000000000, 52⟩,
  ⟨false, 1024, 2294750800368487, 0x400827104e4dd367, 301907406973844, 100000000000000, 52⟩,
  ⟨true, 1024, 2034996888771610, 0xc0073ad1a2ac9c1a, 290372016038192, 100000000000000, 52⟩,
  ⟨false, 1024, 1530034654911880, 0x40056f8ef4199d88, 267947188094303, 100000000000000, 52⟩,
  ⟨true, 1024, 396462666281296, 0xc0016894a863f150, 217606479220391, 100000000000000, 52⟩,
  ⟨false, 1023, 2022699755221655, 0x3ff72fa27c65b297, 144912956803015, 100000000000000, 53⟩,
  ⟨true, 1022, 3403439192932210, 0xbfec1768f01bff72, 87785765549050, 100000000000000, 54⟩,
  ⟨false, 1022, 323556852351340, 0x3fe12645f33fc16c, 53592202672557, 100000000000000, 54⟩,
  ⟨true, 1021, 264693630904492, 0xbfd0f0bcc9d828ac, 26469344817509, 100000000000000, 55⟩,
  ⟨false, 1019, 897749754478489, 0x3fb3307fa7367f99, 7495878059717, 100000000000000, 57⟩
]
def rg_36000_yule_b : List F64Entry := [
  ⟨false, 1019, 3835119186370657, 0x3fbda00544c66061, 11572297028613, 100000000000000, 57⟩,
  ⟨true, 1018, 1435266290339457, 0xbfa5195df964ce81, 4120916051252, 100000000000000, 58⟩,
  ⟨true, 1018, 2670067872026035, 0xbfa97c699f09cdb3, 4977731768022, 100000000000000, 58⟩,
  ⟨true, 1016, 1533723870752281, 0xbf8572e9ea7fee19, 1047308680426, 100000000000000, 60⟩,
  ⟨false, 1015, 4153263896473795, 0x3f7ec15f1b3530c3, 750863219157, 100000000000000, 61⟩,
  ⟨false, 1012, 616081536959778, 0x3f423052a929c522, 55507694408, 100000000000000, 64⟩,
  ⟨false, 1013, 1968633893627931, 0x3f56fe764bec281b, 140344192886, 100000000000000, 63⟩,
  ⟨false, 1016, 2910234703267195, 0x3f8a56d7d1b3857b, 1286095246036, 100000000000000, 60⟩,
  ⟨false, 1016, 1250764383429033, 0x3f84719046c5a1a9, 998223033885, 100000000000000, 60⟩,
  ⟨true, 1015, 3855240507109742, 0xbf7db25220f3316e, 725013810661, 100000000000000, 61⟩,
  ⟨false, 1014, 3025054971487663, 0x3f6abf457f0065af, 326503346879, 100000000000000, 62⟩
]
def rg_36000_butter_a : List F64Entry := [
  ⟨false, 1023, 0, 0x3ff0000000000000, 100000000000000, 100000000000000, 53⟩,
  ⟨true, 1023, 4336876771739039, 0xbfff685dcf6a059f, 196298008938934, 100000000000000, 53⟩,
  ⟨false, 1022, 4176214813958238, 0x3feed63ec87de05e, 96365298422371, 100000000000000, 54⟩
]
def rg_36000_butter_b : List F64Entry := [
  ⟨false, 1022, 4338391996201680, 0x3fef69be99d47ad0, 98165826840326, 100000000000000, 54⟩,
  ⟨true, 1023, 4338391996201680, 0xbfff69be99d47ad0, 196331653680652, 100000000000000, 53⟩,
  ⟨false, 1022, 4338391996201680, 0x3fef69be99d47ad0, 98165826840326, 100000000000000, 54⟩
]
def rg_36000_all : List F64Entry :=
  rg_36000_yule_a ++ rg_36000_yule_b ++ rg_36000_butter_a ++ rg_36000_butter_b

theorem rg_36000_verified :
    ∀ e ∈ rg_36000_all,
      ExecFloat.Binary.toBits64 e.exec = e.bits ∧
      Model.isFinite e.model = true ∧
      |Model.toReal e.model - e.realTarget| ≤ (2 : ℝ) ^ (-(e.errShift : ℤ)) := by
  have hall : rg_36000_all.all F64Entry.valid = true := by decide
  intro e he
  exact F64Entry.sound e (List.all_eq_true.mp hall e he)

-- ReplayGain 1.0 filter table: 37800 Hz
def rg_37800_yule_a : List F64Entry := [
  ⟨false, 1023, 0, 0x3ff0000000000000, 100000000000000, 100000000000000, 53⟩,
  ⟨true, 1024, 1460248379946578, 0xc005301691f87652, 264848054923531, 100000000000000, 52⟩,
  ⟨false, 1024, 3566987328047297, 0x400cac27f49b48c1, 358406058405771, 100000000000000, 52⟩,
  ⟨true, 1024, 4138693535049309, 0xc00eb41eadfda65d, 383794914179161, 100000000000000, 52⟩,
  ⟨false, 1024, 4281624988564180, 0x400f361d80813ad4, 390142345804575, 100000000000000, 52⟩,
  ⟨true, 1024, 3381748876266281, 0xc00c03aec47d4b29, 350179818637243, 100000000000000, 52⟩,
  ⟨false, 1024, 1510626301992925, 0x40055de8181e5fdd, 267085284083076, 100000000000000, 52⟩,
  ⟨true, 1023, 3719124020162516, 0xbffd36860a18efd4, 182581142372418, 100000000000000, 53⟩,
  ⟨false, 1023, 429209624031114, 0x3ff1865d272caf8a, 109530368139801, 100000000000000, 53⟩,
  ⟨true, 1021, 4087290088053339, 0xbfde855e61cada5b, 47689017820395, 100000000000000, 55⟩,
  ⟨false, 1019, 3546265156996987, 0x3fbc994f32f64f7b, 11171431535905, 100000000000000, 57⟩
]
def rg_37800_yule_b : List F64Entry := [
  ⟨false, 1019, 2915967033442701, 0x3fba5c0e7b34818d, 10296717174470, 100000000000000, 57⟩,
  ⟨true, 1018, 2526304058733216, 0xbfa8f9a90003f2a0, 4877975583256, 100000000000000, 58⟩,
  ⟨true, 1017, 3791696755865510, 0xbf9d7887323ab7a6, 2878009075237, 100000000000000, 59⟩,
  ⟨true, 1018, 568547658710930, 0xbfa20517513c3f92, 3519509188311, 100000000000000, 58⟩,
  ⟨false, 1017, 3822560744865170, 0x3f9d949947547d92, 2888717172493, 100000000000000, 59⟩,
  ⟨true, 1015, 2527753706919123, 0xbf78fafa85c7d4d3, 609872684844, 100000000000000, 61⟩,
  ⟨false, 1014, 335239992156407, 0x3f6130e624a5a0f7, 209851217112, 100000000000000, 62⟩,
  ⟨false, 1016, 752019963697915, 0x3f82abf54accdafb, 911704668543, 100000000000000, 60⟩,
  ⟨false, 1016, 2151090498033872, 0x3f87a467c903d8d0, 1154404718589, 100000000000000, 60⟩,
  ⟨true, 1015, 2763191851831540, 0xbf79d11bbcc650f4, 630293688700, 100000000000000, 61⟩,
  ⟨false, 1013, 455215156291894, 0x3f519e0409afe936, 107527155228, 100000000000000, 63⟩
]
def rg_37800_butter_a : List F64Entry := [
  ⟨false, 1023, 0, 0x3ff0000000000000, 100000000000000, 100000000000000, 53⟩,
  ⟨true, 1023, 4344814335912980, 0xbfff6f95eb1b6c14, 196474258269041, 100000000000000, 53⟩,
  ⟨false, 1022, 4191531247287155, 0x3feee42ceb0f3b73, 96535344991740, 100000000000000, 54⟩
]
def rg_37800_butter_b : List F64Entry := [
  ⟨false, 1022, 4346189886620880, 0x3fef70d6305184d0, 98252400815195, 100000000000000, 54⟩,
  ⟨true, 1023, 4346189886620925, 0xbfff70d6305184fd, 196504801630391, 100000000000000, 53⟩,
  ⟨false, 1022, 4346189886620880, 0x3fef70d6305184d0, 98252400815195, 100000000000000, 54⟩
]
def rg_37800_all : List F64Entry :=
  rg_37800_yule_a ++ rg_37800_yule_b ++ rg_37800_butter_a ++ rg_37800_butter_b

theorem rg_37800_verified :
    ∀ e ∈ rg_37800_all,
      ExecFloat.Binary.toBits64 e.exec = e.bits ∧
      Model.isFinite e.model = true ∧
      |Model.toReal e.model - e.realTarget| ≤ (2 : ℝ) ^ (-(e.errShift : ℤ)) := by
  have hall : rg_37800_all.all F64Entry.valid = true := by decide
  intro e he
  exact F64Entry.sound e (List.all_eq_true.mp hall e he)

-- ReplayGain 1.0 filter table: 44100 Hz
def rg_44100_yule_a : List F64Entry := [
  ⟨false, 1023, 0, 0x3ff0000000000000, 100000000000000, 100000000000000, 53⟩,
  ⟨true, 1024, 3329194793991686, 0xc00bd3e291157e06, 347845948550071, 100000000000000, 52⟩,
  ⟨false, 1025, 2660701637469820, 0x401973e4dff4667c, 636317777566148, 100000000000000, 51⟩,
  ⟨true, 1026, 308223698400372, 0xc0211853ec0df474, 854751527471874, 100000000000000, 50⟩,
  ⟨false, 1026, 831441096323561, 0x4022f430f732b1e9, 947693607801280, 100000000000000, 50⟩,
  ⟨true, 1026, 458796788812271, 0xc021a145f39f09ef, 881498681370155, 100000000000000, 50⟩,
  ⟨false, 1025, 3213335683537074, 0x401b6a8303f618b2, 685401540936998, 100000000000000, 51⟩,
  ⟨true, 1025, 444403908089611, 0xc011942ed914170b, 439470996079559, 100000000000000, 51⟩,
  ⟨false, 1024, 441615883830987, 0x400191a5b5e206cb, 219611684890774, 100000000000000, 52⟩,
  ⟨true, 1022, 2261194543313308, 0xbfe8088b6185b19c, 75104302451432, 100000000000000, 54⟩,
  ⟨false, 1020, 233941449386614, 0x3fc0d4c4bcfd2a76, 13149317958808, 100000000000000, 56⟩
]
def rg_44100_yule_b : List F64Entry := [
  ⟨false, 1018, 3305507243940512, 0x3fabbe576113daa0, 5418656406430, 100000000000000, 58⟩,
  ⟨true, 1017, 3886809130166027, 0xbf9dcf084583670b, 2911007808948, 100000000000000, 59⟩,
  ⟨true, 1016, 388876848588299, 0xbf8161ae726be60b, 848709379851, 100000000000000, 60⟩,
  ⟨true, 1016, 403036255848392, 0xbf816e8f30dc87c8, 851165645469, 100000000000000, 60⟩,
  ⟨true, 1016, 309795224888733, 0xbf8119c1d255259d, 834990904936, 100000000000000, 60⟩,
  ⟨false, 1017, 1968017562437510, 0x3f96fde6cbb88786, 2245293253339, 100000000000000, 59⟩,
  ⟨true, 1017, 2979836634576167, 0xbf9a96254817b527, 2596338512915, 100000000000000, 59⟩,
  ⟨false, 1017, 179754767369718, 0x3f90a37c6b0e45f6, 1624864962975, 100000000000000, 59⟩,
  ⟨true, 1014, 1050693144239416, 0xbf63bb998fa15d38, 240879051584, 100000000000000, 62⟩,
  ⟨false, 1015, 3274166588275270, 0x3f7ba1d6506dfa46, 674613682247, 100000000000000, 61⟩,
  ⟨true, 1013, 4155476240903987, 0xbf5ec36235362f33, 187763777362, 100000000000000, 63⟩
]
def rg_44100_butter_a : List F64Entry := [
  ⟨false, 1023, 0, 0x3ff0000000000000, 100000000000000, 100000000000000, 53⟩,
  ⟨true, 1023, 4367494342650682, 0xbfff843684da2b3a, 196977855582618, 100000000000000, 53⟩,
  ⟨false, 1022, 4235441575554270, 0x3fef0c1c9693ecde, 97022847566350, 100000000000000, 54⟩
]
def rg_44100_butter_b : List F64Entry := [
  ⟨false, 1022, 4368507472056532, 0x3fef8522681210d4, 98500175787242, 100000000000000, 54⟩,
  ⟨true, 1023, 4368507472056532, 0xbfff8522681210d4, 197000351574484, 100000000000000, 53⟩,
  ⟨false, 1022, 4368507472056532, 0x3fef8522681210d4, 98500175787242, 100000000000000, 54⟩
]
def rg_44100_all : List F64Entry :=
  rg_44100_yule_a ++ rg_44100_yule_b ++ rg_44100_butter_a ++ rg_44100_butter_b

theorem rg_44100_verified :
    ∀ e ∈ rg_44100_all,
      ExecFloat.Binary.toBits64 e.exec = e.bits ∧
      Model.isFinite e.model = true ∧
      |Model.toReal e.model - e.realTarget| ≤ (2 : ℝ) ^ (-(e.errShift : ℤ)) := by
  have hall : rg_44100_all.all F64Entry.valid = true := by decide
  intro e he
  exact F64Entry.sound e (List.all_eq_true.mp hall e he)

-- ReplayGain 1.0 filter table: 48000 Hz
def rg_48000_yule_a : List F64Entry := [
  ⟨false, 1023, 0, 0x3ff0000000000000, 100000000000000, 100000000000000, 53⟩,
  ⟨true, 1024, 4158277504207209, 0xc00ec5ee6d840969, 384664617118067, 100000000000000, 52⟩,
  ⟨false, 1025, 4295326755792423, 0x401f4293b1792627, 781501653005538, 100000000000000, 51⟩,
  ⟨true, 1026, 1881211858563663, 0xc026aef3c493b24f, 1134170355132042, 100000000000000, 50⟩,
  ⟨false, 1026, 2845735767247181, 0x402a1c2e7d88094d, 1305504219327545, 100000000000000, 50⟩,
  ⟨true, 1026, 2413703630009699, 0xc02893402b75b563, 1228759895145294, 100000000000000, 50⟩,
  ⟨false, 1026, 834819913603948, 0x4022f743a866db6c, 948293806319790, 100000000000000, 50⟩,
  ⟨true, 1025, 2108336091291462, 0xc0177d853fc9df46, 587257861775999, 100000000000000, 51⟩,
  ⟨false, 1024, 1699340137088502, 0x4006098a753945f6, 275465861874613, 100000000000000, 52⟩,
  ⟨true, 1022, 3331256492904928, 0xbfebd5c297ea51e0, 86984376593551, 100000000000000, 54⟩,
  ⟨false, 1020, 511361964560662, 0x3fc1d114bc3fd116, 13919314567432, 100000000000000, 56⟩
]
def rg_48000_yule_b : List F64Entry := [
  ⟨false, 1018, 1055787053881138, 0x3fa3c03b944e1732, 3857599435200, 100000000000000, 58⟩,
  ⟨true, 1017, 1723234833864073, 0xbf961f45e0231589, 2160367184185, 100000000000000, 59⟩,
  ⟨true, 1013, 1187004947241246, 0xbf543793203a191e, 123395316851, 100000000000000, 63⟩,
  ⟨true, 1009, 2352448585629540, 0xbf185b8a1e4c7f64, 9291677959, 100000000000000, 67⟩,
  ⟨true, 1017, 267363481568057, 0xbf90f32a69584339, 1655260341619, 100000000000000, 59⟩,
  ⟨false, 1017, 1726577323618375, 0x3f9622501c0d3047, 2161526843274, 100000000000000, 59⟩,
  ⟨true, 1017, 1474428698202039, 0xbf953cfc2ecd8fb7, 2074045215285, 100000000000000, 59⟩,
  ⟨false, 1015, 2348190566918033, 0x3f7857aab89b2791, 594298065125, 100000000000000, 61⟩,
  ⟨false, 1014, 2562149523650894, 0x3f691a42ec37f94e, 306428023191, 100000000000000, 62⟩,
  ⟨false, 1009, 4369521886069951, 0x3f1f860e97db84bf, 12025322027, 100000000000000, 67⟩,
  ⟨false, 1014, 2147920062326877, 0x3f67a1859c52285d, 288463683916, 100000000000000, 62⟩
]
def rg_48000_butter_a : List F64Entry := [
  ⟨false, 1023, 0, 0x3ff0000000000000, 100000000000000, 100000000000000, 53⟩,
  ⟨true, 1023, 4378551460520846, 0xbfff8e44f46f638e, 197223372919527, 100000000000000, 53⟩,
  ⟨false, 1022, 4256928192176776, 0x3fef1fa754baa288, 97261396931306, 100000000000000, 54⟩
]
def rg_48000_butter_b : List F64Entry := [
  ⟨false, 1022, 4379407685147218, 0x3fef8f0c4f665a52, 98621192462708, 100000000000000, 54⟩,
  ⟨true, 1023, 4379407685147218, 0xbfff8f0c4f665a52, 197242384925416, 100000000000000, 53⟩,
  ⟨false, 1022, 4379407685147218, 0x3fef8f0c4f665a52, 98621192462708, 100000000000000, 54⟩
]
def rg_48000_all : List F64Entry :=
  rg_48000_yule_a ++ rg_48000_yule_b ++ rg_48000_butter_a ++ rg_48000_butter_b

theorem rg_48000_verified :
    ∀ e ∈ rg_48000_all,
      ExecFloat.Binary.toBits64 e.exec = e.bits ∧
      Model.isFinite e.model = true ∧
      |Model.toReal e.model - e.realTarget| ≤ (2 : ℝ) ^ (-(e.errShift : ℤ)) := by
  have hall : rg_48000_all.all F64Entry.valid = true := by decide
  intro e he
  exact F64Entry.sound e (List.all_eq_true.mp hall e he)

def rgAllTables : List (Nat × List F64Entry) := [
  (8000, rg_8000_all),
  (11025, rg_11025_all),
  (12000, rg_12000_all),
  (16000, rg_16000_all),
  (18900, rg_18900_all),
  (22050, rg_22050_all),
  (24000, rg_24000_all),
  (28000, rg_28000_all),
  (32000, rg_32000_all),
  (36000, rg_36000_all),
  (37800, rg_37800_all),
  (44100, rg_44100_all),
  (48000, rg_48000_all)
]



/-! ### Aggregate Table Verification Theorems -/

theorem windowEntriesF64_length : windowEntriesF64.length = 28 := by decide

theorem windowEntriesF32_length : windowEntriesF32.length = 28 := by decide

theorem windowEntriesF64_verified :
    ∀ p ∈ windowEntriesF64,
      ExecFloat.Binary.toBits64 p.2.exec = p.2.bits ∧
      Model.isFinite p.2.model = true ∧
      |Model.toReal p.2.model - p.2.realTarget| ≤ (2 : ℝ) ^ (-(p.2.errShift : ℤ)) := by
  have hall : windowEntriesF64.all (fun p => p.2.valid) = true := by decide
  intro p hp
  exact F64Entry.sound p.2 (List.all_eq_true.mp hall p hp)

theorem windowEntriesF32_verified :
    ∀ p ∈ windowEntriesF32,
      ExecFloat.Binary.toBits32 p.2.exec = p.2.bits ∧
      Model.isFinite p.2.model = true ∧
      |Model.toReal p.2.model - p.2.realTarget| ≤ (2 : ℝ) ^ (-(p.2.errShift : ℤ)) := by
  have hall : windowEntriesF32.all (fun p => p.2.valid) = true := by decide
  intro p hp
  exact F32Entry.sound p.2 (List.all_eq_true.mp hall p hp)

theorem replayGainScalarsF64_verified :
    ∀ p ∈ replayGainScalarsF64,
      ExecFloat.Binary.toBits64 p.2.exec = p.2.bits ∧
      Model.isFinite p.2.model = true ∧
      |Model.toReal p.2.model - p.2.realTarget| ≤ (2 : ℝ) ^ (-(p.2.errShift : ℤ)) := by
  have hall : replayGainScalarsF64.all (fun p => p.2.valid) = true := by decide
  intro p hp
  exact F64Entry.sound p.2 (List.all_eq_true.mp hall p hp)

theorem replayGainScalarsF32_verified :
    ∀ p ∈ replayGainScalarsF32,
      ExecFloat.Binary.toBits32 p.2.exec = p.2.bits ∧
      Model.isFinite p.2.model = true ∧
      |Model.toReal p.2.model - p.2.realTarget| ≤ (2 : ℝ) ^ (-(p.2.errShift : ℤ)) := by
  have hall : replayGainScalarsF32.all (fun p => p.2.valid) = true := by decide
  intro p hp
  exact F32Entry.sound p.2 (List.all_eq_true.mp hall p hp)

theorem reference_loudness_db_f64_exact :
    Model.toReal replayGainScalarsF64[0].2.model = 89 := by
  change Model.toReal (Model.ofFields FloatFormat.binary64 false 1029 1759218604441600) = 89
  rw [Model.toReal_ofFields_normal FloatFormat.binary64 false 1029 1759218604441600
    (by decide) (by decide) (by decide)]
  rw [FloatLib.Floats.Formats.Flocq.bpow_binaryRadix]
  norm_num [Model.pow2, FloatFormat.binary64]

theorem reference_loudness_db_f32_exact :
    Model.toReal replayGainScalarsF32[0].2.model = 89 := by
  change Model.toReal (Model.ofFields FloatFormat.binary32 false 133 3276800) = 89
  rw [Model.toReal_ofFields_normal FloatFormat.binary32 false 133 3276800
    (by decide) (by decide) (by decide)]
  rw [FloatLib.Floats.Formats.Flocq.bpow_binaryRadix]
  norm_num [Model.pow2, FloatFormat.binary32]

theorem rgAllTables_counts :
    rgAllTables.length = 13 ∧ (rgAllTables.map (fun p => p.2.length)).sum = 364 := by
  decide

theorem rgAllTables_verified :
    ∀ p ∈ rgAllTables, ∀ e ∈ p.2,
      ExecFloat.Binary.toBits64 e.exec = e.bits ∧
      Model.isFinite e.model = true ∧
      |Model.toReal e.model - e.realTarget| ≤ (2 : ℝ) ^ (-(e.errShift : ℤ)) := by
  intro p hp e he
  simp only [rgAllTables, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rg_8000_verified e he
  · exact rg_11025_verified e he
  · exact rg_12000_verified e he
  · exact rg_16000_verified e he
  · exact rg_18900_verified e he
  · exact rg_22050_verified e he
  · exact rg_24000_verified e he
  · exact rg_28000_verified e he
  · exact rg_32000_verified e he
  · exact rg_36000_verified e he
  · exact rg_37800_verified e he
  · exact rg_44100_verified e he
  · exact rg_48000_verified e he

private theorem rg_errShift_ge_50 :
    ∀ p ∈ rgAllTables, ∀ e ∈ p.2, 50 ≤ e.errShift := by
  have h1 : rg_8000_all.all (fun e => decide (50 ≤ e.errShift)) = true := by decide
  have h2 : rg_11025_all.all (fun e => decide (50 ≤ e.errShift)) = true := by decide
  have h3 : rg_12000_all.all (fun e => decide (50 ≤ e.errShift)) = true := by decide
  have h4 : rg_16000_all.all (fun e => decide (50 ≤ e.errShift)) = true := by decide
  have h5 : rg_18900_all.all (fun e => decide (50 ≤ e.errShift)) = true := by decide
  have h6 : rg_22050_all.all (fun e => decide (50 ≤ e.errShift)) = true := by decide
  have h7 : rg_24000_all.all (fun e => decide (50 ≤ e.errShift)) = true := by decide
  have h8 : rg_28000_all.all (fun e => decide (50 ≤ e.errShift)) = true := by decide
  have h9 : rg_32000_all.all (fun e => decide (50 ≤ e.errShift)) = true := by decide
  have h10 : rg_36000_all.all (fun e => decide (50 ≤ e.errShift)) = true := by decide
  have h11 : rg_37800_all.all (fun e => decide (50 ≤ e.errShift)) = true := by decide
  have h12 : rg_44100_all.all (fun e => decide (50 ≤ e.errShift)) = true := by decide
  have h13 : rg_48000_all.all (fun e => decide (50 ≤ e.errShift)) = true := by decide
  intro p hp e he
  simp only [rgAllTables, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_decide_eq_true (List.all_eq_true.mp h1 e he)
  · exact of_decide_eq_true (List.all_eq_true.mp h2 e he)
  · exact of_decide_eq_true (List.all_eq_true.mp h3 e he)
  · exact of_decide_eq_true (List.all_eq_true.mp h4 e he)
  · exact of_decide_eq_true (List.all_eq_true.mp h5 e he)
  · exact of_decide_eq_true (List.all_eq_true.mp h6 e he)
  · exact of_decide_eq_true (List.all_eq_true.mp h7 e he)
  · exact of_decide_eq_true (List.all_eq_true.mp h8 e he)
  · exact of_decide_eq_true (List.all_eq_true.mp h9 e he)
  · exact of_decide_eq_true (List.all_eq_true.mp h10 e he)
  · exact of_decide_eq_true (List.all_eq_true.mp h11 e he)
  · exact of_decide_eq_true (List.all_eq_true.mp h12 e he)
  · exact of_decide_eq_true (List.all_eq_true.mp h13 e he)

/-- Uniform half-ULP quantization error across all 364 ReplayGain 1.0 filter coefficients. -/
theorem rgAllTables_uniform_half_ulp :
    ∀ p ∈ rgAllTables, ∀ e ∈ p.2,
      |Model.toReal e.model - e.realTarget| ≤ (2 : ℝ) ^ (-50 : ℤ) := by
  intro p hp e he
  have hbound := (rgAllTables_verified p hp e he).2.2
  have hge : 50 ≤ e.errShift := rg_errShift_ge_50 p hp e he
  have hz : -(e.errShift : ℤ) ≤ (-50 : ℤ) := by omega
  have hpow : (2 : ℝ) ^ (-(e.errShift : ℤ)) ≤ (2 : ℝ) ^ (-50 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hz
  exact le_trans hbound hpow

/-- Every ReplayGain 1.0 sample-rate table has monic denominator leading coefficients
`yule_a[0] = butter_a[0] = 0x3ff0000000000000` (exact `1.0`), confirming C `B`-before-`A`
field ordering was respected across all 13 sample rates. -/
theorem rgAllTables_monic_denominators :
    let leads : List F64Entry := [
      rg_8000_yule_a[0], rg_8000_butter_a[0],
      rg_11025_yule_a[0], rg_11025_butter_a[0],
      rg_12000_yule_a[0], rg_12000_butter_a[0],
      rg_16000_yule_a[0], rg_16000_butter_a[0],
      rg_18900_yule_a[0], rg_18900_butter_a[0],
      rg_22050_yule_a[0], rg_22050_butter_a[0],
      rg_24000_yule_a[0], rg_24000_butter_a[0],
      rg_28000_yule_a[0], rg_28000_butter_a[0],
      rg_32000_yule_a[0], rg_32000_butter_a[0],
      rg_36000_yule_a[0], rg_36000_butter_a[0],
      rg_37800_yule_a[0], rg_37800_butter_a[0],
      rg_44100_yule_a[0], rg_44100_butter_a[0],
      rg_48000_yule_a[0], rg_48000_butter_a[0]
    ]
    ∀ e ∈ leads,
      ExecFloat.Binary.toBits64 e.exec = 0x3ff0000000000000 ∧ Model.toReal e.model = 1 := by
  intro leads e he
  have hEq : leads.all (fun x => decide (x = ⟨false, 1023, 0, 0x3ff0000000000000, 100000000000000, 100000000000000, 53⟩)) = true := by
    decide
  have hxe : e = ⟨false, 1023, 0, 0x3ff0000000000000, 100000000000000, 100000000000000, 53⟩ :=
    of_decide_eq_true (List.all_eq_true.mp hEq e he)
  subst hxe
  refine ⟨(F64Entry.sound _ (by decide)).1, ?_⟩
  change Model.toReal (Model.ofFields FloatFormat.binary64 false 1023 0) = 1
  rw [Model.toReal_ofFields_normal FloatFormat.binary64 false 1023 0
    (by decide) (by decide) (by decide)]
  rw [FloatLib.Floats.Formats.Flocq.bpow_binaryRadix]
  norm_num [Model.pow2, FloatFormat.binary64]

/-! ## Section 4: `Mathlib` `Real.cos` Window Bounds & Quantization Error Propagation -/

/-- General cosine-series window coefficient-quantization error propagation bound:
for any alternating-sign cosine window `∑ s_k c_k cos(k θ)` with `|s_k| = 1`,
perturbing the coefficients `c → c'` perturbs the window value by at most `∑ |c'_k - c_k|`. -/
theorem cosine_window_coeff_error_bound {n : Nat}
    (s c c' : Fin n → ℝ) (hs : ∀ k, |s k| = 1) (θ : ℝ) :
    |(∑ k : Fin n, s k * c' k * Real.cos ((k : ℝ) * θ)) -
     (∑ k : Fin n, s k * c k * Real.cos ((k : ℝ) * θ))| ≤
      ∑ k : Fin n, |c' k - c k| := by
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ k : Fin n, (s k * c' k * Real.cos ((k : ℝ) * θ) - s k * c k * Real.cos ((k : ℝ) * θ))|
        ≤ ∑ k : Fin n, |s k * c' k * Real.cos ((k : ℝ) * θ) - s k * c k * Real.cos ((k : ℝ) * θ)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin n, |c' k - c k| := by
          apply Finset.sum_le_sum
          intro k _
          have hfac :
              s k * c' k * Real.cos ((k : ℝ) * θ) - s k * c k * Real.cos ((k : ℝ) * θ) =
                s k * (c' k - c k) * Real.cos ((k : ℝ) * θ) := by ring
          rw [hfac, abs_mul, abs_mul, hs k, one_mul]
          calc
            |c' k - c k| * |Real.cos ((k : ℝ) * θ)| ≤ |c' k - c k| * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
            _ = |c' k - c k| := mul_one _

/-- Bartlett-Hann window coefficient-quantization error propagation bound for `t ∈ [0, 1]`. -/
theorem bartlett_hann_coeff_error_bound
    {a0 a1 a2 a0' a1' a2' t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |(a0' - a1' * |t - (1 / 2 : ℝ)| - a2' * Real.cos (2 * Real.pi * t)) -
     (a0 - a1 * |t - (1 / 2 : ℝ)| - a2 * Real.cos (2 * Real.pi * t))| ≤
      |a0' - a0| + (1 / 2 : ℝ) * |a1' - a1| + |a2' - a2| := by
  have hhalf : |t - (1 / 2 : ℝ)| ≤ (1 / 2 : ℝ) := by
    rw [abs_le]; constructor <;> linarith
  have hcos : |Real.cos (2 * Real.pi * t)| ≤ 1 := Real.abs_cos_le_one _
  have hrew :
      (a0' - a1' * |t - (1 / 2 : ℝ)| - a2' * Real.cos (2 * Real.pi * t)) -
      (a0 - a1 * |t - (1 / 2 : ℝ)| - a2 * Real.cos (2 * Real.pi * t)) =
        (a0' - a0) + (-(a1' - a1) * |t - (1 / 2 : ℝ)|) + (-(a2' - a2) * Real.cos (2 * Real.pi * t)) := by
    ring
  rw [hrew]
  have h1 : |(-(a1' - a1) * |t - (1 / 2 : ℝ)|)| ≤ (1 / 2 : ℝ) * |a1' - a1| := by
    rw [abs_mul, abs_neg, abs_abs]
    calc
      |a1' - a1| * |t - (1 / 2 : ℝ)| ≤ |a1' - a1| * (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hhalf (abs_nonneg _)
      _ = (1 / 2 : ℝ) * |a1' - a1| := mul_comm _ _
  have h2 : |-(a2' - a2) * Real.cos (2 * Real.pi * t)| ≤ |a2' - a2| := by
    rw [abs_mul, abs_neg]
    calc
      |a2' - a2| * |Real.cos (2 * Real.pi * t)| ≤ |a2' - a2| * 1 :=
        mul_le_mul_of_nonneg_left hcos (abs_nonneg _)
      _ = |a2' - a2| := mul_one _
  have htri1 := abs_add_le ((a0' - a0) + (-(a1' - a1) * |t - (1 / 2 : ℝ)|))
    (-(a2' - a2) * Real.cos (2 * Real.pi * t))
  have htri2 := abs_add_le (a0' - a0) (-(a1' - a1) * |t - (1 / 2 : ℝ)|)
  linarith

/-! ### Exact Real Window Definitions & Range Bounds (All 8 Trigonometric/Cosine Windows) -/

noncomputable def hannExact (θ : ℝ) : ℝ :=
  (1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.cos θ

noncomputable def hammingExact (θ : ℝ) : ℝ :=
  (54 / 100 : ℝ) - (46 / 100 : ℝ) * Real.cos θ

noncomputable def bartlettHannExact (t : ℝ) : ℝ :=
  (62 / 100 : ℝ) - (48 / 100 : ℝ) * |t - (1 / 2 : ℝ)| - (38 / 100 : ℝ) * Real.cos (2 * Real.pi * t)

noncomputable def blackmanExact (θ : ℝ) : ℝ :=
  (42 / 100 : ℝ) - (5 / 10 : ℝ) * Real.cos θ + (8 / 100 : ℝ) * Real.cos (2 * θ)

noncomputable def blackmanHarrisExact (θ : ℝ) : ℝ :=
  (35875 / 100000 : ℝ) - (48829 / 100000 : ℝ) * Real.cos θ +
    (14128 / 100000 : ℝ) * Real.cos (2 * θ) - (1168 / 100000 : ℝ) * Real.cos (3 * θ)

noncomputable def nuttallExact (θ : ℝ) : ℝ :=
  (3635819 / 10000000 : ℝ) - (4891775 / 10000000 : ℝ) * Real.cos θ +
    (1365995 / 10000000 : ℝ) * Real.cos (2 * θ) - (106411 / 10000000 : ℝ) * Real.cos (3 * θ)

noncomputable def kaiserBesselExact (θ : ℝ) : ℝ :=
  (402 / 1000 : ℝ) - (498 / 1000 : ℝ) * Real.cos θ +
    (98 / 1000 : ℝ) * Real.cos (2 * θ) - (1 / 1000 : ℝ) * Real.cos (3 * θ)

noncomputable def flattopExact (θ : ℝ) : ℝ :=
  (21557895 / 100000000 : ℝ) - (41663158 / 100000000 : ℝ) * Real.cos θ +
    (277263158 / 1000000000 : ℝ) * Real.cos (2 * θ) -
    (83578947 / 1000000000 : ℝ) * Real.cos (3 * θ) +
    (6947368 / 1000000000 : ℝ) * Real.cos (4 * θ)

theorem hannExact_bounds (θ : ℝ) :
    0 ≤ hannExact θ ∧ hannExact θ ≤ 1 := by
  have hlo := Real.neg_one_le_cos θ
  have hhi := Real.cos_le_one θ
  unfold hannExact
  constructor <;> linarith

theorem hammingExact_bounds (θ : ℝ) :
    (8 / 100 : ℝ) ≤ hammingExact θ ∧ hammingExact θ ≤ 1 := by
  have hlo := Real.neg_one_le_cos θ
  have hhi := Real.cos_le_one θ
  unfold hammingExact
  constructor <;> linarith

theorem bartlettHannExact_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ bartlettHannExact t ∧ bartlettHannExact t ≤ 1 := by
  have hhalf : |t - (1 / 2 : ℝ)| ≤ (1 / 2 : ℝ) := by
    rw [abs_le]; constructor <;> linarith
  have habs_nn : 0 ≤ |t - (1 / 2 : ℝ)| := abs_nonneg _
  have hlo := Real.neg_one_le_cos (2 * Real.pi * t)
  have hhi := Real.cos_le_one (2 * Real.pi * t)
  unfold bartlettHannExact
  constructor <;> linarith

theorem blackmanExact_bounds (θ : ℝ) :
    0 ≤ blackmanExact θ ∧ blackmanExact θ ≤ 1 := by
  have hlo := Real.neg_one_le_cos θ
  have hhi := Real.cos_le_one θ
  have hlo2 := Real.neg_one_le_cos (2 * θ)
  have hhi2 := Real.cos_le_one (2 * θ)
  unfold blackmanExact
  constructor
  · have hcos2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
    rw [hcos2]
    have hfac :
        (42 / 100 : ℝ) - (5 / 10 : ℝ) * Real.cos θ + (8 / 100 : ℝ) * (2 * Real.cos θ ^ 2 - 1) =
          (16 / 100 : ℝ) * (1 - Real.cos θ) * ((17 / 8 : ℝ) - Real.cos θ) := by ring
    rw [hfac]
    have h1 : 0 ≤ 1 - Real.cos θ := by linarith
    have h2 : 0 ≤ (17 / 8 : ℝ) - Real.cos θ := by linarith
    positivity
  · linarith

theorem blackmanHarrisExact_abs_le (θ : ℝ) :
    |blackmanHarrisExact θ| ≤ 1 := by
  have h1 := Real.neg_one_le_cos θ
  have h1' := Real.cos_le_one θ
  have h2 := Real.neg_one_le_cos (2 * θ)
  have h2' := Real.cos_le_one (2 * θ)
  have h3 := Real.neg_one_le_cos (3 * θ)
  have h3' := Real.cos_le_one (3 * θ)
  unfold blackmanHarrisExact
  rw [abs_le]; constructor <;> linarith

theorem nuttallExact_abs_le (θ : ℝ) :
    |nuttallExact θ| ≤ 1 := by
  have h1 := Real.neg_one_le_cos θ
  have h1' := Real.cos_le_one θ
  have h2 := Real.neg_one_le_cos (2 * θ)
  have h2' := Real.cos_le_one (2 * θ)
  have h3 := Real.neg_one_le_cos (3 * θ)
  have h3' := Real.cos_le_one (3 * θ)
  unfold nuttallExact
  rw [abs_le]; constructor <;> linarith

theorem kaiserBesselExact_abs_le (θ : ℝ) :
    |kaiserBesselExact θ| ≤ (999 / 1000 : ℝ) := by
  have h1 := Real.neg_one_le_cos θ
  have h1' := Real.cos_le_one θ
  have h2 := Real.neg_one_le_cos (2 * θ)
  have h2' := Real.cos_le_one (2 * θ)
  have h3 := Real.neg_one_le_cos (3 * θ)
  have h3' := Real.cos_le_one (3 * θ)
  unfold kaiserBesselExact
  rw [abs_le]; constructor <;> linarith

/-- Exact tight bound for upstream `FLAC__window_flattop` (`window.c:116`):
its coefficient sum is `1.000000003` (`1000000003 / 1000000000`), attained at `θ = π`. -/
theorem flattopExact_abs_le (θ : ℝ) :
    |flattopExact θ| ≤ (1000000003 / 1000000000 : ℝ) := by
  have h1 := Real.neg_one_le_cos θ
  have h1' := Real.cos_le_one θ
  have h2 := Real.neg_one_le_cos (2 * θ)
  have h2' := Real.cos_le_one (2 * θ)
  have h3 := Real.neg_one_le_cos (3 * θ)
  have h3' := Real.cos_le_one (3 * θ)
  have h4 := Real.neg_one_le_cos (4 * θ)
  have h4' := Real.cos_le_one (4 * θ)
  unfold flattopExact
  rw [abs_le]; constructor <;> linarith

theorem flattopExact_at_pi :
    flattopExact Real.pi = (1000000003 / 1000000000 : ℝ) := by
  unfold flattopExact
  have hc1 : Real.cos Real.pi = -1 := Real.cos_pi
  have hc2 : Real.cos (2 * Real.pi) = 1 := Real.cos_two_pi
  have hc3 : Real.cos (3 * Real.pi) = -1 := by
    have h : (3 : ℝ) * Real.pi = Real.pi + 2 * Real.pi := by ring
    rw [h, Real.cos_add_two_pi, Real.cos_pi]
  have hc4 : Real.cos (4 * Real.pi) = 1 := by
    have h : (4 : ℝ) * Real.pi = 2 * Real.pi + 2 * Real.pi := by ring
    rw [h, Real.cos_add_two_pi, Real.cos_two_pi]
  rw [hc1, hc2, hc3, hc4]
  norm_num

/-! ### Hex-Coefficient Window Evaluation & End-to-End Quantization Error Bounds (All 8 Windows × `f32`/`f64`) -/

private theorem cos2_coeff_err
    {a0 a1 a0' a1' : ℝ} (θ : ℝ) :
    |(a0' - a1' * Real.cos θ) - (a0 - a1 * Real.cos θ)| ≤ |a0' - a0| + |a1' - a1| := by
  have h := cosine_window_coeff_error_bound (n := 2)
    (fun k => match k with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => -1)
    (fun k => match k with | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1)
    (fun k => match k with | ⟨0, _⟩ => a0' | ⟨1, _⟩ => a1')
    (fun k => by fin_cases k <;> norm_num) θ
  simpa [Fin.sum_univ_two, Real.cos_zero, sub_eq_add_neg, add_assoc] using h

private theorem cos3_coeff_err
    {a0 a1 a2 a0' a1' a2' : ℝ} (θ : ℝ) :
    |(a0' - a1' * Real.cos θ + a2' * Real.cos (2 * θ)) -
     (a0 - a1 * Real.cos θ + a2 * Real.cos (2 * θ))| ≤
      |a0' - a0| + |a1' - a1| + |a2' - a2| := by
  have h := cosine_window_coeff_error_bound (n := 3)
    (fun k => match k with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => -1 | ⟨2, _⟩ => 1)
    (fun k => match k with | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2)
    (fun k => match k with | ⟨0, _⟩ => a0' | ⟨1, _⟩ => a1' | ⟨2, _⟩ => a2')
    (fun k => by fin_cases k <;> norm_num) θ
  simpa [Fin.sum_univ_three, Real.cos_zero, sub_eq_add_neg, add_assoc] using h

private theorem cos4_coeff_err
    {a0 a1 a2 a3 a0' a1' a2' a3' : ℝ} (θ : ℝ) :
    |(a0' - a1' * Real.cos θ + a2' * Real.cos (2 * θ) - a3' * Real.cos (3 * θ)) -
     (a0 - a1 * Real.cos θ + a2 * Real.cos (2 * θ) - a3 * Real.cos (3 * θ))| ≤
      |a0' - a0| + |a1' - a1| + |a2' - a2| + |a3' - a3| := by
  have h := cosine_window_coeff_error_bound (n := 4)
    (fun k => match k with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => -1 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => -1)
    (fun k => match k with | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3)
    (fun k => match k with | ⟨0, _⟩ => a0' | ⟨1, _⟩ => a1' | ⟨2, _⟩ => a2' | ⟨3, _⟩ => a3')
    (fun k => by fin_cases k <;> norm_num) θ
  simpa [Fin.sum_univ_four, Real.cos_zero, sub_eq_add_neg, add_assoc] using h

private theorem cos5_coeff_err
    {a0 a1 a2 a3 a4 a0' a1' a2' a3' a4' : ℝ} (θ : ℝ) :
    |(a0' - a1' * Real.cos θ + a2' * Real.cos (2 * θ) - a3' * Real.cos (3 * θ) + a4' * Real.cos (4 * θ)) -
     (a0 - a1 * Real.cos θ + a2 * Real.cos (2 * θ) - a3 * Real.cos (3 * θ) + a4 * Real.cos (4 * θ))| ≤
      |a0' - a0| + |a1' - a1| + |a2' - a2| + |a3' - a3| + |a4' - a4| := by
  have h := cosine_window_coeff_error_bound (n := 5)
    (fun k => match k with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => -1 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => -1 | ⟨4, _⟩ => 1)
    (fun k => match k with | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3 | ⟨4, _⟩ => a4)
    (fun k => match k with | ⟨0, _⟩ => a0' | ⟨1, _⟩ => a1' | ⟨2, _⟩ => a2' | ⟨3, _⟩ => a3' | ⟨4, _⟩ => a4')
    (fun k => by fin_cases k <;> norm_num) θ
  simpa [Fin.sum_univ_five, Real.cos_zero, sub_eq_add_neg, add_assoc] using h

noncomputable def bartlettHannHexF32 (t : ℝ) : ℝ :=
  Model.toReal win_bartlett_hann_a0_f32.model -
    Model.toReal win_bartlett_hann_a1_f32.model * |t - Model.toReal win_bartlett_hann_center_f32.model| -
    Model.toReal win_bartlett_hann_a2_f32.model * Real.cos (2 * Real.pi * t)

noncomputable def bartlettHannHexF64 (t : ℝ) : ℝ :=
  Model.toReal win_bartlett_hann_a0_f64.model -
    Model.toReal win_bartlett_hann_a1_f64.model * |t - Model.toReal win_bartlett_hann_center_f64.model| -
    Model.toReal win_bartlett_hann_a2_f64.model * Real.cos (2 * Real.pi * t)

noncomputable def blackmanHexF32 (θ : ℝ) : ℝ :=
  Model.toReal win_blackman_a0_f32.model -
    Model.toReal win_blackman_a1_f32.model * Real.cos θ +
    Model.toReal win_blackman_a2_f32.model * Real.cos (2 * θ)

noncomputable def blackmanHexF64 (θ : ℝ) : ℝ :=
  Model.toReal win_blackman_a0_f64.model -
    Model.toReal win_blackman_a1_f64.model * Real.cos θ +
    Model.toReal win_blackman_a2_f64.model * Real.cos (2 * θ)

noncomputable def blackmanHarrisHexF32 (θ : ℝ) : ℝ :=
  Model.toReal win_blackman_harris_4term_92db_a0_f32.model -
    Model.toReal win_blackman_harris_4term_92db_a1_f32.model * Real.cos θ +
    Model.toReal win_blackman_harris_4term_92db_a2_f32.model * Real.cos (2 * θ) -
    Model.toReal win_blackman_harris_4term_92db_a3_f32.model * Real.cos (3 * θ)

noncomputable def blackmanHarrisHexF64 (θ : ℝ) : ℝ :=
  Model.toReal win_blackman_harris_4term_92db_a0_f64.model -
    Model.toReal win_blackman_harris_4term_92db_a1_f64.model * Real.cos θ +
    Model.toReal win_blackman_harris_4term_92db_a2_f64.model * Real.cos (2 * θ) -
    Model.toReal win_blackman_harris_4term_92db_a3_f64.model * Real.cos (3 * θ)

noncomputable def flattopHexF32 (θ : ℝ) : ℝ :=
  Model.toReal win_flattop_a0_f32.model -
    Model.toReal win_flattop_a1_f32.model * Real.cos θ +
    Model.toReal win_flattop_a2_f32.model * Real.cos (2 * θ) -
    Model.toReal win_flattop_a3_f32.model * Real.cos (3 * θ) +
    Model.toReal win_flattop_a4_f32.model * Real.cos (4 * θ)

noncomputable def flattopHexF64 (θ : ℝ) : ℝ :=
  Model.toReal win_flattop_a0_f64.model -
    Model.toReal win_flattop_a1_f64.model * Real.cos θ +
    Model.toReal win_flattop_a2_f64.model * Real.cos (2 * θ) -
    Model.toReal win_flattop_a3_f64.model * Real.cos (3 * θ) +
    Model.toReal win_flattop_a4_f64.model * Real.cos (4 * θ)

noncomputable def hammingHexF32 (θ : ℝ) : ℝ :=
  Model.toReal win_hamming_a0_f32.model - Model.toReal win_hamming_a1_f32.model * Real.cos θ

noncomputable def hammingHexF64 (θ : ℝ) : ℝ :=
  Model.toReal win_hamming_a0_f64.model - Model.toReal win_hamming_a1_f64.model * Real.cos θ

noncomputable def hannHexF32 (θ : ℝ) : ℝ :=
  Model.toReal win_hann_a0_f32.model - Model.toReal win_hann_a1_f32.model * Real.cos θ

noncomputable def hannHexF64 (θ : ℝ) : ℝ :=
  Model.toReal win_hann_a0_f64.model - Model.toReal win_hann_a1_f64.model * Real.cos θ

noncomputable def kaiserBesselHexF32 (θ : ℝ) : ℝ :=
  Model.toReal win_kaiser_bessel_a0_f32.model -
    Model.toReal win_kaiser_bessel_a1_f32.model * Real.cos θ +
    Model.toReal win_kaiser_bessel_a2_f32.model * Real.cos (2 * θ) -
    Model.toReal win_kaiser_bessel_a3_f32.model * Real.cos (3 * θ)

noncomputable def kaiserBesselHexF64 (θ : ℝ) : ℝ :=
  Model.toReal win_kaiser_bessel_a0_f64.model -
    Model.toReal win_kaiser_bessel_a1_f64.model * Real.cos θ +
    Model.toReal win_kaiser_bessel_a2_f64.model * Real.cos (2 * θ) -
    Model.toReal win_kaiser_bessel_a3_f64.model * Real.cos (3 * θ)

noncomputable def nuttallHexF32 (θ : ℝ) : ℝ :=
  Model.toReal win_nuttall_a0_f32.model -
    Model.toReal win_nuttall_a1_f32.model * Real.cos θ +
    Model.toReal win_nuttall_a2_f32.model * Real.cos (2 * θ) -
    Model.toReal win_nuttall_a3_f32.model * Real.cos (3 * θ)

noncomputable def nuttallHexF64 (θ : ℝ) : ℝ :=
  Model.toReal win_nuttall_a0_f64.model -
    Model.toReal win_nuttall_a1_f64.model * Real.cos θ +
    Model.toReal win_nuttall_a2_f64.model * Real.cos (2 * θ) -
    Model.toReal win_nuttall_a3_f64.model * Real.cos (3 * θ)

private theorem half_f32_exact :
    Model.toReal (Model.ofFields FloatFormat.binary32 false 126 0) = (1 / 2 : ℝ) := by
  rw [Model.toReal_ofFields_normal FloatFormat.binary32 false 126 0
    (by decide) (by decide) (by decide)]
  rw [FloatLib.Floats.Formats.Flocq.bpow_binaryRadix]
  norm_num [Model.pow2, FloatFormat.binary32]

private theorem half_f64_exact :
    Model.toReal (Model.ofFields FloatFormat.binary64 false 1022 0) = (1 / 2 : ℝ) := by
  rw [Model.toReal_ofFields_normal FloatFormat.binary64 false 1022 0
    (by decide) (by decide) (by decide)]
  rw [FloatLib.Floats.Formats.Flocq.bpow_binaryRadix]
  norm_num [Model.pow2, FloatFormat.binary64]

theorem bartlettHann_f32_coeff_eval_error {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |bartlettHannHexF32 t - bartlettHannExact t| ≤ (2 : ℝ) ^ (-24 : ℤ) := by
  have h0 := (F32Entry.sound win_bartlett_hann_a0_f32 (by decide)).2.2
  have h1 := (F32Entry.sound win_bartlett_hann_a1_f32 (by decide)).2.2
  have h2 := (F32Entry.sound win_bartlett_hann_a2_f32 (by decide)).2.2
  have hc : Model.toReal win_bartlett_hann_center_f32.model = (1 / 2 : ℝ) := half_f32_exact
  unfold bartlettHannHexF32 bartlettHannExact
  rw [hc]
  have hprop := bartlett_hann_coeff_error_bound
    (a0 := (62 / 100 : ℝ)) (a1 := (48 / 100 : ℝ)) (a2 := (38 / 100 : ℝ))
    (a0' := Model.toReal win_bartlett_hann_a0_f32.model)
    (a1' := Model.toReal win_bartlett_hann_a1_f32.model)
    (a2' := Model.toReal win_bartlett_hann_a2_f32.model) ht0 ht1
  have h0' : |Model.toReal win_bartlett_hann_a0_f32.model - (62 / 100 : ℝ)| ≤ (2 : ℝ) ^ (-25 : ℤ) := by
    simpa [F32Entry.realTarget, win_bartlett_hann_a0_f32, windowEntriesF32] using h0
  have h1' : |Model.toReal win_bartlett_hann_a1_f32.model - (48 / 100 : ℝ)| ≤ (2 : ℝ) ^ (-26 : ℤ) := by
    simpa [F32Entry.realTarget, win_bartlett_hann_a1_f32, windowEntriesF32] using h1
  have h2' : |Model.toReal win_bartlett_hann_a2_f32.model - (38 / 100 : ℝ)| ≤ (2 : ℝ) ^ (-26 : ℤ) := by
    simpa [F32Entry.realTarget, win_bartlett_hann_a2_f32, windowEntriesF32] using h2
  have hsum : (2 : ℝ) ^ (-25 : ℤ) + (1 / 2 : ℝ) * (2 : ℝ) ^ (-26 : ℤ) + (2 : ℝ) ^ (-26 : ℤ) ≤ (2 : ℝ) ^ (-24 : ℤ) := by
    norm_num
  linarith

theorem bartlettHann_f64_coeff_eval_error {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |bartlettHannHexF64 t - bartlettHannExact t| ≤ (2 : ℝ) ^ (-53 : ℤ) := by
  have h0 := (F64Entry.sound win_bartlett_hann_a0_f64 (by decide)).2.2
  have h1 := (F64Entry.sound win_bartlett_hann_a1_f64 (by decide)).2.2
  have h2 := (F64Entry.sound win_bartlett_hann_a2_f64 (by decide)).2.2
  have hc : Model.toReal win_bartlett_hann_center_f64.model = (1 / 2 : ℝ) := half_f64_exact
  unfold bartlettHannHexF64 bartlettHannExact
  rw [hc]
  have hprop := bartlett_hann_coeff_error_bound
    (a0 := (62 / 100 : ℝ)) (a1 := (48 / 100 : ℝ)) (a2 := (38 / 100 : ℝ))
    (a0' := Model.toReal win_bartlett_hann_a0_f64.model)
    (a1' := Model.toReal win_bartlett_hann_a1_f64.model)
    (a2' := Model.toReal win_bartlett_hann_a2_f64.model) ht0 ht1
  have h0' : |Model.toReal win_bartlett_hann_a0_f64.model - (62 / 100 : ℝ)| ≤ (2 : ℝ) ^ (-54 : ℤ) := by
    simpa [F64Entry.realTarget, win_bartlett_hann_a0_f64, windowEntriesF64] using h0
  have h1' : |Model.toReal win_bartlett_hann_a1_f64.model - (48 / 100 : ℝ)| ≤ (2 : ℝ) ^ (-55 : ℤ) := by
    simpa [F64Entry.realTarget, win_bartlett_hann_a1_f64, windowEntriesF64] using h1
  have h2' : |Model.toReal win_bartlett_hann_a2_f64.model - (38 / 100 : ℝ)| ≤ (2 : ℝ) ^ (-55 : ℤ) := by
    simpa [F64Entry.realTarget, win_bartlett_hann_a2_f64, windowEntriesF64] using h2
  have hsum : (2 : ℝ) ^ (-54 : ℤ) + (1 / 2 : ℝ) * (2 : ℝ) ^ (-55 : ℤ) + (2 : ℝ) ^ (-55 : ℤ) ≤ (2 : ℝ) ^ (-53 : ℤ) := by
    norm_num
  linarith

theorem blackman_f32_coeff_eval_error (θ : ℝ) :
    |blackmanHexF32 θ - blackmanExact θ| ≤ (2 : ℝ) ^ (-25 : ℤ) := by
  have h0 := (F32Entry.sound win_blackman_a0_f32 (by decide)).2.2
  have h1 : Model.toReal win_blackman_a1_f32.model = (5 / 10 : ℝ) := by
    have hhalf : Model.toReal win_blackman_a1_f32.model = (1 / 2 : ℝ) := half_f32_exact
    linarith
  have h2 := (F32Entry.sound win_blackman_a2_f32 (by decide)).2.2
  unfold blackmanHexF32 blackmanExact
  have hprop := cos3_coeff_err
    (a0 := (42 / 100 : ℝ)) (a1 := (5 / 10 : ℝ)) (a2 := (8 / 100 : ℝ))
    (a0' := Model.toReal win_blackman_a0_f32.model)
    (a1' := Model.toReal win_blackman_a1_f32.model)
    (a2' := Model.toReal win_blackman_a2_f32.model) θ
  have h0' : |Model.toReal win_blackman_a0_f32.model - (42 / 100 : ℝ)| ≤ (2 : ℝ) ^ (-26 : ℤ) := by
    simpa [F32Entry.realTarget, win_blackman_a0_f32, windowEntriesF32] using h0
  have h1' : |Model.toReal win_blackman_a1_f32.model - (5 / 10 : ℝ)| = 0 := by rw [h1]; norm_num
  have h2' : |Model.toReal win_blackman_a2_f32.model - (8 / 100 : ℝ)| ≤ (2 : ℝ) ^ (-28 : ℤ) := by
    simpa [F32Entry.realTarget, win_blackman_a2_f32, windowEntriesF32] using h2
  have hsum : (2 : ℝ) ^ (-26 : ℤ) + 0 + (2 : ℝ) ^ (-28 : ℤ) ≤ (2 : ℝ) ^ (-25 : ℤ) := by norm_num
  linarith

theorem blackman_f64_coeff_eval_error (θ : ℝ) :
    |blackmanHexF64 θ - blackmanExact θ| ≤ (2 : ℝ) ^ (-54 : ℤ) := by
  have h0 := (F64Entry.sound win_blackman_a0_f64 (by decide)).2.2
  have h1 : Model.toReal win_blackman_a1_f64.model = (5 / 10 : ℝ) := by
    have hhalf : Model.toReal win_blackman_a1_f64.model = (1 / 2 : ℝ) := half_f64_exact
    linarith
  have h2 := (F64Entry.sound win_blackman_a2_f64 (by decide)).2.2
  unfold blackmanHexF64 blackmanExact
  have hprop := cos3_coeff_err
    (a0 := (42 / 100 : ℝ)) (a1 := (5 / 10 : ℝ)) (a2 := (8 / 100 : ℝ))
    (a0' := Model.toReal win_blackman_a0_f64.model)
    (a1' := Model.toReal win_blackman_a1_f64.model)
    (a2' := Model.toReal win_blackman_a2_f64.model) θ
  have h0' : |Model.toReal win_blackman_a0_f64.model - (42 / 100 : ℝ)| ≤ (2 : ℝ) ^ (-55 : ℤ) := by
    simpa [F64Entry.realTarget, win_blackman_a0_f64, windowEntriesF64] using h0
  have h1' : |Model.toReal win_blackman_a1_f64.model - (5 / 10 : ℝ)| = 0 := by rw [h1]; norm_num
  have h2' : |Model.toReal win_blackman_a2_f64.model - (8 / 100 : ℝ)| ≤ (2 : ℝ) ^ (-57 : ℤ) := by
    simpa [F64Entry.realTarget, win_blackman_a2_f64, windowEntriesF64] using h2
  have hsum : (2 : ℝ) ^ (-55 : ℤ) + 0 + (2 : ℝ) ^ (-57 : ℤ) ≤ (2 : ℝ) ^ (-54 : ℤ) := by norm_num
  linarith

theorem blackmanHarris_f32_coeff_eval_error (θ : ℝ) :
    |blackmanHarrisHexF32 θ - blackmanHarrisExact θ| ≤ (2 : ℝ) ^ (-24 : ℤ) := by
  have h0 := (F32Entry.sound win_blackman_harris_4term_92db_a0_f32 (by decide)).2.2
  have h1 := (F32Entry.sound win_blackman_harris_4term_92db_a1_f32 (by decide)).2.2
  have h2 := (F32Entry.sound win_blackman_harris_4term_92db_a2_f32 (by decide)).2.2
  have h3 := (F32Entry.sound win_blackman_harris_4term_92db_a3_f32 (by decide)).2.2
  unfold blackmanHarrisHexF32 blackmanHarrisExact
  have hprop := cos4_coeff_err
    (a0 := (35875 / 100000 : ℝ)) (a1 := (48829 / 100000 : ℝ))
    (a2 := (14128 / 100000 : ℝ)) (a3 := (1168 / 100000 : ℝ))
    (a0' := Model.toReal win_blackman_harris_4term_92db_a0_f32.model)
    (a1' := Model.toReal win_blackman_harris_4term_92db_a1_f32.model)
    (a2' := Model.toReal win_blackman_harris_4term_92db_a2_f32.model)
    (a3' := Model.toReal win_blackman_harris_4term_92db_a3_f32.model) θ
  have h0' : |Model.toReal win_blackman_harris_4term_92db_a0_f32.model - (35875 / 100000 : ℝ)| ≤ (2 : ℝ) ^ (-26 : ℤ) := by
    simpa [F32Entry.realTarget, win_blackman_harris_4term_92db_a0_f32, windowEntriesF32] using h0
  have h1' : |Model.toReal win_blackman_harris_4term_92db_a1_f32.model - (48829 / 100000 : ℝ)| ≤ (2 : ℝ) ^ (-26 : ℤ) := by
    simpa [F32Entry.realTarget, win_blackman_harris_4term_92db_a1_f32, windowEntriesF32] using h1
  have h2' : |Model.toReal win_blackman_harris_4term_92db_a2_f32.model - (14128 / 100000 : ℝ)| ≤ (2 : ℝ) ^ (-27 : ℤ) := by
    simpa [F32Entry.realTarget, win_blackman_harris_4term_92db_a2_f32, windowEntriesF32] using h2
  have h3' : |Model.toReal win_blackman_harris_4term_92db_a3_f32.model - (1168 / 100000 : ℝ)| ≤ (2 : ℝ) ^ (-31 : ℤ) := by
    simpa [F32Entry.realTarget, win_blackman_harris_4term_92db_a3_f32, windowEntriesF32] using h3
  have hsum : (2 : ℝ) ^ (-26 : ℤ) + (2 : ℝ) ^ (-26 : ℤ) + (2 : ℝ) ^ (-27 : ℤ) + (2 : ℝ) ^ (-31 : ℤ) ≤ (2 : ℝ) ^ (-24 : ℤ) := by
    norm_num
  linarith

theorem blackmanHarris_f64_coeff_eval_error (θ : ℝ) :
    |blackmanHarrisHexF64 θ - blackmanHarrisExact θ| ≤ (2 : ℝ) ^ (-53 : ℤ) := by
  have h0 := (F64Entry.sound win_blackman_harris_4term_92db_a0_f64 (by decide)).2.2
  have h1 := (F64Entry.sound win_blackman_harris_4term_92db_a1_f64 (by decide)).2.2
  have h2 := (F64Entry.sound win_blackman_harris_4term_92db_a2_f64 (by decide)).2.2
  have h3 := (F64Entry.sound win_blackman_harris_4term_92db_a3_f64 (by decide)).2.2
  unfold blackmanHarrisHexF64 blackmanHarrisExact
  have hprop := cos4_coeff_err
    (a0 := (35875 / 100000 : ℝ)) (a1 := (48829 / 100000 : ℝ))
    (a2 := (14128 / 100000 : ℝ)) (a3 := (1168 / 100000 : ℝ))
    (a0' := Model.toReal win_blackman_harris_4term_92db_a0_f64.model)
    (a1' := Model.toReal win_blackman_harris_4term_92db_a1_f64.model)
    (a2' := Model.toReal win_blackman_harris_4term_92db_a2_f64.model)
    (a3' := Model.toReal win_blackman_harris_4term_92db_a3_f64.model) θ
  have h0' : |Model.toReal win_blackman_harris_4term_92db_a0_f64.model - (35875 / 100000 : ℝ)| ≤ (2 : ℝ) ^ (-55 : ℤ) := by
    simpa [F64Entry.realTarget, win_blackman_harris_4term_92db_a0_f64, windowEntriesF64] using h0
  have h1' : |Model.toReal win_blackman_harris_4term_92db_a1_f64.model - (48829 / 100000 : ℝ)| ≤ (2 : ℝ) ^ (-55 : ℤ) := by
    simpa [F64Entry.realTarget, win_blackman_harris_4term_92db_a1_f64, windowEntriesF64] using h1
  have h2' : |Model.toReal win_blackman_harris_4term_92db_a2_f64.model - (14128 / 100000 : ℝ)| ≤ (2 : ℝ) ^ (-56 : ℤ) := by
    simpa [F64Entry.realTarget, win_blackman_harris_4term_92db_a2_f64, windowEntriesF64] using h2
  have h3' : |Model.toReal win_blackman_harris_4term_92db_a3_f64.model - (1168 / 100000 : ℝ)| ≤ (2 : ℝ) ^ (-60 : ℤ) := by
    simpa [F64Entry.realTarget, win_blackman_harris_4term_92db_a3_f64, windowEntriesF64] using h3
  have hsum : (2 : ℝ) ^ (-55 : ℤ) + (2 : ℝ) ^ (-55 : ℤ) + (2 : ℝ) ^ (-56 : ℤ) + (2 : ℝ) ^ (-60 : ℤ) ≤ (2 : ℝ) ^ (-53 : ℤ) := by
    norm_num
  linarith

theorem flattop_f32_coeff_eval_error (θ : ℝ) :
    |flattopHexF32 θ - flattopExact θ| ≤ (2 : ℝ) ^ (-24 : ℤ) := by
  have h0 := (F32Entry.sound win_flattop_a0_f32 (by decide)).2.2
  have h1 := (F32Entry.sound win_flattop_a1_f32 (by decide)).2.2
  have h2 := (F32Entry.sound win_flattop_a2_f32 (by decide)).2.2
  have h3 := (F32Entry.sound win_flattop_a3_f32 (by decide)).2.2
  have h4 := (F32Entry.sound win_flattop_a4_f32 (by decide)).2.2
  unfold flattopHexF32 flattopExact
  have hprop := cos5_coeff_err
    (a0 := (21557895 / 100000000 : ℝ)) (a1 := (41663158 / 100000000 : ℝ))
    (a2 := (277263158 / 1000000000 : ℝ)) (a3 := (83578947 / 1000000000 : ℝ))
    (a4 := (6947368 / 1000000000 : ℝ))
    (a0' := Model.toReal win_flattop_a0_f32.model)
    (a1' := Model.toReal win_flattop_a1_f32.model)
    (a2' := Model.toReal win_flattop_a2_f32.model)
    (a3' := Model.toReal win_flattop_a3_f32.model)
    (a4' := Model.toReal win_flattop_a4_f32.model) θ
  have h0' : |Model.toReal win_flattop_a0_f32.model - (21557895 / 100000000 : ℝ)| ≤ (2 : ℝ) ^ (-27 : ℤ) := by
    simpa [F32Entry.realTarget, win_flattop_a0_f32, windowEntriesF32] using h0
  have h1' : |Model.toReal win_flattop_a1_f32.model - (41663158 / 100000000 : ℝ)| ≤ (2 : ℝ) ^ (-26 : ℤ) := by
    simpa [F32Entry.realTarget, win_flattop_a1_f32, windowEntriesF32] using h1
  have h2' : |Model.toReal win_flattop_a2_f32.model - (277263158 / 1000000000 : ℝ)| ≤ (2 : ℝ) ^ (-26 : ℤ) := by
    simpa [F32Entry.realTarget, win_flattop_a2_f32, windowEntriesF32] using h2
  have h3' : |Model.toReal win_flattop_a3_f32.model - (83578947 / 1000000000 : ℝ)| ≤ (2 : ℝ) ^ (-28 : ℤ) := by
    simpa [F32Entry.realTarget, win_flattop_a3_f32, windowEntriesF32] using h3
  have h4' : |Model.toReal win_flattop_a4_f32.model - (6947368 / 1000000000 : ℝ)| ≤ (2 : ℝ) ^ (-32 : ℤ) := by
    simpa [F32Entry.realTarget, win_flattop_a4_f32, windowEntriesF32] using h4
  have hsum : (2 : ℝ) ^ (-27 : ℤ) + (2 : ℝ) ^ (-26 : ℤ) + (2 : ℝ) ^ (-26 : ℤ) +
      (2 : ℝ) ^ (-28 : ℤ) + (2 : ℝ) ^ (-32 : ℤ) ≤ (2 : ℝ) ^ (-24 : ℤ) := by norm_num
  linarith

theorem flattop_f64_coeff_eval_error (θ : ℝ) :
    |flattopHexF64 θ - flattopExact θ| ≤ (2 : ℝ) ^ (-53 : ℤ) := by
  have h0 := (F64Entry.sound win_flattop_a0_f64 (by decide)).2.2
  have h1 := (F64Entry.sound win_flattop_a1_f64 (by decide)).2.2
  have h2 := (F64Entry.sound win_flattop_a2_f64 (by decide)).2.2
  have h3 := (F64Entry.sound win_flattop_a3_f64 (by decide)).2.2
  have h4 := (F64Entry.sound win_flattop_a4_f64 (by decide)).2.2
  unfold flattopHexF64 flattopExact
  have hprop := cos5_coeff_err
    (a0 := (21557895 / 100000000 : ℝ)) (a1 := (41663158 / 100000000 : ℝ))
    (a2 := (277263158 / 1000000000 : ℝ)) (a3 := (83578947 / 1000000000 : ℝ))
    (a4 := (6947368 / 1000000000 : ℝ))
    (a0' := Model.toReal win_flattop_a0_f64.model)
    (a1' := Model.toReal win_flattop_a1_f64.model)
    (a2' := Model.toReal win_flattop_a2_f64.model)
    (a3' := Model.toReal win_flattop_a3_f64.model)
    (a4' := Model.toReal win_flattop_a4_f64.model) θ
  have h0' : |Model.toReal win_flattop_a0_f64.model - (21557895 / 100000000 : ℝ)| ≤ (2 : ℝ) ^ (-56 : ℤ) := by
    simpa [F64Entry.realTarget, win_flattop_a0_f64, windowEntriesF64] using h0
  have h1' : |Model.toReal win_flattop_a1_f64.model - (41663158 / 100000000 : ℝ)| ≤ (2 : ℝ) ^ (-55 : ℤ) := by
    simpa [F64Entry.realTarget, win_flattop_a1_f64, windowEntriesF64] using h1
  have h2' : |Model.toReal win_flattop_a2_f64.model - (277263158 / 1000000000 : ℝ)| ≤ (2 : ℝ) ^ (-55 : ℤ) := by
    simpa [F64Entry.realTarget, win_flattop_a2_f64, windowEntriesF64] using h2
  have h3' : |Model.toReal win_flattop_a3_f64.model - (83578947 / 1000000000 : ℝ)| ≤ (2 : ℝ) ^ (-57 : ℤ) := by
    simpa [F64Entry.realTarget, win_flattop_a3_f64, windowEntriesF64] using h3
  have h4' : |Model.toReal win_flattop_a4_f64.model - (6947368 / 1000000000 : ℝ)| ≤ (2 : ℝ) ^ (-61 : ℤ) := by
    simpa [F64Entry.realTarget, win_flattop_a4_f64, windowEntriesF64] using h4
  have hsum : (2 : ℝ) ^ (-56 : ℤ) + (2 : ℝ) ^ (-55 : ℤ) + (2 : ℝ) ^ (-55 : ℤ) +
      (2 : ℝ) ^ (-57 : ℤ) + (2 : ℝ) ^ (-61 : ℤ) ≤ (2 : ℝ) ^ (-53 : ℤ) := by norm_num
  linarith

theorem hamming_f32_coeff_eval_error (θ : ℝ) :
    |hammingHexF32 θ - hammingExact θ| ≤ (2 : ℝ) ^ (-24 : ℤ) := by
  have h0 := (F32Entry.sound win_hamming_a0_f32 (by decide)).2.2
  have h1 := (F32Entry.sound win_hamming_a1_f32 (by decide)).2.2
  unfold hammingHexF32 hammingExact
  have hprop := cos2_coeff_err
    (a0 := (54 / 100 : ℝ)) (a1 := (46 / 100 : ℝ))
    (a0' := Model.toReal win_hamming_a0_f32.model)
    (a1' := Model.toReal win_hamming_a1_f32.model) θ
  have h0' : |Model.toReal win_hamming_a0_f32.model - (54 / 100 : ℝ)| ≤ (2 : ℝ) ^ (-25 : ℤ) := by
    simpa [F32Entry.realTarget, win_hamming_a0_f32, windowEntriesF32] using h0
  have h1' : |Model.toReal win_hamming_a1_f32.model - (46 / 100 : ℝ)| ≤ (2 : ℝ) ^ (-26 : ℤ) := by
    simpa [F32Entry.realTarget, win_hamming_a1_f32, windowEntriesF32] using h1
  have hsum : (2 : ℝ) ^ (-25 : ℤ) + (2 : ℝ) ^ (-26 : ℤ) ≤ (2 : ℝ) ^ (-24 : ℤ) := by norm_num
  linarith

theorem hamming_f64_coeff_eval_error (θ : ℝ) :
    |hammingHexF64 θ - hammingExact θ| ≤ (2 : ℝ) ^ (-53 : ℤ) := by
  have h0 := (F64Entry.sound win_hamming_a0_f64 (by decide)).2.2
  have h1 := (F64Entry.sound win_hamming_a1_f64 (by decide)).2.2
  unfold hammingHexF64 hammingExact
  have hprop := cos2_coeff_err
    (a0 := (54 / 100 : ℝ)) (a1 := (46 / 100 : ℝ))
    (a0' := Model.toReal win_hamming_a0_f64.model)
    (a1' := Model.toReal win_hamming_a1_f64.model) θ
  have h0' : |Model.toReal win_hamming_a0_f64.model - (54 / 100 : ℝ)| ≤ (2 : ℝ) ^ (-54 : ℤ) := by
    simpa [F64Entry.realTarget, win_hamming_a0_f64, windowEntriesF64] using h0
  have h1' : |Model.toReal win_hamming_a1_f64.model - (46 / 100 : ℝ)| ≤ (2 : ℝ) ^ (-55 : ℤ) := by
    simpa [F64Entry.realTarget, win_hamming_a1_f64, windowEntriesF64] using h1
  have hsum : (2 : ℝ) ^ (-54 : ℤ) + (2 : ℝ) ^ (-55 : ℤ) ≤ (2 : ℝ) ^ (-53 : ℤ) := by norm_num
  linarith

theorem hann_f32_coeff_eval_exact (θ : ℝ) :
    hannHexF32 θ = hannExact θ := by
  unfold hannHexF32 hannExact
  have h0 : Model.toReal win_hann_a0_f32.model = (1 / 2 : ℝ) := half_f32_exact
  have h1 : Model.toReal win_hann_a1_f32.model = (1 / 2 : ℝ) := half_f32_exact
  rw [h0, h1]

theorem hann_f64_coeff_eval_exact (θ : ℝ) :
    hannHexF64 θ = hannExact θ := by
  unfold hannHexF64 hannExact
  have h0 : Model.toReal win_hann_a0_f64.model = (1 / 2 : ℝ) := half_f64_exact
  have h1 : Model.toReal win_hann_a1_f64.model = (1 / 2 : ℝ) := half_f64_exact
  rw [h0, h1]

theorem kaiserBessel_f32_coeff_eval_error (θ : ℝ) :
    |kaiserBesselHexF32 θ - kaiserBesselExact θ| ≤ (2 : ℝ) ^ (-24 : ℤ) := by
  have h0 := (F32Entry.sound win_kaiser_bessel_a0_f32 (by decide)).2.2
  have h1 := (F32Entry.sound win_kaiser_bessel_a1_f32 (by decide)).2.2
  have h2 := (F32Entry.sound win_kaiser_bessel_a2_f32 (by decide)).2.2
  have h3 := (F32Entry.sound win_kaiser_bessel_a3_f32 (by decide)).2.2
  unfold kaiserBesselHexF32 kaiserBesselExact
  have hprop := cos4_coeff_err
    (a0 := (402 / 1000 : ℝ)) (a1 := (498 / 1000 : ℝ))
    (a2 := (98 / 1000 : ℝ)) (a3 := (1 / 1000 : ℝ))
    (a0' := Model.toReal win_kaiser_bessel_a0_f32.model)
    (a1' := Model.toReal win_kaiser_bessel_a1_f32.model)
    (a2' := Model.toReal win_kaiser_bessel_a2_f32.model)
    (a3' := Model.toReal win_kaiser_bessel_a3_f32.model) θ
  have h0' : |Model.toReal win_kaiser_bessel_a0_f32.model - (402 / 1000 : ℝ)| ≤ (2 : ℝ) ^ (-26 : ℤ) := by
    simpa [F32Entry.realTarget, win_kaiser_bessel_a0_f32, windowEntriesF32] using h0
  have h1' : |Model.toReal win_kaiser_bessel_a1_f32.model - (498 / 1000 : ℝ)| ≤ (2 : ℝ) ^ (-26 : ℤ) := by
    simpa [F32Entry.realTarget, win_kaiser_bessel_a1_f32, windowEntriesF32] using h1
  have h2' : |Model.toReal win_kaiser_bessel_a2_f32.model - (98 / 1000 : ℝ)| ≤ (2 : ℝ) ^ (-28 : ℤ) := by
    simpa [F32Entry.realTarget, win_kaiser_bessel_a2_f32, windowEntriesF32] using h2
  have h3' : |Model.toReal win_kaiser_bessel_a3_f32.model - (1 / 1000 : ℝ)| ≤ (2 : ℝ) ^ (-34 : ℤ) := by
    simpa [F32Entry.realTarget, win_kaiser_bessel_a3_f32, windowEntriesF32] using h3
  have hsum : (2 : ℝ) ^ (-26 : ℤ) + (2 : ℝ) ^ (-26 : ℤ) + (2 : ℝ) ^ (-28 : ℤ) + (2 : ℝ) ^ (-34 : ℤ) ≤ (2 : ℝ) ^ (-24 : ℤ) := by
    norm_num
  linarith

theorem kaiserBessel_f64_coeff_eval_error (θ : ℝ) :
    |kaiserBesselHexF64 θ - kaiserBesselExact θ| ≤ (2 : ℝ) ^ (-53 : ℤ) := by
  have h0 := (F64Entry.sound win_kaiser_bessel_a0_f64 (by decide)).2.2
  have h1 := (F64Entry.sound win_kaiser_bessel_a1_f64 (by decide)).2.2
  have h2 := (F64Entry.sound win_kaiser_bessel_a2_f64 (by decide)).2.2
  have h3 := (F64Entry.sound win_kaiser_bessel_a3_f64 (by decide)).2.2
  unfold kaiserBesselHexF64 kaiserBesselExact
  have hprop := cos4_coeff_err
    (a0 := (402 / 1000 : ℝ)) (a1 := (498 / 1000 : ℝ))
    (a2 := (98 / 1000 : ℝ)) (a3 := (1 / 1000 : ℝ))
    (a0' := Model.toReal win_kaiser_bessel_a0_f64.model)
    (a1' := Model.toReal win_kaiser_bessel_a1_f64.model)
    (a2' := Model.toReal win_kaiser_bessel_a2_f64.model)
    (a3' := Model.toReal win_kaiser_bessel_a3_f64.model) θ
  have h0' : |Model.toReal win_kaiser_bessel_a0_f64.model - (402 / 1000 : ℝ)| ≤ (2 : ℝ) ^ (-55 : ℤ) := by
    simpa [F64Entry.realTarget, win_kaiser_bessel_a0_f64, windowEntriesF64] using h0
  have h1' : |Model.toReal win_kaiser_bessel_a1_f64.model - (498 / 1000 : ℝ)| ≤ (2 : ℝ) ^ (-55 : ℤ) := by
    simpa [F64Entry.realTarget, win_kaiser_bessel_a1_f64, windowEntriesF64] using h1
  have h2' : |Model.toReal win_kaiser_bessel_a2_f64.model - (98 / 1000 : ℝ)| ≤ (2 : ℝ) ^ (-57 : ℤ) := by
    simpa [F64Entry.realTarget, win_kaiser_bessel_a2_f64, windowEntriesF64] using h2
  have h3' : |Model.toReal win_kaiser_bessel_a3_f64.model - (1 / 1000 : ℝ)| ≤ (2 : ℝ) ^ (-63 : ℤ) := by
    simpa [F64Entry.realTarget, win_kaiser_bessel_a3_f64, windowEntriesF64] using h3
  have hsum : (2 : ℝ) ^ (-55 : ℤ) + (2 : ℝ) ^ (-55 : ℤ) + (2 : ℝ) ^ (-57 : ℤ) + (2 : ℝ) ^ (-63 : ℤ) ≤ (2 : ℝ) ^ (-53 : ℤ) := by
    norm_num
  linarith

theorem nuttall_f32_coeff_eval_error (θ : ℝ) :
    |nuttallHexF32 θ - nuttallExact θ| ≤ (2 : ℝ) ^ (-24 : ℤ) := by
  have h0 := (F32Entry.sound win_nuttall_a0_f32 (by decide)).2.2
  have h1 := (F32Entry.sound win_nuttall_a1_f32 (by decide)).2.2
  have h2 := (F32Entry.sound win_nuttall_a2_f32 (by decide)).2.2
  have h3 := (F32Entry.sound win_nuttall_a3_f32 (by decide)).2.2
  unfold nuttallHexF32 nuttallExact
  have hprop := cos4_coeff_err
    (a0 := (3635819 / 10000000 : ℝ)) (a1 := (4891775 / 10000000 : ℝ))
    (a2 := (1365995 / 10000000 : ℝ)) (a3 := (106411 / 10000000 : ℝ))
    (a0' := Model.toReal win_nuttall_a0_f32.model)
    (a1' := Model.toReal win_nuttall_a1_f32.model)
    (a2' := Model.toReal win_nuttall_a2_f32.model)
    (a3' := Model.toReal win_nuttall_a3_f32.model) θ
  have h0' : |Model.toReal win_nuttall_a0_f32.model - (3635819 / 10000000 : ℝ)| ≤ (2 : ℝ) ^ (-26 : ℤ) := by
    simpa [F32Entry.realTarget, win_nuttall_a0_f32, windowEntriesF32] using h0
  have h1' : |Model.toReal win_nuttall_a1_f32.model - (4891775 / 10000000 : ℝ)| ≤ (2 : ℝ) ^ (-26 : ℤ) := by
    simpa [F32Entry.realTarget, win_nuttall_a1_f32, windowEntriesF32] using h1
  have h2' : |Model.toReal win_nuttall_a2_f32.model - (1365995 / 10000000 : ℝ)| ≤ (2 : ℝ) ^ (-27 : ℤ) := by
    simpa [F32Entry.realTarget, win_nuttall_a2_f32, windowEntriesF32] using h2
  have h3' : |Model.toReal win_nuttall_a3_f32.model - (106411 / 10000000 : ℝ)| ≤ (2 : ℝ) ^ (-31 : ℤ) := by
    simpa [F32Entry.realTarget, win_nuttall_a3_f32, windowEntriesF32] using h3
  have hsum : (2 : ℝ) ^ (-26 : ℤ) + (2 : ℝ) ^ (-26 : ℤ) + (2 : ℝ) ^ (-27 : ℤ) + (2 : ℝ) ^ (-31 : ℤ) ≤ (2 : ℝ) ^ (-24 : ℤ) := by
    norm_num
  linarith

theorem nuttall_f64_coeff_eval_error (θ : ℝ) :
    |nuttallHexF64 θ - nuttallExact θ| ≤ (2 : ℝ) ^ (-53 : ℤ) := by
  have h0 := (F64Entry.sound win_nuttall_a0_f64 (by decide)).2.2
  have h1 := (F64Entry.sound win_nuttall_a1_f64 (by decide)).2.2
  have h2 := (F64Entry.sound win_nuttall_a2_f64 (by decide)).2.2
  have h3 := (F64Entry.sound win_nuttall_a3_f64 (by decide)).2.2
  unfold nuttallHexF64 nuttallExact
  have hprop := cos4_coeff_err
    (a0 := (3635819 / 10000000 : ℝ)) (a1 := (4891775 / 10000000 : ℝ))
    (a2 := (1365995 / 10000000 : ℝ)) (a3 := (106411 / 10000000 : ℝ))
    (a0' := Model.toReal win_nuttall_a0_f64.model)
    (a1' := Model.toReal win_nuttall_a1_f64.model)
    (a2' := Model.toReal win_nuttall_a2_f64.model)
    (a3' := Model.toReal win_nuttall_a3_f64.model) θ
  have h0' : |Model.toReal win_nuttall_a0_f64.model - (3635819 / 10000000 : ℝ)| ≤ (2 : ℝ) ^ (-55 : ℤ) := by
    simpa [F64Entry.realTarget, win_nuttall_a0_f64, windowEntriesF64] using h0
  have h1' : |Model.toReal win_nuttall_a1_f64.model - (4891775 / 10000000 : ℝ)| ≤ (2 : ℝ) ^ (-55 : ℤ) := by
    simpa [F64Entry.realTarget, win_nuttall_a1_f64, windowEntriesF64] using h1
  have h2' : |Model.toReal win_nuttall_a2_f64.model - (1365995 / 10000000 : ℝ)| ≤ (2 : ℝ) ^ (-56 : ℤ) := by
    simpa [F64Entry.realTarget, win_nuttall_a2_f64, windowEntriesF64] using h2
  have h3' : |Model.toReal win_nuttall_a3_f64.model - (106411 / 10000000 : ℝ)| ≤ (2 : ℝ) ^ (-60 : ℤ) := by
    simpa [F64Entry.realTarget, win_nuttall_a3_f64, windowEntriesF64] using h3
  have hsum : (2 : ℝ) ^ (-55 : ℤ) + (2 : ℝ) ^ (-55 : ℤ) + (2 : ℝ) ^ (-56 : ℤ) + (2 : ℝ) ^ (-60 : ℤ) ≤ (2 : ℝ) ^ (-53 : ℤ) := by
    norm_num
  linarith

end FlacLean.HexConstants

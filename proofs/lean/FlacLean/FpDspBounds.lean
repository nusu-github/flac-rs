import FloatLib.Floats.Formats.BinaryInterchange.Analysis.StandardModel
import FloatLib.Floats.Formats.BinaryInterchange.Analysis.HalfUlp
import FloatLib.Floats.Formats.BinaryInterchange.Configured.Real
import FloatLib.Floats.Formats.BinaryInterchange.Configured.Instances
import FloatLib.Floats.Formats.BinaryInterchange.Configured.NativeDispatch
import FloatLib.Floats.Formats.BinaryInterchange.Configured.MixedError
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Floating-Point DSP Finiteness, Roundoff & Energy Scaling Bounds (`FlacLean.FpDspBounds`)

Option R1 §4 Contract #6 formal verification across all three FLAC / ReplayGain
floating-point DSP domains using `FloatLib v4.3.0` (`Binary32` & `Binary64`) and `Mathlib`:

1. **Domain A — FLAC Windowed Signal Multiply & Explicit-FMA Autocorrelation (`Binary32` & `Binary64`)**:
   Concrete finiteness (`isFinite = true`, derived from input bounds rather than assumed),
   `halfUlpAt` & `MixedError` unit bounds, real $\ell_2$/Cauchy-Schwarz energy scaling
   (`|autoc(lag)| ≤ autoc(0)`), and an O(1)-size inductive explicit-FMA fold theorem
   instantiated for arbitrary FLAC block sizes `N ≤ 65535` (proving `Binary64` relative
   error `< 2^-36 < 10^-5` on `autoc[0]`, meeting `SPECS.md` §6).
2. **Domain B — ReplayGain 1.0 Butterworth HPF Biquad & 10th-Order Yule-Walker IIR (`Binary64`)**:
   Concrete `Binary64` finiteness and rigorous per-step roundoff bounds for the 2nd-order
   Butterworth HPF biquad (`biquadStepF64`), arbitrary-order Direct Form I FMA step
   (`iirDf1StepF64`, instantiated at `order = 10` for all 13 ReplayGain Yule-Walker tables),
   and upstream C's unfused direct-form step (`iirUnfusedStepF64`).
3. **Domain C — ReplayGain Synthesis Gain-Scaling & 6 dB `tanh` Hard Limiter**:
   Concrete `Binary32`/`Binary64` gain-scaling and output-scaling finiteness + roundoff bounds,
   and exact real-analysis properties of the 6 dB `tanh` hard limiter
   (`|hardLimiter x| < 1`, linear pass-through on `[-0.5, 0.5]`, odd symmetry,
   monotonicity, and continuity).
-/

namespace FlacLean.FpDspBounds

open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats

/-! ## Section 1: IEEE-754 Format Constants, Lifted `isFinite` Helpers & Bernoulli Bound -/

theorem posMaxFinite_binary32_eq :
    Model.toReal (Model.posMaxFinite FloatFormat.binary32) =
      (2 - (2 : ℝ) ^ (-23 : ℤ)) * (2 : ℝ) ^ (127 : ℤ) := by
  rw [Model.toReal_posMaxFinite_ieee FloatFormat.binary32 (by decide)]
  rw [Model.bpow, FloatLib.Floats.Formats.Flocq.bpow_binaryRadix]
  rw [show FloatFormat.ieeeMaxNormalExponent FloatFormat.binary32 = 127 by decide]
  rw [show FloatFormat.binary32.fracWidth = 23 by decide]
  rw [show Model.pow2 (23 + 1) - 1 = 2 ^ 24 - 1 by decide]
  rw [show Int.ofNat 127 - Int.ofNat 23 = (104 : ℤ) by decide]
  rw [show (127 : ℤ) = (23 : ℤ) + (104 : ℤ) by decide, zpow_add₀ (by norm_num)]
  have h1 : ((2 ^ 24 - 1 : ℕ) : ℝ) = (2 - (2 : ℝ) ^ (-23 : ℤ)) * (2 : ℝ) ^ (23 : ℤ) := by
    norm_num
  rw [h1]; ring

theorem posMaxFinite_binary64_eq :
    Model.toReal (Model.posMaxFinite FloatFormat.binary64) =
      (2 - (2 : ℝ) ^ (-52 : ℤ)) * (2 : ℝ) ^ (1023 : ℤ) := by
  rw [Model.toReal_posMaxFinite_ieee FloatFormat.binary64 (by decide)]
  rw [Model.bpow, FloatLib.Floats.Formats.Flocq.bpow_binaryRadix]
  rw [show FloatFormat.ieeeMaxNormalExponent FloatFormat.binary64 = 1023 by decide]
  rw [show FloatFormat.binary64.fracWidth = 52 by decide]
  rw [show Model.pow2 (52 + 1) - 1 = 2 ^ 53 - 1 by decide]
  rw [show Int.ofNat 1023 - Int.ofNat 52 = (971 : ℤ) by decide]
  rw [show (1023 : ℤ) = (52 : ℤ) + (971 : ℤ) by decide, zpow_add₀ (by norm_num)]
  have h1 : ((2 ^ 53 - 1 : ℕ) : ℝ) = (2 - (2 : ℝ) ^ (-52 : ℤ)) * (2 : ℝ) ^ (52 : ℤ) := by
    norm_num
  rw [h1]; ring

theorem two_pow_127_le_posMaxFinite_binary32 :
    (2 : ℝ) ^ (127 : ℕ) ≤ Model.toReal (Model.posMaxFinite FloatFormat.binary32) := by
  rw [posMaxFinite_binary32_eq, ← zpow_natCast]
  have h1 : (1 : ℝ) ≤ 2 - (2 : ℝ) ^ (-23 : ℤ) := by norm_num
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (127 : ℤ) := by positivity
  exact le_mul_of_one_le_left h2 h1

theorem two_pow_1023_le_posMaxFinite_binary64 :
    (2 : ℝ) ^ (1023 : ℕ) ≤ Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
  rw [posMaxFinite_binary64_eq, ← zpow_natCast]
  have h1 : (1 : ℝ) ≤ 2 - (2 : ℝ) ^ (-52 : ℤ) := by norm_num
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (1023 : ℤ) := by positivity
  exact le_mul_of_one_le_left h2 h1

theorem unitRoundoff_binary32_eq :
    Model.unitRoundoffAt FloatFormat.binary32 = (2 : ℝ) ^ (-24 : ℤ) := by
  rw [Model.unitRoundoffAt_eq]
  rw [show FloatFormat.binary32.fracWidth = 23 by decide]
  norm_num

theorem unitRoundoff_binary64_eq :
    Model.unitRoundoffAt FloatFormat.binary64 = (2 : ℝ) ^ (-53 : ℤ) := by
  rw [Model.unitRoundoffAt_eq]
  rw [show FloatFormat.binary64.fracWidth = 52 by decide]
  norm_num

theorem underflowError_binary32_eq :
    Model.underflowErrorAt FloatFormat.binary32 = (2 : ℝ) ^ (-150 : ℤ) := by
  rw [Model.underflowErrorAt_eq]
  rw [show FloatFormat.binary32.minSubnormalExponent - 1 = (-150 : ℤ) by decide]

theorem underflowError_binary64_eq :
    Model.underflowErrorAt FloatFormat.binary64 = (2 : ℝ) ^ (-1075 : ℤ) := by
  rw [Model.underflowErrorAt_eq]
  rw [show FloatFormat.binary64.minSubnormalExponent - 1 = (-1075 : ℤ) by decide]

theorem binary32_isFinite_add {a b : Binary32}
    (ha : ExecFloat.Binary.isFinite a = true)
    (hb : ExecFloat.Binary.isFinite b = true)
    (hbound : |a.toReal| + |b.toReal| ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary32)) :
    ExecFloat.Binary.isFinite (a + b) = true := by
  unfold ExecFloat.Binary.isFinite ExecFloat.Binary.toReal at *
  rw [ExecFloat.Binary.toModel_hAdd]
  exact Model.isFinite_add_of_abs_add_le_posMaxFinite _ _ (by decide) ha hb hbound

theorem binary32_isFinite_sub {a b : Binary32}
    (ha : ExecFloat.Binary.isFinite a = true)
    (hb : ExecFloat.Binary.isFinite b = true)
    (hbound : |a.toReal| + |b.toReal| ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary32)) :
    ExecFloat.Binary.isFinite (a - b) = true := by
  unfold ExecFloat.Binary.isFinite ExecFloat.Binary.toReal at *
  rw [ExecFloat.Binary.toModel_hSub]
  exact Model.isFinite_sub_of_abs_add_le_posMaxFinite _ _ (by decide) ha hb hbound

theorem binary32_isFinite_mul {a b : Binary32}
    (ha : ExecFloat.Binary.isFinite a = true)
    (hb : ExecFloat.Binary.isFinite b = true)
    (hbound : |a.toReal| * |b.toReal| ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary32)) :
    ExecFloat.Binary.isFinite (a * b) = true := by
  unfold ExecFloat.Binary.isFinite ExecFloat.Binary.toReal at *
  rw [ExecFloat.Binary.toModel_hMul]
  exact Model.isFinite_mul_of_abs_mul_le_posMaxFinite _ _ (by decide) ha hb hbound

theorem binary32_isFinite_fma {a b c : Binary32}
    (ha : ExecFloat.Binary.isFinite a = true)
    (hb : ExecFloat.Binary.isFinite b = true)
    (hc : ExecFloat.Binary.isFinite c = true)
    (hbound : |a.toReal| * |b.toReal| + |c.toReal| ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary32)) :
    ExecFloat.Binary.isFinite (a.fma b c) = true := by
  unfold ExecFloat.Binary.isFinite ExecFloat.Binary.toReal at *
  rw [ExecFloat.Binary.toModel_fma]
  exact Model.isFinite_fma_of_abs_mul_add_le_posMaxFinite _ _ _ (by decide) ha hb hc hbound

theorem binary64_isFinite_add {a b : Binary64}
    (ha : ExecFloat.Binary.isFinite a = true)
    (hb : ExecFloat.Binary.isFinite b = true)
    (hbound : |a.toReal| + |b.toReal| ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary64)) :
    ExecFloat.Binary.isFinite (a + b) = true := by
  unfold ExecFloat.Binary.isFinite ExecFloat.Binary.toReal at *
  rw [ExecFloat.Binary.toModel_hAdd]
  exact Model.isFinite_add_of_abs_add_le_posMaxFinite _ _ (by decide) ha hb hbound

theorem binary64_isFinite_sub {a b : Binary64}
    (ha : ExecFloat.Binary.isFinite a = true)
    (hb : ExecFloat.Binary.isFinite b = true)
    (hbound : |a.toReal| + |b.toReal| ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary64)) :
    ExecFloat.Binary.isFinite (a - b) = true := by
  unfold ExecFloat.Binary.isFinite ExecFloat.Binary.toReal at *
  rw [ExecFloat.Binary.toModel_hSub]
  exact Model.isFinite_sub_of_abs_add_le_posMaxFinite _ _ (by decide) ha hb hbound

theorem binary64_isFinite_mul {a b : Binary64}
    (ha : ExecFloat.Binary.isFinite a = true)
    (hb : ExecFloat.Binary.isFinite b = true)
    (hbound : |a.toReal| * |b.toReal| ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary64)) :
    ExecFloat.Binary.isFinite (a * b) = true := by
  unfold ExecFloat.Binary.isFinite ExecFloat.Binary.toReal at *
  rw [ExecFloat.Binary.toModel_hMul]
  exact Model.isFinite_mul_of_abs_mul_le_posMaxFinite _ _ (by decide) ha hb hbound

theorem binary64_isFinite_fma {a b c : Binary64}
    (ha : ExecFloat.Binary.isFinite a = true)
    (hb : ExecFloat.Binary.isFinite b = true)
    (hc : ExecFloat.Binary.isFinite c = true)
    (hbound : |a.toReal| * |b.toReal| + |c.toReal| ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary64)) :
    ExecFloat.Binary.isFinite (a.fma b c) = true := by
  unfold ExecFloat.Binary.isFinite ExecFloat.Binary.toReal at *
  rw [ExecFloat.Binary.toModel_fma]
  exact Model.isFinite_fma_of_abs_mul_add_le_posMaxFinite _ _ _ (by decide) ha hb hc hbound

theorem binary64_toReal_neg (a : Binary64) (ha : ExecFloat.Binary.isFinite a = true) :
    (-a).toReal = -a.toReal := by
  unfold ExecFloat.Binary.toReal ExecFloat.Binary.isFinite at *
  rw [ExecFloat.Binary.toModel_neg, Model.toReal_neg _ ha]

theorem binary64_toReal_zero_sub (a : Binary64)
    (ha : ExecFloat.Binary.isFinite a = true)
    (hbound : |a.toReal| ≤ Model.toReal (Model.posMaxFinite FloatFormat.binary64)) :
    ExecFloat.Binary.isFinite ((0 : Binary64) - a) = true ∧
    ((0 : Binary64) - a).toReal = -a.toReal := by
  have hfin : ExecFloat.Binary.isFinite ((0 : Binary64) - a) = true := by
    apply binary64_isFinite_sub (by simp) ha
    simpa [ExecFloat.Binary.toReal_zero] using hbound
  refine ⟨hfin, ?_⟩
  have hsub : ((0 : Binary64) - a).toReal = Model.roundAt FloatFormat.binary64 ((0 : Binary64).toReal - a.toReal) :=
    ExecFloat.Binary.toReal_sub_eq_roundAt hfin
  rw [ExecFloat.Binary.toReal_zero, zero_sub] at hsub
  have hneg_fin : Model.isFinite (Model.neg (ExecFloat.Binary.toModel a)) = true := by
    simpa [ExecFloat.Binary.isFinite] using ha
  have hneg_real : Model.toReal (Model.neg (ExecFloat.Binary.toModel a)) = -a.toReal := by
    unfold ExecFloat.Binary.toReal
    exact Model.toReal_neg _ ha
  have hround : Model.roundAt FloatFormat.binary64 (-a.toReal) = -a.toReal := by
    rw [← hneg_real]
    exact Model.roundAt_toReal_eq (Model.neg (ExecFloat.Binary.toModel a)) hneg_fin
  rw [hsub, hround]

/-- Higham's gamma-bound inequality `(1 + u)^n ≤ 1 + 2 * n * u` whenever `0 ≤ u` and `n * u ≤ 1/2`. -/
theorem one_add_pow_le_one_add_two_mul {u : ℝ} (hu : 0 ≤ u) :
    ∀ n : ℕ, (n : ℝ) * u ≤ 1 / 2 → (1 + u) ^ n ≤ 1 + 2 * (n : ℝ) * u
  | 0, _ => by norm_num
  | n + 1, hn => by
      have hn' : (n : ℝ) * u ≤ 1 / 2 := by
        have : (n : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_succ n
        nlinarith
      have ih := one_add_pow_le_one_add_two_mul hu n hn'
      have h1u : 0 ≤ 1 + u := by linarith
      have hstep : (1 + u) ^ (n + 1) ≤ (1 + 2 * (n : ℝ) * u) * (1 + u) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right ih h1u
      have hquad : (1 + 2 * (n : ℝ) * u) * (1 + u) ≤ 1 + 2 * ((n + 1 : ℕ) : ℝ) * u := by
        push_cast
        have hnu : 2 * ((n : ℝ) * u) * u ≤ u := by nlinarith
        linarith
      exact le_trans hstep hquad

/-! ## Section 2: Domain A — FLAC Windowed Multiply & Explicit-FMA Autocorrelation -/

/-- Windowed signal multiply `w * s` in `Binary32` (`apply_window_f32` / `window_mul_f32.g`):
covers all 17 FLAC windows including `flattop` (`|w| ≤ 1.000000003 ≤ 101/100`) and all
4..32-bit PCM / 33-bit stereo-side inputs (`|s| ≤ 2^32`). -/
theorem window_mul_binary32_spec {w s : Binary32}
    (hw : ExecFloat.Binary.isFinite w = true)
    (hs : ExecFloat.Binary.isFinite s = true)
    (hw_bnd : |w.toReal| ≤ (101 / 100 : ℝ))
    (hs_bnd : |s.toReal| ≤ (2 : ℝ) ^ (32 : ℕ)) :
    ExecFloat.Binary.isFinite (w * s) = true ∧
    |(w * s).toReal - w.toReal * s.toReal| ≤
      Model.halfUlpAt FloatFormat.binary32 (w.toReal * s.toReal) ∧
    FloatLib.Numerics.MixedError (w * s).toReal (w.toReal * s.toReal)
      (Model.unitRoundoffAt FloatFormat.binary32)
      (Model.underflowErrorAt FloatFormat.binary32) := by
  have hfin : ExecFloat.Binary.isFinite (w * s) = true := by
    apply binary32_isFinite_mul hw hs
    have hmul : |w.toReal| * |s.toReal| ≤ (101 / 100 : ℝ) * (2 : ℝ) ^ (32 : ℕ) :=
      mul_le_mul hw_bnd hs_bnd (abs_nonneg _) (by norm_num)
    have hmax : (101 / 100 : ℝ) * (2 : ℝ) ^ (32 : ℕ) ≤ (2 : ℝ) ^ (127 : ℕ) := by norm_num
    exact le_trans hmul (le_trans hmax two_pow_127_le_posMaxFinite_binary32)
  refine ⟨hfin, ExecFloat.Binary.abs_toReal_mul_sub_le hfin, ?_⟩
  exact ExecFloat.Binary.mixedError_toReal_of_eq_roundAt
    (ExecFloat.Binary.toReal_mul_eq_roundAt hfin)

/-- Windowed signal multiply `w * s` in `Binary64` (`apply_window_f64`). -/
theorem window_mul_binary64_spec {w s : Binary64}
    (hw : ExecFloat.Binary.isFinite w = true)
    (hs : ExecFloat.Binary.isFinite s = true)
    (hw_bnd : |w.toReal| ≤ (101 / 100 : ℝ))
    (hs_bnd : |s.toReal| ≤ (2 : ℝ) ^ (32 : ℕ)) :
    ExecFloat.Binary.isFinite (w * s) = true ∧
    |(w * s).toReal - w.toReal * s.toReal| ≤
      Model.halfUlpAt FloatFormat.binary64 (w.toReal * s.toReal) ∧
    FloatLib.Numerics.MixedError (w * s).toReal (w.toReal * s.toReal)
      (Model.unitRoundoffAt FloatFormat.binary64)
      (Model.underflowErrorAt FloatFormat.binary64) := by
  have hfin : ExecFloat.Binary.isFinite (w * s) = true := by
    apply binary64_isFinite_mul hw hs
    have hmul : |w.toReal| * |s.toReal| ≤ (101 / 100 : ℝ) * (2 : ℝ) ^ (32 : ℕ) :=
      mul_le_mul hw_bnd hs_bnd (abs_nonneg _) (by norm_num)
    have hpow : (2 : ℝ) ^ (34 : ℕ) ≤ (2 : ℝ) ^ (1023 : ℕ) :=
      pow_le_pow_right₀ (by norm_num) (by decide)
    have h1 : (101 / 100 : ℝ) * (2 : ℝ) ^ (32 : ℕ) ≤ (2 : ℝ) ^ (34 : ℕ) := by norm_num
    exact le_trans hmul (le_trans h1 (le_trans hpow two_pow_1023_le_posMaxFinite_binary64))
  refine ⟨hfin, ExecFloat.Binary.abs_toReal_mul_sub_le hfin, ?_⟩
  exact ExecFloat.Binary.mixedError_toReal_of_eq_roundAt
    (ExecFloat.Binary.toReal_mul_eq_roundAt hfin)

/-- Single explicit-FMA autocorrelation step `a.fma b acc` in `Binary32`
(`autocorrelate_f32` / `autocorr_fma_f32.g`). -/
theorem autocorr_fma_step_binary32_spec {a b acc : Binary32}
    (ha : ExecFloat.Binary.isFinite a = true)
    (hb : ExecFloat.Binary.isFinite b = true)
    (hacc : ExecFloat.Binary.isFinite acc = true)
    (ha_bnd : |a.toReal| ≤ (2 : ℝ) ^ (32 : ℕ))
    (hb_bnd : |b.toReal| ≤ (2 : ℝ) ^ (32 : ℕ))
    (hacc_bnd : |acc.toReal| ≤ (2 : ℝ) ^ (80 : ℕ)) :
    ExecFloat.Binary.isFinite (a.fma b acc) = true ∧
    |(a.fma b acc).toReal - (a.toReal * b.toReal + acc.toReal)| ≤
      Model.halfUlpAt FloatFormat.binary32 (a.toReal * b.toReal + acc.toReal) ∧
    FloatLib.Numerics.MixedError (a.fma b acc).toReal (a.toReal * b.toReal + acc.toReal)
      (Model.unitRoundoffAt FloatFormat.binary32)
      (Model.underflowErrorAt FloatFormat.binary32) := by
  have hfin : ExecFloat.Binary.isFinite (a.fma b acc) = true := by
    apply binary32_isFinite_fma ha hb hacc
    have hmul : |a.toReal| * |b.toReal| ≤ (2 : ℝ) ^ (32 : ℕ) * (2 : ℝ) ^ (32 : ℕ) :=
      mul_le_mul ha_bnd hb_bnd (abs_nonneg _) (by positivity)
    have hsum : (2 : ℝ) ^ (32 : ℕ) * (2 : ℝ) ^ (32 : ℕ) + (2 : ℝ) ^ (80 : ℕ) ≤ (2 : ℝ) ^ (127 : ℕ) := by
      norm_num
    exact le_trans (add_le_add hmul hacc_bnd) (le_trans hsum two_pow_127_le_posMaxFinite_binary32)
  refine ⟨hfin, ExecFloat.Binary.abs_toReal_fma_sub_le hfin, ?_⟩
  exact ExecFloat.Binary.mixedError_toReal_of_eq_roundAt
    (ExecFloat.Binary.toReal_fma_eq_roundAt hfin)

/-- Single explicit-FMA autocorrelation step `a.fma b acc` in `Binary64`
(`autocorrelate_f64` / `autocorrelate_f32_to_f64`). -/
theorem autocorr_fma_step_binary64_spec {a b acc : Binary64}
    (ha : ExecFloat.Binary.isFinite a = true)
    (hb : ExecFloat.Binary.isFinite b = true)
    (hacc : ExecFloat.Binary.isFinite acc = true)
    (ha_bnd : |a.toReal| ≤ (2 : ℝ) ^ (32 : ℕ))
    (hb_bnd : |b.toReal| ≤ (2 : ℝ) ^ (32 : ℕ))
    (hacc_bnd : |acc.toReal| ≤ (2 : ℝ) ^ (80 : ℕ)) :
    ExecFloat.Binary.isFinite (a.fma b acc) = true ∧
    |(a.fma b acc).toReal - (a.toReal * b.toReal + acc.toReal)| ≤
      Model.halfUlpAt FloatFormat.binary64 (a.toReal * b.toReal + acc.toReal) ∧
    FloatLib.Numerics.MixedError (a.fma b acc).toReal (a.toReal * b.toReal + acc.toReal)
      (Model.unitRoundoffAt FloatFormat.binary64)
      (Model.underflowErrorAt FloatFormat.binary64) := by
  have hfin : ExecFloat.Binary.isFinite (a.fma b acc) = true := by
    apply binary64_isFinite_fma ha hb hacc
    have hmul : |a.toReal| * |b.toReal| ≤ (2 : ℝ) ^ (32 : ℕ) * (2 : ℝ) ^ (32 : ℕ) :=
      mul_le_mul ha_bnd hb_bnd (abs_nonneg _) (by positivity)
    have hsum : (2 : ℝ) ^ (32 : ℕ) * (2 : ℝ) ^ (32 : ℕ) + (2 : ℝ) ^ (80 : ℕ) ≤ (2 : ℝ) ^ (81 : ℕ) := by
      norm_num
    have hpow : (2 : ℝ) ^ (81 : ℕ) ≤ (2 : ℝ) ^ (1023 : ℕ) :=
      pow_le_pow_right₀ (by norm_num) (by decide)
    exact le_trans (add_le_add hmul hacc_bnd) (le_trans hsum (le_trans hpow two_pow_1023_le_posMaxFinite_binary64))
  refine ⟨hfin, ExecFloat.Binary.abs_toReal_fma_sub_le hfin, ?_⟩
  exact ExecFloat.Binary.mixedError_toReal_of_eq_roundAt
    (ExecFloat.Binary.toReal_fma_eq_roundAt hfin)

/-! ### Real $\ell_2$ / Cauchy-Schwarz Autocorrelation Energy Bounds (O(1) Proof Size) -/

theorem cauchy_schwarz_dot_le {m : ℕ} (x y : Fin m → ℝ) :
    |∑ i : Fin m, x i * y i| ≤
      Real.sqrt (∑ i : Fin m, (x i) ^ 2) * Real.sqrt (∑ i : Fin m, (y i) ^ 2) := by
  have hcs : (∑ i : Fin m, x i * y i) ^ 2 ≤
      (∑ i : Fin m, (x i) ^ 2) * (∑ i : Fin m, (y i) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have hx : 0 ≤ ∑ i : Fin m, (x i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
  have hy : 0 ≤ ∑ i : Fin m, (y i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (y i))
  calc
    |∑ i : Fin m, x i * y i| = Real.sqrt ((∑ i : Fin m, x i * y i) ^ 2) :=
      (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((∑ i : Fin m, (x i) ^ 2) * (∑ i : Fin m, (y i) ^ 2)) :=
      Real.sqrt_le_sqrt hcs
    _ = Real.sqrt (∑ i : Fin m, (x i) ^ 2) * Real.sqrt (∑ i : Fin m, (y i) ^ 2) :=
      Real.sqrt_mul hx _

/-- For any signal length `N` and any lag `lag ≤ N`, the sum of absolute lagged products
is bounded by the zero-lag signal energy `autoc(0) = ∑ x_i^2`. -/
theorem autocorr_lag_abs_sum_le_energy {N : ℕ} (x : Fin N → ℝ) (lag : ℕ) (hlag : lag ≤ N) :
    ∑ i : Fin (N - lag), |x ⟨i.val + lag, by omega⟩ * x ⟨i.val, by omega⟩| ≤
      ∑ i : Fin N, (x i) ^ 2 := by
  let f : Fin (N - lag) → ℝ := fun i => |x ⟨i.val + lag, by omega⟩|
  let g : Fin (N - lag) → ℝ := fun i => |x ⟨i.val, by omega⟩|
  have h1 : ∑ i : Fin (N - lag), |x ⟨i.val + lag, by omega⟩ * x ⟨i.val, by omega⟩| =
      ∑ i : Fin (N - lag), f i * g i := by
    apply Finset.sum_congr rfl
    intro i _
    exact abs_mul _ _
  have hnn : 0 ≤ ∑ i : Fin (N - lag), f i * g i :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hcs := cauchy_schwarz_dot_le f g
  rw [abs_of_nonneg hnn] at hcs
  let embShift : Fin (N - lag) ↪ Fin N :=
    ⟨fun i => ⟨i.val + lag, by omega⟩, fun a b h => Fin.ext (by simp only [Fin.mk.injEq] at h; omega)⟩
  let embBase : Fin (N - lag) ↪ Fin N :=
    ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by simp only [Fin.mk.injEq] at h; exact h)⟩
  have hf_le : ∑ i : Fin (N - lag), (f i) ^ 2 ≤ ∑ i : Fin N, (x i) ^ 2 := by
    have hmap : ∑ i : Fin (N - lag), (f i) ^ 2 =
        ∑ j ∈ Finset.univ.map embShift, (x j) ^ 2 := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [f, embShift, Function.Embedding.coeFn_mk]
      exact sq_abs _
    rw [hmap]
    exact Finset.sum_le_univ_sum_of_nonneg (fun j => sq_nonneg (x j))
  have hg_le : ∑ i : Fin (N - lag), (g i) ^ 2 ≤ ∑ i : Fin N, (x i) ^ 2 := by
    have hmap : ∑ i : Fin (N - lag), (g i) ^ 2 =
        ∑ j ∈ Finset.univ.map embBase, (x j) ^ 2 := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [g, embBase, Function.Embedding.coeFn_mk]
      exact sq_abs _
    rw [hmap]
    exact Finset.sum_le_univ_sum_of_nonneg (fun j => sq_nonneg (x j))
  have hE : 0 ≤ ∑ i : Fin N, (x i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
  rw [h1]
  calc
    ∑ i : Fin (N - lag), f i * g i
        ≤ Real.sqrt (∑ i : Fin (N - lag), (f i) ^ 2) *
          Real.sqrt (∑ i : Fin (N - lag), (g i) ^ 2) := hcs
    _ ≤ Real.sqrt (∑ i : Fin N, (x i) ^ 2) * Real.sqrt (∑ i : Fin N, (x i) ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt hf_le) (Real.sqrt_le_sqrt hg_le)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = ∑ i : Fin N, (x i) ^ 2 := Real.mul_self_sqrt hE

/-- Exact real Cauchy-Schwarz autocorrelation lag dominance: `|autoc(lag)| ≤ autoc(0)`
for all block lengths `N` and all lags `lag ≤ N`. -/
theorem autocorr_lag_abs_le_autoc0 {N : ℕ} (x : Fin N → ℝ) (lag : ℕ) (hlag : lag ≤ N) :
    |∑ i : Fin (N - lag), x ⟨i.val + lag, by omega⟩ * x ⟨i.val, by omega⟩| ≤
      ∑ i : Fin N, (x i) ^ 2 :=
  le_trans (Finset.abs_sum_le_sum_abs _ _) (autocorr_lag_abs_sum_le_energy x lag hlag)

/-! ### Master O(1)-Size Format-Generic Inductive Explicit-FMA Fold -/

def modelFmaFold {fmt : FloatFormat} (pairs : List (Model fmt × Model fmt)) (acc : Model fmt) :
    Model fmt :=
  pairs.foldl (fun s p => Model.fma p.1 p.2 s) acc

noncomputable def exactFmaFold {fmt : FloatFormat} (pairs : List (Model fmt × Model fmt))
    (exactAcc : ℝ) : ℝ :=
  pairs.foldl (fun s p => Model.toReal p.1 * Model.toReal p.2 + s) exactAcc

noncomputable def absFmaFold {fmt : FloatFormat} (pairs : List (Model fmt × Model fmt))
    (P0 : ℝ) : ℝ :=
  pairs.foldl (fun s p => |Model.toReal p.1 * Model.toReal p.2| + s) P0

private theorem absFmaFold_nonneg {fmt : FloatFormat} :
    ∀ (pairs : List (Model fmt × Model fmt)) {P0 : ℝ}, 0 ≤ P0 → 0 ≤ absFmaFold pairs P0
  | [], _, hP0 => hP0
  | p :: ps, P0, hP0 => by
      simp only [absFmaFold, List.foldl_cons]
      exact absFmaFold_nonneg ps (add_nonneg (abs_nonneg _) hP0)

private theorem absFmaFold_ge_init {fmt : FloatFormat} :
    ∀ (pairs : List (Model fmt × Model fmt)) (P0 : ℝ), P0 ≤ absFmaFold pairs P0
  | [], P0 => le_rfl
  | p :: ps, P0 => by
      simp only [absFmaFold, List.foldl_cons]
      have h1 : P0 ≤ |Model.toReal p.1 * Model.toReal p.2| + P0 :=
        le_add_of_nonneg_left (abs_nonneg _)
      exact le_trans h1 (absFmaFold_ge_init ps _)

/-- Master O(1)-size inductive theorem for arbitrary-length explicit-FMA accumulation on
any IEEE-754 binary interchange format (`Binary32`, `Binary64`, etc.), parameterized by
initial seed rounding count `k0` and initial absolute accumulator bound `P0`.
Simultaneously proves `isFinite = true` (derived from inputs) and the cumulative error bound. -/
theorem modelFmaFold_finite_and_error {fmt : FloatFormat} (hfmt : fmt.isIEEE = true) :
    ∀ (pairs : List (Model fmt × Model fmt)) (acc : Model fmt)
      (exactAcc P0 : ℝ) (k0 : ℕ),
      Model.isFinite acc = true →
      (∀ p ∈ pairs, Model.isFinite p.1 = true ∧ Model.isFinite p.2 = true) →
      |exactAcc| ≤ P0 →
      |Model.toReal acc - exactAcc| ≤
        ((1 + Model.unitRoundoffAt fmt) ^ k0 - 1) * P0 +
          (k0 : ℝ) * (1 + Model.unitRoundoffAt fmt) ^ k0 * Model.underflowErrorAt fmt →
      (1 + Model.unitRoundoffAt fmt) ^ (k0 + pairs.length) * absFmaFold pairs P0 +
          ((k0 + pairs.length : ℕ) : ℝ) * (1 + Model.unitRoundoffAt fmt) ^ (k0 + pairs.length) *
            Model.underflowErrorAt fmt ≤
        Model.toReal (Model.posMaxFinite fmt) →
      Model.isFinite (modelFmaFold pairs acc) = true ∧
      |Model.toReal (modelFmaFold pairs acc) - exactFmaFold pairs exactAcc| ≤
        ((1 + Model.unitRoundoffAt fmt) ^ (k0 + pairs.length) - 1) * absFmaFold pairs P0 +
          ((k0 + pairs.length : ℕ) : ℝ) * (1 + Model.unitRoundoffAt fmt) ^ (k0 + pairs.length) *
            Model.underflowErrorAt fmt
  | [], acc, exactAcc, P0, k0, hacc, _, _, herr, _ => by
      simpa [modelFmaFold, exactFmaFold, absFmaFold] using ⟨hacc, herr⟩
  | p :: ps, acc, exactAcc, P0, k0, hacc, hpairs, hexact, herr, hmax => by
      set u := Model.unitRoundoffAt fmt
      set η := Model.underflowErrorAt fmt
      have hu : 0 ≤ u := by
        rw [show u = Model.unitRoundoffAt fmt from rfl, Model.unitRoundoffAt_eq]; positivity
      have hη : 0 ≤ η := by
        rw [show η = Model.underflowErrorAt fmt from rfl, Model.underflowErrorAt_eq]; positivity
      have h1u : (1 : ℝ) ≤ 1 + u := by linarith
      have hP0 : 0 ≤ P0 := le_trans (abs_nonneg exactAcc) hexact
      have hp1 : Model.isFinite p.1 = true := (hpairs p (List.mem_cons_self ..)).1
      have hp2 : Model.isFinite p.2 = true := (hpairs p (List.mem_cons_self ..)).2
      have hps : ∀ q ∈ ps, Model.isFinite q.1 = true ∧ Model.isFinite q.2 = true :=
        fun q hq => hpairs q (List.mem_cons_of_mem p hq)
      set prod : ℝ := Model.toReal p.1 * Model.toReal p.2
      set exact1 : ℝ := prod + exactAcc
      set P1 : ℝ := |prod| + P0
      have hP1_nn : 0 ≤ P1 := add_nonneg (abs_nonneg _) hP0
      have hP1_le_tot : P1 ≤ absFmaFold (p :: ps) P0 := by
        simpa [absFmaFold, List.foldl_cons, P1, prod] using absFmaFold_ge_init ps P1
      have hacc_abs : |Model.toReal acc| ≤
          (1 + u) ^ k0 * P0 + (k0 : ℝ) * (1 + u) ^ k0 * η := by
        have htri : |Model.toReal acc| ≤ |exactAcc| + |Model.toReal acc - exactAcc| := by
          have := abs_add_le exactAcc (Model.toReal acc - exactAcc)
          simpa [add_sub_cancel] using this
        linarith
      have hstep_abs : |Model.toReal p.1| * |Model.toReal p.2| + |Model.toReal acc| ≤
          (1 + u) ^ k0 * P1 + (k0 : ℝ) * (1 + u) ^ k0 * η := by
        have h1pow : (1 : ℝ) ≤ (1 + u) ^ k0 := one_le_pow₀ h1u
        have hprod_le : |prod| ≤ (1 + u) ^ k0 * |prod| := le_mul_of_one_le_left (abs_nonneg _) h1pow
        rw [← abs_mul]
        have hP1_eq : (1 + u) ^ k0 * P1 = (1 + u) ^ k0 * |prod| + (1 + u) ^ k0 * P0 := by
          simp [P1]; ring
        linarith
      have hk_le : k0 ≤ k0 + (p :: ps).length := Nat.le_add_right _ _
      have hpow_le : (1 + u) ^ k0 ≤ (1 + u) ^ (k0 + (p :: ps).length) :=
        pow_le_pow_right₀ h1u hk_le
      have hcast_le : (k0 : ℝ) ≤ ((k0 + (p :: ps).length : ℕ) : ℝ) := Nat.cast_le.mpr hk_le
      have hterm1 : (1 + u) ^ k0 * P1 ≤
          (1 + u) ^ (k0 + (p :: ps).length) * absFmaFold (p :: ps) P0 :=
        mul_le_mul hpow_le hP1_le_tot hP1_nn (pow_nonneg (by linarith) _)
      have hterm2 : (k0 : ℝ) * (1 + u) ^ k0 * η ≤
          ((k0 + (p :: ps).length : ℕ) : ℝ) * (1 + u) ^ (k0 + (p :: ps).length) * η := by
        have h1 : (k0 : ℝ) * (1 + u) ^ k0 ≤
            ((k0 + (p :: ps).length : ℕ) : ℝ) * (1 + u) ^ (k0 + (p :: ps).length) :=
          mul_le_mul hcast_le hpow_le (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_right h1 hη
      have hfma_bound : |Model.toReal p.1| * |Model.toReal p.2| + |Model.toReal acc| ≤
          Model.toReal (Model.posMaxFinite fmt) := by
        have := add_le_add hterm1 hterm2
        linarith
      have hacc1_fin : Model.isFinite (Model.fma p.1 p.2 acc) = true :=
        Model.isFinite_fma_of_abs_mul_add_le_posMaxFinite p.1 p.2 acc hfmt hp1 hp2 hacc hfma_bound
      have hexact1 : |exact1| ≤ P1 := by
        have htri := abs_add_le prod exactAcc
        linarith
      have hround_eq :
          Model.toReal (Model.fma p.1 p.2 acc) = Model.roundAt fmt (prod + Model.toReal acc) :=
        Model.toReal_fma_eq_roundAt p.1 p.2 acc hfmt hacc1_fin
      have hround_err :
          |Model.toReal (Model.fma p.1 p.2 acc) - (prod + Model.toReal acc)| ≤
            u * |prod + Model.toReal acc| + η := by
        rw [hround_eq]
        exact Model.abs_roundAt_sub_le_unitRoundoffAt fmt (prod + Model.toReal acc)
      have harg_le : |prod + Model.toReal acc| ≤ |exact1| + |Model.toReal acc - exactAcc| := by
        have hsplit : prod + Model.toReal acc = exact1 + (Model.toReal acc - exactAcc) := by
          simp [exact1]
        rw [hsplit]
        exact abs_add_le _ _
      have htri_err :
          |Model.toReal (Model.fma p.1 p.2 acc) - exact1| ≤
            |Model.toReal (Model.fma p.1 p.2 acc) - (prod + Model.toReal acc)| +
              |Model.toReal acc - exactAcc| := by
        have hsplit : Model.toReal (Model.fma p.1 p.2 acc) - exact1 =
            (Model.toReal (Model.fma p.1 p.2 acc) - (prod + Model.toReal acc)) +
              (Model.toReal acc - exactAcc) := by
          simp [exact1]; ring
        rw [hsplit]
        exact abs_add_le _ _
      have herr_P1 : |Model.toReal acc - exactAcc| ≤
          ((1 + u) ^ k0 - 1) * P1 + (k0 : ℝ) * (1 + u) ^ k0 * η := by
        have hpow_ge : 0 ≤ (1 + u) ^ k0 - 1 := sub_nonneg.mpr (one_le_pow₀ h1u)
        have hP0_le_P1 : P0 ≤ P1 := le_add_of_nonneg_left (abs_nonneg _)
        have hmul : ((1 + u) ^ k0 - 1) * P0 ≤ ((1 + u) ^ k0 - 1) * P1 :=
          mul_le_mul_of_nonneg_left hP0_le_P1 hpow_ge
        linarith
      have hη_le : η ≤ (1 + u) ^ (k0 + 1) * η :=
        le_mul_of_one_le_left hη (one_le_pow₀ h1u)
      have halg :
          (1 + u) * (((1 + u) ^ k0 - 1) * P1 + (k0 : ℝ) * (1 + u) ^ k0 * η) + u * P1 =
            ((1 + u) ^ (k0 + 1) - 1) * P1 + (k0 : ℝ) * (1 + u) ^ (k0 + 1) * η := by
        rw [pow_succ]; ring
      have hmul_arg : u * |prod + Model.toReal acc| ≤
          u * P1 + u * |Model.toReal acc - exactAcc| := by
        have h1 : |prod + Model.toReal acc| ≤ P1 + |Model.toReal acc - exactAcc| := by linarith
        nlinarith
      have hmul_err : (1 + u) * |Model.toReal acc - exactAcc| ≤
          (1 + u) * (((1 + u) ^ k0 - 1) * P1 + (k0 : ℝ) * (1 + u) ^ k0 * η) :=
        mul_le_mul_of_nonneg_left herr_P1 (by linarith)
      have herr1 :
          |Model.toReal (Model.fma p.1 p.2 acc) - exact1| ≤
            ((1 + u) ^ (k0 + 1) - 1) * P1 + ((k0 + 1 : ℕ) : ℝ) * (1 + u) ^ (k0 + 1) * η := by
        have hcast : ((k0 + 1 : ℕ) : ℝ) * (1 + u) ^ (k0 + 1) * η =
            (k0 : ℝ) * (1 + u) ^ (k0 + 1) * η + (1 + u) ^ (k0 + 1) * η := by
          push_cast; ring
        rw [hcast]
        linarith
      have hlen : k0 + (p :: ps).length = (k0 + 1) + ps.length := by
        simp [List.length_cons]; omega
      have hmax' :
          (1 + u) ^ ((k0 + 1) + ps.length) * absFmaFold ps P1 +
            (((k0 + 1) + ps.length : ℕ) : ℝ) * (1 + u) ^ ((k0 + 1) + ps.length) * η ≤
          Model.toReal (Model.posMaxFinite fmt) := by
        rw [← hlen]
        exact hmax
      have hrec := modelFmaFold_finite_and_error hfmt ps (Model.fma p.1 p.2 acc) exact1 P1 (k0 + 1)
        hacc1_fin hps hexact1 herr1 hmax'
      rw [← hlen] at hrec
      exact hrec

/-! ### Lifted Concrete `Binary64` & `Binary32` Explicit-FMA Folds & Autocorrelation Theorems -/

def fmaDotFold64 (pairs : List (Binary64 × Binary64)) (acc : Binary64) : Binary64 :=
  pairs.foldl (fun s p => p.1.fma p.2 s) acc

noncomputable def exactDotFold64 (pairs : List (Binary64 × Binary64)) (exactAcc : ℝ) : ℝ :=
  pairs.foldl (fun s p => p.1.toReal * p.2.toReal + s) exactAcc

noncomputable def absDotFold64 (pairs : List (Binary64 × Binary64)) (P0 : ℝ) : ℝ :=
  pairs.foldl (fun s p => |p.1.toReal * p.2.toReal| + s) P0

def fmaDotFold32 (pairs : List (Binary32 × Binary32)) (acc : Binary32) : Binary32 :=
  pairs.foldl (fun s p => p.1.fma p.2 s) acc

noncomputable def exactDotFold32 (pairs : List (Binary32 × Binary32)) (exactAcc : ℝ) : ℝ :=
  pairs.foldl (fun s p => p.1.toReal * p.2.toReal + s) exactAcc

noncomputable def absDotFold32 (pairs : List (Binary32 × Binary32)) (P0 : ℝ) : ℝ :=
  pairs.foldl (fun s p => |p.1.toReal * p.2.toReal| + s) P0

private theorem toModel_fmaDotFold64 :
    ∀ (pairs : List (Binary64 × Binary64)) (acc : Binary64),
      ExecFloat.Binary.toModel (fmaDotFold64 pairs acc) =
        modelFmaFold (pairs.map (fun p => (ExecFloat.Binary.toModel p.1, ExecFloat.Binary.toModel p.2)))
          (ExecFloat.Binary.toModel acc)
  | [], acc => rfl
  | p :: ps, acc => by
      have ih := toModel_fmaDotFold64 ps (p.1.fma p.2 acc)
      rw [ExecFloat.Binary.toModel_fma] at ih
      exact ih

private theorem exactDotFold64_eq :
    ∀ (pairs : List (Binary64 × Binary64)) (exactAcc : ℝ),
      exactDotFold64 pairs exactAcc =
        exactFmaFold (pairs.map (fun p => (ExecFloat.Binary.toModel p.1, ExecFloat.Binary.toModel p.2)))
          exactAcc
  | [], _ => rfl
  | _ :: ps, _ => exactDotFold64_eq ps _

private theorem absDotFold64_eq :
    ∀ (pairs : List (Binary64 × Binary64)) (P0 : ℝ),
      absDotFold64 pairs P0 =
        absFmaFold (pairs.map (fun p => (ExecFloat.Binary.toModel p.1, ExecFloat.Binary.toModel p.2)))
          P0
  | [], _ => rfl
  | _ :: ps, _ => absDotFold64_eq ps _

theorem fmaDotFold64_finite_and_error
    (pairs : List (Binary64 × Binary64)) (acc : Binary64)
    (exactAcc P0 : ℝ) (k0 : ℕ)
    (hacc : ExecFloat.Binary.isFinite acc = true)
    (hpairs : ∀ p ∈ pairs, ExecFloat.Binary.isFinite p.1 = true ∧ ExecFloat.Binary.isFinite p.2 = true)
    (hexact : |exactAcc| ≤ P0)
    (herr : |acc.toReal - exactAcc| ≤
      ((1 + (2 : ℝ) ^ (-53 : ℤ)) ^ k0 - 1) * P0 +
        (k0 : ℝ) * (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ k0 * (2 : ℝ) ^ (-1075 : ℤ))
    (hmax : (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (k0 + pairs.length) * absDotFold64 pairs P0 +
        ((k0 + pairs.length : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (k0 + pairs.length) *
          (2 : ℝ) ^ (-1075 : ℤ) ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary64)) :
    ExecFloat.Binary.isFinite (fmaDotFold64 pairs acc) = true ∧
    |(fmaDotFold64 pairs acc).toReal - exactDotFold64 pairs exactAcc| ≤
      ((1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (k0 + pairs.length) - 1) * absDotFold64 pairs P0 +
        ((k0 + pairs.length : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (k0 + pairs.length) *
          (2 : ℝ) ^ (-1075 : ℤ) := by
  let mpairs : List (Model FloatFormat.binary64 × Model FloatFormat.binary64) :=
    pairs.map (fun p => (ExecFloat.Binary.toModel p.1, ExecFloat.Binary.toModel p.2))
  have hmpairs : ∀ q ∈ mpairs, Model.isFinite q.1 = true ∧ Model.isFinite q.2 = true := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
    exact hpairs p hp
  have hlen : mpairs.length = pairs.length := List.length_map ..
  have habs_m : absFmaFold mpairs P0 = absDotFold64 pairs P0 := (absDotFold64_eq pairs P0).symm
  have herr' : |Model.toReal (ExecFloat.Binary.toModel acc) - exactAcc| ≤
      ((1 + Model.unitRoundoffAt FloatFormat.binary64) ^ k0 - 1) * P0 +
        (k0 : ℝ) * (1 + Model.unitRoundoffAt FloatFormat.binary64) ^ k0 *
          Model.underflowErrorAt FloatFormat.binary64 := by
    rw [unitRoundoff_binary64_eq, underflowError_binary64_eq]
    exact herr
  have hmax' : (1 + Model.unitRoundoffAt FloatFormat.binary64) ^ (k0 + mpairs.length) *
        absFmaFold mpairs P0 +
        ((k0 + mpairs.length : ℕ) : ℝ) * (1 + Model.unitRoundoffAt FloatFormat.binary64) ^ (k0 + mpairs.length) *
          Model.underflowErrorAt FloatFormat.binary64 ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
    rw [hlen, habs_m, unitRoundoff_binary64_eq, underflowError_binary64_eq]
    exact hmax
  have hres := modelFmaFold_finite_and_error (fmt := FloatFormat.binary64) (by decide)
    mpairs (ExecFloat.Binary.toModel acc) exactAcc P0 k0 hacc hmpairs hexact herr' hmax'
  rw [hlen, habs_m, unitRoundoff_binary64_eq, underflowError_binary64_eq] at hres
  unfold ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
  rw [toModel_fmaDotFold64, exactDotFold64_eq]
  exact hres

private theorem toModel_fmaDotFold32 :
    ∀ (pairs : List (Binary32 × Binary32)) (acc : Binary32),
      ExecFloat.Binary.toModel (fmaDotFold32 pairs acc) =
        modelFmaFold (pairs.map (fun p => (ExecFloat.Binary.toModel p.1, ExecFloat.Binary.toModel p.2)))
          (ExecFloat.Binary.toModel acc)
  | [], acc => rfl
  | p :: ps, acc => by
      have ih := toModel_fmaDotFold32 ps (p.1.fma p.2 acc)
      rw [ExecFloat.Binary.toModel_fma] at ih
      exact ih

private theorem exactDotFold32_eq :
    ∀ (pairs : List (Binary32 × Binary32)) (exactAcc : ℝ),
      exactDotFold32 pairs exactAcc =
        exactFmaFold (pairs.map (fun p => (ExecFloat.Binary.toModel p.1, ExecFloat.Binary.toModel p.2)))
          exactAcc
  | [], _ => rfl
  | _ :: ps, _ => exactDotFold32_eq ps _

private theorem absDotFold32_eq :
    ∀ (pairs : List (Binary32 × Binary32)) (P0 : ℝ),
      absDotFold32 pairs P0 =
        absFmaFold (pairs.map (fun p => (ExecFloat.Binary.toModel p.1, ExecFloat.Binary.toModel p.2)))
          P0
  | [], _ => rfl
  | _ :: ps, _ => absDotFold32_eq ps _

theorem fmaDotFold32_finite_and_error
    (pairs : List (Binary32 × Binary32)) (acc : Binary32)
    (exactAcc P0 : ℝ) (k0 : ℕ)
    (hacc : ExecFloat.Binary.isFinite acc = true)
    (hpairs : ∀ p ∈ pairs, ExecFloat.Binary.isFinite p.1 = true ∧ ExecFloat.Binary.isFinite p.2 = true)
    (hexact : |exactAcc| ≤ P0)
    (herr : |acc.toReal - exactAcc| ≤
      ((1 + (2 : ℝ) ^ (-24 : ℤ)) ^ k0 - 1) * P0 +
        (k0 : ℝ) * (1 + (2 : ℝ) ^ (-24 : ℤ)) ^ k0 * (2 : ℝ) ^ (-150 : ℤ))
    (hmax : (1 + (2 : ℝ) ^ (-24 : ℤ)) ^ (k0 + pairs.length) * absDotFold32 pairs P0 +
        ((k0 + pairs.length : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (-24 : ℤ)) ^ (k0 + pairs.length) *
          (2 : ℝ) ^ (-150 : ℤ) ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary32)) :
    ExecFloat.Binary.isFinite (fmaDotFold32 pairs acc) = true ∧
    |(fmaDotFold32 pairs acc).toReal - exactDotFold32 pairs exactAcc| ≤
      ((1 + (2 : ℝ) ^ (-24 : ℤ)) ^ (k0 + pairs.length) - 1) * absDotFold32 pairs P0 +
        ((k0 + pairs.length : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (-24 : ℤ)) ^ (k0 + pairs.length) *
          (2 : ℝ) ^ (-150 : ℤ) := by
  let mpairs : List (Model FloatFormat.binary32 × Model FloatFormat.binary32) :=
    pairs.map (fun p => (ExecFloat.Binary.toModel p.1, ExecFloat.Binary.toModel p.2))
  have hmpairs : ∀ q ∈ mpairs, Model.isFinite q.1 = true ∧ Model.isFinite q.2 = true := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
    exact hpairs p hp
  have hlen : mpairs.length = pairs.length := List.length_map ..
  have habs_m : absFmaFold mpairs P0 = absDotFold32 pairs P0 := (absDotFold32_eq pairs P0).symm
  have herr' : |Model.toReal (ExecFloat.Binary.toModel acc) - exactAcc| ≤
      ((1 + Model.unitRoundoffAt FloatFormat.binary32) ^ k0 - 1) * P0 +
        (k0 : ℝ) * (1 + Model.unitRoundoffAt FloatFormat.binary32) ^ k0 *
          Model.underflowErrorAt FloatFormat.binary32 := by
    rw [unitRoundoff_binary32_eq, underflowError_binary32_eq]
    exact herr
  have hmax' : (1 + Model.unitRoundoffAt FloatFormat.binary32) ^ (k0 + mpairs.length) *
        absFmaFold mpairs P0 +
        ((k0 + mpairs.length : ℕ) : ℝ) * (1 + Model.unitRoundoffAt FloatFormat.binary32) ^ (k0 + mpairs.length) *
          Model.underflowErrorAt FloatFormat.binary32 ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary32) := by
    rw [hlen, habs_m, unitRoundoff_binary32_eq, underflowError_binary32_eq]
    exact hmax
  have hres := modelFmaFold_finite_and_error (fmt := FloatFormat.binary32) (by decide)
    mpairs (ExecFloat.Binary.toModel acc) exactAcc P0 k0 hacc hmpairs hexact herr' hmax'
  rw [hlen, habs_m, unitRoundoff_binary32_eq, underflowError_binary32_eq] at hres
  unfold ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
  rw [toModel_fmaDotFold32, exactDotFold32_eq]
  exact hres

private theorem foldl_add_eq_sum {α : Type*} (f : α → ℝ) :
    ∀ (l : List α) (s : ℝ), l.foldl (fun acc a => f a + acc) s = s + (l.map f).sum
  | [], s => by simp
  | a :: as, s => by
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [foldl_add_eq_sum f as (f a + s)]
      ring

private theorem sum_finRange_eq_finset {m : ℕ} (f : Fin m → ℝ) :
    ((List.finRange m).map f).sum = ∑ i : Fin m, f i := by
  have hnd : (List.finRange m).Nodup := List.nodup_finRange m
  have htoFinset : (List.finRange m).toFinset = Finset.univ := by
    ext x; simp
  calc
    ((List.finRange m).map f).sum = ∑ i ∈ (List.finRange m).toFinset, f i :=
      (List.sum_toFinset f hnd).symm
    _ = ∑ i : Fin m, f i := by rw [htoFinset]

def autocorrPairs64 {N : ℕ} (wx : Fin N → Binary64) (lag : ℕ) (hlag : lag ≤ N) :
    List (Binary64 × Binary64) :=
  (List.finRange (N - lag)).map (fun i => (wx ⟨i.val + lag, by omega⟩, wx ⟨i.val, by omega⟩))

def autocorrLagFma64 {N : ℕ} (wx : Fin N → Binary64) (lag : ℕ) (hlag : lag ≤ N) : Binary64 :=
  fmaDotFold64 (autocorrPairs64 wx lag hlag) (0 : Binary64)

noncomputable def exactAutocorrReal64 {N : ℕ} (wx : Fin N → Binary64) (lag : ℕ) (hlag : lag ≤ N) : ℝ :=
  ∑ i : Fin (N - lag), (wx ⟨i.val + lag, by omega⟩).toReal * (wx ⟨i.val, by omega⟩).toReal

def autocorrPairs32 {N : ℕ} (wx : Fin N → Binary32) (lag : ℕ) (hlag : lag ≤ N) :
    List (Binary32 × Binary32) :=
  (List.finRange (N - lag)).map (fun i => (wx ⟨i.val + lag, by omega⟩, wx ⟨i.val, by omega⟩))

def autocorrLagFma32 {N : ℕ} (wx : Fin N → Binary32) (lag : ℕ) (hlag : lag ≤ N) : Binary32 :=
  fmaDotFold32 (autocorrPairs32 wx lag hlag) (0 : Binary32)

noncomputable def exactAutocorrReal32 {N : ℕ} (wx : Fin N → Binary32) (lag : ℕ) (hlag : lag ≤ N) : ℝ :=
  ∑ i : Fin (N - lag), (wx ⟨i.val + lag, by omega⟩).toReal * (wx ⟨i.val, by omega⟩).toReal

/-- Concrete `Binary64` O(1)-size autocorrelation finiteness & $\ell_2$-energy-scaled
roundoff theorem for ALL FLAC block sizes `N ≤ 65535` and all lags `lag ≤ N`. -/
theorem autocorrLagFma64_finite_and_energy_bound {N : ℕ} (hN : N ≤ 65535)
    (wx : Fin N → Binary64)
    (hwx : ∀ i : Fin N, ExecFloat.Binary.isFinite (wx i) = true ∧ |(wx i).toReal| ≤ (2 : ℝ) ^ (32 : ℕ))
    (lag : ℕ) (hlag : lag ≤ N) :
    ExecFloat.Binary.isFinite (autocorrLagFma64 wx lag hlag) = true ∧
    |(autocorrLagFma64 wx lag hlag).toReal - exactAutocorrReal64 wx lag hlag| ≤
      2 * ((N - lag : ℕ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ) * (∑ i : Fin N, (wx i).toReal ^ 2) +
        2 * ((N - lag : ℕ) : ℝ) * (2 : ℝ) ^ (-1075 : ℤ) := by
  let pairs := autocorrPairs64 wx lag hlag
  have hlen : pairs.length = N - lag := by
    simp [pairs, autocorrPairs64]
  have hpairs : ∀ p ∈ pairs, ExecFloat.Binary.isFinite p.1 = true ∧ ExecFloat.Binary.isFinite p.2 = true := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
    exact ⟨(hwx _).1, (hwx _).1⟩
  have hexact_eq : exactDotFold64 pairs 0 = exactAutocorrReal64 wx lag hlag := by
    unfold exactDotFold64 exactAutocorrReal64
    rw [foldl_add_eq_sum (fun p : Binary64 × Binary64 => p.1.toReal * p.2.toReal) pairs 0, zero_add]
    simp only [pairs, autocorrPairs64, List.map_map, Function.comp_def]
    exact sum_finRange_eq_finset (fun i : Fin (N - lag) =>
      (wx ⟨i.val + lag, by omega⟩).toReal * (wx ⟨i.val, by omega⟩).toReal)
  have habs_eq : absDotFold64 pairs 0 =
      ∑ i : Fin (N - lag), |(wx ⟨i.val + lag, by omega⟩).toReal * (wx ⟨i.val, by omega⟩).toReal| := by
    unfold absDotFold64
    rw [foldl_add_eq_sum (fun p : Binary64 × Binary64 => |p.1.toReal * p.2.toReal|) pairs 0, zero_add]
    simp only [pairs, autocorrPairs64, List.map_map, Function.comp_def]
    exact sum_finRange_eq_finset (fun i : Fin (N - lag) =>
      |(wx ⟨i.val + lag, by omega⟩).toReal * (wx ⟨i.val, by omega⟩).toReal|)
  have habs_le_E : absDotFold64 pairs 0 ≤ ∑ i : Fin N, (wx i).toReal ^ 2 := by
    rw [habs_eq]
    exact autocorr_lag_abs_sum_le_energy (fun i => (wx i).toReal) lag hlag
  have hE_le : ∑ i : Fin N, (wx i).toReal ^ 2 ≤ (65535 : ℝ) * (2 : ℝ) ^ (64 : ℕ) := by
    calc
      ∑ i : Fin N, (wx i).toReal ^ 2
          ≤ ∑ _i : Fin N, ((2 : ℝ) ^ (32 : ℕ)) ^ 2 := by
            apply Finset.sum_le_sum
            intro i _
            have hi := (hwx i).2
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hi 2
      _ = (N : ℝ) * (2 : ℝ) ^ (64 : ℕ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
      _ ≤ (65535 : ℝ) * (2 : ℝ) ^ (64 : ℕ) := by
            have hNr : (N : ℝ) ≤ 65535 := by exact_mod_cast hN
            exact mul_le_mul_of_nonneg_right hNr (by positivity)
  have hm_le : ((N - lag : ℕ) : ℝ) ≤ 65535 := by
    have : N - lag ≤ 65535 := by omega
    exact_mod_cast this
  have hmu : ((N - lag : ℕ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ) ≤ 1 / 2 := by
    have h1 : (65535 : ℝ) * (2 : ℝ) ^ (-53 : ℤ) ≤ 1 / 2 := by norm_num
    have h2 : ((N - lag : ℕ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ) ≤ (65535 : ℝ) * (2 : ℝ) ^ (-53 : ℤ) :=
      mul_le_mul_of_nonneg_right hm_le (by positivity)
    linarith
  have hbern := one_add_pow_le_one_add_two_mul (u := (2 : ℝ) ^ (-53 : ℤ)) (by positivity) (N - lag) hmu
  have hpow_le_2 : (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (N - lag) ≤ 2 := by
    have h2mu : 2 * ((N - lag : ℕ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ) ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_left hmu (by norm_num : (0 : ℝ) ≤ 2)
      rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num] at hm
      exact hm
    linarith
  have hmax :
      (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (0 + pairs.length) * absDotFold64 pairs 0 +
        ((0 + pairs.length : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (0 + pairs.length) *
          (2 : ℝ) ^ (-1075 : ℤ) ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
    rw [zero_add, hlen]
    have habs_nn : 0 ≤ absDotFold64 pairs 0 := by
      rw [habs_eq]; exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have ht1 : (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (N - lag) * absDotFold64 pairs 0 ≤
        2 * ((65535 : ℝ) * (2 : ℝ) ^ (64 : ℕ)) :=
      mul_le_mul hpow_le_2 (le_trans habs_le_E hE_le) habs_nn (by norm_num)
    have hη_le1 : (2 : ℝ) ^ (-1075 : ℤ) ≤ 1 := by
      have hz := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : (-1075 : ℤ) ≤ 0)
      rw [zpow_zero] at hz
      exact hz
    have ht2 : ((N - lag : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (N - lag) *
        (2 : ℝ) ^ (-1075 : ℤ) ≤ 65535 * 2 * 1 := by
      have h1 : ((N - lag : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (N - lag) ≤ 65535 * 2 :=
        mul_le_mul hm_le hpow_le_2 (pow_nonneg (by positivity) _) (by norm_num)
      exact mul_le_mul h1 hη_le1 (by positivity) (by norm_num)
    have hsum_le : 2 * ((65535 : ℝ) * (2 : ℝ) ^ (64 : ℕ)) + 65535 * 2 * 1 ≤ (2 : ℝ) ^ (82 : ℕ) := by
      norm_num
    have hpow : (2 : ℝ) ^ (82 : ℕ) ≤ (2 : ℝ) ^ (1023 : ℕ) :=
      pow_le_pow_right₀ (by norm_num) (by decide)
    exact le_trans (add_le_add ht1 ht2) (le_trans hsum_le (le_trans hpow two_pow_1023_le_posMaxFinite_binary64))
  have herr0 : |(0 : Binary64).toReal - 0| ≤
      ((1 + (2 : ℝ) ^ (-53 : ℤ)) ^ 0 - 1) * 0 +
        ((0 : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ 0 * (2 : ℝ) ^ (-1075 : ℤ) := by
    rw [ExecFloat.Binary.toReal_zero, sub_self, abs_zero, pow_zero, sub_self, mul_zero, Nat.cast_zero,
      zero_mul, zero_mul, add_zero]
  have hfold := fmaDotFold64_finite_and_error pairs (0 : Binary64) 0 0 0
    (by simp) hpairs (by norm_num) herr0 hmax
  refine ⟨hfold.1, ?_⟩
  have herr := hfold.2
  rw [zero_add, hlen, hexact_eq] at herr
  have habs_nn : 0 ≤ absDotFold64 pairs 0 := by
    rw [habs_eq]; exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hsub_le : (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (N - lag) - 1 ≤
      2 * ((N - lag : ℕ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by linarith
  have hterm1 :
      ((1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (N - lag) - 1) * absDotFold64 pairs 0 ≤
        2 * ((N - lag : ℕ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ) * (∑ i : Fin N, (wx i).toReal ^ 2) :=
    mul_le_mul hsub_le habs_le_E habs_nn (by positivity)
  have hterm2 :
      ((N - lag : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (N - lag) * (2 : ℝ) ^ (-1075 : ℤ) ≤
        2 * ((N - lag : ℕ) : ℝ) * (2 : ℝ) ^ (-1075 : ℤ) := by
    have h1 : ((N - lag : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (N - lag) ≤
        ((N - lag : ℕ) : ℝ) * 2 :=
      mul_le_mul_of_nonneg_left hpow_le_2 (Nat.cast_nonneg _)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-1075 : ℤ))
    linarith
  exact le_trans herr (add_le_add hterm1 hterm2)

/-- `SPECS.md` §6 corollary: for ALL FLAC block sizes `N ≤ 65535`, `Binary64` explicit-FMA
autocorrelation achieves relative energy error `< 2^-36 < 10^-5` (`0.00001`) plus
subnormal floor `2^-1058`. -/
theorem autocorrLagFma64_specs_relative_bound {N : ℕ} (hN : N ≤ 65535)
    (wx : Fin N → Binary64)
    (hwx : ∀ i : Fin N, ExecFloat.Binary.isFinite (wx i) = true ∧ |(wx i).toReal| ≤ (2 : ℝ) ^ (32 : ℕ))
    (lag : ℕ) (hlag : lag ≤ N) :
    ExecFloat.Binary.isFinite (autocorrLagFma64 wx lag hlag) = true ∧
    |(autocorrLagFma64 wx lag hlag).toReal - exactAutocorrReal64 wx lag hlag| ≤
      (2 : ℝ) ^ (-36 : ℤ) * (∑ i : Fin N, (wx i).toReal ^ 2) + (2 : ℝ) ^ (-1058 : ℤ) ∧
    |(autocorrLagFma64 wx lag hlag).toReal - exactAutocorrReal64 wx lag hlag| ≤
      (1 : ℝ) / 100000 * (∑ i : Fin N, (wx i).toReal ^ 2) + (2 : ℝ) ^ (-1058 : ℤ) := by
  have hbase := autocorrLagFma64_finite_and_energy_bound hN wx hwx lag hlag
  have hm_le : ((N - lag : ℕ) : ℝ) ≤ 65535 := by
    have : N - lag ≤ 65535 := by omega
    exact_mod_cast this
  have hE_nn : 0 ≤ ∑ i : Fin N, (wx i).toReal ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hc1 : 2 * ((N - lag : ℕ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ) ≤ (2 : ℝ) ^ (-36 : ℤ) := by
    have h1 : 2 * (65535 : ℝ) * (2 : ℝ) ^ (-53 : ℤ) ≤ (2 : ℝ) ^ (-36 : ℤ) := by norm_num
    have h2 : 2 * ((N - lag : ℕ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ) ≤ 2 * (65535 : ℝ) * (2 : ℝ) ^ (-53 : ℤ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hc2 : (2 : ℝ) ^ (-36 : ℤ) ≤ (1 : ℝ) / 100000 := by norm_num
  have hfloor : 2 * ((N - lag : ℕ) : ℝ) * (2 : ℝ) ^ (-1075 : ℤ) ≤ (2 : ℝ) ^ (-1058 : ℤ) := by
    have hsplit : (2 : ℝ) ^ (-1058 : ℤ) = (2 : ℝ) ^ (17 : ℤ) * (2 : ℝ) ^ (-1075 : ℤ) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      rw [show (17 : ℤ) + (-1075 : ℤ) = (-1058 : ℤ) by decide]
    rw [hsplit]
    have h1 : 2 * ((N - lag : ℕ) : ℝ) ≤ (2 : ℝ) ^ (17 : ℤ) := by
      have : 2 * (65535 : ℝ) ≤ (2 : ℝ) ^ (17 : ℤ) := by norm_num
      linarith
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hb36 : |(autocorrLagFma64 wx lag hlag).toReal - exactAutocorrReal64 wx lag hlag| ≤
      (2 : ℝ) ^ (-36 : ℤ) * (∑ i : Fin N, (wx i).toReal ^ 2) + (2 : ℝ) ^ (-1058 : ℤ) := by
    have hm1 := mul_le_mul_of_nonneg_right hc1 hE_nn
    exact le_trans hbase.2 (add_le_add hm1 hfloor)
  have hb1e5 : |(autocorrLagFma64 wx lag hlag).toReal - exactAutocorrReal64 wx lag hlag| ≤
      (1 : ℝ) / 100000 * (∑ i : Fin N, (wx i).toReal ^ 2) + (2 : ℝ) ^ (-1058 : ℤ) := by
    have hm2 := mul_le_mul_of_nonneg_right hc2 hE_nn
    exact le_trans hb36 (add_le_add hm2 le_rfl)
  exact ⟨hbase.1, hb36, hb1e5⟩

/-- Concrete `Binary32` O(1)-size autocorrelation finiteness & $\ell_2$-energy-scaled
roundoff theorem for ALL FLAC block sizes `N ≤ 65535` and all lags `lag ≤ N`. -/
theorem autocorrLagFma32_finite_and_energy_bound {N : ℕ} (hN : N ≤ 65535)
    (wx : Fin N → Binary32)
    (hwx : ∀ i : Fin N, ExecFloat.Binary.isFinite (wx i) = true ∧ |(wx i).toReal| ≤ (2 : ℝ) ^ (32 : ℕ))
    (lag : ℕ) (hlag : lag ≤ N) :
    ExecFloat.Binary.isFinite (autocorrLagFma32 wx lag hlag) = true ∧
    |(autocorrLagFma32 wx lag hlag).toReal - exactAutocorrReal32 wx lag hlag| ≤
      2 * ((N - lag : ℕ) : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * (∑ i : Fin N, (wx i).toReal ^ 2) +
        2 * ((N - lag : ℕ) : ℝ) * (2 : ℝ) ^ (-150 : ℤ) := by
  let pairs := autocorrPairs32 wx lag hlag
  have hlen : pairs.length = N - lag := by
    simp [pairs, autocorrPairs32]
  have hpairs : ∀ p ∈ pairs, ExecFloat.Binary.isFinite p.1 = true ∧ ExecFloat.Binary.isFinite p.2 = true := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
    exact ⟨(hwx _).1, (hwx _).1⟩
  have hexact_eq : exactDotFold32 pairs 0 = exactAutocorrReal32 wx lag hlag := by
    unfold exactDotFold32 exactAutocorrReal32
    rw [foldl_add_eq_sum (fun p : Binary32 × Binary32 => p.1.toReal * p.2.toReal) pairs 0, zero_add]
    simp only [pairs, autocorrPairs32, List.map_map, Function.comp_def]
    exact sum_finRange_eq_finset (fun i : Fin (N - lag) =>
      (wx ⟨i.val + lag, by omega⟩).toReal * (wx ⟨i.val, by omega⟩).toReal)
  have habs_eq : absDotFold32 pairs 0 =
      ∑ i : Fin (N - lag), |(wx ⟨i.val + lag, by omega⟩).toReal * (wx ⟨i.val, by omega⟩).toReal| := by
    unfold absDotFold32
    rw [foldl_add_eq_sum (fun p : Binary32 × Binary32 => |p.1.toReal * p.2.toReal|) pairs 0, zero_add]
    simp only [pairs, autocorrPairs32, List.map_map, Function.comp_def]
    exact sum_finRange_eq_finset (fun i : Fin (N - lag) =>
      |(wx ⟨i.val + lag, by omega⟩).toReal * (wx ⟨i.val, by omega⟩).toReal|)
  have habs_le_E : absDotFold32 pairs 0 ≤ ∑ i : Fin N, (wx i).toReal ^ 2 := by
    rw [habs_eq]
    exact autocorr_lag_abs_sum_le_energy (fun i => (wx i).toReal) lag hlag
  have hE_le : ∑ i : Fin N, (wx i).toReal ^ 2 ≤ (65535 : ℝ) * (2 : ℝ) ^ (64 : ℕ) := by
    calc
      ∑ i : Fin N, (wx i).toReal ^ 2
          ≤ ∑ _i : Fin N, ((2 : ℝ) ^ (32 : ℕ)) ^ 2 := by
            apply Finset.sum_le_sum
            intro i _
            have hi := (hwx i).2
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hi 2
      _ = (N : ℝ) * (2 : ℝ) ^ (64 : ℕ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
      _ ≤ (65535 : ℝ) * (2 : ℝ) ^ (64 : ℕ) := by
            have hNr : (N : ℝ) ≤ 65535 := by exact_mod_cast hN
            exact mul_le_mul_of_nonneg_right hNr (by positivity)
  have hm_le : ((N - lag : ℕ) : ℝ) ≤ 65535 := by
    have : N - lag ≤ 65535 := by omega
    exact_mod_cast this
  have hmu : ((N - lag : ℕ) : ℝ) * (2 : ℝ) ^ (-24 : ℤ) ≤ 1 / 2 := by
    have h1 : (65535 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) ≤ 1 / 2 := by norm_num
    have h2 : ((N - lag : ℕ) : ℝ) * (2 : ℝ) ^ (-24 : ℤ) ≤ (65535 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) :=
      mul_le_mul_of_nonneg_right hm_le (by positivity)
    linarith
  have hbern := one_add_pow_le_one_add_two_mul (u := (2 : ℝ) ^ (-24 : ℤ)) (by positivity) (N - lag) hmu
  have hpow_le_2 : (1 + (2 : ℝ) ^ (-24 : ℤ)) ^ (N - lag) ≤ 2 := by
    have h2mu : 2 * ((N - lag : ℕ) : ℝ) * (2 : ℝ) ^ (-24 : ℤ) ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_left hmu (by norm_num : (0 : ℝ) ≤ 2)
      rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num] at hm
      exact hm
    linarith
  have hmax :
      (1 + (2 : ℝ) ^ (-24 : ℤ)) ^ (0 + pairs.length) * absDotFold32 pairs 0 +
        ((0 + pairs.length : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (-24 : ℤ)) ^ (0 + pairs.length) *
          (2 : ℝ) ^ (-150 : ℤ) ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary32) := by
    rw [zero_add, hlen]
    have habs_nn : 0 ≤ absDotFold32 pairs 0 := by
      rw [habs_eq]; exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have ht1 : (1 + (2 : ℝ) ^ (-24 : ℤ)) ^ (N - lag) * absDotFold32 pairs 0 ≤
        2 * ((65535 : ℝ) * (2 : ℝ) ^ (64 : ℕ)) :=
      mul_le_mul hpow_le_2 (le_trans habs_le_E hE_le) habs_nn (by norm_num)
    have hη_le1 : (2 : ℝ) ^ (-150 : ℤ) ≤ 1 := by
      have hz := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : (-150 : ℤ) ≤ 0)
      rw [zpow_zero] at hz
      exact hz
    have ht2 : ((N - lag : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (-24 : ℤ)) ^ (N - lag) *
        (2 : ℝ) ^ (-150 : ℤ) ≤ 65535 * 2 * 1 := by
      have h1 : ((N - lag : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (-24 : ℤ)) ^ (N - lag) ≤ 65535 * 2 :=
        mul_le_mul hm_le hpow_le_2 (pow_nonneg (by positivity) _) (by norm_num)
      exact mul_le_mul h1 hη_le1 (by positivity) (by norm_num)
    have hsum_le : 2 * ((65535 : ℝ) * (2 : ℝ) ^ (64 : ℕ)) + 65535 * 2 * 1 ≤ (2 : ℝ) ^ (127 : ℕ) := by
      norm_num
    exact le_trans (add_le_add ht1 ht2) (le_trans hsum_le two_pow_127_le_posMaxFinite_binary32)
  have herr0 : |(0 : Binary32).toReal - 0| ≤
      ((1 + (2 : ℝ) ^ (-24 : ℤ)) ^ 0 - 1) * 0 +
        ((0 : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (-24 : ℤ)) ^ 0 * (2 : ℝ) ^ (-150 : ℤ) := by
    rw [ExecFloat.Binary.toReal_zero, sub_self, abs_zero, pow_zero, sub_self, mul_zero, Nat.cast_zero,
      zero_mul, zero_mul, add_zero]
  have hfold := fmaDotFold32_finite_and_error pairs (0 : Binary32) 0 0 0
    (by simp) hpairs (by norm_num) herr0 hmax
  refine ⟨hfold.1, ?_⟩
  have herr := hfold.2
  rw [zero_add, hlen, hexact_eq] at herr
  have habs_nn : 0 ≤ absDotFold32 pairs 0 := by
    rw [habs_eq]; exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hsub_le : (1 + (2 : ℝ) ^ (-24 : ℤ)) ^ (N - lag) - 1 ≤
      2 * ((N - lag : ℕ) : ℝ) * (2 : ℝ) ^ (-24 : ℤ) := by linarith
  have hterm1 :
      ((1 + (2 : ℝ) ^ (-24 : ℤ)) ^ (N - lag) - 1) * absDotFold32 pairs 0 ≤
        2 * ((N - lag : ℕ) : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * (∑ i : Fin N, (wx i).toReal ^ 2) :=
    mul_le_mul hsub_le habs_le_E habs_nn (by positivity)
  have hterm2 :
      ((N - lag : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (-24 : ℤ)) ^ (N - lag) * (2 : ℝ) ^ (-150 : ℤ) ≤
        2 * ((N - lag : ℕ) : ℝ) * (2 : ℝ) ^ (-150 : ℤ) := by
    have h1 : ((N - lag : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (-24 : ℤ)) ^ (N - lag) ≤
        ((N - lag : ℕ) : ℝ) * 2 :=
      mul_le_mul_of_nonneg_left hpow_le_2 (Nat.cast_nonneg _)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-150 : ℤ))
    linarith
  exact le_trans herr (add_le_add hterm1 hterm2)

/-! ## Section 3: Domain B — ReplayGain 1.0 Butterworth HPF Biquad & Yule-Walker IIR (`Binary64`) -/

/-- Exact 5-op explicit-FMA 2nd-order Butterworth HPF biquad step matching
`fp_kernels.rs:biquad_step_f64` and `proofs/gappa/biquad_fma_f64.g`. -/
def biquadStepF64 (b0 b1 b2 a1 a2 x0 x1 x2 y1 y2 : Binary64) : Binary64 :=
  let acc := b0 * x0
  let acc := b1.fma x1 acc
  let acc := b2.fma x2 acc
  let acc := (-a1).fma y1 acc
  (-a2).fma y2 acc

theorem biquadStepF64_eq_fmaDotFold (b0 b1 b2 a1 a2 x0 x1 x2 y1 y2 : Binary64) :
    biquadStepF64 b0 b1 b2 a1 a2 x0 x1 x2 y1 y2 =
      fmaDotFold64 [(b1, x1), (b2, x2), (-a1, y1), (-a2, y2)] (b0 * x0) :=
  rfl

/-- Concrete `Binary64` finiteness + rigorous 5-op roundoff bound for the 2nd-order
Butterworth HPF biquad step over bounded ReplayGain coefficients (`|b_k|, |a_k| ≤ 2`)
and bounded audio state (`|x_k|, |y_k| ≤ 2^32`). -/
theorem biquadStepF64_finite_and_error
    {b0 b1 b2 a1 a2 x0 x1 x2 y1 y2 : Binary64}
    (hb0 : ExecFloat.Binary.isFinite b0 = true) (hb1 : ExecFloat.Binary.isFinite b1 = true)
    (hb2 : ExecFloat.Binary.isFinite b2 = true) (ha1 : ExecFloat.Binary.isFinite a1 = true)
    (ha2 : ExecFloat.Binary.isFinite a2 = true) (hx0 : ExecFloat.Binary.isFinite x0 = true)
    (hx1 : ExecFloat.Binary.isFinite x1 = true) (hx2 : ExecFloat.Binary.isFinite x2 = true)
    (hy1 : ExecFloat.Binary.isFinite y1 = true) (hy2 : ExecFloat.Binary.isFinite y2 = true)
    (hb0_b : |b0.toReal| ≤ 2) (hb1_b : |b1.toReal| ≤ 2) (hb2_b : |b2.toReal| ≤ 2)
    (ha1_b : |a1.toReal| ≤ 2) (ha2_b : |a2.toReal| ≤ 2)
    (hx0_b : |x0.toReal| ≤ (2 : ℝ) ^ (32 : ℕ)) (hx1_b : |x1.toReal| ≤ (2 : ℝ) ^ (32 : ℕ))
    (hx2_b : |x2.toReal| ≤ (2 : ℝ) ^ (32 : ℕ)) (hy1_b : |y1.toReal| ≤ (2 : ℝ) ^ (32 : ℕ))
    (hy2_b : |y2.toReal| ≤ (2 : ℝ) ^ (32 : ℕ)) :
    let P : ℝ :=
      |b0.toReal * x0.toReal| + |b1.toReal * x1.toReal| + |b2.toReal * x2.toReal| +
        |a1.toReal * y1.toReal| + |a2.toReal * y2.toReal|
    ExecFloat.Binary.isFinite (biquadStepF64 b0 b1 b2 a1 a2 x0 x1 x2 y1 y2) = true ∧
    |(biquadStepF64 b0 b1 b2 a1 a2 x0 x1 x2 y1 y2).toReal -
      (b0.toReal * x0.toReal + b1.toReal * x1.toReal + b2.toReal * x2.toReal -
        a1.toReal * y1.toReal - a2.toReal * y2.toReal)| ≤
      10 * (2 : ℝ) ^ (-53 : ℤ) * P + 10 * (2 : ℝ) ^ (-1075 : ℤ) := by
  intro P
  have hmul0_fin : ExecFloat.Binary.isFinite (b0 * x0) = true := by
    apply binary64_isFinite_mul hb0 hx0
    have h1 : |b0.toReal| * |x0.toReal| ≤ 2 * (2 : ℝ) ^ (32 : ℕ) :=
      mul_le_mul hb0_b hx0_b (abs_nonneg _) (by norm_num)
    have h2 : 2 * (2 : ℝ) ^ (32 : ℕ) ≤ (2 : ℝ) ^ (34 : ℕ) := by norm_num
    have h3 : (2 : ℝ) ^ (34 : ℕ) ≤ (2 : ℝ) ^ (1023 : ℕ) :=
      pow_le_pow_right₀ (by norm_num) (by decide)
    exact le_trans h1 (le_trans h2 (le_trans h3 two_pow_1023_le_posMaxFinite_binary64))
  have hmul0_err :
      |(b0 * x0).toReal - b0.toReal * x0.toReal| ≤
        ((1 + (2 : ℝ) ^ (-53 : ℤ)) ^ 1 - 1) * |b0.toReal * x0.toReal| +
          ((1 : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ 1 * (2 : ℝ) ^ (-1075 : ℤ) := by
    have h1 : |(b0 * x0).toReal - b0.toReal * x0.toReal| ≤
        Model.halfUlpAt FloatFormat.binary64 (b0.toReal * x0.toReal) :=
      ExecFloat.Binary.abs_toReal_mul_sub_le hmul0_fin
    have h2 := Model.halfUlpAt_le FloatFormat.binary64 (b0.toReal * x0.toReal)
    rw [unitRoundoff_binary64_eq, underflowError_binary64_eq] at h2
    have hη : (2 : ℝ) ^ (-1075 : ℤ) ≤ (1 + (2 : ℝ) ^ (-53 : ℤ)) * (2 : ℝ) ^ (-1075 : ℤ) :=
      le_mul_of_one_le_left (by positivity) (by norm_num)
    have hrhs : ((1 + (2 : ℝ) ^ (-53 : ℤ)) ^ 1 - 1) * |b0.toReal * x0.toReal| =
        (2 : ℝ) ^ (-53 : ℤ) * |b0.toReal * x0.toReal| := by ring
    rw [hrhs, pow_one, Nat.cast_one, one_mul]
    linarith
  let pairs : List (Binary64 × Binary64) := [(b1, x1), (b2, x2), (-a1, y1), (-a2, y2)]
  have hpairs : ∀ p ∈ pairs, ExecFloat.Binary.isFinite p.1 = true ∧ ExecFloat.Binary.isFinite p.2 = true := by
    intro p hp
    simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨hb1, hx1⟩
    · exact ⟨hb2, hx2⟩
    · exact ⟨by rw [ExecFloat.Binary.isFinite_neg]; exact ha1, hy1⟩
    · exact ⟨by rw [ExecFloat.Binary.isFinite_neg]; exact ha2, hy2⟩
  have hexact_eq :
      exactDotFold64 pairs (b0.toReal * x0.toReal) =
        b0.toReal * x0.toReal + b1.toReal * x1.toReal + b2.toReal * x2.toReal -
          a1.toReal * y1.toReal - a2.toReal * y2.toReal := by
    simp only [exactDotFold64, pairs, List.foldl_cons, List.foldl_nil,
      binary64_toReal_neg a1 ha1, binary64_toReal_neg a2 ha2]
    ring
  have habs_eq : absDotFold64 pairs |b0.toReal * x0.toReal| = P := by
    simp only [absDotFold64, pairs, List.foldl_cons, List.foldl_nil,
      binary64_toReal_neg a1 ha1, binary64_toReal_neg a2 ha2, neg_mul, abs_neg, P]
    ring
  have hP_le : P ≤ 10 * (2 : ℝ) ^ (32 : ℕ) := by
    have t0 : |b0.toReal * x0.toReal| ≤ 2 * (2 : ℝ) ^ (32 : ℕ) := by
      rw [abs_mul]; exact mul_le_mul hb0_b hx0_b (abs_nonneg _) (by norm_num)
    have t1 : |b1.toReal * x1.toReal| ≤ 2 * (2 : ℝ) ^ (32 : ℕ) := by
      rw [abs_mul]; exact mul_le_mul hb1_b hx1_b (abs_nonneg _) (by norm_num)
    have t2 : |b2.toReal * x2.toReal| ≤ 2 * (2 : ℝ) ^ (32 : ℕ) := by
      rw [abs_mul]; exact mul_le_mul hb2_b hx2_b (abs_nonneg _) (by norm_num)
    have t3 : |a1.toReal * y1.toReal| ≤ 2 * (2 : ℝ) ^ (32 : ℕ) := by
      rw [abs_mul]; exact mul_le_mul ha1_b hy1_b (abs_nonneg _) (by norm_num)
    have t4 : |a2.toReal * y2.toReal| ≤ 2 * (2 : ℝ) ^ (32 : ℕ) := by
      rw [abs_mul]; exact mul_le_mul ha2_b hy2_b (abs_nonneg _) (by norm_num)
    dsimp [P]; linarith
  have hP_nn : 0 ≤ P := by dsimp [P]; positivity
  have hbern : (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ 5 ≤ 1 + 10 * (2 : ℝ) ^ (-53 : ℤ) := by
    have h := one_add_pow_le_one_add_two_mul (u := (2 : ℝ) ^ (-53 : ℤ)) (by positivity) 5 (by norm_num)
    have h5 : (2 : ℝ) * ((5 : ℕ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ) = 10 * (2 : ℝ) ^ (-53 : ℤ) := by norm_num
    linarith
  have hpow5_le_2 : (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ 5 ≤ 2 := by
    have : 1 + 10 * (2 : ℝ) ^ (-53 : ℤ) ≤ 2 := by norm_num
    linarith
  have hlen : 1 + pairs.length = 5 := rfl
  have hmax :
      (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (1 + pairs.length) * absDotFold64 pairs |b0.toReal * x0.toReal| +
        ((1 + pairs.length : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (1 + pairs.length) *
          (2 : ℝ) ^ (-1075 : ℤ) ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
    rw [hlen, habs_eq]
    have ht1 : (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ 5 * P ≤ 2 * (10 * (2 : ℝ) ^ (32 : ℕ)) :=
      mul_le_mul hpow5_le_2 hP_le hP_nn (by norm_num)
    have hη_le1 : (2 : ℝ) ^ (-1075 : ℤ) ≤ 1 := by
      have hz := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : (-1075 : ℤ) ≤ 0)
      rw [zpow_zero] at hz
      exact hz
    have ht2 : ((5 : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ 5 * (2 : ℝ) ^ (-1075 : ℤ) ≤ 5 * 2 * 1 := by
      have h1 : ((5 : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ 5 ≤ 5 * 2 := by
        rw [Nat.cast_ofNat]; linarith
      exact mul_le_mul h1 hη_le1 (by positivity) (by norm_num)
    have hsum_le : 2 * (10 * (2 : ℝ) ^ (32 : ℕ)) + 5 * 2 * 1 ≤ (2 : ℝ) ^ (40 : ℕ) := by norm_num
    have hpow : (2 : ℝ) ^ (40 : ℕ) ≤ (2 : ℝ) ^ (1023 : ℕ) :=
      pow_le_pow_right₀ (by norm_num) (by decide)
    exact le_trans (add_le_add ht1 ht2) (le_trans hsum_le (le_trans hpow two_pow_1023_le_posMaxFinite_binary64))
  have hfold := fmaDotFold64_finite_and_error pairs (b0 * x0)
    (b0.toReal * x0.toReal) |b0.toReal * x0.toReal| 1 hmul0_fin hpairs le_rfl hmul0_err hmax
  rw [biquadStepF64_eq_fmaDotFold]
  refine ⟨hfold.1, ?_⟩
  have herr := hfold.2
  rw [hlen, hexact_eq, habs_eq] at herr
  have ht1 : ((1 + (2 : ℝ) ^ (-53 : ℤ)) ^ 5 - 1) * P ≤ 10 * (2 : ℝ) ^ (-53 : ℤ) * P :=
    mul_le_mul_of_nonneg_right (by linarith) hP_nn
  have ht2 : ((5 : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ 5 * (2 : ℝ) ^ (-1075 : ℤ) ≤
      10 * (2 : ℝ) ^ (-1075 : ℤ) := by
    have h1 : ((5 : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ 5 ≤ 10 := by
      rw [Nat.cast_ofNat]; linarith
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  exact le_trans herr (add_le_add ht1 ht2)

/-- Concrete ReplayGain 1.0 Butterworth HPF instantiation (`|b0|, |b2| ≤ 1`, `|b1| ≤ 2`,
`|a1| ≤ 2`, `|a2| ≤ 1` across all 13 sample rates; normalized audio `|x_k| ≤ 1`, `|y_k| ≤ 2`):
`isFinite = true` and absolute error `< 2^-46`. -/
theorem butterworth_biquad_replaygain_concrete
    {b0 b1 b2 a1 a2 x0 x1 x2 y1 y2 : Binary64}
    (hb0 : ExecFloat.Binary.isFinite b0 = true) (hb1 : ExecFloat.Binary.isFinite b1 = true)
    (hb2 : ExecFloat.Binary.isFinite b2 = true) (ha1 : ExecFloat.Binary.isFinite a1 = true)
    (ha2 : ExecFloat.Binary.isFinite a2 = true) (hx0 : ExecFloat.Binary.isFinite x0 = true)
    (hx1 : ExecFloat.Binary.isFinite x1 = true) (hx2 : ExecFloat.Binary.isFinite x2 = true)
    (hy1 : ExecFloat.Binary.isFinite y1 = true) (hy2 : ExecFloat.Binary.isFinite y2 = true)
    (hb0_b : |b0.toReal| ≤ 1) (hb1_b : |b1.toReal| ≤ 2) (hb2_b : |b2.toReal| ≤ 1)
    (ha1_b : |a1.toReal| ≤ 2) (ha2_b : |a2.toReal| ≤ 1)
    (hx0_b : |x0.toReal| ≤ 1) (hx1_b : |x1.toReal| ≤ 1) (hx2_b : |x2.toReal| ≤ 1)
    (hy1_b : |y1.toReal| ≤ 2) (hy2_b : |y2.toReal| ≤ 2) :
    ExecFloat.Binary.isFinite (biquadStepF64 b0 b1 b2 a1 a2 x0 x1 x2 y1 y2) = true ∧
    |(biquadStepF64 b0 b1 b2 a1 a2 x0 x1 x2 y1 y2).toReal -
      (b0.toReal * x0.toReal + b1.toReal * x1.toReal + b2.toReal * x2.toReal -
        a1.toReal * y1.toReal - a2.toReal * y2.toReal)| ≤ (2 : ℝ) ^ (-46 : ℤ) := by
  have hbase := biquadStepF64_finite_and_error hb0 hb1 hb2 ha1 ha2 hx0 hx1 hx2 hy1 hy2
    (by linarith) hb1_b (by linarith) ha1_b (by linarith)
    (by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ (32 : ℕ) by norm_num])
    (by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ (32 : ℕ) by norm_num])
    (by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ (32 : ℕ) by norm_num])
    (by linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ (32 : ℕ) by norm_num])
    (by linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ (32 : ℕ) by norm_num])
  refine ⟨hbase.1, ?_⟩
  have t0 : |b0.toReal * x0.toReal| ≤ 1 := by
    rw [abs_mul]; simpa using mul_le_mul hb0_b hx0_b (abs_nonneg _) (by norm_num)
  have t1 : |b1.toReal * x1.toReal| ≤ 2 := by
    rw [abs_mul]; simpa using mul_le_mul hb1_b hx1_b (abs_nonneg _) (by norm_num)
  have t2 : |b2.toReal * x2.toReal| ≤ 1 := by
    rw [abs_mul]; simpa using mul_le_mul hb2_b hx2_b (abs_nonneg _) (by norm_num)
  have t3 : |a1.toReal * y1.toReal| ≤ 4 := by
    rw [abs_mul]
    have h := mul_le_mul ha1_b hy1_b (abs_nonneg _) (by norm_num)
    linarith
  have t4 : |a2.toReal * y2.toReal| ≤ 2 := by
    rw [abs_mul]; simpa using mul_le_mul ha2_b hy2_b (abs_nonneg _) (by norm_num)
  have hP_le : |b0.toReal * x0.toReal| + |b1.toReal * x1.toReal| + |b2.toReal * x2.toReal| +
      |a1.toReal * y1.toReal| + |a2.toReal * y2.toReal| ≤ 10 := by linarith
  have h1 : 10 * (2 : ℝ) ^ (-53 : ℤ) * 10 + 10 * (2 : ℝ) ^ (-1075 : ℤ) ≤ (2 : ℝ) ^ (-46 : ℤ) := by
    have hsmall : 10 * (2 : ℝ) ^ (-1075 : ℤ) ≤ (2 : ℝ) ^ (-53 : ℤ) := by
      have hsplit : (2 : ℝ) ^ (-53 : ℤ) = (2 : ℝ) ^ (1022 : ℤ) * (2 : ℝ) ^ (-1075 : ℤ) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        rw [show (1022 : ℤ) + (-1075 : ℤ) = (-53 : ℤ) by decide]
      rw [hsplit]
      have h10 : (10 : ℝ) ≤ (2 : ℝ) ^ (1022 : ℤ) := by
        have h4 : (10 : ℝ) ≤ (2 : ℝ) ^ (4 : ℤ) := by norm_num
        have hpow : (2 : ℝ) ^ (4 : ℤ) ≤ (2 : ℝ) ^ (1022 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by decide)
        exact le_trans h4 hpow
      exact mul_le_mul_of_nonneg_right h10 (by positivity)
    have hmain : 101 * (2 : ℝ) ^ (-53 : ℤ) ≤ (2 : ℝ) ^ (-46 : ℤ) := by norm_num
    linarith
  have h2 := mul_le_mul_of_nonneg_left hP_le (by positivity : (0 : ℝ) ≤ 10 * (2 : ℝ) ^ (-53 : ℤ))
  linarith [hbase.2]

/-- General arbitrary-order Direct Form I explicit-FMA IIR step matching
`fp_kernels.rs:iir_df1_step_f64`. Each tap is `(b_k, x_k, a_k, y_k)`. -/
def iirDf1StepF64 (b0 x0 : Binary64)
    (taps : List (Binary64 × Binary64 × Binary64 × Binary64)) : Binary64 :=
  taps.foldl (fun acc t => (-t.2.2.1).fma t.2.2.2 (t.1.fma t.2.1 acc)) (b0 * x0)

def iirDf1Pairs (taps : List (Binary64 × Binary64 × Binary64 × Binary64)) :
    List (Binary64 × Binary64) :=
  taps.flatMap (fun t => [(t.1, t.2.1), (-t.2.2.1, t.2.2.2)])

noncomputable def exactIirDf1Real (b0 x0 : Binary64)
    (taps : List (Binary64 × Binary64 × Binary64 × Binary64)) : ℝ :=
  taps.foldl (fun acc t => acc + t.1.toReal * t.2.1.toReal - t.2.2.1.toReal * t.2.2.2.toReal)
    (b0.toReal * x0.toReal)

noncomputable def absIirDf1Real (b0 x0 : Binary64)
    (taps : List (Binary64 × Binary64 × Binary64 × Binary64)) : ℝ :=
  taps.foldl (fun acc t => acc + |t.1.toReal * t.2.1.toReal| + |t.2.2.1.toReal * t.2.2.2.toReal|)
    |b0.toReal * x0.toReal|

private theorem iirDf1StepF64_eq_fmaDotFold_aux :
    ∀ (taps : List (Binary64 × Binary64 × Binary64 × Binary64)) (acc : Binary64),
      taps.foldl (fun s t => (-t.2.2.1).fma t.2.2.2 (t.1.fma t.2.1 s)) acc =
        fmaDotFold64 (iirDf1Pairs taps) acc
  | [], acc => rfl
  | t :: ts, acc => by
      simp only [List.foldl_cons, iirDf1Pairs, List.flatMap_cons, List.cons_append,
        List.nil_append, fmaDotFold64]
      exact iirDf1StepF64_eq_fmaDotFold_aux ts _

theorem iirDf1StepF64_eq_fmaDotFold (b0 x0 : Binary64)
    (taps : List (Binary64 × Binary64 × Binary64 × Binary64)) :
    iirDf1StepF64 b0 x0 taps = fmaDotFold64 (iirDf1Pairs taps) (b0 * x0) :=
  iirDf1StepF64_eq_fmaDotFold_aux taps (b0 * x0)

private theorem iirDf1Pairs_length :
    ∀ (taps : List (Binary64 × Binary64 × Binary64 × Binary64)),
      (iirDf1Pairs taps).length = 2 * taps.length
  | [] => rfl
  | t :: ts => by
      have ih := iirDf1Pairs_length ts
      simp only [iirDf1Pairs, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil] at ih ⊢
      omega

private theorem exactIirDf1Real_eq_aux :
    ∀ (taps : List (Binary64 × Binary64 × Binary64 × Binary64)) (acc : ℝ),
      (∀ t ∈ taps, ExecFloat.Binary.isFinite t.2.2.1 = true) →
      taps.foldl (fun s t => s + t.1.toReal * t.2.1.toReal - t.2.2.1.toReal * t.2.2.2.toReal) acc =
        exactDotFold64 (iirDf1Pairs taps) acc
  | [], acc, _ => rfl
  | t :: ts, acc, htaps => by
      have ha : ExecFloat.Binary.isFinite t.2.2.1 = true := htaps t (List.mem_cons_self ..)
      have hts : ∀ q ∈ ts, ExecFloat.Binary.isFinite q.2.2.1 = true :=
        fun q hq => htaps q (List.mem_cons_of_mem t hq)
      simp only [List.foldl_cons, iirDf1Pairs, List.flatMap_cons, List.cons_append,
        List.nil_append, exactDotFold64, binary64_toReal_neg t.2.2.1 ha]
      have hstep :
          acc + t.1.toReal * t.2.1.toReal - t.2.2.1.toReal * t.2.2.2.toReal =
            -t.2.2.1.toReal * t.2.2.2.toReal + (t.1.toReal * t.2.1.toReal + acc) := by ring
      rw [hstep]
      exact exactIirDf1Real_eq_aux ts _ hts

private theorem absIirDf1Real_eq_aux :
    ∀ (taps : List (Binary64 × Binary64 × Binary64 × Binary64)) (acc : ℝ),
      (∀ t ∈ taps, ExecFloat.Binary.isFinite t.2.2.1 = true) →
      taps.foldl (fun s t => s + |t.1.toReal * t.2.1.toReal| + |t.2.2.1.toReal * t.2.2.2.toReal|) acc =
        absDotFold64 (iirDf1Pairs taps) acc
  | [], acc, _ => rfl
  | t :: ts, acc, htaps => by
      have ha : ExecFloat.Binary.isFinite t.2.2.1 = true := htaps t (List.mem_cons_self ..)
      have hts : ∀ q ∈ ts, ExecFloat.Binary.isFinite q.2.2.1 = true :=
        fun q hq => htaps q (List.mem_cons_of_mem t hq)
      simp only [List.foldl_cons, iirDf1Pairs, List.flatMap_cons, List.cons_append,
        List.nil_append, absDotFold64, binary64_toReal_neg t.2.2.1 ha, neg_mul, abs_neg]
      have hstep :
          acc + |t.1.toReal * t.2.1.toReal| + |t.2.2.1.toReal * t.2.2.2.toReal| =
            |t.2.2.1.toReal * t.2.2.2.toReal| + (|t.1.toReal * t.2.1.toReal| + acc) := by ring
      rw [hstep]
      exact absIirDf1Real_eq_aux ts _ hts

private theorem absIirDf1_foldl_ge_init :
    ∀ (taps : List (Binary64 × Binary64 × Binary64 × Binary64)) (acc : ℝ),
      acc ≤ taps.foldl (fun s t => s + |t.1.toReal * t.2.1.toReal| + |t.2.2.1.toReal * t.2.2.2.toReal|) acc
  | [], acc => le_rfl
  | t :: ts, acc => by
      simp only [List.foldl_cons]
      have h1 : acc ≤ acc + |t.1.toReal * t.2.1.toReal| + |t.2.2.1.toReal * t.2.2.2.toReal| := by
        linarith [abs_nonneg (t.1.toReal * t.2.1.toReal), abs_nonneg (t.2.2.1.toReal * t.2.2.2.toReal)]
      exact le_trans h1 (absIirDf1_foldl_ge_init ts _)

/-- O(1)-size Direct Form I explicit-FMA IIR step theorem for arbitrary filter order
`order = taps.length`. -/
theorem iirDf1StepF64_finite_and_error
    (b0 x0 : Binary64) (taps : List (Binary64 × Binary64 × Binary64 × Binary64))
    (hb0 : ExecFloat.Binary.isFinite b0 = true)
    (hx0 : ExecFloat.Binary.isFinite x0 = true)
    (htaps : ∀ t ∈ taps,
      ExecFloat.Binary.isFinite t.1 = true ∧ ExecFloat.Binary.isFinite t.2.1 = true ∧
      ExecFloat.Binary.isFinite t.2.2.1 = true ∧ ExecFloat.Binary.isFinite t.2.2.2 = true)
    (hmax :
      (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (2 * taps.length + 1) * absIirDf1Real b0 x0 taps +
        ((2 * taps.length + 1 : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (2 * taps.length + 1) *
          (2 : ℝ) ^ (-1075 : ℤ) ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary64)) :
    ExecFloat.Binary.isFinite (iirDf1StepF64 b0 x0 taps) = true ∧
    |(iirDf1StepF64 b0 x0 taps).toReal - exactIirDf1Real b0 x0 taps| ≤
      ((1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (2 * taps.length + 1) - 1) * absIirDf1Real b0 x0 taps +
        ((2 * taps.length + 1 : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (2 * taps.length + 1) *
          (2 : ℝ) ^ (-1075 : ℤ) := by
  have ha_fin : ∀ t ∈ taps, ExecFloat.Binary.isFinite t.2.2.1 = true :=
    fun t ht => (htaps t ht).2.2.1
  have hP0_le : |b0.toReal * x0.toReal| ≤ absIirDf1Real b0 x0 taps :=
    absIirDf1_foldl_ge_init taps |b0.toReal * x0.toReal|
  have hmul0_fin : ExecFloat.Binary.isFinite (b0 * x0) = true := by
    apply binary64_isFinite_mul hb0 hx0
    rw [← abs_mul]
    have h1pow : (1 : ℝ) ≤ (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (2 * taps.length + 1) :=
      one_le_pow₀ (by norm_num)
    have hP_nn : 0 ≤ absIirDf1Real b0 x0 taps := le_trans (abs_nonneg _) hP0_le
    have h1 : absIirDf1Real b0 x0 taps ≤
        (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (2 * taps.length + 1) * absIirDf1Real b0 x0 taps :=
      le_mul_of_one_le_left hP_nn h1pow
    have h2 : 0 ≤ ((2 * taps.length + 1 : ℕ) : ℝ) *
        (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (2 * taps.length + 1) * (2 : ℝ) ^ (-1075 : ℤ) := by
      positivity
    linarith
  have hmul0_err :
      |(b0 * x0).toReal - b0.toReal * x0.toReal| ≤
        ((1 + (2 : ℝ) ^ (-53 : ℤ)) ^ 1 - 1) * |b0.toReal * x0.toReal| +
          ((1 : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ 1 * (2 : ℝ) ^ (-1075 : ℤ) := by
    have h1 : |(b0 * x0).toReal - b0.toReal * x0.toReal| ≤
        Model.halfUlpAt FloatFormat.binary64 (b0.toReal * x0.toReal) :=
      ExecFloat.Binary.abs_toReal_mul_sub_le hmul0_fin
    have h2 := Model.halfUlpAt_le FloatFormat.binary64 (b0.toReal * x0.toReal)
    rw [unitRoundoff_binary64_eq, underflowError_binary64_eq] at h2
    have hη : (2 : ℝ) ^ (-1075 : ℤ) ≤ (1 + (2 : ℝ) ^ (-53 : ℤ)) * (2 : ℝ) ^ (-1075 : ℤ) :=
      le_mul_of_one_le_left (by positivity) (by norm_num)
    have hrhs : ((1 + (2 : ℝ) ^ (-53 : ℤ)) ^ 1 - 1) * |b0.toReal * x0.toReal| =
        (2 : ℝ) ^ (-53 : ℤ) * |b0.toReal * x0.toReal| := by ring
    rw [hrhs, pow_one, Nat.cast_one, one_mul]
    linarith
  have hpairs : ∀ p ∈ iirDf1Pairs taps,
      ExecFloat.Binary.isFinite p.1 = true ∧ ExecFloat.Binary.isFinite p.2 = true := by
    intro p hp
    rcases List.mem_flatMap.mp hp with ⟨t, ht, hpt⟩
    have htf := htaps t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt
    rcases hpt with rfl | rfl
    · exact ⟨htf.1, htf.2.1⟩
    · exact ⟨by rw [ExecFloat.Binary.isFinite_neg]; exact htf.2.2.1, htf.2.2.2⟩
  have hlen : 1 + (iirDf1Pairs taps).length = 2 * taps.length + 1 := by
    rw [iirDf1Pairs_length]; omega
  have habs_eq : absDotFold64 (iirDf1Pairs taps) |b0.toReal * x0.toReal| = absIirDf1Real b0 x0 taps :=
    (absIirDf1Real_eq_aux taps |b0.toReal * x0.toReal| ha_fin).symm
  have hexact_eq : exactDotFold64 (iirDf1Pairs taps) (b0.toReal * x0.toReal) = exactIirDf1Real b0 x0 taps :=
    (exactIirDf1Real_eq_aux taps (b0.toReal * x0.toReal) ha_fin).symm
  have hmax' :
      (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (1 + (iirDf1Pairs taps).length) *
        absDotFold64 (iirDf1Pairs taps) |b0.toReal * x0.toReal| +
        ((1 + (iirDf1Pairs taps).length : ℕ) : ℝ) *
          (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (1 + (iirDf1Pairs taps).length) * (2 : ℝ) ^ (-1075 : ℤ) ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
    rw [hlen, habs_eq]
    exact hmax
  have hfold := fmaDotFold64_finite_and_error (iirDf1Pairs taps) (b0 * x0)
    (b0.toReal * x0.toReal) |b0.toReal * x0.toReal| 1 hmul0_fin hpairs le_rfl hmul0_err hmax'
  rw [iirDf1StepF64_eq_fmaDotFold]
  rw [hlen, hexact_eq, habs_eq] at hfold
  exact hfold

private theorem absIirDf1Real_bound_aux :
    ∀ (taps : List (Binary64 × Binary64 × Binary64 × Binary64)) (acc B A M : ℝ),
      0 ≤ B → 0 ≤ A → 0 ≤ M →
      (∀ t ∈ taps, |t.1.toReal| ≤ B ∧ |t.2.1.toReal| ≤ M ∧
                   |t.2.2.1.toReal| ≤ A ∧ |t.2.2.2.toReal| ≤ M) →
      taps.foldl (fun s t => s + |t.1.toReal * t.2.1.toReal| + |t.2.2.1.toReal * t.2.2.2.toReal|) acc ≤
        acc + (taps.length : ℝ) * (B + A) * M
  | [], acc, _, _, _, _, _, _, _ => by simp
  | t :: ts, acc, B, A, M, hB, hA, hM, htaps => by
      simp only [List.foldl_cons, List.length_cons]
      have ht := htaps t (List.mem_cons_self ..)
      have hts := fun q hq => htaps q (List.mem_cons_of_mem t hq)
      have hb : |t.1.toReal * t.2.1.toReal| ≤ B * M := by
        rw [abs_mul]; exact mul_le_mul ht.1 ht.2.1 (abs_nonneg _) hB
      have ha : |t.2.2.1.toReal * t.2.2.2.toReal| ≤ A * M := by
        rw [abs_mul]; exact mul_le_mul ht.2.2.1 ht.2.2.2 (abs_nonneg _) hA
      have ih := absIirDf1Real_bound_aux ts
        (acc + |t.1.toReal * t.2.1.toReal| + |t.2.2.1.toReal * t.2.2.2.toReal|) B A M hB hA hM hts
      push_cast
      linarith

/-- Concrete 10th-order ReplayGain 1.0 Yule-Walker IIR step instantiation (`order = 10`,
covering ALL 13 sample-rate tables `8000`..`48000` Hz where `max |b_k| ≤ 1` and
`max |a_k| ≤ 14`, for arbitrary bounded audio state `|x_k|, |y_k| ≤ M ≤ 2^32`):
proves `isFinite = true` and error `≤ 42 * 2^-53 * P + 42 * 2^-1075`. -/
theorem yuleWalker10_step_finite_and_error
    {b0 x0 : Binary64} {taps : List (Binary64 × Binary64 × Binary64 × Binary64)} {M : ℝ}
    (hord : taps.length = 10)
    (hM0 : 0 ≤ M) (hM : M ≤ (2 : ℝ) ^ (32 : ℕ))
    (hb0 : ExecFloat.Binary.isFinite b0 = true) (hb0_b : |b0.toReal| ≤ 1)
    (hx0 : ExecFloat.Binary.isFinite x0 = true) (hx0_b : |x0.toReal| ≤ M)
    (htaps : ∀ t ∈ taps,
      ExecFloat.Binary.isFinite t.1 = true ∧ ExecFloat.Binary.isFinite t.2.1 = true ∧
      ExecFloat.Binary.isFinite t.2.2.1 = true ∧ ExecFloat.Binary.isFinite t.2.2.2 = true ∧
      |t.1.toReal| ≤ 1 ∧ |t.2.1.toReal| ≤ M ∧ |t.2.2.1.toReal| ≤ 14 ∧ |t.2.2.2.toReal| ≤ M) :
    ExecFloat.Binary.isFinite (iirDf1StepF64 b0 x0 taps) = true ∧
    |(iirDf1StepF64 b0 x0 taps).toReal - exactIirDf1Real b0 x0 taps| ≤
      42 * (2 : ℝ) ^ (-53 : ℤ) * absIirDf1Real b0 x0 taps + 42 * (2 : ℝ) ^ (-1075 : ℤ) := by
  have hP0_le : |b0.toReal * x0.toReal| ≤ M := by
    rw [abs_mul]; simpa using mul_le_mul hb0_b hx0_b (abs_nonneg _) (by norm_num)
  have hP_le : absIirDf1Real b0 x0 taps ≤ 151 * (2 : ℝ) ^ (32 : ℕ) := by
    unfold absIirDf1Real
    have h1 := absIirDf1Real_bound_aux taps |b0.toReal * x0.toReal| 1 14 M
      (by norm_num) (by norm_num) hM0
      (fun t ht => by have h := htaps t ht; exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩)
    rw [hord] at h1
    have h10 : ((10 : ℕ) : ℝ) * ((1 : ℝ) + 14) * M = 150 * M := by norm_num
    rw [h10] at h1
    linarith
  have hP_nn : 0 ≤ absIirDf1Real b0 x0 taps :=
    le_trans (abs_nonneg _) (absIirDf1_foldl_ge_init taps |b0.toReal * x0.toReal|)
  have hbern : (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ 21 ≤ 1 + 42 * (2 : ℝ) ^ (-53 : ℤ) := by
    have h := one_add_pow_le_one_add_two_mul (u := (2 : ℝ) ^ (-53 : ℤ)) (by positivity) 21 (by norm_num)
    have h21 : (2 : ℝ) * ((21 : ℕ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ) = 42 * (2 : ℝ) ^ (-53 : ℤ) := by norm_num
    linarith
  have hpow21_le_2 : (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ 21 ≤ 2 := by
    have : 1 + 42 * (2 : ℝ) ^ (-53 : ℤ) ≤ 2 := by norm_num
    linarith
  have h21_eq : 2 * taps.length + 1 = 21 := by rw [hord]
  have hmax :
      (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (2 * taps.length + 1) * absIirDf1Real b0 x0 taps +
        ((2 * taps.length + 1 : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (2 * taps.length + 1) *
          (2 : ℝ) ^ (-1075 : ℤ) ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
    rw [h21_eq]
    have ht1 : (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ 21 * absIirDf1Real b0 x0 taps ≤
        2 * (151 * (2 : ℝ) ^ (32 : ℕ)) :=
      mul_le_mul hpow21_le_2 hP_le hP_nn (by norm_num)
    have hη_le1 : (2 : ℝ) ^ (-1075 : ℤ) ≤ 1 := by
      have hz := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : (-1075 : ℤ) ≤ 0)
      rw [zpow_zero] at hz
      exact hz
    have ht2 : ((21 : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ 21 * (2 : ℝ) ^ (-1075 : ℤ) ≤ 21 * 2 * 1 := by
      have h1 : ((21 : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ 21 ≤ 21 * 2 := by
        rw [Nat.cast_ofNat]; linarith
      exact mul_le_mul h1 hη_le1 (by positivity) (by norm_num)
    have hsum_le : 2 * (151 * (2 : ℝ) ^ (32 : ℕ)) + 21 * 2 * 1 ≤ (2 : ℝ) ^ (42 : ℕ) := by norm_num
    have hpow : (2 : ℝ) ^ (42 : ℕ) ≤ (2 : ℝ) ^ (1023 : ℕ) :=
      pow_le_pow_right₀ (by norm_num) (by decide)
    exact le_trans (add_le_add ht1 ht2) (le_trans hsum_le (le_trans hpow two_pow_1023_le_posMaxFinite_binary64))
  have hbase := iirDf1StepF64_finite_and_error b0 x0 taps hb0 hx0
    (fun t ht => by have h := htaps t ht; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) hmax
  refine ⟨hbase.1, ?_⟩
  have herr := hbase.2
  rw [h21_eq] at herr
  have ht1 : ((1 + (2 : ℝ) ^ (-53 : ℤ)) ^ 21 - 1) * absIirDf1Real b0 x0 taps ≤
      42 * (2 : ℝ) ^ (-53 : ℤ) * absIirDf1Real b0 x0 taps :=
    mul_le_mul_of_nonneg_right (by linarith) hP_nn
  have ht2 : ((21 : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ 21 * (2 : ℝ) ^ (-1075 : ℤ) ≤
      42 * (2 : ℝ) ^ (-1075 : ℤ) := by
    have h1 : ((21 : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ 21 ≤ 42 := by
      rw [Nat.cast_ofNat]; linarith
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  exact le_trans herr (add_le_add ht1 ht2)

/-- Upstream C unfused ReplayGain filter recurrence (`replaygain_analysis.c:289-297`):
`y = b0 * x0; for k: y = y + (b_k * x_k - a_k * y_k)`. -/
def iirUnfusedStepF64 (b0 x0 : Binary64)
    (taps : List (Binary64 × Binary64 × Binary64 × Binary64)) : Binary64 :=
  taps.foldl (fun acc t => acc + (t.1 * t.2.1 - t.2.2.1 * t.2.2.2)) (b0 * x0)

private theorem iirUnfused_loop_finite_and_error :
    ∀ (taps : List (Binary64 × Binary64 × Binary64 × Binary64)) (acc : Binary64)
      (exactAcc P0 : ℝ) (k0 : ℕ),
      ExecFloat.Binary.isFinite acc = true →
      (∀ t ∈ taps,
        ExecFloat.Binary.isFinite t.1 = true ∧ ExecFloat.Binary.isFinite t.2.1 = true ∧
        ExecFloat.Binary.isFinite t.2.2.1 = true ∧ ExecFloat.Binary.isFinite t.2.2.2 = true) →
      |exactAcc| ≤ P0 →
      |acc.toReal - exactAcc| ≤
        ((1 + (2 : ℝ) ^ (-53 : ℤ)) ^ k0 - 1) * P0 +
          (k0 : ℝ) * (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ k0 * (2 : ℝ) ^ (-1075 : ℤ) →
      (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (k0 + 3 * taps.length) *
        taps.foldl (fun s t => s + |t.1.toReal * t.2.1.toReal| + |t.2.2.1.toReal * t.2.2.2.toReal|) P0 +
          ((k0 + 3 * taps.length : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (k0 + 3 * taps.length) *
            (2 : ℝ) ^ (-1075 : ℤ) ≤
        Model.toReal (Model.posMaxFinite FloatFormat.binary64) →
      ExecFloat.Binary.isFinite (taps.foldl (fun s t => s + (t.1 * t.2.1 - t.2.2.1 * t.2.2.2)) acc) = true ∧
      |(taps.foldl (fun s t => s + (t.1 * t.2.1 - t.2.2.1 * t.2.2.2)) acc).toReal -
        taps.foldl (fun s t => s + t.1.toReal * t.2.1.toReal - t.2.2.1.toReal * t.2.2.2.toReal) exactAcc| ≤
        ((1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (k0 + 3 * taps.length) - 1) *
          taps.foldl (fun s t => s + |t.1.toReal * t.2.1.toReal| + |t.2.2.1.toReal * t.2.2.2.toReal|) P0 +
          ((k0 + 3 * taps.length : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (k0 + 3 * taps.length) *
            (2 : ℝ) ^ (-1075 : ℤ)
  | [], acc, exactAcc, P0, k0, hacc, _, _, herr, _ => ⟨hacc, herr⟩
  | t :: ts, acc, exactAcc, P0, k0, hacc, htaps, hexact, herr, hmax => by
      set u : ℝ := (2 : ℝ) ^ (-53 : ℤ)
      set η : ℝ := (2 : ℝ) ^ (-1075 : ℤ)
      have hu : 0 ≤ u := by positivity
      have hη : 0 ≤ η := by positivity
      have h1u : (1 : ℝ) ≤ 1 + u := by linarith
      have hP0 : 0 ≤ P0 := le_trans (abs_nonneg exactAcc) hexact
      have ht := htaps t (List.mem_cons_self ..)
      have hts := fun q hq => htaps q (List.mem_cons_of_mem t hq)
      set px : ℝ := t.1.toReal * t.2.1.toReal
      set py : ℝ := t.2.2.1.toReal * t.2.2.2.toReal
      set P1 : ℝ := P0 + |px| + |py|
      set exact1 : ℝ := exactAcc + px - py
      have hP1_nn : 0 ≤ P1 := by dsimp [P1]; positivity
      have hP1_le_tot : P1 ≤
          (t :: ts).foldl (fun s q => s + |q.1.toReal * q.2.1.toReal| + |q.2.2.1.toReal * q.2.2.2.toReal|) P0 :=
        absIirDf1_foldl_ge_init ts P1
      set K : ℕ := k0 + 3 * (t :: ts).length
      have hK_ge2 : k0 + 2 ≤ K := by simp only [K, List.length_cons]; omega
      have hmax_K : (1 + u) ^ K * P1 + (K : ℝ) * (1 + u) ^ K * η ≤
          Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
        have h1 : (1 + u) ^ K * P1 ≤
            (1 + u) ^ K * (t :: ts).foldl (fun s q => s + |q.1.toReal * q.2.1.toReal| + |q.2.2.1.toReal * q.2.2.2.toReal|) P0 :=
          mul_le_mul_of_nonneg_left hP1_le_tot (pow_nonneg (by linarith) _)
        linarith
      have hbx_fin : ExecFloat.Binary.isFinite (t.1 * t.2.1) = true := by
        apply binary64_isFinite_mul ht.1 ht.2.1
        rw [← abs_mul]
        have h1 : |px| ≤ P1 := by dsimp [P1]; linarith [abs_nonneg py]
        have h2 : P1 ≤ (1 + u) ^ K * P1 := le_mul_of_one_le_left hP1_nn (one_le_pow₀ h1u)
        have h3 : 0 ≤ (K : ℝ) * (1 + u) ^ K * η := by positivity
        linarith
      have hbx_err : |(t.1 * t.2.1).toReal - px| ≤ u * |px| + η := by
        have h1 : |(t.1 * t.2.1).toReal - px| ≤ Model.halfUlpAt FloatFormat.binary64 px :=
          ExecFloat.Binary.abs_toReal_mul_sub_le hbx_fin
        have h2 := Model.halfUlpAt_le FloatFormat.binary64 px
        rw [unitRoundoff_binary64_eq, underflowError_binary64_eq] at h2
        exact le_trans h1 h2
      have hay_fin : ExecFloat.Binary.isFinite (t.2.2.1 * t.2.2.2) = true := by
        apply binary64_isFinite_mul ht.2.2.1 ht.2.2.2
        rw [← abs_mul]
        have h1 : |py| ≤ P1 := by dsimp [P1]; linarith [abs_nonneg px]
        have h2 : P1 ≤ (1 + u) ^ K * P1 := le_mul_of_one_le_left hP1_nn (one_le_pow₀ h1u)
        have h3 : 0 ≤ (K : ℝ) * (1 + u) ^ K * η := by positivity
        linarith
      have hay_err : |(t.2.2.1 * t.2.2.2).toReal - py| ≤ u * |py| + η := by
        have h1 : |(t.2.2.1 * t.2.2.2).toReal - py| ≤ Model.halfUlpAt FloatFormat.binary64 py :=
          ExecFloat.Binary.abs_toReal_mul_sub_le hay_fin
        have h2 := Model.halfUlpAt_le FloatFormat.binary64 py
        rw [unitRoundoff_binary64_eq, underflowError_binary64_eq] at h2
        exact le_trans h1 h2
      have hbx_abs : |(t.1 * t.2.1).toReal| ≤ (1 + u) * |px| + η := by
        have := abs_add_le px ((t.1 * t.2.1).toReal - px)
        rw [add_sub_cancel] at this
        linarith
      have hay_abs : |(t.2.2.1 * t.2.2.2).toReal| ≤ (1 + u) * |py| + η := by
        have := abs_add_le py ((t.2.2.1 * t.2.2.2).toReal - py)
        rw [add_sub_cancel] at this
        linarith
      have hsub_fin : ExecFloat.Binary.isFinite (t.1 * t.2.1 - t.2.2.1 * t.2.2.2) = true := by
        apply binary64_isFinite_sub hbx_fin hay_fin
        have h1 : |(t.1 * t.2.1).toReal| + |(t.2.2.1 * t.2.2.2).toReal| ≤
            (1 + u) * (|px| + |py|) + 2 * η := by linarith
        have hpow1 : (1 + u) ^ 1 ≤ (1 + u) ^ K := pow_le_pow_right₀ h1u (by omega)
        have h2 : (1 + u) * (|px| + |py|) ≤ (1 + u) ^ K * P1 := by
          have hxy : |px| + |py| ≤ P1 := by dsimp [P1]; linarith
          have hm := mul_le_mul hpow1 hxy (add_nonneg (abs_nonneg _) (abs_nonneg _)) (pow_nonneg (by linarith) _)
          rwa [pow_one] at hm
        have h3 : 2 * η ≤ (K : ℝ) * (1 + u) ^ K * η := by
          have h2K : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 2 ≤ K by omega)
          have h2le : (2 : ℝ) ≤ (K : ℝ) * (1 + u) ^ K :=
            le_trans h2K (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ h1u))
          exact mul_le_mul_of_nonneg_right h2le hη
        linarith
      have hsub_err :
          |(t.1 * t.2.1 - t.2.2.1 * t.2.2.2).toReal - (px - py)| ≤
            ((1 + u) ^ 2 - 1) * (|px| + |py|) + 2 * (1 + u) ^ 2 * η := by
        have hdiff_abs : |(t.1 * t.2.1).toReal - (t.2.2.1 * t.2.2.2).toReal| ≤
            (1 + u) * (|px| + |py|) + 2 * η := by
          have := abs_sub (t.1 * t.2.1).toReal (t.2.2.1 * t.2.2.2).toReal
          linarith
        have htri : |(t.1 * t.2.1 - t.2.2.1 * t.2.2.2).toReal - (px - py)| ≤
            |(t.1 * t.2.1 - t.2.2.1 * t.2.2.2).toReal - ((t.1 * t.2.1).toReal - (t.2.2.1 * t.2.2.2).toReal)| +
              |(t.1 * t.2.1).toReal - px| + |(t.2.2.1 * t.2.2.2).toReal - py| := by
          have hsp : (t.1 * t.2.1 - t.2.2.1 * t.2.2.2).toReal - (px - py) =
              ((t.1 * t.2.1 - t.2.2.1 * t.2.2.2).toReal - ((t.1 * t.2.1).toReal - (t.2.2.1 * t.2.2.2).toReal)) +
              (((t.1 * t.2.1).toReal - px) - ((t.2.2.1 * t.2.2.2).toReal - py)) := by ring
          rw [hsp]
          have htri1 := abs_add_le
            ((t.1 * t.2.1 - t.2.2.1 * t.2.2.2).toReal - ((t.1 * t.2.1).toReal - (t.2.2.1 * t.2.2.2).toReal))
            (((t.1 * t.2.1).toReal - px) - ((t.2.2.1 * t.2.2.2).toReal - py))
          have htri2 := abs_sub ((t.1 * t.2.1).toReal - px) ((t.2.2.1 * t.2.2.2).toReal - py)
          linarith
        have hsub_exact_u :
            |(t.1 * t.2.1 - t.2.2.1 * t.2.2.2).toReal - ((t.1 * t.2.1).toReal - (t.2.2.1 * t.2.2.2).toReal)| ≤
              u * |(t.1 * t.2.1).toReal - (t.2.2.1 * t.2.2.2).toReal| := by
          unfold ExecFloat.Binary.toReal
          rw [ExecFloat.Binary.toModel_hSub]
          have hfin_m : Model.isFinite (Model.sub (ExecFloat.Binary.toModel (t.1 * t.2.1))
              (ExecFloat.Binary.toModel (t.2.2.1 * t.2.2.2))) = true := by
            unfold ExecFloat.Binary.isFinite at hsub_fin
            rw [ExecFloat.Binary.toModel_hSub] at hsub_fin
            exact hsub_fin
          have h :
              |Model.toReal (Model.sub (ExecFloat.Binary.toModel (t.1 * t.2.1))
                  (ExecFloat.Binary.toModel (t.2.2.1 * t.2.2.2))) -
                (Model.toReal (ExecFloat.Binary.toModel (t.1 * t.2.1)) -
                  Model.toReal (ExecFloat.Binary.toModel (t.2.2.1 * t.2.2.2)))| ≤
                Model.unitRoundoffAt FloatFormat.binary64 *
                  |Model.toReal (ExecFloat.Binary.toModel (t.1 * t.2.1)) -
                    Model.toReal (ExecFloat.Binary.toModel (t.2.2.1 * t.2.2.2))| :=
            Model.abs_toReal_sub_sub_le_unitRoundoffAt
              (ExecFloat.Binary.toModel (t.1 * t.2.1)) (ExecFloat.Binary.toModel (t.2.2.1 * t.2.2.2))
              (by decide) hfin_m
          rw [unitRoundoff_binary64_eq] at h
          exact h
        have hu_mul : u * |(t.1 * t.2.1).toReal - (t.2.2.1 * t.2.2.2).toReal| ≤
            u * ((1 + u) * (|px| + |py|) + 2 * η) :=
          mul_le_mul_of_nonneg_left hdiff_abs hu
        have halg_sub : u * ((1 + u) * (|px| + |py|) + 2 * η) + u * |px| + u * |py| + 2 * η =
            ((1 + u) ^ 2 - 1) * (|px| + |py|) + 2 * (1 + u) * η := by ring
        have h2u_le : 2 * (1 + u) * η ≤ 2 * (1 + u) ^ 2 * η := by
          have h1 : 2 * (1 + u) ≤ 2 * (1 + u) ^ 2 := by
            have hdiff : 2 * (1 + u) ^ 2 - 2 * (1 + u) = 2 * u * (1 + u) := by ring
            have hnn : 0 ≤ 2 * u * (1 + u) := by positivity
            linarith
          exact mul_le_mul_of_nonneg_right h1 hη
        linarith
      set d := t.1 * t.2.1 - t.2.2.1 * t.2.2.2
      have hd_abs : |d.toReal| ≤ (1 + u) ^ 2 * (|px| + |py|) + 2 * (1 + u) ^ 2 * η := by
        have h1 : |px - py| ≤ |px| + |py| := abs_sub px py
        have h2 := abs_add_le (px - py) (d.toReal - (px - py))
        rw [add_sub_cancel] at h2
        linarith
      have hacc_abs : |acc.toReal| ≤ (1 + u) ^ k0 * P0 + (k0 : ℝ) * (1 + u) ^ k0 * η := by
        have h2 := abs_add_le exactAcc (acc.toReal - exactAcc)
        rw [add_sub_cancel] at h2
        linarith
      have hpow_k2 : (1 + u) ^ k0 ≤ (1 + u) ^ (k0 + 2) := pow_le_pow_right₀ h1u (by omega)
      have hpow_2k : (1 + u) ^ 2 ≤ (1 + u) ^ (k0 + 2) := pow_le_pow_right₀ h1u (by omega)
      have hsum_abs : |acc.toReal| + |d.toReal| ≤
          (1 + u) ^ (k0 + 2) * P1 + ((k0 + 2 : ℕ) : ℝ) * (1 + u) ^ (k0 + 2) * η := by
        have ht1 : (1 + u) ^ k0 * P0 ≤ (1 + u) ^ (k0 + 2) * P0 :=
          mul_le_mul_of_nonneg_right hpow_k2 hP0
        have ht2 : (1 + u) ^ 2 * (|px| + |py|) ≤ (1 + u) ^ (k0 + 2) * (|px| + |py|) :=
          mul_le_mul_of_nonneg_right hpow_2k (add_nonneg (abs_nonneg _) (abs_nonneg _))
        have ht3 : (k0 : ℝ) * (1 + u) ^ k0 * η ≤ (k0 : ℝ) * (1 + u) ^ (k0 + 2) * η := by
          have := mul_le_mul_of_nonneg_left hpow_k2 (Nat.cast_nonneg k0)
          exact mul_le_mul_of_nonneg_right this hη
        have ht4 : 2 * (1 + u) ^ 2 * η ≤ 2 * (1 + u) ^ (k0 + 2) * η := by
          have := mul_le_mul_of_nonneg_left hpow_2k (by norm_num : (0 : ℝ) ≤ 2)
          exact mul_le_mul_of_nonneg_right this hη
        have hcast : ((k0 + 2 : ℕ) : ℝ) * (1 + u) ^ (k0 + 2) * η =
            (k0 : ℝ) * (1 + u) ^ (k0 + 2) * η + 2 * (1 + u) ^ (k0 + 2) * η := by
          push_cast; ring
        have hP1e : (1 + u) ^ (k0 + 2) * P1 =
            (1 + u) ^ (k0 + 2) * P0 + (1 + u) ^ (k0 + 2) * (|px| + |py|) := by
          simp [P1]; ring
        linarith
      have hadd_fin : ExecFloat.Binary.isFinite (acc + d) = true := by
        apply binary64_isFinite_add hacc hsub_fin
        have hpow_le : (1 + u) ^ (k0 + 2) ≤ (1 + u) ^ K := pow_le_pow_right₀ h1u hK_ge2
        have hcast_le : ((k0 + 2 : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK_ge2
        have ht1 : (1 + u) ^ (k0 + 2) * P1 ≤ (1 + u) ^ K * P1 :=
          mul_le_mul_of_nonneg_right hpow_le hP1_nn
        have ht2 : ((k0 + 2 : ℕ) : ℝ) * (1 + u) ^ (k0 + 2) * η ≤ (K : ℝ) * (1 + u) ^ K * η := by
          have := mul_le_mul hcast_le hpow_le (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_right this hη
        linarith
      have hadd_exact_u : |(acc + d).toReal - (acc.toReal + d.toReal)| ≤ u * |acc.toReal + d.toReal| := by
        unfold ExecFloat.Binary.toReal
        rw [ExecFloat.Binary.toModel_hAdd]
        have hfin_m : Model.isFinite (Model.add (ExecFloat.Binary.toModel acc)
            (ExecFloat.Binary.toModel d)) = true := by
          unfold ExecFloat.Binary.isFinite at hadd_fin
          rw [ExecFloat.Binary.toModel_hAdd] at hadd_fin
          exact hadd_fin
        have h :
            |Model.toReal (Model.add (ExecFloat.Binary.toModel acc) (ExecFloat.Binary.toModel d)) -
              (Model.toReal (ExecFloat.Binary.toModel acc) + Model.toReal (ExecFloat.Binary.toModel d))| ≤
              Model.unitRoundoffAt FloatFormat.binary64 *
                |Model.toReal (ExecFloat.Binary.toModel acc) + Model.toReal (ExecFloat.Binary.toModel d)| :=
          Model.abs_toReal_add_sub_le_unitRoundoffAt
            (ExecFloat.Binary.toModel acc) (ExecFloat.Binary.toModel d) (by decide) hfin_m
        rw [unitRoundoff_binary64_eq] at h
        exact h
      have hacc_d_err : |(acc.toReal + d.toReal) - exact1| ≤
          ((1 + u) ^ (k0 + 2) - 1) * P1 + ((k0 + 2 : ℕ) : ℝ) * (1 + u) ^ (k0 + 2) * η := by
        have htri : |(acc.toReal + d.toReal) - exact1| ≤ |acc.toReal - exactAcc| + |d.toReal - (px - py)| := by
          have hsp : (acc.toReal + d.toReal) - exact1 = (acc.toReal - exactAcc) + (d.toReal - (px - py)) := by
            simp [exact1]; ring
          rw [hsp]; exact abs_add_le _ _
        have ht1 : ((1 + u) ^ k0 - 1) * P0 ≤ ((1 + u) ^ (k0 + 2) - 1) * P0 :=
          mul_le_mul_of_nonneg_right (by linarith) hP0
        have ht2 : ((1 + u) ^ 2 - 1) * (|px| + |py|) ≤ ((1 + u) ^ (k0 + 2) - 1) * (|px| + |py|) :=
          mul_le_mul_of_nonneg_right (by linarith) (add_nonneg (abs_nonneg _) (abs_nonneg _))
        have ht3 : (k0 : ℝ) * (1 + u) ^ k0 * η ≤ (k0 : ℝ) * (1 + u) ^ (k0 + 2) * η := by
          have := mul_le_mul_of_nonneg_left hpow_k2 (Nat.cast_nonneg k0)
          exact mul_le_mul_of_nonneg_right this hη
        have ht4 : 2 * (1 + u) ^ 2 * η ≤ 2 * (1 + u) ^ (k0 + 2) * η := by
          have := mul_le_mul_of_nonneg_left hpow_2k (by norm_num : (0 : ℝ) ≤ 2)
          exact mul_le_mul_of_nonneg_right this hη
        have hcast : ((k0 + 2 : ℕ) : ℝ) * (1 + u) ^ (k0 + 2) * η =
            (k0 : ℝ) * (1 + u) ^ (k0 + 2) * η + 2 * (1 + u) ^ (k0 + 2) * η := by
          push_cast; ring
        have hP1e : ((1 + u) ^ (k0 + 2) - 1) * P1 =
            ((1 + u) ^ (k0 + 2) - 1) * P0 + ((1 + u) ^ (k0 + 2) - 1) * (|px| + |py|) := by
          simp [P1]; ring
        linarith
      have harg_le : |acc.toReal + d.toReal| ≤
          (1 + u) ^ (k0 + 2) * P1 + ((k0 + 2 : ℕ) : ℝ) * (1 + u) ^ (k0 + 2) * η :=
        le_trans (abs_add_le acc.toReal d.toReal) hsum_abs
      have herr1 : |(acc + d).toReal - exact1| ≤
          ((1 + u) ^ (k0 + 3) - 1) * P1 + ((k0 + 3 : ℕ) : ℝ) * (1 + u) ^ (k0 + 3) * η := by
        have htri : |(acc + d).toReal - exact1| ≤
            |(acc + d).toReal - (acc.toReal + d.toReal)| + |(acc.toReal + d.toReal) - exact1| := by
          have hsp : (acc + d).toReal - exact1 =
              ((acc + d).toReal - (acc.toReal + d.toReal)) + ((acc.toReal + d.toReal) - exact1) := by ring
          rw [hsp]; exact abs_add_le _ _
        have hu_arg : u * |acc.toReal + d.toReal| ≤
            u * ((1 + u) ^ (k0 + 2) * P1 + ((k0 + 2 : ℕ) : ℝ) * (1 + u) ^ (k0 + 2) * η) :=
          mul_le_mul_of_nonneg_left harg_le hu
        have halg :
            u * ((1 + u) ^ (k0 + 2) * P1 + ((k0 + 2 : ℕ) : ℝ) * (1 + u) ^ (k0 + 2) * η) +
              (((1 + u) ^ (k0 + 2) - 1) * P1 + ((k0 + 2 : ℕ) : ℝ) * (1 + u) ^ (k0 + 2) * η) =
            ((1 + u) ^ (k0 + 3) - 1) * P1 + ((k0 + 2 : ℕ) : ℝ) * (1 + u) ^ (k0 + 3) * η := by
          rw [show k0 + 3 = (k0 + 2) + 1 by omega, pow_succ]; ring
        have hextra : (0 : ℝ) ≤ (1 + u) ^ (k0 + 3) * η := by positivity
        have hcast : ((k0 + 3 : ℕ) : ℝ) * (1 + u) ^ (k0 + 3) * η =
            ((k0 + 2 : ℕ) : ℝ) * (1 + u) ^ (k0 + 3) * η + (1 + u) ^ (k0 + 3) * η := by
          push_cast; ring
        linarith
      have hexact1 : |exact1| ≤ P1 := by
        have h1 : |exactAcc + px - py| ≤ |exactAcc + px| + |py| := abs_sub _ _
        have h2 : |exactAcc + px| ≤ |exactAcc| + |px| := abs_add_le _ _
        dsimp [exact1, P1]; linarith
      have hlen : k0 + 3 * (t :: ts).length = (k0 + 3) + 3 * ts.length := by
        simp only [List.length_cons]; omega
      have hmax' :
          (1 + u) ^ ((k0 + 3) + 3 * ts.length) *
            ts.foldl (fun s q => s + |q.1.toReal * q.2.1.toReal| + |q.2.2.1.toReal * q.2.2.2.toReal|) P1 +
            (((k0 + 3) + 3 * ts.length : ℕ) : ℝ) * (1 + u) ^ ((k0 + 3) + 3 * ts.length) * η ≤
          Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
        rw [← hlen]
        exact hmax
      have hrec := iirUnfused_loop_finite_and_error ts (acc + d) exact1 P1 (k0 + 3)
        hadd_fin hts hexact1 herr1 hmax'
      rw [← hlen] at hrec
      exact hrec

/-- O(1)-size theorem for upstream C's unfused ReplayGain IIR loop (`replaygain_analysis.c:289-297`)
proving `isFinite = true` and a rigorous cumulative error bound for arbitrary filter order. -/
theorem iirUnfusedStepF64_finite_and_error
    (b0 x0 : Binary64) (taps : List (Binary64 × Binary64 × Binary64 × Binary64))
    (hb0 : ExecFloat.Binary.isFinite b0 = true)
    (hx0 : ExecFloat.Binary.isFinite x0 = true)
    (htaps : ∀ t ∈ taps,
      ExecFloat.Binary.isFinite t.1 = true ∧ ExecFloat.Binary.isFinite t.2.1 = true ∧
      ExecFloat.Binary.isFinite t.2.2.1 = true ∧ ExecFloat.Binary.isFinite t.2.2.2 = true)
    (hmax :
      (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (3 * taps.length + 1) * absIirDf1Real b0 x0 taps +
        ((3 * taps.length + 1 : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (3 * taps.length + 1) *
          (2 : ℝ) ^ (-1075 : ℤ) ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary64)) :
    ExecFloat.Binary.isFinite (iirUnfusedStepF64 b0 x0 taps) = true ∧
    |(iirUnfusedStepF64 b0 x0 taps).toReal - exactIirDf1Real b0 x0 taps| ≤
      ((1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (3 * taps.length + 1) - 1) * absIirDf1Real b0 x0 taps +
        ((3 * taps.length + 1 : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (3 * taps.length + 1) *
          (2 : ℝ) ^ (-1075 : ℤ) := by
  have hP0_le : |b0.toReal * x0.toReal| ≤ absIirDf1Real b0 x0 taps :=
    absIirDf1_foldl_ge_init taps |b0.toReal * x0.toReal|
  have hmul0_fin : ExecFloat.Binary.isFinite (b0 * x0) = true := by
    apply binary64_isFinite_mul hb0 hx0
    rw [← abs_mul]
    have h1pow : (1 : ℝ) ≤ (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (3 * taps.length + 1) :=
      one_le_pow₀ (by norm_num)
    have hP_nn : 0 ≤ absIirDf1Real b0 x0 taps := le_trans (abs_nonneg _) hP0_le
    have h1 : absIirDf1Real b0 x0 taps ≤
        (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (3 * taps.length + 1) * absIirDf1Real b0 x0 taps :=
      le_mul_of_one_le_left hP_nn h1pow
    have h2 : 0 ≤ ((3 * taps.length + 1 : ℕ) : ℝ) *
        (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (3 * taps.length + 1) * (2 : ℝ) ^ (-1075 : ℤ) := by
      positivity
    linarith
  have hmul0_err :
      |(b0 * x0).toReal - b0.toReal * x0.toReal| ≤
        ((1 + (2 : ℝ) ^ (-53 : ℤ)) ^ 1 - 1) * |b0.toReal * x0.toReal| +
          ((1 : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ 1 * (2 : ℝ) ^ (-1075 : ℤ) := by
    have h1 : |(b0 * x0).toReal - b0.toReal * x0.toReal| ≤
        Model.halfUlpAt FloatFormat.binary64 (b0.toReal * x0.toReal) :=
      ExecFloat.Binary.abs_toReal_mul_sub_le hmul0_fin
    have h2 := Model.halfUlpAt_le FloatFormat.binary64 (b0.toReal * x0.toReal)
    rw [unitRoundoff_binary64_eq, underflowError_binary64_eq] at h2
    have hη : (2 : ℝ) ^ (-1075 : ℤ) ≤ (1 + (2 : ℝ) ^ (-53 : ℤ)) * (2 : ℝ) ^ (-1075 : ℤ) :=
      le_mul_of_one_le_left (by positivity) (by norm_num)
    have hrhs : ((1 + (2 : ℝ) ^ (-53 : ℤ)) ^ 1 - 1) * |b0.toReal * x0.toReal| =
        (2 : ℝ) ^ (-53 : ℤ) * |b0.toReal * x0.toReal| := by ring
    rw [hrhs, pow_one, Nat.cast_one, one_mul]
    linarith
  have hcomm : 1 + 3 * taps.length = 3 * taps.length + 1 := Nat.add_comm ..
  have hmax' :
      (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (1 + 3 * taps.length) *
        taps.foldl (fun s t => s + |t.1.toReal * t.2.1.toReal| + |t.2.2.1.toReal * t.2.2.2.toReal|) |b0.toReal * x0.toReal| +
        ((1 + 3 * taps.length : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (1 + 3 * taps.length) *
          (2 : ℝ) ^ (-1075 : ℤ) ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
    rw [hcomm]; exact hmax
  have hres := iirUnfused_loop_finite_and_error taps (b0 * x0)
    (b0.toReal * x0.toReal) |b0.toReal * x0.toReal| 1 hmul0_fin htaps le_rfl hmul0_err hmax'
  rw [hcomm] at hres
  exact hres

/-! ## Section 4: Domain C — ReplayGain Synthesis Gain-Scaling & 6 dB `tanh` Hard Limiter -/

/-- ReplayGain synthesis gain-scaling `scale * sample` in `Binary32`
(covers up to `+60 dB` gain `|scale| ≤ 2^10` and 32-bit PCM `|sample| ≤ 2^32`). -/
theorem rg_gain_scale_binary32_spec {scale sample : Binary32}
    (hsc : ExecFloat.Binary.isFinite scale = true)
    (hsa : ExecFloat.Binary.isFinite sample = true)
    (hsc_bnd : |scale.toReal| ≤ (2 : ℝ) ^ (10 : ℕ))
    (hsa_bnd : |sample.toReal| ≤ (2 : ℝ) ^ (32 : ℕ)) :
    ExecFloat.Binary.isFinite (scale * sample) = true ∧
    |(scale * sample).toReal - scale.toReal * sample.toReal| ≤
      Model.halfUlpAt FloatFormat.binary32 (scale.toReal * sample.toReal) ∧
    FloatLib.Numerics.MixedError (scale * sample).toReal (scale.toReal * sample.toReal)
      (Model.unitRoundoffAt FloatFormat.binary32)
      (Model.underflowErrorAt FloatFormat.binary32) := by
  have hfin : ExecFloat.Binary.isFinite (scale * sample) = true := by
    apply binary32_isFinite_mul hsc hsa
    have hmul : |scale.toReal| * |sample.toReal| ≤ (2 : ℝ) ^ (10 : ℕ) * (2 : ℝ) ^ (32 : ℕ) :=
      mul_le_mul hsc_bnd hsa_bnd (abs_nonneg _) (by positivity)
    have hmax : (2 : ℝ) ^ (10 : ℕ) * (2 : ℝ) ^ (32 : ℕ) ≤ (2 : ℝ) ^ (127 : ℕ) := by norm_num
    exact le_trans hmul (le_trans hmax two_pow_127_le_posMaxFinite_binary32)
  refine ⟨hfin, ExecFloat.Binary.abs_toReal_mul_sub_le hfin, ?_⟩
  exact ExecFloat.Binary.mixedError_toReal_of_eq_roundAt
    (ExecFloat.Binary.toReal_mul_eq_roundAt hfin)

/-- ReplayGain synthesis gain-scaling `scale * sample` in `Binary64`
(`replaygain_synthesis.c:372`). -/
theorem rg_gain_scale_binary64_spec {scale sample : Binary64}
    (hsc : ExecFloat.Binary.isFinite scale = true)
    (hsa : ExecFloat.Binary.isFinite sample = true)
    (hsc_bnd : |scale.toReal| ≤ (2 : ℝ) ^ (10 : ℕ))
    (hsa_bnd : |sample.toReal| ≤ (2 : ℝ) ^ (32 : ℕ)) :
    ExecFloat.Binary.isFinite (scale * sample) = true ∧
    |(scale * sample).toReal - scale.toReal * sample.toReal| ≤
      Model.halfUlpAt FloatFormat.binary64 (scale.toReal * sample.toReal) ∧
    FloatLib.Numerics.MixedError (scale * sample).toReal (scale.toReal * sample.toReal)
      (Model.unitRoundoffAt FloatFormat.binary64)
      (Model.underflowErrorAt FloatFormat.binary64) := by
  have hfin : ExecFloat.Binary.isFinite (scale * sample) = true := by
    apply binary64_isFinite_mul hsc hsa
    have hmul : |scale.toReal| * |sample.toReal| ≤ (2 : ℝ) ^ (10 : ℕ) * (2 : ℝ) ^ (32 : ℕ) :=
      mul_le_mul hsc_bnd hsa_bnd (abs_nonneg _) (by positivity)
    have h1 : (2 : ℝ) ^ (10 : ℕ) * (2 : ℝ) ^ (32 : ℕ) ≤ (2 : ℝ) ^ (42 : ℕ) := by norm_num
    have h2 : (2 : ℝ) ^ (42 : ℕ) ≤ (2 : ℝ) ^ (1023 : ℕ) :=
      pow_le_pow_right₀ (by norm_num) (by decide)
    exact le_trans hmul (le_trans h1 (le_trans h2 two_pow_1023_le_posMaxFinite_binary64))
  refine ⟨hfin, ExecFloat.Binary.abs_toReal_mul_sub_le hfin, ?_⟩
  exact ExecFloat.Binary.mixedError_toReal_of_eq_roundAt
    (ExecFloat.Binary.toReal_mul_eq_roundAt hfin)

/-- ReplayGain synthesis post-limiter output scaling `s * factor` in `Binary64`
(`sample *= 2147483647.` at `replaygain_synthesis.c:381`, with `|s| ≤ 1`, `|factor| ≤ 2^31`). -/
theorem rg_output_scale_binary64_spec {s factor : Binary64}
    (hs : ExecFloat.Binary.isFinite s = true)
    (hf : ExecFloat.Binary.isFinite factor = true)
    (hs_bnd : |s.toReal| ≤ 1)
    (hf_bnd : |factor.toReal| ≤ (2 : ℝ) ^ (31 : ℕ)) :
    ExecFloat.Binary.isFinite (s * factor) = true ∧
    |(s * factor).toReal - s.toReal * factor.toReal| ≤
      Model.halfUlpAt FloatFormat.binary64 (s.toReal * factor.toReal) ∧
    FloatLib.Numerics.MixedError (s * factor).toReal (s.toReal * factor.toReal)
      (Model.unitRoundoffAt FloatFormat.binary64)
      (Model.underflowErrorAt FloatFormat.binary64) := by
  have hfin : ExecFloat.Binary.isFinite (s * factor) = true := by
    apply binary64_isFinite_mul hs hf
    have hmul : |s.toReal| * |factor.toReal| ≤ 1 * (2 : ℝ) ^ (31 : ℕ) :=
      mul_le_mul hs_bnd hf_bnd (abs_nonneg _) (by norm_num)
    have h1 : 1 * (2 : ℝ) ^ (31 : ℕ) ≤ (2 : ℝ) ^ (31 : ℕ) := by norm_num
    have h2 : (2 : ℝ) ^ (31 : ℕ) ≤ (2 : ℝ) ^ (1023 : ℕ) :=
      pow_le_pow_right₀ (by norm_num) (by decide)
    exact le_trans hmul (le_trans h1 (le_trans h2 two_pow_1023_le_posMaxFinite_binary64))
  refine ⟨hfin, ExecFloat.Binary.abs_toReal_mul_sub_le hfin, ?_⟩
  exact ExecFloat.Binary.mixedError_toReal_of_eq_roundAt
    (ExecFloat.Binary.toReal_mul_eq_roundAt hfin)

/-- Exact 6 dB `tanh` hard limiter from `src/share/replaygain_synthesis/replaygain_synthesis.c:374-380`. -/
noncomputable def hardLimiter (x : ℝ) : ℝ :=
  if x < -0.5 then Real.tanh ((x + 0.5) / 0.5) * 0.5 - 0.5
  else if x > 0.5 then Real.tanh ((x - 0.5) / 0.5) * 0.5 + 0.5
  else x

theorem abs_tanh_lt_one (t : ℝ) : |Real.tanh t| < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hp : 0 < Real.exp t := Real.exp_pos t
  have hn : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hden : 0 < (Real.exp t + Real.exp (-t)) / 2 := by linarith
  rw [abs_div, abs_of_pos hden, div_lt_one hden, abs_lt]
  constructor <;> linarith

theorem tanh_pos_of_pos {t : ℝ} (ht : 0 < t) : 0 < Real.tanh t := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hlt : Real.exp (-t) < Real.exp t := Real.exp_lt_exp.mpr (by linarith)
  have hp : 0 < Real.exp t := Real.exp_pos t
  have hn : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hnum : 0 < (Real.exp t - Real.exp (-t)) / 2 := by linarith
  have hden : 0 < (Real.exp t + Real.exp (-t)) / 2 := by linarith
  exact div_pos hnum hden

theorem tanh_neg_of_neg {t : ℝ} (ht : t < 0) : Real.tanh t < 0 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hlt : Real.exp t < Real.exp (-t) := Real.exp_lt_exp.mpr (by linarith)
  have hp : 0 < Real.exp t := Real.exp_pos t
  have hn : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hnum : (Real.exp t - Real.exp (-t)) / 2 < 0 := by linarith
  have hden : 0 < (Real.exp t + Real.exp (-t)) / 2 := by linarith
  exact div_neg_of_neg_of_pos hnum hden

theorem tanh_neg (t : ℝ) : Real.tanh (-t) = -Real.tanh t := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
      Real.sinh_neg, Real.cosh_neg, neg_div]

theorem tanh_monotone : Monotone Real.tanh := by
  intro a b hab
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
      Real.sinh_eq, Real.cosh_eq]
  have hpa : 0 < Real.exp a := Real.exp_pos a
  have hna : 0 < Real.exp (-a) := Real.exp_pos (-a)
  have hpb : 0 < Real.exp b := Real.exp_pos b
  have hnb : 0 < Real.exp (-b) := Real.exp_pos (-b)
  have hda : 0 < (Real.exp a + Real.exp (-a)) / 2 := by linarith
  have hdb : 0 < (Real.exp b + Real.exp (-b)) / 2 := by linarith
  rw [div_le_div_iff₀ hda hdb]
  have he1 : Real.exp a * Real.exp (-b) = Real.exp (a - b) := by
    rw [← Real.exp_add]; congr 1
  have he2 : Real.exp (-a) * Real.exp b = Real.exp (b - a) := by
    rw [← Real.exp_add]; congr 1; ring
  have hle : Real.exp (a - b) ≤ Real.exp (b - a) := Real.exp_le_exp.mpr (by linarith)
  have hdiff :
      ((Real.exp b - Real.exp (-b)) / 2) * ((Real.exp a + Real.exp (-a)) / 2) -
      ((Real.exp a - Real.exp (-a)) / 2) * ((Real.exp b + Real.exp (-b)) / 2) =
        (Real.exp (-a) * Real.exp b - Real.exp a * Real.exp (-b)) / 2 := by ring
  linarith

theorem hardLimiter_abs_lt_one (x : ℝ) : |hardLimiter x| < 1 := by
  unfold hardLimiter
  split_ifs with h1 h2
  · have ht := abs_lt.mp (abs_tanh_lt_one ((x + 0.5) / 0.5))
    rw [abs_lt]; constructor <;> linarith
  · have ht := abs_lt.mp (abs_tanh_lt_one ((x - 0.5) / 0.5))
    rw [abs_lt]; constructor <;> linarith
  · rw [abs_lt]; constructor <;> linarith

theorem hardLimiter_abs_le_one (x : ℝ) : |hardLimiter x| ≤ 1 :=
  le_of_lt (hardLimiter_abs_lt_one x)

theorem hardLimiter_eq_self {x : ℝ} (hlo : -0.5 ≤ x) (hhi : x ≤ 0.5) :
    hardLimiter x = x := by
  unfold hardLimiter
  split_ifs with h1 h2
  · linarith
  · linarith
  · rfl

theorem hardLimiter_neg (x : ℝ) : hardLimiter (-x) = -hardLimiter x := by
  unfold hardLimiter
  by_cases h1 : x < -0.5
  · have h2 : ¬(-x < -0.5) := by linarith
    have h3 : -x > 0.5 := by linarith
    simp only [h1, h2, h3, ↓reduceIte]
    have harg : (-x - 0.5) / 0.5 = -((x + 0.5) / 0.5) := by ring
    rw [harg, tanh_neg]; ring
  · by_cases h2 : x > 0.5
    · have h3 : -x < -0.5 := by linarith
      simp only [h1, h2, h3, ↓reduceIte]
      have harg : (-x + 0.5) / 0.5 = -((x - 0.5) / 0.5) := by ring
      rw [harg, tanh_neg]; ring
    · have h3 : ¬(-x < -0.5) := by linarith
      have h4 : ¬(-x > 0.5) := by linarith
      simp only [h1, h2, h3, h4, ↓reduceIte]

theorem hardLimiter_eq_continuous_form (x : ℝ) :
    hardLimiter x =
      max (-0.5) (min 0.5 x) +
        Real.tanh (2 * min (x + 0.5) 0) * 0.5 +
        Real.tanh (2 * max (x - 0.5) 0) * 0.5 := by
  unfold hardLimiter
  split_ifs with h1 h2
  · rw [min_eq_right (by linarith), max_eq_left (by linarith),
        min_eq_left (by linarith), max_eq_right (by linarith),
        mul_zero, Real.tanh_zero]
    have harg : (x + 0.5) / 0.5 = 2 * (x + 0.5) := by ring
    rw [harg]; ring
  · rw [min_eq_left (by linarith), max_eq_right (by norm_num),
        min_eq_right (by linarith), max_eq_left (by linarith),
        mul_zero, Real.tanh_zero]
    have harg : (x - 0.5) / 0.5 = 2 * (x - 0.5) := by ring
    rw [harg]; ring
  · rw [min_eq_right (by linarith), max_eq_right (by linarith),
        min_eq_right (by linarith), max_eq_right (by linarith),
        mul_zero, Real.tanh_zero]
    ring

theorem hardLimiter_continuous : Continuous hardLimiter := by
  have heq : hardLimiter = fun x =>
      max (-0.5) (min 0.5 x) +
        Real.tanh (2 * min (x + 0.5) 0) * 0.5 +
        Real.tanh (2 * max (x - 0.5) 0) * 0.5 :=
    funext hardLimiter_eq_continuous_form
  rw [heq]
  have htanh : Continuous Real.tanh := by
    have h : Real.tanh = fun t => Real.sinh t / Real.cosh t := funext Real.tanh_eq_sinh_div_cosh
    rw [h]
    exact Real.continuous_sinh.div Real.continuous_cosh (fun t => ne_of_gt (Real.cosh_pos t))
  fun_prop

theorem hardLimiter_monotone : Monotone hardLimiter := by
  intro a b hab
  rw [hardLimiter_eq_continuous_form a, hardLimiter_eq_continuous_form b]
  have h1 : max (-0.5 : ℝ) (min 0.5 a) ≤ max (-0.5 : ℝ) (min 0.5 b) :=
    max_le_max le_rfl (min_le_min le_rfl hab)
  have h2 : Real.tanh (2 * min (a + 0.5) 0) * 0.5 ≤ Real.tanh (2 * min (b + 0.5) 0) * 0.5 := by
    have hm : 2 * min (a + 0.5) 0 ≤ 2 * min (b + 0.5) 0 := by
      have := min_le_min (by linarith : a + 0.5 ≤ b + 0.5) (le_rfl : (0 : ℝ) ≤ 0)
      linarith
    have ht := tanh_monotone hm
    linarith
  have h3 : Real.tanh (2 * max (a - 0.5) 0) * 0.5 ≤ Real.tanh (2 * max (b - 0.5) 0) * 0.5 := by
    have hm : 2 * max (a - 0.5) 0 ≤ 2 * max (b - 0.5) 0 := by
      have := max_le_max (by linarith : a - 0.5 ≤ b - 0.5) (le_rfl : (0 : ℝ) ≤ 0)
      linarith
    have ht := tanh_monotone hm
    linarith
  linarith

theorem hardLimiter_range_upper {x : ℝ} (hx : 0.5 < x) :
    0.5 < hardLimiter x ∧ hardLimiter x < 1 := by
  unfold hardLimiter
  have h1 : ¬(x < -0.5) := by linarith
  have h2 : x > 0.5 := hx
  simp only [h1, h2, ↓reduceIte]
  have hp : 0 < Real.tanh ((x - 0.5) / 0.5) := tanh_pos_of_pos (div_pos (by linarith) (by norm_num))
  have hlt : Real.tanh ((x - 0.5) / 0.5) < 1 := (abs_lt.mp (abs_tanh_lt_one _)).2
  constructor <;> linarith

theorem hardLimiter_range_lower {x : ℝ} (hx : x < -0.5) :
    -1 < hardLimiter x ∧ hardLimiter x < -0.5 := by
  unfold hardLimiter
  simp only [hx, ↓reduceIte]
  have hn : Real.tanh ((x + 0.5) / 0.5) < 0 := tanh_neg_of_neg (div_neg_of_neg_of_pos (by linarith) (by norm_num))
  have hgt : -1 < Real.tanh ((x + 0.5) / 0.5) := (abs_lt.mp (abs_tanh_lt_one _)).1
  constructor <;> linarith

end FlacLean.FpDspBounds

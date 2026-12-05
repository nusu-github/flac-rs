import FlacLean.CodecAlgebra
import FlacLean.HexConstants
import FlacLean.FpDspBounds

/-!
# Exhaustive `#print axioms` Audit (`FlacLean.AxiomsAudit`)

Audits EVERY public theorem across all three proof modules (`FlacLean.CodecAlgebra`,
`FlacLean.HexConstants`, and `FlacLean.FpDspBounds`).
Every theorem MUST depend ONLY on the empty set or subsets of
`[propext, Classical.choice, Quot.sound]`.
-/

-- ============================================================================
-- Module 1: FlacLean.CodecAlgebra (53 public theorems)
-- ============================================================================

-- Section 1: Stereo Channel Decorrelation
#print axioms FlacLean.CodecAlgebra.stereo_decode_encode_int
#print axioms FlacLean.CodecAlgebra.stereo_encode_decode_int
#print axioms FlacLean.CodecAlgebra.stereo_left_side_bounds
#print axioms FlacLean.CodecAlgebra.stereo_right_side_bounds
#print axioms FlacLean.CodecAlgebra.stereo_mid_side_bounds
#print axioms FlacLean.CodecAlgebra.stereo_side_bounds_32bit
#print axioms FlacLean.CodecAlgebra.mid_shifted_bitvec64_eq
#print axioms FlacLean.CodecAlgebra.mid_side_bitvec64_sum_recovery
#print axioms FlacLean.CodecAlgebra.mid_side_bitvec64_roundtrip

-- Section 2: FIXED & LPC Predictors
#print axioms FlacLean.CodecAlgebra.fixedRestore_fixedEncode
#print axioms FlacLean.CodecAlgebra.fixedEncode_fixedRestore
#print axioms FlacLean.CodecAlgebra.lpcRestore_lpcEncode
#print axioms FlacLean.CodecAlgebra.lpcEncode_lpcRestore
#print axioms FlacLean.CodecAlgebra.lpcDot_l1_bound
#print axioms FlacLean.CodecAlgebra.lpcDot_uniform_bound
#print axioms FlacLean.CodecAlgebra.lpc_accumulator_rfc9639_bound
#print axioms FlacLean.CodecAlgebra.lpc_accumulator_exact_twos_complement_bound

-- Section 3: Rice/Rice2 Zigzag & UTF-8-Like Coding
#print axioms FlacLean.CodecAlgebra.zigzag_decode_encode_int
#print axioms FlacLean.CodecAlgebra.zigzag_encode_decode_nat
#print axioms FlacLean.CodecAlgebra.zigzag_decode_encode_bv32
#print axioms FlacLean.CodecAlgebra.zigzag_encode_decode_bv32
#print axioms FlacLean.CodecAlgebra.zigzag_bv32_encode_spec
#print axioms FlacLean.CodecAlgebra.zigzag_bv32_decode_spec
#print axioms FlacLean.CodecAlgebra.zigzag_bv32_boundaries
#print axioms FlacLean.CodecAlgebra.rice_split_recombine
#print axioms FlacLean.CodecAlgebra.utf8Decode31_utf8Encode31
#print axioms FlacLean.CodecAlgebra.utf8Encode31_injective
#print axioms FlacLean.CodecAlgebra.utf8Encode31_length_bounds
#print axioms FlacLean.CodecAlgebra.utf8Encode36_eq_utf8Encode31
#print axioms FlacLean.CodecAlgebra.utf8Decode36_utf8Encode36
#print axioms FlacLean.CodecAlgebra.utf8Encode36_injective
#print axioms FlacLean.CodecAlgebra.utf8Encode36_length_bounds
#print axioms FlacLean.CodecAlgebra.utf8Decode31_reject_invalid_lead
#print axioms FlacLean.CodecAlgebra.utf8Decode36_reject_invalid_lead

-- Section 4: CRC-8 & CRC-16
#print axioms FlacLean.CodecAlgebra.crcBitStep_xor
#print axioms FlacLean.CodecAlgebra.crcSteps_xor
#print axioms FlacLean.CodecAlgebra.crc8StepBitwise_xor
#print axioms FlacLean.CodecAlgebra.crc16StepBitwise_xor
#print axioms FlacLean.CodecAlgebra.crc8ByteBitwise_xor
#print axioms FlacLean.CodecAlgebra.crc16ByteBitwise_xor
#print axioms FlacLean.CodecAlgebra.crc8ByteBitwise_eq_zero_init
#print axioms FlacLean.CodecAlgebra.crc8ByteTable_eq_bitwise
#print axioms FlacLean.CodecAlgebra.crc16ByteTable_eq_bitwise
#print axioms FlacLean.CodecAlgebra.crc8Update_append
#print axioms FlacLean.CodecAlgebra.crc8_append
#print axioms FlacLean.CodecAlgebra.crc16Update_append
#print axioms FlacLean.CodecAlgebra.crc16_append
#print axioms FlacLean.CodecAlgebra.crc8TableStream_eq_crc8
#print axioms FlacLean.CodecAlgebra.crc16TableStream_eq_crc16
#print axioms FlacLean.CodecAlgebra.crc8_table_golden
#print axioms FlacLean.CodecAlgebra.crc16_table0_golden
#print axioms FlacLean.CodecAlgebra.crc8_test_vector_123456789
#print axioms FlacLean.CodecAlgebra.crc16_test_vector_123456789

-- ============================================================================
-- Module 2: FlacLean.HexConstants (54 public theorems)
-- ============================================================================

-- Section 1: Pure-Kernel IEEE-754 Verification Engine
#print axioms FlacLean.HexConstants.F64Entry.sound
#print axioms FlacLean.HexConstants.F32Entry.sound

-- Section 2 & 3: Verified Hex Constant Tables (Windows + ReplayGain Scalars + 13 IIR Tables)
#print axioms FlacLean.HexConstants.rg_8000_verified
#print axioms FlacLean.HexConstants.rg_11025_verified
#print axioms FlacLean.HexConstants.rg_12000_verified
#print axioms FlacLean.HexConstants.rg_16000_verified
#print axioms FlacLean.HexConstants.rg_18900_verified
#print axioms FlacLean.HexConstants.rg_22050_verified
#print axioms FlacLean.HexConstants.rg_24000_verified
#print axioms FlacLean.HexConstants.rg_28000_verified
#print axioms FlacLean.HexConstants.rg_32000_verified
#print axioms FlacLean.HexConstants.rg_36000_verified
#print axioms FlacLean.HexConstants.rg_37800_verified
#print axioms FlacLean.HexConstants.rg_44100_verified
#print axioms FlacLean.HexConstants.rg_48000_verified
#print axioms FlacLean.HexConstants.windowEntriesF64_length
#print axioms FlacLean.HexConstants.windowEntriesF32_length
#print axioms FlacLean.HexConstants.windowEntriesF64_verified
#print axioms FlacLean.HexConstants.windowEntriesF32_verified
#print axioms FlacLean.HexConstants.replayGainScalarsF64_verified
#print axioms FlacLean.HexConstants.replayGainScalarsF32_verified
#print axioms FlacLean.HexConstants.reference_loudness_db_f64_exact
#print axioms FlacLean.HexConstants.reference_loudness_db_f32_exact
#print axioms FlacLean.HexConstants.rgAllTables_counts
#print axioms FlacLean.HexConstants.rgAllTables_verified
#print axioms FlacLean.HexConstants.rgAllTables_uniform_half_ulp
#print axioms FlacLean.HexConstants.rgAllTables_monic_denominators

-- Section 4: Mathlib Real.cos Window Bounds & Quantization Error Propagation
#print axioms FlacLean.HexConstants.cosine_window_coeff_error_bound
#print axioms FlacLean.HexConstants.bartlett_hann_coeff_error_bound
#print axioms FlacLean.HexConstants.hannExact_bounds
#print axioms FlacLean.HexConstants.hammingExact_bounds
#print axioms FlacLean.HexConstants.bartlettHannExact_bounds
#print axioms FlacLean.HexConstants.blackmanExact_bounds
#print axioms FlacLean.HexConstants.blackmanHarrisExact_abs_le
#print axioms FlacLean.HexConstants.nuttallExact_abs_le
#print axioms FlacLean.HexConstants.kaiserBesselExact_abs_le
#print axioms FlacLean.HexConstants.flattopExact_abs_le
#print axioms FlacLean.HexConstants.flattopExact_at_pi
#print axioms FlacLean.HexConstants.bartlettHann_f32_coeff_eval_error
#print axioms FlacLean.HexConstants.bartlettHann_f64_coeff_eval_error
#print axioms FlacLean.HexConstants.blackman_f32_coeff_eval_error
#print axioms FlacLean.HexConstants.blackman_f64_coeff_eval_error
#print axioms FlacLean.HexConstants.blackmanHarris_f32_coeff_eval_error
#print axioms FlacLean.HexConstants.blackmanHarris_f64_coeff_eval_error
#print axioms FlacLean.HexConstants.flattop_f32_coeff_eval_error
#print axioms FlacLean.HexConstants.flattop_f64_coeff_eval_error
#print axioms FlacLean.HexConstants.hamming_f32_coeff_eval_error
#print axioms FlacLean.HexConstants.hamming_f64_coeff_eval_error
#print axioms FlacLean.HexConstants.hann_f32_coeff_eval_exact
#print axioms FlacLean.HexConstants.hann_f64_coeff_eval_exact
#print axioms FlacLean.HexConstants.kaiserBessel_f32_coeff_eval_error
#print axioms FlacLean.HexConstants.kaiserBessel_f64_coeff_eval_error
#print axioms FlacLean.HexConstants.nuttall_f32_coeff_eval_error
#print axioms FlacLean.HexConstants.nuttall_f64_coeff_eval_error

-- ============================================================================
-- Module 3: FlacLean.FpDspBounds (56 public theorems)
-- ============================================================================

-- Section 1: IEEE-754 Format Constants, Lifted isFinite Helpers & Bernoulli Bound
#print axioms FlacLean.FpDspBounds.posMaxFinite_binary32_eq
#print axioms FlacLean.FpDspBounds.posMaxFinite_binary64_eq
#print axioms FlacLean.FpDspBounds.two_pow_127_le_posMaxFinite_binary32
#print axioms FlacLean.FpDspBounds.two_pow_1023_le_posMaxFinite_binary64
#print axioms FlacLean.FpDspBounds.unitRoundoff_binary32_eq
#print axioms FlacLean.FpDspBounds.unitRoundoff_binary64_eq
#print axioms FlacLean.FpDspBounds.underflowError_binary32_eq
#print axioms FlacLean.FpDspBounds.underflowError_binary64_eq
#print axioms FlacLean.FpDspBounds.binary32_isFinite_add
#print axioms FlacLean.FpDspBounds.binary32_isFinite_sub
#print axioms FlacLean.FpDspBounds.binary32_isFinite_mul
#print axioms FlacLean.FpDspBounds.binary32_isFinite_fma
#print axioms FlacLean.FpDspBounds.binary64_isFinite_add
#print axioms FlacLean.FpDspBounds.binary64_isFinite_sub
#print axioms FlacLean.FpDspBounds.binary64_isFinite_mul
#print axioms FlacLean.FpDspBounds.binary64_isFinite_fma
#print axioms FlacLean.FpDspBounds.binary64_toReal_neg
#print axioms FlacLean.FpDspBounds.binary64_toReal_zero_sub
#print axioms FlacLean.FpDspBounds.one_add_pow_le_one_add_two_mul

-- Section 2: Domain A — Windowed Multiply & Explicit-FMA Autocorrelation
#print axioms FlacLean.FpDspBounds.window_mul_binary32_spec
#print axioms FlacLean.FpDspBounds.window_mul_binary64_spec
#print axioms FlacLean.FpDspBounds.autocorr_fma_step_binary32_spec
#print axioms FlacLean.FpDspBounds.autocorr_fma_step_binary64_spec
#print axioms FlacLean.FpDspBounds.cauchy_schwarz_dot_le
#print axioms FlacLean.FpDspBounds.autocorr_lag_abs_sum_le_energy
#print axioms FlacLean.FpDspBounds.autocorr_lag_abs_le_autoc0
#print axioms FlacLean.FpDspBounds.modelFmaFold_finite_and_error
#print axioms FlacLean.FpDspBounds.fmaDotFold64_finite_and_error
#print axioms FlacLean.FpDspBounds.fmaDotFold32_finite_and_error
#print axioms FlacLean.FpDspBounds.autocorrLagFma64_finite_and_energy_bound
#print axioms FlacLean.FpDspBounds.autocorrLagFma64_specs_relative_bound
#print axioms FlacLean.FpDspBounds.autocorrLagFma32_finite_and_energy_bound

-- Section 3: Domain B — ReplayGain Butterworth Biquad & Yule-Walker IIR
#print axioms FlacLean.FpDspBounds.biquadStepF64_eq_fmaDotFold
#print axioms FlacLean.FpDspBounds.biquadStepF64_finite_and_error
#print axioms FlacLean.FpDspBounds.butterworth_biquad_replaygain_concrete
#print axioms FlacLean.FpDspBounds.iirDf1StepF64_eq_fmaDotFold
#print axioms FlacLean.FpDspBounds.iirDf1StepF64_finite_and_error
#print axioms FlacLean.FpDspBounds.yuleWalker10_step_finite_and_error
#print axioms FlacLean.FpDspBounds.iirUnfusedStepF64_finite_and_error

-- Section 4: Domain C — ReplayGain Synthesis Gain-Scaling & 6 dB tanh Hard Limiter
#print axioms FlacLean.FpDspBounds.rg_gain_scale_binary32_spec
#print axioms FlacLean.FpDspBounds.rg_gain_scale_binary64_spec
#print axioms FlacLean.FpDspBounds.rg_output_scale_binary64_spec
#print axioms FlacLean.FpDspBounds.abs_tanh_lt_one
#print axioms FlacLean.FpDspBounds.tanh_pos_of_pos
#print axioms FlacLean.FpDspBounds.tanh_neg_of_neg
#print axioms FlacLean.FpDspBounds.tanh_neg
#print axioms FlacLean.FpDspBounds.tanh_monotone
#print axioms FlacLean.FpDspBounds.hardLimiter_abs_lt_one
#print axioms FlacLean.FpDspBounds.hardLimiter_abs_le_one
#print axioms FlacLean.FpDspBounds.hardLimiter_eq_self
#print axioms FlacLean.FpDspBounds.hardLimiter_neg
#print axioms FlacLean.FpDspBounds.hardLimiter_eq_continuous_form
#print axioms FlacLean.FpDspBounds.hardLimiter_continuous
#print axioms FlacLean.FpDspBounds.hardLimiter_monotone
#print axioms FlacLean.FpDspBounds.hardLimiter_range_upper
#print axioms FlacLean.FpDspBounds.hardLimiter_range_lower

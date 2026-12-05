//! Q3 Floating-Point DSP kernels (window multiply, autocorrelation, biquad/IIR, FIR)
//! plus pure-safe `#![no_std]` bit-exact IEEE-754 `f64` FMA (`fma_f64_soft`).
//!
//! Strict Option R1 compliance:
//! - Pure safe `#![no_std]` Rust with 0-gap Verus verification.
//! - Explicit FMA only (`crate::simd_f32::{Vec8F32, fma_f32}` and `fma_f64_soft`; ZERO fast-math).
//! - Verus 0-gap proofs of memory/bounds safety, termination (`decreases`), and atomic error handling.
//! - Designed for `0 panic_bounds_check` / `slice_index` in LLVM release disassembly.

use crate::CoreError;
use crate::simd_f32::{Vec8F32, fma_f32};

#[cfg(verus_only)]
use vstd::prelude::*;
#[cfg(not(verus_only))]
#[allow(unused_imports)]
use crate::{proof, proof_decl, proof_with, verus};

// =========================================================================
// 1. Pure-Safe `#![no_std]` Bit-Exact IEEE-754 `f64` FMA
// =========================================================================

/// Exact `2^27 + 1` Veltkamp splitting constant for IEEE-754 `binary64`.
#[cfg_attr(verus_only, verus_verify)]
const VELTKAMP_SPLIT_F64: f64 = 134_217_729.0;
/// Exact `2^512` (`0x5ff0_0000_0000_0000`).
#[cfg_attr(verus_only, verus_verify)]
const POW2_512: f64 = 1.340_780_792_994_259_7e154;
/// Exact `2^-512` (`0x1ff0_0000_0000_0000`).
#[cfg_attr(verus_only, verus_verify)]
const POW2_M512: f64 = 7.458_340_731_200_207e-155;
/// Exact `2^400` (`0x58f0_0000_0000_0000`).
#[cfg_attr(verus_only, verus_verify)]
const POW2_400: f64 = 2.582_249_878_086_908_6e120;
/// Exact `2^-400` (`0x26f0_0000_0000_0000`).
#[cfg_attr(verus_only, verus_verify)]
const POW2_M400: f64 = 3.872_591_914_849_318_3e-121;
/// Exact `2^950` (`0x7b50_0000_0000_0000`).
#[cfg_attr(verus_only, verus_verify)]
const POW2_950: f64 = 9.516_908_214_257_812e285;
/// Exact `2^-120` (`0x3870_0000_0000_0000`).
#[cfg_attr(verus_only, verus_verify)]
const POW2_M120: f64 = 7.523_163_845_262_64e-37;
/// Exact `2^52` (`0x4330_0000_0000_0000`).
#[cfg_attr(verus_only, verus_verify)]
const POW2_52: f64 = 4_503_599_627_370_496.0;
/// Exact `f64::MIN_POSITIVE` (`2^-1022`, `0x0010_0000_0000_0000`).
#[cfg_attr(verus_only, verus_verify)]
const MIN_NORMAL_F64: f64 = 2.225_073_858_507_201_4e-308;
/// Exact smallest positive subnormal `f64` (`2^-1074`, `0x0000_0000_0000_0001`).
#[cfg_attr(verus_only, verus_verify)]
const MIN_SUBNORMAL_F64: f64 = 5e-324;

#[cfg_attr(verus_only, verus_verify)]
#[allow(clippy::eq_op)]
#[inline(always)]
fn is_finite_f64(x: f64) -> bool {
    (x - x) == 0.0
}

#[cfg_attr(verus_only, verus_verify)]
#[inline(always)]
fn abs_f64(x: f64) -> f64 {
    if x < 0.0 { 0.0 - x } else { x }
}

/// Knuth TwoSum error-free transformation: `s = fl(a + b)`, `e = (a + b) - s`.
#[cfg_attr(verus_only, verus_verify)]
#[inline(always)]
fn two_sum_f64(a: f64, b: f64) -> (f64, f64) {
    let s = a + b;
    let v = s - a;
    let e = (a - (s - v)) + (b - v);
    (s, e)
}

/// Veltkamp split of an `f64` in `[2^-400, 2^400]` into non-overlapping 26-bit `hi` and 27-bit `lo`.
#[cfg_attr(verus_only, verus_verify)]
#[inline(always)]
fn split_f64(a: f64) -> (f64, f64) {
    let c = VELTKAMP_SPLIT_F64 * a;
    let hi = c - (c - a);
    let lo = a - hi;
    (hi, lo)
}

/// Dekker TwoProd error-free transformation for `|a|, |b| in [2^-400, 2^400]`:
/// `p = fl(a * b)`, `e = a * b - p` (100% exact, 0 overflow, 0 underflow).
#[cfg_attr(verus_only, verus_verify)]
#[inline(always)]
fn two_prod_f64(a: f64, b: f64) -> (f64, f64) {
    let p = a * b;
    let (ah, al) = split_f64(a);
    let (bh, bl) = split_f64(b);
    let err = ((ah * bh - p) + ah * bl + al * bh) + al * bl;
    (p, err)
}

/// Applies `2^{512 * shift}` scaling to `x` using bounded loop (`|shift| <= 4`).
#[cfg_attr(verus_only, verus_verify)]
#[inline(always)]
fn scale_pow512_f64(mut x: f64, shift: i32) -> f64 {
    if shift > 0 {
        let steps = if shift > 8 { 8 } else { shift };
        let mut k: i32 = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant 0 <= k <= steps,
            decreases steps - k,
        ))]
        while k < steps {
            x *= POW2_512;
            k += 1;
        }
    } else if shift < 0 {
        let steps = if shift < -8 { 8 } else { 0 - shift };
        let mut k: i32 = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant 0 <= k <= steps,
            decreases steps - k,
        ))]
        while k < steps {
            x *= POW2_M512;
            k += 1;
        }
    }
    x
}

/// Exact pure-FP round-to-nearest-even adjustment for `r + t1 + t2` where `(r, t1)` is
/// a `two_sum` pair (`r + t1 == r`) and `|t2| <= 0.5 * ulp(t1)`.
///
/// Only adjusts `r` when `r + t1` is an exact midpoint between `r` and `next = r + 2 * t1`
/// and `t2` nudges strictly past that midpoint (`sign(t2) == sign(t1)`).
#[cfg_attr(verus_only, verus_verify)]
#[inline(always)]
fn adjust_rne_f64(r: f64, t1: f64, t2: f64) -> f64 {
    if t1 == 0.0 || t2 == 0.0 {
        return r;
    }
    if (t1 > 0.0) == (t2 > 0.0) {
        let two_t1 = t1 + t1;
        let next = r + two_t1;
        if next != r && (next - r) == two_t1 {
            return next;
        }
    }
    r
}

/// Pure-safe `#![no_std]` bit-exact IEEE-754 `binary64` fused multiply-add (`a * b + c`).
///
/// Uses only IEEE-754 RNE `+`, `-`, `*`, and comparisons (pure safe Rust with
/// Verus-verified termination). Matches `std::f64::mul_add` bit-for-bit across
/// all normal values, subnormals, exact midpoint ties, overflows, underflows, infinities,
/// signed zeros, and NaNs.
#[cfg_attr(verus_only, verus_verify)]
pub fn fma_f64_soft(a: f64, b: f64, c: f64) -> f64 {
    if !is_finite_f64(a) || !is_finite_f64(b) {
        return a * b + c;
    }
    if !is_finite_f64(c) {
        // `a` and `b` are finite, so `a * b` is a finite real number; adding ±inf or NaN yields `c`.
        return c;
    }
    if a == 0.0 || b == 0.0 {
        return a * b + c;
    }
    if c == 0.0 {
        return a * b;
    }

    // Scale `a` and `b` into [2^-400, 2^400] via exact powers of 2^512.
    // True product is `a_s * b_s * 2^{512 * exp_shift}` with `exp_shift in [-4, 4]`.
    let mut a_s = a;
    let mut b_s = b;
    let mut exp_shift: i32 = 0;

    let mut sa: i32 = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant 0 <= sa <= 3, -sa <= exp_shift <= sa,
        decreases 3 - sa,
    ))]
    while sa < 3 {
        let aa = abs_f64(a_s);
        if aa > POW2_400 {
            a_s *= POW2_M512;
            exp_shift += 1;
        } else if aa < POW2_M400 {
            a_s *= POW2_512;
            exp_shift -= 1;
        } else {
            break;
        }
        sa += 1;
    }

    let mut sb: i32 = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant 0 <= sb <= 3, -3 - sb <= exp_shift <= 3 + sb,
        decreases 3 - sb,
    ))]
    while sb < 3 {
        let ab = abs_f64(b_s);
        if ab > POW2_400 {
            b_s *= POW2_M512;
            exp_shift += 1;
        } else if ab < POW2_M400 {
            b_s *= POW2_512;
            exp_shift -= 1;
        } else {
            break;
        }
        sb += 1;
    }

    // Exact product: p + ep == a_s * b_s (no overflow, no underflow).
    let (p, ep) = two_prod_f64(a_s, b_s);

    // Scale `c` into the same exponent domain: `c_s = c * 2^{-512 * exp_shift}`.
    let mut c_s = scale_pow512_f64(c, 0 - exp_shift);

    // If `c_s` overflowed (only possible when exp_shift < 0) or dominates `p` by > 2^150:
    // `|a * b| < 2^-150 * |c|`, so RNE(a * b + c) == c exactly!
    if !is_finite_f64(c_s) || abs_f64(c_s) > POW2_950 {
        return c;
    }

    // If scaling `c` down (exp_shift > 0) hit subnormal (< 2^-1022) or underflowed to 0,
    // `|c_s| < 2^-1022 < 2^-118 * |ep|` (for any nonzero ep >= 2^-904) and `< 2^-222 * |p|`.
    // Replace with an exact normal sticky term of the same sign as `c`.
    if exp_shift > 0 && abs_f64(c_s) < MIN_NORMAL_F64 {
        let tiny = abs_f64(p) * POW2_M120;
        c_s = if c > 0.0 { tiny } else { 0.0 - tiny };
    }

    // Error-free distillation of `p + ep + c_s`:
    //   p + c_s == s1 + e1
    //   ep + e1 == s2 + e2
    //   s1 + s2 == r0 + r1
    //   r1 + e2 == t1 + t2
    //   r0 + t1 == r + u1
    //   u1 + t2 == v1 + v2
    let (s1, e1) = two_sum_f64(p, c_s);
    let (s2, e2) = two_sum_f64(ep, e1);
    let (r0, r1) = two_sum_f64(s1, s2);
    let (t1, t2) = two_sum_f64(r1, e2);
    let (r, u1) = two_sum_f64(r0, t1);
    let (v1, v2) = two_sum_f64(u1, t2);
    // Final normalization pass so `r_fin + w1 == r_fin` holds strictly:
    let (r_fin, w1) = two_sum_f64(r, v1);
    let (w1_n, w2_n) = two_sum_f64(w1, v2);
    let (r_norm, rem1) = two_sum_f64(r_fin, w1_n);
    let rem2 = w2_n;

    if r_norm == 0.0 && rem1 == 0.0 && rem2 == 0.0 {
        // Exact cancellation of nonzero opposite-signed terms produces +0.0 under RNE.
        return 0.0;
    }

    // Check if unscaling by `2^{512 * exp_shift}` lands in the subnormal range (double-rounding hazard).
    if exp_shift < 0 {
        if exp_shift <= -4 {
            // |r_norm| <= 2^950 and 2^{512 * exp_shift} <= 2^-2048 => |result| <= 2^-1098 << 2^-1075.
            return if r_norm >= 0.0 { 0.0 } else { -0.0 };
        }
        let s_ulp = scale_pow512_f64(MIN_SUBNORMAL_F64, 0 - exp_shift);
        if !is_finite_f64(s_ulp) {
            return scale_pow512_f64(r_norm, exp_shift);
        }
        let sub_threshold = POW2_52 * s_ulp;
        if abs_f64(r_norm) < sub_threshold {
            // Single-round directly onto the subnormal `s_ulp` grid via `signed_magic = ±2^52 * s_ulp`.
            let signed_magic = if r_norm >= 0.0 {
                sub_threshold
            } else {
                0.0 - sub_threshold
            };
            let (m0, me0) = two_sum_f64(signed_magic, r_norm);
            let (me1, me2) = two_sum_f64(me0, rem1);
            let (me2_hi, me2_lo) = two_sum_f64(me2, rem2);
            let (m1, q1) = two_sum_f64(m0, me1);
            let (q2, q3) = two_sum_f64(q1, me2_hi);
            let (m2, z1) = two_sum_f64(m1, q2);
            let z2 = q3 + me2_lo;
            let (z1_n, z2_n) = two_sum_f64(z1, z2);
            let (m_final, f1) = two_sum_f64(m2, z1_n);
            let m_adj = adjust_rne_f64(m_final, f1, z2_n);
            let snapped = m_adj - signed_magic;
            if snapped == 0.0 {
                return if r_norm >= 0.0 { 0.0 } else { -0.0 };
            }
            return scale_pow512_f64(snapped, exp_shift);
        }
    }

    let r_adj = adjust_rne_f64(r_norm, rem1, rem2);
    scale_pow512_f64(r_adj, exp_shift)
}

/// Explicit double-precision FMA (`a * b + c`), delegating to pure-safe `#![no_std]` `fma_f64_soft`.
#[cfg_attr(verus_only, verus_verify)]
#[inline(always)]
pub fn fma_f64(a: f64, b: f64, c: f64) -> f64 {
    fma_f64_soft(a, b, c)
}

// =========================================================================
// 2. Window Multiplication Kernels (Q3, `0 panic_bounds_check`)
// =========================================================================

/// Multiplies `input[i] * window[i]` into `out[i]` using `Vec8F32::mul` (`loadu`/`storeu`
/// for 8-lane AVX2 fast path + bounds-check-free scalar tail).
/// Atomic on `Err`: mismatched lengths return `Err(CoreError::OutOfBounds)` without modifying `out`.
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        final(out)@.len() == old(out)@.len(),
        res.is_ok() <==> (input@.len() == window@.len() && input@.len() == old(out)@.len()),
        res.is_err() ==> (res == Err::<(), CoreError>(CoreError::OutOfBounds) && final(out)@ =~= old(out)@),
))]
#[inline(never)]
pub fn apply_window_f32(input: &[f32], window: &[f32], out: &mut [f32]) -> Result<(), CoreError> {
    let n = input.len();
    if window.len() != n || out.len() != n {
        return Err(CoreError::OutOfBounds);
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= i <= n,
            n == input@.len(),
            n == window@.len(),
            n == out@.len(),
        decreases n - i,
    ))]
    while n - i >= 8 {
        let a = Vec8F32::loadu(input, i);
        let w = Vec8F32::loadu(window, i);
        Vec8F32::storeu(out, i, a.mul(w));
        i += 8;
    }
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= i <= n,
            n == input@.len(),
            n == window@.len(),
            n == out@.len(),
        decreases n - i,
    ))]
    while i < n {
        if i < input.len() && i < window.len() && i < out.len() {
            out[i] = input[i] * window[i];
        }
        i += 1;
    }
    Ok(())
}

/// Multiplies `input[i] * window[i]` into `out[i]` in `f64` (`0 panic_bounds_check`).
/// Atomic on `Err`.
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        final(out)@.len() == old(out)@.len(),
        res.is_ok() <==> (input@.len() == window@.len() && input@.len() == old(out)@.len()),
        res.is_err() ==> (res == Err::<(), CoreError>(CoreError::OutOfBounds) && final(out)@ =~= old(out)@),
))]
#[inline(never)]
pub fn apply_window_f64(input: &[f64], window: &[f64], out: &mut [f64]) -> Result<(), CoreError> {
    let n = input.len();
    if window.len() != n || out.len() != n {
        return Err(CoreError::OutOfBounds);
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= i <= n,
            n == input@.len(),
            n == window@.len(),
            n == out@.len(),
        decreases n - i,
    ))]
    while i < n {
        if i < input.len() && i < window.len() && i < out.len() {
            out[i] = input[i] * window[i];
        }
        i += 1;
    }
    Ok(())
}

/// Converts `i32` PCM samples to `f32` and multiplies by `window` (`src/libFLAC/lpc.c:68`).
/// Atomic on `Err`.
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        final(out)@.len() == old(out)@.len(),
        res.is_ok() <==> (input@.len() == window@.len() && input@.len() == old(out)@.len()),
        res.is_err() ==> (res == Err::<(), CoreError>(CoreError::OutOfBounds) && final(out)@ =~= old(out)@),
))]
#[inline(never)]
pub fn apply_window_i32_to_f32(
    input: &[i32],
    window: &[f32],
    out: &mut [f32],
) -> Result<(), CoreError> {
    let n = input.len();
    if window.len() != n || out.len() != n {
        return Err(CoreError::OutOfBounds);
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= i <= n,
            n == input@.len(),
            n == window@.len(),
            n == out@.len(),
        decreases n - i,
    ))]
    while i < n {
        if i < input.len() && i < window.len() && i < out.len() {
            out[i] = (input[i] as f32) * window[i];
        }
        i += 1;
    }
    Ok(())
}

/// Converts 33-bit `i64` stereo side samples to `f32` and multiplies by `window` (`src/libFLAC/lpc.c:83`).
/// Atomic on `Err`.
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        final(out)@.len() == old(out)@.len(),
        res.is_ok() <==> (input@.len() == window@.len() && input@.len() == old(out)@.len()),
        res.is_err() ==> (res == Err::<(), CoreError>(CoreError::OutOfBounds) && final(out)@ =~= old(out)@),
))]
#[inline(never)]
pub fn apply_window_i64_to_f32(
    input: &[i64],
    window: &[f32],
    out: &mut [f32],
) -> Result<(), CoreError> {
    let n = input.len();
    if window.len() != n || out.len() != n {
        return Err(CoreError::OutOfBounds);
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= i <= n,
            n == input@.len(),
            n == window@.len(),
            n == out@.len(),
        decreases n - i,
    ))]
    while i < n {
        if i < input.len() && i < window.len() && i < out.len() {
            out[i] = (input[i] as f32) * window[i];
        }
        i += 1;
    }
    Ok(())
}

// =========================================================================
// 3. Windowed Autocorrelation & FIR Dot Product Kernels (Explicit FMA)
// =========================================================================

/// Deterministic 8-lane explicit-FMA `f32` dot product over two equal-length slices.
///
/// Uses `Vec8F32::loadu` + `Vec8F32::fmadd` for 8-lane blocks, deterministic binary tree
/// horizontal reduction via `Vec8F32::store_array`, and `fma_f32` scalar tail (`0 panic_bounds_check`).
#[cfg_attr(verus_only, verus_spec(
    requires a@.len() == b@.len(),
))]
#[inline(always)]
fn dot_f32_same_len(a: &[f32], b: &[f32]) -> f32 {
    let count = a.len();
    let mut vacc = Vec8F32::splat(0.0f32);
    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= i <= count,
            count == a@.len(),
            count == b@.len(),
        decreases count - i,
    ))]
    while count - i >= 8 {
        let va = Vec8F32::loadu(a, i);
        let vb = Vec8F32::loadu(b, i);
        vacc = va.fmadd(vb, vacc);
        i += 8;
    }
    let mut lanes = [0.0f32; 8];
    Vec8F32::store_array(&mut lanes, vacc);
    let mut sum = ((lanes[0] + lanes[1]) + (lanes[2] + lanes[3]))
        + ((lanes[4] + lanes[5]) + (lanes[6] + lanes[7]));
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= i <= count,
            count == a@.len(),
            count == b@.len(),
        decreases count - i,
    ))]
    while i < count {
        if i < a.len() && i < b.len() {
            sum = fma_f32(a[i], b[i], sum);
        }
        i += 1;
    }
    sum
}

/// Computes `autoc[lag] = sum_{i=lag}^{N-1} data[i] * data[i - lag]` for `lag in 0..autoc.len()`
/// using explicit `Vec8F32::fmadd` + `fma_f32` (`0 panic_bounds_check` via `.get()` subslicing).
///
/// Rejects `autoc.is_empty() || autoc.len() > data.len()` atomically with `Err(CoreError::OutOfBounds)`.
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        final(autoc)@.len() == old(autoc)@.len(),
        res.is_ok() <==> (old(autoc)@.len() > 0 && old(autoc)@.len() <= data@.len()),
        res.is_err() ==> (res == Err::<(), CoreError>(CoreError::OutOfBounds) && final(autoc)@ =~= old(autoc)@),
))]
#[inline(never)]
pub fn autocorrelate_f32(data: &[f32], autoc: &mut [f32]) -> Result<(), CoreError> {
    let n = data.len();
    let num_lags = autoc.len();
    if num_lags == 0 || num_lags > n {
        return Err(CoreError::OutOfBounds);
    }
    let mut lag: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= lag <= num_lags,
            num_lags == autoc@.len(),
            num_lags <= n,
            n == data@.len(),
        decreases num_lags - lag,
    ))]
    while lag < num_lags {
        let count = n - lag;
        #[allow(clippy::collapsible_if)]
        if let (Some(a), Some(b)) = (data.get(lag..n), data.get(0..count)) {
            if a.len() == b.len() && lag < autoc.len() {
                autoc[lag] = dot_f32_same_len(a, b);
            }
        }
        lag += 1;
    }
    Ok(())
}

/// Computes `autoc[lag] = sum_{i=lag}^{N-1} data[i] * data[i - lag]` in `f64` using explicit `fma_f64_soft`.
/// Atomic on `Err`.
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        final(autoc)@.len() == old(autoc)@.len(),
        res.is_ok() <==> (old(autoc)@.len() > 0 && old(autoc)@.len() <= data@.len()),
        res.is_err() ==> (res == Err::<(), CoreError>(CoreError::OutOfBounds) && final(autoc)@ =~= old(autoc)@),
))]
#[inline(never)]
pub fn autocorrelate_f64(data: &[f64], autoc: &mut [f64]) -> Result<(), CoreError> {
    let n = data.len();
    let num_lags = autoc.len();
    if num_lags == 0 || num_lags > n {
        return Err(CoreError::OutOfBounds);
    }
    let mut lag: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= lag <= num_lags,
            num_lags == autoc@.len(),
            num_lags <= n,
            n == data@.len(),
        decreases num_lags - lag,
    ))]
    while lag < num_lags {
        let count = n - lag;
        let mut sum = 0.0f64;
        if let (Some(a), Some(b)) = (data.get(lag..n), data.get(0..count)) {
            let len = if a.len() < b.len() { a.len() } else { b.len() };
            let mut i: usize = 0;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    0 <= i <= len,
                    len <= a@.len(),
                    len <= b@.len(),
                decreases len - i,
            ))]
            while i < len {
                sum = fma_f64_soft(a[i], b[i], sum);
                i += 1;
            }
        }
        if lag < autoc.len() {
            autoc[lag] = sum;
        }
        lag += 1;
    }
    Ok(())
}

/// Computes `autoc[lag] = sum_{i=lag}^{N-1} (data[i] as f64) * (data[i - lag] as f64)`
/// using explicit `fma_f64_soft` (exact M3 encoder drop-in for `FLAC__lpc_compute_autocorrelation`).
/// Atomic on `Err`.
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        final(autoc)@.len() == old(autoc)@.len(),
        res.is_ok() <==> (old(autoc)@.len() > 0 && old(autoc)@.len() <= data@.len()),
        res.is_err() ==> (res == Err::<(), CoreError>(CoreError::OutOfBounds) && final(autoc)@ =~= old(autoc)@),
))]
#[inline(never)]
pub fn autocorrelate_f32_to_f64(data: &[f32], autoc: &mut [f64]) -> Result<(), CoreError> {
    let n = data.len();
    let num_lags = autoc.len();
    if num_lags == 0 || num_lags > n {
        return Err(CoreError::OutOfBounds);
    }
    let mut lag: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= lag <= num_lags,
            num_lags == autoc@.len(),
            num_lags <= n,
            n == data@.len(),
        decreases num_lags - lag,
    ))]
    while lag < num_lags {
        let count = n - lag;
        let mut sum = 0.0f64;
        if let (Some(a), Some(b)) = (data.get(lag..n), data.get(0..count)) {
            let len = if a.len() < b.len() { a.len() } else { b.len() };
            let mut i: usize = 0;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    0 <= i <= len,
                    len <= a@.len(),
                    len <= b@.len(),
                decreases len - i,
            ))]
            while i < len {
                sum = fma_f64_soft(a[i] as f64, b[i] as f64, sum);
                i += 1;
            }
        }
        if lag < autoc.len() {
            autoc[lag] = sum;
        }
        lag += 1;
    }
    Ok(())
}

/// Computes `sum_{i=0..len} history[i] * coeffs[i]` in `f32` using explicit `Vec8F32::fmadd` + `fma_f32`
/// (exact 2 vector FMAs for ReplayGain 16-tap noise shaping, `0 panic_bounds_check`).
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        res.is_ok() <==> history@.len() == coeffs@.len(),
        res.is_err() ==> res == Err::<f32, CoreError>(CoreError::OutOfBounds),
))]
#[inline(never)]
pub fn fir_dot_f32(history: &[f32], coeffs: &[f32]) -> Result<f32, CoreError> {
    if history.len() != coeffs.len() {
        return Err(CoreError::OutOfBounds);
    }
    Ok(dot_f32_same_len(history, coeffs))
}

/// Computes `sum_{i=0..len} history[i] * coeffs[i]` in `f64` using explicit `fma_f64_soft`.
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        res.is_ok() <==> history@.len() == coeffs@.len(),
        res.is_err() ==> res == Err::<f64, CoreError>(CoreError::OutOfBounds),
))]
#[inline(never)]
pub fn fir_dot_f64(history: &[f64], coeffs: &[f64]) -> Result<f64, CoreError> {
    let n = history.len();
    if coeffs.len() != n {
        return Err(CoreError::OutOfBounds);
    }
    let mut sum = 0.0f64;
    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= i <= n,
            n == history@.len(),
            n == coeffs@.len(),
        decreases n - i,
    ))]
    while i < n {
        if i < history.len() && i < coeffs.len() {
            sum = fma_f64_soft(history[i], coeffs[i], sum);
        }
        i += 1;
    }
    Ok(sum)
}

// =========================================================================
// 4. Biquad & General Direct Form I IIR Filters (ReplayGain 1.0, Explicit FMA)
// =========================================================================

/// Direct Form I biquad coefficients (`f32`):
/// `y[n] = b0*x[n] + b1*x[n-1] + b2*x[n-2] - a1*y[n-1] - a2*y[n-2]`.
#[cfg_attr(verus_only, verus_verify)]
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct BiquadCoeffsF32 {
    pub b0: f32,
    pub b1: f32,
    pub b2: f32,
    pub a1: f32,
    pub a2: f32,
}

/// Direct Form I biquad delay state (`f32`).
#[cfg_attr(verus_only, verus_verify)]
#[derive(Debug, Clone, Copy, PartialEq, Default)]
pub struct BiquadStateF32 {
    pub x1: f32,
    pub x2: f32,
    pub y1: f32,
    pub y2: f32,
}

/// Direct Form I biquad coefficients (`f64`).
#[cfg_attr(verus_only, verus_verify)]
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct BiquadCoeffsF64 {
    pub b0: f64,
    pub b1: f64,
    pub b2: f64,
    pub a1: f64,
    pub a2: f64,
}

/// Direct Form I biquad delay state (`f64`).
#[cfg_attr(verus_only, verus_verify)]
#[derive(Debug, Clone, Copy, PartialEq, Default)]
pub struct BiquadStateF64 {
    pub x1: f64,
    pub x2: f64,
    pub y1: f64,
    pub y2: f64,
}

/// Single Direct Form I biquad step in `f32` using 4 explicit `fma_f32` calls.
#[cfg_attr(verus_only, verus_verify)]
#[inline(always)]
pub fn biquad_step_f32(c: &BiquadCoeffsF32, s: &mut BiquadStateF32, x: f32) -> f32 {
    let acc = c.b0 * x;
    let acc = fma_f32(c.b1, s.x1, acc);
    let acc = fma_f32(c.b2, s.x2, acc);
    let acc = fma_f32(0.0f32 - c.a1, s.y1, acc);
    let y = fma_f32(0.0f32 - c.a2, s.y2, acc);
    s.x2 = s.x1;
    s.x1 = x;
    s.y2 = s.y1;
    s.y1 = y;
    y
}

/// Filters `input` into `output` through a Direct Form I `f32` biquad (`0 panic_bounds_check`).
/// Atomic on `Err`: mismatched lengths leave `s` and `output` unmodified.
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        final(output)@.len() == old(output)@.len(),
        res.is_ok() <==> input@.len() == old(output)@.len(),
        res.is_err() ==> (
            res == Err::<(), CoreError>(CoreError::OutOfBounds)
            && *final(s) == *old(s)
            && final(output)@ =~= old(output)@
        ),
))]
#[inline(never)]
pub fn biquad_filter_f32(
    c: &BiquadCoeffsF32,
    s: &mut BiquadStateF32,
    input: &[f32],
    output: &mut [f32],
) -> Result<(), CoreError> {
    let n = input.len();
    if output.len() != n {
        return Err(CoreError::OutOfBounds);
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= i <= n,
            n == input@.len(),
            n == output@.len(),
        decreases n - i,
    ))]
    while i < n {
        if i < input.len() && i < output.len() {
            output[i] = biquad_step_f32(c, s, input[i]);
        }
        i += 1;
    }
    Ok(())
}

/// Single Direct Form I biquad step in `f64` using 4 explicit `fma_f64_soft` calls.
#[cfg_attr(verus_only, verus_verify)]
#[inline(always)]
pub fn biquad_step_f64(c: &BiquadCoeffsF64, s: &mut BiquadStateF64, x: f64) -> f64 {
    let acc = c.b0 * x;
    let acc = fma_f64_soft(c.b1, s.x1, acc);
    let acc = fma_f64_soft(c.b2, s.x2, acc);
    let acc = fma_f64_soft(0.0f64 - c.a1, s.y1, acc);
    let y = fma_f64_soft(0.0f64 - c.a2, s.y2, acc);
    s.x2 = s.x1;
    s.x1 = x;
    s.y2 = s.y1;
    s.y1 = y;
    y
}

/// Filters `input` into `output` through a Direct Form I `f64` biquad (`0 panic_bounds_check`).
/// Atomic on `Err`.
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        final(output)@.len() == old(output)@.len(),
        res.is_ok() <==> input@.len() == old(output)@.len(),
        res.is_err() ==> (
            res == Err::<(), CoreError>(CoreError::OutOfBounds)
            && *final(s) == *old(s)
            && final(output)@ =~= old(output)@
        ),
))]
#[inline(never)]
pub fn biquad_filter_f64(
    c: &BiquadCoeffsF64,
    s: &mut BiquadStateF64,
    input: &[f64],
    output: &mut [f64],
) -> Result<(), CoreError> {
    let n = input.len();
    if output.len() != n {
        return Err(CoreError::OutOfBounds);
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= i <= n,
            n == input@.len(),
            n == output@.len(),
        decreases n - i,
    ))]
    while i < n {
        if i < input.len() && i < output.len() {
            output[i] = biquad_step_f64(c, s, input[i]);
        }
        i += 1;
    }
    Ok(())
}

/// General order-`N` Direct Form I IIR step in `f64` using explicit `fma_f64_soft`
/// (supports ReplayGain 1.0 10th-order Yule-Walker + 2nd-order Butterworth stages).
///
/// Computes `b[0] * x0 + sum_{k=1..=order} (b[k] * x_hist[k - 1] - a[k] * y_hist[k - 1])`
/// where `order = b.len() - 1`, requiring `b.len() >= 1`, `a.len() == b.len()`,
/// `x_hist.len() == order`, and `y_hist.len() == order`.
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        res.is_ok() <==> (
            b@.len() >= 1
            && a@.len() == b@.len()
            && x_hist@.len() == b@.len() - 1
            && y_hist@.len() == b@.len() - 1
        ),
        res.is_err() ==> res == Err::<f64, CoreError>(CoreError::OutOfBounds),
))]
#[inline(never)]
pub fn iir_df1_step_f64(
    x0: f64,
    x_hist: &[f64],
    y_hist: &[f64],
    b: &[f64],
    a: &[f64],
) -> Result<f64, CoreError> {
    if b.is_empty() || a.len() != b.len() {
        return Err(CoreError::OutOfBounds);
    }
    let order = b.len() - 1;
    if x_hist.len() != order || y_hist.len() != order {
        return Err(CoreError::OutOfBounds);
    }
    let mut acc = b[0] * x0;
    let mut k: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= k <= order,
            order + 1 == b@.len(),
            order + 1 == a@.len(),
            order == x_hist@.len(),
            order == y_hist@.len(),
        decreases order - k,
    ))]
    while k < order {
        let kp1 = k + 1;
        if kp1 < b.len() && kp1 < a.len() && k < x_hist.len() && k < y_hist.len() {
            acc = fma_f64_soft(b[kp1], x_hist[k], acc);
            acc = fma_f64_soft(0.0f64 - a[kp1], y_hist[k], acc);
        }
        k += 1;
    }
    Ok(acc)
}

#[cfg(all(test, not(verus_only)))]
mod tests {
    extern crate std;

    use super::*;
    use alloc::vec;
    use alloc::vec::Vec;

    fn same_f64_bits(a: f64, b: f64) -> bool {
        if a.is_nan() && b.is_nan() {
            true
        } else {
            a.to_bits() == b.to_bits()
        }
    }

    #[test]
    fn test_fma_f64_constants_exact_bits() {
        assert_eq!(POW2_512.to_bits(), 0x5ff0_0000_0000_0000);
        assert_eq!(POW2_M512.to_bits(), 0x1ff0_0000_0000_0000);
        assert_eq!(POW2_400.to_bits(), 0x58f0_0000_0000_0000);
        assert_eq!(POW2_M400.to_bits(), 0x26f0_0000_0000_0000);
        assert_eq!(POW2_950.to_bits(), 0x7b50_0000_0000_0000);
        assert_eq!(POW2_M120.to_bits(), 0x3870_0000_0000_0000);
        assert_eq!(POW2_52.to_bits(), 0x4330_0000_0000_0000);
        assert_eq!(MIN_NORMAL_F64.to_bits(), 0x0010_0000_0000_0000);
        assert_eq!(MIN_SUBNORMAL_F64.to_bits(), 0x0000_0000_0000_0001);
    }

    #[test]
    fn test_fma_f64_soft_option_r1_witness_and_killers() {
        // Option R1 Contract #2 witness in f64: (1 + 2^-52) * (1 - 2^-52) + (-1) == -2^-104
        let a = f64::from_bits(0x3ff0_0000_0000_0001);
        let b = f64::from_bits(0x3fef_ffff_ffff_fffe);
        let c = -1.0f64;
        assert_eq!(a * b + c, 0.0f64);
        let got = fma_f64_soft(a, b, c);
        let expected = f64::mul_add(a, b, c);
        assert_eq!(got.to_bits(), expected.to_bits());
        assert_eq!(got.to_bits(), 0xb970_0000_0000_0000); // -2^-104

        // Adversarial killer cases (overflowing product cancelled by -MAX, subnormal midpoints, signed zeros)
        let killers: &[(f64, f64, f64)] = &[
            (f64::MAX, 2.0, -f64::MAX),
            (f64::MAX, 1.5, -f64::MAX),
            (f64::from_bits(0x7fe0_0000_0000_0000), 4.0, -f64::MAX),
            (f64::from_bits(0x0000_0000_0000_0001), 0.5, 0.0),
            (f64::from_bits(0x0000_0000_0000_0001), 0.5, f64::from_bits(0x0000_0000_0000_0001)),
            (f64::from_bits(0x0000_0000_0000_0001), 0.5, f64::from_bits(0x0000_0000_0000_0002)),
            (f64::from_bits(0x0000_0000_0000_0001), 1.5, 0.0),
            (f64::from_bits(0x0000_0000_0000_0001), -0.5, -0.0),
            (1e-200, 1e-200, 1e-300),
            (1e-200, -1e-200, 1e-300),
            (1e200, 1e200, f64::NEG_INFINITY),
            (1e200, 1e200, f64::INFINITY),
            (1e-200, 1e-200, f64::from_bits(0x0000_0000_0000_0001)),
            (f64::from_bits(0x0010_0000_0000_0001), 0.5, f64::from_bits(0x0000_0000_0000_0001)),
            // Subnormal exact midpoint ± tiny perturbation
            (f64::from_bits(0x0000_0000_0000_0003), 0.5, 0.0),
            (f64::from_bits(0x0000_0000_0000_0003), 0.5, f64::from_bits(0x0000_0000_0000_0001) * 1e-100),
            (f64::from_bits(0x0000_0000_0000_0003), 0.5, -f64::from_bits(0x0000_0000_0000_0001) * 1e-100),
            // Exact cancellation -> +0.0
            (3.0, 7.0, -21.0),
            (-3.0, 7.0, 21.0),
            // Signed zeros
            (-0.0, 1.0, -0.0),
            (-0.0, -1.0, -0.0),
            (0.0, 1.0, -0.0),
            (1e-300, -1e-300, -0.0),
            (1e-300, 1e-300, -0.0),
        ];
        for &(x, y, z) in killers {
            let got = fma_f64_soft(x, y, z);
            let exp = f64::mul_add(x, y, z);
            assert!(
                same_f64_bits(got, exp),
                "killer mismatch ({x:e}, {y:e}, {z:e}): got={:#018x} exp={:#018x}",
                got.to_bits(),
                exp.to_bits()
            );
        }
    }

    #[test]
    fn test_fma_f64_soft_special_grid_and_random() {
        let vals: &[f64] = &[
            0.0,
            -0.0,
            1.0,
            -1.0,
            f64::from_bits(0x3ff0_0000_0000_0001),
            f64::from_bits(0x3fef_ffff_ffff_ffff),
            1e100,
            -1e100,
            1e-100,
            -1e-100,
            1e200,
            -1e200,
            1e-200,
            -1e-200,
            MIN_NORMAL_F64,
            -MIN_NORMAL_F64,
            MIN_SUBNORMAL_F64,
            -MIN_SUBNORMAL_F64,
            f64::MAX,
            -f64::MAX,
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::NAN,
        ];
        for &a in vals {
            for &b in vals {
                for &c in vals {
                    let got = fma_f64_soft(a, b, c);
                    let exp = f64::mul_add(a, b, c);
                    assert!(
                        same_f64_bits(got, exp),
                        "grid mismatch ({:#x}, {:#x}, {:#x}): got={:#x} exp={:#x}",
                        a.to_bits(),
                        b.to_bits(),
                        c.to_bits(),
                        got.to_bits(),
                        exp.to_bits()
                    );
                }
            }
        }

        // Pseudo-random normal + subnormal stress test
        let mut rng: u64 = 0x9E37_79B9_7F4A_7C15;
        let mut next_u64 = || -> u64 {
            rng ^= rng >> 12;
            rng ^= rng << 25;
            rng ^= rng >> 27;
            rng.wrapping_mul(0x2545_F491_4F6C_DD1D)
        };
        for _ in 0..20_000 {
            let a = f64::from_bits(next_u64());
            let b = f64::from_bits(next_u64());
            let c = f64::from_bits(next_u64());
            let got = fma_f64_soft(a, b, c);
            let exp = f64::mul_add(a, b, c);
            assert!(
                same_f64_bits(got, exp),
                "rand mismatch ({:#x}, {:#x}, {:#x}): got={:#x} exp={:#x}",
                a.to_bits(),
                b.to_bits(),
                c.to_bits(),
                got.to_bits(),
                exp.to_bits()
            );
        }
    }

    #[test]
    fn test_window_and_autocorrelate_and_fir_lengths() {
        for len in [0usize, 1, 7, 8, 9, 15, 16, 17, 65] {
            let inp: Vec<f32> = (0..len).map(|i| (i as f32) * 0.25 - 4.0).collect();
            let win: Vec<f32> = (0..len).map(|i| 0.5 + (i as f32) * 0.01).collect();
            let mut out = vec![0.0f32; len];
            apply_window_f32(&inp, &win, &mut out).unwrap();
            for i in 0..len {
                assert_eq!(out[i].to_bits(), (inp[i] * win[i]).to_bits());
            }

            let dot = fir_dot_f32(&inp, &win).unwrap();
            let inp64: Vec<f64> = inp.iter().map(|&x| x as f64).collect();
            let win64: Vec<f64> = win.iter().map(|&x| x as f64).collect();
            let dot64 = fir_dot_f64(&inp64, &win64).unwrap();
            assert!(((dot as f64) - dot64).abs() <= 1e-3 * dot64.abs() + 1e-5);

            if len >= 1 {
                let lags = len.min(13);
                let mut ac32 = vec![0.0f32; lags];
                let mut ac64 = vec![0.0f64; lags];
                let mut ac32_64 = vec![0.0f64; lags];
                autocorrelate_f32(&out, &mut ac32).unwrap();
                autocorrelate_f32_to_f64(&out, &mut ac32_64).unwrap();
                let out64: Vec<f64> = out.iter().map(|&x| x as f64).collect();
                autocorrelate_f64(&out64, &mut ac64).unwrap();
                for l in 0..lags {
                    assert_eq!(ac32_64[l].to_bits(), ac64[l].to_bits());
                    assert!(((ac32[l] as f64) - ac64[l]).abs() <= 1e-4 * ac64[l].abs() + 1e-4);
                }
            }
        }

        // Error atomicity
        let mut untouched = [42.0f32; 3];
        assert_eq!(
            apply_window_f32(&[1.0, 2.0], &[1.0, 2.0], &mut untouched),
            Err(CoreError::OutOfBounds)
        );
        assert_eq!(untouched, [42.0; 3]);
        assert_eq!(autocorrelate_f32(&[1.0, 2.0], &mut []), Err(CoreError::OutOfBounds));
        assert_eq!(autocorrelate_f32(&[1.0, 2.0], &mut untouched), Err(CoreError::OutOfBounds));
        assert_eq!(untouched, [42.0; 3]);
    }

    #[test]
    fn test_biquad_and_iir_df1() {
        // ReplayGain 48 kHz Butterworth 2nd-order stage
        let c64 = BiquadCoeffsF64 {
            b0: 0.985_001_757_872_42,
            b1: -1.970_003_515_744_84,
            b2: 0.985_001_757_872_42,
            a1: -1.969_778_555_826_18,
            a2: 0.970_228_475_663_50,
        };
        let c32 = BiquadCoeffsF32 {
            b0: c64.b0 as f32,
            b1: c64.b1 as f32,
            b2: c64.b2 as f32,
            a1: c64.a1 as f32,
            a2: c64.a2 as f32,
        };
        let impulse64 = [1.0, 0.0, 0.0, 0.0, 0.0];
        let impulse32 = [1.0f32, 0.0, 0.0, 0.0, 0.0];
        let mut out64 = [0.0f64; 5];
        let mut out32 = [0.0f32; 5];
        let mut s64 = BiquadStateF64::default();
        let mut s32 = BiquadStateF32::default();
        biquad_filter_f64(&c64, &mut s64, &impulse64, &mut out64).unwrap();
        biquad_filter_f32(&c32, &mut s32, &impulse32, &mut out32).unwrap();
        assert_eq!(out64[0], c64.b0);
        for i in 0..5 {
            assert!((out64[i] - out32[i] as f64).abs() < 1e-6);
        }

        // General DF1 matches biquad step for order 2
        let b = [c64.b0, c64.b1, c64.b2];
        let a = [1.0, c64.a1, c64.a2];
        let y0 = iir_df1_step_f64(1.0, &[0.0, 0.0], &[0.0, 0.0], &b, &a).unwrap();
        assert_eq!(y0.to_bits(), out64[0].to_bits());
        let y1 = iir_df1_step_f64(0.0, &[1.0, 0.0], &[y0, 0.0], &b, &a).unwrap();
        assert_eq!(y1.to_bits(), out64[1].to_bits());

        // Biquad error atomicity
        let mut s_check = BiquadStateF32 {
            x1: 1.0,
            x2: 2.0,
            y1: 3.0,
            y2: 4.0,
        };
        let mut bad_out = [9.0f32; 2];
        assert_eq!(
            biquad_filter_f32(&c32, &mut s_check, &impulse32, &mut bad_out),
            Err(CoreError::OutOfBounds)
        );
        assert_eq!(s_check.x1, 1.0);
        assert_eq!(bad_out, [9.0, 9.0]);
    }
}

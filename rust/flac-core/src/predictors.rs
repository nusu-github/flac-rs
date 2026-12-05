//! FIXED (orders 0..=4) and LPC (orders 1..=32) lossless predictors (F14, F15, Q2).
//!
//! Pure safe `#![no_std]` Rust with 0-gap Verus machine-checked proofs:
//! - FIXED (orders 0..=4): exact lossless invertibility & overflow-freedom across 32/64/33-bit paths.
//! - LPC (orders 1..=32): unbounded 64-bit accumulator overflow-freedom (`|sum| <= 2^51 < 2^63`),
//!   exact lossless invertibility, 32-bit vs 64-bit bit-exact equivalence, and `Vec8I32` AVX2 SIMD
//!   vs scalar mathematical specification bit-exact equivalence.

#![allow(clippy::manual_range_contains, clippy::manual_checked_ops)]

use crate::CoreError;
use crate::bitmath::silog2_i64;
use crate::simd_i32::Vec8I32;

#[cfg(verus_only)]
use crate::bitmath::{lemma_pow2_mono, lemma_pow2_positive, lemma_u64_shl1_is_pow2, pow2};
#[cfg(verus_only)]
use vstd::prelude::*;
#[cfg(not(verus_only))]
#[allow(unused_imports)]
use crate::{proof, proof_decl, proof_with, verus};

/// Maximum valid FIXED predictor order (RFC 9639).
#[cfg_attr(verus_only, verus_verify)]
pub const MAX_FIXED_ORDER: u32 = 4;

/// Maximum valid LPC predictor order (RFC 9639).
#[cfg_attr(verus_only, verus_verify)]
pub const MAX_LPC_ORDER: usize = 32;

/// Maximum valid LPC quantization right-shift (RFC 9639: 5-bit signed `0..=15`).
#[cfg_attr(verus_only, verus_verify)]
pub const MAX_LPC_SHIFT: u32 = 15;

/// Safe `i64` sample envelope for FIXED 64-bit predictor (`|s| <= 2^55`, `16 * 2^55 = 2^59 << i64::MAX`).
/// Covers all 33-bit signed stereo side channels (`[-2^32, 2^32 - 1]`) with `2^23x` headroom.
#[cfg_attr(verus_only, verus_verify)]
pub const FIXED_I64_LIMIT: i64 = 36_028_797_018_963_968; // 1i64 << 55

/// Exact 33-bit signed range lower bound (`-2^32`) and upper bound (`2^32 - 1`) for LPC `_i64`.
#[cfg_attr(verus_only, verus_verify)]
pub const LPC_I64_MIN: i64 = -4_294_967_296; // -(1i64 << 32)
#[cfg_attr(verus_only, verus_verify)]
pub const LPC_I64_MAX: i64 = 4_294_967_295; // (1i64 << 32) - 1

/// Exact 15-bit signed QLP coefficient bounds (`[-16384, 16383]`, `|c| <= 2^14`).
#[cfg_attr(verus_only, verus_verify)]
pub const QLP_COEFF_MIN: i32 = -16_384;
#[cfg_attr(verus_only, verus_verify)]
pub const QLP_COEFF_MAX: i32 = 16_383;

verus! {

// =========================================================================
// Shared Mathematical Specifications & Bridge Lemmas
// =========================================================================

pub open spec fn abs_int(x: int) -> int {
    if x >= 0 { x } else { -x }
}

pub open spec fn seq_i32_to_int(s: Seq<i32>) -> Seq<int> {
    Seq::new(s.len(), |i: int| s[i] as int)
}

pub open spec fn seq_i64_to_int(s: Seq<i64>) -> Seq<int> {
    Seq::new(s.len(), |i: int| s[i] as int)
}

/// Exact floor division by `2^shift`; matches Rust arithmetic right shift `>> shift`.
pub open spec fn arith_shr_int(sum: int, shift: nat) -> int {
    sum / (pow2(shift) as int)
}

/// Exact ceiling division by `2^shift` for `m >= 0`; matches upstream `-((-m) >> shift)` (`lpc.c:965`).
pub open spec fn ceil_div_pow2(m: int, shift: nat) -> int {
    (m + (pow2(shift) as int) - 1) / (pow2(shift) as int)
}

/// Recursive `max_{0 <= k < n} |s[k]|` (used to keep SIMD kernel preconditions ghost-free).
pub open spec fn max_abs_i32_seq(s: Seq<i32>, n: nat) -> int
    decreases n,
{
    if n == 0 {
        0
    } else {
        let prev = max_abs_i32_seq(s, (n - 1) as nat);
        let cur = abs_int(s[(n - 1) as int] as int);
        if cur > prev { cur } else { prev }
    }
}

/// L1 norm of first `k` QLP coefficients: `sum_{j=0}^{k-1} |coeffs[j]|`.
pub open spec fn coeff_abs_sum_spec(coeffs: Seq<int>, k: nat) -> int
    decreases k,
{
    if k == 0 {
        0
    } else {
        coeff_abs_sum_spec(coeffs, (k - 1) as nat) + abs_int(coeffs[(k - 1) as int])
    }
}

/// Exact mathematical FIXED prediction for `order in 0..=4` at sample index `idx >= order`.
pub open spec fn fixed_pred_spec(s: Seq<int>, order: nat, idx: int) -> int {
    if order == 0 {
        0
    } else if order == 1 {
        s[idx - 1]
    } else if order == 2 {
        2 * s[idx - 1] - s[idx - 2]
    } else if order == 3 {
        3 * s[idx - 1] - 3 * s[idx - 2] + s[idx - 3]
    } else {
        4 * s[idx - 1] - 6 * s[idx - 2] + 4 * s[idx - 3] - s[idx - 4]
    }
}

/// Exact mathematical LPC dot product over the first `k` taps: `sum_{j=0}^{k-1} coeffs[j] * signal[idx - 1 - j]`.
pub open spec fn lpc_dot_spec(signal: Seq<int>, coeffs: Seq<int>, idx: int, k: nat) -> int
    decreases k,
{
    if k == 0 {
        0
    } else {
        let j = (k - 1) as int;
        lpc_dot_spec(signal, coeffs, idx, (k - 1) as nat) + coeffs[j] * signal[idx - 1 - j]
    }
}

/// Complete LPC pre-shift prediction sum over all `coeffs.len()` taps.
pub open spec fn lpc_sum_spec(signal: Seq<int>, coeffs: Seq<int>, idx: int) -> int {
    lpc_dot_spec(signal, coeffs, idx, coeffs.len())
}

/// Complete LPC post-shift prediction value.
pub open spec fn lpc_pred_spec(signal: Seq<int>, coeffs: Seq<int>, idx: int, shift: nat) -> int {
    arith_shr_int(lpc_sum_spec(signal, coeffs, idx), shift)
}

pub proof fn lemma_i64_shr1(x: i64)
    ensures
        (x >> 1u64) as int == (x as int) / 2,
{
    assert(add(x >> 1u64, x >> 1u64) <= x && x <= add(add(x >> 1u64, x >> 1u64), 1i64))
        by (bit_vector);
    let q: i64 = x >> 1u64;
    assert(i64::MIN / 2 <= q && q <= i64::MAX / 2) by (bit_vector)
        requires q == (x >> 1u64);
    assert(add(q, q) as int == 2 * (q as int));
    assert(add(add(q, q), 1i64) as int == 2 * (q as int) + 1);
}

/// Proves Rust `i64 >> s` equals mathematical floor division `arith_shr_int(x, s)`.
pub proof fn lemma_i64_shr_is_arith_shr_int(x: i64, s: u32)
    requires
        s < 64,
    ensures
        (x >> (s as u64)) as int == arith_shr_int(x as int, s as nat),
    decreases s,
{
    if s == 0 {
        assert((x >> 0u64) == x) by (bit_vector);
        assert(pow2(0nat) == 1nat);
        assert((x as int) / 1int == x as int);
    } else {
        let sm1: u32 = (s - 1) as u32;
        lemma_i64_shr_is_arith_shr_int(x, sm1);
        let prev: i64 = x >> (sm1 as u64);
        lemma_i64_shr1(prev);
        let sm1_64: u64 = sm1 as u64;
        let s_64: u64 = s as u64;
        assert(add(sm1_64, 1u64) == s_64);
        assert(sm1_64 < 63u64 && s_64 == add(sm1_64, 1u64) ==> (x >> s_64) == ((x >> sm1_64) >> 1u64))
            by (bit_vector);
        assert((x >> (s as u64)) == (prev >> 1u64));
        let d: int = pow2(sm1 as nat) as int;
        lemma_pow2_positive(sm1 as nat);
        assert(pow2(s as nat) as int == 2 * d);
        assert(prev as int == (x as int) / d);
        assert((x as int) / (2 * d) == ((x as int) / d) / 2) by (nonlinear_arith)
            requires d >= 1;
        assert(arith_shr_int(x as int, s as nat) == (x as int) / (2 * d));
    }
}

/// Proves Rust `i32 >> s` equals mathematical floor division `arith_shr_int(x, s)`.
pub proof fn lemma_i32_shr_is_arith_shr_int(x: i32, s: u32)
    requires
        s < 32,
    ensures
        (x >> s) as int == arith_shr_int(x as int, s as nat),
{
    let s64: u64 = s as u64;
    assert(s < 32u32 && s64 == (s as u64) ==> ((x >> s) as i64) == ((x as i64) >> s64))
        by (bit_vector);
    lemma_i64_shr_is_arith_shr_int(x as i64, s);
}

/// Proves `|arith_shr_int(sum, shift)| <= ceil_div_pow2(m, shift)` whenever `|sum| <= m`.
pub proof fn lemma_arith_shr_abs_bound(sum: int, m: int, shift: nat)
    requires
        m >= 0,
        abs_int(sum) <= m,
    ensures
        abs_int(arith_shr_int(sum, shift)) <= ceil_div_pow2(m, shift),
{
    let d: int = pow2(shift) as int;
    lemma_pow2_positive(shift);
    let c: int = ceil_div_pow2(m, shift);
    assert(c >= 0 && d * c >= m) by (nonlinear_arith)
        requires m >= 0, d >= 1, c == (m + d - 1) / d;
    assert(-c <= sum / d && sum / d <= c) by (nonlinear_arith)
        requires d >= 1, c >= 0, -m <= sum && sum <= m, d * c >= m;
}

/// Proves upstream `-((-m) >> shift) == ceil_div_pow2(m, shift)` (`lpc.c:965`) and `0 <= ceil <= m`.
pub proof fn lemma_neg_shr_is_ceil_div_pow2(m: i64, shift: u32)
    requires
        0 <= m && m <= i64::MAX,
        shift < 64,
    ensures
        -((((-m) as i64) >> (shift as u64)) as int) == ceil_div_pow2(m as int, shift as nat),
        0 <= ceil_div_pow2(m as int, shift as nat) && ceil_div_pow2(m as int, shift as nat) <= m as int,
        -(m as int) <= (((-m) as i64) >> (shift as u64)) as int && (((-m) as i64) >> (shift as u64)) as int <= 0,
{
    lemma_i64_shr_is_arith_shr_int((-m) as i64, shift);
    let d: int = pow2(shift as nat) as int;
    lemma_pow2_positive(shift as nat);
    let mi: int = m as int;
    assert(-((-mi) / d) == (mi + d - 1) / d && 0 <= (mi + d - 1) / d && (mi + d - 1) / d <= mi) by (nonlinear_arith)
        requires mi >= 0, d >= 1;
}

pub proof fn lemma_max_abs_i32_seq_nonneg(s: Seq<i32>, n: nat)
    requires
        n <= s.len(),
    ensures
        max_abs_i32_seq(s, n) >= 0,
    decreases n,
{
    if n > 0 {
        lemma_max_abs_i32_seq_nonneg(s, (n - 1) as nat);
    }
}

pub proof fn lemma_max_abs_i32_seq_elem(s: Seq<i32>, n: nat, idx: int)
    requires
        0 <= idx < n <= s.len(),
    ensures
        abs_int(s[idx] as int) <= max_abs_i32_seq(s, n),
    decreases n,
{
    if idx < n - 1 {
        lemma_max_abs_i32_seq_elem(s, (n - 1) as nat, idx);
    }
}

pub proof fn lemma_coeff_abs_sum_nonneg(c: Seq<int>, k: nat)
    requires
        k <= c.len(),
    ensures
        coeff_abs_sum_spec(c, k) >= 0,
    decreases k,
{
    if k > 0 {
        lemma_coeff_abs_sum_nonneg(c, (k - 1) as nat);
    }
}

pub proof fn lemma_coeff_abs_sum_mono(c: Seq<int>, a: nat, b: nat)
    requires
        a <= b <= c.len(),
    ensures
        0 <= coeff_abs_sum_spec(c, a) <= coeff_abs_sum_spec(c, b),
    decreases b - a,
{
    if a == b {
        lemma_coeff_abs_sum_nonneg(c, a);
    } else {
        lemma_coeff_abs_sum_mono(c, a, (b - 1) as nat);
    }
}

/// Proves `|c * s| <= max_c * max_s` (isolated nonlinear_arith helper per Option R1 Risk R-5).
pub proof fn lemma_abs_mul_bound(c: int, s: int, max_c: int, max_s: int)
    requires
        0 <= max_c,
        0 <= max_s,
        abs_int(c) <= max_c,
        abs_int(s) <= max_s,
    ensures
        abs_int(c * s) <= max_c * max_s,
{
    assert(abs_int(c * s) == abs_int(c) * abs_int(s)) by (nonlinear_arith);
    assert(abs_int(c) * abs_int(s) <= max_c * max_s) by (nonlinear_arith)
        requires 0 <= abs_int(c) <= max_c, 0 <= abs_int(s) <= max_s;
}

/// Proves `|lpc_dot_spec(signal, coeffs, idx, k)| <= coeff_abs_sum_spec(coeffs, k) * max_sample`.
pub proof fn lemma_lpc_dot_l1_bound(
    signal: Seq<int>,
    coeffs: Seq<int>,
    idx: int,
    k: nat,
    max_sample: int,
)
    requires
        k <= coeffs.len(),
        coeffs.len() <= idx < signal.len(),
        max_sample >= 0,
        forall|m: int| idx - coeffs.len() <= m < idx ==> abs_int(signal[m]) <= max_sample,
    ensures
        abs_int(lpc_dot_spec(signal, coeffs, idx, k)) <= coeff_abs_sum_spec(coeffs, k) * max_sample,
    decreases k,
{
    if k == 0 {
        assert(coeff_abs_sum_spec(coeffs, 0) * max_sample == 0);
    } else {
        let km1 = (k - 1) as nat;
        let j = (k - 1) as int;
        lemma_lpc_dot_l1_bound(signal, coeffs, idx, km1, max_sample);
        lemma_abs_mul_bound(coeffs[j], signal[idx - 1 - j], abs_int(coeffs[j]), max_sample);
        let prev_sum = coeff_abs_sum_spec(coeffs, km1);
        let cur_c = abs_int(coeffs[j]);
        assert((prev_sum + cur_c) * max_sample == prev_sum * max_sample + cur_c * max_sample)
            by (nonlinear_arith);
    }
}

/// Proves unbounded 64-bit LPC accumulator bound: `|lpc_dot_spec(..., k)| <= k * max_coeff * max_sample`.
///
/// For RFC 9639 maximum parameters (`order <= 32`, `|c[j]| <= 2^14 = 16384`, `|s[m]| <= 2^32`):
/// `|sum| <= 32 * 2^14 * 2^32 = 2^51 = 2_251_799_813_685_248 < i64::MAX` (`2^63 - 1`).
pub proof fn lemma_lpc_dot_uniform_bound(
    signal: Seq<int>,
    coeffs: Seq<int>,
    idx: int,
    k: nat,
    max_coeff: int,
    max_sample: int,
)
    requires
        k <= coeffs.len(),
        coeffs.len() <= idx < signal.len(),
        0 <= max_coeff,
        0 <= max_sample,
        forall|j: int| 0 <= j < k ==> abs_int(coeffs[j]) <= max_coeff,
        forall|m: int| idx - coeffs.len() <= m < idx ==> abs_int(signal[m]) <= max_sample,
    ensures
        abs_int(lpc_dot_spec(signal, coeffs, idx, k)) <= (k as int) * (max_coeff * max_sample),
    decreases k,
{
    if k == 0 {
        assert(0int * (max_coeff * max_sample) == 0);
    } else {
        let km1 = (k - 1) as nat;
        let j = (k - 1) as int;
        lemma_lpc_dot_uniform_bound(signal, coeffs, idx, km1, max_coeff, max_sample);
        lemma_abs_mul_bound(coeffs[j], signal[idx - 1 - j], max_coeff, max_sample);
        let prod = max_coeff * max_sample;
        assert((km1 as int) * prod + prod == (k as int) * prod) by (nonlinear_arith)
            requires k == km1 + 1;
    }
}

/// Extensionality lemma: if `a` and `b` agree on `idx - coeffs.len() .. idx`, their LPC dots match.
pub proof fn lemma_lpc_dot_extensional(
    a: Seq<int>,
    b: Seq<int>,
    coeffs: Seq<int>,
    idx: int,
    k: nat,
)
    requires
        k <= coeffs.len(),
        coeffs.len() <= idx,
        idx < a.len(),
        idx < b.len(),
        forall|m: int| idx - coeffs.len() <= m < idx ==> a[m] == b[m],
    ensures
        lpc_dot_spec(a, coeffs, idx, k) == lpc_dot_spec(b, coeffs, idx, k),
    decreases k,
{
    if k > 0 {
        lemma_lpc_dot_extensional(a, b, coeffs, idx, (k - 1) as nat);
    }
}

/// Instantiation of `lemma_lpc_dot_uniform_bound` for RFC 9639 worst-case 33-bit side + 15-bit QLP.
pub proof fn lemma_lpc_64bit_overflow_free(
    signal: Seq<int>,
    coeffs: Seq<int>,
    idx: int,
    k: nat,
)
    requires
        k <= coeffs.len(),
        coeffs.len() <= 32,
        coeffs.len() <= idx < signal.len(),
        forall|j: int| 0 <= j < coeffs.len() ==> -16_384 <= coeffs[j] && coeffs[j] <= 16_383,
        forall|m: int| idx - coeffs.len() <= m < idx ==> -4_294_967_296 <= signal[m] && signal[m] <= 4_294_967_295,
    ensures
        abs_int(lpc_dot_spec(signal, coeffs, idx, k)) <= 2_251_799_813_685_248int,
        abs_int(lpc_dot_spec(signal, coeffs, idx, k)) < i64::MAX as int,
{
    lemma_lpc_dot_uniform_bound(signal, coeffs, idx, k, 16_384int, 4_294_967_296int);
    assert((k as int) * (16_384int * 4_294_967_296int) <= 32int * (16_384int * 4_294_967_296int))
        by (nonlinear_arith)
        requires 0 <= k <= 32;
}

} // verus!

// =========================================================================
// FIXED Predictors (Orders 0..=4) — Residual Computation & Signal Restoration
// =========================================================================

/// Computes FIXED predictor residuals (`order in 0..=4`) using a 64-bit accumulator
/// for `i32` input signals, enforcing the upstream `(i32::MIN, i32::MAX]` guard.
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        final(residual)@.len() == old(residual)@.len(),
        res.is_ok() ==> (
            order <= 4u32
            && signal@.len() >= order as usize
            && final(residual)@.len() == signal@.len() - order as usize
            && forall|k: int| 0 <= k < final(residual)@.len() ==> (
                final(residual)@[k] > i32::MIN
                && final(residual)@[k] as int == signal@[order as int + k] as int
                    - fixed_pred_spec(seq_i32_to_int(signal@), order as nat, order as int + k)
            )
        ),
        (order <= 4u32
            && signal@.len() >= order as usize
            && old(residual)@.len() == signal@.len() - order as usize
            && forall|k: int| 0 <= k < old(residual)@.len() ==> {
                let r = signal@[order as int + k] as int
                    - #[trigger] fixed_pred_spec(seq_i32_to_int(signal@), order as nat, order as int + k);
                (i32::MIN as int) < r && r <= i32::MAX as int
            }) ==> res.is_ok(),
))]
pub fn fixed_compute_residual_wide(
    signal: &[i32],
    order: u32,
    residual: &mut [i32],
) -> Result<(), CoreError> {
    if order > MAX_FIXED_ORDER {
        return Err(CoreError::InvalidFormat("FIXED predictor order > 4"));
    }
    let ord = order as usize;
    if signal.len() < ord || residual.len() != signal.len() - ord {
        return Err(CoreError::OutOfBounds);
    }
    let n = residual.len();
    match order {
        0 => {
            let mut k: usize = 0;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    0 <= k <= n,
                    order == 0u32,
                    n == residual@.len(),
                    n == old(residual)@.len(),
                    n == signal@.len(),
                    forall|j: int| 0 <= j < k ==> (
                        residual@[j] > i32::MIN
                        && residual@[j] as int == signal@[j] as int
                            - fixed_pred_spec(seq_i32_to_int(signal@), 0nat, j)
                    ),
                decreases n - k,
            ))]
            while k < n && k < signal.len() {
                let s = signal[k];
                if s == i32::MIN {
                    proof! {
                        assert(signal@[0int + k as int] as int
                            - fixed_pred_spec(seq_i32_to_int(signal@), 0nat, 0int + k as int) == i32::MIN as int);
                    }
                    return Err(CoreError::Overflow);
                }
                residual[k] = s;
                k += 1;
            }
        }
        1 => {
            if signal.is_empty() {
                return Err(CoreError::OutOfBounds);
            }
            let mut s1: i64 = signal[0] as i64;
            let mut k: usize = 0;
            let mut i: usize = 1;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    0 <= k <= n,
                    i == 1 + k,
                    order == 1u32,
                    n == residual@.len(),
                    n == old(residual)@.len(),
                    signal@.len() == 1 + n,
                    s1 == signal@[i - 1] as i64,
                    forall|j: int| 0 <= j < k ==> (
                        residual@[j] > i32::MIN
                        && residual@[j] as int == signal@[1int + j] as int
                            - fixed_pred_spec(seq_i32_to_int(signal@), 1nat, 1int + j)
                    ),
                decreases n - k,
            ))]
            while k < n && i < signal.len() {
                let cur = signal[i] as i64;
                let r = cur - s1;
                if r <= i32::MIN as i64 || r > i32::MAX as i64 {
                    proof! {
                        assert(r as int == signal@[1int + k as int] as int
                            - fixed_pred_spec(seq_i32_to_int(signal@), 1nat, 1int + k as int));
                    }
                    return Err(CoreError::Overflow);
                }
                residual[k] = r as i32;
                s1 = cur;
                k += 1;
                i += 1;
            }
        }
        2 => {
            if signal.len() < 2 {
                return Err(CoreError::OutOfBounds);
            }
            let mut s2: i64 = signal[0] as i64;
            let mut s1: i64 = signal[1] as i64;
            let mut k: usize = 0;
            let mut i: usize = 2;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    0 <= k <= n,
                    i == 2 + k,
                    order == 2u32,
                    n == residual@.len(),
                    n == old(residual)@.len(),
                    signal@.len() == 2 + n,
                    s1 == signal@[i - 1] as i64,
                    s2 == signal@[i - 2] as i64,
                    forall|j: int| 0 <= j < k ==> (
                        residual@[j] > i32::MIN
                        && residual@[j] as int == signal@[2int + j] as int
                            - fixed_pred_spec(seq_i32_to_int(signal@), 2nat, 2int + j)
                    ),
                decreases n - k,
            ))]
            while k < n && i < signal.len() {
                let cur = signal[i] as i64;
                let pred = 2 * s1 - s2;
                let r = cur - pred;
                if r <= i32::MIN as i64 || r > i32::MAX as i64 {
                    proof! {
                        assert(r as int == signal@[2int + k as int] as int
                            - fixed_pred_spec(seq_i32_to_int(signal@), 2nat, 2int + k as int));
                    }
                    return Err(CoreError::Overflow);
                }
                residual[k] = r as i32;
                s2 = s1;
                s1 = cur;
                k += 1;
                i += 1;
            }
        }
        3 => {
            if signal.len() < 3 {
                return Err(CoreError::OutOfBounds);
            }
            let mut s3: i64 = signal[0] as i64;
            let mut s2: i64 = signal[1] as i64;
            let mut s1: i64 = signal[2] as i64;
            let mut k: usize = 0;
            let mut i: usize = 3;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    0 <= k <= n,
                    i == 3 + k,
                    order == 3u32,
                    n == residual@.len(),
                    n == old(residual)@.len(),
                    signal@.len() == 3 + n,
                    s1 == signal@[i - 1] as i64,
                    s2 == signal@[i - 2] as i64,
                    s3 == signal@[i - 3] as i64,
                    forall|j: int| 0 <= j < k ==> (
                        residual@[j] > i32::MIN
                        && residual@[j] as int == signal@[3int + j] as int
                            - fixed_pred_spec(seq_i32_to_int(signal@), 3nat, 3int + j)
                    ),
                decreases n - k,
            ))]
            while k < n && i < signal.len() {
                let cur = signal[i] as i64;
                let pred = 3 * s1 - 3 * s2 + s3;
                let r = cur - pred;
                if r <= i32::MIN as i64 || r > i32::MAX as i64 {
                    proof! {
                        assert(r as int == signal@[3int + k as int] as int
                            - fixed_pred_spec(seq_i32_to_int(signal@), 3nat, 3int + k as int));
                    }
                    return Err(CoreError::Overflow);
                }
                residual[k] = r as i32;
                s3 = s2;
                s2 = s1;
                s1 = cur;
                k += 1;
                i += 1;
            }
        }
        _ => {
            if signal.len() < 4 {
                return Err(CoreError::OutOfBounds);
            }
            let mut s4: i64 = signal[0] as i64;
            let mut s3: i64 = signal[1] as i64;
            let mut s2: i64 = signal[2] as i64;
            let mut s1: i64 = signal[3] as i64;
            let mut k: usize = 0;
            let mut i: usize = 4;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    0 <= k <= n,
                    i == 4 + k,
                    order == 4u32,
                    n == residual@.len(),
                    n == old(residual)@.len(),
                    signal@.len() == 4 + n,
                    s1 == signal@[i - 1] as i64,
                    s2 == signal@[i - 2] as i64,
                    s3 == signal@[i - 3] as i64,
                    s4 == signal@[i - 4] as i64,
                    forall|j: int| 0 <= j < k ==> (
                        residual@[j] > i32::MIN
                        && residual@[j] as int == signal@[4int + j] as int
                            - fixed_pred_spec(seq_i32_to_int(signal@), 4nat, 4int + j)
                    ),
                decreases n - k,
            ))]
            while k < n && i < signal.len() {
                let cur = signal[i] as i64;
                let pred = 4 * s1 - 6 * s2 + 4 * s3 - s4;
                let r = cur - pred;
                if r <= i32::MIN as i64 || r > i32::MAX as i64 {
                    proof! {
                        assert(r as int == signal@[4int + k as int] as int
                            - fixed_pred_spec(seq_i32_to_int(signal@), 4nat, 4int + k as int));
                    }
                    return Err(CoreError::Overflow);
                }
                residual[k] = r as i32;
                s4 = s3;
                s3 = s2;
                s2 = s1;
                s1 = cur;
                k += 1;
                i += 1;
            }
        }
    }
    Ok(())
}

/// Computes FIXED predictor residuals (`order in 0..=4`) using a fast 32-bit loop when all samples
/// lie in `[-2^(31 - order), 2^(31 - order) - 1]`, falling back to `fixed_compute_residual_wide`.
/// Proven bit-exact identical to `fixed_compute_residual_wide` on ALL inputs.
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        final(residual)@.len() == old(residual)@.len(),
        res.is_ok() ==> (
            order <= 4u32
            && signal@.len() >= order as usize
            && final(residual)@.len() == signal@.len() - order as usize
            && forall|k: int| 0 <= k < final(residual)@.len() ==> (
                final(residual)@[k] > i32::MIN
                && final(residual)@[k] as int == signal@[order as int + k] as int
                    - fixed_pred_spec(seq_i32_to_int(signal@), order as nat, order as int + k)
            )
        ),
        (order <= 4u32
            && signal@.len() >= order as usize
            && old(residual)@.len() == signal@.len() - order as usize
            && forall|k: int| 0 <= k < old(residual)@.len() ==> {
                let r = signal@[order as int + k] as int
                    - #[trigger] fixed_pred_spec(seq_i32_to_int(signal@), order as nat, order as int + k);
                (i32::MIN as int) < r && r <= i32::MAX as int
            }) ==> res.is_ok(),
))]
pub fn fixed_compute_residual_i32(
    signal: &[i32],
    order: u32,
    residual: &mut [i32],
) -> Result<(), CoreError> {
    if order > MAX_FIXED_ORDER {
        return Err(CoreError::InvalidFormat("FIXED predictor order > 4"));
    }
    let ord = order as usize;
    if signal.len() < ord || residual.len() != signal.len() - ord {
        return Err(CoreError::OutOfBounds);
    }
    let sig_len = signal.len();
    if order == 0 {
        let n = residual.len();
        let mut k: usize = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant
                0 <= k <= n,
                order == 0u32,
                n == residual@.len(),
                n == old(residual)@.len(),
                n == signal@.len(),
                forall|j: int| 0 <= j < k ==> (
                    residual@[j] > i32::MIN
                    && residual@[j] as int == signal@[j] as int
                        - fixed_pred_spec(seq_i32_to_int(signal@), 0nat, j)
                ),
            decreases n - k,
        ))]
        while k < n && k < signal.len() {
            let s = signal[k];
            if s == i32::MIN {
                proof! {
                    assert(signal@[0int + k as int] as int
                        - fixed_pred_spec(seq_i32_to_int(signal@), 0nat, 0int + k as int) == i32::MIN as int);
                }
                return Err(CoreError::Overflow);
            }
            residual[k] = s;
            k += 1;
        }
        return Ok(());
    }

    // Check 32-bit overflow-free envelope: half = 2^(31 - order).
    let half: i32 = match order {
        1 => 1_073_741_824, // 2^30
        2 => 536_870_912,   // 2^29
        3 => 268_435_456,   // 2^28
        _ => 134_217_728,   // 2^27
    };
    let mut fits_i32 = true;
    let mut scan: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= scan <= sig_len,
            sig_len == signal@.len(),
            0 < half && half <= 1_073_741_824i32,
            fits_i32 ==> forall|m: int| 0 <= m < scan ==> (-half <= signal@[m] && signal@[m] < half),
        decreases sig_len - scan,
    ))]
    while scan < sig_len && fits_i32 {
        let v = signal[scan];
        if v < -half || v >= half {
            fits_i32 = false;
        }
        scan += 1;
    }
    if !fits_i32 {
        return fixed_compute_residual_wide(signal, order, residual);
    }

    let n = residual.len();
    match order {
        1 => {
            if signal.is_empty() {
                return Err(CoreError::OutOfBounds);
            }
            let mut s1: i32 = signal[0];
            let mut k: usize = 0;
            let mut i: usize = 1;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    0 <= k <= n,
                    i == 1 + k,
                    order == 1u32,
                    n == residual@.len(),
                    n == old(residual)@.len(),
                    sig_len == signal@.len(),
                    sig_len == 1 + n,
                    half == 1_073_741_824i32,
                    forall|m: int| 0 <= m < sig_len ==> (-half <= signal@[m] && signal@[m] < half),
                    s1 == signal@[i - 1],
                    forall|j: int| 0 <= j < k ==> (
                        residual@[j] > i32::MIN
                        && residual@[j] as int == signal@[1int + j] as int
                            - fixed_pred_spec(seq_i32_to_int(signal@), 1nat, 1int + j)
                    ),
                decreases n - k,
            ))]
            while k < n && i < signal.len() {
                let cur = signal[i];
                residual[k] = cur - s1;
                s1 = cur;
                k += 1;
                i += 1;
            }
        }
        2 => {
            if signal.len() < 2 {
                return Err(CoreError::OutOfBounds);
            }
            let mut s2: i32 = signal[0];
            let mut s1: i32 = signal[1];
            let mut k: usize = 0;
            let mut i: usize = 2;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    0 <= k <= n,
                    i == 2 + k,
                    order == 2u32,
                    n == residual@.len(),
                    n == old(residual)@.len(),
                    sig_len == signal@.len(),
                    sig_len == 2 + n,
                    half == 536_870_912i32,
                    forall|m: int| 0 <= m < sig_len ==> (-half <= signal@[m] && signal@[m] < half),
                    s1 == signal@[i - 1],
                    s2 == signal@[i - 2],
                    forall|j: int| 0 <= j < k ==> (
                        residual@[j] > i32::MIN
                        && residual@[j] as int == signal@[2int + j] as int
                            - fixed_pred_spec(seq_i32_to_int(signal@), 2nat, 2int + j)
                    ),
                decreases n - k,
            ))]
            while k < n && i < signal.len() {
                let cur = signal[i];
                let pred = 2 * s1 - s2;
                residual[k] = cur - pred;
                s2 = s1;
                s1 = cur;
                k += 1;
                i += 1;
            }
        }
        3 => {
            if signal.len() < 3 {
                return Err(CoreError::OutOfBounds);
            }
            let mut s3: i32 = signal[0];
            let mut s2: i32 = signal[1];
            let mut s1: i32 = signal[2];
            let mut k: usize = 0;
            let mut i: usize = 3;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    0 <= k <= n,
                    i == 3 + k,
                    order == 3u32,
                    n == residual@.len(),
                    n == old(residual)@.len(),
                    sig_len == signal@.len(),
                    sig_len == 3 + n,
                    half == 268_435_456i32,
                    forall|m: int| 0 <= m < sig_len ==> (-half <= signal@[m] && signal@[m] < half),
                    s1 == signal@[i - 1],
                    s2 == signal@[i - 2],
                    s3 == signal@[i - 3],
                    forall|j: int| 0 <= j < k ==> (
                        residual@[j] > i32::MIN
                        && residual@[j] as int == signal@[3int + j] as int
                            - fixed_pred_spec(seq_i32_to_int(signal@), 3nat, 3int + j)
                    ),
                decreases n - k,
            ))]
            while k < n && i < signal.len() {
                let cur = signal[i];
                let pred = 3 * s1 - 3 * s2 + s3;
                residual[k] = cur - pred;
                s3 = s2;
                s2 = s1;
                s1 = cur;
                k += 1;
                i += 1;
            }
        }
        _ => {
            if signal.len() < 4 {
                return Err(CoreError::OutOfBounds);
            }
            let mut s4: i32 = signal[0];
            let mut s3: i32 = signal[1];
            let mut s2: i32 = signal[2];
            let mut s1: i32 = signal[3];
            let mut k: usize = 0;
            let mut i: usize = 4;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    0 <= k <= n,
                    i == 4 + k,
                    order == 4u32,
                    n == residual@.len(),
                    n == old(residual)@.len(),
                    sig_len == signal@.len(),
                    sig_len == 4 + n,
                    half == 134_217_728i32,
                    forall|m: int| 0 <= m < sig_len ==> (-half <= signal@[m] && signal@[m] < half),
                    s1 == signal@[i - 1],
                    s2 == signal@[i - 2],
                    s3 == signal@[i - 3],
                    s4 == signal@[i - 4],
                    forall|j: int| 0 <= j < k ==> (
                        residual@[j] > i32::MIN
                        && residual@[j] as int == signal@[4int + j] as int
                            - fixed_pred_spec(seq_i32_to_int(signal@), 4nat, 4int + j)
                    ),
                decreases n - k,
            ))]
            while k < n && i < signal.len() {
                let cur = signal[i];
                let pred = 4 * s1 - 6 * s2 + 4 * s3 - s4;
                residual[k] = cur - pred;
                s4 = s3;
                s3 = s2;
                s2 = s1;
                s1 = cur;
                k += 1;
                i += 1;
            }
        }
    }
    Ok(())
}

/// Computes FIXED predictor residuals (`order in 0..=4`) for 33-bit `i64` stereo side signals,
/// enforcing the `(i32::MIN, i32::MAX]` residual guard.
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        final(residual)@.len() == old(residual)@.len(),
        res.is_ok() ==> (
            order <= 4u32
            && signal@.len() >= order as usize
            && final(residual)@.len() == signal@.len() - order as usize
            && forall|k: int| 0 <= k < final(residual)@.len() ==> (
                final(residual)@[k] > i32::MIN
                && final(residual)@[k] as int == signal@[order as int + k] as int
                    - fixed_pred_spec(seq_i64_to_int(signal@), order as nat, order as int + k)
            )
        ),
        (order <= 4u32
            && signal@.len() >= order as usize
            && old(residual)@.len() == signal@.len() - order as usize
            && (forall|m: int| 0 <= m < signal@.len() ==> -FIXED_I64_LIMIT <= signal@[m] && signal@[m] <= FIXED_I64_LIMIT)
            && forall|k: int| 0 <= k < old(residual)@.len() ==> {
                let r = signal@[order as int + k] as int
                    - #[trigger] fixed_pred_spec(seq_i64_to_int(signal@), order as nat, order as int + k);
                (i32::MIN as int) < r && r <= i32::MAX as int
            }) ==> res.is_ok(),
))]
pub fn fixed_compute_residual_i64(
    signal: &[i64],
    order: u32,
    residual: &mut [i32],
) -> Result<(), CoreError> {
    if order > MAX_FIXED_ORDER {
        return Err(CoreError::InvalidFormat("FIXED predictor order > 4"));
    }
    let ord = order as usize;
    if signal.len() < ord || residual.len() != signal.len() - ord {
        return Err(CoreError::OutOfBounds);
    }
    let mut scan: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= scan <= signal@.len(),
            forall|m: int| 0 <= m < scan ==> -FIXED_I64_LIMIT <= signal@[m] && signal@[m] <= FIXED_I64_LIMIT,
        decreases signal@.len() - scan,
    ))]
    while scan < signal.len() {
        let s = signal[scan];
        if s < -FIXED_I64_LIMIT || s > FIXED_I64_LIMIT {
            return Err(CoreError::Overflow);
        }
        scan += 1;
    }

    let _sig_len = signal.len();
    let n = residual.len();
    match order {
        0 => {
            let mut k: usize = 0;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    0 <= k <= n,
                    order == 0u32,
                    n == residual@.len(),
                    n == old(residual)@.len(),
                    _sig_len == signal@.len(),
                    _sig_len == n,
                    forall|m: int| 0 <= m < _sig_len ==> -FIXED_I64_LIMIT <= signal@[m] && signal@[m] <= FIXED_I64_LIMIT,
                    forall|j: int| 0 <= j < k ==> (
                        residual@[j] > i32::MIN
                        && residual@[j] as int == signal@[j] as int
                            - fixed_pred_spec(seq_i64_to_int(signal@), 0nat, j)
                    ),
                decreases n - k,
            ))]
            while k < n && k < signal.len() {
                let r = signal[k];
                if r <= i32::MIN as i64 || r > i32::MAX as i64 {
                    proof! {
                        assert(r as int == signal@[0int + k as int] as int
                            - fixed_pred_spec(seq_i64_to_int(signal@), 0nat, 0int + k as int));
                    }
                    return Err(CoreError::Overflow);
                }
                residual[k] = r as i32;
                k += 1;
            }
        }
        1 => {
            if signal.is_empty() {
                return Err(CoreError::OutOfBounds);
            }
            let mut s1: i64 = signal[0];
            let mut k: usize = 0;
            let mut i: usize = 1;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    0 <= k <= n,
                    i == 1 + k,
                    order == 1u32,
                    n == residual@.len(),
                    n == old(residual)@.len(),
                    _sig_len == signal@.len(),
                    _sig_len == 1 + n,
                    forall|m: int| 0 <= m < _sig_len ==> -FIXED_I64_LIMIT <= signal@[m] && signal@[m] <= FIXED_I64_LIMIT,
                    s1 == signal@[i - 1],
                    forall|j: int| 0 <= j < k ==> (
                        residual@[j] > i32::MIN
                        && residual@[j] as int == signal@[1int + j] as int
                            - fixed_pred_spec(seq_i64_to_int(signal@), 1nat, 1int + j)
                    ),
                decreases n - k,
            ))]
            while k < n && i < signal.len() {
                let cur = signal[i];
                let r = cur - s1;
                if r <= i32::MIN as i64 || r > i32::MAX as i64 {
                    proof! {
                        assert(r as int == signal@[1int + k as int] as int
                            - fixed_pred_spec(seq_i64_to_int(signal@), 1nat, 1int + k as int));
                    }
                    return Err(CoreError::Overflow);
                }
                residual[k] = r as i32;
                s1 = cur;
                k += 1;
                i += 1;
            }
        }
        2 => {
            if signal.len() < 2 {
                return Err(CoreError::OutOfBounds);
            }
            let mut s2: i64 = signal[0];
            let mut s1: i64 = signal[1];
            let mut k: usize = 0;
            let mut i: usize = 2;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    0 <= k <= n,
                    i == 2 + k,
                    order == 2u32,
                    n == residual@.len(),
                    n == old(residual)@.len(),
                    _sig_len == signal@.len(),
                    _sig_len == 2 + n,
                    forall|m: int| 0 <= m < _sig_len ==> -FIXED_I64_LIMIT <= signal@[m] && signal@[m] <= FIXED_I64_LIMIT,
                    s1 == signal@[i - 1],
                    s2 == signal@[i - 2],
                    forall|j: int| 0 <= j < k ==> (
                        residual@[j] > i32::MIN
                        && residual@[j] as int == signal@[2int + j] as int
                            - fixed_pred_spec(seq_i64_to_int(signal@), 2nat, 2int + j)
                    ),
                decreases n - k,
            ))]
            while k < n && i < signal.len() {
                let cur = signal[i];
                let pred = 2 * s1 - s2;
                let r = cur - pred;
                if r <= i32::MIN as i64 || r > i32::MAX as i64 {
                    proof! {
                        assert(r as int == signal@[2int + k as int] as int
                            - fixed_pred_spec(seq_i64_to_int(signal@), 2nat, 2int + k as int));
                    }
                    return Err(CoreError::Overflow);
                }
                residual[k] = r as i32;
                s2 = s1;
                s1 = cur;
                k += 1;
                i += 1;
            }
        }
        3 => {
            if signal.len() < 3 {
                return Err(CoreError::OutOfBounds);
            }
            let mut s3: i64 = signal[0];
            let mut s2: i64 = signal[1];
            let mut s1: i64 = signal[2];
            let mut k: usize = 0;
            let mut i: usize = 3;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    0 <= k <= n,
                    i == 3 + k,
                    order == 3u32,
                    n == residual@.len(),
                    n == old(residual)@.len(),
                    _sig_len == signal@.len(),
                    _sig_len == 3 + n,
                    forall|m: int| 0 <= m < _sig_len ==> -FIXED_I64_LIMIT <= signal@[m] && signal@[m] <= FIXED_I64_LIMIT,
                    s1 == signal@[i - 1],
                    s2 == signal@[i - 2],
                    s3 == signal@[i - 3],
                    forall|j: int| 0 <= j < k ==> (
                        residual@[j] > i32::MIN
                        && residual@[j] as int == signal@[3int + j] as int
                            - fixed_pred_spec(seq_i64_to_int(signal@), 3nat, 3int + j)
                    ),
                decreases n - k,
            ))]
            while k < n && i < signal.len() {
                let cur = signal[i];
                let pred = 3 * s1 - 3 * s2 + s3;
                let r = cur - pred;
                if r <= i32::MIN as i64 || r > i32::MAX as i64 {
                    proof! {
                        assert(r as int == signal@[3int + k as int] as int
                            - fixed_pred_spec(seq_i64_to_int(signal@), 3nat, 3int + k as int));
                    }
                    return Err(CoreError::Overflow);
                }
                residual[k] = r as i32;
                s3 = s2;
                s2 = s1;
                s1 = cur;
                k += 1;
                i += 1;
            }
        }
        _ => {
            if signal.len() < 4 {
                return Err(CoreError::OutOfBounds);
            }
            let mut s4: i64 = signal[0];
            let mut s3: i64 = signal[1];
            let mut s2: i64 = signal[2];
            let mut s1: i64 = signal[3];
            let mut k: usize = 0;
            let mut i: usize = 4;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    0 <= k <= n,
                    i == 4 + k,
                    order == 4u32,
                    n == residual@.len(),
                    n == old(residual)@.len(),
                    _sig_len == signal@.len(),
                    _sig_len == 4 + n,
                    forall|m: int| 0 <= m < _sig_len ==> -FIXED_I64_LIMIT <= signal@[m] && signal@[m] <= FIXED_I64_LIMIT,
                    s1 == signal@[i - 1],
                    s2 == signal@[i - 2],
                    s3 == signal@[i - 3],
                    s4 == signal@[i - 4],
                    forall|j: int| 0 <= j < k ==> (
                        residual@[j] > i32::MIN
                        && residual@[j] as int == signal@[4int + j] as int
                            - fixed_pred_spec(seq_i64_to_int(signal@), 4nat, 4int + j)
                    ),
                decreases n - k,
            ))]
            while k < n && i < signal.len() {
                let cur = signal[i];
                let pred = 4 * s1 - 6 * s2 + 4 * s3 - s4;
                let r = cur - pred;
                if r <= i32::MIN as i64 || r > i32::MAX as i64 {
                    proof! {
                        assert(r as int == signal@[4int + k as int] as int
                            - fixed_pred_spec(seq_i64_to_int(signal@), 4nat, 4int + k as int));
                    }
                    return Err(CoreError::Overflow);
                }
                residual[k] = r as i32;
                s4 = s3;
                s3 = s2;
                s2 = s1;
                s1 = cur;
                k += 1;
                i += 1;
            }
        }
    }
    Ok(())
}

/// Restores an `i32` signal from FIXED residuals (`order in 0..=4`) using a 64-bit accumulator.
/// Warmup samples are pre-populated in `data[0..order]` and preserved unchanged.
/// Never panics on corrupt streams: returns `Err(CoreError::Overflow)` if any restored sample leaves `i32`.
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        final(data)@.len() == old(data)@.len(),
        res.is_ok() ==> (
            order <= 4u32
            && old(data)@.len() >= order as usize
            && residual@.len() == old(data)@.len() - order as usize
            && (forall|j: int| 0 <= j < order as usize ==> final(data)@[j] == old(data)@[j])
            && forall|k: int| 0 <= k < residual@.len() ==>
                final(data)@[order as int + k] as int == residual@[k] as int
                    + fixed_pred_spec(seq_i32_to_int(final(data)@), order as nat, order as int + k)
        ),
        (order <= 4u32
            && old(data)@.len() >= order as usize
            && residual@.len() == old(data)@.len() - order as usize
            && exists|orig: Seq<i32>|
                #[trigger] orig.len() == old(data)@.len()
                && (forall|j: int| 0 <= j < order as int ==> orig[j] == old(data)@[j])
                && (forall|q: int| 0 <= q < residual@.len() ==>
                    residual@[q] as int == orig[order as int + q] as int
                        - fixed_pred_spec(seq_i32_to_int(orig), order as nat, order as int + q))
        ) ==> res.is_ok(),
))]
#[inline(never)]
pub fn fixed_restore_signal_wide(
    residual: &[i32],
    order: u32,
    data: &mut [i32],
) -> Result<(), CoreError> {
    fixed_restore_signal_i32(residual, order, data)
}

/// Restores an `i32` signal from FIXED residuals (`order in 0..=4`) using hoisted per-order
/// rolling-scalar loops with exact 64-bit prediction arithmetic and bounds-check-free indexing.
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        final(data)@.len() == old(data)@.len(),
        res.is_ok() ==> (
            order <= 4u32
            && old(data)@.len() >= order as usize
            && residual@.len() == old(data)@.len() - order as usize
            && (forall|j: int| 0 <= j < order as usize ==> final(data)@[j] == old(data)@[j])
            && forall|k: int| 0 <= k < residual@.len() ==>
                final(data)@[order as int + k] as int == residual@[k] as int
                    + fixed_pred_spec(seq_i32_to_int(final(data)@), order as nat, order as int + k)
        ),
        (order <= 4u32
            && old(data)@.len() >= order as usize
            && residual@.len() == old(data)@.len() - order as usize
            && exists|orig: Seq<i32>|
                #[trigger] orig.len() == old(data)@.len()
                && (forall|j: int| 0 <= j < order as int ==> orig[j] == old(data)@[j])
                && (forall|q: int| 0 <= q < residual@.len() ==>
                    residual@[q] as int == orig[order as int + q] as int
                        - fixed_pred_spec(seq_i32_to_int(orig), order as nat, order as int + q))
        ) ==> res.is_ok(),
))]
#[inline(never)]
pub fn fixed_restore_signal_i32(
    residual: &[i32],
    order: u32,
    data: &mut [i32],
) -> Result<(), CoreError> {
    if order > MAX_FIXED_ORDER {
        return Err(CoreError::InvalidFormat("FIXED predictor order > 4"));
    }
    let ord = order as usize;
    if data.len() < ord || residual.len() != data.len() - ord {
        return Err(CoreError::OutOfBounds);
    }
    let n = residual.len();
    match order {
        0 => {
            let mut k: usize = 0;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    0 <= k <= n,
                    order == 0u32,
                    n == residual@.len(),
                    data@.len() == n,
                    data@.len() == old(data)@.len(),
                    forall|j: int| 0 <= j < k ==>
                        data@[j] as int == residual@[j] as int
                            + fixed_pred_spec(seq_i32_to_int(data@), 0nat, j),
                decreases n - k,
            ))]
            while k < n && k < data.len() {
                data[k] = residual[k];
                k += 1;
            }
        }
        1 => {
            if data.is_empty() {
                return Err(CoreError::OutOfBounds);
            }
            let mut s1: i64 = data[0] as i64;
            let mut k: usize = 0;
            let mut i: usize = 1;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    0 <= k <= n,
                    i == 1 + k,
                    order == 1u32,
                    n == residual@.len(),
                    data@.len() == 1 + n,
                    data@.len() == old(data)@.len(),
                    data@[0] == old(data)@[0],
                    s1 == data@[i - 1] as i64,
                    forall|j: int| 0 <= j < k ==>
                        data@[1int + j] as int == residual@[j] as int
                            + fixed_pred_spec(seq_i32_to_int(data@), 1nat, 1int + j),
                    forall|orig: Seq<i32>|
                        #[trigger] orig.len() == old(data)@.len()
                        && (forall|j: int| 0 <= j < 1int ==> orig[j] == old(data)@[j])
                        && (forall|q: int| 0 <= q < n ==>
                            residual@[q] as int == orig[1int + q] as int
                                - fixed_pred_spec(seq_i32_to_int(orig), 1nat, 1int + q))
                        ==> (forall|m: int| 0 <= m < i ==> data@[m] == orig[m]),
                decreases n - k,
            ))]
            while k < n && i < data.len() {
                let val = (residual[k] as i64) + s1;
                proof! {
                    assert forall|orig: Seq<i32>|
                        #[trigger] orig.len() == old(data)@.len()
                        && (forall|j: int| 0 <= j < 1int ==> orig[j] == old(data)@[j])
                        && (forall|q: int| 0 <= q < n ==>
                            residual@[q] as int == orig[1int + q] as int
                                - fixed_pred_spec(seq_i32_to_int(orig), 1nat, 1int + q))
                    implies val as int == orig[i as int] as int by {
                        assert(fixed_pred_spec(seq_i32_to_int(data@), 1nat, i as int)
                            == fixed_pred_spec(seq_i32_to_int(orig), 1nat, i as int));
                    };
                }
                if val < i32::MIN as i64 || val > i32::MAX as i64 {
                    return Err(CoreError::Overflow);
                }
                data[i] = val as i32;
                s1 = val;
                k += 1;
                i += 1;
            }
        }
        2 => {
            if data.len() < 2 {
                return Err(CoreError::OutOfBounds);
            }
            let mut s2: i64 = data[0] as i64;
            let mut s1: i64 = data[1] as i64;
            let mut k: usize = 0;
            let mut i: usize = 2;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    0 <= k <= n,
                    i == 2 + k,
                    order == 2u32,
                    n == residual@.len(),
                    data@.len() == 2 + n,
                    data@.len() == old(data)@.len(),
                    forall|j: int| 0 <= j < 2 ==> data@[j] == old(data)@[j],
                    s1 == data@[i - 1] as i64,
                    s2 == data@[i - 2] as i64,
                    forall|j: int| 0 <= j < k ==>
                        data@[2int + j] as int == residual@[j] as int
                            + fixed_pred_spec(seq_i32_to_int(data@), 2nat, 2int + j),
                    forall|orig: Seq<i32>|
                        #[trigger] orig.len() == old(data)@.len()
                        && (forall|j: int| 0 <= j < 2int ==> orig[j] == old(data)@[j])
                        && (forall|q: int| 0 <= q < n ==>
                            residual@[q] as int == orig[2int + q] as int
                                - fixed_pred_spec(seq_i32_to_int(orig), 2nat, 2int + q))
                        ==> (forall|m: int| 0 <= m < i ==> data@[m] == orig[m]),
                decreases n - k,
            ))]
            while k < n && i < data.len() {
                let pred = 2 * s1 - s2;
                let val = (residual[k] as i64) + pred;
                proof! {
                    assert forall|orig: Seq<i32>|
                        #[trigger] orig.len() == old(data)@.len()
                        && (forall|j: int| 0 <= j < 2int ==> orig[j] == old(data)@[j])
                        && (forall|q: int| 0 <= q < n ==>
                            residual@[q] as int == orig[2int + q] as int
                                - fixed_pred_spec(seq_i32_to_int(orig), 2nat, 2int + q))
                    implies val as int == orig[i as int] as int by {
                        assert(fixed_pred_spec(seq_i32_to_int(data@), 2nat, i as int)
                            == fixed_pred_spec(seq_i32_to_int(orig), 2nat, i as int));
                    };
                }
                if val < i32::MIN as i64 || val > i32::MAX as i64 {
                    return Err(CoreError::Overflow);
                }
                data[i] = val as i32;
                s2 = s1;
                s1 = val;
                k += 1;
                i += 1;
            }
        }
        3 => {
            if data.len() < 3 {
                return Err(CoreError::OutOfBounds);
            }
            let mut s3: i64 = data[0] as i64;
            let mut s2: i64 = data[1] as i64;
            let mut s1: i64 = data[2] as i64;
            let mut k: usize = 0;
            let mut i: usize = 3;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    0 <= k <= n,
                    i == 3 + k,
                    order == 3u32,
                    n == residual@.len(),
                    data@.len() == 3 + n,
                    data@.len() == old(data)@.len(),
                    forall|j: int| 0 <= j < 3 ==> data@[j] == old(data)@[j],
                    s1 == data@[i - 1] as i64,
                    s2 == data@[i - 2] as i64,
                    s3 == data@[i - 3] as i64,
                    forall|j: int| 0 <= j < k ==>
                        data@[3int + j] as int == residual@[j] as int
                            + fixed_pred_spec(seq_i32_to_int(data@), 3nat, 3int + j),
                    forall|orig: Seq<i32>|
                        #[trigger] orig.len() == old(data)@.len()
                        && (forall|j: int| 0 <= j < 3int ==> orig[j] == old(data)@[j])
                        && (forall|q: int| 0 <= q < n ==>
                            residual@[q] as int == orig[3int + q] as int
                                - fixed_pred_spec(seq_i32_to_int(orig), 3nat, 3int + q))
                        ==> (forall|m: int| 0 <= m < i ==> data@[m] == orig[m]),
                decreases n - k,
            ))]
            while k < n && i < data.len() {
                let pred = 3 * s1 - 3 * s2 + s3;
                let val = (residual[k] as i64) + pred;
                proof! {
                    assert forall|orig: Seq<i32>|
                        #[trigger] orig.len() == old(data)@.len()
                        && (forall|j: int| 0 <= j < 3int ==> orig[j] == old(data)@[j])
                        && (forall|q: int| 0 <= q < n ==>
                            residual@[q] as int == orig[3int + q] as int
                                - fixed_pred_spec(seq_i32_to_int(orig), 3nat, 3int + q))
                    implies val as int == orig[i as int] as int by {
                        assert(fixed_pred_spec(seq_i32_to_int(data@), 3nat, i as int)
                            == fixed_pred_spec(seq_i32_to_int(orig), 3nat, i as int));
                    };
                }
                if val < i32::MIN as i64 || val > i32::MAX as i64 {
                    return Err(CoreError::Overflow);
                }
                data[i] = val as i32;
                s3 = s2;
                s2 = s1;
                s1 = val;
                k += 1;
                i += 1;
            }
        }
        _ => {
            if data.len() < 4 {
                return Err(CoreError::OutOfBounds);
            }
            let mut s4: i64 = data[0] as i64;
            let mut s3: i64 = data[1] as i64;
            let mut s2: i64 = data[2] as i64;
            let mut s1: i64 = data[3] as i64;
            let mut k: usize = 0;
            let mut i: usize = 4;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    0 <= k <= n,
                    i == 4 + k,
                    order == 4u32,
                    n == residual@.len(),
                    data@.len() == 4 + n,
                    data@.len() == old(data)@.len(),
                    forall|j: int| 0 <= j < 4 ==> data@[j] == old(data)@[j],
                    s1 == data@[i - 1] as i64,
                    s2 == data@[i - 2] as i64,
                    s3 == data@[i - 3] as i64,
                    s4 == data@[i - 4] as i64,
                    forall|j: int| 0 <= j < k ==>
                        data@[4int + j] as int == residual@[j] as int
                            + fixed_pred_spec(seq_i32_to_int(data@), 4nat, 4int + j),
                    forall|orig: Seq<i32>|
                        #[trigger] orig.len() == old(data)@.len()
                        && (forall|j: int| 0 <= j < 4int ==> orig[j] == old(data)@[j])
                        && (forall|q: int| 0 <= q < n ==>
                            residual@[q] as int == orig[4int + q] as int
                                - fixed_pred_spec(seq_i32_to_int(orig), 4nat, 4int + q))
                        ==> (forall|m: int| 0 <= m < i ==> data@[m] == orig[m]),
                decreases n - k,
            ))]
            while k < n && i < data.len() {
                let pred = 4 * s1 - 6 * s2 + 4 * s3 - s4;
                let val = (residual[k] as i64) + pred;
                proof! {
                    assert forall|orig: Seq<i32>|
                        #[trigger] orig.len() == old(data)@.len()
                        && (forall|j: int| 0 <= j < 4int ==> orig[j] == old(data)@[j])
                        && (forall|q: int| 0 <= q < n ==>
                            residual@[q] as int == orig[4int + q] as int
                                - fixed_pred_spec(seq_i32_to_int(orig), 4nat, 4int + q))
                    implies val as int == orig[i as int] as int by {
                        assert(fixed_pred_spec(seq_i32_to_int(data@), 4nat, i as int)
                            == fixed_pred_spec(seq_i32_to_int(orig), 4nat, i as int));
                    };
                }
                if val < i32::MIN as i64 || val > i32::MAX as i64 {
                    return Err(CoreError::Overflow);
                }
                data[i] = val as i32;
                s4 = s3;
                s3 = s2;
                s2 = s1;
                s1 = val;
                k += 1;
                i += 1;
            }
        }
    }
    Ok(())
}

/// Restores a 33-bit `i64` stereo side signal from FIXED residuals (`order in 0..=4`).
/// Warmup samples are pre-populated in `data[0..order]`. Returns `Err(CoreError::Overflow)`
/// if warmup or any restored sample leaves `[-2^55, 2^55]` (never panics on corrupt streams).
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        final(data)@.len() == old(data)@.len(),
        res.is_ok() ==> (
            order <= 4u32
            && old(data)@.len() >= order as usize
            && residual@.len() == old(data)@.len() - order as usize
            && (forall|j: int| 0 <= j < order as usize ==> final(data)@[j] == old(data)@[j])
            && (forall|m: int| 0 <= m < final(data)@.len() ==> -FIXED_I64_LIMIT <= final(data)@[m] && final(data)@[m] <= FIXED_I64_LIMIT)
            && forall|k: int| 0 <= k < residual@.len() ==>
                final(data)@[order as int + k] as int == residual@[k] as int
                    + fixed_pred_spec(seq_i64_to_int(final(data)@), order as nat, order as int + k)
        ),
        (order <= 4u32
            && old(data)@.len() >= order as usize
            && residual@.len() == old(data)@.len() - order as usize
            && exists|orig: Seq<i64>|
                #[trigger] orig.len() == old(data)@.len()
                && (forall|m: int| 0 <= m < orig.len() ==> -FIXED_I64_LIMIT <= orig[m] && orig[m] <= FIXED_I64_LIMIT)
                && (forall|j: int| 0 <= j < order as int ==> orig[j] == old(data)@[j])
                && (forall|q: int| 0 <= q < residual@.len() ==>
                    residual@[q] as int == orig[order as int + q] as int
                        - fixed_pred_spec(seq_i64_to_int(orig), order as nat, order as int + q))
        ) ==> res.is_ok(),
))]
#[inline(never)]
pub fn fixed_restore_signal_i64(
    residual: &[i32],
    order: u32,
    data: &mut [i64],
) -> Result<(), CoreError> {
    if order > MAX_FIXED_ORDER {
        return Err(CoreError::InvalidFormat("FIXED predictor order > 4"));
    }
    let ord = order as usize;
    if data.len() < ord || residual.len() != data.len() - ord {
        return Err(CoreError::OutOfBounds);
    }
    let mut w: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= w <= ord,
            ord == order as usize,
            ord <= data@.len(),
            data@ =~= old(data)@,
            forall|m: int| 0 <= m < w ==> -FIXED_I64_LIMIT <= data@[m] && data@[m] <= FIXED_I64_LIMIT,
        decreases ord - w,
    ))]
    while w < ord {
        if data[w] < -FIXED_I64_LIMIT || data[w] > FIXED_I64_LIMIT {
            proof! {
                assert forall|orig: Seq<i64>|
                    #[trigger] orig.len() == old(data)@.len()
                    && (forall|m: int| 0 <= m < orig.len() ==> -FIXED_I64_LIMIT <= orig[m] && orig[m] <= FIXED_I64_LIMIT)
                    && (forall|j: int| 0 <= j < order as int ==> orig[j] == old(data)@[j])
                implies false by {
                    assert(orig[w as int] == data@[w as int]);
                };
            }
            return Err(CoreError::Overflow);
        }
        w += 1;
    }

    let n = residual.len();
    match order {
        0 => {
            let mut k: usize = 0;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    0 <= k <= n,
                    order == 0u32,
                    n == residual@.len(),
                    data@.len() == n,
                    data@.len() == old(data)@.len(),
                    forall|m: int| 0 <= m < k ==> -FIXED_I64_LIMIT <= data@[m] && data@[m] <= FIXED_I64_LIMIT,
                    forall|j: int| 0 <= j < k ==>
                        data@[j] as int == residual@[j] as int
                            + fixed_pred_spec(seq_i64_to_int(data@), 0nat, j),
                decreases n - k,
            ))]
            while k < n && k < data.len() {
                data[k] = residual[k] as i64;
                k += 1;
            }
        }
        1 => {
            if data.is_empty() {
                return Err(CoreError::OutOfBounds);
            }
            let mut s1: i64 = data[0];
            let mut k: usize = 0;
            let mut i: usize = 1;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    0 <= k <= n,
                    i == 1 + k,
                    order == 1u32,
                    n == residual@.len(),
                    data@.len() == 1 + n,
                    data@.len() == old(data)@.len(),
                    data@[0] == old(data)@[0],
                    forall|m: int| 0 <= m < i ==> -FIXED_I64_LIMIT <= data@[m] && data@[m] <= FIXED_I64_LIMIT,
                    s1 == data@[i - 1],
                    forall|j: int| 0 <= j < k ==>
                        data@[1int + j] as int == residual@[j] as int
                            + fixed_pred_spec(seq_i64_to_int(data@), 1nat, 1int + j),
                    forall|orig: Seq<i64>|
                        #[trigger] orig.len() == old(data)@.len()
                        && (forall|m: int| 0 <= m < orig.len() ==> -FIXED_I64_LIMIT <= orig[m] && orig[m] <= FIXED_I64_LIMIT)
                        && (forall|j: int| 0 <= j < 1int ==> orig[j] == old(data)@[j])
                        && (forall|q: int| 0 <= q < n ==>
                            residual@[q] as int == orig[1int + q] as int
                                - fixed_pred_spec(seq_i64_to_int(orig), 1nat, 1int + q))
                        ==> (forall|m: int| 0 <= m < i ==> data@[m] == orig[m]),
                decreases n - k,
            ))]
            while k < n && i < data.len() {
                let val = (residual[k] as i64) + s1;
                proof! {
                    assert forall|orig: Seq<i64>|
                        #[trigger] orig.len() == old(data)@.len()
                        && (forall|m: int| 0 <= m < orig.len() ==> -FIXED_I64_LIMIT <= orig[m] && orig[m] <= FIXED_I64_LIMIT)
                        && (forall|j: int| 0 <= j < 1int ==> orig[j] == old(data)@[j])
                        && (forall|q: int| 0 <= q < n ==>
                            residual@[q] as int == orig[1int + q] as int
                                - fixed_pred_spec(seq_i64_to_int(orig), 1nat, 1int + q))
                    implies val as int == orig[i as int] as int by {
                        assert(fixed_pred_spec(seq_i64_to_int(data@), 1nat, i as int)
                            == fixed_pred_spec(seq_i64_to_int(orig), 1nat, i as int));
                    };
                }
                if val < -FIXED_I64_LIMIT || val > FIXED_I64_LIMIT {
                    return Err(CoreError::Overflow);
                }
                data[i] = val;
                s1 = val;
                k += 1;
                i += 1;
            }
        }
        2 => {
            if data.len() < 2 {
                return Err(CoreError::OutOfBounds);
            }
            let mut s2: i64 = data[0];
            let mut s1: i64 = data[1];
            let mut k: usize = 0;
            let mut i: usize = 2;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    0 <= k <= n,
                    i == 2 + k,
                    order == 2u32,
                    n == residual@.len(),
                    data@.len() == 2 + n,
                    data@.len() == old(data)@.len(),
                    forall|j: int| 0 <= j < 2 ==> data@[j] == old(data)@[j],
                    forall|m: int| 0 <= m < i ==> -FIXED_I64_LIMIT <= data@[m] && data@[m] <= FIXED_I64_LIMIT,
                    s1 == data@[i - 1],
                    s2 == data@[i - 2],
                    forall|j: int| 0 <= j < k ==>
                        data@[2int + j] as int == residual@[j] as int
                            + fixed_pred_spec(seq_i64_to_int(data@), 2nat, 2int + j),
                    forall|orig: Seq<i64>|
                        #[trigger] orig.len() == old(data)@.len()
                        && (forall|m: int| 0 <= m < orig.len() ==> -FIXED_I64_LIMIT <= orig[m] && orig[m] <= FIXED_I64_LIMIT)
                        && (forall|j: int| 0 <= j < 2int ==> orig[j] == old(data)@[j])
                        && (forall|q: int| 0 <= q < n ==>
                            residual@[q] as int == orig[2int + q] as int
                                - fixed_pred_spec(seq_i64_to_int(orig), 2nat, 2int + q))
                        ==> (forall|m: int| 0 <= m < i ==> data@[m] == orig[m]),
                decreases n - k,
            ))]
            while k < n && i < data.len() {
                let pred = 2 * s1 - s2;
                let val = (residual[k] as i64) + pred;
                proof! {
                    assert forall|orig: Seq<i64>|
                        #[trigger] orig.len() == old(data)@.len()
                        && (forall|m: int| 0 <= m < orig.len() ==> -FIXED_I64_LIMIT <= orig[m] && orig[m] <= FIXED_I64_LIMIT)
                        && (forall|j: int| 0 <= j < 2int ==> orig[j] == old(data)@[j])
                        && (forall|q: int| 0 <= q < n ==>
                            residual@[q] as int == orig[2int + q] as int
                                - fixed_pred_spec(seq_i64_to_int(orig), 2nat, 2int + q))
                    implies val as int == orig[i as int] as int by {
                        assert(fixed_pred_spec(seq_i64_to_int(data@), 2nat, i as int)
                            == fixed_pred_spec(seq_i64_to_int(orig), 2nat, i as int));
                    };
                }
                if val < -FIXED_I64_LIMIT || val > FIXED_I64_LIMIT {
                    return Err(CoreError::Overflow);
                }
                data[i] = val;
                s2 = s1;
                s1 = val;
                k += 1;
                i += 1;
            }
        }
        3 => {
            if data.len() < 3 {
                return Err(CoreError::OutOfBounds);
            }
            let mut s3: i64 = data[0];
            let mut s2: i64 = data[1];
            let mut s1: i64 = data[2];
            let mut k: usize = 0;
            let mut i: usize = 3;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    0 <= k <= n,
                    i == 3 + k,
                    order == 3u32,
                    n == residual@.len(),
                    data@.len() == 3 + n,
                    data@.len() == old(data)@.len(),
                    forall|j: int| 0 <= j < 3 ==> data@[j] == old(data)@[j],
                    forall|m: int| 0 <= m < i ==> -FIXED_I64_LIMIT <= data@[m] && data@[m] <= FIXED_I64_LIMIT,
                    s1 == data@[i - 1],
                    s2 == data@[i - 2],
                    s3 == data@[i - 3],
                    forall|j: int| 0 <= j < k ==>
                        data@[3int + j] as int == residual@[j] as int
                            + fixed_pred_spec(seq_i64_to_int(data@), 3nat, 3int + j),
                    forall|orig: Seq<i64>|
                        #[trigger] orig.len() == old(data)@.len()
                        && (forall|m: int| 0 <= m < orig.len() ==> -FIXED_I64_LIMIT <= orig[m] && orig[m] <= FIXED_I64_LIMIT)
                        && (forall|j: int| 0 <= j < 3int ==> orig[j] == old(data)@[j])
                        && (forall|q: int| 0 <= q < n ==>
                            residual@[q] as int == orig[3int + q] as int
                                - fixed_pred_spec(seq_i64_to_int(orig), 3nat, 3int + q))
                        ==> (forall|m: int| 0 <= m < i ==> data@[m] == orig[m]),
                decreases n - k,
            ))]
            while k < n && i < data.len() {
                let pred = 3 * s1 - 3 * s2 + s3;
                let val = (residual[k] as i64) + pred;
                proof! {
                    assert forall|orig: Seq<i64>|
                        #[trigger] orig.len() == old(data)@.len()
                        && (forall|m: int| 0 <= m < orig.len() ==> -FIXED_I64_LIMIT <= orig[m] && orig[m] <= FIXED_I64_LIMIT)
                        && (forall|j: int| 0 <= j < 3int ==> orig[j] == old(data)@[j])
                        && (forall|q: int| 0 <= q < n ==>
                            residual@[q] as int == orig[3int + q] as int
                                - fixed_pred_spec(seq_i64_to_int(orig), 3nat, 3int + q))
                    implies val as int == orig[i as int] as int by {
                        assert(fixed_pred_spec(seq_i64_to_int(data@), 3nat, i as int)
                            == fixed_pred_spec(seq_i64_to_int(orig), 3nat, i as int));
                    };
                }
                if val < -FIXED_I64_LIMIT || val > FIXED_I64_LIMIT {
                    return Err(CoreError::Overflow);
                }
                data[i] = val;
                s3 = s2;
                s2 = s1;
                s1 = val;
                k += 1;
                i += 1;
            }
        }
        _ => {
            if data.len() < 4 {
                return Err(CoreError::OutOfBounds);
            }
            let mut s4: i64 = data[0];
            let mut s3: i64 = data[1];
            let mut s2: i64 = data[2];
            let mut s1: i64 = data[3];
            let mut k: usize = 0;
            let mut i: usize = 4;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    0 <= k <= n,
                    i == 4 + k,
                    order == 4u32,
                    n == residual@.len(),
                    data@.len() == 4 + n,
                    data@.len() == old(data)@.len(),
                    forall|j: int| 0 <= j < 4 ==> data@[j] == old(data)@[j],
                    forall|m: int| 0 <= m < i ==> -FIXED_I64_LIMIT <= data@[m] && data@[m] <= FIXED_I64_LIMIT,
                    s1 == data@[i - 1],
                    s2 == data@[i - 2],
                    s3 == data@[i - 3],
                    s4 == data@[i - 4],
                    forall|j: int| 0 <= j < k ==>
                        data@[4int + j] as int == residual@[j] as int
                            + fixed_pred_spec(seq_i64_to_int(data@), 4nat, 4int + j),
                    forall|orig: Seq<i64>|
                        #[trigger] orig.len() == old(data)@.len()
                        && (forall|m: int| 0 <= m < orig.len() ==> -FIXED_I64_LIMIT <= orig[m] && orig[m] <= FIXED_I64_LIMIT)
                        && (forall|j: int| 0 <= j < 4int ==> orig[j] == old(data)@[j])
                        && (forall|q: int| 0 <= q < n ==>
                            residual@[q] as int == orig[4int + q] as int
                                - fixed_pred_spec(seq_i64_to_int(orig), 4nat, 4int + q))
                        ==> (forall|m: int| 0 <= m < i ==> data@[m] == orig[m]),
                decreases n - k,
            ))]
            while k < n && i < data.len() {
                let pred = 4 * s1 - 6 * s2 + 4 * s3 - s4;
                let val = (residual[k] as i64) + pred;
                proof! {
                    assert forall|orig: Seq<i64>|
                        #[trigger] orig.len() == old(data)@.len()
                        && (forall|m: int| 0 <= m < orig.len() ==> -FIXED_I64_LIMIT <= orig[m] && orig[m] <= FIXED_I64_LIMIT)
                        && (forall|j: int| 0 <= j < 4int ==> orig[j] == old(data)@[j])
                        && (forall|q: int| 0 <= q < n ==>
                            residual@[q] as int == orig[4int + q] as int
                                - fixed_pred_spec(seq_i64_to_int(orig), 4nat, 4int + q))
                    implies val as int == orig[i as int] as int by {
                        assert(fixed_pred_spec(seq_i64_to_int(data@), 4nat, i as int)
                            == fixed_pred_spec(seq_i64_to_int(orig), 4nat, i as int));
                    };
                }
                if val < -FIXED_I64_LIMIT || val > FIXED_I64_LIMIT {
                    return Err(CoreError::Overflow);
                }
                data[i] = val;
                s4 = s3;
                s3 = s2;
                s2 = s1;
                s1 = val;
                k += 1;
                i += 1;
            }
        }
    }
    Ok(())
}

// =========================================================================
// LPC Bound Helpers (`src/libFLAC/lpc.c:942-968`)
// =========================================================================

/// Computes the exact L1 norm `sum_{j=0..coeffs.len()} |coeffs[j]|` in `u64` (requires `1..=32` coeffs).
#[cfg_attr(verus_only, verus_spec(sum =>
    requires 1 <= coeffs@.len() && coeffs@.len() <= 32,
    ensures
        sum as int == coeff_abs_sum_spec(seq_i32_to_int(coeffs@), coeffs@.len()),
        sum <= 32u64 * 2_147_483_648u64,
))]
#[inline]
fn compute_coeff_abs_sum(coeffs: &[i32]) -> u64 {
    let order = coeffs.len();
    let mut acc: u64 = 0;
    let mut j: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= j <= order,
            order == coeffs@.len(),
            order <= 32,
            acc as int == coeff_abs_sum_spec(seq_i32_to_int(coeffs@), j as nat),
            acc <= (j as u64) * 2_147_483_648u64,
        decreases order - j,
    ))]
    while j < order {
        let c = coeffs[j] as i64;
        let ac = if c >= 0 { c as u64 } else { (-c) as u64 };
        acc += ac;
        j += 1;
    }
    acc
}

/// Computes `max_prediction_value_before_shift = (1 << (subframe_bps - 1)) * sum(|coeffs[j]|)`
/// (`src/libFLAC/lpc.c:942-950`).
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        res.is_ok() ==> (
            1 <= subframe_bps && subframe_bps <= 33
            && 1 <= coeffs@.len() && coeffs@.len() <= 32
            && res.unwrap() as int == (pow2((subframe_bps - 1) as nat) as int)
                * coeff_abs_sum_spec(seq_i32_to_int(coeffs@), coeffs@.len())
        ),
))]
pub fn lpc_max_prediction_value_before_shift(
    subframe_bps: u32,
    coeffs: &[i32],
) -> Result<u64, CoreError> {
    if subframe_bps == 0 || subframe_bps > 33 {
        return Err(CoreError::InvalidFormat("subframe_bps out of 1..=33"));
    }
    if coeffs.is_empty() || coeffs.len() > MAX_LPC_ORDER {
        return Err(CoreError::InvalidFormat("LPC order out of 1..=32"));
    }
    let abs_sum = compute_coeff_abs_sum(coeffs);
    let max_abs_sample: u64 = 1u64 << ((subframe_bps - 1) as u64);
    proof! {
        lemma_u64_shl1_is_pow2((subframe_bps - 1) as u32);
    }
    match max_abs_sample.checked_mul(abs_sum) {
        Some(v) => Ok(v),
        None => Err(CoreError::Overflow),
    }
}

/// Computes `lpc_max_prediction_before_shift_bps = silog2(max_prediction_value_before_shift)`
/// (`src/libFLAC/lpc.c:952-958`).
///
/// Crucially: `bps <= 32` implies `max_prediction_value_before_shift <= i32::MAX` (`2^31 - 1`),
/// guaranteeing every partial LPC sum fits in `i32` without overflow!
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        res.is_ok() ==> (
            1 <= subframe_bps && subframe_bps <= 33
            && 1 <= coeffs@.len() && coeffs@.len() <= 32
            && (res.unwrap() <= 32u32 ==>
                (pow2((subframe_bps - 1) as nat) as int)
                    * coeff_abs_sum_spec(seq_i32_to_int(coeffs@), coeffs@.len()) <= i32::MAX as int)
        ),
))]
pub fn lpc_max_prediction_before_shift_bps(
    subframe_bps: u32,
    coeffs: &[i32],
) -> Result<u32, CoreError> {
    let max_pred = lpc_max_prediction_value_before_shift(subframe_bps, coeffs)?;
    if max_pred > i64::MAX as u64 {
        return Err(CoreError::Overflow);
    }
    let bps = silog2_i64(max_pred as i64);
    proof! {
        if bps <= 32u32 && max_pred > 0 {
            lemma_pow2_mono((bps - 1) as nat, 31nat);
            lemma_u64_shl1_is_pow2(31u32);
            assert((1u64 << 31u64) == 2_147_483_648u64) by (bit_vector);
        }
    }
    Ok(bps)
}

/// Computes `lpc_max_residual_bps = silog2((1 << (subframe_bps - 1)) + ceil(max_pred / 2^shift))`
/// (`src/libFLAC/lpc.c:960-968`).
///
/// Crucially: `bps <= 32` implies `2^(subframe_bps - 1) + ceil_div_pow2(max_pred, shift) <= i32::MAX`,
/// guaranteeing every residual stays in `[-i32::MAX, i32::MAX] == (i32::MIN, i32::MAX]`!
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        res.is_ok() ==> (
            1 <= subframe_bps && subframe_bps <= 33
            && 1 <= coeffs@.len() && coeffs@.len() <= 32
            && shift <= MAX_LPC_SHIFT
            && (res.unwrap() <= 32u32 ==> {
                let max_s = pow2((subframe_bps - 1) as nat) as int;
                let max_p = max_s * coeff_abs_sum_spec(seq_i32_to_int(coeffs@), coeffs@.len());
                max_s + ceil_div_pow2(max_p, shift as nat) <= i32::MAX as int
            })
        ),
))]
pub fn lpc_max_residual_bps(
    subframe_bps: u32,
    coeffs: &[i32],
    shift: u32,
) -> Result<u32, CoreError> {
    if shift > MAX_LPC_SHIFT {
        return Err(CoreError::InvalidFormat("LPC shift > 15"));
    }
    let max_pred = lpc_max_prediction_value_before_shift(subframe_bps, coeffs)?;
    if max_pred > i64::MAX as u64 {
        return Err(CoreError::Overflow);
    }
    let max_pred_i64 = max_pred as i64;
    proof! {
        lemma_neg_shr_is_ceil_div_pow2(max_pred_i64, shift);
        lemma_u64_shl1_is_pow2((subframe_bps - 1) as u32);
        let b64: u64 = (subframe_bps - 1) as u64;
        assert(b64 <= 32u64 ==> (1u64 << b64) <= 4_294_967_296u64) by (bit_vector);
    }
    let neg_shifted: i64 = (-max_pred_i64) >> (shift as u64);
    let pred_after_shift: i64 = -neg_shifted;
    let max_abs_sample: i64 = (1u64 << ((subframe_bps - 1) as u64)) as i64;
    let max_res = match max_abs_sample.checked_add(pred_after_shift) {
        Some(v) => v,
        None => return Err(CoreError::Overflow),
    };
    let bps = silog2_i64(max_res);
    proof! {
        if bps <= 32u32 && max_res > 0 {
            lemma_pow2_mono((bps - 1) as nat, 31nat);
            lemma_u64_shl1_is_pow2(31u32);
            assert((1u64 << 31u64) == 2_147_483_648u64) by (bit_vector);
        }
    }
    Ok(bps)
}

// =========================================================================
// LPC Residual Computation — 64-bit Wide, 33-bit `i64`, 32-bit Scalar, & `Vec8I32` SIMD
// =========================================================================

/// Computes LPC residuals (`order in 1..=32`, `shift in 0..=15`) using a 64-bit accumulator
/// for `i32` input signals, enforcing the `(i32::MIN, i32::MAX]` guard.
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        final(residual)@.len() == old(residual)@.len(),
        res.is_ok() ==> (
            1 <= coeffs@.len() && coeffs@.len() <= 32
            && shift <= MAX_LPC_SHIFT
            && signal@.len() >= coeffs@.len()
            && final(residual)@.len() == signal@.len() - coeffs@.len()
            && forall|k: int| 0 <= k < final(residual)@.len() ==> (
                final(residual)@[k] > i32::MIN
                && final(residual)@[k] as int == signal@[coeffs@.len() as int + k] as int
                    - lpc_pred_spec(seq_i32_to_int(signal@), seq_i32_to_int(coeffs@), coeffs@.len() as int + k, shift as nat)
            )
        ),
        (1 <= coeffs@.len() && coeffs@.len() <= 32
            && shift <= MAX_LPC_SHIFT
            && signal@.len() >= coeffs@.len()
            && old(residual)@.len() == signal@.len() - coeffs@.len()
            && (forall|j: int| 0 <= j < coeffs@.len() ==> QLP_COEFF_MIN <= coeffs@[j] && coeffs@[j] <= QLP_COEFF_MAX)
            && forall|k: int| 0 <= k < old(residual)@.len() ==> {
                let r = signal@[coeffs@.len() as int + k] as int
                    - #[trigger] lpc_pred_spec(seq_i32_to_int(signal@), seq_i32_to_int(coeffs@), coeffs@.len() as int + k, shift as nat);
                (i32::MIN as int) < r && r <= i32::MAX as int
            }) ==> res.is_ok(),
))]
#[inline(never)]
pub fn lpc_compute_residual_wide(
    signal: &[i32],
    coeffs: &[i32],
    shift: u32,
    residual: &mut [i32],
) -> Result<(), CoreError> {
    let order = coeffs.len();
    if order == 0 || order > MAX_LPC_ORDER {
        return Err(CoreError::InvalidFormat("LPC order out of 1..=32"));
    }
    if shift > MAX_LPC_SHIFT {
        return Err(CoreError::InvalidFormat("LPC shift > 15"));
    }
    if signal.len() < order || residual.len() != signal.len() - order {
        return Err(CoreError::OutOfBounds);
    }

    // Validate 15-bit signed QLP coefficient range so |sum| <= 32 * 2^14 * 2^31 = 2^50 << i64::MAX.
    let mut cj: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= cj <= order,
            order == coeffs@.len(),
            forall|m: int| 0 <= m < cj ==> QLP_COEFF_MIN <= coeffs@[m] && coeffs@[m] <= QLP_COEFF_MAX,
        decreases order - cj,
    ))]
    while cj < order {
        if coeffs[cj] < QLP_COEFF_MIN || coeffs[cj] > QLP_COEFF_MAX {
            return Err(CoreError::Overflow);
        }
        cj += 1;
    }

    let _sig_len = signal.len();
    let n = residual.len();
    let shift64 = shift as u64;
    let mut k: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= k <= n,
            1 <= order <= 32,
            order == coeffs@.len(),
            shift <= MAX_LPC_SHIFT,
            shift64 == shift as u64,
            n == residual@.len(),
            n == old(residual)@.len(),
            _sig_len == signal@.len(),
            _sig_len == order + n,
            forall|m: int| 0 <= m < order ==> QLP_COEFF_MIN <= coeffs@[m] && coeffs@[m] <= QLP_COEFF_MAX,
            forall|q: int| 0 <= q < k ==> (
                residual@[q] > i32::MIN
                && residual@[q] as int == signal@[order as int + q] as int
                    - lpc_pred_spec(seq_i32_to_int(signal@), seq_i32_to_int(coeffs@), order as int + q, shift as nat)
            ),
        decreases n - k,
    ))]
    while k < n {
        let idx = order + k;
        let mut sum: i64 = 0;
        let mut j: usize = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant
                0 <= j <= order,
                1 <= order <= 32,
                order == coeffs@.len(),
                idx == order + k,
                idx < signal@.len(),
                forall|m: int| 0 <= m < order ==> QLP_COEFF_MIN <= coeffs@[m] && coeffs@[m] <= QLP_COEFF_MAX,
                sum as int == lpc_dot_spec(seq_i32_to_int(signal@), seq_i32_to_int(coeffs@), idx as int, j as nat),
                abs_int(sum as int) <= 2_251_799_813_685_248int,
            decreases order - j,
        ))]
        while j < order {
            let s_idx = idx - 1 - j;
            if s_idx < signal.len() {
                let c64 = coeffs[j] as i64;
                let s64 = signal[s_idx] as i64;
                proof! {
                    lemma_abs_mul_bound(c64 as int, s64 as int, 16_384int, 2_147_483_648int);
                    lemma_lpc_64bit_overflow_free(
                        seq_i32_to_int(signal@),
                        seq_i32_to_int(coeffs@),
                        idx as int,
                        (j + 1) as nat,
                    );
                }
                let term = c64 * s64;
                sum += term;
            }
            j += 1;
        }
        proof! {
            lemma_i64_shr_is_arith_shr_int(sum, shift);
            lemma_arith_shr_abs_bound(sum as int, 2_251_799_813_685_248int, shift as nat);
            lemma_neg_shr_is_ceil_div_pow2(2_251_799_813_685_248i64, shift);
        }
        let pred = sum >> shift64;
        let r = (signal[idx] as i64) - pred;
        if r <= i32::MIN as i64 || r > i32::MAX as i64 {
            proof! {
                assert(r as int == signal@[coeffs@.len() as int + k as int] as int
                    - lpc_pred_spec(seq_i32_to_int(signal@), seq_i32_to_int(coeffs@), coeffs@.len() as int + k as int, shift as nat));
            }
            return Err(CoreError::Overflow);
        }
        residual[k] = r as i32;
        k += 1;
    }
    Ok(())
}

/// Computes LPC residuals (`order in 1..=32`, `shift in 0..=15`) for 33-bit `i64` stereo side signals.
/// Proves 64-bit accumulator overflow-freedom (`|sum| <= 32 * 2^14 * 2^32 = 2^51 < 2^63 - 1`)
/// and enforces the `(i32::MIN, i32::MAX]` residual guard.
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        final(residual)@.len() == old(residual)@.len(),
        res.is_ok() ==> (
            1 <= coeffs@.len() && coeffs@.len() <= 32
            && shift <= MAX_LPC_SHIFT
            && signal@.len() >= coeffs@.len()
            && final(residual)@.len() == signal@.len() - coeffs@.len()
            && forall|k: int| 0 <= k < final(residual)@.len() ==> (
                final(residual)@[k] > i32::MIN
                && final(residual)@[k] as int == signal@[coeffs@.len() as int + k] as int
                    - lpc_pred_spec(seq_i64_to_int(signal@), seq_i32_to_int(coeffs@), coeffs@.len() as int + k, shift as nat)
            )
        ),
        (1 <= coeffs@.len() && coeffs@.len() <= 32
            && shift <= MAX_LPC_SHIFT
            && signal@.len() >= coeffs@.len()
            && old(residual)@.len() == signal@.len() - coeffs@.len()
            && (forall|j: int| 0 <= j < coeffs@.len() ==> QLP_COEFF_MIN <= coeffs@[j] && coeffs@[j] <= QLP_COEFF_MAX)
            && (forall|m: int| 0 <= m < signal@.len() ==> LPC_I64_MIN <= signal@[m] && signal@[m] <= LPC_I64_MAX)
            && forall|k: int| 0 <= k < old(residual)@.len() ==> {
                let r = signal@[coeffs@.len() as int + k] as int
                    - #[trigger] lpc_pred_spec(seq_i64_to_int(signal@), seq_i32_to_int(coeffs@), coeffs@.len() as int + k, shift as nat);
                (i32::MIN as int) < r && r <= i32::MAX as int
            }) ==> res.is_ok(),
))]
#[inline(never)]
pub fn lpc_compute_residual_i64(
    signal: &[i64],
    coeffs: &[i32],
    shift: u32,
    residual: &mut [i32],
) -> Result<(), CoreError> {
    let order = coeffs.len();
    if order == 0 || order > MAX_LPC_ORDER {
        return Err(CoreError::InvalidFormat("LPC order out of 1..=32"));
    }
    if shift > MAX_LPC_SHIFT {
        return Err(CoreError::InvalidFormat("LPC shift > 15"));
    }
    if signal.len() < order || residual.len() != signal.len() - order {
        return Err(CoreError::OutOfBounds);
    }

    let mut cj: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= cj <= order,
            order == coeffs@.len(),
            forall|m: int| 0 <= m < cj ==> QLP_COEFF_MIN <= coeffs@[m] && coeffs@[m] <= QLP_COEFF_MAX,
        decreases order - cj,
    ))]
    while cj < order {
        if coeffs[cj] < QLP_COEFF_MIN || coeffs[cj] > QLP_COEFF_MAX {
            return Err(CoreError::Overflow);
        }
        cj += 1;
    }

    let mut scan: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= scan <= signal@.len(),
            forall|m: int| 0 <= m < scan ==> LPC_I64_MIN <= signal@[m] && signal@[m] <= LPC_I64_MAX,
        decreases signal@.len() - scan,
    ))]
    while scan < signal.len() {
        if signal[scan] < LPC_I64_MIN || signal[scan] > LPC_I64_MAX {
            return Err(CoreError::Overflow);
        }
        scan += 1;
    }

    let _sig_len = signal.len();
    let n = residual.len();
    let shift64 = shift as u64;
    let mut k: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= k <= n,
            1 <= order <= 32,
            order == coeffs@.len(),
            shift <= MAX_LPC_SHIFT,
            shift64 == shift as u64,
            n == residual@.len(),
            n == old(residual)@.len(),
            _sig_len == signal@.len(),
            _sig_len == order + n,
            forall|m: int| 0 <= m < order ==> QLP_COEFF_MIN <= coeffs@[m] && coeffs@[m] <= QLP_COEFF_MAX,
            forall|m: int| 0 <= m < _sig_len ==> LPC_I64_MIN <= signal@[m] && signal@[m] <= LPC_I64_MAX,
            forall|q: int| 0 <= q < k ==> (
                residual@[q] > i32::MIN
                && residual@[q] as int == signal@[order as int + q] as int
                    - lpc_pred_spec(seq_i64_to_int(signal@), seq_i32_to_int(coeffs@), order as int + q, shift as nat)
            ),
        decreases n - k,
    ))]
    while k < n {
        let idx = order + k;
        let mut sum: i64 = 0;
        let mut j: usize = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant
                0 <= j <= order,
                1 <= order <= 32,
                order == coeffs@.len(),
                idx == order + k,
                idx < signal@.len(),
                forall|m: int| 0 <= m < order ==> QLP_COEFF_MIN <= coeffs@[m] && coeffs@[m] <= QLP_COEFF_MAX,
                forall|m: int| 0 <= m < signal@.len() ==> LPC_I64_MIN <= signal@[m] && signal@[m] <= LPC_I64_MAX,
                sum as int == lpc_dot_spec(seq_i64_to_int(signal@), seq_i32_to_int(coeffs@), idx as int, j as nat),
                abs_int(sum as int) <= 2_251_799_813_685_248int,
            decreases order - j,
        ))]
        while j < order {
            let s_idx = idx - 1 - j;
            if s_idx < signal.len() {
                let c64 = coeffs[j] as i64;
                let s64 = signal[s_idx];
                proof! {
                    lemma_abs_mul_bound(c64 as int, s64 as int, 16_384int, 4_294_967_296int);
                    lemma_lpc_64bit_overflow_free(
                        seq_i64_to_int(signal@),
                        seq_i32_to_int(coeffs@),
                        idx as int,
                        (j + 1) as nat,
                    );
                }
                let term = c64 * s64;
                sum += term;
            }
            j += 1;
        }
        proof! {
            lemma_i64_shr_is_arith_shr_int(sum, shift);
            lemma_arith_shr_abs_bound(sum as int, 2_251_799_813_685_248int, shift as nat);
            lemma_neg_shr_is_ceil_div_pow2(2_251_799_813_685_248i64, shift);
        }
        let pred = sum >> shift64;
        let r = signal[idx] - pred;
        if r <= i32::MIN as i64 || r > i32::MAX as i64 {
            proof! {
                assert(r as int == signal@[coeffs@.len() as int + k as int] as int
                    - lpc_pred_spec(seq_i64_to_int(signal@), seq_i32_to_int(coeffs@), coeffs@.len() as int + k as int, shift as nat));
            }
            return Err(CoreError::Overflow);
        }
        residual[k] = r as i32;
        k += 1;
    }
    Ok(())
}

/// Scans `signal` for `max_abs = max_{m} |signal[m]|` (in `u64`, handling `i32::MIN`).
#[cfg_attr(verus_only, verus_spec(max_abs =>
    ensures
        max_abs as int == max_abs_i32_seq(signal@, signal@.len()),
        max_abs <= 2_147_483_648u64,
))]
#[inline]
fn compute_max_abs_i32(signal: &[i32]) -> u64 {
    let n = signal.len();
    let mut best: u64 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= i <= n,
            n == signal@.len(),
            best as int == max_abs_i32_seq(signal@, i as nat),
            best <= 2_147_483_648u64,
        decreases n - i,
    ))]
    while i < n {
        let v = signal[i] as i64;
        let av = if v >= 0 { v as u64 } else { (-v) as u64 };
        if av > best {
            best = av;
        }
        i += 1;
    }
    best
}

/// Helper: checks whether `max_p = abs_coeff_sum * max_s <= i32::MAX` and
/// `max_s + ceil_div_pow2(max_p, shift) <= i32::MAX`.
#[cfg_attr(verus_only, verus_spec(ok =>
    requires
        1 <= coeffs@.len() && coeffs@.len() <= 32,
        shift <= MAX_LPC_SHIFT,
    ensures
        ok ==> {
            let max_s = max_abs_i32_seq(signal@, signal@.len());
            let max_p = coeff_abs_sum_spec(seq_i32_to_int(coeffs@), coeffs@.len()) * max_s;
            max_p <= i32::MAX as int
            && max_s + ceil_div_pow2(max_p, shift as nat) <= i32::MAX as int
        },
))]
#[inline]
fn lpc_fits_i32_fast_path(signal: &[i32], coeffs: &[i32], shift: u32) -> bool {
    let abs_sum = compute_coeff_abs_sum(coeffs);
    let max_s = compute_max_abs_i32(signal);
    let max_p = match abs_sum.checked_mul(max_s) {
        Some(v) if v <= i32::MAX as u64 => v,
        _ => return false,
    };
    let max_p_i64 = max_p as i64;
    proof! {
        lemma_neg_shr_is_ceil_div_pow2(max_p_i64, shift);
    }
    let neg_shifted: i64 = (-max_p_i64) >> (shift as u64);
    let pred_after_shift: i64 = -neg_shifted;
    (max_s as i64) + pred_after_shift <= i32::MAX as i64
}

/// Single verified 8-lane SIMD MAC tap: `acc + q * loadu(signal, base - 1 - t)` for `order == 12`.
#[cfg_attr(verus_only, verus_spec(out =>
    requires
        coeffs@.len() == 12,
        t < 12,
        12 <= base,
        base + 8 <= signal@.len(),
        forall|l: int| 0 <= l < 8 ==> q.lane(l) == coeffs@[t as int],
        forall|l: int| 0 <= l < 8 ==>
            acc.lane(l) as int == lpc_dot_spec(seq_i32_to_int(signal@), seq_i32_to_int(coeffs@), base as int + l, t as nat),
        coeff_abs_sum_spec(seq_i32_to_int(coeffs@), 12nat) * max_abs_i32_seq(signal@, signal@.len()) <= i32::MAX as int,
    ensures
        forall|l: int| 0 <= l < 8 ==>
            out.lane(l) as int == lpc_dot_spec(seq_i32_to_int(signal@), seq_i32_to_int(coeffs@), base as int + l, (t + 1) as nat),
))]
#[inline(always)]
fn lpc_o12_tap(
    acc: Vec8I32,
    q: Vec8I32,
    signal: &[i32],
    #[allow(unused_variables)] coeffs: &[i32],
    base: usize,
    t: usize,
) -> Vec8I32 {
    let s_vec = Vec8I32::loadu(signal, base - 1 - t);
    proof! {
        let sig_int = seq_i32_to_int(signal@);
        let c_int = seq_i32_to_int(coeffs@);
        let max_s = max_abs_i32_seq(signal@, signal@.len());
        lemma_max_abs_i32_seq_nonneg(signal@, signal@.len());
        lemma_coeff_abs_sum_mono(c_int, (t + 1) as nat, 12nat);
        lemma_coeff_abs_sum_nonneg(c_int, t as nat);
        let total_c = coeff_abs_sum_spec(c_int, 12nat);
        let part_c = coeff_abs_sum_spec(c_int, (t + 1) as nat);
        assert forall|m: int| 0 <= m < signal@.len() implies abs_int(sig_int[m]) <= max_s by {
            lemma_max_abs_i32_seq_elem(signal@, signal@.len(), m);
        };
        assert forall|l: int| 0 <= l < 8 implies
            i32::MIN as int <= #[trigger] (q.lane(l) * s_vec.lane(l)) && (q.lane(l) * s_vec.lane(l)) <= i32::MAX as int
        by {
            lemma_abs_mul_bound(
                c_int[t as int],
                sig_int[base as int + l - 1 - t as int],
                abs_int(c_int[t as int]),
                max_s,
            );
            assert(abs_int(c_int[t as int]) * max_s <= total_c * max_s)
                by (nonlinear_arith)
                requires 0 <= max_s, 0 <= abs_int(c_int[t as int]) <= part_c, part_c <= total_c;
        };
    }
    let prod = q.mul(s_vec);
    proof! {
        let sig_int = seq_i32_to_int(signal@);
        let c_int = seq_i32_to_int(coeffs@);
        let max_s = max_abs_i32_seq(signal@, signal@.len());
        lemma_max_abs_i32_seq_nonneg(signal@, signal@.len());
        lemma_coeff_abs_sum_mono(c_int, (t + 1) as nat, 12nat);
        let total_c = coeff_abs_sum_spec(c_int, 12nat);
        let part_c = coeff_abs_sum_spec(c_int, (t + 1) as nat);
        assert forall|m: int| 0 <= m < signal@.len() implies abs_int(sig_int[m]) <= max_s by {
            lemma_max_abs_i32_seq_elem(signal@, signal@.len(), m);
        };
        assert forall|l: int| 0 <= l < 8 implies
            i32::MIN as int <= #[trigger] (acc.lane(l) + prod.lane(l)) && (acc.lane(l) + prod.lane(l)) <= i32::MAX as int
        by {
            lemma_lpc_dot_l1_bound(sig_int, c_int, base as int + l, (t + 1) as nat, max_s);
            assert(part_c * max_s <= total_c * max_s)
                by (nonlinear_arith)
                requires 0 <= max_s, 0 <= part_c <= total_c;
        };
    }
    acc.add(prod)
}

/// 8-lane register-resident `Vec8I32` SIMD step specialized for `order == 12` (Option R1 INT-2).
/// Uses ONLY `Vec8I32::{loadu, mul, add, sra, sub, storeu}` -> `0 panic_bounds_check`!
#[cfg_attr(verus_only, verus_spec(
    requires
        coeffs@.len() == 12,
        shift <= MAX_LPC_SHIFT,
        signal@.len() >= 12,
        old(residual)@.len() == signal@.len() - 12,
        i <= old(residual)@.len() && old(residual)@.len() - i >= 8,
        forall|l: int| 0 <= l < 8 ==> q0.lane(l) == coeffs@[0],
        forall|l: int| 0 <= l < 8 ==> q1.lane(l) == coeffs@[1],
        forall|l: int| 0 <= l < 8 ==> q2.lane(l) == coeffs@[2],
        forall|l: int| 0 <= l < 8 ==> q3.lane(l) == coeffs@[3],
        forall|l: int| 0 <= l < 8 ==> q4.lane(l) == coeffs@[4],
        forall|l: int| 0 <= l < 8 ==> q5.lane(l) == coeffs@[5],
        forall|l: int| 0 <= l < 8 ==> q6.lane(l) == coeffs@[6],
        forall|l: int| 0 <= l < 8 ==> q7.lane(l) == coeffs@[7],
        forall|l: int| 0 <= l < 8 ==> q8.lane(l) == coeffs@[8],
        forall|l: int| 0 <= l < 8 ==> q9.lane(l) == coeffs@[9],
        forall|l: int| 0 <= l < 8 ==> q10.lane(l) == coeffs@[10],
        forall|l: int| 0 <= l < 8 ==> q11.lane(l) == coeffs@[11],
        ({
            let max_s = max_abs_i32_seq(signal@, signal@.len());
            let max_p = coeff_abs_sum_spec(seq_i32_to_int(coeffs@), 12nat) * max_s;
            max_p <= i32::MAX as int
            && max_s + ceil_div_pow2(max_p, shift as nat) <= i32::MAX as int
        }),
    ensures
        final(residual)@.len() == old(residual)@.len(),
        forall|q: int| 0 <= q < final(residual)@.len() && (q < i || q >= i + 8) ==> final(residual)@[q] == old(residual)@[q],
        forall|l: int| 0 <= l < 8 ==> (
            #[trigger] final(residual)@[i as int + l] > i32::MIN
            && final(residual)@[i as int + l] as int == signal@[12 + i as int + l] as int
                - lpc_pred_spec(seq_i32_to_int(signal@), seq_i32_to_int(coeffs@), 12 + i as int + l, shift as nat)
        ),
))]
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn lpc_simd_8lanes_o12(
    signal: &[i32],
    #[allow(unused_variables)] coeffs: &[i32],
    q0: Vec8I32,
    q1: Vec8I32,
    q2: Vec8I32,
    q3: Vec8I32,
    q4: Vec8I32,
    q5: Vec8I32,
    q6: Vec8I32,
    q7: Vec8I32,
    q8: Vec8I32,
    q9: Vec8I32,
    q10: Vec8I32,
    q11: Vec8I32,
    shift: u32,
    residual: &mut [i32],
    i: usize,
) {
    let sig_len = signal.len();
    let _ = sig_len;
    let base = 12 + i;
    let mut acc = Vec8I32::zero();
    acc = lpc_o12_tap(acc, q0, signal, coeffs, base, 0);
    acc = lpc_o12_tap(acc, q1, signal, coeffs, base, 1);
    acc = lpc_o12_tap(acc, q2, signal, coeffs, base, 2);
    acc = lpc_o12_tap(acc, q3, signal, coeffs, base, 3);
    acc = lpc_o12_tap(acc, q4, signal, coeffs, base, 4);
    acc = lpc_o12_tap(acc, q5, signal, coeffs, base, 5);
    acc = lpc_o12_tap(acc, q6, signal, coeffs, base, 6);
    acc = lpc_o12_tap(acc, q7, signal, coeffs, base, 7);
    acc = lpc_o12_tap(acc, q8, signal, coeffs, base, 8);
    acc = lpc_o12_tap(acc, q9, signal, coeffs, base, 9);
    acc = lpc_o12_tap(acc, q10, signal, coeffs, base, 10);
    acc = lpc_o12_tap(acc, q11, signal, coeffs, base, 11);

    let pred = acc.sra(shift);
    let cur = Vec8I32::loadu(signal, base);
    proof! {
        let sig_int = seq_i32_to_int(signal@);
        let c_int = seq_i32_to_int(coeffs@);
        let max_s = max_abs_i32_seq(signal@, signal@.len());
        let max_p = coeff_abs_sum_spec(c_int, 12nat) * max_s;
        lemma_max_abs_i32_seq_nonneg(signal@, signal@.len());
        lemma_coeff_abs_sum_nonneg(c_int, 12nat);
        assert(max_p >= 0) by (nonlinear_arith)
            requires max_s >= 0, coeff_abs_sum_spec(c_int, 12nat) >= 0, max_p == coeff_abs_sum_spec(c_int, 12nat) * max_s;
        assert forall|m: int| 0 <= m < signal@.len() implies abs_int(sig_int[m]) <= max_s by {
            lemma_max_abs_i32_seq_elem(signal@, signal@.len(), m);
        };
        assert forall|l: int| 0 <= l < 8 implies (
            pred.lane(l) as int == lpc_pred_spec(sig_int, c_int, base as int + l, shift as nat)
            && abs_int(pred.lane(l) as int) <= ceil_div_pow2(max_p, shift as nat)
            && abs_int(cur.lane(l) as int) <= max_s
            && -(i32::MAX as int) <= #[trigger] (cur.lane(l) - pred.lane(l))
            && (cur.lane(l) - pred.lane(l)) <= i32::MAX as int
        ) by {
            lemma_i32_shr_is_arith_shr_int(acc.lane(l), shift);
            lemma_lpc_dot_l1_bound(sig_int, c_int, base as int + l, 12nat, max_s);
            lemma_arith_shr_abs_bound(acc.lane(l) as int, max_p, shift as nat);
            lemma_max_abs_i32_seq_elem(signal@, signal@.len(), base as int + l);
        };
    }
    let res_vec = cur.sub(pred);
    Vec8I32::storeu(residual, i, res_vec);
    proof! {
        assert forall|l: int| 0 <= l < 8 implies (
            #[trigger] residual@[i as int + l] > i32::MIN
            && residual@[i as int + l] as int == signal@[12 + i as int + l] as int
                - lpc_pred_spec(seq_i32_to_int(signal@), seq_i32_to_int(coeffs@), 12 + i as int + l, shift as nat)
        ) by {
            assert(residual@[i as int + l] == res_vec.lane(l));
        };
    }
}

/// Generic 8-lane `Vec8I32` SIMD step for any `order in 1..=32`.
/// Uses pre-splatted `q_vecs[0..order]` and `Vec8I32::{loadu, mul, add, sra, sub, storeu}` -> `0 panic_bounds_check`!
#[cfg_attr(verus_only, verus_spec(
    requires
        1 <= order && order <= 32,
        coeffs@.len() == order,
        shift <= MAX_LPC_SHIFT,
        signal@.len() >= order,
        old(residual)@.len() == signal@.len() - order,
        i <= old(residual)@.len() && old(residual)@.len() - i >= 8,
        forall|j: int, l: int| 0 <= j < order && 0 <= l < 8 ==> q_vecs@[j].lane(l) == coeffs@[j],
        ({
            let max_s = max_abs_i32_seq(signal@, signal@.len());
            let max_p = coeff_abs_sum_spec(seq_i32_to_int(coeffs@), order as nat) * max_s;
            max_p <= i32::MAX as int
            && max_s + ceil_div_pow2(max_p, shift as nat) <= i32::MAX as int
        }),
    ensures
        final(residual)@.len() == old(residual)@.len(),
        forall|q: int| 0 <= q < final(residual)@.len() && (q < i || q >= i + 8) ==> final(residual)@[q] == old(residual)@[q],
        forall|l: int| 0 <= l < 8 ==> (
            #[trigger] final(residual)@[i as int + l] > i32::MIN
            && final(residual)@[i as int + l] as int == signal@[order as int + i as int + l] as int
                - lpc_pred_spec(seq_i32_to_int(signal@), seq_i32_to_int(coeffs@), order as int + i as int + l, shift as nat)
        ),
))]
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn lpc_simd_8lanes_generic(
    signal: &[i32],
    #[allow(unused_variables)] coeffs: &[i32],
    q_vecs: &[Vec8I32; 32],
    order: usize,
    shift: u32,
    residual: &mut [i32],
    i: usize,
) {
    let sig_len = signal.len();
    let _ = sig_len;
    let base = order + i;
    let mut acc = Vec8I32::zero();
    let mut j: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= j <= order,
            1 <= order <= 32,
            coeffs@.len() == order,
            base == order + i,
            i <= residual@.len() && residual@.len() - i >= 8,
            signal@.len() == order + residual@.len(),
            forall|t: int, l: int| 0 <= t < order && 0 <= l < 8 ==> q_vecs@[t].lane(l) == coeffs@[t],
            ({
                let max_s = max_abs_i32_seq(signal@, signal@.len());
                let max_p = coeff_abs_sum_spec(seq_i32_to_int(coeffs@), order as nat) * max_s;
                max_p <= i32::MAX as int
                && max_s + ceil_div_pow2(max_p, shift as nat) <= i32::MAX as int
            }),
            forall|l: int| 0 <= l < 8 ==>
                acc.lane(l) as int == lpc_dot_spec(seq_i32_to_int(signal@), seq_i32_to_int(coeffs@), base as int + l, j as nat),
        decreases order - j,
    ))]
    while j < order {
        let s_vec = Vec8I32::loadu(signal, base - 1 - j);
        let c_vec = q_vecs[j];
        proof! {
            let sig_int = seq_i32_to_int(signal@);
            let c_int = seq_i32_to_int(coeffs@);
            let max_s = max_abs_i32_seq(signal@, signal@.len());
            lemma_max_abs_i32_seq_nonneg(signal@, signal@.len());
            lemma_coeff_abs_sum_mono(c_int, (j + 1) as nat, order as nat);
            lemma_coeff_abs_sum_nonneg(c_int, j as nat);
            let total_c = coeff_abs_sum_spec(c_int, order as nat);
            let part_c = coeff_abs_sum_spec(c_int, (j + 1) as nat);
            assert forall|m: int| 0 <= m < signal@.len() implies abs_int(sig_int[m]) <= max_s by {
                lemma_max_abs_i32_seq_elem(signal@, signal@.len(), m);
            };
            assert forall|l: int| 0 <= l < 8 implies
                i32::MIN as int <= #[trigger] (c_vec.lane(l) * s_vec.lane(l)) && (c_vec.lane(l) * s_vec.lane(l)) <= i32::MAX as int
            by {
                lemma_abs_mul_bound(
                    c_int[j as int],
                    sig_int[base as int + l - 1 - j as int],
                    abs_int(c_int[j as int]),
                    max_s,
                );
                assert(abs_int(c_int[j as int]) * max_s <= total_c * max_s)
                    by (nonlinear_arith)
                    requires
                        0 <= max_s,
                        0 <= abs_int(c_int[j as int]) <= part_c,
                        part_c <= total_c;
            };
        }
        let prod = c_vec.mul(s_vec);
        proof! {
            let sig_int = seq_i32_to_int(signal@);
            let c_int = seq_i32_to_int(coeffs@);
            let max_s = max_abs_i32_seq(signal@, signal@.len());
            lemma_max_abs_i32_seq_nonneg(signal@, signal@.len());
            lemma_coeff_abs_sum_mono(c_int, (j + 1) as nat, order as nat);
            let total_c = coeff_abs_sum_spec(c_int, order as nat);
            let part_c = coeff_abs_sum_spec(c_int, (j + 1) as nat);
            assert forall|m: int| 0 <= m < signal@.len() implies abs_int(sig_int[m]) <= max_s by {
                lemma_max_abs_i32_seq_elem(signal@, signal@.len(), m);
            };
            assert forall|l: int| 0 <= l < 8 implies
                i32::MIN as int <= #[trigger] (acc.lane(l) + prod.lane(l)) && (acc.lane(l) + prod.lane(l)) <= i32::MAX as int
            by {
                lemma_lpc_dot_l1_bound(sig_int, c_int, base as int + l, (j + 1) as nat, max_s);
                assert(part_c * max_s <= total_c * max_s)
                    by (nonlinear_arith)
                    requires 0 <= max_s, 0 <= part_c <= total_c;
            };
        }
        acc = acc.add(prod);
        j += 1;
    }

    let pred = acc.sra(shift);
    let cur = Vec8I32::loadu(signal, base);
    proof! {
        let sig_int = seq_i32_to_int(signal@);
        let c_int = seq_i32_to_int(coeffs@);
        let max_s = max_abs_i32_seq(signal@, signal@.len());
        let max_p = coeff_abs_sum_spec(c_int, order as nat) * max_s;
        lemma_max_abs_i32_seq_nonneg(signal@, signal@.len());
        lemma_coeff_abs_sum_nonneg(c_int, order as nat);
        assert(max_p >= 0) by (nonlinear_arith)
            requires max_s >= 0, coeff_abs_sum_spec(c_int, order as nat) >= 0, max_p == coeff_abs_sum_spec(c_int, order as nat) * max_s;
        assert forall|m: int| 0 <= m < signal@.len() implies abs_int(sig_int[m]) <= max_s by {
            lemma_max_abs_i32_seq_elem(signal@, signal@.len(), m);
        };
        assert forall|l: int| 0 <= l < 8 implies (
            pred.lane(l) as int == lpc_pred_spec(sig_int, c_int, base as int + l, shift as nat)
            && abs_int(pred.lane(l) as int) <= ceil_div_pow2(max_p, shift as nat)
            && abs_int(cur.lane(l) as int) <= max_s
            && -(i32::MAX as int) <= #[trigger] (cur.lane(l) - pred.lane(l))
            && (cur.lane(l) - pred.lane(l)) <= i32::MAX as int
        ) by {
            lemma_i32_shr_is_arith_shr_int(acc.lane(l), shift);
            lemma_lpc_dot_l1_bound(sig_int, c_int, base as int + l, order as nat, max_s);
            lemma_arith_shr_abs_bound(acc.lane(l) as int, max_p, shift as nat);
            lemma_max_abs_i32_seq_elem(signal@, signal@.len(), base as int + l);
        };
    }
    let res_vec = cur.sub(pred);
    Vec8I32::storeu(residual, i, res_vec);
    proof! {
        assert forall|l: int| 0 <= l < 8 implies (
            #[trigger] residual@[i as int + l] > i32::MIN
            && residual@[i as int + l] as int == signal@[order as int + i as int + l] as int
                - lpc_pred_spec(seq_i32_to_int(signal@), seq_i32_to_int(coeffs@), order as int + i as int + l, shift as nat)
        ) by {
            assert(residual@[i as int + l] == res_vec.lane(l));
        };
    }
}

/// Crate-internal zero-overhead hot `Vec8I32` SIMD LPC residual kernel (`0 panic_bounds_check`).
///
/// Proven bit-exact equal to the scalar mathematical specification `lpc_pred_spec` for all
/// `order in 1..=32`, `shift in 0..=15`, and all block lengths (including scalar tail `0..7`).
#[cfg_attr(verus_only, verus_spec(
    requires
        1 <= coeffs@.len() && coeffs@.len() <= 32,
        shift <= MAX_LPC_SHIFT,
        signal@.len() >= coeffs@.len(),
        old(residual)@.len() == signal@.len() - coeffs@.len(),
        ({
            let max_s = max_abs_i32_seq(signal@, signal@.len());
            let max_p = coeff_abs_sum_spec(seq_i32_to_int(coeffs@), coeffs@.len()) * max_s;
            max_p <= i32::MAX as int
            && max_s + ceil_div_pow2(max_p, shift as nat) <= i32::MAX as int
        }),
    ensures
        final(residual)@.len() == old(residual)@.len(),
        forall|k: int| 0 <= k < final(residual)@.len() ==> (
            final(residual)@[k] > i32::MIN
            && final(residual)@[k] as int == signal@[coeffs@.len() as int + k] as int
                - lpc_pred_spec(seq_i32_to_int(signal@), seq_i32_to_int(coeffs@), coeffs@.len() as int + k, shift as nat)
        ),
))]
#[inline(never)]
pub(crate) fn lpc_compute_residual_simd_kernel(
    signal: &[i32],
    coeffs: &[i32],
    shift: u32,
    residual: &mut [i32],
) {
    let _sig_len = signal.len();
    let order = coeffs.len();
    let n = residual.len();
    let mut i: usize = 0;

    if order == 12 {
        let q0 = Vec8I32::splat(coeffs[0]);
        let q1 = Vec8I32::splat(coeffs[1]);
        let q2 = Vec8I32::splat(coeffs[2]);
        let q3 = Vec8I32::splat(coeffs[3]);
        let q4 = Vec8I32::splat(coeffs[4]);
        let q5 = Vec8I32::splat(coeffs[5]);
        let q6 = Vec8I32::splat(coeffs[6]);
        let q7 = Vec8I32::splat(coeffs[7]);
        let q8 = Vec8I32::splat(coeffs[8]);
        let q9 = Vec8I32::splat(coeffs[9]);
        let q10 = Vec8I32::splat(coeffs[10]);
        let q11 = Vec8I32::splat(coeffs[11]);

        #[cfg_attr(verus_only, verus_spec(
            invariant
                0 <= i <= n,
                order == 12,
                coeffs@.len() == 12,
                shift <= MAX_LPC_SHIFT,
                n == residual@.len(),
                _sig_len == signal@.len(),
                _sig_len == 12 + n,
                forall|l: int| 0 <= l < 8 ==> q0.lane(l) == coeffs@[0],
                forall|l: int| 0 <= l < 8 ==> q1.lane(l) == coeffs@[1],
                forall|l: int| 0 <= l < 8 ==> q2.lane(l) == coeffs@[2],
                forall|l: int| 0 <= l < 8 ==> q3.lane(l) == coeffs@[3],
                forall|l: int| 0 <= l < 8 ==> q4.lane(l) == coeffs@[4],
                forall|l: int| 0 <= l < 8 ==> q5.lane(l) == coeffs@[5],
                forall|l: int| 0 <= l < 8 ==> q6.lane(l) == coeffs@[6],
                forall|l: int| 0 <= l < 8 ==> q7.lane(l) == coeffs@[7],
                forall|l: int| 0 <= l < 8 ==> q8.lane(l) == coeffs@[8],
                forall|l: int| 0 <= l < 8 ==> q9.lane(l) == coeffs@[9],
                forall|l: int| 0 <= l < 8 ==> q10.lane(l) == coeffs@[10],
                forall|l: int| 0 <= l < 8 ==> q11.lane(l) == coeffs@[11],
                ({
                    let max_s = max_abs_i32_seq(signal@, signal@.len());
                    let max_p = coeff_abs_sum_spec(seq_i32_to_int(coeffs@), 12nat) * max_s;
                    max_p <= i32::MAX as int
                    && max_s + ceil_div_pow2(max_p, shift as nat) <= i32::MAX as int
                }),
                forall|k: int| 0 <= k < i ==> (
                    residual@[k] > i32::MIN
                    && residual@[k] as int == signal@[12 + k] as int
                        - lpc_pred_spec(seq_i32_to_int(signal@), seq_i32_to_int(coeffs@), 12 + k, shift as nat)
                ),
            decreases n - i,
        ))]
        while n - i >= 8 {
            lpc_simd_8lanes_o12(
                signal, coeffs, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, shift, residual,
                i,
            );
            proof! {
                assert forall|k: int| 0 <= k < (i + 8) as int implies (
                    residual@[k] > i32::MIN
                    && residual@[k] as int == signal@[12 + k] as int
                        - lpc_pred_spec(seq_i32_to_int(signal@), seq_i32_to_int(coeffs@), 12 + k, shift as nat)
                ) by {
                    if k >= i as int {
                        let l = k - i as int;
                        assert(residual@[i as int + l] == residual@[k]);
                    }
                };
            }
            i += 8;
        }
    } else if n >= 8 {
        let mut q_vecs = [Vec8I32::zero(); 32];
        let mut t: usize = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant
                0 <= t <= order,
                1 <= order <= 32,
                coeffs@.len() == order,
                forall|j: int, l: int| 0 <= j < t && 0 <= l < 8 ==> q_vecs@[j].lane(l) == coeffs@[j],
            decreases order - t,
        ))]
        while t < order {
            q_vecs[t] = Vec8I32::splat(coeffs[t]);
            t += 1;
        }

        #[cfg_attr(verus_only, verus_spec(
            invariant
                0 <= i <= n,
                1 <= order <= 32,
                coeffs@.len() == order,
                shift <= MAX_LPC_SHIFT,
                n == residual@.len(),
                _sig_len == signal@.len(),
                _sig_len == order + n,
                forall|j: int, l: int| 0 <= j < order && 0 <= l < 8 ==> q_vecs@[j].lane(l) == coeffs@[j],
                ({
                    let max_s = max_abs_i32_seq(signal@, signal@.len());
                    let max_p = coeff_abs_sum_spec(seq_i32_to_int(coeffs@), order as nat) * max_s;
                    max_p <= i32::MAX as int
                    && max_s + ceil_div_pow2(max_p, shift as nat) <= i32::MAX as int
                }),
                forall|k: int| 0 <= k < i ==> (
                    residual@[k] > i32::MIN
                    && residual@[k] as int == signal@[order as int + k] as int
                        - lpc_pred_spec(seq_i32_to_int(signal@), seq_i32_to_int(coeffs@), order as int + k, shift as nat)
                ),
            decreases n - i,
        ))]
        while n - i >= 8 {
            lpc_simd_8lanes_generic(signal, coeffs, &q_vecs, order, shift, residual, i);
            proof! {
                assert forall|k: int| 0 <= k < (i + 8) as int implies (
                    residual@[k] > i32::MIN
                    && residual@[k] as int == signal@[order as int + k] as int
                        - lpc_pred_spec(seq_i32_to_int(signal@), seq_i32_to_int(coeffs@), order as int + k, shift as nat)
                ) by {
                    if k >= i as int {
                        let l = k - i as int;
                        assert(residual@[i as int + l] == residual@[k]);
                    }
                };
            }
            i += 8;
        }
    }

    // Scalar tail (0..7 remaining samples): explicit bounds checks so LLVM emits 0 panic_bounds_check!
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= i <= n,
            1 <= order <= 32,
            coeffs@.len() == order,
            shift <= MAX_LPC_SHIFT,
            n == residual@.len(),
            _sig_len == signal@.len(),
            _sig_len == order + n,
            ({
                let max_s = max_abs_i32_seq(signal@, signal@.len());
                let max_p = coeff_abs_sum_spec(seq_i32_to_int(coeffs@), order as nat) * max_s;
                max_p <= i32::MAX as int
                && max_s + ceil_div_pow2(max_p, shift as nat) <= i32::MAX as int
            }),
            forall|k: int| 0 <= k < i ==> (
                residual@[k] > i32::MIN
                && residual@[k] as int == signal@[order as int + k] as int
                    - lpc_pred_spec(seq_i32_to_int(signal@), seq_i32_to_int(coeffs@), order as int + k, shift as nat)
            ),
        decreases n - i,
    ))]
    while i < n {
        let idx = order + i;
        let mut sum: i32 = 0;
        let mut j: usize = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant
                0 <= j <= order,
                1 <= order <= 32,
                coeffs@.len() == order,
                idx == order + i,
                idx < signal@.len(),
                ({
                    let max_s = max_abs_i32_seq(signal@, signal@.len());
                    let max_p = coeff_abs_sum_spec(seq_i32_to_int(coeffs@), order as nat) * max_s;
                    max_p <= i32::MAX as int
                    && max_s + ceil_div_pow2(max_p, shift as nat) <= i32::MAX as int
                }),
                sum as int == lpc_dot_spec(seq_i32_to_int(signal@), seq_i32_to_int(coeffs@), idx as int, j as nat),
            decreases order - j,
        ))]
        while j < order {
            let s_idx = idx - 1 - j;
            if j < coeffs.len() && s_idx < signal.len() {
                let c_val = coeffs[j];
                let s_val = signal[s_idx];
                proof! {
                    let sig_int = seq_i32_to_int(signal@);
                    let c_int = seq_i32_to_int(coeffs@);
                    let max_s = max_abs_i32_seq(signal@, signal@.len());
                    lemma_max_abs_i32_seq_nonneg(signal@, signal@.len());
                    lemma_coeff_abs_sum_mono(c_int, (j + 1) as nat, order as nat);
                    lemma_coeff_abs_sum_nonneg(c_int, j as nat);
                    let total_c = coeff_abs_sum_spec(c_int, order as nat);
                    let part_c = coeff_abs_sum_spec(c_int, (j + 1) as nat);
                    assert forall|m: int| 0 <= m < signal@.len() implies abs_int(sig_int[m]) <= max_s by {
                        lemma_max_abs_i32_seq_elem(signal@, signal@.len(), m);
                    };
                    lemma_abs_mul_bound(c_int[j as int], sig_int[s_idx as int], abs_int(c_int[j as int]), max_s);
                    lemma_lpc_dot_l1_bound(sig_int, c_int, idx as int, (j + 1) as nat, max_s);
                    assert(abs_int(c_int[j as int]) * max_s <= total_c * max_s && part_c * max_s <= total_c * max_s)
                        by (nonlinear_arith)
                        requires
                            0 <= max_s,
                            0 <= abs_int(c_int[j as int]) <= part_c,
                            part_c <= total_c;
                }
                sum += c_val * s_val;
            }
            j += 1;
        }
        let pred = sum >> shift;
        if idx < signal.len() && i < residual.len() {
            let cur_val = signal[idx];
            proof! {
                let sig_int = seq_i32_to_int(signal@);
                let c_int = seq_i32_to_int(coeffs@);
                let max_s = max_abs_i32_seq(signal@, signal@.len());
                let max_p = coeff_abs_sum_spec(c_int, order as nat) * max_s;
                lemma_max_abs_i32_seq_nonneg(signal@, signal@.len());
                lemma_coeff_abs_sum_nonneg(c_int, order as nat);
                assert(max_p >= 0) by (nonlinear_arith)
                    requires max_s >= 0, coeff_abs_sum_spec(c_int, order as nat) >= 0, max_p == coeff_abs_sum_spec(c_int, order as nat) * max_s;
                assert forall|m: int| 0 <= m < signal@.len() implies abs_int(sig_int[m]) <= max_s by {
                    lemma_max_abs_i32_seq_elem(signal@, signal@.len(), m);
                };
                lemma_i32_shr_is_arith_shr_int(sum, shift);
                lemma_lpc_dot_l1_bound(sig_int, c_int, idx as int, order as nat, max_s);
                lemma_arith_shr_abs_bound(sum as int, max_p, shift as nat);
                lemma_max_abs_i32_seq_elem(signal@, signal@.len(), idx as int);
            }
            residual[i] = cur_val - pred;
        }
        i += 1;
    }
}

/// Computes LPC residuals (`order in 1..=32`, `shift in 0..=15`) using `Vec8I32` AVX2 SIMD
/// whenever the 32-bit fast-path envelope holds, falling back seamlessly to 64-bit wide.
/// Proven bit-exact identical to `lpc_compute_residual_wide` on ALL inputs!
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        final(residual)@.len() == old(residual)@.len(),
        res.is_ok() ==> (
            1 <= coeffs@.len() && coeffs@.len() <= 32
            && shift <= MAX_LPC_SHIFT
            && signal@.len() >= coeffs@.len()
            && final(residual)@.len() == signal@.len() - coeffs@.len()
            && (forall|j: int| 0 <= j < coeffs@.len() ==> QLP_COEFF_MIN <= coeffs@[j] && coeffs@[j] <= QLP_COEFF_MAX)
            && forall|k: int| 0 <= k < final(residual)@.len() ==> (
                final(residual)@[k] > i32::MIN
                && final(residual)@[k] as int == signal@[coeffs@.len() as int + k] as int
                    - lpc_pred_spec(seq_i32_to_int(signal@), seq_i32_to_int(coeffs@), coeffs@.len() as int + k, shift as nat)
            )
        ),
        (1 <= coeffs@.len() && coeffs@.len() <= 32
            && shift <= MAX_LPC_SHIFT
            && signal@.len() >= coeffs@.len()
            && old(residual)@.len() == signal@.len() - coeffs@.len()
            && (forall|j: int| 0 <= j < coeffs@.len() ==> QLP_COEFF_MIN <= coeffs@[j] && coeffs@[j] <= QLP_COEFF_MAX)
            && forall|k: int| 0 <= k < old(residual)@.len() ==> {
                let r = signal@[coeffs@.len() as int + k] as int
                    - #[trigger] lpc_pred_spec(seq_i32_to_int(signal@), seq_i32_to_int(coeffs@), coeffs@.len() as int + k, shift as nat);
                (i32::MIN as int) < r && r <= i32::MAX as int
            }) ==> res.is_ok(),
))]
pub fn lpc_compute_residual_simd(
    signal: &[i32],
    coeffs: &[i32],
    shift: u32,
    residual: &mut [i32],
) -> Result<(), CoreError> {
    let order = coeffs.len();
    if order == 0 || order > MAX_LPC_ORDER {
        return Err(CoreError::InvalidFormat("LPC order out of 1..=32"));
    }
    if shift > MAX_LPC_SHIFT {
        return Err(CoreError::InvalidFormat("LPC shift > 15"));
    }
    if signal.len() < order || residual.len() != signal.len() - order {
        return Err(CoreError::OutOfBounds);
    }
    let mut cj: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= cj <= order,
            order == coeffs@.len(),
            forall|m: int| 0 <= m < cj ==> QLP_COEFF_MIN <= coeffs@[m] && coeffs@[m] <= QLP_COEFF_MAX,
        decreases order - cj,
    ))]
    while cj < order {
        if coeffs[cj] < QLP_COEFF_MIN || coeffs[cj] > QLP_COEFF_MAX {
            return Err(CoreError::Overflow);
        }
        cj += 1;
    }
    if lpc_fits_i32_fast_path(signal, coeffs, shift) {
        lpc_compute_residual_simd_kernel(signal, coeffs, shift, residual);
        Ok(())
    } else {
        lpc_compute_residual_wide(signal, coeffs, shift, residual)
    }
}

/// Computes LPC residuals (`order in 1..=32`, `shift in 0..=15`) using a 32-bit scalar fast path
/// when `max_pred_before_shift <= i32::MAX && max_residual <= i32::MAX`, falling back to 64-bit wide.
/// Proven bit-exact identical to `lpc_compute_residual_wide` and `lpc_compute_residual_simd`!
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        final(residual)@.len() == old(residual)@.len(),
        res.is_ok() ==> (
            1 <= coeffs@.len() && coeffs@.len() <= 32
            && shift <= MAX_LPC_SHIFT
            && signal@.len() >= coeffs@.len()
            && final(residual)@.len() == signal@.len() - coeffs@.len()
            && (forall|j: int| 0 <= j < coeffs@.len() ==> QLP_COEFF_MIN <= coeffs@[j] && coeffs@[j] <= QLP_COEFF_MAX)
            && forall|k: int| 0 <= k < final(residual)@.len() ==> (
                final(residual)@[k] > i32::MIN
                && final(residual)@[k] as int == signal@[coeffs@.len() as int + k] as int
                    - lpc_pred_spec(seq_i32_to_int(signal@), seq_i32_to_int(coeffs@), coeffs@.len() as int + k, shift as nat)
            )
        ),
        (1 <= coeffs@.len() && coeffs@.len() <= 32
            && shift <= MAX_LPC_SHIFT
            && signal@.len() >= coeffs@.len()
            && old(residual)@.len() == signal@.len() - coeffs@.len()
            && (forall|j: int| 0 <= j < coeffs@.len() ==> QLP_COEFF_MIN <= coeffs@[j] && coeffs@[j] <= QLP_COEFF_MAX)
            && forall|k: int| 0 <= k < old(residual)@.len() ==> {
                let r = signal@[coeffs@.len() as int + k] as int
                    - #[trigger] lpc_pred_spec(seq_i32_to_int(signal@), seq_i32_to_int(coeffs@), coeffs@.len() as int + k, shift as nat);
                (i32::MIN as int) < r && r <= i32::MAX as int
            }) ==> res.is_ok(),
))]
#[inline(never)]
pub fn lpc_compute_residual_i32(
    signal: &[i32],
    coeffs: &[i32],
    shift: u32,
    residual: &mut [i32],
) -> Result<(), CoreError> {
    let order = coeffs.len();
    if order == 0 || order > MAX_LPC_ORDER {
        return Err(CoreError::InvalidFormat("LPC order out of 1..=32"));
    }
    if shift > MAX_LPC_SHIFT {
        return Err(CoreError::InvalidFormat("LPC shift > 15"));
    }
    if signal.len() < order || residual.len() != signal.len() - order {
        return Err(CoreError::OutOfBounds);
    }
    let mut cj: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= cj <= order,
            order == coeffs@.len(),
            forall|m: int| 0 <= m < cj ==> QLP_COEFF_MIN <= coeffs@[m] && coeffs@[m] <= QLP_COEFF_MAX,
        decreases order - cj,
    ))]
    while cj < order {
        if coeffs[cj] < QLP_COEFF_MIN || coeffs[cj] > QLP_COEFF_MAX {
            return Err(CoreError::Overflow);
        }
        cj += 1;
    }
    if !lpc_fits_i32_fast_path(signal, coeffs, shift) {
        return lpc_compute_residual_wide(signal, coeffs, shift, residual);
    }
    let _sig_len = signal.len();
    let n = residual.len();
    let mut k: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= k <= n,
            1 <= order <= 32,
            coeffs@.len() == order,
            shift <= MAX_LPC_SHIFT,
            n == residual@.len(),
            _sig_len == signal@.len(),
            _sig_len == order + n,
            ({
                let max_s = max_abs_i32_seq(signal@, signal@.len());
                let max_p = coeff_abs_sum_spec(seq_i32_to_int(coeffs@), order as nat) * max_s;
                max_p <= i32::MAX as int
                && max_s + ceil_div_pow2(max_p, shift as nat) <= i32::MAX as int
            }),
            forall|q: int| 0 <= q < k ==> (
                residual@[q] > i32::MIN
                && residual@[q] as int == signal@[order as int + q] as int
                    - lpc_pred_spec(seq_i32_to_int(signal@), seq_i32_to_int(coeffs@), order as int + q, shift as nat)
            ),
        decreases n - k,
    ))]
    while k < n {
        let idx = order + k;
        let mut sum: i32 = 0;
        let mut j: usize = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant
                0 <= j <= order,
                1 <= order <= 32,
                coeffs@.len() == order,
                idx == order + k,
                idx < signal@.len(),
                ({
                    let max_s = max_abs_i32_seq(signal@, signal@.len());
                    let max_p = coeff_abs_sum_spec(seq_i32_to_int(coeffs@), order as nat) * max_s;
                    max_p <= i32::MAX as int
                    && max_s + ceil_div_pow2(max_p, shift as nat) <= i32::MAX as int
                }),
                sum as int == lpc_dot_spec(seq_i32_to_int(signal@), seq_i32_to_int(coeffs@), idx as int, j as nat),
            decreases order - j,
        ))]
        while j < order {
            let s_idx = idx - 1 - j;
            if j < coeffs.len() && s_idx < signal.len() {
                let c_val = coeffs[j];
                let s_val = signal[s_idx];
                proof! {
                    let sig_int = seq_i32_to_int(signal@);
                    let c_int = seq_i32_to_int(coeffs@);
                    let max_s = max_abs_i32_seq(signal@, signal@.len());
                    lemma_max_abs_i32_seq_nonneg(signal@, signal@.len());
                    lemma_coeff_abs_sum_mono(c_int, (j + 1) as nat, order as nat);
                    lemma_coeff_abs_sum_nonneg(c_int, j as nat);
                    let total_c = coeff_abs_sum_spec(c_int, order as nat);
                    let part_c = coeff_abs_sum_spec(c_int, (j + 1) as nat);
                    assert forall|m: int| 0 <= m < signal@.len() implies abs_int(sig_int[m]) <= max_s by {
                        lemma_max_abs_i32_seq_elem(signal@, signal@.len(), m);
                    };
                    lemma_abs_mul_bound(c_int[j as int], sig_int[s_idx as int], abs_int(c_int[j as int]), max_s);
                    lemma_lpc_dot_l1_bound(sig_int, c_int, idx as int, (j + 1) as nat, max_s);
                    assert(abs_int(c_int[j as int]) * max_s <= total_c * max_s && part_c * max_s <= total_c * max_s)
                        by (nonlinear_arith)
                        requires
                            0 <= max_s,
                            0 <= abs_int(c_int[j as int]) <= part_c,
                            part_c <= total_c;
                }
                sum += c_val * s_val;
            }
            j += 1;
        }
        let pred = sum >> shift;
        if idx < signal.len() && k < residual.len() {
            let cur_val = signal[idx];
            proof! {
                let sig_int = seq_i32_to_int(signal@);
                let c_int = seq_i32_to_int(coeffs@);
                let max_s = max_abs_i32_seq(signal@, signal@.len());
                let max_p = coeff_abs_sum_spec(c_int, order as nat) * max_s;
                lemma_max_abs_i32_seq_nonneg(signal@, signal@.len());
                lemma_coeff_abs_sum_nonneg(c_int, order as nat);
                assert(max_p >= 0) by (nonlinear_arith)
                    requires max_s >= 0, coeff_abs_sum_spec(c_int, order as nat) >= 0, max_p == coeff_abs_sum_spec(c_int, order as nat) * max_s;
                assert forall|m: int| 0 <= m < signal@.len() implies abs_int(sig_int[m]) <= max_s by {
                    lemma_max_abs_i32_seq_elem(signal@, signal@.len(), m);
                };
                lemma_i32_shr_is_arith_shr_int(sum, shift);
                lemma_lpc_dot_l1_bound(sig_int, c_int, idx as int, order as nat, max_s);
                lemma_arith_shr_abs_bound(sum as int, max_p, shift as nat);
                lemma_max_abs_i32_seq_elem(signal@, signal@.len(), idx as int);
            }
            residual[k] = cur_val - pred;
        }
        k += 1;
    }
    Ok(())
}

// =========================================================================
// LPC Signal Restoration — 64-bit Wide, Envelope-Guarded 32-bit, & 33-bit `i64`
// =========================================================================

/// Restores an `i32` signal from LPC residuals (`order in 1..=32`, `shift in 0..=15`)
/// using a 64-bit accumulator (`|sum| <= 2^50 << i64::MAX`).
/// Warmup samples in `data[0..order]` are preserved; never panics on corrupt streams.
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        final(data)@.len() == old(data)@.len(),
        res.is_ok() ==> (
            1 <= coeffs@.len() && coeffs@.len() <= 32
            && shift <= MAX_LPC_SHIFT
            && old(data)@.len() >= coeffs@.len()
            && residual@.len() == old(data)@.len() - coeffs@.len()
            && (forall|j: int| 0 <= j < coeffs@.len() ==> final(data)@[j] == old(data)@[j])
            && forall|k: int| 0 <= k < residual@.len() ==>
                final(data)@[coeffs@.len() as int + k] as int == residual@[k] as int
                    + lpc_pred_spec(seq_i32_to_int(final(data)@), seq_i32_to_int(coeffs@), coeffs@.len() as int + k, shift as nat)
        ),
        (1 <= coeffs@.len() && coeffs@.len() <= 32
            && shift <= MAX_LPC_SHIFT
            && old(data)@.len() >= coeffs@.len()
            && residual@.len() == old(data)@.len() - coeffs@.len()
            && (forall|j: int| 0 <= j < coeffs@.len() ==> QLP_COEFF_MIN <= coeffs@[j] && coeffs@[j] <= QLP_COEFF_MAX)
            && exists|orig: Seq<i32>|
                #[trigger] orig.len() == old(data)@.len()
                && (forall|j: int| 0 <= j < coeffs@.len() ==> orig[j] == old(data)@[j])
                && (forall|q: int| 0 <= q < residual@.len() ==>
                    residual@[q] as int == orig[coeffs@.len() as int + q] as int
                        - lpc_pred_spec(seq_i32_to_int(orig), seq_i32_to_int(coeffs@), coeffs@.len() as int + q, shift as nat))
        ) ==> res.is_ok(),
))]
#[inline(never)]
pub fn lpc_restore_signal_wide(
    residual: &[i32],
    coeffs: &[i32],
    shift: u32,
    data: &mut [i32],
) -> Result<(), CoreError> {
    let order = coeffs.len();
    if order == 0 || order > MAX_LPC_ORDER {
        return Err(CoreError::InvalidFormat("LPC order out of 1..=32"));
    }
    if shift > MAX_LPC_SHIFT {
        return Err(CoreError::InvalidFormat("LPC shift > 15"));
    }
    if data.len() < order || residual.len() != data.len() - order {
        return Err(CoreError::OutOfBounds);
    }

    let mut cj: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= cj <= order,
            order == coeffs@.len(),
            forall|m: int| 0 <= m < cj ==> QLP_COEFF_MIN <= coeffs@[m] && coeffs@[m] <= QLP_COEFF_MAX,
        decreases order - cj,
    ))]
    while cj < order {
        if coeffs[cj] < QLP_COEFF_MIN || coeffs[cj] > QLP_COEFF_MAX {
            return Err(CoreError::Overflow);
        }
        cj += 1;
    }

    let _data_len = data.len();
    let n = residual.len();
    let shift64 = shift as u64;
    let mut k: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= k <= n,
            1 <= order <= 32,
            order == coeffs@.len(),
            shift <= MAX_LPC_SHIFT,
            shift64 == shift as u64,
            n == residual@.len(),
            _data_len == data@.len(),
            _data_len == order + n,
            data@.len() == old(data)@.len(),
            forall|m: int| 0 <= m < order ==> QLP_COEFF_MIN <= coeffs@[m] && coeffs@[m] <= QLP_COEFF_MAX,
            forall|j: int| 0 <= j < order ==> data@[j] == old(data)@[j],
            forall|q: int| 0 <= q < k ==>
                data@[order as int + q] as int == residual@[q] as int
                    + lpc_pred_spec(seq_i32_to_int(data@), seq_i32_to_int(coeffs@), order as int + q, shift as nat),
            forall|orig: Seq<i32>|
                #[trigger] orig.len() == old(data)@.len()
                && (forall|j: int| 0 <= j < coeffs@.len() ==> orig[j] == old(data)@[j])
                && (forall|q: int| 0 <= q < n ==>
                    residual@[q] as int == orig[order as int + q] as int
                        - lpc_pred_spec(seq_i32_to_int(orig), seq_i32_to_int(coeffs@), order as int + q, shift as nat))
                ==> (forall|m: int| 0 <= m < order + k ==> data@[m] == orig[m]),
        decreases n - k,
    ))]
    while k < n {
        let idx = order + k;
        let mut sum: i64 = 0;
        let mut j: usize = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant
                0 <= j <= order,
                1 <= order <= 32,
                order == coeffs@.len(),
                idx == order + k,
                idx < data@.len(),
                forall|m: int| 0 <= m < order ==> QLP_COEFF_MIN <= coeffs@[m] && coeffs@[m] <= QLP_COEFF_MAX,
                sum as int == lpc_dot_spec(seq_i32_to_int(data@), seq_i32_to_int(coeffs@), idx as int, j as nat),
                abs_int(sum as int) <= 2_251_799_813_685_248int,
            decreases order - j,
        ))]
        while j < order {
            let s_idx = idx - 1 - j;
            if j < coeffs.len() && s_idx < data.len() {
                let c_val = coeffs[j];
                let d_val = data[s_idx];
                let c64 = c_val as i64;
                let d64 = d_val as i64;
                proof! {
                    lemma_abs_mul_bound(c64 as int, d64 as int, 16_384int, 2_147_483_648int);
                    lemma_lpc_64bit_overflow_free(
                        seq_i32_to_int(data@),
                        seq_i32_to_int(coeffs@),
                        idx as int,
                        (j + 1) as nat,
                    );
                }
                let term = c64 * d64;
                sum += term;
            }
            j += 1;
        }
        proof! {
            lemma_i64_shr_is_arith_shr_int(sum, shift);
            lemma_arith_shr_abs_bound(sum as int, 2_251_799_813_685_248int, shift as nat);
            lemma_neg_shr_is_ceil_div_pow2(2_251_799_813_685_248i64, shift);
        }
        let pred = sum >> shift64;
        if k < residual.len() && idx < data.len() {
            let r_val = residual[k];
            let val = (r_val as i64) + pred;
            proof! {
                assert forall|orig: Seq<i32>|
                    #[trigger] orig.len() == old(data)@.len()
                    && (forall|j: int| 0 <= j < coeffs@.len() ==> orig[j] == old(data)@[j])
                    && (forall|q: int| 0 <= q < n ==>
                        residual@[q] as int == orig[order as int + q] as int
                            - lpc_pred_spec(seq_i32_to_int(orig), seq_i32_to_int(coeffs@), order as int + q, shift as nat))
                implies val as int == orig[idx as int] as int by {
                    lemma_lpc_dot_extensional(
                        seq_i32_to_int(data@),
                        seq_i32_to_int(orig),
                        seq_i32_to_int(coeffs@),
                        idx as int,
                        order as nat,
                    );
                };
            }
            if val < i32::MIN as i64 || val > i32::MAX as i64 {
                return Err(CoreError::Overflow);
            }
            proof_decl! {
                let ghost old_d = seq_i32_to_int(data@);
            }
            data[idx] = val as i32;
            proof! {
                let new_d = seq_i32_to_int(data@);
                let c_int = seq_i32_to_int(coeffs@);
                assert forall|q: int| 0 <= q < k implies
                    new_d[order as int + q] == residual@[q] as int
                        + lpc_pred_spec(new_d, c_int, order as int + q, shift as nat)
                by {
                    lemma_lpc_dot_extensional(old_d, new_d, c_int, order as int + q, order as nat);
                };
                lemma_lpc_dot_extensional(old_d, new_d, c_int, idx as int, order as nat);
            }
        }
        k += 1;
    }
    Ok(())
}

/// Restores an `i32` signal from LPC residuals (`order in 1..=32`, `shift in 0..=15`)
/// using an envelope-guarded pure 32-bit inner loop (0 overflow checks inside inner loop),
/// falling back seamlessly to 64-bit wide if any sample leaves the 32-bit envelope.
/// Proven bit-exact identical to `lpc_restore_signal_wide` on ALL inputs!
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        final(data)@.len() == old(data)@.len(),
        res.is_ok() ==> (
            1 <= coeffs@.len() && coeffs@.len() <= 32
            && shift <= MAX_LPC_SHIFT
            && old(data)@.len() >= coeffs@.len()
            && residual@.len() == old(data)@.len() - coeffs@.len()
            && (forall|j: int| 0 <= j < coeffs@.len() ==> final(data)@[j] == old(data)@[j])
            && forall|k: int| 0 <= k < residual@.len() ==>
                final(data)@[coeffs@.len() as int + k] as int == residual@[k] as int
                    + lpc_pred_spec(seq_i32_to_int(final(data)@), seq_i32_to_int(coeffs@), coeffs@.len() as int + k, shift as nat)
        ),
        (1 <= coeffs@.len() && coeffs@.len() <= 32
            && shift <= MAX_LPC_SHIFT
            && old(data)@.len() >= coeffs@.len()
            && residual@.len() == old(data)@.len() - coeffs@.len()
            && (forall|j: int| 0 <= j < coeffs@.len() ==> QLP_COEFF_MIN <= coeffs@[j] && coeffs@[j] <= QLP_COEFF_MAX)
            && exists|orig: Seq<i32>|
                #[trigger] orig.len() == old(data)@.len()
                && (forall|j: int| 0 <= j < coeffs@.len() ==> orig[j] == old(data)@[j])
                && (forall|q: int| 0 <= q < residual@.len() ==>
                    residual@[q] as int == orig[coeffs@.len() as int + q] as int
                        - lpc_pred_spec(seq_i32_to_int(orig), seq_i32_to_int(coeffs@), coeffs@.len() as int + q, shift as nat))
        ) ==> res.is_ok(),
))]
#[inline(never)]
pub fn lpc_restore_signal_i32(
    residual: &[i32],
    coeffs: &[i32],
    shift: u32,
    data: &mut [i32],
) -> Result<(), CoreError> {
    let order = coeffs.len();
    if order == 0 || order > MAX_LPC_ORDER {
        return Err(CoreError::InvalidFormat("LPC order out of 1..=32"));
    }
    if shift > MAX_LPC_SHIFT {
        return Err(CoreError::InvalidFormat("LPC shift > 15"));
    }
    let data_len = data.len();
    if data_len < order || residual.len() != data_len - order {
        return Err(CoreError::OutOfBounds);
    }

    let mut cj: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= cj <= order,
            order == coeffs@.len(),
            forall|m: int| 0 <= m < cj ==> QLP_COEFF_MIN <= coeffs@[m] && coeffs@[m] <= QLP_COEFF_MAX,
        decreases order - cj,
    ))]
    while cj < order {
        if coeffs[cj] < QLP_COEFF_MIN || coeffs[cj] > QLP_COEFF_MAX {
            return Err(CoreError::Overflow);
        }
        cj += 1;
    }

    let abs_sum = compute_coeff_abs_sum(coeffs);
    let safe_bound: i64 = if abs_sum == 0 {
        i32::MAX as i64
    } else {
        ((i32::MAX as u64) / abs_sum) as i64
    };
    proof! {
        assert(0 <= safe_bound && safe_bound <= i32::MAX as i64
            && (abs_sum as int) * (safe_bound as int) <= i32::MAX as int) by (nonlinear_arith)
            requires
                abs_sum >= 0,
                safe_bound == if abs_sum == 0 { i32::MAX as i64 } else { ((i32::MAX as u64) / abs_sum) as i64 };
    }

    let mut warmup_fast = true;
    let mut w: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= w <= order,
            order <= data_len,
            data_len == data@.len(),
            0 <= safe_bound && safe_bound <= i32::MAX as i64,
            warmup_fast ==> forall|m: int| 0 <= m < w ==> abs_int(data@[m] as int) <= safe_bound as int,
        decreases order - w,
    ))]
    while w < order && warmup_fast {
        let d = data[w] as i64;
        if d < -safe_bound || d > safe_bound {
            warmup_fast = false;
        }
        w += 1;
    }

    let n = residual.len();
    let mut k: usize = 0;
    if warmup_fast {
        #[cfg_attr(verus_only, verus_spec(
            invariant
                0 <= k <= n,
                1 <= order <= 32,
                order == coeffs@.len(),
                shift <= MAX_LPC_SHIFT,
                n == residual@.len(),
                data_len == data@.len(),
                data_len == order + n,
                data@.len() == old(data)@.len(),
                0 <= safe_bound && safe_bound <= i32::MAX as i64,
                coeff_abs_sum_spec(seq_i32_to_int(coeffs@), order as nat) * (safe_bound as int) <= i32::MAX as int,
                forall|m: int| 0 <= m < order ==> QLP_COEFF_MIN <= coeffs@[m] && coeffs@[m] <= QLP_COEFF_MAX,
                forall|j: int| 0 <= j < order ==> data@[j] == old(data)@[j],
                forall|m: int| 0 <= m < order + k ==> abs_int(data@[m] as int) <= safe_bound as int,
                forall|q: int| 0 <= q < k ==>
                    data@[order as int + q] as int == residual@[q] as int
                        + lpc_pred_spec(seq_i32_to_int(data@), seq_i32_to_int(coeffs@), order as int + q, shift as nat),
                forall|orig: Seq<i32>|
                    #[trigger] orig.len() == old(data)@.len()
                    && (forall|j: int| 0 <= j < coeffs@.len() ==> orig[j] == old(data)@[j])
                    && (forall|q: int| 0 <= q < n ==>
                        residual@[q] as int == orig[order as int + q] as int
                            - lpc_pred_spec(seq_i32_to_int(orig), seq_i32_to_int(coeffs@), order as int + q, shift as nat))
                    ==> (forall|m: int| 0 <= m < order + k ==> data@[m] == orig[m]),
            decreases n - k,
        ))]
        while k < n {
            let idx = order + k;
            let mut sum: i32 = 0;
            let mut j: usize = 0;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    0 <= j <= order,
                    1 <= order <= 32,
                    order == coeffs@.len(),
                    idx == order + k,
                    idx < data@.len(),
                    0 <= safe_bound && safe_bound <= i32::MAX as i64,
                    coeff_abs_sum_spec(seq_i32_to_int(coeffs@), order as nat) * (safe_bound as int) <= i32::MAX as int,
                    forall|m: int| 0 <= m < idx ==> abs_int(data@[m] as int) <= safe_bound as int,
                    sum as int == lpc_dot_spec(seq_i32_to_int(data@), seq_i32_to_int(coeffs@), idx as int, j as nat),
                decreases order - j,
            ))]
            while j < order {
                let s_idx = idx - 1 - j;
                if j < coeffs.len() && s_idx < data.len() {
                    let c_val = coeffs[j];
                    let d_val = data[s_idx];
                    proof! {
                        let d_int = seq_i32_to_int(data@);
                        let c_int = seq_i32_to_int(coeffs@);
                        let sb = safe_bound as int;
                        lemma_coeff_abs_sum_mono(c_int, (j + 1) as nat, order as nat);
                        lemma_coeff_abs_sum_nonneg(c_int, j as nat);
                        let total_c = coeff_abs_sum_spec(c_int, order as nat);
                        let part_c = coeff_abs_sum_spec(c_int, (j + 1) as nat);
                        lemma_abs_mul_bound(c_int[j as int], d_int[s_idx as int], abs_int(c_int[j as int]), sb);
                        lemma_lpc_dot_l1_bound(d_int, c_int, idx as int, (j + 1) as nat, sb);
                        assert(abs_int(c_int[j as int]) * sb <= total_c * sb && part_c * sb <= total_c * sb)
                            by (nonlinear_arith)
                            requires
                                0 <= sb,
                                0 <= abs_int(c_int[j as int]) <= part_c,
                                part_c <= total_c;
                    }
                    sum += c_val * d_val;
                }
                j += 1;
            }
            proof! {
                lemma_i32_shr_is_arith_shr_int(sum, shift);
            }
            let pred = (sum >> shift) as i64;
            if k < residual.len() && idx < data.len() {
                let r_val = residual[k];
                let val = (r_val as i64) + pred;
                if val < -safe_bound || val > safe_bound {
                    break;
                }
                proof! {
                    assert forall|orig: Seq<i32>|
                        #[trigger] orig.len() == old(data)@.len()
                        && (forall|j: int| 0 <= j < coeffs@.len() ==> orig[j] == old(data)@[j])
                        && (forall|q: int| 0 <= q < n ==>
                            residual@[q] as int == orig[order as int + q] as int
                                - lpc_pred_spec(seq_i32_to_int(orig), seq_i32_to_int(coeffs@), order as int + q, shift as nat))
                    implies val as int == orig[idx as int] as int by {
                        lemma_lpc_dot_extensional(
                            seq_i32_to_int(data@),
                            seq_i32_to_int(orig),
                            seq_i32_to_int(coeffs@),
                            idx as int,
                            order as nat,
                        );
                    };
                }
                proof_decl! {
                    let ghost old_d = seq_i32_to_int(data@);
                }
                data[idx] = val as i32;
                proof! {
                    let new_d = seq_i32_to_int(data@);
                    let c_int = seq_i32_to_int(coeffs@);
                    assert forall|q: int| 0 <= q < k implies
                        new_d[order as int + q] == residual@[q] as int
                            + lpc_pred_spec(new_d, c_int, order as int + q, shift as nat)
                    by {
                        lemma_lpc_dot_extensional(old_d, new_d, c_int, order as int + q, order as nat);
                    };
                    lemma_lpc_dot_extensional(old_d, new_d, c_int, idx as int, order as nat);
                }
            }
            k += 1;
        }
    }

    // Finish any remaining samples via 64-bit wide accumulation.
    let shift64 = shift as u64;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= k <= n,
            1 <= order <= 32,
            order == coeffs@.len(),
            shift <= MAX_LPC_SHIFT,
            shift64 == shift as u64,
            n == residual@.len(),
            data_len == data@.len(),
            data_len == order + n,
            data@.len() == old(data)@.len(),
            forall|m: int| 0 <= m < order ==> QLP_COEFF_MIN <= coeffs@[m] && coeffs@[m] <= QLP_COEFF_MAX,
            forall|j: int| 0 <= j < order ==> data@[j] == old(data)@[j],
            forall|q: int| 0 <= q < k ==>
                data@[order as int + q] as int == residual@[q] as int
                    + lpc_pred_spec(seq_i32_to_int(data@), seq_i32_to_int(coeffs@), order as int + q, shift as nat),
            forall|orig: Seq<i32>|
                #[trigger] orig.len() == old(data)@.len()
                && (forall|j: int| 0 <= j < coeffs@.len() ==> orig[j] == old(data)@[j])
                && (forall|q: int| 0 <= q < n ==>
                    residual@[q] as int == orig[order as int + q] as int
                        - lpc_pred_spec(seq_i32_to_int(orig), seq_i32_to_int(coeffs@), order as int + q, shift as nat))
                ==> (forall|m: int| 0 <= m < order + k ==> data@[m] == orig[m]),
        decreases n - k,
    ))]
    while k < n {
        let idx = order + k;
        let mut sum: i64 = 0;
        let mut j: usize = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant
                0 <= j <= order,
                1 <= order <= 32,
                order == coeffs@.len(),
                idx == order + k,
                idx < data@.len(),
                forall|m: int| 0 <= m < order ==> QLP_COEFF_MIN <= coeffs@[m] && coeffs@[m] <= QLP_COEFF_MAX,
                sum as int == lpc_dot_spec(seq_i32_to_int(data@), seq_i32_to_int(coeffs@), idx as int, j as nat),
                abs_int(sum as int) <= 2_251_799_813_685_248int,
            decreases order - j,
        ))]
        while j < order {
            let s_idx = idx - 1 - j;
            if j < coeffs.len() && s_idx < data.len() {
                let c_val = coeffs[j];
                let d_val = data[s_idx];
                let c64 = c_val as i64;
                let d64 = d_val as i64;
                proof! {
                    lemma_abs_mul_bound(c64 as int, d64 as int, 16_384int, 2_147_483_648int);
                    lemma_lpc_64bit_overflow_free(
                        seq_i32_to_int(data@),
                        seq_i32_to_int(coeffs@),
                        idx as int,
                        (j + 1) as nat,
                    );
                }
                let term = c64 * d64;
                sum += term;
            }
            j += 1;
        }
        proof! {
            lemma_i64_shr_is_arith_shr_int(sum, shift);
            lemma_arith_shr_abs_bound(sum as int, 2_251_799_813_685_248int, shift as nat);
            lemma_neg_shr_is_ceil_div_pow2(2_251_799_813_685_248i64, shift);
        }
        let pred = sum >> shift64;
        if k < residual.len() && idx < data.len() {
            let r_val = residual[k];
            let val = (r_val as i64) + pred;
            proof! {
                assert forall|orig: Seq<i32>|
                    #[trigger] orig.len() == old(data)@.len()
                    && (forall|j: int| 0 <= j < coeffs@.len() ==> orig[j] == old(data)@[j])
                    && (forall|q: int| 0 <= q < n ==>
                        residual@[q] as int == orig[order as int + q] as int
                            - lpc_pred_spec(seq_i32_to_int(orig), seq_i32_to_int(coeffs@), order as int + q, shift as nat))
                implies val as int == orig[idx as int] as int by {
                    lemma_lpc_dot_extensional(
                        seq_i32_to_int(data@),
                        seq_i32_to_int(orig),
                        seq_i32_to_int(coeffs@),
                        idx as int,
                        order as nat,
                    );
                };
            }
            if val < i32::MIN as i64 || val > i32::MAX as i64 {
                return Err(CoreError::Overflow);
            }
            proof_decl! {
                let ghost old_d = seq_i32_to_int(data@);
            }
            data[idx] = val as i32;
            proof! {
                let new_d = seq_i32_to_int(data@);
                let c_int = seq_i32_to_int(coeffs@);
                assert forall|q: int| 0 <= q < k implies
                    new_d[order as int + q] == residual@[q] as int
                        + lpc_pred_spec(new_d, c_int, order as int + q, shift as nat)
                by {
                    lemma_lpc_dot_extensional(old_d, new_d, c_int, order as int + q, order as nat);
                };
                lemma_lpc_dot_extensional(old_d, new_d, c_int, idx as int, order as nat);
            }
        }
        k += 1;
    }
    Ok(())
}

/// Restores a 33-bit `i64` stereo side signal from LPC residuals (`order in 1..=32`, `shift in 0..=15`).
/// Proves 64-bit accumulator overflow-freedom (`|sum| <= 2^51 < 2^63 - 1`) and returns
/// `Err(CoreError::Overflow)` if warmup or any restored sample leaves `[-2^32, 2^32 - 1]`.
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        final(data)@.len() == old(data)@.len(),
        res.is_ok() ==> (
            1 <= coeffs@.len() && coeffs@.len() <= 32
            && shift <= MAX_LPC_SHIFT
            && old(data)@.len() >= coeffs@.len()
            && residual@.len() == old(data)@.len() - coeffs@.len()
            && (forall|j: int| 0 <= j < coeffs@.len() ==> final(data)@[j] == old(data)@[j])
            && (forall|m: int| 0 <= m < final(data)@.len() ==> LPC_I64_MIN <= final(data)@[m] && final(data)@[m] <= LPC_I64_MAX)
            && forall|k: int| 0 <= k < residual@.len() ==>
                final(data)@[coeffs@.len() as int + k] as int == residual@[k] as int
                    + lpc_pred_spec(seq_i64_to_int(final(data)@), seq_i32_to_int(coeffs@), coeffs@.len() as int + k, shift as nat)
        ),
        (1 <= coeffs@.len() && coeffs@.len() <= 32
            && shift <= MAX_LPC_SHIFT
            && old(data)@.len() >= coeffs@.len()
            && residual@.len() == old(data)@.len() - coeffs@.len()
            && (forall|j: int| 0 <= j < coeffs@.len() ==> QLP_COEFF_MIN <= coeffs@[j] && coeffs@[j] <= QLP_COEFF_MAX)
            && exists|orig: Seq<i64>|
                #[trigger] orig.len() == old(data)@.len()
                && (forall|m: int| 0 <= m < orig.len() ==> LPC_I64_MIN <= orig[m] && orig[m] <= LPC_I64_MAX)
                && (forall|j: int| 0 <= j < coeffs@.len() ==> orig[j] == old(data)@[j])
                && (forall|q: int| 0 <= q < residual@.len() ==>
                    residual@[q] as int == orig[coeffs@.len() as int + q] as int
                        - lpc_pred_spec(seq_i64_to_int(orig), seq_i32_to_int(coeffs@), coeffs@.len() as int + q, shift as nat))
        ) ==> res.is_ok(),
))]
#[inline(never)]
pub fn lpc_restore_signal_i64(
    residual: &[i32],
    coeffs: &[i32],
    shift: u32,
    data: &mut [i64],
) -> Result<(), CoreError> {
    let order = coeffs.len();
    if order == 0 || order > MAX_LPC_ORDER {
        return Err(CoreError::InvalidFormat("LPC order out of 1..=32"));
    }
    if shift > MAX_LPC_SHIFT {
        return Err(CoreError::InvalidFormat("LPC shift > 15"));
    }
    let data_len = data.len();
    if data_len < order || residual.len() != data_len - order {
        return Err(CoreError::OutOfBounds);
    }

    let mut cj: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= cj <= order,
            order == coeffs@.len(),
            forall|m: int| 0 <= m < cj ==> QLP_COEFF_MIN <= coeffs@[m] && coeffs@[m] <= QLP_COEFF_MAX,
        decreases order - cj,
    ))]
    while cj < order {
        if coeffs[cj] < QLP_COEFF_MIN || coeffs[cj] > QLP_COEFF_MAX {
            return Err(CoreError::Overflow);
        }
        cj += 1;
    }

    let mut w: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= w <= order,
            order == coeffs@.len(),
            order <= data@.len(),
            data@ =~= old(data)@,
            forall|m: int| 0 <= m < w ==> LPC_I64_MIN <= data@[m] && data@[m] <= LPC_I64_MAX,
        decreases order - w,
    ))]
    while w < order {
        if data[w] < LPC_I64_MIN || data[w] > LPC_I64_MAX {
            proof! {
                assert forall|orig: Seq<i64>|
                    #[trigger] orig.len() == old(data)@.len()
                    && (forall|m: int| 0 <= m < orig.len() ==> LPC_I64_MIN <= orig[m] && orig[m] <= LPC_I64_MAX)
                    && (forall|j: int| 0 <= j < coeffs@.len() ==> orig[j] == old(data)@[j])
                implies false by {
                    assert(orig[w as int] == data@[w as int]);
                };
            }
            return Err(CoreError::Overflow);
        }
        w += 1;
    }

    let n = residual.len();
    let shift64 = shift as u64;
    let mut k: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= k <= n,
            1 <= order <= 32,
            order == coeffs@.len(),
            shift <= MAX_LPC_SHIFT,
            shift64 == shift as u64,
            n == residual@.len(),
            data_len == data@.len(),
            data_len == order + n,
            data@.len() == old(data)@.len(),
            forall|m: int| 0 <= m < order ==> QLP_COEFF_MIN <= coeffs@[m] && coeffs@[m] <= QLP_COEFF_MAX,
            forall|j: int| 0 <= j < order ==> data@[j] == old(data)@[j],
            forall|m: int| 0 <= m < order + k ==> LPC_I64_MIN <= data@[m] && data@[m] <= LPC_I64_MAX,
            forall|q: int| 0 <= q < k ==>
                data@[order as int + q] as int == residual@[q] as int
                    + lpc_pred_spec(seq_i64_to_int(data@), seq_i32_to_int(coeffs@), order as int + q, shift as nat),
            forall|orig: Seq<i64>|
                #[trigger] orig.len() == old(data)@.len()
                && (forall|m: int| 0 <= m < orig.len() ==> LPC_I64_MIN <= orig[m] && orig[m] <= LPC_I64_MAX)
                && (forall|j: int| 0 <= j < coeffs@.len() ==> orig[j] == old(data)@[j])
                && (forall|q: int| 0 <= q < n ==>
                    residual@[q] as int == orig[order as int + q] as int
                        - lpc_pred_spec(seq_i64_to_int(orig), seq_i32_to_int(coeffs@), order as int + q, shift as nat))
                ==> (forall|m: int| 0 <= m < order + k ==> data@[m] == orig[m]),
        decreases n - k,
    ))]
    while k < n {
        let idx = order + k;
        let mut sum: i64 = 0;
        let mut j: usize = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant
                0 <= j <= order,
                1 <= order <= 32,
                order == coeffs@.len(),
                idx == order + k,
                idx < data@.len(),
                forall|m: int| 0 <= m < order ==> QLP_COEFF_MIN <= coeffs@[m] && coeffs@[m] <= QLP_COEFF_MAX,
                forall|m: int| 0 <= m < idx ==> LPC_I64_MIN <= data@[m] && data@[m] <= LPC_I64_MAX,
                sum as int == lpc_dot_spec(seq_i64_to_int(data@), seq_i32_to_int(coeffs@), idx as int, j as nat),
                abs_int(sum as int) <= 2_251_799_813_685_248int,
            decreases order - j,
        ))]
        while j < order {
            let s_idx = idx - 1 - j;
            if j < coeffs.len() && s_idx < data.len() {
                let c_val = coeffs[j];
                let d_val = data[s_idx];
                let c64 = c_val as i64;
                proof! {
                    lemma_abs_mul_bound(c64 as int, d_val as int, 16_384int, 4_294_967_296int);
                    lemma_lpc_64bit_overflow_free(
                        seq_i64_to_int(data@),
                        seq_i32_to_int(coeffs@),
                        idx as int,
                        (j + 1) as nat,
                    );
                }
                sum += c64 * d_val;
            }
            j += 1;
        }
        proof! {
            lemma_i64_shr_is_arith_shr_int(sum, shift);
            lemma_arith_shr_abs_bound(sum as int, 2_251_799_813_685_248int, shift as nat);
            lemma_neg_shr_is_ceil_div_pow2(2_251_799_813_685_248i64, shift);
        }
        let pred = sum >> shift64;
        if k < residual.len() && idx < data.len() {
            let r_val = residual[k];
            let val = (r_val as i64) + pred;
            proof! {
                assert forall|orig: Seq<i64>|
                    #[trigger] orig.len() == old(data)@.len()
                    && (forall|m: int| 0 <= m < orig.len() ==> LPC_I64_MIN <= orig[m] && orig[m] <= LPC_I64_MAX)
                    && (forall|j: int| 0 <= j < coeffs@.len() ==> orig[j] == old(data)@[j])
                    && (forall|q: int| 0 <= q < n ==>
                        residual@[q] as int == orig[order as int + q] as int
                            - lpc_pred_spec(seq_i64_to_int(orig), seq_i32_to_int(coeffs@), order as int + q, shift as nat))
                implies val as int == orig[idx as int] as int by {
                    lemma_lpc_dot_extensional(
                        seq_i64_to_int(data@),
                        seq_i64_to_int(orig),
                        seq_i32_to_int(coeffs@),
                        idx as int,
                        order as nat,
                    );
                };
            }
            if val < LPC_I64_MIN || val > LPC_I64_MAX {
                return Err(CoreError::Overflow);
            }
            proof_decl! {
                let ghost old_d = seq_i64_to_int(data@);
            }
            data[idx] = val;
            proof! {
                let new_d = seq_i64_to_int(data@);
                let c_int = seq_i32_to_int(coeffs@);
                assert forall|q: int| 0 <= q < k implies
                    new_d[order as int + q] == residual@[q] as int
                        + lpc_pred_spec(new_d, c_int, order as int + q, shift as nat)
                by {
                    lemma_lpc_dot_extensional(old_d, new_d, c_int, order as int + q, order as nat);
                };
                lemma_lpc_dot_extensional(old_d, new_d, c_int, idx as int, order as nat);
            }
        }
        k += 1;
    }
    Ok(())
}

// =========================================================================
// Composed Verus Theorems: Exact Lossless Invertibility & Path Equivalence
// =========================================================================

verus! {

/// Proves exact lossless invertibility for FIXED predictors (orders `0..=4`) over any `Seq<int>`.
pub proof fn lemma_fixed_invertible_prefix(
    orig: Seq<int>,
    decoded: Seq<int>,
    residual: Seq<int>,
    order: nat,
    upto: nat,
)
    requires
        order <= 4,
        orig.len() >= order,
        decoded.len() == orig.len(),
        residual.len() == orig.len() - order,
        upto <= orig.len(),
        forall|j: int| 0 <= j < order ==> decoded[j] == orig[j],
        forall|k: int| 0 <= k < residual.len() ==>
            residual[k] == orig[order as int + k] - fixed_pred_spec(orig, order, order as int + k),
        forall|k: int| 0 <= k < residual.len() ==>
            decoded[order as int + k] == residual[k] + fixed_pred_spec(decoded, order, order as int + k),
    ensures
        forall|i: int| 0 <= i < upto ==> decoded[i] == orig[i],
    decreases upto,
{
    if upto > 0 {
        let idx = (upto - 1) as int;
        lemma_fixed_invertible_prefix(orig, decoded, residual, order, (upto - 1) as nat);
        if idx >= order as int {
            let k = idx - order as int;
            assert(fixed_pred_spec(decoded, order, idx) == fixed_pred_spec(orig, order, idx));
            assert(decoded[idx] == residual[k] + fixed_pred_spec(decoded, order, idx));
        }
    }
}

/// Top-level FIXED lossless invertibility theorem (`i32` / `i64` slices).
pub proof fn lemma_fixed_roundtrip_i32(
    orig: Seq<i32>,
    decoded: Seq<i32>,
    residual: Seq<i32>,
    order: u32,
)
    requires
        order <= 4,
        orig.len() >= order as nat,
        decoded.len() == orig.len(),
        residual.len() == orig.len() - order as nat,
        forall|j: int| 0 <= j < order as nat ==> decoded[j] == orig[j],
        forall|k: int| 0 <= k < residual.len() ==>
            residual[k] as int == orig[order as int + k] as int
                - fixed_pred_spec(seq_i32_to_int(orig), order as nat, order as int + k),
        forall|k: int| 0 <= k < residual.len() ==>
            decoded[order as int + k] as int == residual[k] as int
                + fixed_pred_spec(seq_i32_to_int(decoded), order as nat, order as int + k),
    ensures
        decoded =~= orig,
{
    lemma_fixed_invertible_prefix(
        seq_i32_to_int(orig),
        seq_i32_to_int(decoded),
        seq_i32_to_int(residual),
        order as nat,
        orig.len(),
    );
    assert forall|i: int| 0 <= i < orig.len() implies decoded[i] == orig[i] by {
        assert(seq_i32_to_int(decoded)[i] == seq_i32_to_int(orig)[i]);
    };
}

/// Top-level FIXED lossless invertibility theorem for 33-bit `i64` side channels.
pub proof fn lemma_fixed_roundtrip_i64(
    orig: Seq<i64>,
    decoded: Seq<i64>,
    residual: Seq<i32>,
    order: u32,
)
    requires
        order <= 4,
        orig.len() >= order as nat,
        decoded.len() == orig.len(),
        residual.len() == orig.len() - order as nat,
        forall|j: int| 0 <= j < order as nat ==> decoded[j] == orig[j],
        forall|k: int| 0 <= k < residual.len() ==>
            residual[k] as int == orig[order as int + k] as int
                - fixed_pred_spec(seq_i64_to_int(orig), order as nat, order as int + k),
        forall|k: int| 0 <= k < residual.len() ==>
            decoded[order as int + k] as int == residual[k] as int
                + fixed_pred_spec(seq_i64_to_int(decoded), order as nat, order as int + k),
    ensures
        decoded =~= orig,
{
    lemma_fixed_invertible_prefix(
        seq_i64_to_int(orig),
        seq_i64_to_int(decoded),
        seq_i32_to_int(residual),
        order as nat,
        orig.len(),
    );
    assert forall|i: int| 0 <= i < orig.len() implies decoded[i] == orig[i] by {
        assert(seq_i64_to_int(decoded)[i] == seq_i64_to_int(orig)[i]);
    };
}

/// Proves exact lossless invertibility for LPC predictors (orders `1..=32`) over any `Seq<int>`.
pub proof fn lemma_lpc_invertible_prefix(
    orig: Seq<int>,
    decoded: Seq<int>,
    coeffs: Seq<int>,
    residual: Seq<int>,
    shift: nat,
    upto: nat,
)
    requires
        1 <= coeffs.len() && coeffs.len() <= 32,
        orig.len() >= coeffs.len(),
        decoded.len() == orig.len(),
        residual.len() == orig.len() - coeffs.len(),
        upto <= orig.len(),
        forall|j: int| 0 <= j < coeffs.len() ==> decoded[j] == orig[j],
        forall|k: int| 0 <= k < residual.len() ==>
            residual[k] == orig[coeffs.len() as int + k] - lpc_pred_spec(orig, coeffs, coeffs.len() as int + k, shift),
        forall|k: int| 0 <= k < residual.len() ==>
            decoded[coeffs.len() as int + k] == residual[k] + lpc_pred_spec(decoded, coeffs, coeffs.len() as int + k, shift),
    ensures
        forall|i: int| 0 <= i < upto ==> decoded[i] == orig[i],
    decreases upto,
{
    if upto > 0 {
        let idx = (upto - 1) as int;
        lemma_lpc_invertible_prefix(orig, decoded, coeffs, residual, shift, (upto - 1) as nat);
        if idx >= coeffs.len() as int {
            let k = idx - coeffs.len() as int;
            lemma_lpc_dot_extensional(decoded, orig, coeffs, idx, coeffs.len());
            assert(decoded[idx] == residual[k] + lpc_pred_spec(decoded, coeffs, idx, shift));
        }
    }
}

/// Top-level LPC lossless invertibility theorem (`i32` slices).
pub proof fn lemma_lpc_roundtrip_i32(
    orig: Seq<i32>,
    decoded: Seq<i32>,
    coeffs: Seq<i32>,
    residual: Seq<i32>,
    shift: u32,
)
    requires
        1 <= coeffs.len() && coeffs.len() <= 32,
        orig.len() >= coeffs.len(),
        decoded.len() == orig.len(),
        residual.len() == orig.len() - coeffs.len(),
        forall|j: int| 0 <= j < coeffs.len() ==> decoded[j] == orig[j],
        forall|k: int| 0 <= k < residual.len() ==>
            residual[k] as int == orig[coeffs.len() as int + k] as int
                - lpc_pred_spec(seq_i32_to_int(orig), seq_i32_to_int(coeffs), coeffs.len() as int + k, shift as nat),
        forall|k: int| 0 <= k < residual.len() ==>
            decoded[coeffs.len() as int + k] as int == residual[k] as int
                + lpc_pred_spec(seq_i32_to_int(decoded), seq_i32_to_int(coeffs), coeffs.len() as int + k, shift as nat),
    ensures
        decoded =~= orig,
{
    lemma_lpc_invertible_prefix(
        seq_i32_to_int(orig),
        seq_i32_to_int(decoded),
        seq_i32_to_int(coeffs),
        seq_i32_to_int(residual),
        shift as nat,
        orig.len(),
    );
    assert forall|i: int| 0 <= i < orig.len() implies decoded[i] == orig[i] by {
        assert(seq_i32_to_int(decoded)[i] == seq_i32_to_int(orig)[i]);
    };
}

/// Top-level LPC lossless invertibility theorem for 33-bit `i64` side channels.
pub proof fn lemma_lpc_roundtrip_i64(
    orig: Seq<i64>,
    decoded: Seq<i64>,
    coeffs: Seq<i32>,
    residual: Seq<i32>,
    shift: u32,
)
    requires
        1 <= coeffs.len() && coeffs.len() <= 32,
        orig.len() >= coeffs.len(),
        decoded.len() == orig.len(),
        residual.len() == orig.len() - coeffs.len(),
        forall|j: int| 0 <= j < coeffs.len() ==> decoded[j] == orig[j],
        forall|k: int| 0 <= k < residual.len() ==>
            residual[k] as int == orig[coeffs.len() as int + k] as int
                - lpc_pred_spec(seq_i64_to_int(orig), seq_i32_to_int(coeffs), coeffs.len() as int + k, shift as nat),
        forall|k: int| 0 <= k < residual.len() ==>
            decoded[coeffs.len() as int + k] as int == residual[k] as int
                + lpc_pred_spec(seq_i64_to_int(decoded), seq_i32_to_int(coeffs), coeffs.len() as int + k, shift as nat),
    ensures
        decoded =~= orig,
{
    lemma_lpc_invertible_prefix(
        seq_i64_to_int(orig),
        seq_i64_to_int(decoded),
        seq_i32_to_int(coeffs),
        seq_i32_to_int(residual),
        shift as nat,
        orig.len(),
    );
    assert forall|i: int| 0 <= i < orig.len() implies decoded[i] == orig[i] by {
        assert(seq_i64_to_int(decoded)[i] == seq_i64_to_int(orig)[i]);
    };
}

/// Bit-exact equivalence theorem: ANY two residual outputs (`simd`, `i32`, `wide`) satisfying
/// the exact LPC mathematical postcondition are identical element-for-element (`res_a =~= res_b`).
pub proof fn lemma_lpc_paths_bit_exact_equiv(
    signal: Seq<i32>,
    coeffs: Seq<i32>,
    shift: u32,
    res_a: Seq<i32>,
    res_b: Seq<i32>,
)
    requires
        1 <= coeffs.len() && coeffs.len() <= 32,
        signal.len() >= coeffs.len(),
        res_a.len() == signal.len() - coeffs.len(),
        res_b.len() == signal.len() - coeffs.len(),
        forall|k: int| 0 <= k < res_a.len() ==>
            res_a[k] as int == signal[coeffs.len() as int + k] as int
                - lpc_pred_spec(seq_i32_to_int(signal), seq_i32_to_int(coeffs), coeffs.len() as int + k, shift as nat),
        forall|k: int| 0 <= k < res_b.len() ==>
            res_b[k] as int == signal[coeffs.len() as int + k] as int
                - lpc_pred_spec(seq_i32_to_int(signal), seq_i32_to_int(coeffs), coeffs.len() as int + k, shift as nat),
    ensures
        res_a =~= res_b,
{
    assert forall|k: int| 0 <= k < res_a.len() implies res_a[k] == res_b[k] by {};
}

/// Composable witness-liveness lemma: proves that `fixed_compute_residual_{i32,wide}` output
/// satisfies the liveness precondition of `fixed_restore_signal_{i32,wide}` (yielding `r_dec.is_ok()`).
pub proof fn lemma_fixed_compute_restore_live_i32(
    orig: Seq<i32>,
    residual: Seq<i32>,
    warmup_buf: Seq<i32>,
    order: u32,
)
    requires
        order <= 4u32,
        orig.len() >= order as nat,
        residual.len() == orig.len() - order as nat,
        warmup_buf.len() == orig.len(),
        forall|j: int| 0 <= j < order as int ==> warmup_buf[j] == orig[j],
        forall|q: int| 0 <= q < residual.len() ==>
            residual[q] as int == orig[order as int + q] as int
                - fixed_pred_spec(seq_i32_to_int(orig), order as nat, order as int + q),
    ensures
        exists|w: Seq<i32>|
            #[trigger] w.len() == warmup_buf.len()
            && (forall|j: int| 0 <= j < order as int ==> w[j] == warmup_buf[j])
            && (forall|q: int| 0 <= q < residual.len() ==>
                residual[q] as int == w[order as int + q] as int
                    - fixed_pred_spec(seq_i32_to_int(w), order as nat, order as int + q)),
{
    assert(orig.len() == warmup_buf.len());
}

/// Composable witness-liveness lemma for 33-bit `i64` FIXED `compute_residual -> restore_signal`.
pub proof fn lemma_fixed_compute_restore_live_i64(
    orig: Seq<i64>,
    residual: Seq<i32>,
    warmup_buf: Seq<i64>,
    order: u32,
)
    requires
        order <= 4u32,
        orig.len() >= order as nat,
        residual.len() == orig.len() - order as nat,
        warmup_buf.len() == orig.len(),
        forall|m: int| 0 <= m < orig.len() ==> -FIXED_I64_LIMIT <= orig[m] && orig[m] <= FIXED_I64_LIMIT,
        forall|j: int| 0 <= j < order as int ==> warmup_buf[j] == orig[j],
        forall|q: int| 0 <= q < residual.len() ==>
            residual[q] as int == orig[order as int + q] as int
                - fixed_pred_spec(seq_i64_to_int(orig), order as nat, order as int + q),
    ensures
        exists|w: Seq<i64>|
            #[trigger] w.len() == warmup_buf.len()
            && (forall|m: int| 0 <= m < w.len() ==> -FIXED_I64_LIMIT <= w[m] && w[m] <= FIXED_I64_LIMIT)
            && (forall|j: int| 0 <= j < order as int ==> w[j] == warmup_buf[j])
            && (forall|q: int| 0 <= q < residual.len() ==>
                residual[q] as int == w[order as int + q] as int
                    - fixed_pred_spec(seq_i64_to_int(w), order as nat, order as int + q)),
{
    assert(orig.len() == warmup_buf.len());
}

/// Composable witness-liveness lemma: proves that `lpc_compute_residual_{simd,i32,wide}` output
/// satisfies the liveness precondition of `lpc_restore_signal_{i32,wide}` (yielding `r_dec.is_ok()`).
pub proof fn lemma_lpc_compute_restore_live_i32(
    orig: Seq<i32>,
    coeffs: Seq<i32>,
    residual: Seq<i32>,
    warmup_buf: Seq<i32>,
    shift: u32,
)
    requires
        1 <= coeffs.len() && coeffs.len() <= 32,
        shift <= MAX_LPC_SHIFT,
        orig.len() >= coeffs.len(),
        residual.len() == orig.len() - coeffs.len(),
        warmup_buf.len() == orig.len(),
        forall|j: int| 0 <= j < coeffs.len() ==> QLP_COEFF_MIN <= coeffs[j] && coeffs[j] <= QLP_COEFF_MAX,
        forall|j: int| 0 <= j < coeffs.len() ==> warmup_buf[j] == orig[j],
        forall|q: int| 0 <= q < residual.len() ==>
            residual[q] as int == orig[coeffs.len() as int + q] as int
                - lpc_pred_spec(seq_i32_to_int(orig), seq_i32_to_int(coeffs), coeffs.len() as int + q, shift as nat),
    ensures
        exists|w: Seq<i32>|
            #[trigger] w.len() == warmup_buf.len()
            && (forall|j: int| 0 <= j < coeffs.len() ==> w[j] == warmup_buf[j])
            && (forall|q: int| 0 <= q < residual.len() ==>
                residual[q] as int == w[coeffs.len() as int + q] as int
                    - lpc_pred_spec(seq_i32_to_int(w), seq_i32_to_int(coeffs), coeffs.len() as int + q, shift as nat)),
{
    assert(orig.len() == warmup_buf.len());
}

/// Composable witness-liveness lemma for 33-bit `i64` LPC `compute_residual -> restore_signal`.
pub proof fn lemma_lpc_compute_restore_live_i64(
    orig: Seq<i64>,
    coeffs: Seq<i32>,
    residual: Seq<i32>,
    warmup_buf: Seq<i64>,
    shift: u32,
)
    requires
        1 <= coeffs.len() && coeffs.len() <= 32,
        shift <= MAX_LPC_SHIFT,
        orig.len() >= coeffs.len(),
        residual.len() == orig.len() - coeffs.len(),
        warmup_buf.len() == orig.len(),
        forall|j: int| 0 <= j < coeffs.len() ==> QLP_COEFF_MIN <= coeffs[j] && coeffs[j] <= QLP_COEFF_MAX,
        forall|m: int| 0 <= m < orig.len() ==> LPC_I64_MIN <= orig[m] && orig[m] <= LPC_I64_MAX,
        forall|j: int| 0 <= j < coeffs.len() ==> warmup_buf[j] == orig[j],
        forall|q: int| 0 <= q < residual.len() ==>
            residual[q] as int == orig[coeffs.len() as int + q] as int
                - lpc_pred_spec(seq_i64_to_int(orig), seq_i32_to_int(coeffs), coeffs.len() as int + q, shift as nat),
    ensures
        exists|w: Seq<i64>|
            #[trigger] w.len() == warmup_buf.len()
            && (forall|m: int| 0 <= m < w.len() ==> LPC_I64_MIN <= w[m] && w[m] <= LPC_I64_MAX)
            && (forall|j: int| 0 <= j < coeffs.len() ==> w[j] == warmup_buf[j])
            && (forall|q: int| 0 <= q < residual.len() ==>
                residual[q] as int == w[coeffs.len() as int + q] as int
                    - lpc_pred_spec(seq_i64_to_int(w), seq_i32_to_int(coeffs), coeffs.len() as int + q, shift as nat)),
{
    assert(orig.len() == warmup_buf.len());
}

} // verus!

#[cfg(all(test, not(verus_only)))]
mod tests {
    use super::*;
    use alloc::vec;
    use alloc::vec::Vec;

    #[test]
    fn test_fixed_residual_guard_and_edges() {
        // Order 0 with i32::MIN rejected
        let mut res = [0i32; 1];
        assert_eq!(
            fixed_compute_residual_i32(&[i32::MIN], 0, &mut res),
            Err(CoreError::Overflow)
        );
        assert_eq!(
            fixed_compute_residual_wide(&[i32::MIN], 0, &mut res),
            Err(CoreError::Overflow)
        );

        // Order 1 with [i32::MAX, i32::MIN] overflows i32 residual
        let mut res1 = [0i32; 1];
        assert_eq!(
            fixed_compute_residual_i32(&[i32::MAX, i32::MIN], 1, &mut res1),
            Err(CoreError::Overflow)
        );

        // Order 2 with [2^30, 2^30, 2^30]: intermediate 2*s1 would overflow i32,
        // fallback to wide succeeds with residual = [0]
        let s = [1 << 30, 1 << 30, 1 << 30];
        let mut r2 = [99i32; 1];
        fixed_compute_residual_i32(&s, 2, &mut r2).unwrap();
        assert_eq!(r2, [0]);
        let mut dec = [1 << 30, 1 << 30, 0];
        fixed_restore_signal_i32(&r2, 2, &mut dec).unwrap();
        assert_eq!(dec, s);

        // Order 4 at bps=28 alternating extremes: exact boundary fits in (i32::MIN, i32::MAX]
        let h28 = 1i32 << 27;
        let alt = [-h28, h28 - 1, -h28, h28 - 1, -h28, h28 - 1];
        let mut r4_i32 = vec![0i32; 2];
        let mut r4_wide = vec![0i32; 2];
        fixed_compute_residual_i32(&alt, 4, &mut r4_i32).unwrap();
        fixed_compute_residual_wide(&alt, 4, &mut r4_wide).unwrap();
        assert_eq!(r4_i32, r4_wide);
        let mut dec4 = vec![0i32; alt.len()];
        dec4[..4].copy_from_slice(&alt[..4]);
        fixed_restore_signal_i32(&r4_i32, 4, &mut dec4).unwrap();
        assert_eq!(dec4, alt);
    }

    #[test]
    fn test_fixed_all_orders_roundtrip_i32_wide_i64() {
        let mut sig32 = Vec::new();
        let mut state: u32 = 0x1234_5678;
        for _ in 0..128 {
            state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
            sig32.push(((state >> 16) as i32) - 32768);
        }
        for order in 0u32..=4 {
            let ord = order as usize;
            let mut r_i32 = vec![0i32; sig32.len() - ord];
            let mut r_wide = vec![0i32; sig32.len() - ord];
            fixed_compute_residual_i32(&sig32, order, &mut r_i32).unwrap();
            fixed_compute_residual_wide(&sig32, order, &mut r_wide).unwrap();
            assert_eq!(r_i32, r_wide);

            let mut d_i32 = vec![0i32; sig32.len()];
            d_i32[..ord].copy_from_slice(&sig32[..ord]);
            fixed_restore_signal_i32(&r_i32, order, &mut d_i32).unwrap();
            assert_eq!(d_i32, sig32);

            let mut d_wide = vec![0i32; sig32.len()];
            d_wide[..ord].copy_from_slice(&sig32[..ord]);
            fixed_restore_signal_wide(&r_wide, order, &mut d_wide).unwrap();
            assert_eq!(d_wide, sig32);

            // 33-bit side i64: for order >= 1, +2^31 DC offset cancels; for order == 0, keep inside i32
            let sig64: Vec<i64> = if order == 0 {
                sig32.iter().map(|&x| x as i64).collect()
            } else {
                sig32.iter().map(|&x| (x as i64) + (1i64 << 31)).collect()
            };
            let mut r_i64 = vec![0i32; sig64.len() - ord];
            fixed_compute_residual_i64(&sig64, order, &mut r_i64).unwrap();
            let mut d_i64 = vec![0i64; sig64.len()];
            d_i64[..ord].copy_from_slice(&sig64[..ord]);
            fixed_restore_signal_i64(&r_i64, order, &mut d_i64).unwrap();
            assert_eq!(d_i64, sig64);
        }
    }

    #[test]
    fn test_lpc_bound_helpers() {
        let coeffs = [1000i32, -500, 250, -125]; // abs_sum = 1875
        let max_pred = lpc_max_prediction_value_before_shift(16, &coeffs).unwrap();
        assert_eq!(max_pred, 32768u64 * 1875u64);
        let pred_bps = lpc_max_prediction_before_shift_bps(16, &coeffs).unwrap();
        assert!(pred_bps <= 32);
        let res_bps = lpc_max_residual_bps(16, &coeffs, 10).unwrap();
        assert!(res_bps <= 32);
        assert!(lpc_max_prediction_value_before_shift(0, &coeffs).is_err());
        assert!(lpc_max_prediction_value_before_shift(34, &coeffs).is_err());
        assert!(lpc_max_prediction_value_before_shift(16, &[]).is_err());
        assert!(lpc_max_residual_bps(16, &coeffs, 16).is_err());
    }

    #[test]
    fn test_lpc_simd_vs_scalar_vs_wide_all_orders_and_lengths() {
        let orders = [1usize, 2, 4, 7, 8, 9, 11, 12, 13, 16, 31, 32];
        let extra_lens = [0usize, 1, 7, 8, 9, 15, 16, 17, 65];
        let shifts = [0u32, 1, 7, 10, 15];

        let mut rng: u64 = 0xDEAD_BEEF_CAFE_BABE;
        let mut next_i32 = |bound: i32| -> i32 {
            rng = rng.wrapping_mul(6364136223846793005).wrapping_add(1);
            let v = ((rng >> 33) as i32) % (2 * bound + 1);
            v - bound
        };

        for &order in &orders {
            let coeffs: Vec<i32> = (0..order).map(|_| next_i32(400)).collect();
            for &extra in &extra_lens {
                let len = order + extra;
                let signal: Vec<i32> = (0..len).map(|_| next_i32(32767)).collect();
                for &shift in &shifts {
                    let mut r_simd = vec![0i32; extra];
                    let mut r_i32 = vec![0i32; extra];
                    let mut r_wide = vec![0i32; extra];

                    lpc_compute_residual_simd(&signal, &coeffs, shift, &mut r_simd).unwrap();
                    lpc_compute_residual_i32(&signal, &coeffs, shift, &mut r_i32).unwrap();
                    lpc_compute_residual_wide(&signal, &coeffs, shift, &mut r_wide).unwrap();

                    assert_eq!(r_simd, r_wide, "simd!=wide order={order} extra={extra} shift={shift}");
                    assert_eq!(r_i32, r_wide, "i32!=wide order={order} extra={extra} shift={shift}");

                    let mut dec_i32 = vec![0i32; len];
                    dec_i32[..order].copy_from_slice(&signal[..order]);
                    lpc_restore_signal_i32(&r_simd, &coeffs, shift, &mut dec_i32).unwrap();
                    assert_eq!(dec_i32, signal);

                    let mut dec_wide = vec![0i32; len];
                    dec_wide[..order].copy_from_slice(&signal[..order]);
                    lpc_restore_signal_wide(&r_simd, &coeffs, shift, &mut dec_wide).unwrap();
                    assert_eq!(dec_wide, signal);
                }
            }
        }
    }

    #[test]
    fn test_lpc_i64_extreme_2_pow_51_no_overflow() {
        // Order 32, all coeffs = -16384 (-2^14), warmup samples = -2^32:
        // |sum| = 32 * 2^14 * 2^32 = 2^51 < i64::MAX (0 overflow in i64 accumulator;
        // residual exceeds i32::MAX so returns clean Err(Overflow)).
        let coeffs = [-16_384i32; 32];
        let mut signal = vec![-(1i64 << 32); 40];
        let mut res = vec![0i32; 8];
        assert_eq!(
            lpc_compute_residual_i64(&signal, &coeffs, 15, &mut res),
            Err(CoreError::Overflow)
        );

        // Lossless 33-bit side round-trip hitting full [-2^32, 2^32 - 1] with order 32 & shift 15:
        // sum(coeffs) = 32 * 1024 = 2^15 so prediction tracks DC near -2^32 and residuals fit in i32.
        let c_track = [1_024i32; 32];
        for (i, s) in signal.iter_mut().enumerate() {
            *s = if i % 2 == 0 { -(1i64 << 32) } else { -(1i64 << 32) + 100 };
        }
        lpc_compute_residual_i64(&signal, &c_track, 15, &mut res).unwrap();
        let mut dec = vec![0i64; signal.len()];
        dec[..32].copy_from_slice(&signal[..32]);
        lpc_restore_signal_i64(&res, &c_track, 15, &mut dec).unwrap();
        assert_eq!(dec, signal);
    }

    #[test]
    fn test_lpc_restore_corrupt_stream_no_panic() {
        let coeffs = [16_383i32; 32];
        let residual = [i32::MAX; 64];
        let mut data = vec![i32::MAX; 96];
        assert_eq!(
            lpc_restore_signal_i32(&residual, &coeffs, 0, &mut data),
            Err(CoreError::Overflow)
        );
        let mut data_w = vec![i32::MIN; 96];
        assert_eq!(
            lpc_restore_signal_wide(&[i32::MIN; 64], &coeffs, 0, &mut data_w),
            Err(CoreError::Overflow)
        );
        let mut data64 = vec![LPC_I64_MAX; 96];
        assert_eq!(
            lpc_restore_signal_i64(&residual, &coeffs, 0, &mut data64),
            Err(CoreError::Overflow)
        );
    }

    #[test]
    fn test_lpc_out_of_range_qlp_coeffs_rejected_uniformly() {
        let sig = [0i32, 0, 1, -1, 2, -2, 3, -3, 4, -4];
        for bad_coeff in [16_384i32, -16_385, 100_000, i32::MAX, i32::MIN] {
            let coeffs = [bad_coeff];
            let mut r_simd = [77i32; 9];
            let mut r_i32 = [77i32; 9];
            let mut r_wide = [77i32; 9];
            assert_eq!(
                lpc_compute_residual_simd(&sig, &coeffs, 0, &mut r_simd),
                Err(CoreError::Overflow)
            );
            assert_eq!(
                lpc_compute_residual_i32(&sig, &coeffs, 0, &mut r_i32),
                Err(CoreError::Overflow)
            );
            assert_eq!(
                lpc_compute_residual_wide(&sig, &coeffs, 0, &mut r_wide),
                Err(CoreError::Overflow)
            );
            // Residual buffers left untouched on upfront Overflow rejection
            assert_eq!(r_simd, [77i32; 9]);
            assert_eq!(r_i32, [77i32; 9]);
            assert_eq!(r_wide, [77i32; 9]);

            let mut restored = [0i32; 10];
            assert_eq!(
                lpc_restore_signal_i32(&r_simd, &coeffs, 0, &mut restored),
                Err(CoreError::Overflow)
            );
            assert_eq!(
                lpc_restore_signal_wide(&r_simd, &coeffs, 0, &mut restored),
                Err(CoreError::Overflow)
            );
        }
    }
}

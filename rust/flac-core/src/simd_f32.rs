//! Frozen minimal Q3 floating-point SIMD TCB (`Vec8F32`, exact 10 operations)
//! plus `#![no_std]` bit-exact IEEE-754 FMA (`fma_f32` / `fma_f32_soft`).
//!
//! Under `all(target_arch = "x86_64", target_feature = "avx2", target_feature = "fma")`,
//! wraps `__m256` with explicit FMA intrinsics (`_mm256_fmadd_ps`, `_mm256_fmsub_ps`,
//! `_mm256_fnmadd_ps`) and scalar `_mm_fmadd_ss` (total `<= 11` `unsafe` lines).
//! On all other targets, executes a portable safe scalar `[f32; 8]` fallback with
//! 0 `unsafe` lines using Boldo–Melquiond (2008) round-to-odd `f64` software FMA.

#[cfg(verus_only)]
use vstd::prelude::*;
#[cfg(not(verus_only))]
#[allow(unused_imports)]
use crate::{proof, proof_decl, proof_with, verus};

use crate::CoreError;

#[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "fma"))]
use core::arch::x86_64::{
    __m256, _mm_cvtss_f32, _mm_fmadd_ss, _mm_set_ss, _mm256_add_ps, _mm256_fmadd_ps,
    _mm256_fmsub_ps, _mm256_fnmadd_ps, _mm256_loadu_ps, _mm256_mul_ps, _mm256_set1_ps,
    _mm256_storeu_ps, _mm256_sub_ps, _mm256_xor_ps,
};

#[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "fma"))]
verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExM256(__m256);

} // verus!

#[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "fma"))]
#[cfg_attr(verus_only, verus_verify(external_body))]
#[derive(Clone, Copy)]
#[repr(transparent)]
pub struct Vec8F32(__m256);

#[cfg(not(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "fma")))]
#[cfg_attr(verus_only, verus_verify(external_body))]
#[derive(Clone, Copy)]
#[repr(C, align(32))]
pub struct Vec8F32([f32; 8]);

/// Bit-exact IEEE-754 single-precision FMA (round-to-nearest-even) in `#![no_std]`
/// without `std::f32::mul_add` or `unsafe` (Boldo & Melquiond 2008, Theorem 3).
///
/// 1. `ab = (a as f64) * (b as f64)` is exact (24+24 = 48 <= 53 significand bits;
///    exponent in [-298, 254] strictly inside `f64` normal range [-1022, 1023]).
/// 2. Knuth TwoSum `(sum, err)` on `(ab, c as f64)` is exact with no overflow/underflow.
/// 3. Round-to-odd adjustment in `f64` (precision 53 >= 2*24 + 2 = 50) eliminates
///    double rounding for all normal and subnormal `f32` results, preserving signed
///    zeros, infinities, and NaNs.
#[cfg_attr(verus_only, verus_verify(external_body))]
#[inline(always)]
pub fn fma_f32_soft(a: f32, b: f32, c: f32) -> f32 {
    let ab = (a as f64) * (b as f64);
    let c64 = c as f64;
    let sum = ab + c64;
    if !sum.is_finite() {
        return sum as f32;
    }
    let v = sum - ab;
    let err = (ab - (sum - v)) + (c64 - v);
    let bits = sum.to_bits();
    let adjusted = if err != 0.0 && (bits & 1) == 0 {
        if (sum > 0.0) == (err > 0.0) {
            f64::from_bits(bits + 1)
        } else {
            f64::from_bits(bits - 1)
        }
    } else {
        sum
    };
    adjusted as f32
}

/// Scalar single-precision explicit FMA (`a * b + c`), dispatching to hardware
/// `_mm_fmadd_ss` when AVX2+FMA is enabled and `fma_f32_soft` otherwise.
#[cfg_attr(verus_only, verus_verify(external_body))]
#[inline(always)]
pub fn fma_f32(a: f32, b: f32, c: f32) -> f32 {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "fma"))]
    {
        unsafe { _mm_cvtss_f32(_mm_fmadd_ss(_mm_set_ss(a), _mm_set_ss(b), _mm_set_ss(c))) }
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "fma")))]
    {
        fma_f32_soft(a, b, c)
    }
}

#[allow(clippy::should_implement_trait)]
#[cfg_attr(verus_only, verus_verify)]
impl Vec8F32 {
    /// Broadcasts scalar `x` across all 8 lanes.
    #[cfg_attr(verus_only, verus_verify(external_body))]
    #[inline(always)]
    pub fn splat(x: f32) -> Self {
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "fma"))]
        {
            unsafe { Self(_mm256_set1_ps(x)) }
        }
        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "fma")))]
        {
            Self([x; 8])
        }
    }

    /// Lane-wise IEEE-754 single-precision addition.
    #[cfg_attr(verus_only, verus_verify(external_body))]
    #[inline(always)]
    pub fn add(self, rhs: Self) -> Self {
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "fma"))]
        {
            unsafe { Self(_mm256_add_ps(self.0, rhs.0)) }
        }
        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "fma")))]
        {
            Self([
                self.0[0] + rhs.0[0],
                self.0[1] + rhs.0[1],
                self.0[2] + rhs.0[2],
                self.0[3] + rhs.0[3],
                self.0[4] + rhs.0[4],
                self.0[5] + rhs.0[5],
                self.0[6] + rhs.0[6],
                self.0[7] + rhs.0[7],
            ])
        }
    }

    /// Lane-wise IEEE-754 single-precision subtraction.
    #[cfg_attr(verus_only, verus_verify(external_body))]
    #[inline(always)]
    pub fn sub(self, rhs: Self) -> Self {
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "fma"))]
        {
            unsafe { Self(_mm256_sub_ps(self.0, rhs.0)) }
        }
        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "fma")))]
        {
            Self([
                self.0[0] - rhs.0[0],
                self.0[1] - rhs.0[1],
                self.0[2] - rhs.0[2],
                self.0[3] - rhs.0[3],
                self.0[4] - rhs.0[4],
                self.0[5] - rhs.0[5],
                self.0[6] - rhs.0[6],
                self.0[7] - rhs.0[7],
            ])
        }
    }

    /// Lane-wise IEEE-754 single-precision multiplication.
    #[cfg_attr(verus_only, verus_verify(external_body))]
    #[inline(always)]
    pub fn mul(self, rhs: Self) -> Self {
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "fma"))]
        {
            unsafe { Self(_mm256_mul_ps(self.0, rhs.0)) }
        }
        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "fma")))]
        {
            Self([
                self.0[0] * rhs.0[0],
                self.0[1] * rhs.0[1],
                self.0[2] * rhs.0[2],
                self.0[3] * rhs.0[3],
                self.0[4] * rhs.0[4],
                self.0[5] * rhs.0[5],
                self.0[6] * rhs.0[6],
                self.0[7] * rhs.0[7],
            ])
        }
    }

    /// Lane-wise sign negation (`-self`).
    #[cfg_attr(verus_only, verus_verify(external_body))]
    #[inline(always)]
    pub fn neg(self) -> Self {
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "fma"))]
        {
            unsafe { Self(_mm256_xor_ps(self.0, _mm256_set1_ps(-0.0f32))) }
        }
        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "fma")))]
        {
            Self([
                -self.0[0], -self.0[1], -self.0[2], -self.0[3], -self.0[4], -self.0[5], -self.0[6],
                -self.0[7],
            ])
        }
    }

    /// Lane-wise explicit fused multiply-add: `self * b + c`.
    #[cfg_attr(verus_only, verus_verify(external_body))]
    #[inline(always)]
    pub fn fmadd(self, b: Self, c: Self) -> Self {
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "fma"))]
        {
            unsafe { Self(_mm256_fmadd_ps(self.0, b.0, c.0)) }
        }
        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "fma")))]
        {
            Self([
                fma_f32_soft(self.0[0], b.0[0], c.0[0]),
                fma_f32_soft(self.0[1], b.0[1], c.0[1]),
                fma_f32_soft(self.0[2], b.0[2], c.0[2]),
                fma_f32_soft(self.0[3], b.0[3], c.0[3]),
                fma_f32_soft(self.0[4], b.0[4], c.0[4]),
                fma_f32_soft(self.0[5], b.0[5], c.0[5]),
                fma_f32_soft(self.0[6], b.0[6], c.0[6]),
                fma_f32_soft(self.0[7], b.0[7], c.0[7]),
            ])
        }
    }

    /// Lane-wise explicit fused multiply-subtract: `self * b - c`.
    #[cfg_attr(verus_only, verus_verify(external_body))]
    #[inline(always)]
    pub fn fmsub(self, b: Self, c: Self) -> Self {
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "fma"))]
        {
            unsafe { Self(_mm256_fmsub_ps(self.0, b.0, c.0)) }
        }
        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "fma")))]
        {
            Self([
                fma_f32_soft(self.0[0], b.0[0], -c.0[0]),
                fma_f32_soft(self.0[1], b.0[1], -c.0[1]),
                fma_f32_soft(self.0[2], b.0[2], -c.0[2]),
                fma_f32_soft(self.0[3], b.0[3], -c.0[3]),
                fma_f32_soft(self.0[4], b.0[4], -c.0[4]),
                fma_f32_soft(self.0[5], b.0[5], -c.0[5]),
                fma_f32_soft(self.0[6], b.0[6], -c.0[6]),
                fma_f32_soft(self.0[7], b.0[7], -c.0[7]),
            ])
        }
    }

    /// Lane-wise explicit negated fused multiply-add: `-(self * b) + c`.
    #[cfg_attr(verus_only, verus_verify(external_body))]
    #[inline(always)]
    pub fn fnmadd(self, b: Self, c: Self) -> Self {
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "fma"))]
        {
            unsafe { Self(_mm256_fnmadd_ps(self.0, b.0, c.0)) }
        }
        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "fma")))]
        {
            Self([
                fma_f32_soft(-self.0[0], b.0[0], c.0[0]),
                fma_f32_soft(-self.0[1], b.0[1], c.0[1]),
                fma_f32_soft(-self.0[2], b.0[2], c.0[2]),
                fma_f32_soft(-self.0[3], b.0[3], c.0[3]),
                fma_f32_soft(-self.0[4], b.0[4], c.0[4]),
                fma_f32_soft(-self.0[5], b.0[5], c.0[5]),
                fma_f32_soft(-self.0[6], b.0[6], c.0[6]),
                fma_f32_soft(-self.0[7], b.0[7], c.0[7]),
            ])
        }
    }

    /// Unaligned load of 8 contiguous `f32` lanes starting at `slice[off]`.
    ///
    /// Crate-internal hot-loop primitive: Verus proves `off <= slice@.len() && slice@.len() - off >= 8`
    /// statically for all in-crate callers (0 runtime bounds checks).
    #[cfg_attr(verus_only, verus_verify(external_body))]
    #[cfg_attr(verus_only, verus_spec(
        requires off <= slice@.len() && slice@.len() - off >= 8,
    ))]
    #[inline(always)]
    pub(crate) fn loadu(slice: &[f32], off: usize) -> Self {
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "fma"))]
        {
            unsafe { Self(_mm256_loadu_ps(slice.as_ptr().add(off))) }
        }
        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "fma")))]
        {
            let s = &slice[off..off + 8];
            Self([s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]])
        }
    }

    /// Unaligned store of 8 contiguous `f32` lanes starting at `slice[off]`.
    ///
    /// Crate-internal hot-loop primitive: Verus proves `off <= slice@.len() && slice@.len() - off >= 8`
    /// statically for all in-crate callers (0 runtime bounds checks).
    #[cfg_attr(verus_only, verus_verify(external_body))]
    #[cfg_attr(verus_only, verus_spec(
        requires off <= old(slice)@.len() && old(slice)@.len() - off >= 8,
        ensures final(slice)@.len() == old(slice)@.len(),
    ))]
    #[inline(always)]
    pub(crate) fn storeu(slice: &mut [f32], off: usize, v: Self) {
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "fma"))]
        {
            unsafe { _mm256_storeu_ps(slice.as_mut_ptr().add(off), v.0) }
        }
        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "fma")))]
        {
            slice[off..off + 8].copy_from_slice(&v.0);
        }
    }

    /// Sound public load from a fixed-size 8-element `f32` array (0 runtime bounds checks).
    #[inline(always)]
    pub fn load_array(arr: &[f32; 8]) -> Self {
        Self::loadu(arr, 0)
    }

    /// Sound public store into a fixed-size 8-element `f32` array (0 runtime bounds checks).
    #[inline(always)]
    pub fn store_array(arr: &mut [f32; 8], v: Self) {
        Self::storeu(arr, 0, v);
    }

    /// Sound public bounds-checked unaligned load of 8 contiguous `f32` lanes at `slice[off]`.
    #[cfg_attr(verus_only, verus_spec(res =>
        ensures
            (off <= slice@.len() && slice@.len() - off >= 8) ==> res.is_ok(),
            !(off <= slice@.len() && slice@.len() - off >= 8)
                ==> res == Err::<Self, CoreError>(CoreError::OutOfBounds),
    ))]
    #[inline(always)]
    pub fn loadu_checked(slice: &[f32], off: usize) -> Result<Self, CoreError> {
        if off <= slice.len() && slice.len() - off >= 8 {
            Ok(Self::loadu(slice, off))
        } else {
            Err(CoreError::OutOfBounds)
        }
    }

    /// Sound public bounds-checked unaligned store of 8 contiguous `f32` lanes at `slice[off]`.
    #[cfg_attr(verus_only, verus_spec(res =>
        ensures
            final(slice)@.len() == old(slice)@.len(),
            (off <= old(slice)@.len() && old(slice)@.len() - off >= 8) ==> res.is_ok(),
            !(off <= old(slice)@.len() && old(slice)@.len() - off >= 8) ==> (
                res == Err::<(), CoreError>(CoreError::OutOfBounds)
                && final(slice)@ =~= old(slice)@
            ),
    ))]
    #[inline(always)]
    pub fn storeu_checked(slice: &mut [f32], off: usize, v: Self) -> Result<(), CoreError> {
        if off <= slice.len() && slice.len() - off >= 8 {
            Self::storeu(slice, off, v);
            Ok(())
        } else {
            Err(CoreError::OutOfBounds)
        }
    }
}

#[cfg(test)]
mod tests {
    extern crate std;

    use super::{Vec8F32, fma_f32, fma_f32_soft};

    fn to_arr(v: Vec8F32) -> [f32; 8] {
        let mut out = [0.0f32; 8];
        Vec8F32::storeu(&mut out, 0, v);
        out
    }

    fn assert_f32_bits_eq(got: f32, expected: f32) {
        if expected.is_nan() {
            assert!(got.is_nan(), "expected NaN, got {got} (0x{:08x})", got.to_bits());
        } else {
            assert_eq!(
                got.to_bits(),
                expected.to_bits(),
                "mismatch: got {got} (0x{:08x}), expected {expected} (0x{:08x})",
                got.to_bits(),
                expected.to_bits()
            );
        }
    }

    #[test]
    fn test_option_r1_contract2_fma_witness() {
        // a = 1 + 2^-23, b = 1 - 2^-23, c = -1
        // Exact product: 1 - 2^-46; rounded a*b = 1.0, so (a*b)+c == 0.0
        // Exact FMA: -2^-46 = 0xa880_0000
        let a = core::hint::black_box(f32::from_bits(0x3f80_0001));
        let b = core::hint::black_box(f32::from_bits(0x3f7f_fffe));
        let c = core::hint::black_box(-1.0f32);
        let expected_fma = f32::from_bits(0xa880_0000);

        assert_eq!(a * b + c, 0.0f32);
        assert_f32_bits_eq(fma_f32_soft(a, b, c), expected_fma);
        assert_f32_bits_eq(fma_f32(a, b, c), expected_fma);

        let v = to_arr(Vec8F32::splat(a).fmadd(Vec8F32::splat(b), Vec8F32::splat(c)));
        for lane in v {
            assert_f32_bits_eq(lane, expected_fma);
        }
    }

    #[test]
    fn test_subnormal_and_signed_zeros() {
        let sub = core::hint::black_box(1e-40_f32);
        assert_ne!(sub, 0.0f32);
        let prod = to_arr(Vec8F32::splat(sub).mul(Vec8F32::splat(2.0f32)));
        for lane in prod {
            assert_f32_bits_eq(lane, sub * 2.0f32);
            assert_ne!(lane, 0.0f32);
        }

        // Signed zeros & negation
        let z = [0.0f32, -0.0f32, 1.0, -1.0, sub, -sub, f32::INFINITY, f32::NEG_INFINITY];
        let neg = to_arr(Vec8F32::loadu(&z, 0).neg());
        for i in 0..8 {
            assert_f32_bits_eq(neg[i], -z[i]);
        }
    }

    #[test]
    fn test_all_vec8f32_ops_bit_exact_against_scalar() {
        let a = [
            0.0f32,
            -0.0f32,
            1.5,
            -2.25,
            f32::from_bits(0x3f80_0001),
            1e-40_f32,
            f32::MIN_POSITIVE,
            12345.625,
        ];
        let b = [
            -0.0f32,
            0.0f32,
            -3.75,
            4.125,
            f32::from_bits(0x3f7f_fffe),
            3.0f32,
            0.5f32,
            -0.001_953_125,
        ];
        let c = [
            0.0f32,
            -0.0f32,
            0.125,
            -0.5,
            -1.0f32,
            -1e-40_f32,
            f32::from_bits(1),
            -99.5,
        ];

        let va = Vec8F32::loadu(&a, 0);
        let vb = Vec8F32::loadu(&b, 0);
        let vc = Vec8F32::loadu(&c, 0);

        let v_add = to_arr(va.add(vb));
        let v_sub = to_arr(va.sub(vb));
        let v_mul = to_arr(va.mul(vb));
        let v_fmadd = to_arr(va.fmadd(vb, vc));
        let v_fmsub = to_arr(va.fmsub(vb, vc));
        let v_fnmadd = to_arr(va.fnmadd(vb, vc));

        for i in 0..8 {
            assert_f32_bits_eq(v_add[i], a[i] + b[i]);
            assert_f32_bits_eq(v_sub[i], a[i] - b[i]);
            assert_f32_bits_eq(v_mul[i], a[i] * b[i]);
            assert_f32_bits_eq(v_fmadd[i], std::primitive::f32::mul_add(a[i], b[i], c[i]));
            assert_f32_bits_eq(v_fmsub[i], std::primitive::f32::mul_add(a[i], b[i], -c[i]));
            assert_f32_bits_eq(v_fnmadd[i], std::primitive::f32::mul_add(-a[i], b[i], c[i]));
            assert_f32_bits_eq(fma_f32_soft(a[i], b[i], c[i]), std::primitive::f32::mul_add(a[i], b[i], c[i]));
            assert_f32_bits_eq(fma_f32(a[i], b[i], c[i]), std::primitive::f32::mul_add(a[i], b[i], c[i]));
        }
    }

    #[test]
    fn test_fma_soft_exhaustive_special_triples() {
        let specials = [
            0.0f32,
            -0.0f32,
            1.0f32,
            -1.0f32,
            f32::from_bits(1),
            f32::from_bits(0x8000_0001),
            f32::MIN_POSITIVE,
            -f32::MIN_POSITIVE,
            f32::from_bits(0x3f80_0001),
            f32::from_bits(0x3f7f_fffe),
            f32::MAX,
            -f32::MAX,
            f32::INFINITY,
            f32::NEG_INFINITY,
            f32::NAN,
        ];
        for &a in &specials {
            for &b in &specials {
                for &c in &specials {
                    let expected = std::primitive::f32::mul_add(a, b, c);
                    assert_f32_bits_eq(fma_f32_soft(a, b, c), expected);
                    assert_f32_bits_eq(fma_f32(a, b, c), expected);
                }
            }
        }
    }

    #[test]
    fn test_safe_public_array_and_checked_load_store() {
        use crate::CoreError;

        let arr = [0.0f32, -0.0f32, 1.5, -2.25, 1e-40_f32, f32::MIN_POSITIVE, f32::INFINITY, -99.5];
        let v = Vec8F32::load_array(&arr);
        let mut roundtrip = [0.0f32; 8];
        Vec8F32::store_array(&mut roundtrip, v);
        for i in 0..8 {
            assert_f32_bits_eq(roundtrip[i], arr[i]);
        }

        // Short slices and usize::MAX offsets must return Err(OutOfBounds) without touching memory
        let short1 = [1.25f32; 1];
        let short7 = [2.5f32; 7];
        assert!(matches!(Vec8F32::loadu_checked(&short1, 0), Err(CoreError::OutOfBounds)));
        assert!(matches!(Vec8F32::loadu_checked(&short7, 0), Err(CoreError::OutOfBounds)));
        assert!(matches!(Vec8F32::loadu_checked(&arr, 1), Err(CoreError::OutOfBounds)));
        assert!(matches!(Vec8F32::loadu_checked(&arr, usize::MAX), Err(CoreError::OutOfBounds)));

        let mut fbuf = [1.25f32; 16];
        {
            let (fhead, fcanary) = fbuf.split_at_mut(1);
            assert_eq!(
                Vec8F32::storeu_checked(fhead, 0, Vec8F32::splat(-99.5f32)),
                Err(CoreError::OutOfBounds)
            );
            assert_f32_bits_eq(fhead[0], 1.25f32);
            for &x in fcanary.iter() {
                assert_f32_bits_eq(x, 1.25f32);
            }
        }
        assert_eq!(
            Vec8F32::storeu_checked(&mut fbuf, 9, v),
            Err(CoreError::OutOfBounds)
        );
        assert_eq!(
            Vec8F32::storeu_checked(&mut fbuf, usize::MAX, v),
            Err(CoreError::OutOfBounds)
        );
        for &x in &fbuf {
            assert_f32_bits_eq(x, 1.25f32);
        }

        // Valid checked load & store at offset 8
        assert_eq!(Vec8F32::storeu_checked(&mut fbuf, 8, v), Ok(()));
        let loaded = Vec8F32::loadu_checked(&fbuf, 8).unwrap();
        let mut out = [0.0f32; 8];
        Vec8F32::store_array(&mut out, loaded);
        for i in 0..8 {
            assert_f32_bits_eq(out[i], arr[i]);
            assert_f32_bits_eq(fbuf[i], 1.25f32);
        }
    }
}

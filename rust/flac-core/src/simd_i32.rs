//! Frozen minimal Q2 integer SIMD TCB (`Vec8I32`, exact 8 operations).
//!
//! Under `all(target_arch = "x86_64", target_feature = "avx2")`, wraps `__m256i`
//! with exact 8 single-line `unsafe` intrinsic calls. On all other targets,
//! executes a portable safe scalar `[i32; 8]` fallback with 0 `unsafe` lines.

#[cfg(verus_only)]
use vstd::prelude::*;
#[cfg(not(verus_only))]
#[allow(unused_imports)]
use crate::{proof, proof_decl, proof_with, verus};

use crate::CoreError;

#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
use core::arch::x86_64::{
    __m256i, _mm_cvtsi32_si128, _mm256_add_epi32, _mm256_loadu_si256, _mm256_mullo_epi32,
    _mm256_set1_epi32, _mm256_setzero_si256, _mm256_sra_epi32, _mm256_storeu_si256,
    _mm256_sub_epi32,
};

#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExM256i(__m256i);

} // verus!

#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
#[cfg_attr(verus_only, verus_verify(external_body))]
#[derive(Clone, Copy)]
#[repr(transparent)]
pub struct Vec8I32(__m256i);

#[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
#[cfg_attr(verus_only, verus_verify(external_body))]
#[derive(Clone, Copy)]
#[repr(C, align(32))]
pub struct Vec8I32([i32; 8]);

verus! {

impl Vec8I32 {
    /// Uninterpreted lane value specification for lane `i` (`0 <= i < 8`).
    pub uninterp spec fn lane(self, i: int) -> i32;

    /// Sequence view of all 8 lanes.
    pub open spec fn view(self) -> Seq<i32> {
        Seq::new(8, |i: int| self.lane(i))
    }
}

} // verus!

#[allow(clippy::should_implement_trait)]
#[cfg_attr(verus_only, verus_verify)]
impl Vec8I32 {
    /// Returns an 8-lane vector with all lanes set to `0`.
    #[cfg_attr(verus_only, verus_verify(external_body))]
    #[cfg_attr(verus_only, verus_spec(r =>
        ensures forall|k: int| 0 <= k < 8 ==> r.lane(k) == 0i32,
    ))]
    #[inline(always)]
    pub fn zero() -> Self {
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
        {
            unsafe { Self(_mm256_setzero_si256()) }
        }
        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
        {
            Self([0i32; 8])
        }
    }

    /// Broadcasts scalar `x` across all 8 lanes.
    #[cfg_attr(verus_only, verus_verify(external_body))]
    #[cfg_attr(verus_only, verus_spec(r =>
        ensures forall|k: int| 0 <= k < 8 ==> r.lane(k) == x,
    ))]
    #[inline(always)]
    pub fn splat(x: i32) -> Self {
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
        {
            unsafe { Self(_mm256_set1_epi32(x)) }
        }
        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
        {
            Self([x; 8])
        }
    }

    /// Lane-wise 32-bit signed addition (proven overflow-free in Verus).
    #[cfg_attr(verus_only, verus_verify(external_body))]
    #[cfg_attr(verus_only, verus_spec(r =>
        requires forall|k: int| 0 <= k < 8 ==> i32::MIN <= #[trigger] self.lane(k) + rhs.lane(k) <= i32::MAX,
        ensures forall|k: int| 0 <= k < 8 ==> r.lane(k) == (self.lane(k) + rhs.lane(k)) as i32,
    ))]
    #[inline(always)]
    pub fn add(self, rhs: Self) -> Self {
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
        {
            unsafe { Self(_mm256_add_epi32(self.0, rhs.0)) }
        }
        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
        {
            Self([
                self.0[0].wrapping_add(rhs.0[0]),
                self.0[1].wrapping_add(rhs.0[1]),
                self.0[2].wrapping_add(rhs.0[2]),
                self.0[3].wrapping_add(rhs.0[3]),
                self.0[4].wrapping_add(rhs.0[4]),
                self.0[5].wrapping_add(rhs.0[5]),
                self.0[6].wrapping_add(rhs.0[6]),
                self.0[7].wrapping_add(rhs.0[7]),
            ])
        }
    }

    /// Lane-wise 32-bit signed subtraction (proven overflow-free in Verus).
    #[cfg_attr(verus_only, verus_verify(external_body))]
    #[cfg_attr(verus_only, verus_spec(r =>
        requires forall|k: int| 0 <= k < 8 ==> i32::MIN <= #[trigger] self.lane(k) - rhs.lane(k) <= i32::MAX,
        ensures forall|k: int| 0 <= k < 8 ==> r.lane(k) == (self.lane(k) - rhs.lane(k)) as i32,
    ))]
    #[inline(always)]
    pub fn sub(self, rhs: Self) -> Self {
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
        {
            unsafe { Self(_mm256_sub_epi32(self.0, rhs.0)) }
        }
        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
        {
            Self([
                self.0[0].wrapping_sub(rhs.0[0]),
                self.0[1].wrapping_sub(rhs.0[1]),
                self.0[2].wrapping_sub(rhs.0[2]),
                self.0[3].wrapping_sub(rhs.0[3]),
                self.0[4].wrapping_sub(rhs.0[4]),
                self.0[5].wrapping_sub(rhs.0[5]),
                self.0[6].wrapping_sub(rhs.0[6]),
                self.0[7].wrapping_sub(rhs.0[7]),
            ])
        }
    }

    /// Lane-wise 32-bit signed multiplication (proven overflow-free in Verus).
    #[cfg_attr(verus_only, verus_verify(external_body))]
    #[cfg_attr(verus_only, verus_spec(r =>
        requires forall|k: int| 0 <= k < 8 ==> i32::MIN <= #[trigger] self.lane(k) * rhs.lane(k) <= i32::MAX,
        ensures forall|k: int| 0 <= k < 8 ==> r.lane(k) == (self.lane(k) * rhs.lane(k)) as i32,
    ))]
    #[inline(always)]
    pub fn mul(self, rhs: Self) -> Self {
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
        {
            unsafe { Self(_mm256_mullo_epi32(self.0, rhs.0)) }
        }
        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
        {
            Self([
                self.0[0].wrapping_mul(rhs.0[0]),
                self.0[1].wrapping_mul(rhs.0[1]),
                self.0[2].wrapping_mul(rhs.0[2]),
                self.0[3].wrapping_mul(rhs.0[3]),
                self.0[4].wrapping_mul(rhs.0[4]),
                self.0[5].wrapping_mul(rhs.0[5]),
                self.0[6].wrapping_mul(rhs.0[6]),
                self.0[7].wrapping_mul(rhs.0[7]),
            ])
        }
    }

    /// Lane-wise arithmetic right shift by runtime count `shift < 32`.
    #[cfg_attr(verus_only, verus_verify(external_body))]
    #[cfg_attr(verus_only, verus_spec(r =>
        requires shift < 32,
        ensures forall|k: int| 0 <= k < 8 ==> r.lane(k) == (self.lane(k) >> shift),
    ))]
    #[inline(always)]
    pub fn sra(self, shift: u32) -> Self {
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
        {
            unsafe { Self(_mm256_sra_epi32(self.0, _mm_cvtsi32_si128(shift as i32))) }
        }
        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
        {
            let s = if shift >= 32 { 31 } else { shift };
            Self([
                self.0[0] >> s,
                self.0[1] >> s,
                self.0[2] >> s,
                self.0[3] >> s,
                self.0[4] >> s,
                self.0[5] >> s,
                self.0[6] >> s,
                self.0[7] >> s,
            ])
        }
    }

    /// Unaligned load of 8 contiguous `i32` lanes starting at `slice[off]`.
    ///
    /// Crate-internal hot-loop primitive: Verus proves `off <= slice@.len() && slice@.len() - off >= 8`
    /// statically for all in-crate callers (0 runtime bounds checks).
    #[cfg_attr(verus_only, verus_verify(external_body))]
    #[cfg_attr(verus_only, verus_spec(r =>
        requires off <= slice@.len() && slice@.len() - off >= 8,
        ensures forall|k: int| 0 <= k < 8 ==> r.lane(k) == slice@[off + k],
    ))]
    #[inline(always)]
    pub(crate) fn loadu(slice: &[i32], off: usize) -> Self {
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
        {
            unsafe { Self(_mm256_loadu_si256(slice.as_ptr().add(off) as *const __m256i)) }
        }
        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
        {
            let s = &slice[off..off + 8];
            Self([s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]])
        }
    }

    /// Unaligned store of 8 contiguous `i32` lanes starting at `slice[off]`.
    ///
    /// Crate-internal hot-loop primitive: Verus proves `off <= slice@.len() && slice@.len() - off >= 8`
    /// statically for all in-crate callers (0 runtime bounds checks).
    #[cfg_attr(verus_only, verus_verify(external_body))]
    #[cfg_attr(verus_only, verus_spec(
        requires off <= old(slice)@.len() && old(slice)@.len() - off >= 8,
        ensures
            final(slice)@.len() == old(slice)@.len(),
            forall|k: int| 0 <= k < 8 ==> final(slice)@[off + k] == v.lane(k),
            forall|j: int| 0 <= j < final(slice)@.len() && (j < off || j >= off + 8) ==> final(slice)@[j] == old(slice)@[j],
    ))]
    #[inline(always)]
    pub(crate) fn storeu(slice: &mut [i32], off: usize, v: Self) {
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
        {
            unsafe { _mm256_storeu_si256(slice.as_mut_ptr().add(off) as *mut __m256i, v.0) }
        }
        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
        {
            slice[off..off + 8].copy_from_slice(&v.0);
        }
    }

    /// Sound public load from a fixed-size 8-element `i32` array (0 runtime bounds checks).
    #[cfg_attr(verus_only, verus_spec(r =>
        ensures forall|k: int| 0 <= k < 8 ==> r.lane(k) == arr@[k],
    ))]
    #[inline(always)]
    pub fn load_array(arr: &[i32; 8]) -> Self {
        Self::loadu(arr, 0)
    }

    /// Sound public store into a fixed-size 8-element `i32` array (0 runtime bounds checks).
    #[cfg_attr(verus_only, verus_spec(
        ensures forall|k: int| 0 <= k < 8 ==> final(arr)@[k] == v.lane(k),
    ))]
    #[inline(always)]
    pub fn store_array(arr: &mut [i32; 8], v: Self) {
        Self::storeu(arr, 0, v);
    }

    /// Sound public bounds-checked unaligned load of 8 contiguous `i32` lanes at `slice[off]`.
    #[cfg_attr(verus_only, verus_spec(res =>
        ensures
            (off <= slice@.len() && slice@.len() - off >= 8) ==> (
                res.is_ok()
                && forall|k: int| 0 <= k < 8 ==> res.unwrap().lane(k) == slice@[off + k]
            ),
            !(off <= slice@.len() && slice@.len() - off >= 8)
                ==> res == Err::<Self, CoreError>(CoreError::OutOfBounds),
    ))]
    #[inline(always)]
    pub fn loadu_checked(slice: &[i32], off: usize) -> Result<Self, CoreError> {
        if off <= slice.len() && slice.len() - off >= 8 {
            Ok(Self::loadu(slice, off))
        } else {
            Err(CoreError::OutOfBounds)
        }
    }

    /// Sound public bounds-checked unaligned store of 8 contiguous `i32` lanes at `slice[off]`.
    #[cfg_attr(verus_only, verus_spec(res =>
        ensures
            final(slice)@.len() == old(slice)@.len(),
            (off <= old(slice)@.len() && old(slice)@.len() - off >= 8) ==> (
                res.is_ok()
                && forall|k: int| 0 <= k < 8 ==> final(slice)@[off + k] == v.lane(k)
                && forall|j: int| 0 <= j < final(slice)@.len() && (j < off || j >= off + 8)
                    ==> final(slice)@[j] == old(slice)@[j]
            ),
            !(off <= old(slice)@.len() && old(slice)@.len() - off >= 8) ==> (
                res == Err::<(), CoreError>(CoreError::OutOfBounds)
                && final(slice)@ =~= old(slice)@
            ),
    ))]
    #[inline(always)]
    pub fn storeu_checked(slice: &mut [i32], off: usize, v: Self) -> Result<(), CoreError> {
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
    use super::Vec8I32;

    fn to_arr(v: Vec8I32) -> [i32; 8] {
        let mut out = [0i32; 8];
        Vec8I32::storeu(&mut out, 0, v);
        out
    }

    #[test]
    fn test_zero_and_splat() {
        assert_eq!(to_arr(Vec8I32::zero()), [0i32; 8]);
        for &x in &[0, 1, -1, 42, -32768, 32767, i32::MIN, i32::MAX] {
            assert_eq!(to_arr(Vec8I32::splat(x)), [x; 8]);
        }
    }

    #[test]
    fn test_add_sub_mul() {
        let a = [-1000, -1, 0, 1, 1000, 32767, -32768, 12345];
        let b = [500, -1, 7, -1, -2000, 100, -100, -54321];
        let va = Vec8I32::loadu(&a, 0);
        let vb = Vec8I32::loadu(&b, 0);

        let sum = to_arr(va.add(vb));
        let diff = to_arr(va.sub(vb));
        let prod = to_arr(va.mul(vb));
        for i in 0..8 {
            assert_eq!(sum[i], a[i].wrapping_add(b[i]));
            assert_eq!(diff[i], a[i].wrapping_sub(b[i]));
            assert_eq!(prod[i], a[i].wrapping_mul(b[i]));
        }
    }

    #[test]
    fn test_sra_all_shifts() {
        let vals = [i32::MIN, -32768, -2, -1, 0, 1, 32767, i32::MAX];
        let v = Vec8I32::loadu(&vals, 0);
        for shift in 0..32u32 {
            let shifted = to_arr(v.sra(shift));
            for i in 0..8 {
                assert_eq!(shifted[i], vals[i] >> shift, "shift={shift}, lane={i}");
            }
        }
    }

    #[test]
    fn test_loadu_storeu_unaligned_and_frame() {
        let src: [i32; 16] = [
            10, 20, 30, 40, 50, 60, 70, 80, 90, 100, 110, 120, 130, 140, 150, 160,
        ];
        for off in 0..=8 {
            let v = Vec8I32::loadu(&src, off);
            let mut dst = [-777i32; 16];
            Vec8I32::storeu(&mut dst, off, v);
            for j in 0..16 {
                if j >= off && j < off + 8 {
                    assert_eq!(dst[j], src[j]);
                } else {
                    assert_eq!(dst[j], -777);
                }
            }
        }
    }

    #[test]
    fn test_sra_shift_ge_32_saturates_to_sign_bit() {
        let vals = [i32::MIN, -32768, -2, -1, 0, 1, 32767, i32::MAX];
        let v = Vec8I32::load_array(&vals);
        let expected = [-1, -1, -1, -1, 0, 0, 0, 0];
        for shift in [32u32, 33, 63, 64, 1000, u32::MAX] {
            let mut out = [0i32; 8];
            Vec8I32::store_array(&mut out, v.sra(shift));
            assert_eq!(out, expected, "shift={shift}");
        }
    }

    #[test]
    fn test_safe_public_array_and_checked_load_store() {
        use crate::CoreError;

        let arr = [-42, -1, 0, 1, 42, 12345, i32::MIN, i32::MAX];
        let v = Vec8I32::load_array(&arr);
        let mut roundtrip = [0i32; 8];
        Vec8I32::store_array(&mut roundtrip, v);
        assert_eq!(roundtrip, arr);

        // Short slices and usize::MAX offsets must return Err(OutOfBounds) without touching memory
        let short1 = [0x1111_1111i32; 1];
        let short7 = [0x2222_2222i32; 7];
        assert!(matches!(Vec8I32::loadu_checked(&short1, 0), Err(CoreError::OutOfBounds)));
        assert!(matches!(Vec8I32::loadu_checked(&short7, 0), Err(CoreError::OutOfBounds)));
        assert!(matches!(Vec8I32::loadu_checked(&arr, 1), Err(CoreError::OutOfBounds)));
        assert!(matches!(Vec8I32::loadu_checked(&arr, usize::MAX), Err(CoreError::OutOfBounds)));

        let mut buf = [0x1111_1111i32; 16];
        {
            let (head, canary) = buf.split_at_mut(1);
            assert_eq!(
                Vec8I32::storeu_checked(head, 0, Vec8I32::splat(0x4141_4141)),
                Err(CoreError::OutOfBounds)
            );
            assert_eq!(head, &[0x1111_1111i32]);
            assert_eq!(canary, &[0x1111_1111i32; 15]);
        }
        assert_eq!(
            Vec8I32::storeu_checked(&mut buf, 9, v),
            Err(CoreError::OutOfBounds)
        );
        assert_eq!(
            Vec8I32::storeu_checked(&mut buf, usize::MAX, v),
            Err(CoreError::OutOfBounds)
        );
        assert_eq!(buf, [0x1111_1111i32; 16]);

        // Valid checked load & store at offset 8
        assert_eq!(Vec8I32::storeu_checked(&mut buf, 8, v), Ok(()));
        let loaded = Vec8I32::loadu_checked(&buf, 8).unwrap();
        let mut out = [0i32; 8];
        Vec8I32::store_array(&mut out, loaded);
        assert_eq!(out, arr);
        assert_eq!(&buf[..8], &[0x1111_1111i32; 8]);
    }
}

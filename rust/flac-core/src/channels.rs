//! Channel decorrelation (`INDEPENDENT`, `LEFT_SIDE`, `RIGHT_SIDE`, `MID_SIDE`)
//! and wasted-bits shifting primitives for 4..=32 bps (including 33-bit stereo side) (F17, Q1/Q2).
//!
//! Pure safe `#![no_std]` Rust with 0-gap Verus machine-checked proofs.

#![allow(clippy::manual_range_contains)]

use crate::CoreError;

#[cfg(verus_only)]
use crate::bitmath::{lemma_pow2_mono, lemma_pow2_positive, lemma_u64_shl1_is_pow2, pow2};
#[cfg(verus_only)]
use vstd::prelude::*;
#[cfg(not(verus_only))]
#[allow(unused_imports)]
use crate::{proof, proof_decl, proof_with, verus};

/// Canonical FLAC frame channel assignment (RFC 9639 §9.1.1 / `format.h`).
///
/// Re-exported in [`crate::format`] as the single source of truth across `flac-core`.
#[cfg_attr(verus_only, verus_verify)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ChannelAssignment {
    /// `1..=8` independent channels (frame header codes `0..=7`).
    Independent(u8),
    /// 2 channels: channel 0 = Left, channel 1 = Side (`L - R`) (frame header code `8`).
    LeftSide,
    /// 2 channels: channel 0 = Side (`L - R`), channel 1 = Right (frame header code `9`).
    RightSide,
    /// 2 channels: channel 0 = Mid (`(L + R) >> 1`), channel 1 = Side (`L - R`) (frame header code `10`).
    MidSide,
}

#[cfg_attr(verus_only, verus_verify)]
impl ChannelAssignment {
    /// Returns the number of channels implied by this channel assignment.
    #[cfg_attr(verus_only, verus_spec(c =>
        ensures
            match self {
                ChannelAssignment::Independent(n) => c == n,
                ChannelAssignment::LeftSide
                | ChannelAssignment::RightSide
                | ChannelAssignment::MidSide => c == 2u8,
            },
    ))]
    #[inline(always)]
    pub const fn channels(self) -> u8 {
        match self {
            Self::Independent(n) => n,
            Self::LeftSide | Self::RightSide | Self::MidSide => 2,
        }
    }

    /// Returns `true` if `channel` carries the extra-bit side difference (`L - R`).
    #[cfg_attr(verus_only, verus_spec(is_side =>
        ensures
            is_side == self.is_side_channel_spec(channel as int),
    ))]
    #[inline(always)]
    pub const fn is_side_channel(self, channel: usize) -> bool {
        match self {
            Self::Independent(_) => false,
            Self::LeftSide | Self::MidSide => channel == 1,
            Self::RightSide => channel == 0,
        }
    }

    /// Returns the subframe bits-per-sample for `channel` given `frame_bps` (`4..=32`).
    ///
    /// Side channels add 1 bit (up to 33 bits for 32-bit stereo streams), saturating at `u8::MAX`
    /// so unverified callers passing `255` never panic or wrap.
    #[cfg_attr(verus_only, verus_spec(bps =>
        ensures
            frame_bps < u8::MAX && self.is_side_channel_spec(channel as int) ==> bps as int == frame_bps as int + 1,
            frame_bps == u8::MAX ==> bps == u8::MAX,
            !self.is_side_channel_spec(channel as int) ==> bps == frame_bps,
            frame_bps <= 32u8 ==> (
                (if self.is_side_channel_spec(channel as int) { bps == (frame_bps + 1) as u8 } else { bps == frame_bps })
                && bps <= 33u8
            ),
    ))]
    #[inline(always)]
    pub const fn subframe_bps(self, frame_bps: u8, channel: usize) -> u8 {
        if self.is_side_channel(channel) {
            if frame_bps < u8::MAX {
                frame_bps + 1
            } else {
                u8::MAX
            }
        } else {
            frame_bps
        }
    }

    /// Decodes a 4-bit frame header channel assignment code (`0..=10` valid, `>= 11` reserved).
    #[cfg_attr(verus_only, verus_spec(res =>
        ensures
            code <= 7u8 ==> res == Ok::<ChannelAssignment, CoreError>(ChannelAssignment::Independent((code + 1) as u8)),
            code == 8u8 ==> res == Ok::<ChannelAssignment, CoreError>(ChannelAssignment::LeftSide),
            code == 9u8 ==> res == Ok::<ChannelAssignment, CoreError>(ChannelAssignment::RightSide),
            code == 10u8 ==> res == Ok::<ChannelAssignment, CoreError>(ChannelAssignment::MidSide),
            code >= 11u8 ==> res == Err::<ChannelAssignment, CoreError>(CoreError::ReservedField),
    ))]
    #[inline(always)]
    pub const fn from_frame_header_code(code: u8) -> Result<Self, CoreError> {
        match code {
            0..=7 => Ok(Self::Independent(code + 1)),
            8 => Ok(Self::LeftSide),
            9 => Ok(Self::RightSide),
            10 => Ok(Self::MidSide),
            _ => Err(CoreError::ReservedField),
        }
    }

    /// Encodes this channel assignment into its 4-bit frame header code (`0..=10`).
    #[cfg_attr(verus_only, verus_spec(res =>
        ensures
            match self {
                ChannelAssignment::Independent(n) =>
                    if 1 <= n && n <= 8 {
                        res == Ok::<u8, CoreError>((n - 1) as u8)
                    } else {
                        res == Err::<u8, CoreError>(CoreError::BadHeader)
                    },
                ChannelAssignment::LeftSide => res == Ok::<u8, CoreError>(8u8),
                ChannelAssignment::RightSide => res == Ok::<u8, CoreError>(9u8),
                ChannelAssignment::MidSide => res == Ok::<u8, CoreError>(10u8),
            },
    ))]
    #[inline(always)]
    pub const fn to_frame_header_code(self) -> Result<u8, CoreError> {
        match self {
            Self::Independent(n) => {
                if n >= 1 && n <= 8 {
                    Ok(n - 1)
                } else {
                    Err(CoreError::BadHeader)
                }
            }
            Self::LeftSide => Ok(8),
            Self::RightSide => Ok(9),
            Self::MidSide => Ok(10),
        }
    }
}

verus! {

impl ChannelAssignment {
    pub open spec fn channels_spec(self) -> u8 {
        match self {
            ChannelAssignment::Independent(n) => n,
            ChannelAssignment::LeftSide
            | ChannelAssignment::RightSide
            | ChannelAssignment::MidSide => 2u8,
        }
    }

    pub open spec fn is_side_channel_spec(self, channel: int) -> bool {
        (self == ChannelAssignment::LeftSide && channel == 1)
        || (self == ChannelAssignment::RightSide && channel == 0)
        || (self == ChannelAssignment::MidSide && channel == 1)
    }
}

// =========================================================================
// Mathematical Specifications & Lemmas for Stereo Decorrelation
// =========================================================================

/// Exact mathematical specification of FLAC stereo channel decorrelation.
///
/// Note: in Verus `int`, `x / 2` is floor division (matching arithmetic `>> 1`).
pub open spec fn stereo_encode_spec(mode: ChannelAssignment, l: int, r: int) -> (int, int) {
    match mode {
        ChannelAssignment::Independent(_) => (l, r),
        ChannelAssignment::LeftSide => (l, l - r),
        ChannelAssignment::RightSide => (l - r, r),
        ChannelAssignment::MidSide => ((l + r) / 2, l - r),
    }
}

/// Exact mathematical specification of FLAC stereo channel restoration.
///
/// Note: in Verus `int`, `x % 2` is in `{0, 1}` (matching `x & 1` in two's complement).
pub open spec fn stereo_decode_spec(mode: ChannelAssignment, c0: int, c1: int) -> (int, int) {
    match mode {
        ChannelAssignment::Independent(_) => (c0, c1),
        ChannelAssignment::LeftSide => (c0, c0 - c1),
        ChannelAssignment::RightSide => (c1 + c0, c1),
        ChannelAssignment::MidSide => {
            let mid_shifted = 2 * c0 + (c1 % 2);
            ((mid_shifted + c1) / 2, (mid_shifted - c1) / 2)
        }
    }
}

/// Safe `i64` sample envelope for stereo decorrelation/restoration (`|x| <= 2^60`).
/// Covers all FLAC 4..=32 bps signals and 33-bit stereo side channels with 2^27x headroom.
pub open spec fn stereo_i64_in_range(x: i64) -> bool {
    -1_152_921_504_606_846_976i64 <= x && x <= 1_152_921_504_606_846_976i64
}

/// Proves exact mathematical bijectivity: `decode(encode(l, r)) == (l, r)` for all integers.
pub proof fn lemma_stereo_encode_decode_int(mode: ChannelAssignment, l: int, r: int)
    ensures
        stereo_decode_spec(mode, stereo_encode_spec(mode, l, r).0, stereo_encode_spec(mode, l, r).1)
            == (l, r),
{
    match mode {
        ChannelAssignment::Independent(_) => {}
        ChannelAssignment::LeftSide => {}
        ChannelAssignment::RightSide => {}
        ChannelAssignment::MidSide => {
            let m = (l + r) / 2;
            let s = l - r;
            // (l + r) and (l - r) have identical parity: (l + r) - (l - r) = 2 * r.
            assert((l + r) % 2 == s % 2) by (nonlinear_arith)
                requires s == l - r;
            assert(2 * m + (s % 2) == l + r) by (nonlinear_arith)
                requires m == (l + r) / 2, (l + r) % 2 == s % 2;
        }
    }
}

/// Proves reverse mathematical bijectivity: `encode(decode(c0, c1)) == (c0, c1)` for all integers.
pub proof fn lemma_stereo_decode_encode_int(mode: ChannelAssignment, c0: int, c1: int)
    ensures
        stereo_encode_spec(mode, stereo_decode_spec(mode, c0, c1).0, stereo_decode_spec(mode, c0, c1).1)
            == (c0, c1),
{
    match mode {
        ChannelAssignment::Independent(_) => {}
        ChannelAssignment::LeftSide => {}
        ChannelAssignment::RightSide => {}
        ChannelAssignment::MidSide => {
            let ms = 2 * c0 + (c1 % 2);
            assert((ms + c1) % 2 == 0 && (ms - c1) % 2 == 0) by (nonlinear_arith)
                requires ms == 2 * c0 + (c1 % 2);
            let l = (ms + c1) / 2;
            let r = (ms - c1) / 2;
            assert(l + r == ms && l - r == c1) by (nonlinear_arith)
                requires
                    ms == 2 * c0 + (c1 % 2),
                    (ms + c1) % 2 == 0,
                    (ms - c1) % 2 == 0,
                    l == (ms + c1) / 2,
                    r == (ms - c1) / 2;
            assert(ms / 2 == c0) by (nonlinear_arith)
                requires ms == 2 * c0 + (c1 % 2), 0 <= c1 % 2 < 2;
        }
    }
}

/// Proves `(x >> 1i64) as int == (x as int) / 2` and `(x & 1i64) as int == (x as int) % 2` for all `i64`.
pub proof fn lemma_i64_shr1_and_lsb(x: i64)
    ensures
        (x >> 1i64) as int == (x as int) / 2,
        (x & 1i64) as int == (x as int) % 2,
{
    assert(add(x >> 1i64, x >> 1i64) <= x && x <= add(add(x >> 1i64, x >> 1i64), 1i64))
        by (bit_vector);
    assert(sub(x, add(x >> 1i64, x >> 1i64)) == (x & 1i64)) by (bit_vector);
    assert(0i64 <= (x & 1i64) && (x & 1i64) <= 1i64) by (bit_vector);
    let q: i64 = x >> 1i64;
    assert(i64::MIN / 2 <= q && q <= i64::MAX / 2) by (bit_vector)
        requires q == (x >> 1i64);
    assert(add(q, q) as int == 2 * (q as int));
    assert(add(add(q, q), 1i64) as int == 2 * (q as int) + 1);
    let rem: i64 = x & 1i64;
    assert((x as int) == 2 * (q as int) + (rem as int));
    assert(0 <= rem as int && (rem as int) < 2);
}

/// Proves `((m << 1i64) | (s & 1i64)) as int == 2 * (m as int) + ((s as int) % 2)`
/// when `|m| <= 2^61`.
pub proof fn lemma_mid_shifted_bitvec_i64(m: i64, s: i64)
    requires
        -2_305_843_009_213_693_952i64 <= m && m <= 2_305_843_009_213_693_952i64,
    ensures
        ((m << 1i64) | (s & 1i64)) as int == 2 * (m as int) + ((s as int) % 2),
{
    lemma_i64_shr1_and_lsb(s);
    assert(
        (-2_305_843_009_213_693_952i64 <= m && m <= 2_305_843_009_213_693_952i64)
        ==> ((m << 1i64) | (s & 1i64)) == add(add(m, m), s & 1i64)
    ) by (bit_vector);
    let lsb: i64 = s & 1i64;
    assert(0i64 <= lsb && lsb <= 1i64) by (bit_vector)
        requires lsb == (s & 1i64);
    assert(add(m, m) as int == 2 * (m as int));
    assert(add(add(m, m), lsb) as int == 2 * (m as int) + (lsb as int));
}

/// Proves exact range preservation & overflow-freedom across ALL `4 <= bps <= 32`:
/// - For `4 <= bps <= 31`: encoded channels and all decode intermediates fit in `[i32::MIN, i32::MAX]`.
/// - For `4 <= bps <= 32`: encoded channels fit in `i64` (mid/left/right in `bps` signed bits,
///   side in `bps + 1` signed bits <= 33 bits) and all values stay strictly inside `stereo_i64_in_range`.
pub proof fn lemma_stereo_range_4_to_32(mode: ChannelAssignment, bps: u32, l: int, r: int)
    requires
        4 <= bps && bps <= 32,
        -(pow2((bps - 1) as nat) as int) <= l && l < (pow2((bps - 1) as nat) as int),
        -(pow2((bps - 1) as nat) as int) <= r && r < (pow2((bps - 1) as nat) as int),
    ensures
        ({
            let (c0, c1) = stereo_encode_spec(mode, l, r);
            let h = pow2((bps - 1) as nat) as int;
            let h_side = pow2(bps as nat) as int;
            (if mode.is_side_channel_spec(0) { -h_side < c0 && c0 < h_side } else { -h <= c0 && c0 < h })
            && (if mode.is_side_channel_spec(1) { -h_side < c1 && c1 < h_side } else { -h <= c1 && c1 < h })
            && (bps <= 31 ==> (i32::MIN as int <= c0 && c0 <= i32::MAX as int
                && i32::MIN as int <= c1 && c1 <= i32::MAX as int))
            && (-1_152_921_504_606_846_976int <= c0 && c0 <= 1_152_921_504_606_846_976int
                && -1_152_921_504_606_846_976int <= c1 && c1 <= 1_152_921_504_606_846_976int)
        }),
{
    let h = pow2((bps - 1) as nat) as int;
    let h_side = pow2(bps as nat) as int;
    lemma_pow2_positive((bps - 1) as nat);
    assert(h_side == 2 * h);
    lemma_pow2_mono(bps as nat, 32nat);
    lemma_u64_shl1_is_pow2(32u32);
    assert((1u64 << 32u64) == 4_294_967_296u64) by (bit_vector);
    if bps <= 31 {
        lemma_pow2_mono(bps as nat, 31nat);
        lemma_u64_shl1_is_pow2(31u32);
        assert((1u64 << 31u64) == 2_147_483_648u64) by (bit_vector);
    }
    match mode {
        ChannelAssignment::Independent(_) => {}
        ChannelAssignment::LeftSide => {}
        ChannelAssignment::RightSide => {}
        ChannelAssignment::MidSide => {
            assert(-h <= (l + r) / 2 && (l + r) / 2 < h) by (nonlinear_arith)
                requires -h <= l && l < h, -h <= r && r < h, h >= 1;
        }
    }
}

// =========================================================================
// Mathematical Specifications & Lemmas for Wasted Bits
// =========================================================================

/// True iff `k < 32` low bits of `v` are all zero (so arithmetic `>> k` followed by `<< k` is lossless).
pub open spec fn has_wasted_bits_i32(v: i32, k: u32) -> bool {
    k < 32u32 && ((((v >> k) as u32) << k) as i32) == v
}

/// True iff `k < 64` low bits of `v` are all zero.
pub open spec fn has_wasted_bits_i64(v: i64, k: u32) -> bool {
    k < 64u32 && ((((v >> (k as u64)) as u64) << (k as u64)) as i64) == v
}

/// Transfers trailing-zero count of bitwise OR accumulator `acc` to any member sample `v` (`i32`).
pub proof fn lemma_wasted_bits_transfer_i32(v: i32, acc: u32, k: u32)
    requires
        ((v as u32) & !acc) == 0u32,
        k < 32u32,
        ((acc >> k) << k) == acc,
    ensures
        has_wasted_bits_i32(v, k),
{
    assert(
        (((v as u32) & !acc) == 0u32 && k < 32u32 && ((acc >> k) << k) == acc)
        ==> ((((v >> k) as u32) << k) as i32) == v
    ) by (bit_vector);
}

/// Transfers trailing-zero count of bitwise OR accumulator `acc` to any member sample `v` (`i64`).
pub proof fn lemma_wasted_bits_transfer_i64(v: i64, acc: u64, k: u32)
    requires
        ((v as u64) & !acc) == 0u64,
        k < 64u32,
        ((acc >> (k as u64)) << (k as u64)) == acc,
    ensures
        has_wasted_bits_i64(v, k),
{
    let k64: u64 = k as u64;
    assert(
        (((v as u64) & !acc) == 0u64 && k64 < 64u64 && ((acc >> k64) << k64) == acc)
        ==> ((((v >> k64) as u64) << k64) as i64) == v
    ) by (bit_vector);
}

/// Proves that for any non-zero `bps`-bit signed `i64` (`1 <= bps <= 33`),
/// its trailing-zero count `k` satisfies `k < bps` (guaranteed by FLAC wasted-bits framing).
pub proof fn lemma_wasted_bits_lt_bps_i64(v: i64, bps: u32, k: u32)
    requires
        1 <= bps && bps <= 33,
        v != 0i64,
        -(pow2((bps - 1) as nat) as int) <= v as int && (v as int) < (pow2((bps - 1) as nat) as int),
        k < 64u32,
        has_wasted_bits_i64(v, k),
    ensures
        k < bps,
{
    lemma_u64_shl1_is_pow2((bps - 1) as u32);
    let b64: u64 = bps as u64;
    let k64: u64 = k as u64;
    let hu: u64 = 1u64 << ((bps - 1) as u64);
    assert(1u64 <= b64 && b64 <= 33u64 && hu == (1u64 << sub(b64, 1u64)) ==> hu <= 4_294_967_296u64)
        by (bit_vector);
    let h: i64 = hu as i64;
    assert(sub(0i64, h) as int == -(h as int)) by {
        assert(0i64 <= h && h <= 4_294_967_296i64);
        assert((0i64 <= h && h <= 4_294_967_296i64) ==> add(sub(0i64, h), h) == 0i64) by (bit_vector);
        assert((0i64 <= h && h <= 4_294_967_296i64) ==> sub(0i64, h) <= 0i64 && sub(0i64, h) >= -4_294_967_296i64)
            by (bit_vector);
    };
    assert(
        (1u64 <= b64 && b64 <= 33u64 && k64 < 64u64 && k64 >= b64
            && h == ((1u64 << sub(b64, 1u64)) as i64)
            && sub(0i64, h) <= v && v < h
            && ((((v >> k64) as u64) << k64) as i64) == v)
        ==> v == 0i64
    ) by (bit_vector);
}

/// Proves `unapply_wasted_bits_i32_to_i64` inverts `apply_wasted_bits_i64` when the shifted
/// sample fits in `i32` (exact upstream `stream_decoder.c:3035-3044` 33-bit side path).
pub proof fn lemma_wasted_bits_i32_to_i64_roundtrip(v: i64, k: u32)
    requires
        has_wasted_bits_i64(v, k),
        i32::MIN as int <= (v >> (k as u64)) as int && (v >> (k as u64)) as int <= i32::MAX as int,
    ensures
        ((((((v >> (k as u64)) as i32) as i64) as u64) << (k as u64)) as i64) == v,
{
    let shifted_i64: i64 = v >> (k as u64);
    let shifted_i32: i32 = shifted_i64 as i32;
    assert((shifted_i32 as i64) == shifted_i64);
}

} // verus!

// =========================================================================
// Executable Stereo Channel Decorrelation & Restoration (4..=32 bps)
// =========================================================================

/// Encodes stereo `(left, right)` channels into `(ch0, ch1)` using `mode` (`i32` path, `4..=31` bps).
///
/// Atomic on `Err`: if slice lengths mismatch (`OutOfBounds`) or any encoded value falls outside
/// `[i32::MIN, i32::MAX]` (`Overflow`), `ch0` and `ch1` are left completely unmodified.
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        final(ch0)@.len() == old(ch0)@.len(),
        final(ch1)@.len() == old(ch1)@.len(),
        res.is_err() ==> (final(ch0)@ =~= old(ch0)@ && final(ch1)@ =~= old(ch1)@),
        res.is_ok() ==> (
            left@.len() == right@.len()
            && left@.len() == final(ch0)@.len()
            && left@.len() == final(ch1)@.len()
            && forall|i: int| 0 <= i < left@.len() ==> (
                final(ch0)@[i] as int == stereo_encode_spec(mode, left@[i] as int, right@[i] as int).0
                && final(ch1)@[i] as int == stereo_encode_spec(mode, left@[i] as int, right@[i] as int).1
            )
        ),
        (left@.len() == right@.len()
            && left@.len() == old(ch0)@.len()
            && left@.len() == old(ch1)@.len()
            && forall|i: int| 0 <= i < left@.len() ==> (
                i32::MIN as int <= stereo_encode_spec(mode, left@[i] as int, right@[i] as int).0
                && stereo_encode_spec(mode, left@[i] as int, right@[i] as int).0 <= i32::MAX as int
                && i32::MIN as int <= stereo_encode_spec(mode, left@[i] as int, right@[i] as int).1
                && stereo_encode_spec(mode, left@[i] as int, right@[i] as int).1 <= i32::MAX as int
            )) ==> res.is_ok(),
))]
pub fn encode_stereo_i32(
    mode: ChannelAssignment,
    left: &[i32],
    right: &[i32],
    ch0: &mut [i32],
    ch1: &mut [i32],
) -> Result<(), CoreError> {
    let n = left.len();
    if right.len() != n || ch0.len() != n || ch1.len() != n {
        return Err(CoreError::OutOfBounds);
    }

    // Pass 1: validate overflow-freedom before mutating output slices (full atomicity on Err).
    let mut k: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= k <= n,
            n == left@.len(),
            n == right@.len(),
            n == ch0@.len(),
            n == ch1@.len(),
            ch0@ =~= old(ch0)@,
            ch1@ =~= old(ch1)@,
            forall|j: int| 0 <= j < k ==> (
                i32::MIN as int <= stereo_encode_spec(mode, left@[j] as int, right@[j] as int).0
                && stereo_encode_spec(mode, left@[j] as int, right@[j] as int).0 <= i32::MAX as int
                && i32::MIN as int <= stereo_encode_spec(mode, left@[j] as int, right@[j] as int).1
                && stereo_encode_spec(mode, left@[j] as int, right@[j] as int).1 <= i32::MAX as int
            ),
        decreases n - k,
    ))]
    while k < n {
        let l = left[k] as i64;
        let r = right[k] as i64;
        let (o0, o1): (i64, i64) = match mode {
            ChannelAssignment::Independent(_) => (l, r),
            ChannelAssignment::LeftSide => (l, l - r),
            ChannelAssignment::RightSide => (l - r, r),
            ChannelAssignment::MidSide => {
                let sum = l + r;
                proof! { lemma_i64_shr1_and_lsb(sum); }
                (sum >> 1, l - r)
            }
        };
        if o0 < i32::MIN as i64
            || o0 > i32::MAX as i64
            || o1 < i32::MIN as i64
            || o1 > i32::MAX as i64
        {
            return Err(CoreError::Overflow);
        }
        k += 1;
    }

    // Pass 2: write exact encoded samples.
    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= i <= n,
            n == left@.len(),
            n == right@.len(),
            n == ch0@.len(),
            n == ch1@.len(),
            forall|j: int| 0 <= j < n ==> (
                i32::MIN as int <= stereo_encode_spec(mode, left@[j] as int, right@[j] as int).0
                && stereo_encode_spec(mode, left@[j] as int, right@[j] as int).0 <= i32::MAX as int
                && i32::MIN as int <= stereo_encode_spec(mode, left@[j] as int, right@[j] as int).1
                && stereo_encode_spec(mode, left@[j] as int, right@[j] as int).1 <= i32::MAX as int
            ),
            forall|j: int| 0 <= j < i ==> (
                ch0@[j] as int == stereo_encode_spec(mode, left@[j] as int, right@[j] as int).0
                && ch1@[j] as int == stereo_encode_spec(mode, left@[j] as int, right@[j] as int).1
            ),
        decreases n - i,
    ))]
    while i < n {
        let l = left[i] as i64;
        let r = right[i] as i64;
        let (o0, o1): (i64, i64) = match mode {
            ChannelAssignment::Independent(_) => (l, r),
            ChannelAssignment::LeftSide => (l, l - r),
            ChannelAssignment::RightSide => (l - r, r),
            ChannelAssignment::MidSide => {
                let sum = l + r;
                proof! { lemma_i64_shr1_and_lsb(sum); }
                (sum >> 1, l - r)
            }
        };
        ch0[i] = o0 as i32;
        ch1[i] = o1 as i32;
        i += 1;
    }
    Ok(())
}

/// Decodes stereo `(ch0, ch1)` channels in place back to `(left, right)` (`i32` path, `4..=31` bps).
///
/// Atomic on `Err`: if slice lengths mismatch (`OutOfBounds`) or any decoded sample falls outside
/// `[i32::MIN, i32::MAX]` (`Overflow`), `ch0` and `ch1` are left completely unmodified.
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        final(ch0)@.len() == old(ch0)@.len(),
        final(ch1)@.len() == old(ch1)@.len(),
        res.is_err() ==> (final(ch0)@ =~= old(ch0)@ && final(ch1)@ =~= old(ch1)@),
        res.is_ok() ==> (
            old(ch0)@.len() == old(ch1)@.len()
            && forall|i: int| 0 <= i < old(ch0)@.len() ==> (
                final(ch0)@[i] as int == stereo_decode_spec(mode, old(ch0)@[i] as int, old(ch1)@[i] as int).0
                && final(ch1)@[i] as int == stereo_decode_spec(mode, old(ch0)@[i] as int, old(ch1)@[i] as int).1
            )
        ),
        (old(ch0)@.len() == old(ch1)@.len()
            && forall|i: int| 0 <= i < old(ch0)@.len() ==> (
                i32::MIN as int <= stereo_decode_spec(mode, old(ch0)@[i] as int, old(ch1)@[i] as int).0
                && stereo_decode_spec(mode, old(ch0)@[i] as int, old(ch1)@[i] as int).0 <= i32::MAX as int
                && i32::MIN as int <= stereo_decode_spec(mode, old(ch0)@[i] as int, old(ch1)@[i] as int).1
                && stereo_decode_spec(mode, old(ch0)@[i] as int, old(ch1)@[i] as int).1 <= i32::MAX as int
            )) ==> res.is_ok(),
))]
pub fn decode_stereo_i32(
    mode: ChannelAssignment,
    ch0: &mut [i32],
    ch1: &mut [i32],
) -> Result<(), CoreError> {
    let n = ch0.len();
    if ch1.len() != n {
        return Err(CoreError::OutOfBounds);
    }
    if matches!(mode, ChannelAssignment::Independent(_)) {
        return Ok(());
    }

    // Pass 1: validate decoded values fit in i32 before mutating in place.
    let mut k: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= k <= n,
            n == ch0@.len(),
            n == ch1@.len(),
            ch0@ =~= old(ch0)@,
            ch1@ =~= old(ch1)@,
            forall|j: int| 0 <= j < k ==> (
                i32::MIN as int <= stereo_decode_spec(mode, old(ch0)@[j] as int, old(ch1)@[j] as int).0
                && stereo_decode_spec(mode, old(ch0)@[j] as int, old(ch1)@[j] as int).0 <= i32::MAX as int
                && i32::MIN as int <= stereo_decode_spec(mode, old(ch0)@[j] as int, old(ch1)@[j] as int).1
                && stereo_decode_spec(mode, old(ch0)@[j] as int, old(ch1)@[j] as int).1 <= i32::MAX as int
            ),
        decreases n - k,
    ))]
    while k < n {
        let a = ch0[k] as i64;
        let b = ch1[k] as i64;
        let (l, r): (i64, i64) = match mode {
            ChannelAssignment::Independent(_) => (a, b),
            ChannelAssignment::LeftSide => (a, a - b),
            ChannelAssignment::RightSide => (b + a, b),
            ChannelAssignment::MidSide => {
                let mid_shifted = (a << 1) | (b & 1);
                proof! {
                    lemma_mid_shifted_bitvec_i64(a, b);
                }
                let sum_l = mid_shifted + b;
                let sum_r = mid_shifted - b;
                proof! {
                    lemma_i64_shr1_and_lsb(sum_l);
                    lemma_i64_shr1_and_lsb(sum_r);
                }
                (sum_l >> 1, sum_r >> 1)
            }
        };
        if l < i32::MIN as i64
            || l > i32::MAX as i64
            || r < i32::MIN as i64
            || r > i32::MAX as i64
        {
            return Err(CoreError::Overflow);
        }
        k += 1;
    }

    // Pass 2: in-place decode.
    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= i <= n,
            n == ch0@.len(),
            n == ch1@.len(),
            forall|j: int| 0 <= j < n ==> (
                i32::MIN as int <= stereo_decode_spec(mode, old(ch0)@[j] as int, old(ch1)@[j] as int).0
                && stereo_decode_spec(mode, old(ch0)@[j] as int, old(ch1)@[j] as int).0 <= i32::MAX as int
                && i32::MIN as int <= stereo_decode_spec(mode, old(ch0)@[j] as int, old(ch1)@[j] as int).1
                && stereo_decode_spec(mode, old(ch0)@[j] as int, old(ch1)@[j] as int).1 <= i32::MAX as int
            ),
            forall|j: int| i <= j < n ==> (ch0@[j] == old(ch0)@[j] && ch1@[j] == old(ch1)@[j]),
            forall|j: int| 0 <= j < i ==> (
                ch0@[j] as int == stereo_decode_spec(mode, old(ch0)@[j] as int, old(ch1)@[j] as int).0
                && ch1@[j] as int == stereo_decode_spec(mode, old(ch0)@[j] as int, old(ch1)@[j] as int).1
            ),
        decreases n - i,
    ))]
    while i < n {
        let a = ch0[i] as i64;
        let b = ch1[i] as i64;
        let (l, r): (i64, i64) = match mode {
            ChannelAssignment::Independent(_) => (a, b),
            ChannelAssignment::LeftSide => (a, a - b),
            ChannelAssignment::RightSide => (b + a, b),
            ChannelAssignment::MidSide => {
                let mid_shifted = (a << 1) | (b & 1);
                proof! {
                    lemma_mid_shifted_bitvec_i64(a, b);
                }
                let sum_l = mid_shifted + b;
                let sum_r = mid_shifted - b;
                proof! {
                    lemma_i64_shr1_and_lsb(sum_l);
                    lemma_i64_shr1_and_lsb(sum_r);
                }
                (sum_l >> 1, sum_r >> 1)
            }
        };
        ch0[i] = l as i32;
        ch1[i] = r as i32;
        i += 1;
    }
    Ok(())
}

/// Safe `i64` range bound (`2^60`) used by `encode_stereo_i64` / `decode_stereo_i64`.
#[cfg_attr(verus_only, verus_verify)]
const STEREO_I64_LIMIT: i64 = 1_152_921_504_606_846_976; // 1i64 << 60

/// Encodes stereo `(left, right)` channels into `(ch0, ch1)` using `mode` (`i64` path, `4..=32` bps
/// including 33-bit side channels).
///
/// Atomic on `Err`: validates slice lengths (`OutOfBounds`) and input envelope `|x| <= 2^60`
/// (`Overflow`) before mutating `ch0`/`ch1`.
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        final(ch0)@.len() == old(ch0)@.len(),
        final(ch1)@.len() == old(ch1)@.len(),
        res.is_err() ==> (final(ch0)@ =~= old(ch0)@ && final(ch1)@ =~= old(ch1)@),
        res.is_ok() ==> (
            left@.len() == right@.len()
            && left@.len() == final(ch0)@.len()
            && left@.len() == final(ch1)@.len()
            && forall|i: int| 0 <= i < left@.len() ==> (
                final(ch0)@[i] as int == stereo_encode_spec(mode, left@[i] as int, right@[i] as int).0
                && final(ch1)@[i] as int == stereo_encode_spec(mode, left@[i] as int, right@[i] as int).1
            )
        ),
        (left@.len() == right@.len()
            && left@.len() == old(ch0)@.len()
            && left@.len() == old(ch1)@.len()
            && forall|i: int| 0 <= i < left@.len() ==> (
                stereo_i64_in_range(left@[i]) && stereo_i64_in_range(right@[i])
            )) ==> res.is_ok(),
))]
pub fn encode_stereo_i64(
    mode: ChannelAssignment,
    left: &[i64],
    right: &[i64],
    ch0: &mut [i64],
    ch1: &mut [i64],
) -> Result<(), CoreError> {
    let n = left.len();
    if right.len() != n || ch0.len() != n || ch1.len() != n {
        return Err(CoreError::OutOfBounds);
    }

    let mut k: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= k <= n,
            n == left@.len(),
            n == right@.len(),
            ch0@ =~= old(ch0)@,
            ch1@ =~= old(ch1)@,
            forall|j: int| 0 <= j < k ==> (stereo_i64_in_range(left@[j]) && stereo_i64_in_range(right@[j])),
        decreases n - k,
    ))]
    while k < n {
        let l = left[k];
        let r = right[k];
        if l < -STEREO_I64_LIMIT
            || l > STEREO_I64_LIMIT
            || r < -STEREO_I64_LIMIT
            || r > STEREO_I64_LIMIT
        {
            return Err(CoreError::Overflow);
        }
        k += 1;
    }

    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= i <= n,
            n == left@.len(),
            n == right@.len(),
            n == ch0@.len(),
            n == ch1@.len(),
            forall|j: int| 0 <= j < n ==> (stereo_i64_in_range(left@[j]) && stereo_i64_in_range(right@[j])),
            forall|j: int| 0 <= j < i ==> (
                ch0@[j] as int == stereo_encode_spec(mode, left@[j] as int, right@[j] as int).0
                && ch1@[j] as int == stereo_encode_spec(mode, left@[j] as int, right@[j] as int).1
            ),
        decreases n - i,
    ))]
    while i < n {
        let l = left[i];
        let r = right[i];
        let (o0, o1): (i64, i64) = match mode {
            ChannelAssignment::Independent(_) => (l, r),
            ChannelAssignment::LeftSide => (l, l - r),
            ChannelAssignment::RightSide => (l - r, r),
            ChannelAssignment::MidSide => {
                let sum = l + r;
                proof! { lemma_i64_shr1_and_lsb(sum); }
                (sum >> 1, l - r)
            }
        };
        ch0[i] = o0;
        ch1[i] = o1;
        i += 1;
    }
    Ok(())
}

/// Decodes stereo `(ch0, ch1)` channels in place back to `(left, right)` (`i64` path, `4..=32` bps
/// including 33-bit side channels).
///
/// Atomic on `Err`: validates slice lengths (`OutOfBounds`) and input envelope `|x| <= 2^60`
/// (`Overflow`) before mutating `ch0`/`ch1`.
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        final(ch0)@.len() == old(ch0)@.len(),
        final(ch1)@.len() == old(ch1)@.len(),
        res.is_err() ==> (final(ch0)@ =~= old(ch0)@ && final(ch1)@ =~= old(ch1)@),
        res.is_ok() ==> (
            old(ch0)@.len() == old(ch1)@.len()
            && forall|i: int| 0 <= i < old(ch0)@.len() ==> (
                final(ch0)@[i] as int == stereo_decode_spec(mode, old(ch0)@[i] as int, old(ch1)@[i] as int).0
                && final(ch1)@[i] as int == stereo_decode_spec(mode, old(ch0)@[i] as int, old(ch1)@[i] as int).1
            )
        ),
        (old(ch0)@.len() == old(ch1)@.len()
            && forall|i: int| 0 <= i < old(ch0)@.len() ==> (
                stereo_i64_in_range(old(ch0)@[i]) && stereo_i64_in_range(old(ch1)@[i])
            )) ==> res.is_ok(),
))]
pub fn decode_stereo_i64(
    mode: ChannelAssignment,
    ch0: &mut [i64],
    ch1: &mut [i64],
) -> Result<(), CoreError> {
    let n = ch0.len();
    if ch1.len() != n {
        return Err(CoreError::OutOfBounds);
    }

    let mut k: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= k <= n,
            n == ch0@.len(),
            n == ch1@.len(),
            ch0@ =~= old(ch0)@,
            ch1@ =~= old(ch1)@,
            forall|j: int| 0 <= j < k ==> (stereo_i64_in_range(old(ch0)@[j]) && stereo_i64_in_range(old(ch1)@[j])),
        decreases n - k,
    ))]
    while k < n {
        let a = ch0[k];
        let b = ch1[k];
        if a < -STEREO_I64_LIMIT
            || a > STEREO_I64_LIMIT
            || b < -STEREO_I64_LIMIT
            || b > STEREO_I64_LIMIT
        {
            return Err(CoreError::Overflow);
        }
        k += 1;
    }

    if matches!(mode, ChannelAssignment::Independent(_)) {
        return Ok(());
    }

    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= i <= n,
            n == ch0@.len(),
            n == ch1@.len(),
            forall|j: int| 0 <= j < n ==> (stereo_i64_in_range(old(ch0)@[j]) && stereo_i64_in_range(old(ch1)@[j])),
            forall|j: int| i <= j < n ==> (ch0@[j] == old(ch0)@[j] && ch1@[j] == old(ch1)@[j]),
            forall|j: int| 0 <= j < i ==> (
                ch0@[j] as int == stereo_decode_spec(mode, old(ch0)@[j] as int, old(ch1)@[j] as int).0
                && ch1@[j] as int == stereo_decode_spec(mode, old(ch0)@[j] as int, old(ch1)@[j] as int).1
            ),
        decreases n - i,
    ))]
    while i < n {
        let a = ch0[i];
        let b = ch1[i];
        let (l, r): (i64, i64) = match mode {
            ChannelAssignment::Independent(_) => (a, b),
            ChannelAssignment::LeftSide => (a, a - b),
            ChannelAssignment::RightSide => (b + a, b),
            ChannelAssignment::MidSide => {
                let mid_shifted = (a << 1) | (b & 1);
                proof! {
                    lemma_mid_shifted_bitvec_i64(a, b);
                }
                let sum_l = mid_shifted + b;
                let sum_r = mid_shifted - b;
                proof! {
                    lemma_i64_shr1_and_lsb(sum_l);
                    lemma_i64_shr1_and_lsb(sum_r);
                }
                (sum_l >> 1, sum_r >> 1)
            }
        };
        ch0[i] = l;
        ch1[i] = r;
        i += 1;
    }
    Ok(())
}

// =========================================================================
// Wasted Bits Detection & Shift / Unshift
// =========================================================================

/// Exact trailing zero count of non-zero `u32` (Verus-verified binary bisection).
#[cfg_attr(verus_only, verus_spec(k =>
    requires x != 0u32,
    ensures
        k < 32u32,
        ((x >> k) << k) == x,
        ((x >> k) & 1u32) == 1u32,
))]
#[inline]
fn ctz_u32(x: u32) -> u32 {
    let mut v = x;
    let mut n: u32 = 0;
    if (v & 0x0000_FFFF) == 0 {
        n += 16;
        v >>= 16;
    }
    if (v & 0x0000_00FF) == 0 {
        n += 8;
        v >>= 8;
    }
    if (v & 0x0000_000F) == 0 {
        n += 4;
        v >>= 4;
    }
    if (v & 0x0000_0003) == 0 {
        n += 2;
        v >>= 2;
    }
    if (v & 0x0000_0001) == 0 {
        n += 1;
    }
    proof! {
        assert(x != 0u32 ==> {
            let v1 = if (x & 0x0000_FFFFu32) == 0u32 { x >> 16u32 } else { x };
            let n1: u32 = if (x & 0x0000_FFFFu32) == 0u32 { 16u32 } else { 0u32 };
            let v2 = if (v1 & 0x0000_00FFu32) == 0u32 { v1 >> 8u32 } else { v1 };
            let n2: u32 = if (v1 & 0x0000_00FFu32) == 0u32 { add(n1, 8u32) } else { n1 };
            let v3 = if (v2 & 0x0000_000Fu32) == 0u32 { v2 >> 4u32 } else { v2 };
            let n3: u32 = if (v2 & 0x0000_000Fu32) == 0u32 { add(n2, 4u32) } else { n2 };
            let v4 = if (v3 & 0x0000_0003u32) == 0u32 { v3 >> 2u32 } else { v3 };
            let n4: u32 = if (v3 & 0x0000_0003u32) == 0u32 { add(n3, 2u32) } else { n3 };
            let nf: u32 = if (v4 & 0x0000_0001u32) == 0u32 { add(n4, 1u32) } else { n4 };
            nf < 32u32 && ((x >> nf) << nf) == x && ((x >> nf) & 1u32) == 1u32
        }) by (bit_vector);
    }
    n
}

/// Exact trailing zero count of non-zero `u64` (Verus-verified binary bisection).
#[cfg_attr(verus_only, verus_spec(k =>
    requires x != 0u64,
    ensures
        k < 64u32,
        ((x >> (k as u64)) << (k as u64)) == x,
        ((x >> (k as u64)) & 1u64) == 1u64,
))]
#[inline]
fn ctz_u64(x: u64) -> u32 {
    let mut v = x;
    let mut n: u32 = 0;
    if (v & 0x0000_0000_FFFF_FFFF) == 0 {
        n += 32;
        v >>= 32;
    }
    if (v & 0x0000_0000_0000_FFFF) == 0 {
        n += 16;
        v >>= 16;
    }
    if (v & 0x0000_0000_0000_00FF) == 0 {
        n += 8;
        v >>= 8;
    }
    if (v & 0x0000_0000_0000_000F) == 0 {
        n += 4;
        v >>= 4;
    }
    if (v & 0x0000_0000_0000_0003) == 0 {
        n += 2;
        v >>= 2;
    }
    if (v & 0x0000_0000_0000_0001) == 0 {
        n += 1;
    }
    proof! {
        assert(x != 0u64 ==> {
            let v0 = if (x & 0x0000_0000_FFFF_FFFFu64) == 0u64 { x >> 32u64 } else { x };
            let n0: u64 = if (x & 0x0000_0000_FFFF_FFFFu64) == 0u64 { 32u64 } else { 0u64 };
            let v1 = if (v0 & 0x0000_0000_0000_FFFFu64) == 0u64 { v0 >> 16u64 } else { v0 };
            let n1: u64 = if (v0 & 0x0000_0000_0000_FFFFu64) == 0u64 { add(n0, 16u64) } else { n0 };
            let v2 = if (v1 & 0x0000_0000_0000_00FFu64) == 0u64 { v1 >> 8u64 } else { v1 };
            let n2: u64 = if (v1 & 0x0000_0000_0000_00FFu64) == 0u64 { add(n1, 8u64) } else { n1 };
            let v3 = if (v2 & 0x0000_0000_0000_000Fu64) == 0u64 { v2 >> 4u64 } else { v2 };
            let n3: u64 = if (v2 & 0x0000_0000_0000_000Fu64) == 0u64 { add(n2, 4u64) } else { n2 };
            let v4 = if (v3 & 0x0000_0000_0000_0003u64) == 0u64 { v3 >> 2u64 } else { v3 };
            let n4: u64 = if (v3 & 0x0000_0000_0000_0003u64) == 0u64 { add(n3, 2u64) } else { n3 };
            let nf: u64 = if (v4 & 0x0000_0000_0000_0001u64) == 0u64 { add(n4, 1u64) } else { n4 };
            nf < 64u64 && ((x >> nf) << nf) == x && ((x >> nf) & 1u64) == 1u64
        }) by (bit_vector);
    }
    n
}

/// Counts trailing zero bits common to every sample in `samples` (`i32`).
///
/// Returns `0` for empty or all-zero blocks (matching `stream_encoder.c:get_wasted_bits_`).
#[cfg_attr(verus_only, verus_spec(k =>
    ensures
        k < 32u32,
        forall|i: int| 0 <= i < samples@.len() ==> has_wasted_bits_i32(samples@[i], k),
))]
pub fn count_wasted_bits_i32(samples: &[i32]) -> u32 {
    let n = samples.len();
    let mut acc: u32 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= i <= n,
            n == samples@.len(),
            forall|j: int| 0 <= j < i ==> ((samples@[j] as u32) & !acc) == 0u32,
        decreases n - i,
    ))]
    while i < n {
        let _prev = acc;
        let cur = samples[i] as u32;
        acc |= cur;
        proof! {
            assert(((cur & !acc) == 0u32)) by (bit_vector)
                requires acc == (_prev | cur);
            assert forall|j: int| 0 <= j < i implies ((samples@[j] as u32) & !acc) == 0u32 by {
                let s = samples@[j] as u32;
                assert(((s & !_prev) == 0u32 && acc == (_prev | cur)) ==> (s & !acc) == 0u32)
                    by (bit_vector);
            };
        }
        if (acc & 1) != 0 {
            proof! {
                assert forall|j: int| 0 <= j < n implies has_wasted_bits_i32(samples@[j], 0u32) by {
                    let v = samples@[j];
                    assert(((((v >> 0u32) as u32) << 0u32) as i32) == v) by (bit_vector);
                };
            }
            return 0;
        }
        i += 1;
    }
    if acc == 0 {
        proof! {
            assert forall|j: int| 0 <= j < n implies has_wasted_bits_i32(samples@[j], 0u32) by {
                let v = samples@[j];
                assert(((((v >> 0u32) as u32) << 0u32) as i32) == v) by (bit_vector);
            };
        }
        return 0;
    }
    let k = ctz_u32(acc);
    proof! {
        assert forall|j: int| 0 <= j < n implies has_wasted_bits_i32(samples@[j], k) by {
            lemma_wasted_bits_transfer_i32(samples@[j], acc, k);
        };
    }
    k
}

/// Counts trailing zero bits common to every sample in `samples` (`i64`).
///
/// Returns `0` for empty or all-zero blocks.
#[cfg_attr(verus_only, verus_spec(k =>
    ensures
        k < 64u32,
        forall|i: int| 0 <= i < samples@.len() ==> has_wasted_bits_i64(samples@[i], k),
))]
pub fn count_wasted_bits_i64(samples: &[i64]) -> u32 {
    let n = samples.len();
    let mut acc: u64 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= i <= n,
            n == samples@.len(),
            forall|j: int| 0 <= j < i ==> ((samples@[j] as u64) & !acc) == 0u64,
        decreases n - i,
    ))]
    while i < n {
        let _prev = acc;
        let cur = samples[i] as u64;
        acc |= cur;
        proof! {
            assert((cur & !acc) == 0u64) by (bit_vector)
                requires acc == (_prev | cur);
            assert forall|j: int| 0 <= j < i implies ((samples@[j] as u64) & !acc) == 0u64 by {
                let s = samples@[j] as u64;
                assert(((s & !_prev) == 0u64 && acc == (_prev | cur)) ==> (s & !acc) == 0u64)
                    by (bit_vector);
            };
        }
        if (acc & 1) != 0 {
            proof! {
                assert forall|j: int| 0 <= j < n implies has_wasted_bits_i64(samples@[j], 0u32) by {
                    let v = samples@[j];
                    assert(((((v >> 0u64) as u64) << 0u64) as i64) == v) by (bit_vector);
                };
            }
            return 0;
        }
        i += 1;
    }
    if acc == 0 {
        proof! {
            assert forall|j: int| 0 <= j < n implies has_wasted_bits_i64(samples@[j], 0u32) by {
                let v = samples@[j];
                assert(((((v >> 0u64) as u64) << 0u64) as i64) == v) by (bit_vector);
            };
        }
        return 0;
    }
    let k = ctz_u64(acc);
    proof! {
        assert forall|j: int| 0 <= j < n implies has_wasted_bits_i64(samples@[j], k) by {
            lemma_wasted_bits_transfer_i64(samples@[j], acc, k);
        };
    }
    k
}

/// Counts trailing zero bits for a 33-bit stereo side channel (`stream_encoder.c:5101-5123`).
///
/// Exact upstream behavior: when all samples are zero (`acc == 0`), returns **`1`** (not `0`),
/// reducing the subframe from 33 bits to 32 bits so it fits in 32-bit `i32`!
#[cfg_attr(verus_only, verus_spec(k =>
    ensures
        k < 64u32,
        forall|i: int| 0 <= i < samples@.len() ==> has_wasted_bits_i64(samples@[i], k),
        (forall|i: int| 0 <= i < samples@.len() ==> samples@[i] == 0i64) ==> k == 1u32,
))]
pub fn count_wasted_bits_side33(samples: &[i64]) -> u32 {
    let n = samples.len();
    let mut acc: u64 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= i <= n,
            n == samples@.len(),
            forall|j: int| 0 <= j < i ==> ((samples@[j] as u64) & !acc) == 0u64,
            acc == 0u64 <==> (forall|j: int| 0 <= j < i ==> samples@[j] == 0i64),
        decreases n - i,
    ))]
    while i < n {
        let _prev = acc;
        let cur = samples[i] as u64;
        acc |= cur;
        proof! {
            assert((cur & !acc) == 0u64) by (bit_vector)
                requires acc == (_prev | cur);
            assert forall|j: int| 0 <= j < i implies ((samples@[j] as u64) & !acc) == 0u64 by {
                let s = samples@[j] as u64;
                assert(((s & !_prev) == 0u64 && acc == (_prev | cur)) ==> (s & !acc) == 0u64)
                    by (bit_vector);
            };
            assert((acc == 0u64) <==> (_prev == 0u64 && cur == 0u64)) by (bit_vector)
                requires acc == (_prev | cur);
            let si: i64 = samples@[i as int];
            assert((si == 0i64) <==> (cur == 0u64)) by (bit_vector)
                requires cur == (si as u64);
        }
        if (acc & 1) != 0 {
            proof! {
                assert((acc & 1u64) != 0u64 ==> acc != 0u64) by (bit_vector);
                assert(!(forall|j: int| 0 <= j < n ==> samples@[j] == 0i64));
                assert forall|j: int| 0 <= j < n implies has_wasted_bits_i64(samples@[j], 0u32) by {
                    let v = samples@[j];
                    assert(((((v >> 0u64) as u64) << 0u64) as i64) == v) by (bit_vector);
                };
            }
            return 0;
        }
        i += 1;
    }
    if acc == 0 {
        proof! {
            assert forall|j: int| 0 <= j < n implies has_wasted_bits_i64(samples@[j], 1u32) by {
                let v = samples@[j];
                assert(((v as u64) & !0u64) == 0u64 ==> v == 0i64) by (bit_vector);
                assert(((((0i64 >> 1u64) as u64) << 1u64) as i64) == 0i64) by (bit_vector);
            };
        }
        return 1;
    }
    let k = ctz_u64(acc);
    proof! {
        assert forall|j: int| 0 <= j < n implies has_wasted_bits_i64(samples@[j], k) by {
            lemma_wasted_bits_transfer_i64(samples@[j], acc, k);
        };
    }
    k
}

/// Arithmetic right-shifts every sample in `samples` by `wasted` (`0..=31`).
/// Atomic on `Err`: `wasted >= 32` returns `Err(CoreError::OutOfBounds)` without modifying `samples`.
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        final(samples)@.len() == old(samples)@.len(),
        res.is_ok() <==> wasted < 32u32,
        res.is_err() ==> (res == Err::<(), CoreError>(CoreError::OutOfBounds) && final(samples)@ =~= old(samples)@),
        res.is_ok() ==> forall|i: int| 0 <= i < old(samples)@.len() ==> final(samples)@[i] == (old(samples)@[i] >> wasted),
))]
pub fn apply_wasted_bits_i32(samples: &mut [i32], wasted: u32) -> Result<(), CoreError> {
    if wasted >= 32 {
        return Err(CoreError::OutOfBounds);
    }
    if wasted == 0 {
        proof! {
            assert forall|i: int| 0 <= i < samples@.len() implies samples@[i] == (samples@[i] >> 0u32) by {
                let v = samples@[i];
                assert((v >> 0u32) == v) by (bit_vector);
            };
        }
        return Ok(());
    }
    let n = samples.len();
    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= i <= n,
            n == samples@.len(),
            n == old(samples)@.len(),
            wasted < 32u32,
            forall|j: int| 0 <= j < i ==> samples@[j] == (old(samples)@[j] >> wasted),
            forall|j: int| i <= j < n ==> samples@[j] == old(samples)@[j],
        decreases n - i,
    ))]
    while i < n {
        samples[i] >>= wasted;
        i += 1;
    }
    Ok(())
}

/// Left-shifts every sample in `samples` by `wasted` (`0..=31`, matching `stream_decoder.c:3031`).
/// Atomic on `Err`: `wasted >= 32` returns `Err(CoreError::OutOfBounds)` without modifying `samples`.
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        final(samples)@.len() == old(samples)@.len(),
        res.is_ok() <==> wasted < 32u32,
        res.is_err() ==> (res == Err::<(), CoreError>(CoreError::OutOfBounds) && final(samples)@ =~= old(samples)@),
        res.is_ok() ==> forall|i: int| 0 <= i < old(samples)@.len() ==>
            final(samples)@[i] == (((old(samples)@[i] as u32) << wasted) as i32),
))]
pub fn unapply_wasted_bits_i32(samples: &mut [i32], wasted: u32) -> Result<(), CoreError> {
    if wasted >= 32 {
        return Err(CoreError::OutOfBounds);
    }
    if wasted == 0 {
        proof! {
            assert forall|i: int| 0 <= i < samples@.len() implies samples@[i] == (((samples@[i] as u32) << 0u32) as i32) by {
                let v = samples@[i];
                assert((((v as u32) << 0u32) as i32) == v) by (bit_vector);
            };
        }
        return Ok(());
    }
    let n = samples.len();
    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= i <= n,
            n == samples@.len(),
            n == old(samples)@.len(),
            wasted < 32u32,
            forall|j: int| 0 <= j < i ==> samples@[j] == (((old(samples)@[j] as u32) << wasted) as i32),
            forall|j: int| i <= j < n ==> samples@[j] == old(samples)@[j],
        decreases n - i,
    ))]
    while i < n {
        samples[i] = ((samples[i] as u32) << wasted) as i32;
        i += 1;
    }
    Ok(())
}

/// Arithmetic right-shifts every sample in `samples` by `wasted` (`0..=63`).
/// Atomic on `Err`: `wasted >= 64` returns `Err(CoreError::OutOfBounds)` without modifying `samples`.
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        final(samples)@.len() == old(samples)@.len(),
        res.is_ok() <==> wasted < 64u32,
        res.is_err() ==> (res == Err::<(), CoreError>(CoreError::OutOfBounds) && final(samples)@ =~= old(samples)@),
        res.is_ok() ==> forall|i: int| 0 <= i < old(samples)@.len() ==>
            final(samples)@[i] == (old(samples)@[i] >> (wasted as u64)),
))]
pub fn apply_wasted_bits_i64(samples: &mut [i64], wasted: u32) -> Result<(), CoreError> {
    if wasted >= 64 {
        return Err(CoreError::OutOfBounds);
    }
    if wasted == 0 {
        proof! {
            assert forall|i: int| 0 <= i < samples@.len() implies samples@[i] == (samples@[i] >> 0u64) by {
                let v = samples@[i];
                assert((v >> 0u64) == v) by (bit_vector);
            };
        }
        return Ok(());
    }
    let w = wasted as u64;
    let n = samples.len();
    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= i <= n,
            n == samples@.len(),
            n == old(samples)@.len(),
            w < 64u64,
            w == wasted as u64,
            forall|j: int| 0 <= j < i ==> samples@[j] == (old(samples)@[j] >> w),
            forall|j: int| i <= j < n ==> samples@[j] == old(samples)@[j],
        decreases n - i,
    ))]
    while i < n {
        samples[i] >>= w;
        i += 1;
    }
    Ok(())
}

/// Left-shifts every sample in `samples` by `wasted` (`0..=63`, matching `stream_decoder.c:3041`).
/// Atomic on `Err`: `wasted >= 64` returns `Err(CoreError::OutOfBounds)` without modifying `samples`.
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        final(samples)@.len() == old(samples)@.len(),
        res.is_ok() <==> wasted < 64u32,
        res.is_err() ==> (res == Err::<(), CoreError>(CoreError::OutOfBounds) && final(samples)@ =~= old(samples)@),
        res.is_ok() ==> forall|i: int| 0 <= i < old(samples)@.len() ==>
            final(samples)@[i] == (((old(samples)@[i] as u64) << (wasted as u64)) as i64),
))]
pub fn unapply_wasted_bits_i64(samples: &mut [i64], wasted: u32) -> Result<(), CoreError> {
    if wasted >= 64 {
        return Err(CoreError::OutOfBounds);
    }
    if wasted == 0 {
        proof! {
            assert forall|i: int| 0 <= i < samples@.len() implies samples@[i] == (((samples@[i] as u64) << 0u64) as i64) by {
                let v = samples@[i];
                assert((((v as u64) << 0u64) as i64) == v) by (bit_vector);
            };
        }
        return Ok(());
    }
    let w = wasted as u64;
    let n = samples.len();
    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= i <= n,
            n == samples@.len(),
            n == old(samples)@.len(),
            w < 64u64,
            w == wasted as u64,
            forall|j: int| 0 <= j < i ==> samples@[j] == (((old(samples)@[j] as u64) << w) as i64),
            forall|j: int| i <= j < n ==> samples@[j] == old(samples)@[j],
        decreases n - i,
    ))]
    while i < n {
        samples[i] = ((samples[i] as u64) << w) as i64;
        i += 1;
    }
    Ok(())
}

/// Sign-extends each `i32` sample to `i64` and left-shifts by `wasted` (`0..=63`) into `dst`.
///
/// Exact match to upstream `stream_decoder.c:3035-3044` when `subframe_bps <= 32` and
/// `subframe_bps + wasted == 33` (promoting a decoded 32-bit subframe into a 33-bit side buffer).
/// Atomic on `Err`.
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        final(dst)@.len() == old(dst)@.len(),
        res.is_ok() <==> (wasted < 64u32 && src@.len() == old(dst)@.len()),
        res.is_err() ==> (res == Err::<(), CoreError>(CoreError::OutOfBounds) && final(dst)@ =~= old(dst)@),
        res.is_ok() ==> forall|i: int| 0 <= i < src@.len() ==>
            final(dst)@[i] == ((((src@[i] as i64) as u64) << (wasted as u64)) as i64),
))]
pub fn unapply_wasted_bits_i32_to_i64(
    src: &[i32],
    dst: &mut [i64],
    wasted: u32,
) -> Result<(), CoreError> {
    if wasted >= 64 || src.len() != dst.len() {
        return Err(CoreError::OutOfBounds);
    }
    let w = wasted as u64;
    let n = src.len();
    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= i <= n,
            n == src@.len(),
            n == dst@.len(),
            w < 64u64,
            w == wasted as u64,
            forall|j: int| 0 <= j < i ==> dst@[j] == ((((src@[j] as i64) as u64) << w) as i64),
        decreases n - i,
    ))]
    while i < n {
        dst[i] = (((src[i] as i64) as u64) << w) as i64;
        i += 1;
    }
    Ok(())
}

// =========================================================================
// Composed Verus Round-Trip Theorems (Executable Specs)
// =========================================================================

verus! {

/// Proves slice-level stereo encode -> decode round-trip across ALL `4 <= bps <= 31` (`i32` path).
pub proof fn lemma_stereo_i32_roundtrip(
    mode: ChannelAssignment,
    bps: u32,
    left: Seq<i32>,
    right: Seq<i32>,
    enc0: Seq<i32>,
    enc1: Seq<i32>,
    dec0: Seq<i32>,
    dec1: Seq<i32>,
)
    requires
        4 <= bps && bps <= 31,
        left.len() == right.len(),
        enc0.len() == left.len(),
        enc1.len() == left.len(),
        dec0.len() == left.len(),
        dec1.len() == left.len(),
        forall|i: int| 0 <= i < left.len() ==> (
            -(pow2((bps - 1) as nat) as int) <= left[i] as int
            && (left[i] as int) < (pow2((bps - 1) as nat) as int)
            && -(pow2((bps - 1) as nat) as int) <= right[i] as int
            && (right[i] as int) < (pow2((bps - 1) as nat) as int)
        ),
        forall|i: int| 0 <= i < left.len() ==> (
            enc0[i] as int == stereo_encode_spec(mode, left[i] as int, right[i] as int).0
            && enc1[i] as int == stereo_encode_spec(mode, left[i] as int, right[i] as int).1
            && dec0[i] as int == stereo_decode_spec(mode, enc0[i] as int, enc1[i] as int).0
            && dec1[i] as int == stereo_decode_spec(mode, enc0[i] as int, enc1[i] as int).1
        ),
    ensures
        dec0 =~= left,
        dec1 =~= right,
{
    assert forall|i: int| 0 <= i < left.len() implies dec0[i] == left[i] && dec1[i] == right[i] by {
        lemma_stereo_encode_decode_int(mode, left[i] as int, right[i] as int);
    };
}

/// Proves slice-level stereo encode -> decode round-trip across ALL `4 <= bps <= 32` (`i64` path, incl. 33-bit side).
pub proof fn lemma_stereo_i64_roundtrip(
    mode: ChannelAssignment,
    bps: u32,
    left: Seq<i64>,
    right: Seq<i64>,
    enc0: Seq<i64>,
    enc1: Seq<i64>,
    dec0: Seq<i64>,
    dec1: Seq<i64>,
)
    requires
        4 <= bps && bps <= 32,
        left.len() == right.len(),
        enc0.len() == left.len(),
        enc1.len() == left.len(),
        dec0.len() == left.len(),
        dec1.len() == left.len(),
        forall|i: int| 0 <= i < left.len() ==> (
            -(pow2((bps - 1) as nat) as int) <= left[i] as int
            && (left[i] as int) < (pow2((bps - 1) as nat) as int)
            && -(pow2((bps - 1) as nat) as int) <= right[i] as int
            && (right[i] as int) < (pow2((bps - 1) as nat) as int)
        ),
        forall|i: int| 0 <= i < left.len() ==> (
            enc0[i] as int == stereo_encode_spec(mode, left[i] as int, right[i] as int).0
            && enc1[i] as int == stereo_encode_spec(mode, left[i] as int, right[i] as int).1
            && dec0[i] as int == stereo_decode_spec(mode, enc0[i] as int, enc1[i] as int).0
            && dec1[i] as int == stereo_decode_spec(mode, enc0[i] as int, enc1[i] as int).1
        ),
    ensures
        dec0 =~= left,
        dec1 =~= right,
{
    assert forall|i: int| 0 <= i < left.len() implies dec0[i] == left[i] && dec1[i] == right[i] by {
        lemma_stereo_encode_decode_int(mode, left[i] as int, right[i] as int);
    };
}

/// Proves wasted-bits shift -> unshift bijectivity on `i32` slices.
pub proof fn lemma_wasted_bits_i32_roundtrip(
    orig: Seq<i32>,
    shifted: Seq<i32>,
    restored: Seq<i32>,
    k: u32,
)
    requires
        k < 32u32,
        shifted.len() == orig.len(),
        restored.len() == orig.len(),
        forall|i: int| 0 <= i < orig.len() ==> has_wasted_bits_i32(orig[i], k),
        forall|i: int| 0 <= i < orig.len() ==> shifted[i] == (orig[i] >> k),
        forall|i: int| 0 <= i < orig.len() ==> restored[i] == (((shifted[i] as u32) << k) as i32),
    ensures
        restored =~= orig,
{
    assert forall|i: int| 0 <= i < orig.len() implies restored[i] == orig[i] by {};
}

/// Proves wasted-bits shift -> unshift bijectivity on `i64` slices.
pub proof fn lemma_wasted_bits_i64_roundtrip(
    orig: Seq<i64>,
    shifted: Seq<i64>,
    restored: Seq<i64>,
    k: u32,
)
    requires
        k < 64u32,
        shifted.len() == orig.len(),
        restored.len() == orig.len(),
        forall|i: int| 0 <= i < orig.len() ==> has_wasted_bits_i64(orig[i], k),
        forall|i: int| 0 <= i < orig.len() ==> shifted[i] == (orig[i] >> (k as u64)),
        forall|i: int| 0 <= i < orig.len() ==> restored[i] == (((shifted[i] as u64) << (k as u64)) as i64),
    ensures
        restored =~= orig,
{
    assert forall|i: int| 0 <= i < orig.len() implies restored[i] == orig[i] by {};
}

} // verus!

#[cfg(all(test, not(verus_only)))]
mod tests {
    use super::*;
    use alloc::vec;
    use alloc::vec::Vec;

    #[test]
    fn test_channel_assignment_codes_and_subframe_bps() {
        for c in 0u8..=7 {
            let ca = ChannelAssignment::from_frame_header_code(c).unwrap();
            assert_eq!(ca, ChannelAssignment::Independent(c + 1));
            assert_eq!(ca.channels(), c + 1);
            assert_eq!(ca.to_frame_header_code().unwrap(), c);
            assert!(!ca.is_side_channel(0));
            assert!(!ca.is_side_channel(1));
            assert_eq!(ca.subframe_bps(32, 0), 32);
        }
        assert_eq!(
            ChannelAssignment::from_frame_header_code(8).unwrap(),
            ChannelAssignment::LeftSide
        );
        assert_eq!(ChannelAssignment::LeftSide.channels(), 2);
        assert_eq!(ChannelAssignment::LeftSide.to_frame_header_code().unwrap(), 8);
        assert!(!ChannelAssignment::LeftSide.is_side_channel(0));
        assert!(ChannelAssignment::LeftSide.is_side_channel(1));
        assert_eq!(ChannelAssignment::LeftSide.subframe_bps(32, 0), 32);
        assert_eq!(ChannelAssignment::LeftSide.subframe_bps(32, 1), 33);

        assert_eq!(
            ChannelAssignment::from_frame_header_code(9).unwrap(),
            ChannelAssignment::RightSide
        );
        assert!(ChannelAssignment::RightSide.is_side_channel(0));
        assert!(!ChannelAssignment::RightSide.is_side_channel(1));
        assert_eq!(ChannelAssignment::RightSide.subframe_bps(32, 0), 33);
        assert_eq!(ChannelAssignment::RightSide.subframe_bps(32, 1), 32);

        assert_eq!(
            ChannelAssignment::from_frame_header_code(10).unwrap(),
            ChannelAssignment::MidSide
        );
        assert!(!ChannelAssignment::MidSide.is_side_channel(0));
        assert!(ChannelAssignment::MidSide.is_side_channel(1));
        assert_eq!(ChannelAssignment::MidSide.subframe_bps(32, 1), 33);

        for c in 11u8..=15 {
            assert_eq!(
                ChannelAssignment::from_frame_header_code(c),
                Err(CoreError::ReservedField)
            );
        }
        assert_eq!(
            ChannelAssignment::Independent(0).to_frame_header_code(),
            Err(CoreError::BadHeader)
        );
        assert_eq!(
            ChannelAssignment::Independent(9).to_frame_header_code(),
            Err(CoreError::BadHeader)
        );
    }

    #[test]
    fn test_stereo_i32_all_bps_4_to_31_corners() {
        let modes = [
            ChannelAssignment::Independent(2),
            ChannelAssignment::LeftSide,
            ChannelAssignment::RightSide,
            ChannelAssignment::MidSide,
        ];
        for bps in 4u32..=31 {
            let h: i64 = 1i64 << (bps - 1);
            let corners: [i32; 6] = [
                (-h) as i32,
                (-h + 1) as i32,
                -1,
                0,
                1,
                (h - 1) as i32,
            ];
            let mut left = Vec::new();
            let mut right = Vec::new();
            for &l in &corners {
                for &r in &corners {
                    left.push(l);
                    right.push(r);
                }
            }
            for &mode in &modes {
                let mut ch0 = vec![0i32; left.len()];
                let mut ch1 = vec![0i32; left.len()];
                encode_stereo_i32(mode, &left, &right, &mut ch0, &mut ch1).unwrap();
                decode_stereo_i32(mode, &mut ch0, &mut ch1).unwrap();
                assert_eq!(ch0, left, "left mismatch bps={bps} mode={mode:?}");
                assert_eq!(ch1, right, "right mismatch bps={bps} mode={mode:?}");
            }
        }
    }

    #[test]
    fn test_stereo_i64_all_bps_4_to_32_including_33bit_side() {
        let modes = [
            ChannelAssignment::Independent(2),
            ChannelAssignment::LeftSide,
            ChannelAssignment::RightSide,
            ChannelAssignment::MidSide,
        ];
        for bps in 4u32..=32 {
            let h: i64 = 1i64 << (bps - 1);
            let corners: [i64; 6] = [-h, -h + 1, -1, 0, 1, h - 1];
            let mut left = Vec::new();
            let mut right = Vec::new();
            for &l in &corners {
                for &r in &corners {
                    left.push(l);
                    right.push(r);
                }
            }
            for &mode in &modes {
                let mut ch0 = vec![0i64; left.len()];
                let mut ch1 = vec![0i64; left.len()];
                encode_stereo_i64(mode, &left, &right, &mut ch0, &mut ch1).unwrap();
                // Verify 33-bit side range at bps == 32
                if bps == 32 {
                    let side_slice = if mode.is_side_channel(0) { &ch0 } else { &ch1 };
                    if mode != ChannelAssignment::Independent(2) {
                        assert!(side_slice.contains(&(i32::MAX as i64 - i32::MIN as i64)));
                        assert!(side_slice.contains(&(i32::MIN as i64 - i32::MAX as i64)));
                    }
                }
                decode_stereo_i64(mode, &mut ch0, &mut ch1).unwrap();
                assert_eq!(ch0, left, "i64 left mismatch bps={bps} mode={mode:?}");
                assert_eq!(ch1, right, "i64 right mismatch bps={bps} mode={mode:?}");
            }
        }
    }

    #[test]
    fn test_mid_side_floor_shift_parity() {
        // Verify floor arithmetic shift (L + R) >> 1 vs truncating division for negative odd sums
        let left = [0i64, -1, -1, i32::MIN as i64];
        let right = [1i64, 0, -2, (i32::MIN + 1) as i64];
        let mut ch0 = [0i64; 4];
        let mut ch1 = [0i64; 4];
        encode_stereo_i64(ChannelAssignment::MidSide, &left, &right, &mut ch0, &mut ch1).unwrap();
        // (0 + 1) >> 1 = 0; (-1 + 0) >> 1 = -1 (NOT 0!); (-1 + -2) >> 1 = -2 (NOT -1!)
        assert_eq!(ch0[0], 0);
        assert_eq!(ch0[1], -1);
        assert_eq!(ch0[2], -2);
        assert_eq!(ch0[3], i32::MIN as i64);
        assert_eq!(ch1, [-1, -1, 1, -1]);
        decode_stereo_i64(ChannelAssignment::MidSide, &mut ch0, &mut ch1).unwrap();
        assert_eq!(ch0, left);
        assert_eq!(ch1, right);
    }

    #[test]
    fn test_stereo_overflow_atomicity() {
        // 32-bit extreme (i32::MAX, i32::MIN) overflows i32 LeftSide without mutating buffers
        let left = [0i32, i32::MAX];
        let right = [0i32, i32::MIN];
        let mut ch0 = [11i32, 22];
        let mut ch1 = [33i32, 44];
        assert_eq!(
            encode_stereo_i32(ChannelAssignment::LeftSide, &left, &right, &mut ch0, &mut ch1),
            Err(CoreError::Overflow)
        );
        assert_eq!(ch0, [11, 22]);
        assert_eq!(ch1, [33, 44]);

        // Decode overflow atomicity
        let mut d0 = [0i32, i32::MIN];
        let mut d1 = [0i32, i32::MAX];
        assert_eq!(
            decode_stereo_i32(ChannelAssignment::LeftSide, &mut d0, &mut d1),
            Err(CoreError::Overflow)
        );
        assert_eq!(d0, [0, i32::MIN]);
        assert_eq!(d1, [0, i32::MAX]);
    }

    #[test]
    fn test_wasted_bits_all_cases() {
        assert_eq!(count_wasted_bits_i32(&[]), 0);
        assert_eq!(count_wasted_bits_i32(&[0, 0, 0]), 0);
        assert_eq!(count_wasted_bits_i32(&[i32::MIN]), 31);
        assert_eq!(count_wasted_bits_i32(&[8, -16, 24, 0]), 3);
        assert_eq!(count_wasted_bits_i32(&[8, -16, 1]), 0);

        assert_eq!(count_wasted_bits_i64(&[]), 0);
        assert_eq!(count_wasted_bits_i64(&[0, 0]), 0);
        assert_eq!(count_wasted_bits_i64(&[-(1i64 << 32)]), 32);

        // Upstream stream_encoder.c:5109-5111: all-zero 33-bit side returns 1!
        assert_eq!(count_wasted_bits_side33(&[]), 1);
        assert_eq!(count_wasted_bits_side33(&[0, 0, 0]), 1);
        assert_eq!(count_wasted_bits_side33(&[-(1i64 << 32)]), 32);
        assert_eq!(count_wasted_bits_side33(&[4, -8, 12]), 2);
        assert_eq!(count_wasted_bits_side33(&[4, 1]), 0);

        // Shift / unshift round-trip i32
        let orig32 = [0i32, 16, -32, i32::MIN, 0x7FFF_FFF0];
        let k = count_wasted_bits_i32(&orig32);
        assert_eq!(k, 4);
        let mut buf32 = orig32;
        apply_wasted_bits_i32(&mut buf32, k).unwrap();
        unapply_wasted_bits_i32(&mut buf32, k).unwrap();
        assert_eq!(buf32, orig32);

        // Shift / unshift round-trip i64 (33-bit side promoted from i32 with wasted=1)
        let orig64 = [-(1i64 << 32), (1i64 << 32) - 2, -2, 0, 2];
        let k64 = count_wasted_bits_side33(&orig64);
        assert_eq!(k64, 1);
        let mut shifted64 = orig64;
        apply_wasted_bits_i64(&mut shifted64, k64).unwrap();
        let shifted32: Vec<i32> = shifted64.iter().map(|&x| x as i32).collect();
        let mut restored64 = vec![0i64; orig64.len()];
        unapply_wasted_bits_i32_to_i64(&shifted32, &mut restored64, k64).unwrap();
        assert_eq!(restored64, orig64);

        // Out-of-bounds shift rejection + atomicity
        let mut untouched = [5i32, -5];
        assert_eq!(apply_wasted_bits_i32(&mut untouched, 32), Err(CoreError::OutOfBounds));
        assert_eq!(unapply_wasted_bits_i32(&mut untouched, 32), Err(CoreError::OutOfBounds));
        assert_eq!(untouched, [5, -5]);

        let mut untouched64 = [5i64, -5];
        assert_eq!(apply_wasted_bits_i64(&mut untouched64, 64), Err(CoreError::OutOfBounds));
        assert_eq!(unapply_wasted_bits_i64(&mut untouched64, 64), Err(CoreError::OutOfBounds));
        assert_eq!(untouched64, [5, -5]);
    }

    #[test]
    fn test_subframe_bps_total_and_independent_i64_symmetry() {
        // ChannelAssignment::subframe_bps must never panic or wrap at u8::MAX (255)
        assert_eq!(ChannelAssignment::LeftSide.subframe_bps(255, 0), 255);
        assert_eq!(ChannelAssignment::LeftSide.subframe_bps(255, 1), 255);
        assert_eq!(ChannelAssignment::RightSide.subframe_bps(255, 0), 255);
        assert_eq!(ChannelAssignment::RightSide.subframe_bps(255, 1), 255);
        assert_eq!(ChannelAssignment::MidSide.subframe_bps(255, 1), 255);
        assert_eq!(ChannelAssignment::Independent(2).subframe_bps(255, 1), 255);
        assert_eq!(ChannelAssignment::LeftSide.subframe_bps(32, 1), 33);
        assert_eq!(ChannelAssignment::LeftSide.subframe_bps(254, 1), 255);

        // encode_stereo_i64 and decode_stereo_i64 must agree identically on Independent(_)
        let big_l = [i64::MAX];
        let big_r = [i64::MIN];
        let mut out0 = [7i64];
        let mut out1 = [9i64];
        assert_eq!(
            encode_stereo_i64(ChannelAssignment::Independent(2), &big_l, &big_r, &mut out0, &mut out1),
            Err(CoreError::Overflow)
        );
        assert_eq!(out0, [7]);
        assert_eq!(out1, [9]);

        let mut d0 = [i64::MAX];
        let mut d1 = [i64::MIN];
        assert_eq!(
            decode_stereo_i64(ChannelAssignment::Independent(2), &mut d0, &mut d1),
            Err(CoreError::Overflow)
        );
        assert_eq!(d0, [i64::MAX]);
        assert_eq!(d1, [i64::MIN]);
    }
}

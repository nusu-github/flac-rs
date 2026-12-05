//! Bitmath and zigzag folding primitives (F03, Q1).
//!
//! Pure safe `#![no_std]` Rust with 0-gap Verus machine-checked proofs.

#[cfg(verus_only)]
use vstd::prelude::*;
#[cfg(not(verus_only))]
#[allow(unused_imports)]
use crate::{proof, proof_decl, proof_with, verus};

verus! {

/// Exact mathematical power of two: `pow2(n) = 2^n`.
pub open spec fn pow2(n: nat) -> nat
    decreases n,
{
    if n == 0 {
        1nat
    } else {
        2nat * pow2((n - 1) as nat)
    }
}

/// Bitwise specification of signed-to-unsigned zigzag folding.
pub open spec fn zigzag_encode_spec(v: i32) -> u32 {
    (((v as u32) << 1u32) ^ ((v >> 31i32) as u32))
}

/// Bitwise specification of unsigned-to-signed zigzag unfolding.
pub open spec fn zigzag_decode_spec(u: u32) -> i32 {
    (((u >> 1u32) as i32) ^ ((-((u & 1u32) as i32)) as i32))
}

/// Proves `zigzag_decode_spec(zigzag_encode_spec(v)) == v` for all `i32` (including `i32::MIN`).
pub proof fn lemma_zigzag_encode_decode(v: i32)
    ensures
        zigzag_decode_spec(zigzag_encode_spec(v)) == v,
{
    let u: u32 = ((v as u32) << 1u32) ^ ((v >> 31i32) as u32);
    assert(u == (((v as u32) << 1u32) ^ ((v >> 31i32) as u32)) ==>
        (((u >> 1u32) as i32) ^ (sub(0i32, (u & 1u32) as i32))) == v)
        by (bit_vector);
    assert(sub(0i32, (u & 1u32) as i32) == (-((u & 1u32) as i32)) as i32) by {
        assert((u & 1u32) <= 1u32) by (bit_vector);
    };
}

/// Proves `zigzag_encode_spec(zigzag_decode_spec(u)) == u` for all `u32`.
pub proof fn lemma_zigzag_decode_encode(u: u32)
    ensures
        zigzag_encode_spec(zigzag_decode_spec(u)) == u,
{
    let v: i32 = ((u >> 1u32) as i32) ^ sub(0i32, (u & 1u32) as i32);
    assert(v == (((u >> 1u32) as i32) ^ sub(0i32, (u & 1u32) as i32)) ==>
        (((v as u32) << 1u32) ^ ((v >> 31i32) as u32)) == u)
        by (bit_vector);
    assert(sub(0i32, (u & 1u32) as i32) == (-((u & 1u32) as i32)) as i32) by {
        assert((u & 1u32) <= 1u32) by (bit_vector);
    };
}

/// Proves exact mathematical formula for `zigzag_encode_spec`.
pub proof fn lemma_zigzag_encode_arith(v: i32)
    ensures
        v >= 0 ==> zigzag_encode_spec(v) as int == 2 * (v as int),
        v < 0 ==> zigzag_encode_spec(v) as int == -2 * (v as int) - 1,
{
    let u = zigzag_encode_spec(v);
    lemma_zigzag_encode_decode(v);
    lemma_zigzag_decode_arith(u);
    assert((u & 1u32) == (u % 2u32)) by (bit_vector);
}

/// Proves exact mathematical formula for `zigzag_decode_spec`.
pub proof fn lemma_zigzag_decode_arith(u: u32)
    ensures
        (u & 1u32) == 0 ==> zigzag_decode_spec(u) as int == (u as int) / 2,
        (u & 1u32) == 1 ==> zigzag_decode_spec(u) as int == -((u as int) / 2) - 1,
{
    let half: u32 = u >> 1u32;
    assert((u >> 1u32) == u / 2u32) by (bit_vector);
    assert(half == (u >> 1u32) ==> half < 0x8000_0000u32) by (bit_vector);
    assert((u & 1u32) <= 1u32) by (bit_vector);
    assert(sub(0i32, (u & 1u32) as i32) == (-((u & 1u32) as i32)) as i32);
    if (u & 1u32) == 0u32 {
        assert((u & 1u32) == 0u32 ==> (((u >> 1u32) as i32) ^ sub(0i32, (u & 1u32) as i32)) == ((u >> 1u32) as i32))
            by (bit_vector);
    } else {
        assert((u & 1u32) == 1u32 ==> (((u >> 1u32) as i32) ^ sub(0i32, (u & 1u32) as i32)) == !((u >> 1u32) as i32))
            by (bit_vector);
        let h_i32: i32 = half as i32;
        assert(h_i32 >= 0i32 ==> (!h_i32) == sub(-1i32, h_i32)) by (bit_vector);
    }
}

/// Proves `pow2(n) > 0` for all `n`.
pub proof fn lemma_pow2_positive(n: nat)
    ensures
        pow2(n) >= 1,
    decreases n,
{
    if n > 0 {
        lemma_pow2_positive((n - 1) as nat);
    }
}

/// Proves `pow2(a) <= pow2(b)` whenever `a <= b`.
pub proof fn lemma_pow2_mono(a: nat, b: nat)
    requires
        a <= b,
    ensures
        pow2(a) <= pow2(b),
    decreases b - a,
{
    if a < b {
        lemma_pow2_mono(a, (b - 1) as nat);
    }
}

/// Relates `1u32 << r` to `pow2(r as nat)`.
pub proof fn lemma_u32_shl1_is_pow2(r: u32)
    requires
        r < 32,
    ensures
        (1u32 << r) as nat == pow2(r as nat),
    decreases r,
{
    if r == 0 {
        assert((1u32 << 0u32) == 1u32) by (bit_vector);
    } else {
        lemma_u32_shl1_is_pow2((r - 1) as u32);
        let rm1: u32 = (r - 1) as u32;
        assert(rm1 < 31u32 ==> (1u32 << rm1) < 0x8000_0000u32) by (bit_vector);
        assert(rm1 < 31u32 ==> (1u32 << add(rm1, 1u32)) == add(1u32 << rm1, 1u32 << rm1))
            by (bit_vector);
    }
}

/// Relates `1u64 << r` to `pow2(r as nat)`.
pub proof fn lemma_u64_shl1_is_pow2(r: u32)
    requires
        r < 64,
    ensures
        (1u64 << (r as u64)) as nat == pow2(r as nat),
    decreases r,
{
    if r == 0 {
        assert((1u64 << 0u64) == 1u64) by (bit_vector);
    } else {
        lemma_u64_shl1_is_pow2((r - 1) as u32);
        let rm1: u64 = (r - 1) as u64;
        assert(rm1 < 63u64 ==> (1u64 << rm1) < 0x8000_0000_0000_0000u64) by (bit_vector);
        assert(rm1 < 63u64 ==> (1u64 << add(rm1, 1u64)) == add(1u64 << rm1, 1u64 << rm1))
            by (bit_vector);
    }
}

/// Proves `(v >> r) == 1u32` implies `pow2(r) <= v < pow2(r + 1)`.
pub proof fn lemma_ilog2_pow2_bounds(v: u32, r: u32)
    requires
        v > 0,
        r < 32,
        (v >> r) == 1u32,
    ensures
        pow2(r as nat) <= v as nat,
        (v as nat) < pow2((r + 1) as nat),
{
    lemma_u32_shl1_is_pow2(r);
    assert(r < 32u32 && (v >> r) == 1u32 ==> v >= (1u32 << r)) by (bit_vector);
    if r < 31 {
        lemma_u32_shl1_is_pow2((r + 1) as u32);
        assert(r < 31u32 && (v >> r) == 1u32 ==> v < (1u32 << add(r, 1u32))) by (bit_vector);
    } else {
        assert(pow2(31nat) == 0x8000_0000nat) by {
            assert((1u32 << 31u32) == 0x8000_0000u32) by (bit_vector);
        };
    }
}

/// Proves `(v >> r) == 1u64` implies `pow2(r) <= v < pow2(r + 1)`.
pub proof fn lemma_ilog2_u64_pow2_bounds(v: u64, r: u32)
    requires
        v > 0,
        r < 64,
        (v >> (r as u64)) == 1u64,
    ensures
        pow2(r as nat) <= v as nat,
        (v as nat) < pow2((r + 1) as nat),
{
    lemma_u64_shl1_is_pow2(r);
    let r64: u64 = r as u64;
    assert(r64 < 64u64 && (v >> r64) == 1u64 ==> v >= (1u64 << r64)) by (bit_vector);
    if r < 63 {
        lemma_u64_shl1_is_pow2((r + 1) as u32);
        assert(r64 < 63u64 && (v >> r64) == 1u64 ==> v < (1u64 << add(r64, 1u64))) by (bit_vector);
    } else {
        assert(pow2(63nat) == 0x8000_0000_0000_0000nat) by {
            assert((1u64 << 63u64) == 0x8000_0000_0000_0000u64) by (bit_vector);
        };
    }
}

/// Proves that `silog2` result `r` is a valid two's-complement bit-width for `v != 0`.
pub proof fn lemma_silog2_range(v: i32, r: u32)
    requires
        v != 0,
        v == -1 ==> r == 2,
        v > 0 ==> (2 <= r <= 32 && ((v as u32) >> ((r - 2) as u32)) == 1u32),
        v <= -2 ==> (2 <= r <= 32 && (((-(v + 1)) as u32) >> ((r - 2) as u32)) == 1u32),
    ensures
        2 <= r <= 32,
        -(pow2((r - 1) as nat) as int) <= v as int,
        (v as int) < pow2((r - 1) as nat) as int,
{
    if v == -1 {
        assert(pow2(0nat) == 1nat);
        assert(pow2(1nat) == 2nat);
    } else if v > 0 {
        let k: u32 = (r - 2) as u32;
        lemma_ilog2_pow2_bounds(v as u32, k);
    } else {
        let m: u32 = (-(v + 1)) as u32;
        let k: u32 = (r - 2) as u32;
        lemma_ilog2_pow2_bounds(m, k);
    }
}

/// Proves that `silog2_i64` result `r` is a valid two's-complement bit-width for `v != 0`.
pub proof fn lemma_silog2_i64_range(v: i64, r: u32)
    requires
        v != 0,
        v == -1 ==> r == 2,
        v > 0 ==> (2 <= r <= 64 && ((v as u64) >> ((r - 2) as u64)) == 1u64),
        v <= -2 ==> (2 <= r <= 64 && (((-(v + 1)) as u64) >> ((r - 2) as u64)) == 1u64),
    ensures
        2 <= r <= 64,
        -(pow2((r - 1) as nat) as int) <= v as int,
        (v as int) < pow2((r - 1) as nat) as int,
{
    if v == -1 {
        assert(pow2(0nat) == 1nat);
        assert(pow2(1nat) == 2nat);
    } else if v > 0 {
        let k: u32 = (r - 2) as u32;
        lemma_ilog2_u64_pow2_bounds(v as u64, k);
    } else {
        let m: u64 = (-(v + 1)) as u64;
        let k: u32 = (r - 2) as u32;
        lemma_ilog2_u64_pow2_bounds(m, k);
    }
}

proof fn lemma_ilog2_steps_u32(v: u32, r5: u32)
    requires
        v > 0,
        ({
            let x1: u32 = if v >= 0x1_0000u32 { v >> 16u32 } else { v };
            let r1: u32 = if v >= 0x1_0000u32 { 16u32 } else { 0u32 };
            let x2: u32 = if x1 >= 0x100u32 { x1 >> 8u32 } else { x1 };
            let r2: u32 = if x1 >= 0x100u32 { add(r1, 8u32) } else { r1 };
            let x3: u32 = if x2 >= 0x10u32 { x2 >> 4u32 } else { x2 };
            let r3: u32 = if x2 >= 0x10u32 { add(r2, 4u32) } else { r2 };
            let x4: u32 = if x3 >= 0x4u32 { x3 >> 2u32 } else { x3 };
            let r4: u32 = if x3 >= 0x4u32 { add(r3, 2u32) } else { r3 };
            r5 == if x4 >= 0x2u32 { add(r4, 1u32) } else { r4 }
        }),
    ensures
        r5 < 32u32 && (v >> r5) == 1u32,
{
    assert(v > 0u32 && ({
        let x1: u32 = if v >= 0x1_0000u32 { v >> 16u32 } else { v };
        let r1: u32 = if v >= 0x1_0000u32 { 16u32 } else { 0u32 };
        let x2: u32 = if x1 >= 0x100u32 { x1 >> 8u32 } else { x1 };
        let r2: u32 = if x1 >= 0x100u32 { add(r1, 8u32) } else { r1 };
        let x3: u32 = if x2 >= 0x10u32 { x2 >> 4u32 } else { x2 };
        let r3: u32 = if x2 >= 0x10u32 { add(r2, 4u32) } else { r2 };
        let x4: u32 = if x3 >= 0x4u32 { x3 >> 2u32 } else { x3 };
        let r4: u32 = if x3 >= 0x4u32 { add(r3, 2u32) } else { r3 };
        r5 == if x4 >= 0x2u32 { add(r4, 1u32) } else { r4 }
    }) ==> (r5 < 32u32 && (v >> r5) == 1u32)) by (bit_vector);
}

proof fn lemma_ilog2_steps_u64(v: u64, r6: u64)
    requires
        v > 0,
        ({
            let x1: u64 = if v >= 0x1_0000_0000u64 { v >> 32u64 } else { v };
            let r1: u64 = if v >= 0x1_0000_0000u64 { 32u64 } else { 0u64 };
            let x2: u64 = if x1 >= 0x1_0000u64 { x1 >> 16u64 } else { x1 };
            let r2: u64 = if x1 >= 0x1_0000u64 { add(r1, 16u64) } else { r1 };
            let x3: u64 = if x2 >= 0x100u64 { x2 >> 8u64 } else { x2 };
            let r3: u64 = if x2 >= 0x100u64 { add(r2, 8u64) } else { r2 };
            let x4: u64 = if x3 >= 0x10u64 { x3 >> 4u64 } else { x3 };
            let r4: u64 = if x3 >= 0x10u64 { add(r3, 4u64) } else { r3 };
            let x5: u64 = if x4 >= 0x4u64 { x4 >> 2u64 } else { x4 };
            let r5: u64 = if x4 >= 0x4u64 { add(r4, 2u64) } else { r4 };
            r6 == if x5 >= 0x2u64 { add(r5, 1u64) } else { r5 }
        }),
    ensures
        r6 < 64u64 && (v >> r6) == 1u64,
{
    assert(v > 0u64 && ({
        let x1: u64 = if v >= 0x1_0000_0000u64 { v >> 32u64 } else { v };
        let r1: u64 = if v >= 0x1_0000_0000u64 { 32u64 } else { 0u64 };
        let x2: u64 = if x1 >= 0x1_0000u64 { x1 >> 16u64 } else { x1 };
        let r2: u64 = if x1 >= 0x1_0000u64 { add(r1, 16u64) } else { r1 };
        let x3: u64 = if x2 >= 0x100u64 { x2 >> 8u64 } else { x2 };
        let r3: u64 = if x2 >= 0x100u64 { add(r2, 8u64) } else { r2 };
        let x4: u64 = if x3 >= 0x10u64 { x3 >> 4u64 } else { x3 };
        let r4: u64 = if x3 >= 0x10u64 { add(r3, 4u64) } else { r3 };
        let x5: u64 = if x4 >= 0x4u64 { x4 >> 2u64 } else { x4 };
        let r5: u64 = if x4 >= 0x4u64 { add(r4, 2u64) } else { r4 };
        r6 == if x5 >= 0x2u64 { add(r5, 1u64) } else { r5 }
    }) ==> (r6 < 64u64 && (v >> r6) == 1u64)) by (bit_vector);
}

} // verus!

/// Integer base-2 logarithm of `v: u32`: returns `0` if `v == 0`, else `floor(log2(v))` in `0..=31`.
#[cfg_attr(verus_only, verus_spec(r =>
    ensures
        v == 0 ==> r == 0,
        v > 0 ==> (r < 32 && (v >> r) == 1u32),
        v > 0 ==> (pow2(r as nat) <= v as nat && (v as nat) < pow2((r + 1) as nat)),
))]
#[inline(always)]
pub fn ilog2(v: u32) -> u32 {
    if v == 0 {
        return 0;
    }
    let mut x = v;
    let mut r: u32 = 0;
    if x >= 0x1_0000 {
        x >>= 16;
        r += 16;
    }
    if x >= 0x100 {
        x >>= 8;
        r += 8;
    }
    if x >= 0x10 {
        x >>= 4;
        r += 4;
    }
    if x >= 0x4 {
        x >>= 2;
        r += 2;
    }
    if x >= 0x2 {
        r += 1;
    }
    proof! {
        lemma_ilog2_steps_u32(v, r);
        lemma_ilog2_pow2_bounds(v, r);
    }
    r
}

/// Integer base-2 logarithm of `v: u64`: returns `0` if `v == 0`, else `floor(log2(v))` in `0..=63`.
#[cfg_attr(verus_only, verus_spec(r =>
    ensures
        v == 0 ==> r == 0,
        v > 0 ==> (r < 64 && (v >> (r as u64)) == 1u64),
        v > 0 ==> (pow2(r as nat) <= v as nat && (v as nat) < pow2((r + 1) as nat)),
))]
#[inline(always)]
pub fn ilog2_u64(v: u64) -> u32 {
    if v == 0 {
        return 0;
    }
    let mut x = v;
    let mut r: u32 = 0;
    if x >= 0x1_0000_0000 {
        x >>= 32;
        r += 32;
    }
    if x >= 0x1_0000 {
        x >>= 16;
        r += 16;
    }
    if x >= 0x100 {
        x >>= 8;
        r += 8;
    }
    if x >= 0x10 {
        x >>= 4;
        r += 4;
    }
    if x >= 0x4 {
        x >>= 2;
        r += 2;
    }
    if x >= 0x2 {
        r += 1;
    }
    proof! {
        lemma_ilog2_steps_u64(v, r as u64);
        lemma_ilog2_u64_pow2_bounds(v, r);
    }
    r
}

/// Minimum two's-complement bit-width for signed `v: i32` matching `FLAC__bitmath_silog2`.
/// Returns `0` for `0`, `2` for `-1`, and `ilog2(v) + 2` (for `v > 0`) or `ilog2(-(v + 1)) + 2` (for `v <= -2`).
#[cfg_attr(verus_only, verus_spec(r =>
    ensures
        v == 0 ==> r == 0,
        v == -1 ==> r == 2,
        v > 0 ==> (2 <= r <= 32 && ((v as u32) >> ((r - 2) as u32)) == 1u32),
        v <= -2 ==> (2 <= r <= 32 && (((-(v + 1)) as u32) >> ((r - 2) as u32)) == 1u32),
        v != 0 ==> (-(pow2((r - 1) as nat) as int) <= v as int && (v as int) < pow2((r - 1) as nat) as int),
))]
#[inline(always)]
pub fn silog2(v: i32) -> u32 {
    if v == 0 {
        return 0;
    }
    if v == -1 {
        proof! {
            lemma_silog2_range(v, 2);
        }
        return 2;
    }
    let mag: u32 = if v < 0 { (-(v + 1)) as u32 } else { v as u32 };
    let k = ilog2(mag);
    proof! {
        assert(mag <= 0x7FFF_FFFFu32);
        assert(mag <= 0x7FFF_FFFFu32 && k < 32u32 && (mag >> k) == 1u32 ==> k <= 30u32)
            by (bit_vector);
    }
    let r = k + 2;
    proof! {
        lemma_silog2_range(v, r);
    }
    r
}

/// Minimum two's-complement bit-width for signed `v: i64` matching `FLAC__bitmath_silog2`.
#[cfg_attr(verus_only, verus_spec(r =>
    ensures
        v == 0 ==> r == 0,
        v == -1 ==> r == 2,
        v > 0 ==> (2 <= r <= 64 && ((v as u64) >> ((r - 2) as u64)) == 1u64),
        v <= -2 ==> (2 <= r <= 64 && (((-(v + 1)) as u64) >> ((r - 2) as u64)) == 1u64),
        v != 0 ==> (-(pow2((r - 1) as nat) as int) <= v as int && (v as int) < pow2((r - 1) as nat) as int),
))]
#[inline(always)]
pub fn silog2_i64(v: i64) -> u32 {
    if v == 0 {
        return 0;
    }
    if v == -1 {
        proof! {
            lemma_silog2_i64_range(v, 2);
        }
        return 2;
    }
    let mag: u64 = if v < 0 { (-(v + 1)) as u64 } else { v as u64 };
    let k = ilog2_u64(mag);
    proof! {
        let k64: u64 = k as u64;
        assert(mag <= 0x7FFF_FFFF_FFFF_FFFFu64);
        assert(mag <= 0x7FFF_FFFF_FFFF_FFFFu64 && k64 < 64u64 && (mag >> k64) == 1u64 ==> k64 <= 62u64)
            by (bit_vector);
    }
    let r = k + 2;
    proof! {
        lemma_silog2_i64_range(v, r);
    }
    r
}

/// Extra bits required when multiplying by unsigned `v: u32`: `0` if `v == 0`, else `ceil(log2(v))`.
/// Matches upstream `FLAC__bitmath_extra_mulbits_unsigned` (`src/libFLAC/bitmath.c:103`).
#[cfg_attr(verus_only, verus_spec(r =>
    ensures
        v == 0 ==> r == 0,
        v == 1 ==> r == 0,
        v > 0 ==> (r <= 32 && (v as nat) <= pow2(r as nat)),
        v > 1 ==> pow2((r - 1) as nat) < (v as nat),
))]
#[inline(always)]
pub fn extra_mulbits_unsigned(v: u32) -> u32 {
    if v == 0 {
        return 0;
    }
    let k = ilog2(v);
    let r = if ((v >> k) << k) == v { k } else { k + 1 };
    proof! {
        lemma_u32_shl1_is_pow2(k);
        assert(v > 0u32 && k < 32u32 && (v >> k) == 1u32 ==> (((v >> k) << k) == v <==> v == (1u32 << k)))
            by (bit_vector);
        if v == 1 {
            assert(k < 32u32 && (1u32 >> k) == 1u32 ==> k == 0u32) by (bit_vector);
        } else {
            if ((v >> k) << k) == v {
                assert(v > 1u32 && k < 32u32 && (v >> k) == 1u32 ==> k >= 1u32) by (bit_vector);
                lemma_pow2_positive((k - 1) as nat);
            }
        }
    }
    r
}

/// Alias for [`extra_mulbits_unsigned`], matching upstream 1-argument semantics.
#[cfg_attr(verus_only, verus_spec(r =>
    ensures
        v == 0 ==> r == 0,
        v == 1 ==> r == 0,
        v > 0 ==> (r <= 32 && (v as nat) <= pow2(r as nat)),
        v > 1 ==> pow2((r - 1) as nat) < (v as nat),
))]
#[inline(always)]
pub fn extra_mulbits(v: u32) -> u32 {
    extra_mulbits_unsigned(v)
}

/// Folds signed `i32` into `u32`: `0 -> 0, -1 -> 1, 1 -> 2, -2 -> 3, ..., i32::MIN -> u32::MAX`.
#[cfg_attr(verus_only, verus_spec(u =>
    ensures
        u == zigzag_encode_spec(v),
        zigzag_decode_spec(u) == v,
        v >= 0 ==> u as int == 2 * (v as int),
        v < 0 ==> u as int == -2 * (v as int) - 1,
))]
#[inline(always)]
pub fn zigzag_encode(v: i32) -> u32 {
    let u = ((v as u32) << 1) ^ ((v >> 31) as u32);
    proof! {
        lemma_zigzag_encode_decode(v);
        lemma_zigzag_encode_arith(v);
    }
    u
}

/// Unfolds `u32` back into signed `i32`: exact inverse of [`zigzag_encode`] for all `2^32` values.
#[cfg_attr(verus_only, verus_spec(v =>
    ensures
        v == zigzag_decode_spec(u),
        zigzag_encode_spec(v) == u,
        (u & 1u32) == 0 ==> v as int == (u as int) / 2,
        (u & 1u32) == 1 ==> v as int == -((u as int) / 2) - 1,
))]
#[inline(always)]
pub fn zigzag_decode(u: u32) -> i32 {
    proof! {
        assert((u & 1u32) <= 1u32) by (bit_vector);
        assert((u >> 1u32) <= 0x7FFF_FFFFu32) by (bit_vector);
    }
    let v = ((u >> 1) as i32) ^ -((u & 1) as i32);
    proof! {
        lemma_zigzag_decode_encode(u);
        lemma_zigzag_decode_arith(u);
    }
    v
}

#[cfg(test)]
mod tests {
    use super::{
        extra_mulbits, extra_mulbits_unsigned, ilog2, ilog2_u64, silog2, silog2_i64,
        zigzag_decode, zigzag_encode,
    };

    #[test]
    fn test_ilog2_boundaries() {
        assert_eq!(ilog2(0), 0);
        assert_eq!(ilog2(1), 0);
        assert_eq!(ilog2(2), 1);
        assert_eq!(ilog2(3), 1);
        assert_eq!(ilog2(4), 2);
        assert_eq!(ilog2(7), 2);
        assert_eq!(ilog2(8), 3);
        assert_eq!(ilog2(0x7FFF_FFFF), 30);
        assert_eq!(ilog2(0x8000_0000), 31);
        assert_eq!(ilog2(u32::MAX), 31);
        for k in 0..32u32 {
            let p = 1u32 << k;
            assert_eq!(ilog2(p), k);
            if k > 0 {
                assert_eq!(ilog2(p - 1), k - 1);
            }
            if p < u32::MAX {
                assert_eq!(ilog2(p | (p - 1)), k);
            }
        }
    }

    #[test]
    fn test_ilog2_u64_boundaries() {
        assert_eq!(ilog2_u64(0), 0);
        assert_eq!(ilog2_u64(1), 0);
        assert_eq!(ilog2_u64(0xFFFF_FFFF), 31);
        assert_eq!(ilog2_u64(0x1_0000_0000), 32);
        assert_eq!(ilog2_u64(0x7FFF_FFFF_FFFF_FFFF), 62);
        assert_eq!(ilog2_u64(0x8000_0000_0000_0000), 63);
        assert_eq!(ilog2_u64(u64::MAX), 63);
        for k in 0..64u32 {
            let p = 1u64 << k;
            assert_eq!(ilog2_u64(p), k);
            if k > 0 {
                assert_eq!(ilog2_u64(p - 1), k - 1);
            }
        }
    }

    #[test]
    fn test_silog2_boundaries() {
        let cases: &[(i32, u32)] = &[
            (0, 0),
            (1, 2),
            (-1, 2),
            (-2, 2),
            (2, 3),
            (3, 3),
            (-3, 3),
            (-4, 3),
            (4, 4),
            (7, 4),
            (-5, 4),
            (-8, 4),
            (8, 5),
            (-9, 5),
            (-16, 5),
            (15, 5),
            (i32::MAX, 32),
            (i32::MIN + 1, 32),
            (i32::MIN, 32),
        ];
        for &(v, expected) in cases {
            assert_eq!(silog2(v), expected, "silog2({v})");
            assert_eq!(silog2_i64(v as i64), expected, "silog2_i64({v})");
        }
        assert_eq!(silog2_i64(i64::MAX), 64);
        assert_eq!(silog2_i64(i64::MIN + 1), 64);
        assert_eq!(silog2_i64(i64::MIN), 64);
        assert_eq!(silog2_i64(1i64 << 32), 34);
        assert_eq!(silog2_i64(-(1i64 << 32)), 33);
        assert_eq!(silog2_i64(-(1i64 << 32) - 1), 34);
    }

    #[test]
    fn test_extra_mulbits_boundaries() {
        let cases: &[(u32, u32)] = &[
            (0, 0),
            (1, 0),
            (2, 1),
            (3, 2),
            (4, 2),
            (5, 3),
            (7, 3),
            (8, 3),
            (9, 4),
            (16, 4),
            (17, 5),
            (0x7FFF_FFFF, 31),
            (0x8000_0000, 31),
            (0x8000_0001, 32),
            (u32::MAX, 32),
        ];
        for &(v, expected) in cases {
            assert_eq!(extra_mulbits_unsigned(v), expected, "v={v}");
            assert_eq!(extra_mulbits(v), expected, "v={v}");
        }
    }

    #[test]
    fn test_zigzag_bijection_and_boundaries() {
        let pairs: &[(i32, u32)] = &[
            (0, 0),
            (-1, 1),
            (1, 2),
            (-2, 3),
            (2, 4),
            (-3, 5),
            (3, 6),
            (i32::MAX, 0xFFFF_FFFE),
            (i32::MIN, 0xFFFF_FFFF),
            (i32::MIN + 1, 0xFFFF_FFFD),
        ];
        for &(s, u) in pairs {
            assert_eq!(zigzag_encode(s), u);
            assert_eq!(zigzag_decode(u), s);
        }
        for s in -10_000i32..=10_000i32 {
            assert_eq!(zigzag_decode(zigzag_encode(s)), s);
        }
        for u in (u32::MAX - 10_000)..=u32::MAX {
            assert_eq!(zigzag_encode(zigzag_decode(u)), u);
        }
    }
}

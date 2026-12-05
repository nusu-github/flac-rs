//! CRC-8 (`0x07`), CRC-16 (`0x8005` slice-by-8), and RFC 1321 MD5 with
//! FLAC sign-extended little-endian sample packing (F04 & F05, Q2).
//!
//! Pure safe `#![no_std]` Rust with 0-gap Verus machine-checked proofs.

use crate::CoreError;

#[cfg(verus_only)]
use vstd::prelude::*;
#[cfg(not(verus_only))]
#[allow(unused_imports)]
use crate::{proof, proof_decl, proof_with, verus};

verus! {

// =========================================================================
// CRC-8 & CRC-16 Bitwise GF(2) Specifications & Algebraic Lemmas
// =========================================================================

pub open spec fn crc8_bit_spec(c: u8) -> u8 {
    if (c & 0x80u8) != 0u8 {
        (c << 1u8) ^ 0x07u8
    } else {
        c << 1u8
    }
}

pub open spec fn crc8_bits_spec(c: u8, steps: nat) -> u8
    decreases steps,
{
    if steps == 0 {
        c
    } else {
        crc8_bit_spec(crc8_bits_spec(c, (steps - 1) as nat))
    }
}

pub open spec fn crc8_byte_spec(c: u8, b: u8) -> u8 {
    crc8_bits_spec(c ^ b, 8nat)
}

pub open spec fn crc8_seq_spec(crc: u8, s: Seq<u8>) -> u8
    decreases s.len(),
{
    if s.len() == 0 {
        crc
    } else {
        crc8_byte_spec(crc8_seq_spec(crc, s.drop_last()), s.last())
    }
}

pub open spec fn crc16_bit_spec(c: u16) -> u16 {
    if (c & 0x8000u16) != 0u16 {
        (c << 1u16) ^ 0x8005u16
    } else {
        c << 1u16
    }
}

pub open spec fn crc16_bits_spec(c: u16, steps: nat) -> u16
    decreases steps,
{
    if steps == 0 {
        c
    } else {
        crc16_bit_spec(crc16_bits_spec(c, (steps - 1) as nat))
    }
}

pub open spec fn crc16_byte_spec(c: u16, b: u8) -> u16 {
    crc16_bits_spec(c ^ ((b as u16) << 8u16), 8nat)
}

pub open spec fn crc16_slice_spec(k: nat, b: u8) -> u16
    decreases k,
{
    if k == 0 {
        crc16_byte_spec(0u16, b)
    } else {
        crc16_byte_spec(crc16_slice_spec((k - 1) as nat, b), 0u8)
    }
}

pub open spec fn crc16_seq_spec(crc: u16, s: Seq<u8>) -> u16
    decreases s.len(),
{
    if s.len() == 0 {
        crc
    } else {
        crc16_byte_spec(crc16_seq_spec(crc, s.drop_last()), s.last())
    }
}

pub proof fn lemma_crc8_table_identity(c: u8, b: u8)
    ensures
        crc8_byte_spec(c, b) == crc8_byte_spec(0u8, c ^ b),
{
    assert((0u8 ^ (c ^ b)) == (c ^ b)) by (bit_vector);
}

proof fn lemma_crc16_bit_xor_linear(x: u16, y: u16)
    ensures
        crc16_bit_spec(x ^ y) == (crc16_bit_spec(x) ^ crc16_bit_spec(y)),
{
    assert(
        (if ((x ^ y) & 0x8000u16) != 0u16 { ((x ^ y) << 1u16) ^ 0x8005u16 } else { (x ^ y) << 1u16 })
        == ((if (x & 0x8000u16) != 0u16 { (x << 1u16) ^ 0x8005u16 } else { x << 1u16 })
          ^ (if (y & 0x8000u16) != 0u16 { (y << 1u16) ^ 0x8005u16 } else { y << 1u16 }))
    ) by (bit_vector);
}

proof fn lemma_crc16_bits_xor_linear(x: u16, y: u16, steps: nat)
    ensures
        crc16_bits_spec(x ^ y, steps) == (crc16_bits_spec(x, steps) ^ crc16_bits_spec(y, steps)),
    decreases steps,
{
    if steps > 0 {
        let prev = (steps - 1) as nat;
        lemma_crc16_bits_xor_linear(x, y, prev);
        lemma_crc16_bit_xor_linear(crc16_bits_spec(x, prev), crc16_bits_spec(y, prev));
    }
}

proof fn lemma_crc16_byte_xor_linear(x: u16, y: u16, b1: u8, b2: u8)
    ensures
        crc16_byte_spec(x ^ y, b1 ^ b2) == (crc16_byte_spec(x, b1) ^ crc16_byte_spec(y, b2)),
{
    assert(((x ^ y) ^ (((b1 ^ b2) as u16) << 8u16))
        == ((x ^ ((b1 as u16) << 8u16)) ^ (y ^ ((b2 as u16) << 8u16))))
        by (bit_vector);
    lemma_crc16_bits_xor_linear(x ^ ((b1 as u16) << 8u16), y ^ ((b2 as u16) << 8u16), 8nat);
}

proof fn lemma_crc16_low_byte_shift(lo: u16)
    requires
        (lo & 0xFF00u16) == 0u16,
    ensures
        crc16_byte_spec(lo, 0u8) == (lo << 8u16),
{
    assert((lo & 0xFF00u16) == 0u16 ==> ({
        let s0: u16 = lo ^ ((0u8 as u16) << 8u16);
        let s1: u16 = if (s0 & 0x8000u16) != 0u16 { (s0 << 1u16) ^ 0x8005u16 } else { s0 << 1u16 };
        let s2: u16 = if (s1 & 0x8000u16) != 0u16 { (s1 << 1u16) ^ 0x8005u16 } else { s1 << 1u16 };
        let s3: u16 = if (s2 & 0x8000u16) != 0u16 { (s2 << 1u16) ^ 0x8005u16 } else { s2 << 1u16 };
        let s4: u16 = if (s3 & 0x8000u16) != 0u16 { (s3 << 1u16) ^ 0x8005u16 } else { s3 << 1u16 };
        let s5: u16 = if (s4 & 0x8000u16) != 0u16 { (s4 << 1u16) ^ 0x8005u16 } else { s4 << 1u16 };
        let s6: u16 = if (s5 & 0x8000u16) != 0u16 { (s5 << 1u16) ^ 0x8005u16 } else { s5 << 1u16 };
        let s7: u16 = if (s6 & 0x8000u16) != 0u16 { (s6 << 1u16) ^ 0x8005u16 } else { s6 << 1u16 };
        let s8: u16 = if (s7 & 0x8000u16) != 0u16 { (s7 << 1u16) ^ 0x8005u16 } else { s7 << 1u16 };
        s8 == (lo << 8u16)
    })) by (bit_vector);
    // Unroll 8 steps of crc16_bits_spec
    let s0 = lo ^ ((0u8 as u16) << 8u16);
    assert(crc16_bits_spec(s0, 0nat) == s0);
    assert(crc16_bits_spec(s0, 1nat) == crc16_bit_spec(s0));
    assert(crc16_bits_spec(s0, 2nat) == crc16_bit_spec(crc16_bits_spec(s0, 1nat)));
    assert(crc16_bits_spec(s0, 3nat) == crc16_bit_spec(crc16_bits_spec(s0, 2nat)));
    assert(crc16_bits_spec(s0, 4nat) == crc16_bit_spec(crc16_bits_spec(s0, 3nat)));
    assert(crc16_bits_spec(s0, 5nat) == crc16_bit_spec(crc16_bits_spec(s0, 4nat)));
    assert(crc16_bits_spec(s0, 6nat) == crc16_bit_spec(crc16_bits_spec(s0, 5nat)));
    assert(crc16_bits_spec(s0, 7nat) == crc16_bit_spec(crc16_bits_spec(s0, 6nat)));
    assert(crc16_bits_spec(s0, 8nat) == crc16_bit_spec(crc16_bits_spec(s0, 7nat)));
}

pub proof fn lemma_crc16_byte_table0_identity(c: u16, b: u8)
    ensures
        crc16_byte_spec(c, b) == ((c << 8u16) ^ crc16_byte_spec(0u16, ((c >> 8u16) as u8) ^ b)),
{
    let lo: u16 = c & 0x00FFu16;
    let hi: u16 = c & 0xFF00u16;
    let idx: u8 = ((c >> 8u16) as u8) ^ b;
    assert((lo & 0xFF00u16) == 0u16) by (bit_vector) requires lo == (c & 0x00FFu16);
    assert((lo ^ hi) == c) by (bit_vector) requires lo == (c & 0x00FFu16) && hi == (c & 0xFF00u16);
    assert((0u8 ^ b) == b) by (bit_vector);
    assert((lo << 8u16) == (c << 8u16)) by (bit_vector) requires lo == (c & 0x00FFu16);
    assert((hi ^ ((b as u16) << 8u16)) == (0u16 ^ ((idx as u16) << 8u16))) by (bit_vector)
        requires hi == (c & 0xFF00u16) && idx == (((c >> 8u16) as u8) ^ b);
    lemma_crc16_byte_xor_linear(lo, hi, 0u8, b);
    lemma_crc16_low_byte_shift(lo);
}

proof fn lemma_crc16_byte_feed_zero_xor2(x: u16, y: u16)
    ensures
        crc16_byte_spec(x ^ y, 0u8) == (crc16_byte_spec(x, 0u8) ^ crc16_byte_spec(y, 0u8)),
{
    assert((0u8 ^ 0u8) == 0u8) by (bit_vector);
    lemma_crc16_byte_xor_linear(x, y, 0u8, 0u8);
}

proof fn lemma_crc16_byte_feed_b_xor(x: u16, b: u8)
    ensures
        crc16_byte_spec(x, b) == (crc16_byte_spec(x, 0u8) ^ crc16_byte_spec(0u16, b)),
{
    assert((x ^ 0u16) == x) by (bit_vector);
    assert((0u8 ^ b) == b) by (bit_vector);
    lemma_crc16_byte_xor_linear(x, 0u16, 0u8, b);
}

proof fn lemma_crc16_slice8_step(
    crc: u16,
    b0: u8,
    b1: u8,
    b2: u8,
    b3: u8,
    b4: u8,
    b5: u8,
    b6: u8,
    b7: u8,
)
    ensures
        ({
            let s1 = crc16_byte_spec(crc, b0);
            let s2 = crc16_byte_spec(s1, b1);
            let s3 = crc16_byte_spec(s2, b2);
            let s4 = crc16_byte_spec(s3, b3);
            let s5 = crc16_byte_spec(s4, b4);
            let s6 = crc16_byte_spec(s5, b5);
            let s7 = crc16_byte_spec(s6, b6);
            let s8 = crc16_byte_spec(s7, b7);
            let c0: u16 = crc ^ (((b0 as u16) << 8u16) | (b1 as u16));
            let h: u8 = (c0 >> 8u16) as u8;
            let l: u8 = (c0 & 0xFFu16) as u8;
            s8 == (crc16_slice_spec(7nat, h)
                ^ crc16_slice_spec(6nat, l)
                ^ crc16_slice_spec(5nat, b2)
                ^ crc16_slice_spec(4nat, b3)
                ^ crc16_slice_spec(3nat, b4)
                ^ crc16_slice_spec(2nat, b5)
                ^ crc16_slice_spec(1nat, b6)
                ^ crc16_slice_spec(0nat, b7))
        }),
{
    let c0: u16 = crc ^ (((b0 as u16) << 8u16) | (b1 as u16));
    let h: u8 = (c0 >> 8u16) as u8;
    let l: u8 = (c0 & 0xFFu16) as u8;

    assert((((crc >> 8u16) as u8) ^ b0) == h) by (bit_vector)
        requires c0 == (crc ^ (((b0 as u16) << 8u16) | (b1 as u16))) && h == ((c0 >> 8u16) as u8);
    assert((((crc << 8u16) >> 8u16) as u8 ^ b1) == l) by (bit_vector)
        requires c0 == (crc ^ (((b0 as u16) << 8u16) | (b1 as u16))) && l == ((c0 & 0xFFu16) as u8);
    assert(((crc << 8u16) << 8u16) == 0u16) by (bit_vector);

    let s1 = crc16_byte_spec(crc, b0);
    lemma_crc16_byte_table0_identity(crc, b0);
    assert(s1 == ((crc << 8u16) ^ crc16_slice_spec(0nat, h)));

    let s2 = crc16_byte_spec(s1, b1);
    assert((b1 ^ 0u8) == b1) by (bit_vector);
    lemma_crc16_byte_xor_linear(crc << 8u16, crc16_slice_spec(0nat, h), b1, 0u8);
    lemma_crc16_byte_table0_identity(crc << 8u16, b1);
    let t0_l: u16 = crc16_slice_spec(0nat, l);
    let t1_h: u16 = crc16_slice_spec(1nat, h);
    assert((0u16 ^ t0_l) == t0_l) by (bit_vector);
    assert(crc16_byte_spec(crc << 8u16, b1) == t0_l);
    assert((t0_l ^ t1_h) == (t1_h ^ t0_l)) by (bit_vector);
    assert(s2 == (t1_h ^ t0_l));

    let s3 = crc16_byte_spec(s2, b2);
    lemma_crc16_byte_feed_b_xor(s2, b2);
    lemma_crc16_byte_feed_zero_xor2(crc16_slice_spec(1nat, h), crc16_slice_spec(0nat, l));
    assert(s3 == (crc16_slice_spec(2nat, h) ^ crc16_slice_spec(1nat, l) ^ crc16_slice_spec(0nat, b2)));

    let s4 = crc16_byte_spec(s3, b3);
    lemma_crc16_byte_feed_b_xor(s3, b3);
    lemma_crc16_byte_feed_zero_xor2(
        crc16_slice_spec(2nat, h) ^ crc16_slice_spec(1nat, l),
        crc16_slice_spec(0nat, b2),
    );
    lemma_crc16_byte_feed_zero_xor2(crc16_slice_spec(2nat, h), crc16_slice_spec(1nat, l));
    assert(s4 == (crc16_slice_spec(3nat, h) ^ crc16_slice_spec(2nat, l)
        ^ crc16_slice_spec(1nat, b2) ^ crc16_slice_spec(0nat, b3)));

    let s5 = crc16_byte_spec(s4, b4);
    lemma_crc16_byte_feed_b_xor(s4, b4);
    lemma_crc16_byte_feed_zero_xor2(
        crc16_slice_spec(3nat, h) ^ crc16_slice_spec(2nat, l) ^ crc16_slice_spec(1nat, b2),
        crc16_slice_spec(0nat, b3),
    );
    lemma_crc16_byte_feed_zero_xor2(
        crc16_slice_spec(3nat, h) ^ crc16_slice_spec(2nat, l),
        crc16_slice_spec(1nat, b2),
    );
    lemma_crc16_byte_feed_zero_xor2(crc16_slice_spec(3nat, h), crc16_slice_spec(2nat, l));
    assert(s5 == (crc16_slice_spec(4nat, h) ^ crc16_slice_spec(3nat, l)
        ^ crc16_slice_spec(2nat, b2) ^ crc16_slice_spec(1nat, b3) ^ crc16_slice_spec(0nat, b4)));

    let s6 = crc16_byte_spec(s5, b5);
    lemma_crc16_byte_feed_b_xor(s5, b5);
    lemma_crc16_byte_feed_zero_xor2(
        crc16_slice_spec(4nat, h) ^ crc16_slice_spec(3nat, l)
            ^ crc16_slice_spec(2nat, b2) ^ crc16_slice_spec(1nat, b3),
        crc16_slice_spec(0nat, b4),
    );
    lemma_crc16_byte_feed_zero_xor2(
        crc16_slice_spec(4nat, h) ^ crc16_slice_spec(3nat, l) ^ crc16_slice_spec(2nat, b2),
        crc16_slice_spec(1nat, b3),
    );
    lemma_crc16_byte_feed_zero_xor2(
        crc16_slice_spec(4nat, h) ^ crc16_slice_spec(3nat, l),
        crc16_slice_spec(2nat, b2),
    );
    lemma_crc16_byte_feed_zero_xor2(crc16_slice_spec(4nat, h), crc16_slice_spec(3nat, l));
    assert(s6 == (crc16_slice_spec(5nat, h) ^ crc16_slice_spec(4nat, l)
        ^ crc16_slice_spec(3nat, b2) ^ crc16_slice_spec(2nat, b3)
        ^ crc16_slice_spec(1nat, b4) ^ crc16_slice_spec(0nat, b5)));

    let s7 = crc16_byte_spec(s6, b6);
    lemma_crc16_byte_feed_b_xor(s6, b6);
    lemma_crc16_byte_feed_zero_xor2(
        crc16_slice_spec(5nat, h) ^ crc16_slice_spec(4nat, l)
            ^ crc16_slice_spec(3nat, b2) ^ crc16_slice_spec(2nat, b3) ^ crc16_slice_spec(1nat, b4),
        crc16_slice_spec(0nat, b5),
    );
    lemma_crc16_byte_feed_zero_xor2(
        crc16_slice_spec(5nat, h) ^ crc16_slice_spec(4nat, l)
            ^ crc16_slice_spec(3nat, b2) ^ crc16_slice_spec(2nat, b3),
        crc16_slice_spec(1nat, b4),
    );
    lemma_crc16_byte_feed_zero_xor2(
        crc16_slice_spec(5nat, h) ^ crc16_slice_spec(4nat, l) ^ crc16_slice_spec(3nat, b2),
        crc16_slice_spec(2nat, b3),
    );
    lemma_crc16_byte_feed_zero_xor2(
        crc16_slice_spec(5nat, h) ^ crc16_slice_spec(4nat, l),
        crc16_slice_spec(3nat, b2),
    );
    lemma_crc16_byte_feed_zero_xor2(crc16_slice_spec(5nat, h), crc16_slice_spec(4nat, l));
    assert(s7 == (crc16_slice_spec(6nat, h) ^ crc16_slice_spec(5nat, l)
        ^ crc16_slice_spec(4nat, b2) ^ crc16_slice_spec(3nat, b3)
        ^ crc16_slice_spec(2nat, b4) ^ crc16_slice_spec(1nat, b5) ^ crc16_slice_spec(0nat, b6)));

    let s8 = crc16_byte_spec(s7, b7);
    lemma_crc16_byte_feed_b_xor(s7, b7);
    lemma_crc16_byte_feed_zero_xor2(
        crc16_slice_spec(6nat, h) ^ crc16_slice_spec(5nat, l)
            ^ crc16_slice_spec(4nat, b2) ^ crc16_slice_spec(3nat, b3)
            ^ crc16_slice_spec(2nat, b4) ^ crc16_slice_spec(1nat, b5),
        crc16_slice_spec(0nat, b6),
    );
    lemma_crc16_byte_feed_zero_xor2(
        crc16_slice_spec(6nat, h) ^ crc16_slice_spec(5nat, l)
            ^ crc16_slice_spec(4nat, b2) ^ crc16_slice_spec(3nat, b3) ^ crc16_slice_spec(2nat, b4),
        crc16_slice_spec(1nat, b5),
    );
    lemma_crc16_byte_feed_zero_xor2(
        crc16_slice_spec(6nat, h) ^ crc16_slice_spec(5nat, l)
            ^ crc16_slice_spec(4nat, b2) ^ crc16_slice_spec(3nat, b3),
        crc16_slice_spec(2nat, b4),
    );
    lemma_crc16_byte_feed_zero_xor2(
        crc16_slice_spec(6nat, h) ^ crc16_slice_spec(5nat, l) ^ crc16_slice_spec(4nat, b2),
        crc16_slice_spec(3nat, b3),
    );
    lemma_crc16_byte_feed_zero_xor2(
        crc16_slice_spec(6nat, h) ^ crc16_slice_spec(5nat, l),
        crc16_slice_spec(4nat, b2),
    );
    lemma_crc16_byte_feed_zero_xor2(crc16_slice_spec(6nat, h), crc16_slice_spec(5nat, l));
}

proof fn lemma_crc8_seq_push(crc: u8, s: Seq<u8>, b: u8)
    ensures
        crc8_seq_spec(crc, s.push(b)) == crc8_byte_spec(crc8_seq_spec(crc, s), b),
{
    assert(s.push(b).drop_last() =~= s);
    assert(s.push(b).last() == b);
}

proof fn lemma_crc16_seq_push(crc: u16, s: Seq<u8>, b: u8)
    ensures
        crc16_seq_spec(crc, s.push(b)) == crc16_byte_spec(crc16_seq_spec(crc, s), b),
{
    assert(s.push(b).drop_last() =~= s);
    assert(s.push(b).last() == b);
}

// =========================================================================
// MD5 LE Sample Packing Specifications
// =========================================================================

pub open spec fn sample_le_byte_spec(sample: i32, b: nat) -> u8 {
    (((sample as u32) >> ((8 * b) as u32)) & 0xFFu32) as u8
}

pub open spec fn pack_one_sample_spec(sample: i32, byte_w: nat) -> Seq<u8> {
    Seq::new(byte_w, |b: int| sample_le_byte_spec(sample, b as nat))
}

pub open spec fn pack_frame_prefix_spec(
    channels: Seq<Seq<i32>>,
    s: nat,
    ch_end: nat,
    byte_w: nat,
) -> Seq<u8>
    decreases ch_end,
{
    if ch_end == 0 {
        Seq::empty()
    } else {
        let prev = (ch_end - 1) as nat;
        pack_frame_prefix_spec(channels, s, prev, byte_w)
            + pack_one_sample_spec(channels[prev as int][s as int], byte_w)
    }
}

pub open spec fn pack_samples_prefix_spec(
    channels: Seq<Seq<i32>>,
    s_end: nat,
    byte_w: nat,
) -> Seq<u8>
    decreases s_end,
{
    if s_end == 0 {
        Seq::empty()
    } else {
        let prev = (s_end - 1) as nat;
        pack_samples_prefix_spec(channels, prev, byte_w)
            + pack_frame_prefix_spec(channels, prev, channels.len(), byte_w)
    }
}

proof fn lemma_pack_samples_empty_channels(
    channels: Seq<Seq<i32>>,
    s_end: nat,
    byte_w: nat,
)
    requires
        channels.len() == 0,
    ensures
        pack_samples_prefix_spec(channels, s_end, byte_w) =~= Seq::empty(),
    decreases s_end,
{
    if s_end > 0 {
        let prev = (s_end - 1) as nat;
        lemma_pack_samples_empty_channels(channels, prev, byte_w);
        assert(pack_frame_prefix_spec(channels, prev, 0nat, byte_w) =~= Seq::empty());
    }
}

pub open spec fn pack_samples_le_spec(channels: Seq<Seq<i32>>, samples: nat, bps: u32) -> Seq<u8> {
    pack_samples_prefix_spec(channels, samples, ((bps as nat) + 7) / 8)
}

} // verus!

// =========================================================================
// Verified Compile-Time CRC-8 & CRC-16 Slice-by-8 Table Builders
// =========================================================================

#[cfg_attr(verus_only, verus_spec(t =>
    ensures forall|i: int| 0 <= i < 256 ==> #[trigger] t[i] == crc8_byte_spec(0u8, i as u8),
))]
const fn build_crc8_table() -> [u8; 256] {
    let mut t = [0u8; 256];
    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            i <= 256,
            forall|j: int| 0 <= j < i ==> #[trigger] t[j] == crc8_byte_spec(0u8, j as u8),
        decreases 256 - i,
    ))]
    while i < 256 {
        let mut c: u8 = i as u8;
        proof! {
            assert((0u8 ^ (i as u8)) == (i as u8)) by (bit_vector);
        }
        let mut bit: u32 = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant
                bit <= 8,
                c == crc8_bits_spec(0u8 ^ (i as u8), bit as nat),
            decreases 8 - bit,
        ))]
        while bit < 8 {
            if (c & 0x80) != 0 {
                c = (c << 1) ^ 0x07;
            } else {
                c <<= 1;
            }
            bit += 1;
        }
        t[i] = c;
        i += 1;
    }
    t
}

#[cfg_attr(verus_only, verus_spec(t =>
    ensures
        forall|r: int, i: int| 0 <= r < 8 && 0 <= i < 256
            ==> #[trigger] t[r][i] == crc16_slice_spec(r as nat, i as u8),
))]
const fn build_crc16_table() -> [[u16; 256]; 8] {
    let mut t = [[0u16; 256]; 8];

    // Row 0: direct GF(2) bitwise polynomial division for each byte 0..256
    let mut row0 = [0u16; 256];
    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            i <= 256,
            forall|j: int| 0 <= j < i ==> #[trigger] row0[j] == crc16_slice_spec(0nat, j as u8),
        decreases 256 - i,
    ))]
    while i < 256 {
        let mut c: u16 = (i as u16) << 8;
        proof! {
            assert((0u16 ^ ((i as u8 as u16) << 8u16)) == ((i as u16) << 8u16)) by (bit_vector);
        }
        let mut bit: u32 = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant
                bit <= 8,
                c == crc16_bits_spec(0u16 ^ ((i as u8 as u16) << 8u16), bit as nat),
            decreases 8 - bit,
        ))]
        while bit < 8 {
            if (c & 0x8000) != 0 {
                c = (c << 1) ^ 0x8005;
            } else {
                c <<= 1;
            }
            bit += 1;
        }
        row0[i] = c;
        i += 1;
    }
    t[0] = row0;

    // Rows 1..8: t[r][i] = crc16_byte(t[r-1][i], 0) = (prev << 8) ^ row0[prev >> 8]
    let mut r: usize = 1;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            1 <= r && r <= 8,
            forall|j: int| 0 <= j < 256 ==> #[trigger] row0[j] == crc16_slice_spec(0nat, j as u8),
            forall|rk: int, j: int| 0 <= rk < r && 0 <= j < 256
                ==> #[trigger] t[rk][j] == crc16_slice_spec(rk as nat, j as u8),
        decreases 8 - r,
    ))]
    while r < 8 {
        let mut row = [0u16; 256];
        let mut j: usize = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant
                1 <= r && r < 8,
                j <= 256,
                forall|k: int| 0 <= k < 256 ==> #[trigger] row0[k] == crc16_slice_spec(0nat, k as u8),
                forall|rk: int, k: int| 0 <= rk < r && 0 <= k < 256
                    ==> #[trigger] t[rk][k] == crc16_slice_spec(rk as nat, k as u8),
                forall|k: int| 0 <= k < j ==> #[trigger] row[k] == crc16_slice_spec(r as nat, k as u8),
            decreases 256 - j,
        ))]
        while j < 256 {
            let prev = t[r - 1][j];
            let hi = (prev >> 8) as u8;
            let val = (prev << 8) ^ row0[hi as usize];
            proof! {
                lemma_crc16_byte_table0_identity(prev, 0u8);
                assert((((prev >> 8u16) as u8) ^ 0u8) == ((prev >> 8u16) as u8)) by (bit_vector);
                assert(t[(r - 1) as int][j as int] == crc16_slice_spec((r - 1) as nat, j as u8));
                assert(row0[hi as int] == crc16_slice_spec(0nat, hi));
            }
            row[j] = val;
            j += 1;
        }
        t[r] = row;
        r += 1;
    }

    t
}

/// Compile-time evaluated CRC-8 lookup table (`0x07`, 256 bytes in `.rodata`).
#[cfg_attr(verus_only, verus_spec(
    ensures forall|i: int| 0 <= i < 256 ==> #[trigger] CRC8_TABLE[i] == crc8_byte_spec(0u8, i as u8),
))]
static CRC8_TABLE: [u8; 256] = build_crc8_table();

/// Compile-time evaluated CRC-16 slice-by-8 lookup table (`0x8005`, 8×256 entries in `.rodata`).
#[cfg_attr(verus_only, verus_spec(
    ensures forall|r: int, i: int| 0 <= r < 8 && 0 <= i < 256
        ==> #[trigger] CRC16_TABLE[r][i] == crc16_slice_spec(r as nat, i as u8),
))]
static CRC16_TABLE: [[u16; 256]; 8] = build_crc16_table();

/// Updates a running CRC-8 (`0x07`, MSB-first) with a single byte.
#[cfg_attr(verus_only, verus_spec(r =>
    ensures r == crc8_byte_spec(crc, byte),
))]
#[inline(always)]
pub fn crc8_update(crc: u8, byte: u8) -> u8 {
    let idx = crc ^ byte;
    let r = CRC8_TABLE[idx as usize];
    proof! {
        lemma_crc8_table_identity(crc, byte);
    }
    r
}

/// Computes the FLAC CRC-8 (`0x07`, init `0`) over `data`.
#[cfg_attr(verus_only, verus_spec(r =>
    ensures r == crc8_seq_spec(0u8, data@),
))]
pub fn crc8(data: &[u8]) -> u8 {
    let mut crc: u8 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            i <= data@.len(),
            crc == crc8_seq_spec(0u8, data@.subrange(0, i as int)),
        decreases data@.len() - i,
    ))]
    while i < data.len() {
        let b = data[i];
        proof! {
            let prev = data@.subrange(0, i as int);
            assert(data@.subrange(0, (i + 1) as int) =~= prev.push(b));
            lemma_crc8_seq_push(0u8, prev, b);
        }
        crc = crc8_update(crc, b);
        i += 1;
    }
    proof! {
        assert(data@.subrange(0, data@.len() as int) =~= data@);
    }
    crc
}

/// Updates a running CRC-16 (`0x8005`, MSB-first) with a single byte.
#[cfg_attr(verus_only, verus_spec(r =>
    ensures r == crc16_byte_spec(crc, byte),
))]
#[inline(always)]
pub fn crc16_update(crc: u16, byte: u8) -> u16 {
    let idx: u8 = ((crc >> 8) as u8) ^ byte;
    let r = (crc << 8) ^ CRC16_TABLE[0][idx as usize];
    proof! {
        lemma_crc16_byte_table0_identity(crc, byte);
    }
    r
}

/// Updates a running CRC-16 (`0x8005`, MSB-first) over `data` using slice-by-8 acceleration.
#[cfg_attr(verus_only, verus_spec(r =>
    ensures r == crc16_seq_spec(init_crc, data@),
))]
pub fn crc16_update_slice(init_crc: u16, data: &[u8]) -> u16 {
    let mut crc: u16 = init_crc;
    let mut i: usize = 0;

    if data.len() >= 8 {
        let limit = data.len() - 7;
        #[cfg_attr(verus_only, verus_spec(
            invariant
                i <= data@.len(),
                limit == data@.len() - 7,
                crc == crc16_seq_spec(init_crc, data@.subrange(0, i as int)),
            decreases data@.len() - i,
        ))]
        while i < limit {
            let b0 = data[i];
            let b1 = data[i + 1];
            let b2 = data[i + 2];
            let b3 = data[i + 3];
            let b4 = data[i + 4];
            let b5 = data[i + 5];
            let b6 = data[i + 6];
            let b7 = data[i + 7];

            let c0 = crc ^ (((b0 as u16) << 8) | (b1 as u16));
            let h = (c0 >> 8) as u8;
            let l = (c0 & 0xFF) as u8;
            let next_crc = CRC16_TABLE[7][h as usize]
                ^ CRC16_TABLE[6][l as usize]
                ^ CRC16_TABLE[5][b2 as usize]
                ^ CRC16_TABLE[4][b3 as usize]
                ^ CRC16_TABLE[3][b4 as usize]
                ^ CRC16_TABLE[2][b5 as usize]
                ^ CRC16_TABLE[1][b6 as usize]
                ^ CRC16_TABLE[0][b7 as usize];

            proof! {
                let p0 = data@.subrange(0, i as int);
                let p1 = data@.subrange(0, (i + 1) as int);
                let p2 = data@.subrange(0, (i + 2) as int);
                let p3 = data@.subrange(0, (i + 3) as int);
                let p4 = data@.subrange(0, (i + 4) as int);
                let p5 = data@.subrange(0, (i + 5) as int);
                let p6 = data@.subrange(0, (i + 6) as int);
                let p7 = data@.subrange(0, (i + 7) as int);
                let p8 = data@.subrange(0, (i + 8) as int);
                assert(p1 =~= p0.push(b0));
                assert(p2 =~= p1.push(b1));
                assert(p3 =~= p2.push(b2));
                assert(p4 =~= p3.push(b3));
                assert(p5 =~= p4.push(b4));
                assert(p6 =~= p5.push(b5));
                assert(p7 =~= p6.push(b6));
                assert(p8 =~= p7.push(b7));
                lemma_crc16_seq_push(init_crc, p0, b0);
                lemma_crc16_seq_push(init_crc, p1, b1);
                lemma_crc16_seq_push(init_crc, p2, b2);
                lemma_crc16_seq_push(init_crc, p3, b3);
                lemma_crc16_seq_push(init_crc, p4, b4);
                lemma_crc16_seq_push(init_crc, p5, b5);
                lemma_crc16_seq_push(init_crc, p6, b6);
                lemma_crc16_seq_push(init_crc, p7, b7);
                lemma_crc16_slice8_step(crc, b0, b1, b2, b3, b4, b5, b6, b7);
            }

            crc = next_crc;
            i += 8;
        }
    }

    #[cfg_attr(verus_only, verus_spec(
        invariant
            i <= data@.len(),
            crc == crc16_seq_spec(init_crc, data@.subrange(0, i as int)),
        decreases data@.len() - i,
    ))]
    while i < data.len() {
        let b = data[i];
        proof! {
            let prev = data@.subrange(0, i as int);
            assert(data@.subrange(0, (i + 1) as int) =~= prev.push(b));
            lemma_crc16_seq_push(init_crc, prev, b);
        }
        crc = crc16_update(crc, b);
        i += 1;
    }

    proof! {
        assert(data@.subrange(0, data@.len() as int) =~= data@);
    }
    crc
}

/// Computes the FLAC CRC-16 (`0x8005`, init `0`) over `data` using slice-by-8 acceleration.
#[cfg_attr(verus_only, verus_spec(r =>
    ensures r == crc16_seq_spec(0u16, data@),
))]
#[inline(always)]
pub fn crc16(data: &[u8]) -> u16 {
    crc16_update_slice(0, data)
}

// =========================================================================
// Pure-Rust RFC 1321 MD5 + FLAC LE Sample Packer
// =========================================================================

#[cfg_attr(verus_only, verus_spec(r =>
    requires 1 <= s && s <= 31,
))]
#[inline(always)]
fn rotl32(v: u32, s: u32) -> u32 {
    (v << s) | (v >> (32 - s))
}

#[cfg_attr(verus_only, verus_verify)]
#[inline(always)]
fn md5_f1(x: u32, y: u32, z: u32) -> u32 {
    z ^ (x & (y ^ z))
}

#[cfg_attr(verus_only, verus_verify)]
#[inline(always)]
fn md5_f2(x: u32, y: u32, z: u32) -> u32 {
    y ^ (z & (x ^ y))
}

#[cfg_attr(verus_only, verus_verify)]
#[inline(always)]
fn md5_f3(x: u32, y: u32, z: u32) -> u32 {
    x ^ y ^ z
}

#[cfg_attr(verus_only, verus_verify)]
#[inline(always)]
fn md5_f4(x: u32, y: u32, z: u32) -> u32 {
    y ^ (x | !z)
}

#[cfg_attr(verus_only, verus_spec(r =>
    requires 1 <= s && s <= 31,
))]
#[inline(always)]
fn md5_step1(w: u32, x: u32, y: u32, z: u32, m: u32, k: u32, s: u32) -> u32 {
    let t = w.wrapping_add(md5_f1(x, y, z)).wrapping_add(m).wrapping_add(k);
    rotl32(t, s).wrapping_add(x)
}

#[cfg_attr(verus_only, verus_spec(r =>
    requires 1 <= s && s <= 31,
))]
#[inline(always)]
fn md5_step2(w: u32, x: u32, y: u32, z: u32, m: u32, k: u32, s: u32) -> u32 {
    let t = w.wrapping_add(md5_f2(x, y, z)).wrapping_add(m).wrapping_add(k);
    rotl32(t, s).wrapping_add(x)
}

#[cfg_attr(verus_only, verus_spec(r =>
    requires 1 <= s && s <= 31,
))]
#[inline(always)]
fn md5_step3(w: u32, x: u32, y: u32, z: u32, m: u32, k: u32, s: u32) -> u32 {
    let t = w.wrapping_add(md5_f3(x, y, z)).wrapping_add(m).wrapping_add(k);
    rotl32(t, s).wrapping_add(x)
}

#[cfg_attr(verus_only, verus_spec(r =>
    requires 1 <= s && s <= 31,
))]
#[inline(always)]
fn md5_step4(w: u32, x: u32, y: u32, z: u32, m: u32, k: u32, s: u32) -> u32 {
    let t = w.wrapping_add(md5_f4(x, y, z)).wrapping_add(m).wrapping_add(k);
    rotl32(t, s).wrapping_add(x)
}

#[cfg_attr(verus_only, verus_spec(
    requires
        off <= block@.len(),
        block@.len() - off >= 64,
))]
fn md5_transform(state: &mut [u32; 4], block: &[u8], off: usize) {
    if off > block.len() || block.len() - off < 64 {
        return;
    }
    let blk = match block.get(off..off + 64) {
        Some(s) => s,
        None => return,
    };
    let mut m = [0u32; 16];
    let mut j: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            j <= 16,
            blk@.len() == 64,
        decreases 16 - j,
    ))]
    while j < 16 {
        let base = j * 4;
        let b0 = blk[base] as u32;
        let b1 = (blk[base + 1] as u32) << 8;
        let b2 = (blk[base + 2] as u32) << 16;
        let b3 = (blk[base + 3] as u32) << 24;
        m[j] = b0 | b1 | b2 | b3;
        j += 1;
    }

    let mut a = state[0];
    let mut b = state[1];
    let mut c = state[2];
    let mut d = state[3];

    // Round 1
    a = md5_step1(a, b, c, d, m[0], 0xd76a_a478, 7);
    d = md5_step1(d, a, b, c, m[1], 0xe8c7_b756, 12);
    c = md5_step1(c, d, a, b, m[2], 0x2420_70db, 17);
    b = md5_step1(b, c, d, a, m[3], 0xc1bd_ceee, 22);
    a = md5_step1(a, b, c, d, m[4], 0xf57c_0faf, 7);
    d = md5_step1(d, a, b, c, m[5], 0x4787_c62a, 12);
    c = md5_step1(c, d, a, b, m[6], 0xa830_4613, 17);
    b = md5_step1(b, c, d, a, m[7], 0xfd46_9501, 22);
    a = md5_step1(a, b, c, d, m[8], 0x6980_98d8, 7);
    d = md5_step1(d, a, b, c, m[9], 0x8b44_f7af, 12);
    c = md5_step1(c, d, a, b, m[10], 0xffff_5bb1, 17);
    b = md5_step1(b, c, d, a, m[11], 0x895c_d7be, 22);
    a = md5_step1(a, b, c, d, m[12], 0x6b90_1122, 7);
    d = md5_step1(d, a, b, c, m[13], 0xfd98_7193, 12);
    c = md5_step1(c, d, a, b, m[14], 0xa679_438e, 17);
    b = md5_step1(b, c, d, a, m[15], 0x49b4_0821, 22);

    // Round 2
    a = md5_step2(a, b, c, d, m[1], 0xf61e_2562, 5);
    d = md5_step2(d, a, b, c, m[6], 0xc040_b340, 9);
    c = md5_step2(c, d, a, b, m[11], 0x265e_5a51, 14);
    b = md5_step2(b, c, d, a, m[0], 0xe9b6_c7aa, 20);
    a = md5_step2(a, b, c, d, m[5], 0xd62f_105d, 5);
    d = md5_step2(d, a, b, c, m[10], 0x0244_1453, 9);
    c = md5_step2(c, d, a, b, m[15], 0xd8a1_e681, 14);
    b = md5_step2(b, c, d, a, m[4], 0xe7d3_fbc8, 20);
    a = md5_step2(a, b, c, d, m[9], 0x21e1_cde6, 5);
    d = md5_step2(d, a, b, c, m[14], 0xc337_07d6, 9);
    c = md5_step2(c, d, a, b, m[3], 0xf4d5_0d87, 14);
    b = md5_step2(b, c, d, a, m[8], 0x455a_14ed, 20);
    a = md5_step2(a, b, c, d, m[13], 0xa9e3_e905, 5);
    d = md5_step2(d, a, b, c, m[2], 0xfcef_a3f8, 9);
    c = md5_step2(c, d, a, b, m[7], 0x676f_02d9, 14);
    b = md5_step2(b, c, d, a, m[12], 0x8d2a_4c8a, 20);

    // Round 3
    a = md5_step3(a, b, c, d, m[5], 0xfffa_3942, 4);
    d = md5_step3(d, a, b, c, m[8], 0x8771_f681, 11);
    c = md5_step3(c, d, a, b, m[11], 0x6d9d_6122, 16);
    b = md5_step3(b, c, d, a, m[14], 0xfde5_380c, 23);
    a = md5_step3(a, b, c, d, m[1], 0xa4be_ea44, 4);
    d = md5_step3(d, a, b, c, m[4], 0x4bde_cfa9, 11);
    c = md5_step3(c, d, a, b, m[7], 0xf6bb_4b60, 16);
    b = md5_step3(b, c, d, a, m[10], 0xbebf_bc70, 23);
    a = md5_step3(a, b, c, d, m[13], 0x289b_7ec6, 4);
    d = md5_step3(d, a, b, c, m[0], 0xeaa1_27fa, 11);
    c = md5_step3(c, d, a, b, m[3], 0xd4ef_3085, 16);
    b = md5_step3(b, c, d, a, m[6], 0x0488_1d05, 23);
    a = md5_step3(a, b, c, d, m[9], 0xd9d4_d039, 4);
    d = md5_step3(d, a, b, c, m[12], 0xe6db_99e5, 11);
    c = md5_step3(c, d, a, b, m[15], 0x1fa2_7cf8, 16);
    b = md5_step3(b, c, d, a, m[2], 0xc4ac_5665, 23);

    // Round 4
    a = md5_step4(a, b, c, d, m[0], 0xf429_2244, 6);
    d = md5_step4(d, a, b, c, m[7], 0x432a_ff97, 10);
    c = md5_step4(c, d, a, b, m[14], 0xab94_23a7, 15);
    b = md5_step4(b, c, d, a, m[5], 0xfc93_a039, 21);
    a = md5_step4(a, b, c, d, m[12], 0x655b_59c3, 6);
    d = md5_step4(d, a, b, c, m[3], 0x8f0c_cc92, 10);
    c = md5_step4(c, d, a, b, m[10], 0xffef_f47d, 15);
    b = md5_step4(b, c, d, a, m[1], 0x8584_5dd1, 21);
    a = md5_step4(a, b, c, d, m[8], 0x6fa8_7e4f, 6);
    d = md5_step4(d, a, b, c, m[15], 0xfe2c_e6e0, 10);
    c = md5_step4(c, d, a, b, m[6], 0xa301_4314, 15);
    b = md5_step4(b, c, d, a, m[13], 0x4e08_11a1, 21);
    a = md5_step4(a, b, c, d, m[4], 0xf753_7e82, 6);
    d = md5_step4(d, a, b, c, m[11], 0xbd3a_f235, 10);
    c = md5_step4(c, d, a, b, m[2], 0x2ad7_d2bb, 15);
    b = md5_step4(b, c, d, a, m[9], 0xeb86_d391, 21);

    state[0] = state[0].wrapping_add(a);
    state[1] = state[1].wrapping_add(b);
    state[2] = state[2].wrapping_add(c);
    state[3] = state[3].wrapping_add(d);
}

#[cfg_attr(verus_only, verus_spec(
    requires
        1 <= byte_w && byte_w <= 4,
        off <= 252,
    ensures
        forall|j: int| 0 <= j < 256 && (j < off || j >= off + byte_w)
            ==> final(out)@[j] == old(out)@[j],
        forall|b: int| 0 <= b < byte_w
            ==> #[trigger] final(out)@[off + b] == sample_le_byte_spec(sample, b as nat),
))]
#[inline(always)]
fn pack_sample_le(sample: i32, byte_w: usize, out: &mut [u8; 256], off: usize) {
    let u = sample as u32;
    if off <= 252 {
        out[off] = (u & 0xFF) as u8;
        proof! {
            assert((u >> 0u32) == u) by (bit_vector);
        }
        if byte_w >= 2 {
            out[off + 1] = ((u >> 8) & 0xFF) as u8;
        }
        if byte_w >= 3 {
            out[off + 2] = ((u >> 16) & 0xFF) as u8;
        }
        if byte_w == 4 {
            out[off + 3] = ((u >> 24) & 0xFF) as u8;
        }
    }
}

/// Pure-Rust RFC 1321 MD5 hasher with FLAC little-endian sign-extended sample accumulation.
#[cfg_attr(verus_only, verus_verify)]
#[derive(Clone)]
pub struct Md5Hasher {
    state: [u32; 4],
    total_bytes: u64,
    buf: [u8; 64],
    buf_len: usize,
    #[cfg(verus_only)]
    ghost_bytes: Ghost<Seq<u8>>,
}

verus! {

impl Md5Hasher {
    pub closed spec fn well_formed(&self) -> bool {
        self.buf_len < 64
    }

    pub closed spec fn bytes_view(&self) -> Seq<u8> {
        self.ghost_bytes@
    }
}

#[inline(always)]
fn empty_ghost_bytes() -> (r: Ghost<Seq<u8>>)
    ensures r@ =~= Seq::empty(),
{
    Ghost(Seq::empty())
}

} // verus!

#[cfg_attr(verus_only, verus_verify)]
impl Default for Md5Hasher {
    #[cfg_attr(verus_only, verus_spec(r =>
        ensures
            r.well_formed(),
            r.bytes_view() =~= Seq::empty(),
    ))]
    fn default() -> Self {
        Self::new()
    }
}

#[cfg_attr(verus_only, verus_verify)]
impl Md5Hasher {
    /// Creates a new MD5 hasher initialized to the RFC 1321 IV.
    #[cfg_attr(verus_only, verus_spec(r =>
        ensures
            r.well_formed(),
            r.bytes_view() =~= Seq::empty(),
    ))]
    pub fn new() -> Self {
        Self {
            state: [0x6745_2301, 0xefcd_ab89, 0x98ba_dcfe, 0x1032_5476],
            total_bytes: 0,
            buf: [0u8; 64],
            buf_len: 0,
            #[cfg(verus_only)]
            ghost_bytes: empty_ghost_bytes(),
        }
    }

    /// Feeds raw bytes into the MD5 hasher.
    #[cfg_attr(verus_only, verus_spec(
        requires old(self).well_formed(),
        ensures
            final(self).well_formed(),
            final(self).bytes_view() =~= old(self).bytes_view() + data@,
    ))]
    pub fn update(&mut self, data: &[u8]) {
        if data.is_empty() || self.buf_len >= 64 {
            proof! {
                assert(self.buf_len < 64);
                assert(data@ =~= Seq::empty());
                assert(self.ghost_bytes@ + Seq::empty() =~= self.ghost_bytes@);
            }
            return;
        }

        self.total_bytes = self.total_bytes.wrapping_add(data.len() as u64);
        let mut pos: usize = 0;

        if self.buf_len > 0 {
            let space = 64 - self.buf_len;
            let take = if data.len() < space { data.len() } else { space };
            let mut k: usize = 0;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    k <= take,
                    take <= data@.len(),
                    self.buf_len < 64,
                    self.buf_len + take <= 64,
                decreases take - k,
            ))]
            while k < take {
                let dst_idx = self.buf_len + k;
                if dst_idx < 64 && k < data.len() {
                    self.buf[dst_idx] = data[k];
                }
                k += 1;
            }
            self.buf_len += take;
            pos = take;
            if self.buf_len == 64 {
                md5_transform(&mut self.state, &self.buf, 0);
                self.buf_len = 0;
            }
        }

        let data_len = data.len();
        if data_len >= 64 {
            let limit = data_len - 63;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    pos <= data_len,
                    data_len == data@.len(),
                    limit == data_len - 63,
                    self.buf_len < 64,
                decreases data_len - pos,
            ))]
            while pos < limit {
                md5_transform(&mut self.state, data, pos);
                pos += 64;
            }
        }

        let mut k: usize = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant
                pos <= data@.len(),
                k + (data@.len() - pos) < 64,
                self.buf_len < 64,
            decreases data@.len() - pos,
        ))]
        while pos < data.len() && k < 64 {
            self.buf[k] = data[pos];
            pos += 1;
            k += 1;
        }
        if k > 0 {
            self.buf_len = k;
        }

        proof! {
            self.ghost_bytes = Ghost(self.ghost_bytes@ + data@);
        }
    }

    /// Accumulates channel-interleaved sign-extended little-endian FLAC PCM samples (`bps` in `4..=32`).
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(self).well_formed(),
        ensures
            final(self).well_formed(),
            res.is_ok() <==> (
                4 <= bps && bps <= 32
                && forall|c: int| 0 <= c < channels@.len() ==> channels@[c]@.len() >= samples
            ),
            res.is_ok() ==> final(self).bytes_view()
                =~= old(self).bytes_view() + pack_samples_le_spec(
                    Seq::new(channels@.len(), |c: int| channels@[c]@),
                    samples as nat,
                    bps,
                ),
            res.is_err() ==> *final(self) == *old(self),
    ))]
    pub fn update_samples(
        &mut self,
        channels: &[&[i32]],
        samples: usize,
        bps: u32,
    ) -> Result<(), CoreError> {
        if !(4..=32).contains(&bps) {
            return Err(CoreError::InvalidFormat("bits_per_sample must be in 4..=32"));
        }
        let mut c: usize = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant
                self.well_formed(),
                *self == *old(self),
                c <= channels@.len(),
                forall|j: int| 0 <= j < c ==> channels@[j]@.len() >= samples,
            decreases channels@.len() - c,
        ))]
        while c < channels.len() {
            if channels[c].len() < samples {
                return Err(CoreError::OutOfBounds);
            }
            c += 1;
        }

        let byte_w: usize = ((bps + 7) / 8) as usize;
        proof! {
            let channels_seq = Seq::new(channels@.len(), |i: int| channels@[i]@);
            assert(1 <= byte_w && byte_w <= 4);
            assert(byte_w as nat == ((bps as nat) + 7) / 8);
            assert(pack_samples_prefix_spec(channels_seq, 0nat, byte_w as nat) =~= Seq::empty());
        }

        if samples == 0 || channels.is_empty() {
            proof! {
                let channels_seq = Seq::new(channels@.len(), |i: int| channels@[i]@);
                if channels@.len() == 0 {
                    lemma_pack_samples_empty_channels(channels_seq, samples as nat, byte_w as nat);
                }
                assert(pack_samples_prefix_spec(channels_seq, samples as nat, byte_w as nat) =~= Seq::empty());
                assert(self.ghost_bytes@ + Seq::empty() =~= self.ghost_bytes@);
            }
            return Ok(());
        }

        let mut chunk = [0u8; 256];
        let mut chunk_len: usize = 0;
        let mut s: usize = 0;

        #[cfg_attr(verus_only, verus_spec(
            invariant
                self.well_formed(),
                s <= samples,
                chunk_len <= 256,
                1 <= byte_w && byte_w <= 4,
                byte_w as nat == ((bps as nat) + 7) / 8,
                forall|j: int| 0 <= j < channels@.len() ==> channels@[j]@.len() >= samples,
                self.ghost_bytes@ + chunk@.subrange(0, chunk_len as int)
                    =~= old(self).ghost_bytes@ + pack_samples_prefix_spec(
                        Seq::new(channels@.len(), |i: int| channels@[i]@),
                        s as nat,
                        byte_w as nat,
                    ),
            decreases samples - s,
        ))]
        while s < samples {
            let mut ch: usize = 0;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    self.well_formed(),
                    s < samples,
                    ch <= channels@.len(),
                    chunk_len <= 256,
                    1 <= byte_w && byte_w <= 4,
                    byte_w as nat == ((bps as nat) + 7) / 8,
                    forall|j: int| 0 <= j < channels@.len() ==> channels@[j]@.len() >= samples,
                    self.ghost_bytes@ + chunk@.subrange(0, chunk_len as int)
                        =~= old(self).ghost_bytes@
                            + pack_samples_prefix_spec(
                                Seq::new(channels@.len(), |i: int| channels@[i]@),
                                s as nat,
                                byte_w as nat,
                            )
                            + pack_frame_prefix_spec(
                                Seq::new(channels@.len(), |i: int| channels@[i]@),
                                s as nat,
                                ch as nat,
                                byte_w as nat,
                            ),
                decreases channels@.len() - ch,
            ))]
            while ch < channels.len() {
                if chunk_len > 252 {
                    if let Some(sl) = chunk.as_slice().get(0..chunk_len) {
                        self.update(sl);
                    }
                    chunk_len = 0;
                    proof! {
                        assert(chunk@.subrange(0, 0) =~= Seq::empty());
                        assert(self.ghost_bytes@ + Seq::empty() =~= self.ghost_bytes@);
                    }
                }
                let ch_slice = channels[ch];
                if s >= ch_slice.len() {
                    return Err(CoreError::OutOfBounds);
                }
                let sample = ch_slice[s];
                let old_chunk_len = chunk_len;
                proof_decl! {
                    let ghost prev_chunk_sub: Seq<u8> = chunk@.subrange(0, old_chunk_len as int);
                }
                pack_sample_le(sample, byte_w, &mut chunk, old_chunk_len);
                chunk_len = old_chunk_len + byte_w;
                proof! {
                    let channels_seq = Seq::new(channels@.len(), |i: int| channels@[i]@);
                    let one = pack_one_sample_spec(sample, byte_w as nat);
                    let ps = pack_samples_prefix_spec(channels_seq, s as nat, byte_w as nat);
                    let pf = pack_frame_prefix_spec(channels_seq, s as nat, ch as nat, byte_w as nat);
                    let pf_next = pack_frame_prefix_spec(channels_seq, s as nat, (ch + 1) as nat, byte_w as nat);
                    assert(chunk@.subrange(0, old_chunk_len as int) =~= prev_chunk_sub);
                    assert forall|k: int| 0 <= k < chunk_len as int implies
                        chunk@.subrange(0, chunk_len as int)[k] == (prev_chunk_sub + one)[k]
                    by {
                        if k < old_chunk_len as int {
                            assert(chunk@[k] == prev_chunk_sub[k]);
                        } else {
                            let b: int = k - old_chunk_len as int;
                            assert(chunk@[old_chunk_len + b] == sample_le_byte_spec(sample, b as nat));
                        }
                    };
                    assert(chunk@.subrange(0, chunk_len as int) =~= prev_chunk_sub + one);
                    assert(channels_seq[ch as int][s as int] == sample);
                    assert(pf_next =~= pf + one);
                    assert(self.ghost_bytes@ + (prev_chunk_sub + one)
                        =~= (self.ghost_bytes@ + prev_chunk_sub) + one);
                    assert((old(self).ghost_bytes@ + ps + pf) + one
                        =~= old(self).ghost_bytes@ + ps + (pf + one));
                }
                ch += 1;
            }
            s += 1;
        }

        if chunk_len > 0 {
            if let Some(sl) = chunk.as_slice().get(0..chunk_len) {
                self.update(sl);
            }
        } else {
            proof! {
                assert(chunk@.subrange(0, 0) =~= Seq::empty());
                assert(self.ghost_bytes@ + Seq::empty() =~= self.ghost_bytes@);
            }
        }
        Ok(())
    }

    /// Finalizes the MD5 digest and returns the 16-byte result.
    #[cfg_attr(verus_only, verus_spec(
        requires self.well_formed(),
    ))]
    pub fn finalize(mut self) -> [u8; 16] {
        if self.buf_len >= 64 {
            return [0u8; 16];
        }
        let bit_len: u64 = self.total_bytes.wrapping_shl(3);

        self.buf[self.buf_len] = 0x80;
        self.buf_len += 1;

        if self.buf_len > 56 {
            let mut i = self.buf_len;
            #[cfg_attr(verus_only, verus_spec(
                invariant i <= 64,
                decreases 64 - i,
            ))]
            while i < 64 {
                self.buf[i] = 0;
                i += 1;
            }
            md5_transform(&mut self.state, &self.buf, 0);
            self.buf_len = 0;
        }

        let mut i = self.buf_len;
        #[cfg_attr(verus_only, verus_spec(
            invariant i <= 56,
            decreases 56 - i,
        ))]
        while i < 56 {
            self.buf[i] = 0;
            i += 1;
        }

        self.buf[56] = (bit_len & 0xFF) as u8;
        self.buf[57] = ((bit_len >> 8) & 0xFF) as u8;
        self.buf[58] = ((bit_len >> 16) & 0xFF) as u8;
        self.buf[59] = ((bit_len >> 24) & 0xFF) as u8;
        self.buf[60] = ((bit_len >> 32) & 0xFF) as u8;
        self.buf[61] = ((bit_len >> 40) & 0xFF) as u8;
        self.buf[62] = ((bit_len >> 48) & 0xFF) as u8;
        self.buf[63] = ((bit_len >> 56) & 0xFF) as u8;

        md5_transform(&mut self.state, &self.buf, 0);

        let mut out = [0u8; 16];
        let mut w: usize = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant w <= 4,
            decreases 4 - w,
        ))]
        while w < 4 {
            let word = self.state[w];
            out[w * 4] = (word & 0xFF) as u8;
            out[w * 4 + 1] = ((word >> 8) & 0xFF) as u8;
            out[w * 4 + 2] = ((word >> 16) & 0xFF) as u8;
            out[w * 4 + 3] = ((word >> 24) & 0xFF) as u8;
            w += 1;
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use alloc::vec;
    use alloc::vec::Vec;

    use crate::CoreError;
    use super::{
        CRC8_TABLE, CRC16_TABLE, Md5Hasher, crc8, crc8_update, crc16, crc16_update,
        crc16_update_slice,
    };

    fn crc8_bitwise_ref(data: &[u8]) -> u8 {
        let mut crc: u8 = 0;
        for &b in data {
            crc ^= b;
            for _ in 0..8 {
                if (crc & 0x80) != 0 {
                    crc = (crc << 1) ^ 0x07;
                } else {
                    crc <<= 1;
                }
            }
        }
        crc
    }

    fn crc16_bitwise_ref(init: u16, data: &[u8]) -> u16 {
        let mut crc: u16 = init;
        for &b in data {
            crc ^= (b as u16) << 8;
            for _ in 0..8 {
                if (crc & 0x8000) != 0 {
                    crc = (crc << 1) ^ 0x8005;
                } else {
                    crc <<= 1;
                }
            }
        }
        crc
    }

    #[test]
    fn test_crc_tables_match_upstream_crc_c() {
        // Spot-check exact upstream table entries from src/libFLAC/crc.c
        assert_eq!(CRC8_TABLE[0], 0x00);
        assert_eq!(CRC8_TABLE[1], 0x07);
        assert_eq!(CRC8_TABLE[255], 0xF3);
        assert_eq!(CRC16_TABLE[0][1], 0x8005);
        assert_eq!(CRC16_TABLE[0][255], 0x0202);
        assert_eq!(CRC16_TABLE[1][1], 0x8603);
        assert_eq!(CRC16_TABLE[7][1], 0x1006);
        assert_eq!(CRC16_TABLE[7][255], 0xf220);
    }

    #[test]
    fn test_crc8_and_crc16_known_vectors() {
        let cases: &[(&[u8], u8, u16)] = &[
            (b"", 0x00, 0x0000),
            (b"\x00", 0x00, 0x0000),
            (b"\x01", 0x07, 0x8005),
            (b"\xff", 0xF3, 0x0202),
            (b"123456789", 0xF4, 0xFEE8),
            (b"fLaC", 0x73, 0x3A6D),
            (b"\xff\xf8\x69\x08\x00", 0xDD, 0x7F34),
        ];
        for &(data, exp8, exp16) in cases {
            assert_eq!(crc8(data), exp8);
            assert_eq!(crc8(data), crc8_bitwise_ref(data));
            assert_eq!(crc16(data), exp16);
            assert_eq!(crc16(data), crc16_bitwise_ref(0, data));
        }
    }

    #[test]
    fn test_crc_lengths_and_streaming_equivalence() {
        let mut buf = vec![0u8; 32768];
        for i in 1..buf.len() {
            buf[i] = crc8_update(buf[i - 1], (i % 256) as u8);
        }
        for len in 0..=66 {
            let slice = &buf[..len];
            assert_eq!(crc8(slice), crc8_bitwise_ref(slice));
            assert_eq!(crc16(slice), crc16_bitwise_ref(0, slice));
            assert_eq!(crc16_update_slice(0xABCD, slice), crc16_bitwise_ref(0xABCD, slice));

            let mut c8 = 0u8;
            let mut c16 = 0u16;
            for &b in slice {
                c8 = crc8_update(c8, b);
                c16 = crc16_update(c16, b);
            }
            assert_eq!(c8, crc8(slice));
            assert_eq!(c16, crc16(slice));
        }
        assert_eq!(crc8(&buf), crc8_bitwise_ref(&buf));
        assert_eq!(crc16(&buf), crc16_bitwise_ref(0, &buf));
    }

    fn md5_hex(data: &[u8]) -> [u8; 16] {
        let mut h = Md5Hasher::new();
        h.update(data);
        h.finalize()
    }

    #[test]
    fn test_md5_rfc1321_vectors() {
        let vectors: &[(&[u8], [u8; 16])] = &[
            (
                b"",
                [0xd4, 0x1d, 0x8c, 0xd9, 0x8f, 0x00, 0xb2, 0x04, 0xe9, 0x80, 0x09, 0x98, 0xec, 0xf8, 0x42, 0x7e],
            ),
            (
                b"a",
                [0x0c, 0xc1, 0x75, 0xb9, 0xc0, 0xf1, 0xb6, 0xa8, 0x31, 0xc3, 0x99, 0xe2, 0x69, 0x77, 0x26, 0x61],
            ),
            (
                b"abc",
                [0x90, 0x01, 0x50, 0x98, 0x3c, 0xd2, 0x4f, 0xb0, 0xd6, 0x96, 0x3f, 0x7d, 0x28, 0xe1, 0x7f, 0x72],
            ),
            (
                b"message digest",
                [0xf9, 0x6b, 0x69, 0x7d, 0x7c, 0xb7, 0x93, 0x8d, 0x52, 0x5a, 0x2f, 0x31, 0xaa, 0xf1, 0x61, 0xd0],
            ),
            (
                b"abcdefghijklmnopqrstuvwxyz",
                [0xc3, 0xfc, 0xd3, 0xd7, 0x61, 0x92, 0xe4, 0x00, 0x7d, 0xfb, 0x49, 0x6c, 0xca, 0x67, 0xe1, 0x3b],
            ),
            (
                b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789",
                [0xd1, 0x74, 0xab, 0x98, 0xd2, 0x77, 0xd9, 0xf5, 0xa5, 0x61, 0x1c, 0x2c, 0x9f, 0x41, 0x9d, 0x9f],
            ),
        ];
        for &(msg, expected) in vectors {
            assert_eq!(md5_hex(msg), expected);
            let mut h = Md5Hasher::new();
            for &b in msg {
                h.update(&[b]);
            }
            assert_eq!(h.finalize(), expected);
        }

        for &len in &[55usize, 56, 57, 63, 64, 65, 119, 120, 128, 130] {
            let data: Vec<u8> = (0..len).map(|i| ((i * 37 + 11) & 0xFF) as u8).collect();
            let oneshot = md5_hex(&data);
            let mut stream = Md5Hasher::new();
            for chunk in data.chunks(7) {
                stream.update(chunk);
            }
            assert_eq!(stream.finalize(), oneshot, "len={len}");
        }
    }

    #[test]
    fn test_md5_upstream_libflac_32_golden_digests() {
        const TARGET_DIGESTS: [[[u8; 16]; 4]; 8] = [
            [
                [0xc1, 0x9a, 0x5b, 0xeb, 0x57, 0x8f, 0x26, 0xeb, 0xfb, 0x34, 0x7c, 0xef, 0x04, 0x31, 0x6d, 0x7d],
                [0xd4, 0x78, 0x90, 0xd3, 0xa9, 0x17, 0x4e, 0x76, 0xca, 0x4d, 0x27, 0x20, 0x98, 0x36, 0x8b, 0x2e],
                [0x5a, 0x4b, 0xd6, 0xac, 0xa1, 0x70, 0x84, 0x19, 0x7c, 0x0d, 0xfb, 0x5b, 0xa9, 0x7b, 0xcb, 0x54],
                [0x79, 0xd5, 0x7a, 0x32, 0x06, 0x0b, 0xfe, 0x46, 0xa3, 0xe7, 0xba, 0xc5, 0xf7, 0x48, 0x6f, 0x50],
            ],
            [
                [0x89, 0xac, 0xcf, 0x91, 0xf1, 0x8c, 0xea, 0xab, 0x46, 0x12, 0x74, 0xbc, 0x4e, 0x82, 0xbe, 0x7d],
                [0xb9, 0x17, 0x16, 0x5b, 0xd8, 0x1c, 0xc8, 0x4e, 0x5a, 0x28, 0xfb, 0xba, 0x87, 0x74, 0x76, 0x44],
                [0xec, 0x63, 0x92, 0xca, 0x4f, 0x6b, 0x9e, 0xb1, 0x9f, 0xec, 0x3b, 0x2c, 0x15, 0x30, 0xfd, 0x2a],
                [0x05, 0x4d, 0xfd, 0xb8, 0x9d, 0x8a, 0xa2, 0xdd, 0x26, 0x47, 0xc6, 0xfb, 0x4f, 0x23, 0x67, 0x6d],
            ],
            [
                [0xad, 0x05, 0xda, 0xf3, 0x7a, 0xa1, 0x94, 0xdb, 0x0c, 0x61, 0x06, 0xb2, 0x94, 0x39, 0x6c, 0xa9],
                [0x8b, 0xcc, 0x41, 0x4d, 0xe9, 0xe3, 0xc2, 0x61, 0x61, 0x8a, 0x8b, 0x22, 0xc6, 0x4e, 0xac, 0xa7],
                [0x8a, 0xce, 0x97, 0xc1, 0x86, 0xae, 0xbc, 0x73, 0x88, 0x8b, 0x35, 0x5a, 0x37, 0x33, 0xf9, 0xcf],
                [0x69, 0x59, 0xe8, 0x38, 0x29, 0x80, 0x80, 0x21, 0xb1, 0xd2, 0xba, 0xf6, 0x28, 0xd6, 0x6a, 0x83],
            ],
            [
                [0x61, 0x40, 0x75, 0xef, 0x22, 0xf1, 0x0f, 0xa6, 0x08, 0x6c, 0x88, 0xff, 0x2c, 0x4e, 0x98, 0x0b],
                [0xa0, 0x77, 0x3a, 0x59, 0x4a, 0xbf, 0xd0, 0x5c, 0xcc, 0xe3, 0xb9, 0x83, 0x2b, 0xf3, 0xdf, 0x1a],
                [0xdb, 0xd7, 0xf1, 0x82, 0x13, 0x60, 0x42, 0x7c, 0x84, 0xe6, 0xcf, 0x30, 0xab, 0xa2, 0x64, 0xf1],
                [0x4a, 0x9a, 0xad, 0x53, 0x05, 0x74, 0xb1, 0x1c, 0xb8, 0xd4, 0xae, 0x78, 0x13, 0xf6, 0x2a, 0x11],
            ],
            [
                [0xcc, 0xca, 0x44, 0xc0, 0x54, 0xe2, 0xc9, 0xba, 0x99, 0x32, 0xc9, 0x65, 0xf3, 0x3e, 0x44, 0x34],
                [0x40, 0x38, 0x6a, 0xdd, 0xde, 0x89, 0x10, 0x3c, 0x8e, 0xec, 0xdf, 0x15, 0x53, 0x4c, 0x2c, 0x92],
                [0xc8, 0x95, 0x0a, 0x7c, 0x17, 0x30, 0xc0, 0xac, 0x8e, 0x34, 0xdb, 0x79, 0x76, 0x64, 0x7c, 0x6e],
                [0x3f, 0x06, 0x11, 0x8a, 0x8d, 0x80, 0xb5, 0x4f, 0x8b, 0xb5, 0x8e, 0xb3, 0x27, 0x3e, 0x41, 0xe8],
            ],
            [
                [0x61, 0xe4, 0xbd, 0xb1, 0xc0, 0x2f, 0xf4, 0x4c, 0x6e, 0x09, 0x5a, 0xbd, 0x90, 0x18, 0x8b, 0x62],
                [0x47, 0xe7, 0x6e, 0x3b, 0x18, 0x86, 0x60, 0x1b, 0x09, 0x62, 0xc6, 0xc9, 0x7c, 0x4c, 0x03, 0xb5],
                [0x70, 0x57, 0xbf, 0x67, 0x66, 0x0f, 0xe3, 0x0a, 0x6c, 0xd2, 0x97, 0x66, 0xa2, 0xd2, 0xe4, 0x79],
                [0xaa, 0x3f, 0xc7, 0xf5, 0x7a, 0xa5, 0x46, 0xf7, 0xea, 0xe3, 0xd5, 0x1a, 0xa4, 0x62, 0xbe, 0xfa],
            ],
            [
                [0x7c, 0x8d, 0xd2, 0x8c, 0xfd, 0x91, 0xbb, 0x77, 0x6f, 0x0e, 0xf0, 0x39, 0x1f, 0x39, 0xc4, 0xac],
                [0xfb, 0xab, 0x18, 0x3f, 0x1e, 0x1d, 0xa5, 0x77, 0xe0, 0x5c, 0xea, 0x45, 0x6f, 0x64, 0xa4, 0x64],
                [0xe3, 0xac, 0x33, 0x50, 0xc1, 0xb1, 0x93, 0xfb, 0xca, 0x4b, 0x15, 0xcb, 0x2d, 0xcd, 0xd5, 0xef],
                [0x10, 0xfb, 0x02, 0x83, 0x76, 0x0d, 0xe5, 0xd2, 0x3b, 0xb1, 0x4c, 0x78, 0x3b, 0x73, 0xf7, 0x1a],
            ],
            [
                [0x65, 0x7b, 0xe5, 0x92, 0xe2, 0x1c, 0x95, 0x3e, 0xd7, 0x2f, 0x64, 0xa0, 0x86, 0xec, 0x1a, 0xed],
                [0x9d, 0x04, 0x8f, 0xa4, 0xea, 0x10, 0xec, 0xb8, 0xa3, 0x88, 0xe2, 0x5d, 0x3c, 0xe2, 0xfb, 0x94],
                [0x5a, 0xd3, 0xd2, 0x75, 0x6a, 0xfa, 0xa7, 0x42, 0xf3, 0xbf, 0x0e, 0xbc, 0x90, 0x2a, 0xf8, 0x5f],
                [0x76, 0xe1, 0xe5, 0xf6, 0xe3, 0x44, 0x08, 0x29, 0xae, 0x79, 0x19, 0xeb, 0xa8, 0x57, 0x16, 0x2a],
            ],
        ];

        let mut arrays = [[0i32; 64]; 8];
        let mut seed: u32 = 0x1234_5679;
        for ch_arr in &mut arrays {
            for slot in ch_arr.iter_mut() {
                seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12_345);
                *slot = seed as i32;
            }
        }
        let slices: [&[i32]; 8] = [
            &arrays[0], &arrays[1], &arrays[2], &arrays[3],
            &arrays[4], &arrays[5], &arrays[6], &arrays[7],
        ];

        for ch_count in 1..=8usize {
            for byte_size in 1..=4u32 {
                for &bps in &[byte_size * 8, byte_size * 8 - 4] {
                    let mut h = Md5Hasher::new();
                    h.update_samples(&slices[..ch_count], 64, bps).unwrap();
                    assert_eq!(
                        h.finalize(),
                        TARGET_DIGESTS[ch_count - 1][(byte_size - 1) as usize],
                        "ch={ch_count}, bps={bps}"
                    );
                }
            }
        }
    }

    #[test]
    fn test_md5_update_samples_sign_extension_and_errors() {
        let ch0 = [-1i32, -2048i32, 2047i32];
        let mut h = Md5Hasher::new();
        h.update_samples(&[&ch0], 3, 12).unwrap();
        let expected_bytes = [0xFFu8, 0xFF, 0x00, 0xF8, 0xFF, 0x07];
        assert_eq!(h.finalize(), md5_hex(&expected_bytes));

        let mut h2 = Md5Hasher::new();
        assert!(matches!(h2.update_samples(&[&ch0], 3, 3), Err(CoreError::InvalidFormat(_))));
        assert!(matches!(h2.update_samples(&[&ch0], 3, 33), Err(CoreError::InvalidFormat(_))));
        assert_eq!(h2.update_samples(&[&ch0], 4, 16), Err(CoreError::OutOfBounds));
        assert_eq!(h2.finalize(), md5_hex(b""));
    }

    #[test]
    fn test_md5_update_samples_empty_channels_usize_max_o1() {
        let mut h = Md5Hasher::new();
        assert_eq!(h.update_samples(&[], usize::MAX, 16), Ok(()));
        assert_eq!(h.finalize(), md5_hex(b""));
    }
}

//! Safe MSB-first bitstream reader/writer, UTF-8-like 31/36-bit coded numbers,
//! unary coding, and Partitioned Rice / Rice2 entropy codec (F06 & F16, Q1).
//!
//! Pure safe `#![no_std]` + `alloc` Rust with 0-gap Verus machine-checked proofs.

use alloc::vec::Vec;

use crate::CoreError;
use crate::bitmath::{zigzag_decode, zigzag_encode};

#[cfg(verus_only)]
use crate::bitmath::{
    lemma_pow2_positive, lemma_u32_shl1_is_pow2, lemma_u64_shl1_is_pow2,
    lemma_zigzag_decode_encode, lemma_zigzag_encode_decode, pow2, zigzag_decode_spec,
    zigzag_encode_spec,
};
#[cfg(verus_only)]
use vstd::prelude::*;
#[cfg(not(verus_only))]
#[allow(unused_imports)]
use crate::{proof, proof_decl, proof_with, verus};

/// Entropy coding method for a FLAC residual block (2-bit wire code).
#[cfg_attr(verus_only, verus_verify)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RiceCodingMethod {
    /// Method 0: 4-bit Rice parameter, escape code `15`.
    Rice,
    /// Method 1: 5-bit Rice2 parameter, escape code `31`.
    Rice2,
}

#[cfg_attr(verus_only, verus_verify)]
impl RiceCodingMethod {
    #[cfg_attr(verus_only, verus_spec(c =>
        ensures
            self == RiceCodingMethod::Rice ==> c == 0u32,
            self == RiceCodingMethod::Rice2 ==> c == 1u32,
            c <= 1u32,
    ))]
    #[inline(always)]
    pub const fn code(self) -> u32 {
        match self {
            Self::Rice => 0,
            Self::Rice2 => 1,
        }
    }

    #[cfg_attr(verus_only, verus_spec(b =>
        ensures
            self == RiceCodingMethod::Rice ==> b == 4u32,
            self == RiceCodingMethod::Rice2 ==> b == 5u32,
            b == 4u32 || b == 5u32,
    ))]
    #[inline(always)]
    pub const fn param_bits(self) -> u32 {
        match self {
            Self::Rice => 4,
            Self::Rice2 => 5,
        }
    }

    #[cfg_attr(verus_only, verus_spec(e =>
        ensures
            self == RiceCodingMethod::Rice ==> e == 15u8,
            self == RiceCodingMethod::Rice2 ==> e == 31u8,
    ))]
    #[inline(always)]
    pub const fn escape_param(self) -> u8 {
        match self {
            Self::Rice => 15,
            Self::Rice2 => 31,
        }
    }

    #[cfg_attr(verus_only, verus_spec(res =>
        ensures
            code == 0u32 ==> res == Ok::<RiceCodingMethod, CoreError>(RiceCodingMethod::Rice),
            code == 1u32 ==> res == Ok::<RiceCodingMethod, CoreError>(RiceCodingMethod::Rice2),
            code > 1u32 ==> res == Err::<RiceCodingMethod, CoreError>(CoreError::ReservedField),
    ))]
    #[inline(always)]
    pub const fn from_code(code: u32) -> Result<Self, CoreError> {
        match code {
            0 => Ok(Self::Rice),
            1 => Ok(Self::Rice2),
            _ => Err(CoreError::ReservedField),
        }
    }
}

/// Encoding descriptor for a single Rice/Rice2 partition.
#[cfg_attr(verus_only, verus_verify)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RicePartitionEncoding {
    /// Normal Rice/Rice2 coding with parameter `k` (`0..15` for Rice, `0..31` for Rice2).
    Rice(u8),
    /// Escaped partition with raw signed width `raw_bits` in `0..=31`.
    /// `Escaped(0)` represents an all-zero partition with 0 stored sample bits.
    Escaped(u8),
}

/// Decoded or to-be-encoded partitioned Rice/Rice2 header metadata.
#[cfg_attr(verus_only, verus_verify)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PartitionedRiceInfo {
    pub method: RiceCodingMethod,
    pub partition_order: u8,
    pub partitions: Vec<RicePartitionEncoding>,
}

/// MSB-first safe bitstream reader over a borrowed byte slice.
#[cfg_attr(verus_only, verus_verify)]
#[derive(Debug, Clone, Copy)]
pub struct BitReader<'a> {
    data: &'a [u8],
    byte_pos: usize,
    bit_offset: u8,
}

/// MSB-first safe bitstream writer backed by `alloc::vec::Vec<u8>`.
#[cfg_attr(verus_only, verus_verify)]
#[derive(Debug, Clone, Default)]
pub struct BitWriter {
    buf: Vec<u8>,
    /// MSB-justified partial byte: bits `0..accum_bits` from MSB hold written bits;
    /// low `8 - accum_bits` bits are strictly zero.
    accum: u8,
    accum_bits: u8,
}

verus! {

// =========================================================================
// Mathematical Bitstream Model & Bit-Vector / Sequence Lemmas
// =========================================================================

pub open spec fn byte_bit(b: u8, bit_idx: int) -> bool {
    ((b >> ((7 - bit_idx) as u8)) & 1u8) != 0u8
}

pub open spec fn byte_bits_prefix(b: u8, n: nat) -> Seq<bool> {
    Seq::new(n, |i: int| byte_bit(b, i))
}

pub open spec fn bit_at(bytes: Seq<u8>, pos: int) -> bool {
    byte_bit(bytes[pos / 8], pos % 8)
}

pub open spec fn bytes_to_bits(bytes: Seq<u8>) -> Seq<bool> {
    Seq::new((bytes.len() * 8) as nat, |i: int| bit_at(bytes, i))
}

pub open spec fn uint_to_bits(v: u64, n: nat) -> Seq<bool> {
    Seq::new(n, |i: int| ((v >> ((n - 1 - i) as u64)) & 1u64) != 0u64)
}

pub open spec fn bits_to_nat(bits: Seq<bool>) -> nat
    decreases bits.len(),
{
    if bits.len() == 0 {
        0nat
    } else {
        bits_to_nat(bits.drop_last()) * 2nat + if bits.last() { 1nat } else { 0nat }
    }
}

pub open spec fn unary_bits(val: nat) -> Seq<bool> {
    Seq::new(val, |_i: int| false).push(true)
}

pub open spec fn signed_i32_fits(v: i32, n: nat) -> bool {
    1 <= n && n <= 32 && (
        n == 32
        || ((-(1i32 << ((n - 1) as u32))) <= v && v <= ((1i32 << ((n - 1) as u32)) - 1))
    )
}

pub open spec fn signed_i32_to_u32(v: i32, n: nat) -> u32 {
    if n == 32 {
        v as u32
    } else {
        (v as u32) & (((1u32 << (n as u32)) - 1) as u32)
    }
}

pub open spec fn u32_to_signed_i32(u: u32, n: nat) -> i32 {
    if n == 32 {
        u as i32
    } else if u >= (1u32 << ((n - 1) as u32)) {
        (u | (!0u32 << (n as u32))) as i32
    } else {
        u as i32
    }
}

pub open spec fn signed_i64_fits(v: i64, n: nat) -> bool {
    1 <= n && n <= 64 && (
        n == 64
        || ((-(1i64 << ((n - 1) as u64))) <= v && v <= ((1i64 << ((n - 1) as u64)) - 1))
    )
}

pub open spec fn signed_i64_to_u64(v: i64, n: nat) -> u64 {
    if n == 64 {
        v as u64
    } else {
        (v as u64) & (((1u64 << (n as u64)) - 1) as u64)
    }
}

pub open spec fn u64_to_signed_i64(u: u64, n: nat) -> i64 {
    if n == 64 {
        u as i64
    } else if u >= (1u64 << ((n - 1) as u64)) {
        (u | (!0u64 << (n as u64))) as i64
    } else {
        u as i64
    }
}

pub open spec fn utf8_u32_spec(val: u32) -> Seq<u8> {
    if val < 0x80u32 {
        seq![val as u8]
    } else if val < 0x800u32 {
        seq![
            (0xC0u32 | (val >> 6u32)) as u8,
            (0x80u32 | (val & 0x3Fu32)) as u8,
        ]
    } else if val < 0x1_0000u32 {
        seq![
            (0xE0u32 | (val >> 12u32)) as u8,
            (0x80u32 | ((val >> 6u32) & 0x3Fu32)) as u8,
            (0x80u32 | (val & 0x3Fu32)) as u8,
        ]
    } else if val < 0x20_0000u32 {
        seq![
            (0xF0u32 | (val >> 18u32)) as u8,
            (0x80u32 | ((val >> 12u32) & 0x3Fu32)) as u8,
            (0x80u32 | ((val >> 6u32) & 0x3Fu32)) as u8,
            (0x80u32 | (val & 0x3Fu32)) as u8,
        ]
    } else if val < 0x0400_0000u32 {
        seq![
            (0xF8u32 | (val >> 24u32)) as u8,
            (0x80u32 | ((val >> 18u32) & 0x3Fu32)) as u8,
            (0x80u32 | ((val >> 12u32) & 0x3Fu32)) as u8,
            (0x80u32 | ((val >> 6u32) & 0x3Fu32)) as u8,
            (0x80u32 | (val & 0x3Fu32)) as u8,
        ]
    } else {
        seq![
            (0xFCu32 | (val >> 30u32)) as u8,
            (0x80u32 | ((val >> 24u32) & 0x3Fu32)) as u8,
            (0x80u32 | ((val >> 18u32) & 0x3Fu32)) as u8,
            (0x80u32 | ((val >> 12u32) & 0x3Fu32)) as u8,
            (0x80u32 | ((val >> 6u32) & 0x3Fu32)) as u8,
            (0x80u32 | (val & 0x3Fu32)) as u8,
        ]
    }
}

pub open spec fn utf8_u64_spec(val: u64) -> Seq<u8> {
    if val < 0x80u64 {
        seq![val as u8]
    } else if val < 0x800u64 {
        seq![
            (0xC0u64 | (val >> 6u64)) as u8,
            (0x80u64 | (val & 0x3Fu64)) as u8,
        ]
    } else if val < 0x1_0000u64 {
        seq![
            (0xE0u64 | (val >> 12u64)) as u8,
            (0x80u64 | ((val >> 6u64) & 0x3Fu64)) as u8,
            (0x80u64 | (val & 0x3Fu64)) as u8,
        ]
    } else if val < 0x20_0000u64 {
        seq![
            (0xF0u64 | (val >> 18u64)) as u8,
            (0x80u64 | ((val >> 12u64) & 0x3Fu64)) as u8,
            (0x80u64 | ((val >> 6u64) & 0x3Fu64)) as u8,
            (0x80u64 | (val & 0x3Fu64)) as u8,
        ]
    } else if val < 0x0400_0000u64 {
        seq![
            (0xF8u64 | (val >> 24u64)) as u8,
            (0x80u64 | ((val >> 18u64) & 0x3Fu64)) as u8,
            (0x80u64 | ((val >> 12u64) & 0x3Fu64)) as u8,
            (0x80u64 | ((val >> 6u64) & 0x3Fu64)) as u8,
            (0x80u64 | (val & 0x3Fu64)) as u8,
        ]
    } else if val < 0x8000_0000u64 {
        seq![
            (0xFCu64 | (val >> 30u64)) as u8,
            (0x80u64 | ((val >> 24u64) & 0x3Fu64)) as u8,
            (0x80u64 | ((val >> 18u64) & 0x3Fu64)) as u8,
            (0x80u64 | ((val >> 12u64) & 0x3Fu64)) as u8,
            (0x80u64 | ((val >> 6u64) & 0x3Fu64)) as u8,
            (0x80u64 | (val & 0x3Fu64)) as u8,
        ]
    } else {
        seq![
            0xFEu8,
            (0x80u64 | ((val >> 30u64) & 0x3Fu64)) as u8,
            (0x80u64 | ((val >> 24u64) & 0x3Fu64)) as u8,
            (0x80u64 | ((val >> 18u64) & 0x3Fu64)) as u8,
            (0x80u64 | ((val >> 12u64) & 0x3Fu64)) as u8,
            (0x80u64 | ((val >> 6u64) & 0x3Fu64)) as u8,
            (0x80u64 | (val & 0x3Fu64)) as u8,
        ]
    }
}

pub open spec fn rice_symbol_bits(val: i32, k: u8) -> Seq<bool> {
    let u = zigzag_encode_spec(val);
    let q = u >> (k as u32);
    let r = if k == 0 { 0u32 } else { u & (((1u32 << (k as u32)) - 1) as u32) };
    unary_bits(q as nat) + uint_to_bits(r as u64, k as nat)
}

pub open spec fn rice_partition_enc_valid(
    method: RiceCodingMethod,
    enc: RicePartitionEncoding,
    residuals: Seq<i32>,
) -> bool {
    match enc {
        RicePartitionEncoding::Rice(k) => match method {
            RiceCodingMethod::Rice => k < 15u8,
            RiceCodingMethod::Rice2 => k < 31u8,
        },
        RicePartitionEncoding::Escaped(raw_bits) => {
            raw_bits <= 31u8
                && if raw_bits == 0u8 {
                    forall|i: int| 0 <= i < residuals.len() ==> residuals[i] == 0i32
                } else {
                    forall|i: int| 0 <= i < residuals.len() ==> signed_i32_fits(residuals[i], raw_bits as nat)
                }
        }
    }
}

pub open spec fn rice_samples_bits(enc: RicePartitionEncoding, residuals: Seq<i32>) -> Seq<bool>
    decreases residuals.len(),
{
    if residuals.len() == 0 {
        Seq::empty()
    } else {
        let prev = rice_samples_bits(enc, residuals.drop_last());
        let last = residuals.last();
        match enc {
            RicePartitionEncoding::Rice(k) => prev + rice_symbol_bits(last, k),
            RicePartitionEncoding::Escaped(raw_bits) => {
                if raw_bits == 0u8 {
                    prev
                } else {
                    prev + uint_to_bits(signed_i32_to_u32(last, raw_bits as nat) as u64, raw_bits as nat)
                }
            }
        }
    }
}

pub open spec fn rice_partition_bits(
    method: RiceCodingMethod,
    enc: RicePartitionEncoding,
    residuals: Seq<i32>,
) -> Seq<bool> {
    let pbits: nat = match method {
        RiceCodingMethod::Rice => 4nat,
        RiceCodingMethod::Rice2 => 5nat,
    };
    let esc: u64 = match method {
        RiceCodingMethod::Rice => 15u64,
        RiceCodingMethod::Rice2 => 31u64,
    };
    let hdr = match enc {
        RicePartitionEncoding::Rice(k) => uint_to_bits(k as u64, pbits),
        RicePartitionEncoding::Escaped(raw_bits) => {
            uint_to_bits(esc, pbits) + uint_to_bits(raw_bits as u64, 5nat)
        }
    };
    hdr + rice_samples_bits(enc, residuals)
}

pub open spec fn rice_partitions_valid(
    method: RiceCodingMethod,
    partitions: Seq<RicePartitionEncoding>,
    blocksize: nat,
    predictor_order: nat,
    partition_order: nat,
    residuals: Seq<i32>,
) -> bool {
    let num_parts = pow2(partition_order);
    let part_samples = blocksize / num_parts;
    blocksize > 0
        && predictor_order <= blocksize
        && partition_order <= 15
        && blocksize % num_parts == 0
        && part_samples >= predictor_order
        && residuals.len() == blocksize - predictor_order
        && partitions.len() == num_parts
        && forall|p: int| 0 <= p < num_parts ==> {
            let start: int = if p == 0 { 0int } else { p * (part_samples as int) - (predictor_order as int) };
            let count: int = if p == 0 { (part_samples - predictor_order) as int } else { part_samples as int };
            rice_partition_enc_valid(method, #[trigger] partitions[p], residuals.subrange(start, start + count))
        }
}

pub open spec fn rice_block_partitions_bits(
    method: RiceCodingMethod,
    partitions: Seq<RicePartitionEncoding>,
    part_samples: nat,
    predictor_order: nat,
    residuals: Seq<i32>,
    p_end: nat,
) -> Seq<bool>
    decreases p_end,
{
    if p_end == 0 {
        Seq::empty()
    } else {
        let p: int = (p_end - 1) as int;
        let start: int = if p == 0 { 0int } else { p * (part_samples as int) - (predictor_order as int) };
        let count: int = if p == 0 { (part_samples - predictor_order) as int } else { part_samples as int };
        rice_block_partitions_bits(method, partitions, part_samples, predictor_order, residuals, (p_end - 1) as nat)
            + rice_partition_bits(method, partitions[p], residuals.subrange(start, start + count))
    }
}

pub open spec fn rice_block_bits(
    info: PartitionedRiceInfo,
    blocksize: nat,
    predictor_order: nat,
    residuals: Seq<i32>,
) -> Seq<bool> {
    let mcode: u64 = match info.method {
        RiceCodingMethod::Rice => 0u64,
        RiceCodingMethod::Rice2 => 1u64,
    };
    let num_parts = pow2(info.partition_order as nat);
    let part_samples = blocksize / num_parts;
    uint_to_bits(mcode, 2nat)
        + uint_to_bits(info.partition_order as u64, 4nat)
        + rice_block_partitions_bits(
            info.method,
            info.partitions@,
            part_samples,
            predictor_order,
            residuals,
            num_parts,
        )
}

impl<'a> BitReader<'a> {
    pub closed spec fn wf(&self) -> bool {
        self.byte_pos <= self.data@.len()
            && self.bit_offset < 8
            && (self.byte_pos == self.data@.len() ==> self.bit_offset == 0)
    }

    pub closed spec fn data_spec(&self) -> Seq<u8> {
        self.data@
    }

    pub closed spec fn total_bits_spec(&self) -> nat {
        (self.data@.len() * 8) as nat
    }

    pub closed spec fn bit_pos_spec(&self) -> nat {
        (self.byte_pos * 8 + self.bit_offset as int) as nat
    }

    pub closed spec fn remaining_bits_spec(&self) -> Seq<bool> {
        bytes_to_bits(self.data@).subrange(self.bit_pos_spec() as int, self.total_bits_spec() as int)
    }

    pub closed spec fn is_aligned_spec(&self) -> bool {
        self.bit_offset == 0
    }

    pub closed spec fn byte_pos_spec(&self) -> nat {
        self.byte_pos as nat
    }
}

impl BitWriter {
    pub closed spec fn wf(&self) -> bool {
        self.accum_bits < 8
            && (self.accum_bits == 0 ==> self.accum == 0u8)
            && (self.accum_bits > 0 ==> {
                let low_bits = (8 - self.accum_bits) as u8;
                (self.accum & (((1u8 << low_bits) - 1) as u8)) == 0u8
            })
    }

    pub closed spec fn bytes_spec(&self) -> Seq<u8> {
        self.buf@
    }

    pub closed spec fn bits_spec(&self) -> Seq<bool> {
        bytes_to_bits(self.buf@) + byte_bits_prefix(self.accum, self.accum_bits as nat)
    }

    pub closed spec fn is_aligned_spec(&self) -> bool {
        self.accum_bits == 0
    }

    pub closed spec fn pad_bits_spec(&self) -> nat {
        if self.accum_bits == 0 { 0nat } else { (8 - self.accum_bits) as nat }
    }
}

// =========================================================================
// Helper Lemmas (L1–L6)
// =========================================================================

pub proof fn lemma_bytes_to_bits_push(bs: Seq<u8>, b: u8)
    ensures
        bytes_to_bits(bs.push(b)) =~= bytes_to_bits(bs) + byte_bits_prefix(b, 8nat),
{
    let lhs = bytes_to_bits(bs.push(b));
    let rhs = bytes_to_bits(bs) + byte_bits_prefix(b, 8nat);
    assert(lhs.len() == rhs.len());
    assert forall|i: int| 0 <= i < lhs.len() implies lhs[i] == rhs[i] by {
        if i < bs.len() * 8 {
            assert(i / 8 < bs.len());
            assert(bs.push(b)[i / 8] == bs[i / 8]);
        } else {
            assert(i / 8 == bs.len());
            assert(i % 8 == i - bs.len() * 8);
            assert(bs.push(b)[bs.len() as int] == b);
        }
    };
}

pub proof fn lemma_bytes_to_bits_concat(a: Seq<u8>, b: Seq<u8>)
    ensures
        bytes_to_bits(a + b) =~= bytes_to_bits(a) + bytes_to_bits(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(bytes_to_bits(b) =~= Seq::empty());
    } else {
        let b_init = b.drop_last();
        let last = b.last();
        assert(a + b =~= (a + b_init).push(last));
        assert(b =~= b_init.push(last));
        lemma_bytes_to_bits_push(a + b_init, last);
        lemma_bytes_to_bits_push(b_init, last);
        lemma_bytes_to_bits_concat(a, b_init);
    }
}

pub proof fn lemma_bytes_to_bits_single(b: u8)
    ensures
        bytes_to_bits(seq![b]) =~= byte_bits_prefix(b, 8nat),
{
    assert(seq![b] =~= Seq::<u8>::empty().push(b));
    lemma_bytes_to_bits_push(Seq::empty(), b);
    assert(bytes_to_bits(Seq::empty()) =~= Seq::empty());
}

pub proof fn lemma_byte_bits_prefix_eq_uint(b: u8)
    ensures
        byte_bits_prefix(b, 8nat) =~= uint_to_bits(b as u64, 8nat),
{
    assert forall|i: int| 0 <= i < 8 implies byte_bit(b, i) == (((b as u64 >> ((7 - i) as u64)) & 1u64) != 0u64) by {
        let s: u8 = (7 - i) as u8;
        let s64: u64 = s as u64;
        assert(s < 8u8 && s64 == (s as u64) ==> (((b >> s) & 1u8) != 0u8) == ((((b as u64) >> s64) & 1u64) != 0u64))
            by (bit_vector);
    };
}

proof fn lemma_bits_to_nat_concat(a: Seq<bool>, b: Seq<bool>)
    ensures
        bits_to_nat(a + b) == bits_to_nat(a) * pow2(b.len()) + bits_to_nat(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(pow2(0nat) == 1nat);
        assert(bits_to_nat(b) == 0nat);
        assert(bits_to_nat(a) * 1nat + 0nat == bits_to_nat(a));
    } else {
        let b_init = b.drop_last();
        let last = b.last();
        assert((a + b).drop_last() =~= a + b_init);
        assert((a + b).last() == last);
        lemma_bits_to_nat_concat(a, b_init);
        let ba = bits_to_nat(a);
        let bb = bits_to_nat(b_init);
        let p = pow2(b_init.len());
        let bit: nat = if last { 1nat } else { 0nat };
        assert(pow2(b.len()) == 2nat * p);
        assert(bits_to_nat(a + b) == bits_to_nat(a + b_init) * 2nat + bit);
        assert(bits_to_nat(b) == bb * 2nat + bit);
        assert(ba * (2nat * p) == ba * pow2(b.len())) by (nonlinear_arith)
            requires pow2(b.len()) == 2nat * p;
        assert((ba * p + bb) * 2nat + bit == ba * (2nat * p) + (bb * 2nat + bit)) by (nonlinear_arith);
    }
}

proof fn lemma_bits_to_nat_bound(bits: Seq<bool>)
    ensures
        bits_to_nat(bits) < pow2(bits.len()),
    decreases bits.len(),
{
    if bits.len() == 0 {
        assert(pow2(0nat) == 1nat);
    } else {
        lemma_bits_to_nat_bound(bits.drop_last());
    }
}

pub proof fn lemma_uint_to_bits_roundtrip(v: u64, n: nat)
    requires
        n <= 64,
        n < 64 ==> (v >> (n as u64)) == 0u64,
    ensures
        bits_to_nat(uint_to_bits(v, n)) == v as nat,
    decreases n,
{
    if n == 0 {
        assert((v >> 0u64) == 0u64 ==> v == 0u64) by (bit_vector);
    } else {
        let nm1 = (n - 1) as nat;
        let hi: u64 = v >> 1u64;
        let lo_bit: bool = (v & 1u64) != 0u64;
        assert(uint_to_bits(v, n).drop_last() =~= uint_to_bits(hi, nm1)) by {
            assert forall|i: int| 0 <= i < nm1 implies
                uint_to_bits(v, n)[i] == uint_to_bits(hi, nm1)[i]
            by {
                let s: u64 = (nm1 - 1 - i) as u64;
                assert(s < 63u64 && hi == (v >> 1u64) ==> ((v >> add(s, 1u64)) & 1u64) == ((hi >> s) & 1u64))
                    by (bit_vector);
            };
        };
        assert(uint_to_bits(v, n).last() == lo_bit) by {
            assert(((v >> 0u64) & 1u64) == (v & 1u64)) by (bit_vector);
        };
        if nm1 < 64 {
            let n64: u64 = n as u64;
            let nm1_64: u64 = nm1 as u64;
            assert(nm1_64 < 64u64 && hi == (v >> 1u64) && (n64 == 64u64 || (v >> n64) == 0u64) && n64 == add(nm1_64, 1u64)
                ==> (hi >> nm1_64) == 0u64) by (bit_vector);
        }
        lemma_uint_to_bits_roundtrip(hi, nm1);
        assert((hi == (v >> 1u64)) ==> (v == add(add(hi, hi), v & 1u64))) by (bit_vector);
        assert((v & 1u64) <= 1u64) by (bit_vector);
        assert(hi < 0x8000_0000_0000_0000u64) by (bit_vector) requires hi == (v >> 1u64);
    }
}

pub proof fn lemma_bits_to_nat_injective(a: Seq<bool>, b: Seq<bool>)
    requires
        a.len() == b.len(),
        bits_to_nat(a) == bits_to_nat(b),
    ensures
        a =~= b,
    decreases a.len(),
{
    if a.len() > 0 {
        let a_init = a.drop_last();
        let b_init = b.drop_last();
        assert(a.last() == b.last());
        assert(bits_to_nat(a_init) == bits_to_nat(b_init));
        lemma_bits_to_nat_injective(a_init, b_init);
        assert(a =~= a_init.push(a.last()));
        assert(b =~= b_init.push(b.last()));
    }
}

proof fn lemma_byte_slice_to_uint(b: u8, bit_offset: u8, take: u32)
    requires
        bit_offset < 8,
        1 <= take && take <= 8 - bit_offset,
    ensures
        ({
            let shift_right: u8 = (8 - (bit_offset as u32) - take) as u8;
            let mask: u8 = ((1u16 << (take as u16)) - 1u16) as u8;
            let chunk: u64 = (((b >> shift_right) & mask) as u64);
            Seq::new(take as nat, |i: int| byte_bit(b, (bit_offset as int) + i))
                =~= uint_to_bits(chunk, take as nat)
        }),
{
    let shift_right: u8 = (8 - (bit_offset as u32) - take) as u8;
    assert(1u32 <= take && take <= 8u32 ==> (1u16 << (take as u16)) >= 1u16) by (bit_vector);
    let mask_u16: u16 = ((1u16 << (take as u16)) - 1u16) as u16;
    assert(1u32 <= take && take <= 8u32 && mask_u16 == sub(1u16 << (take as u16), 1u16) ==> mask_u16 <= 255u16)
        by (bit_vector);
    let mask: u8 = mask_u16 as u8;
    let chunk: u64 = (((b >> shift_right) & mask) as u64);
    let lhs = Seq::new(take as nat, |i: int| byte_bit(b, (bit_offset as int) + i));
    let rhs = uint_to_bits(chunk, take as nat);
    assert(lhs.len() == rhs.len());
    assert forall|i: int| 0 <= i < take as int implies lhs[i] == rhs[i]
    by {
        let bo: u8 = bit_offset;
        let t: u8 = take as u8;
        let iu: u8 = i as u8;
        let sr: u8 = shift_right;
        let bit_pos_b: u8 = (7 - (bit_offset as int) - i) as u8;
        let bit_pos_c: u64 = (take as int - 1 - i) as u64;
        assert(
            bo < 8u8 && 1u8 <= t && t <= sub(8u8, bo) && iu < t
            && sr == sub(sub(8u8, bo), t)
            && bit_pos_b == sub(sub(7u8, bo), iu)
            && bit_pos_c == (sub(sub(t, 1u8), iu) as u64)
            && mask == (sub(1u16 << (t as u16), 1u16) as u8)
            && chunk == (((b >> sr) & mask) as u64)
            ==> (((b >> bit_pos_b) & 1u8) != 0u8) == (((chunk >> bit_pos_c) & 1u64) != 0u64)
        ) by (bit_vector);
    };
    assert(lhs =~= rhs);
}

proof fn lemma_clz_u8_nonzero_spec(b: u8, n: u32)
    requires
        b != 0u8,
        ({
            let x1: u8 = if (b & 0xF0u8) == 0u8 { b << 4u8 } else { b };
            let n1: u32 = if (b & 0xF0u8) == 0u8 { 4u32 } else { 0u32 };
            let x2: u8 = if (x1 & 0xC0u8) == 0u8 { x1 << 2u8 } else { x1 };
            let n2: u32 = if (x1 & 0xC0u8) == 0u8 { add(n1, 2u32) } else { n1 };
            n == if (x2 & 0x80u8) == 0u8 { add(n2, 1u32) } else { n2 }
        }),
    ensures
        n < 8u32,
        byte_bit(b, n as int),
        forall|j: int| 0 <= j < n as int ==> !byte_bit(b, j),
{
    assert(b != 0u8 && ({
        let x1: u8 = if (b & 0xF0u8) == 0u8 { b << 4u8 } else { b };
        let n1: u32 = if (b & 0xF0u8) == 0u8 { 4u32 } else { 0u32 };
        let x2: u8 = if (x1 & 0xC0u8) == 0u8 { x1 << 2u8 } else { x1 };
        let n2: u32 = if (x1 & 0xC0u8) == 0u8 { add(n1, 2u32) } else { n1 };
        n == if (x2 & 0x80u8) == 0u8 { add(n2, 1u32) } else { n2 }
    }) ==> (n < 8u32 && ((b >> sub(7u8, n as u8)) & 1u8) != 0u8)) by (bit_vector);

    assert forall|j: int| 0 <= j < n as int implies !byte_bit(b, j) by {
        let ju: u32 = j as u32;
        assert(b != 0u8 && ju < n && ({
            let x1: u8 = if (b & 0xF0u8) == 0u8 { b << 4u8 } else { b };
            let n1: u32 = if (b & 0xF0u8) == 0u8 { 4u32 } else { 0u32 };
            let x2: u8 = if (x1 & 0xC0u8) == 0u8 { x1 << 2u8 } else { x1 };
            let n2: u32 = if (x1 & 0xC0u8) == 0u8 { add(n1, 2u32) } else { n1 };
            n == if (x2 & 0x80u8) == 0u8 { add(n2, 1u32) } else { n2 }
        }) ==> ((b >> sub(7u8, ju as u8)) & 1u8) == 0u8) by (bit_vector);
    };
}

proof fn lemma_byte_shl_bits(raw: u8, bit_offset: u8)
    requires
        bit_offset < 8,
    ensures
        forall|j: int| 0 <= j < 8 - bit_offset ==> #[trigger] byte_bit(raw << bit_offset, j) == byte_bit(raw, (bit_offset as int) + j),
        forall|j: int| 8 - bit_offset <= j < 8 ==> !#[trigger] byte_bit(raw << bit_offset, j),
        (raw << bit_offset) == 0u8 <==> (forall|k: int| (bit_offset as int) <= k < 8 ==> !#[trigger] byte_bit(raw, k)),
{
    let shifted: u8 = raw << bit_offset;
    assert forall|j: int| 0 <= j < 8 - bit_offset implies byte_bit(shifted, j) == byte_bit(raw, (bit_offset as int) + j) by {
        let ju: u8 = j as u8;
        assert(bit_offset < 8u8 && ju < sub(8u8, bit_offset) && shifted == (raw << bit_offset) ==>
            (((shifted >> sub(7u8, ju)) & 1u8) != 0u8)
            == (((raw >> sub(7u8, add(bit_offset, ju))) & 1u8) != 0u8)) by (bit_vector);
    };
    assert forall|j: int| 8 - bit_offset <= j < 8 implies !byte_bit(shifted, j) by {
        let ju: u8 = j as u8;
        assert(bit_offset < 8u8 && sub(8u8, bit_offset) <= ju && ju < 8u8 && shifted == (raw << bit_offset) ==>
            ((shifted >> sub(7u8, ju)) & 1u8) == 0u8) by (bit_vector);
    };
    if shifted == 0u8 {
        assert forall|k: int| (bit_offset as int) <= k < 8 implies !byte_bit(raw, k) by {
            let ku: u8 = k as u8;
            assert(bit_offset < 8u8 && bit_offset <= ku && ku < 8u8 && (raw << bit_offset) == 0u8 ==>
                ((raw >> sub(7u8, ku)) & 1u8) == 0u8) by (bit_vector);
        };
    } else {
        let x1: u8 = if (shifted & 0xF0u8) == 0u8 { shifted << 4u8 } else { shifted };
        let n1: u32 = if (shifted & 0xF0u8) == 0u8 { 4u32 } else { 0u32 };
        let x2: u8 = if (x1 & 0xC0u8) == 0u8 { x1 << 2u8 } else { x1 };
        let n2: u32 = if (x1 & 0xC0u8) == 0u8 { add(n1, 2u32) } else { n1 };
        let z: u32 = if (x2 & 0x80u8) == 0u8 { add(n2, 1u32) } else { n2 };
        lemma_clz_u8_nonzero_spec(shifted, z);
        assert(z < 8 - bit_offset);
        assert(byte_bit(raw, (bit_offset as int) + (z as int)));
    }
}

proof fn lemma_align_zero_mask(b: u8, bit_offset: u8)
    requires
        1 <= bit_offset && bit_offset < 8,
    ensures
        ({
            let rem: u8 = (8 - bit_offset) as u8;
            let mask: u8 = ((1u8 << rem) - 1) as u8;
            (b & mask) == 0u8 <==> (forall|j: int| (bit_offset as int) <= j < 8 ==> !#[trigger] byte_bit(b, j))
        }),
{
    let rem: u8 = (8 - bit_offset) as u8;
    let mask: u8 = ((1u8 << rem) - 1) as u8;
    assert(1u8 <= bit_offset && bit_offset < 8u8 && rem == sub(8u8, bit_offset) && mask == sub(1u8 << rem, 1u8)
        ==> ((b & mask) == 0u8 <==> (b << bit_offset) == 0u8)) by (bit_vector);
    lemma_byte_shl_bits(b, bit_offset);
}

pub proof fn lemma_signed_i32_roundtrip(v: i32, n: u32)
    requires
        1 <= n && n <= 32,
        signed_i32_fits(v, n as nat),
    ensures
        n < 32 ==> (signed_i32_to_u32(v, n as nat) >> n) == 0u32,
        u32_to_signed_i32(signed_i32_to_u32(v, n as nat), n as nat) == v,
{
    if n < 32 {
        assert(1u32 <= n && n < 32u32 ==> (1i32 << sub(n, 1u32)) > 0i32 && (1u32 << n) >= 1u32) by (bit_vector);
        let half: i32 = 1i32 << (n - 1);
        let lo: i32 = (-half) as i32;
        let hi: i32 = (half - 1) as i32;
        let mask: u32 = ((1u32 << n) - 1) as u32;
        let u: u32 = (v as u32) & mask;
        let sb: u32 = 1u32 << (n - 1);
        assert(lo as int == -(half as int));
        assert(hi as int == (half as int) - 1);
        assert(lo <= v && v <= hi);
        assert(u == signed_i32_to_u32(v, n as nat));
        assert(u32_to_signed_i32(u, n as nat) == if u >= sb { (u | (!0u32 << n)) as i32 } else { u as i32 });
        assert(
            1u32 <= n && n < 32u32
            && half == (1i32 << sub(n, 1u32))
            && lo == sub(0i32, half)
            && hi == sub(half, 1i32)
            && lo <= v && v <= hi
            && mask == sub(1u32 << n, 1u32)
            && u == ((v as u32) & mask)
            && sb == (1u32 << sub(n, 1u32))
            ==> (
                (u >> n) == 0u32
                && (if u >= sb { (u | (!0u32 << n)) as i32 } else { u as i32 }) == v
            )
        ) by (bit_vector);
    } else {
        assert(((v as u32) as i32) == v) by (bit_vector);
    }
}

pub proof fn lemma_signed_i64_roundtrip(v: i64, n: u32)
    requires
        1 <= n && n <= 64,
        signed_i64_fits(v, n as nat),
    ensures
        n < 64 ==> (signed_i64_to_u64(v, n as nat) >> (n as u64)) == 0u64,
        u64_to_signed_i64(signed_i64_to_u64(v, n as nat), n as nat) == v,
{
    if n < 64 {
        let n64: u64 = n as u64;
        assert(1u64 <= n64 && n64 < 64u64 ==> (1i64 << sub(n64, 1u64)) > 0i64 && (1u64 << n64) >= 1u64) by (bit_vector);
        let half: i64 = 1i64 << (n64 - 1);
        let lo: i64 = (-half) as i64;
        let hi: i64 = (half - 1) as i64;
        let mask: u64 = ((1u64 << n64) - 1) as u64;
        let u: u64 = (v as u64) & mask;
        let sb: u64 = 1u64 << (n64 - 1);
        assert(lo as int == -(half as int));
        assert(hi as int == (half as int) - 1);
        assert(lo <= v && v <= hi);
        assert(u == signed_i64_to_u64(v, n as nat));
        assert(u64_to_signed_i64(u, n as nat) == if u >= sb { (u | (!0u64 << n64)) as i64 } else { u as i64 });
        assert(
            1u64 <= n64 && n64 < 64u64
            && half == (1i64 << sub(n64, 1u64))
            && lo == sub(0i64, half)
            && hi == sub(half, 1i64)
            && lo <= v && v <= hi
            && mask == sub(1u64 << n64, 1u64)
            && u == ((v as u64) & mask)
            && sb == (1u64 << sub(n64, 1u64))
            ==> (
                (u >> n64) == 0u64
                && (if u >= sb { (u | (!0u64 << n64)) as i64 } else { u as i64 }) == v
            )
        ) by (bit_vector);
    } else {
        assert(((v as u64) as i64) == v) by (bit_vector);
    }
}

proof fn lemma_utf8_u32_decode_bv(val: u32)
    requires
        val < 0x8000_0000u32,
    ensures
        ({
            let bs = utf8_u32_spec(val);
            1 <= bs.len() && bs.len() <= 6
            && if val < 0x80u32 {
                (bs[0] & 0x80u8) == 0u8 && (bs[0] as u32) == val
            } else if val < 0x800u32 {
                (bs[0] & 0xE0u8) == 0xC0u8 && (bs[1] & 0xC0u8) == 0x80u8
                    && ((((bs[0] & 0x1Fu8) as u32) << 6u32) | ((bs[1] & 0x3Fu8) as u32)) == val
            } else if val < 0x1_0000u32 {
                (bs[0] & 0xF0u8) == 0xE0u8 && (bs[1] & 0xC0u8) == 0x80u8 && (bs[2] & 0xC0u8) == 0x80u8
                    && ((((((bs[0] & 0x0Fu8) as u32) << 6u32) | ((bs[1] & 0x3Fu8) as u32)) << 6u32)
                        | ((bs[2] & 0x3Fu8) as u32)) == val
            } else if val < 0x20_0000u32 {
                (bs[0] & 0xF8u8) == 0xF0u8
                    && (bs[1] & 0xC0u8) == 0x80u8 && (bs[2] & 0xC0u8) == 0x80u8 && (bs[3] & 0xC0u8) == 0x80u8
                    && ((((((((bs[0] & 0x07u8) as u32) << 6u32) | ((bs[1] & 0x3Fu8) as u32)) << 6u32)
                        | ((bs[2] & 0x3Fu8) as u32)) << 6u32) | ((bs[3] & 0x3Fu8) as u32)) == val
            } else if val < 0x0400_0000u32 {
                (bs[0] & 0xFCu8) == 0xF8u8
                    && (bs[1] & 0xC0u8) == 0x80u8 && (bs[2] & 0xC0u8) == 0x80u8
                    && (bs[3] & 0xC0u8) == 0x80u8 && (bs[4] & 0xC0u8) == 0x80u8
                    && ((((((((((bs[0] & 0x03u8) as u32) << 6u32) | ((bs[1] & 0x3Fu8) as u32)) << 6u32)
                        | ((bs[2] & 0x3Fu8) as u32)) << 6u32) | ((bs[3] & 0x3Fu8) as u32)) << 6u32)
                        | ((bs[4] & 0x3Fu8) as u32)) == val
            } else {
                (bs[0] & 0xFEu8) == 0xFCu8
                    && (bs[1] & 0xC0u8) == 0x80u8 && (bs[2] & 0xC0u8) == 0x80u8
                    && (bs[3] & 0xC0u8) == 0x80u8 && (bs[4] & 0xC0u8) == 0x80u8 && (bs[5] & 0xC0u8) == 0x80u8
                    && ((((((((((((bs[0] & 0x01u8) as u32) << 6u32) | ((bs[1] & 0x3Fu8) as u32)) << 6u32)
                        | ((bs[2] & 0x3Fu8) as u32)) << 6u32) | ((bs[3] & 0x3Fu8) as u32)) << 6u32)
                        | ((bs[4] & 0x3Fu8) as u32)) << 6u32) | ((bs[5] & 0x3Fu8) as u32)) == val
            }
        }),
{
    if val < 0x80u32 {
        let b0: u8 = val as u8;
        assert(val < 0x80u32 && b0 == (val as u8) ==> ((b0 & 0x80u8) == 0u8 && (b0 as u32) == val)) by (bit_vector);
    } else if val < 0x800u32 {
        let b0: u8 = (0xC0u32 | (val >> 6u32)) as u8;
        let b1: u8 = (0x80u32 | (val & 0x3Fu32)) as u8;
        assert(val < 0x800u32 && b0 == ((0xC0u32 | (val >> 6u32)) as u8) && b1 == ((0x80u32 | (val & 0x3Fu32)) as u8)
            ==> ((b0 & 0xE0u8) == 0xC0u8 && (b1 & 0xC0u8) == 0x80u8
                && ((((b0 & 0x1Fu8) as u32) << 6u32) | ((b1 & 0x3Fu8) as u32)) == val)) by (bit_vector);
    } else if val < 0x1_0000u32 {
        let b0: u8 = (0xE0u32 | (val >> 12u32)) as u8;
        let b1: u8 = (0x80u32 | ((val >> 6u32) & 0x3Fu32)) as u8;
        let b2: u8 = (0x80u32 | (val & 0x3Fu32)) as u8;
        assert(val < 0x1_0000u32
            && b0 == ((0xE0u32 | (val >> 12u32)) as u8)
            && b1 == ((0x80u32 | ((val >> 6u32) & 0x3Fu32)) as u8)
            && b2 == ((0x80u32 | (val & 0x3Fu32)) as u8)
            ==> ((b0 & 0xF0u8) == 0xE0u8 && (b1 & 0xC0u8) == 0x80u8 && (b2 & 0xC0u8) == 0x80u8
                && ((((((b0 & 0x0Fu8) as u32) << 6u32) | ((b1 & 0x3Fu8) as u32)) << 6u32)
                    | ((b2 & 0x3Fu8) as u32)) == val)) by (bit_vector);
    } else if val < 0x20_0000u32 {
        let b0: u8 = (0xF0u32 | (val >> 18u32)) as u8;
        let b1: u8 = (0x80u32 | ((val >> 12u32) & 0x3Fu32)) as u8;
        let b2: u8 = (0x80u32 | ((val >> 6u32) & 0x3Fu32)) as u8;
        let b3: u8 = (0x80u32 | (val & 0x3Fu32)) as u8;
        assert(val < 0x20_0000u32
            && b0 == ((0xF0u32 | (val >> 18u32)) as u8)
            && b1 == ((0x80u32 | ((val >> 12u32) & 0x3Fu32)) as u8)
            && b2 == ((0x80u32 | ((val >> 6u32) & 0x3Fu32)) as u8)
            && b3 == ((0x80u32 | (val & 0x3Fu32)) as u8)
            ==> ((b0 & 0xF8u8) == 0xF0u8
                && (b1 & 0xC0u8) == 0x80u8 && (b2 & 0xC0u8) == 0x80u8 && (b3 & 0xC0u8) == 0x80u8
                && ((((((((b0 & 0x07u8) as u32) << 6u32) | ((b1 & 0x3Fu8) as u32)) << 6u32)
                    | ((b2 & 0x3Fu8) as u32)) << 6u32) | ((b3 & 0x3Fu8) as u32)) == val)) by (bit_vector);
    } else if val < 0x0400_0000u32 {
        let b0: u8 = (0xF8u32 | (val >> 24u32)) as u8;
        let b1: u8 = (0x80u32 | ((val >> 18u32) & 0x3Fu32)) as u8;
        let b2: u8 = (0x80u32 | ((val >> 12u32) & 0x3Fu32)) as u8;
        let b3: u8 = (0x80u32 | ((val >> 6u32) & 0x3Fu32)) as u8;
        let b4: u8 = (0x80u32 | (val & 0x3Fu32)) as u8;
        assert(val < 0x0400_0000u32
            && b0 == ((0xF8u32 | (val >> 24u32)) as u8)
            && b1 == ((0x80u32 | ((val >> 18u32) & 0x3Fu32)) as u8)
            && b2 == ((0x80u32 | ((val >> 12u32) & 0x3Fu32)) as u8)
            && b3 == ((0x80u32 | ((val >> 6u32) & 0x3Fu32)) as u8)
            && b4 == ((0x80u32 | (val & 0x3Fu32)) as u8)
            ==> ((b0 & 0xFCu8) == 0xF8u8
                && (b1 & 0xC0u8) == 0x80u8 && (b2 & 0xC0u8) == 0x80u8
                && (b3 & 0xC0u8) == 0x80u8 && (b4 & 0xC0u8) == 0x80u8
                && ((((((((((b0 & 0x03u8) as u32) << 6u32) | ((b1 & 0x3Fu8) as u32)) << 6u32)
                    | ((b2 & 0x3Fu8) as u32)) << 6u32) | ((b3 & 0x3Fu8) as u32)) << 6u32)
                    | ((b4 & 0x3Fu8) as u32)) == val)) by (bit_vector);
    } else {
        let b0: u8 = (0xFCu32 | (val >> 30u32)) as u8;
        let b1: u8 = (0x80u32 | ((val >> 24u32) & 0x3Fu32)) as u8;
        let b2: u8 = (0x80u32 | ((val >> 18u32) & 0x3Fu32)) as u8;
        let b3: u8 = (0x80u32 | ((val >> 12u32) & 0x3Fu32)) as u8;
        let b4: u8 = (0x80u32 | ((val >> 6u32) & 0x3Fu32)) as u8;
        let b5: u8 = (0x80u32 | (val & 0x3Fu32)) as u8;
        assert(val < 0x8000_0000u32
            && b0 == ((0xFCu32 | (val >> 30u32)) as u8)
            && b1 == ((0x80u32 | ((val >> 24u32) & 0x3Fu32)) as u8)
            && b2 == ((0x80u32 | ((val >> 18u32) & 0x3Fu32)) as u8)
            && b3 == ((0x80u32 | ((val >> 12u32) & 0x3Fu32)) as u8)
            && b4 == ((0x80u32 | ((val >> 6u32) & 0x3Fu32)) as u8)
            && b5 == ((0x80u32 | (val & 0x3Fu32)) as u8)
            ==> ((b0 & 0xFEu8) == 0xFCu8
                && (b1 & 0xC0u8) == 0x80u8 && (b2 & 0xC0u8) == 0x80u8
                && (b3 & 0xC0u8) == 0x80u8 && (b4 & 0xC0u8) == 0x80u8 && (b5 & 0xC0u8) == 0x80u8
                && ((((((((((((b0 & 0x01u8) as u32) << 6u32) | ((b1 & 0x3Fu8) as u32)) << 6u32)
                    | ((b2 & 0x3Fu8) as u32)) << 6u32) | ((b3 & 0x3Fu8) as u32)) << 6u32)
                    | ((b4 & 0x3Fu8) as u32)) << 6u32) | ((b5 & 0x3Fu8) as u32)) == val)) by (bit_vector);
    }
}

proof fn lemma_utf8_u64_decode_bv(val: u64)
    requires
        val <= 0x000F_FFFF_FFFFu64,
    ensures
        ({
            let bs = utf8_u64_spec(val);
            1 <= bs.len() && bs.len() <= 7
            && if val < 0x80u64 {
                (bs[0] & 0x80u8) == 0u8 && (bs[0] as u64) == val
            } else if val < 0x800u64 {
                (bs[0] & 0xE0u8) == 0xC0u8 && (bs[1] & 0xC0u8) == 0x80u8
                    && ((((bs[0] & 0x1Fu8) as u64) << 6u64) | ((bs[1] & 0x3Fu8) as u64)) == val
            } else if val < 0x1_0000u64 {
                (bs[0] & 0xF0u8) == 0xE0u8 && (bs[1] & 0xC0u8) == 0x80u8 && (bs[2] & 0xC0u8) == 0x80u8
                    && ((((((bs[0] & 0x0Fu8) as u64) << 6u64) | ((bs[1] & 0x3Fu8) as u64)) << 6u64)
                        | ((bs[2] & 0x3Fu8) as u64)) == val
            } else if val < 0x20_0000u64 {
                (bs[0] & 0xF8u8) == 0xF0u8
                    && (bs[1] & 0xC0u8) == 0x80u8 && (bs[2] & 0xC0u8) == 0x80u8 && (bs[3] & 0xC0u8) == 0x80u8
                    && ((((((((bs[0] & 0x07u8) as u64) << 6u64) | ((bs[1] & 0x3Fu8) as u64)) << 6u64)
                        | ((bs[2] & 0x3Fu8) as u64)) << 6u64) | ((bs[3] & 0x3Fu8) as u64)) == val
            } else if val < 0x0400_0000u64 {
                (bs[0] & 0xFCu8) == 0xF8u8
                    && (bs[1] & 0xC0u8) == 0x80u8 && (bs[2] & 0xC0u8) == 0x80u8
                    && (bs[3] & 0xC0u8) == 0x80u8 && (bs[4] & 0xC0u8) == 0x80u8
                    && ((((((((((bs[0] & 0x03u8) as u64) << 6u64) | ((bs[1] & 0x3Fu8) as u64)) << 6u64)
                        | ((bs[2] & 0x3Fu8) as u64)) << 6u64) | ((bs[3] & 0x3Fu8) as u64)) << 6u64)
                        | ((bs[4] & 0x3Fu8) as u64)) == val
            } else if val < 0x8000_0000u64 {
                (bs[0] & 0xFEu8) == 0xFCu8
                    && (bs[1] & 0xC0u8) == 0x80u8 && (bs[2] & 0xC0u8) == 0x80u8
                    && (bs[3] & 0xC0u8) == 0x80u8 && (bs[4] & 0xC0u8) == 0x80u8 && (bs[5] & 0xC0u8) == 0x80u8
                    && ((((((((((((bs[0] & 0x01u8) as u64) << 6u64) | ((bs[1] & 0x3Fu8) as u64)) << 6u64)
                        | ((bs[2] & 0x3Fu8) as u64)) << 6u64) | ((bs[3] & 0x3Fu8) as u64)) << 6u64)
                        | ((bs[4] & 0x3Fu8) as u64)) << 6u64) | ((bs[5] & 0x3Fu8) as u64)) == val
            } else {
                bs[0] == 0xFEu8
                    && (bs[1] & 0xC0u8) == 0x80u8 && (bs[2] & 0xC0u8) == 0x80u8
                    && (bs[3] & 0xC0u8) == 0x80u8 && (bs[4] & 0xC0u8) == 0x80u8
                    && (bs[5] & 0xC0u8) == 0x80u8 && (bs[6] & 0xC0u8) == 0x80u8
                    && ((((((((((((0u64 << 6u64) | ((bs[1] & 0x3Fu8) as u64)) << 6u64)
                        | ((bs[2] & 0x3Fu8) as u64)) << 6u64) | ((bs[3] & 0x3Fu8) as u64)) << 6u64)
                        | ((bs[4] & 0x3Fu8) as u64)) << 6u64) | ((bs[5] & 0x3Fu8) as u64)) << 6u64)
                        | ((bs[6] & 0x3Fu8) as u64)) == val
            }
        }),
{
    if val < 0x80u64 {
        let b0: u8 = val as u8;
        assert(val < 0x80u64 && b0 == (val as u8) ==> ((b0 & 0x80u8) == 0u8 && (b0 as u64) == val)) by (bit_vector);
    } else if val < 0x800u64 {
        let b0: u8 = (0xC0u64 | (val >> 6u64)) as u8;
        let b1: u8 = (0x80u64 | (val & 0x3Fu64)) as u8;
        assert(val < 0x800u64 && b0 == ((0xC0u64 | (val >> 6u64)) as u8) && b1 == ((0x80u64 | (val & 0x3Fu64)) as u8)
            ==> ((b0 & 0xE0u8) == 0xC0u8 && (b1 & 0xC0u8) == 0x80u8
                && ((((b0 & 0x1Fu8) as u64) << 6u64) | ((b1 & 0x3Fu8) as u64)) == val)) by (bit_vector);
    } else if val < 0x1_0000u64 {
        let b0: u8 = (0xE0u64 | (val >> 12u64)) as u8;
        let b1: u8 = (0x80u64 | ((val >> 6u64) & 0x3Fu64)) as u8;
        let b2: u8 = (0x80u64 | (val & 0x3Fu64)) as u8;
        assert(val < 0x1_0000u64
            && b0 == ((0xE0u64 | (val >> 12u64)) as u8)
            && b1 == ((0x80u64 | ((val >> 6u64) & 0x3Fu64)) as u8)
            && b2 == ((0x80u64 | (val & 0x3Fu64)) as u8)
            ==> ((b0 & 0xF0u8) == 0xE0u8 && (b1 & 0xC0u8) == 0x80u8 && (b2 & 0xC0u8) == 0x80u8
                && ((((((b0 & 0x0Fu8) as u64) << 6u64) | ((b1 & 0x3Fu8) as u64)) << 6u64)
                    | ((b2 & 0x3Fu8) as u64)) == val)) by (bit_vector);
    } else if val < 0x20_0000u64 {
        let b0: u8 = (0xF0u64 | (val >> 18u64)) as u8;
        let b1: u8 = (0x80u64 | ((val >> 12u64) & 0x3Fu64)) as u8;
        let b2: u8 = (0x80u64 | ((val >> 6u64) & 0x3Fu64)) as u8;
        let b3: u8 = (0x80u64 | (val & 0x3Fu64)) as u8;
        assert(val < 0x20_0000u64
            && b0 == ((0xF0u64 | (val >> 18u64)) as u8)
            && b1 == ((0x80u64 | ((val >> 12u64) & 0x3Fu64)) as u8)
            && b2 == ((0x80u64 | ((val >> 6u64) & 0x3Fu64)) as u8)
            && b3 == ((0x80u64 | (val & 0x3Fu64)) as u8)
            ==> ((b0 & 0xF8u8) == 0xF0u8
                && (b1 & 0xC0u8) == 0x80u8 && (b2 & 0xC0u8) == 0x80u8 && (b3 & 0xC0u8) == 0x80u8
                && ((((((((b0 & 0x07u8) as u64) << 6u64) | ((b1 & 0x3Fu8) as u64)) << 6u64)
                    | ((b2 & 0x3Fu8) as u64)) << 6u64) | ((b3 & 0x3Fu8) as u64)) == val)) by (bit_vector);
    } else if val < 0x0400_0000u64 {
        let b0: u8 = (0xF8u64 | (val >> 24u64)) as u8;
        let b1: u8 = (0x80u64 | ((val >> 18u64) & 0x3Fu64)) as u8;
        let b2: u8 = (0x80u64 | ((val >> 12u64) & 0x3Fu64)) as u8;
        let b3: u8 = (0x80u64 | ((val >> 6u64) & 0x3Fu64)) as u8;
        let b4: u8 = (0x80u64 | (val & 0x3Fu64)) as u8;
        assert(val < 0x0400_0000u64
            && b0 == ((0xF8u64 | (val >> 24u64)) as u8)
            && b1 == ((0x80u64 | ((val >> 18u64) & 0x3Fu64)) as u8)
            && b2 == ((0x80u64 | ((val >> 12u64) & 0x3Fu64)) as u8)
            && b3 == ((0x80u64 | ((val >> 6u64) & 0x3Fu64)) as u8)
            && b4 == ((0x80u64 | (val & 0x3Fu64)) as u8)
            ==> ((b0 & 0xFCu8) == 0xF8u8
                && (b1 & 0xC0u8) == 0x80u8 && (b2 & 0xC0u8) == 0x80u8
                && (b3 & 0xC0u8) == 0x80u8 && (b4 & 0xC0u8) == 0x80u8
                && ((((((((((b0 & 0x03u8) as u64) << 6u64) | ((b1 & 0x3Fu8) as u64)) << 6u64)
                    | ((b2 & 0x3Fu8) as u64)) << 6u64) | ((b3 & 0x3Fu8) as u64)) << 6u64)
                    | ((b4 & 0x3Fu8) as u64)) == val)) by (bit_vector);
    } else if val < 0x8000_0000u64 {
        let b0: u8 = (0xFCu64 | (val >> 30u64)) as u8;
        let b1: u8 = (0x80u64 | ((val >> 24u64) & 0x3Fu64)) as u8;
        let b2: u8 = (0x80u64 | ((val >> 18u64) & 0x3Fu64)) as u8;
        let b3: u8 = (0x80u64 | ((val >> 12u64) & 0x3Fu64)) as u8;
        let b4: u8 = (0x80u64 | ((val >> 6u64) & 0x3Fu64)) as u8;
        let b5: u8 = (0x80u64 | (val & 0x3Fu64)) as u8;
        assert(val < 0x8000_0000u64
            && b0 == ((0xFCu64 | (val >> 30u64)) as u8)
            && b1 == ((0x80u64 | ((val >> 24u64) & 0x3Fu64)) as u8)
            && b2 == ((0x80u64 | ((val >> 18u64) & 0x3Fu64)) as u8)
            && b3 == ((0x80u64 | ((val >> 12u64) & 0x3Fu64)) as u8)
            && b4 == ((0x80u64 | ((val >> 6u64) & 0x3Fu64)) as u8)
            && b5 == ((0x80u64 | (val & 0x3Fu64)) as u8)
            ==> ((b0 & 0xFEu8) == 0xFCu8
                && (b1 & 0xC0u8) == 0x80u8 && (b2 & 0xC0u8) == 0x80u8
                && (b3 & 0xC0u8) == 0x80u8 && (b4 & 0xC0u8) == 0x80u8 && (b5 & 0xC0u8) == 0x80u8
                && ((((((((((((b0 & 0x01u8) as u64) << 6u64) | ((b1 & 0x3Fu8) as u64)) << 6u64)
                    | ((b2 & 0x3Fu8) as u64)) << 6u64) | ((b3 & 0x3Fu8) as u64)) << 6u64)
                    | ((b4 & 0x3Fu8) as u64)) << 6u64) | ((b5 & 0x3Fu8) as u64)) == val)) by (bit_vector);
    } else {
        let b1: u8 = (0x80u64 | ((val >> 30u64) & 0x3Fu64)) as u8;
        let b2: u8 = (0x80u64 | ((val >> 24u64) & 0x3Fu64)) as u8;
        let b3: u8 = (0x80u64 | ((val >> 18u64) & 0x3Fu64)) as u8;
        let b4: u8 = (0x80u64 | ((val >> 12u64) & 0x3Fu64)) as u8;
        let b5: u8 = (0x80u64 | ((val >> 6u64) & 0x3Fu64)) as u8;
        let b6: u8 = (0x80u64 | (val & 0x3Fu64)) as u8;
        assert(val <= 0x000F_FFFF_FFFFu64
            && b1 == ((0x80u64 | ((val >> 30u64) & 0x3Fu64)) as u8)
            && b2 == ((0x80u64 | ((val >> 24u64) & 0x3Fu64)) as u8)
            && b3 == ((0x80u64 | ((val >> 18u64) & 0x3Fu64)) as u8)
            && b4 == ((0x80u64 | ((val >> 12u64) & 0x3Fu64)) as u8)
            && b5 == ((0x80u64 | ((val >> 6u64) & 0x3Fu64)) as u8)
            && b6 == ((0x80u64 | (val & 0x3Fu64)) as u8)
            ==> ((b1 & 0xC0u8) == 0x80u8 && (b2 & 0xC0u8) == 0x80u8
                && (b3 & 0xC0u8) == 0x80u8 && (b4 & 0xC0u8) == 0x80u8
                && (b5 & 0xC0u8) == 0x80u8 && (b6 & 0xC0u8) == 0x80u8
                && ((((((((((((0u64 << 6u64) | ((b1 & 0x3Fu8) as u64)) << 6u64)
                    | ((b2 & 0x3Fu8) as u64)) << 6u64) | ((b3 & 0x3Fu8) as u64)) << 6u64)
                    | ((b4 & 0x3Fu8) as u64)) << 6u64) | ((b5 & 0x3Fu8) as u64)) << 6u64)
                    | ((b6 & 0x3Fu8) as u64)) == val)) by (bit_vector);
    }
}

proof fn lemma_rice_split_join(u: u32, k: u8)
    requires
        k <= 30,
    ensures
        ({
            let q: u32 = u >> (k as u32);
            let r: u32 = if k == 0u8 { 0u32 } else { u & (((1u32 << (k as u32)) - 1) as u32) };
            q <= (0xFFFF_FFFFu32 >> (k as u32))
                && (k == 0u8 || (r >> (k as u32)) == 0u32)
                && ((q << (k as u32)) | r) == u
        }),
{
    let ku: u32 = k as u32;
    let q: u32 = u >> ku;
    let r: u32 = if ku == 0u32 { 0u32 } else { u & sub(1u32 << ku, 1u32) };
    assert(ku <= 30u32 && q == (u >> ku) && r == (if ku == 0u32 { 0u32 } else { u & sub(1u32 << ku, 1u32) })
        ==> (q <= (0xFFFF_FFFFu32 >> ku) && (ku == 0u32 || (r >> ku) == 0u32) && ((q << ku) | r) == u))
        by (bit_vector);
}

proof fn lemma_partition_offsets(blocksize: nat, predictor_order: nat, partition_order: nat)
    requires
        blocksize > 0,
        predictor_order <= blocksize,
        partition_order <= 15,
        blocksize % pow2(partition_order) == 0,
        blocksize / pow2(partition_order) >= predictor_order,
    ensures
        ({
            let num_parts = pow2(partition_order);
            let part_samples = blocksize / num_parts;
            num_parts >= 1
                && num_parts * part_samples == blocksize
                && part_samples >= predictor_order
        }),
{
    lemma_pow2_positive(partition_order);
    let num_parts = pow2(partition_order);
    let part_samples = blocksize / num_parts;
    assert(num_parts * part_samples == blocksize) by (nonlinear_arith)
        requires
            num_parts > 0,
            blocksize % num_parts == 0,
            part_samples == blocksize / num_parts;
}

proof fn lemma_utf8_bytes_from_bits(bs: Seq<u8>, suffix: Seq<bool>, k: int)
    requires
        0 <= k < bs.len(),
    ensures
        ({
            let all = bytes_to_bits(bs) + suffix;
            all.skip(k * 8).len() >= 8
                && all.skip(k * 8).subrange(0, 8) =~= byte_bits_prefix(bs[k], 8nat)
                && all.skip(k * 8).skip(8) =~= all.skip((k + 1) * 8)
        }),
{
    let all = bytes_to_bits(bs) + suffix;
    assert forall|j: int| 0 <= j < 8 implies all.skip(k * 8).subrange(0, 8)[j] == byte_bit(bs[k], j) by {
        assert((k * 8 + j) / 8 == k);
        assert((k * 8 + j) % 8 == j);
    };
    assert(all.skip(k * 8).skip(8) =~= all.skip((k + 1) * 8));
}

/// Pure functional specification of little-endian 4-byte encoding for `u32`.
pub open spec fn u32_le_bytes_spec(val: u32) -> Seq<u8> {
    seq![
        (val & 0xFFu32) as u8,
        ((val >> 8u32) & 0xFFu32) as u8,
        ((val >> 16u32) & 0xFFu32) as u8,
        ((val >> 24u32) & 0xFFu32) as u8,
    ]
}

/// Pure functional specification of little-endian 4-byte decoding for `u32`.
pub open spec fn u32_from_le_bytes_spec(b0: u8, b1: u8, b2: u8, b3: u8) -> u32 {
    (b0 as u32)
        | ((b1 as u32) << 8u32)
        | ((b2 as u32) << 16u32)
        | ((b3 as u32) << 24u32)
}

pub proof fn lemma_u32_le_roundtrip(val: u32)
    ensures
        ({
            let bs = u32_le_bytes_spec(val);
            bs.len() == 4
                && u32_from_le_bytes_spec(bs[0], bs[1], bs[2], bs[3]) == val
        }),
{
    let b0: u8 = (val & 0xFFu32) as u8;
    let b1: u8 = ((val >> 8u32) & 0xFFu32) as u8;
    let b2: u8 = ((val >> 16u32) & 0xFFu32) as u8;
    let b3: u8 = ((val >> 24u32) & 0xFFu32) as u8;
    assert(
        b0 == ((val & 0xFFu32) as u8)
        && b1 == (((val >> 8u32) & 0xFFu32) as u8)
        && b2 == (((val >> 16u32) & 0xFFu32) as u8)
        && b3 == (((val >> 24u32) & 0xFFu32) as u8)
        ==> ((b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32)) == val
    ) by (bit_vector);
}

proof fn lemma_u32_from_le_bytes_encode(b0: u8, b1: u8, b2: u8, b3: u8)
    ensures
        u32_le_bytes_spec(u32_from_le_bytes_spec(b0, b1, b2, b3)) =~= seq![b0, b1, b2, b3],
{
    let v: u32 = (b0 as u32)
        | ((b1 as u32) << 8u32)
        | ((b2 as u32) << 16u32)
        | ((b3 as u32) << 24u32);
    assert(
        v == ((b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32))
        ==> (
            ((v & 0xFFu32) as u8) == b0
            && (((v >> 8u32) & 0xFFu32) as u8) == b1
            && (((v >> 16u32) & 0xFFu32) as u8) == b2
            && (((v >> 24u32) & 0xFFu32) as u8) == b3
        )
    ) by (bit_vector);
}

proof fn lemma_bytes_to_bits_injective_4(a: Seq<u8>, b: Seq<u8>)
    requires
        a.len() == 4,
        b.len() == 4,
        bytes_to_bits(a) =~= bytes_to_bits(b),
    ensures
        a =~= b,
{
    assert forall|k: int| 0 <= k < 4 implies a[k] == b[k] by {
        assert forall|j: int| 0 <= j < 8 implies byte_bit(a[k], j) == byte_bit(b[k], j) by {
            let idx = k * 8 + j;
            assert(bytes_to_bits(a)[idx] == bytes_to_bits(b)[idx]);
            assert(idx / 8 == k);
            assert(idx % 8 == j);
        };
        assert(byte_bits_prefix(a[k], 8nat) =~= byte_bits_prefix(b[k], 8nat));
        lemma_byte_eq_from_bits(a[k], b[k]);
    };
}

/// Pure functional decoder specification for FLAC UTF-8 31-bit coded numbers.
pub open spec fn utf8_u32_decode_spec(bs: Seq<u8>) -> Option<u32> {
    if bs.len() == 0 {
        None
    } else {
        let b0 = bs[0];
        if (b0 & 0x80u8) == 0u8 {
            if bs.len() == 1 {
                Some(b0 as u32)
            } else {
                None
            }
        } else if (b0 & 0xE0u8) == 0xC0u8 {
            if bs.len() == 2 && (bs[1] & 0xC0u8) == 0x80u8 {
                Some((((b0 & 0x1Fu8) as u32) << 6u32) | ((bs[1] & 0x3Fu8) as u32))
            } else {
                None
            }
        } else if (b0 & 0xF0u8) == 0xE0u8 {
            if bs.len() == 3 && (bs[1] & 0xC0u8) == 0x80u8 && (bs[2] & 0xC0u8) == 0x80u8 {
                Some(
                    (((((b0 & 0x0Fu8) as u32) << 6u32) | ((bs[1] & 0x3Fu8) as u32)) << 6u32)
                        | ((bs[2] & 0x3Fu8) as u32),
                )
            } else {
                None
            }
        } else if (b0 & 0xF8u8) == 0xF0u8 {
            if bs.len() == 4
                && (bs[1] & 0xC0u8) == 0x80u8
                && (bs[2] & 0xC0u8) == 0x80u8
                && (bs[3] & 0xC0u8) == 0x80u8
            {
                Some(
                    (((((((b0 & 0x07u8) as u32) << 6u32) | ((bs[1] & 0x3Fu8) as u32)) << 6u32)
                        | ((bs[2] & 0x3Fu8) as u32)) << 6u32)
                        | ((bs[3] & 0x3Fu8) as u32),
                )
            } else {
                None
            }
        } else if (b0 & 0xFCu8) == 0xF8u8 {
            if bs.len() == 5
                && (bs[1] & 0xC0u8) == 0x80u8
                && (bs[2] & 0xC0u8) == 0x80u8
                && (bs[3] & 0xC0u8) == 0x80u8
                && (bs[4] & 0xC0u8) == 0x80u8
            {
                Some(
                    (((((((((b0 & 0x03u8) as u32) << 6u32) | ((bs[1] & 0x3Fu8) as u32)) << 6u32)
                        | ((bs[2] & 0x3Fu8) as u32)) << 6u32)
                        | ((bs[3] & 0x3Fu8) as u32)) << 6u32)
                        | ((bs[4] & 0x3Fu8) as u32),
                )
            } else {
                None
            }
        } else if (b0 & 0xFEu8) == 0xFCu8 {
            if bs.len() == 6
                && (bs[1] & 0xC0u8) == 0x80u8
                && (bs[2] & 0xC0u8) == 0x80u8
                && (bs[3] & 0xC0u8) == 0x80u8
                && (bs[4] & 0xC0u8) == 0x80u8
                && (bs[5] & 0xC0u8) == 0x80u8
            {
                Some(
                    (((((((((((b0 & 0x01u8) as u32) << 6u32) | ((bs[1] & 0x3Fu8) as u32)) << 6u32)
                        | ((bs[2] & 0x3Fu8) as u32)) << 6u32)
                        | ((bs[3] & 0x3Fu8) as u32)) << 6u32)
                        | ((bs[4] & 0x3Fu8) as u32)) << 6u32)
                        | ((bs[5] & 0x3Fu8) as u32),
                )
            } else {
                None
            }
        } else {
            None
        }
    }
}

/// Pure functional decoder specification for FLAC UTF-8 36-bit coded numbers.
pub open spec fn utf8_u64_decode_spec(bs: Seq<u8>) -> Option<u64> {
    if bs.len() == 0 {
        None
    } else {
        let b0 = bs[0];
        if (b0 & 0x80u8) == 0u8 {
            if bs.len() == 1 {
                Some(b0 as u64)
            } else {
                None
            }
        } else if (b0 & 0xE0u8) == 0xC0u8 {
            if bs.len() == 2 && (bs[1] & 0xC0u8) == 0x80u8 {
                Some((((b0 & 0x1Fu8) as u64) << 6u64) | ((bs[1] & 0x3Fu8) as u64))
            } else {
                None
            }
        } else if (b0 & 0xF0u8) == 0xE0u8 {
            if bs.len() == 3 && (bs[1] & 0xC0u8) == 0x80u8 && (bs[2] & 0xC0u8) == 0x80u8 {
                Some(
                    (((((b0 & 0x0Fu8) as u64) << 6u64) | ((bs[1] & 0x3Fu8) as u64)) << 6u64)
                        | ((bs[2] & 0x3Fu8) as u64),
                )
            } else {
                None
            }
        } else if (b0 & 0xF8u8) == 0xF0u8 {
            if bs.len() == 4
                && (bs[1] & 0xC0u8) == 0x80u8
                && (bs[2] & 0xC0u8) == 0x80u8
                && (bs[3] & 0xC0u8) == 0x80u8
            {
                Some(
                    (((((((b0 & 0x07u8) as u64) << 6u64) | ((bs[1] & 0x3Fu8) as u64)) << 6u64)
                        | ((bs[2] & 0x3Fu8) as u64)) << 6u64)
                        | ((bs[3] & 0x3Fu8) as u64),
                )
            } else {
                None
            }
        } else if (b0 & 0xFCu8) == 0xF8u8 {
            if bs.len() == 5
                && (bs[1] & 0xC0u8) == 0x80u8
                && (bs[2] & 0xC0u8) == 0x80u8
                && (bs[3] & 0xC0u8) == 0x80u8
                && (bs[4] & 0xC0u8) == 0x80u8
            {
                Some(
                    (((((((((b0 & 0x03u8) as u64) << 6u64) | ((bs[1] & 0x3Fu8) as u64)) << 6u64)
                        | ((bs[2] & 0x3Fu8) as u64)) << 6u64)
                        | ((bs[3] & 0x3Fu8) as u64)) << 6u64)
                        | ((bs[4] & 0x3Fu8) as u64),
                )
            } else {
                None
            }
        } else if (b0 & 0xFEu8) == 0xFCu8 {
            if bs.len() == 6
                && (bs[1] & 0xC0u8) == 0x80u8
                && (bs[2] & 0xC0u8) == 0x80u8
                && (bs[3] & 0xC0u8) == 0x80u8
                && (bs[4] & 0xC0u8) == 0x80u8
                && (bs[5] & 0xC0u8) == 0x80u8
            {
                Some(
                    (((((((((((b0 & 0x01u8) as u64) << 6u64) | ((bs[1] & 0x3Fu8) as u64)) << 6u64)
                        | ((bs[2] & 0x3Fu8) as u64)) << 6u64)
                        | ((bs[3] & 0x3Fu8) as u64)) << 6u64)
                        | ((bs[4] & 0x3Fu8) as u64)) << 6u64)
                        | ((bs[5] & 0x3Fu8) as u64),
                )
            } else {
                None
            }
        } else if b0 == 0xFEu8 {
            if bs.len() == 7
                && (bs[1] & 0xC0u8) == 0x80u8
                && (bs[2] & 0xC0u8) == 0x80u8
                && (bs[3] & 0xC0u8) == 0x80u8
                && (bs[4] & 0xC0u8) == 0x80u8
                && (bs[5] & 0xC0u8) == 0x80u8
                && (bs[6] & 0xC0u8) == 0x80u8
            {
                Some(
                    (((((((((((0u64 << 6u64) | ((bs[1] & 0x3Fu8) as u64)) << 6u64)
                        | ((bs[2] & 0x3Fu8) as u64)) << 6u64)
                        | ((bs[3] & 0x3Fu8) as u64)) << 6u64)
                        | ((bs[4] & 0x3Fu8) as u64)) << 6u64)
                        | ((bs[5] & 0x3Fu8) as u64)) << 6u64)
                        | ((bs[6] & 0x3Fu8) as u64),
                )
            } else {
                None
            }
        } else {
            None
        }
    }
}

/// Pure proof theorem: canonical UTF-8 31-bit bytes decode back to the exact input value.
pub proof fn lemma_utf8_u32_bijection_spec(val: u32)
    requires
        val < 0x8000_0000u32,
    ensures
        1 <= utf8_u32_spec(val).len() && utf8_u32_spec(val).len() <= 6,
        utf8_u32_decode_spec(utf8_u32_spec(val)) == Some(val),
{
    lemma_utf8_u32_decode_bv(val);
    let b0: u8 = utf8_u32_spec(val)[0];
    assert(
        ((b0 & 0xE0u8) == 0xC0u8 ==> (b0 & 0x80u8) != 0u8)
        && ((b0 & 0xF0u8) == 0xE0u8 ==> (b0 & 0x80u8) != 0u8 && (b0 & 0xE0u8) != 0xC0u8)
        && ((b0 & 0xF8u8) == 0xF0u8 ==> (b0 & 0x80u8) != 0u8 && (b0 & 0xE0u8) != 0xC0u8 && (b0 & 0xF0u8) != 0xE0u8)
        && ((b0 & 0xFCu8) == 0xF8u8 ==> (b0 & 0x80u8) != 0u8 && (b0 & 0xE0u8) != 0xC0u8 && (b0 & 0xF0u8) != 0xE0u8 && (b0 & 0xF8u8) != 0xF0u8)
        && ((b0 & 0xFEu8) == 0xFCu8 ==> (b0 & 0x80u8) != 0u8 && (b0 & 0xE0u8) != 0xC0u8 && (b0 & 0xF0u8) != 0xE0u8 && (b0 & 0xF8u8) != 0xF0u8 && (b0 & 0xFCu8) != 0xF8u8)
    ) by (bit_vector);
}

/// Pure proof theorem: canonical UTF-8 36-bit bytes decode back to the exact input value.
pub proof fn lemma_utf8_u64_bijection_spec(val: u64)
    requires
        val <= 0x000F_FFFF_FFFFu64,
    ensures
        1 <= utf8_u64_spec(val).len() && utf8_u64_spec(val).len() <= 7,
        utf8_u64_decode_spec(utf8_u64_spec(val)) == Some(val),
{
    lemma_utf8_u64_decode_bv(val);
    let b0: u8 = utf8_u64_spec(val)[0];
    assert(
        ((b0 & 0xE0u8) == 0xC0u8 ==> (b0 & 0x80u8) != 0u8)
        && ((b0 & 0xF0u8) == 0xE0u8 ==> (b0 & 0x80u8) != 0u8 && (b0 & 0xE0u8) != 0xC0u8)
        && ((b0 & 0xF8u8) == 0xF0u8 ==> (b0 & 0x80u8) != 0u8 && (b0 & 0xE0u8) != 0xC0u8 && (b0 & 0xF0u8) != 0xE0u8)
        && ((b0 & 0xFCu8) == 0xF8u8 ==> (b0 & 0x80u8) != 0u8 && (b0 & 0xE0u8) != 0xC0u8 && (b0 & 0xF0u8) != 0xE0u8 && (b0 & 0xF8u8) != 0xF0u8)
        && ((b0 & 0xFEu8) == 0xFCu8 ==> (b0 & 0x80u8) != 0u8 && (b0 & 0xE0u8) != 0xC0u8 && (b0 & 0xF0u8) != 0xE0u8 && (b0 & 0xF8u8) != 0xF0u8 && (b0 & 0xFCu8) != 0xF8u8)
        && (b0 == 0xFEu8 ==> (b0 & 0x80u8) != 0u8 && (b0 & 0xE0u8) != 0xC0u8 && (b0 & 0xF0u8) != 0xE0u8 && (b0 & 0xF8u8) != 0xF0u8 && (b0 & 0xFCu8) != 0xF8u8 && (b0 & 0xFEu8) != 0xFCu8)
    ) by (bit_vector);
}

} // verus!

#[cfg_attr(verus_only, verus_spec(n =>
    requires b != 0u8,
    ensures
        n < 8u32,
        byte_bit(b, n as int),
        forall|j: int| 0 <= j < n as int ==> !byte_bit(b, j),
))]
#[inline(always)]
fn clz_u8_nonzero(b: u8) -> u32 {
    let mut x = b;
    let mut n: u32 = 0;
    if (x & 0xF0) == 0 {
        n += 4;
        x <<= 4;
    }
    if (x & 0xC0) == 0 {
        n += 2;
        x <<= 2;
    }
    if (x & 0x80) == 0 {
        n += 1;
    }
    proof! {
        lemma_clz_u8_nonzero_spec(b, n);
    }
    n
}

// =========================================================================
// BitReader Implementation
// =========================================================================

#[cfg_attr(verus_only, verus_verify)]
impl<'a> BitReader<'a> {
    /// Creates a new `BitReader` positioned at bit 0 of `data`.
    #[cfg_attr(verus_only, verus_spec(r =>
        ensures
            r.wf(),
            r.data_spec() =~= data@,
            r.bit_pos_spec() == 0,
            r.is_aligned_spec(),
            r.remaining_bits_spec() =~= bytes_to_bits(data@),
    ))]
    #[inline(always)]
    pub fn new(data: &'a [u8]) -> Self {
        proof! {
            assert(bytes_to_bits(data@).subrange(0, (data@.len() * 8) as int) =~= bytes_to_bits(data@));
        }
        Self {
            data,
            byte_pos: 0,
            bit_offset: 0,
        }
    }

    /// Returns the underlying byte slice.
    #[cfg_attr(verus_only, verus_spec(s =>
        ensures s@ =~= self.data_spec(),
    ))]
    #[inline(always)]
    pub fn data(&self) -> &'a [u8] {
        self.data
    }

    /// Returns `true` if the cursor is on a byte boundary (`bit_offset == 0`).
    #[cfg_attr(verus_only, verus_spec(b =>
        ensures b == self.is_aligned_spec(),
    ))]
    #[inline(always)]
    pub fn is_byte_aligned(&self) -> bool {
        self.bit_offset == 0
    }

    /// Returns the current byte index.
    #[cfg_attr(verus_only, verus_spec(p =>
        requires self.wf(),
        ensures
            p <= self.data_spec().len(),
            p as nat == self.byte_pos_spec(),
    ))]
    #[inline(always)]
    pub fn byte_position(&self) -> usize {
        self.byte_pos
    }

    /// Returns the current bit position (saturating at `usize::MAX` on huge slices).
    #[cfg_attr(verus_only, verus_spec(p =>
        requires self.wf(),
        ensures self.bit_pos_spec() <= usize::MAX ==> p as nat == self.bit_pos_spec(),
    ))]
    #[inline(always)]
    pub fn bit_position(&self) -> usize {
        if self.byte_pos > usize::MAX / 8 {
            return usize::MAX;
        }
        let base = self.byte_pos * 8;
        let off = self.bit_offset as usize;
        if off > usize::MAX - base {
            usize::MAX
        } else {
            base + off
        }
    }

    /// Returns the number of unread bits remaining (saturating at `usize::MAX`).
    #[cfg_attr(verus_only, verus_spec(rem =>
        requires self.wf(),
        ensures
            self.remaining_bits_spec().len() <= usize::MAX
                ==> rem as nat == self.remaining_bits_spec().len(),
            self.remaining_bits_spec().len() > usize::MAX
                ==> rem == usize::MAX,
    ))]
    #[inline(always)]
    pub fn bits_remaining(&self) -> usize {
        let rem_bytes = self.data.len() - self.byte_pos;
        if rem_bytes == 0 {
            return 0;
        }
        let cap = usize::MAX / 8;
        if rem_bytes > cap {
            if rem_bytes == cap + 1 && self.bit_offset > 0 {
                return cap * 8 + (8 - (self.bit_offset as usize));
            }
            return usize::MAX;
        }
        rem_bytes * 8 - (self.bit_offset as usize)
    }

    /// Skips 1..=7 trailing bits in the current byte to reach the next byte boundary.
    #[cfg_attr(verus_only, verus_spec(
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).data_spec() =~= old(self).data_spec(),
            final(self).is_aligned_spec(),
            old(self).is_aligned_spec() ==> final(self).bit_pos_spec() == old(self).bit_pos_spec(),
            !old(self).is_aligned_spec() ==> final(self).bit_pos_spec() == old(self).bit_pos_spec() + (8 - (old(self).bit_pos_spec() % 8)),
    ))]
    #[inline(always)]
    pub fn align_to_byte(&mut self) {
        let _len = self.data.len();
        if self.bit_offset != 0 {
            self.byte_pos += 1;
            self.bit_offset = 0;
        }
    }

    /// Aligns to the next byte boundary, rejecting any non-zero padding bits with `CoreError::InvalidSync`.
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).data_spec() =~= old(self).data_spec(),
            ({
                let pad: nat = if old(self).is_aligned_spec() { 0nat } else { (8 - (old(self).bit_pos_spec() % 8)) as nat };
                let all_zero = forall|i: int| 0 <= i < pad ==> !old(self).remaining_bits_spec()[i];
                (res.is_ok() <==> all_zero)
                    && (res.is_ok() ==> final(self).is_aligned_spec()
                        && final(self).bit_pos_spec() == old(self).bit_pos_spec() + pad
                        && final(self).remaining_bits_spec() =~= old(self).remaining_bits_spec().skip(pad as int))
                    && (res.is_err() ==> res == Err::<(), CoreError>(CoreError::InvalidSync)
                        && *final(self) == *old(self))
            }),
    ))]
    #[inline(always)]
    pub fn align_to_byte_zero_checked(&mut self) -> Result<(), CoreError> {
        if self.bit_offset == 0 {
            proof! {
                assert(self.remaining_bits_spec().skip(0) =~= self.remaining_bits_spec());
            }
            return Ok(());
        }
        let rem: u8 = 8 - self.bit_offset;
        proof! {
            assert(1u8 <= rem && rem <= 7u8 ==> (1u8 << rem) >= 1u8) by (bit_vector);
        }
        let mask: u8 = (1u8 << rem) - 1;
        if self.byte_pos < self.data.len() {
            let b = self.data[self.byte_pos];
            proof! {
                lemma_align_zero_mask(b, self.bit_offset);
                let pad: nat = (8 - (self.bit_pos_spec() % 8)) as nat;
                assert(pad == rem as nat);
                assert forall|i: int| 0 <= i < pad implies
                    self.remaining_bits_spec()[i] == byte_bit(b, (self.bit_offset as int) + i)
                by {
                    let pos = (self.byte_pos * 8 + self.bit_offset as int) + i;
                    assert(pos / 8 == self.byte_pos);
                    assert(pos % 8 == (self.bit_offset as int) + i);
                };
            }
            if (b & mask) != 0 {
                proof! {
                    assert(!forall|j: int| (self.bit_offset as int) <= j < 8 ==> !byte_bit(b, j));
                    let j0 = choose|j: int| (self.bit_offset as int) <= j < 8 && byte_bit(b, j);
                    let idx0 = j0 - (self.bit_offset as int);
                    assert(self.remaining_bits_spec()[idx0]);
                }
                return Err(CoreError::InvalidSync);
            }
            self.byte_pos += 1;
            self.bit_offset = 0;
            proof! {
                assert(self.remaining_bits_spec() =~= old(self).remaining_bits_spec().skip(rem as int));
            }
            Ok(())
        } else {
            Err(CoreError::UnexpectedEof)
        }
    }

    /// Reads `n` unsigned bits (`0..=64`) MSB-first. Atomic on error.
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).data_spec() =~= old(self).data_spec(),
            n > 64 ==> (res == Err::<u64, CoreError>(CoreError::OutOfBounds) && *final(self) == *old(self)),
            n <= 64 && old(self).remaining_bits_spec().len() < n
                ==> (res == Err::<u64, CoreError>(CoreError::UnexpectedEof) && *final(self) == *old(self)),
            n <= 64 && old(self).remaining_bits_spec().len() >= n ==> (
                res.is_ok()
                && final(self).bit_pos_spec() == old(self).bit_pos_spec() + n
                && final(self).remaining_bits_spec() =~= old(self).remaining_bits_spec().skip(n as int)
                && res.unwrap() as nat == bits_to_nat(old(self).remaining_bits_spec().subrange(0, n as int))
                && uint_to_bits(res.unwrap(), n as nat) =~= old(self).remaining_bits_spec().subrange(0, n as int)
            ),
    ))]
    #[inline]
    pub fn read_bits_u64(&mut self, n: u32) -> Result<u64, CoreError> {
        if n > 64 {
            return Err(CoreError::OutOfBounds);
        }
        if n == 0 {
            proof! {
                assert(self.remaining_bits_spec().skip(0) =~= self.remaining_bits_spec());
                assert(self.remaining_bits_spec().subrange(0, 0) =~= Seq::empty());
                assert(uint_to_bits(0u64, 0nat) =~= Seq::empty());
            }
            return Ok(0);
        }
        let need_bytes: usize = (((self.bit_offset as u32) + n + 7) / 8) as usize;
        if need_bytes > self.data.len() - self.byte_pos {
            return Err(CoreError::UnexpectedEof);
        }

        let mut acc: u64 = 0;
        let mut rem: u32 = n;
        let mut byte_pos = self.byte_pos;
        let mut bit_offset = self.bit_offset;
        let data_len = self.data.len();

        #[cfg_attr(verus_only, verus_spec(
            invariant
                data_len == self.data@.len(),
                n <= 64,
                rem <= n,
                byte_pos <= data_len,
                bit_offset < 8,
                byte_pos == data_len ==> bit_offset == 0,
                byte_pos * 8 + bit_offset as int == old(self).bit_pos_spec() + (n - rem),
                old(self).bit_pos_spec() + n <= (data_len * 8),
                acc as nat == bits_to_nat(old(self).remaining_bits_spec().subrange(0, (n - rem) as int)),
            decreases rem,
        ))]
        while rem > 0 && byte_pos < data_len {
            let avail: u32 = 8 - (bit_offset as u32);
            let take: u32 = if rem < avail { rem } else { avail };
            let shift_right: u8 = (avail - take) as u8;
            proof! {
                assert(1u32 <= take && take <= 8u32 ==> (1u16 << (take as u16)) >= 1u16) by (bit_vector);
            }
            let mask: u8 = ((1u16 << (take as u16)) - 1) as u8;
            let b = self.data[byte_pos];
            let chunk: u64 = ((b >> shift_right) & mask) as u64;
            let prev_acc = acc;
            acc = (prev_acc << take) | chunk;

            proof! {
                let done = (n - rem) as int;
                let prev_bits = old(self).remaining_bits_spec().subrange(0, done);
                let step_bits = old(self).remaining_bits_spec().subrange(done, done + (take as int));
                let next_bits = old(self).remaining_bits_spec().subrange(0, done + (take as int));
                assert(next_bits =~= prev_bits + step_bits);

                lemma_byte_slice_to_uint(b, bit_offset, take);
                assert forall|i: int| 0 <= i < take as int implies
                    step_bits[i] == byte_bit(b, (bit_offset as int) + i)
                by {
                    let pos = byte_pos * 8 + (bit_offset as int) + i;
                    assert(pos / 8 == byte_pos);
                    assert(pos % 8 == (bit_offset as int) + i);
                };
                assert(step_bits =~= uint_to_bits(chunk, take as nat));
                let t64: u64 = take as u64;
                assert(1u64 <= t64 && t64 <= 8u64 && mask == (sub(1u16 << (t64 as u16), 1u16) as u8)
                    && chunk == (((b >> shift_right) & mask) as u64)
                    ==> (chunk >> t64) == 0u64 && chunk < (1u64 << t64)) by (bit_vector);
                lemma_uint_to_bits_roundtrip(chunk, take as nat);
                lemma_bits_to_nat_concat(prev_bits, step_bits);
                lemma_u64_shl1_is_pow2(take);
                lemma_bits_to_nat_bound(prev_bits);
                lemma_u64_shl1_is_pow2((n - rem) as u32);
                let d64: u64 = (n - rem) as u64;
                assert(d64 + t64 <= 64u64 && 1u64 <= t64 && t64 <= 8u64
                    && (prev_acc as nat) < pow2(d64 as nat)
                    && (chunk as nat) < pow2(t64 as nat)) by {};
                // Prove (prev_acc << t64) | chunk == prev_acc * 2^t64 + chunk without overflow
                let p2_t: u64 = 1u64 << t64;
                assert(prev_acc < (1u64 << (64u64 - t64) as u64)) by {
                    if d64 < 64u64 - t64 {
                        crate::bitmath::lemma_pow2_mono(d64 as nat, (64u64 - t64) as nat);
                        lemma_u64_shl1_is_pow2((64u64 - t64) as u32);
                    } else {
                        lemma_u64_shl1_is_pow2((64u64 - t64) as u32);
                    }
                };
                let max_prev: u64 = 1u64 << ((64u64 - t64) as u64);
                assert(1u64 <= t64 && t64 <= 8u64 && p2_t == (1u64 << t64) && max_prev == (1u64 << sub(64u64, t64))
                    && prev_acc < max_prev && chunk < p2_t
                    ==> ((prev_acc << t64) | chunk) == add(mul(prev_acc, p2_t), chunk)
                        && (prev_acc as int) * (p2_t as int) + (chunk as int) <= u64::MAX as int)
                    by (bit_vector);
                assert(acc as nat == (prev_acc as nat) * pow2(take as nat) + (chunk as nat));
            }

            let next_off = (bit_offset as u32) + take;
            if next_off == 8 {
                byte_pos += 1;
                bit_offset = 0;
            } else {
                bit_offset = next_off as u8;
            }
            rem -= take;
        }

        self.byte_pos = byte_pos;
        self.bit_offset = bit_offset;
        proof! {
            assert(self.remaining_bits_spec() =~= old(self).remaining_bits_spec().skip(n as int));
            let target = old(self).remaining_bits_spec().subrange(0, n as int);
            if n < 64 {
                lemma_bits_to_nat_bound(target);
                lemma_u64_shl1_is_pow2(n);
                let n64: u64 = n as u64;
                assert(n64 < 64u64 && acc < (1u64 << n64) ==> (acc >> n64) == 0u64) by (bit_vector);
            }
            lemma_uint_to_bits_roundtrip(acc, n as nat);
            lemma_bits_to_nat_injective(uint_to_bits(acc, n as nat), target);
        }
        Ok(acc)
    }

    /// Reads `n` unsigned bits (`0..=32`) MSB-first. Atomic on error.
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).data_spec() =~= old(self).data_spec(),
            n > 32 ==> (res == Err::<u32, CoreError>(CoreError::OutOfBounds) && *final(self) == *old(self)),
            n <= 32 && old(self).remaining_bits_spec().len() < n
                ==> (res == Err::<u32, CoreError>(CoreError::UnexpectedEof) && *final(self) == *old(self)),
            n <= 32 && old(self).remaining_bits_spec().len() >= n ==> (
                res.is_ok()
                && final(self).bit_pos_spec() == old(self).bit_pos_spec() + n
                && final(self).remaining_bits_spec() =~= old(self).remaining_bits_spec().skip(n as int)
                && res.unwrap() as nat == bits_to_nat(old(self).remaining_bits_spec().subrange(0, n as int))
                && uint_to_bits(res.unwrap() as u64, n as nat) =~= old(self).remaining_bits_spec().subrange(0, n as int)
            ),
    ))]
    #[inline]
    pub fn read_bits(&mut self, n: u32) -> Result<u32, CoreError> {
        if n > 32 {
            return Err(CoreError::OutOfBounds);
        }
        let v = self.read_bits_u64(n)?;
        proof! {
            let target = old(self).remaining_bits_spec().subrange(0, n as int);
            lemma_bits_to_nat_bound(target);
            crate::bitmath::lemma_pow2_mono(n as nat, 32nat);
            lemma_u64_shl1_is_pow2(32u32);
            assert((1u64 << 32u64) == 0x1_0000_0000u64) by (bit_vector);
        }
        Ok(v as u32)
    }

    /// Reads 8 bits MSB-first as a single byte.
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).data_spec() =~= old(self).data_spec(),
            old(self).remaining_bits_spec().len() < 8
                ==> (res == Err::<u8, CoreError>(CoreError::UnexpectedEof) && *final(self) == *old(self)),
            old(self).remaining_bits_spec().len() >= 8 ==> (
                res.is_ok()
                && final(self).bit_pos_spec() == old(self).bit_pos_spec() + 8
                && final(self).remaining_bits_spec() =~= old(self).remaining_bits_spec().skip(8)
                && byte_bits_prefix(res.unwrap(), 8nat) =~= old(self).remaining_bits_spec().subrange(0, 8)
            ),
    ))]
    #[inline(always)]
    pub fn read_byte(&mut self) -> Result<u8, CoreError> {
        let v = self.read_bits(8)?;
        let b = v as u8;
        proof! {
            lemma_bits_to_nat_bound(old(self).remaining_bits_spec().subrange(0, 8));
            lemma_u64_shl1_is_pow2(8u32);
            assert((1u64 << 8u64) == 256u64) by (bit_vector);
            assert(v < 256u32);
            lemma_byte_bits_prefix_eq_uint(b);
        }
        Ok(b)
    }

    /// Reads `out.len()` bytes (at any bit alignment). Atomic on error.
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).data_spec() =~= old(self).data_spec(),
            final(out)@.len() == old(out)@.len(),
            old(self).remaining_bits_spec().len() < old(out)@.len() * 8
                ==> (res == Err::<(), CoreError>(CoreError::UnexpectedEof) && *final(self) == *old(self)),
            old(self).remaining_bits_spec().len() >= old(out)@.len() * 8 ==> (
                res.is_ok()
                && final(self).bit_pos_spec() == old(self).bit_pos_spec() + old(out)@.len() * 8
                && bytes_to_bits(final(out)@) =~= old(self).remaining_bits_spec().subrange(0, (old(out)@.len() * 8) as int)
                && final(self).remaining_bits_spec() =~= old(self).remaining_bits_spec().skip((old(out)@.len() * 8) as int)
            ),
    ))]
    pub fn read_bytes(&mut self, out: &mut [u8]) -> Result<(), CoreError> {
        let n = out.len();
        if n == 0 {
            proof! {
                assert(bytes_to_bits(out@) =~= Seq::empty());
                assert(self.remaining_bits_spec().subrange(0, 0) =~= Seq::empty());
                assert(self.remaining_bits_spec().skip(0) =~= self.remaining_bits_spec());
            }
            return Ok(());
        }
        let rem_bytes = self.data.len() - self.byte_pos;
        if self.bit_offset == 0 {
            if n > rem_bytes {
                return Err(CoreError::UnexpectedEof);
            }
        } else if n >= rem_bytes {
            return Err(CoreError::UnexpectedEof);
        }

        let mut i: usize = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant
                self.wf(),
                self.data_spec() =~= old(self).data_spec(),
                i <= n,
                n == out@.len(),
                self.bit_pos_spec() == old(self).bit_pos_spec() + i * 8,
                self.remaining_bits_spec() =~= old(self).remaining_bits_spec().skip((i * 8) as int),
                old(self).remaining_bits_spec().len() >= n * 8,
                bytes_to_bits(out@.subrange(0, i as int)) =~= old(self).remaining_bits_spec().subrange(0, (i * 8) as int),
            decreases n - i,
        ))]
        while i < n {
            let b = self.read_byte()?;
            proof_decl! {
                let ghost prev_out = out@.subrange(0, i as int);
            }
            out[i] = b;
            proof! {
                assert(out@.subrange(0, (i + 1) as int) =~= prev_out.push(b));
                lemma_bytes_to_bits_push(prev_out, b);
                assert(old(self).remaining_bits_spec().skip((i * 8) as int).subrange(0, 8)
                    =~= old(self).remaining_bits_spec().subrange((i * 8) as int, ((i + 1) * 8) as int));
                assert(old(self).remaining_bits_spec().subrange(0, ((i + 1) * 8) as int)
                    =~= old(self).remaining_bits_spec().subrange(0, (i * 8) as int)
                        + old(self).remaining_bits_spec().subrange((i * 8) as int, ((i + 1) * 8) as int));
                assert(old(self).remaining_bits_spec().skip((i * 8) as int).skip(8)
                    =~= old(self).remaining_bits_spec().skip(((i + 1) * 8) as int));
            }
            i += 1;
        }
        proof! {
            assert(out@.subrange(0, n as int) =~= out@);
        }
        Ok(())
    }

    /// Zero-copy read of `n` byte-aligned bytes directly from the underlying slice.
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).data_spec() =~= old(self).data_spec(),
            !old(self).is_aligned_spec() ==> (res.is_err() && *final(self) == *old(self)),
            old(self).is_aligned_spec() && old(self).data_spec().len() - old(self).byte_pos_spec() < n
                ==> (res == Err::<&'a [u8], CoreError>(CoreError::UnexpectedEof) && *final(self) == *old(self)),
            old(self).is_aligned_spec() && old(self).data_spec().len() - old(self).byte_pos_spec() >= n ==> (
                res.is_ok()
                && res.unwrap()@ =~= old(self).data_spec().subrange(old(self).byte_pos_spec() as int, (old(self).byte_pos_spec() + n) as int)
                && final(self).bit_pos_spec() == old(self).bit_pos_spec() + n * 8
            ),
    ))]
    #[inline]
    pub fn read_bytes_aligned(&mut self, n: usize) -> Result<&'a [u8], CoreError> {
        if self.bit_offset != 0 {
            return Err(CoreError::InvalidFormat("bitstream is not byte-aligned"));
        }
        if self.byte_pos > self.data.len() || n > self.data.len() - self.byte_pos {
            return Err(CoreError::UnexpectedEof);
        }
        let start = self.byte_pos;
        let end = start + n;
        let slice = match self.data.get(start..end) {
            Some(s) => s,
            None => return Err(CoreError::UnexpectedEof),
        };
        self.byte_pos = end;
        Ok(slice)
    }

    /// Reads a little-endian `u32` (4 bytes, used by VORBIS_COMMENT). Atomic on error.
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).data_spec() =~= old(self).data_spec(),
            old(self).remaining_bits_spec().len() < 32
                ==> (res == Err::<u32, CoreError>(CoreError::UnexpectedEof) && *final(self) == *old(self)),
            old(self).remaining_bits_spec().len() >= 32 ==> (
                res.is_ok()
                && final(self).bit_pos_spec() == old(self).bit_pos_spec() + 32
                && final(self).remaining_bits_spec() =~= old(self).remaining_bits_spec().skip(32)
                && bytes_to_bits(u32_le_bytes_spec(res.unwrap())) =~= old(self).remaining_bits_spec().subrange(0, 32)
            ),
            forall|val: u32, suffix: Seq<bool>|
                old(self).remaining_bits_spec() =~= #[trigger] (bytes_to_bits(u32_le_bytes_spec(val)) + suffix)
                ==> (
                    res == Ok::<u32, CoreError>(val)
                    && final(self).remaining_bits_spec() =~= suffix
                ),
    ))]
    pub fn read_u32_le(&mut self) -> Result<u32, CoreError> {
        let mut buf = [0u8; 4];
        self.read_bytes(&mut buf)?;
        let v = (buf[0] as u32)
            | ((buf[1] as u32) << 8)
            | ((buf[2] as u32) << 16)
            | ((buf[3] as u32) << 24);
        proof! {
            lemma_u32_from_le_bytes_encode(buf[0], buf[1], buf[2], buf[3]);
            assert(seq![buf[0], buf[1], buf[2], buf[3]] =~= buf@);
            assert(bytes_to_bits(u32_le_bytes_spec(v)) =~= bytes_to_bits(buf@));
            assert forall|val: u32, suffix: Seq<bool>|
                old(self).remaining_bits_spec() =~= #[trigger] (bytes_to_bits(u32_le_bytes_spec(val)) + suffix)
            implies (
                v == val
                && self.remaining_bits_spec() =~= suffix
            ) by {
                let le_bits = bytes_to_bits(u32_le_bytes_spec(val));
                assert(le_bits.len() == 32);
                assert(old(self).remaining_bits_spec().subrange(0, 32) =~= le_bits);
                assert(old(self).remaining_bits_spec().skip(32) =~= suffix);
                lemma_bytes_to_bits_injective_4(buf@, u32_le_bytes_spec(val));
                lemma_u32_le_roundtrip(val);
            };
        }
        Ok(v)
    }

    /// Skips `n` bits without reading their values. Atomic on error.
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).data_spec() =~= old(self).data_spec(),
            old(self).remaining_bits_spec().len() < n
                ==> (res == Err::<(), CoreError>(CoreError::UnexpectedEof) && *final(self) == *old(self)),
            old(self).remaining_bits_spec().len() >= n ==> (
                res.is_ok()
                && final(self).bit_pos_spec() == old(self).bit_pos_spec() + n
                && final(self).remaining_bits_spec() =~= old(self).remaining_bits_spec().skip(n as int)
            ),
    ))]
    pub fn skip_bits(&mut self, n: u64) -> Result<(), CoreError> {
        let full_bytes = n / 8;
        let rem_bits = (n % 8) as u8;
        let sum_bits = self.bit_offset + rem_bits;
        let carry: u64 = if sum_bits >= 8 { 1 } else { 0 };
        let new_bit: u8 = if sum_bits >= 8 { sum_bits - 8 } else { sum_bits };
        let rem_bytes = (self.data.len() - self.byte_pos) as u64;
        if full_bytes > rem_bytes {
            return Err(CoreError::UnexpectedEof);
        }
        let rem_after = rem_bytes - full_bytes;
        let extra: u64 = carry + if new_bit > 0 { 1u64 } else { 0u64 };
        if extra > rem_after {
            return Err(CoreError::UnexpectedEof);
        }
        self.byte_pos += (full_bytes + carry) as usize;
        self.bit_offset = new_bit;
        proof! {
            assert(self.remaining_bits_spec() =~= old(self).remaining_bits_spec().skip(n as int));
        }
        Ok(())
    }

    /// Skips `n` bytes (`n * 8` bits). Atomic on error.
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).data_spec() =~= old(self).data_spec(),
            old(self).remaining_bits_spec().len() < n * 8
                ==> (res == Err::<(), CoreError>(CoreError::UnexpectedEof) && *final(self) == *old(self)),
            old(self).remaining_bits_spec().len() >= n * 8 ==> (
                res.is_ok()
                && final(self).bit_pos_spec() == old(self).bit_pos_spec() + n * 8
            ),
    ))]
    pub fn skip_bytes(&mut self, n: usize) -> Result<(), CoreError> {
        let rem_bytes = self.data.len() - self.byte_pos;
        if self.bit_offset == 0 {
            if n > rem_bytes {
                return Err(CoreError::UnexpectedEof);
            }
        } else if n >= rem_bytes {
            return Err(CoreError::UnexpectedEof);
        }
        self.byte_pos += n;
        Ok(())
    }

    /// Reads an `n`-bit signed two's-complement integer (`n` in `1..=32`).
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).data_spec() =~= old(self).data_spec(),
            (n == 0 || n > 32) ==> (res == Err::<i32, CoreError>(CoreError::OutOfBounds) && *final(self) == *old(self)),
            (1 <= n && n <= 32 && old(self).remaining_bits_spec().len() < n)
                ==> (res == Err::<i32, CoreError>(CoreError::UnexpectedEof) && *final(self) == *old(self)),
            (1 <= n && n <= 32 && old(self).remaining_bits_spec().len() >= n) ==> (
                res.is_ok()
                && final(self).bit_pos_spec() == old(self).bit_pos_spec() + n
                && final(self).remaining_bits_spec() =~= old(self).remaining_bits_spec().skip(n as int)
                && res.unwrap() == u32_to_signed_i32(bits_to_nat(old(self).remaining_bits_spec().subrange(0, n as int)) as u32, n as nat)
            ),
    ))]
    #[inline]
    pub fn read_signed_bits(&mut self, n: u32) -> Result<i32, CoreError> {
        if n == 0 || n > 32 {
            return Err(CoreError::OutOfBounds);
        }
        let uval: u32 = self.read_bits(n)?;
        if n == 32 {
            Ok(uval as i32)
        } else {
            let sign_bit: u32 = 1u32 << (n - 1);
            if uval >= sign_bit {
                Ok((uval | (!0u32 << n)) as i32)
            } else {
                Ok(uval as i32)
            }
        }
    }

    /// Reads an `n`-bit signed two's-complement 64-bit integer (`n` in `1..=64`, incl. 33-bit side subframes).
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).data_spec() =~= old(self).data_spec(),
            (n == 0 || n > 64) ==> (res == Err::<i64, CoreError>(CoreError::OutOfBounds) && *final(self) == *old(self)),
            (1 <= n && n <= 64 && old(self).remaining_bits_spec().len() < n)
                ==> (res == Err::<i64, CoreError>(CoreError::UnexpectedEof) && *final(self) == *old(self)),
            (1 <= n && n <= 64 && old(self).remaining_bits_spec().len() >= n) ==> (
                res.is_ok()
                && final(self).bit_pos_spec() == old(self).bit_pos_spec() + n
                && final(self).remaining_bits_spec() =~= old(self).remaining_bits_spec().skip(n as int)
                && res.unwrap() == u64_to_signed_i64(bits_to_nat(old(self).remaining_bits_spec().subrange(0, n as int)) as u64, n as nat)
            ),
    ))]
    #[inline]
    pub fn read_signed_bits_i64(&mut self, n: u32) -> Result<i64, CoreError> {
        if n == 0 || n > 64 {
            return Err(CoreError::OutOfBounds);
        }
        let uval: u64 = self.read_bits_u64(n)?;
        if n == 64 {
            Ok(uval as i64)
        } else {
            let sign_bit: u64 = 1u64 << ((n - 1) as u64);
            if uval >= sign_bit {
                Ok((uval | (!0u64 << (n as u64))) as i64)
            } else {
                Ok(uval as i64)
            }
        }
    }

    /// Reads a unary-coded unsigned integer (zero-run terminated by `1`), bounded by `max_val`.
    /// Returns `Err(Overflow)` if the zero-run exceeds `max_val`, or `Err(UnexpectedEof)` on EOF.
    /// Atomic on error.
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).data_spec() =~= old(self).data_spec(),
            match res {
                Ok(q) => {
                    q <= max_val
                        && (q as nat) + 1 <= old(self).remaining_bits_spec().len()
                        && old(self).remaining_bits_spec().subrange(0, (q as int) + 1) =~= unary_bits(q as nat)
                        && final(self).bit_pos_spec() == old(self).bit_pos_spec() + (q as nat) + 1
                        && final(self).remaining_bits_spec() =~= old(self).remaining_bits_spec().skip((q as int) + 1)
                },
                Err(CoreError::Overflow) => {
                    *final(self) == *old(self)
                        && old(self).remaining_bits_spec().len() >= (max_val as nat) + 1
                        && (forall|j: int| 0 <= j <= max_val as int ==> !old(self).remaining_bits_spec()[j])
                },
                Err(CoreError::UnexpectedEof) => {
                    *final(self) == *old(self)
                        && old(self).remaining_bits_spec().len() <= max_val as nat
                        && (forall|j: int| 0 <= j < old(self).remaining_bits_spec().len() ==> !old(self).remaining_bits_spec()[j])
                },
                _ => false,
            },
    ))]
    #[inline]
    pub fn read_unary_unsigned_bounded(&mut self, max_val: u32) -> Result<u32, CoreError> {
        let mut count: u32 = 0;
        let mut byte_pos = self.byte_pos;
        let mut bit_offset = self.bit_offset;
        let data_len = self.data.len();

        #[cfg_attr(verus_only, verus_spec(
            invariant
                *self == *old(self),
                self.wf(),
                data_len == self.data@.len(),
                byte_pos <= data_len,
                bit_offset < 8,
                byte_pos == data_len ==> bit_offset == 0,
                count <= max_val,
                byte_pos * 8 + bit_offset as int == old(self).bit_pos_spec() + count,
                forall|j: int| 0 <= j < count as int ==> !old(self).remaining_bits_spec()[j],
            decreases data_len - byte_pos,
        ))]
        while byte_pos < data_len {
            let raw = self.data[byte_pos];
            let b: u8 = raw << bit_offset;
            let avail: u32 = 8 - (bit_offset as u32);
            proof! {
                lemma_byte_shl_bits(raw, bit_offset);
                assert forall|k: int| (count as int) <= k < (count as int) + (avail as int) implies
                    old(self).remaining_bits_spec()[k] == byte_bit(raw, (bit_offset as int) + (k - count as int))
                by {
                    let d = k - count as int;
                    let pos = byte_pos * 8 + (bit_offset as int) + d;
                    assert(pos / 8 == byte_pos);
                    assert(pos % 8 == (bit_offset as int) + d);
                };
            }
            if b != 0 {
                let zeros = clz_u8_nonzero(b);
                proof! {
                    assert(zeros < avail) by {
                        if zeros >= avail {
                            assert(!byte_bit(b, zeros as int));
                        }
                    };
                }
                if zeros > max_val - count {
                    proof! {
                        assert forall|j: int| 0 <= j <= max_val as int implies !old(self).remaining_bits_spec()[j] by {
                            if j >= count as int {
                                let d = j - count as int;
                                assert(d < zeros as int);
                                assert(!byte_bit(b, d));
                                assert(byte_bit(b, d) == byte_bit(raw, (bit_offset as int) + d));
                            }
                        };
                    }
                    return Err(CoreError::Overflow);
                }
                let _orig_count = count;
                let _orig_bit_offset = bit_offset;
                count += zeros;
                let advance = (bit_offset as u32) + zeros + 1;
                if advance >= 8 {
                    byte_pos += 1;
                    bit_offset = 0;
                } else {
                    bit_offset = advance as u8;
                }
                self.byte_pos = byte_pos;
                self.bit_offset = bit_offset;
                proof! {
                    let sub = old(self).remaining_bits_spec().subrange(0, (count as int) + 1);
                    let ub = unary_bits(count as nat);
                    assert(sub.len() == ub.len());
                    assert forall|j: int| 0 <= j < sub.len() implies sub[j] == ub[j] by {
                        if j < _orig_count as int {
                            assert(!old(self).remaining_bits_spec()[j]);
                        } else if j < count as int {
                            let d = j - (_orig_count as int);
                            assert(d < zeros as int);
                            assert(!byte_bit(b, d));
                            assert(byte_bit(b, d) == byte_bit(raw, (_orig_bit_offset as int) + d));
                        } else {
                            assert(byte_bit(b, zeros as int));
                            assert(byte_bit(b, zeros as int) == byte_bit(raw, (_orig_bit_offset as int) + (zeros as int)));
                        }
                    };
                    assert(sub =~= ub);
                    assert(self.remaining_bits_spec() =~= old(self).remaining_bits_spec().skip((count as int) + 1));
                }
                return Ok(count);
            } else {
                if avail > max_val - count {
                    proof! {
                        assert forall|j: int| 0 <= j <= max_val as int implies !old(self).remaining_bits_spec()[j] by {
                            if j >= count as int {
                                let d = j - count as int;
                                assert(d < avail as int);
                                assert(!byte_bit(raw, (bit_offset as int) + d));
                            }
                        };
                    }
                    return Err(CoreError::Overflow);
                }
                proof! {
                    assert forall|j: int| 0 <= j < (count + avail) as int implies !old(self).remaining_bits_spec()[j] by {
                        if j >= count as int {
                            let d = j - count as int;
                            assert(d < avail as int);
                            assert(!byte_bit(raw, (bit_offset as int) + d));
                        }
                    };
                }
                count += avail;
                byte_pos += 1;
                bit_offset = 0;
            }
        }
        Err(CoreError::UnexpectedEof)
    }

    /// Reads an unbounded (up to `u32::MAX`) unary-coded unsigned integer.
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).data_spec() =~= old(self).data_spec(),
            res.is_ok() ==> (
                (res.unwrap() as nat) + 1 <= old(self).remaining_bits_spec().len()
                && old(self).remaining_bits_spec().subrange(0, (res.unwrap() as int) + 1) =~= unary_bits(res.unwrap() as nat)
                && final(self).bit_pos_spec() == old(self).bit_pos_spec() + (res.unwrap() as nat) + 1
                && final(self).remaining_bits_spec() =~= old(self).remaining_bits_spec().skip((res.unwrap() as int) + 1)
            ),
            res.is_err() ==> *final(self) == *old(self),
    ))]
    #[inline(always)]
    pub fn read_unary_unsigned(&mut self) -> Result<u32, CoreError> {
        self.read_unary_unsigned_bounded(u32::MAX)
    }

    /// Reads a FLAC 31-bit UTF-8-like coded unsigned integer (1..=6 bytes, `0..=0x7FFF_FFFF`).
    /// Atomic on error (`UnexpectedEof` on truncation, `InvalidUtf8Number` on bad lead/continuation).
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).data_spec() =~= old(self).data_spec(),
            res.is_err() ==> *final(self) == *old(self),
            res.is_ok() ==> res.unwrap() < 0x8000_0000u32,
            forall|val: u32, suffix: Seq<bool>|
                val < 0x8000_0000u32
                && old(self).remaining_bits_spec() =~= #[trigger] (bytes_to_bits(utf8_u32_spec(val)) + suffix)
                ==> (
                    res == Ok::<u32, CoreError>(val)
                    && final(self).remaining_bits_spec() =~= suffix
                ),
    ))]
    pub fn read_utf8_u32(&mut self) -> Result<u32, CoreError> {
        let saved = *self;

        let x = match self.read_byte() {
            Ok(b) => b,
            Err(e) => {
                *self = saved;
                proof! {
                    assert forall|val: u32, suffix: Seq<bool>|
                        val < 0x8000_0000u32
                        && old(self).remaining_bits_spec() =~= #[trigger] (bytes_to_bits(utf8_u32_spec(val)) + suffix)
                    implies false by {
                        lemma_utf8_u32_decode_bv(val);
                    };
                }
                return Err(e);
            }
        };

        let (mut v, cont): (u32, u8) = if (x & 0x80) == 0 {
            (x as u32, 0)
        } else if (x & 0xE0) == 0xC0 {
            ((x & 0x1F) as u32, 1)
        } else if (x & 0xF0) == 0xE0 {
            ((x & 0x0F) as u32, 2)
        } else if (x & 0xF8) == 0xF0 {
            ((x & 0x07) as u32, 3)
        } else if (x & 0xFC) == 0xF8 {
            ((x & 0x03) as u32, 4)
        } else if (x & 0xFE) == 0xFC {
            ((x & 0x01) as u32, 5)
        } else {
            *self = saved;
            proof! {
                assert forall|val: u32, suffix: Seq<bool>|
                    val < 0x8000_0000u32
                    && old(self).remaining_bits_spec() =~= #[trigger] (bytes_to_bits(utf8_u32_spec(val)) + suffix)
                implies false by {
                    lemma_utf8_u32_decode_bv(val);
                    let bs = utf8_u32_spec(val);
                    lemma_utf8_bytes_from_bits(bs, suffix, 0);
                    lemma_byte_eq_from_bits(x, bs[0]);
                };
            }
            return Err(CoreError::InvalidUtf8Number);
        };

        proof! {
            let base_exp: u32 = (if cont == 0 { 7int } else { 6int - (cont as int) }) as u32;
            assert(
                (cont == 0u8 && (x & 0x80u8) == 0u8 && v == (x as u32) && base_exp == 7u32)
                || (cont == 1u8 && v == ((x & 0x1Fu8) as u32) && base_exp == 5u32)
                || (cont == 2u8 && v == ((x & 0x0Fu8) as u32) && base_exp == 4u32)
                || (cont == 3u8 && v == ((x & 0x07u8) as u32) && base_exp == 3u32)
                || (cont == 4u8 && v == ((x & 0x03u8) as u32) && base_exp == 2u32)
                || (cont == 5u8 && v == ((x & 0x01u8) as u32) && base_exp == 1u32)
                ==> v < (1u32 << base_exp)
            ) by (bit_vector);
            assert forall|val: u32, suffix: Seq<bool>|
                val < 0x8000_0000u32
                && old(self).remaining_bits_spec() =~= #[trigger] (bytes_to_bits(utf8_u32_spec(val)) + suffix)
            implies {
                let bs = utf8_u32_spec(val);
                bs.len() == (cont as nat) + 1 && x == bs[0]
            } by {
                lemma_utf8_u32_decode_bv(val);
                let bs = utf8_u32_spec(val);
                lemma_utf8_bytes_from_bits(bs, suffix, 0);
                lemma_byte_eq_from_bits(x, bs[0]);
                assert((x & 0x80u8) == 0u8 ==> (x & 0xE0u8) != 0xC0u8 && (x & 0xF0u8) != 0xE0u8
                    && (x & 0xF8u8) != 0xF0u8 && (x & 0xFCu8) != 0xF8u8 && (x & 0xFEu8) != 0xFCu8) by (bit_vector);
                assert((x & 0xE0u8) == 0xC0u8 ==> (x & 0x80u8) != 0u8 && (x & 0xF0u8) != 0xE0u8
                    && (x & 0xF8u8) != 0xF0u8 && (x & 0xFCu8) != 0xF8u8 && (x & 0xFEu8) != 0xFCu8) by (bit_vector);
                assert((x & 0xF0u8) == 0xE0u8 ==> (x & 0x80u8) != 0u8 && (x & 0xE0u8) != 0xC0u8
                    && (x & 0xF8u8) != 0xF0u8 && (x & 0xFCu8) != 0xF8u8 && (x & 0xFEu8) != 0xFCu8) by (bit_vector);
                assert((x & 0xF8u8) == 0xF0u8 ==> (x & 0x80u8) != 0u8 && (x & 0xE0u8) != 0xC0u8
                    && (x & 0xF0u8) != 0xE0u8 && (x & 0xFCu8) != 0xF8u8 && (x & 0xFEu8) != 0xFCu8) by (bit_vector);
                assert((x & 0xFCu8) == 0xF8u8 ==> (x & 0x80u8) != 0u8 && (x & 0xE0u8) != 0xC0u8
                    && (x & 0xF0u8) != 0xE0u8 && (x & 0xF8u8) != 0xF0u8 && (x & 0xFEu8) != 0xFCu8) by (bit_vector);
                assert((x & 0xFEu8) == 0xFCu8 ==> (x & 0x80u8) != 0u8 && (x & 0xE0u8) != 0xC0u8
                    && (x & 0xF0u8) != 0xE0u8 && (x & 0xF8u8) != 0xF0u8 && (x & 0xFCu8) != 0xF8u8) by (bit_vector);
            };
        }

        let mut i: u8 = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant
                self.wf(),
                self.data_spec() =~= old(self).data_spec(),
                saved == *old(self),
                saved.wf(),
                i <= cont,
                cont <= 5,
                self.bit_pos_spec() == old(self).bit_pos_spec() + ((i as nat) + 1) * 8,
                self.remaining_bits_spec() =~= old(self).remaining_bits_spec().skip((((i as int) + 1) * 8)),
                v < (1u32 << ((6 * (i as int) + if cont == 0 { 7int } else { 6int - (cont as int) }) as u32)),
                forall|val: u32, suffix: Seq<bool>|
                    val < 0x8000_0000u32
                    && old(self).remaining_bits_spec() =~= #[trigger] (bytes_to_bits(utf8_u32_spec(val)) + suffix)
                    ==> {
                        let bs = utf8_u32_spec(val);
                        bs.len() == (cont as nat) + 1
                            && x == bs[0]
                            && (i == 0 ==> v == if cont == 0 { bs[0] as u32 }
                                else if cont == 1 { (bs[0] & 0x1Fu8) as u32 }
                                else if cont == 2 { (bs[0] & 0x0Fu8) as u32 }
                                else if cont == 3 { (bs[0] & 0x07u8) as u32 }
                                else if cont == 4 { (bs[0] & 0x03u8) as u32 }
                                else { (bs[0] & 0x01u8) as u32 })
                            && (i == 1 ==> v == ((if cont == 1 { (bs[0] & 0x1Fu8) as u32 }
                                else if cont == 2 { (bs[0] & 0x0Fu8) as u32 }
                                else if cont == 3 { (bs[0] & 0x07u8) as u32 }
                                else if cont == 4 { (bs[0] & 0x03u8) as u32 }
                                else { (bs[0] & 0x01u8) as u32 }) << 6u32) | ((bs[1] & 0x3Fu8) as u32))
                            && (i == 2 ==> v == ((((if cont == 2 { (bs[0] & 0x0Fu8) as u32 }
                                else if cont == 3 { (bs[0] & 0x07u8) as u32 }
                                else if cont == 4 { (bs[0] & 0x03u8) as u32 }
                                else { (bs[0] & 0x01u8) as u32 }) << 6u32) | ((bs[1] & 0x3Fu8) as u32)) << 6u32)
                                | ((bs[2] & 0x3Fu8) as u32))
                            && (i == 3 ==> v == ((((((if cont == 3 { (bs[0] & 0x07u8) as u32 }
                                else if cont == 4 { (bs[0] & 0x03u8) as u32 }
                                else { (bs[0] & 0x01u8) as u32 }) << 6u32) | ((bs[1] & 0x3Fu8) as u32)) << 6u32)
                                | ((bs[2] & 0x3Fu8) as u32)) << 6u32) | ((bs[3] & 0x3Fu8) as u32))
                            && (i == 4 ==> v == ((((((((if cont == 4 { (bs[0] & 0x03u8) as u32 }
                                else { (bs[0] & 0x01u8) as u32 }) << 6u32) | ((bs[1] & 0x3Fu8) as u32)) << 6u32)
                                | ((bs[2] & 0x3Fu8) as u32)) << 6u32) | ((bs[3] & 0x3Fu8) as u32)) << 6u32)
                                | ((bs[4] & 0x3Fu8) as u32))
                            && (i == 5 ==> v == val)
                    },
            decreases cont - i,
        ))]
        while i < cont {
            let b = match self.read_byte() {
                Ok(b) => b,
                Err(e) => {
                    *self = saved;
                    proof! {
                        assert forall|val: u32, suffix: Seq<bool>|
                            val < 0x8000_0000u32
                            && old(self).remaining_bits_spec() =~= #[trigger] (bytes_to_bits(utf8_u32_spec(val)) + suffix)
                        implies false by {
                            let bs = utf8_u32_spec(val);
                            lemma_utf8_bytes_from_bits(bs, suffix, (i + 1) as int);
                        };
                    }
                    return Err(e);
                }
            };
            proof! {
                assert forall|val: u32, suffix: Seq<bool>|
                    val < 0x8000_0000u32
                    && old(self).remaining_bits_spec() =~= #[trigger] (bytes_to_bits(utf8_u32_spec(val)) + suffix)
                implies {
                    let bs = utf8_u32_spec(val);
                    b == bs[(i + 1) as int]
                } by {
                    lemma_utf8_u32_decode_bv(val);
                    let bs = utf8_u32_spec(val);
                    lemma_utf8_bytes_from_bits(bs, suffix, (i + 1) as int);
                    lemma_byte_eq_from_bits(b, bs[(i + 1) as int]);
                };
            }
            if (b & 0xC0) != 0x80 {
                *self = saved;
                proof! {
                    assert forall|val: u32, suffix: Seq<bool>|
                        val < 0x8000_0000u32
                        && old(self).remaining_bits_spec() =~= #[trigger] (bytes_to_bits(utf8_u32_spec(val)) + suffix)
                    implies false by {
                        lemma_utf8_u32_decode_bv(val);
                    };
                }
                return Err(CoreError::InvalidUtf8Number);
            }
            let prev_v = v;
            v = (prev_v << 6) | ((b & 0x3F) as u32);
            proof! {
                let shift_bound: u32 = (6 * (i as int) + (6int - cont as int)) as u32;
                let next_bound: u32 = (6 * ((i + 1) as int) + (6int - cont as int)) as u32;
                assert(shift_bound <= 25u32 && next_bound == add(shift_bound, 6u32) && prev_v < (1u32 << shift_bound)
                    ==> ((prev_v << 6u32) | ((b & 0x3Fu8) as u32)) < (1u32 << next_bound)) by (bit_vector);
                assert forall|val: u32, suffix: Seq<bool>|
                    val < 0x8000_0000u32
                    && old(self).remaining_bits_spec() =~= #[trigger] (bytes_to_bits(utf8_u32_spec(val)) + suffix)
                    && i + 1 == 5
                implies v == val by {
                    lemma_utf8_u32_decode_bv(val);
                };
            }
            i += 1;
        }

        proof! {
            assert(v < 0x8000_0000u32) by {
                let bound_exp: u32 = (6 * (cont as int) + if cont == 0 { 7int } else { 6int - (cont as int) }) as u32;
                assert(cont <= 5u8 && bound_exp <= 31u32 && v < (1u32 << bound_exp) ==> v < 0x8000_0000u32)
                    by (bit_vector);
            };
            assert forall|val: u32, suffix: Seq<bool>|
                val < 0x8000_0000u32
                && old(self).remaining_bits_spec() =~= #[trigger] (bytes_to_bits(utf8_u32_spec(val)) + suffix)
            implies (v == val && self.remaining_bits_spec() =~= suffix) by {
                lemma_utf8_u32_decode_bv(val);
                let bs = utf8_u32_spec(val);
                assert(self.remaining_bits_spec() =~= (bytes_to_bits(bs) + suffix).skip((bs.len() * 8) as int));
                assert((bytes_to_bits(bs) + suffix).skip((bs.len() * 8) as int) =~= suffix);
            };
        }
        Ok(v)
    }

    /// Reads a FLAC 36-bit UTF-8-like coded unsigned integer (1..=7 bytes, `0..=0x000F_FFFF_FFFF`).
    /// Atomic on error (`UnexpectedEof` on truncation, `InvalidUtf8Number` on bad lead/continuation).
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).data_spec() =~= old(self).data_spec(),
            res.is_err() ==> *final(self) == *old(self),
            res.is_ok() ==> res.unwrap() <= 0x000F_FFFF_FFFFu64,
            forall|val: u64, suffix: Seq<bool>|
                val <= 0x000F_FFFF_FFFFu64
                && old(self).remaining_bits_spec() =~= #[trigger] (bytes_to_bits(utf8_u64_spec(val)) + suffix)
                ==> (
                    res == Ok::<u64, CoreError>(val)
                    && final(self).remaining_bits_spec() =~= suffix
                ),
    ))]
    pub fn read_utf8_u64(&mut self) -> Result<u64, CoreError> {
        let saved = *self;

        let x = match self.read_byte() {
            Ok(b) => b,
            Err(e) => {
                *self = saved;
                proof! {
                    assert forall|val: u64, suffix: Seq<bool>|
                        val <= 0x000F_FFFF_FFFFu64
                        && old(self).remaining_bits_spec() =~= #[trigger] (bytes_to_bits(utf8_u64_spec(val)) + suffix)
                    implies false by {
                        lemma_utf8_u64_decode_bv(val);
                    };
                }
                return Err(e);
            }
        };

        let (mut v, cont): (u64, u8) = if (x & 0x80) == 0 {
            (x as u64, 0)
        } else if (x & 0xE0) == 0xC0 {
            ((x & 0x1F) as u64, 1)
        } else if (x & 0xF0) == 0xE0 {
            ((x & 0x0F) as u64, 2)
        } else if (x & 0xF8) == 0xF0 {
            ((x & 0x07) as u64, 3)
        } else if (x & 0xFC) == 0xF8 {
            ((x & 0x03) as u64, 4)
        } else if (x & 0xFE) == 0xFC {
            ((x & 0x01) as u64, 5)
        } else if x == 0xFE {
            (0u64, 6)
        } else {
            *self = saved;
            proof! {
                assert forall|val: u64, suffix: Seq<bool>|
                    val <= 0x000F_FFFF_FFFFu64
                    && old(self).remaining_bits_spec() =~= #[trigger] (bytes_to_bits(utf8_u64_spec(val)) + suffix)
                implies false by {
                    lemma_utf8_u64_decode_bv(val);
                    let bs = utf8_u64_spec(val);
                    lemma_utf8_bytes_from_bits(bs, suffix, 0);
                    lemma_byte_eq_from_bits(x, bs[0]);
                };
            }
            return Err(CoreError::InvalidUtf8Number);
        };

        proof! {
            let base_exp: u64 = (if cont == 0 { 7int } else if cont == 6 { 0int } else { 7int - (cont as int) }) as u64;
            assert(
                (cont == 0u8 && (x & 0x80u8) == 0u8 && v == (x as u64) && base_exp == 7u64)
                || (cont == 1u8 && v == ((x & 0x1Fu8) as u64) && base_exp == 6u64)
                || (cont == 2u8 && v == ((x & 0x0Fu8) as u64) && base_exp == 5u64)
                || (cont == 3u8 && v == ((x & 0x07u8) as u64) && base_exp == 4u64)
                || (cont == 4u8 && v == ((x & 0x03u8) as u64) && base_exp == 3u64)
                || (cont == 5u8 && v == ((x & 0x01u8) as u64) && base_exp == 2u64)
                || (cont == 6u8 && v == 0u64 && base_exp == 0u64)
                ==> v < (1u64 << base_exp)
            ) by (bit_vector);
            assert forall|val: u64, suffix: Seq<bool>|
                val <= 0x000F_FFFF_FFFFu64
                && old(self).remaining_bits_spec() =~= #[trigger] (bytes_to_bits(utf8_u64_spec(val)) + suffix)
            implies {
                let bs = utf8_u64_spec(val);
                bs.len() == (cont as nat) + 1 && x == bs[0]
            } by {
                lemma_utf8_u64_decode_bv(val);
                let bs = utf8_u64_spec(val);
                lemma_utf8_bytes_from_bits(bs, suffix, 0);
                lemma_byte_eq_from_bits(x, bs[0]);
                assert((x & 0x80u8) == 0u8 ==> (x & 0xE0u8) != 0xC0u8 && (x & 0xF0u8) != 0xE0u8
                    && (x & 0xF8u8) != 0xF0u8 && (x & 0xFCu8) != 0xF8u8 && (x & 0xFEu8) != 0xFCu8 && x != 0xFEu8) by (bit_vector);
                assert((x & 0xE0u8) == 0xC0u8 ==> (x & 0x80u8) != 0u8 && (x & 0xF0u8) != 0xE0u8
                    && (x & 0xF8u8) != 0xF0u8 && (x & 0xFCu8) != 0xF8u8 && (x & 0xFEu8) != 0xFCu8 && x != 0xFEu8) by (bit_vector);
                assert((x & 0xF0u8) == 0xE0u8 ==> (x & 0x80u8) != 0u8 && (x & 0xE0u8) != 0xC0u8
                    && (x & 0xF8u8) != 0xF0u8 && (x & 0xFCu8) != 0xF8u8 && (x & 0xFEu8) != 0xFCu8 && x != 0xFEu8) by (bit_vector);
                assert((x & 0xF8u8) == 0xF0u8 ==> (x & 0x80u8) != 0u8 && (x & 0xE0u8) != 0xC0u8
                    && (x & 0xF0u8) != 0xE0u8 && (x & 0xFCu8) != 0xF8u8 && (x & 0xFEu8) != 0xFCu8 && x != 0xFEu8) by (bit_vector);
                assert((x & 0xFCu8) == 0xF8u8 ==> (x & 0x80u8) != 0u8 && (x & 0xE0u8) != 0xC0u8
                    && (x & 0xF0u8) != 0xE0u8 && (x & 0xF8u8) != 0xF0u8 && (x & 0xFEu8) != 0xFCu8 && x != 0xFEu8) by (bit_vector);
                assert((x & 0xFEu8) == 0xFCu8 ==> (x & 0x80u8) != 0u8 && (x & 0xE0u8) != 0xC0u8
                    && (x & 0xF0u8) != 0xE0u8 && (x & 0xF8u8) != 0xF0u8 && (x & 0xFCu8) != 0xF8u8 && x != 0xFEu8) by (bit_vector);
                assert(x == 0xFEu8 ==> (x & 0x80u8) != 0u8 && (x & 0xE0u8) != 0xC0u8
                    && (x & 0xF0u8) != 0xE0u8 && (x & 0xF8u8) != 0xF0u8 && (x & 0xFCu8) != 0xF8u8 && (x & 0xFEu8) != 0xFCu8) by (bit_vector);
            };
        }

        let mut i: u8 = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant
                self.wf(),
                self.data_spec() =~= old(self).data_spec(),
                saved == *old(self),
                saved.wf(),
                i <= cont,
                cont <= 6,
                self.bit_pos_spec() == old(self).bit_pos_spec() + ((i as nat) + 1) * 8,
                self.remaining_bits_spec() =~= old(self).remaining_bits_spec().skip((((i as int) + 1) * 8)),
                v < (1u64 << ((6 * (i as int) + if cont == 0 { 7int } else if cont == 6 { 0int } else { 7int - (cont as int) }) as u64)),
                forall|val: u64, suffix: Seq<bool>|
                    val <= 0x000F_FFFF_FFFFu64
                    && old(self).remaining_bits_spec() =~= #[trigger] (bytes_to_bits(utf8_u64_spec(val)) + suffix)
                    ==> {
                        let bs = utf8_u64_spec(val);
                        bs.len() == (cont as nat) + 1
                            && x == bs[0]
                            && (i == 0 ==> v == if cont == 0 { bs[0] as u64 }
                                else if cont == 1 { (bs[0] & 0x1Fu8) as u64 }
                                else if cont == 2 { (bs[0] & 0x0Fu8) as u64 }
                                else if cont == 3 { (bs[0] & 0x07u8) as u64 }
                                else if cont == 4 { (bs[0] & 0x03u8) as u64 }
                                else if cont == 5 { (bs[0] & 0x01u8) as u64 }
                                else { 0u64 })
                            && (i == 1 ==> v == ((if cont == 1 { (bs[0] & 0x1Fu8) as u64 }
                                else if cont == 2 { (bs[0] & 0x0Fu8) as u64 }
                                else if cont == 3 { (bs[0] & 0x07u8) as u64 }
                                else if cont == 4 { (bs[0] & 0x03u8) as u64 }
                                else if cont == 5 { (bs[0] & 0x01u8) as u64 }
                                else { 0u64 }) << 6u64) | ((bs[1] & 0x3Fu8) as u64))
                            && (i == 2 ==> v == ((((if cont == 2 { (bs[0] & 0x0Fu8) as u64 }
                                else if cont == 3 { (bs[0] & 0x07u8) as u64 }
                                else if cont == 4 { (bs[0] & 0x03u8) as u64 }
                                else if cont == 5 { (bs[0] & 0x01u8) as u64 }
                                else { 0u64 }) << 6u64) | ((bs[1] & 0x3Fu8) as u64)) << 6u64)
                                | ((bs[2] & 0x3Fu8) as u64))
                            && (i == 3 ==> v == ((((((if cont == 3 { (bs[0] & 0x07u8) as u64 }
                                else if cont == 4 { (bs[0] & 0x03u8) as u64 }
                                else if cont == 5 { (bs[0] & 0x01u8) as u64 }
                                else { 0u64 }) << 6u64) | ((bs[1] & 0x3Fu8) as u64)) << 6u64)
                                | ((bs[2] & 0x3Fu8) as u64)) << 6u64) | ((bs[3] & 0x3Fu8) as u64))
                            && (i == 4 ==> v == ((((((((if cont == 4 { (bs[0] & 0x03u8) as u64 }
                                else if cont == 5 { (bs[0] & 0x01u8) as u64 }
                                else { 0u64 }) << 6u64) | ((bs[1] & 0x3Fu8) as u64)) << 6u64)
                                | ((bs[2] & 0x3Fu8) as u64)) << 6u64) | ((bs[3] & 0x3Fu8) as u64)) << 6u64)
                                | ((bs[4] & 0x3Fu8) as u64))
                            && (i == 5 ==> v == ((((((((((if cont == 5 { (bs[0] & 0x01u8) as u64 }
                                else { 0u64 }) << 6u64) | ((bs[1] & 0x3Fu8) as u64)) << 6u64)
                                | ((bs[2] & 0x3Fu8) as u64)) << 6u64) | ((bs[3] & 0x3Fu8) as u64)) << 6u64)
                                | ((bs[4] & 0x3Fu8) as u64)) << 6u64) | ((bs[5] & 0x3Fu8) as u64))
                            && (i == 6 ==> v == val)
                    },
            decreases cont - i,
        ))]
        while i < cont {
            let b = match self.read_byte() {
                Ok(b) => b,
                Err(e) => {
                    *self = saved;
                    proof! {
                        assert forall|val: u64, suffix: Seq<bool>|
                            val <= 0x000F_FFFF_FFFFu64
                            && old(self).remaining_bits_spec() =~= #[trigger] (bytes_to_bits(utf8_u64_spec(val)) + suffix)
                        implies false by {
                            let bs = utf8_u64_spec(val);
                            lemma_utf8_bytes_from_bits(bs, suffix, (i + 1) as int);
                        };
                    }
                    return Err(e);
                }
            };
            proof! {
                assert forall|val: u64, suffix: Seq<bool>|
                    val <= 0x000F_FFFF_FFFFu64
                    && old(self).remaining_bits_spec() =~= #[trigger] (bytes_to_bits(utf8_u64_spec(val)) + suffix)
                implies {
                    let bs = utf8_u64_spec(val);
                    b == bs[(i + 1) as int]
                } by {
                    lemma_utf8_u64_decode_bv(val);
                    let bs = utf8_u64_spec(val);
                    lemma_utf8_bytes_from_bits(bs, suffix, (i + 1) as int);
                    lemma_byte_eq_from_bits(b, bs[(i + 1) as int]);
                };
            }
            if (b & 0xC0) != 0x80 {
                *self = saved;
                proof! {
                    assert forall|val: u64, suffix: Seq<bool>|
                        val <= 0x000F_FFFF_FFFFu64
                        && old(self).remaining_bits_spec() =~= #[trigger] (bytes_to_bits(utf8_u64_spec(val)) + suffix)
                    implies false by {
                        lemma_utf8_u64_decode_bv(val);
                    };
                }
                return Err(CoreError::InvalidUtf8Number);
            }
            let prev_v = v;
            v = (prev_v << 6) | ((b & 0x3F) as u64);
            proof! {
                let base_bits: u64 = (if cont == 6 { 0int } else { 7int - (cont as int) }) as u64;
                let shift_bound: u64 = (6 * (i as int) + (base_bits as int)) as u64;
                let next_bound: u64 = (6 * ((i + 1) as int) + (base_bits as int)) as u64;
                assert(shift_bound <= 30u64 && next_bound == add(shift_bound, 6u64) && prev_v < (1u64 << shift_bound)
                    ==> ((prev_v << 6u64) | ((b & 0x3Fu8) as u64)) < (1u64 << next_bound)) by (bit_vector);
                assert forall|val: u64, suffix: Seq<bool>|
                    val <= 0x000F_FFFF_FFFFu64
                    && old(self).remaining_bits_spec() =~= #[trigger] (bytes_to_bits(utf8_u64_spec(val)) + suffix)
                    && i + 1 == 6
                implies v == val by {
                    lemma_utf8_u64_decode_bv(val);
                };
            }
            i += 1;
        }

        proof! {
            assert(v <= 0x000F_FFFF_FFFFu64) by {
                let bound_exp: u64 = (6 * (cont as int) + if cont == 0 { 7int } else if cont == 6 { 0int } else { 7int - (cont as int) }) as u64;
                assert(cont <= 6u8 && bound_exp <= 36u64 && v < (1u64 << bound_exp) ==> v <= 0x000F_FFFF_FFFFu64)
                    by (bit_vector);
            };
            assert forall|val: u64, suffix: Seq<bool>|
                val <= 0x000F_FFFF_FFFFu64
                && old(self).remaining_bits_spec() =~= #[trigger] (bytes_to_bits(utf8_u64_spec(val)) + suffix)
            implies (v == val && self.remaining_bits_spec() =~= suffix) by {
                lemma_utf8_u64_decode_bv(val);
                let bs = utf8_u64_spec(val);
                assert(self.remaining_bits_spec() =~= (bytes_to_bits(bs) + suffix).skip((bs.len() * 8) as int));
                assert((bytes_to_bits(bs) + suffix).skip((bs.len() * 8) as int) =~= suffix);
            };
        }
        Ok(v)
    }

    /// Reads a single Rice-coded signed residual with parameter `k` (`0..=30`).
    /// Enforces `q <= (u32::MAX >> k)` uniformly on every symbol (`Err(Overflow)` otherwise).
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).data_spec() =~= old(self).data_spec(),
            k > 30 ==> (res == Err::<i32, CoreError>(CoreError::InvalidRiceParam) && *final(self) == *old(self)),
            res.is_err() ==> *final(self) == *old(self),
            forall|val: i32, suffix: Seq<bool>|
                k <= 30
                && old(self).remaining_bits_spec() =~= #[trigger] (rice_symbol_bits(val, k) + suffix)
                ==> (
                    res == Ok::<i32, CoreError>(val)
                    && final(self).remaining_bits_spec() =~= suffix
                ),
    ))]
    #[inline]
    pub fn read_rice_signed(&mut self, k: u8) -> Result<i32, CoreError> {
        if k > 30 {
            return Err(CoreError::InvalidRiceParam);
        }
        let saved = *self;
        let max_q: u32 = u32::MAX >> (k as u32);
        let q = match self.read_unary_unsigned_bounded(max_q) {
            Ok(q) => q,
            Err(e) => {
                *self = saved;
                proof! {
                    assert forall|val: i32, suffix: Seq<bool>|
                        k <= 30
                        && old(self).remaining_bits_spec() =~= #[trigger] (rice_symbol_bits(val, k) + suffix)
                    implies false by {
                        let u_exp = zigzag_encode_spec(val);
                        let q_exp = u_exp >> (k as u32);
                        lemma_rice_split_join(u_exp, k);
                        assert(q_exp <= max_q);
                        assert(old(self).remaining_bits_spec().len() >= (q_exp as nat) + 1);
                        assert(old(self).remaining_bits_spec()[q_exp as int]);
                    };
                }
                return Err(e);
            }
        };
        let r = if k == 0 {
            0u32
        } else {
            match self.read_bits(k as u32) {
                Ok(bits) => bits,
                Err(e) => {
                    *self = saved;
                    proof! {
                        assert forall|val: i32, suffix: Seq<bool>|
                            k <= 30
                            && old(self).remaining_bits_spec() =~= #[trigger] (rice_symbol_bits(val, k) + suffix)
                        implies false by {
                            let u_exp = zigzag_encode_spec(val);
                            let q_exp = u_exp >> (k as u32);
                            let r_exp = u_exp & (((1u32 << (k as u32)) - 1) as u32);
                            lemma_rice_split_join(u_exp, k);
                            let ub = unary_bits(q_exp as nat);
                            let rb = uint_to_bits(r_exp as u64, k as nat);
                            assert(old(self).remaining_bits_spec() =~= ub + (rb + suffix));
                            assert(old(self).remaining_bits_spec().subrange(0, (q_exp as int) + 1) =~= ub);
                            let sub_q = old(self).remaining_bits_spec().subrange(0, (q as int) + 1);
                            assert(sub_q[q as int] == unary_bits(q as nat)[q as int]);
                            assert(old(self).remaining_bits_spec()[q as int]);
                            assert(old(self).remaining_bits_spec()[q_exp as int]);
                            assert(q == q_exp) by {
                                if q < q_exp {
                                    assert(!ub[q as int]);
                                    assert(!old(self).remaining_bits_spec()[q as int]);
                                } else if q > q_exp {
                                    assert(!sub_q[q_exp as int]);
                                    assert(!old(self).remaining_bits_spec()[q_exp as int]);
                                }
                            };
                            assert(old(self).remaining_bits_spec().skip((q_exp as int) + 1) =~= rb + suffix);
                        };
                    }
                    return Err(e);
                }
            }
        };
        let u: u32 = (q << (k as u32)) | r;
        let v = zigzag_decode(u);

        proof! {
            assert forall|val: i32, suffix: Seq<bool>|
                k <= 30
                && old(self).remaining_bits_spec() =~= #[trigger] (rice_symbol_bits(val, k) + suffix)
            implies (v == val && self.remaining_bits_spec() =~= suffix) by {
                let u_exp = zigzag_encode_spec(val);
                let q_exp = u_exp >> (k as u32);
                let r_exp = if k == 0u8 { 0u32 } else { u_exp & (((1u32 << (k as u32)) - 1) as u32) };
                lemma_rice_split_join(u_exp, k);
                let ub = unary_bits(q_exp as nat);
                let rb = uint_to_bits(r_exp as u64, k as nat);
                assert(old(self).remaining_bits_spec() =~= ub + (rb + suffix));
                assert(old(self).remaining_bits_spec().subrange(0, (q_exp as int) + 1) =~= ub);
                assert(q == q_exp) by {
                    if q < q_exp {
                        assert(!ub[q as int]);
                    } else if q > q_exp {
                        assert(ub[q_exp as int]);
                    }
                };
                if k > 0 {
                    assert((ub + (rb + suffix)).skip((q_exp as int) + 1) =~= rb + suffix);
                    assert((rb + suffix).subrange(0, k as int) =~= rb);
                    let r64: u64 = r_exp as u64;
                    let k64: u64 = k as u64;
                    assert(k <= 30u8 && k64 == (k as u64) && r64 == (r_exp as u64) && (r_exp >> (k as u32)) == 0u32
                        ==> (r64 >> k64) == 0u64) by (bit_vector);
                    lemma_uint_to_bits_roundtrip(r_exp as u64, k as nat);
                    assert(r == r_exp);
                    assert((rb + suffix).skip(k as int) =~= suffix);
                } else {
                    assert(rb =~= Seq::empty());
                    assert((ub + (rb + suffix)).skip((q_exp as int) + 1) =~= suffix);
                }
                assert(u == u_exp);
                lemma_zigzag_encode_decode(val);
            };
        }
        Ok(v)
    }

    /// Reads one Rice/Rice2 partition into `out[offset..offset + count]`, preserving all other indices.
    /// Still reads the partition parameter (and 5-bit `raw_bits` if escaped) when `count == 0`.
    /// Atomic on error (`*final(self) == *old(self)` on `Err`).
    #[cfg_attr(verus_only, verus_spec(res =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).data_spec() =~= old(self).data_spec(),
            final(out)@.len() == old(out)@.len(),
            res.is_err() ==> *final(self) == *old(self),
            !(offset <= old(out)@.len() && old(out)@.len() - offset >= count) ==> (
                res == Err::<RicePartitionEncoding, CoreError>(CoreError::OutOfBounds)
                && final(out)@ =~= old(out)@
            ),
            forall|j: int| 0 <= j < old(out)@.len() && (j < offset || j >= offset + count)
                ==> final(out)@[j] == old(out)@[j],
            (offset <= old(out)@.len() && old(out)@.len() - offset >= count) ==>
                forall|enc: RicePartitionEncoding, expected: Seq<i32>, suffix: Seq<bool>|
                    expected.len() == count
                    && rice_partition_enc_valid(method, enc, expected)
                    && old(self).remaining_bits_spec() =~= #[trigger] (rice_partition_bits(method, enc, expected) + suffix)
                    ==> (
                        res == Ok::<RicePartitionEncoding, CoreError>(enc)
                        && final(self).remaining_bits_spec() =~= suffix
                        && final(out)@.subrange(offset as int, (offset + count) as int) =~= expected
                    ),
    ))]
    pub fn read_rice_partition_at(
        &mut self,
        method: RiceCodingMethod,
        out: &mut [i32],
        offset: usize,
        count: usize,
    ) -> Result<RicePartitionEncoding, CoreError> {
        if offset > out.len() || out.len() - offset < count {
            return Err(CoreError::OutOfBounds);
        }
        let end = offset + count;
        let saved = *self;
        let _out_len = out.len();
        let param_bits = method.param_bits();
        let escape = method.escape_param();
        let param_u32 = match self.read_bits(param_bits) {
            Ok(v) => v,
            Err(e) => {
                *self = saved;
                proof! {
                    assert forall|enc: RicePartitionEncoding, expected: Seq<i32>, suffix: Seq<bool>|
                        expected.len() == count
                        && rice_partition_enc_valid(method, enc, expected)
                        && old(self).remaining_bits_spec() =~= #[trigger] (rice_partition_bits(method, enc, expected) + suffix)
                    implies false by {
                        assert(rice_partition_bits(method, enc, expected).len() >= param_bits as nat);
                    };
                }
                return Err(e);
            }
        };
        proof! {
            lemma_bits_to_nat_bound(old(self).remaining_bits_spec().subrange(0, param_bits as int));
            lemma_u64_shl1_is_pow2(param_bits);
            assert(param_bits == 4u32 ==> (1u64 << 4u64) == 16u64) by (bit_vector);
            assert(param_bits == 5u32 ==> (1u64 << 5u64) == 32u64) by (bit_vector);
            assert(param_u32 <= escape as u32);
        }
        let param = param_u32 as u8;

        if param == escape {
            let raw_u32 = match self.read_bits(5) {
                Ok(v) => v,
                Err(e) => {
                    *self = saved;
                    proof! {
                        assert forall|enc: RicePartitionEncoding, expected: Seq<i32>, suffix: Seq<bool>|
                            expected.len() == count
                            && rice_partition_enc_valid(method, enc, expected)
                            && old(self).remaining_bits_spec() =~= #[trigger] (rice_partition_bits(method, enc, expected) + suffix)
                        implies false by {
                            let full = rice_partition_bits(method, enc, expected) + suffix;
                            match enc {
                                RicePartitionEncoding::Rice(k) => {
                                    let k64: u64 = k as u64;
                                    let pb64: u64 = param_bits as u64;
                                    assert(k < escape && ((pb64 == 4u64 && escape == 15u8) || (pb64 == 5u64 && escape == 31u8))
                                        && k64 == (k as u64) ==> (k64 >> pb64) == 0u64) by (bit_vector);
                                    assert(full.subrange(0, param_bits as int) =~= uint_to_bits(k as u64, param_bits as nat));
                                    lemma_uint_to_bits_roundtrip(k as u64, param_bits as nat);
                                    assert(param == k);
                                }
                                RicePartitionEncoding::Escaped(_rb) => {
                                    assert(full.len() >= (param_bits as nat) + 5);
                                }
                            }
                        };
                    }
                    return Err(e);
                }
            };
            proof! {
                lemma_bits_to_nat_bound(old(self).remaining_bits_spec().skip(param_bits as int).subrange(0, 5));
                lemma_u64_shl1_is_pow2(5u32);
                assert((1u64 << 5u64) == 32u64) by (bit_vector);
                assert(raw_u32 <= 31u32);
            }
            let raw_bits = raw_u32 as u8;
            if raw_bits == 0 {
                let mut idx: usize = offset;
                #[cfg_attr(verus_only, verus_spec(
                    invariant
                        self.wf(),
                        self.data_spec() =~= old(self).data_spec(),
                        self.remaining_bits_spec() =~= old(self).remaining_bits_spec().skip((param_bits + 5) as int),
                        offset <= idx && idx <= end,
                        end == offset + count,
                        _out_len == out@.len(),
                        end <= _out_len,
                        out@.len() == old(out)@.len(),
                        forall|j: int| 0 <= j < out@.len() && (j < offset || j >= end)
                            ==> out@[j] == old(out)@[j],
                        forall|k: int| 0 <= k < idx - offset ==> #[trigger] out@[offset + k] == 0i32,
                    decreases end - idx,
                ))]
                while idx < end {
                    out[idx] = 0;
                    idx += 1;
                }
                proof! {
                    assert forall|enc: RicePartitionEncoding, expected: Seq<i32>, suffix: Seq<bool>|
                        expected.len() == count
                        && rice_partition_enc_valid(method, enc, expected)
                        && old(self).remaining_bits_spec() =~= #[trigger] (rice_partition_bits(method, enc, expected) + suffix)
                    implies (
                        enc == RicePartitionEncoding::Escaped(0u8)
                        && self.remaining_bits_spec() =~= suffix
                        && out@.subrange(offset as int, (offset + count) as int) =~= expected
                    ) by {
                        lemma_rice_partition_hdr_match(method, enc, expected, suffix, param, Some(raw_bits));
                        lemma_rice_escaped0_empty(expected);
                        assert(rice_samples_bits_tail(enc, expected, 0nat) =~= Seq::empty()) by {
                            lemma_rice_samples_bits_eq_tail(enc, expected);
                        };
                        assert forall|k: int| 0 <= k < count as int implies out@[offset + k] == expected[k] by {
                            assert(out@[offset + k] == 0i32);
                            assert(expected[k] == 0i32);
                        };
                    };
                }
                Ok(RicePartitionEncoding::Escaped(0))
            } else {
                proof! {
                    assert forall|enc: RicePartitionEncoding, expected: Seq<i32>, suffix: Seq<bool>|
                        expected.len() == count
                        && rice_partition_enc_valid(method, enc, expected)
                        && old(self).remaining_bits_spec() =~= #[trigger] (rice_partition_bits(method, enc, expected) + suffix)
                    implies (
                        enc == RicePartitionEncoding::Escaped(raw_bits)
                        && self.remaining_bits_spec() =~= rice_samples_bits_tail(enc, expected, 0nat) + suffix
                    ) by {
                        lemma_rice_partition_hdr_match(method, enc, expected, suffix, param, Some(raw_bits));
                    };
                }
                let mut idx: usize = offset;
                #[cfg_attr(verus_only, verus_spec(
                    invariant
                        self.wf(),
                        self.data_spec() =~= old(self).data_spec(),
                        saved == *old(self),
                        saved.wf(),
                        1 <= raw_bits && raw_bits <= 31,
                        offset <= idx && idx <= end,
                        end == offset + count,
                        _out_len == out@.len(),
                        end <= _out_len,
                        out@.len() == old(out)@.len(),
                        forall|j: int| 0 <= j < out@.len() && (j < offset || j >= end)
                            ==> out@[j] == old(out)@[j],
                        forall|enc: RicePartitionEncoding, expected: Seq<i32>, suffix: Seq<bool>|
                            expected.len() == count
                            && rice_partition_enc_valid(method, enc, expected)
                            && old(self).remaining_bits_spec() =~= #[trigger] (rice_partition_bits(method, enc, expected) + suffix)
                            ==> (
                                enc == RicePartitionEncoding::Escaped(raw_bits)
                                && out@.subrange(offset as int, idx as int) =~= expected.subrange(0, (idx - offset) as int)
                                && self.remaining_bits_spec()
                                    =~= rice_samples_bits_tail(enc, expected, (idx - offset) as nat) + suffix
                            ),
                    decreases end - idx,
                ))]
                while idx < end {
                    proof_decl! {
                        let ghost prev_rem = self.remaining_bits_spec();
                        let ghost i: nat = (idx - offset) as nat;
                    }
                    let v = match self.read_signed_bits(raw_bits as u32) {
                        Ok(v) => v,
                        Err(e) => {
                            *self = saved;
                            proof! {
                                assert forall|enc: RicePartitionEncoding, expected: Seq<i32>, suffix: Seq<bool>|
                                    expected.len() == count
                                    && rice_partition_enc_valid(method, enc, expected)
                                    && old(self).remaining_bits_spec() =~= #[trigger] (rice_partition_bits(method, enc, expected) + suffix)
                                implies false by {
                                    lemma_rice_tail_unfold(enc, expected, i);
                                    assert(prev_rem =~= rice_samples_bits_tail(enc, expected, i) + suffix);
                                };
                            }
                            return Err(e);
                        }
                    };
                    out[idx] = v;
                    proof! {
                        assert forall|enc: RicePartitionEncoding, expected: Seq<i32>, suffix: Seq<bool>|
                            expected.len() == count
                            && rice_partition_enc_valid(method, enc, expected)
                            && old(self).remaining_bits_spec() =~= #[trigger] (rice_partition_bits(method, enc, expected) + suffix)
                        implies (
                            enc == RicePartitionEncoding::Escaped(raw_bits)
                            && out@.subrange(offset as int, (idx + 1) as int) =~= expected.subrange(0, (i + 1) as int)
                            && self.remaining_bits_spec()
                                =~= rice_samples_bits_tail(enc, expected, i + 1) + suffix
                        ) by {
                            lemma_rice_tail_unfold(enc, expected, i);
                            let exp_v = expected[i as int];
                            lemma_signed_i32_roundtrip(exp_v, raw_bits as u32);
                            let u_exp = signed_i32_to_u32(exp_v, raw_bits as nat);
                            let u64_exp: u64 = u_exp as u64;
                            let rb64: u64 = raw_bits as u64;
                            assert(1u8 <= raw_bits && raw_bits <= 31u8 && rb64 == (raw_bits as u64)
                                && u64_exp == (u_exp as u64) && (u_exp >> (raw_bits as u32)) == 0u32
                                ==> (u64_exp >> rb64) == 0u64) by (bit_vector);
                            let sym_bits = uint_to_bits(u_exp as u64, raw_bits as nat);
                            let rest_bits = rice_samples_bits_tail(enc, expected, i + 1) + suffix;
                            assert(prev_rem =~= sym_bits + rest_bits);
                            assert(prev_rem.subrange(0, raw_bits as int) =~= sym_bits);
                            assert(prev_rem.skip(raw_bits as int) =~= rest_bits);
                            lemma_uint_to_bits_roundtrip(u_exp as u64, raw_bits as nat);
                            assert(v == exp_v);
                        };
                    }
                    idx += 1;
                }
                proof! {
                    assert forall|enc: RicePartitionEncoding, expected: Seq<i32>, suffix: Seq<bool>|
                        expected.len() == count
                        && rice_partition_enc_valid(method, enc, expected)
                        && old(self).remaining_bits_spec() =~= #[trigger] (rice_partition_bits(method, enc, expected) + suffix)
                    implies (
                        enc == RicePartitionEncoding::Escaped(raw_bits)
                        && self.remaining_bits_spec() =~= suffix
                        && out@.subrange(offset as int, (offset + count) as int) =~= expected
                    ) by {
                        assert(rice_samples_bits_tail(enc, expected, count as nat) =~= Seq::empty());
                        assert(expected.subrange(0, count as int) =~= expected);
                    };
                }
                Ok(RicePartitionEncoding::Escaped(raw_bits))
            }
        } else {
            proof! {
                assert forall|enc: RicePartitionEncoding, expected: Seq<i32>, suffix: Seq<bool>|
                    expected.len() == count
                    && rice_partition_enc_valid(method, enc, expected)
                    && old(self).remaining_bits_spec() =~= #[trigger] (rice_partition_bits(method, enc, expected) + suffix)
                implies (
                    enc == RicePartitionEncoding::Rice(param)
                    && self.remaining_bits_spec() =~= rice_samples_bits_tail(enc, expected, 0nat) + suffix
                ) by {
                    lemma_rice_partition_hdr_match(method, enc, expected, suffix, param, None);
                };
            }
            let mut idx: usize = offset;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    self.wf(),
                    self.data_spec() =~= old(self).data_spec(),
                    saved == *old(self),
                    saved.wf(),
                    param < escape,
                    offset <= idx && idx <= end,
                    end == offset + count,
                    _out_len == out@.len(),
                    end <= _out_len,
                    out@.len() == old(out)@.len(),
                    forall|j: int| 0 <= j < out@.len() && (j < offset || j >= end)
                        ==> out@[j] == old(out)@[j],
                    forall|enc: RicePartitionEncoding, expected: Seq<i32>, suffix: Seq<bool>|
                        expected.len() == count
                        && rice_partition_enc_valid(method, enc, expected)
                        && old(self).remaining_bits_spec() =~= #[trigger] (rice_partition_bits(method, enc, expected) + suffix)
                        ==> (
                            enc == RicePartitionEncoding::Rice(param)
                            && out@.subrange(offset as int, idx as int) =~= expected.subrange(0, (idx - offset) as int)
                            && self.remaining_bits_spec()
                                =~= rice_samples_bits_tail(enc, expected, (idx - offset) as nat) + suffix
                        ),
                decreases end - idx,
            ))]
            while idx < end {
                proof_decl! {
                    let ghost prev_rem = self.remaining_bits_spec();
                    let ghost i: nat = (idx - offset) as nat;
                }
                let v = match self.read_rice_signed(param) {
                    Ok(v) => v,
                    Err(e) => {
                        *self = saved;
                        proof! {
                            assert forall|enc: RicePartitionEncoding, expected: Seq<i32>, suffix: Seq<bool>|
                                expected.len() == count
                                && rice_partition_enc_valid(method, enc, expected)
                                && old(self).remaining_bits_spec() =~= #[trigger] (rice_partition_bits(method, enc, expected) + suffix)
                            implies false by {
                                lemma_rice_tail_unfold(enc, expected, i);
                                let rest_bits = rice_samples_bits_tail(enc, expected, i + 1) + suffix;
                                assert(prev_rem =~= rice_symbol_bits(expected[i as int], param) + rest_bits);
                            };
                        }
                        return Err(e);
                    }
                };
                out[idx] = v;
                proof! {
                    assert forall|enc: RicePartitionEncoding, expected: Seq<i32>, suffix: Seq<bool>|
                        expected.len() == count
                        && rice_partition_enc_valid(method, enc, expected)
                        && old(self).remaining_bits_spec() =~= #[trigger] (rice_partition_bits(method, enc, expected) + suffix)
                    implies (
                        enc == RicePartitionEncoding::Rice(param)
                        && out@.subrange(offset as int, (idx + 1) as int) =~= expected.subrange(0, (i + 1) as int)
                        && self.remaining_bits_spec()
                            =~= rice_samples_bits_tail(enc, expected, i + 1) + suffix
                    ) by {
                        lemma_rice_tail_unfold(enc, expected, i);
                        let rest_bits = rice_samples_bits_tail(enc, expected, i + 1) + suffix;
                        assert(prev_rem =~= rice_symbol_bits(expected[i as int], param) + rest_bits);
                        assert(v == expected[i as int]);
                    };
                }
                idx += 1;
            }
            proof! {
                assert forall|enc: RicePartitionEncoding, expected: Seq<i32>, suffix: Seq<bool>|
                    expected.len() == count
                    && rice_partition_enc_valid(method, enc, expected)
                    && old(self).remaining_bits_spec() =~= #[trigger] (rice_partition_bits(method, enc, expected) + suffix)
                implies (
                    enc == RicePartitionEncoding::Rice(param)
                    && self.remaining_bits_spec() =~= suffix
                    && out@.subrange(offset as int, (offset + count) as int) =~= expected
                ) by {
                    assert(rice_samples_bits_tail(enc, expected, count as nat) =~= Seq::empty());
                    assert(expected.subrange(0, count as int) =~= expected);
                };
            }
            Ok(RicePartitionEncoding::Rice(param))
        }
    }

    /// Reads one Rice/Rice2 partition into `out`. Atomic on error (`*final(self) == *old(self)` on `Err`).
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).data_spec() =~= old(self).data_spec(),
            final(out)@.len() == old(out)@.len(),
            res.is_err() ==> *final(self) == *old(self),
            forall|enc: RicePartitionEncoding, expected: Seq<i32>, suffix: Seq<bool>|
                expected.len() == old(out)@.len()
                && rice_partition_enc_valid(method, enc, expected)
                && old(self).remaining_bits_spec() =~= #[trigger] (rice_partition_bits(method, enc, expected) + suffix)
                ==> (
                    res == Ok::<RicePartitionEncoding, CoreError>(enc)
                    && final(self).remaining_bits_spec() =~= suffix
                    && final(out)@ =~= expected
                ),
    ))]
    #[inline]
    pub fn read_rice_partition(
        &mut self,
        method: RiceCodingMethod,
        out: &mut [i32],
    ) -> Result<RicePartitionEncoding, CoreError> {
        let len = out.len();
        let res = self.read_rice_partition_at(method, out, 0, len)?;
        proof! {
            assert(out@.subrange(0, len as int) =~= out@);
        }
        Ok(res)
    }

    /// Reads a complete Partitioned Rice / Rice2 residual block into `out` and `partitions_out`.
    /// Atomic on error (`*final(self) == *old(self)` on `Err`).
    #[cfg_attr(verus_only, verus_verify(rlimit(40)))]
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).data_spec() =~= old(self).data_spec(),
            final(out)@.len() == old(out)@.len(),
            res.is_err() ==> *final(self) == *old(self),
            forall|info: PartitionedRiceInfo, expected: Seq<i32>, suffix: Seq<bool>|
                rice_partitions_valid(info.method, info.partitions@, blocksize as nat, predictor_order as nat, info.partition_order as nat, expected)
                && old(out)@.len() == blocksize - predictor_order
                && old(self).remaining_bits_spec() =~= #[trigger] (rice_block_bits(info, blocksize as nat, predictor_order as nat, expected) + suffix)
                ==> (
                    res == Ok::<(RiceCodingMethod, u8), CoreError>((info.method, info.partition_order))
                    && final(self).remaining_bits_spec() =~= suffix
                    && final(out)@ =~= expected
                    && final(partitions_out)@ =~= info.partitions@
                ),
    ))]
    pub fn read_rice_block_into(
        &mut self,
        blocksize: usize,
        predictor_order: usize,
        out: &mut [i32],
        partitions_out: &mut Vec<RicePartitionEncoding>,
    ) -> Result<(RiceCodingMethod, u8), CoreError> {
        let saved = *self;
        if blocksize == 0 || predictor_order > blocksize || out.len() != blocksize - predictor_order {
            return Err(CoreError::PartitionError);
        }
        let method_code = match self.read_bits(2) {
            Ok(v) => v,
            Err(e) => {
                *self = saved;
                proof! {
                    assert forall|info: PartitionedRiceInfo, expected: Seq<i32>, suffix: Seq<bool>|
                        rice_partitions_valid(info.method, info.partitions@, blocksize as nat, predictor_order as nat, info.partition_order as nat, expected)
                        && old(out)@.len() == blocksize - predictor_order
                        && old(self).remaining_bits_spec() =~= #[trigger] (rice_block_bits(info, blocksize as nat, predictor_order as nat, expected) + suffix)
                    implies false by {
                        assert(rice_block_bits(info, blocksize as nat, predictor_order as nat, expected).len() >= 6);
                    };
                }
                return Err(e);
            }
        };
        let method = match RiceCodingMethod::from_code(method_code) {
            Ok(m) => m,
            Err(e) => {
                *self = saved;
                proof! {
                    assert forall|info: PartitionedRiceInfo, expected: Seq<i32>, suffix: Seq<bool>|
                        rice_partitions_valid(info.method, info.partitions@, blocksize as nat, predictor_order as nat, info.partition_order as nat, expected)
                        && old(out)@.len() == blocksize - predictor_order
                        && old(self).remaining_bits_spec() =~= #[trigger] (rice_block_bits(info, blocksize as nat, predictor_order as nat, expected) + suffix)
                    implies false by {
                        let mcode: u64 = match info.method { RiceCodingMethod::Rice => 0u64, RiceCodingMethod::Rice2 => 1u64 };
                        assert(mcode <= 1u64 ==> (mcode >> 2u64) == 0u64) by (bit_vector);
                        assert(old(self).remaining_bits_spec().subrange(0, 2) =~= uint_to_bits(mcode, 2nat));
                        lemma_uint_to_bits_roundtrip(mcode, 2nat);
                        assert(method_code <= 1u32);
                    };
                }
                return Err(e);
            }
        };
        let po_u32 = match self.read_bits(4) {
            Ok(v) => v,
            Err(e) => {
                *self = saved;
                proof! {
                    assert forall|info: PartitionedRiceInfo, expected: Seq<i32>, suffix: Seq<bool>|
                        rice_partitions_valid(info.method, info.partitions@, blocksize as nat, predictor_order as nat, info.partition_order as nat, expected)
                        && old(out)@.len() == blocksize - predictor_order
                        && old(self).remaining_bits_spec() =~= #[trigger] (rice_block_bits(info, blocksize as nat, predictor_order as nat, expected) + suffix)
                    implies false by {
                        assert(rice_block_bits(info, blocksize as nat, predictor_order as nat, expected).len() >= 6);
                    };
                }
                return Err(e);
            }
        };
        proof! {
            lemma_bits_to_nat_bound(old(self).remaining_bits_spec().skip(2).subrange(0, 4));
            lemma_u64_shl1_is_pow2(4u32);
            assert((1u64 << 4u64) == 16u64) by (bit_vector);
            assert(po_u32 <= 15u32);
        }
        let partition_order = po_u32 as u8;
        let num_partitions: usize = 1usize << (partition_order as usize);
        proof! {
            lemma_u64_shl1_is_pow2(partition_order as u32);
            lemma_pow2_positive(partition_order as nat);
            assert(num_partitions as nat == pow2(partition_order as nat)) by {
                let po: u64 = partition_order as u64;
                assert(po <= 15u64 ==> (1usize << (po as usize)) as u64 == (1u64 << po)) by (bit_vector);
            };
        }
        if blocksize % num_partitions != 0 {
            *self = saved;
            proof! {
                assert forall|info: PartitionedRiceInfo, expected: Seq<i32>, suffix: Seq<bool>|
                    rice_partitions_valid(info.method, info.partitions@, blocksize as nat, predictor_order as nat, info.partition_order as nat, expected)
                    && old(out)@.len() == blocksize - predictor_order
                    && old(self).remaining_bits_spec() =~= #[trigger] (rice_block_bits(info, blocksize as nat, predictor_order as nat, expected) + suffix)
                implies false by {
                    lemma_rice_block_hdr_match(info, blocksize as nat, predictor_order as nat, expected, suffix, method_code, partition_order);
                };
            }
            return Err(CoreError::PartitionError);
        }
        let partition_samples = blocksize / num_partitions;
        if partition_samples < predictor_order {
            *self = saved;
            proof! {
                assert forall|info: PartitionedRiceInfo, expected: Seq<i32>, suffix: Seq<bool>|
                    rice_partitions_valid(info.method, info.partitions@, blocksize as nat, predictor_order as nat, info.partition_order as nat, expected)
                    && old(out)@.len() == blocksize - predictor_order
                    && old(self).remaining_bits_spec() =~= #[trigger] (rice_block_bits(info, blocksize as nat, predictor_order as nat, expected) + suffix)
                implies false by {
                    lemma_rice_block_hdr_match(info, blocksize as nat, predictor_order as nat, expected, suffix, method_code, partition_order);
                };
            }
            return Err(CoreError::PartitionError);
        }

        proof! {
            lemma_partition_offsets(blocksize as nat, predictor_order as nat, partition_order as nat);
            assert forall|info: PartitionedRiceInfo, expected: Seq<i32>, suffix: Seq<bool>|
                rice_partitions_valid(info.method, info.partitions@, blocksize as nat, predictor_order as nat, info.partition_order as nat, expected)
                && old(self).remaining_bits_spec() =~= #[trigger] (rice_block_bits(info, blocksize as nat, predictor_order as nat, expected) + suffix)
            implies (
                method == info.method
                && partition_order == info.partition_order
                && self.remaining_bits_spec()
                    =~= rice_block_partitions_tail(info.method, info.partitions@, partition_samples as nat, predictor_order as nat, expected, 0nat) + suffix
            ) by {
                lemma_rice_block_hdr_match(info, blocksize as nat, predictor_order as nat, expected, suffix, method_code, partition_order);
            };
        }

        partitions_out.clear();
        let mut offset: usize = 0;
        let mut p: usize = 0;

        #[cfg_attr(verus_only, verus_spec(
            invariant
                self.wf(),
                self.data_spec() =~= old(self).data_spec(),
                saved == *old(self),
                saved.wf(),
                partition_order <= 15,
                num_partitions as nat == pow2(partition_order as nat),
                num_partitions * partition_samples == blocksize,
                partition_samples as nat == (blocksize as nat) / pow2(partition_order as nat),
                partition_samples >= predictor_order,
                predictor_order <= blocksize,
                out@.len() == old(out)@.len(),
                out@.len() == blocksize - predictor_order,
                p <= num_partitions,
                partitions_out@.len() == p,
                offset as int == if p == 0 { 0int } else { (p as int) * (partition_samples as int) - (predictor_order as int) },
                offset <= out@.len(),
                forall|info: PartitionedRiceInfo, expected: Seq<i32>, suffix: Seq<bool>|
                    rice_partitions_valid(info.method, info.partitions@, blocksize as nat, predictor_order as nat, info.partition_order as nat, expected)
                    && old(self).remaining_bits_spec() =~= #[trigger] (rice_block_bits(info, blocksize as nat, predictor_order as nat, expected) + suffix)
                    ==> (
                        method == info.method
                        && partition_order == info.partition_order
                        && partitions_out@ =~= info.partitions@.subrange(0, p as int)
                        && out@.subrange(0, offset as int) =~= expected.subrange(0, offset as int)
                        && self.remaining_bits_spec()
                            =~= rice_block_partitions_tail(info.method, info.partitions@, partition_samples as nat, predictor_order as nat, expected, p as nat) + suffix
                    ),
            decreases num_partitions - p,
        ))]
        while p < num_partitions {
            let count = if p == 0 {
                partition_samples - predictor_order
            } else {
                partition_samples
            };
            proof! {
                assert(offset + count <= out@.len()
                    && (offset + count) as int == ((p + 1) as int) * (partition_samples as int) - (predictor_order as int))
                by (nonlinear_arith)
                    requires
                        p < num_partitions,
                        num_partitions * partition_samples == blocksize,
                        partition_samples >= predictor_order,
                        out@.len() == blocksize - predictor_order,
                        offset as int == if p == 0 { 0int } else { (p as int) * (partition_samples as int) - (predictor_order as int) },
                        count as int == if p == 0 { (partition_samples as int) - (predictor_order as int) } else { partition_samples as int };
            }
            proof_decl! {
                let ghost prev_rem = self.remaining_bits_spec();
                let ghost prev_out = out@;
            }
            let enc = match self.read_rice_partition_at(method, out, offset, count) {
                Ok(enc) => enc,
                Err(e) => {
                    *self = saved;
                    proof! {
                        assert forall|info: PartitionedRiceInfo, expected: Seq<i32>, suffix: Seq<bool>|
                            rice_partitions_valid(info.method, info.partitions@, blocksize as nat, predictor_order as nat, info.partition_order as nat, expected)
                            && old(self).remaining_bits_spec() =~= #[trigger] (rice_block_bits(info, blocksize as nat, predictor_order as nat, expected) + suffix)
                        implies false by {
                            lemma_rice_block_tail_unfold(info.method, info.partitions@, partition_samples as nat, predictor_order as nat, expected, p as nat);
                            let exp_part = expected.subrange(offset as int, (offset + count) as int);
                            let rest_bits = rice_block_partitions_tail(info.method, info.partitions@, partition_samples as nat, predictor_order as nat, expected, (p + 1) as nat) + suffix;
                            assert(prev_rem =~= rice_partition_bits(info.method, info.partitions@[p as int], exp_part) + rest_bits);
                            assert(rice_partition_enc_valid(info.method, info.partitions@[p as int], exp_part));
                        };
                    }
                    return Err(e);
                }
            };
            partitions_out.push(enc);
            let next_offset = offset + count;
            proof! {
                assert forall|info: PartitionedRiceInfo, expected: Seq<i32>, suffix: Seq<bool>|
                    rice_partitions_valid(info.method, info.partitions@, blocksize as nat, predictor_order as nat, info.partition_order as nat, expected)
                    && old(self).remaining_bits_spec() =~= #[trigger] (rice_block_bits(info, blocksize as nat, predictor_order as nat, expected) + suffix)
                implies (
                    method == info.method
                    && partition_order == info.partition_order
                    && partitions_out@ =~= info.partitions@.subrange(0, (p + 1) as int)
                    && out@.subrange(0, next_offset as int) =~= expected.subrange(0, next_offset as int)
                    && self.remaining_bits_spec()
                        =~= rice_block_partitions_tail(info.method, info.partitions@, partition_samples as nat, predictor_order as nat, expected, (p + 1) as nat) + suffix
                ) by {
                    lemma_rice_block_tail_unfold(info.method, info.partitions@, partition_samples as nat, predictor_order as nat, expected, p as nat);
                    let exp_part = expected.subrange(offset as int, next_offset as int);
                    let rest_bits = rice_block_partitions_tail(info.method, info.partitions@, partition_samples as nat, predictor_order as nat, expected, (p + 1) as nat) + suffix;
                    assert(prev_rem =~= rice_partition_bits(info.method, info.partitions@[p as int], exp_part) + rest_bits);
                    assert(rice_partition_enc_valid(info.method, info.partitions@[p as int], exp_part));
                    assert(out@.subrange(0, offset as int) =~= prev_out.subrange(0, offset as int));
                    assert(out@.subrange(0, next_offset as int)
                        =~= out@.subrange(0, offset as int) + out@.subrange(offset as int, next_offset as int));
                    assert(expected.subrange(0, next_offset as int)
                        =~= expected.subrange(0, offset as int) + exp_part);
                };
            }
            offset = next_offset;
            p += 1;
        }

        proof! {
            assert(offset == out@.len()) by (nonlinear_arith)
                requires
                    p == num_partitions,
                    num_partitions >= 1,
                    num_partitions * partition_samples == blocksize,
                    out@.len() == blocksize - predictor_order,
                    offset as int == (p as int) * (partition_samples as int) - (predictor_order as int);
            assert forall|info: PartitionedRiceInfo, expected: Seq<i32>, suffix: Seq<bool>|
                rice_partitions_valid(info.method, info.partitions@, blocksize as nat, predictor_order as nat, info.partition_order as nat, expected)
                && old(self).remaining_bits_spec() =~= #[trigger] (rice_block_bits(info, blocksize as nat, predictor_order as nat, expected) + suffix)
            implies (
                method == info.method
                && partition_order == info.partition_order
                && self.remaining_bits_spec() =~= suffix
                && out@ =~= expected
                && partitions_out@ =~= info.partitions@
            ) by {
                assert(rice_block_partitions_tail(info.method, info.partitions@, partition_samples as nat, predictor_order as nat, expected, num_partitions as nat) =~= Seq::empty());
                assert(out@.subrange(0, offset as int) =~= out@);
                assert(expected.subrange(0, offset as int) =~= expected);
                assert(info.partitions@.subrange(0, num_partitions as int) =~= info.partitions@);
            };
        }
        Ok((method, partition_order))
    }

    /// Reads a complete Partitioned Rice / Rice2 residual block, returning [`PartitionedRiceInfo`].
    /// Atomic on error (`*final(self) == *old(self)` on `Err`).
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).data_spec() =~= old(self).data_spec(),
            final(out)@.len() == old(out)@.len(),
            res.is_err() ==> *final(self) == *old(self),
            forall|info: PartitionedRiceInfo, expected: Seq<i32>, suffix: Seq<bool>|
                rice_partitions_valid(info.method, info.partitions@, blocksize as nat, predictor_order as nat, info.partition_order as nat, expected)
                && old(out)@.len() == blocksize - predictor_order
                && old(self).remaining_bits_spec() =~= #[trigger] (rice_block_bits(info, blocksize as nat, predictor_order as nat, expected) + suffix)
                ==> (
                    res.is_ok()
                    && res.unwrap().method == info.method
                    && res.unwrap().partition_order == info.partition_order
                    && res.unwrap().partitions@ =~= info.partitions@
                    && final(self).remaining_bits_spec() =~= suffix
                    && final(out)@ =~= expected
                ),
    ))]
    pub fn read_rice_block(
        &mut self,
        blocksize: usize,
        predictor_order: usize,
        out: &mut [i32],
    ) -> Result<PartitionedRiceInfo, CoreError> {
        let mut partitions = Vec::new();
        let (method, partition_order) =
            self.read_rice_block_into(blocksize, predictor_order, out, &mut partitions)?;
        Ok(PartitionedRiceInfo {
            method,
            partition_order,
            partitions,
        })
    }
}

// =========================================================================
// BitWriter Implementation
// =========================================================================

#[cfg_attr(verus_only, verus_verify)]
impl BitWriter {
    /// Creates an empty `BitWriter`.
    #[cfg_attr(verus_only, verus_spec(w =>
        ensures
            w.wf(),
            w.is_aligned_spec(),
            w.bytes_spec() =~= Seq::empty(),
            w.bits_spec() =~= Seq::empty(),
    ))]
    #[inline(always)]
    pub fn new() -> Self {
        proof! {
            assert(bytes_to_bits(Seq::<u8>::empty()) =~= Seq::empty());
            assert(byte_bits_prefix(0u8, 0nat) =~= Seq::empty());
        }
        Self {
            buf: Vec::new(),
            accum: 0,
            accum_bits: 0,
        }
    }

    /// Creates an empty `BitWriter` with preallocated byte capacity.
    #[cfg_attr(verus_only, verus_spec(w =>
        ensures
            w.wf(),
            w.is_aligned_spec(),
            w.bytes_spec() =~= Seq::empty(),
            w.bits_spec() =~= Seq::empty(),
    ))]
    #[inline(always)]
    pub fn with_capacity(bytes: usize) -> Self {
        proof! {
            assert(bytes_to_bits(Seq::<u8>::empty()) =~= Seq::empty());
            assert(byte_bits_prefix(0u8, 0nat) =~= Seq::empty());
        }
        Self {
            buf: Vec::with_capacity(bytes),
            accum: 0,
            accum_bits: 0,
        }
    }

    /// Resets the writer to empty without releasing allocated capacity.
    #[cfg_attr(verus_only, verus_spec(
        ensures
            final(self).wf(),
            final(self).is_aligned_spec(),
            final(self).bytes_spec() =~= Seq::empty(),
            final(self).bits_spec() =~= Seq::empty(),
    ))]
    #[inline(always)]
    pub fn clear(&mut self) {
        self.buf.clear();
        self.accum = 0;
        self.accum_bits = 0;
        proof! {
            assert(bytes_to_bits(Seq::<u8>::empty()) =~= Seq::empty());
            assert(byte_bits_prefix(0u8, 0nat) =~= Seq::empty());
        }
    }

    /// Returns `true` if no partial byte bits are buffered.
    #[cfg_attr(verus_only, verus_spec(b =>
        ensures b == self.is_aligned_spec(),
    ))]
    #[inline(always)]
    pub fn is_byte_aligned(&self) -> bool {
        self.accum_bits == 0
    }

    /// Returns the total number of bits written (saturating at `usize::MAX`).
    #[cfg_attr(verus_only, verus_spec(n =>
        requires self.wf(),
        ensures self.bits_spec().len() <= usize::MAX ==> n as nat == self.bits_spec().len(),
    ))]
    #[inline(always)]
    pub fn bit_len(&self) -> usize {
        if self.buf.len() > usize::MAX / 8 {
            return usize::MAX;
        }
        let base = self.buf.len() * 8;
        let extra = self.accum_bits as usize;
        if extra > usize::MAX - base {
            usize::MAX
        } else {
            base + extra
        }
    }

    /// Returns the number of complete bytes flushed to the internal buffer.
    #[cfg_attr(verus_only, verus_spec(n =>
        ensures n == self.bytes_spec().len(),
    ))]
    #[inline(always)]
    pub fn byte_len(&self) -> usize {
        self.buf.len()
    }

    /// Returns the complete bytes written so far (call `flush_zero_pad` first if unaligned).
    #[cfg_attr(verus_only, verus_spec(s =>
        ensures s@ =~= self.bytes_spec(),
    ))]
    #[inline(always)]
    pub fn as_bytes(&self) -> &[u8] {
        self.buf.as_slice()
    }

    /// Pads `0..=7` zero bits to the next byte boundary.
    #[cfg_attr(verus_only, verus_spec(
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).is_aligned_spec(),
            bytes_to_bits(final(self).bytes_spec()) =~= final(self).bits_spec(),
            final(self).bits_spec() =~= old(self).bits_spec() + Seq::new(old(self).pad_bits_spec(), |_i: int| false),
    ))]
    #[inline(always)]
    pub fn flush_zero_pad(&mut self) {
        if self.accum_bits > 0 {
            let b = self.accum;
            let _ab = self.accum_bits;
            proof_decl! {
                let ghost old_buf = self.buf@;
            }
            self.buf.push(b);
            self.accum = 0;
            self.accum_bits = 0;
            proof! {
                lemma_bytes_to_bits_push(old_buf, b);
                let pad: nat = (8 - _ab) as nat;
                assert(byte_bits_prefix(b, 8nat) =~= byte_bits_prefix(b, _ab as nat) + Seq::new(pad, |_i: int| false)) by {
                    lemma_align_zero_mask(b, _ab);
                    assert forall|j: int| 0 <= j < 8 implies
                        byte_bits_prefix(b, 8nat)[j] == (byte_bits_prefix(b, _ab as nat) + Seq::new(pad, |_i: int| false))[j]
                    by {
                        if j >= _ab as int {
                            assert(!byte_bit(b, j));
                        }
                    };
                };
                assert(byte_bits_prefix(0u8, 0nat) =~= Seq::empty());
            }
        } else {
            proof! {
                assert(byte_bits_prefix(0u8, 0nat) =~= Seq::empty());
                assert(Seq::<bool>::new(0nat, |_i: int| false) =~= Seq::empty());
            }
        }
    }

    /// Flushes any partial byte with zero padding and returns the owned byte buffer.
    #[cfg_attr(verus_only, verus_spec(bs =>
        requires self.wf(),
        ensures
            bytes_to_bits(bs@) =~= self.bits_spec() + Seq::new(self.pad_bits_spec(), |_i: int| false),
    ))]
    #[inline(always)]
    pub fn into_bytes(mut self) -> Vec<u8> {
        self.flush_zero_pad();
        self.buf
    }

    /// Writes `n` unsigned bits (`0..=64`) from `val` MSB-first.
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(self).wf(),
        ensures
            final(self).wf(),
            (n > 64 || (n < 64 && (val >> (n as u64)) != 0))
                ==> (res == Err::<(), CoreError>(CoreError::OutOfBounds) && final(self).bits_spec() =~= old(self).bits_spec()),
            (n <= 64 && (n == 64 || (val >> (n as u64)) == 0)) ==> (
                res.is_ok()
                && final(self).bits_spec() =~= old(self).bits_spec() + uint_to_bits(val, n as nat)
            ),
    ))]
    #[inline]
    pub fn write_bits_u64(&mut self, val: u64, n: u32) -> Result<(), CoreError> {
        if n > 64 || (n < 64 && (val >> (n as u64)) != 0) {
            return Err(CoreError::OutOfBounds);
        }
        let mut rem: u32 = n;
        #[cfg_attr(verus_only, verus_spec(
            invariant
                self.wf(),
                n <= 64,
                rem <= n,
                self.bits_spec() =~= old(self).bits_spec() + uint_to_bits(val, n as nat).subrange(0, (n - rem) as int),
            decreases rem,
        ))]
        while rem > 0 {
            let space: u32 = 8 - (self.accum_bits as u32);
            let take: u32 = if rem < space { rem } else { space };
            let shift_val: u32 = rem - take;
            proof! {
                assert(1u32 <= take && take <= 8u32 ==> (1u64 << (take as u64)) >= 1u64) by (bit_vector);
            }
            let mask: u64 = (1u64 << (take as u64)) - 1;
            let chunk: u8 = ((val >> (shift_val as u64)) & mask) as u8;
            let shift_left: u8 = (space - take) as u8;
            let old_accum = self.accum;
            let old_ab = self.accum_bits;
            let new_accum: u8 = old_accum | (chunk << shift_left);
            let new_ab: u8 = old_ab + (take as u8);
            proof_decl! {
                let ghost prev_bits = self.bits_spec();
                let ghost prev_buf = self.buf@;
            }
            proof! {
                lemma_accum_or_chunk(old_accum, old_ab, val, n, rem, take, chunk, shift_left, new_accum);
            }
            if new_ab == 8 {
                self.buf.push(new_accum);
                self.accum = 0;
                self.accum_bits = 0;
                proof! {
                    lemma_bytes_to_bits_push(prev_buf, new_accum);
                    assert(byte_bits_prefix(0u8, 0nat) =~= Seq::empty());
                }
            } else {
                self.accum = new_accum;
                self.accum_bits = new_ab;
            }
            proof! {
                let written = (n - rem) as int;
                let step = uint_to_bits(val, n as nat).subrange(written, written + (take as int));
                assert(self.bits_spec() =~= prev_bits + step);
                assert(uint_to_bits(val, n as nat).subrange(0, written + (take as int))
                    =~= uint_to_bits(val, n as nat).subrange(0, written) + step);
            }
            rem -= take;
        }
        proof! {
            assert(uint_to_bits(val, n as nat).subrange(0, n as int) =~= uint_to_bits(val, n as nat));
        }
        Ok(())
    }

    /// Writes `n` unsigned bits (`0..=32`) from `val` MSB-first.
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(self).wf(),
        ensures
            final(self).wf(),
            (n > 32 || (n < 32 && (val >> n) != 0))
                ==> (res == Err::<(), CoreError>(CoreError::OutOfBounds) && final(self).bits_spec() =~= old(self).bits_spec()),
            (n <= 32 && (n == 32 || (val >> n) == 0)) ==> (
                res.is_ok()
                && final(self).bits_spec() =~= old(self).bits_spec() + uint_to_bits(val as u64, n as nat)
            ),
    ))]
    #[inline(always)]
    pub fn write_bits(&mut self, val: u32, n: u32) -> Result<(), CoreError> {
        if n > 32 || (n < 32 && (val >> n) != 0) {
            return Err(CoreError::OutOfBounds);
        }
        proof! {
            let n64: u64 = n as u64;
            assert(n <= 32u32 && n64 == (n as u64) && (n == 32u32 || (val >> n) == 0u32)
                ==> ((val as u64) >> n64) == 0u64) by (bit_vector);
        }
        self.write_bits_u64(val as u64, n)
    }

    /// Writes `n` zero bits.
    #[cfg_attr(verus_only, verus_spec(
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).bits_spec() =~= old(self).bits_spec() + Seq::new(n as nat, |_i: int| false),
    ))]
    pub fn write_zeroes(&mut self, n: u32) {
        let mut rem: u32 = n;
        if rem > 0 && self.accum_bits > 0 {
            let space: u32 = 8 - (self.accum_bits as u32);
            let take: u32 = if rem < space { rem } else { space };
            proof! {
                assert(take <= 8u32 ==> (0u32 >> take) == 0u32) by (bit_vector);
            }
            let _ = self.write_bits(0, take);
            rem -= take;
            proof! {
                assert(uint_to_bits(0u64, take as nat) =~= Seq::new(take as nat, |_i: int| false)) by {
                    assert forall|i: int| 0 <= i < take as int implies !uint_to_bits(0u64, take as nat)[i] by {
                        let s: u64 = (take as int - 1 - i) as u64;
                        assert(((0u64 >> s) & 1u64) == 0u64) by (bit_vector);
                    };
                };
                if rem > 0 {
                    // take == space == 8 - old_accum_bits, so bits_spec().len() % 8 == 0
                    lemma_bitwriter_aligned_iff(*self);
                }
            }
        }
        let full_bytes: u32 = rem / 8;
        let tail_bits: u32 = rem % 8;
        let mut i: u32 = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant
                self.wf(),
                i <= full_bytes,
                full_bytes > 0 ==> self.is_aligned_spec(),
                self.bits_spec() =~= old(self).bits_spec()
                    + Seq::new(((n - rem) as nat) + (i as nat) * 8, |_k: int| false),
            decreases full_bytes - i,
        ))]
        while i < full_bytes {
            proof_decl! {
                let ghost prev_buf = self.buf@;
            }
            self.buf.push(0);
            proof! {
                lemma_bytes_to_bits_push(prev_buf, 0u8);
                assert(byte_bits_prefix(0u8, 8nat) =~= Seq::new(8nat, |_k: int| false)) by {
                    assert forall|j: int| 0 <= j < 8 implies !byte_bit(0u8, j) by {
                        let s: u8 = (7 - j) as u8;
                        assert(((0u8 >> s) & 1u8) == 0u8) by (bit_vector);
                    };
                };
                assert(byte_bits_prefix(0u8, 0nat) =~= Seq::empty());
                assert(Seq::new(((n - rem) as nat) + (i as nat) * 8, |_k: int| false) + Seq::new(8nat, |_k: int| false)
                    =~= Seq::new(((n - rem) as nat) + ((i + 1) as nat) * 8, |_k: int| false));
            }
            i += 1;
        }
        if tail_bits > 0 {
            proof! {
                assert(tail_bits < 8u32 ==> (0u32 >> tail_bits) == 0u32) by (bit_vector);
            }
            let _ = self.write_bits(0, tail_bits);
            proof! {
                assert(uint_to_bits(0u64, tail_bits as nat) =~= Seq::new(tail_bits as nat, |_k: int| false)) by {
                    assert forall|j: int| 0 <= j < tail_bits as int implies !uint_to_bits(0u64, tail_bits as nat)[j] by {
                        let s: u64 = (tail_bits as int - 1 - j) as u64;
                        assert(((0u64 >> s) & 1u64) == 0u64) by (bit_vector);
                    };
                };
                assert(Seq::new(((n - rem) as nat) + (full_bytes as nat) * 8, |_k: int| false)
                    + Seq::new(tail_bits as nat, |_k: int| false)
                    =~= Seq::new(n as nat, |_k: int| false));
            }
        } else {
            proof! {
                assert(((n - rem) as nat) + (full_bytes as nat) * 8 == n as nat);
            }
        }
    }

    /// Writes a single byte MSB-first.
    #[cfg_attr(verus_only, verus_spec(
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).bits_spec() =~= old(self).bits_spec() + byte_bits_prefix(b, 8nat),
    ))]
    #[inline(always)]
    pub fn write_byte(&mut self, b: u8) {
        if self.accum_bits == 0 {
            proof_decl! {
                let ghost prev_buf = self.buf@;
            }
            self.buf.push(b);
            proof! {
                lemma_bytes_to_bits_push(prev_buf, b);
                assert(byte_bits_prefix(0u8, 0nat) =~= Seq::empty());
            }
        } else {
            proof! {
                assert(((b as u32) >> 8u32) == 0u32) by (bit_vector);
            }
            let _ = self.write_bits(b as u32, 8);
            proof! {
                lemma_byte_bits_prefix_eq_uint(b);
            }
        }
    }

    /// Writes a slice of bytes MSB-first.
    #[cfg_attr(verus_only, verus_spec(
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).bits_spec() =~= old(self).bits_spec() + bytes_to_bits(bytes@),
    ))]
    pub fn write_bytes(&mut self, bytes: &[u8]) {
        let mut i: usize = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant
                self.wf(),
                i <= bytes@.len(),
                self.bits_spec() =~= old(self).bits_spec() + bytes_to_bits(bytes@.subrange(0, i as int)),
            decreases bytes@.len() - i,
        ))]
        while i < bytes.len() {
            let b = bytes[i];
            self.write_byte(b);
            proof! {
                let prev = bytes@.subrange(0, i as int);
                assert(bytes@.subrange(0, (i + 1) as int) =~= prev.push(b));
                lemma_bytes_to_bits_push(prev, b);
            }
            i += 1;
        }
        proof! {
            assert(bytes@.subrange(0, bytes@.len() as int) =~= bytes@);
        }
    }

    /// Writes a little-endian `u32` (4 bytes).
    #[cfg_attr(verus_only, verus_spec(
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).bits_spec() =~= old(self).bits_spec() + bytes_to_bits(u32_le_bytes_spec(val)),
    ))]
    pub fn write_u32_le(&mut self, val: u32) {
        let b0 = (val & 0xFF) as u8;
        let b1 = ((val >> 8) & 0xFF) as u8;
        let b2 = ((val >> 16) & 0xFF) as u8;
        let b3 = ((val >> 24) & 0xFF) as u8;
        let bytes = [b0, b1, b2, b3];
        self.write_bytes(&bytes);
        proof! {
            assert(bytes@ =~= u32_le_bytes_spec(val));
        }
    }

    /// Writes an `n`-bit signed two's-complement integer (`n` in `1..=32`).
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(self).wf(),
        ensures
            final(self).wf(),
            !signed_i32_fits(val, n as nat)
                ==> (res == Err::<(), CoreError>(CoreError::OutOfBounds) && final(self).bits_spec() =~= old(self).bits_spec()),
            signed_i32_fits(val, n as nat) ==> (
                res.is_ok()
                && final(self).bits_spec() =~= old(self).bits_spec() + uint_to_bits(signed_i32_to_u32(val, n as nat) as u64, n as nat)
            ),
    ))]
    #[inline]
    pub fn write_signed_bits(&mut self, val: i32, n: u32) -> Result<(), CoreError> {
        if n == 0 || n > 32 {
            return Err(CoreError::OutOfBounds);
        }
        if n < 32 {
            proof! {
                assert(1u32 <= n && n < 32u32 ==> (1i32 << sub(n, 1u32)) > 0i32 && (1u32 << n) >= 1u32) by (bit_vector);
            }
            let half: i32 = 1i32 << (n - 1);
            if val < -half || val > half - 1 {
                return Err(CoreError::OutOfBounds);
            }
        }
        let uval: u32 = if n == 32 {
            val as u32
        } else {
            (val as u32) & ((1u32 << n) - 1)
        };
        proof! {
            lemma_signed_i32_roundtrip(val, n);
        }
        self.write_bits(uval, n)
    }

    /// Writes an `n`-bit signed two's-complement 64-bit integer (`n` in `1..=64`, incl. 33-bit side).
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(self).wf(),
        ensures
            final(self).wf(),
            !signed_i64_fits(val, n as nat)
                ==> (res == Err::<(), CoreError>(CoreError::OutOfBounds) && final(self).bits_spec() =~= old(self).bits_spec()),
            signed_i64_fits(val, n as nat) ==> (
                res.is_ok()
                && final(self).bits_spec() =~= old(self).bits_spec() + uint_to_bits(signed_i64_to_u64(val, n as nat), n as nat)
            ),
    ))]
    #[inline]
    pub fn write_signed_bits_i64(&mut self, val: i64, n: u32) -> Result<(), CoreError> {
        if n == 0 || n > 64 {
            return Err(CoreError::OutOfBounds);
        }
        if n < 64 {
            proof! {
                let n64: u64 = n as u64;
                assert(1u64 <= n64 && n64 < 64u64 ==> (1i64 << sub(n64, 1u64)) > 0i64 && (1u64 << n64) >= 1u64) by (bit_vector);
            }
            let half: i64 = 1i64 << ((n - 1) as u64);
            if val < -half || val > half - 1 {
                return Err(CoreError::OutOfBounds);
            }
        }
        let uval: u64 = if n == 64 {
            val as u64
        } else {
            (val as u64) & ((1u64 << (n as u64)) - 1)
        };
        proof! {
            lemma_signed_i64_roundtrip(val, n);
        }
        self.write_bits_u64(uval, n)
    }

    /// Writes a unary-coded unsigned integer (`val` zero bits followed by a `1` bit).
    #[cfg_attr(verus_only, verus_spec(
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).bits_spec() =~= old(self).bits_spec() + unary_bits(val as nat),
    ))]
    #[inline]
    pub fn write_unary_unsigned(&mut self, val: u32) {
        self.write_zeroes(val);
        proof! {
            assert((1u32 >> 1u32) == 0u32) by (bit_vector);
        }
        let _ = self.write_bits(1, 1);
        proof! {
            assert(uint_to_bits(1u64, 1nat) =~= seq![true]) by {
                assert(((1u64 >> 0u64) & 1u64) == 1u64) by (bit_vector);
            };
            assert(Seq::new(val as nat, |_i: int| false) + seq![true] =~= unary_bits(val as nat));
        }
    }

    /// Writes a FLAC 31-bit UTF-8-like coded unsigned integer (`0..=0x7FFF_FFFF`).
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(self).wf(),
        ensures
            final(self).wf(),
            val >= 0x8000_0000u32
                ==> (res == Err::<(), CoreError>(CoreError::Overflow) && final(self).bits_spec() =~= old(self).bits_spec()),
            val < 0x8000_0000u32 ==> (
                res.is_ok()
                && final(self).bits_spec() =~= old(self).bits_spec() + bytes_to_bits(utf8_u32_spec(val))
            ),
    ))]
    pub fn write_utf8_u32(&mut self, val: u32) -> Result<(), CoreError> {
        if val >= 0x8000_0000 {
            return Err(CoreError::Overflow);
        }
        if val < 0x80 {
            let b0 = val as u8;
            self.write_byte(b0);
            proof! { lemma_bytes_to_bits_single(b0); }
        } else if val < 0x800 {
            let bs = [(0xC0 | (val >> 6)) as u8, (0x80 | (val & 0x3F)) as u8];
            self.write_bytes(&bs);
            proof! { assert(bs@ =~= utf8_u32_spec(val)); }
        } else if val < 0x1_0000 {
            let bs = [
                (0xE0 | (val >> 12)) as u8,
                (0x80 | ((val >> 6) & 0x3F)) as u8,
                (0x80 | (val & 0x3F)) as u8,
            ];
            self.write_bytes(&bs);
            proof! { assert(bs@ =~= utf8_u32_spec(val)); }
        } else if val < 0x20_0000 {
            let bs = [
                (0xF0 | (val >> 18)) as u8,
                (0x80 | ((val >> 12) & 0x3F)) as u8,
                (0x80 | ((val >> 6) & 0x3F)) as u8,
                (0x80 | (val & 0x3F)) as u8,
            ];
            self.write_bytes(&bs);
            proof! { assert(bs@ =~= utf8_u32_spec(val)); }
        } else if val < 0x0400_0000 {
            let bs = [
                (0xF8 | (val >> 24)) as u8,
                (0x80 | ((val >> 18) & 0x3F)) as u8,
                (0x80 | ((val >> 12) & 0x3F)) as u8,
                (0x80 | ((val >> 6) & 0x3F)) as u8,
                (0x80 | (val & 0x3F)) as u8,
            ];
            self.write_bytes(&bs);
            proof! { assert(bs@ =~= utf8_u32_spec(val)); }
        } else {
            let bs = [
                (0xFC | (val >> 30)) as u8,
                (0x80 | ((val >> 24) & 0x3F)) as u8,
                (0x80 | ((val >> 18) & 0x3F)) as u8,
                (0x80 | ((val >> 12) & 0x3F)) as u8,
                (0x80 | ((val >> 6) & 0x3F)) as u8,
                (0x80 | (val & 0x3F)) as u8,
            ];
            self.write_bytes(&bs);
            proof! { assert(bs@ =~= utf8_u32_spec(val)); }
        }
        Ok(())
    }

    /// Writes a FLAC 36-bit UTF-8-like coded unsigned integer (`0..=0x000F_FFFF_FFFF`).
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(self).wf(),
        ensures
            final(self).wf(),
            val > 0x000F_FFFF_FFFFu64
                ==> (res == Err::<(), CoreError>(CoreError::Overflow) && final(self).bits_spec() =~= old(self).bits_spec()),
            val <= 0x000F_FFFF_FFFFu64 ==> (
                res.is_ok()
                && final(self).bits_spec() =~= old(self).bits_spec() + bytes_to_bits(utf8_u64_spec(val))
            ),
    ))]
    pub fn write_utf8_u64(&mut self, val: u64) -> Result<(), CoreError> {
        if val > 0x000F_FFFF_FFFF {
            return Err(CoreError::Overflow);
        }
        if val < 0x80 {
            let b0 = val as u8;
            self.write_byte(b0);
            proof! { lemma_bytes_to_bits_single(b0); }
        } else if val < 0x800 {
            let bs = [(0xC0 | (val >> 6)) as u8, (0x80 | (val & 0x3F)) as u8];
            self.write_bytes(&bs);
            proof! { assert(bs@ =~= utf8_u64_spec(val)); }
        } else if val < 0x1_0000 {
            let bs = [
                (0xE0 | (val >> 12)) as u8,
                (0x80 | ((val >> 6) & 0x3F)) as u8,
                (0x80 | (val & 0x3F)) as u8,
            ];
            self.write_bytes(&bs);
            proof! { assert(bs@ =~= utf8_u64_spec(val)); }
        } else if val < 0x20_0000 {
            let bs = [
                (0xF0 | (val >> 18)) as u8,
                (0x80 | ((val >> 12) & 0x3F)) as u8,
                (0x80 | ((val >> 6) & 0x3F)) as u8,
                (0x80 | (val & 0x3F)) as u8,
            ];
            self.write_bytes(&bs);
            proof! { assert(bs@ =~= utf8_u64_spec(val)); }
        } else if val < 0x0400_0000 {
            let bs = [
                (0xF8 | (val >> 24)) as u8,
                (0x80 | ((val >> 18) & 0x3F)) as u8,
                (0x80 | ((val >> 12) & 0x3F)) as u8,
                (0x80 | ((val >> 6) & 0x3F)) as u8,
                (0x80 | (val & 0x3F)) as u8,
            ];
            self.write_bytes(&bs);
            proof! { assert(bs@ =~= utf8_u64_spec(val)); }
        } else if val < 0x8000_0000 {
            let bs = [
                (0xFC | (val >> 30)) as u8,
                (0x80 | ((val >> 24) & 0x3F)) as u8,
                (0x80 | ((val >> 18) & 0x3F)) as u8,
                (0x80 | ((val >> 12) & 0x3F)) as u8,
                (0x80 | ((val >> 6) & 0x3F)) as u8,
                (0x80 | (val & 0x3F)) as u8,
            ];
            self.write_bytes(&bs);
            proof! { assert(bs@ =~= utf8_u64_spec(val)); }
        } else {
            let bs = [
                0xFEu8,
                (0x80 | ((val >> 30) & 0x3F)) as u8,
                (0x80 | ((val >> 24) & 0x3F)) as u8,
                (0x80 | ((val >> 18) & 0x3F)) as u8,
                (0x80 | ((val >> 12) & 0x3F)) as u8,
                (0x80 | ((val >> 6) & 0x3F)) as u8,
                (0x80 | (val & 0x3F)) as u8,
            ];
            self.write_bytes(&bs);
            proof! { assert(bs@ =~= utf8_u64_spec(val)); }
        }
        Ok(())
    }

    /// Writes a single Rice-coded signed residual with parameter `k` (`0..=30`).
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(self).wf(),
        ensures
            final(self).wf(),
            k > 30 ==> (res == Err::<(), CoreError>(CoreError::InvalidRiceParam) && final(self).bits_spec() =~= old(self).bits_spec()),
            k <= 30 ==> (
                res.is_ok()
                && final(self).bits_spec() =~= old(self).bits_spec() + rice_symbol_bits(val, k)
            ),
    ))]
    #[inline]
    pub fn write_rice_signed(&mut self, val: i32, k: u8) -> Result<(), CoreError> {
        if k > 30 {
            return Err(CoreError::InvalidRiceParam);
        }
        let u = zigzag_encode(val);
        let q = u >> (k as u32);
        let r = if k == 0 {
            0u32
        } else {
            proof! {
                assert(1u8 <= k && k <= 30u8 ==> (1u32 << (k as u32)) >= 1u32) by (bit_vector);
            }
            u & ((1u32 << (k as u32)) - 1)
        };
        proof! {
            lemma_rice_split_join(u, k);
        }
        self.write_unary_unsigned(q);
        if k > 0 {
            self.write_bits(r, k as u32)?;
        } else {
            proof! {
                assert(uint_to_bits(0u64, 0nat) =~= Seq::empty());
            }
        }
        Ok(())
    }

    /// Pure read-only validation of a single Rice/Rice2 partition slice and its encoding.
    #[cfg_attr(verus_only, verus_spec(res =>
        ensures
            !(offset <= residuals@.len() && residuals@.len() - offset >= count)
                ==> res == Err::<(), CoreError>(CoreError::OutOfBounds),
            (offset <= residuals@.len() && residuals@.len() - offset >= count) ==> (
                res.is_ok() <==> rice_partition_enc_valid(
                    method,
                    enc,
                    residuals@.subrange(offset as int, (offset + count) as int),
                )
            ),
    ))]
    fn validate_rice_partition_at(
        method: RiceCodingMethod,
        enc: RicePartitionEncoding,
        residuals: &[i32],
        offset: usize,
        count: usize,
    ) -> Result<(), CoreError> {
        if offset > residuals.len() || residuals.len() - offset < count {
            return Err(CoreError::OutOfBounds);
        }
        let end = offset + count;
        let _res_len = residuals.len();
        let escape = method.escape_param();
        match enc {
            RicePartitionEncoding::Rice(k) => {
                if k >= escape {
                    return Err(CoreError::InvalidRiceParam);
                }
                Ok(())
            }
            RicePartitionEncoding::Escaped(raw_bits) => {
                if raw_bits > 31 {
                    return Err(CoreError::InvalidRiceParam);
                }
                if raw_bits == 0 {
                    let mut idx: usize = offset;
                    #[cfg_attr(verus_only, verus_spec(
                        invariant
                            enc == RicePartitionEncoding::Escaped(0u8),
                            offset <= idx && idx <= end,
                            end == offset + count,
                            _res_len == residuals@.len(),
                            end <= _res_len,
                            forall|j: int| 0 <= j < idx - offset ==> #[trigger] residuals@[offset + j] == 0i32,
                        decreases end - idx,
                    ))]
                    while idx < end {
                        if residuals[idx] != 0 {
                            proof! {
                                let c: int = (idx - offset) as int;
                                let sub = residuals@.subrange(offset as int, end as int);
                                assert(0 <= c < sub.len());
                                assert(sub[c] == residuals@[idx as int]);
                                assert(sub[c] != 0i32);
                            }
                            return Err(CoreError::OutOfBounds);
                        }
                        idx += 1;
                    }
                    proof! {
                        let sub = residuals@.subrange(offset as int, (offset + count) as int);
                        assert forall|j: int| 0 <= j < sub.len() implies sub[j] == 0i32 by {
                            assert(sub[j] == residuals@[offset + j]);
                        };
                    }
                    Ok(())
                } else {
                    let mut idx: usize = offset;
                    proof! {
                        let rbm1: u32 = (raw_bits - 1) as u32;
                        assert(1u8 <= raw_bits && raw_bits <= 31u8 && rbm1 == ((raw_bits - 1) as u32)
                            ==> (1i32 << rbm1) > 0i32) by (bit_vector);
                    }
                    let half: i32 = 1i32 << ((raw_bits - 1) as u32);
                    #[cfg_attr(verus_only, verus_spec(
                        invariant
                            enc == RicePartitionEncoding::Escaped(raw_bits),
                            1 <= raw_bits && raw_bits <= 31,
                            half == (1i32 << ((raw_bits - 1) as u32)),
                            half > 0i32,
                            offset <= idx && idx <= end,
                            end == offset + count,
                            _res_len == residuals@.len(),
                            end <= _res_len,
                            forall|j: int| 0 <= j < idx - offset ==> signed_i32_fits(#[trigger] residuals@[offset + j], raw_bits as nat),
                        decreases end - idx,
                    ))]
                    while idx < end {
                        let v = residuals[idx];
                        if v < -half || v > half - 1 {
                            proof! {
                                let c: int = (idx - offset) as int;
                                let sub = residuals@.subrange(offset as int, end as int);
                                assert(0 <= c < sub.len());
                                assert(sub[c] == v);
                                assert(!signed_i32_fits(v, raw_bits as nat));
                            }
                            return Err(CoreError::OutOfBounds);
                        }
                        idx += 1;
                    }
                    proof! {
                        let sub = residuals@.subrange(offset as int, (offset + count) as int);
                        assert forall|j: int| 0 <= j < sub.len() implies signed_i32_fits(sub[j], raw_bits as nat) by {
                            assert(sub[j] == residuals@[offset + j]);
                        };
                    }
                    Ok(())
                }
            }
        }
    }

    /// Emits a pre-validated Rice/Rice2 partition from `residuals[offset..offset + count]`.
    #[cfg_attr(verus_only, verus_spec(
        requires
            old(self).wf(),
            offset <= residuals@.len(),
            residuals@.len() - offset >= count,
            rice_partition_enc_valid(method, enc, residuals@.subrange(offset as int, (offset + count) as int)),
        ensures
            final(self).wf(),
            final(self).bits_spec() =~= old(self).bits_spec()
                + rice_partition_bits(method, enc, residuals@.subrange(offset as int, (offset + count) as int)),
    ))]
    fn write_rice_partition_at_validated(
        &mut self,
        method: RiceCodingMethod,
        enc: RicePartitionEncoding,
        residuals: &[i32],
        offset: usize,
        count: usize,
    ) {
        if offset > residuals.len() || residuals.len() - offset < count {
            return;
        }
        let end = offset + count;
        let _res_len = residuals.len();
        let param_bits = method.param_bits();
        let escape = method.escape_param();

        match enc {
            RicePartitionEncoding::Rice(k) => {
                proof! {
                    assert(k < escape && ((escape == 15u8 && param_bits == 4u32)
                        || (escape == 31u8 && param_bits == 5u32))
                        ==> ((k as u32) >> param_bits) == 0u32) by (bit_vector);
                }
                let _ = self.write_bits(k as u32, param_bits);
                let mut idx: usize = offset;
                #[cfg_attr(verus_only, verus_spec(
                    invariant
                        self.wf(),
                        enc == RicePartitionEncoding::Rice(k),
                        k < escape,
                        k <= 30u8,
                        offset <= idx && idx <= end,
                        end == offset + count,
                        _res_len == residuals@.len(),
                        end <= _res_len,
                        self.bits_spec() =~= old(self).bits_spec()
                            + rice_partition_bits(method, enc, residuals@.subrange(offset as int, idx as int)),
                    decreases end - idx,
                ))]
                while idx < end {
                    let v = residuals[idx];
                    let _ = self.write_rice_signed(v, k);
                    proof! {
                        let sub_prev = residuals@.subrange(offset as int, idx as int);
                        let sub_next = residuals@.subrange(offset as int, (idx + 1) as int);
                        assert(sub_next.len() == idx - offset + 1);
                        assert(sub_next.drop_last() =~= sub_prev);
                        assert(sub_next.last() == v);
                        assert(rice_samples_bits(enc, sub_next) =~= rice_samples_bits(enc, sub_prev) + rice_symbol_bits(v, k));
                        assert(rice_partition_bits(method, enc, sub_next)
                            =~= rice_partition_bits(method, enc, sub_prev) + rice_symbol_bits(v, k));
                    }
                    idx += 1;
                }
            }
            RicePartitionEncoding::Escaped(raw_bits) => {
                if raw_bits == 0 {
                    proof! {
                        assert(((escape == 15u8 && param_bits == 4u32)
                            || (escape == 31u8 && param_bits == 5u32))
                            ==> ((escape as u32) >> param_bits) == 0u32) by (bit_vector);
                        assert((0u32 >> 5u32) == 0u32) by (bit_vector);
                    }
                    let _ = self.write_bits(escape as u32, param_bits);
                    let _ = self.write_bits(0, 5);
                    proof! {
                        lemma_rice_escaped0_empty(residuals@.subrange(offset as int, (offset + count) as int));
                    }
                } else {
                    proof! {
                        assert(((escape == 15u8 && param_bits == 4u32)
                            || (escape == 31u8 && param_bits == 5u32))
                            ==> ((escape as u32) >> param_bits) == 0u32) by (bit_vector);
                        let rb32: u32 = raw_bits as u32;
                        assert(rb32 <= 31u32 ==> (rb32 >> 5u32) == 0u32) by (bit_vector);
                        let sub = residuals@.subrange(offset as int, (offset + count) as int);
                        assert forall|j: int| offset <= j < end implies signed_i32_fits(#[trigger] residuals@[j], raw_bits as nat) by {
                            assert(sub[j - offset as int] == residuals@[j]);
                        };
                    }
                    let _ = self.write_bits(escape as u32, param_bits);
                    let _ = self.write_bits(raw_bits as u32, 5);
                    let mut idx: usize = offset;
                    #[cfg_attr(verus_only, verus_spec(
                        invariant
                            self.wf(),
                            enc == RicePartitionEncoding::Escaped(raw_bits),
                            1 <= raw_bits && raw_bits <= 31,
                            offset <= idx && idx <= end,
                            end == offset + count,
                            _res_len == residuals@.len(),
                            end <= _res_len,
                            forall|j: int| offset <= j < end ==> signed_i32_fits(#[trigger] residuals@[j], raw_bits as nat),
                            self.bits_spec() =~= old(self).bits_spec()
                                + rice_partition_bits(method, enc, residuals@.subrange(offset as int, idx as int)),
                        decreases end - idx,
                    ))]
                    while idx < end {
                        let v = residuals[idx];
                        let _ = self.write_signed_bits(v, raw_bits as u32);
                        proof! {
                            let sub_prev = residuals@.subrange(offset as int, idx as int);
                            let sub_next = residuals@.subrange(offset as int, (idx + 1) as int);
                            let sym = uint_to_bits(signed_i32_to_u32(v, raw_bits as nat) as u64, raw_bits as nat);
                            assert(sub_next.len() == idx - offset + 1);
                            assert(sub_next.drop_last() =~= sub_prev);
                            assert(sub_next.last() == v);
                            assert(rice_samples_bits(enc, sub_next) =~= rice_samples_bits(enc, sub_prev) + sym);
                            assert(rice_partition_bits(method, enc, sub_next)
                                =~= rice_partition_bits(method, enc, sub_prev) + sym);
                        }
                        idx += 1;
                    }
                }
            }
        }
    }

    /// Writes one Rice/Rice2 partition from `residuals[offset..offset + count]`.
    /// Atomic on error (`final(self).bits_spec() =~= old(self).bits_spec()` on `Err`).
    #[cfg_attr(verus_only, verus_spec(res =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            res.is_err() ==> final(self).bits_spec() =~= old(self).bits_spec(),
            !(offset <= residuals@.len() && residuals@.len() - offset >= count)
                ==> res == Err::<(), CoreError>(CoreError::OutOfBounds),
            (offset <= residuals@.len()
                && residuals@.len() - offset >= count
                && rice_partition_enc_valid(method, enc, residuals@.subrange(offset as int, (offset + count) as int)))
                ==> (
                    res.is_ok()
                    && final(self).bits_spec() =~= old(self).bits_spec()
                        + rice_partition_bits(method, enc, residuals@.subrange(offset as int, (offset + count) as int))
                ),
    ))]
    pub fn write_rice_partition_at(
        &mut self,
        method: RiceCodingMethod,
        enc: RicePartitionEncoding,
        residuals: &[i32],
        offset: usize,
        count: usize,
    ) -> Result<(), CoreError> {
        Self::validate_rice_partition_at(method, enc, residuals, offset, count)?;
        self.write_rice_partition_at_validated(method, enc, residuals, offset, count);
        Ok(())
    }

    /// Writes one Rice/Rice2 partition from `residuals`.
    /// Atomic on error (`final(self).bits_spec() =~= old(self).bits_spec()` on `Err`).
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(self).wf(),
        ensures
            final(self).wf(),
            res.is_err() ==> final(self).bits_spec() =~= old(self).bits_spec(),
            rice_partition_enc_valid(method, enc, residuals@) ==> (
                res.is_ok()
                && final(self).bits_spec() =~= old(self).bits_spec()
                    + rice_partition_bits(method, enc, residuals@)
            ),
    ))]
    #[inline]
    pub fn write_rice_partition(
        &mut self,
        method: RiceCodingMethod,
        enc: RicePartitionEncoding,
        residuals: &[i32],
    ) -> Result<(), CoreError> {
        let len = residuals.len();
        proof! {
            assert(residuals@.subrange(0, len as int) =~= residuals@);
        }
        self.write_rice_partition_at(method, enc, residuals, 0, len)
    }

    /// Writes a complete Partitioned Rice / Rice2 residual block.
    /// Pre-validates all block geometry and partition encodings before emitting any bits so
    /// every `Err` leaves `self` untouched (`final(self).bits_spec() =~= old(self).bits_spec()`).
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(self).wf(),
        ensures
            final(self).wf(),
            res.is_err() ==> final(self).bits_spec() =~= old(self).bits_spec(),
            res.is_ok() <==> rice_partitions_valid(
                info.method,
                info.partitions@,
                blocksize as nat,
                predictor_order as nat,
                info.partition_order as nat,
                residuals@,
            ),
            rice_partitions_valid(
                info.method,
                info.partitions@,
                blocksize as nat,
                predictor_order as nat,
                info.partition_order as nat,
                residuals@,
            ) ==> (
                res.is_ok()
                && final(self).bits_spec() =~= old(self).bits_spec()
                    + rice_block_bits(*info, blocksize as nat, predictor_order as nat, residuals@)
            ),
    ))]
    pub fn write_rice_block(
        &mut self,
        info: &PartitionedRiceInfo,
        blocksize: usize,
        predictor_order: usize,
        residuals: &[i32],
    ) -> Result<(), CoreError> {
        if blocksize == 0
            || predictor_order > blocksize
            || residuals.len() != blocksize - predictor_order
            || info.partition_order > 15
        {
            return Err(CoreError::PartitionError);
        }
        let num_partitions: usize = 1usize << (info.partition_order as usize);
        proof! {
            lemma_u64_shl1_is_pow2(info.partition_order as u32);
            lemma_pow2_positive(info.partition_order as nat);
            assert(num_partitions as nat == pow2(info.partition_order as nat)) by {
                let po: u64 = info.partition_order as u64;
                assert(po <= 15u64 ==> (1usize << (po as usize)) as u64 == (1u64 << po)) by (bit_vector);
            };
        }
        if info.partitions.len() != num_partitions || blocksize % num_partitions != 0 {
            return Err(CoreError::PartitionError);
        }
        let partition_samples = blocksize / num_partitions;
        if partition_samples < predictor_order {
            return Err(CoreError::PartitionError);
        }

        proof! {
            lemma_partition_offsets(blocksize as nat, predictor_order as nat, info.partition_order as nat);
        }

        // Pre-validate every partition before mutating `self` (guarantees full atomicity on Err).
        let mut v_offset: usize = 0;
        let mut vp: usize = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant
                self.wf(),
                self.bits_spec() =~= old(self).bits_spec(),
                info.partition_order <= 15,
                num_partitions as nat == pow2(info.partition_order as nat),
                num_partitions * partition_samples == blocksize,
                partition_samples as nat == (blocksize as nat) / pow2(info.partition_order as nat),
                partition_samples >= predictor_order,
                predictor_order <= blocksize,
                residuals@.len() == blocksize - predictor_order,
                info.partitions@.len() == num_partitions,
                vp <= num_partitions,
                v_offset as int == if vp == 0 { 0int } else { (vp as int) * (partition_samples as int) - (predictor_order as int) },
                v_offset <= residuals@.len(),
                forall|q: int| 0 <= q < vp ==> {
                    let start: int = if q == 0 { 0int } else { q * (partition_samples as int) - (predictor_order as int) };
                    let cnt: int = if q == 0 { (partition_samples - predictor_order) as int } else { partition_samples as int };
                    rice_partition_enc_valid(
                        info.method,
                        #[trigger] info.partitions@[q],
                        residuals@.subrange(start, start + cnt),
                    )
                },
            decreases num_partitions - vp,
        ))]
        while vp < num_partitions {
            let count = if vp == 0 {
                partition_samples - predictor_order
            } else {
                partition_samples
            };
            proof! {
                assert(v_offset + count <= residuals@.len()
                    && (v_offset + count) as int == ((vp + 1) as int) * (partition_samples as int) - (predictor_order as int))
                by (nonlinear_arith)
                    requires
                        vp < num_partitions,
                        num_partitions * partition_samples == blocksize,
                        partition_samples >= predictor_order,
                        residuals@.len() == blocksize - predictor_order,
                        v_offset as int == if vp == 0 { 0int } else { (vp as int) * (partition_samples as int) - (predictor_order as int) },
                        count as int == if vp == 0 { (partition_samples as int) - (predictor_order as int) } else { partition_samples as int };
            }
            let enc = info.partitions[vp];
            Self::validate_rice_partition_at(info.method, enc, residuals, v_offset, count)?;
            v_offset += count;
            vp += 1;
        }

        let mc = info.method.code();
        proof! {
            let po32: u32 = info.partition_order as u32;
            assert(mc <= 1u32 ==> (mc >> 2u32) == 0u32) by (bit_vector);
            assert(po32 <= 15u32 ==> (po32 >> 4u32) == 0u32) by (bit_vector);
            assert(rice_partitions_valid(
                info.method,
                info.partitions@,
                blocksize as nat,
                predictor_order as nat,
                info.partition_order as nat,
                residuals@,
            ));
        }

        let _ = self.write_bits(mc, 2);
        let _ = self.write_bits(info.partition_order as u32, 4);

        let mut offset: usize = 0;
        let mut p: usize = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant
                self.wf(),
                info.partition_order <= 15,
                num_partitions as nat == pow2(info.partition_order as nat),
                num_partitions * partition_samples == blocksize,
                partition_samples as nat == (blocksize as nat) / pow2(info.partition_order as nat),
                partition_samples >= predictor_order,
                predictor_order <= blocksize,
                residuals@.len() == blocksize - predictor_order,
                info.partitions@.len() == num_partitions,
                rice_partitions_valid(
                    info.method,
                    info.partitions@,
                    blocksize as nat,
                    predictor_order as nat,
                    info.partition_order as nat,
                    residuals@,
                ),
                p <= num_partitions,
                offset as int == if p == 0 { 0int } else { (p as int) * (partition_samples as int) - (predictor_order as int) },
                offset <= residuals@.len(),
                self.bits_spec() =~= old(self).bits_spec()
                    + uint_to_bits(match info.method { RiceCodingMethod::Rice => 0u64, RiceCodingMethod::Rice2 => 1u64 }, 2nat)
                    + uint_to_bits(info.partition_order as u64, 4nat)
                    + rice_block_partitions_bits(
                        info.method,
                        info.partitions@,
                        partition_samples as nat,
                        predictor_order as nat,
                        residuals@,
                        p as nat,
                    ),
            decreases num_partitions - p,
        ))]
        while p < num_partitions {
            let count = if p == 0 {
                partition_samples - predictor_order
            } else {
                partition_samples
            };
            proof! {
                assert(offset + count <= residuals@.len()
                    && (offset + count) as int == ((p + 1) as int) * (partition_samples as int) - (predictor_order as int))
                by (nonlinear_arith)
                    requires
                        p < num_partitions,
                        num_partitions * partition_samples == blocksize,
                        partition_samples >= predictor_order,
                        residuals@.len() == blocksize - predictor_order,
                        offset as int == if p == 0 { 0int } else { (p as int) * (partition_samples as int) - (predictor_order as int) },
                        count as int == if p == 0 { (partition_samples as int) - (predictor_order as int) } else { partition_samples as int };
            }
            let enc = info.partitions[p];
            proof! {
                assert(rice_partition_enc_valid(info.method, info.partitions@[p as int], residuals@.subrange(offset as int, (offset + count) as int)));
            }
            self.write_rice_partition_at_validated(info.method, enc, residuals, offset, count);
            proof! {
                assert(rice_block_partitions_bits(
                    info.method,
                    info.partitions@,
                    partition_samples as nat,
                    predictor_order as nat,
                    residuals@,
                    (p + 1) as nat,
                ) =~= rice_block_partitions_bits(
                    info.method,
                    info.partitions@,
                    partition_samples as nat,
                    predictor_order as nat,
                    residuals@,
                    p as nat,
                ) + rice_partition_bits(info.method, enc, residuals@.subrange(offset as int, (offset + count) as int)));
            }
            offset += count;
            p += 1;
        }
        Ok(())
    }
}

verus! {

// =========================================================================
// Supporting Lemmas for BitWriter Accumulator & Rice/Rice2 Block Bijection
// =========================================================================

pub proof fn lemma_byte_eq_from_bits(a: u8, b: u8)
    requires
        byte_bits_prefix(a, 8nat) =~= byte_bits_prefix(b, 8nat),
    ensures
        a == b,
{
    lemma_byte_bits_prefix_eq_uint(a);
    lemma_byte_bits_prefix_eq_uint(b);
    assert(((a as u64) >> 8u64) == 0u64) by (bit_vector);
    assert(((b as u64) >> 8u64) == 0u64) by (bit_vector);
    lemma_uint_to_bits_roundtrip(a as u64, 8nat);
    lemma_uint_to_bits_roundtrip(b as u64, 8nat);
}

pub proof fn lemma_bytes_to_bits_injective(a: Seq<u8>, b: Seq<u8>)
    requires
        bytes_to_bits(a) =~= bytes_to_bits(b),
    ensures
        a =~= b,
{
    assert(bytes_to_bits(a).len() == bytes_to_bits(b).len());
    assert(a.len() == b.len());
    assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
        assert(byte_bits_prefix(a[i], 8nat) =~= byte_bits_prefix(b[i], 8nat)) by {
            assert forall|j: int| 0 <= j < 8 implies byte_bit(a[i], j) == byte_bit(b[i], j) by {
                let pos = i * 8 + j;
                assert(pos / 8 == i);
                assert(pos % 8 == j);
                assert(bytes_to_bits(a)[pos] == bytes_to_bits(b)[pos]);
            };
        };
        lemma_byte_eq_from_bits(a[i], b[i]);
    };
}

pub proof fn lemma_bytes_to_bits_subrange(bs: Seq<u8>, lo: int, hi: int)
    requires
        0 <= lo <= hi <= bs.len(),
    ensures
        bytes_to_bits(bs).subrange(lo * 8, hi * 8) =~= bytes_to_bits(bs.subrange(lo, hi)),
{
    let lhs = bytes_to_bits(bs).subrange(lo * 8, hi * 8);
    let rhs = bytes_to_bits(bs.subrange(lo, hi));
    assert(lhs.len() == rhs.len());
    assert forall|k: int| 0 <= k < lhs.len() implies lhs[k] == rhs[k] by {
        let pos = lo * 8 + k;
        assert(pos / 8 == lo + k / 8);
        assert(pos % 8 == k % 8);
        assert(bs[lo + k / 8] == bs.subrange(lo, hi)[k / 8]);
    };
}

pub proof fn lemma_bitreader_wf_facts(br: BitReader<'_>)
    requires
        br.wf(),
    ensures
        br.total_bits_spec() == br.data_spec().len() * 8,
        br.bit_pos_spec() <= br.total_bits_spec(),
        br.remaining_bits_spec() =~= bytes_to_bits(br.data_spec()).subrange(
            br.bit_pos_spec() as int,
            br.total_bits_spec() as int,
        ),
        br.is_aligned_spec() <==> (br.bit_pos_spec() % 8 == 0),
        br.is_aligned_spec() ==> br.bit_pos_spec() == br.byte_pos_spec() * 8,
{
    assert(br.bit_pos_spec() == br.byte_pos * 8 + br.bit_offset as int);
}

pub proof fn lemma_bitwriter_wf_facts(bw: BitWriter)
    requires
        bw.wf(),
    ensures
        bw.is_aligned_spec() <==> (bw.bits_spec().len() % 8 == 0),
        bw.is_aligned_spec() ==> (
            bytes_to_bits(bw.bytes_spec()) =~= bw.bits_spec()
            && bw.bytes_spec().len() * 8 == bw.bits_spec().len()
        ),
        bw.pad_bits_spec() == if bw.bits_spec().len() % 8 == 0 {
            0nat
        } else {
            (8 - (bw.bits_spec().len() % 8)) as nat
        },
{
    assert(bw.bits_spec().len() == bw.buf@.len() * 8 + bw.accum_bits as nat);
    if bw.accum_bits == 0 {
        assert(byte_bits_prefix(bw.accum, 0nat) =~= Seq::empty());
        assert(bytes_to_bits(bw.buf@) + Seq::<bool>::empty() =~= bytes_to_bits(bw.buf@));
    }
}

proof fn lemma_bitwriter_aligned_iff(w: BitWriter)
    requires
        w.wf(),
    ensures
        w.is_aligned_spec() <==> (w.bits_spec().len() % 8 == 0),
{
    assert(w.bits_spec().len() == w.buf@.len() * 8 + w.accum_bits as nat);
}

proof fn lemma_accum_or_chunk(
    old_accum: u8,
    old_ab: u8,
    val: u64,
    n: u32,
    rem: u32,
    take: u32,
    chunk: u8,
    shift_left: u8,
    new_accum: u8,
)
    requires
        old_ab < 8,
        old_ab == 0 ==> old_accum == 0u8,
        old_ab > 0 ==> (old_accum & (((1u8 << ((8 - old_ab) as u8)) - 1) as u8)) == 0u8,
        n <= 64,
        1 <= rem && rem <= n,
        1 <= take && take <= 8 - old_ab,
        take <= rem,
        chunk == (((val >> ((rem - take) as u64)) & (((1u64 << (take as u64)) - 1) as u64)) as u8),
        shift_left == ((8 - (old_ab as u32) - take) as u8),
        new_accum == (old_accum | (chunk << shift_left)),
    ensures
        ({
            let new_ab: u8 = (old_ab as u32 + take) as u8;
            (new_ab < 8 ==> (new_accum & (((1u8 << ((8 - new_ab) as u8)) - 1) as u8)) == 0u8)
                && byte_bits_prefix(new_accum, new_ab as nat)
                    =~= byte_bits_prefix(old_accum, old_ab as nat)
                        + uint_to_bits(val, n as nat).subrange((n - rem) as int, (n - rem + take) as int)
        }),
{
    let new_ab: u8 = (old_ab as u32 + take) as u8;
    let t8: u8 = take as u8;
    let t64: u64 = take as u64;
    let sv: u64 = (rem - take) as u64;
    if new_ab < 8 {
        let low_old: u8 = (8 - old_ab) as u8;
        let low_new: u8 = (8 - new_ab) as u8;
        assert(
            old_ab < 8u8 && 1u8 <= t8 && t8 <= 8u8 && t8 <= sub(8u8, old_ab)
            && add(old_ab, t8) == new_ab && new_ab < 8u8
            && low_old == sub(8u8, old_ab) && low_new == sub(8u8, new_ab)
            && shift_left == low_new
            && (old_ab == 0u8 ==> old_accum == 0u8)
            && (old_ab > 0u8 ==> (old_accum & sub(1u8 << low_old, 1u8)) == 0u8)
            && new_accum == (old_accum | (chunk << shift_left))
            ==> (new_accum & sub(1u8 << low_new, 1u8)) == 0u8
        ) by (bit_vector);
    }

    let lhs = byte_bits_prefix(new_accum, new_ab as nat);
    let rhs = byte_bits_prefix(old_accum, old_ab as nat)
        + uint_to_bits(val, n as nat).subrange((n - rem) as int, (n - rem + take) as int);
    assert(lhs.len() == rhs.len());
    assert forall|i: int| 0 <= i < new_ab as int implies lhs[i] == rhs[i]
    by {
        let iu: u8 = i as u8;
        let low_old: u8 = (8 - old_ab) as u8;
        if i < old_ab as int {
            assert(
                old_ab < 8u8 && 1u8 <= t8 && t8 <= 8u8 && t8 <= sub(8u8, old_ab) && iu < old_ab
                && shift_left == sub(sub(8u8, old_ab), t8)
                && t64 == (t8 as u64) && sv < 64u64
                && chunk == (((val >> sv) & sub(1u64 << t64, 1u64)) as u8)
                && new_accum == (old_accum | (chunk << shift_left))
                ==> (((new_accum >> sub(7u8, iu)) & 1u8) != 0u8) == (((old_accum >> sub(7u8, iu)) & 1u8) != 0u8)
            ) by (bit_vector);
        } else {
            let d: u8 = (i - old_ab as int) as u8;
            let bit_idx_val: u64 = ((rem - 1) as int - (d as int)) as u64;
            assert(
                old_ab < 8u8 && 1u8 <= t8 && t8 <= 8u8 && t8 <= sub(8u8, old_ab)
                && d < t8 && iu == add(old_ab, d)
                && low_old == sub(8u8, old_ab)
                && (old_ab == 0u8 ==> old_accum == 0u8)
                && (old_ab > 0u8 ==> (old_accum & sub(1u8 << low_old, 1u8)) == 0u8)
                && shift_left == sub(sub(8u8, old_ab), t8)
                && t64 == (t8 as u64)
                && sv < 64u64 && bit_idx_val < 64u64 && bit_idx_val == add(sv, sub(sub(t64, 1u64), d as u64))
                && chunk == (((val >> sv) & sub(1u64 << t64, 1u64)) as u8)
                && new_accum == (old_accum | (chunk << shift_left))
                ==> (((new_accum >> sub(7u8, iu)) & 1u8) != 0u8) == (((val >> bit_idx_val) & 1u64) != 0u8 as u64)
            ) by (bit_vector);
        }
    };
}

pub open spec fn rice_samples_bits_tail(
    enc: RicePartitionEncoding,
    residuals: Seq<i32>,
    start: nat,
) -> Seq<bool>
    decreases residuals.len() - start,
{
    if start >= residuals.len() {
        Seq::empty()
    } else {
        let first_bits = match enc {
            RicePartitionEncoding::Rice(k) => rice_symbol_bits(residuals[start as int], k),
            RicePartitionEncoding::Escaped(raw_bits) => {
                if raw_bits == 0u8 {
                    Seq::empty()
                } else {
                    uint_to_bits(signed_i32_to_u32(residuals[start as int], raw_bits as nat) as u64, raw_bits as nat)
                }
            }
        };
        first_bits + rice_samples_bits_tail(enc, residuals, start + 1)
    }
}

proof fn lemma_rice_samples_bits_eq_tail(enc: RicePartitionEncoding, residuals: Seq<i32>)
    ensures
        rice_samples_bits(enc, residuals) =~= rice_samples_bits_tail(enc, residuals, 0nat),
{
    lemma_rice_samples_prefix_tail(enc, residuals, 0nat);
}

proof fn lemma_rice_samples_prefix_tail(enc: RicePartitionEncoding, residuals: Seq<i32>, k: nat)
    requires
        k <= residuals.len(),
    ensures
        rice_samples_bits(enc, residuals)
            =~= rice_samples_bits(enc, residuals.subrange(0, k as int))
                + rice_samples_bits_tail(enc, residuals, k),
    decreases residuals.len() - k,
{
    if k == residuals.len() {
        assert(residuals.subrange(0, k as int) =~= residuals);
        assert(rice_samples_bits_tail(enc, residuals, k) =~= Seq::empty());
    } else {
        lemma_rice_samples_prefix_tail(enc, residuals, k + 1);
        let sub_k = residuals.subrange(0, k as int);
        let sub_kp1 = residuals.subrange(0, (k + 1) as int);
        assert(sub_kp1.drop_last() =~= sub_k);
        assert(sub_kp1.last() == residuals[k as int]);
    }
}

proof fn lemma_rice_tail_unfold(enc: RicePartitionEncoding, residuals: Seq<i32>, i: nat)
    requires
        i < residuals.len(),
    ensures
        rice_samples_bits_tail(enc, residuals, i)
            =~= (match enc {
                RicePartitionEncoding::Rice(k) => rice_symbol_bits(residuals[i as int], k),
                RicePartitionEncoding::Escaped(raw_bits) => {
                    if raw_bits == 0u8 {
                        Seq::empty()
                    } else {
                        uint_to_bits(signed_i32_to_u32(residuals[i as int], raw_bits as nat) as u64, raw_bits as nat)
                    }
                }
            }) + rice_samples_bits_tail(enc, residuals, i + 1),
{
}

proof fn lemma_rice_escaped0_empty(residuals: Seq<i32>)
    ensures
        rice_samples_bits(RicePartitionEncoding::Escaped(0u8), residuals) =~= Seq::empty(),
    decreases residuals.len(),
{
    if residuals.len() > 0 {
        lemma_rice_escaped0_empty(residuals.drop_last());
    }
}

proof fn lemma_rice_partition_hdr_match(
    method: RiceCodingMethod,
    enc: RicePartitionEncoding,
    expected: Seq<i32>,
    suffix: Seq<bool>,
    param: u8,
    raw_bits_opt: Option<u8>,
)
    requires
        rice_partition_enc_valid(method, enc, expected),
        ({
            let pbits: nat = match method { RiceCodingMethod::Rice => 4nat, RiceCodingMethod::Rice2 => 5nat };
            let esc: u8 = match method { RiceCodingMethod::Rice => 15u8, RiceCodingMethod::Rice2 => 31u8 };
            let full = rice_partition_bits(method, enc, expected) + suffix;
            full.len() >= pbits
                && param as nat == bits_to_nat(full.subrange(0, pbits as int))
                && match raw_bits_opt {
                    None => param < esc,
                    Some(rb) => param == esc && full.len() >= pbits + 5
                        && rb as nat == bits_to_nat(full.skip(pbits as int).subrange(0, 5)),
                }
        }),
    ensures
        ({
            let pbits: nat = match method { RiceCodingMethod::Rice => 4nat, RiceCodingMethod::Rice2 => 5nat };
            let full = rice_partition_bits(method, enc, expected) + suffix;
            match raw_bits_opt {
                None => enc == RicePartitionEncoding::Rice(param)
                    && full.skip(pbits as int) =~= rice_samples_bits_tail(enc, expected, 0nat) + suffix,
                Some(rb) => enc == RicePartitionEncoding::Escaped(rb)
                    && full.skip((pbits + 5) as int) =~= rice_samples_bits_tail(enc, expected, 0nat) + suffix,
            }
        }),
{
    let pbits: nat = match method { RiceCodingMethod::Rice => 4nat, RiceCodingMethod::Rice2 => 5nat };
    let esc: u8 = match method { RiceCodingMethod::Rice => 15u8, RiceCodingMethod::Rice2 => 31u8 };
    let full = rice_partition_bits(method, enc, expected) + suffix;
    lemma_rice_samples_bits_eq_tail(enc, expected);
    match enc {
        RicePartitionEncoding::Rice(k) => {
            let k64: u64 = k as u64;
            let pb64: u64 = pbits as u64;
            assert(k < esc && ((pb64 == 4u64 && esc == 15u8) || (pb64 == 5u64 && esc == 31u8))
                && k64 == (k as u64) ==> (k64 >> pb64) == 0u64) by (bit_vector);
            assert(full.subrange(0, pbits as int) =~= uint_to_bits(k as u64, pbits));
            lemma_uint_to_bits_roundtrip(k as u64, pbits);
            assert(param == k);
            assert(full.skip(pbits as int) =~= rice_samples_bits(enc, expected) + suffix);
        }
        RicePartitionEncoding::Escaped(rb) => {
            let e64: u64 = esc as u64;
            let pb64: u64 = pbits as u64;
            assert(((pb64 == 4u64 && e64 == 15u64) || (pb64 == 5u64 && e64 == 31u64))
                ==> (e64 >> pb64) == 0u64) by (bit_vector);
            assert(full.subrange(0, pbits as int) =~= uint_to_bits(esc as u64, pbits));
            lemma_uint_to_bits_roundtrip(esc as u64, pbits);
            assert(param == esc);
            let rb64: u64 = rb as u64;
            assert(rb <= 31u8 && rb64 == (rb as u64) ==> (rb64 >> 5u64) == 0u64) by (bit_vector);
            assert(full.skip(pbits as int).subrange(0, 5) =~= uint_to_bits(rb as u64, 5nat));
            lemma_uint_to_bits_roundtrip(rb as u64, 5nat);
            assert(full.skip((pbits + 5) as int) =~= rice_samples_bits(enc, expected) + suffix);
        }
    }
}

pub open spec fn rice_block_partitions_tail(
    method: RiceCodingMethod,
    partitions: Seq<RicePartitionEncoding>,
    part_samples: nat,
    predictor_order: nat,
    residuals: Seq<i32>,
    p_start: nat,
) -> Seq<bool>
    decreases partitions.len() - p_start,
{
    if p_start >= partitions.len() {
        Seq::empty()
    } else {
        let p: int = p_start as int;
        let start: int = if p == 0 { 0int } else { p * (part_samples as int) - (predictor_order as int) };
        let count: int = if p == 0 { (part_samples - predictor_order) as int } else { part_samples as int };
        rice_partition_bits(method, partitions[p], residuals.subrange(start, start + count))
            + rice_block_partitions_tail(method, partitions, part_samples, predictor_order, residuals, p_start + 1)
    }
}

proof fn lemma_rice_block_prefix_tail(
    method: RiceCodingMethod,
    partitions: Seq<RicePartitionEncoding>,
    part_samples: nat,
    predictor_order: nat,
    residuals: Seq<i32>,
    k: nat,
)
    requires
        k <= partitions.len(),
    ensures
        rice_block_partitions_bits(method, partitions, part_samples, predictor_order, residuals, partitions.len())
            =~= rice_block_partitions_bits(method, partitions, part_samples, predictor_order, residuals, k)
                + rice_block_partitions_tail(method, partitions, part_samples, predictor_order, residuals, k),
    decreases partitions.len() - k,
{
    if k == partitions.len() {
        assert(rice_block_partitions_tail(method, partitions, part_samples, predictor_order, residuals, k) =~= Seq::empty());
    } else {
        lemma_rice_block_prefix_tail(method, partitions, part_samples, predictor_order, residuals, k + 1);
    }
}

proof fn lemma_rice_block_tail_unfold(
    method: RiceCodingMethod,
    partitions: Seq<RicePartitionEncoding>,
    part_samples: nat,
    predictor_order: nat,
    residuals: Seq<i32>,
    p: nat,
)
    requires
        p < partitions.len(),
    ensures
        ({
            let start: int = if p == 0 { 0int } else { (p as int) * (part_samples as int) - (predictor_order as int) };
            let count: int = if p == 0 { (part_samples - predictor_order) as int } else { part_samples as int };
            rice_block_partitions_tail(method, partitions, part_samples, predictor_order, residuals, p)
                =~= rice_partition_bits(method, partitions[p as int], residuals.subrange(start, start + count))
                    + rice_block_partitions_tail(method, partitions, part_samples, predictor_order, residuals, p + 1)
        }),
{
}

proof fn lemma_rice_block_hdr_match(
    info: PartitionedRiceInfo,
    blocksize: nat,
    predictor_order: nat,
    expected: Seq<i32>,
    suffix: Seq<bool>,
    method_code: u32,
    partition_order: u8,
)
    requires
        rice_partitions_valid(info.method, info.partitions@, blocksize, predictor_order, info.partition_order as nat, expected),
        ({
            let full = rice_block_bits(info, blocksize, predictor_order, expected) + suffix;
            full.len() >= 6
                && method_code as nat == bits_to_nat(full.subrange(0, 2))
                && partition_order as nat == bits_to_nat(full.skip(2).subrange(0, 4))
        }),
    ensures
        ({
            let full = rice_block_bits(info, blocksize, predictor_order, expected) + suffix;
            let num_parts = pow2(info.partition_order as nat);
            let part_samples = blocksize / num_parts;
            method_code == (match info.method { RiceCodingMethod::Rice => 0u32, RiceCodingMethod::Rice2 => 1u32 })
                && partition_order == info.partition_order
                && full.skip(6)
                    =~= rice_block_partitions_tail(info.method, info.partitions@, part_samples, predictor_order, expected, 0nat) + suffix
        }),
{
    let full = rice_block_bits(info, blocksize, predictor_order, expected) + suffix;
    let mcode: u64 = match info.method { RiceCodingMethod::Rice => 0u64, RiceCodingMethod::Rice2 => 1u64 };
    let po64: u64 = info.partition_order as u64;
    assert(mcode <= 1u64 ==> (mcode >> 2u64) == 0u64) by (bit_vector);
    assert(po64 <= 15u64 ==> (po64 >> 4u64) == 0u64) by (bit_vector);
    assert(full.subrange(0, 2) =~= uint_to_bits(mcode, 2nat));
    lemma_uint_to_bits_roundtrip(mcode, 2nat);
    assert(full.skip(2).subrange(0, 4) =~= uint_to_bits(po64, 4nat));
    lemma_uint_to_bits_roundtrip(po64, 4nat);
    let num_parts = pow2(info.partition_order as nat);
    let part_samples = blocksize / num_parts;
    lemma_rice_block_prefix_tail(info.method, info.partitions@, part_samples, predictor_order, expected, 0nat);
    assert(full.skip(6)
        =~= rice_block_partitions_bits(info.method, info.partitions@, part_samples, predictor_order, expected, num_parts) + suffix);
}

} // verus!

#[cfg(test)]
mod tests {
    use alloc::vec;
    use alloc::vec::Vec;

    use crate::CoreError;
    use super::{
        BitReader, BitWriter, PartitionedRiceInfo, RiceCodingMethod, RicePartitionEncoding,
    };

    #[test]
    fn test_unsigned_and_signed_bits_all_alignments() {
        for pad in 0..8u32 {
            let mut bw = BitWriter::new();
            bw.write_bits(0, pad).unwrap();
            bw.write_bits(0, 0).unwrap();
            bw.write_bits(1, 1).unwrap();
            bw.write_bits(0x5A, 7).unwrap();
            bw.write_bits(0xABCD, 16).unwrap();
            bw.write_bits(0xDEAD_BEEF, 32).unwrap();
            bw.write_bits_u64(0x0123_4567_89AB_CDEF, 64).unwrap();
            bw.write_signed_bits(0, 1).unwrap();
            bw.write_signed_bits(-1, 1).unwrap();
            bw.write_signed_bits(-128, 8).unwrap();
            bw.write_signed_bits(127, 8).unwrap();
            bw.write_signed_bits(i32::MIN, 32).unwrap();
            bw.write_signed_bits(i32::MAX, 32).unwrap();
            bw.write_signed_bits_i64(-(1i64 << 32), 33).unwrap();
            bw.write_signed_bits_i64((1i64 << 32) - 1, 33).unwrap();
            bw.write_signed_bits_i64(i64::MIN, 64).unwrap();
            bw.write_signed_bits_i64(i64::MAX, 64).unwrap();
            let bytes = bw.into_bytes();

            let mut br = BitReader::new(&bytes);
            assert_eq!(br.read_bits(pad).unwrap(), 0);
            assert_eq!(br.read_bits(0).unwrap(), 0);
            assert_eq!(br.read_bits(1).unwrap(), 1);
            assert_eq!(br.read_bits(7).unwrap(), 0x5A);
            assert_eq!(br.read_bits(16).unwrap(), 0xABCD);
            assert_eq!(br.read_bits(32).unwrap(), 0xDEAD_BEEF);
            assert_eq!(br.read_bits_u64(64).unwrap(), 0x0123_4567_89AB_CDEF);
            assert_eq!(br.read_signed_bits(1).unwrap(), 0);
            assert_eq!(br.read_signed_bits(1).unwrap(), -1);
            assert_eq!(br.read_signed_bits(8).unwrap(), -128);
            assert_eq!(br.read_signed_bits(8).unwrap(), 127);
            assert_eq!(br.read_signed_bits(32).unwrap(), i32::MIN);
            assert_eq!(br.read_signed_bits(32).unwrap(), i32::MAX);
            assert_eq!(br.read_signed_bits_i64(33).unwrap(), -(1i64 << 32));
            assert_eq!(br.read_signed_bits_i64(33).unwrap(), (1i64 << 32) - 1);
            assert_eq!(br.read_signed_bits_i64(64).unwrap(), i64::MIN);
            assert_eq!(br.read_signed_bits_i64(64).unwrap(), i64::MAX);
            br.align_to_byte_zero_checked().unwrap();
            assert_eq!(br.bits_remaining(), 0);
            assert_eq!(br.read_bits(0).unwrap(), 0);
            assert_eq!(br.read_bits(1), Err(CoreError::UnexpectedEof));
        }
    }

    #[test]
    fn test_bounds_and_eof_atomicity() {
        let mut bw = BitWriter::new();
        assert_eq!(bw.write_bits(0, 33), Err(CoreError::OutOfBounds));
        assert_eq!(bw.write_bits_u64(0, 65), Err(CoreError::OutOfBounds));
        assert_eq!(bw.write_bits(0b100, 2), Err(CoreError::OutOfBounds));
        assert_eq!(bw.write_signed_bits(0, 0), Err(CoreError::OutOfBounds));
        assert_eq!(bw.write_signed_bits(1, 1), Err(CoreError::OutOfBounds));
        assert_eq!(bw.write_signed_bits(-2, 1), Err(CoreError::OutOfBounds));
        assert_eq!(bw.write_signed_bits_i64(1i64 << 32, 33), Err(CoreError::OutOfBounds));

        let data = [0xABu8, 0xCD];
        let mut br = BitReader::new(&data);
        assert_eq!(br.read_bits(5).unwrap(), 0x15);
        let pos_before = br.bit_position();
        assert_eq!(br.read_bits(12), Err(CoreError::UnexpectedEof));
        assert_eq!(br.bit_position(), pos_before);
        assert_eq!(br.read_bits(33), Err(CoreError::OutOfBounds));
        assert_eq!(br.read_signed_bits(0), Err(CoreError::OutOfBounds));
        assert_eq!(br.read_signed_bits(33), Err(CoreError::OutOfBounds));
        assert_eq!(br.read_signed_bits_i64(0), Err(CoreError::OutOfBounds));
        assert_eq!(br.read_signed_bits_i64(65), Err(CoreError::OutOfBounds));
    }

    #[test]
    fn test_align_to_byte_zero_checked() {
        for bit_off in 1..8u32 {
            // All-zero trailing bits succeed
            let ok_buf = [0xFFu8 << (8 - bit_off)];
            let mut br = BitReader::new(&ok_buf);
            let _ = br.read_bits(bit_off).unwrap();
            assert_eq!(br.align_to_byte_zero_checked(), Ok(()));
            assert!(br.is_byte_aligned());

            // Any single non-zero trailing bit fails atomically with InvalidSync
            for bad_bit in 0..(8 - bit_off) {
                let bad_buf = [1u8 << bad_bit];
                let mut br2 = BitReader::new(&bad_buf);
                let _ = br2.read_bits(bit_off).unwrap();
                let pos = br2.bit_position();
                assert_eq!(br2.align_to_byte_zero_checked(), Err(CoreError::InvalidSync));
                assert_eq!(br2.bit_position(), pos);
            }
        }
    }

    #[test]
    fn test_unary_coding_and_bounds() {
        for pad in 0..8u32 {
            let mut bw = BitWriter::new();
            bw.write_bits(0, pad).unwrap();
            let vals = [0u32, 1, 2, 7, 8, 9, 15, 16, 31, 32, 64, 257];
            for &v in &vals {
                bw.write_unary_unsigned(v);
            }
            let bytes = bw.into_bytes();
            let mut br = BitReader::new(&bytes);
            assert_eq!(br.read_bits(pad).unwrap(), 0);
            for &v in &vals {
                assert_eq!(br.read_unary_unsigned().unwrap(), v);
            }
        }

        // Bounded overflow vs EOF boundary cases
        let mut br = BitReader::new(&[0x00]);
        assert_eq!(br.read_unary_unsigned_bounded(2), Err(CoreError::Overflow));
        assert_eq!(br.bit_position(), 0);

        let mut br2 = BitReader::new(&[0x00]);
        br2.skip_bits(6).unwrap();
        assert_eq!(br2.read_unary_unsigned_bounded(2), Err(CoreError::UnexpectedEof));
        assert_eq!(br2.bit_position(), 6);

        let mut br3 = BitReader::new(&[0x00, 0x80]);
        br3.skip_bits(6).unwrap();
        assert_eq!(br3.read_unary_unsigned_bounded(2), Ok(2));
        assert_eq!(br3.bit_position(), 9);
    }

    #[test]
    fn test_utf8_31bit_and_36bit_golden_vectors() {
        // All 12 golden vectors from src/test_libFLAC/bitwriter.c:280-447
        let u32_cases: &[(u32, &[u8])] = &[
            (0x0000_0000, &[0x00]),
            (0x0000_007F, &[0x7F]),
            (0x0000_0080, &[0xC2, 0x80]),
            (0x0000_07FF, &[0xDF, 0xBF]),
            (0x0000_0800, &[0xE0, 0xA0, 0x80]),
            (0x0000_FFFF, &[0xEF, 0xBF, 0xBF]),
            (0x0001_0000, &[0xF0, 0x90, 0x80, 0x80]),
            (0x001F_FFFF, &[0xF7, 0xBF, 0xBF, 0xBF]),
            (0x0020_0000, &[0xF8, 0x88, 0x80, 0x80, 0x80]),
            (0x03FF_FFFF, &[0xFB, 0xBF, 0xBF, 0xBF, 0xBF]),
            (0x0400_0000, &[0xFC, 0x84, 0x80, 0x80, 0x80, 0x80]),
            (0x7FFF_FFFF, &[0xFD, 0xBF, 0xBF, 0xBF, 0xBF, 0xBF]),
        ];
        for &(val, expected) in u32_cases {
            let mut bw = BitWriter::new();
            bw.write_utf8_u32(val).unwrap();
            let bytes = bw.into_bytes();
            assert_eq!(bytes.as_slice(), expected, "utf8_u32({val:#x})");
            let mut br = BitReader::new(&bytes);
            assert_eq!(br.read_utf8_u32().unwrap(), val);
            assert_eq!(br.bits_remaining(), 0);
        }

        // All 14 golden vectors from src/test_libFLAC/bitwriter.c:448-650
        let u64_cases: &[(u64, &[u8])] = &[
            (0x0000_0000_0000, &[0x00]),
            (0x0000_0000_007F, &[0x7F]),
            (0x0000_0000_0080, &[0xC2, 0x80]),
            (0x0000_0000_07FF, &[0xDF, 0xBF]),
            (0x0000_0000_0800, &[0xE0, 0xA0, 0x80]),
            (0x0000_0000_FFFF, &[0xEF, 0xBF, 0xBF]),
            (0x0000_0001_0000, &[0xF0, 0x90, 0x80, 0x80]),
            (0x0000_001F_FFFF, &[0xF7, 0xBF, 0xBF, 0xBF]),
            (0x0000_0020_0000, &[0xF8, 0x88, 0x80, 0x80, 0x80]),
            (0x0000_03FF_FFFF, &[0xFB, 0xBF, 0xBF, 0xBF, 0xBF]),
            (0x0000_0400_0000, &[0xFC, 0x84, 0x80, 0x80, 0x80, 0x80]),
            (0x0000_7FFF_FFFF, &[0xFD, 0xBF, 0xBF, 0xBF, 0xBF, 0xBF]),
            (0x0000_8000_0000, &[0xFE, 0x82, 0x80, 0x80, 0x80, 0x80, 0x80]),
            (0x000F_FFFF_FFFF, &[0xFE, 0xBF, 0xBF, 0xBF, 0xBF, 0xBF, 0xBF]),
        ];
        for &(val, expected) in u64_cases {
            let mut bw = BitWriter::new();
            bw.write_utf8_u64(val).unwrap();
            let bytes = bw.into_bytes();
            assert_eq!(bytes.as_slice(), expected, "utf8_u64({val:#x})");
            let mut br = BitReader::new(&bytes);
            assert_eq!(br.read_utf8_u64().unwrap(), val);
            assert_eq!(br.bits_remaining(), 0);
        }

        // Overflow writes
        let mut bw = BitWriter::new();
        assert_eq!(bw.write_utf8_u32(0x8000_0000), Err(CoreError::Overflow));
        assert_eq!(bw.write_utf8_u64(0x0010_0000_0000), Err(CoreError::Overflow));

        // Malformed lead/continuation bytes & EOF
        for bad_lead in [0x80u8, 0xBF, 0xFE, 0xFF] {
            let buf = [bad_lead, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80];
            let mut br = BitReader::new(&buf);
            assert_eq!(br.read_utf8_u32(), Err(CoreError::InvalidUtf8Number));
            assert_eq!(br.bit_position(), 0);
        }
        for bad_lead in [0x80u8, 0xBF, 0xFF] {
            let buf = [bad_lead, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80];
            let mut br = BitReader::new(&buf);
            assert_eq!(br.read_utf8_u64(), Err(CoreError::InvalidUtf8Number));
            assert_eq!(br.bit_position(), 0);
        }
        // Bad continuation byte
        let mut br = BitReader::new(&[0xC2, 0x00]);
        assert_eq!(br.read_utf8_u32(), Err(CoreError::InvalidUtf8Number));
        assert_eq!(br.bit_position(), 0);
        // Truncated multi-byte sequence
        let mut br2 = BitReader::new(&[0xE0, 0xA0]);
        assert_eq!(br2.read_utf8_u32(), Err(CoreError::UnexpectedEof));
        assert_eq!(br2.bit_position(), 0);
        // Permissive overlong decode matching bitreader.c
        let mut br3 = BitReader::new(&[0xC0, 0x80]);
        assert_eq!(br3.read_utf8_u32(), Ok(0));
    }

    #[test]
    fn test_rice_and_rice2_roundtrip_edge_cases() {
        // Normal Rice (k=0..=14) & Rice2 (k=0..=30) including i32::MAX, i32::MIN+1, i32::MIN
        let mut bw = BitWriter::new();
        let samples = [0i32, -1, 1, -2, 2, -100, 100, 32767, -32768];
        for k in 0..=14u8 {
            for &s in &samples {
                bw.write_rice_signed(s, k).unwrap();
            }
        }
        // Test i32::MIN and i32::MAX at k=25..=30 (fast, bounded unary)
        for k in 25..=30u8 {
            bw.write_rice_signed(i32::MIN, k).unwrap();
            bw.write_rice_signed(i32::MAX, k).unwrap();
            bw.write_rice_signed(i32::MIN + 1, k).unwrap();
        }
        let bytes = bw.into_bytes();
        let mut br = BitReader::new(&bytes);
        for k in 0..=14u8 {
            for &s in &samples {
                assert_eq!(br.read_rice_signed(k).unwrap(), s);
            }
        }
        for k in 25..=30u8 {
            assert_eq!(br.read_rice_signed(k).unwrap(), i32::MIN);
            assert_eq!(br.read_rice_signed(k).unwrap(), i32::MAX);
            assert_eq!(br.read_rice_signed(k).unwrap(), i32::MIN + 1);
        }

        // Full Partitioned Rice2 block with EMPTY PARTITION 0 (partition_samples == predictor_order),
        // Escaped(0), Escaped(1), Escaped(31), and normal Rice2 partitions!
        let blocksize = 16usize;
        let predictor_order = 4usize;
        let info = PartitionedRiceInfo {
            method: RiceCodingMethod::Rice2,
            partition_order: 2, // 4 partitions of 4 samples; partition 0 has 4 - 4 = 0 samples!
            partitions: vec![
                RicePartitionEncoding::Escaped(7), // empty partition 0 still writes/reads header!
                RicePartitionEncoding::Escaped(0), // all zeros, 0 sample bits
                RicePartitionEncoding::Escaped(31), // raw 31-bit signed
                RicePartitionEncoding::Rice(20),   // Rice2 k=20
            ],
        };
        let residuals: Vec<i32> = vec![
            0, 0, 0, 0,
            -(1i32 << 30), (1i32 << 30) - 1, -1, 0,
            i32::MIN, i32::MAX, -123456, 654321,
        ];
        let mut bw2 = BitWriter::new();
        bw2.write_rice_block(&info, blocksize, predictor_order, &residuals).unwrap();
        let bytes2 = bw2.into_bytes();

        let mut br2 = BitReader::new(&bytes2);
        let mut decoded = vec![-999i32; blocksize - predictor_order];
        let decoded_info = br2.read_rice_block(blocksize, predictor_order, &mut decoded).unwrap();
        assert_eq!(decoded_info, info);
        assert_eq!(decoded, residuals);
        br2.align_to_byte_zero_checked().unwrap();
    }

    #[test]
    fn test_rice_adversarial_rejections() {
        // Reserved method codes 2 and 3
        for bad_method in [2u32, 3u32] {
            let mut bw = BitWriter::new();
            bw.write_bits(bad_method, 2).unwrap();
            bw.write_bits(0, 4).unwrap();
            let bytes = bw.into_bytes();
            let mut br = BitReader::new(&bytes);
            let mut out = [0i32; 16];
            assert_eq!(br.read_rice_block(16, 0, &mut out), Err(CoreError::ReservedField));
        }

        // Partition error: blocksize not divisible by (1 << order) or partition_samples < predictor_order
        let mut bw = BitWriter::new();
        bw.write_bits(0, 2).unwrap();
        bw.write_bits(2, 4).unwrap(); // 4 partitions
        let bytes = bw.into_bytes();
        let mut br = BitReader::new(&bytes);
        let mut out = [0i32; 10];
        assert_eq!(br.read_rice_block(10, 0, &mut out), Err(CoreError::PartitionError));

        let mut br2 = BitReader::new(&bytes);
        let mut out2 = [0i32; 11];
        assert_eq!(br2.read_rice_block(16, 5, &mut out2), Err(CoreError::PartitionError));

        // Unary overflow guard: k=30 => max_q = u32::MAX >> 30 = 3; feed 8 zero bits -> Err(Overflow)
        let mut br3 = BitReader::new(&[0x00, 0xFF]);
        assert_eq!(br3.read_rice_signed(30), Err(CoreError::Overflow));
        assert_eq!(br3.bit_position(), 0);
    }

    #[test]
    fn test_rice_partition_at_oob_returns_err_without_panic_or_mutation() {
        // read_rice_partition_at OOB: (len=2, offset=1, count=5) and (len=2, offset=usize::MAX, count=2)
        let mut br = BitReader::new(&[0x00, 0xFF, 0xFF, 0xFF]);
        let mut out = [77i32; 2];
        assert_eq!(
            br.read_rice_partition_at(RiceCodingMethod::Rice, &mut out, 1, 5),
            Err(CoreError::OutOfBounds)
        );
        assert_eq!(br.bit_position(), 0);
        assert_eq!(out, [77i32; 2]);

        assert_eq!(
            br.read_rice_partition_at(RiceCodingMethod::Rice, &mut out, usize::MAX, 2),
            Err(CoreError::OutOfBounds)
        );
        assert_eq!(br.bit_position(), 0);
        assert_eq!(out, [77i32; 2]);

        assert_eq!(
            br.read_rice_partition_at(RiceCodingMethod::Rice, &mut out, 3, 0),
            Err(CoreError::OutOfBounds)
        );
        assert_eq!(br.bit_position(), 0);
        assert_eq!(out, [77i32; 2]);

        // write_rice_partition_at OOB: (len=2, offset=1, count=5) and (len=2, offset=usize::MAX, count=2)
        let mut bw = BitWriter::new();
        bw.write_bits(0b101, 3).unwrap();
        let residuals = [0i32; 2];
        assert_eq!(
            bw.write_rice_partition_at(
                RiceCodingMethod::Rice,
                RicePartitionEncoding::Rice(2),
                &residuals,
                1,
                5,
            ),
            Err(CoreError::OutOfBounds)
        );
        assert_eq!(bw.bit_len(), 3);

        assert_eq!(
            bw.write_rice_partition_at(
                RiceCodingMethod::Rice,
                RicePartitionEncoding::Rice(2),
                &residuals,
                usize::MAX,
                2,
            ),
            Err(CoreError::OutOfBounds)
        );
        assert_eq!(bw.bit_len(), 3);

        assert_eq!(
            bw.write_rice_partition_at(
                RiceCodingMethod::Rice,
                RicePartitionEncoding::Rice(2),
                &residuals,
                3,
                0,
            ),
            Err(CoreError::OutOfBounds)
        );
        assert_eq!(bw.bit_len(), 3);
    }

    #[test]
    fn test_rice_block_and_partition_full_atomic_rollback_on_err() {
        // 1. read_rice_block with reserved method 2 (and 3): cursor stays at starting offset
        for bad_method in [2u32, 3u32] {
            let mut bw = BitWriter::new();
            bw.write_bits(0b101, 3).unwrap();
            bw.write_bits(bad_method, 2).unwrap();
            bw.write_bits(0, 4).unwrap();
            let bytes = bw.into_bytes();
            let mut br = BitReader::new(&bytes);
            assert_eq!(br.read_bits(3).unwrap(), 0b101);
            let mut out = [0i32; 16];
            assert_eq!(br.read_rice_block(16, 0, &mut out), Err(CoreError::ReservedField));
            assert_eq!(br.bit_position(), 3);
        }

        // 2. read_rice_block with invalid partition_order=2 for blocksize=10: cursor stays at 0
        {
            let mut bw = BitWriter::new();
            bw.write_bits(0, 2).unwrap();
            bw.write_bits(2, 4).unwrap();
            let bytes = bw.into_bytes();
            let mut br = BitReader::new(&bytes);
            let mut out = [0i32; 10];
            assert_eq!(br.read_rice_block(10, 0, &mut out), Err(CoreError::PartitionError));
            assert_eq!(br.bit_position(), 0);
        }

        // 3. read_rice_partition on &[0xF0] (escape 15 + only 4 bits): cursor stays at 0
        {
            let mut br = BitReader::new(&[0xF0]);
            let mut out = [0i32; 4];
            assert_eq!(
                br.read_rice_partition(RiceCodingMethod::Rice, &mut out),
                Err(CoreError::UnexpectedEof)
            );
            assert_eq!(br.bit_position(), 0);
        }

        // 3b. read_rice_block truncated in partition 1 after valid partition 0: cursor stays at 0
        {
            let mut bw = BitWriter::new();
            bw.write_bits(0, 2).unwrap(); // Rice
            bw.write_bits(1, 4).unwrap(); // order 1 => 2 partitions of 4 samples
            bw.write_rice_partition(RiceCodingMethod::Rice, RicePartitionEncoding::Escaped(0), &[0, 0, 0, 0]).unwrap();
            bw.write_bits(15, 4).unwrap(); // escape in partition 1
            bw.write_bits(8, 5).unwrap(); // 8-bit raw samples (needs 32 bits), then truncated after 1 byte!
            bw.write_bits(0, 8).unwrap();
            let bytes = bw.into_bytes();
            let mut br = BitReader::new(&bytes);
            let mut out = [0i32; 8];
            assert_eq!(br.read_rice_block(8, 0, &mut out), Err(CoreError::UnexpectedEof));
            assert_eq!(br.bit_position(), 0);
        }

        // 4. write_rice_block with valid partition 0 and invalid partition 1: writer stays untouched!
        {
            let mut bw = BitWriter::new();
            let info = PartitionedRiceInfo {
                method: RiceCodingMethod::Rice,
                partition_order: 1,
                partitions: vec![
                    RicePartitionEncoding::Rice(2),
                    RicePartitionEncoding::Rice(15), // invalid for Rice (escape == 15)
                ],
            };
            let residuals = [0i32; 8];
            assert_eq!(
                bw.write_rice_block(&info, 8, 0, &residuals),
                Err(CoreError::InvalidRiceParam)
            );
            assert_eq!(bw.bit_len(), 0);

            // Also with pre-existing bits in BitWriter and out-of-range escaped residual in partition 1
            bw.write_bits(0b11010, 5).unwrap();
            let info2 = PartitionedRiceInfo {
                method: RiceCodingMethod::Rice,
                partition_order: 1,
                partitions: vec![
                    RicePartitionEncoding::Rice(2),
                    RicePartitionEncoding::Escaped(4), // fits [-8, 7]
                ],
            };
            let bad_residuals = [0, 1, -1, 2, 0, 0, 8, 0]; // 8 does not fit in 4-bit signed
            assert_eq!(
                bw.write_rice_block(&info2, 8, 0, &bad_residuals),
                Err(CoreError::OutOfBounds)
            );
            assert_eq!(bw.bit_len(), 5);
            let bytes = bw.into_bytes();
            let mut br = BitReader::new(&bytes);
            assert_eq!(br.read_bits(5).unwrap(), 0b11010);
        }
    }
}

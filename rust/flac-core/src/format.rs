//! RFC 9639 / `include/FLAC/format.h` constants, metadata block codecs (all 7 types + `Unknown`),
//! `SeekTable` sorting & legality, `VorbisComment`/`CueSheet`/`Picture` validation & CDDB ID,
//! `FrameHeader`/`FrameFooter`/`Subframe` framing, and Streamable Subset predicates (F07–F13, F18, Q1).
//!
//! Pure safe `#![no_std]` + `alloc` Rust with 0-gap Verus machine-checked proofs:
//! - `SeekTable::sort` termination, `is_legal` invariant, canonical placeholders, and sample preservation.
//! - Streamable Subset self-containment & soundness theorems linked directly to `FrameHeader::encode`.

#![allow(clippy::manual_range_contains)]

use alloc::vec;
use alloc::vec::Vec;

use crate::CoreError;
use crate::bitstream::{
    BitReader, BitWriter, PartitionedRiceInfo, RiceCodingMethod, RicePartitionEncoding,
};
use crate::channels::{
    decode_stereo_i32, decode_stereo_i64, encode_stereo_i32, encode_stereo_i64,
    unapply_wasted_bits_i32, unapply_wasted_bits_i32_to_i64, unapply_wasted_bits_i64,
};
use crate::checksum::{crc8, crc16};
use crate::predictors::{
    fixed_compute_residual_i32, fixed_compute_residual_i64, fixed_restore_signal_i32,
    fixed_restore_signal_i64, lpc_compute_residual_i64, lpc_compute_residual_simd,
    lpc_restore_signal_i32, lpc_restore_signal_i64,
};

/// Single canonical `ChannelAssignment` enum (defined in [`crate::channels`], re-exported here).
pub use crate::channels::ChannelAssignment;

#[cfg(verus_only)]
use vstd::prelude::*;
#[cfg(verus_only)]
#[allow(unused_imports)]
use crate::bitmath::{lemma_pow2_positive, lemma_u64_shl1_is_pow2, pow2};
#[cfg(verus_only)]
#[allow(unused_imports)]
use crate::bitstream::{
    bits_to_nat, byte_bits_prefix, bytes_to_bits, lemma_bitreader_wf_facts,
    lemma_bitwriter_wf_facts, lemma_byte_bits_prefix_eq_uint, lemma_byte_eq_from_bits,
    lemma_bytes_to_bits_concat, lemma_bytes_to_bits_injective, lemma_bytes_to_bits_push,
    lemma_bytes_to_bits_single, lemma_bytes_to_bits_subrange, lemma_signed_i32_roundtrip,
    lemma_signed_i64_roundtrip, lemma_uint_to_bits_roundtrip, rice_block_bits,
    rice_block_partitions_bits, rice_partition_bits, rice_partition_enc_valid,
    rice_partitions_valid, signed_i32_fits, signed_i32_to_u32, signed_i64_fits, signed_i64_to_u64,
    u32_to_signed_i32, u64_to_signed_i64, uint_to_bits, unary_bits, utf8_u32_spec, utf8_u64_spec,
};
#[cfg(verus_only)]
#[allow(unused_imports)]
use crate::channels::{
    has_wasted_bits_i32, has_wasted_bits_i64, lemma_stereo_encode_decode_int,
    lemma_stereo_i32_roundtrip, lemma_stereo_i64_roundtrip, lemma_stereo_range_4_to_32,
    lemma_wasted_bits_i32_roundtrip, lemma_wasted_bits_i32_to_i64_roundtrip,
    lemma_wasted_bits_i64_roundtrip, stereo_decode_spec, stereo_encode_spec, stereo_i64_in_range,
};
#[cfg(verus_only)]
#[allow(unused_imports)]
use crate::checksum::{crc8_seq_spec, crc16_seq_spec};
#[cfg(verus_only)]
#[allow(unused_imports)]
use crate::predictors::{
    FIXED_I64_LIMIT, LPC_I64_MAX, LPC_I64_MIN, QLP_COEFF_MAX, QLP_COEFF_MIN, fixed_pred_spec,
    lemma_fixed_compute_restore_live_i32, lemma_fixed_compute_restore_live_i64,
    lemma_fixed_roundtrip_i32, lemma_fixed_roundtrip_i64, lemma_lpc_compute_restore_live_i32,
    lemma_lpc_compute_restore_live_i64, lemma_lpc_roundtrip_i32, lemma_lpc_roundtrip_i64,
    lpc_pred_spec, seq_i32_to_int, seq_i64_to_int,
};
#[cfg(not(verus_only))]
#[allow(unused_imports)]
use crate::{proof, proof_decl, proof_with, verus};

// =========================================================================
// RFC 9639 & `include/FLAC/format.h` Constants
// =========================================================================

pub const FLAC_VERSION_STRING: &str = "1.5.0";
pub const FLAC_VENDOR_STRING: &str = "reference libFLAC 1.5.0 20250211";

#[cfg_attr(verus_only, verus_verify)]
pub const STREAM_SYNC_STRING: [u8; 4] = *b"fLaC";
#[cfg_attr(verus_only, verus_verify)]
pub const STREAM_SYNC: u32 = 0x664C_6143;
#[cfg_attr(verus_only, verus_verify)]
pub const STREAM_SYNC_LEN: u32 = 32;
#[cfg_attr(verus_only, verus_verify)]
pub const STREAM_SYNC_LENGTH: usize = 4;

#[cfg_attr(verus_only, verus_verify)]
pub const MAX_METADATA_TYPE_CODE: u8 = 126;
#[cfg_attr(verus_only, verus_verify)]
pub const METADATA_HEADER_LENGTH: usize = 4;
#[cfg_attr(verus_only, verus_verify)]
pub const MAX_METADATA_BLOCK_LENGTH: u32 = 0x00FF_FFFF;

#[cfg_attr(verus_only, verus_verify)]
pub const MIN_BLOCK_SIZE: u32 = 16;
#[cfg_attr(verus_only, verus_verify)]
pub const MAX_BLOCK_SIZE: u32 = 65_535;
#[cfg_attr(verus_only, verus_verify)]
pub const SUBSET_MAX_BLOCK_SIZE_48000HZ: u32 = 4_608;
#[cfg_attr(verus_only, verus_verify)]
pub const SUBSET_MAX_BLOCK_SIZE: u32 = 16_384;

#[cfg_attr(verus_only, verus_verify)]
pub const MAX_CHANNELS: u8 = 8;
#[cfg_attr(verus_only, verus_verify)]
pub const MIN_BITS_PER_SAMPLE: u8 = 4;
#[cfg_attr(verus_only, verus_verify)]
pub const MAX_BITS_PER_SAMPLE: u8 = 32;
#[cfg_attr(verus_only, verus_verify)]
pub const REFERENCE_CODEC_MAX_BITS_PER_SAMPLE: u8 = 32;

#[cfg_attr(verus_only, verus_verify)]
pub const MAX_SAMPLE_RATE: u32 = 1_048_575;
#[cfg_attr(verus_only, verus_verify)]
pub const SUBSET_MAX_SAMPLE_RATE_EXCLUSIVE: u32 = 655_360;

#[cfg_attr(verus_only, verus_verify)]
pub const MAX_LPC_ORDER: u8 = 32;
#[cfg_attr(verus_only, verus_verify)]
pub const SUBSET_MAX_LPC_ORDER_48000HZ: u8 = 12;
#[cfg_attr(verus_only, verus_verify)]
pub const MIN_QLP_COEFF_PRECISION: u8 = 5;
#[cfg_attr(verus_only, verus_verify)]
pub const MAX_QLP_COEFF_PRECISION: u8 = 15;

#[cfg_attr(verus_only, verus_verify)]
pub const MAX_FIXED_ORDER: u8 = 4;
#[cfg_attr(verus_only, verus_verify)]
pub const MAX_RICE_PARTITION_ORDER: u8 = 15;
#[cfg_attr(verus_only, verus_verify)]
pub const SUBSET_MAX_RICE_PARTITION_ORDER: u8 = 8;

#[cfg_attr(verus_only, verus_verify)]
pub const STREAMINFO_LENGTH: usize = 34;
#[cfg_attr(verus_only, verus_verify)]
pub const SEEKPOINT_LENGTH: usize = 18;
#[cfg_attr(verus_only, verus_verify)]
pub const SEEKPOINT_PLACEHOLDER: u64 = u64::MAX;
#[cfg_attr(verus_only, verus_verify)]
pub const MAX_SEEKTABLE_POINTS: usize = 932_067;

#[cfg_attr(verus_only, verus_verify)]
pub const VORBIS_COMMENT_MAX_DECODER_COMMENTS: u32 = 100_000;

#[cfg_attr(verus_only, verus_verify)]
pub const FRAME_HEADER_SYNC: u32 = 0x3FFE;

#[cfg_attr(verus_only, verus_verify)]
pub const SUBFRAME_TYPE_CONSTANT_BYTE_ALIGNED_MASK: u8 = 0x00;
#[cfg_attr(verus_only, verus_verify)]
pub const SUBFRAME_TYPE_VERBATIM_BYTE_ALIGNED_MASK: u8 = 0x02;
#[cfg_attr(verus_only, verus_verify)]
pub const SUBFRAME_TYPE_FIXED_BYTE_ALIGNED_MASK: u8 = 0x10;
#[cfg_attr(verus_only, verus_verify)]
pub const SUBFRAME_TYPE_LPC_BYTE_ALIGNED_MASK: u8 = 0x40;

// =========================================================================
// Stream Sync (`"fLaC"`) & Metadata Block Header (F07)
// =========================================================================

/// Writes the 4-byte `"fLaC"` stream sync marker (`0x664C6143`).
#[cfg_attr(verus_only, verus_spec(
    requires old(bw).wf() && old(bw).is_aligned_spec(),
    ensures final(bw).wf(),
))]
pub fn write_stream_sync(bw: &mut BitWriter) {
    bw.write_bytes(&STREAM_SYNC_STRING);
}

/// Reads and verifies the 4-byte `"fLaC"` stream sync marker. Atomic on error.
#[cfg_attr(verus_only, verus_spec(res =>
    requires old(br).wf(),
    ensures
        final(br).wf(),
        final(br).data_spec() =~= old(br).data_spec(),
        res.is_err() ==> *final(br) == *old(br),
))]
pub fn read_stream_sync(br: &mut BitReader<'_>) -> Result<(), CoreError> {
    let saved = *br;
    let mut buf = [0u8; 4];
    match br.read_bytes(&mut buf) {
        Ok(()) => {}
        Err(e) => {
            *br = saved;
            return Err(e);
        }
    }
    if buf[0] != b'f' || buf[1] != b'L' || buf[2] != b'a' || buf[3] != b'C' {
        *br = saved;
        return Err(CoreError::InvalidSync);
    }
    Ok(())
}

/// FLAC metadata block type code (`0..=126`; `127` is forbidden by RFC 9639).
#[cfg_attr(verus_only, verus_verify)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MetadataBlockType {
    StreamInfo,
    Padding,
    Application,
    SeekTable,
    VorbisComment,
    CueSheet,
    Picture,
    Unknown(u8),
}

#[cfg_attr(verus_only, verus_verify)]
impl MetadataBlockType {
    /// Returns the 7-bit wire code (`0..=126`, or raw byte for invalid `Unknown`).
    #[cfg_attr(verus_only, verus_spec(c =>
        ensures
            match self {
                MetadataBlockType::StreamInfo => c == 0u8,
                MetadataBlockType::Padding => c == 1u8,
                MetadataBlockType::Application => c == 2u8,
                MetadataBlockType::SeekTable => c == 3u8,
                MetadataBlockType::VorbisComment => c == 4u8,
                MetadataBlockType::CueSheet => c == 5u8,
                MetadataBlockType::Picture => c == 6u8,
                MetadataBlockType::Unknown(v) => c == v,
            },
    ))]
    #[inline(always)]
    pub const fn code(self) -> u8 {
        match self {
            Self::StreamInfo => 0,
            Self::Padding => 1,
            Self::Application => 2,
            Self::SeekTable => 3,
            Self::VorbisComment => 4,
            Self::CueSheet => 5,
            Self::Picture => 6,
            Self::Unknown(v) => v,
        }
    }

    /// Parses a 7-bit metadata block type code (`0..=126`); rejects `>= 127` with `BadMetadata`.
    #[cfg_attr(verus_only, verus_spec(res =>
        ensures
            code > MAX_METADATA_TYPE_CODE ==> res == Err::<MetadataBlockType, CoreError>(CoreError::BadMetadata),
            code <= MAX_METADATA_TYPE_CODE ==> (res.is_ok() && res.unwrap().code_spec() == code),
    ))]
    #[inline(always)]
    pub const fn from_code(code: u8) -> Result<Self, CoreError> {
        match code {
            0 => Ok(Self::StreamInfo),
            1 => Ok(Self::Padding),
            2 => Ok(Self::Application),
            3 => Ok(Self::SeekTable),
            4 => Ok(Self::VorbisComment),
            5 => Ok(Self::CueSheet),
            6 => Ok(Self::Picture),
            7..=126 => Ok(Self::Unknown(code)),
            _ => Err(CoreError::BadMetadata),
        }
    }
}

verus! {

impl MetadataBlockType {
    pub open spec fn code_spec(self) -> u8 {
        match self {
            MetadataBlockType::StreamInfo => 0u8,
            MetadataBlockType::Padding => 1u8,
            MetadataBlockType::Application => 2u8,
            MetadataBlockType::SeekTable => 3u8,
            MetadataBlockType::VorbisComment => 4u8,
            MetadataBlockType::CueSheet => 5u8,
            MetadataBlockType::Picture => 6u8,
            MetadataBlockType::Unknown(v) => v,
        }
    }
}

} // verus!

/// 4-byte big-endian metadata block header (`1b is_last | 7b type | 24b length`).
#[cfg_attr(verus_only, verus_verify)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MetadataBlockHeader {
    pub is_last: bool,
    pub block_type: MetadataBlockType,
    pub length: u32,
}

#[cfg_attr(verus_only, verus_verify)]
impl MetadataBlockHeader {
    /// Encodes a 4-byte metadata block header (rejects `type > 126`, `length > 2^24 - 1`, or unaligned writer).
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(bw).wf(),
        ensures
            final(bw).wf(),
            res.is_ok() ==> (self.block_type.code_spec() <= MAX_METADATA_TYPE_CODE && self.length <= MAX_METADATA_BLOCK_LENGTH),
    ))]
    pub fn encode(&self, bw: &mut BitWriter) -> Result<(), CoreError> {
        if !bw.is_byte_aligned() {
            return Err(CoreError::InvalidFormat("metadata header writer not byte-aligned"));
        }
        let code = self.block_type.code();
        if code > MAX_METADATA_TYPE_CODE || self.length > MAX_METADATA_BLOCK_LENGTH {
            return Err(CoreError::BadMetadata);
        }
        let b0 = (if self.is_last { 0x80u8 } else { 0u8 }) | code;
        let b1 = ((self.length >> 16) & 0xFF) as u8;
        let b2 = ((self.length >> 8) & 0xFF) as u8;
        let b3 = (self.length & 0xFF) as u8;
        bw.write_bytes(&[b0, b1, b2, b3]);
        Ok(())
    }

    /// Decodes a 4-byte metadata block header (rejects `type == 127` with `BadMetadata`). Atomic on error.
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(br).wf(),
        ensures
            final(br).wf(),
            final(br).data_spec() =~= old(br).data_spec(),
            res.is_err() ==> *final(br) == *old(br),
            res.is_ok() ==> (
                res.unwrap().block_type.code_spec() <= MAX_METADATA_TYPE_CODE
                && res.unwrap().length <= MAX_METADATA_BLOCK_LENGTH
            ),
    ))]
    pub fn decode(br: &mut BitReader<'_>) -> Result<Self, CoreError> {
        if !br.is_byte_aligned() {
            return Err(CoreError::InvalidFormat("metadata header reader not byte-aligned"));
        }
        let saved = *br;
        let mut buf = [0u8; 4];
        match br.read_bytes(&mut buf) {
            Ok(()) => {}
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        }
        let is_last = (buf[0] & 0x80) != 0;
        let raw_type = buf[0] & 0x7F;
        let block_type = match MetadataBlockType::from_code(raw_type) {
            Ok(t) => t,
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };
        let length = ((buf[1] as u32) << 16) | ((buf[2] as u32) << 8) | (buf[3] as u32);
        proof! {
            let b1 = buf[1] as u32;
            let b2 = buf[2] as u32;
            let b3 = buf[3] as u32;
            assert(b1 <= 255u32 && b2 <= 255u32 && b3 <= 255u32 ==>
                ((b1 << 16u32) | (b2 << 8u32) | b3) <= 0x00FF_FFFFu32) by (bit_vector);
        }
        Ok(Self {
            is_last,
            block_type,
            length,
        })
    }
}

// =========================================================================
// Helpers: Overflow-Free Remaining Capacity & Exact `Vec<u8>` Read
// =========================================================================

/// Overflow-free check that `br` has at least `n` whole unread bytes remaining.
#[cfg_attr(verus_only, verus_spec(ok =>
    requires br.wf(),
))]
#[inline]
fn has_remaining_bytes(br: &BitReader<'_>, n: usize) -> bool {
    let rem_bytes = br.data().len() - br.byte_position();
    if br.is_byte_aligned() {
        n <= rem_bytes
    } else {
        n < rem_bytes
    }
}

/// Overflow-free check that `br` has at least `needed_bits` unread bits remaining.
#[cfg_attr(verus_only, verus_spec(ok =>
    requires br.wf(),
    ensures
        needed_bits <= usize::MAX as u64 ==> (ok <==> br.remaining_bits_spec().len() >= needed_bits as nat),
))]
#[inline]
fn has_remaining_bits(br: &BitReader<'_>, needed_bits: u64) -> bool {
    (br.bits_remaining() as u64) >= needed_bits
}

#[cfg_attr(verus_only, verus_spec(res =>
    requires old(br).wf(),
    ensures
        final(br).wf(),
        final(br).data_spec() =~= old(br).data_spec(),
        res.is_err() ==> *final(br) == *old(br),
        res.is_ok() ==> res.unwrap()@.len() == n,
))]
fn read_exact_vec(br: &mut BitReader<'_>, n: usize) -> Result<Vec<u8>, CoreError> {
    let saved = *br;
    if br.is_byte_aligned() {
        let slice = match br.read_bytes_aligned(n) {
            Ok(s) => s,
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };
        let mut out = Vec::with_capacity(n);
        out.extend_from_slice(slice);
        Ok(out)
    } else {
        if !has_remaining_bytes(br, n) {
            *br = saved;
            return Err(CoreError::UnexpectedEof);
        }
        let mut out = Vec::with_capacity(n);
        let mut i: usize = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant
                0 <= i <= n,
                br.wf(),
                br.data_spec() =~= old(br).data_spec(),
                saved == *old(br),
                saved.wf(),
                out@.len() == i,
            decreases n - i,
        ))]
        while i < n {
            let b = match br.read_byte() {
                Ok(b) => b,
                Err(e) => {
                    *br = saved;
                    return Err(e);
                }
            };
            out.push(b);
            i += 1;
        }
        Ok(out)
    }
}

// =========================================================================
// 1. `STREAMINFO` (Type 0) & `PADDING` (Type 1) (F08)
// =========================================================================

/// FLAC `STREAMINFO` metadata block (34 bytes BE).
#[cfg_attr(verus_only, verus_verify)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StreamInfo {
    pub min_blocksize: u16,
    pub max_blocksize: u16,
    pub min_framesize: u32,
    pub max_framesize: u32,
    pub sample_rate: u32,
    pub channels: u8,
    pub bits_per_sample: u8,
    pub total_samples: u64,
    pub md5sum: [u8; 16],
}

#[cfg_attr(verus_only, verus_verify)]
impl StreamInfo {
    /// Returns `true` iff all 16 bytes of `md5sum` are zero (disables decoder MD5 verification).
    pub fn md5_is_zero(&self) -> bool {
        let mut i: usize = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant 0 <= i <= 16,
            decreases 16 - i,
        ))]
        while i < 16 {
            if self.md5sum[i] != 0 {
                return false;
            }
            i += 1;
        }
        true
    }

    /// Encodes `STREAMINFO` body (exact 34 bytes BE).
    /// Matches `stream_encoder_framing.c:102-108`: `total_samples >= 2^36` is encoded as `0`.
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(bw).wf(),
        ensures final(bw).wf(),
    ))]
    pub fn encode(&self, bw: &mut BitWriter) -> Result<(), CoreError> {
        if self.min_framesize > MAX_METADATA_BLOCK_LENGTH
            || self.max_framesize > MAX_METADATA_BLOCK_LENGTH
            || self.sample_rate > MAX_SAMPLE_RATE
            || self.channels < 1
            || self.channels > MAX_CHANNELS
            || self.bits_per_sample < 1
            || self.bits_per_sample > MAX_BITS_PER_SAMPLE
        {
            return Err(CoreError::BadMetadata);
        }
        let ts = if self.total_samples >= (1u64 << 36) {
            0u64
        } else {
            self.total_samples
        };
        bw.write_bits(self.min_blocksize as u32, 16)?;
        bw.write_bits(self.max_blocksize as u32, 16)?;
        bw.write_bits(self.min_framesize, 24)?;
        bw.write_bits(self.max_framesize, 24)?;
        bw.write_bits(self.sample_rate, 20)?;
        bw.write_bits((self.channels - 1) as u32, 3)?;
        bw.write_bits((self.bits_per_sample - 1) as u32, 5)?;
        bw.write_bits_u64(ts, 36)?;
        bw.write_bytes(&self.md5sum);
        Ok(())
    }

    /// Decodes `STREAMINFO` body given wire block `length`.
    /// Rejects `length < 34` with `BadMetadata`; skips extra bytes if `length > 34`. Atomic on error.
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(br).wf(),
        ensures
            final(br).wf(),
            final(br).data_spec() =~= old(br).data_spec(),
            res.is_err() ==> *final(br) == *old(br),
    ))]
    pub fn decode(br: &mut BitReader<'_>, length: u32) -> Result<Self, CoreError> {
        if (length as usize) < STREAMINFO_LENGTH || length > MAX_METADATA_BLOCK_LENGTH {
            return Err(CoreError::BadMetadata);
        }
        if !has_remaining_bytes(br, length as usize) {
            return Err(CoreError::UnexpectedEof);
        }
        let saved = *br;
        let min_blocksize = match br.read_bits(16) {
            Ok(v) => {
                proof! { assert((v & 0xFFFFu32) <= 0xFFFFu32) by (bit_vector); }
                (v & 0xFFFF) as u16
            }
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };
        let max_blocksize = match br.read_bits(16) {
            Ok(v) => {
                proof! { assert((v & 0xFFFFu32) <= 0xFFFFu32) by (bit_vector); }
                (v & 0xFFFF) as u16
            }
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };
        let min_framesize = match br.read_bits(24) {
            Ok(v) => v,
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };
        let max_framesize = match br.read_bits(24) {
            Ok(v) => v,
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };
        let sample_rate = match br.read_bits(20) {
            Ok(v) => v,
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };
        let ch_m1 = match br.read_bits(3) {
            Ok(v) => {
                proof! { assert((v & 0x07u32) <= 7u32) by (bit_vector); }
                (v & 0x07) as u8
            }
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };
        let bps_m1 = match br.read_bits(5) {
            Ok(v) => {
                proof! { assert((v & 0x1Fu32) <= 31u32) by (bit_vector); }
                (v & 0x1F) as u8
            }
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };
        let total_samples = match br.read_bits_u64(36) {
            Ok(v) => v,
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };
        let mut md5sum = [0u8; 16];
        match br.read_bytes(&mut md5sum) {
            Ok(()) => {}
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        }
        let extra = (length as usize) - STREAMINFO_LENGTH;
        if extra > 0 {
            match br.skip_bytes(extra) {
                Ok(()) => {}
                Err(e) => {
                    *br = saved;
                    return Err(e);
                }
            }
        }
        Ok(Self {
            min_blocksize,
            max_blocksize,
            min_framesize,
            max_framesize,
            sample_rate,
            channels: ch_m1 + 1,
            bits_per_sample: bps_m1 + 1,
            total_samples,
            md5sum,
        })
    }
}

// =========================================================================
// 2. `APPLICATION` (Type 2) (F09)
// =========================================================================

/// FLAC `APPLICATION` metadata block (4-byte ID + arbitrary payload).
#[cfg_attr(verus_only, verus_verify)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Application {
    pub id: [u8; 4],
    pub data: Vec<u8>,
}

#[cfg_attr(verus_only, verus_verify)]
impl Application {
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(bw).wf(),
        ensures final(bw).wf(),
    ))]
    pub fn encode(&self, bw: &mut BitWriter) -> Result<(), CoreError> {
        if self.data.len() > (MAX_METADATA_BLOCK_LENGTH as usize) - 4 {
            return Err(CoreError::BadMetadata);
        }
        bw.write_bytes(&self.id);
        bw.write_bytes(self.data.as_slice());
        Ok(())
    }

    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(br).wf(),
        ensures
            final(br).wf(),
            final(br).data_spec() =~= old(br).data_spec(),
            res.is_err() ==> *final(br) == *old(br),
    ))]
    pub fn decode(br: &mut BitReader<'_>, length: u32) -> Result<Self, CoreError> {
        if length < 4 || length > MAX_METADATA_BLOCK_LENGTH {
            return Err(CoreError::BadMetadata);
        }
        if !has_remaining_bytes(br, length as usize) {
            return Err(CoreError::UnexpectedEof);
        }
        let saved = *br;
        let mut id = [0u8; 4];
        match br.read_bytes(&mut id) {
            Ok(()) => {}
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        }
        let data = match read_exact_vec(br, (length - 4) as usize) {
            Ok(v) => v,
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };
        Ok(Self { id, data })
    }
}

// =========================================================================
// 3. `SEEKTABLE` (Type 3) + 0-Gap Verus-Proven Heapsort -> Legal Invariant (F09)
// =========================================================================

/// Single 18-byte BE FLAC seekpoint.
#[cfg_attr(verus_only, verus_verify)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SeekPoint {
    pub sample_number: u64,
    pub stream_offset: u64,
    pub frame_samples: u16,
}

#[cfg_attr(verus_only, verus_verify)]
impl SeekPoint {
    /// Canonical FLAC placeholder seekpoint `(u64::MAX, 0, 0)`.
    #[cfg_attr(verus_only, verus_spec(p =>
        ensures is_canonical_placeholder_spec(p),
    ))]
    #[inline(always)]
    pub const fn placeholder() -> Self {
        Self {
            sample_number: SEEKPOINT_PLACEHOLDER,
            stream_offset: 0,
            frame_samples: 0,
        }
    }

    #[cfg_attr(verus_only, verus_spec(b =>
        ensures b == (self.sample_number == SEEKPOINT_PLACEHOLDER),
    ))]
    #[inline(always)]
    pub const fn is_placeholder(&self) -> bool {
        self.sample_number == SEEKPOINT_PLACEHOLDER
    }
}

/// FLAC `SEEKTABLE` metadata block.
#[cfg_attr(verus_only, verus_verify)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SeekTable {
    pub points: Vec<SeekPoint>,
}

verus! {

pub open spec fn is_canonical_placeholder_spec(p: SeekPoint) -> bool {
    p.sample_number == SEEKPOINT_PLACEHOLDER && p.stream_offset == 0u64 && p.frame_samples == 0u16
}

/// RFC 9639 / `format.c:242-266` seekpoint ordering invariant:
/// strictly ascending non-placeholder `sample_number`s followed only by trailing placeholders.
pub open spec fn seektable_points_ordered_spec(points: Seq<SeekPoint>) -> bool {
    forall|i: int, j: int| 0 <= i < j < points.len() ==> (
        points[j].sample_number == SEEKPOINT_PLACEHOLDER
        || (points[i].sample_number != SEEKPOINT_PLACEHOLDER
            && points[i].sample_number < points[j].sample_number)
    )
}

pub open spec fn seektable_is_legal_spec(points: Seq<SeekPoint>) -> bool {
    points.len() * 18 < 0x100_0000 && seektable_points_ordered_spec(points)
}

pub open spec fn heap_node_ok(s: Seq<SeekPoint>, i: int, end: int) -> bool {
    (2 * i + 1 < end ==> s[i].sample_number >= s[2 * i + 1].sample_number)
        && (2 * i + 2 < end ==> s[i].sample_number >= s[2 * i + 2].sample_number)
}

pub open spec fn max_heap(s: Seq<SeekPoint>, start: int, end: int) -> bool {
    forall|i: int| start <= i < end ==> #[trigger] heap_node_ok(s, i, end)
}

pub open spec fn has_sample(s: Seq<SeekPoint>, x: u64) -> bool {
    exists|i: int| 0 <= i < s.len() && s[i].sample_number == x
}

pub open spec fn has_sample_prefix(s: Seq<SeekPoint>, len: int, x: u64) -> bool {
    exists|i: int| 0 <= i < len && s[i].sample_number == x
}

pub open spec fn same_nonplaceholder_samples(a: Seq<SeekPoint>, b: Seq<SeekPoint>) -> bool {
    forall|x: u64| x != SEEKPOINT_PLACEHOLDER ==> (has_sample(a, x) <==> has_sample(b, x))
}

proof fn lemma_swap_preserves_samples(s: Seq<SeekPoint>, a: int, b: int)
    requires
        0 <= a < s.len(),
        0 <= b < s.len(),
    ensures
        ({
            let s2 = s.update(a, s[b]).update(b, s[a]);
            same_nonplaceholder_samples(s, s2)
        }),
{
    let s2 = s.update(a, s[b]).update(b, s[a]);
    assert forall|x: u64| x != SEEKPOINT_PLACEHOLDER implies (has_sample(s, x) <==> has_sample(s2, x)) by {
        if has_sample(s, x) {
            let idx = choose|idx: int| 0 <= idx < s.len() && s[idx].sample_number == x;
            if idx == a {
                assert(s2[b].sample_number == x);
            } else if idx == b {
                assert(s2[a].sample_number == x);
            } else {
                assert(s2[idx].sample_number == x);
            }
        }
        if has_sample(s2, x) {
            let idx = choose|idx: int| 0 <= idx < s2.len() && s2[idx].sample_number == x;
            if idx == a {
                assert(s[b].sample_number == x);
            } else if idx == b {
                assert(s[a].sample_number == x);
            } else {
                assert(s[idx].sample_number == x);
            }
        }
    };
}

proof fn lemma_max_heap_root_is_max(s: Seq<SeekPoint>, end: int, k: int)
    requires
        0 < end <= s.len(),
        0 <= k < end,
        max_heap(s, 0, end),
    ensures
        s[0].sample_number >= s[k].sample_number,
    decreases k,
{
    if k > 0 {
        let p = (k - 1) / 2;
        assert(0 <= p < k);
        assert(heap_node_ok(s, p, end));
        assert(2 * p + 1 == k || 2 * p + 2 == k);
        lemma_max_heap_root_is_max(s, end, p);
    }
}

} // verus!

/// In-place max-heap sift-down on `points[start..end]`.
#[cfg_attr(verus_only, verus_spec(
    requires
        start < end,
        end <= old(points)@.len(),
        forall|i: int| start < i < end ==> #[trigger] heap_node_ok(old(points)@, i, end as int),
    ensures
        final(points)@.len() == old(points)@.len(),
        forall|i: int| 0 <= i < final(points)@.len() && (i < start || i >= end) ==> final(points)@[i] == old(points)@[i],
        max_heap(final(points)@, start as int, end as int),
        same_nonplaceholder_samples(old(points)@, final(points)@),
        forall|k: int| 0 <= k < end ==> has_sample_prefix(old(points)@, end as int, #[trigger] final(points)@[k].sample_number),
))]
fn sift_down_seekpoints(points: &mut [SeekPoint], start: usize, end: usize) {
    if end > points.len() || start >= end {
        return;
    }
    let mut root = start;
    let mut done = false;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            start <= root < end,
            end <= points@.len(),
            points@.len() == old(points)@.len(),
            forall|i: int| 0 <= i < points@.len() && (i < start || i >= end) ==> points@[i] == old(points)@[i],
            forall|i: int| start <= i < end && i != root ==> #[trigger] heap_node_ok(points@, i, end as int),
            done ==> heap_node_ok(points@, root as int, end as int),
            (root > start && (root - 1) / 2 >= start) ==> {
                let p = ((root - 1) / 2) as int;
                (2 * (root as int) + 1 < end ==> points@[p].sample_number >= points@[2 * (root as int) + 1].sample_number)
                && (2 * (root as int) + 2 < end ==> points@[p].sample_number >= points@[2 * (root as int) + 2].sample_number)
            },
            same_nonplaceholder_samples(old(points)@, points@),
            forall|k: int| 0 <= k < end ==> has_sample_prefix(old(points)@, end as int, #[trigger] points@[k].sample_number),
        decreases if done { 0int } else { (end - root) as int },
    ))]
    while !done && root < end / 2 {
        let left = 2 * root + 1;
        let right = left + 1;
        let mut largest = root;
        if left < end && left < points.len() && largest < points.len()
            && points[left].sample_number > points[largest].sample_number
        {
            largest = left;
        }
        if right < end && right < points.len() && largest < points.len()
            && points[right].sample_number > points[largest].sample_number
        {
            largest = right;
        }
        if largest == root {
            done = true;
        } else if root < points.len() && largest < points.len() {
            let tmp = points[root];
            let lval = points[largest];
            proof_decl! {
                let ghost before = points@;
            }
            proof! {
                lemma_swap_preserves_samples(before, root as int, largest as int);
                assert(heap_node_ok(before, largest as int, end as int));
            }
            points[root] = lval;
            points[largest] = tmp;
            proof! {
                let after = points@;
                assert forall|k: int| 0 <= k < end implies has_sample_prefix(old(points)@, end as int, #[trigger] after[k].sample_number) by {
                    if k == root as int {
                        assert(has_sample_prefix(old(points)@, end as int, before[largest as int].sample_number));
                    } else if k == largest as int {
                        assert(has_sample_prefix(old(points)@, end as int, before[root as int].sample_number));
                    } else {
                        assert(has_sample_prefix(old(points)@, end as int, before[k].sample_number));
                    }
                };
                assert forall|i: int| start <= i < end && i != largest as int implies #[trigger] heap_node_ok(after, i, end as int) by {
                    if i == root as int {
                        assert(lval.sample_number >= before[left as int].sample_number);
                        if right < end {
                            assert(lval.sample_number >= before[right as int].sample_number);
                        }
                        assert(lval.sample_number >= tmp.sample_number);
                    } else if root > start && i == ((root - 1) / 2) as int {
                        assert(heap_node_ok(before, i, end as int));
                        assert(before[i].sample_number >= lval.sample_number);
                    } else {
                        assert(heap_node_ok(before, i, end as int));
                        assert(2 * i + 1 != root as int && 2 * i + 2 != root as int);
                        assert(2 * i + 1 != largest as int && 2 * i + 2 != largest as int);
                    }
                };
                assert(((largest - 1) / 2) as int == root as int);
                assert(after[root as int] == lval);
            }
            root = largest;
        }
    }
    proof! {
        if !done {
            assert(2 * (root as int) + 1 >= end as int);
            assert(heap_node_ok(points@, root as int, end as int));
        }
    }
}

/// Verified `O(n log n)` worst-case in-place heapsort of seekpoints by ascending `sample_number`.
#[cfg_attr(verus_only, verus_spec(
    ensures
        final(points)@.len() == old(points)@.len(),
        forall|i: int, j: int| 0 <= i < j < final(points)@.len() ==>
            final(points)@[i].sample_number <= final(points)@[j].sample_number,
        same_nonplaceholder_samples(old(points)@, final(points)@),
))]
fn heapsort_seekpoints(points: &mut [SeekPoint]) {
    let n = points.len();
    if n <= 1 {
        return;
    }
    // Phase 1: build max-heap bottom-up.
    let mut start = n / 2;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= start <= n / 2,
            n == points@.len(),
            n == old(points)@.len(),
            max_heap(points@, start as int, n as int),
            same_nonplaceholder_samples(old(points)@, points@),
        decreases start,
    ))]
    while start > 0 {
        start -= 1;
        sift_down_seekpoints(points, start, n);
    }

    // Phase 2: extract max element to suffix `points[end..n]`.
    let mut end = n;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            1 <= end <= n,
            n == points@.len(),
            n == old(points)@.len(),
            max_heap(points@, 0, end as int),
            forall|i: int, j: int| end <= i < j < n ==> points@[i].sample_number <= points@[j].sample_number,
            forall|i: int, j: int| 0 <= i < end && end <= j < n ==> points@[i].sample_number <= points@[j].sample_number,
            same_nonplaceholder_samples(old(points)@, points@),
        decreases end,
    ))]
    while end > 1 {
        end -= 1;
        let root_val = points[0];
        let end_val = points[end];
        proof_decl! {
            let ghost before = points@;
        }
        proof! {
            assert forall|k: int| 0 <= k <= end implies before[0].sample_number >= (#[trigger] before[k]).sample_number by {
                lemma_max_heap_root_is_max(before, (end + 1) as int, k);
            };
            lemma_swap_preserves_samples(before, 0, end as int);
        }
        points[0] = end_val;
        points[end] = root_val;
        if end > 1 {
            proof! {
                let after_swap = points@;
                assert forall|i: int| 0 < i < end implies #[trigger] heap_node_ok(after_swap, i, end as int) by {
                    assert(heap_node_ok(before, i, (end + 1) as int));
                };
            }
            sift_down_seekpoints(points, 0, end);
            proof! {
                assert forall|i: int, j: int| 0 <= i < end && end <= j < n implies
                    points@[i].sample_number <= points@[j].sample_number
                by {
                    assert(has_sample_prefix(points@, end as int, points@[i].sample_number));
                    assert(points@[i].sample_number <= points@[end as int].sample_number);
                };
            }
        }
    }
}

#[cfg_attr(verus_only, verus_verify)]
impl SeekTable {
    /// Checks RFC 9639 / `format.c:242-266` seektable legality (`num_points * 18 < 2^24`,
    /// strictly ascending non-placeholders, placeholders only at tail).
    #[cfg_attr(verus_only, verus_spec(ok =>
        ensures ok == seektable_is_legal_spec(self.points@),
    ))]
    pub fn is_legal(&self) -> bool {
        let n = self.points.len();
        if (n as u64) >= 0x100_0000 || (n as u64) * 18 >= 0x100_0000 {
            return false;
        }
        let mut prev_is_placeholder = false;
        let mut prev_sample: u64 = 0;
        let mut i: usize = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant
                0 <= i <= n,
                n == self.points@.len(),
                i > 0 ==> (prev_sample == self.points@[i as int - 1].sample_number
                    && prev_is_placeholder == (prev_sample == SEEKPOINT_PLACEHOLDER)),
                forall|a: int, b: int| 0 <= a < b < i ==> (
                    self.points@[b].sample_number == SEEKPOINT_PLACEHOLDER
                    || (self.points@[a].sample_number != SEEKPOINT_PLACEHOLDER
                        && self.points@[a].sample_number < self.points@[b].sample_number)
                ),
            decreases n - i,
        ))]
        while i < n {
            let cur = self.points[i].sample_number;
            if i > 0 && cur != SEEKPOINT_PLACEHOLDER && (prev_is_placeholder || cur <= prev_sample)
            {
                proof! {
                    assert(!seektable_points_ordered_spec(self.points@)) by {
                        let a = (i - 1) as int;
                        let b = i as int;
                        assert(0 <= a < b < self.points@.len());
                    };
                }
                return false;
            }
            prev_sample = cur;
            prev_is_placeholder = cur == SEEKPOINT_PLACEHOLDER;
            i += 1;
        }
        true
    }

    /// Sorts the seektable ascending by `sample_number`, deduplicates repeated non-placeholder
    /// entries by converting duplicates into trailing canonical placeholders `(u64::MAX, 0, 0)`,
    /// and returns `retained` (unique non-placeholders + pre-existing placeholders, matching
    /// `FLAC__format_seektable_sort` / `test_libFLAC/metadata_object.c:892-910`).
    ///
    /// Verus 0-gap proof: ALWAYS terminates, preserves all non-placeholder sample numbers,
    /// canonicalizes all placeholders, and satisfies `seektable_is_legal_spec` for any
    /// length-legal table!
    #[cfg_attr(verus_only, verus_spec(retained =>
        ensures
            final(self).points@.len() == old(self).points@.len(),
            retained as int <= final(self).points@.len(),
            seektable_points_ordered_spec(final(self).points@),
            forall|i: int| 0 <= i < final(self).points@.len()
                && final(self).points@[i].sample_number == SEEKPOINT_PLACEHOLDER
                ==> is_canonical_placeholder_spec(final(self).points@[i]),
            same_nonplaceholder_samples(old(self).points@, final(self).points@),
            old(self).points@.len() * 18 < 0x100_0000 ==> seektable_is_legal_spec(final(self).points@),
    ))]
    pub fn sort(&mut self) -> usize {
        let n = self.points.len();
        if n == 0 {
            return 0;
        }
        heapsort_seekpoints(self.points.as_mut_slice());
        proof_decl! {
            let ghost sorted_pts = self.points@;
        }

        // Deduplicate non-placeholders in-place while counting pre-existing placeholders.
        let mut unique_non_ph: usize = 0;
        let mut orig_placeholders: usize = 0;
        let mut first = true;
        let mut last_sample: u64 = 0;
        let mut i: usize = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant
                0 <= i <= n,
                0 <= unique_non_ph <= i,
                0 <= orig_placeholders <= i,
                unique_non_ph + orig_placeholders <= i,
                n == self.points@.len(),
                n == sorted_pts.len(),
                first <==> unique_non_ph == 0,
                !first ==> last_sample == self.points@[unique_non_ph as int - 1].sample_number,
                forall|a: int, b: int| 0 <= a < b < n ==> sorted_pts[a].sample_number <= sorted_pts[b].sample_number,
                forall|k: int| i <= k < n ==> self.points@[k] == sorted_pts[k],
                forall|k: int| 0 <= k < unique_non_ph ==> self.points@[k].sample_number != SEEKPOINT_PLACEHOLDER,
                forall|a: int, b: int| 0 <= a < b < unique_non_ph ==>
                    self.points@[a].sample_number < self.points@[b].sample_number,
                unique_non_ph > 0 ==> (
                    forall|k: int| 0 <= k < i && sorted_pts[k].sample_number != SEEKPOINT_PLACEHOLDER ==>
                        sorted_pts[k].sample_number <= self.points@[unique_non_ph as int - 1].sample_number
                ),
                forall|x: u64| x != SEEKPOINT_PLACEHOLDER ==> (
                    has_sample_prefix(sorted_pts, i as int, x) <==> has_sample_prefix(self.points@, unique_non_ph as int, x)
                ),
            decreases n - i,
        ))]
        while i < n && i < self.points.len() {
            let pt = self.points[i];
            if pt.sample_number == SEEKPOINT_PLACEHOLDER {
                orig_placeholders += 1;
                proof! {
                    assert forall|x: u64| x != SEEKPOINT_PLACEHOLDER implies (
                        has_sample_prefix(sorted_pts, (i + 1) as int, x) <==> has_sample_prefix(self.points@, unique_non_ph as int, x)
                    ) by {
                        if has_sample_prefix(sorted_pts, (i + 1) as int, x) {
                            let m = choose|m: int| 0 <= m < i + 1 && sorted_pts[m].sample_number == x;
                            assert(m < i);
                            assert(has_sample_prefix(sorted_pts, i as int, x));
                        }
                        if has_sample_prefix(self.points@, unique_non_ph as int, x) {
                            assert(has_sample_prefix(sorted_pts, i as int, x));
                            let m = choose|m: int| 0 <= m < i && sorted_pts[m].sample_number == x;
                            assert(0 <= m < i + 1);
                        }
                    };
                }
            } else if first || pt.sample_number != last_sample {
                proof_decl! {
                    let ghost before_upd = self.points@;
                }
                proof! {
                    if !first {
                        let prev_val = before_upd[unique_non_ph as int - 1].sample_number;
                        assert(prev_val != SEEKPOINT_PLACEHOLDER);
                        assert(has_sample_prefix(before_upd, unique_non_ph as int, prev_val));
                        assert(has_sample_prefix(sorted_pts, i as int, prev_val));
                        let prev_idx = choose|m: int| 0 <= m < i && sorted_pts[m].sample_number == prev_val;
                        assert(sorted_pts[prev_idx].sample_number <= sorted_pts[i as int].sample_number);
                    }
                }
                if unique_non_ph < self.points.len() {
                    self.points[unique_non_ph] = pt;
                }
                unique_non_ph += 1;
                first = false;
                last_sample = pt.sample_number;
                proof! {
                    assert forall|x: u64| x != SEEKPOINT_PLACEHOLDER implies (
                        has_sample_prefix(sorted_pts, (i + 1) as int, x) <==> has_sample_prefix(self.points@, unique_non_ph as int, x)
                    ) by {
                        if x == pt.sample_number {
                            assert(sorted_pts[i as int].sample_number == x);
                            assert(self.points@[unique_non_ph as int - 1].sample_number == x);
                        } else {
                            if has_sample_prefix(sorted_pts, (i + 1) as int, x) {
                                let m = choose|m: int| 0 <= m < i + 1 && sorted_pts[m].sample_number == x;
                                assert(m < i);
                                assert(has_sample_prefix(sorted_pts, i as int, x));
                                assert(has_sample_prefix(before_upd, unique_non_ph as int - 1, x));
                                let u = choose|u: int| 0 <= u < unique_non_ph - 1 && before_upd[u].sample_number == x;
                                assert(self.points@[u].sample_number == x);
                            }
                            if has_sample_prefix(self.points@, unique_non_ph as int, x) {
                                let u = choose|u: int| 0 <= u < unique_non_ph && self.points@[u].sample_number == x;
                                assert(u < unique_non_ph - 1);
                                assert(before_upd[u].sample_number == x);
                                assert(has_sample_prefix(before_upd, unique_non_ph as int - 1, x));
                                assert(has_sample_prefix(sorted_pts, i as int, x));
                                let m = choose|m: int| 0 <= m < i && sorted_pts[m].sample_number == x;
                                assert(0 <= m < i + 1);
                            }
                        }
                    };
                }
            } else {
                // Duplicate non-placeholder: dropped (will become trailing canonical placeholder).
                proof! {
                    assert forall|x: u64| x != SEEKPOINT_PLACEHOLDER implies (
                        has_sample_prefix(sorted_pts, (i + 1) as int, x) <==> has_sample_prefix(self.points@, unique_non_ph as int, x)
                    ) by {
                        if x == pt.sample_number {
                            assert(self.points@[unique_non_ph as int - 1].sample_number == x);
                            assert(sorted_pts[i as int].sample_number == x);
                        } else {
                            if has_sample_prefix(sorted_pts, (i + 1) as int, x) {
                                let m = choose|m: int| 0 <= m < i + 1 && sorted_pts[m].sample_number == x;
                                assert(m < i);
                                assert(has_sample_prefix(sorted_pts, i as int, x));
                            }
                            if has_sample_prefix(self.points@, unique_non_ph as int, x) {
                                assert(has_sample_prefix(sorted_pts, i as int, x));
                                let m = choose|m: int| 0 <= m < i && sorted_pts[m].sample_number == x;
                                assert(0 <= m < i + 1);
                            }
                        }
                    };
                }
            }
            i += 1;
        }

        proof! {
            assert forall|x: u64| x != SEEKPOINT_PLACEHOLDER implies (
                has_sample(sorted_pts, x) <==> has_sample_prefix(self.points@, unique_non_ph as int, x)
            ) by {
                assert(has_sample(sorted_pts, x) <==> has_sample_prefix(sorted_pts, n as int, x));
            };
        }

        // Fill tail `unique_non_ph..n` with canonical placeholders `(u64::MAX, 0, 0)`.
        let mut fill = unique_non_ph;
        #[cfg_attr(verus_only, verus_spec(
            invariant
                unique_non_ph <= fill <= n,
                n == self.points@.len(),
                forall|k: int| 0 <= k < unique_non_ph ==> self.points@[k].sample_number != SEEKPOINT_PLACEHOLDER,
                forall|a: int, b: int| 0 <= a < b < unique_non_ph ==>
                    self.points@[a].sample_number < self.points@[b].sample_number,
                forall|k: int| unique_non_ph <= k < fill ==> is_canonical_placeholder_spec(self.points@[k]),
                forall|x: u64| x != SEEKPOINT_PLACEHOLDER ==> (
                    has_sample(sorted_pts, x) <==> has_sample_prefix(self.points@, unique_non_ph as int, x)
                ),
            decreases n - fill,
        ))]
        while fill < n && fill < self.points.len() {
            proof_decl! {
                let ghost before_fill = self.points@;
            }
            self.points[fill] = SeekPoint::placeholder();
            proof! {
                assert forall|x: u64| x != SEEKPOINT_PLACEHOLDER implies (
                    has_sample_prefix(before_fill, unique_non_ph as int, x)
                        <==> has_sample_prefix(self.points@, unique_non_ph as int, x)
                ) by {
                    if has_sample_prefix(before_fill, unique_non_ph as int, x) {
                        let m = choose|m: int| 0 <= m < unique_non_ph && before_fill[m].sample_number == x;
                        assert(self.points@[m].sample_number == x);
                    }
                    if has_sample_prefix(self.points@, unique_non_ph as int, x) {
                        let m = choose|m: int| 0 <= m < unique_non_ph && self.points@[m].sample_number == x;
                        assert(before_fill[m].sample_number == x);
                    }
                };
            }
            fill += 1;
        }

        proof! {
            assert forall|x: u64| x != SEEKPOINT_PLACEHOLDER implies (
                has_sample(old(self).points@, x) <==> has_sample(self.points@, x)
            ) by {
                assert(has_sample(old(self).points@, x) <==> has_sample(sorted_pts, x));
                assert(has_sample(sorted_pts, x) <==> has_sample_prefix(self.points@, unique_non_ph as int, x));
                if has_sample(self.points@, x) {
                    let m = choose|m: int| 0 <= m < n && self.points@[m].sample_number == x;
                    assert(m < unique_non_ph);
                }
            };
        }

        unique_non_ph + orig_placeholders
    }

    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(bw).wf(),
        ensures final(bw).wf(),
    ))]
    pub fn encode(&self, bw: &mut BitWriter) -> Result<(), CoreError> {
        if self.points.len() > MAX_SEEKTABLE_POINTS {
            return Err(CoreError::BadMetadata);
        }
        let n = self.points.len();
        let mut i: usize = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant 0 <= i <= n, n == self.points@.len(), bw.wf(),
            decreases n - i,
        ))]
        while i < n {
            let p = self.points[i];
            bw.write_bits_u64(p.sample_number, 64)?;
            bw.write_bits_u64(p.stream_offset, 64)?;
            bw.write_bits(p.frame_samples as u32, 16)?;
            i += 1;
        }
        Ok(())
    }

    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(br).wf(),
        ensures
            final(br).wf(),
            final(br).data_spec() =~= old(br).data_spec(),
            res.is_err() ==> *final(br) == *old(br),
    ))]
    pub fn decode(br: &mut BitReader<'_>, length: u32) -> Result<Self, CoreError> {
        if length > MAX_METADATA_BLOCK_LENGTH || length % (SEEKPOINT_LENGTH as u32) != 0 {
            return Err(CoreError::BadMetadata);
        }
        if !has_remaining_bytes(br, length as usize) {
            return Err(CoreError::UnexpectedEof);
        }
        let num_points = (length / (SEEKPOINT_LENGTH as u32)) as usize;
        let saved = *br;
        let mut points = Vec::with_capacity(num_points);
        let mut i: usize = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant
                0 <= i <= num_points,
                br.wf(),
                br.data_spec() =~= old(br).data_spec(),
                saved == *old(br),
                saved.wf(),
                points@.len() == i,
            decreases num_points - i,
        ))]
        while i < num_points {
            let sample_number = match br.read_bits_u64(64) {
                Ok(v) => v,
                Err(e) => {
                    *br = saved;
                    return Err(e);
                }
            };
            let stream_offset = match br.read_bits_u64(64) {
                Ok(v) => v,
                Err(e) => {
                    *br = saved;
                    return Err(e);
                }
            };
            let frame_samples = match br.read_bits(16) {
                Ok(v) => {
                    proof! { assert((v & 0xFFFFu32) <= 0xFFFFu32) by (bit_vector); }
                    (v & 0xFFFF) as u16
                }
                Err(e) => {
                    *br = saved;
                    return Err(e);
                }
            };
            points.push(SeekPoint {
                sample_number,
                stream_offset,
                frame_samples,
            });
            i += 1;
        }
        Ok(Self { points })
    }
}

// =========================================================================
// 4. `VORBIS_COMMENT` (Type 4) (F10)
// =========================================================================

/// Exact bounds-checked port of upstream `utf8len_` (`src/libFLAC/format.c:322-361`).
///
/// Validates 1..=6 byte UTF-8 sequences, rejecting overlong encodings, UTF-16 surrogates
/// (`U+D800..=U+DFFF`), and non-characters (`U+FFFE..=U+FFFF`). Returns `0` on invalid/truncated input.
#[cfg_attr(verus_only, verus_spec(len =>
    ensures
        pos >= bytes@.len() ==> len == 0usize,
        len == 0usize || (1usize <= len && len <= 6usize && pos + len <= bytes@.len()),
))]
pub fn utf8_char_len(bytes: &[u8], pos: usize) -> usize {
    if pos >= bytes.len() {
        return 0;
    }
    let rem = bytes.len() - pos;
    let b0 = bytes[pos];
    if (b0 & 0x80) == 0 {
        return 1;
    }
    if (b0 & 0xE0) == 0xC0 {
        if rem < 2 {
            return 0;
        }
        let b1 = bytes[pos + 1];
        if (b1 & 0xC0) != 0x80 || (b0 & 0xFE) == 0xC0 {
            return 0;
        }
        return 2;
    }
    if (b0 & 0xF0) == 0xE0 {
        if rem < 3 {
            return 0;
        }
        let b1 = bytes[pos + 1];
        let b2 = bytes[pos + 2];
        if (b1 & 0xC0) != 0x80 || (b2 & 0xC0) != 0x80 {
            return 0;
        }
        if b0 == 0xE0 && (b1 & 0xE0) == 0x80 {
            return 0;
        }
        if b0 == 0xED && (b1 & 0xE0) == 0xA0 {
            return 0;
        }
        if b0 == 0xEF && b1 == 0xBF && (b2 & 0xFE) == 0xBE {
            return 0;
        }
        return 3;
    }
    if (b0 & 0xF8) == 0xF0 {
        if rem < 4 {
            return 0;
        }
        let b1 = bytes[pos + 1];
        let b2 = bytes[pos + 2];
        let b3 = bytes[pos + 3];
        if (b1 & 0xC0) != 0x80 || (b2 & 0xC0) != 0x80 || (b3 & 0xC0) != 0x80 {
            return 0;
        }
        if b0 == 0xF0 && (b1 & 0xF0) == 0x80 {
            return 0;
        }
        return 4;
    }
    if (b0 & 0xFC) == 0xF8 {
        if rem < 5 {
            return 0;
        }
        let b1 = bytes[pos + 1];
        let b2 = bytes[pos + 2];
        let b3 = bytes[pos + 3];
        let b4 = bytes[pos + 4];
        if (b1 & 0xC0) != 0x80
            || (b2 & 0xC0) != 0x80
            || (b3 & 0xC0) != 0x80
            || (b4 & 0xC0) != 0x80
        {
            return 0;
        }
        if b0 == 0xF8 && (b1 & 0xF8) == 0x80 {
            return 0;
        }
        return 5;
    }
    if (b0 & 0xFE) == 0xFC {
        if rem < 6 {
            return 0;
        }
        let b1 = bytes[pos + 1];
        let b2 = bytes[pos + 2];
        let b3 = bytes[pos + 3];
        let b4 = bytes[pos + 4];
        let b5 = bytes[pos + 5];
        if (b1 & 0xC0) != 0x80
            || (b2 & 0xC0) != 0x80
            || (b3 & 0xC0) != 0x80
            || (b4 & 0xC0) != 0x80
            || (b5 & 0xC0) != 0x80
        {
            return 0;
        }
        if b0 == 0xFC && (b1 & 0xFC) == 0x80 {
            return 0;
        }
        return 6;
    }
    0
}

/// FLAC `VORBIS_COMMENT` metadata block (ONLY little-endian integers in FLAC!).
#[cfg_attr(verus_only, verus_verify)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VorbisComment {
    pub vendor_string: Vec<u8>,
    pub comments: Vec<Vec<u8>>,
}

#[cfg_attr(verus_only, verus_verify)]
impl VorbisComment {
    /// Checks `FLAC__format_vorbiscomment_entry_name_is_legal` (`[0x20..=0x7D] \ {'='}`).
    pub fn entry_name_is_legal(name: &[u8]) -> bool {
        let n = name.len();
        let mut i: usize = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant 0 <= i <= n, n == name@.len(),
            decreases n - i,
        ))]
        while i < n {
            let c = name[i];
            if c < 0x20 || c == b'=' || c > 0x7D {
                return false;
            }
            i += 1;
        }
        true
    }

    /// Checks `FLAC__format_vorbiscomment_entry_value_is_legal` (valid UTF-8 via `utf8_char_len`).
    pub fn entry_value_is_legal(value: &[u8]) -> bool {
        let n = value.len();
        let mut i: usize = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant 0 <= i <= n, n == value@.len(),
            decreases n - i,
        ))]
        while i < n {
            let step = utf8_char_len(value, i);
            if step == 0 {
                return false;
            }
            i += step;
        }
        true
    }

    /// Checks `FLAC__format_vorbiscomment_entry_is_legal` (`NAME=VALUE`).
    pub fn entry_is_legal(entry: &[u8]) -> bool {
        let n = entry.len();
        let mut i: usize = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant 0 <= i <= n, n == entry@.len(),
            decreases n - i,
        ))]
        while i < n && entry[i] != b'=' {
            let c = entry[i];
            if c < 0x20 || c > 0x7D {
                return false;
            }
            i += 1;
        }
        if i == n {
            return false;
        }
        i += 1; // skip '='
        #[cfg_attr(verus_only, verus_spec(
            invariant 0 <= i <= n, n == entry@.len(),
            decreases n - i,
        ))]
        while i < n {
            let step = utf8_char_len(entry, i);
            if step == 0 {
                return false;
            }
            i += step;
        }
        true
    }

    /// Computes total wire byte length, rejecting overflow above `MAX_METADATA_BLOCK_LENGTH`.
    #[cfg_attr(verus_only, verus_spec(res =>
        ensures res.is_ok() ==> res.unwrap() <= MAX_METADATA_BLOCK_LENGTH,
    ))]
    pub fn byte_length(&self) -> Result<u32, CoreError> {
        let max_len = MAX_METADATA_BLOCK_LENGTH as u64;
        if (self.vendor_string.len() as u64) > max_len {
            return Err(CoreError::BadMetadata);
        }
        let mut total: u64 = 8u64 + (self.vendor_string.len() as u64);
        if total > max_len {
            return Err(CoreError::BadMetadata);
        }
        let num = self.comments.len();
        let mut i: usize = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant 0 <= i <= num, num == self.comments@.len(), max_len == MAX_METADATA_BLOCK_LENGTH as u64, total <= max_len,
            decreases num - i,
        ))]
        while i < num {
            let clen = self.comments[i].len() as u64;
            if clen > max_len || total + 4u64 > max_len || total + 4u64 + clen > max_len {
                return Err(CoreError::BadMetadata);
            }
            total += 4u64 + clen;
            i += 1;
        }
        Ok(total as u32)
    }

    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(bw).wf(),
        ensures final(bw).wf(),
    ))]
    pub fn encode(&self, bw: &mut BitWriter) -> Result<(), CoreError> {
        let _ = self.byte_length()?;
        bw.write_u32_le(self.vendor_string.len() as u32);
        bw.write_bytes(self.vendor_string.as_slice());
        bw.write_u32_le(self.comments.len() as u32);
        let num = self.comments.len();
        let mut i: usize = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant 0 <= i <= num, num == self.comments@.len(), bw.wf(),
            decreases num - i,
        ))]
        while i < num {
            bw.write_u32_le(self.comments[i].len() as u32);
            bw.write_bytes(self.comments[i].as_slice());
            i += 1;
        }
        Ok(())
    }

    /// Decodes `VORBIS_COMMENT` body strictly respecting `length` and `<= 100_000` comments cap.
    /// Rejects truncated or trailing bytes with `BadMetadata`. Atomic on error.
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(br).wf(),
        ensures
            final(br).wf(),
            final(br).data_spec() =~= old(br).data_spec(),
            res.is_err() ==> *final(br) == *old(br),
    ))]
    pub fn decode(br: &mut BitReader<'_>, length: u32) -> Result<Self, CoreError> {
        let saved = *br;
        if length < 8 || length > MAX_METADATA_BLOCK_LENGTH {
            return Err(CoreError::BadMetadata);
        }
        if !has_remaining_bytes(br, length as usize) {
            return Err(CoreError::UnexpectedEof);
        }
        let mut rem = length - 8;
        let vendor_len = match br.read_u32_le() {
            Ok(v) => v,
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };
        if vendor_len > rem {
            *br = saved;
            return Err(CoreError::BadMetadata);
        }
        rem -= vendor_len;
        let vendor_string = match read_exact_vec(br, vendor_len as usize) {
            Ok(v) => v,
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };
        let num_comments = match br.read_u32_le() {
            Ok(v) => v,
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };
        if num_comments > VORBIS_COMMENT_MAX_DECODER_COMMENTS {
            *br = saved;
            return Err(CoreError::BadMetadata);
        }
        if (num_comments as u64) * 4u64 > (rem as u64) {
            *br = saved;
            return Err(CoreError::BadMetadata);
        }
        let count = num_comments as usize;
        if !has_remaining_bytes(br, count * 4) {
            *br = saved;
            return Err(CoreError::UnexpectedEof);
        }
        let mut comments = Vec::with_capacity(count);
        let mut i: usize = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant
                0 <= i <= count,
                br.wf(),
                br.data_spec() =~= old(br).data_spec(),
                saved == *old(br),
                saved.wf(),
                comments@.len() == i,
            decreases count - i,
        ))]
        while i < count {
            if rem < 4 {
                *br = saved;
                return Err(CoreError::BadMetadata);
            }
            rem -= 4;
            let entry_len = match br.read_u32_le() {
                Ok(v) => v,
                Err(e) => {
                    *br = saved;
                    return Err(e);
                }
            };
            if entry_len > rem {
                *br = saved;
                return Err(CoreError::BadMetadata);
            }
            rem -= entry_len;
            let entry = match read_exact_vec(br, entry_len as usize) {
                Ok(v) => v,
                Err(e) => {
                    *br = saved;
                    return Err(e);
                }
            };
            comments.push(entry);
            i += 1;
        }
        if rem != 0 {
            *br = saved;
            return Err(CoreError::BadMetadata);
        }
        Ok(Self {
            vendor_string,
            comments,
        })
    }
}

// =========================================================================
// 5. `CUESHEET` (Type 5) — Codec, CD-DA Validation & CDDB ID (F11)
// =========================================================================

#[cfg_attr(verus_only, verus_verify)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CueSheetIndex {
    pub offset: u64,
    pub number: u8,
}

#[cfg_attr(verus_only, verus_verify)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CueSheetTrack {
    pub offset: u64,
    pub number: u8,
    pub isrc: [u8; 12],
    /// `true` = audio (`wire bit 0`), `false` = non-audio (`wire bit 1`).
    pub is_audio: bool,
    pub pre_emphasis: bool,
    pub indices: Vec<CueSheetIndex>,
}

#[cfg_attr(verus_only, verus_verify)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CueSheet {
    pub media_catalog_number: [u8; 128],
    pub lead_in: u64,
    pub is_cd: bool,
    pub tracks: Vec<CueSheetTrack>,
}

/// Sums base-10 digits of `x` (`metadata_object.c:1742-1750`).
#[cfg_attr(verus_only, verus_verify)]
fn cddb_add_digits(mut x: u32) -> u32 {
    let mut n: u32 = 0;
    #[cfg_attr(verus_only, verus_spec(
        decreases x,
    ))]
    while x > 0 {
        n = n.wrapping_add(x % 10);
        x /= 10;
    }
    n
}

#[cfg_attr(verus_only, verus_verify)]
impl CueSheet {
    /// Exact port of `FLAC__format_cuesheet_is_legal` (`src/libFLAC/format.c:422-498`).
    pub fn is_legal(&self, check_cd_da_subset: bool) -> Result<(), &'static str> {
        if check_cd_da_subset {
            if self.lead_in < 2 * 44_100 {
                return Err("CD-DA cue sheet must have a lead-in length of at least 2 seconds");
            }
            if self.lead_in % 588 != 0 {
                return Err("CD-DA cue sheet lead-in length must be evenly divisible by 588 samples");
            }
        }
        let num_tracks = self.tracks.len();
        if num_tracks == 0 {
            return Err("cue sheet must have at least one track (the lead-out)");
        }
        if check_cd_da_subset && self.tracks[num_tracks - 1].number != 170 {
            return Err("CD-DA cue sheet must have a lead-out track number 170 (0xAA)");
        }
        let mut i: usize = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant 0 <= i <= num_tracks, num_tracks == self.tracks@.len(), num_tracks >= 1,
            decreases num_tracks - i,
        ))]
        while i < num_tracks {
            let track = &self.tracks[i];
            if track.number == 0 {
                return Err("cue sheet may not have a track number 0");
            }
            if check_cd_da_subset
                && !((track.number >= 1 && track.number <= 99) || track.number == 170)
            {
                return Err("CD-DA cue sheet track number must be 1-99 or 170");
            }
            if check_cd_da_subset && track.offset % 588 != 0 {
                if i == num_tracks - 1 {
                    return Err(
                        "CD-DA cue sheet lead-out offset must be evenly divisible by 588 samples",
                    );
                } else {
                    return Err(
                        "CD-DA cue sheet track offset must be evenly divisible by 588 samples",
                    );
                }
            }
            let num_indices = track.indices.len();
            if i < num_tracks - 1 {
                if num_indices == 0 {
                    return Err("cue sheet track must have at least one index point");
                }
                if track.indices[0].number > 1 {
                    return Err("cue sheet track's first index number must be 0 or 1");
                }
            }
            let mut j: usize = 0;
            #[cfg_attr(verus_only, verus_spec(
                invariant 0 <= j <= num_indices, num_indices == track.indices@.len(),
                decreases num_indices - j,
            ))]
            while j < num_indices {
                if check_cd_da_subset && track.indices[j].offset % 588 != 0 {
                    return Err(
                        "CD-DA cue sheet track index offset must be evenly divisible by 588 samples",
                    );
                }
                if j > 0 {
                    let prev_num = track.indices[j - 1].number;
                    if prev_num == 255 || track.indices[j].number != prev_num + 1 {
                        return Err("cue sheet track index numbers must increase by 1");
                    }
                }
                j += 1;
            }
            i += 1;
        }
        Ok(())
    }

    fn get_index_01_offset(&self, track_idx: usize) -> u64 {
        let n = self.tracks.len();
        if n < 2 || track_idx >= n - 1 {
            return 0;
        }
        let tr = &self.tracks[track_idx];
        if tr.indices.is_empty() {
            0
        } else if tr.indices[0].number == 1 {
            tr.indices[0]
                .offset
                .wrapping_add(tr.offset)
                .wrapping_add(self.lead_in)
        } else if tr.indices.len() >= 2 && tr.indices[1].number == 1 {
            tr.indices[1]
                .offset
                .wrapping_add(tr.offset)
                .wrapping_add(self.lead_in)
        } else {
            0
        }
    }

    /// Exact port of `FLAC__metadata_object_cuesheet_calculate_cddb_id` (`metadata_object.c:1753-1773`).
    pub fn cddb_id(&self) -> u32 {
        let n = self.tracks.len();
        if n < 2 {
            return 0;
        }
        let audio_tracks = n - 1;
        let mut sum: u32 = 0;
        let mut i: usize = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant 0 <= i <= audio_tracks, audio_tracks + 1 == self.tracks@.len(),
            decreases audio_tracks - i,
        ))]
        while i < audio_tracks {
            let secs = (self.get_index_01_offset(i) / 44_100) as u32;
            sum = sum.wrapping_add(cddb_add_digits(secs));
            i += 1;
        }
        let end_secs = (self.tracks[audio_tracks].offset.wrapping_add(self.lead_in) / 44_100) as u32;
        let start_secs = (self.get_index_01_offset(0) / 44_100) as u32;
        let length = end_secs.wrapping_sub(start_secs);
        ((sum % 0xFF) << 24) | (length << 8) | ((audio_tracks as u32) & 0xFF)
    }

    /// Computes wire byte length (`396 + sum(36 + 12 * num_indices)`).
    #[cfg_attr(verus_only, verus_spec(res =>
        ensures res.is_ok() ==> res.unwrap() <= MAX_METADATA_BLOCK_LENGTH,
    ))]
    pub fn byte_length(&self) -> Result<u32, CoreError> {
        let num_tracks = self.tracks.len();
        if num_tracks == 0 || num_tracks > 255 {
            return Err(CoreError::BadMetadata);
        }
        let max_len = MAX_METADATA_BLOCK_LENGTH as u64;
        let mut total: u64 = 396;
        let mut i: usize = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant 0 <= i <= num_tracks, num_tracks == self.tracks@.len(), max_len == MAX_METADATA_BLOCK_LENGTH as u64, total <= max_len,
            decreases num_tracks - i,
        ))]
        while i < num_tracks {
            let nidx = self.tracks[i].indices.len();
            if nidx > 255 {
                return Err(CoreError::BadMetadata);
            }
            let track_bytes = 36u64 + 12u64 * (nidx as u64);
            if total + track_bytes > max_len {
                return Err(CoreError::BadMetadata);
            }
            total += track_bytes;
            i += 1;
        }
        Ok(total as u32)
    }

    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(bw).wf(),
        ensures final(bw).wf(),
    ))]
    pub fn encode(&self, bw: &mut BitWriter) -> Result<(), CoreError> {
        let _ = self.byte_length()?;
        bw.write_bytes(&self.media_catalog_number);
        bw.write_bits_u64(self.lead_in, 64)?;
        bw.write_bits(if self.is_cd { 1 } else { 0 }, 1)?;
        bw.write_zeroes(7 + 258 * 8);
        let tracks = self.tracks.as_slice();
        let num_tracks = tracks.len();
        bw.write_byte(num_tracks as u8);
        let mut i: usize = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant 0 <= i <= num_tracks, num_tracks == tracks@.len(), bw.wf(),
            decreases num_tracks - i,
        ))]
        while i < num_tracks {
            let tr = &tracks[i];
            bw.write_bits_u64(tr.offset, 64)?;
            bw.write_byte(tr.number);
            bw.write_bytes(&tr.isrc);
            bw.write_bits(if tr.is_audio { 0 } else { 1 }, 1)?;
            bw.write_bits(if tr.pre_emphasis { 1 } else { 0 }, 1)?;
            bw.write_zeroes(6 + 13 * 8);
            let indices = tr.indices.as_slice();
            let nidx = indices.len();
            bw.write_byte(nidx as u8);
            let mut j: usize = 0;
            #[cfg_attr(verus_only, verus_spec(
                invariant 0 <= j <= nidx, nidx == indices@.len(), bw.wf(),
                decreases nidx - j,
            ))]
            while j < nidx {
                let idx = indices[j];
                bw.write_bits_u64(idx.offset, 64)?;
                bw.write_byte(idx.number);
                bw.write_zeroes(24);
                j += 1;
            }
            i += 1;
        }
        Ok(())
    }

    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(br).wf(),
        ensures
            final(br).wf(),
            final(br).data_spec() =~= old(br).data_spec(),
            res.is_err() ==> *final(br) == *old(br),
    ))]
    pub fn decode(br: &mut BitReader<'_>, length: u32) -> Result<Self, CoreError> {
        if length < 396 || length > MAX_METADATA_BLOCK_LENGTH {
            return Err(CoreError::BadMetadata);
        }
        if !has_remaining_bytes(br, length as usize) {
            return Err(CoreError::UnexpectedEof);
        }
        let saved = *br;
        let mut rem = length - 396;
        let mut media_catalog_number = [0u8; 128];
        match br.read_bytes(&mut media_catalog_number) {
            Ok(()) => {}
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        }
        let lead_in = match br.read_bits_u64(64) {
            Ok(v) => v,
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };
        let is_cd = match br.read_bits(1) {
            Ok(v) => v != 0,
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };
        match br.skip_bits(7 + 258 * 8) {
            Ok(()) => {}
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        }
        let num_tracks = match br.read_byte() {
            Ok(v) => v as usize,
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };
        if num_tracks == 0 || (num_tracks as u64) * 36u64 > (rem as u64) {
            *br = saved;
            return Err(CoreError::BadMetadata);
        }
        let mut tracks = Vec::with_capacity(num_tracks);
        let mut i: usize = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant
                0 <= i <= num_tracks,
                br.wf(),
                br.data_spec() =~= old(br).data_spec(),
                saved == *old(br),
                saved.wf(),
                tracks@.len() == i,
            decreases num_tracks - i,
        ))]
        while i < num_tracks {
            if rem < 36 {
                *br = saved;
                return Err(CoreError::BadMetadata);
            }
            rem -= 36;
            let offset = match br.read_bits_u64(64) {
                Ok(v) => v,
                Err(e) => {
                    *br = saved;
                    return Err(e);
                }
            };
            let number = match br.read_byte() {
                Ok(v) => v,
                Err(e) => {
                    *br = saved;
                    return Err(e);
                }
            };
            let mut isrc = [0u8; 12];
            match br.read_bytes(&mut isrc) {
                Ok(()) => {}
                Err(e) => {
                    *br = saved;
                    return Err(e);
                }
            }
            let type_bit = match br.read_bits(1) {
                Ok(v) => v,
                Err(e) => {
                    *br = saved;
                    return Err(e);
                }
            };
            let pre_emph_bit = match br.read_bits(1) {
                Ok(v) => v,
                Err(e) => {
                    *br = saved;
                    return Err(e);
                }
            };
            match br.skip_bits(6 + 13 * 8) {
                Ok(()) => {}
                Err(e) => {
                    *br = saved;
                    return Err(e);
                }
            }
            let num_indices = match br.read_byte() {
                Ok(v) => v as usize,
                Err(e) => {
                    *br = saved;
                    return Err(e);
                }
            };
            if (num_indices as u64) * 12u64 > (rem as u64) {
                *br = saved;
                return Err(CoreError::BadMetadata);
            }
            let mut indices = Vec::with_capacity(num_indices);
            let mut j: usize = 0;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    0 <= j <= num_indices,
                    br.wf(),
                    br.data_spec() =~= old(br).data_spec(),
                    saved == *old(br),
                    saved.wf(),
                    indices@.len() == j,
                decreases num_indices - j,
            ))]
            while j < num_indices {
                if rem < 12 {
                    *br = saved;
                    return Err(CoreError::BadMetadata);
                }
                rem -= 12;
                let idx_off = match br.read_bits_u64(64) {
                    Ok(v) => v,
                    Err(e) => {
                        *br = saved;
                        return Err(e);
                    }
                };
                let idx_num = match br.read_byte() {
                    Ok(v) => v,
                    Err(e) => {
                        *br = saved;
                        return Err(e);
                    }
                };
                match br.skip_bits(24) {
                    Ok(()) => {}
                    Err(e) => {
                        *br = saved;
                        return Err(e);
                    }
                }
                indices.push(CueSheetIndex {
                    offset: idx_off,
                    number: idx_num,
                });
                j += 1;
            }
            tracks.push(CueSheetTrack {
                offset,
                number,
                isrc,
                is_audio: type_bit == 0,
                pre_emphasis: pre_emph_bit != 0,
                indices,
            });
            i += 1;
        }
        if rem != 0 {
            *br = saved;
            return Err(CoreError::BadMetadata);
        }
        Ok(Self {
            media_catalog_number,
            lead_in,
            is_cd,
            tracks,
        })
    }
}

// =========================================================================
// 6. `PICTURE` (Type 6) — All 21 ID3v2 APIC Types & Validation (F11)
// =========================================================================

/// All 21 ID3v2 APIC picture types (`include/FLAC/format.h:739-762`).
#[cfg_attr(verus_only, verus_verify)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PictureType {
    Other,
    FileIconStandard,
    FileIcon,
    FrontCover,
    BackCover,
    LeafletPage,
    Media,
    LeadArtist,
    Artist,
    Conductor,
    Band,
    Composer,
    Lyricist,
    RecordingLocation,
    DuringRecording,
    DuringPerformance,
    VideoScreenCapture,
    Fish,
    Illustration,
    BandLogotype,
    PublisherLogotype,
}

#[cfg_attr(verus_only, verus_verify)]
impl PictureType {
    pub const fn as_u32(self) -> u32 {
        match self {
            Self::Other => 0,
            Self::FileIconStandard => 1,
            Self::FileIcon => 2,
            Self::FrontCover => 3,
            Self::BackCover => 4,
            Self::LeafletPage => 5,
            Self::Media => 6,
            Self::LeadArtist => 7,
            Self::Artist => 8,
            Self::Conductor => 9,
            Self::Band => 10,
            Self::Composer => 11,
            Self::Lyricist => 12,
            Self::RecordingLocation => 13,
            Self::DuringRecording => 14,
            Self::DuringPerformance => 15,
            Self::VideoScreenCapture => 16,
            Self::Fish => 17,
            Self::Illustration => 18,
            Self::BandLogotype => 19,
            Self::PublisherLogotype => 20,
        }
    }

    pub const fn from_u32(v: u32) -> Option<Self> {
        match v {
            0 => Some(Self::Other),
            1 => Some(Self::FileIconStandard),
            2 => Some(Self::FileIcon),
            3 => Some(Self::FrontCover),
            4 => Some(Self::BackCover),
            5 => Some(Self::LeafletPage),
            6 => Some(Self::Media),
            7 => Some(Self::LeadArtist),
            8 => Some(Self::Artist),
            9 => Some(Self::Conductor),
            10 => Some(Self::Band),
            11 => Some(Self::Composer),
            12 => Some(Self::Lyricist),
            13 => Some(Self::RecordingLocation),
            14 => Some(Self::DuringRecording),
            15 => Some(Self::DuringPerformance),
            16 => Some(Self::VideoScreenCapture),
            17 => Some(Self::Fish),
            18 => Some(Self::Illustration),
            19 => Some(Self::BandLogotype),
            20 => Some(Self::PublisherLogotype),
            _ => None,
        }
    }

    /// Maps unknown APIC type codes `>= 21` to `PictureType::Other` (0) per `stream_decoder.c:2225-2228`.
    pub const fn from_u32_lossy(v: u32) -> Self {
        match Self::from_u32(v) {
            Some(t) => t,
            None => Self::Other,
        }
    }

    /// Exact upstream display strings (`src/libFLAC/format.c:185-207`).
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Other => "Other",
            Self::FileIconStandard => "32x32 pixels 'file icon' (PNG only)",
            Self::FileIcon => "Other file icon",
            Self::FrontCover => "Cover (front)",
            Self::BackCover => "Cover (back)",
            Self::LeafletPage => "Leaflet page",
            Self::Media => "Media (e.g. label side of CD)",
            Self::LeadArtist => "Lead artist/lead performer/soloist",
            Self::Artist => "Artist/performer",
            Self::Conductor => "Conductor",
            Self::Band => "Band/Orchestra",
            Self::Composer => "Composer",
            Self::Lyricist => "Lyricist/text writer",
            Self::RecordingLocation => "Recording Location",
            Self::DuringRecording => "During recording",
            Self::DuringPerformance => "During performance",
            Self::VideoScreenCapture => "Movie/video screen capture",
            Self::Fish => "A bright coloured fish",
            Self::Illustration => "Illustration",
            Self::BandLogotype => "Band/artist logotype",
            Self::PublisherLogotype => "Publisher/Studio logotype",
        }
    }
}

/// FLAC `PICTURE` metadata block.
#[cfg_attr(verus_only, verus_verify)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Picture {
    pub picture_type: PictureType,
    pub mime_type: Vec<u8>,
    pub description: Vec<u8>,
    pub width: u32,
    pub height: u32,
    pub depth: u32,
    pub colors: u32,
    pub data: Vec<u8>,
}

#[cfg_attr(verus_only, verus_verify)]
impl Picture {
    /// Exact port of `FLAC__format_picture_is_legal` (`src/libFLAC/format.c:501-523`).
    pub fn is_legal(&self) -> Result<(), &'static str> {
        let n = self.mime_type.len();
        let mut i: usize = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant 0 <= i <= n, n == self.mime_type@.len(),
            decreases n - i,
        ))]
        while i < n {
            let b = self.mime_type[i];
            if b < 0x20 || b > 0x7E {
                return Err(
                    "MIME type string must contain only printable ASCII characters (0x20-0x7e)",
                );
            }
            i += 1;
        }
        if !VorbisComment::entry_value_is_legal(self.description.as_slice()) {
            return Err("description string must be valid UTF-8");
        }
        Ok(())
    }

    #[cfg_attr(verus_only, verus_spec(res =>
        ensures res.is_ok() ==> res.unwrap() <= MAX_METADATA_BLOCK_LENGTH,
    ))]
    pub fn byte_length(&self) -> Result<u32, CoreError> {
        let max_len = MAX_METADATA_BLOCK_LENGTH as u64;
        let m = self.mime_type.len() as u64;
        let d = self.description.len() as u64;
        let p = self.data.len() as u64;
        if m > max_len || d > max_len || p > max_len {
            return Err(CoreError::BadMetadata);
        }
        let total = 32u64 + m + d + p;
        if total > max_len {
            return Err(CoreError::BadMetadata);
        }
        Ok(total as u32)
    }

    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(bw).wf(),
        ensures final(bw).wf(),
    ))]
    pub fn encode(&self, bw: &mut BitWriter) -> Result<(), CoreError> {
        let _ = self.byte_length()?;
        bw.write_bits(self.picture_type.as_u32(), 32)?;
        bw.write_bits(self.mime_type.len() as u32, 32)?;
        bw.write_bytes(self.mime_type.as_slice());
        bw.write_bits(self.description.len() as u32, 32)?;
        bw.write_bytes(self.description.as_slice());
        bw.write_bits(self.width, 32)?;
        bw.write_bits(self.height, 32)?;
        bw.write_bits(self.depth, 32)?;
        bw.write_bits(self.colors, 32)?;
        bw.write_bits(self.data.len() as u32, 32)?;
        bw.write_bytes(self.data.as_slice());
        Ok(())
    }

    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(br).wf(),
        ensures
            final(br).wf(),
            final(br).data_spec() =~= old(br).data_spec(),
            res.is_err() ==> *final(br) == *old(br),
    ))]
    pub fn decode(br: &mut BitReader<'_>, length: u32) -> Result<Self, CoreError> {
        if length < 32 || length > MAX_METADATA_BLOCK_LENGTH {
            return Err(CoreError::BadMetadata);
        }
        if !has_remaining_bytes(br, length as usize) {
            return Err(CoreError::UnexpectedEof);
        }
        let saved = *br;
        let mut rem = length;
        let raw_type = match br.read_bits(32) {
            Ok(v) => v,
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };
        let picture_type = PictureType::from_u32_lossy(raw_type);
        rem -= 4;

        let mime_len = match br.read_bits(32) {
            Ok(v) => v,
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };
        rem -= 4;
        if mime_len > rem {
            *br = saved;
            return Err(CoreError::BadMetadata);
        }
        rem -= mime_len;
        let mime_type = match read_exact_vec(br, mime_len as usize) {
            Ok(v) => v,
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };

        if rem < 4 {
            *br = saved;
            return Err(CoreError::BadMetadata);
        }
        let desc_len = match br.read_bits(32) {
            Ok(v) => v,
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };
        rem -= 4;
        if desc_len > rem {
            *br = saved;
            return Err(CoreError::BadMetadata);
        }
        rem -= desc_len;
        let description = match read_exact_vec(br, desc_len as usize) {
            Ok(v) => v,
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };

        if rem < 20 {
            *br = saved;
            return Err(CoreError::BadMetadata);
        }
        let width = match br.read_bits(32) {
            Ok(v) => v,
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };
        let height = match br.read_bits(32) {
            Ok(v) => v,
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };
        let depth = match br.read_bits(32) {
            Ok(v) => v,
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };
        let colors = match br.read_bits(32) {
            Ok(v) => v,
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };
        let data_len = match br.read_bits(32) {
            Ok(v) => v,
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };
        rem -= 20;
        if data_len > rem {
            *br = saved;
            return Err(CoreError::BadMetadata);
        }
        rem -= data_len;
        let data = match read_exact_vec(br, data_len as usize) {
            Ok(v) => v,
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };
        if rem != 0 {
            *br = saved;
            return Err(CoreError::BadMetadata);
        }
        Ok(Self {
            picture_type,
            mime_type,
            description,
            width,
            height,
            depth,
            colors,
            data,
        })
    }
}

// =========================================================================
// Unified `MetadataBlock` Enum (All 7 Types + `Unknown`)
// =========================================================================

#[cfg_attr(verus_only, verus_verify)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MetadataBlock {
    StreamInfo(StreamInfo),
    Padding(u32),
    Application(Application),
    SeekTable(SeekTable),
    VorbisComment(VorbisComment),
    CueSheet(CueSheet),
    Picture(Picture),
    Unknown { block_type: u8, data: Vec<u8> },
}

#[cfg_attr(verus_only, verus_verify)]
impl MetadataBlock {
    pub fn block_type(&self) -> MetadataBlockType {
        match self {
            Self::StreamInfo(_) => MetadataBlockType::StreamInfo,
            Self::Padding(_) => MetadataBlockType::Padding,
            Self::Application(_) => MetadataBlockType::Application,
            Self::SeekTable(_) => MetadataBlockType::SeekTable,
            Self::VorbisComment(_) => MetadataBlockType::VorbisComment,
            Self::CueSheet(_) => MetadataBlockType::CueSheet,
            Self::Picture(_) => MetadataBlockType::Picture,
            Self::Unknown { block_type, .. } => MetadataBlockType::Unknown(*block_type),
        }
    }

    #[cfg_attr(verus_only, verus_spec(res =>
        ensures res.is_ok() ==> res.unwrap() <= MAX_METADATA_BLOCK_LENGTH,
    ))]
    pub fn byte_length(&self) -> Result<u32, CoreError> {
        match self {
            Self::StreamInfo(si) => {
                if si.min_framesize > MAX_METADATA_BLOCK_LENGTH
                    || si.max_framesize > MAX_METADATA_BLOCK_LENGTH
                    || si.sample_rate > MAX_SAMPLE_RATE
                    || si.channels < 1
                    || si.channels > MAX_CHANNELS
                    || si.bits_per_sample < 1
                    || si.bits_per_sample > MAX_BITS_PER_SAMPLE
                {
                    Err(CoreError::BadMetadata)
                } else {
                    Ok(STREAMINFO_LENGTH as u32)
                }
            }
            Self::Padding(len) => {
                if *len > MAX_METADATA_BLOCK_LENGTH {
                    Err(CoreError::BadMetadata)
                } else {
                    Ok(*len)
                }
            }
            Self::Application(a) => {
                if a.data.len() > (MAX_METADATA_BLOCK_LENGTH as usize) - 4 {
                    Err(CoreError::BadMetadata)
                } else {
                    Ok((a.data.len() + 4) as u32)
                }
            }
            Self::SeekTable(st) => {
                if st.points.len() > MAX_SEEKTABLE_POINTS {
                    Err(CoreError::BadMetadata)
                } else {
                    Ok((st.points.len() * SEEKPOINT_LENGTH) as u32)
                }
            }
            Self::VorbisComment(vc) => vc.byte_length(),
            Self::CueSheet(cs) => cs.byte_length(),
            Self::Picture(pic) => pic.byte_length(),
            Self::Unknown { block_type, data } => {
                if *block_type < 7
                    || *block_type > MAX_METADATA_TYPE_CODE
                    || data.len() > MAX_METADATA_BLOCK_LENGTH as usize
                {
                    Err(CoreError::BadMetadata)
                } else {
                    Ok(data.len() as u32)
                }
            }
        }
    }

    /// Encodes the 4-byte metadata block header followed by its body.
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(bw).wf(),
        ensures final(bw).wf(),
    ))]
    pub fn encode(&self, is_last: bool, bw: &mut BitWriter) -> Result<(), CoreError> {
        let length = self.byte_length()?;
        let hdr = MetadataBlockHeader {
            is_last,
            block_type: self.block_type(),
            length,
        };
        hdr.encode(bw)?;
        match self {
            Self::StreamInfo(si) => si.encode(bw),
            Self::Padding(_) => {
                bw.write_zeroes(length * 8);
                Ok(())
            }
            Self::Application(a) => a.encode(bw),
            Self::SeekTable(st) => st.encode(bw),
            Self::VorbisComment(vc) => vc.encode(bw),
            Self::CueSheet(cs) => cs.encode(bw),
            Self::Picture(pic) => pic.encode(bw),
            Self::Unknown { data, .. } => {
                bw.write_bytes(data.as_slice());
                Ok(())
            }
        }
    }

    /// Decodes a complete metadata block (header + body), returning `(block, is_last)`. Atomic on error.
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(br).wf(),
        ensures
            final(br).wf(),
            final(br).data_spec() =~= old(br).data_spec(),
            res.is_err() ==> *final(br) == *old(br),
    ))]
    pub fn decode(br: &mut BitReader<'_>) -> Result<(Self, bool), CoreError> {
        let saved = *br;
        let hdr = MetadataBlockHeader::decode(br)?;
        let block = match hdr.block_type {
            MetadataBlockType::StreamInfo => match StreamInfo::decode(br, hdr.length) {
                Ok(v) => Self::StreamInfo(v),
                Err(e) => {
                    *br = saved;
                    return Err(e);
                }
            },
            MetadataBlockType::Padding => match br.skip_bytes(hdr.length as usize) {
                Ok(()) => Self::Padding(hdr.length),
                Err(e) => {
                    *br = saved;
                    return Err(e);
                }
            },
            MetadataBlockType::Application => match Application::decode(br, hdr.length) {
                Ok(v) => Self::Application(v),
                Err(e) => {
                    *br = saved;
                    return Err(e);
                }
            },
            MetadataBlockType::SeekTable => match SeekTable::decode(br, hdr.length) {
                Ok(v) => Self::SeekTable(v),
                Err(e) => {
                    *br = saved;
                    return Err(e);
                }
            },
            MetadataBlockType::VorbisComment => match VorbisComment::decode(br, hdr.length) {
                Ok(v) => Self::VorbisComment(v),
                Err(e) => {
                    *br = saved;
                    return Err(e);
                }
            },
            MetadataBlockType::CueSheet => match CueSheet::decode(br, hdr.length) {
                Ok(v) => Self::CueSheet(v),
                Err(e) => {
                    *br = saved;
                    return Err(e);
                }
            },
            MetadataBlockType::Picture => match Picture::decode(br, hdr.length) {
                Ok(v) => Self::Picture(v),
                Err(e) => {
                    *br = saved;
                    return Err(e);
                }
            },
            MetadataBlockType::Unknown(code) => match read_exact_vec(br, hdr.length as usize) {
                Ok(data) => Self::Unknown {
                    block_type: code,
                    data,
                },
                Err(e) => {
                    *br = saved;
                    return Err(e);
                }
            },
        };
        Ok((block, hdr.is_last))
    }
}

// =========================================================================
// 7. Streamable Subset Specifications, Predicates & 0-Gap Soundness Proofs (F18)
// =========================================================================

verus! {

pub open spec fn sample_rate_is_valid_spec(sr: u32) -> bool {
    sr <= MAX_SAMPLE_RATE
}

pub open spec fn sample_rate_is_subset_spec(sr: u32) -> bool {
    sr <= MAX_SAMPLE_RATE
        && sr < SUBSET_MAX_SAMPLE_RATE_EXCLUSIVE
        && (sr < 65_536u32 || sr % 10u32 == 0u32)
}

pub open spec fn blocksize_is_subset_spec(bs: u32, sr: u32) -> bool {
    bs <= SUBSET_MAX_BLOCK_SIZE && (sr <= 48_000u32 ==> bs <= SUBSET_MAX_BLOCK_SIZE_48000HZ)
}

pub open spec fn bits_per_sample_is_subset_spec(bps: u8) -> bool {
    bps == 8u8 || bps == 12u8 || bps == 16u8 || bps == 20u8 || bps == 24u8 || bps == 32u8
}

pub open spec fn is_subset_stream_spec(
    blocksize: u32,
    sample_rate: u32,
    channels: u8,
    bits_per_sample: u8,
    max_lpc_order: u8,
    max_rice_partition_order: u8,
) -> bool {
    blocksize >= MIN_BLOCK_SIZE
        && blocksize_is_subset_spec(blocksize, sample_rate)
        && sample_rate_is_subset_spec(sample_rate)
        && 1u8 <= channels && channels <= MAX_CHANNELS
        && bits_per_sample_is_subset_spec(bits_per_sample)
        && max_lpc_order <= MAX_LPC_ORDER
        && (sample_rate <= 48_000u32 ==> max_lpc_order <= SUBSET_MAX_LPC_ORDER_48000HZ)
        && max_rice_partition_order <= SUBSET_MAX_RICE_PARTITION_ORDER
}

pub open spec fn encode_blocksize_code_spec(bs: u32) -> u8 {
    if bs == 192u32 { 1u8 }
    else if bs == 576u32 { 2u8 }
    else if bs == 1_152u32 { 3u8 }
    else if bs == 2_304u32 { 4u8 }
    else if bs == 4_608u32 { 5u8 }
    else if bs == 256u32 { 8u8 }
    else if bs == 512u32 { 9u8 }
    else if bs == 1_024u32 { 10u8 }
    else if bs == 2_048u32 { 11u8 }
    else if bs == 4_096u32 { 12u8 }
    else if bs == 8_192u32 { 13u8 }
    else if bs == 16_384u32 { 14u8 }
    else if bs == 32_768u32 { 15u8 }
    else if bs >= 1u32 && bs <= 256u32 { 6u8 }
    else if bs >= 1u32 && bs <= MAX_BLOCK_SIZE { 7u8 }
    else { 0u8 }
}

/// Exact upstream priority order (`stream_encoder_framing.c:291-313`):
/// table `1..=11` -> code `12` (`kHz`) -> code `14` (`10 Hz`) BEFORE code `13` (`Hz`) -> code `0`.
pub open spec fn encode_sample_rate_code_spec(sr: u32) -> u8 {
    if sr == 88_200u32 { 1u8 }
    else if sr == 176_400u32 { 2u8 }
    else if sr == 192_000u32 { 3u8 }
    else if sr == 8_000u32 { 4u8 }
    else if sr == 16_000u32 { 5u8 }
    else if sr == 22_050u32 { 6u8 }
    else if sr == 24_000u32 { 7u8 }
    else if sr == 32_000u32 { 8u8 }
    else if sr == 44_100u32 { 9u8 }
    else if sr == 48_000u32 { 10u8 }
    else if sr == 96_000u32 { 11u8 }
    else if sr <= 255_000u32 && sr % 1_000u32 == 0u32 { 12u8 }
    else if sr <= 655_350u32 && sr % 10u32 == 0u32 { 14u8 }
    else if sr <= 65_535u32 { 13u8 }
    else { 0u8 }
}

pub open spec fn encode_bps_code_spec(bps: u8) -> u8 {
    if bps == 8u8 { 1u8 }
    else if bps == 12u8 { 2u8 }
    else if bps == 16u8 { 4u8 }
    else if bps == 20u8 { 5u8 }
    else if bps == 24u8 { 6u8 }
    else if bps == 32u8 { 7u8 }
    else { 0u8 }
}

/// Proves every Subset sample rate encodes self-contained in the frame header (code in `1..=14`,
/// never `0` STREAMINFO fallback and never `15` invalid), and its optional hint reconstructs `sr` exactly.
pub proof fn lemma_subset_sample_rate_self_contained(sr: u32)
    requires
        sample_rate_is_subset_spec(sr),
    ensures
        encode_sample_rate_code_spec(sr) != 0u8,
        encode_sample_rate_code_spec(sr) != 15u8,
        encode_sample_rate_code_spec(sr) == 12u8 ==> ((sr / 1_000u32) * 1_000u32 == sr && sr / 1_000u32 <= 255u32),
        encode_sample_rate_code_spec(sr) == 13u8 ==> sr <= 65_535u32,
        encode_sample_rate_code_spec(sr) == 14u8 ==> ((sr / 10u32) * 10u32 == sr && sr / 10u32 <= 65_535u32),
{
    if sr >= 65_536u32 {
        assert(sr % 10u32 == 0u32);
        assert(sr <= 655_350u32);
    }
}

/// Proves every Subset bit depth encodes self-contained in the frame header (never `0` or reserved `3`).
pub proof fn lemma_subset_bps_self_contained(bps: u8)
    requires
        bits_per_sample_is_subset_spec(bps),
    ensures
        encode_bps_code_spec(bps) != 0u8,
        encode_bps_code_spec(bps) != 3u8,
{
}

/// Streamable Subset Soundness Theorem:
/// Any stream parameters passing `is_subset_stream` are guaranteed to encode completely
/// self-contained frame headers (independent of STREAMINFO) and satisfy all RFC 9639 §7 bounds.
pub proof fn lemma_subset_stream_soundness(
    blocksize: u32,
    sample_rate: u32,
    channels: u8,
    bits_per_sample: u8,
    max_lpc_order: u8,
    max_rice_partition_order: u8,
)
    requires
        is_subset_stream_spec(
            blocksize,
            sample_rate,
            channels,
            bits_per_sample,
            max_lpc_order,
            max_rice_partition_order,
        ),
    ensures
        encode_blocksize_code_spec(blocksize) != 0u8,
        encode_sample_rate_code_spec(sample_rate) != 0u8,
        encode_sample_rate_code_spec(sample_rate) != 15u8,
        encode_bps_code_spec(bits_per_sample) != 0u8,
        encode_bps_code_spec(bits_per_sample) != 3u8,
        sample_rate <= 48_000u32 ==> (blocksize <= 4_608u32 && max_lpc_order <= 12u8),
        blocksize <= 16_384u32,
        max_rice_partition_order <= 8u8,
{
    lemma_subset_sample_rate_self_contained(sample_rate);
    lemma_subset_bps_self_contained(bits_per_sample);
}

} // verus!

#[cfg_attr(verus_only, verus_spec(r => ensures r == encode_blocksize_code_spec(bs)))]
#[inline]
fn encode_blocksize_code(bs: u32) -> u8 {
    match bs {
        192 => 1,
        576 => 2,
        1_152 => 3,
        2_304 => 4,
        4_608 => 5,
        256 => 8,
        512 => 9,
        1_024 => 10,
        2_048 => 11,
        4_096 => 12,
        8_192 => 13,
        16_384 => 14,
        32_768 => 15,
        1..=255 => 6,
        257..=MAX_BLOCK_SIZE => 7,
        _ => 0,
    }
}

#[cfg_attr(verus_only, verus_spec(r => ensures r == encode_sample_rate_code_spec(sr)))]
#[inline]
fn encode_sample_rate_code(sr: u32) -> u8 {
    match sr {
        88_200 => 1,
        176_400 => 2,
        192_000 => 3,
        8_000 => 4,
        16_000 => 5,
        22_050 => 6,
        24_000 => 7,
        32_000 => 8,
        44_100 => 9,
        48_000 => 10,
        96_000 => 11,
        _ if sr <= 255_000 && sr % 1_000 == 0 => 12,
        _ if sr <= 655_350 && sr % 10 == 0 => 14,
        _ if sr <= 65_535 => 13,
        _ => 0,
    }
}

#[cfg_attr(verus_only, verus_spec(r => ensures r == encode_bps_code_spec(bps)))]
#[inline]
fn encode_bps_code(bps: u8) -> u8 {
    match bps {
        8 => 1,
        12 => 2,
        16 => 4,
        20 => 5,
        24 => 6,
        32 => 7,
        _ => 0,
    }
}

#[cfg_attr(verus_only, verus_spec(r => ensures r == sample_rate_is_valid_spec(sr)))]
pub const fn sample_rate_is_valid(sr: u32) -> bool {
    sr <= MAX_SAMPLE_RATE
}

#[cfg_attr(verus_only, verus_spec(r => ensures r == sample_rate_is_subset_spec(sr)))]
pub const fn sample_rate_is_subset(sr: u32) -> bool {
    sr < SUBSET_MAX_SAMPLE_RATE_EXCLUSIVE && (sr < 65_536 || sr % 10 == 0)
}

#[cfg_attr(verus_only, verus_spec(r => ensures r == blocksize_is_subset_spec(bs, sr)))]
pub const fn blocksize_is_subset(bs: u32, sr: u32) -> bool {
    bs <= SUBSET_MAX_BLOCK_SIZE && (sr > 48_000 || bs <= SUBSET_MAX_BLOCK_SIZE_48000HZ)
}

#[cfg_attr(verus_only, verus_spec(r => ensures r == bits_per_sample_is_subset_spec(bps)))]
pub const fn bits_per_sample_is_subset(bps: u8) -> bool {
    matches!(bps, 8 | 12 | 16 | 20 | 24 | 32)
}

/// Checks whether stream encoding parameters conform to the RFC 9639 Streamable Subset.
#[cfg_attr(verus_only, verus_spec(r =>
    ensures r == is_subset_stream_spec(blocksize, sample_rate, channels, bits_per_sample, max_lpc_order, max_rice_partition_order),
))]
pub const fn is_subset_stream(
    blocksize: u32,
    sample_rate: u32,
    channels: u8,
    bits_per_sample: u8,
    max_lpc_order: u8,
    max_rice_partition_order: u8,
) -> bool {
    blocksize >= MIN_BLOCK_SIZE
        && blocksize_is_subset(blocksize, sample_rate)
        && sample_rate_is_subset(sample_rate)
        && channels >= 1
        && channels <= MAX_CHANNELS
        && bits_per_sample_is_subset(bits_per_sample)
        && max_lpc_order <= MAX_LPC_ORDER
        && (sample_rate > 48_000 || max_lpc_order <= SUBSET_MAX_LPC_ORDER_48000HZ)
        && max_rice_partition_order <= SUBSET_MAX_RICE_PARTITION_ORDER
}

/// Upstream `FLAC__format_get_max_rice_partition_order_from_blocksize` (`format.c:540-548`).
#[cfg_attr(verus_only, verus_spec(r => ensures r <= MAX_RICE_PARTITION_ORDER as u32))]
pub fn max_rice_partition_order_from_blocksize(mut blocksize: u32) -> u32 {
    if blocksize == 0 {
        return 0;
    }
    let mut order: u32 = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant 0 <= order <= MAX_RICE_PARTITION_ORDER as u32, blocksize > 0,
        decreases blocksize,
    ))]
    while (blocksize & 1) == 0 && order < MAX_RICE_PARTITION_ORDER as u32 {
        proof! {
            assert((blocksize > 0u32 && (blocksize & 1u32) == 0u32) ==>
                ((blocksize >> 1u32) > 0u32 && (blocksize >> 1u32) < blocksize)) by (bit_vector);
        }
        order += 1;
        blocksize >>= 1;
    }
    order
}

/// Upstream `FLAC__format_get_max_rice_partition_order_from_blocksize_limited_max_and_predictor_order` (`format.c:550-563`).
#[cfg_attr(verus_only, verus_spec(r => ensures r <= limit && r <= MAX_RICE_PARTITION_ORDER as u32))]
pub fn max_rice_partition_order_for_predictor(
    limit: u32,
    blocksize: u32,
    predictor_order: u32,
) -> u32 {
    let mut order = if limit > MAX_RICE_PARTITION_ORDER as u32 {
        MAX_RICE_PARTITION_ORDER as u32
    } else {
        limit
    };
    #[cfg_attr(verus_only, verus_spec(
        invariant order <= limit && order <= MAX_RICE_PARTITION_ORDER as u32,
        decreases order,
    ))]
    while order > 0 && (blocksize >> order) <= predictor_order {
        order -= 1;
    }
    order
}

// =========================================================================
// 8. `FrameHeader` & `FrameFooter` (F12)
// =========================================================================

/// Coded frame number (fixed-blocksize, 31-bit) or sample number (variable-blocksize, 36-bit).
#[cfg_attr(verus_only, verus_verify)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FrameNumber {
    Frame(u32),
    Sample(u64),
}

/// FLAC frame header (6..=16 bytes, protected by CRC-8).
#[cfg_attr(verus_only, verus_verify)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FrameHeader {
    pub blocksize: u32,
    pub sample_rate: u32,
    pub channels: u8,
    pub channel_assignment: ChannelAssignment,
    pub bits_per_sample: u8,
    pub number: FrameNumber,
    pub crc: u8,
}

verus! {

pub open spec fn u16_be_bytes_spec(v: u16) -> Seq<u8> {
    seq![(v >> 8u16) as u8, (v & 0xFFu16) as u8]
}

pub proof fn lemma_u16_bits_eq_bytes(v: u16)
    ensures
        uint_to_bits(v as u64, 16nat) =~= bytes_to_bits(u16_be_bytes_spec(v)),
{
    let hi: u8 = (v >> 8u16) as u8;
    let lo: u8 = (v & 0xFFu16) as u8;
    assert(u16_be_bytes_spec(v) =~= seq![hi] + seq![lo]);
    lemma_bytes_to_bits_concat(seq![hi], seq![lo]);
    lemma_bytes_to_bits_single(hi);
    lemma_bytes_to_bits_single(lo);
    lemma_byte_bits_prefix_eq_uint(hi);
    lemma_byte_bits_prefix_eq_uint(lo);
    let lhs = uint_to_bits(v as u64, 16nat);
    let rhs = uint_to_bits(hi as u64, 8nat) + uint_to_bits(lo as u64, 8nat);
    assert(lhs.len() == 16 && rhs.len() == 16);
    assert forall|i: int| 0 <= i < 16 implies lhs[i] == rhs[i] by {
        if i < 8 {
            let s16: u64 = (15 - i) as u64;
            let s8: u64 = (7 - i) as u64;
            assert(
                s8 < 8u64 && s16 == add(s8, 8u64) && hi == ((v >> 8u16) as u8)
                ==> ((((v as u64) >> s16) & 1u64) != 0u64) == ((((hi as u64) >> s8) & 1u64) != 0u64)
            ) by (bit_vector);
        } else {
            let s8: u64 = (15 - i) as u64;
            assert(
                s8 < 8u64 && lo == ((v & 0xFFu16) as u8)
                ==> ((((v as u64) >> s8) & 1u64) != 0u64) == ((((lo as u64) >> s8) & 1u64) != 0u64)
            ) by (bit_vector);
        }
    };
}

pub proof fn lemma_bits_prefix_byte(b: u8, rest: Seq<bool>)
    ensures
        (bytes_to_bits(seq![b]) + rest).len() >= 8,
        (bytes_to_bits(seq![b]) + rest).subrange(0, 8) =~= byte_bits_prefix(b, 8nat),
        (bytes_to_bits(seq![b]) + rest).skip(8) =~= rest,
{
    lemma_bytes_to_bits_single(b);
    let s = bytes_to_bits(seq![b]) + rest;
    assert(bytes_to_bits(seq![b]).len() == 8);
    assert(s.subrange(0, 8) =~= bytes_to_bits(seq![b]));
    assert(s.skip(8) =~= rest);
}

pub proof fn lemma_u16_read_bits(v: u16, rest: Seq<bool>)
    ensures
        (bytes_to_bits(u16_be_bytes_spec(v)) + rest).len() >= 16,
        bits_to_nat((bytes_to_bits(u16_be_bytes_spec(v)) + rest).subrange(0, 16)) == v as nat,
        (bytes_to_bits(u16_be_bytes_spec(v)) + rest).skip(16) =~= rest,
        ((v as u32) & 0xFFFFu32) == (v as u32),
{
    lemma_u16_bits_eq_bytes(v);
    assert(((v as u64) >> 16u64) == 0u64) by (bit_vector);
    lemma_uint_to_bits_roundtrip(v as u64, 16nat);
    let s = bytes_to_bits(u16_be_bytes_spec(v)) + rest;
    assert(s.subrange(0, 16) =~= uint_to_bits(v as u64, 16nat));
    assert(s.skip(16) =~= rest);
    assert(((v as u32) & 0xFFFFu32) == (v as u32)) by (bit_vector);
}

pub open spec fn stream_info_opt_spec(si: Option<&StreamInfo>) -> Option<StreamInfo> {
    match si {
        Some(r) => Some(*r),
        None => None,
    }
}

pub open spec fn channel_assignment_code_spec(ca: ChannelAssignment) -> u8 {
    match ca {
        ChannelAssignment::Independent(n) => (n - 1) as u8,
        ChannelAssignment::LeftSide => 8u8,
        ChannelAssignment::RightSide => 9u8,
        ChannelAssignment::MidSide => 10u8,
    }
}

pub open spec fn frame_header_valid_encode_spec(h: FrameHeader) -> bool {
    1u32 <= h.blocksize && h.blocksize <= MAX_BLOCK_SIZE
        && h.sample_rate <= MAX_SAMPLE_RATE
        && 1u8 <= h.channels && h.channels <= MAX_CHANNELS
        && h.channel_assignment.channels_spec() == h.channels
        && 1u8 <= h.bits_per_sample && h.bits_per_sample <= MAX_BITS_PER_SAMPLE
        && match h.number {
            FrameNumber::Frame(n) => n < 0x8000_0000u32,
            FrameNumber::Sample(s) => s <= 0x000F_FFFF_FFFFu64,
        }
}

pub open spec fn frame_header_decode_compat_spec(
    h: FrameHeader,
    si_opt: Option<StreamInfo>,
) -> bool {
    frame_header_valid_encode_spec(h)
        && match si_opt {
            None => {
                encode_sample_rate_code_spec(h.sample_rate) != 0u8
                    && encode_bps_code_spec(h.bits_per_sample) != 0u8
            }
            Some(si) => {
                (encode_sample_rate_code_spec(h.sample_rate) == 0u8 ==> si.sample_rate == h.sample_rate)
                    && (encode_bps_code_spec(h.bits_per_sample) == 0u8 ==> si.bits_per_sample == h.bits_per_sample)
                    && (matches!(h.number, FrameNumber::Frame(_)) ==> si.min_blocksize == si.max_blocksize)
            }
        }
}

pub open spec fn frame_header_b0_spec() -> u8 {
    0xFFu8
}

pub open spec fn frame_header_b1_spec(h: FrameHeader) -> u8 {
    0xF8u8 | if matches!(h.number, FrameNumber::Sample(_)) { 1u8 } else { 0u8 }
}

pub open spec fn frame_header_b2_spec(h: FrameHeader) -> u8 {
    (encode_blocksize_code_spec(h.blocksize) << 4u8) | encode_sample_rate_code_spec(h.sample_rate)
}

pub open spec fn frame_header_b3_spec(h: FrameHeader) -> u8 {
    (channel_assignment_code_spec(h.channel_assignment) << 4u8)
        | (encode_bps_code_spec(h.bits_per_sample) << 1u8)
}

pub open spec fn frame_header_num_bytes_spec(h: FrameHeader) -> Seq<u8> {
    match h.number {
        FrameNumber::Frame(n) => utf8_u32_spec(n),
        FrameNumber::Sample(s) => utf8_u64_spec(s),
    }
}

pub open spec fn frame_header_bs_ext_bytes_spec(h: FrameHeader) -> Seq<u8> {
    let bs_code = encode_blocksize_code_spec(h.blocksize);
    if bs_code == 6u8 {
        seq![(h.blocksize - 1u32) as u8]
    } else if bs_code == 7u8 {
        u16_be_bytes_spec((h.blocksize - 1u32) as u16)
    } else {
        Seq::empty()
    }
}

pub open spec fn frame_header_sr_ext_bytes_spec(h: FrameHeader) -> Seq<u8> {
    let sr_code = encode_sample_rate_code_spec(h.sample_rate);
    if sr_code == 12u8 {
        seq![(h.sample_rate / 1_000u32) as u8]
    } else if sr_code == 13u8 {
        u16_be_bytes_spec(h.sample_rate as u16)
    } else if sr_code == 14u8 {
        u16_be_bytes_spec((h.sample_rate / 10u32) as u16)
    } else {
        Seq::empty()
    }
}

pub open spec fn frame_header_body_bytes_spec(h: FrameHeader) -> Seq<u8> {
    seq![
        frame_header_b0_spec(),
        frame_header_b1_spec(h),
        frame_header_b2_spec(h),
        frame_header_b3_spec(h),
    ] + frame_header_num_bytes_spec(h)
        + frame_header_bs_ext_bytes_spec(h)
        + frame_header_sr_ext_bytes_spec(h)
}

pub open spec fn frame_header_bytes_spec(h: FrameHeader) -> Seq<u8> {
    frame_header_body_bytes_spec(h).push(crc8_seq_spec(0u8, frame_header_body_bytes_spec(h)))
}

proof fn lemma_frame_header_bytes_bv(
    is_var: bool,
    bs_code: u8,
    sr_code: u8,
    ch_code: u8,
    bps_code: u8,
)
    requires
        1u8 <= bs_code && bs_code <= 15u8,
        sr_code <= 14u8,
        ch_code <= 10u8,
        bps_code <= 7u8,
    ensures
        ({
            let b1: u8 = 0xF8u8 | if is_var { 1u8 } else { 0u8 };
            let b2: u8 = (bs_code << 4u8) | sr_code;
            let b3: u8 = (ch_code << 4u8) | (bps_code << 1u8);
            (b1 & 0xFCu8) == 0xF8u8
                && (b1 & 0x02u8) == 0u8
                && (((b1 & 0x01u8) != 0u8) == is_var)
                && b2 != 0xFFu8
                && b3 != 0xFFu8
                && (b2 >> 4u8) == bs_code
                && (b2 & 0x0Fu8) == sr_code
                && (b3 >> 4u8) == ch_code
                && ((b3 & 0x0Eu8) >> 1u8) == bps_code
                && (b3 & 0x01u8) == 0u8
        }),
{
    let v: u8 = if is_var { 1u8 } else { 0u8 };
    assert(
        v <= 1u8
        && 1u8 <= bs_code && bs_code <= 15u8
        && sr_code <= 14u8
        && ch_code <= 10u8
        && bps_code <= 7u8
        ==> (
            (((0xF8u8 | v) & 0xFCu8) == 0xF8u8)
            && (((0xF8u8 | v) & 0x02u8) == 0u8)
            && (((0xF8u8 | v) & 0x01u8) == v)
            && (((bs_code << 4u8) | sr_code) != 0xFFu8)
            && (((ch_code << 4u8) | (bps_code << 1u8)) != 0xFFu8)
            && ((((bs_code << 4u8) | sr_code) >> 4u8) == bs_code)
            && ((((bs_code << 4u8) | sr_code) & 0x0Fu8) == sr_code)
            && ((((ch_code << 4u8) | (bps_code << 1u8)) >> 4u8) == ch_code)
            && (((((ch_code << 4u8) | (bps_code << 1u8)) & 0x0Eu8) >> 1u8) == bps_code)
            && ((((ch_code << 4u8) | (bps_code << 1u8)) & 0x01u8) == 0u8)
        )
    ) by (bit_vector);
}

pub proof fn lemma_frame_header_valid_facts(h: FrameHeader)
    requires
        frame_header_valid_encode_spec(h),
    ensures
        1u8 <= encode_blocksize_code_spec(h.blocksize) && encode_blocksize_code_spec(h.blocksize) <= 15u8,
        encode_sample_rate_code_spec(h.sample_rate) <= 14u8,
        channel_assignment_code_spec(h.channel_assignment) <= 10u8,
        encode_bps_code_spec(h.bits_per_sample) <= 7u8 && encode_bps_code_spec(h.bits_per_sample) != 3u8,
        encode_blocksize_code_spec(h.blocksize) == 6u8 ==> (1u32 <= h.blocksize && h.blocksize <= 255u32),
        encode_blocksize_code_spec(h.blocksize) == 7u8 ==> (257u32 <= h.blocksize && h.blocksize <= MAX_BLOCK_SIZE),
        encode_sample_rate_code_spec(h.sample_rate) == 12u8 ==> (h.sample_rate <= 255_000u32 && h.sample_rate % 1_000u32 == 0u32),
        encode_sample_rate_code_spec(h.sample_rate) == 13u8 ==> (h.sample_rate <= 65_535u32),
        encode_sample_rate_code_spec(h.sample_rate) == 14u8 ==> (h.sample_rate <= 655_350u32 && h.sample_rate % 10u32 == 0u32),
        frame_header_bytes_spec(h) =~=
            seq![frame_header_b0_spec()]
            + seq![frame_header_b1_spec(h)]
            + seq![frame_header_b2_spec(h)]
            + seq![frame_header_b3_spec(h)]
            + frame_header_num_bytes_spec(h)
            + frame_header_bs_ext_bytes_spec(h)
            + frame_header_sr_ext_bytes_spec(h)
            + seq![crc8_seq_spec(0u8, frame_header_body_bytes_spec(h))],
{
    let crc = crc8_seq_spec(0u8, frame_header_body_bytes_spec(h));
    assert(frame_header_body_bytes_spec(h).push(crc) =~= frame_header_body_bytes_spec(h) + seq![crc]);
    assert(
        seq![
            frame_header_b0_spec(),
            frame_header_b1_spec(h),
            frame_header_b2_spec(h),
            frame_header_b3_spec(h),
        ] =~= seq![frame_header_b0_spec()]
            + seq![frame_header_b1_spec(h)]
            + seq![frame_header_b2_spec(h)]
            + seq![frame_header_b3_spec(h)]
    );
}

pub open spec fn is_subset_frame_header_spec(h: FrameHeader) -> bool {
    h.blocksize >= 1u32
        && blocksize_is_subset_spec(h.blocksize, h.sample_rate)
        && sample_rate_is_subset_spec(h.sample_rate)
        && 1u8 <= h.channels && h.channels <= MAX_CHANNELS
        && h.channel_assignment.channels_spec() == h.channels
        && bits_per_sample_is_subset_spec(h.bits_per_sample)
}

/// Proves every Subset `FrameHeader` encodes self-contained (non-zero blocksize, sample rate, and bps codes).
pub proof fn lemma_subset_frame_header_soundness(h: FrameHeader)
    requires
        is_subset_frame_header_spec(h),
    ensures
        encode_blocksize_code_spec(h.blocksize) != 0u8,
        encode_sample_rate_code_spec(h.sample_rate) != 0u8,
        encode_sample_rate_code_spec(h.sample_rate) != 15u8,
        encode_bps_code_spec(h.bits_per_sample) != 0u8,
        encode_bps_code_spec(h.bits_per_sample) != 3u8,
{
    lemma_subset_sample_rate_self_contained(h.sample_rate);
    lemma_subset_bps_self_contained(h.bits_per_sample);
}

} // verus!

/// Checks whether a frame header conforms to the RFC 9639 Streamable Subset.
#[cfg_attr(verus_only, verus_spec(r => ensures r == is_subset_frame_header_spec(*h)))]
pub const fn is_subset_frame_header(h: &FrameHeader) -> bool {
    h.blocksize >= 1
        && blocksize_is_subset(h.blocksize, h.sample_rate)
        && sample_rate_is_subset(h.sample_rate)
        && h.channels >= 1
        && h.channels <= MAX_CHANNELS
        && h.channel_assignment.channels() == h.channels
        && bits_per_sample_is_subset(h.bits_per_sample)
}

#[cfg_attr(verus_only, verus_spec(res =>
    requires
        old(bw).wf(),
        bs_code == encode_blocksize_code_spec(blocksize),
        sr_code == encode_sample_rate_code_spec(sample_rate),
        1u32 <= blocksize && blocksize <= MAX_BLOCK_SIZE,
        sample_rate <= MAX_SAMPLE_RATE,
    ensures
        final(bw).wf(),
        res == Ok::<(), CoreError>(()),
        ({
            let bs_bytes = if bs_code == 6u8 {
                seq![(blocksize - 1u32) as u8]
            } else if bs_code == 7u8 {
                u16_be_bytes_spec((blocksize - 1u32) as u16)
            } else {
                Seq::empty()
            };
            let sr_bytes = if sr_code == 12u8 {
                seq![(sample_rate / 1_000u32) as u8]
            } else if sr_code == 13u8 {
                u16_be_bytes_spec(sample_rate as u16)
            } else if sr_code == 14u8 {
                u16_be_bytes_spec((sample_rate / 10u32) as u16)
            } else {
                Seq::empty()
            };
            final(bw).bits_spec() =~= old(bw).bits_spec() + bytes_to_bits(bs_bytes + sr_bytes)
        }),
))]
#[inline]
fn encode_frame_header_extensions(
    bw: &mut BitWriter,
    bs_code: u8,
    sr_code: u8,
    blocksize: u32,
    sample_rate: u32,
) -> Result<(), CoreError> {
    if bs_code == 6 {
        bw.write_byte((blocksize - 1) as u8);
        proof! {
            lemma_bytes_to_bits_single((blocksize - 1) as u8);
        }
    } else if bs_code == 7 {
        let ext = blocksize - 1;
        proof! {
            assert(ext <= 65_534u32 ==> ((ext as u64) >> 16u64) == 0u64) by (bit_vector);
            assert((ext as u16) as u64 == ext as u64);
            lemma_u16_bits_eq_bytes(ext as u16);
        }
        bw.write_bits(ext, 16)?;
    }

    if sr_code == 12 {
        bw.write_byte((sample_rate / 1_000) as u8);
        proof! {
            lemma_bytes_to_bits_single((sample_rate / 1_000) as u8);
        }
    } else if sr_code == 13 {
        let ext = sample_rate;
        proof! {
            assert(ext <= 65_535u32 ==> ((ext as u64) >> 16u64) == 0u64) by (bit_vector);
            assert((ext as u16) as u64 == ext as u64);
            lemma_u16_bits_eq_bytes(ext as u16);
        }
        bw.write_bits(ext, 16)?;
    } else if sr_code == 14 {
        let ext = sample_rate / 10;
        proof! {
            assert(ext <= 65_535u32 ==> ((ext as u64) >> 16u64) == 0u64) by (bit_vector);
            assert((ext as u16) as u64 == ext as u64);
            lemma_u16_bits_eq_bytes(ext as u16);
        }
        bw.write_bits(ext, 16)?;
    }

    proof! {
        let bs_bytes = if bs_code == 6u8 {
            seq![(blocksize - 1u32) as u8]
        } else if bs_code == 7u8 {
            u16_be_bytes_spec((blocksize - 1u32) as u16)
        } else {
            Seq::empty()
        };
        let sr_bytes = if sr_code == 12u8 {
            seq![(sample_rate / 1_000u32) as u8]
        } else if sr_code == 13u8 {
            u16_be_bytes_spec(sample_rate as u16)
        } else if sr_code == 14u8 {
            u16_be_bytes_spec((sample_rate / 10u32) as u16)
        } else {
            Seq::empty()
        };
        lemma_bytes_to_bits_concat(bs_bytes, sr_bytes);
    }
    Ok(())
}

#[cfg_attr(verus_only, verus_spec(res =>
    requires
        old(br).wf(),
    ensures
        final(br).wf(),
        final(br).data_spec() =~= old(br).data_spec(),
        res.is_err() ==> *final(br) == *old(br),
        forall|h: FrameHeader, suffix: Seq<bool>|
            frame_header_valid_encode_spec(h)
            && bs_code == encode_blocksize_code_spec(h.blocksize)
            && sr_code == encode_sample_rate_code_spec(h.sample_rate)
            && (bs_code != 6u8 && bs_code != 7u8 ==> init_blocksize == h.blocksize)
            && (sr_code != 12u8 && sr_code != 13u8 && sr_code != 14u8 ==> init_sample_rate == h.sample_rate)
            && old(br).remaining_bits_spec() =~= #[trigger] (
                bytes_to_bits(frame_header_bs_ext_bytes_spec(h) + frame_header_sr_ext_bytes_spec(h)) + suffix
            )
            ==> (
                res == Ok::<(u32, u32), CoreError>((h.blocksize, h.sample_rate))
                && final(br).remaining_bits_spec() =~= suffix
            ),
))]
#[inline]
fn decode_frame_header_extensions(
    br: &mut BitReader<'_>,
    bs_code: u8,
    sr_code: u8,
    init_blocksize: u32,
    init_sample_rate: u32,
) -> Result<(u32, u32), CoreError> {
    let saved = *br;
    let mut blocksize = init_blocksize;
    let mut sample_rate = init_sample_rate;

    proof! {
        assert forall|h: FrameHeader, suffix: Seq<bool>|
            frame_header_valid_encode_spec(h)
            && bs_code == encode_blocksize_code_spec(h.blocksize)
            && sr_code == encode_sample_rate_code_spec(h.sample_rate)
            && saved.remaining_bits_spec() =~= #[trigger] (
                bytes_to_bits(frame_header_bs_ext_bytes_spec(h) + frame_header_sr_ext_bytes_spec(h)) + suffix
            )
        implies (
            saved.remaining_bits_spec()
                =~= bytes_to_bits(frame_header_bs_ext_bytes_spec(h))
                    + (bytes_to_bits(frame_header_sr_ext_bytes_spec(h)) + suffix)
        ) by {
            lemma_bytes_to_bits_concat(frame_header_bs_ext_bytes_spec(h), frame_header_sr_ext_bytes_spec(h));
        };
    }

    if bs_code == 6 {
        proof! {
            assert forall|h: FrameHeader, suffix: Seq<bool>|
                frame_header_valid_encode_spec(h)
                && bs_code == encode_blocksize_code_spec(h.blocksize)
                && sr_code == encode_sample_rate_code_spec(h.sample_rate)
                && saved.remaining_bits_spec() =~= #[trigger] (
                    bytes_to_bits(frame_header_bs_ext_bytes_spec(h) + frame_header_sr_ext_bytes_spec(h)) + suffix
                )
            implies br.remaining_bits_spec().len() >= 8 by {
                lemma_frame_header_valid_facts(h);
                lemma_bits_prefix_byte((h.blocksize - 1u32) as u8, bytes_to_bits(frame_header_sr_ext_bytes_spec(h)) + suffix);
            };
        }
        let v = match br.read_byte() {
            Ok(b) => b as u32,
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };
        blocksize = v + 1;
        proof! {
            assert forall|h: FrameHeader, suffix: Seq<bool>|
                frame_header_valid_encode_spec(h)
                && bs_code == encode_blocksize_code_spec(h.blocksize)
                && sr_code == encode_sample_rate_code_spec(h.sample_rate)
                && saved.remaining_bits_spec() =~= #[trigger] (
                    bytes_to_bits(frame_header_bs_ext_bytes_spec(h) + frame_header_sr_ext_bytes_spec(h)) + suffix
                )
            implies (
                blocksize == h.blocksize
                && br.remaining_bits_spec() =~= bytes_to_bits(frame_header_sr_ext_bytes_spec(h)) + suffix
            ) by {
                lemma_frame_header_valid_facts(h);
                let eb = (h.blocksize - 1u32) as u8;
                lemma_bits_prefix_byte(eb, bytes_to_bits(frame_header_sr_ext_bytes_spec(h)) + suffix);
                lemma_byte_eq_from_bits(v as u8, eb);
            };
        }
    } else if bs_code == 7 {
        proof! {
            assert forall|h: FrameHeader, suffix: Seq<bool>|
                frame_header_valid_encode_spec(h)
                && bs_code == encode_blocksize_code_spec(h.blocksize)
                && sr_code == encode_sample_rate_code_spec(h.sample_rate)
                && saved.remaining_bits_spec() =~= #[trigger] (
                    bytes_to_bits(frame_header_bs_ext_bytes_spec(h) + frame_header_sr_ext_bytes_spec(h)) + suffix
                )
            implies br.remaining_bits_spec().len() >= 16 by {
                lemma_frame_header_valid_facts(h);
                lemma_u16_read_bits((h.blocksize - 1u32) as u16, bytes_to_bits(frame_header_sr_ext_bytes_spec(h)) + suffix);
            };
        }
        let v = match br.read_bits(16) {
            Ok(x) => {
                proof! { assert((x & 0xFFFFu32) <= 0xFFFFu32) by (bit_vector); }
                x & 0xFFFF
            }
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };
        let bs = v + 1;
        proof! {
            assert forall|h: FrameHeader, suffix: Seq<bool>|
                frame_header_valid_encode_spec(h)
                && bs_code == encode_blocksize_code_spec(h.blocksize)
                && sr_code == encode_sample_rate_code_spec(h.sample_rate)
                && saved.remaining_bits_spec() =~= #[trigger] (
                    bytes_to_bits(frame_header_bs_ext_bytes_spec(h) + frame_header_sr_ext_bytes_spec(h)) + suffix
                )
            implies (
                bs == h.blocksize
                && bs <= MAX_BLOCK_SIZE
                && br.remaining_bits_spec() =~= bytes_to_bits(frame_header_sr_ext_bytes_spec(h)) + suffix
            ) by {
                lemma_frame_header_valid_facts(h);
                lemma_u16_read_bits((h.blocksize - 1u32) as u16, bytes_to_bits(frame_header_sr_ext_bytes_spec(h)) + suffix);
            };
        }
        if bs > MAX_BLOCK_SIZE {
            *br = saved;
            return Err(CoreError::BadHeader);
        }
        blocksize = bs;
    }

    if sr_code == 12 {
        proof! {
            assert forall|h: FrameHeader, suffix: Seq<bool>|
                frame_header_valid_encode_spec(h)
                && bs_code == encode_blocksize_code_spec(h.blocksize)
                && sr_code == encode_sample_rate_code_spec(h.sample_rate)
                && saved.remaining_bits_spec() =~= #[trigger] (
                    bytes_to_bits(frame_header_bs_ext_bytes_spec(h) + frame_header_sr_ext_bytes_spec(h)) + suffix
                )
            implies br.remaining_bits_spec().len() >= 8 by {
                lemma_frame_header_valid_facts(h);
                lemma_bits_prefix_byte((h.sample_rate / 1_000u32) as u8, suffix);
            };
        }
        let v = match br.read_byte() {
            Ok(b) => b as u32,
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };
        sample_rate = v * 1_000;
        proof! {
            assert forall|h: FrameHeader, suffix: Seq<bool>|
                frame_header_valid_encode_spec(h)
                && bs_code == encode_blocksize_code_spec(h.blocksize)
                && sr_code == encode_sample_rate_code_spec(h.sample_rate)
                && saved.remaining_bits_spec() =~= #[trigger] (
                    bytes_to_bits(frame_header_bs_ext_bytes_spec(h) + frame_header_sr_ext_bytes_spec(h)) + suffix
                )
            implies (
                sample_rate == h.sample_rate
                && br.remaining_bits_spec() =~= suffix
            ) by {
                lemma_frame_header_valid_facts(h);
                let eb = (h.sample_rate / 1_000u32) as u8;
                lemma_bits_prefix_byte(eb, suffix);
                lemma_byte_eq_from_bits(v as u8, eb);
            };
        }
    } else if sr_code == 13 {
        proof! {
            assert forall|h: FrameHeader, suffix: Seq<bool>|
                frame_header_valid_encode_spec(h)
                && bs_code == encode_blocksize_code_spec(h.blocksize)
                && sr_code == encode_sample_rate_code_spec(h.sample_rate)
                && saved.remaining_bits_spec() =~= #[trigger] (
                    bytes_to_bits(frame_header_bs_ext_bytes_spec(h) + frame_header_sr_ext_bytes_spec(h)) + suffix
                )
            implies br.remaining_bits_spec().len() >= 16 by {
                lemma_frame_header_valid_facts(h);
                lemma_u16_read_bits(h.sample_rate as u16, suffix);
            };
        }
        let v = match br.read_bits(16) {
            Ok(x) => x & 0xFFFF,
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };
        sample_rate = v;
        proof! {
            assert forall|h: FrameHeader, suffix: Seq<bool>|
                frame_header_valid_encode_spec(h)
                && bs_code == encode_blocksize_code_spec(h.blocksize)
                && sr_code == encode_sample_rate_code_spec(h.sample_rate)
                && saved.remaining_bits_spec() =~= #[trigger] (
                    bytes_to_bits(frame_header_bs_ext_bytes_spec(h) + frame_header_sr_ext_bytes_spec(h)) + suffix
                )
            implies (
                sample_rate == h.sample_rate
                && br.remaining_bits_spec() =~= suffix
            ) by {
                lemma_frame_header_valid_facts(h);
                lemma_u16_read_bits(h.sample_rate as u16, suffix);
            };
        }
    } else if sr_code == 14 {
        proof! {
            assert forall|h: FrameHeader, suffix: Seq<bool>|
                frame_header_valid_encode_spec(h)
                && bs_code == encode_blocksize_code_spec(h.blocksize)
                && sr_code == encode_sample_rate_code_spec(h.sample_rate)
                && saved.remaining_bits_spec() =~= #[trigger] (
                    bytes_to_bits(frame_header_bs_ext_bytes_spec(h) + frame_header_sr_ext_bytes_spec(h)) + suffix
                )
            implies br.remaining_bits_spec().len() >= 16 by {
                lemma_frame_header_valid_facts(h);
                lemma_u16_read_bits((h.sample_rate / 10u32) as u16, suffix);
            };
        }
        let v = match br.read_bits(16) {
            Ok(x) => {
                proof! { assert((x & 0xFFFFu32) <= 0xFFFFu32) by (bit_vector); }
                x & 0xFFFF
            }
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };
        sample_rate = v * 10;
        proof! {
            assert forall|h: FrameHeader, suffix: Seq<bool>|
                frame_header_valid_encode_spec(h)
                && bs_code == encode_blocksize_code_spec(h.blocksize)
                && sr_code == encode_sample_rate_code_spec(h.sample_rate)
                && saved.remaining_bits_spec() =~= #[trigger] (
                    bytes_to_bits(frame_header_bs_ext_bytes_spec(h) + frame_header_sr_ext_bytes_spec(h)) + suffix
                )
            implies (
                sample_rate == h.sample_rate
                && br.remaining_bits_spec() =~= suffix
            ) by {
                lemma_frame_header_valid_facts(h);
                lemma_u16_read_bits((h.sample_rate / 10u32) as u16, suffix);
            };
        }
    }

    Ok((blocksize, sample_rate))
}

#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        forall|bs: u32| 1u32 <= bs && bs <= MAX_BLOCK_SIZE && bs_code == encode_blocksize_code_spec(bs) ==> (
            !res.1 && (bs_code != 6u8 && bs_code != 7u8 ==> res.0 == bs)
        ),
))]
#[inline]
const fn decode_blocksize_code(bs_code: u8) -> (u32, bool) {
    match bs_code {
        0 => (0, true),
        1 => (192, false),
        2 => (576, false),
        3 => (1_152, false),
        4 => (2_304, false),
        5 => (4_608, false),
        6 | 7 => (0, false),
        8 => (256, false),
        9 => (512, false),
        10 => (1_024, false),
        11 => (2_048, false),
        12 => (4_096, false),
        13 => (8_192, false),
        14 => (16_384, false),
        _ => (32_768, false),
    }
}

#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        forall|sr: u32|
            sr <= MAX_SAMPLE_RATE
            && sr_code == encode_sample_rate_code_spec(sr)
            && match stream_info_opt_spec(stream_info) {
                None => sr_code != 0u8,
                Some(si) => (sr_code == 0u8 ==> si.sample_rate == sr),
            }
            ==> (
                res.is_ok()
                && !res.unwrap().1
                && (sr_code != 12u8 && sr_code != 13u8 && sr_code != 14u8 ==> res.unwrap().0 == sr)
            ),
))]
#[inline]
fn decode_sample_rate_code(
    sr_code: u8,
    stream_info: Option<&StreamInfo>,
) -> Result<(u32, bool), CoreError> {
    match sr_code {
        0 => match stream_info {
            Some(si) => Ok((si.sample_rate, false)),
            None => Ok((0, true)),
        },
        1 => Ok((88_200, false)),
        2 => Ok((176_400, false)),
        3 => Ok((192_000, false)),
        4 => Ok((8_000, false)),
        5 => Ok((16_000, false)),
        6 => Ok((22_050, false)),
        7 => Ok((24_000, false)),
        8 => Ok((32_000, false)),
        9 => Ok((44_100, false)),
        10 => Ok((48_000, false)),
        11 => Ok((96_000, false)),
        12..=14 => Ok((0, false)),
        _ => Err(CoreError::BadHeader),
    }
}

#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        forall|bps: u8|
            1u8 <= bps && bps <= MAX_BITS_PER_SAMPLE
            && bps_code == encode_bps_code_spec(bps)
            && match stream_info_opt_spec(stream_info) {
                None => bps_code != 0u8,
                Some(si) => (bps_code == 0u8 ==> si.bits_per_sample == bps),
            }
            ==> (!res.1 && res.0 == bps),
))]
#[inline]
fn decode_bps_code(bps_code: u8, stream_info: Option<&StreamInfo>) -> (u8, bool) {
    match bps_code {
        0 => match stream_info {
            Some(si) => (si.bits_per_sample, false),
            None => (0, true),
        },
        1 => (8, false),
        2 => (12, false),
        3 => (0, true),
        4 => (16, false),
        5 => (20, false),
        6 => (24, false),
        _ => (32, false),
    }
}

verus! {
pub open spec fn bytes4_spec(a: u8, b: u8, c: u8, d: u8) -> Seq<u8> {
    seq![a, b, c, d]
}
} // verus!

#[cfg_attr(verus_only, verus_spec(res =>
    requires
        old(br).wf(),
    ensures
        final(br).wf(),
        final(br).data_spec() =~= old(br).data_spec(),
        res.is_err() ==> *final(br) == *old(br),
        forall|a: u8, b: u8, c: u8, d: u8, tail: Seq<bool>|
            old(br).remaining_bits_spec() =~= #[trigger] (bytes_to_bits(bytes4_spec(a, b, c, d)) + tail)
            ==> (
                res == Ok::<(u8, u8, u8, u8), CoreError>((a, b, c, d))
                && final(br).remaining_bits_spec() =~= tail
            ),
))]
#[inline]
fn read_4_bytes(br: &mut BitReader<'_>) -> Result<(u8, u8, u8, u8), CoreError> {
    let saved = *br;
    proof! {
        assert forall|a: u8, b: u8, c: u8, d: u8, tail: Seq<bool>|
            saved.remaining_bits_spec() =~= #[trigger] (bytes_to_bits(bytes4_spec(a, b, c, d)) + tail)
        implies (
            saved.remaining_bits_spec() =~= bytes_to_bits(seq![a]) + (bytes_to_bits(seq![b, c, d]) + tail)
            && saved.remaining_bits_spec().len() >= 8
        ) by {
            assert(bytes4_spec(a, b, c, d) =~= seq![a] + seq![b, c, d]);
            lemma_bytes_to_bits_concat(seq![a], seq![b, c, d]);
            lemma_bits_prefix_byte(a, bytes_to_bits(seq![b, c, d]) + tail);
        };
    }
    let b0 = match br.read_byte() {
        Ok(v) => v,
        Err(e) => {
            *br = saved;
            return Err(e);
        }
    };
    proof! {
        assert forall|a: u8, b: u8, c: u8, d: u8, tail: Seq<bool>|
            saved.remaining_bits_spec() =~= #[trigger] (bytes_to_bits(bytes4_spec(a, b, c, d)) + tail)
        implies (
            b0 == a
            && br.remaining_bits_spec() =~= bytes_to_bits(seq![b]) + (bytes_to_bits(seq![c, d]) + tail)
            && br.remaining_bits_spec().len() >= 8
        ) by {
            lemma_bits_prefix_byte(a, bytes_to_bits(seq![b, c, d]) + tail);
            lemma_byte_eq_from_bits(b0, a);
            assert(seq![b, c, d] =~= seq![b] + seq![c, d]);
            lemma_bytes_to_bits_concat(seq![b], seq![c, d]);
            lemma_bits_prefix_byte(b, bytes_to_bits(seq![c, d]) + tail);
        };
    }
    let b1 = match br.read_byte() {
        Ok(v) => v,
        Err(e) => {
            *br = saved;
            return Err(e);
        }
    };
    proof! {
        assert forall|a: u8, b: u8, c: u8, d: u8, tail: Seq<bool>|
            saved.remaining_bits_spec() =~= #[trigger] (bytes_to_bits(bytes4_spec(a, b, c, d)) + tail)
        implies (
            b1 == b
            && br.remaining_bits_spec() =~= bytes_to_bits(seq![c]) + (bytes_to_bits(seq![d]) + tail)
            && br.remaining_bits_spec().len() >= 8
        ) by {
            lemma_bits_prefix_byte(b, bytes_to_bits(seq![c, d]) + tail);
            lemma_byte_eq_from_bits(b1, b);
            assert(seq![c, d] =~= seq![c] + seq![d]);
            lemma_bytes_to_bits_concat(seq![c], seq![d]);
            lemma_bits_prefix_byte(c, bytes_to_bits(seq![d]) + tail);
        };
    }
    let b2 = match br.read_byte() {
        Ok(v) => v,
        Err(e) => {
            *br = saved;
            return Err(e);
        }
    };
    proof! {
        assert forall|a: u8, b: u8, c: u8, d: u8, tail: Seq<bool>|
            saved.remaining_bits_spec() =~= #[trigger] (bytes_to_bits(bytes4_spec(a, b, c, d)) + tail)
        implies (
            b2 == c
            && br.remaining_bits_spec() =~= bytes_to_bits(seq![d]) + tail
            && br.remaining_bits_spec().len() >= 8
        ) by {
            lemma_bits_prefix_byte(c, bytes_to_bits(seq![d]) + tail);
            lemma_byte_eq_from_bits(b2, c);
            lemma_bits_prefix_byte(d, tail);
        };
    }
    let b3 = match br.read_byte() {
        Ok(v) => v,
        Err(e) => {
            *br = saved;
            return Err(e);
        }
    };
    proof! {
        assert forall|a: u8, b: u8, c: u8, d: u8, tail: Seq<bool>|
            saved.remaining_bits_spec() =~= #[trigger] (bytes_to_bits(bytes4_spec(a, b, c, d)) + tail)
        implies (
            b3 == d
            && br.remaining_bits_spec() =~= tail
        ) by {
            lemma_bits_prefix_byte(d, tail);
            lemma_byte_eq_from_bits(b3, d);
        };
    }
    Ok((b0, b1, b2, b3))
}

type FrameHeaderPrefix = (u8, u8, u32, u32, ChannelAssignment, u8, u8, bool, bool);

#[cfg_attr(verus_only, verus_spec(res =>
    requires
        old(br).wf(),
    ensures
        final(br).wf(),
        final(br).data_spec() =~= old(br).data_spec(),
        res.is_err() ==> *final(br) == *old(br),
        forall|h: FrameHeader, suffix: Seq<bool>|
            frame_header_decode_compat_spec(h, stream_info_opt_spec(stream_info))
            && old(br).remaining_bits_spec() =~= #[trigger] (bytes_to_bits(frame_header_bytes_spec(h)) + suffix)
            ==> ({
                let rest_after_pfx = frame_header_num_bytes_spec(h)
                    + frame_header_bs_ext_bytes_spec(h)
                    + frame_header_sr_ext_bytes_spec(h)
                    + seq![crc8_seq_spec(0u8, frame_header_body_bytes_spec(h))];
                res.is_ok()
                && ({
                    let (bs_code, sr_code, init_bs, init_sr, ca, ch, bps, is_var, is_unparseable) = res.unwrap();
                    bs_code == encode_blocksize_code_spec(h.blocksize)
                    && sr_code == encode_sample_rate_code_spec(h.sample_rate)
                    && (bs_code != 6u8 && bs_code != 7u8 ==> init_bs == h.blocksize)
                    && (sr_code != 12u8 && sr_code != 13u8 && sr_code != 14u8 ==> init_sr == h.sample_rate)
                    && ca == h.channel_assignment
                    && ch == h.channels
                    && bps == h.bits_per_sample
                    && is_var == matches!(h.number, FrameNumber::Sample(_))
                    && !is_unparseable
                    && final(br).remaining_bits_spec() =~= bytes_to_bits(rest_after_pfx) + suffix
                })
            }),
))]
#[inline]
fn decode_frame_header_prefix(
    br: &mut BitReader<'_>,
    stream_info: Option<&StreamInfo>,
) -> Result<FrameHeaderPrefix, CoreError> {
    let saved = *br;
    proof! {
        assert forall|h: FrameHeader, suffix: Seq<bool>|
            frame_header_decode_compat_spec(h, stream_info_opt_spec(stream_info))
            && saved.remaining_bits_spec() =~= #[trigger] (bytes_to_bits(frame_header_bytes_spec(h)) + suffix)
        implies ({
            let rest3 = frame_header_num_bytes_spec(h)
                + frame_header_bs_ext_bytes_spec(h)
                + frame_header_sr_ext_bytes_spec(h)
                + seq![crc8_seq_spec(0u8, frame_header_body_bytes_spec(h))];
            saved.remaining_bits_spec() =~= bytes_to_bits(bytes4_spec(
                frame_header_b0_spec(),
                frame_header_b1_spec(h),
                frame_header_b2_spec(h),
                frame_header_b3_spec(h),
            )) + (bytes_to_bits(rest3) + suffix)
        }) by {
            lemma_frame_header_valid_facts(h);
            let pfx = bytes4_spec(
                frame_header_b0_spec(),
                frame_header_b1_spec(h),
                frame_header_b2_spec(h),
                frame_header_b3_spec(h),
            );
            let rest3 = frame_header_num_bytes_spec(h)
                + frame_header_bs_ext_bytes_spec(h)
                + frame_header_sr_ext_bytes_spec(h)
                + seq![crc8_seq_spec(0u8, frame_header_body_bytes_spec(h))];
            assert(frame_header_bytes_spec(h) =~= pfx + rest3);
            lemma_bytes_to_bits_concat(pfx, rest3);
        };
    }

    let (b0, b1, b2, b3) = match read_4_bytes(br) {
        Ok(v) => v,
        Err(e) => {
            *br = saved;
            return Err(e);
        }
    };
    proof! {
        assert forall|h: FrameHeader, suffix: Seq<bool>|
            frame_header_decode_compat_spec(h, stream_info_opt_spec(stream_info))
            && saved.remaining_bits_spec() =~= #[trigger] (bytes_to_bits(frame_header_bytes_spec(h)) + suffix)
        implies ({
            let rest3 = frame_header_num_bytes_spec(h)
                + frame_header_bs_ext_bytes_spec(h)
                + frame_header_sr_ext_bytes_spec(h)
                + seq![crc8_seq_spec(0u8, frame_header_body_bytes_spec(h))];
            b0 == 0xFFu8
            && (b1 & 0xFCu8) == 0xF8u8
            && (b1 & 0x02u8) == 0u8
            && (((b1 & 0x01u8) != 0u8) == matches!(h.number, FrameNumber::Sample(_)))
            && b2 != 0xFFu8
            && b3 != 0xFFu8
            && (b2 >> 4u8) == encode_blocksize_code_spec(h.blocksize)
            && (b2 & 0x0Fu8) == encode_sample_rate_code_spec(h.sample_rate)
            && (b3 >> 4u8) == channel_assignment_code_spec(h.channel_assignment)
            && ((b3 & 0x0Eu8) >> 1u8) == encode_bps_code_spec(h.bits_per_sample)
            && (b3 & 0x01u8) == 0u8
            && br.remaining_bits_spec() =~= bytes_to_bits(rest3) + suffix
        }) by {
            lemma_frame_header_valid_facts(h);
            lemma_frame_header_bytes_bv(
                matches!(h.number, FrameNumber::Sample(_)),
                encode_blocksize_code_spec(h.blocksize),
                encode_sample_rate_code_spec(h.sample_rate),
                channel_assignment_code_spec(h.channel_assignment),
                encode_bps_code_spec(h.bits_per_sample),
            );
        };
    }

    if b0 != 0xFF || (b1 & 0xFC) != 0xF8 {
        *br = saved;
        return Err(CoreError::InvalidSync);
    }
    let mut is_unparseable = (b1 & 0x02) != 0;
    let blocking_strategy_var = (b1 & 0x01) != 0;

    // Reject 0xFF in bytes 2-3 (prevents false sync, `stream_decoder.c:2669`).
    if b2 == 0xFF || b3 == 0xFF {
        *br = saved;
        return Err(CoreError::BadHeader);
    }

    let bs_code = b2 >> 4;
    let (init_blocksize, bs_unparseable) = decode_blocksize_code(bs_code);
    if bs_unparseable {
        is_unparseable = true;
    }

    let sr_code = b2 & 0x0F;
    let (init_sample_rate, sr_unparseable) = match decode_sample_rate_code(sr_code, stream_info) {
        Ok(pair) => pair,
        Err(e) => {
            *br = saved;
            return Err(e);
        }
    };
    if sr_unparseable {
        is_unparseable = true;
    }

    let ch_code = b3 >> 4;
    let channel_assignment = match ChannelAssignment::from_frame_header_code(ch_code) {
        Ok(ca) => ca,
        Err(_) => {
            is_unparseable = true;
            ChannelAssignment::Independent(1)
        }
    };
    let channels = channel_assignment.channels();

    let bps_code = (b3 & 0x0E) >> 1;
    let (bits_per_sample, bps_unparseable) = decode_bps_code(bps_code, stream_info);
    if bps_unparseable {
        is_unparseable = true;
    }

    if (b3 & 0x01) != 0 {
        is_unparseable = true;
    }

    Ok((
        bs_code,
        sr_code,
        init_blocksize,
        init_sample_rate,
        channel_assignment,
        channels,
        bits_per_sample,
        blocking_strategy_var,
        is_unparseable,
    ))
}

#[cfg_attr(verus_only, verus_verify)]
impl FrameHeader {
    /// Encodes `FrameHeader` into `bw` (must be byte-aligned) and returns the computed CRC-8 byte.
    #[cfg_attr(verus_only, verifier::rlimit(30))]
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(bw).wf(),
        ensures
            final(bw).wf(),
            res.is_ok() ==> (
                old(bw).is_aligned_spec()
                && frame_header_valid_encode_spec(*self)
                && res == Ok::<u8, CoreError>(crc8_seq_spec(0u8, frame_header_body_bytes_spec(*self)))
                && final(bw).is_aligned_spec()
                && final(bw).bits_spec() =~= old(bw).bits_spec() + bytes_to_bits(frame_header_bytes_spec(*self))
                && final(bw).bytes_spec() =~= old(bw).bytes_spec() + frame_header_bytes_spec(*self)
            ),
            old(bw).is_aligned_spec() && frame_header_valid_encode_spec(*self) ==> res.is_ok(),
    ))]
    pub fn encode(&self, bw: &mut BitWriter) -> Result<u8, CoreError> {
        if !bw.is_byte_aligned() {
            return Err(CoreError::InvalidFormat("frame header writer not byte-aligned"));
        }
        if self.blocksize < 1
            || self.blocksize > MAX_BLOCK_SIZE
            || self.sample_rate > MAX_SAMPLE_RATE
            || self.channels < 1
            || self.channels > MAX_CHANNELS
            || self.channel_assignment.channels() != self.channels
            || self.bits_per_sample < 1
            || self.bits_per_sample > MAX_BITS_PER_SAMPLE
        {
            return Err(CoreError::BadHeader);
        }
        let bs_code = encode_blocksize_code(self.blocksize);
        let sr_code = encode_sample_rate_code(self.sample_rate);
        let ch_code = self.channel_assignment.to_frame_header_code()?;
        let bps_code = encode_bps_code(self.bits_per_sample);
        if bs_code == 0 || sr_code == 15 || ch_code > 10 {
            return Err(CoreError::BadHeader);
        }
        let is_var = matches!(self.number, FrameNumber::Sample(_));
        match self.number {
            FrameNumber::Frame(n) => {
                if n >= 0x8000_0000 {
                    return Err(CoreError::Overflow);
                }
            }
            FrameNumber::Sample(s) => {
                if s > 0x000F_FFFF_FFFF {
                    return Err(CoreError::Overflow);
                }
            }
        }

        proof! {
            lemma_frame_header_valid_facts(*self);
            lemma_bitwriter_wf_facts(*bw);
        }
        let start_byte = bw.byte_len();
        let b0: u8 = 0xFF;
        let b1: u8 = 0xF8 | if is_var { 1 } else { 0 };
        let b2: u8 = (bs_code << 4) | sr_code;
        let b3: u8 = (ch_code << 4) | (bps_code << 1);
        bw.write_bytes(&[b0, b1, b2, b3]);
        proof! {
            assert(([b0, b1, b2, b3])@ =~= seq![
                frame_header_b0_spec(),
                frame_header_b1_spec(*self),
                frame_header_b2_spec(*self),
                frame_header_b3_spec(*self),
            ]);
        }

        match self.number {
            FrameNumber::Frame(n) => bw.write_utf8_u32(n)?,
            FrameNumber::Sample(s) => bw.write_utf8_u64(s)?,
        }

        encode_frame_header_extensions(bw, bs_code, sr_code, self.blocksize, self.sample_rate)?;

        proof! {
            let pfx = seq![
                frame_header_b0_spec(),
                frame_header_b1_spec(*self),
                frame_header_b2_spec(*self),
                frame_header_b3_spec(*self),
            ];
            let nb = frame_header_num_bytes_spec(*self);
            let ext = frame_header_bs_ext_bytes_spec(*self) + frame_header_sr_ext_bytes_spec(*self);
            let body = frame_header_body_bytes_spec(*self);
            assert(body =~= pfx + nb + ext);
            lemma_bytes_to_bits_concat(pfx, nb);
            lemma_bytes_to_bits_concat(pfx + nb, ext);
            lemma_bytes_to_bits_concat(old(bw).bytes_spec(), body);
            assert(bw.bits_spec() =~= bytes_to_bits(old(bw).bytes_spec() + body));
            assert(bw.bits_spec().len() == (old(bw).bytes_spec().len() + body.len()) * 8);
            lemma_bitwriter_wf_facts(*bw);
            assert(bw.is_aligned_spec());
            lemma_bytes_to_bits_injective(bw.bytes_spec(), old(bw).bytes_spec() + body);
            assert(bw.bytes_spec() =~= old(bw).bytes_spec() + body);
            assert(bw.bytes_spec().subrange(start_byte as int, bw.bytes_spec().len() as int) =~= body);
        }

        let bytes = bw.as_bytes();
        if start_byte > bytes.len() {
            return Err(CoreError::OutOfBounds);
        }
        let crc = crc8(&bytes[start_byte..]);
        bw.write_byte(crc);
        proof! {
            let body = frame_header_body_bytes_spec(*self);
            let full = frame_header_bytes_spec(*self);
            lemma_bytes_to_bits_push(body, crc);
            lemma_bytes_to_bits_concat(old(bw).bytes_spec(), full);
            assert(bw.bits_spec() =~= bytes_to_bits(old(bw).bytes_spec() + full));
            assert(bw.bits_spec().len() == (old(bw).bytes_spec().len() + full.len()) * 8);
            lemma_bitwriter_wf_facts(*bw);
            assert(bw.is_aligned_spec());
            lemma_bytes_to_bits_injective(bw.bytes_spec(), old(bw).bytes_spec() + full);
            assert(bw.bytes_spec() =~= old(bw).bytes_spec() + full);
            assert(bw.bits_spec() =~= old(bw).bits_spec() + bytes_to_bits(full));
        }
        Ok(crc)
    }

    /// Decodes and CRC-8-verifies a `FrameHeader` (`stream_decoder.c:2624-2947`).
    /// Atomic on error (`*final(br) == *old(br)`).
    #[cfg_attr(verus_only, verifier::rlimit(25))]
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(br).wf(),
        ensures
            final(br).wf(),
            final(br).data_spec() =~= old(br).data_spec(),
            res.is_err() ==> *final(br) == *old(br),
            forall|h: FrameHeader, suffix: Seq<bool>|
                old(br).is_aligned_spec()
                && frame_header_decode_compat_spec(h, stream_info_opt_spec(stream_info))
                && old(br).remaining_bits_spec() =~= #[trigger] (bytes_to_bits(frame_header_bytes_spec(h)) + suffix)
                ==> (
                    res == Ok::<FrameHeader, CoreError>(FrameHeader {
                        crc: crc8_seq_spec(0u8, frame_header_body_bytes_spec(h)),
                        ..h
                    })
                    && final(br).is_aligned_spec()
                    && final(br).remaining_bits_spec() =~= suffix
                ),
    ))]
    pub fn decode(
        br: &mut BitReader<'_>,
        stream_info: Option<&StreamInfo>,
    ) -> Result<Self, CoreError> {
        if !br.is_byte_aligned() {
            return Err(CoreError::InvalidFormat("frame header not byte-aligned"));
        }
        let saved = *br;
        let start_byte = br.byte_position();
        proof! {
            lemma_bitreader_wf_facts(saved);
        }

        let (
            bs_code,
            sr_code,
            init_blocksize,
            init_sample_rate,
            channel_assignment,
            channels,
            bits_per_sample,
            blocking_strategy_var,
            is_unparseable,
        ) = match decode_frame_header_prefix(br, stream_info) {
            Ok(v) => v,
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };

        proof! {
            assert forall|h: FrameHeader, suffix: Seq<bool>|
                saved.is_aligned_spec()
                && frame_header_decode_compat_spec(h, stream_info_opt_spec(stream_info))
                && saved.remaining_bits_spec() =~= #[trigger] (bytes_to_bits(frame_header_bytes_spec(h)) + suffix)
            implies ({
                let ext = frame_header_bs_ext_bytes_spec(h) + frame_header_sr_ext_bytes_spec(h);
                let crc_seq = seq![crc8_seq_spec(0u8, frame_header_body_bytes_spec(h))];
                br.remaining_bits_spec() =~= bytes_to_bits(frame_header_num_bytes_spec(h)) + (bytes_to_bits(ext + crc_seq) + suffix)
            }) by {
                let ext = frame_header_bs_ext_bytes_spec(h) + frame_header_sr_ext_bytes_spec(h);
                let crc_seq = seq![crc8_seq_spec(0u8, frame_header_body_bytes_spec(h))];
                let rest_after_pfx = frame_header_num_bytes_spec(h)
                    + frame_header_bs_ext_bytes_spec(h)
                    + frame_header_sr_ext_bytes_spec(h)
                    + crc_seq;
                assert(rest_after_pfx =~= frame_header_num_bytes_spec(h) + (ext + crc_seq));
                lemma_bytes_to_bits_concat(frame_header_num_bytes_spec(h), ext + crc_seq);
            };
        }

        let si_variable = match stream_info {
            Some(si) => si.min_blocksize != si.max_blocksize,
            None => false,
        };
        let number = if blocking_strategy_var || si_variable {
            match br.read_utf8_u64() {
                Ok(s) => FrameNumber::Sample(s),
                Err(e) => {
                    *br = saved;
                    return Err(e);
                }
            }
        } else {
            match br.read_utf8_u32() {
                Ok(f) => FrameNumber::Frame(f),
                Err(e) => {
                    *br = saved;
                    return Err(e);
                }
            }
        };

        proof! {
            assert forall|h: FrameHeader, suffix: Seq<bool>|
                saved.is_aligned_spec()
                && frame_header_decode_compat_spec(h, stream_info_opt_spec(stream_info))
                && saved.remaining_bits_spec() =~= #[trigger] (bytes_to_bits(frame_header_bytes_spec(h)) + suffix)
            implies ({
                let ext = frame_header_bs_ext_bytes_spec(h) + frame_header_sr_ext_bytes_spec(h);
                let crc_seq = seq![crc8_seq_spec(0u8, frame_header_body_bytes_spec(h))];
                number == h.number
                && br.remaining_bits_spec() =~= bytes_to_bits(ext) + (bytes_to_bits(crc_seq) + suffix)
            }) by {
                let ext = frame_header_bs_ext_bytes_spec(h) + frame_header_sr_ext_bytes_spec(h);
                let crc_seq = seq![crc8_seq_spec(0u8, frame_header_body_bytes_spec(h))];
                lemma_bytes_to_bits_concat(ext, crc_seq);
            };
        }

        let (blocksize, sample_rate) = match decode_frame_header_extensions(
            br,
            bs_code,
            sr_code,
            init_blocksize,
            init_sample_rate,
        ) {
            Ok(pair) => pair,
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };

        let end_byte = br.byte_position();
        let data = br.data();
        proof! {
            lemma_bitreader_wf_facts(*br);
            assert forall|h: FrameHeader, suffix: Seq<bool>|
                saved.is_aligned_spec()
                && frame_header_decode_compat_spec(h, stream_info_opt_spec(stream_info))
                && saved.remaining_bits_spec() =~= #[trigger] (bytes_to_bits(frame_header_bytes_spec(h)) + suffix)
            implies ({
                let body = frame_header_body_bytes_spec(h);
                let crc = crc8_seq_spec(0u8, body);
                blocksize == h.blocksize
                && sample_rate == h.sample_rate
                && start_byte <= end_byte
                && end_byte <= data@.len()
                && data@.subrange(start_byte as int, end_byte as int) =~= body
                && br.remaining_bits_spec() =~= bytes_to_bits(seq![crc]) + suffix
                && br.remaining_bits_spec().len() >= 8
                && br.is_aligned_spec()
            }) by {
                let body = frame_header_body_bytes_spec(h);
                let crc = crc8_seq_spec(0u8, body);
                assert(frame_header_bytes_spec(h) =~= body + seq![crc]);
                lemma_bytes_to_bits_concat(body, seq![crc]);
                lemma_bits_prefix_byte(crc, suffix);
                assert(saved.remaining_bits_spec().len() == body.len() * 8 + br.remaining_bits_spec().len());
                assert(br.bit_pos_spec() == saved.bit_pos_spec() + body.len() * 8);
                assert(br.bit_pos_spec() == (start_byte + body.len()) * 8);
                assert(br.is_aligned_spec());
                assert(end_byte == start_byte + body.len());
                lemma_bytes_to_bits_subrange(data@, start_byte as int, end_byte as int);
                assert(saved.remaining_bits_spec().subrange(0, (body.len() * 8) as int)
                    =~= bytes_to_bits(data@).subrange((start_byte * 8) as int, (end_byte * 8) as int));
                assert(saved.remaining_bits_spec().subrange(0, (body.len() * 8) as int)
                    =~= bytes_to_bits(body));
                lemma_bytes_to_bits_injective(data@.subrange(start_byte as int, end_byte as int), body);
            };
        }
        if start_byte > end_byte || end_byte > data.len() {
            *br = saved;
            return Err(CoreError::OutOfBounds);
        }
        let expected_crc = crc8(&data[start_byte..end_byte]);
        let wire_crc = match br.read_byte() {
            Ok(b) => b,
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };
        proof! {
            lemma_bitreader_wf_facts(*br);
            assert forall|h: FrameHeader, suffix: Seq<bool>|
                saved.is_aligned_spec()
                && frame_header_decode_compat_spec(h, stream_info_opt_spec(stream_info))
                && saved.remaining_bits_spec() =~= #[trigger] (bytes_to_bits(frame_header_bytes_spec(h)) + suffix)
            implies ({
                let crc = crc8_seq_spec(0u8, frame_header_body_bytes_spec(h));
                expected_crc == crc
                && wire_crc == crc
                && br.is_aligned_spec()
                && br.remaining_bits_spec() =~= suffix
            }) by {
                let body = frame_header_body_bytes_spec(h);
                let crc = crc8_seq_spec(0u8, body);
                lemma_bits_prefix_byte(crc, suffix);
                lemma_byte_eq_from_bits(wire_crc, crc);
            };
        }
        if wire_crc != expected_crc {
            *br = saved;
            return Err(CoreError::CrcMismatch);
        }
        // Check unparseable AFTER CRC-8 (exact upstream `stream_decoder.c:2906-2944`).
        if is_unparseable {
            *br = saved;
            return Err(CoreError::ReservedField);
        }
        Ok(Self {
            blocksize,
            sample_rate,
            channels,
            channel_assignment,
            bits_per_sample,
            number,
            crc: wire_crc,
        })
    }
}

/// FLAC frame footer (zero-padding to byte boundary + 16-bit BE CRC-16).
#[cfg_attr(verus_only, verus_verify)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FrameFooter {
    pub crc: u16,
}

verus! {

pub open spec fn frame_footer_bits_spec(
    pad: nat,
    pre_crc: Seq<u8>,
    frame_start_byte: nat,
) -> Seq<bool> {
    let crc = crc16_seq_spec(0u16, pre_crc.subrange(frame_start_byte as int, pre_crc.len() as int));
    Seq::new(pad, |_i: int| false) + uint_to_bits(crc as u64, 16nat)
}

} // verus!

#[cfg_attr(verus_only, verus_verify)]
impl FrameFooter {
    /// Zero-pads `bw` to byte boundary, computes CRC-16 over `bw[frame_start_byte..]`,
    /// writes the 16-bit BE CRC-16, and returns `FrameFooter`.
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(bw).wf(),
        ensures
            final(bw).wf(),
            ({
                let padded_bits = old(bw).bits_spec() + Seq::new(old(bw).pad_bits_spec(), |_i: int| false);
                (res.is_ok() <==> frame_start_byte * 8 <= padded_bits.len())
                && (res.is_ok() ==> (
                    final(bw).is_aligned_spec()
                    && final(bw).bytes_spec().len() >= frame_start_byte + 2
                    && ({
                        let pre_crc = final(bw).bytes_spec().subrange(0, (final(bw).bytes_spec().len() - 2) as int);
                        let crc = crc16_seq_spec(0u16, pre_crc.subrange(frame_start_byte as int, pre_crc.len() as int));
                        bytes_to_bits(pre_crc) =~= padded_bits
                        && res == Ok::<FrameFooter, CoreError>(FrameFooter { crc })
                        && final(bw).bytes_spec() =~= pre_crc + u16_be_bytes_spec(crc)
                        && final(bw).bits_spec() =~= padded_bits + uint_to_bits(crc as u64, 16nat)
                    })
                ))
            }),
    ))]
    pub fn encode(bw: &mut BitWriter, frame_start_byte: usize) -> Result<Self, CoreError> {
        bw.flush_zero_pad();
        proof! {
            lemma_bitwriter_wf_facts(*bw);
        }
        proof_decl! {
            let ghost pre_crc = bw.bytes_spec();
        }
        let bytes = bw.as_bytes();
        if frame_start_byte > bytes.len() {
            return Err(CoreError::OutOfBounds);
        }
        let crc = crc16(&bytes[frame_start_byte..]);
        proof! {
            assert(((crc as u32 as u64) >> 16u64) == 0u64) by (bit_vector);
            lemma_u16_bits_eq_bytes(crc);
        }
        bw.write_bits(crc as u32, 16)?;
        proof! {
            lemma_bytes_to_bits_concat(pre_crc, u16_be_bytes_spec(crc));
            assert(bw.bits_spec() =~= bytes_to_bits(pre_crc + u16_be_bytes_spec(crc)));
            assert(bw.bits_spec().len() == (pre_crc.len() + 2) * 8);
            lemma_bitwriter_wf_facts(*bw);
            assert(bw.is_aligned_spec());
            lemma_bytes_to_bits_injective(bw.bytes_spec(), pre_crc + u16_be_bytes_spec(crc));
            assert(bw.bytes_spec() =~= pre_crc + u16_be_bytes_spec(crc));
            assert(bw.bytes_spec().subrange(0, (bw.bytes_spec().len() - 2) as int) =~= pre_crc);
        }
        Ok(Self { crc })
    }

    /// Zero-checks alignment padding, computes CRC-16 over `br.data()[frame_start_byte..end]`,
    /// and verifies the 16-bit BE wire CRC-16. Atomic on error.
    #[cfg_attr(verus_only, verifier::rlimit(45))]
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(br).wf(),
        ensures
            final(br).wf(),
            final(br).data_spec() =~= old(br).data_spec(),
            res.is_err() ==> *final(br) == *old(br),
            forall|pad: nat, pre_crc: Seq<u8>, suffix: Seq<bool>|
                pad < 8
                && (old(br).bit_pos_spec() + pad) % 8 == 0
                && (old(br).bit_pos_spec() % 8 == 0 ==> pad == 0)
                && frame_start_byte <= pre_crc.len()
                && old(br).bit_pos_spec() + pad == pre_crc.len() * 8
                && pre_crc.len() <= old(br).data_spec().len()
                && old(br).data_spec().subrange(0, pre_crc.len() as int) =~= pre_crc
                && old(br).remaining_bits_spec() =~= #[trigger] (
                    frame_footer_bits_spec(pad, pre_crc, frame_start_byte as nat) + suffix
                )
                ==> ({
                    let crc = crc16_seq_spec(0u16, pre_crc.subrange(frame_start_byte as int, pre_crc.len() as int));
                    res == Ok::<FrameFooter, CoreError>(FrameFooter { crc })
                    && final(br).is_aligned_spec()
                    && final(br).remaining_bits_spec() =~= suffix
                }),
    ))]
    pub fn decode(br: &mut BitReader<'_>, frame_start_byte: usize) -> Result<Self, CoreError> {
        let saved = *br;
        proof! {
            lemma_bitreader_wf_facts(saved);
        }
        match br.align_to_byte_zero_checked() {
            Ok(()) => {}
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        }
        let end_byte = br.byte_position();
        let data = br.data();
        proof! {
            lemma_bitreader_wf_facts(*br);
            assert forall|pad: nat, pre_crc: Seq<u8>, suffix: Seq<bool>|
                pad < 8
                && (saved.bit_pos_spec() + pad) % 8 == 0
                && (saved.bit_pos_spec() % 8 == 0 ==> pad == 0)
                && frame_start_byte <= pre_crc.len()
                && saved.bit_pos_spec() + pad == pre_crc.len() * 8
                && pre_crc.len() <= saved.data_spec().len()
                && saved.data_spec().subrange(0, pre_crc.len() as int) =~= pre_crc
                && saved.remaining_bits_spec() =~= #[trigger] (
                    frame_footer_bits_spec(pad, pre_crc, frame_start_byte as nat) + suffix
                )
            implies ({
                let crc = crc16_seq_spec(0u16, pre_crc.subrange(frame_start_byte as int, pre_crc.len() as int));
                frame_start_byte <= end_byte
                && end_byte == pre_crc.len()
                && end_byte <= data@.len()
                && data@.subrange(frame_start_byte as int, end_byte as int)
                    =~= pre_crc.subrange(frame_start_byte as int, pre_crc.len() as int)
                && br.remaining_bits_spec() =~= uint_to_bits(crc as u64, 16nat) + suffix
                && br.remaining_bits_spec().len() >= 16
            }) by {
                let crc = crc16_seq_spec(0u16, pre_crc.subrange(frame_start_byte as int, pre_crc.len() as int));
                let align_pad = if saved.bit_pos_spec() % 8 == 0 { 0nat } else { (8 - (saved.bit_pos_spec() % 8)) as nat };
                assert(pad == align_pad);
                assert(br.bit_pos_spec() == saved.bit_pos_spec() + pad);
                assert(end_byte * 8 == br.bit_pos_spec());
                assert(end_byte == pre_crc.len());
                assert(br.remaining_bits_spec() =~= saved.remaining_bits_spec().skip(pad as int));
                assert(saved.remaining_bits_spec().skip(pad as int) =~= uint_to_bits(crc as u64, 16nat) + suffix);
            };
        }
        if frame_start_byte > end_byte || end_byte > data.len() {
            *br = saved;
            return Err(CoreError::OutOfBounds);
        }
        let expected_crc = crc16(&data[frame_start_byte..end_byte]);
        let wire_crc = match br.read_bits(16) {
            Ok(v) => v as u16,
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };
        proof! {
            lemma_bitreader_wf_facts(*br);
            assert forall|pad: nat, pre_crc: Seq<u8>, suffix: Seq<bool>|
                pad < 8
                && (saved.bit_pos_spec() + pad) % 8 == 0
                && (saved.bit_pos_spec() % 8 == 0 ==> pad == 0)
                && frame_start_byte <= pre_crc.len()
                && saved.bit_pos_spec() + pad == pre_crc.len() * 8
                && pre_crc.len() <= saved.data_spec().len()
                && saved.data_spec().subrange(0, pre_crc.len() as int) =~= pre_crc
                && saved.remaining_bits_spec() =~= #[trigger] (
                    frame_footer_bits_spec(pad, pre_crc, frame_start_byte as nat) + suffix
                )
            implies ({
                let crc = crc16_seq_spec(0u16, pre_crc.subrange(frame_start_byte as int, pre_crc.len() as int));
                expected_crc == crc
                && wire_crc == crc
                && br.is_aligned_spec()
                && br.remaining_bits_spec() =~= suffix
            }) by {
                let crc = crc16_seq_spec(0u16, pre_crc.subrange(frame_start_byte as int, pre_crc.len() as int));
                assert(((crc as u64) >> 16u64) == 0u64) by (bit_vector);
                lemma_uint_to_bits_roundtrip(crc as u64, 16nat);
                assert((uint_to_bits(crc as u64, 16nat) + suffix).subrange(0, 16) =~= uint_to_bits(crc as u64, 16nat));
                assert((uint_to_bits(crc as u64, 16nat) + suffix).skip(16) =~= suffix);
            };
        }
        if wire_crc != expected_crc {
            *br = saved;
            return Err(CoreError::CrcMismatch);
        }
        Ok(Self { crc: wire_crc })
    }
}

// =========================================================================
// 9. `SubframeHeader`, `ResidualCoding` & `Subframe` (F13)
// =========================================================================

#[cfg_attr(verus_only, verus_verify)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SubframeType {
    Constant,
    Verbatim,
    Fixed(u8),
    Lpc(u8),
}

#[cfg_attr(verus_only, verus_verify)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SubframeHeader {
    pub subframe_type: SubframeType,
    pub wasted_bits: u8,
}

verus! {

pub open spec fn subframe_header_valid_spec(h: SubframeHeader, bps: u8) -> bool {
    1u8 <= bps && bps <= 33u8
        && h.wasted_bits < bps
        && match h.subframe_type {
            SubframeType::Constant => true,
            SubframeType::Verbatim => true,
            SubframeType::Fixed(ord) => ord <= MAX_FIXED_ORDER,
            SubframeType::Lpc(ord) => 1u8 <= ord && ord <= MAX_LPC_ORDER,
        }
}

pub open spec fn subframe_header_type_bits_spec(st: SubframeType) -> u8 {
    match st {
        SubframeType::Constant => 0u8,
        SubframeType::Verbatim => 1u8,
        SubframeType::Fixed(ord) => (8u8 + ord) as u8,
        SubframeType::Lpc(ord) => (32u8 + (ord - 1u8)) as u8,
    }
}

pub open spec fn subframe_header_byte_spec(h: SubframeHeader) -> u8 {
    let type_bits = subframe_header_type_bits_spec(h.subframe_type);
    let wasted_flag: u8 = if h.wasted_bits > 0u8 { 1u8 } else { 0u8 };
    (type_bits << 1u8) | wasted_flag
}

pub open spec fn subframe_header_bits_spec(h: SubframeHeader) -> Seq<bool> {
    uint_to_bits(subframe_header_byte_spec(h) as u64, 8nat)
        + if h.wasted_bits > 0u8 {
            unary_bits((h.wasted_bits - 1u8) as nat)
        } else {
            Seq::empty()
        }
}

proof fn lemma_subframe_header_byte_bv(type_bits: u8, wasted_flag: u8)
    requires
        type_bits <= 63u8,
        wasted_flag <= 1u8,
    ensures
        ({
            let x: u8 = (type_bits << 1u8) | wasted_flag;
            ((x as u64) >> 8u64) == 0u64
                && (x & 0x80u8) == 0u8
                && ((x & 0x7Eu8) >> 1u8) == type_bits
                && (x & 0x01u8) == wasted_flag
        }),
{
    assert(
        type_bits <= 63u8 && wasted_flag <= 1u8 ==> (
            ((((((type_bits << 1u8) | wasted_flag) as u64) >> 8u64) == 0u64))
            && ((((type_bits << 1u8) | wasted_flag) & 0x80u8) == 0u8)
            && (((((type_bits << 1u8) | wasted_flag) & 0x7Eu8) >> 1u8) == type_bits)
            && ((((type_bits << 1u8) | wasted_flag) & 0x01u8) == wasted_flag)
        )
    ) by (bit_vector);
}

} // verus!

#[cfg_attr(verus_only, verus_verify)]
impl SubframeHeader {
    /// Encodes the subframe header byte + optional unary wasted-bits count (`wasted_bits < bps`).
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(bw).wf(),
        ensures
            final(bw).wf(),
            res.is_ok() <==> subframe_header_valid_spec(*self, bps),
            res.is_ok() ==> final(bw).bits_spec() =~= old(bw).bits_spec() + subframe_header_bits_spec(*self),
    ))]
    pub fn encode(&self, bw: &mut BitWriter, bps: u8) -> Result<(), CoreError> {
        if bps < 1 || bps > 33 || self.wasted_bits >= bps {
            return Err(CoreError::InvalidFormat("invalid subframe bps or wasted_bits"));
        }
        let type_bits: u8 = match self.subframe_type {
            SubframeType::Constant => 0,
            SubframeType::Verbatim => 1,
            SubframeType::Fixed(ord) => {
                if ord > MAX_FIXED_ORDER {
                    return Err(CoreError::InvalidFormat("FIXED order > 4"));
                }
                8 + ord
            }
            SubframeType::Lpc(ord) => {
                if ord < 1 || ord > MAX_LPC_ORDER {
                    return Err(CoreError::InvalidFormat("LPC order out of 1..=32"));
                }
                32 + (ord - 1)
            }
        };
        let wasted_flag: u8 = if self.wasted_bits > 0 { 1 } else { 0 };
        let header_byte: u8 = (type_bits << 1) | wasted_flag;
        proof! {
            lemma_subframe_header_byte_bv(type_bits, wasted_flag);
            assert(header_byte == subframe_header_byte_spec(*self));
        }
        bw.write_bits(header_byte as u32, 8)?;
        if self.wasted_bits > 0 {
            bw.write_unary_unsigned((self.wasted_bits - 1) as u32);
        }
        proof! {
            assert(bw.bits_spec() =~= old(bw).bits_spec() + subframe_header_bits_spec(*self));
        }
        Ok(())
    }

    /// Decodes a subframe header byte + optional unary wasted-bits count (`1 <= wasted_bits < bps`).
    /// Rejects non-zero pad bit with `InvalidSync`, reserved type codes with `ReservedField`,
    /// and `wasted_bits >= bps` with `InvalidSync`. Atomic on error.
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(br).wf(),
        ensures
            final(br).wf(),
            final(br).data_spec() =~= old(br).data_spec(),
            res.is_err() ==> *final(br) == *old(br),
            res.is_ok() ==> subframe_header_valid_spec(res.unwrap(), bps),
            forall|h: SubframeHeader, suffix: Seq<bool>|
                subframe_header_valid_spec(h, bps)
                && old(br).remaining_bits_spec() =~= #[trigger] (subframe_header_bits_spec(h) + suffix)
                ==> (
                    res == Ok::<SubframeHeader, CoreError>(h)
                    && final(br).remaining_bits_spec() =~= suffix
                ),
    ))]
    pub fn decode(br: &mut BitReader<'_>, bps: u8) -> Result<Self, CoreError> {
        if bps < 1 || bps > 33 {
            return Err(CoreError::InvalidFormat("invalid subframe bps"));
        }
        let saved = *br;
        let x = match br.read_bits(8) {
            Ok(v) => v as u8,
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };
        proof! {
            assert forall|h: SubframeHeader, suffix: Seq<bool>|
                subframe_header_valid_spec(h, bps)
                && saved.remaining_bits_spec() =~= #[trigger] (subframe_header_bits_spec(h) + suffix)
            implies ({
                let w_tail = if h.wasted_bits > 0u8 { unary_bits((h.wasted_bits - 1u8) as nat) } else { Seq::empty() };
                x == subframe_header_byte_spec(h)
                && (x & 0x80u8) == 0u8
                && ((x & 0x7Eu8) >> 1u8) == subframe_header_type_bits_spec(h.subframe_type)
                && (((x & 0x01u8) != 0u8) == (h.wasted_bits > 0u8))
                && br.remaining_bits_spec() =~= w_tail + suffix
            }) by {
                let tb = subframe_header_type_bits_spec(h.subframe_type);
                let wf: u8 = if h.wasted_bits > 0u8 { 1u8 } else { 0u8 };
                let hb = subframe_header_byte_spec(h);
                lemma_subframe_header_byte_bv(tb, wf);
                lemma_uint_to_bits_roundtrip(hb as u64, 8nat);
                let w_tail = if h.wasted_bits > 0u8 { unary_bits((h.wasted_bits - 1u8) as nat) } else { Seq::empty() };
                assert(saved.remaining_bits_spec() =~= uint_to_bits(hb as u64, 8nat) + (w_tail + suffix));
                assert(saved.remaining_bits_spec().subrange(0, 8) =~= uint_to_bits(hb as u64, 8nat));
                assert(saved.remaining_bits_spec().skip(8) =~= w_tail + suffix);
            };
        }
        if (x & 0x80) != 0 {
            *br = saved;
            return Err(CoreError::InvalidSync);
        }
        let type_bits = (x & 0x7E) >> 1;
        let subframe_type = match type_bits {
            0 => SubframeType::Constant,
            1 => SubframeType::Verbatim,
            8..=12 => SubframeType::Fixed(type_bits - 8),
            32..=63 => SubframeType::Lpc(type_bits - 32 + 1),
            _ => {
                *br = saved;
                return Err(CoreError::ReservedField);
            }
        };
        let wasted_bits: u8 = if (x & 0x01) != 0 {
            if bps < 2 {
                *br = saved;
                return Err(CoreError::InvalidSync);
            }
            proof! {
                assert forall|h: SubframeHeader, suffix: Seq<bool>|
                    subframe_header_valid_spec(h, bps)
                    && saved.remaining_bits_spec() =~= #[trigger] (subframe_header_bits_spec(h) + suffix)
                implies ({
                    let q = (h.wasted_bits - 1u8) as nat;
                    q <= (bps - 2u8) as nat
                    && br.remaining_bits_spec().len() >= q + 1
                    && br.remaining_bits_spec().subrange(0, (q + 1) as int) =~= unary_bits(q)
                    && br.remaining_bits_spec()[q as int] == true
                    && br.remaining_bits_spec().skip((q + 1) as int) =~= suffix
                }) by {
                    let q = (h.wasted_bits - 1u8) as nat;
                    assert(unary_bits(q).len() == q + 1);
                    assert(unary_bits(q)[q as int] == true);
                    assert(br.remaining_bits_spec() =~= unary_bits(q) + suffix);
                };
            }
            match br.read_unary_unsigned_bounded((bps - 2) as u32) {
                Ok(u) => (u + 1) as u8,
                Err(CoreError::Overflow) => {
                    *br = saved;
                    return Err(CoreError::InvalidSync);
                }
                Err(e) => {
                    *br = saved;
                    return Err(e);
                }
            }
        } else {
            0
        };
        proof! {
            assert forall|h: SubframeHeader, suffix: Seq<bool>|
                subframe_header_valid_spec(h, bps)
                && saved.remaining_bits_spec() =~= #[trigger] (subframe_header_bits_spec(h) + suffix)
            implies (
                subframe_type == h.subframe_type
                && wasted_bits == h.wasted_bits
                && br.remaining_bits_spec() =~= suffix
            ) by {
                if h.wasted_bits > 0u8 {
                    let q = (h.wasted_bits - 1u8) as nat;
                    let w = (wasted_bits - 1u8) as nat;
                    assert(unary_bits(q).len() == q + 1);
                    assert(unary_bits(w).len() == w + 1);
                    if w < q {
                        assert(unary_bits(q)[w as int] == false);
                        assert(unary_bits(w)[w as int] == true);
                    } else if q < w {
                        assert(unary_bits(w)[q as int] == false);
                        assert(unary_bits(q)[q as int] == true);
                    }
                    assert(w == q);
                }
            };
        }
        Ok(Self {
            subframe_type,
            wasted_bits,
        })
    }
}

/// Partitioned Rice/Rice2 residual descriptor + residual samples.
#[cfg_attr(verus_only, verus_verify)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResidualCoding {
    pub info: PartitionedRiceInfo,
    pub residuals: Vec<i32>,
}

/// Verbatim subframe sample storage (`i32` for `1..=32` bps, `i64` for 33-bit stereo side).
#[cfg_attr(verus_only, verus_verify)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VerbatimSamples {
    I32(Vec<i32>),
    I64(Vec<i64>),
}

/// Decoded or to-be-encoded subframe payload.
#[cfg_attr(verus_only, verus_verify)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SubframeData {
    Constant {
        value: i64,
    },
    Verbatim {
        samples: VerbatimSamples,
    },
    Fixed {
        order: u8,
        warmup: Vec<i64>,
        residual: ResidualCoding,
    },
    Lpc {
        order: u8,
        qlp_coeff_precision: u8,
        quantization_level: i8,
        qlp_coeff: Vec<i32>,
        warmup: Vec<i64>,
        residual: ResidualCoding,
    },
}

/// Complete FLAC subframe (header + body).
#[cfg_attr(verus_only, verus_verify)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Subframe {
    pub data: SubframeData,
    pub wasted_bits: u8,
}

verus! {

pub open spec fn signed_i32_seq_bits_spec(vs: Seq<i32>, n: nat) -> Seq<bool>
    decreases vs.len(),
{
    if vs.len() == 0 {
        Seq::empty()
    } else {
        signed_i32_seq_bits_spec(vs.drop_last(), n)
            + uint_to_bits(signed_i32_to_u32(vs.last(), n) as u64, n)
    }
}

pub open spec fn signed_i32_seq_bits_tail_spec(vs: Seq<i32>, n: nat, start: nat) -> Seq<bool>
    decreases vs.len() - start,
{
    if start >= vs.len() {
        Seq::empty()
    } else {
        uint_to_bits(signed_i32_to_u32(vs[start as int], n) as u64, n)
            + signed_i32_seq_bits_tail_spec(vs, n, start + 1)
    }
}

pub open spec fn signed_i64_seq_bits_spec(vs: Seq<i64>, n: nat) -> Seq<bool>
    decreases vs.len(),
{
    if vs.len() == 0 {
        Seq::empty()
    } else {
        signed_i64_seq_bits_spec(vs.drop_last(), n)
            + uint_to_bits(signed_i64_to_u64(vs.last(), n), n)
    }
}

pub open spec fn signed_i64_seq_bits_tail_spec(vs: Seq<i64>, n: nat, start: nat) -> Seq<bool>
    decreases vs.len() - start,
{
    if start >= vs.len() {
        Seq::empty()
    } else {
        uint_to_bits(signed_i64_to_u64(vs[start as int], n), n)
            + signed_i64_seq_bits_tail_spec(vs, n, start + 1)
    }
}

pub proof fn lemma_signed_i32_seq_bits_len(vs: Seq<i32>, n: nat)
    ensures
        signed_i32_seq_bits_spec(vs, n).len() == vs.len() * n,
    decreases vs.len(),
{
    if vs.len() > 0 {
        lemma_signed_i32_seq_bits_len(vs.drop_last(), n);
        assert(((vs.len() - 1) * n + n) == vs.len() * n) by (nonlinear_arith);
    }
}

pub proof fn lemma_signed_i32_seq_bits_tail_len(vs: Seq<i32>, n: nat, start: nat)
    requires
        start <= vs.len(),
    ensures
        signed_i32_seq_bits_tail_spec(vs, n, start).len() == (vs.len() - start) * n,
    decreases vs.len() - start,
{
    if start < vs.len() {
        lemma_signed_i32_seq_bits_tail_len(vs, n, start + 1);
        assert((n + (vs.len() - (start + 1)) * n) == (vs.len() - start) * n) by (nonlinear_arith);
    } else {
        assert((0nat * n) == 0nat) by (nonlinear_arith);
    }
}

pub proof fn lemma_signed_i32_seq_bits_prefix_tail(vs: Seq<i32>, n: nat, k: nat)
    requires
        k <= vs.len(),
    ensures
        signed_i32_seq_bits_spec(vs, n)
            =~= signed_i32_seq_bits_spec(vs.subrange(0, k as int), n)
                + signed_i32_seq_bits_tail_spec(vs, n, k),
    decreases vs.len() - k,
{
    if k == vs.len() {
        assert(vs.subrange(0, k as int) =~= vs);
        assert(signed_i32_seq_bits_tail_spec(vs, n, k) =~= Seq::empty());
    } else {
        lemma_signed_i32_seq_bits_prefix_tail(vs, n, k + 1);
        let p_k1 = vs.subrange(0, (k + 1) as int);
        assert(p_k1.drop_last() =~= vs.subrange(0, k as int));
        assert(p_k1.last() == vs[k as int]);
    }
}

pub proof fn lemma_signed_i64_seq_bits_len(vs: Seq<i64>, n: nat)
    ensures
        signed_i64_seq_bits_spec(vs, n).len() == vs.len() * n,
    decreases vs.len(),
{
    if vs.len() > 0 {
        lemma_signed_i64_seq_bits_len(vs.drop_last(), n);
        assert(((vs.len() - 1) * n + n) == vs.len() * n) by (nonlinear_arith);
    }
}

pub proof fn lemma_signed_i64_seq_bits_tail_len(vs: Seq<i64>, n: nat, start: nat)
    requires
        start <= vs.len(),
    ensures
        signed_i64_seq_bits_tail_spec(vs, n, start).len() == (vs.len() - start) * n,
    decreases vs.len() - start,
{
    if start < vs.len() {
        lemma_signed_i64_seq_bits_tail_len(vs, n, start + 1);
        assert((n + (vs.len() - (start + 1)) * n) == (vs.len() - start) * n) by (nonlinear_arith);
    } else {
        assert((0nat * n) == 0nat) by (nonlinear_arith);
    }
}

pub proof fn lemma_signed_i64_seq_bits_prefix_tail(vs: Seq<i64>, n: nat, k: nat)
    requires
        k <= vs.len(),
    ensures
        signed_i64_seq_bits_spec(vs, n)
            =~= signed_i64_seq_bits_spec(vs.subrange(0, k as int), n)
                + signed_i64_seq_bits_tail_spec(vs, n, k),
    decreases vs.len() - k,
{
    if k == vs.len() {
        assert(vs.subrange(0, k as int) =~= vs);
        assert(signed_i64_seq_bits_tail_spec(vs, n, k) =~= Seq::empty());
    } else {
        lemma_signed_i64_seq_bits_prefix_tail(vs, n, k + 1);
        let p_k1 = vs.subrange(0, (k + 1) as int);
        assert(p_k1.drop_last() =~= vs.subrange(0, k as int));
        assert(p_k1.last() == vs[k as int]);
    }
}

pub proof fn lemma_signed_i64_fits_as_i32(v: i64, n: u32)
    requires
        1u32 <= n && n <= 32u32,
        signed_i64_fits(v, n as nat),
    ensures
        signed_i32_fits(v as i32, n as nat),
        (v as i32) as i64 == v,
        signed_i64_to_u64(v, n as nat) == signed_i32_to_u32(v as i32, n as nat) as u64,
{
    if n < 32u32 {
        let n64: u64 = n as u64;
        assert(
            1u32 <= n && n < 32u32 && n64 == (n as u64) ==> (
                (1i64 << sub(n64, 1u64)) == ((1i32 << sub(n, 1u32)) as i64)
                && (1i32 << sub(n, 1u32)) > 0i32
                && (1i64 << sub(n64, 1u64)) > 0i64
            )
        ) by (bit_vector);
        let half32: i32 = 1i32 << (n - 1u32);
        let half64: i64 = 1i64 << (n64 - 1u64);
        let lo64: i64 = (-half64) as i64;
        let hi64: i64 = (half64 - 1) as i64;
        assert(lo64 <= v && v <= hi64);
        assert(
            1u32 <= n && n < 32u32 && n64 == (n as u64)
            && half32 == (1i32 << sub(n, 1u32))
            && half64 == (1i64 << sub(n64, 1u64))
            && lo64 == sub(0i64, half64)
            && hi64 == sub(half64, 1i64)
            && lo64 <= v && v <= hi64
            ==> (
                ((v as i32) as i64 == v)
                && (sub(0i32, half32) <= (v as i32) && (v as i32) <= sub(half32, 1i32))
                && (((v as u64) & sub(1u64 << n64, 1u64)) == ((((v as i32) as u32) & sub(1u32 << n, 1u32)) as u64))
            )
        ) by (bit_vector);
    } else {
        assert((1i64 << 31u64) == 2_147_483_648i64) by (bit_vector);
        assert(-2_147_483_648i64 <= v && v <= 2_147_483_647i64);
        assert(
            (-2_147_483_648i64 <= v && v <= 2_147_483_647i64) ==> (
                ((v as i32) as i64 == v)
                && (((v as u64) & sub(1u64 << 32u64, 1u64)) == (((v as i32) as u32) as u64))
            )
        ) by (bit_vector);
    }
}

pub proof fn lemma_signed_i64_seq_to_i32_bits(vs: Seq<i64>, n: u32)
    requires
        1u32 <= n && n <= 32u32,
        forall|i: int| 0 <= i < vs.len() ==> signed_i64_fits(vs[i], n as nat),
    ensures
        signed_i64_seq_bits_spec(vs, n as nat)
            =~= signed_i32_seq_bits_spec(Seq::new(vs.len(), |i: int| vs[i] as i32), n as nat),
    decreases vs.len(),
{
    let v32 = Seq::new(vs.len(), |i: int| vs[i] as i32);
    if vs.len() > 0 {
        lemma_signed_i64_seq_to_i32_bits(vs.drop_last(), n);
        lemma_signed_i64_fits_as_i32(vs.last(), n);
        assert(v32.drop_last() =~= Seq::new(vs.drop_last().len(), |i: int| vs.drop_last()[i] as i32));
        assert(v32.last() == vs.last() as i32);
    }
}

pub proof fn lemma_rice_block_bits_len_ge_10(
    info: PartitionedRiceInfo,
    blocksize: nat,
    predictor_order: nat,
    residuals: Seq<i32>,
)
    requires
        rice_partitions_valid(
            info.method,
            info.partitions@,
            blocksize,
            predictor_order,
            info.partition_order as nat,
            residuals,
        ),
    ensures
        rice_block_bits(info, blocksize, predictor_order, residuals).len() >= 10,
{
    let porder = info.partition_order as nat;
    lemma_pow2_positive(porder);
    let num_parts = pow2(porder);
    assert(num_parts >= 1);
    let base_part_len = blocksize / num_parts;
    let parts_bits = rice_block_partitions_bits(
        info.method,
        info.partitions@,
        base_part_len,
        predictor_order,
        residuals,
        num_parts,
    );
    let last_p = (num_parts - 1) as int;
    let start: int = if last_p == 0 { 0int } else { last_p * (base_part_len as int) - (predictor_order as int) };
    let count: int = if last_p == 0 { (base_part_len as int) - (predictor_order as int) } else { base_part_len as int };
    let last_bits = rice_partition_bits(
        info.method,
        info.partitions@[last_p],
        residuals.subrange(start, start + count),
    );
    assert(last_bits.len() >= 4);
    assert(parts_bits.len() >= last_bits.len());
}

pub open spec fn subframe_type_spec(sf: Subframe) -> SubframeType {
    match sf.data {
        SubframeData::Constant { .. } => SubframeType::Constant,
        SubframeData::Verbatim { .. } => SubframeType::Verbatim,
        SubframeData::Fixed { order, .. } => SubframeType::Fixed(order),
        SubframeData::Lpc { order, .. } => SubframeType::Lpc(order),
    }
}

pub open spec fn subframe_valid_encode_spec(sf: Subframe, bps: u8, blocksize: u32) -> bool {
    1u8 <= bps && bps <= 33u8
        && sf.wasted_bits < bps
        && 1u32 <= blocksize && blocksize <= MAX_BLOCK_SIZE
        && ({
            let sub_bps: nat = (bps - sf.wasted_bits) as nat;
            match sf.data {
                SubframeData::Constant { value } => signed_i64_fits(value, sub_bps),
                SubframeData::Verbatim { samples } => match samples {
                    VerbatimSamples::I32(v) => {
                        v@.len() == blocksize as nat
                            && sub_bps <= 32
                            && forall|i: int| 0 <= i < v@.len() ==> signed_i32_fits(v@[i], sub_bps)
                    }
                    VerbatimSamples::I64(v) => {
                        v@.len() == blocksize as nat
                            && forall|i: int| 0 <= i < v@.len() ==> signed_i64_fits(v@[i], sub_bps)
                    }
                },
                SubframeData::Fixed { order, warmup, residual } => {
                    order <= MAX_FIXED_ORDER
                        && blocksize > order as u32
                        && warmup@.len() == order as nat
                        && (forall|i: int| 0 <= i < warmup@.len() ==> signed_i64_fits(warmup@[i], sub_bps))
                        && residual.residuals@.len() == (blocksize as nat) - (order as nat)
                        && rice_partitions_valid(
                            residual.info.method,
                            residual.info.partitions@,
                            blocksize as nat,
                            order as nat,
                            residual.info.partition_order as nat,
                            residual.residuals@,
                        )
                }
                SubframeData::Lpc {
                    order,
                    qlp_coeff_precision,
                    quantization_level,
                    qlp_coeff,
                    warmup,
                    residual,
                } => {
                    1u8 <= order && order <= MAX_LPC_ORDER
                        && blocksize > order as u32
                        && 1u8 <= qlp_coeff_precision && qlp_coeff_precision <= MAX_QLP_COEFF_PRECISION
                        && 0i8 <= quantization_level && quantization_level <= 15i8
                        && qlp_coeff@.len() == order as nat
                        && (forall|j: int| 0 <= j < qlp_coeff@.len() ==> signed_i32_fits(qlp_coeff@[j], qlp_coeff_precision as nat))
                        && warmup@.len() == order as nat
                        && (forall|i: int| 0 <= i < warmup@.len() ==> signed_i64_fits(warmup@[i], sub_bps))
                        && residual.residuals@.len() == (blocksize as nat) - (order as nat)
                        && rice_partitions_valid(
                            residual.info.method,
                            residual.info.partitions@,
                            blocksize as nat,
                            order as nat,
                            residual.info.partition_order as nat,
                            residual.residuals@,
                        )
                }
            }
        })
}

pub open spec fn subframe_body_bits_spec(
    data: SubframeData,
    sub_bps: nat,
    blocksize: u32,
) -> Seq<bool> {
    match data {
        SubframeData::Constant { value } => uint_to_bits(signed_i64_to_u64(value, sub_bps), sub_bps),
        SubframeData::Verbatim { samples } => match samples {
            VerbatimSamples::I32(v) => signed_i32_seq_bits_spec(v@, sub_bps),
            VerbatimSamples::I64(v) => signed_i64_seq_bits_spec(v@, sub_bps),
        },
        SubframeData::Fixed { order, warmup, residual } => {
            signed_i64_seq_bits_spec(warmup@, sub_bps)
                + rice_block_bits(residual.info, blocksize as nat, order as nat, residual.residuals@)
        }
        SubframeData::Lpc {
            order,
            qlp_coeff_precision,
            quantization_level,
            qlp_coeff,
            warmup,
            residual,
        } => {
            signed_i64_seq_bits_spec(warmup@, sub_bps)
                + uint_to_bits((qlp_coeff_precision - 1) as u64, 4nat)
                + uint_to_bits(signed_i32_to_u32(quantization_level as i32, 5nat) as u64, 5nat)
                + signed_i32_seq_bits_spec(qlp_coeff@, qlp_coeff_precision as nat)
                + rice_block_bits(residual.info, blocksize as nat, order as nat, residual.residuals@)
        }
    }
}

pub open spec fn subframe_bits_spec(sf: Subframe, bps: u8, blocksize: u32) -> Seq<bool> {
    let hdr = SubframeHeader {
        subframe_type: subframe_type_spec(sf),
        wasted_bits: sf.wasted_bits,
    };
    let sub_bps: nat = (bps - sf.wasted_bits) as nat;
    subframe_header_bits_spec(hdr) + subframe_body_bits_spec(sf.data, sub_bps, blocksize)
}

pub open spec fn residual_coding_equiv_spec(a: ResidualCoding, b: ResidualCoding) -> bool {
    a.info.method == b.info.method
        && a.info.partition_order == b.info.partition_order
        && a.info.partitions@ =~= b.info.partitions@
        && a.residuals@ =~= b.residuals@
}

pub open spec fn subframe_equiv_decoded_spec(orig: Subframe, dec: Subframe, bps: u8) -> bool {
    dec.wasted_bits == orig.wasted_bits
        && match (orig.data, dec.data) {
            (SubframeData::Constant { value: v1 }, SubframeData::Constant { value: v2 }) => v1 == v2,
            (
                SubframeData::Verbatim { samples: VerbatimSamples::I32(v1) },
                SubframeData::Verbatim { samples: VerbatimSamples::I32(v2) },
            ) => v1@ =~= v2@,
            (
                SubframeData::Verbatim { samples: VerbatimSamples::I64(v1) },
                SubframeData::Verbatim { samples: VerbatimSamples::I64(v2) },
            ) => (bps - orig.wasted_bits) == 33u8 && v1@ =~= v2@,
            (
                SubframeData::Verbatim { samples: VerbatimSamples::I64(v1) },
                SubframeData::Verbatim { samples: VerbatimSamples::I32(v2) },
            ) => {
                (bps - orig.wasted_bits) <= 32u8
                    && v1@.len() == v2@.len()
                    && forall|i: int| 0 <= i < v1@.len() ==> v2@[i] as i64 == v1@[i]
            }
            (
                SubframeData::Fixed { order: o1, warmup: w1, residual: r1 },
                SubframeData::Fixed { order: o2, warmup: w2, residual: r2 },
            ) => o1 == o2 && w1@ =~= w2@ && residual_coding_equiv_spec(r1, r2),
            (
                SubframeData::Lpc {
                    order: o1,
                    qlp_coeff_precision: p1,
                    quantization_level: q1,
                    qlp_coeff: c1,
                    warmup: w1,
                    residual: r1,
                },
                SubframeData::Lpc {
                    order: o2,
                    qlp_coeff_precision: p2,
                    quantization_level: q2,
                    qlp_coeff: c2,
                    warmup: w2,
                    residual: r2,
                },
            ) => {
                o1 == o2
                    && p1 == p2
                    && q1 == q2
                    && c1@ =~= c2@
                    && w1@ =~= w2@
                    && residual_coding_equiv_spec(r1, r2)
            }
            _ => false,
        }
}

} // verus!

/// Returns `true` iff `1 <= bps <= 64` and `v` fits in signed `bps`-bit two's complement.
#[cfg_attr(verus_only, verus_spec(ok =>
    ensures ok <==> signed_i64_fits(v, bps as nat),
))]
#[inline]
pub fn sample_fits_signed_i64(v: i64, bps: u8) -> bool {
    if bps < 1 || bps > 64 {
        return false;
    }
    if bps == 64 {
        return true;
    }
    proof! {
        let b64: u64 = bps as u64;
        assert(1u64 <= b64 && b64 < 64u64 ==> (1i64 << sub(b64, 1u64)) > 0i64) by (bit_vector);
    }
    let half: i64 = 1i64 << ((bps - 1) as u64);
    v >= -half && v < half
}

/// Returns `true` iff `1 <= bps <= 32` and every sample in `samples` fits in signed `bps`-bit two's complement.
#[cfg_attr(verus_only, verus_spec(ok =>
    ensures
        ok <==> (1u8 <= bps && bps <= 32u8
            && forall|i: int| 0 <= i < samples@.len() ==> signed_i32_fits(samples@[i], bps as nat)),
))]
pub fn samples_fit_signed_i32(samples: &[i32], bps: u8) -> bool {
    if bps < 1 || bps > 32 {
        return false;
    }
    if bps == 32 {
        return true;
    }
    proof! {
        let b32: u32 = bps as u32;
        assert(1u32 <= b32 && b32 < 32u32 ==> (1i32 << sub(b32, 1u32)) > 0i32) by (bit_vector);
    }
    let half: i32 = 1i32 << ((bps - 1) as u32);
    let lo: i32 = -half;
    let hi: i32 = half - 1;
    let n = samples.len();
    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= i <= n,
            n == samples@.len(),
            1u8 <= bps && bps < 32u8,
            half == (1i32 << ((bps - 1) as u32)),
            lo == -half,
            hi == half - 1,
            forall|k: int| 0 <= k < i ==> signed_i32_fits(samples@[k], bps as nat),
        decreases n - i,
    ))]
    while i < n {
        let v = samples[i];
        if v < lo || v > hi {
            proof! {
                assert(!signed_i32_fits(samples@[i as int], bps as nat));
            }
            return false;
        }
        i += 1;
    }
    true
}

/// Returns `true` iff `1 <= bps <= 64` and every sample in `samples` fits in signed `bps`-bit two's complement.
#[cfg_attr(verus_only, verus_spec(ok =>
    ensures
        ok <==> (1u8 <= bps && bps <= 64u8
            && forall|i: int| 0 <= i < samples@.len() ==> signed_i64_fits(samples@[i], bps as nat)),
))]
pub fn samples_fit_signed_i64(samples: &[i64], bps: u8) -> bool {
    if bps < 1 || bps > 64 {
        return false;
    }
    if bps == 64 {
        return true;
    }
    proof! {
        let b64: u64 = bps as u64;
        assert(1u64 <= b64 && b64 < 64u64 ==> (1i64 << sub(b64, 1u64)) > 0i64) by (bit_vector);
    }
    let half: i64 = 1i64 << ((bps - 1) as u64);
    let lo: i64 = -half;
    let hi: i64 = half - 1;
    let n = samples.len();
    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= i <= n,
            n == samples@.len(),
            1u8 <= bps && bps < 64u8,
            half == (1i64 << ((bps - 1) as u64)),
            lo == -half,
            hi == half - 1,
            forall|k: int| 0 <= k < i ==> signed_i64_fits(samples@[k], bps as nat),
        decreases n - i,
    ))]
    while i < n {
        let v = samples[i];
        if v < lo || v > hi {
            proof! {
                assert(!signed_i64_fits(samples@[i as int], bps as nat));
            }
            return false;
        }
        i += 1;
    }
    true
}

/// Pre-validates a single Rice/Rice2 partition range `residuals[offset..end]` without mutating any writer.
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        res.is_ok() <==> (
            offset <= end
            && end <= residuals@.len()
            && rice_partition_enc_valid(method, enc, residuals@.subrange(offset as int, end as int))
        ),
))]
fn validate_rice_partition_range(
    method: RiceCodingMethod,
    enc: RicePartitionEncoding,
    residuals: &[i32],
    offset: usize,
    end: usize,
) -> Result<(), CoreError> {
    let res_len = residuals.len();
    if offset > end || end > res_len {
        return Err(CoreError::OutOfBounds);
    }
    let escape: u8 = match method {
        RiceCodingMethod::Rice => 15,
        RiceCodingMethod::Rice2 => 31,
    };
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
                        offset <= idx && idx <= end,
                        end <= res_len,
                        res_len == residuals@.len(),
                        enc == RicePartitionEncoding::Escaped(0u8),
                        forall|k: int| offset <= k < idx ==> residuals@[k] == 0i32,
                    decreases end - idx,
                ))]
                while idx < end {
                    if residuals[idx] != 0 {
                        proof! {
                            let sub = residuals@.subrange(offset as int, end as int);
                            let rel: int = (idx - offset) as int;
                            assert(0 <= rel && rel < sub.len());
                            assert(sub[rel] == residuals@[idx as int]);
                            assert(sub[rel] != 0i32);
                            assert(!rice_partition_enc_valid(method, enc, sub));
                        }
                        return Err(CoreError::InvalidFormat("non-zero residual in 0-bit escaped partition"));
                    }
                    idx += 1;
                }
                proof! {
                    let sub = residuals@.subrange(offset as int, end as int);
                    assert forall|j: int| 0 <= j < sub.len() implies sub[j] == 0i32 by {
                        assert(sub[j] == residuals@[offset as int + j]);
                    };
                }
                Ok(())
            } else {
                proof! {
                    let rb32: u32 = raw_bits as u32;
                    assert(1u32 <= rb32 && rb32 <= 31u32 ==> (1i32 << sub(rb32, 1u32)) > 0i32) by (bit_vector);
                }
                let half: i32 = 1i32 << ((raw_bits - 1) as u32);
                let lo: i32 = -half;
                let hi: i32 = half - 1;
                let mut idx: usize = offset;
                #[cfg_attr(verus_only, verus_spec(
                    invariant
                        offset <= idx && idx <= end,
                        end <= res_len,
                        res_len == residuals@.len(),
                        enc == RicePartitionEncoding::Escaped(raw_bits),
                        1u8 <= raw_bits && raw_bits <= 31u8,
                        half == (1i32 << ((raw_bits - 1) as u32)),
                        lo == -half,
                        hi == half - 1,
                        forall|k: int| offset <= k < idx ==> signed_i32_fits(residuals@[k], raw_bits as nat),
                    decreases end - idx,
                ))]
                while idx < end {
                    let v = residuals[idx];
                    if v < lo || v > hi {
                        proof! {
                            let sub = residuals@.subrange(offset as int, end as int);
                            let rel: int = (idx - offset) as int;
                            assert(0 <= rel && rel < sub.len());
                            assert(sub[rel] == residuals@[idx as int]);
                            assert(!signed_i32_fits(sub[rel], raw_bits as nat));
                            assert(!rice_partition_enc_valid(method, enc, sub));
                        }
                        return Err(CoreError::OutOfBounds);
                    }
                    idx += 1;
                }
                proof! {
                    let sub = residuals@.subrange(offset as int, end as int);
                    assert forall|j: int| 0 <= j < sub.len() implies signed_i32_fits(sub[j], raw_bits as nat) by {
                        assert(sub[j] == residuals@[offset as int + j]);
                    };
                }
                Ok(())
            }
        }
    }
}

/// Pre-validates an entire partitioned Rice/Rice2 residual block without mutating any writer.
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        res.is_ok() <==> rice_partitions_valid(
            info.method,
            info.partitions@,
            blocksize as nat,
            predictor_order as nat,
            info.partition_order as nat,
            residuals@,
        ),
))]
fn validate_rice_block(
    info: &PartitionedRiceInfo,
    blocksize: usize,
    predictor_order: usize,
    residuals: &[i32],
) -> Result<(), CoreError> {
    if blocksize == 0 || predictor_order > blocksize || info.partition_order > 15 {
        return Err(CoreError::PartitionError);
    }
    let num_parts: usize = 1usize << (info.partition_order as u32);
    proof! {
        lemma_pow2_positive(info.partition_order as nat);
        lemma_u64_shl1_is_pow2(info.partition_order as u32);
        let po32: u32 = info.partition_order as u32;
        assert(po32 <= 15u32 ==> (1usize << po32) as u64 == (1u64 << po32)) by (bit_vector);
        assert(num_parts as nat == pow2(info.partition_order as nat));
        assert(num_parts >= 1);
    }
    if blocksize % num_parts != 0 {
        return Err(CoreError::PartitionError);
    }
    let part_samples = blocksize / num_parts;
    let parts = info.partitions.as_slice();
    if part_samples < predictor_order
        || residuals.len() != blocksize - predictor_order
        || parts.len() != num_parts
    {
        return Err(CoreError::PartitionError);
    }
    let mut offset: usize = 0;
    let mut p: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= p <= num_parts,
            num_parts as nat == pow2(info.partition_order as nat),
            num_parts >= 1,
            parts@ =~= info.partitions@,
            parts@.len() == num_parts,
            blocksize > 0,
            predictor_order <= blocksize,
            info.partition_order <= 15,
            blocksize % num_parts == 0,
            part_samples == blocksize / num_parts,
            part_samples >= predictor_order,
            residuals@.len() == blocksize - predictor_order,
            offset == (if p == 0 { 0int } else { (p as int) * (part_samples as int) - (predictor_order as int) }),
            offset <= residuals@.len(),
            forall|q: int| 0 <= q < p ==> {
                let st: int = if q == 0 { 0int } else { q * (part_samples as int) - (predictor_order as int) };
                let ct: int = if q == 0 { (part_samples - predictor_order) as int } else { part_samples as int };
                rice_partition_enc_valid(info.method, #[trigger] info.partitions@[q], residuals@.subrange(st, st + ct))
            },
        decreases num_parts - p,
    ))]
    while p < num_parts {
        let count = if p == 0 {
            part_samples - predictor_order
        } else {
            part_samples
        };
        proof! {
            assert((p as int + 1) * (part_samples as int) <= (num_parts as int) * (part_samples as int))
                by (nonlinear_arith)
                requires p < num_parts, part_samples >= 0;
            assert((num_parts as int) * (part_samples as int) == blocksize as int)
                by (nonlinear_arith)
                requires num_parts > 0, blocksize % num_parts == 0, part_samples == blocksize / num_parts;
            assert((p as int) * (part_samples as int) + (part_samples as int) == (p as int + 1) * (part_samples as int))
                by (nonlinear_arith);
            assert((offset as int) + (count as int) == (p as int + 1) * (part_samples as int) - (predictor_order as int));
            assert((offset as int) + (count as int) <= residuals@.len());
        }
        let end = offset + count;
        #[allow(clippy::question_mark)]
        if let Err(e) = validate_rice_partition_range(info.method, parts[p], residuals, offset, end) {
            proof! {
                let st: int = if p == 0 { 0int } else { (p as int) * (part_samples as int) - (predictor_order as int) };
                let ct: int = if p == 0 { (part_samples - predictor_order) as int } else { part_samples as int };
                assert(st == offset as int && st + ct == end as int);
                assert(offset <= end && end <= residuals@.len());
                assert(parts@[p as int] == info.partitions@[p as int]);
                assert(!rice_partition_enc_valid(info.method, info.partitions@[p as int], residuals@.subrange(st, st + ct)));
            }
            return Err(e);
        }
        offset = end;
        p += 1;
    }
    Ok(())
}

/// Pre-validates every header, sample-width, coefficient, warmup, and Rice invariant for
/// `Subframe::encode` before touching `BitWriter` (guarantees 100% atomic rollback on `Err`).
#[cfg_attr(verus_only, verus_spec(res =>
    ensures res.is_ok() <==> subframe_valid_encode_spec(*sf, bps, blocksize),
))]
fn validate_subframe_for_encode(sf: &Subframe, bps: u8, blocksize: u32) -> Result<(), CoreError> {
    if bps < 1 || bps > 33 || sf.wasted_bits >= bps || blocksize == 0 || blocksize > MAX_BLOCK_SIZE {
        return Err(CoreError::InvalidFormat("invalid subframe framing parameters"));
    }
    let sub_bps = bps - sf.wasted_bits;
    let bs = blocksize as usize;
    match &sf.data {
        SubframeData::Constant { value } => {
            if !sample_fits_signed_i64(*value, sub_bps) {
                return Err(CoreError::OutOfBounds);
            }
        }
        SubframeData::Verbatim { samples } => match samples {
            VerbatimSamples::I32(v) => {
                if v.len() != bs {
                    return Err(CoreError::OutOfBounds);
                }
                if sub_bps == 33 {
                    return Err(CoreError::InvalidFormat("33-bit verbatim requires I64 samples"));
                }
                if !samples_fit_signed_i32(v.as_slice(), sub_bps) {
                    return Err(CoreError::OutOfBounds);
                }
            }
            VerbatimSamples::I64(v) => {
                if v.len() != bs {
                    return Err(CoreError::OutOfBounds);
                }
                if !samples_fit_signed_i64(v.as_slice(), sub_bps) {
                    return Err(CoreError::OutOfBounds);
                }
            }
        },
        SubframeData::Fixed {
            order,
            warmup,
            residual,
        } => {
            if *order > MAX_FIXED_ORDER || blocksize <= *order as u32 {
                return Err(CoreError::InvalidFormat("invalid FIXED order vs blocksize"));
            }
            let ord = *order as usize;
            if warmup.len() != ord || residual.residuals.len() != bs - ord {
                return Err(CoreError::OutOfBounds);
            }
            if !samples_fit_signed_i64(warmup.as_slice(), sub_bps) {
                return Err(CoreError::OutOfBounds);
            }
            validate_rice_block(&residual.info, bs, ord, residual.residuals.as_slice())?;
        }
        SubframeData::Lpc {
            order,
            qlp_coeff_precision,
            quantization_level,
            qlp_coeff,
            warmup,
            residual,
        } => {
            if *order < 1
                || *order > MAX_LPC_ORDER
                || blocksize <= *order as u32
                || *qlp_coeff_precision < 1
                || *qlp_coeff_precision > MAX_QLP_COEFF_PRECISION
                || *quantization_level < 0
                || *quantization_level > 15
            {
                return Err(CoreError::InvalidFormat("invalid LPC subframe parameters"));
            }
            let ord = *order as usize;
            if qlp_coeff.len() != ord
                || warmup.len() != ord
                || residual.residuals.len() != bs - ord
            {
                return Err(CoreError::OutOfBounds);
            }
            if !samples_fit_signed_i32(qlp_coeff.as_slice(), *qlp_coeff_precision) {
                return Err(CoreError::OutOfBounds);
            }
            if !samples_fit_signed_i64(warmup.as_slice(), sub_bps) {
                return Err(CoreError::OutOfBounds);
            }
            validate_rice_block(&residual.info, bs, ord, residual.residuals.as_slice())?;
        }
    }
    Ok(())
}

/// Verified value-preserving clone of `PartitionedRiceInfo` (with full Verus equality postcondition).
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        res.method == src.method,
        res.partition_order == src.partition_order,
        res.partitions@ =~= src.partitions@,
))]
fn clone_rice_info(src: &PartitionedRiceInfo) -> PartitionedRiceInfo {
    let src_parts = src.partitions.as_slice();
    let n = src_parts.len();
    let mut parts: Vec<RicePartitionEncoding> = Vec::with_capacity(n);
    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= i <= n,
            n == src_parts@.len(),
            src_parts@ =~= src.partitions@,
            parts@.len() == i,
            forall|k: int| 0 <= k < i ==> parts@[k] == src_parts@[k],
        decreases n - i,
    ))]
    while i < n {
        parts.push(src_parts[i]);
        i += 1;
    }
    PartitionedRiceInfo {
        method: src.method,
        partition_order: src.partition_order,
        partitions: parts,
    }
}

#[cfg_attr(verus_only, verus_verify)]
impl Subframe {
    #[cfg_attr(verus_only, verus_spec(r => ensures r == subframe_type_spec(*self)))]
    pub fn subframe_type(&self) -> SubframeType {
        match &self.data {
            SubframeData::Constant { .. } => SubframeType::Constant,
            SubframeData::Verbatim { .. } => SubframeType::Verbatim,
            SubframeData::Fixed { order, .. } => SubframeType::Fixed(*order),
            SubframeData::Lpc { order, .. } => SubframeType::Lpc(*order),
        }
    }

    /// Encodes a complete subframe (`SubframeHeader` + body) for a channel of `bps` (`1..=33`)
    /// and `blocksize` (`1..=65535`). Atomic on error (`final(bw).bits_spec() =~= old(bw).bits_spec()`).
    #[cfg_attr(verus_only, verifier::rlimit(35))]
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(bw).wf(),
        ensures
            final(bw).wf(),
            res.is_err() ==> final(bw).bits_spec() =~= old(bw).bits_spec(),
            res.is_ok() ==> (
                subframe_valid_encode_spec(*self, bps, blocksize)
                && final(bw).bits_spec() =~= old(bw).bits_spec() + subframe_bits_spec(*self, bps, blocksize)
            ),
            subframe_valid_encode_spec(*self, bps, blocksize) ==> res.is_ok(),
    ))]
    pub fn encode(&self, bw: &mut BitWriter, bps: u8, blocksize: u32) -> Result<(), CoreError> {
        validate_subframe_for_encode(self, bps, blocksize)?;
        let sub_bps = (bps - self.wasted_bits) as u32;
        let bs = blocksize as usize;

        let hdr = SubframeHeader {
            subframe_type: self.subframe_type(),
            wasted_bits: self.wasted_bits,
        };
        hdr.encode(bw, bps)?;
        proof_decl! {
            let ghost hdr_end_bits = bw.bits_spec();
        }

        match &self.data {
            SubframeData::Constant { value } => {
                bw.write_signed_bits_i64(*value, sub_bps)?;
            }
            SubframeData::Verbatim { samples } => match samples {
                VerbatimSamples::I32(v) => {
                    let vs = v.as_slice();
                    let n = vs.len();
                    let mut i: usize = 0;
                    #[cfg_attr(verus_only, verus_spec(
                        invariant
                            0 <= i <= n,
                            n == bs,
                            vs@ =~= v@,
                            bs == v@.len(),
                            bw.wf(),
                            self.wasted_bits < bps,
                            sub_bps == (bps - self.wasted_bits) as u32,
                            sub_bps >= 1u32 && sub_bps <= 32u32,
                            subframe_valid_encode_spec(*self, bps, blocksize),
                            bw.bits_spec() =~= hdr_end_bits + signed_i32_seq_bits_spec(v@.subrange(0, i as int), sub_bps as nat),
                            forall|k: int| 0 <= k < bs ==> signed_i32_fits(v@[k], sub_bps as nat),
                        decreases n - i,
                    ))]
                    while i < n {
                        bw.write_signed_bits(vs[i], sub_bps)?;
                        proof! {
                            let p1 = v@.subrange(0, (i + 1) as int);
                            assert(p1.drop_last() =~= v@.subrange(0, i as int));
                            assert(p1.last() == v@[i as int]);
                        }
                        i += 1;
                    }
                    proof! {
                        assert(v@.subrange(0, bs as int) =~= v@);
                    }
                }
                VerbatimSamples::I64(v) => {
                    let vs = v.as_slice();
                    let n = vs.len();
                    let mut i: usize = 0;
                    #[cfg_attr(verus_only, verus_spec(
                        invariant
                            0 <= i <= n,
                            n == bs,
                            vs@ =~= v@,
                            bs == v@.len(),
                            bw.wf(),
                            self.wasted_bits < bps,
                            sub_bps == (bps - self.wasted_bits) as u32,
                            sub_bps >= 1u32 && sub_bps <= 33u32,
                            subframe_valid_encode_spec(*self, bps, blocksize),
                            bw.bits_spec() =~= hdr_end_bits + signed_i64_seq_bits_spec(v@.subrange(0, i as int), sub_bps as nat),
                            forall|k: int| 0 <= k < bs ==> signed_i64_fits(v@[k], sub_bps as nat),
                        decreases n - i,
                    ))]
                    while i < n {
                        bw.write_signed_bits_i64(vs[i], sub_bps)?;
                        proof! {
                            let p1 = v@.subrange(0, (i + 1) as int);
                            assert(p1.drop_last() =~= v@.subrange(0, i as int));
                            assert(p1.last() == v@[i as int]);
                        }
                        i += 1;
                    }
                    proof! {
                        assert(v@.subrange(0, bs as int) =~= v@);
                    }
                }
            },
            SubframeData::Fixed {
                order,
                warmup,
                residual,
            } => {
                let ord = *order as usize;
                let ws = warmup.as_slice();
                let wlen = ws.len();
                let mut i: usize = 0;
                #[cfg_attr(verus_only, verus_spec(
                    invariant
                        0 <= i <= wlen,
                        wlen == ord,
                        ws@ =~= warmup@,
                        ord == warmup@.len(),
                        bw.wf(),
                        self.wasted_bits < bps,
                        sub_bps == (bps - self.wasted_bits) as u32,
                        sub_bps >= 1u32 && sub_bps <= 33u32,
                        subframe_valid_encode_spec(*self, bps, blocksize),
                        bw.bits_spec() =~= hdr_end_bits + signed_i64_seq_bits_spec(warmup@.subrange(0, i as int), sub_bps as nat),
                        forall|k: int| 0 <= k < ord ==> signed_i64_fits(warmup@[k], sub_bps as nat),
                    decreases wlen - i,
                ))]
                while i < wlen {
                    bw.write_signed_bits_i64(ws[i], sub_bps)?;
                    proof! {
                        let p1 = warmup@.subrange(0, (i + 1) as int);
                        assert(p1.drop_last() =~= warmup@.subrange(0, i as int));
                        assert(p1.last() == warmup@[i as int]);
                    }
                    i += 1;
                }
                proof! {
                    assert(warmup@.subrange(0, ord as int) =~= warmup@);
                }
                bw.write_rice_block(&residual.info, bs, ord, residual.residuals.as_slice())?;
            }
            SubframeData::Lpc {
                order,
                qlp_coeff_precision,
                quantization_level,
                qlp_coeff,
                warmup,
                residual,
            } => {
                let ord = *order as usize;
                let ws = warmup.as_slice();
                let wlen = ws.len();
                let mut i: usize = 0;
                #[cfg_attr(verus_only, verus_spec(
                    invariant
                        0 <= i <= wlen,
                        wlen == ord,
                        ws@ =~= warmup@,
                        ord == warmup@.len(),
                        bw.wf(),
                        self.wasted_bits < bps,
                        sub_bps == (bps - self.wasted_bits) as u32,
                        sub_bps >= 1u32 && sub_bps <= 33u32,
                        subframe_valid_encode_spec(*self, bps, blocksize),
                        bw.bits_spec() =~= hdr_end_bits + signed_i64_seq_bits_spec(warmup@.subrange(0, i as int), sub_bps as nat),
                        forall|k: int| 0 <= k < ord ==> signed_i64_fits(warmup@[k], sub_bps as nat),
                    decreases wlen - i,
                ))]
                while i < wlen {
                    bw.write_signed_bits_i64(ws[i], sub_bps)?;
                    proof! {
                        let p1 = warmup@.subrange(0, (i + 1) as int);
                        assert(p1.drop_last() =~= warmup@.subrange(0, i as int));
                        assert(p1.last() == warmup@[i as int]);
                    }
                    i += 1;
                }
                proof! {
                    assert(warmup@.subrange(0, ord as int) =~= warmup@);
                    let rp: u32 = (*qlp_coeff_precision - 1) as u32;
                    assert(rp <= 14u32 ==> ((rp as u64) >> 4u64) == 0u64) by (bit_vector);
                    let ql: i32 = *quantization_level as i32;
                    assert(0i32 <= ql && ql <= 15i32 ==> (-16i32 <= ql && ql <= 15i32));
                    assert((1i32 << 4u32) == 16i32) by (bit_vector);
                }
                bw.write_bits((*qlp_coeff_precision - 1) as u32, 4)?;
                bw.write_signed_bits(*quantization_level as i32, 5)?;
                proof_decl! {
                    let ghost coeff_start_bits = bw.bits_spec();
                }
                let qc = qlp_coeff.as_slice();
                let qlen = qc.len();
                let mut j: usize = 0;
                #[cfg_attr(verus_only, verus_spec(
                    invariant
                        0 <= j <= qlen,
                        qlen == ord,
                        qc@ =~= qlp_coeff@,
                        ord == qlp_coeff@.len(),
                        bw.wf(),
                        1u8 <= *qlp_coeff_precision && *qlp_coeff_precision <= MAX_QLP_COEFF_PRECISION,
                        subframe_valid_encode_spec(*self, bps, blocksize),
                        bw.bits_spec() =~= coeff_start_bits
                            + signed_i32_seq_bits_spec(qlp_coeff@.subrange(0, j as int), *qlp_coeff_precision as nat),
                        forall|k: int| 0 <= k < ord ==> signed_i32_fits(qlp_coeff@[k], *qlp_coeff_precision as nat),
                    decreases qlen - j,
                ))]
                while j < qlen {
                    bw.write_signed_bits(qc[j], *qlp_coeff_precision as u32)?;
                    proof! {
                        let p1 = qlp_coeff@.subrange(0, (j + 1) as int);
                        assert(p1.drop_last() =~= qlp_coeff@.subrange(0, j as int));
                        assert(p1.last() == qlp_coeff@[j as int]);
                    }
                    j += 1;
                }
                proof! {
                    assert(qlp_coeff@.subrange(0, ord as int) =~= qlp_coeff@);
                }
                bw.write_rice_block(&residual.info, bs, ord, residual.residuals.as_slice())?;
            }
        }
        proof! {
            assert(bw.bits_spec() =~= old(bw).bits_spec() + subframe_bits_spec(*self, bps, blocksize));
        }
        Ok(())
    }

    /// Decodes a complete subframe (`SubframeHeader` + body) for `bps` (`1..=33`) and `blocksize` (`1..=65535`).
    /// Enforces `blocksize > order`, decoder `qlp_coeff_precision in 1..=15` (rejects raw `0b1111`),
    /// and `quantization_level >= 0` (rejects negative shift). Atomic on error.
    #[cfg_attr(verus_only, verifier::rlimit(35))]
    #[cfg_attr(verus_only, verus_spec(res =>
        requires old(br).wf(),
        ensures
            final(br).wf(),
            final(br).data_spec() =~= old(br).data_spec(),
            res.is_err() ==> *final(br) == *old(br),
            forall|sf: Subframe, suffix: Seq<bool>|
                subframe_valid_encode_spec(sf, bps, blocksize)
                && old(br).remaining_bits_spec() =~= #[trigger] (subframe_bits_spec(sf, bps, blocksize) + suffix)
                ==> (
                    res.is_ok()
                    && subframe_equiv_decoded_spec(sf, res.unwrap(), bps)
                    && final(br).remaining_bits_spec() =~= suffix
                ),
    ))]
    pub fn decode(br: &mut BitReader<'_>, bps: u8, blocksize: u32) -> Result<Self, CoreError> {
        if bps < 1 || bps > 33 || blocksize == 0 || blocksize > MAX_BLOCK_SIZE {
            return Err(CoreError::InvalidFormat("invalid subframe decode parameters"));
        }
        let saved = *br;
        proof! {
            assert forall|sf: Subframe, suffix: Seq<bool>|
                subframe_valid_encode_spec(sf, bps, blocksize)
                && saved.remaining_bits_spec() =~= #[trigger] (subframe_bits_spec(sf, bps, blocksize) + suffix)
            implies ({
                let hdr_s = SubframeHeader { subframe_type: subframe_type_spec(sf), wasted_bits: sf.wasted_bits };
                let body_bits = subframe_bits_spec(sf, bps, blocksize).skip(subframe_header_bits_spec(hdr_s).len() as int);
                subframe_header_valid_spec(hdr_s, bps)
                && saved.remaining_bits_spec() =~= subframe_header_bits_spec(hdr_s) + (body_bits + suffix)
            }) by {
                let hdr_s = SubframeHeader { subframe_type: subframe_type_spec(sf), wasted_bits: sf.wasted_bits };
                assert(subframe_bits_spec(sf, bps, blocksize).subrange(0, subframe_header_bits_spec(hdr_s).len() as int)
                    =~= subframe_header_bits_spec(hdr_s));
            };
        }
        let hdr = SubframeHeader::decode(br, bps)?;
        let sub_bps = (bps - hdr.wasted_bits) as u32;
        let bs = blocksize as usize;
        proof_decl! {
            let ghost br_body = *br;
        }
        proof! {
            assert forall|sf: Subframe, suffix: Seq<bool>|
                subframe_valid_encode_spec(sf, bps, blocksize)
                && saved.remaining_bits_spec() =~= #[trigger] (subframe_bits_spec(sf, bps, blocksize) + suffix)
            implies (
                hdr == (SubframeHeader { subframe_type: subframe_type_spec(sf), wasted_bits: sf.wasted_bits })
                && br_body.remaining_bits_spec() =~= subframe_body_bits_spec(sf.data, sub_bps as nat, blocksize) + suffix
            ) by {
                let hdr_s = SubframeHeader { subframe_type: subframe_type_spec(sf), wasted_bits: sf.wasted_bits };
                let body = subframe_body_bits_spec(sf.data, (bps - sf.wasted_bits) as nat, blocksize);
                assert(saved.remaining_bits_spec() =~= subframe_header_bits_spec(hdr_s) + (body + suffix));
            };
        }

        let data = match hdr.subframe_type {
            SubframeType::Constant => {
                let value = match br.read_signed_bits_i64(sub_bps) {
                    Ok(v) => v,
                    Err(e) => {
                        *br = saved;
                        return Err(e);
                    }
                };
                proof! {
                    assert forall|sf: Subframe, suffix: Seq<bool>|
                        subframe_valid_encode_spec(sf, bps, blocksize)
                        && saved.remaining_bits_spec() =~= #[trigger] (subframe_bits_spec(sf, bps, blocksize) + suffix)
                    implies (
                        match sf.data {
                            SubframeData::Constant { value: orig_v } => value == orig_v && br.remaining_bits_spec() =~= suffix,
                            _ => false,
                        }
                    ) by {
                        match sf.data {
                            SubframeData::Constant { value: orig_v } => {
                                lemma_signed_i64_roundtrip(orig_v, sub_bps);
                                lemma_uint_to_bits_roundtrip(signed_i64_to_u64(orig_v, sub_bps as nat), sub_bps as nat);
                                let bits = uint_to_bits(signed_i64_to_u64(orig_v, sub_bps as nat), sub_bps as nat);
                                assert(br_body.remaining_bits_spec() =~= bits + suffix);
                                assert(br_body.remaining_bits_spec().subrange(0, sub_bps as int) =~= bits);
                                assert(br_body.remaining_bits_spec().skip(sub_bps as int) =~= suffix);
                            }
                            _ => {}
                        }
                    };
                }
                SubframeData::Constant { value }
            }
            SubframeType::Verbatim => {
                let d_res = decode_subframe_verbatim(br, sub_bps, bs);
                proof! {
                    assert forall|sf: Subframe, suffix: Seq<bool>|
                        subframe_valid_encode_spec(sf, bps, blocksize)
                        && saved.remaining_bits_spec() =~= #[trigger] (subframe_bits_spec(sf, bps, blocksize) + suffix)
                    implies (
                        d_res.is_ok()
                        && subframe_equiv_decoded_spec(sf, Subframe { data: d_res.unwrap(), wasted_bits: hdr.wasted_bits }, bps)
                        && br.remaining_bits_spec() =~= suffix
                    ) by {
                        match sf.data {
                            SubframeData::Verbatim { samples: VerbatimSamples::I32(v) } => {
                                assert(br_body.remaining_bits_spec() =~= signed_i32_seq_bits_spec(v@, sub_bps as nat) + suffix);
                            }
                            SubframeData::Verbatim { samples: VerbatimSamples::I64(v) } => {
                                assert(br_body.remaining_bits_spec() =~= signed_i64_seq_bits_spec(v@, sub_bps as nat) + suffix);
                            }
                            _ => {}
                        }
                    };
                }
                match d_res {
                    Ok(d) => d,
                    Err(e) => {
                        *br = saved;
                        return Err(e);
                    }
                }
            }
            SubframeType::Fixed(order) => {
                let d_res = decode_subframe_fixed(br, sub_bps, blocksize, order);
                proof! {
                    assert forall|sf: Subframe, suffix: Seq<bool>|
                        subframe_valid_encode_spec(sf, bps, blocksize)
                        && saved.remaining_bits_spec() =~= #[trigger] (subframe_bits_spec(sf, bps, blocksize) + suffix)
                    implies (
                        d_res.is_ok()
                        && subframe_equiv_decoded_spec(sf, Subframe { data: d_res.unwrap(), wasted_bits: hdr.wasted_bits }, bps)
                        && br.remaining_bits_spec() =~= suffix
                    ) by {
                        match sf.data {
                            SubframeData::Fixed { order: _o, warmup: w, residual: r } => {
                                assert(br_body.remaining_bits_spec() =~=
                                    signed_i64_seq_bits_spec(w@, sub_bps as nat)
                                    + (rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@) + suffix));
                            }
                            _ => {}
                        }
                    };
                }
                match d_res {
                    Ok(d) => d,
                    Err(e) => {
                        *br = saved;
                        return Err(e);
                    }
                }
            }
            SubframeType::Lpc(order) => {
                let d_res = decode_subframe_lpc(br, sub_bps, blocksize, order);
                proof! {
                    assert forall|sf: Subframe, suffix: Seq<bool>|
                        subframe_valid_encode_spec(sf, bps, blocksize)
                        && saved.remaining_bits_spec() =~= #[trigger] (subframe_bits_spec(sf, bps, blocksize) + suffix)
                    implies (
                        d_res.is_ok()
                        && subframe_equiv_decoded_spec(sf, Subframe { data: d_res.unwrap(), wasted_bits: hdr.wasted_bits }, bps)
                        && br.remaining_bits_spec() =~= suffix
                    ) by {
                        match sf.data {
                            SubframeData::Lpc {
                                qlp_coeff_precision: p,
                                quantization_level: q,
                                qlp_coeff: c,
                                warmup: w,
                                residual: r,
                                ..
                            } => {
                                assert(br_body.remaining_bits_spec() =~=
                                    signed_i64_seq_bits_spec(w@, sub_bps as nat)
                                    + uint_to_bits((p - 1) as u64, 4nat)
                                    + uint_to_bits(signed_i32_to_u32(q as i32, 5nat) as u64, 5nat)
                                    + signed_i32_seq_bits_spec(c@, p as nat)
                                    + rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@)
                                    + suffix);
                            }
                            _ => {}
                        }
                    };
                }
                match d_res {
                    Ok(d) => d,
                    Err(e) => {
                        *br = saved;
                        return Err(e);
                    }
                }
            }
        };

        Ok(Self {
            data,
            wasted_bits: hdr.wasted_bits,
        })
    }
}

#[cfg_attr(verus_only, verus_spec(res =>
    requires
        old(br).wf(),
        1u32 <= sub_bps && sub_bps <= 33u32,
        1usize <= bs && bs <= MAX_BLOCK_SIZE as usize,
    ensures
        final(br).wf(),
        final(br).data_spec() =~= old(br).data_spec(),
        res.is_err() ==> *final(br) == *old(br),
        forall|v: Seq<i32>, suffix: Seq<bool>|
            sub_bps <= 32u32
            && v.len() == bs
            && (forall|k: int| 0 <= k < bs ==> signed_i32_fits(v[k], sub_bps as nat))
            && old(br).remaining_bits_spec() =~= #[trigger] (signed_i32_seq_bits_spec(v, sub_bps as nat) + suffix)
            ==> (
                res.is_ok()
                && match res.unwrap() {
                    SubframeData::Verbatim { samples: VerbatimSamples::I32(out) } => out@ =~= v,
                    _ => false,
                }
                && final(br).remaining_bits_spec() =~= suffix
            ),
        forall|v: Seq<i64>, suffix: Seq<bool>|
            v.len() == bs
            && (forall|k: int| 0 <= k < bs ==> signed_i64_fits(v[k], sub_bps as nat))
            && old(br).remaining_bits_spec() =~= #[trigger] (signed_i64_seq_bits_spec(v, sub_bps as nat) + suffix)
            ==> (
                res.is_ok()
                && match res.unwrap() {
                    SubframeData::Verbatim { samples: VerbatimSamples::I32(out) } =>
                        sub_bps <= 32u32
                        && out@.len() == bs
                        && (forall|k: int| 0 <= k < bs ==> out@[k] as i64 == v[k]),
                    SubframeData::Verbatim { samples: VerbatimSamples::I64(out) } =>
                        sub_bps == 33u32 && out@ =~= v,
                    _ => false,
                }
                && final(br).remaining_bits_spec() =~= suffix
            ),
))]
#[inline]
fn decode_subframe_verbatim(
    br: &mut BitReader<'_>,
    sub_bps: u32,
    bs: usize,
) -> Result<SubframeData, CoreError> {
    let saved = *br;
    proof! {
        assert((bs as u64) * (sub_bps as u64) <= 65_535u64 * 33u64) by (nonlinear_arith)
            requires bs <= 65_535usize, sub_bps <= 33u32;
    }
    let needed_bits: u64 = (bs as u64) * (sub_bps as u64);
    proof! {
        assert forall|v: Seq<i32>, suffix: Seq<bool>|
            v.len() == bs
            && saved.remaining_bits_spec() =~= #[trigger] (signed_i32_seq_bits_spec(v, sub_bps as nat) + suffix)
        implies saved.remaining_bits_spec().len() >= needed_bits as nat by {
            lemma_signed_i32_seq_bits_len(v, sub_bps as nat);
        };
        assert forall|v: Seq<i64>, suffix: Seq<bool>|
            v.len() == bs
            && saved.remaining_bits_spec() =~= #[trigger] (signed_i64_seq_bits_spec(v, sub_bps as nat) + suffix)
        implies saved.remaining_bits_spec().len() >= needed_bits as nat by {
            lemma_signed_i64_seq_bits_len(v, sub_bps as nat);
        };
    }
    if !has_remaining_bits(br, needed_bits) {
        *br = saved;
        return Err(CoreError::UnexpectedEof);
    }
    if sub_bps <= 32 {
        proof! {
            assert forall|v: Seq<i32>, suffix: Seq<bool>|
                v.len() == bs
                && saved.remaining_bits_spec() =~= #[trigger] (signed_i32_seq_bits_spec(v, sub_bps as nat) + suffix)
            implies br.remaining_bits_spec() =~= signed_i32_seq_bits_tail_spec(v, sub_bps as nat, 0nat) + suffix by {
                lemma_signed_i32_seq_bits_prefix_tail(v, sub_bps as nat, 0nat);
                assert(signed_i32_seq_bits_spec(v.subrange(0, 0), sub_bps as nat) =~= Seq::empty());
            };
            assert forall|v: Seq<i64>, suffix: Seq<bool>|
                v.len() == bs
                && saved.remaining_bits_spec() =~= #[trigger] (signed_i64_seq_bits_spec(v, sub_bps as nat) + suffix)
            implies br.remaining_bits_spec() =~= signed_i64_seq_bits_tail_spec(v, sub_bps as nat, 0nat) + suffix by {
                lemma_signed_i64_seq_bits_prefix_tail(v, sub_bps as nat, 0nat);
                assert(signed_i64_seq_bits_spec(v.subrange(0, 0), sub_bps as nat) =~= Seq::empty());
            };
        }
        let mut samples = Vec::with_capacity(bs);
        let mut i: usize = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant
                0 <= i <= bs,
                1u32 <= sub_bps && sub_bps <= 32u32,
                br.wf(),
                br.data_spec() =~= old(br).data_spec(),
                saved == *old(br),
                saved.wf(),
                samples@.len() == i,
                forall|v: Seq<i32>, suffix: Seq<bool>|
                    v.len() == bs
                    && (forall|k: int| 0 <= k < bs ==> signed_i32_fits(v[k], sub_bps as nat))
                    && saved.remaining_bits_spec() =~= #[trigger] (signed_i32_seq_bits_spec(v, sub_bps as nat) + suffix)
                    ==> (
                        br.remaining_bits_spec() =~= signed_i32_seq_bits_tail_spec(v, sub_bps as nat, i as nat) + suffix
                        && (forall|k: int| 0 <= k < i ==> samples@[k] == v[k])
                    ),
                forall|v: Seq<i64>, suffix: Seq<bool>|
                    v.len() == bs
                    && (forall|k: int| 0 <= k < bs ==> signed_i64_fits(v[k], sub_bps as nat))
                    && saved.remaining_bits_spec() =~= #[trigger] (signed_i64_seq_bits_spec(v, sub_bps as nat) + suffix)
                    ==> (
                        br.remaining_bits_spec() =~= signed_i64_seq_bits_tail_spec(v, sub_bps as nat, i as nat) + suffix
                        && (forall|k: int| 0 <= k < i ==> samples@[k] as i64 == v[k])
                    ),
            decreases bs - i,
        ))]
        while i < bs {
            proof! {
                assert forall|v: Seq<i32>, suffix: Seq<bool>|
                    v.len() == bs
                    && (forall|k: int| 0 <= k < bs ==> signed_i32_fits(v[k], sub_bps as nat))
                    && saved.remaining_bits_spec() =~= #[trigger] (signed_i32_seq_bits_spec(v, sub_bps as nat) + suffix)
                implies br.remaining_bits_spec().len() >= sub_bps as nat by {
                    if i == 0 {
                        lemma_signed_i32_seq_bits_prefix_tail(v, sub_bps as nat, 0);
                    }
                    assert(br.remaining_bits_spec() =~=
                        uint_to_bits(signed_i32_to_u32(v[i as int], sub_bps as nat) as u64, sub_bps as nat)
                        + (signed_i32_seq_bits_tail_spec(v, sub_bps as nat, (i + 1) as nat) + suffix));
                };
                assert forall|v: Seq<i64>, suffix: Seq<bool>|
                    v.len() == bs
                    && (forall|k: int| 0 <= k < bs ==> signed_i64_fits(v[k], sub_bps as nat))
                    && saved.remaining_bits_spec() =~= #[trigger] (signed_i64_seq_bits_spec(v, sub_bps as nat) + suffix)
                implies br.remaining_bits_spec().len() >= sub_bps as nat by {
                    if i == 0 {
                        lemma_signed_i64_seq_bits_prefix_tail(v, sub_bps as nat, 0);
                    }
                    assert(br.remaining_bits_spec() =~=
                        uint_to_bits(signed_i64_to_u64(v[i as int], sub_bps as nat), sub_bps as nat)
                        + (signed_i64_seq_bits_tail_spec(v, sub_bps as nat, (i + 1) as nat) + suffix));
                };
            }
            proof_decl! {
                let ghost br_pre = *br;
            }
            let s = match br.read_signed_bits(sub_bps) {
                Ok(v) => v,
                Err(e) => {
                    *br = saved;
                    return Err(e);
                }
            };
            proof! {
                assert forall|v: Seq<i32>, suffix: Seq<bool>|
                    v.len() == bs
                    && (forall|k: int| 0 <= k < bs ==> signed_i32_fits(v[k], sub_bps as nat))
                    && saved.remaining_bits_spec() =~= #[trigger] (signed_i32_seq_bits_spec(v, sub_bps as nat) + suffix)
                implies (
                    s == v[i as int]
                    && br.remaining_bits_spec() =~= signed_i32_seq_bits_tail_spec(v, sub_bps as nat, (i + 1) as nat) + suffix
                ) by {
                    let u = signed_i32_to_u32(v[i as int], sub_bps as nat);
                    lemma_signed_i32_roundtrip(v[i as int], sub_bps);
                    assert(sub_bps < 32u32 ==> ((u as u64) >> (sub_bps as u64)) == 0u64) by (bit_vector)
                        requires sub_bps < 32u32 ==> (u >> sub_bps) == 0u32;
                    assert(sub_bps == 32u32 ==> ((u as u64) >> 32u64) == 0u64) by (bit_vector);
                    lemma_uint_to_bits_roundtrip(u as u64, sub_bps as nat);
                    let bits = uint_to_bits(u as u64, sub_bps as nat);
                    let rest = signed_i32_seq_bits_tail_spec(v, sub_bps as nat, (i + 1) as nat) + suffix;
                    assert(br_pre.remaining_bits_spec() =~= bits + rest);
                    assert(br_pre.remaining_bits_spec().subrange(0, sub_bps as int) =~= bits);
                    assert(br_pre.remaining_bits_spec().skip(sub_bps as int) =~= rest);
                };
                assert forall|v: Seq<i64>, suffix: Seq<bool>|
                    v.len() == bs
                    && (forall|k: int| 0 <= k < bs ==> signed_i64_fits(v[k], sub_bps as nat))
                    && saved.remaining_bits_spec() =~= #[trigger] (signed_i64_seq_bits_spec(v, sub_bps as nat) + suffix)
                implies (
                    s as i64 == v[i as int]
                    && br.remaining_bits_spec() =~= signed_i64_seq_bits_tail_spec(v, sub_bps as nat, (i + 1) as nat) + suffix
                ) by {
                    lemma_signed_i64_fits_as_i32(v[i as int], sub_bps);
                    let v32 = v[i as int] as i32;
                    let u = signed_i32_to_u32(v32, sub_bps as nat);
                    lemma_signed_i32_roundtrip(v32, sub_bps);
                    assert(sub_bps < 32u32 ==> ((u as u64) >> (sub_bps as u64)) == 0u64) by (bit_vector)
                        requires sub_bps < 32u32 ==> (u >> sub_bps) == 0u32;
                    assert(sub_bps == 32u32 ==> ((u as u64) >> 32u64) == 0u64) by (bit_vector);
                    lemma_uint_to_bits_roundtrip(u as u64, sub_bps as nat);
                    let bits = uint_to_bits(u as u64, sub_bps as nat);
                    let rest = signed_i64_seq_bits_tail_spec(v, sub_bps as nat, (i + 1) as nat) + suffix;
                    assert(br_pre.remaining_bits_spec() =~= bits + rest);
                    assert(br_pre.remaining_bits_spec().subrange(0, sub_bps as int) =~= bits);
                    assert(br_pre.remaining_bits_spec().skip(sub_bps as int) =~= rest);
                };
            }
            samples.push(s);
            i += 1;
        }
        Ok(SubframeData::Verbatim {
            samples: VerbatimSamples::I32(samples),
        })
    } else {
        proof! {
            assert forall|v: Seq<i64>, suffix: Seq<bool>|
                v.len() == bs
                && saved.remaining_bits_spec() =~= #[trigger] (signed_i64_seq_bits_spec(v, sub_bps as nat) + suffix)
            implies br.remaining_bits_spec() =~= signed_i64_seq_bits_tail_spec(v, sub_bps as nat, 0nat) + suffix by {
                lemma_signed_i64_seq_bits_prefix_tail(v, sub_bps as nat, 0nat);
                assert(signed_i64_seq_bits_spec(v.subrange(0, 0), sub_bps as nat) =~= Seq::empty());
            };
        }
        let mut samples = Vec::with_capacity(bs);
        let mut i: usize = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant
                0 <= i <= bs,
                sub_bps == 33u32,
                br.wf(),
                br.data_spec() =~= old(br).data_spec(),
                saved == *old(br),
                saved.wf(),
                samples@.len() == i,
                forall|v: Seq<i64>, suffix: Seq<bool>|
                    v.len() == bs
                    && (forall|k: int| 0 <= k < bs ==> signed_i64_fits(v[k], sub_bps as nat))
                    && saved.remaining_bits_spec() =~= #[trigger] (signed_i64_seq_bits_spec(v, sub_bps as nat) + suffix)
                    ==> (
                        br.remaining_bits_spec() =~= signed_i64_seq_bits_tail_spec(v, sub_bps as nat, i as nat) + suffix
                        && (forall|k: int| 0 <= k < i ==> samples@[k] == v[k])
                    ),
            decreases bs - i,
        ))]
        while i < bs {
            proof! {
                assert forall|v: Seq<i64>, suffix: Seq<bool>|
                    v.len() == bs
                    && (forall|k: int| 0 <= k < bs ==> signed_i64_fits(v[k], sub_bps as nat))
                    && saved.remaining_bits_spec() =~= #[trigger] (signed_i64_seq_bits_spec(v, sub_bps as nat) + suffix)
                implies br.remaining_bits_spec().len() >= sub_bps as nat by {
                    if i == 0 {
                        lemma_signed_i64_seq_bits_prefix_tail(v, sub_bps as nat, 0);
                    }
                    assert(br.remaining_bits_spec() =~=
                        uint_to_bits(signed_i64_to_u64(v[i as int], sub_bps as nat), sub_bps as nat)
                        + (signed_i64_seq_bits_tail_spec(v, sub_bps as nat, (i + 1) as nat) + suffix));
                };
            }
            proof_decl! {
                let ghost br_pre = *br;
            }
            let s = match br.read_signed_bits_i64(sub_bps) {
                Ok(v) => v,
                Err(e) => {
                    *br = saved;
                    return Err(e);
                }
            };
            proof! {
                assert forall|v: Seq<i64>, suffix: Seq<bool>|
                    v.len() == bs
                    && (forall|k: int| 0 <= k < bs ==> signed_i64_fits(v[k], sub_bps as nat))
                    && saved.remaining_bits_spec() =~= #[trigger] (signed_i64_seq_bits_spec(v, sub_bps as nat) + suffix)
                implies (
                    s == v[i as int]
                    && br.remaining_bits_spec() =~= signed_i64_seq_bits_tail_spec(v, sub_bps as nat, (i + 1) as nat) + suffix
                ) by {
                    let u = signed_i64_to_u64(v[i as int], sub_bps as nat);
                    lemma_signed_i64_roundtrip(v[i as int], sub_bps);
                    lemma_uint_to_bits_roundtrip(u, sub_bps as nat);
                    let bits = uint_to_bits(u, sub_bps as nat);
                    let rest = signed_i64_seq_bits_tail_spec(v, sub_bps as nat, (i + 1) as nat) + suffix;
                    assert(br_pre.remaining_bits_spec() =~= bits + rest);
                    assert(br_pre.remaining_bits_spec().subrange(0, sub_bps as int) =~= bits);
                    assert(br_pre.remaining_bits_spec().skip(sub_bps as int) =~= rest);
                };
            }
            samples.push(s);
            i += 1;
        }
        Ok(SubframeData::Verbatim {
            samples: VerbatimSamples::I64(samples),
        })
    }
}

#[cfg_attr(verus_only, verus_spec(res =>
    requires
        old(br).wf(),
        1u32 <= sub_bps && sub_bps <= 33u32,
        1u32 <= blocksize && blocksize <= MAX_BLOCK_SIZE,
        order <= MAX_FIXED_ORDER,
    ensures
        final(br).wf(),
        final(br).data_spec() =~= old(br).data_spec(),
        res.is_err() ==> *final(br) == *old(br),
        forall|w: Seq<i64>, r: ResidualCoding, suffix: Seq<bool>|
            blocksize > order as u32
            && w.len() == order as nat
            && (forall|k: int| 0 <= k < w.len() ==> signed_i64_fits(w[k], sub_bps as nat))
            && r.residuals@.len() == (blocksize as nat) - (order as nat)
            && rice_partitions_valid(r.info.method, r.info.partitions@, blocksize as nat, order as nat, r.info.partition_order as nat, r.residuals@)
            && old(br).remaining_bits_spec() =~= #[trigger] (
                signed_i64_seq_bits_spec(w, sub_bps as nat)
                + (rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@) + suffix)
            )
            ==> (
                res.is_ok()
                && match res.unwrap() {
                    SubframeData::Fixed { order: o2, warmup: w2, residual: r2 } =>
                        o2 == order && w2@ =~= w && residual_coding_equiv_spec(r, r2),
                    _ => false,
                }
                && final(br).remaining_bits_spec() =~= suffix
            ),
))]
#[inline]
fn decode_subframe_fixed(
    br: &mut BitReader<'_>,
    sub_bps: u32,
    blocksize: u32,
    order: u8,
) -> Result<SubframeData, CoreError> {
    let saved = *br;
    if blocksize <= order as u32 {
        return Err(CoreError::InvalidSync);
    }
    let bs = blocksize as usize;
    let ord = order as usize;
    proof! {
        assert((ord as u64) * (sub_bps as u64) <= 255u64 * 33u64) by (nonlinear_arith)
            requires ord <= 255usize, sub_bps <= 33u32;
    }
    let min_fixed_bits: u64 = (ord as u64) * (sub_bps as u64) + 10u64;
    proof! {
        assert forall|w: Seq<i64>, r: ResidualCoding, suffix: Seq<bool>|
            w.len() == order as nat
            && rice_partitions_valid(r.info.method, r.info.partitions@, blocksize as nat, order as nat, r.info.partition_order as nat, r.residuals@)
            && saved.remaining_bits_spec() =~= #[trigger] (
                signed_i64_seq_bits_spec(w, sub_bps as nat)
                + (rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@) + suffix)
            )
        implies saved.remaining_bits_spec().len() >= min_fixed_bits as nat by {
            lemma_signed_i64_seq_bits_len(w, sub_bps as nat);
            lemma_rice_block_bits_len_ge_10(r.info, blocksize as nat, order as nat, r.residuals@);
        };
    }
    if !has_remaining_bits(br, min_fixed_bits) {
        *br = saved;
        return Err(CoreError::UnexpectedEof);
    }
    proof! {
        assert forall|w: Seq<i64>, r: ResidualCoding, suffix: Seq<bool>|
            w.len() == order as nat
            && saved.remaining_bits_spec() =~= #[trigger] (
                signed_i64_seq_bits_spec(w, sub_bps as nat)
                + (rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@) + suffix)
            )
        implies br.remaining_bits_spec() =~=
            signed_i64_seq_bits_tail_spec(w, sub_bps as nat, 0nat)
            + (rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@) + suffix) by {
            lemma_signed_i64_seq_bits_prefix_tail(w, sub_bps as nat, 0nat);
            assert(signed_i64_seq_bits_spec(w.subrange(0, 0), sub_bps as nat) =~= Seq::empty());
        };
    }
    let mut warmup = Vec::with_capacity(ord);
    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= i <= ord,
            ord == order as usize,
            bs == blocksize as usize,
            bs > ord,
            1u32 <= sub_bps && sub_bps <= 33u32,
            br.wf(),
            br.data_spec() =~= old(br).data_spec(),
            saved == *old(br),
            saved.wf(),
            warmup@.len() == i,
            forall|w: Seq<i64>, r: ResidualCoding, suffix: Seq<bool>|
                w.len() == order as nat
                && (forall|k: int| 0 <= k < w.len() ==> signed_i64_fits(w[k], sub_bps as nat))
                && r.residuals@.len() == (blocksize as nat) - (order as nat)
                && rice_partitions_valid(r.info.method, r.info.partitions@, blocksize as nat, order as nat, r.info.partition_order as nat, r.residuals@)
                && saved.remaining_bits_spec() =~= #[trigger] (
                    signed_i64_seq_bits_spec(w, sub_bps as nat)
                    + (rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@) + suffix)
                )
                ==> (
                    br.remaining_bits_spec() =~=
                        signed_i64_seq_bits_tail_spec(w, sub_bps as nat, i as nat)
                        + (rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@) + suffix)
                    && (forall|k: int| 0 <= k < i ==> warmup@[k] == w[k])
                ),
        decreases ord - i,
    ))]
    while i < ord {
        proof! {
            assert forall|w: Seq<i64>, r: ResidualCoding, suffix: Seq<bool>|
                w.len() == order as nat
                && (forall|k: int| 0 <= k < w.len() ==> signed_i64_fits(w[k], sub_bps as nat))
                && r.residuals@.len() == (blocksize as nat) - (order as nat)
                && rice_partitions_valid(r.info.method, r.info.partitions@, blocksize as nat, order as nat, r.info.partition_order as nat, r.residuals@)
                && saved.remaining_bits_spec() =~= #[trigger] (
                    signed_i64_seq_bits_spec(w, sub_bps as nat)
                    + (rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@) + suffix)
                )
            implies br.remaining_bits_spec().len() >= sub_bps as nat by {
                if i == 0 {
                    lemma_signed_i64_seq_bits_prefix_tail(w, sub_bps as nat, 0);
                }
                let rtail = rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@) + suffix;
                assert(br.remaining_bits_spec() =~=
                    uint_to_bits(signed_i64_to_u64(w[i as int], sub_bps as nat), sub_bps as nat)
                    + (signed_i64_seq_bits_tail_spec(w, sub_bps as nat, (i + 1) as nat) + rtail));
            };
        }
        proof_decl! {
            let ghost br_pre = *br;
        }
        let w = match br.read_signed_bits_i64(sub_bps) {
            Ok(v) => v,
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };
        proof! {
            assert forall|orig_w: Seq<i64>, r: ResidualCoding, suffix: Seq<bool>|
                orig_w.len() == order as nat
                && (forall|k: int| 0 <= k < orig_w.len() ==> signed_i64_fits(orig_w[k], sub_bps as nat))
                && r.residuals@.len() == (blocksize as nat) - (order as nat)
                && rice_partitions_valid(r.info.method, r.info.partitions@, blocksize as nat, order as nat, r.info.partition_order as nat, r.residuals@)
                && saved.remaining_bits_spec() =~= #[trigger] (
                    signed_i64_seq_bits_spec(orig_w, sub_bps as nat)
                    + (rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@) + suffix)
                )
            implies (
                w == orig_w[i as int]
                && br.remaining_bits_spec() =~=
                    signed_i64_seq_bits_tail_spec(orig_w, sub_bps as nat, (i + 1) as nat)
                    + (rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@) + suffix)
            ) by {
                let u = signed_i64_to_u64(orig_w[i as int], sub_bps as nat);
                lemma_signed_i64_roundtrip(orig_w[i as int], sub_bps);
                lemma_uint_to_bits_roundtrip(u, sub_bps as nat);
                let bits = uint_to_bits(u, sub_bps as nat);
                let rest = signed_i64_seq_bits_tail_spec(orig_w, sub_bps as nat, (i + 1) as nat)
                    + (rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@) + suffix);
                assert(br_pre.remaining_bits_spec() =~= bits + rest);
                assert(br_pre.remaining_bits_spec().subrange(0, sub_bps as int) =~= bits);
                assert(br_pre.remaining_bits_spec().skip(sub_bps as int) =~= rest);
            };
        }
        warmup.push(w);
        i += 1;
    }
    proof! {
        assert forall|orig_w: Seq<i64>, r: ResidualCoding, suffix: Seq<bool>|
            orig_w.len() == order as nat
            && (forall|k: int| 0 <= k < orig_w.len() ==> signed_i64_fits(orig_w[k], sub_bps as nat))
            && r.residuals@.len() == (blocksize as nat) - (order as nat)
            && rice_partitions_valid(r.info.method, r.info.partitions@, blocksize as nat, order as nat, r.info.partition_order as nat, r.residuals@)
            && saved.remaining_bits_spec() =~= #[trigger] (
                signed_i64_seq_bits_spec(orig_w, sub_bps as nat)
                + (rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@) + suffix)
            )
        implies (
            warmup@ =~= orig_w
            && br.remaining_bits_spec() =~= rice_block_bits(r.info, bs as nat, ord as nat, r.residuals@) + suffix
            && br.remaining_bits_spec().len() >= 10
        ) by {
            assert(signed_i64_seq_bits_tail_spec(orig_w, sub_bps as nat, ord as nat) =~= Seq::empty());
            lemma_rice_block_bits_len_ge_10(r.info, bs as nat, ord as nat, r.residuals@);
        };
    }
    if !has_remaining_bits(br, 10u64) {
        *br = saved;
        return Err(CoreError::UnexpectedEof);
    }
    let mut residuals = vec![0i32; bs - ord];
    let info = match br.read_rice_block(bs, ord, residuals.as_mut_slice()) {
        Ok(info) => info,
        Err(e) => {
            *br = saved;
            return Err(e);
        }
    };
    Ok(SubframeData::Fixed {
        order,
        warmup,
        residual: ResidualCoding { info, residuals },
    })
}

#[cfg_attr(verus_only, verifier::rlimit(40))]
#[cfg_attr(verus_only, verus_spec(res =>
    requires
        old(br).wf(),
        1u32 <= sub_bps && sub_bps <= 33u32,
        1u32 <= blocksize && blocksize <= MAX_BLOCK_SIZE,
        1u8 <= order && order <= MAX_LPC_ORDER,
    ensures
        final(br).wf(),
        final(br).data_spec() =~= old(br).data_spec(),
        res.is_err() ==> *final(br) == *old(br),
        forall|p: u8, q: i8, c: Seq<i32>, w: Seq<i64>, r: ResidualCoding, suffix: Seq<bool>|
            blocksize > order as u32
            && 1u8 <= p && p <= MAX_QLP_COEFF_PRECISION
            && 0i8 <= q && q <= 15i8
            && c.len() == order as nat
            && (forall|k: int| 0 <= k < c.len() ==> signed_i32_fits(c[k], p as nat))
            && w.len() == order as nat
            && (forall|k: int| 0 <= k < w.len() ==> signed_i64_fits(w[k], sub_bps as nat))
            && r.residuals@.len() == (blocksize as nat) - (order as nat)
            && rice_partitions_valid(r.info.method, r.info.partitions@, blocksize as nat, order as nat, r.info.partition_order as nat, r.residuals@)
            && old(br).remaining_bits_spec() =~= #[trigger] (
                signed_i64_seq_bits_spec(w, sub_bps as nat)
                + uint_to_bits((p - 1) as u64, 4nat)
                + uint_to_bits(signed_i32_to_u32(q as i32, 5nat) as u64, 5nat)
                + signed_i32_seq_bits_spec(c, p as nat)
                + rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@)
                + suffix
            )
            ==> (
                res.is_ok()
                && match res.unwrap() {
                    SubframeData::Lpc {
                        order: o2,
                        qlp_coeff_precision: p2,
                        quantization_level: q2,
                        qlp_coeff: c2,
                        warmup: w2,
                        residual: r2,
                    } => {
                        o2 == order
                            && p2 == p
                            && q2 == q
                            && c2@ =~= c
                            && w2@ =~= w
                            && residual_coding_equiv_spec(r, r2)
                    }
                    _ => false,
                }
                && final(br).remaining_bits_spec() =~= suffix
            ),
))]
#[inline]
fn decode_subframe_lpc(
    br: &mut BitReader<'_>,
    sub_bps: u32,
    blocksize: u32,
    order: u8,
) -> Result<SubframeData, CoreError> {
    let saved = *br;
    if blocksize <= order as u32 {
        return Err(CoreError::InvalidSync);
    }
    let bs = blocksize as usize;
    let ord = order as usize;
    proof! {
        assert((ord as u64) * (sub_bps as u64) <= 255u64 * 33u64) by (nonlinear_arith)
            requires ord <= 255usize, sub_bps <= 33u32;
    }
    let min_lpc_hdr_bits: u64 = (ord as u64) * (sub_bps as u64) + 9u64;
    proof! {
        assert forall|p: u8, q: i8, c: Seq<i32>, w: Seq<i64>, r: ResidualCoding, suffix: Seq<bool>|
            1u8 <= p && p <= MAX_QLP_COEFF_PRECISION
            && 0i8 <= q && q <= 15i8
            && w.len() == order as nat
            && saved.remaining_bits_spec() =~= #[trigger] (
                signed_i64_seq_bits_spec(w, sub_bps as nat)
                + uint_to_bits((p - 1) as u64, 4nat)
                + uint_to_bits(signed_i32_to_u32(q as i32, 5nat) as u64, 5nat)
                + signed_i32_seq_bits_spec(c, p as nat)
                + rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@)
                + suffix
            )
        implies saved.remaining_bits_spec().len() >= min_lpc_hdr_bits as nat by {
            lemma_signed_i64_seq_bits_len(w, sub_bps as nat);
        };
    }
    if !has_remaining_bits(br, min_lpc_hdr_bits) {
        *br = saved;
        return Err(CoreError::UnexpectedEof);
    }
    proof! {
        assert forall|p: u8, q: i8, c: Seq<i32>, w: Seq<i64>, r: ResidualCoding, suffix: Seq<bool>|
            1u8 <= p && p <= MAX_QLP_COEFF_PRECISION
            && 0i8 <= q && q <= 15i8
            && w.len() == order as nat
            && saved.remaining_bits_spec() =~= #[trigger] (
                signed_i64_seq_bits_spec(w, sub_bps as nat)
                + uint_to_bits((p - 1) as u64, 4nat)
                + uint_to_bits(signed_i32_to_u32(q as i32, 5nat) as u64, 5nat)
                + signed_i32_seq_bits_spec(c, p as nat)
                + rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@)
                + suffix
            )
        implies br.remaining_bits_spec() =~=
            signed_i64_seq_bits_tail_spec(w, sub_bps as nat, 0nat)
            + (uint_to_bits((p - 1) as u64, 4nat)
                + uint_to_bits(signed_i32_to_u32(q as i32, 5nat) as u64, 5nat)
                + signed_i32_seq_bits_spec(c, p as nat)
                + rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@)
                + suffix) by {
            lemma_signed_i64_seq_bits_prefix_tail(w, sub_bps as nat, 0nat);
            assert(signed_i64_seq_bits_spec(w.subrange(0, 0), sub_bps as nat) =~= Seq::empty());
        };
    }
    let mut warmup = Vec::with_capacity(ord);
    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= i <= ord,
            ord == order as usize,
            bs == blocksize as usize,
            bs > ord,
            1u32 <= sub_bps && sub_bps <= 33u32,
            br.wf(),
            br.data_spec() =~= old(br).data_spec(),
            saved == *old(br),
            saved.wf(),
            warmup@.len() == i,
            forall|p: u8, q: i8, c: Seq<i32>, w: Seq<i64>, r: ResidualCoding, suffix: Seq<bool>|
                1u8 <= p && p <= MAX_QLP_COEFF_PRECISION
                && 0i8 <= q && q <= 15i8
                && c.len() == order as nat
                && (forall|k: int| 0 <= k < c.len() ==> signed_i32_fits(c[k], p as nat))
                && w.len() == order as nat
                && (forall|k: int| 0 <= k < w.len() ==> signed_i64_fits(w[k], sub_bps as nat))
                && r.residuals@.len() == (blocksize as nat) - (order as nat)
                && rice_partitions_valid(r.info.method, r.info.partitions@, blocksize as nat, order as nat, r.info.partition_order as nat, r.residuals@)
                && saved.remaining_bits_spec() =~= #[trigger] (
                    signed_i64_seq_bits_spec(w, sub_bps as nat)
                    + uint_to_bits((p - 1) as u64, 4nat)
                    + uint_to_bits(signed_i32_to_u32(q as i32, 5nat) as u64, 5nat)
                    + signed_i32_seq_bits_spec(c, p as nat)
                    + rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@)
                    + suffix
                )
                ==> (
                    br.remaining_bits_spec() =~=
                        signed_i64_seq_bits_tail_spec(w, sub_bps as nat, i as nat)
                        + (uint_to_bits((p - 1) as u64, 4nat)
                            + uint_to_bits(signed_i32_to_u32(q as i32, 5nat) as u64, 5nat)
                            + signed_i32_seq_bits_spec(c, p as nat)
                            + rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@)
                            + suffix)
                    && (forall|k: int| 0 <= k < i ==> warmup@[k] == w[k])
                ),
        decreases ord - i,
    ))]
    while i < ord {
        proof! {
            assert forall|p: u8, q: i8, c: Seq<i32>, w: Seq<i64>, r: ResidualCoding, suffix: Seq<bool>|
                1u8 <= p && p <= MAX_QLP_COEFF_PRECISION
                && 0i8 <= q && q <= 15i8
                && c.len() == order as nat
                && (forall|k: int| 0 <= k < c.len() ==> signed_i32_fits(c[k], p as nat))
                && w.len() == order as nat
                && (forall|k: int| 0 <= k < w.len() ==> signed_i64_fits(w[k], sub_bps as nat))
                && r.residuals@.len() == (blocksize as nat) - (order as nat)
                && rice_partitions_valid(r.info.method, r.info.partitions@, blocksize as nat, order as nat, r.info.partition_order as nat, r.residuals@)
                && saved.remaining_bits_spec() =~= #[trigger] (
                    signed_i64_seq_bits_spec(w, sub_bps as nat)
                    + uint_to_bits((p - 1) as u64, 4nat)
                    + uint_to_bits(signed_i32_to_u32(q as i32, 5nat) as u64, 5nat)
                    + signed_i32_seq_bits_spec(c, p as nat)
                    + rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@)
                    + suffix
                )
            implies br.remaining_bits_spec().len() >= sub_bps as nat by {
                if i == 0 {
                    lemma_signed_i64_seq_bits_prefix_tail(w, sub_bps as nat, 0);
                }
                let tail = uint_to_bits((p - 1) as u64, 4nat)
                    + uint_to_bits(signed_i32_to_u32(q as i32, 5nat) as u64, 5nat)
                    + signed_i32_seq_bits_spec(c, p as nat)
                    + rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@)
                    + suffix;
                assert(br.remaining_bits_spec() =~=
                    uint_to_bits(signed_i64_to_u64(w[i as int], sub_bps as nat), sub_bps as nat)
                    + (signed_i64_seq_bits_tail_spec(w, sub_bps as nat, (i + 1) as nat) + tail));
            };
        }
        proof_decl! {
            let ghost br_pre = *br;
        }
        let w = match br.read_signed_bits_i64(sub_bps) {
            Ok(v) => v,
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };
        proof! {
            assert forall|p: u8, q: i8, c: Seq<i32>, orig_w: Seq<i64>, r: ResidualCoding, suffix: Seq<bool>|
                1u8 <= p && p <= MAX_QLP_COEFF_PRECISION
                && 0i8 <= q && q <= 15i8
                && c.len() == order as nat
                && (forall|k: int| 0 <= k < c.len() ==> signed_i32_fits(c[k], p as nat))
                && orig_w.len() == order as nat
                && (forall|k: int| 0 <= k < orig_w.len() ==> signed_i64_fits(orig_w[k], sub_bps as nat))
                && r.residuals@.len() == (blocksize as nat) - (order as nat)
                && rice_partitions_valid(r.info.method, r.info.partitions@, blocksize as nat, order as nat, r.info.partition_order as nat, r.residuals@)
                && saved.remaining_bits_spec() =~= #[trigger] (
                    signed_i64_seq_bits_spec(orig_w, sub_bps as nat)
                    + uint_to_bits((p - 1) as u64, 4nat)
                    + uint_to_bits(signed_i32_to_u32(q as i32, 5nat) as u64, 5nat)
                    + signed_i32_seq_bits_spec(c, p as nat)
                    + rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@)
                    + suffix
                )
            implies (
                w == orig_w[i as int]
                && br.remaining_bits_spec() =~=
                    signed_i64_seq_bits_tail_spec(orig_w, sub_bps as nat, (i + 1) as nat)
                    + (uint_to_bits((p - 1) as u64, 4nat)
                        + uint_to_bits(signed_i32_to_u32(q as i32, 5nat) as u64, 5nat)
                        + signed_i32_seq_bits_spec(c, p as nat)
                        + rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@)
                        + suffix)
            ) by {
                let u = signed_i64_to_u64(orig_w[i as int], sub_bps as nat);
                lemma_signed_i64_roundtrip(orig_w[i as int], sub_bps);
                lemma_uint_to_bits_roundtrip(u, sub_bps as nat);
                let bits = uint_to_bits(u, sub_bps as nat);
                let rest = signed_i64_seq_bits_tail_spec(orig_w, sub_bps as nat, (i + 1) as nat)
                    + (uint_to_bits((p - 1) as u64, 4nat)
                        + uint_to_bits(signed_i32_to_u32(q as i32, 5nat) as u64, 5nat)
                        + signed_i32_seq_bits_spec(c, p as nat)
                        + rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@)
                        + suffix);
                assert(br_pre.remaining_bits_spec() =~= bits + rest);
                assert(br_pre.remaining_bits_spec().subrange(0, sub_bps as int) =~= bits);
                assert(br_pre.remaining_bits_spec().skip(sub_bps as int) =~= rest);
            };
        }
        warmup.push(w);
        i += 1;
    }
    proof_decl! {
        let ghost br_prec = *br;
    }
    proof! {
        assert forall|p: u8, q: i8, c: Seq<i32>, orig_w: Seq<i64>, r: ResidualCoding, suffix: Seq<bool>|
            1u8 <= p && p <= MAX_QLP_COEFF_PRECISION
            && 0i8 <= q && q <= 15i8
            && c.len() == order as nat
            && (forall|k: int| 0 <= k < c.len() ==> signed_i32_fits(c[k], p as nat))
            && orig_w.len() == order as nat
            && (forall|k: int| 0 <= k < orig_w.len() ==> signed_i64_fits(orig_w[k], sub_bps as nat))
            && r.residuals@.len() == (blocksize as nat) - (order as nat)
            && rice_partitions_valid(r.info.method, r.info.partitions@, blocksize as nat, order as nat, r.info.partition_order as nat, r.residuals@)
            && saved.remaining_bits_spec() =~= #[trigger] (
                signed_i64_seq_bits_spec(orig_w, sub_bps as nat)
                + uint_to_bits((p - 1) as u64, 4nat)
                + uint_to_bits(signed_i32_to_u32(q as i32, 5nat) as u64, 5nat)
                + signed_i32_seq_bits_spec(c, p as nat)
                + rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@)
                + suffix
            )
        implies br.remaining_bits_spec().len() >= 4 by {
            assert(signed_i64_seq_bits_tail_spec(orig_w, sub_bps as nat, ord as nat) =~= Seq::empty());
        };
    }
    let raw_prec = match br.read_bits(4) {
        Ok(v) => {
            proof! { assert((v & 0x0Fu32) <= 15u32) by (bit_vector); }
            (v & 0x0F) as u8
        }
        Err(e) => {
            *br = saved;
            return Err(e);
        }
    };
    proof! {
        assert forall|p: u8, q: i8, c: Seq<i32>, orig_w: Seq<i64>, r: ResidualCoding, suffix: Seq<bool>|
            1u8 <= p && p <= MAX_QLP_COEFF_PRECISION
            && 0i8 <= q && q <= 15i8
            && c.len() == order as nat
            && (forall|k: int| 0 <= k < c.len() ==> signed_i32_fits(c[k], p as nat))
            && orig_w.len() == order as nat
            && (forall|k: int| 0 <= k < orig_w.len() ==> signed_i64_fits(orig_w[k], sub_bps as nat))
            && r.residuals@.len() == (blocksize as nat) - (order as nat)
            && rice_partitions_valid(r.info.method, r.info.partitions@, blocksize as nat, order as nat, r.info.partition_order as nat, r.residuals@)
            && saved.remaining_bits_spec() =~= #[trigger] (
                signed_i64_seq_bits_spec(orig_w, sub_bps as nat)
                + uint_to_bits((p - 1) as u64, 4nat)
                + uint_to_bits(signed_i32_to_u32(q as i32, 5nat) as u64, 5nat)
                + signed_i32_seq_bits_spec(c, p as nat)
                + rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@)
                + suffix
            )
        implies (
            raw_prec == (p - 1u8) as u8
            && raw_prec != 0x0Fu8
            && warmup@ =~= orig_w
            && br.remaining_bits_spec() =~=
                uint_to_bits(signed_i32_to_u32(q as i32, 5nat) as u64, 5nat)
                + (signed_i32_seq_bits_spec(c, p as nat)
                    + rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@)
                    + suffix)
            && br.remaining_bits_spec().len() >= 5
        ) by {
            assert(signed_i64_seq_bits_tail_spec(orig_w, sub_bps as nat, ord as nat) =~= Seq::empty());
            let rp: u64 = (p - 1u8) as u64;
            assert(rp <= 14u64 ==> (rp >> 4u64) == 0u64 && (((rp as u32) & 0x0Fu32) == (rp as u32))) by (bit_vector);
            lemma_uint_to_bits_roundtrip(rp, 4nat);
            let bits = uint_to_bits(rp, 4nat);
            let rest = uint_to_bits(signed_i32_to_u32(q as i32, 5nat) as u64, 5nat)
                + (signed_i32_seq_bits_spec(c, p as nat)
                    + rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@)
                    + suffix);
            assert(br_prec.remaining_bits_spec() =~= bits + rest);
            assert(br_prec.remaining_bits_spec().subrange(0, 4) =~= bits);
            assert(br_prec.remaining_bits_spec().skip(4) =~= rest);
        };
    }
    if raw_prec == 0x0F {
        *br = saved;
        return Err(CoreError::InvalidSync);
    }
    let qlp_coeff_precision = raw_prec + 1;
    proof_decl! {
        let ghost br_shift = *br;
    }
    let raw_shift = match br.read_signed_bits(5) {
        Ok(v) => v,
        Err(e) => {
            *br = saved;
            return Err(e);
        }
    };
    proof! {
        assert forall|p: u8, q: i8, c: Seq<i32>, orig_w: Seq<i64>, r: ResidualCoding, suffix: Seq<bool>|
            1u8 <= p && p <= MAX_QLP_COEFF_PRECISION
            && 0i8 <= q && q <= 15i8
            && c.len() == order as nat
            && (forall|k: int| 0 <= k < c.len() ==> signed_i32_fits(c[k], p as nat))
            && orig_w.len() == order as nat
            && (forall|k: int| 0 <= k < orig_w.len() ==> signed_i64_fits(orig_w[k], sub_bps as nat))
            && r.residuals@.len() == (blocksize as nat) - (order as nat)
            && rice_partitions_valid(r.info.method, r.info.partitions@, blocksize as nat, order as nat, r.info.partition_order as nat, r.residuals@)
            && saved.remaining_bits_spec() =~= #[trigger] (
                signed_i64_seq_bits_spec(orig_w, sub_bps as nat)
                + uint_to_bits((p - 1) as u64, 4nat)
                + uint_to_bits(signed_i32_to_u32(q as i32, 5nat) as u64, 5nat)
                + signed_i32_seq_bits_spec(c, p as nat)
                + rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@)
                + suffix
            )
        implies (
            qlp_coeff_precision == p
            && raw_shift == q as i32
            && 0i32 <= raw_shift && raw_shift <= 15i32
            && br.remaining_bits_spec() =~=
                signed_i32_seq_bits_spec(c, p as nat)
                + (rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@) + suffix)
            && br.remaining_bits_spec().len() >= (ord as nat) * (p as nat) + 10
        ) by {
            let qi = q as i32;
            assert((1i32 << 4u32) == 16i32) by (bit_vector);
            assert(signed_i32_fits(qi, 5nat));
            let u = signed_i32_to_u32(qi, 5nat);
            lemma_signed_i32_roundtrip(qi, 5u32);
            assert(((u as u64) >> 5u64) == 0u64) by (bit_vector)
                requires (u >> 5u32) == 0u32;
            lemma_uint_to_bits_roundtrip(u as u64, 5nat);
            let bits = uint_to_bits(u as u64, 5nat);
            let rest = signed_i32_seq_bits_spec(c, p as nat)
                + (rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@) + suffix);
            assert(br_shift.remaining_bits_spec() =~= bits + rest);
            assert(br_shift.remaining_bits_spec().subrange(0, 5) =~= bits);
            assert(br_shift.remaining_bits_spec().skip(5) =~= rest);
            lemma_signed_i32_seq_bits_len(c, p as nat);
            lemma_rice_block_bits_len_ge_10(r.info, blocksize as nat, order as nat, r.residuals@);
        };
    }
    if raw_shift < 0 || raw_shift > 15 {
        *br = saved;
        return Err(CoreError::InvalidSync);
    }
    let quantization_level = raw_shift as i8;
    proof! {
        assert((ord as u64) * (qlp_coeff_precision as u64) <= 255u64 * 15u64) by (nonlinear_arith)
            requires ord <= 255usize, qlp_coeff_precision <= 15u8;
    }
    let min_lpc_body_bits: u64 = (ord as u64) * (qlp_coeff_precision as u64) + 10u64;
    if !has_remaining_bits(br, min_lpc_body_bits) {
        *br = saved;
        return Err(CoreError::UnexpectedEof);
    }
    proof! {
        assert forall|p: u8, q: i8, c: Seq<i32>, orig_w: Seq<i64>, r: ResidualCoding, suffix: Seq<bool>|
            1u8 <= p && p <= MAX_QLP_COEFF_PRECISION
            && 0i8 <= q && q <= 15i8
            && c.len() == order as nat
            && (forall|k: int| 0 <= k < c.len() ==> signed_i32_fits(c[k], p as nat))
            && orig_w.len() == order as nat
            && (forall|k: int| 0 <= k < orig_w.len() ==> signed_i64_fits(orig_w[k], sub_bps as nat))
            && r.residuals@.len() == (blocksize as nat) - (order as nat)
            && rice_partitions_valid(r.info.method, r.info.partitions@, blocksize as nat, order as nat, r.info.partition_order as nat, r.residuals@)
            && saved.remaining_bits_spec() =~= #[trigger] (
                signed_i64_seq_bits_spec(orig_w, sub_bps as nat)
                + uint_to_bits((p - 1) as u64, 4nat)
                + uint_to_bits(signed_i32_to_u32(q as i32, 5nat) as u64, 5nat)
                + signed_i32_seq_bits_spec(c, p as nat)
                + rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@)
                + suffix
            )
        implies br.remaining_bits_spec() =~=
            signed_i32_seq_bits_tail_spec(c, p as nat, 0nat)
            + (rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@) + suffix) by {
            lemma_signed_i32_seq_bits_prefix_tail(c, p as nat, 0nat);
            assert(signed_i32_seq_bits_spec(c.subrange(0, 0), p as nat) =~= Seq::empty());
        };
    }
    let mut qlp_coeff = Vec::with_capacity(ord);
    let mut j: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= j <= ord,
            ord == order as usize,
            bs == blocksize as usize,
            bs > ord,
            1u8 <= qlp_coeff_precision && qlp_coeff_precision <= MAX_QLP_COEFF_PRECISION,
            0i8 <= quantization_level && quantization_level <= 15i8,
            br.wf(),
            br.data_spec() =~= old(br).data_spec(),
            saved == *old(br),
            saved.wf(),
            qlp_coeff@.len() == j,
            forall|p: u8, q: i8, c: Seq<i32>, orig_w: Seq<i64>, r: ResidualCoding, suffix: Seq<bool>|
                1u8 <= p && p <= MAX_QLP_COEFF_PRECISION
                && 0i8 <= q && q <= 15i8
                && c.len() == order as nat
                && (forall|k: int| 0 <= k < c.len() ==> signed_i32_fits(c[k], p as nat))
                && orig_w.len() == order as nat
                && (forall|k: int| 0 <= k < orig_w.len() ==> signed_i64_fits(orig_w[k], sub_bps as nat))
                && r.residuals@.len() == (blocksize as nat) - (order as nat)
                && rice_partitions_valid(r.info.method, r.info.partitions@, blocksize as nat, order as nat, r.info.partition_order as nat, r.residuals@)
                && saved.remaining_bits_spec() =~= #[trigger] (
                    signed_i64_seq_bits_spec(orig_w, sub_bps as nat)
                    + uint_to_bits((p - 1) as u64, 4nat)
                    + uint_to_bits(signed_i32_to_u32(q as i32, 5nat) as u64, 5nat)
                    + signed_i32_seq_bits_spec(c, p as nat)
                    + rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@)
                    + suffix
                )
                ==> (
                    p == qlp_coeff_precision
                    && q == quantization_level
                    && warmup@ =~= orig_w
                    && br.remaining_bits_spec() =~=
                        signed_i32_seq_bits_tail_spec(c, p as nat, j as nat)
                        + (rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@) + suffix)
                    && (forall|k: int| 0 <= k < j ==> qlp_coeff@[k] == c[k])
                ),
        decreases ord - j,
    ))]
    while j < ord {
        proof! {
            assert forall|p: u8, q: i8, c: Seq<i32>, orig_w: Seq<i64>, r: ResidualCoding, suffix: Seq<bool>|
                1u8 <= p && p <= MAX_QLP_COEFF_PRECISION
                && 0i8 <= q && q <= 15i8
                && c.len() == order as nat
                && (forall|k: int| 0 <= k < c.len() ==> signed_i32_fits(c[k], p as nat))
                && orig_w.len() == order as nat
                && (forall|k: int| 0 <= k < orig_w.len() ==> signed_i64_fits(orig_w[k], sub_bps as nat))
                && r.residuals@.len() == (blocksize as nat) - (order as nat)
                && rice_partitions_valid(r.info.method, r.info.partitions@, blocksize as nat, order as nat, r.info.partition_order as nat, r.residuals@)
                && saved.remaining_bits_spec() =~= #[trigger] (
                    signed_i64_seq_bits_spec(orig_w, sub_bps as nat)
                    + uint_to_bits((p - 1) as u64, 4nat)
                    + uint_to_bits(signed_i32_to_u32(q as i32, 5nat) as u64, 5nat)
                    + signed_i32_seq_bits_spec(c, p as nat)
                    + rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@)
                    + suffix
                )
            implies br.remaining_bits_spec().len() >= qlp_coeff_precision as nat by {
                if j == 0 {
                    lemma_signed_i32_seq_bits_prefix_tail(c, p as nat, 0);
                }
                let rtail = rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@) + suffix;
                assert(br.remaining_bits_spec() =~=
                    uint_to_bits(signed_i32_to_u32(c[j as int], p as nat) as u64, p as nat)
                    + (signed_i32_seq_bits_tail_spec(c, p as nat, (j + 1) as nat) + rtail));
            };
        }
        proof_decl! {
            let ghost br_pre = *br;
        }
        let c = match br.read_signed_bits(qlp_coeff_precision as u32) {
            Ok(v) => v,
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };
        proof! {
            assert forall|p: u8, q: i8, orig_c: Seq<i32>, orig_w: Seq<i64>, r: ResidualCoding, suffix: Seq<bool>|
                1u8 <= p && p <= MAX_QLP_COEFF_PRECISION
                && 0i8 <= q && q <= 15i8
                && orig_c.len() == order as nat
                && (forall|k: int| 0 <= k < orig_c.len() ==> signed_i32_fits(orig_c[k], p as nat))
                && orig_w.len() == order as nat
                && (forall|k: int| 0 <= k < orig_w.len() ==> signed_i64_fits(orig_w[k], sub_bps as nat))
                && r.residuals@.len() == (blocksize as nat) - (order as nat)
                && rice_partitions_valid(r.info.method, r.info.partitions@, blocksize as nat, order as nat, r.info.partition_order as nat, r.residuals@)
                && saved.remaining_bits_spec() =~= #[trigger] (
                    signed_i64_seq_bits_spec(orig_w, sub_bps as nat)
                    + uint_to_bits((p - 1) as u64, 4nat)
                    + uint_to_bits(signed_i32_to_u32(q as i32, 5nat) as u64, 5nat)
                    + signed_i32_seq_bits_spec(orig_c, p as nat)
                    + rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@)
                    + suffix
                )
            implies (
                c == orig_c[j as int]
                && br.remaining_bits_spec() =~=
                    signed_i32_seq_bits_tail_spec(orig_c, p as nat, (j + 1) as nat)
                    + (rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@) + suffix)
            ) by {
                let u = signed_i32_to_u32(orig_c[j as int], p as nat);
                lemma_signed_i32_roundtrip(orig_c[j as int], p as u32);
                assert(((u as u64) >> (p as u64)) == 0u64) by (bit_vector)
                    requires (p as u32) <= 15u32, (u >> (p as u32)) == 0u32;
                lemma_uint_to_bits_roundtrip(u as u64, p as nat);
                let bits = uint_to_bits(u as u64, p as nat);
                let rest = signed_i32_seq_bits_tail_spec(orig_c, p as nat, (j + 1) as nat)
                    + (rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@) + suffix);
                assert(br_pre.remaining_bits_spec() =~= bits + rest);
                assert(br_pre.remaining_bits_spec().subrange(0, p as int) =~= bits);
                assert(br_pre.remaining_bits_spec().skip(p as int) =~= rest);
            };
        }
        qlp_coeff.push(c);
        j += 1;
    }
    proof! {
        assert forall|p: u8, q: i8, orig_c: Seq<i32>, orig_w: Seq<i64>, r: ResidualCoding, suffix: Seq<bool>|
            1u8 <= p && p <= MAX_QLP_COEFF_PRECISION
            && 0i8 <= q && q <= 15i8
            && orig_c.len() == order as nat
            && (forall|k: int| 0 <= k < orig_c.len() ==> signed_i32_fits(orig_c[k], p as nat))
            && orig_w.len() == order as nat
            && (forall|k: int| 0 <= k < orig_w.len() ==> signed_i64_fits(orig_w[k], sub_bps as nat))
            && r.residuals@.len() == (blocksize as nat) - (order as nat)
            && rice_partitions_valid(r.info.method, r.info.partitions@, blocksize as nat, order as nat, r.info.partition_order as nat, r.residuals@)
            && saved.remaining_bits_spec() =~= #[trigger] (
                signed_i64_seq_bits_spec(orig_w, sub_bps as nat)
                + uint_to_bits((p - 1) as u64, 4nat)
                + uint_to_bits(signed_i32_to_u32(q as i32, 5nat) as u64, 5nat)
                + signed_i32_seq_bits_spec(orig_c, p as nat)
                + rice_block_bits(r.info, blocksize as nat, order as nat, r.residuals@)
                + suffix
            )
        implies (
            qlp_coeff@ =~= orig_c
            && br.remaining_bits_spec() =~= rice_block_bits(r.info, bs as nat, ord as nat, r.residuals@) + suffix
        ) by {
            assert(signed_i32_seq_bits_tail_spec(orig_c, p as nat, ord as nat) =~= Seq::empty());
        };
    }
    let mut residuals = vec![0i32; bs - ord];
    let info = match br.read_rice_block(bs, ord, residuals.as_mut_slice()) {
        Ok(info) => info,
        Err(e) => {
            *br = saved;
            return Err(e);
        }
    };
    Ok(SubframeData::Lpc {
        order,
        qlp_coeff_precision,
        quantization_level,
        qlp_coeff,
        warmup,
        residual: ResidualCoding { info, residuals },
    })
}

// =========================================================================
// 10. End-to-End Subframe & Frame Codec (`SubframePlan`, `encode_frame`, `decode_frame`)
// =========================================================================

/// Subframe encoding strategy for one channel of a FLAC frame.
#[cfg_attr(verus_only, verus_verify)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SubframePlan {
    Constant {
        wasted_bits: u8,
    },
    Verbatim {
        wasted_bits: u8,
    },
    Fixed {
        wasted_bits: u8,
        order: u8,
        rice: PartitionedRiceInfo,
    },
    Lpc {
        wasted_bits: u8,
        qlp_coeff_precision: u8,
        quantization_level: i8,
        qlp_coeff: Vec<i32>,
        rice: PartitionedRiceInfo,
    },
}

/// Complete decoded FLAC frame (`FrameHeader` + reconstructed per-channel PCM + `FrameFooter`).
#[cfg_attr(verus_only, verus_verify)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DecodedFrame {
    pub header: FrameHeader,
    pub channels: Vec<Vec<i32>>,
    pub footer: FrameFooter,
}

verus! {

pub open spec fn plan_wasted_bits_spec(plan: SubframePlan) -> u8 {
    match plan {
        SubframePlan::Constant { wasted_bits } => wasted_bits,
        SubframePlan::Verbatim { wasted_bits } => wasted_bits,
        SubframePlan::Fixed { wasted_bits, .. } => wasted_bits,
        SubframePlan::Lpc { wasted_bits, .. } => wasted_bits,
    }
}

pub open spec fn shifted_i32_seq_spec(orig: Seq<i32>, wasted: u8) -> Seq<i32> {
    Seq::new(orig.len(), |i: int| orig[i] >> (wasted as u32))
}

pub open spec fn shifted_i64_seq_spec(orig: Seq<i64>, wasted: u8) -> Seq<i64> {
    Seq::new(orig.len(), |i: int| orig[i] >> (wasted as u64))
}

pub open spec fn subframe_reconstructs_i32_spec(
    sf: Subframe,
    orig: Seq<i32>,
    bps: u8,
) -> bool {
    1u8 <= bps && bps <= 32u8
        && sf.wasted_bits < bps
        && 1 <= orig.len() && orig.len() <= MAX_BLOCK_SIZE as nat
        && (forall|i: int| 0 <= i < orig.len() ==> has_wasted_bits_i32(orig[i], sf.wasted_bits as u32))
        && ({
            let shifted = shifted_i32_seq_spec(orig, sf.wasted_bits);
            match sf.data {
                SubframeData::Constant { value } => {
                    forall|i: int| 0 <= i < shifted.len() ==> value == shifted[i] as i64
                }
                SubframeData::Verbatim { samples } => match samples {
                    VerbatimSamples::I32(v) => v@ =~= shifted,
                    VerbatimSamples::I64(v) => {
                        v@.len() == shifted.len()
                            && forall|i: int| 0 <= i < shifted.len() ==> v@[i] == shifted[i] as i64
                    }
                },
                SubframeData::Fixed { order, warmup, residual } => {
                    order <= MAX_FIXED_ORDER
                        && orig.len() > order as nat
                        && warmup@.len() == order as nat
                        && (forall|j: int| 0 <= j < order as int ==> warmup@[j] == shifted[j] as i64)
                        && residual.residuals@.len() == orig.len() - order as nat
                        && forall|k: int| 0 <= k < residual.residuals@.len() ==>
                            residual.residuals@[k] as int == shifted[order as int + k] as int
                                - fixed_pred_spec(seq_i32_to_int(shifted), order as nat, order as int + k)
                }
                SubframeData::Lpc {
                    order,
                    qlp_coeff_precision,
                    quantization_level,
                    qlp_coeff,
                    warmup,
                    residual,
                } => {
                    1u8 <= order && order <= MAX_LPC_ORDER
                        && orig.len() > order as nat
                        && 1u8 <= qlp_coeff_precision && qlp_coeff_precision <= MAX_QLP_COEFF_PRECISION
                        && 0i8 <= quantization_level && quantization_level <= 15i8
                        && qlp_coeff@.len() == order as nat
                        && (forall|j: int| 0 <= j < order as int ==> QLP_COEFF_MIN <= qlp_coeff@[j] && qlp_coeff@[j] <= QLP_COEFF_MAX)
                        && warmup@.len() == order as nat
                        && (forall|j: int| 0 <= j < order as int ==> warmup@[j] == shifted[j] as i64)
                        && residual.residuals@.len() == orig.len() - order as nat
                        && forall|k: int| 0 <= k < residual.residuals@.len() ==>
                            residual.residuals@[k] as int == shifted[order as int + k] as int
                                - lpc_pred_spec(
                                    seq_i32_to_int(shifted),
                                    seq_i32_to_int(qlp_coeff@),
                                    order as int + k,
                                    quantization_level as nat,
                                )
                }
            }
        })
}

pub open spec fn subframe_reconstructs_i64_spec(
    sf: Subframe,
    orig: Seq<i64>,
    bps: u8,
) -> bool {
    1u8 <= bps && bps <= 33u8
        && sf.wasted_bits < bps
        && 1 <= orig.len() && orig.len() <= MAX_BLOCK_SIZE as nat
        && (forall|i: int| 0 <= i < orig.len() ==> has_wasted_bits_i64(orig[i], sf.wasted_bits as u32))
        && (forall|i: int| 0 <= i < orig.len() ==> LPC_I64_MIN <= orig[i] && orig[i] <= LPC_I64_MAX)
        && ({
            let shifted = shifted_i64_seq_spec(orig, sf.wasted_bits);
            (forall|i: int| 0 <= i < shifted.len() ==> LPC_I64_MIN <= shifted[i] && shifted[i] <= LPC_I64_MAX)
            && match sf.data {
                SubframeData::Constant { value } => {
                    forall|i: int| 0 <= i < shifted.len() ==> value == shifted[i]
                }
                SubframeData::Verbatim { samples } => match samples {
                    VerbatimSamples::I32(v) => {
                        v@.len() == shifted.len()
                            && forall|i: int| 0 <= i < shifted.len() ==> v@[i] as i64 == shifted[i]
                    }
                    VerbatimSamples::I64(v) => v@ =~= shifted,
                },
                SubframeData::Fixed { order, warmup, residual } => {
                    order <= MAX_FIXED_ORDER
                        && orig.len() > order as nat
                        && warmup@.len() == order as nat
                        && (forall|j: int| 0 <= j < order as int ==> warmup@[j] == shifted[j])
                        && residual.residuals@.len() == orig.len() - order as nat
                        && forall|k: int| 0 <= k < residual.residuals@.len() ==>
                            residual.residuals@[k] as int == shifted[order as int + k] as int
                                - fixed_pred_spec(seq_i64_to_int(shifted), order as nat, order as int + k)
                }
                SubframeData::Lpc {
                    order,
                    qlp_coeff_precision,
                    quantization_level,
                    qlp_coeff,
                    warmup,
                    residual,
                } => {
                    1u8 <= order && order <= MAX_LPC_ORDER
                        && orig.len() > order as nat
                        && 1u8 <= qlp_coeff_precision && qlp_coeff_precision <= MAX_QLP_COEFF_PRECISION
                        && 0i8 <= quantization_level && quantization_level <= 15i8
                        && qlp_coeff@.len() == order as nat
                        && (forall|j: int| 0 <= j < order as int ==> QLP_COEFF_MIN <= qlp_coeff@[j] && qlp_coeff@[j] <= QLP_COEFF_MAX)
                        && warmup@.len() == order as nat
                        && (forall|j: int| 0 <= j < order as int ==> warmup@[j] == shifted[j])
                        && residual.residuals@.len() == orig.len() - order as nat
                        && forall|k: int| 0 <= k < residual.residuals@.len() ==>
                            residual.residuals@[k] as int == shifted[order as int + k] as int
                                - lpc_pred_spec(
                                    seq_i64_to_int(shifted),
                                    seq_i32_to_int(qlp_coeff@),
                                    order as int + k,
                                    quantization_level as nat,
                                )
                }
            }
        })
}

pub proof fn lemma_subframe_reconstructs_i32_equiv(
    orig_sf: Subframe,
    dec_sf: Subframe,
    orig: Seq<i32>,
    bps: u8,
)
    requires
        subframe_reconstructs_i32_spec(orig_sf, orig, bps),
        subframe_equiv_decoded_spec(orig_sf, dec_sf, bps),
    ensures
        subframe_reconstructs_i32_spec(dec_sf, orig, bps),
{
    let shifted = shifted_i32_seq_spec(orig, orig_sf.wasted_bits);
    match (orig_sf.data, dec_sf.data) {
        (
            SubframeData::Verbatim { samples: VerbatimSamples::I64(v1) },
            SubframeData::Verbatim { samples: VerbatimSamples::I32(v2) },
        ) => {
            assert forall|i: int| 0 <= i < shifted.len() implies v2@[i] == shifted[i] by {
                assert(v2@[i] as i64 == v1@[i]);
                assert(v1@[i] == shifted[i] as i64);
            };
            assert(v2@ =~= shifted);
        }
        _ => {}
    }
}

pub proof fn lemma_subframe_reconstructs_i64_equiv(
    orig_sf: Subframe,
    dec_sf: Subframe,
    orig: Seq<i64>,
    bps: u8,
)
    requires
        subframe_reconstructs_i64_spec(orig_sf, orig, bps),
        subframe_equiv_decoded_spec(orig_sf, dec_sf, bps),
    ensures
        subframe_reconstructs_i64_spec(dec_sf, orig, bps),
{
}

proof fn lemma_signed_i32_shr_fits(v: i32, bps: u8, wasted: u8)
    requires
        1u8 <= bps && bps <= 32u8,
        wasted < bps,
        signed_i32_fits(v, bps as nat),
    ensures
        signed_i32_fits(v >> (wasted as u32), (bps - wasted) as nat),
        signed_i64_fits((v >> (wasted as u32)) as i64, (bps - wasted) as nat),
{
    let w32: u32 = wasted as u32;
    let b32: u32 = bps as u32;
    let sb32: u32 = (bps - wasted) as u32;
    let sh: i32 = v >> w32;
    if b32 == 32u32 && w32 == 0u32 {
        assert(sh == v) by (bit_vector)
            requires w32 == 0u32, sh == (v >> w32);
        assert((1i64 << 31u64) == 2_147_483_648i64) by (bit_vector);
    } else if b32 == 32u32 {
        assert({
            let h32: i32 = 1i32 << sub(sb32, 1u32);
            let h64: i64 = 1i64 << (sub(sb32, 1u32) as u64);
            h32 > 0i32 && sub(0i32, h32) <= sh && sh <= sub(h32, 1i32) && h64 == (h32 as i64)
        }) by (bit_vector)
            requires 1u32 <= w32 && w32 < 32u32, sb32 == sub(32u32, w32), sh == (v >> w32);
    } else {
        let hb: i32 = 1i32 << ((b32 - 1) as u32);
        assert(hb > 0i32) by (bit_vector)
            requires 1u32 <= b32 && b32 < 32u32, hb == (1i32 << sub(b32, 1u32));
        assert(-hb <= v && v <= hb - 1);
        assert({
            let h32: i32 = 1i32 << sub(sb32, 1u32);
            let h64: i64 = 1i64 << (sub(sb32, 1u32) as u64);
            h32 > 0i32 && sub(0i32, h32) <= sh && sh <= sub(h32, 1i32) && h64 == (h32 as i64)
        }) by (bit_vector)
            requires
                1u32 <= b32 && b32 < 32u32,
                w32 < b32,
                sb32 == sub(b32, w32),
                sh == (v >> w32),
                hb == (1i32 << sub(b32, 1u32)),
                hb > 0i32,
                sub(0i32, hb) <= v && v <= sub(hb, 1i32);
    }
}

proof fn lemma_signed_i64_shr_fits(v: i64, bps: u8, wasted: u8)
    requires
        1u8 <= bps && bps <= 33u8,
        wasted < bps,
        signed_i64_fits(v, bps as nat),
    ensures
        signed_i64_fits(v >> (wasted as u64), (bps - wasted) as nat),
        LPC_I64_MIN <= v && v <= LPC_I64_MAX,
        LPC_I64_MIN <= (v >> (wasted as u64)) && (v >> (wasted as u64)) <= LPC_I64_MAX,
        -FIXED_I64_LIMIT <= (v >> (wasted as u64)) && (v >> (wasted as u64)) <= FIXED_I64_LIMIT,
{
    let b64: u64 = bps as u64;
    let w64: u64 = wasted as u64;
    let sb64: u64 = (bps - wasted) as u64;
    let sh: i64 = v >> w64;
    let hb: i64 = 1i64 << ((b64 - 1) as u64);
    assert(hb > 0i64 && hb <= 4_294_967_296i64) by (bit_vector)
        requires 1u64 <= b64 && b64 <= 33u64, hb == (1i64 << sub(b64, 1u64));
    assert(-hb <= v && v <= hb - 1);
    assert({
        let hs: i64 = 1i64 << sub(sb64, 1u64);
        hs > 0i64 && hs <= 4_294_967_296i64
        && sub(0i64, hs) <= sh && sh <= sub(hs, 1i64)
        && -4_294_967_296i64 <= v && v <= 4_294_967_295i64
        && -4_294_967_296i64 <= sh && sh <= 4_294_967_295i64
    }) by (bit_vector)
        requires
            1u64 <= b64 && b64 <= 33u64,
            w64 < b64,
            sb64 == sub(b64, w64),
            sh == (v >> w64),
            hb == (1i64 << sub(b64, 1u64)),
            hb > 0i64,
            sub(0i64, hb) <= v && v <= sub(hb, 1i64);
}

proof fn lemma_signed_i32_fits_qlp_bounds(c: i32, prec: u8)
    requires
        1u8 <= prec && prec <= MAX_QLP_COEFF_PRECISION,
        signed_i32_fits(c, prec as nat),
    ensures
        QLP_COEFF_MIN <= c && c <= QLP_COEFF_MAX,
{
    let p32: u32 = prec as u32;
    let hp: i32 = 1i32 << ((p32 - 1) as u32);
    assert(0i32 < hp && hp <= 16_384i32) by (bit_vector)
        requires 1u32 <= p32 && p32 <= 15u32, hp == (1i32 << sub(p32, 1u32));
}

pub proof fn lemma_signed_i32_fits_pow2_bounds(v: i32, bps: u8)
    requires
        4u8 <= bps && bps <= 32u8,
        signed_i32_fits(v, bps as nat),
    ensures
        -(pow2((bps - 1) as nat) as int) <= v as int,
        (v as int) < (pow2((bps - 1) as nat) as int),
{
    let k: u32 = (bps - 1) as u32;
    lemma_u64_shl1_is_pow2(k);
    if bps == 32u8 {
        assert((1u64 << 31u32) == 2_147_483_648u64) by (bit_vector);
    } else {
        let h32: i32 = 1i32 << k;
        assert(h32 > 0i32 && (h32 as u64) == (1u64 << k)) by (bit_vector)
            requires 3u32 <= k && k <= 30u32, h32 == (1i32 << k);
    }
}

pub proof fn lemma_pow2_bounds_implies_signed_i32_fits(v: i32, bps: u8)
    requires
        4u8 <= bps && bps <= 32u8,
        -(pow2((bps - 1) as nat) as int) <= v as int,
        (v as int) < (pow2((bps - 1) as nat) as int),
    ensures
        signed_i32_fits(v, bps as nat),
{
    let k: u32 = (bps - 1) as u32;
    lemma_u64_shl1_is_pow2(k);
    if bps < 32u8 {
        let h32: i32 = 1i32 << k;
        assert(h32 > 0i32 && (h32 as u64) == (1u64 << k)) by (bit_vector)
            requires 3u32 <= k && k <= 30u32, h32 == (1i32 << k);
    }
}

pub proof fn lemma_pow2_bounds_implies_signed_i64_fits(v: i64, bps: u8)
    requires
        4u8 <= bps && bps <= 33u8,
        -(pow2((bps - 1) as nat) as int) <= v as int,
        (v as int) < (pow2((bps - 1) as nat) as int),
    ensures
        signed_i64_fits(v, bps as nat),
{
    let k: u32 = (bps - 1) as u32;
    lemma_u64_shl1_is_pow2(k);
    let h64: i64 = 1i64 << (k as u64);
    assert(h64 > 0i64 && (h64 as u64) == (1u64 << k)) by (bit_vector)
        requires 3u32 <= k && k <= 32u32, h64 == (1i64 << (k as u64));
}

pub proof fn lemma_stereo_i32_fits_from_pcm(
    ca: ChannelAssignment,
    bps: u8,
    l: i32,
    r: i32,
)
    requires
        4u8 <= bps && bps <= 31u8,
        !matches!(ca, ChannelAssignment::Independent(_)),
        signed_i32_fits(l, bps as nat),
        signed_i32_fits(r, bps as nat),
    ensures
        ({
            let (c0, c1) = stereo_encode_spec(ca, l as int, r as int);
            let bps0: u8 = if ca.is_side_channel_spec(0) { (bps + 1) as u8 } else { bps };
            let bps1: u8 = if ca.is_side_channel_spec(1) { (bps + 1) as u8 } else { bps };
            i32::MIN as int <= c0 && c0 <= i32::MAX as int
                && i32::MIN as int <= c1 && c1 <= i32::MAX as int
                && signed_i32_fits(c0 as i32, bps0 as nat)
                && signed_i32_fits(c1 as i32, bps1 as nat)
        }),
{
    lemma_signed_i32_fits_pow2_bounds(l, bps);
    lemma_signed_i32_fits_pow2_bounds(r, bps);
    lemma_stereo_range_4_to_32(ca, bps as u32, l as int, r as int);
    let (c0, c1) = stereo_encode_spec(ca, l as int, r as int);
    let bps0: u8 = if ca.is_side_channel_spec(0) { (bps + 1) as u8 } else { bps };
    let bps1: u8 = if ca.is_side_channel_spec(1) { (bps + 1) as u8 } else { bps };
    let k0: u32 = (bps0 - 1) as u32;
    let k1: u32 = (bps1 - 1) as u32;
    lemma_u64_shl1_is_pow2(k0);
    lemma_u64_shl1_is_pow2(k1);
    assert((1u64 << 31u32) == 2_147_483_648u64 && (1u64 << k0) <= (1u64 << 31u32) && (1u64 << k1) <= (1u64 << 31u32))
        by (bit_vector)
        requires k0 <= 31u32, k1 <= 31u32;
    lemma_pow2_bounds_implies_signed_i32_fits(c0 as i32, bps0);
    lemma_pow2_bounds_implies_signed_i32_fits(c1 as i32, bps1);
}

pub proof fn lemma_stereo_i64_fits_from_pcm(
    ca: ChannelAssignment,
    l: i32,
    r: i32,
)
    requires
        !matches!(ca, ChannelAssignment::Independent(_)),
    ensures
        ({
            let (c0, c1) = stereo_encode_spec(ca, l as int, r as int);
            let bps0: u8 = if ca.is_side_channel_spec(0) { 33u8 } else { 32u8 };
            let bps1: u8 = if ca.is_side_channel_spec(1) { 33u8 } else { 32u8 };
            stereo_i64_in_range(l as i64)
                && stereo_i64_in_range(r as i64)
                && i64::MIN as int <= c0 && c0 <= i64::MAX as int
                && i64::MIN as int <= c1 && c1 <= i64::MAX as int
                && signed_i64_fits(c0 as i64, bps0 as nat)
                && signed_i64_fits(c1 as i64, bps1 as nat)
        }),
{
    lemma_signed_i32_fits_pow2_bounds(l, 32u8);
    lemma_signed_i32_fits_pow2_bounds(r, 32u8);
    lemma_stereo_range_4_to_32(ca, 32u32, l as int, r as int);
    let (c0, c1) = stereo_encode_spec(ca, l as int, r as int);
    let bps0: u8 = if ca.is_side_channel_spec(0) { 33u8 } else { 32u8 };
    let bps1: u8 = if ca.is_side_channel_spec(1) { 33u8 } else { 32u8 };
    lemma_u64_shl1_is_pow2((bps0 - 1) as u32);
    lemma_u64_shl1_is_pow2((bps1 - 1) as u32);
    assert((1u64 << 32u32) == 4_294_967_296u64 && (1u64 << 31u32) == 2_147_483_648u64) by (bit_vector);
    lemma_pow2_bounds_implies_signed_i64_fits(c0 as i64, bps0);
    lemma_pow2_bounds_implies_signed_i64_fits(c1 as i64, bps1);
}

pub open spec fn fixed_residuals_i32_spec(shifted: Seq<i32>, order: u8) -> Seq<i32> {
    Seq::new(
        (shifted.len() - order as nat) as nat,
        |k: int| (shifted[order as int + k] as int
            - fixed_pred_spec(seq_i32_to_int(shifted), order as nat, order as int + k)) as i32,
    )
}

pub open spec fn lpc_residuals_i32_spec(shifted: Seq<i32>, coeffs: Seq<i32>, shift: i8) -> Seq<i32> {
    Seq::new(
        (shifted.len() - coeffs.len()) as nat,
        |k: int| (shifted[coeffs.len() as int + k] as int
            - lpc_pred_spec(seq_i32_to_int(shifted), seq_i32_to_int(coeffs), coeffs.len() as int + k, shift as nat)) as i32,
    )
}

pub open spec fn fixed_residuals_i64_spec(shifted: Seq<i64>, order: u8) -> Seq<i32> {
    Seq::new(
        (shifted.len() - order as nat) as nat,
        |k: int| (shifted[order as int + k] as int
            - fixed_pred_spec(seq_i64_to_int(shifted), order as nat, order as int + k)) as i32,
    )
}

pub open spec fn lpc_residuals_i64_spec(shifted: Seq<i64>, coeffs: Seq<i32>, shift: i8) -> Seq<i32> {
    Seq::new(
        (shifted.len() - coeffs.len()) as nat,
        |k: int| (shifted[coeffs.len() as int + k] as int
            - lpc_pred_spec(seq_i64_to_int(shifted), seq_i32_to_int(coeffs), coeffs.len() as int + k, shift as nat)) as i32,
    )
}

pub open spec fn subframe_plan_valid_i32_spec(
    samples: Seq<i32>,
    bps: u8,
    plan: SubframePlan,
) -> bool {
    let wasted = plan_wasted_bits_spec(plan);
    let shifted = shifted_i32_seq_spec(samples, wasted);
    1u8 <= bps && bps <= 32u8
        && 1 <= samples.len() && samples.len() <= MAX_BLOCK_SIZE as nat
        && (forall|i: int| 0 <= i < samples.len() ==> signed_i32_fits(samples[i], bps as nat))
        && wasted < bps
        && (forall|i: int| 0 <= i < samples.len() ==> has_wasted_bits_i32(samples[i], wasted as u32))
        && match plan {
            SubframePlan::Constant { .. } => {
                forall|i: int| 0 <= i < shifted.len() ==> #[trigger] shifted[i] == shifted[0]
            }
            SubframePlan::Verbatim { .. } => true,
            SubframePlan::Fixed { order, rice, .. } => {
                order <= MAX_FIXED_ORDER
                    && samples.len() > order as nat
                    && (forall|k: int| 0 <= k < samples.len() - order as nat ==> {
                        let r = shifted[order as int + k] as int
                            - #[trigger] fixed_pred_spec(seq_i32_to_int(shifted), order as nat, order as int + k);
                        (i32::MIN as int) < r && r <= i32::MAX as int
                    })
                    && rice_partitions_valid(
                        rice.method,
                        rice.partitions@,
                        samples.len(),
                        order as nat,
                        rice.partition_order as nat,
                        fixed_residuals_i32_spec(shifted, order),
                    )
            }
            SubframePlan::Lpc {
                qlp_coeff_precision,
                quantization_level,
                qlp_coeff,
                rice,
                ..
            } => {
                1 <= qlp_coeff@.len() && qlp_coeff@.len() <= MAX_LPC_ORDER as nat
                    && samples.len() > qlp_coeff@.len()
                    && 1u8 <= qlp_coeff_precision && qlp_coeff_precision <= MAX_QLP_COEFF_PRECISION
                    && 0i8 <= quantization_level && quantization_level <= 15i8
                    && (forall|j: int| 0 <= j < qlp_coeff@.len() ==> signed_i32_fits(qlp_coeff@[j], qlp_coeff_precision as nat))
                    && (forall|k: int| 0 <= k < samples.len() - qlp_coeff@.len() ==> {
                        let r = shifted[qlp_coeff@.len() as int + k] as int
                            - #[trigger] lpc_pred_spec(
                                seq_i32_to_int(shifted),
                                seq_i32_to_int(qlp_coeff@),
                                qlp_coeff@.len() as int + k,
                                quantization_level as nat,
                            );
                        (i32::MIN as int) < r && r <= i32::MAX as int
                    })
                    && rice_partitions_valid(
                        rice.method,
                        rice.partitions@,
                        samples.len(),
                        qlp_coeff@.len(),
                        rice.partition_order as nat,
                        lpc_residuals_i32_spec(shifted, qlp_coeff@, quantization_level),
                    )
            }
        }
}

pub open spec fn subframe_plan_valid_i64_spec(
    samples: Seq<i64>,
    bps: u8,
    plan: SubframePlan,
) -> bool {
    let wasted = plan_wasted_bits_spec(plan);
    let shifted = shifted_i64_seq_spec(samples, wasted);
    1u8 <= bps && bps <= 33u8
        && 1 <= samples.len() && samples.len() <= MAX_BLOCK_SIZE as nat
        && (forall|i: int| 0 <= i < samples.len() ==> signed_i64_fits(samples[i], bps as nat))
        && wasted < bps
        && (forall|i: int| 0 <= i < samples.len() ==> has_wasted_bits_i64(samples[i], wasted as u32))
        && match plan {
            SubframePlan::Constant { .. } => {
                forall|i: int| 0 <= i < shifted.len() ==> #[trigger] shifted[i] == shifted[0]
            }
            SubframePlan::Verbatim { .. } => true,
            SubframePlan::Fixed { order, rice, .. } => {
                order <= MAX_FIXED_ORDER
                    && samples.len() > order as nat
                    && (forall|k: int| 0 <= k < samples.len() - order as nat ==> {
                        let r = shifted[order as int + k] as int
                            - #[trigger] fixed_pred_spec(seq_i64_to_int(shifted), order as nat, order as int + k);
                        (i32::MIN as int) < r && r <= i32::MAX as int
                    })
                    && rice_partitions_valid(
                        rice.method,
                        rice.partitions@,
                        samples.len(),
                        order as nat,
                        rice.partition_order as nat,
                        fixed_residuals_i64_spec(shifted, order),
                    )
            }
            SubframePlan::Lpc {
                qlp_coeff_precision,
                quantization_level,
                qlp_coeff,
                rice,
                ..
            } => {
                1 <= qlp_coeff@.len() && qlp_coeff@.len() <= MAX_LPC_ORDER as nat
                    && samples.len() > qlp_coeff@.len()
                    && 1u8 <= qlp_coeff_precision && qlp_coeff_precision <= MAX_QLP_COEFF_PRECISION
                    && 0i8 <= quantization_level && quantization_level <= 15i8
                    && (forall|j: int| 0 <= j < qlp_coeff@.len() ==> signed_i32_fits(qlp_coeff@[j], qlp_coeff_precision as nat))
                    && (forall|k: int| 0 <= k < samples.len() - qlp_coeff@.len() ==> {
                        let r = shifted[qlp_coeff@.len() as int + k] as int
                            - #[trigger] lpc_pred_spec(
                                seq_i64_to_int(shifted),
                                seq_i32_to_int(qlp_coeff@),
                                qlp_coeff@.len() as int + k,
                                quantization_level as nat,
                            );
                        (i32::MIN as int) < r && r <= i32::MAX as int
                    })
                    && rice_partitions_valid(
                        rice.method,
                        rice.partitions@,
                        samples.len(),
                        qlp_coeff@.len(),
                        rice.partition_order as nat,
                        lpc_residuals_i64_spec(shifted, qlp_coeff@, quantization_level),
                    )
            }
        }
}

pub open spec fn stereo_ch0_i32_spec(ca: ChannelAssignment, left: Seq<i32>, right: Seq<i32>) -> Seq<i32> {
    Seq::new(left.len(), |i: int| stereo_encode_spec(ca, left[i] as int, right[i] as int).0 as i32)
}

pub open spec fn stereo_ch1_i32_spec(ca: ChannelAssignment, left: Seq<i32>, right: Seq<i32>) -> Seq<i32> {
    Seq::new(left.len(), |i: int| stereo_encode_spec(ca, left[i] as int, right[i] as int).1 as i32)
}

pub open spec fn stereo_ch0_i64_spec(ca: ChannelAssignment, left: Seq<i32>, right: Seq<i32>) -> Seq<i64> {
    Seq::new(left.len(), |i: int| stereo_encode_spec(ca, left[i] as int, right[i] as int).0 as i64)
}

pub open spec fn stereo_ch1_i64_spec(ca: ChannelAssignment, left: Seq<i32>, right: Seq<i32>) -> Seq<i64> {
    Seq::new(left.len(), |i: int| stereo_encode_spec(ca, left[i] as int, right[i] as int).1 as i64)
}

pub open spec fn frame_encode_valid_spec(
    header: FrameHeader,
    pcm: Seq<Seq<i32>>,
    plans: Seq<SubframePlan>,
) -> bool {
    frame_header_valid_encode_spec(header)
        && MIN_BITS_PER_SAMPLE <= header.bits_per_sample
        && header.bits_per_sample <= MAX_BITS_PER_SAMPLE
        && pcm.len() == header.channels as nat
        && plans.len() == header.channels as nat
        && (forall|c: int| 0 <= c < pcm.len() ==> (
            pcm[c].len() == header.blocksize as nat
            && forall|i: int| 0 <= i < pcm[c].len() ==> signed_i32_fits(pcm[c][i], header.bits_per_sample as nat)
        ))
        && match header.channel_assignment {
            ChannelAssignment::Independent(_) => {
                forall|c: int| 0 <= c < pcm.len() ==>
                    subframe_plan_valid_i32_spec(pcm[c], header.bits_per_sample, plans[c])
            }
            ChannelAssignment::LeftSide | ChannelAssignment::RightSide | ChannelAssignment::MidSide => {
                let ca = header.channel_assignment;
                let bps0: u8 = if ca.is_side_channel_spec(0) { (header.bits_per_sample + 1) as u8 } else { header.bits_per_sample };
                let bps1: u8 = if ca.is_side_channel_spec(1) { (header.bits_per_sample + 1) as u8 } else { header.bits_per_sample };
                if header.bits_per_sample <= 31u8 {
                    subframe_plan_valid_i32_spec(stereo_ch0_i32_spec(ca, pcm[0], pcm[1]), bps0, plans[0])
                        && subframe_plan_valid_i32_spec(stereo_ch1_i32_spec(ca, pcm[0], pcm[1]), bps1, plans[1])
                } else {
                    subframe_plan_valid_i64_spec(stereo_ch0_i64_spec(ca, pcm[0], pcm[1]), bps0, plans[0])
                        && subframe_plan_valid_i64_spec(stereo_ch1_i64_spec(ca, pcm[0], pcm[1]), bps1, plans[1])
                }
            }
        }
}

pub open spec fn subframes_bits_prefix_spec(
    sfs: Seq<Subframe>,
    ca: ChannelAssignment,
    frame_bps: u8,
    blocksize: u32,
    k: nat,
) -> Seq<bool>
    decreases k,
{
    if k == 0 {
        Seq::empty()
    } else {
        let c = (k - 1) as int;
        let ch_bps: u8 = if ca.is_side_channel_spec(c) { (frame_bps + 1) as u8 } else { frame_bps };
        subframes_bits_prefix_spec(sfs, ca, frame_bps, blocksize, (k - 1) as nat)
            + subframe_bits_spec(sfs[c], ch_bps, blocksize)
    }
}

pub open spec fn subframes_bits_tail_spec(
    sfs: Seq<Subframe>,
    ca: ChannelAssignment,
    frame_bps: u8,
    blocksize: u32,
    start: nat,
) -> Seq<bool>
    decreases sfs.len() - start,
{
    if start >= sfs.len() {
        Seq::empty()
    } else {
        let c = start as int;
        let ch_bps: u8 = if ca.is_side_channel_spec(c) { (frame_bps + 1) as u8 } else { frame_bps };
        subframe_bits_spec(sfs[c], ch_bps, blocksize)
            + subframes_bits_tail_spec(sfs, ca, frame_bps, blocksize, start + 1)
    }
}

pub proof fn lemma_subframes_bits_prefix_tail(
    sfs: Seq<Subframe>,
    ca: ChannelAssignment,
    frame_bps: u8,
    blocksize: u32,
    k: nat,
)
    requires
        k <= sfs.len(),
    ensures
        subframes_bits_prefix_spec(sfs, ca, frame_bps, blocksize, sfs.len())
            =~= subframes_bits_prefix_spec(sfs, ca, frame_bps, blocksize, k)
                + subframes_bits_tail_spec(sfs, ca, frame_bps, blocksize, k),
    decreases sfs.len() - k,
{
    if k == sfs.len() {
        assert(subframes_bits_tail_spec(sfs, ca, frame_bps, blocksize, k) =~= Seq::empty());
    } else {
        lemma_subframes_bits_prefix_tail(sfs, ca, frame_bps, blocksize, k + 1);
    }
}

pub open spec fn frame_subframes_match_pcm_spec(
    header: FrameHeader,
    pcm: Seq<Seq<i32>>,
    sfs: Seq<Subframe>,
) -> bool {
    4u8 <= header.bits_per_sample && header.bits_per_sample <= MAX_BITS_PER_SAMPLE
        && 1u32 <= header.blocksize && header.blocksize <= MAX_BLOCK_SIZE
        && 1u8 <= header.channels && header.channels <= MAX_CHANNELS
        && header.channel_assignment.channels_spec() == header.channels
        && pcm.len() == header.channels as nat
        && sfs.len() == header.channels as nat
        && (forall|c: int| 0 <= c < pcm.len() ==> pcm[c].len() == header.blocksize as nat)
        && (forall|c: int| 0 <= c < sfs.len() ==> {
            let ch_bps: u8 = if header.channel_assignment.is_side_channel_spec(c) {
                (header.bits_per_sample + 1) as u8
            } else {
                header.bits_per_sample
            };
            subframe_valid_encode_spec(#[trigger] sfs[c], ch_bps, header.blocksize)
        })
        && match header.channel_assignment {
            ChannelAssignment::Independent(_) => {
                forall|c: int| 0 <= c < sfs.len() ==>
                    subframe_reconstructs_i32_spec(#[trigger] sfs[c], pcm[c], header.bits_per_sample)
            }
            ChannelAssignment::LeftSide | ChannelAssignment::RightSide | ChannelAssignment::MidSide => {
                if header.bits_per_sample <= 31u8 {
                    let ch0_bps: u8 = if header.channel_assignment.is_side_channel_spec(0) {
                        (header.bits_per_sample + 1) as u8
                    } else {
                        header.bits_per_sample
                    };
                    let ch1_bps: u8 = if header.channel_assignment.is_side_channel_spec(1) {
                        (header.bits_per_sample + 1) as u8
                    } else {
                        header.bits_per_sample
                    };
                    exists|ch0: Seq<i32>, ch1: Seq<i32>|
                        ch0.len() == header.blocksize as nat
                        && ch1.len() == header.blocksize as nat
                        && (forall|i: int| 0 <= i < header.blocksize as int ==> (
                            ch0[i] as int == stereo_encode_spec(header.channel_assignment, pcm[0][i] as int, pcm[1][i] as int).0
                            && ch1[i] as int == stereo_encode_spec(header.channel_assignment, pcm[0][i] as int, pcm[1][i] as int).1
                        ))
                        && subframe_reconstructs_i32_spec(sfs[0], ch0, ch0_bps)
                        && subframe_reconstructs_i32_spec(sfs[1], ch1, ch1_bps)
                } else {
                    let ch0_bps: u8 = if header.channel_assignment.is_side_channel_spec(0) { 33u8 } else { 32u8 };
                    let ch1_bps: u8 = if header.channel_assignment.is_side_channel_spec(1) { 33u8 } else { 32u8 };
                    exists|ch0: Seq<i64>, ch1: Seq<i64>|
                        ch0.len() == header.blocksize as nat
                        && ch1.len() == header.blocksize as nat
                        && (forall|i: int| 0 <= i < header.blocksize as int ==> (
                            ch0[i] as int == stereo_encode_spec(header.channel_assignment, pcm[0][i] as int, pcm[1][i] as int).0
                            && ch1[i] as int == stereo_encode_spec(header.channel_assignment, pcm[0][i] as int, pcm[1][i] as int).1
                        ))
                        && subframe_reconstructs_i64_spec(sfs[0], ch0, ch0_bps)
                        && subframe_reconstructs_i64_spec(sfs[1], ch1, ch1_bps)
                }
            }
        }
}

pub open spec fn frame_wire_bits_spec(
    header: FrameHeader,
    sfs: Seq<Subframe>,
    pad: nat,
    pre_crc: Seq<u8>,
    frame_start_byte: nat,
) -> Seq<bool> {
    bytes_to_bits(frame_header_bytes_spec(header))
        + subframes_bits_prefix_spec(sfs, header.channel_assignment, header.bits_per_sample, header.blocksize, sfs.len())
        + frame_footer_bits_spec(pad, pre_crc, frame_start_byte)
}

pub open spec fn pcm_slices_seq_spec(channels: &[&[i32]]) -> Seq<Seq<i32>> {
    Seq::new(channels@.len(), |c: int| channels@[c]@)
}

pub open spec fn decoded_channels_seq_spec(channels: Vec<Vec<i32>>) -> Seq<Seq<i32>> {
    Seq::new(channels@.len(), |c: int| channels@[c]@)
}

} // verus!

/// Builds a FLAC `Subframe` from `i32` channel samples (`bps` in `1..=32`) using `plan`.
/// Rejects out-of-range PCM samples (`Err(CoreError::OutOfBounds)`) upfront and uses the
/// verified AVX2 `Vec8I32` SIMD LPC kernel for `SubframePlan::Lpc`.
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        res.is_ok() ==> (
            res.unwrap().wasted_bits == plan_wasted_bits_spec(*plan)
            && subframe_reconstructs_i32_spec(res.unwrap(), samples@, bps)
            && (forall|i: int| 0 <= i < samples@.len() ==> signed_i32_fits(samples@[i], bps as nat))
        ),
        subframe_plan_valid_i32_spec(samples@, bps, *plan) ==> (
            res.is_ok()
            && subframe_valid_encode_spec(res.unwrap(), bps, samples@.len() as u32)
        ),
))]
pub fn build_subframe_i32(
    samples: &[i32],
    bps: u8,
    plan: &SubframePlan,
) -> Result<Subframe, CoreError> {
    let n = samples.len();
    if bps < 1 || bps > 32 || n == 0 || n > MAX_BLOCK_SIZE as usize {
        return Err(CoreError::InvalidFormat("invalid subframe build parameters"));
    }
    if !samples_fit_signed_i32(samples, bps) {
        return Err(CoreError::OutOfBounds);
    }
    let wasted = match plan {
        SubframePlan::Constant { wasted_bits }
        | SubframePlan::Verbatim { wasted_bits }
        | SubframePlan::Fixed { wasted_bits, .. }
        | SubframePlan::Lpc { wasted_bits, .. } => *wasted_bits,
    };
    if wasted >= bps {
        return Err(CoreError::InvalidFormat("wasted_bits >= bps"));
    }
    let w32 = wasted as u32;
    let mut shifted: Vec<i32> = Vec::with_capacity(n);
    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= i <= n,
            n == samples@.len(),
            wasted == plan_wasted_bits_spec(*plan),
            w32 == wasted as u32,
            wasted < bps && bps <= 32u8,
            forall|k: int| 0 <= k < n ==> signed_i32_fits(samples@[k], bps as nat),
            shifted@.len() == i,
            forall|k: int| 0 <= k < i ==> (
                has_wasted_bits_i32(samples@[k], w32)
                && shifted@[k] == (samples@[k] >> w32)
                && signed_i32_fits(shifted@[k], (bps - wasted) as nat)
                && signed_i64_fits(shifted@[k] as i64, (bps - wasted) as nat)
                && (wasted == 0u8 ==> shifted@[k] == samples@[k])
            ),
        decreases n - i,
    ))]
    while i < n {
        let s = samples[i];
        let sh = s >> w32;
        proof! {
            if wasted == 0u8 {
                assert((s >> 0u32) == s && (((s as u32) << 0u32) as i32) == s) by (bit_vector);
            } else {
                assert(
                    1u32 <= w32 && w32 < 32u32
                    && sh == (s >> w32)
                    && ((s as u32) & sub(1u32 << w32, 1u32)) == 0u32
                    ==> (((sh as u32) << w32) as i32) == s
                ) by (bit_vector);
            }
        }
        if (((sh as u32) << w32) as i32) != s {
            return Err(CoreError::InvalidFormat("sample does not have requested wasted_bits"));
        }
        proof! {
            lemma_signed_i32_shr_fits(s, bps, wasted);
            if wasted > 0u8 {
                assert(
                    1u32 <= w32 && w32 < 32u32
                    && sh == (s >> w32)
                    && (((sh as u32) << w32) as i32) == s
                    ==> ((s as u32) & sub(1u32 << w32, 1u32)) == 0u32
                ) by (bit_vector);
            }
        }
        shifted.push(sh);
        i += 1;
    }
    if shifted.len() != n {
        return Err(CoreError::OutOfBounds);
    }
    proof! {
        assert(shifted@ =~= shifted_i32_seq_spec(samples@, wasted));
        if wasted == 0u8 {
            assert(shifted@ =~= samples@);
        }
    }

    let data = match plan {
        SubframePlan::Constant { .. } => {
            let sh_s = shifted.as_slice();
            let v0 = sh_s[0];
            let mut k: usize = 1;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    1 <= k <= n,
                    sh_s@ =~= shifted@,
                    shifted@ =~= shifted_i32_seq_spec(samples@, wasted),
                    wasted == plan_wasted_bits_spec(*plan),
                    n == shifted@.len(),
                    v0 == shifted@[0],
                    matches!(*plan, SubframePlan::Constant { .. }),
                    forall|j: int| 0 <= j < k ==> shifted@[j] == v0,
                decreases n - k,
            ))]
            while k < n {
                if sh_s[k] != v0 {
                    proof! {
                        let sp = shifted_i32_seq_spec(samples@, wasted);
                        assert(sp[k as int] == shifted@[k as int] && sp[0] == shifted@[0]);
                        assert(sp[k as int] != sp[0]);
                    }
                    return Err(CoreError::InvalidFormat("non-constant samples for Constant subframe"));
                }
                k += 1;
            }
            SubframeData::Constant { value: v0 as i64 }
        }
        SubframePlan::Verbatim { .. } => SubframeData::Verbatim {
            samples: VerbatimSamples::I32(shifted),
        },
        SubframePlan::Fixed { order, rice, .. } => {
            if *order > MAX_FIXED_ORDER || n <= *order as usize {
                return Err(CoreError::InvalidFormat("invalid FIXED order"));
            }
            let ord = *order as usize;
            let sh_s = shifted.as_slice();
            if ord > sh_s.len() {
                return Err(CoreError::OutOfBounds);
            }
            let mut warmup = Vec::with_capacity(ord);
            let mut j: usize = 0;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    0 <= j <= ord,
                    ord < n,
                    sh_s@ =~= shifted@,
                    n == shifted@.len(),
                    warmup@.len() == j,
                    forall|m: int| 0 <= m < n ==> signed_i64_fits(shifted@[m] as i64, (bps - wasted) as nat),
                    forall|m: int| 0 <= m < j ==> (
                        warmup@[m] == shifted@[m] as i64
                        && signed_i64_fits(warmup@[m], (bps - wasted) as nat)
                    ),
                decreases ord - j,
            ))]
            while j < ord {
                warmup.push(sh_s[j] as i64);
                j += 1;
            }
            let mut residuals = vec![0i32; n - ord];
            fixed_compute_residual_i32(sh_s, *order as u32, residuals.as_mut_slice())?;
            proof! {
                assert(residuals@ =~= fixed_residuals_i32_spec(shifted@, *order));
            }
            SubframeData::Fixed {
                order: *order,
                warmup,
                residual: ResidualCoding {
                    info: clone_rice_info(rice),
                    residuals,
                },
            }
        }
        SubframePlan::Lpc {
            qlp_coeff_precision,
            quantization_level,
            qlp_coeff,
            rice,
            ..
        } => {
            let qc = qlp_coeff.as_slice();
            let ord = qc.len();
            if ord == 0
                || ord > MAX_LPC_ORDER as usize
                || n <= ord
                || *qlp_coeff_precision < 1
                || *qlp_coeff_precision > MAX_QLP_COEFF_PRECISION
                || *quantization_level < 0
                || *quantization_level > 15
            {
                return Err(CoreError::InvalidFormat("invalid LPC plan parameters"));
            }
            if !samples_fit_signed_i32(qc, *qlp_coeff_precision) {
                return Err(CoreError::OutOfBounds);
            }
            let sh_s = shifted.as_slice();
            if ord > sh_s.len() {
                return Err(CoreError::OutOfBounds);
            }
            let mut warmup = Vec::with_capacity(ord);
            let mut coeff_copy = Vec::with_capacity(ord);
            let mut j: usize = 0;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    0 <= j <= ord,
                    ord < n,
                    qc@ =~= qlp_coeff@,
                    sh_s@ =~= shifted@,
                    ord == qlp_coeff@.len(),
                    n == shifted@.len(),
                    warmup@.len() == j,
                    coeff_copy@.len() == j,
                    forall|m: int| 0 <= m < n ==> signed_i64_fits(shifted@[m] as i64, (bps - wasted) as nat),
                    forall|m: int| 0 <= m < ord ==> signed_i32_fits(qlp_coeff@[m], *qlp_coeff_precision as nat),
                    forall|m: int| 0 <= m < j ==> (
                        warmup@[m] == shifted@[m] as i64
                        && signed_i64_fits(warmup@[m], (bps - wasted) as nat)
                        && coeff_copy@[m] == qlp_coeff@[m]
                    ),
                decreases ord - j,
            ))]
            while j < ord {
                warmup.push(sh_s[j] as i64);
                coeff_copy.push(qc[j]);
                j += 1;
            }
            proof! {
                assert(coeff_copy@ =~= qlp_coeff@);
                assert forall|m: int| 0 <= m < ord implies (
                    QLP_COEFF_MIN <= coeff_copy@[m] && coeff_copy@[m] <= QLP_COEFF_MAX
                ) by {
                    lemma_signed_i32_fits_qlp_bounds(coeff_copy@[m], *qlp_coeff_precision);
                };
            }
            let mut residuals = vec![0i32; n - ord];
            lpc_compute_residual_simd(
                sh_s,
                coeff_copy.as_slice(),
                *quantization_level as u32,
                residuals.as_mut_slice(),
            )?;
            proof! {
                assert(residuals@ =~= lpc_residuals_i32_spec(shifted@, qlp_coeff@, *quantization_level));
            }
            SubframeData::Lpc {
                order: ord as u8,
                qlp_coeff_precision: *qlp_coeff_precision,
                quantization_level: *quantization_level,
                qlp_coeff: coeff_copy,
                warmup,
                residual: ResidualCoding {
                    info: clone_rice_info(rice),
                    residuals,
                },
            }
        }
    };

    Ok(Subframe {
        data,
        wasted_bits: wasted,
    })
}

/// Builds a FLAC `Subframe` from 33-bit `i64` channel samples (`bps` in `1..=33`) using `plan`.
/// Rejects out-of-range PCM samples (`Err(CoreError::OutOfBounds)`) upfront.
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        res.is_ok() ==> (
            res.unwrap().wasted_bits == plan_wasted_bits_spec(*plan)
            && subframe_reconstructs_i64_spec(res.unwrap(), samples@, bps)
            && (forall|i: int| 0 <= i < samples@.len() ==> signed_i64_fits(samples@[i], bps as nat))
        ),
        subframe_plan_valid_i64_spec(samples@, bps, *plan) ==> (
            res.is_ok()
            && subframe_valid_encode_spec(res.unwrap(), bps, samples@.len() as u32)
        ),
))]
pub fn build_subframe_i64(
    samples: &[i64],
    bps: u8,
    plan: &SubframePlan,
) -> Result<Subframe, CoreError> {
    let n = samples.len();
    if bps < 1 || bps > 33 || n == 0 || n > MAX_BLOCK_SIZE as usize {
        return Err(CoreError::InvalidFormat("invalid i64 subframe build parameters"));
    }
    if !samples_fit_signed_i64(samples, bps) {
        return Err(CoreError::OutOfBounds);
    }
    let wasted = match plan {
        SubframePlan::Constant { wasted_bits }
        | SubframePlan::Verbatim { wasted_bits }
        | SubframePlan::Fixed { wasted_bits, .. }
        | SubframePlan::Lpc { wasted_bits, .. } => *wasted_bits,
    };
    if wasted >= bps {
        return Err(CoreError::InvalidFormat("wasted_bits >= bps"));
    }
    let w64 = wasted as u64;
    let mut shifted: Vec<i64> = Vec::with_capacity(n);
    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= i <= n,
            n == samples@.len(),
            wasted == plan_wasted_bits_spec(*plan),
            w64 == wasted as u64,
            wasted < bps && bps <= 33u8,
            forall|k: int| 0 <= k < n ==> signed_i64_fits(samples@[k], bps as nat),
            shifted@.len() == i,
            forall|k: int| 0 <= k < i ==> (
                has_wasted_bits_i64(samples@[k], wasted as u32)
                && LPC_I64_MIN <= samples@[k] && samples@[k] <= LPC_I64_MAX
                && LPC_I64_MIN <= shifted@[k] && shifted@[k] <= LPC_I64_MAX
                && -FIXED_I64_LIMIT <= shifted@[k] && shifted@[k] <= FIXED_I64_LIMIT
                && signed_i64_fits(shifted@[k], (bps - wasted) as nat)
                && shifted@[k] == (samples@[k] >> w64)
                && (wasted == 0u8 ==> shifted@[k] == samples@[k])
            ),
        decreases n - i,
    ))]
    while i < n {
        let s = samples[i];
        let sh = s >> w64;
        proof! {
            if wasted == 0u8 {
                assert((s >> 0u64) == s && (((s as u64) << 0u64) as i64) == s) by (bit_vector);
            } else {
                assert(
                    1u64 <= w64 && w64 < 64u64
                    && sh == (s >> w64)
                    && ((s as u64) & sub(1u64 << w64, 1u64)) == 0u64
                    ==> (((sh as u64) << w64) as i64) == s
                ) by (bit_vector);
            }
        }
        if (((sh as u64) << w64) as i64) != s {
            return Err(CoreError::InvalidFormat("sample does not have requested wasted_bits"));
        }
        proof! {
            lemma_signed_i64_shr_fits(s, bps, wasted);
            if wasted > 0u8 {
                assert(
                    1u64 <= w64 && w64 < 64u64
                    && sh == (s >> w64)
                    && (((sh as u64) << w64) as i64) == s
                    ==> ((s as u64) & sub(1u64 << w64, 1u64)) == 0u64
                ) by (bit_vector);
            }
        }
        shifted.push(sh);
        i += 1;
    }
    if shifted.len() != n {
        return Err(CoreError::OutOfBounds);
    }
    proof! {
        assert(shifted@ =~= shifted_i64_seq_spec(samples@, wasted));
        if wasted == 0u8 {
            assert(shifted@ =~= samples@);
        }
    }

    let data = match plan {
        SubframePlan::Constant { .. } => {
            let sh_s = shifted.as_slice();
            let v0 = sh_s[0];
            let mut k: usize = 1;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    1 <= k <= n,
                    sh_s@ =~= shifted@,
                    shifted@ =~= shifted_i64_seq_spec(samples@, wasted),
                    wasted == plan_wasted_bits_spec(*plan),
                    n == shifted@.len(),
                    v0 == shifted@[0],
                    matches!(*plan, SubframePlan::Constant { .. }),
                    forall|j: int| 0 <= j < k ==> shifted@[j] == v0,
                decreases n - k,
            ))]
            while k < n {
                if sh_s[k] != v0 {
                    proof! {
                        let sp = shifted_i64_seq_spec(samples@, wasted);
                        assert(sp[k as int] == shifted@[k as int] && sp[0] == shifted@[0]);
                        assert(sp[k as int] != sp[0]);
                    }
                    return Err(CoreError::InvalidFormat("non-constant samples for Constant subframe"));
                }
                k += 1;
            }
            SubframeData::Constant { value: v0 }
        }
        SubframePlan::Verbatim { .. } => SubframeData::Verbatim {
            samples: VerbatimSamples::I64(shifted),
        },
        SubframePlan::Fixed { order, rice, .. } => {
            if *order > MAX_FIXED_ORDER || n <= *order as usize {
                return Err(CoreError::InvalidFormat("invalid FIXED order"));
            }
            let ord = *order as usize;
            let sh_s = shifted.as_slice();
            if ord > sh_s.len() {
                return Err(CoreError::OutOfBounds);
            }
            let mut warmup = Vec::with_capacity(ord);
            let mut j: usize = 0;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    0 <= j <= ord,
                    ord < n,
                    sh_s@ =~= shifted@,
                    n == shifted@.len(),
                    warmup@.len() == j,
                    forall|m: int| 0 <= m < n ==> signed_i64_fits(shifted@[m], (bps - wasted) as nat),
                    forall|m: int| 0 <= m < j ==> (
                        warmup@[m] == shifted@[m]
                        && signed_i64_fits(warmup@[m], (bps - wasted) as nat)
                    ),
                decreases ord - j,
            ))]
            while j < ord {
                warmup.push(sh_s[j]);
                j += 1;
            }
            let mut residuals = vec![0i32; n - ord];
            fixed_compute_residual_i64(sh_s, *order as u32, residuals.as_mut_slice())?;
            proof! {
                assert(residuals@ =~= fixed_residuals_i64_spec(shifted@, *order));
            }
            SubframeData::Fixed {
                order: *order,
                warmup,
                residual: ResidualCoding {
                    info: clone_rice_info(rice),
                    residuals,
                },
            }
        }
        SubframePlan::Lpc {
            qlp_coeff_precision,
            quantization_level,
            qlp_coeff,
            rice,
            ..
        } => {
            let qc = qlp_coeff.as_slice();
            let ord = qc.len();
            if ord == 0
                || ord > MAX_LPC_ORDER as usize
                || n <= ord
                || *qlp_coeff_precision < 1
                || *qlp_coeff_precision > MAX_QLP_COEFF_PRECISION
                || *quantization_level < 0
                || *quantization_level > 15
            {
                return Err(CoreError::InvalidFormat("invalid LPC plan parameters"));
            }
            if !samples_fit_signed_i32(qc, *qlp_coeff_precision) {
                return Err(CoreError::OutOfBounds);
            }
            let sh_s = shifted.as_slice();
            if ord > sh_s.len() {
                return Err(CoreError::OutOfBounds);
            }
            let mut warmup = Vec::with_capacity(ord);
            let mut coeff_copy: Vec<i32> = Vec::with_capacity(ord);
            let mut j: usize = 0;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    0 <= j <= ord,
                    ord < n,
                    qc@ =~= qlp_coeff@,
                    sh_s@ =~= shifted@,
                    ord == qlp_coeff@.len(),
                    n == shifted@.len(),
                    1u8 <= *qlp_coeff_precision && *qlp_coeff_precision <= MAX_QLP_COEFF_PRECISION,
                    matches!(*plan, SubframePlan::Lpc { .. }),
                    warmup@.len() == j,
                    coeff_copy@.len() == j,
                    forall|m: int| 0 <= m < n ==> signed_i64_fits(shifted@[m], (bps - wasted) as nat),
                    forall|m: int| 0 <= m < ord ==> signed_i32_fits(qlp_coeff@[m], *qlp_coeff_precision as nat),
                    forall|m: int| 0 <= m < j ==> (
                        warmup@[m] == shifted@[m]
                        && signed_i64_fits(warmup@[m], (bps - wasted) as nat)
                        && coeff_copy@[m] == qlp_coeff@[m]
                        && QLP_COEFF_MIN <= coeff_copy@[m] && coeff_copy@[m] <= QLP_COEFF_MAX
                    ),
                decreases ord - j,
            ))]
            while j < ord {
                let c = qc[j];
                proof! {
                    lemma_signed_i32_fits_qlp_bounds(c, *qlp_coeff_precision);
                }
                warmup.push(sh_s[j]);
                coeff_copy.push(c);
                j += 1;
            }
            proof! {
                assert(coeff_copy@ =~= qlp_coeff@);
            }
            let mut residuals = vec![0i32; n - ord];
            lpc_compute_residual_i64(
                sh_s,
                coeff_copy.as_slice(),
                *quantization_level as u32,
                residuals.as_mut_slice(),
            )?;
            proof! {
                assert(residuals@ =~= lpc_residuals_i64_spec(shifted@, qlp_coeff@, *quantization_level));
            }
            SubframeData::Lpc {
                order: ord as u8,
                qlp_coeff_precision: *qlp_coeff_precision,
                quantization_level: *quantization_level,
                qlp_coeff: coeff_copy,
                warmup,
                residual: ResidualCoding {
                    info: clone_rice_info(rice),
                    residuals,
                },
            }
        }
    };

    Ok(Subframe {
        data,
        wasted_bits: wasted,
    })
}

/// Reconstructs `i32` PCM samples from a decoded `Subframe` (`bps` in `1..=32`, `blocksize` in `1..=65535`),
/// inverting FIXED/LPC prediction and unapplying wasted-bits shift.
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        res.is_ok() ==> res.unwrap()@.len() == blocksize as nat,
        forall|orig: Seq<i32>|
            #[trigger] subframe_reconstructs_i32_spec(*sf, orig, bps)
            && orig.len() == blocksize as nat
            ==> (res.is_ok() && res.unwrap()@ =~= orig),
))]
pub fn reconstruct_subframe_i32(
    sf: &Subframe,
    bps: u8,
    blocksize: u32,
) -> Result<Vec<i32>, CoreError> {
    if bps < 1 || bps > 32 || sf.wasted_bits >= bps || blocksize == 0 || blocksize > MAX_BLOCK_SIZE {
        return Err(CoreError::InvalidFormat("invalid subframe reconstruct parameters"));
    }
    let bs = blocksize as usize;
    let mut out: Vec<i32> = match &sf.data {
        SubframeData::Constant { value } => {
            proof! {
                assert forall|orig: Seq<i32>|
                    #[trigger] subframe_reconstructs_i32_spec(*sf, orig, bps)
                    && orig.len() == blocksize as nat
                implies (i32::MIN as i64 <= *value && *value <= i32::MAX as i64) by {
                    let sh = shifted_i32_seq_spec(orig, sf.wasted_bits);
                    assert(*value == sh[0] as i64);
                };
            }
            if *value < i32::MIN as i64 || *value > i32::MAX as i64 {
                return Err(CoreError::Overflow);
            }
            let dst = vec![*value as i32; bs];
            proof! {
                assert forall|orig: Seq<i32>|
                    #[trigger] subframe_reconstructs_i32_spec(*sf, orig, bps)
                    && orig.len() == blocksize as nat
                implies dst@ =~= shifted_i32_seq_spec(orig, sf.wasted_bits) by {
                    let sh = shifted_i32_seq_spec(orig, sf.wasted_bits);
                    assert forall|k: int| 0 <= k < bs implies dst@[k] == sh[k] by {
                        assert(*value == sh[k] as i64);
                    };
                };
            }
            dst
        }
        SubframeData::Verbatim { samples } => match samples {
            VerbatimSamples::I32(v) => {
                let vs = v.as_slice();
                if vs.len() != bs {
                    return Err(CoreError::OutOfBounds);
                }
                let mut dst = Vec::with_capacity(bs);
                let mut i: usize = 0;
                #[cfg_attr(verus_only, verus_spec(
                    invariant 0 <= i <= bs, vs@ =~= v@, bs == v@.len(), dst@.len() == i,
                        forall|k: int| 0 <= k < i ==> dst@[k] == v@[k],
                    decreases bs - i,
                ))]
                while i < bs {
                    dst.push(vs[i]);
                    i += 1;
                }
                dst
            }
            VerbatimSamples::I64(v) => {
                let vs = v.as_slice();
                if vs.len() != bs {
                    return Err(CoreError::OutOfBounds);
                }
                let mut dst = Vec::with_capacity(bs);
                let mut i: usize = 0;
                #[cfg_attr(verus_only, verus_spec(
                    invariant
                        0 <= i <= bs,
                        bs == blocksize as usize,
                        vs@ =~= v@,
                        bs == v@.len(),
                        dst@.len() == i,
                        match sf.data {
                            SubframeData::Verbatim { samples: VerbatimSamples::I64(vv) } => vv@ =~= v@,
                            _ => false,
                        },
                        forall|k: int| 0 <= k < i ==> dst@[k] as i64 == v@[k],
                    decreases bs - i,
                ))]
                while i < bs {
                    let s = vs[i];
                    proof! {
                        assert forall|orig: Seq<i32>|
                            #[trigger] subframe_reconstructs_i32_spec(*sf, orig, bps)
                            && orig.len() == blocksize as nat
                        implies (i32::MIN as i64 <= s && s <= i32::MAX as i64) by {
                            let sh = shifted_i32_seq_spec(orig, sf.wasted_bits);
                            assert(s == sh[i as int] as i64);
                        };
                    }
                    if s < i32::MIN as i64 || s > i32::MAX as i64 {
                        return Err(CoreError::Overflow);
                    }
                    dst.push(s as i32);
                    i += 1;
                }
                proof! {
                    assert forall|orig: Seq<i32>|
                        #[trigger] subframe_reconstructs_i32_spec(*sf, orig, bps)
                        && orig.len() == blocksize as nat
                    implies dst@ =~= shifted_i32_seq_spec(orig, sf.wasted_bits) by {
                        let sh = shifted_i32_seq_spec(orig, sf.wasted_bits);
                        assert forall|k: int| 0 <= k < bs implies dst@[k] == sh[k] by {
                            assert(v@[k] == sh[k] as i64);
                        };
                    };
                }
                dst
            }
        },
        SubframeData::Fixed {
            order,
            warmup,
            residual,
        } => {
            let ord = *order as usize;
            let ws = warmup.as_slice();
            if *order > MAX_FIXED_ORDER || bs <= ord || ws.len() != ord || residual.residuals.len() != bs - ord {
                return Err(CoreError::OutOfBounds);
            }
            let mut dst = vec![0i32; bs];
            if dst.len() != bs {
                return Err(CoreError::OutOfBounds);
            }
            let mut j: usize = 0;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    0 <= j <= ord,
                    ord == *order as usize,
                    ord < bs,
                    bs == blocksize as usize,
                    dst@.len() == bs,
                    ws@ =~= warmup@,
                    warmup@.len() == ord,
                    match sf.data {
                        SubframeData::Fixed { order: o2, warmup: w2, .. } => o2 == *order && w2@ =~= warmup@,
                        _ => false,
                    },
                    forall|m: int| 0 <= m < j ==> dst@[m] as i64 == warmup@[m],
                decreases ord - j,
            ))]
            while j < ord && j < dst.len() {
                let w = ws[j];
                proof! {
                    assert forall|orig: Seq<i32>|
                        #[trigger] subframe_reconstructs_i32_spec(*sf, orig, bps)
                        && orig.len() == blocksize as nat
                    implies (i32::MIN as i64 <= w && w <= i32::MAX as i64) by {
                        let sh = shifted_i32_seq_spec(orig, sf.wasted_bits);
                        assert(w == sh[j as int] as i64);
                    };
                }
                if w < i32::MIN as i64 || w > i32::MAX as i64 {
                    return Err(CoreError::Overflow);
                }
                dst[j] = w as i32;
                j += 1;
            }
            proof! {
                assert forall|orig: Seq<i32>|
                    #[trigger] subframe_reconstructs_i32_spec(*sf, orig, bps)
                    && orig.len() == blocksize as nat
                implies exists|w_seq: Seq<i32>|
                    #[trigger] w_seq.len() == dst@.len()
                    && (forall|m: int| 0 <= m < ord as int ==> w_seq[m] == dst@[m])
                    && (forall|q: int| 0 <= q < residual.residuals@.len() ==>
                        residual.residuals@[q] as int == w_seq[ord as int + q] as int
                            - fixed_pred_spec(seq_i32_to_int(w_seq), ord as nat, ord as int + q))
                by {
                    let sh = shifted_i32_seq_spec(orig, sf.wasted_bits);
                    assert forall|m: int| 0 <= m < ord as int implies dst@[m] == sh[m] by {
                        assert(dst@[m] as i64 == warmup@[m]);
                        assert(warmup@[m] == sh[m] as i64);
                    };
                    lemma_fixed_compute_restore_live_i32(sh, residual.residuals@, dst@, *order as u32);
                };
            }
            fixed_restore_signal_i32(residual.residuals.as_slice(), *order as u32, dst.as_mut_slice())?;
            proof! {
                assert forall|orig: Seq<i32>|
                    #[trigger] subframe_reconstructs_i32_spec(*sf, orig, bps)
                    && orig.len() == blocksize as nat
                implies dst@ =~= shifted_i32_seq_spec(orig, sf.wasted_bits) by {
                    let sh = shifted_i32_seq_spec(orig, sf.wasted_bits);
                    assert forall|m: int| 0 <= m < ord as int implies dst@[m] == sh[m] by {
                        assert(warmup@[m] == sh[m] as i64);
                    };
                    lemma_fixed_roundtrip_i32(sh, dst@, residual.residuals@, *order as u32);
                };
            }
            dst
        }
        SubframeData::Lpc {
            order,
            quantization_level,
            qlp_coeff,
            warmup,
            residual,
            ..
        } => {
            let ord = *order as usize;
            let ws = warmup.as_slice();
            if *order < 1
                || *order > MAX_LPC_ORDER
                || bs <= ord
                || *quantization_level < 0
                || *quantization_level > 15
                || qlp_coeff.len() != ord
                || ws.len() != ord
                || residual.residuals.len() != bs - ord
            {
                return Err(CoreError::OutOfBounds);
            }
            let mut dst = vec![0i32; bs];
            if dst.len() != bs {
                return Err(CoreError::OutOfBounds);
            }
            let mut j: usize = 0;
            #[cfg_attr(verus_only, verus_spec(
                invariant
                    0 <= j <= ord,
                    ord == *order as usize,
                    ord < bs,
                    bs == blocksize as usize,
                    dst@.len() == bs,
                    ws@ =~= warmup@,
                    warmup@.len() == ord,
                    match sf.data {
                        SubframeData::Lpc { order: o2, warmup: w2, .. } => o2 == *order && w2@ =~= warmup@,
                        _ => false,
                    },
                    forall|m: int| 0 <= m < j ==> dst@[m] as i64 == warmup@[m],
                decreases ord - j,
            ))]
            while j < ord && j < dst.len() {
                let w = ws[j];
                proof! {
                    assert forall|orig: Seq<i32>|
                        #[trigger] subframe_reconstructs_i32_spec(*sf, orig, bps)
                        && orig.len() == blocksize as nat
                    implies (i32::MIN as i64 <= w && w <= i32::MAX as i64) by {
                        let sh = shifted_i32_seq_spec(orig, sf.wasted_bits);
                        assert(w == sh[j as int] as i64);
                    };
                }
                if w < i32::MIN as i64 || w > i32::MAX as i64 {
                    return Err(CoreError::Overflow);
                }
                dst[j] = w as i32;
                j += 1;
            }
            proof! {
                assert forall|orig: Seq<i32>|
                    #[trigger] subframe_reconstructs_i32_spec(*sf, orig, bps)
                    && orig.len() == blocksize as nat
                implies exists|w_seq: Seq<i32>|
                    #[trigger] w_seq.len() == dst@.len()
                    && (forall|m: int| 0 <= m < qlp_coeff@.len() ==> w_seq[m] == dst@[m])
                    && (forall|q: int| 0 <= q < residual.residuals@.len() ==>
                        residual.residuals@[q] as int == w_seq[qlp_coeff@.len() as int + q] as int
                            - lpc_pred_spec(
                                seq_i32_to_int(w_seq),
                                seq_i32_to_int(qlp_coeff@),
                                qlp_coeff@.len() as int + q,
                                *quantization_level as nat,
                            ))
                by {
                    let sh = shifted_i32_seq_spec(orig, sf.wasted_bits);
                    assert forall|m: int| 0 <= m < qlp_coeff@.len() implies dst@[m] == sh[m] by {
                        assert(dst@[m] as i64 == warmup@[m]);
                        assert(warmup@[m] == sh[m] as i64);
                    };
                    lemma_lpc_compute_restore_live_i32(
                        sh,
                        qlp_coeff@,
                        residual.residuals@,
                        dst@,
                        *quantization_level as u32,
                    );
                };
            }
            lpc_restore_signal_i32(
                residual.residuals.as_slice(),
                qlp_coeff.as_slice(),
                *quantization_level as u32,
                dst.as_mut_slice(),
            )?;
            proof! {
                assert forall|orig: Seq<i32>|
                    #[trigger] subframe_reconstructs_i32_spec(*sf, orig, bps)
                    && orig.len() == blocksize as nat
                implies dst@ =~= shifted_i32_seq_spec(orig, sf.wasted_bits) by {
                    let sh = shifted_i32_seq_spec(orig, sf.wasted_bits);
                    assert forall|m: int| 0 <= m < qlp_coeff@.len() implies dst@[m] == sh[m] by {
                        assert(warmup@[m] == sh[m] as i64);
                    };
                    lemma_lpc_roundtrip_i32(
                        sh,
                        dst@,
                        qlp_coeff@,
                        residual.residuals@,
                        *quantization_level as u32,
                    );
                };
            }
            dst
        }
    };

    proof_decl! {
        let ghost pre_unapply = out@;
    }
    unapply_wasted_bits_i32(out.as_mut_slice(), sf.wasted_bits as u32)?;
    proof! {
        assert forall|orig: Seq<i32>|
            #[trigger] subframe_reconstructs_i32_spec(*sf, orig, bps)
            && orig.len() == blocksize as nat
        implies out@ =~= orig by {
            assert(pre_unapply =~= shifted_i32_seq_spec(orig, sf.wasted_bits));
            lemma_wasted_bits_i32_roundtrip(orig, pre_unapply, out@, sf.wasted_bits as u32);
        };
    }
    Ok(out)
}

/// Reconstructs 33-bit `i64` PCM samples from a decoded `Subframe` (`bps` in `1..=33`, `blocksize` in `1..=65535`).
#[cfg_attr(verus_only, verus_spec(res =>
    ensures
        res.is_ok() ==> res.unwrap()@.len() == blocksize as nat,
        forall|orig: Seq<i64>|
            #[trigger] subframe_reconstructs_i64_spec(*sf, orig, bps)
            && orig.len() == blocksize as nat
            ==> (res.is_ok() && res.unwrap()@ =~= orig),
))]
pub fn reconstruct_subframe_i64(
    sf: &Subframe,
    bps: u8,
    blocksize: u32,
) -> Result<Vec<i64>, CoreError> {
    if bps < 1 || bps > 33 || sf.wasted_bits >= bps || blocksize == 0 || blocksize > MAX_BLOCK_SIZE {
        return Err(CoreError::InvalidFormat("invalid i64 subframe reconstruct parameters"));
    }
    let bs = blocksize as usize;
    let mut out: Vec<i64> = match &sf.data {
        SubframeData::Constant { value } => {
            let dst = vec![*value; bs];
            proof! {
                assert forall|orig: Seq<i64>|
                    #[trigger] subframe_reconstructs_i64_spec(*sf, orig, bps)
                    && orig.len() == blocksize as nat
                implies dst@ =~= shifted_i64_seq_spec(orig, sf.wasted_bits) by {
                    let sh = shifted_i64_seq_spec(orig, sf.wasted_bits);
                    assert forall|k: int| 0 <= k < bs implies dst@[k] == sh[k] by {
                        assert(*value == sh[k]);
                    };
                };
            }
            dst
        }
        SubframeData::Verbatim { samples } => match samples {
            VerbatimSamples::I32(v) => {
                if v.len() != bs {
                    return Err(CoreError::OutOfBounds);
                }
                let mut dst = vec![0i64; bs];
                unapply_wasted_bits_i32_to_i64(v.as_slice(), dst.as_mut_slice(), sf.wasted_bits as u32)?;
                proof! {
                    assert forall|orig: Seq<i64>|
                        #[trigger] subframe_reconstructs_i64_spec(*sf, orig, bps)
                        && orig.len() == blocksize as nat
                    implies dst@ =~= orig by {
                        let sh = shifted_i64_seq_spec(orig, sf.wasted_bits);
                        assert forall|i: int| 0 <= i < orig.len() implies dst@[i] == orig[i] by {
                            assert(v@[i] as i64 == sh[i]);
                            assert((orig[i] >> (sf.wasted_bits as u64)) == v@[i] as i64);
                            lemma_wasted_bits_i32_to_i64_roundtrip(orig[i], sf.wasted_bits as u32);
                        };
                    };
                }
                return Ok(dst);
            }
            VerbatimSamples::I64(v) => {
                let vs = v.as_slice();
                if vs.len() != bs {
                    return Err(CoreError::OutOfBounds);
                }
                let mut dst = Vec::with_capacity(bs);
                let mut i: usize = 0;
                #[cfg_attr(verus_only, verus_spec(
                    invariant 0 <= i <= bs, vs@ =~= v@, bs == v@.len(), dst@.len() == i,
                        forall|k: int| 0 <= k < i ==> dst@[k] == v@[k],
                    decreases bs - i,
                ))]
                while i < bs {
                    dst.push(vs[i]);
                    i += 1;
                }
                dst
            }
        },
        SubframeData::Fixed {
            order,
            warmup,
            residual,
        } => {
            let ord = *order as usize;
            let ws = warmup.as_slice();
            if *order > MAX_FIXED_ORDER || bs <= ord || ws.len() != ord || residual.residuals.len() != bs - ord {
                return Err(CoreError::OutOfBounds);
            }
            let mut dst = vec![0i64; bs];
            if dst.len() != bs {
                return Err(CoreError::OutOfBounds);
            }
            let mut j: usize = 0;
            #[cfg_attr(verus_only, verus_spec(
                invariant 0 <= j <= ord, ord < bs, dst@.len() == bs, ws@ =~= warmup@, warmup@.len() == ord,
                    forall|m: int| 0 <= m < j ==> dst@[m] == warmup@[m],
                decreases ord - j,
            ))]
            while j < ord && j < dst.len() {
                dst[j] = ws[j];
                j += 1;
            }
            proof! {
                assert forall|orig: Seq<i64>|
                    #[trigger] subframe_reconstructs_i64_spec(*sf, orig, bps)
                    && orig.len() == blocksize as nat
                implies exists|w_seq: Seq<i64>|
                    #[trigger] w_seq.len() == dst@.len()
                    && (forall|m: int| 0 <= m < w_seq.len() ==> -FIXED_I64_LIMIT <= w_seq[m] && w_seq[m] <= FIXED_I64_LIMIT)
                    && (forall|m: int| 0 <= m < ord as int ==> w_seq[m] == dst@[m])
                    && (forall|q: int| 0 <= q < residual.residuals@.len() ==>
                        residual.residuals@[q] as int == w_seq[ord as int + q] as int
                            - fixed_pred_spec(seq_i64_to_int(w_seq), ord as nat, ord as int + q))
                by {
                    let sh = shifted_i64_seq_spec(orig, sf.wasted_bits);
                    lemma_fixed_compute_restore_live_i64(sh, residual.residuals@, dst@, *order as u32);
                };
            }
            fixed_restore_signal_i64(residual.residuals.as_slice(), *order as u32, dst.as_mut_slice())?;
            proof! {
                assert forall|orig: Seq<i64>|
                    #[trigger] subframe_reconstructs_i64_spec(*sf, orig, bps)
                    && orig.len() == blocksize as nat
                implies dst@ =~= shifted_i64_seq_spec(orig, sf.wasted_bits) by {
                    let sh = shifted_i64_seq_spec(orig, sf.wasted_bits);
                    lemma_fixed_roundtrip_i64(sh, dst@, residual.residuals@, *order as u32);
                };
            }
            dst
        }
        SubframeData::Lpc {
            order,
            quantization_level,
            qlp_coeff,
            warmup,
            residual,
            ..
        } => {
            let ord = *order as usize;
            let ws = warmup.as_slice();
            if *order < 1
                || *order > MAX_LPC_ORDER
                || bs <= ord
                || *quantization_level < 0
                || *quantization_level > 15
                || qlp_coeff.len() != ord
                || ws.len() != ord
                || residual.residuals.len() != bs - ord
            {
                return Err(CoreError::OutOfBounds);
            }
            let mut dst = vec![0i64; bs];
            if dst.len() != bs {
                return Err(CoreError::OutOfBounds);
            }
            let mut j: usize = 0;
            #[cfg_attr(verus_only, verus_spec(
                invariant 0 <= j <= ord, ord < bs, dst@.len() == bs, ws@ =~= warmup@, warmup@.len() == ord,
                    forall|m: int| 0 <= m < j ==> dst@[m] == warmup@[m],
                decreases ord - j,
            ))]
            while j < ord && j < dst.len() {
                dst[j] = ws[j];
                j += 1;
            }
            proof! {
                assert forall|orig: Seq<i64>|
                    #[trigger] subframe_reconstructs_i64_spec(*sf, orig, bps)
                    && orig.len() == blocksize as nat
                implies exists|w_seq: Seq<i64>|
                    #[trigger] w_seq.len() == dst@.len()
                    && (forall|m: int| 0 <= m < w_seq.len() ==> LPC_I64_MIN <= w_seq[m] && w_seq[m] <= LPC_I64_MAX)
                    && (forall|m: int| 0 <= m < qlp_coeff@.len() ==> w_seq[m] == dst@[m])
                    && (forall|q: int| 0 <= q < residual.residuals@.len() ==>
                        residual.residuals@[q] as int == w_seq[qlp_coeff@.len() as int + q] as int
                            - lpc_pred_spec(
                                seq_i64_to_int(w_seq),
                                seq_i32_to_int(qlp_coeff@),
                                qlp_coeff@.len() as int + q,
                                *quantization_level as nat,
                            ))
                by {
                    let sh = shifted_i64_seq_spec(orig, sf.wasted_bits);
                    lemma_lpc_compute_restore_live_i64(
                        sh,
                        qlp_coeff@,
                        residual.residuals@,
                        dst@,
                        *quantization_level as u32,
                    );
                };
            }
            lpc_restore_signal_i64(
                residual.residuals.as_slice(),
                qlp_coeff.as_slice(),
                *quantization_level as u32,
                dst.as_mut_slice(),
            )?;
            proof! {
                assert forall|orig: Seq<i64>|
                    #[trigger] subframe_reconstructs_i64_spec(*sf, orig, bps)
                    && orig.len() == blocksize as nat
                implies dst@ =~= shifted_i64_seq_spec(orig, sf.wasted_bits) by {
                    let sh = shifted_i64_seq_spec(orig, sf.wasted_bits);
                    lemma_lpc_roundtrip_i64(
                        sh,
                        dst@,
                        qlp_coeff@,
                        residual.residuals@,
                        *quantization_level as u32,
                    );
                };
            }
            dst
        }
    };

    proof_decl! {
        let ghost pre_unapply = out@;
    }
    unapply_wasted_bits_i64(out.as_mut_slice(), sf.wasted_bits as u32)?;
    proof! {
        assert forall|orig: Seq<i64>|
            #[trigger] subframe_reconstructs_i64_spec(*sf, orig, bps)
            && orig.len() == blocksize as nat
        implies out@ =~= orig by {
            assert(pre_unapply =~= shifted_i64_seq_spec(orig, sf.wasted_bits));
            lemma_wasted_bits_i64_roundtrip(orig, pre_unapply, out@, sf.wasted_bits as u32);
        };
    }
    Ok(out)
}

verus! {

proof fn lemma_subframes_bits_prefix_pair(
    sf0: Subframe,
    sf1: Subframe,
    ca: ChannelAssignment,
    frame_bps: u8,
    blocksize: u32,
)
    requires
        frame_bps <= 32u8,
    ensures
        ({
            let sfs = seq![sf0, sf1];
            let bps0: u8 = if ca.is_side_channel_spec(0) { (frame_bps + 1) as u8 } else { frame_bps };
            let bps1: u8 = if ca.is_side_channel_spec(1) { (frame_bps + 1) as u8 } else { frame_bps };
            subframes_bits_prefix_spec(sfs, ca, frame_bps, blocksize, 2nat)
                =~= subframe_bits_spec(sf0, bps0, blocksize) + subframe_bits_spec(sf1, bps1, blocksize)
        }),
{
    let sfs = seq![sf0, sf1];
    let bps0: u8 = if ca.is_side_channel_spec(0) { (frame_bps + 1) as u8 } else { frame_bps };
    assert(sfs[0] == sf0 && sfs[1] == sf1);
    assert(subframes_bits_prefix_spec(sfs, ca, frame_bps, blocksize, 0nat) =~= Seq::empty());
    assert(subframes_bits_prefix_spec(sfs, ca, frame_bps, blocksize, 1nat)
        =~= subframe_bits_spec(sf0, bps0, blocksize));
}

} // verus!

#[cfg_attr(verus_only, verus_spec(res =>
    requires
        old(bw).wf(),
        4u8 <= header.bits_per_sample && header.bits_per_sample <= MAX_BITS_PER_SAMPLE,
        1u32 <= header.blocksize && header.blocksize <= MAX_BLOCK_SIZE,
        1u8 <= header.channels && header.channels <= MAX_CHANNELS,
        header.channel_assignment.channels_spec() == header.channels,
        matches!(header.channel_assignment, ChannelAssignment::Independent(_)),
        channels@.len() == header.channels as nat,
        plans@.len() == header.channels as nat,
        forall|c: int| 0 <= c < channels@.len() ==> channels@[c]@.len() == header.blocksize as nat,
    ensures
        final(bw).wf(),
        res.is_ok() ==> exists|sfs: Seq<Subframe>|
            frame_subframes_match_pcm_spec(*header, pcm_slices_seq_spec(channels), sfs)
            && final(bw).bits_spec() =~= old(bw).bits_spec()
                + subframes_bits_prefix_spec(
                    sfs,
                    header.channel_assignment,
                    header.bits_per_sample,
                    header.blocksize,
                    sfs.len(),
                ),
        (forall|c: int| 0 <= c < channels@.len() ==>
            subframe_plan_valid_i32_spec(channels@[c]@, header.bits_per_sample, plans@[c])
        ) ==> res.is_ok(),
))]
#[inline]
fn encode_frame_independent_channels(
    header: &FrameHeader,
    channels: &[&[i32]],
    plans: &[SubframePlan],
    bw: &mut BitWriter,
) -> Result<(), CoreError> {
    let num_ch = header.channels as usize;
    if channels.len() != num_ch || plans.len() != num_ch {
        return Err(CoreError::OutOfBounds);
    }
    proof_decl! {
        let ghost start_bits = bw.bits_spec();
        let ghost mut sfs: Seq<Subframe> = Seq::empty();
    }
    let mut c: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= c <= num_ch,
            num_ch == channels@.len(),
            num_ch == plans@.len(),
            num_ch == header.channels as usize,
            4u8 <= header.bits_per_sample && header.bits_per_sample <= MAX_BITS_PER_SAMPLE,
            1u32 <= header.blocksize && header.blocksize <= MAX_BLOCK_SIZE,
            matches!(header.channel_assignment, ChannelAssignment::Independent(_)),
            bw.wf(),
            sfs.len() == c,
            forall|k: int| 0 <= k < num_ch ==> channels@[k]@.len() == header.blocksize as nat,
            forall|k: int| 0 <= k < c ==> (
                subframe_valid_encode_spec(sfs[k], header.bits_per_sample, header.blocksize)
                && subframe_reconstructs_i32_spec(sfs[k], channels@[k]@, header.bits_per_sample)
            ),
            bw.bits_spec() =~= start_bits
                + subframes_bits_prefix_spec(
                    sfs,
                    header.channel_assignment,
                    header.bits_per_sample,
                    header.blocksize,
                    c as nat,
                ),
        decreases num_ch - c,
    ))]
    while c < num_ch {
        let sf = build_subframe_i32(channels[c], header.bits_per_sample, &plans[c])?;
        sf.encode(bw, header.bits_per_sample, header.blocksize)?;
        proof! {
            let old_sfs = sfs;
            sfs = sfs.push(sf);
            assert forall|k: nat| k <= c as nat implies
                subframes_bits_prefix_spec(sfs, header.channel_assignment, header.bits_per_sample, header.blocksize, k)
                =~= subframes_bits_prefix_spec(old_sfs, header.channel_assignment, header.bits_per_sample, header.blocksize, k)
            by {
                lemma_subframes_bits_prefix_push_eq(old_sfs, sf, header.channel_assignment, header.bits_per_sample, header.blocksize, k);
            };
        }
        c += 1;
    }
    proof! {
        assert(frame_subframes_match_pcm_spec(*header, pcm_slices_seq_spec(channels), sfs));
    }
    Ok(())
}

verus! {

proof fn lemma_stereo_match_i32(
    header: FrameHeader,
    pcm: Seq<Seq<i32>>,
    sf0: Subframe,
    sf1: Subframe,
    ch0: Seq<i32>,
    ch1: Seq<i32>,
)
    requires
        4u8 <= header.bits_per_sample && header.bits_per_sample <= 31u8,
        1u32 <= header.blocksize && header.blocksize <= MAX_BLOCK_SIZE,
        header.channels == 2u8,
        header.channel_assignment.channels_spec() == 2u8,
        !matches!(header.channel_assignment, ChannelAssignment::Independent(_)),
        pcm.len() == 2,
        pcm[0].len() == header.blocksize as nat,
        pcm[1].len() == header.blocksize as nat,
        ch0.len() == header.blocksize as nat,
        ch1.len() == header.blocksize as nat,
        forall|i: int| 0 <= i < header.blocksize as int ==> (
            ch0[i] as int == stereo_encode_spec(header.channel_assignment, pcm[0][i] as int, pcm[1][i] as int).0
            && ch1[i] as int == stereo_encode_spec(header.channel_assignment, pcm[0][i] as int, pcm[1][i] as int).1
        ),
        subframe_valid_encode_spec(
            sf0,
            if header.channel_assignment.is_side_channel_spec(0) { (header.bits_per_sample + 1) as u8 } else { header.bits_per_sample },
            header.blocksize,
        ),
        subframe_valid_encode_spec(
            sf1,
            if header.channel_assignment.is_side_channel_spec(1) { (header.bits_per_sample + 1) as u8 } else { header.bits_per_sample },
            header.blocksize,
        ),
        subframe_reconstructs_i32_spec(
            sf0,
            ch0,
            if header.channel_assignment.is_side_channel_spec(0) { (header.bits_per_sample + 1) as u8 } else { header.bits_per_sample },
        ),
        subframe_reconstructs_i32_spec(
            sf1,
            ch1,
            if header.channel_assignment.is_side_channel_spec(1) { (header.bits_per_sample + 1) as u8 } else { header.bits_per_sample },
        ),
    ensures
        frame_subframes_match_pcm_spec(header, pcm, seq![sf0, sf1]),
{
    let sfs = seq![sf0, sf1];
    assert(sfs.len() == 2 && sfs[0] == sf0 && sfs[1] == sf1);
}

proof fn lemma_stereo_match_i64(
    header: FrameHeader,
    pcm: Seq<Seq<i32>>,
    sf0: Subframe,
    sf1: Subframe,
    ch0: Seq<i64>,
    ch1: Seq<i64>,
)
    requires
        header.bits_per_sample == 32u8,
        1u32 <= header.blocksize && header.blocksize <= MAX_BLOCK_SIZE,
        header.channels == 2u8,
        header.channel_assignment.channels_spec() == 2u8,
        !matches!(header.channel_assignment, ChannelAssignment::Independent(_)),
        pcm.len() == 2,
        pcm[0].len() == header.blocksize as nat,
        pcm[1].len() == header.blocksize as nat,
        ch0.len() == header.blocksize as nat,
        ch1.len() == header.blocksize as nat,
        forall|i: int| 0 <= i < header.blocksize as int ==> (
            ch0[i] as int == stereo_encode_spec(header.channel_assignment, pcm[0][i] as int, pcm[1][i] as int).0
            && ch1[i] as int == stereo_encode_spec(header.channel_assignment, pcm[0][i] as int, pcm[1][i] as int).1
        ),
        subframe_valid_encode_spec(
            sf0,
            if header.channel_assignment.is_side_channel_spec(0) { 33u8 } else { 32u8 },
            header.blocksize,
        ),
        subframe_valid_encode_spec(
            sf1,
            if header.channel_assignment.is_side_channel_spec(1) { 33u8 } else { 32u8 },
            header.blocksize,
        ),
        subframe_reconstructs_i64_spec(
            sf0,
            ch0,
            if header.channel_assignment.is_side_channel_spec(0) { 33u8 } else { 32u8 },
        ),
        subframe_reconstructs_i64_spec(
            sf1,
            ch1,
            if header.channel_assignment.is_side_channel_spec(1) { 33u8 } else { 32u8 },
        ),
    ensures
        frame_subframes_match_pcm_spec(header, pcm, seq![sf0, sf1]),
{
    let sfs = seq![sf0, sf1];
    assert(sfs.len() == 2 && sfs[0] == sf0 && sfs[1] == sf1);
}

} // verus!

#[cfg_attr(verus_only, verifier::rlimit(45))]
#[cfg_attr(verus_only, verus_spec(res =>
    requires
        old(bw).wf(),
        4u8 <= header.bits_per_sample && header.bits_per_sample <= MAX_BITS_PER_SAMPLE,
        1u32 <= header.blocksize && header.blocksize <= MAX_BLOCK_SIZE,
        header.channels == 2u8,
        header.channel_assignment.channels_spec() == 2u8,
        !matches!(header.channel_assignment, ChannelAssignment::Independent(_)),
        channels@.len() == 2,
        plans@.len() == 2,
        channels@[0]@.len() == header.blocksize as nat,
        channels@[1]@.len() == header.blocksize as nat,
    ensures
        final(bw).wf(),
        res.is_ok() ==> exists|sfs: Seq<Subframe>|
            frame_subframes_match_pcm_spec(*header, pcm_slices_seq_spec(channels), sfs)
            && final(bw).bits_spec() =~= old(bw).bits_spec()
                + subframes_bits_prefix_spec(
                    sfs,
                    header.channel_assignment,
                    header.bits_per_sample,
                    header.blocksize,
                    sfs.len(),
                ),
        ((forall|i: int| 0 <= i < header.blocksize as int ==> (
            signed_i32_fits(channels@[0]@[i], header.bits_per_sample as nat)
            && signed_i32_fits(channels@[1]@[i], header.bits_per_sample as nat)
        )) && if header.bits_per_sample <= 31u8 {
            let bps0: u8 = if header.channel_assignment.is_side_channel_spec(0) { (header.bits_per_sample + 1) as u8 } else { header.bits_per_sample };
            let bps1: u8 = if header.channel_assignment.is_side_channel_spec(1) { (header.bits_per_sample + 1) as u8 } else { header.bits_per_sample };
            subframe_plan_valid_i32_spec(stereo_ch0_i32_spec(header.channel_assignment, channels@[0]@, channels@[1]@), bps0, plans@[0])
                && subframe_plan_valid_i32_spec(stereo_ch1_i32_spec(header.channel_assignment, channels@[0]@, channels@[1]@), bps1, plans@[1])
        } else {
            let bps0: u8 = if header.channel_assignment.is_side_channel_spec(0) { 33u8 } else { 32u8 };
            let bps1: u8 = if header.channel_assignment.is_side_channel_spec(1) { 33u8 } else { 32u8 };
            subframe_plan_valid_i64_spec(stereo_ch0_i64_spec(header.channel_assignment, channels@[0]@, channels@[1]@), bps0, plans@[0])
                && subframe_plan_valid_i64_spec(stereo_ch1_i64_spec(header.channel_assignment, channels@[0]@, channels@[1]@), bps1, plans@[1])
        }) ==> res.is_ok(),
))]
#[inline]
fn encode_frame_stereo_channels(
    header: &FrameHeader,
    channels: &[&[i32]],
    plans: &[SubframePlan],
    bw: &mut BitWriter,
) -> Result<(), CoreError> {
    if channels.len() != 2 || plans.len() != 2 {
        return Err(CoreError::OutOfBounds);
    }
    let ch_l = channels[0];
    let ch_r = channels[1];
    let plan0 = &plans[0];
    let plan1 = &plans[1];
    let ca = header.channel_assignment;
    let bs = header.blocksize as usize;
    if ch_l.len() != bs || ch_r.len() != bs {
        return Err(CoreError::OutOfBounds);
    }
    let bps0 = ca.subframe_bps(header.bits_per_sample, 0);
    let bps1 = ca.subframe_bps(header.bits_per_sample, 1);
    if header.bits_per_sample <= 31 {
        let mut ch0 = vec![0i32; bs];
        let mut ch1 = vec![0i32; bs];
        proof! {
            if forall|i: int| 0 <= i < bs ==> (
                signed_i32_fits(ch_l@[i], header.bits_per_sample as nat)
                && signed_i32_fits(ch_r@[i], header.bits_per_sample as nat)
            ) {
                assert forall|i: int| 0 <= i < bs implies (
                    i32::MIN as int <= stereo_encode_spec(ca, ch_l@[i] as int, ch_r@[i] as int).0
                    && stereo_encode_spec(ca, ch_l@[i] as int, ch_r@[i] as int).0 <= i32::MAX as int
                    && i32::MIN as int <= stereo_encode_spec(ca, ch_l@[i] as int, ch_r@[i] as int).1
                    && stereo_encode_spec(ca, ch_l@[i] as int, ch_r@[i] as int).1 <= i32::MAX as int
                ) by {
                    lemma_stereo_i32_fits_from_pcm(ca, header.bits_per_sample, ch_l@[i], ch_r@[i]);
                };
            }
        }
        encode_stereo_i32(ca, ch_l, ch_r, ch0.as_mut_slice(), ch1.as_mut_slice())?;
        proof! {
            assert(ch0@ =~= stereo_ch0_i32_spec(ca, ch_l@, ch_r@));
            assert(ch1@ =~= stereo_ch1_i32_spec(ca, ch_l@, ch_r@));
        }
        let sf0 = build_subframe_i32(ch0.as_slice(), bps0, plan0)?;
        let sf1 = build_subframe_i32(ch1.as_slice(), bps1, plan1)?;
        sf0.encode(bw, bps0, header.blocksize)?;
        sf1.encode(bw, bps1, header.blocksize)?;
        proof! {
            let sfs = seq![sf0, sf1];
            lemma_subframes_bits_prefix_pair(sf0, sf1, ca, header.bits_per_sample, header.blocksize);
            lemma_stereo_match_i32(*header, pcm_slices_seq_spec(channels), sf0, sf1, ch0@, ch1@);
            assert(frame_subframes_match_pcm_spec(*header, pcm_slices_seq_spec(channels), sfs)
                && bw.bits_spec() =~= old(bw).bits_spec()
                    + subframes_bits_prefix_spec(sfs, ca, header.bits_per_sample, header.blocksize, sfs.len()));
        }
    } else {
        let mut l64 = Vec::with_capacity(bs);
        let mut r64 = Vec::with_capacity(bs);
        let mut i: usize = 0;
        #[cfg_attr(verus_only, verus_spec(
            invariant
                0 <= i <= bs,
                ch_l@ =~= channels@[0]@,
                ch_r@ =~= channels@[1]@,
                ch_l@.len() == bs,
                ch_r@.len() == bs,
                bw.wf(),
                l64@.len() == i,
                r64@.len() == i,
                forall|k: int| 0 <= k < i ==> (
                    l64@[k] == ch_l@[k] as i64
                    && r64@[k] == ch_r@[k] as i64
                ),
            decreases bs - i,
        ))]
        while i < bs {
            l64.push(ch_l[i] as i64);
            r64.push(ch_r[i] as i64);
            i += 1;
        }
        let mut ch0 = vec![0i64; bs];
        let mut ch1 = vec![0i64; bs];
        proof! {
            assert forall|k: int| 0 <= k < bs implies (
                stereo_i64_in_range(l64@[k]) && stereo_i64_in_range(r64@[k])
            ) by {
                lemma_stereo_i64_fits_from_pcm(ca, ch_l@[k], ch_r@[k]);
            };
        }
        encode_stereo_i64(ca, l64.as_slice(), r64.as_slice(), ch0.as_mut_slice(), ch1.as_mut_slice())?;
        proof! {
            assert(ch0@ =~= stereo_ch0_i64_spec(ca, ch_l@, ch_r@));
            assert(ch1@ =~= stereo_ch1_i64_spec(ca, ch_l@, ch_r@));
        }
        let sf0 = build_subframe_i64(ch0.as_slice(), bps0, plan0)?;
        let sf1 = build_subframe_i64(ch1.as_slice(), bps1, plan1)?;
        sf0.encode(bw, bps0, header.blocksize)?;
        sf1.encode(bw, bps1, header.blocksize)?;
        proof! {
            let sfs = seq![sf0, sf1];
            lemma_subframes_bits_prefix_pair(sf0, sf1, ca, header.bits_per_sample, header.blocksize);
            lemma_stereo_match_i64(*header, pcm_slices_seq_spec(channels), sf0, sf1, ch0@, ch1@);
            assert(frame_subframes_match_pcm_spec(*header, pcm_slices_seq_spec(channels), sfs)
                && bw.bits_spec() =~= old(bw).bits_spec()
                    + subframes_bits_prefix_spec(sfs, ca, header.bits_per_sample, header.blocksize, sfs.len()));
        }
    }
    Ok(())
}

/// Encodes a complete FLAC frame (`FrameHeader` + stereo decorrelation + wasted-bits +
/// FIXED/LPC/Constant/Verbatim subframes + zero-pad + CRC-16 `FrameFooter`) into `bw`.
/// Stages the frame in a fresh local `BitWriter` so `bw` is 100% atomic on every error path.
#[cfg_attr(verus_only, verifier::rlimit(45))]
#[cfg_attr(verus_only, verus_spec(res =>
    requires
        old(bw).wf(),
    ensures
        final(bw).wf(),
        res.is_err() ==> final(bw).bits_spec() =~= old(bw).bits_spec(),
        res.is_ok() ==> ({
            let footer = res.unwrap();
            let start_b = old(bw).bytes_spec().len();
            old(bw).is_aligned_spec()
            && frame_header_valid_encode_spec(*header)
            && final(bw).is_aligned_spec()
            && final(bw).bytes_spec().len() >= start_b + 2
            && (forall|c: int| 0 <= c < channels@.len() ==> (
                channels@[c]@.len() == header.blocksize as nat
                && forall|i: int| 0 <= i < channels@[c]@.len() ==> signed_i32_fits(channels@[c]@[i], header.bits_per_sample as nat)
            ))
            && ({
                let pre_crc = final(bw).bytes_spec().subrange(0, (final(bw).bytes_spec().len() - 2) as int);
                footer.crc == crc16_seq_spec(0u16, pre_crc.subrange(start_b as int, pre_crc.len() as int))
                && final(bw).bytes_spec() =~= pre_crc + u16_be_bytes_spec(footer.crc)
                && exists|sfs: Seq<Subframe>, pad: nat|
                    pad < 8
                    && frame_subframes_match_pcm_spec(*header, pcm_slices_seq_spec(channels), sfs)
                    && (old(bw).bits_spec().len()
                        + bytes_to_bits(frame_header_bytes_spec(*header)).len()
                        + subframes_bits_prefix_spec(
                            sfs,
                            header.channel_assignment,
                            header.bits_per_sample,
                            header.blocksize,
                            sfs.len(),
                        ).len()
                        + pad) == pre_crc.len() * 8
                    && ((old(bw).bits_spec().len()
                        + bytes_to_bits(frame_header_bytes_spec(*header)).len()
                        + subframes_bits_prefix_spec(
                            sfs,
                            header.channel_assignment,
                            header.bits_per_sample,
                            header.blocksize,
                            sfs.len(),
                        ).len()) % 8 == 0 ==> pad == 0)
                    && final(bw).bits_spec() =~= old(bw).bits_spec()
                        + frame_wire_bits_spec(*header, sfs, pad, pre_crc, start_b)
            })
        }),
        (old(bw).is_aligned_spec()
            && frame_encode_valid_spec(*header, pcm_slices_seq_spec(channels), plans@))
            ==> res.is_ok(),
))]
pub fn encode_frame(
    header: &FrameHeader,
    channels: &[&[i32]],
    plans: &[SubframePlan],
    bw: &mut BitWriter,
) -> Result<FrameFooter, CoreError> {
    if !bw.is_byte_aligned() {
        return Err(CoreError::InvalidFormat("encode_frame writer not byte-aligned"));
    }
    let num_ch = header.channels as usize;
    if header.bits_per_sample < MIN_BITS_PER_SAMPLE
        || header.bits_per_sample > MAX_BITS_PER_SAMPLE
        || header.blocksize < 1
        || header.blocksize > MAX_BLOCK_SIZE
        || num_ch == 0
        || num_ch > MAX_CHANNELS as usize
        || header.channel_assignment.channels() != header.channels
        || channels.len() != num_ch
        || plans.len() != num_ch
    {
        return Err(CoreError::BadHeader);
    }
    let bs = header.blocksize as usize;
    let mut chk: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= chk <= num_ch,
            num_ch == channels@.len(),
            bs == header.blocksize as usize,
            bw.wf(),
            MIN_BITS_PER_SAMPLE <= header.bits_per_sample && header.bits_per_sample <= MAX_BITS_PER_SAMPLE,
            forall|c: int| 0 <= c < chk ==> (
                channels@[c]@.len() == bs
                && forall|i: int| 0 <= i < bs ==> signed_i32_fits(channels@[c]@[i], header.bits_per_sample as nat)
            ),
        decreases num_ch - chk,
    ))]
    while chk < num_ch {
        if channels[chk].len() != bs || !samples_fit_signed_i32(channels[chk], header.bits_per_sample) {
            proof! {
                assert(pcm_slices_seq_spec(channels)[chk as int] =~= channels@[chk as int]@);
            }
            return Err(CoreError::OutOfBounds);
        }
        chk += 1;
    }

    let mut frame_bw = BitWriter::new();
    proof! {
        lemma_bitwriter_wf_facts(*bw);
        lemma_bitwriter_wf_facts(frame_bw);
    }
    header.encode(&mut frame_bw)?;

    match header.channel_assignment {
        ChannelAssignment::Independent(_) => {
            encode_frame_independent_channels(header, channels, plans, &mut frame_bw)?;
        }
        _ => {
            encode_frame_stereo_channels(header, channels, plans, &mut frame_bw)?;
        }
    }

    proof_decl! {
        let ghost pre_footer_pad: nat = frame_bw.pad_bits_spec();
    }
    proof! {
        lemma_bitwriter_wf_facts(frame_bw);
    }
    let footer = FrameFooter::encode(&mut frame_bw, 0)?;
    proof! {
        lemma_bitwriter_wf_facts(frame_bw);
    }
    let frame_bytes = frame_bw.as_bytes();
    bw.write_bytes(frame_bytes);
    proof! {
        let start_b = old(bw).bytes_spec().len();
        let f_bytes = frame_bw.bytes_spec();
        let f_pre_crc = f_bytes.subrange(0, (f_bytes.len() - 2) as int);
        lemma_bytes_to_bits_concat(old(bw).bytes_spec(), f_bytes);
        assert(bw.bits_spec() =~= bytes_to_bits(old(bw).bytes_spec() + f_bytes));
        assert(bw.bits_spec().len() == (start_b + f_bytes.len()) * 8);
        lemma_bitwriter_wf_facts(*bw);
        assert(bw.is_aligned_spec());
        lemma_bytes_to_bits_injective(bw.bytes_spec(), old(bw).bytes_spec() + f_bytes);
        assert(bw.bytes_spec() =~= old(bw).bytes_spec() + f_bytes);

        let pre_crc = bw.bytes_spec().subrange(0, (bw.bytes_spec().len() - 2) as int);
        assert(pre_crc =~= old(bw).bytes_spec() + f_pre_crc);
        assert(pre_crc.subrange(start_b as int, pre_crc.len() as int) =~= f_pre_crc);
        assert(f_pre_crc.subrange(0int, f_pre_crc.len() as int) =~= f_pre_crc);
        assert(bw.bytes_spec() =~= pre_crc + u16_be_bytes_spec(footer.crc));
        assert(pre_footer_pad < 8);
        assert(frame_footer_bits_spec(pre_footer_pad, pre_crc, start_b)
            =~= frame_footer_bits_spec(pre_footer_pad, f_pre_crc, 0nat));

        let sfs = choose|sfs: Seq<Subframe>|
            frame_subframes_match_pcm_spec(*header, pcm_slices_seq_spec(channels), sfs)
            && (bytes_to_bits(frame_header_bytes_spec(*header))
                + subframes_bits_prefix_spec(
                    sfs,
                    header.channel_assignment,
                    header.bits_per_sample,
                    header.blocksize,
                    sfs.len(),
                )
                + Seq::new(pre_footer_pad, |_i: int| false)
                + uint_to_bits(footer.crc as u64, 16nat))
                =~= frame_bw.bits_spec();
        assert(frame_bw.bits_spec() =~= frame_wire_bits_spec(*header, sfs, pre_footer_pad, pre_crc, start_b));
        assert(bw.bits_spec() =~= old(bw).bits_spec()
            + frame_wire_bits_spec(*header, sfs, pre_footer_pad, pre_crc, start_b));
    }
    Ok(footer)
}

verus! {

proof fn lemma_subframes_bits_prefix_push_eq(
    sfs: Seq<Subframe>,
    sf: Subframe,
    ca: ChannelAssignment,
    frame_bps: u8,
    blocksize: u32,
    k: nat,
)
    requires
        k <= sfs.len(),
    ensures
        subframes_bits_prefix_spec(sfs.push(sf), ca, frame_bps, blocksize, k)
            =~= subframes_bits_prefix_spec(sfs, ca, frame_bps, blocksize, k),
    decreases k,
{
    if k > 0 {
        lemma_subframes_bits_prefix_push_eq(sfs, sf, ca, frame_bps, blocksize, (k - 1) as nat);
    }
}

} // verus!

#[cfg_attr(verus_only, verus_spec(res =>
    requires
        old(br).wf(),
        4u8 <= header.bits_per_sample && header.bits_per_sample <= MAX_BITS_PER_SAMPLE,
        1u32 <= header.blocksize && header.blocksize <= MAX_BLOCK_SIZE,
        1u8 <= header.channels && header.channels <= MAX_CHANNELS,
        header.channel_assignment.channels_spec() == header.channels,
        matches!(header.channel_assignment, ChannelAssignment::Independent(_)),
    ensures
        final(br).wf(),
        final(br).data_spec() =~= old(br).data_spec(),
        res.is_err() ==> *final(br) == *old(br),
        forall|pcm: Seq<Seq<i32>>, sfs: Seq<Subframe>, tail: Seq<bool>|
            #[trigger] frame_subframes_match_pcm_spec(*header, pcm, sfs)
            && old(br).remaining_bits_spec() =~= #[trigger] (
                subframes_bits_prefix_spec(sfs, header.channel_assignment, header.bits_per_sample, header.blocksize, sfs.len()) + tail
            )
            ==> (
                res.is_ok()
                && decoded_channels_seq_spec(res.unwrap()) =~= pcm
                && final(br).remaining_bits_spec() =~= tail
            ),
))]
#[inline]
fn decode_frame_independent_channels(
    br: &mut BitReader<'_>,
    header: &FrameHeader,
) -> Result<Vec<Vec<i32>>, CoreError> {
    let saved = *br;
    let num_ch = header.channels as usize;
    proof! {
        assert forall|pcm: Seq<Seq<i32>>, sfs: Seq<Subframe>, tail: Seq<bool>|
            #[trigger] frame_subframes_match_pcm_spec(*header, pcm, sfs)
            && saved.remaining_bits_spec() =~= #[trigger] (
                subframes_bits_prefix_spec(sfs, header.channel_assignment, header.bits_per_sample, header.blocksize, sfs.len()) + tail
            )
        implies saved.remaining_bits_spec() =~=
            subframes_bits_tail_spec(sfs, header.channel_assignment, header.bits_per_sample, header.blocksize, 0nat) + tail
        by {
            lemma_subframes_bits_prefix_tail(sfs, header.channel_assignment, header.bits_per_sample, header.blocksize, 0nat);
        };
    }
    let mut chs: Vec<Vec<i32>> = Vec::with_capacity(num_ch);
    let mut c: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= c <= num_ch,
            num_ch == header.channels as usize,
            4u8 <= header.bits_per_sample && header.bits_per_sample <= MAX_BITS_PER_SAMPLE,
            1u32 <= header.blocksize && header.blocksize <= MAX_BLOCK_SIZE,
            matches!(header.channel_assignment, ChannelAssignment::Independent(_)),
            br.wf(),
            br.data_spec() =~= saved.data_spec(),
            saved == *old(br),
            saved.wf(),
            chs@.len() == c,
            forall|pcm: Seq<Seq<i32>>, sfs: Seq<Subframe>, tail: Seq<bool>|
                #[trigger] frame_subframes_match_pcm_spec(*header, pcm, sfs)
                && saved.remaining_bits_spec() =~= #[trigger] (
                    subframes_bits_prefix_spec(sfs, header.channel_assignment, header.bits_per_sample, header.blocksize, sfs.len()) + tail
                )
                ==> (
                    br.remaining_bits_spec() =~=
                        subframes_bits_tail_spec(sfs, header.channel_assignment, header.bits_per_sample, header.blocksize, c as nat) + tail
                    && (forall|k: int| 0 <= k < c ==> chs@[k]@ =~= pcm[k])
                ),
        decreases num_ch - c,
    ))]
    while c < num_ch {
        proof_decl! {
            let ghost br_sf = *br;
        }
        proof! {
            assert forall|pcm: Seq<Seq<i32>>, sfs: Seq<Subframe>, tail: Seq<bool>|
                #[trigger] frame_subframes_match_pcm_spec(*header, pcm, sfs)
                && saved.remaining_bits_spec() =~= #[trigger] (
                    subframes_bits_prefix_spec(sfs, header.channel_assignment, header.bits_per_sample, header.blocksize, sfs.len()) + tail
                )
            implies (
                subframe_valid_encode_spec(sfs[c as int], header.bits_per_sample, header.blocksize)
                && br_sf.remaining_bits_spec() =~=
                    subframe_bits_spec(sfs[c as int], header.bits_per_sample, header.blocksize)
                    + (subframes_bits_tail_spec(sfs, header.channel_assignment, header.bits_per_sample, header.blocksize, (c + 1) as nat) + tail)
            ) by {};
        }
        let sf = match Subframe::decode(br, header.bits_per_sample, header.blocksize) {
            Ok(v) => v,
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };
        proof! {
            assert forall|pcm: Seq<Seq<i32>>, sfs: Seq<Subframe>, tail: Seq<bool>|
                #[trigger] frame_subframes_match_pcm_spec(*header, pcm, sfs)
                && saved.remaining_bits_spec() =~= #[trigger] (
                    subframes_bits_prefix_spec(sfs, header.channel_assignment, header.bits_per_sample, header.blocksize, sfs.len()) + tail
                )
            implies (
                subframe_reconstructs_i32_spec(sf, pcm[c as int], header.bits_per_sample)
                && br.remaining_bits_spec() =~=
                    subframes_bits_tail_spec(sfs, header.channel_assignment, header.bits_per_sample, header.blocksize, (c + 1) as nat) + tail
            ) by {
                lemma_subframe_reconstructs_i32_equiv(sfs[c as int], sf, pcm[c as int], header.bits_per_sample);
            };
        }
        let pcm_ch = match reconstruct_subframe_i32(&sf, header.bits_per_sample, header.blocksize) {
            Ok(v) => v,
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        };
        chs.push(pcm_ch);
        c += 1;
    }
    proof! {
        assert forall|pcm: Seq<Seq<i32>>, sfs: Seq<Subframe>, tail: Seq<bool>|
            #[trigger] frame_subframes_match_pcm_spec(*header, pcm, sfs)
            && saved.remaining_bits_spec() =~= #[trigger] (
                subframes_bits_prefix_spec(sfs, header.channel_assignment, header.bits_per_sample, header.blocksize, sfs.len()) + tail
            )
        implies (
            decoded_channels_seq_spec(chs) =~= pcm
            && br.remaining_bits_spec() =~= tail
        ) by {
            assert(subframes_bits_tail_spec(sfs, header.channel_assignment, header.bits_per_sample, header.blocksize, num_ch as nat) =~= Seq::empty());
        };
    }
    Ok(chs)
}

verus! {

pub open spec fn stereo_encoded_i32_spec(
    ca: ChannelAssignment,
    pcm0: Seq<i32>,
    pcm1: Seq<i32>,
    ch0: Seq<i32>,
    ch1: Seq<i32>,
) -> bool {
    pcm0.len() == pcm1.len()
        && ch0.len() == pcm0.len()
        && ch1.len() == pcm0.len()
        && forall|i: int| 0 <= i < pcm0.len() ==> (
            ch0[i] as int == stereo_encode_spec(ca, pcm0[i] as int, pcm1[i] as int).0
            && ch1[i] as int == stereo_encode_spec(ca, pcm0[i] as int, pcm1[i] as int).1
        )
}

pub open spec fn stereo_encoded_i64_spec(
    ca: ChannelAssignment,
    pcm0: Seq<i32>,
    pcm1: Seq<i32>,
    ch0: Seq<i64>,
    ch1: Seq<i64>,
) -> bool {
    pcm0.len() == pcm1.len()
        && ch0.len() == pcm0.len()
        && ch1.len() == pcm0.len()
        && forall|i: int| 0 <= i < pcm0.len() ==> (
            ch0[i] as int == stereo_encode_spec(ca, pcm0[i] as int, pcm1[i] as int).0
            && ch1[i] as int == stereo_encode_spec(ca, pcm0[i] as int, pcm1[i] as int).1
        )
}

} // verus!

#[cfg_attr(verus_only, verus_spec(res =>
    requires
        1u32 <= blocksize && blocksize <= MAX_BLOCK_SIZE,
        1u8 <= bps0 && bps0 <= 32u8,
        1u8 <= bps1 && bps1 <= 32u8,
        !matches!(ca, ChannelAssignment::Independent(_)),
    ensures
        forall|pcm0: Seq<i32>, pcm1: Seq<i32>, ch0: Seq<i32>, ch1: Seq<i32>|
            pcm0.len() == blocksize as nat
            && #[trigger] stereo_encoded_i32_spec(ca, pcm0, pcm1, ch0, ch1)
            && #[trigger] subframe_reconstructs_i32_spec(*sf0, ch0, bps0)
            && #[trigger] subframe_reconstructs_i32_spec(*sf1, ch1, bps1)
            ==> (
                res.is_ok()
                && res.unwrap()@.len() == 2
                && res.unwrap()@[0]@ =~= pcm0
                && res.unwrap()@[1]@ =~= pcm1
            ),
))]
#[inline]
fn reconstruct_stereo_pair_i32(
    ca: ChannelAssignment,
    sf0: &Subframe,
    sf1: &Subframe,
    bps0: u8,
    bps1: u8,
    blocksize: u32,
) -> Result<Vec<Vec<i32>>, CoreError> {
    let mut ch0 = reconstruct_subframe_i32(sf0, bps0, blocksize)?;
    let mut ch1 = reconstruct_subframe_i32(sf1, bps1, blocksize)?;
    proof! {
        assert forall|pcm0: Seq<i32>, pcm1: Seq<i32>, c0: Seq<i32>, c1: Seq<i32>|
            pcm0.len() == blocksize as nat
            && #[trigger] stereo_encoded_i32_spec(ca, pcm0, pcm1, c0, c1)
            && #[trigger] subframe_reconstructs_i32_spec(*sf0, c0, bps0)
            && #[trigger] subframe_reconstructs_i32_spec(*sf1, c1, bps1)
        implies forall|i: int| 0 <= i < blocksize as int ==> (
            stereo_decode_spec(ca, ch0@[i] as int, ch1@[i] as int).0 == pcm0[i] as int
            && stereo_decode_spec(ca, ch0@[i] as int, ch1@[i] as int).1 == pcm1[i] as int
        ) by {
            assert forall|i: int| 0 <= i < blocksize as int implies (
                stereo_decode_spec(ca, ch0@[i] as int, ch1@[i] as int).0 == pcm0[i] as int
                && stereo_decode_spec(ca, ch0@[i] as int, ch1@[i] as int).1 == pcm1[i] as int
            ) by {
                lemma_stereo_encode_decode_int(ca, pcm0[i] as int, pcm1[i] as int);
            };
        };
    }
    decode_stereo_i32(ca, ch0.as_mut_slice(), ch1.as_mut_slice())?;
    #[allow(clippy::vec_init_then_push)]
    let res: Vec<Vec<i32>> = {
        let mut v: Vec<Vec<i32>> = Vec::with_capacity(2);
        v.push(ch0);
        v.push(ch1);
        v
    };
    Ok(res)
}

#[cfg_attr(verus_only, verus_spec(res =>
    requires
        1u32 <= blocksize && blocksize <= MAX_BLOCK_SIZE,
        1u8 <= bps0 && bps0 <= 33u8,
        1u8 <= bps1 && bps1 <= 33u8,
        !matches!(ca, ChannelAssignment::Independent(_)),
    ensures
        forall|pcm0: Seq<i32>, pcm1: Seq<i32>, ch0: Seq<i64>, ch1: Seq<i64>|
            pcm0.len() == blocksize as nat
            && #[trigger] stereo_encoded_i64_spec(ca, pcm0, pcm1, ch0, ch1)
            && #[trigger] subframe_reconstructs_i64_spec(*sf0, ch0, bps0)
            && #[trigger] subframe_reconstructs_i64_spec(*sf1, ch1, bps1)
            ==> (
                res.is_ok()
                && res.unwrap()@.len() == 2
                && res.unwrap()@[0]@ =~= pcm0
                && res.unwrap()@[1]@ =~= pcm1
            ),
))]
#[inline]
fn reconstruct_stereo_pair_i64(
    ca: ChannelAssignment,
    sf0: &Subframe,
    sf1: &Subframe,
    bps0: u8,
    bps1: u8,
    blocksize: u32,
) -> Result<Vec<Vec<i32>>, CoreError> {
    let bs = blocksize as usize;
    let mut ch0 = reconstruct_subframe_i64(sf0, bps0, blocksize)?;
    let mut ch1 = reconstruct_subframe_i64(sf1, bps1, blocksize)?;
    proof! {
        assert forall|pcm0: Seq<i32>, pcm1: Seq<i32>, c0: Seq<i64>, c1: Seq<i64>|
            pcm0.len() == blocksize as nat
            && #[trigger] stereo_encoded_i64_spec(ca, pcm0, pcm1, c0, c1)
            && #[trigger] subframe_reconstructs_i64_spec(*sf0, c0, bps0)
            && #[trigger] subframe_reconstructs_i64_spec(*sf1, c1, bps1)
        implies forall|i: int| 0 <= i < blocksize as int ==> (
            stereo_i64_in_range(ch0@[i])
            && stereo_i64_in_range(ch1@[i])
            && stereo_decode_spec(ca, ch0@[i] as int, ch1@[i] as int).0 == pcm0[i] as int
            && stereo_decode_spec(ca, ch0@[i] as int, ch1@[i] as int).1 == pcm1[i] as int
        ) by {
            assert forall|i: int| 0 <= i < blocksize as int implies (
                stereo_i64_in_range(ch0@[i])
                && stereo_i64_in_range(ch1@[i])
                && stereo_decode_spec(ca, ch0@[i] as int, ch1@[i] as int).0 == pcm0[i] as int
                && stereo_decode_spec(ca, ch0@[i] as int, ch1@[i] as int).1 == pcm1[i] as int
            ) by {
                lemma_stereo_encode_decode_int(ca, pcm0[i] as int, pcm1[i] as int);
            };
        };
    }
    decode_stereo_i64(ca, ch0.as_mut_slice(), ch1.as_mut_slice())?;
    if ch0.len() != bs || ch1.len() != bs {
        return Err(CoreError::OutOfBounds);
    }
    let ch0_s = ch0.as_slice();
    let ch1_s = ch1.as_slice();
    let mut out0 = Vec::with_capacity(bs);
    let mut out1 = Vec::with_capacity(bs);
    let mut i: usize = 0;
    #[cfg_attr(verus_only, verus_spec(
        invariant
            0 <= i <= bs,
            bs == blocksize as usize,
            ch0_s@ =~= ch0@,
            ch1_s@ =~= ch1@,
            ch0@.len() == bs,
            ch1@.len() == bs,
            out0@.len() == i,
            out1@.len() == i,
            forall|k: int| 0 <= k < i ==> (out0@[k] as i64 == ch0@[k] && out1@[k] as i64 == ch1@[k]),
            forall|pcm0: Seq<i32>, pcm1: Seq<i32>, c0: Seq<i64>, c1: Seq<i64>|
                pcm0.len() == blocksize as nat
                && #[trigger] stereo_encoded_i64_spec(ca, pcm0, pcm1, c0, c1)
                && #[trigger] subframe_reconstructs_i64_spec(*sf0, c0, bps0)
                && #[trigger] subframe_reconstructs_i64_spec(*sf1, c1, bps1)
                ==> forall|k: int| 0 <= k < bs ==> (
                    ch0@[k] == pcm0[k] as i64 && ch1@[k] == pcm1[k] as i64
                ),
        decreases bs - i,
    ))]
    while i < bs {
        let a = ch0_s[i];
        let b = ch1_s[i];
        if a < i32::MIN as i64
            || a > i32::MAX as i64
            || b < i32::MIN as i64
            || b > i32::MAX as i64
        {
            return Err(CoreError::Overflow);
        }
        out0.push(a as i32);
        out1.push(b as i32);
        i += 1;
    }
    proof! {
        assert forall|pcm0: Seq<i32>, pcm1: Seq<i32>, c0: Seq<i64>, c1: Seq<i64>|
            pcm0.len() == blocksize as nat
            && #[trigger] stereo_encoded_i64_spec(ca, pcm0, pcm1, c0, c1)
            && #[trigger] subframe_reconstructs_i64_spec(*sf0, c0, bps0)
            && #[trigger] subframe_reconstructs_i64_spec(*sf1, c1, bps1)
        implies (out0@ =~= pcm0 && out1@ =~= pcm1) by {
            assert forall|k: int| 0 <= k < bs implies (out0@[k] == pcm0[k] && out1@[k] == pcm1[k]) by {
                assert(out0@[k] as i64 == ch0@[k] && ch0@[k] == pcm0[k] as i64);
                assert(out1@[k] as i64 == ch1@[k] && ch1@[k] == pcm1[k] as i64);
            };
        };
    }
    #[allow(clippy::vec_init_then_push)]
    let res: Vec<Vec<i32>> = {
        let mut v: Vec<Vec<i32>> = Vec::with_capacity(2);
        v.push(out0);
        v.push(out1);
        v
    };
    Ok(res)
}

#[cfg_attr(verus_only, verifier::rlimit(35))]
#[cfg_attr(verus_only, verus_spec(res =>
    requires
        old(br).wf(),
        4u8 <= header.bits_per_sample && header.bits_per_sample <= MAX_BITS_PER_SAMPLE,
        1u32 <= header.blocksize && header.blocksize <= MAX_BLOCK_SIZE,
        header.channels == 2u8,
        header.channel_assignment.channels_spec() == 2u8,
        !matches!(header.channel_assignment, ChannelAssignment::Independent(_)),
    ensures
        final(br).wf(),
        final(br).data_spec() =~= old(br).data_spec(),
        res.is_err() ==> *final(br) == *old(br),
        forall|pcm: Seq<Seq<i32>>, sfs: Seq<Subframe>, tail: Seq<bool>|
            #[trigger] frame_subframes_match_pcm_spec(*header, pcm, sfs)
            && old(br).remaining_bits_spec() =~= #[trigger] (
                subframes_bits_prefix_spec(sfs, header.channel_assignment, header.bits_per_sample, header.blocksize, sfs.len()) + tail
            )
            ==> (
                res.is_ok()
                && decoded_channels_seq_spec(res.unwrap()) =~= pcm
                && final(br).remaining_bits_spec() =~= tail
            ),
))]
#[inline]
fn decode_frame_stereo_channels(
    br: &mut BitReader<'_>,
    header: &FrameHeader,
) -> Result<Vec<Vec<i32>>, CoreError> {
    let saved = *br;
    let ca = header.channel_assignment;
    let bps0 = ca.subframe_bps(header.bits_per_sample, 0);
    let bps1 = ca.subframe_bps(header.bits_per_sample, 1);
    proof! {
        assert forall|pcm: Seq<Seq<i32>>, sfs: Seq<Subframe>, tail: Seq<bool>|
            #[trigger] frame_subframes_match_pcm_spec(*header, pcm, sfs)
            && saved.remaining_bits_spec() =~= #[trigger] (
                subframes_bits_prefix_spec(sfs, header.channel_assignment, header.bits_per_sample, header.blocksize, sfs.len()) + tail
            )
        implies (
            subframe_valid_encode_spec(sfs[0], bps0, header.blocksize)
            && subframe_valid_encode_spec(sfs[1], bps1, header.blocksize)
            && saved.remaining_bits_spec() =~=
                subframe_bits_spec(sfs[0], bps0, header.blocksize)
                + (subframe_bits_spec(sfs[1], bps1, header.blocksize) + tail)
        ) by {
            assert(sfs =~= seq![sfs[0], sfs[1]]);
            lemma_subframes_bits_prefix_pair(sfs[0], sfs[1], ca, header.bits_per_sample, header.blocksize);
        };
    }
    let sf0 = match Subframe::decode(br, bps0, header.blocksize) {
        Ok(v) => v,
        Err(e) => {
            *br = saved;
            return Err(e);
        }
    };
    let sf1 = match Subframe::decode(br, bps1, header.blocksize) {
        Ok(v) => v,
        Err(e) => {
            *br = saved;
            return Err(e);
        }
    };
    let out_res = if header.bits_per_sample <= 31 {
        proof! {
            assert forall|pcm: Seq<Seq<i32>>, sfs: Seq<Subframe>, tail: Seq<bool>|
                #[trigger] frame_subframes_match_pcm_spec(*header, pcm, sfs)
                && saved.remaining_bits_spec() =~= #[trigger] (
                    subframes_bits_prefix_spec(sfs, header.channel_assignment, header.bits_per_sample, header.blocksize, sfs.len()) + tail
                )
            implies exists|ch0: Seq<i32>, ch1: Seq<i32>|
                stereo_encoded_i32_spec(ca, pcm[0], pcm[1], ch0, ch1)
                && subframe_reconstructs_i32_spec(sf0, ch0, bps0)
                && subframe_reconstructs_i32_spec(sf1, ch1, bps1)
            by {
                let (ch0, ch1) = choose|ch0: Seq<i32>, ch1: Seq<i32>|
                    ch0.len() == header.blocksize as nat
                    && ch1.len() == header.blocksize as nat
                    && (forall|i: int| 0 <= i < header.blocksize as int ==> (
                        ch0[i] as int == stereo_encode_spec(ca, pcm[0][i] as int, pcm[1][i] as int).0
                        && ch1[i] as int == stereo_encode_spec(ca, pcm[0][i] as int, pcm[1][i] as int).1
                    ))
                    && subframe_reconstructs_i32_spec(sfs[0], ch0, bps0)
                    && subframe_reconstructs_i32_spec(sfs[1], ch1, bps1);
                lemma_subframe_reconstructs_i32_equiv(sfs[0], sf0, ch0, bps0);
                lemma_subframe_reconstructs_i32_equiv(sfs[1], sf1, ch1, bps1);
                assert(stereo_encoded_i32_spec(ca, pcm[0], pcm[1], ch0, ch1));
            };
        }
        reconstruct_stereo_pair_i32(ca, &sf0, &sf1, bps0, bps1, header.blocksize)
    } else {
        proof! {
            assert forall|pcm: Seq<Seq<i32>>, sfs: Seq<Subframe>, tail: Seq<bool>|
                #[trigger] frame_subframes_match_pcm_spec(*header, pcm, sfs)
                && saved.remaining_bits_spec() =~= #[trigger] (
                    subframes_bits_prefix_spec(sfs, header.channel_assignment, header.bits_per_sample, header.blocksize, sfs.len()) + tail
                )
            implies exists|ch0: Seq<i64>, ch1: Seq<i64>|
                stereo_encoded_i64_spec(ca, pcm[0], pcm[1], ch0, ch1)
                && subframe_reconstructs_i64_spec(sf0, ch0, bps0)
                && subframe_reconstructs_i64_spec(sf1, ch1, bps1)
            by {
                let (ch0, ch1) = choose|ch0: Seq<i64>, ch1: Seq<i64>|
                    ch0.len() == header.blocksize as nat
                    && ch1.len() == header.blocksize as nat
                    && (forall|i: int| 0 <= i < header.blocksize as int ==> (
                        ch0[i] as int == stereo_encode_spec(ca, pcm[0][i] as int, pcm[1][i] as int).0
                        && ch1[i] as int == stereo_encode_spec(ca, pcm[0][i] as int, pcm[1][i] as int).1
                    ))
                    && subframe_reconstructs_i64_spec(sfs[0], ch0, bps0)
                    && subframe_reconstructs_i64_spec(sfs[1], ch1, bps1);
                lemma_subframe_reconstructs_i64_equiv(sfs[0], sf0, ch0, bps0);
                lemma_subframe_reconstructs_i64_equiv(sfs[1], sf1, ch1, bps1);
                assert(stereo_encoded_i64_spec(ca, pcm[0], pcm[1], ch0, ch1));
            };
        }
        reconstruct_stereo_pair_i64(ca, &sf0, &sf1, bps0, bps1, header.blocksize)
    };
    match out_res {
        Ok(v) => {
            proof! {
                assert forall|pcm: Seq<Seq<i32>>, sfs: Seq<Subframe>, tail: Seq<bool>|
                    #[trigger] frame_subframes_match_pcm_spec(*header, pcm, sfs)
                    && saved.remaining_bits_spec() =~= #[trigger] (
                        subframes_bits_prefix_spec(sfs, header.channel_assignment, header.bits_per_sample, header.blocksize, sfs.len()) + tail
                    )
                implies decoded_channels_seq_spec(v) =~= pcm by {
                    assert(v@.len() == 2 && pcm.len() == 2);
                    assert(decoded_channels_seq_spec(v)[0] =~= pcm[0]);
                    assert(decoded_channels_seq_spec(v)[1] =~= pcm[1]);
                };
            }
            Ok(v)
        }
        Err(e) => {
            *br = saved;
            Err(e)
        }
    }
}

/// Decodes and CRC-8 / CRC-16 verifies a complete FLAC frame from `br`, reconstructing exact
/// per-channel PCM samples (reversing wasted bits, FIXED/LPC predictors, and stereo decorrelation).
/// Atomic on error (`*final(br) == *old(br)`).
#[cfg_attr(verus_only, verifier::rlimit(45))]
#[cfg_attr(verus_only, verus_spec(res =>
    requires
        old(br).wf(),
    ensures
        final(br).wf(),
        final(br).data_spec() =~= old(br).data_spec(),
        res.is_err() ==> *final(br) == *old(br),
        forall|h: FrameHeader, pcm: Seq<Seq<i32>>, sfs: Seq<Subframe>, pad: nat, pre_crc: Seq<u8>, suffix: Seq<bool>|
            old(br).is_aligned_spec()
            && frame_header_decode_compat_spec(h, stream_info_opt_spec(stream_info))
            && #[trigger] frame_subframes_match_pcm_spec(h, pcm, sfs)
            && pad < 8
            && old(br).byte_pos_spec() <= pre_crc.len()
            && pre_crc.len() <= old(br).data_spec().len()
            && old(br).data_spec().subrange(0, pre_crc.len() as int) =~= pre_crc
            && (old(br).bit_pos_spec()
                + bytes_to_bits(frame_header_bytes_spec(h)).len()
                + subframes_bits_prefix_spec(sfs, h.channel_assignment, h.bits_per_sample, h.blocksize, sfs.len()).len()
                + pad) == pre_crc.len() * 8
            && ((old(br).bit_pos_spec()
                + bytes_to_bits(frame_header_bytes_spec(h)).len()
                + subframes_bits_prefix_spec(sfs, h.channel_assignment, h.bits_per_sample, h.blocksize, sfs.len()).len()) % 8 == 0
                ==> pad == 0)
            && old(br).remaining_bits_spec() =~= #[trigger] (
                frame_wire_bits_spec(h, sfs, pad, pre_crc, old(br).byte_pos_spec()) + suffix
            )
            ==> ({
                let exp_hdr = FrameHeader {
                    crc: crc8_seq_spec(0u8, frame_header_body_bytes_spec(h)),
                    ..h
                };
                let exp_crc16 = crc16_seq_spec(0u16, pre_crc.subrange(old(br).byte_pos_spec() as int, pre_crc.len() as int));
                res.is_ok()
                && res.unwrap().header == exp_hdr
                && res.unwrap().footer == (FrameFooter { crc: exp_crc16 })
                && decoded_channels_seq_spec(res.unwrap().channels) =~= pcm
                && final(br).is_aligned_spec()
                && final(br).remaining_bits_spec() =~= suffix
            }),
))]
pub fn decode_frame(
    br: &mut BitReader<'_>,
    stream_info: Option<&StreamInfo>,
) -> Result<DecodedFrame, CoreError> {
    if !br.is_byte_aligned() {
        return Err(CoreError::InvalidFormat("decode_frame reader not byte-aligned"));
    }
    let saved = *br;
    let frame_start_byte = br.byte_position();
    proof! {
        lemma_bitreader_wf_facts(saved);
        assert forall|h: FrameHeader, pcm: Seq<Seq<i32>>, sfs: Seq<Subframe>, pad: nat, pre_crc: Seq<u8>, suffix: Seq<bool>|
            saved.is_aligned_spec()
            && frame_header_decode_compat_spec(h, stream_info_opt_spec(stream_info))
            && #[trigger] frame_subframes_match_pcm_spec(h, pcm, sfs)
            && pad < 8
            && saved.byte_pos_spec() <= pre_crc.len()
            && pre_crc.len() <= saved.data_spec().len()
            && saved.data_spec().subrange(0, pre_crc.len() as int) =~= pre_crc
            && saved.remaining_bits_spec() =~= #[trigger] (
                frame_wire_bits_spec(h, sfs, pad, pre_crc, saved.byte_pos_spec()) + suffix
            )
        implies (
            saved.remaining_bits_spec() =~=
                bytes_to_bits(frame_header_bytes_spec(h))
                + (subframes_bits_prefix_spec(sfs, h.channel_assignment, h.bits_per_sample, h.blocksize, sfs.len())
                    + (frame_footer_bits_spec(pad, pre_crc, saved.byte_pos_spec()) + suffix))
        ) by {};
    }

    let header = FrameHeader::decode(br, stream_info)?;
    if header.bits_per_sample < MIN_BITS_PER_SAMPLE
        || header.bits_per_sample > MAX_BITS_PER_SAMPLE
        || header.blocksize < 1
        || header.blocksize > MAX_BLOCK_SIZE
        || header.channels < 1
        || header.channels > MAX_CHANNELS
        || header.channel_assignment.channels() != header.channels
    {
        *br = saved;
        return Err(CoreError::BadHeader);
    }

    proof! {
        assert forall|h: FrameHeader, pcm: Seq<Seq<i32>>, sfs: Seq<Subframe>, pad: nat, pre_crc: Seq<u8>, suffix: Seq<bool>|
            saved.is_aligned_spec()
            && frame_header_decode_compat_spec(h, stream_info_opt_spec(stream_info))
            && #[trigger] frame_subframes_match_pcm_spec(h, pcm, sfs)
            && pad < 8
            && saved.byte_pos_spec() <= pre_crc.len()
            && pre_crc.len() <= saved.data_spec().len()
            && saved.data_spec().subrange(0, pre_crc.len() as int) =~= pre_crc
            && saved.remaining_bits_spec() =~= #[trigger] (
                frame_wire_bits_spec(h, sfs, pad, pre_crc, saved.byte_pos_spec()) + suffix
            )
        implies (
            frame_subframes_match_pcm_spec(header, pcm, sfs)
            && br.remaining_bits_spec() =~=
                subframes_bits_prefix_spec(sfs, header.channel_assignment, header.bits_per_sample, header.blocksize, sfs.len())
                + (frame_footer_bits_spec(pad, pre_crc, saved.byte_pos_spec()) + suffix)
        ) by {};
    }

    let channels = match header.channel_assignment {
        ChannelAssignment::Independent(_) => match decode_frame_independent_channels(br, &header) {
            Ok(v) => v,
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        },
        _ => match decode_frame_stereo_channels(br, &header) {
            Ok(v) => v,
            Err(e) => {
                *br = saved;
                return Err(e);
            }
        },
    };

    proof! {
        lemma_bitreader_wf_facts(*br);
        assert forall|h: FrameHeader, pcm: Seq<Seq<i32>>, sfs: Seq<Subframe>, pad: nat, pre_crc: Seq<u8>, suffix: Seq<bool>|
            saved.is_aligned_spec()
            && frame_header_decode_compat_spec(h, stream_info_opt_spec(stream_info))
            && #[trigger] frame_subframes_match_pcm_spec(h, pcm, sfs)
            && pad < 8
            && saved.byte_pos_spec() <= pre_crc.len()
            && pre_crc.len() <= saved.data_spec().len()
            && saved.data_spec().subrange(0, pre_crc.len() as int) =~= pre_crc
            && (saved.bit_pos_spec()
                + bytes_to_bits(frame_header_bytes_spec(h)).len()
                + subframes_bits_prefix_spec(sfs, h.channel_assignment, h.bits_per_sample, h.blocksize, sfs.len()).len()
                + pad) == pre_crc.len() * 8
            && ((saved.bit_pos_spec()
                + bytes_to_bits(frame_header_bytes_spec(h)).len()
                + subframes_bits_prefix_spec(sfs, h.channel_assignment, h.bits_per_sample, h.blocksize, sfs.len()).len()) % 8 == 0
                ==> pad == 0)
            && saved.remaining_bits_spec() =~= #[trigger] (
                frame_wire_bits_spec(h, sfs, pad, pre_crc, saved.byte_pos_spec()) + suffix
            )
        implies (
            decoded_channels_seq_spec(channels) =~= pcm
            && br.bit_pos_spec() == saved.bit_pos_spec()
                + bytes_to_bits(frame_header_bytes_spec(h)).len()
                + subframes_bits_prefix_spec(sfs, h.channel_assignment, h.bits_per_sample, h.blocksize, sfs.len()).len()
            && br.remaining_bits_spec() =~= frame_footer_bits_spec(pad, pre_crc, frame_start_byte as nat) + suffix
        ) by {
            assert(saved.remaining_bits_spec().len() ==
                bytes_to_bits(frame_header_bytes_spec(h)).len()
                + subframes_bits_prefix_spec(sfs, h.channel_assignment, h.bits_per_sample, h.blocksize, sfs.len()).len()
                + br.remaining_bits_spec().len());
        };
    }

    let footer = match FrameFooter::decode(br, frame_start_byte) {
        Ok(f) => f,
        Err(e) => {
            *br = saved;
            return Err(e);
        }
    };
    Ok(DecodedFrame {
        header,
        channels,
        footer,
    })
}

#[cfg(all(test, not(verus_only)))]
mod tests {
    use super::*;
    use crate::bitstream::{RiceCodingMethod, RicePartitionEncoding};

    #[test]
    fn test_upstream_sample_rates_valid_and_subset() {
        // All 41 golden vectors from `src/test_libFLAC/format.c:35-77`
        let cases: &[(u32, bool, bool)] = &[
            (0, true, true),
            (1, true, true),
            (9, true, true),
            (10, true, true),
            (4_000, true, true),
            (8_000, true, true),
            (11_025, true, true),
            (12_000, true, true),
            (16_000, true, true),
            (22_050, true, true),
            (24_000, true, true),
            (32_000, true, true),
            (32_768, true, true),
            (44_100, true, true),
            (48_000, true, true),
            (65_000, true, true),
            (65_535, true, true),
            (65_536, true, false),
            (65_540, true, true),
            (65_550, true, true),
            (65_555, true, false),
            (66_000, true, true),
            (66_001, true, false),
            (96_000, true, true),
            (100_000, true, true),
            (100_001, true, false),
            (192_000, true, true),
            (500_000, true, true),
            (500_001, true, false),
            (500_010, true, true),
            (655_349, true, false),
            (655_350, true, true),
            (655_351, true, false),
            (655_360, true, false),
            (700_000, true, false),
            (700_010, true, false),
            (705_600, true, false),
            (768_000, true, false),
            (1_000_000, true, false),
            (1_048_575, true, false),
            (1_100_000, false, false),
        ];
        for &(rate, valid, subset) in cases {
            assert_eq!(sample_rate_is_valid(rate), valid, "rate={rate}");
            assert_eq!(sample_rate_is_subset(rate), subset, "subset rate={rate}");
        }
    }

    #[test]
    fn test_upstream_vorbiscomment_validation_vectors() {
        // Exact 9 VCENTRY_NAMES (`test_libFLAC/format.c:82-92`)
        let names: &[(&[u8], bool)] = &[
            (b"", true),
            (b"a", true),
            (b"=", false),
            (b"a=", false),
            (b"\x01", false),
            (b"\x1f", false),
            (b"\x7d", true),
            (b"\x7e", false),
            (b"\xff", false),
        ];
        for &(s, ok) in names {
            assert_eq!(VorbisComment::entry_name_is_legal(s), ok);
        }

        // Exact 26 VCENTRY_VALUES (`test_libFLAC/format.c:98-125`)
        let values: &[(&[u8], bool)] = &[
            (b"", true),
            (b"\x00", true),
            (b"\x01", true),
            (b"\x7f", true),
            (b"\x80", false),
            (b"\x81", false),
            (b"\xc0", false),
            (b"\xe0", false),
            (b"\xf0", false),
            (b"\xc0\x41", false),
            (b"\xc1\x41", false),
            (b"\xc0\x85", false),
            (b"\xc1\x85", false),
            (b"\xc2\x85", true),
            (b"\xe0\x41", false),
            (b"\xe1\x41", false),
            (b"\xe0\x85", false),
            (b"\xe1\x85", false),
            (b"\xe0\x85\x41", false),
            (b"\xe1\x85\x41", false),
            (b"\xe0\x85\x80", false),
            (b"\xe0\x95\x80", false),
            (b"\xe0\xa5\x80", true),
            (b"\xe1\x85\x80", true),
            (b"\xe1\x95\x80", true),
            (b"\xe1\xa5\x80", true),
        ];
        for &(s, ok) in values {
            assert_eq!(VorbisComment::entry_value_is_legal(s), ok);
        }

        // Exact 33 VCENTRIES (`test_libFLAC/format.c:162-196`)
        let entries: &[(&[u8], bool)] = &[
            (b"", false),
            (b"a", false),
            (b"=", true),
            (b"a=", true),
            (b"\x01=", false),
            (b"\x1f=", false),
            (b"\x7d=", true),
            (b"\x7e=", false),
            (b"\xff=", false),
            (b"a=\x01", true),
            (b"a=\x7f", true),
            (b"a=\x80", false),
            (b"a=\x81", false),
            (b"a=\xc0", false),
            (b"a=\xe0", false),
            (b"a=\xf0", false),
            (b"a=\xc0\x41", false),
            (b"a=\xc1\x41", false),
            (b"a=\xc0\x85", false),
            (b"a=\xc1\x85", false),
            (b"a=\xc2\x85", true),
            (b"a=\xe0\x41", false),
            (b"a=\xe1\x41", false),
            (b"a=\xe0\x85", false),
            (b"a=\xe1\x85", false),
            (b"a=\xe0\x85\x41", false),
            (b"a=\xe1\x85\x41", false),
            (b"a=\xe0\x85\x80", false),
            (b"a=\xe0\x95\x80", false),
            (b"a=\xe0\xa5\x80", true),
            (b"a=\xe1\x85\x80", true),
            (b"a=\xe1\x95\x80", true),
            (b"a=\xe1\xa5\x80", true),
        ];
        for &(s, ok) in entries {
            assert_eq!(VorbisComment::entry_is_legal(s), ok);
        }
    }

    #[test]
    fn test_seektable_sort_and_is_legal_upstream() {
        // Upstream `test_libFLAC/metadata_object.c:881-910`
        let mk = |s: u64| SeekPoint {
            sample_number: s,
            stream_offset: s.wrapping_mul(10),
            frame_samples: 4096,
        };
        let mut st = SeekTable {
            points: vec![
                mk(0),
                mk(3),
                mk(7),
                SeekPoint::placeholder(),
                SeekPoint::placeholder(),
                mk(0),
                mk(10),
                mk(20),
            ],
        };
        assert!(!st.is_legal());
        let retained = st.sort();
        assert_eq!(retained, 7);
        assert!(st.is_legal());
        let nums: Vec<u64> = st.points.iter().map(|p| p.sample_number).collect();
        assert_eq!(
            nums,
            vec![
                0,
                3,
                7,
                10,
                20,
                SEEKPOINT_PLACEHOLDER,
                SEEKPOINT_PLACEHOLDER,
                SEEKPOINT_PLACEHOLDER
            ]
        );
        // Trailing duplicate converted to canonical placeholder (u64::MAX, 0, 0)
        for p in &st.points[5..] {
            assert_eq!(*p, SeekPoint::placeholder());
        }
    }

    #[test]
    fn test_cuesheet_is_legal_and_cddb_id() {
        // Standard 2-track audio CD: lead-in = 2s (88200 = 150*588), track 1 at 0, track 2 at 180s, lead-out at 360s
        let cs = CueSheet {
            media_catalog_number: [0u8; 128],
            lead_in: 2 * 44_100,
            is_cd: true,
            tracks: vec![
                CueSheetTrack {
                    offset: 0,
                    number: 1,
                    isrc: [0u8; 12],
                    is_audio: true,
                    pre_emphasis: false,
                    indices: vec![CueSheetIndex {
                        offset: 0,
                        number: 1,
                    }],
                },
                CueSheetTrack {
                    offset: 180 * 44_100,
                    number: 2,
                    isrc: [0u8; 12],
                    is_audio: true,
                    pre_emphasis: false,
                    indices: vec![CueSheetIndex {
                        offset: 0,
                        number: 1,
                    }],
                },
                CueSheetTrack {
                    offset: 360 * 44_100,
                    number: 170,
                    isrc: [0u8; 12],
                    is_audio: true,
                    pre_emphasis: false,
                    indices: vec![],
                },
            ],
        };
        assert!(cs.is_legal(true).is_ok());
        // Track 1 start = 2s (digits=2), Track 2 start = 182s (digits=1+8+2=11) -> sum=13 (0x0D)
        // Length = (360 + 2) - 2 = 360s (0x0168), tracks = 2 (0x02) -> 0x0D01_6802
        assert_eq!(cs.cddb_id(), 0x0D01_6802);

        // Round-trip wire encode/decode
        let mut bw = BitWriter::new();
        MetadataBlock::CueSheet(cs.clone()).encode(true, &mut bw).unwrap();
        let bytes = bw.into_bytes();
        let mut br = BitReader::new(&bytes);
        let (decoded, is_last) = MetadataBlock::decode(&mut br).unwrap();
        assert!(is_last);
        assert_eq!(decoded, MetadataBlock::CueSheet(cs));
    }

    #[test]
    fn test_all_metadata_blocks_roundtrip_and_adversarial() {
        // Stream sync
        let mut bw = BitWriter::new();
        write_stream_sync(&mut bw);

        let si = StreamInfo {
            min_blocksize: 4096,
            max_blocksize: 4096,
            min_framesize: 100,
            max_framesize: 12_345,
            sample_rate: 44_100,
            channels: 2,
            bits_per_sample: 16,
            total_samples: 1_000_000,
            md5sum: [0xAB; 16],
        };
        let app = Application {
            id: *b"riff",
            data: vec![1, 2, 3, 4, 5],
        };
        let st = SeekTable {
            points: vec![
                SeekPoint {
                    sample_number: 0,
                    stream_offset: 0,
                    frame_samples: 4096,
                },
                SeekPoint::placeholder(),
            ],
        };
        let vc = VorbisComment {
            vendor_string: FLAC_VENDOR_STRING.as_bytes().to_vec(),
            comments: vec![b"ARTIST=Test".to_vec(), b"TITLE=Song".to_vec()],
        };
        let pic = Picture {
            picture_type: PictureType::FrontCover,
            mime_type: b"image/png".to_vec(),
            description: b"front".to_vec(),
            width: 32,
            height: 32,
            depth: 24,
            colors: 0,
            data: vec![0x89, 0x50, 0x4E, 0x47],
        };
        assert!(pic.is_legal().is_ok());
        let unk = MetadataBlock::Unknown {
            block_type: 99,
            data: vec![9, 8, 7],
        };

        let blocks = [
            MetadataBlock::StreamInfo(si),
            MetadataBlock::Padding(16),
            MetadataBlock::Application(app),
            MetadataBlock::SeekTable(st),
            MetadataBlock::VorbisComment(vc),
            MetadataBlock::Picture(pic),
            unk,
        ];
        for (idx, blk) in blocks.iter().enumerate() {
            blk.encode(idx + 1 == blocks.len(), &mut bw).unwrap();
        }
        let wire = bw.into_bytes();
        let mut br = BitReader::new(&wire);
        read_stream_sync(&mut br).unwrap();
        for (idx, expected) in blocks.iter().enumerate() {
            let (got, last) = MetadataBlock::decode(&mut br).unwrap();
            assert_eq!(last, idx + 1 == blocks.len());
            assert_eq!(&got, expected);
        }

        // Adversarial checks:
        // 1. Metadata type 127 rejected
        let mut br_127 = BitReader::new(&[0xFF, 0x00, 0x00, 0x00]);
        assert_eq!(MetadataBlockHeader::decode(&mut br_127), Err(CoreError::BadMetadata));

        // 2. STREAMINFO total_samples >= 2^36 encodes as 0; decoder skips >34 bytes and rejects <34
        let mut si_big = si;
        si_big.total_samples = 1u64 << 36;
        let mut bw_si = BitWriter::new();
        si_big.encode(&mut bw_si).unwrap();
        bw_si.write_bytes(&[0xDE, 0xAD]); // extra 2 bytes
        let si_bytes = bw_si.into_bytes();
        let mut br_si = BitReader::new(&si_bytes);
        let si_dec = StreamInfo::decode(&mut br_si, 36).unwrap();
        assert_eq!(si_dec.total_samples, 0);
        assert_eq!(br_si.bits_remaining(), 0);
        assert_eq!(StreamInfo::decode(&mut BitReader::new(&si_bytes), 33), Err(CoreError::BadMetadata));

        // 3. APPLICATION length < 4 rejected; SEEKTABLE length % 18 != 0 rejected
        assert_eq!(Application::decode(&mut BitReader::new(&[0; 3]), 3), Err(CoreError::BadMetadata));
        assert_eq!(SeekTable::decode(&mut BitReader::new(&[0; 19]), 19), Err(CoreError::BadMetadata));

        // 4. VORBIS_COMMENT > 100_000 comments rejected
        let mut bw_vc = BitWriter::new();
        bw_vc.write_u32_le(0);
        bw_vc.write_u32_le(100_001);
        let vc_bad = bw_vc.into_bytes();
        assert_eq!(
            VorbisComment::decode(&mut BitReader::new(&vc_bad), 8),
            Err(CoreError::BadMetadata)
        );

        // 5. PICTURE unknown type >= 21 maps to Other(0)
        assert_eq!(PictureType::from_u32_lossy(21), PictureType::Other);
        assert_eq!(PictureType::from_u32_lossy(u32::MAX), PictureType::Other);
    }

    #[test]
    fn test_frame_header_footer_and_subframe_roundtrip_and_rejections() {
        // Sample rate priority: 12340 -> code 14 (10Hz), 12345 -> code 13 (Hz)
        assert_eq!(encode_sample_rate_code(12_340), 14);
        assert_eq!(encode_sample_rate_code(12_345), 13);
        assert_eq!(encode_sample_rate_code(12_000), 12);
        assert_eq!(encode_sample_rate_code(44_100), 9);

        let hdr = FrameHeader {
            blocksize: 4096,
            sample_rate: 44_100,
            channels: 2,
            channel_assignment: ChannelAssignment::MidSide,
            bits_per_sample: 24,
            number: FrameNumber::Frame(42),
            crc: 0,
        };
        assert!(is_subset_frame_header(&hdr));

        let mut bw = BitWriter::new();
        let start = bw.byte_len();
        let crc = hdr.encode(&mut bw).unwrap();
        let sub_const = Subframe {
            data: SubframeData::Constant { value: -12345 },
            wasted_bits: 2,
        };
        let sub_lpc = Subframe {
            data: SubframeData::Lpc {
                order: 2,
                qlp_coeff_precision: 12,
                quantization_level: 10,
                qlp_coeff: vec![1500, -500],
                warmup: vec![10, 20],
                residual: ResidualCoding {
                    info: PartitionedRiceInfo {
                        method: RiceCodingMethod::Rice2,
                        partition_order: 0,
                        partitions: vec![RicePartitionEncoding::Rice(3)],
                    },
                    residuals: vec![0; 4094],
                },
            },
            wasted_bits: 0,
        };
        sub_const.encode(&mut bw, 24, 4096).unwrap();
        sub_lpc.encode(&mut bw, 25, 4096).unwrap();
        let footer = FrameFooter::encode(&mut bw, start).unwrap();

        let wire = bw.into_bytes();
        let mut br = BitReader::new(&wire);
        let dec_hdr = FrameHeader::decode(&mut br, None).unwrap();
        assert_eq!(dec_hdr.crc, crc);
        assert_eq!(dec_hdr.blocksize, 4096);
        assert_eq!(dec_hdr.sample_rate, 44_100);
        assert_eq!(dec_hdr.channel_assignment, ChannelAssignment::MidSide);
        assert_eq!(dec_hdr.bits_per_sample, 24);
        assert_eq!(dec_hdr.number, FrameNumber::Frame(42));

        let dec_c = Subframe::decode(&mut br, 24, 4096).unwrap();
        assert_eq!(dec_c, sub_const);
        let dec_l = Subframe::decode(&mut br, 25, 4096).unwrap();
        assert_eq!(dec_l, sub_lpc);
        let dec_f = FrameFooter::decode(&mut br, 0).unwrap();
        assert_eq!(dec_f, footer);

        // Adversarial FrameHeader rejections:
        // 0xFF in byte 2 rejected immediately
        let mut bad2 = [0xFF, 0xF8, 0xFF, 0x00, 0x00, 0x00];
        assert_eq!(FrameHeader::decode(&mut BitReader::new(&bad2), None), Err(CoreError::BadHeader));
        // Decoded blocksize 65536 (code 7, 16-bit 0xFFFF) rejected
        let bs65536_prefix = [0xFF, 0xF8, 0x79, 0x08, 0x00, 0xFF, 0xFF];
        let mut bs65536 = bs65536_prefix.to_vec();
        bs65536.push(crc8(&bs65536_prefix));
        assert_eq!(
            FrameHeader::decode(&mut BitReader::new(&bs65536), None),
            Err(CoreError::BadHeader)
        );
        // Sample rate code 15 rejected
        bad2[2] = 0x1F;
        assert_eq!(FrameHeader::decode(&mut BitReader::new(&bad2), None), Err(CoreError::BadHeader));
        // CRC-8 mismatch rejected
        let mut bad_crc = wire.clone();
        bad_crc[5] ^= 0x01;
        assert_eq!(
            FrameHeader::decode(&mut BitReader::new(&bad_crc), None),
            Err(CoreError::CrcMismatch)
        );

        // 33-bit VERBATIM round-trip
        let verb33 = Subframe {
            data: SubframeData::Verbatim {
                samples: VerbatimSamples::I64(vec![-(1i64 << 32), (1i64 << 32) - 1, 0, -1]),
            },
            wasted_bits: 0,
        };
        let mut bw33 = BitWriter::new();
        verb33.encode(&mut bw33, 33, 4).unwrap();
        bw33.flush_zero_pad();
        let v33_bytes = bw33.into_bytes();
        let dec_v33 = Subframe::decode(&mut BitReader::new(&v33_bytes), 33, 4).unwrap();
        assert_eq!(dec_v33, verb33);
    }

    #[test]
    fn test_adversarial_no_oom_prealloc_utf8_oob_and_atomic_streaminfo_encode() {
        // 1. Truncated 4-byte 16MB SeekTable via MetadataBlock::decode -> instant UnexpectedEof + atomic rollback
        let seek_trunc = [0x83u8, 0xFF, 0xFF, 0xF6];
        let mut br = BitReader::new(&seek_trunc);
        assert_eq!(MetadataBlock::decode(&mut br), Err(CoreError::UnexpectedEof));
        assert_eq!(br.bit_position(), 0);

        // 2. Direct SeekTable::decode with u32 length > MAX_METADATA_BLOCK_LENGTH on empty slice -> BadMetadata (no 5.73GB OOM)
        let mut br_empty = BitReader::new(&[]);
        assert_eq!(
            SeekTable::decode(&mut br_empty, 0xFFFF_FFF6),
            Err(CoreError::BadMetadata)
        );
        assert_eq!(br_empty.bit_position(), 0);

        // 3. 12-byte VorbisComment declaring num_comments=100_000 with rem=0 -> BadMetadata (no 2.4MB alloc) + rollback
        let vc_bomb = [0x84u8, 0x00, 0x00, 0x08, 0, 0, 0, 0, 0xA0, 0x86, 0x01, 0x00];
        let mut br_vc = BitReader::new(&vc_bomb);
        assert_eq!(MetadataBlock::decode(&mut br_vc), Err(CoreError::BadMetadata));
        assert_eq!(br_vc.bit_position(), 0);

        // 4. Unaligned Application::decode with u32::MAX and MAX_METADATA_BLOCK_LENGTH -> no OOM + rollback
        let tiny = [0u8; 6];
        let mut br_unaligned = BitReader::new(&tiny);
        br_unaligned.read_bits(1).unwrap();
        assert_eq!(
            Application::decode(&mut br_unaligned, u32::MAX),
            Err(CoreError::BadMetadata)
        );
        assert_eq!(br_unaligned.bit_position(), 1);
        assert_eq!(
            Application::decode(&mut br_unaligned, MAX_METADATA_BLOCK_LENGTH),
            Err(CoreError::UnexpectedEof)
        );
        assert_eq!(br_unaligned.bit_position(), 1);

        // 5. Truncated Subframe::decode (Verbatim 33b, Fixed 65535, Lpc 65535) -> instant UnexpectedEof + rollback
        let mut br_verb = BitReader::new(&[0x02u8, 0x00]);
        assert_eq!(Subframe::decode(&mut br_verb, 33, 65535), Err(CoreError::UnexpectedEof));
        assert_eq!(br_verb.bit_position(), 0);

        let mut br_fixed = BitReader::new(&[0x10u8]);
        assert_eq!(Subframe::decode(&mut br_fixed, 16, 65535), Err(CoreError::UnexpectedEof));
        assert_eq!(br_fixed.bit_position(), 0);

        let mut br_lpc = BitReader::new(&[0x40u8, 0x00]);
        assert_eq!(Subframe::decode(&mut br_lpc, 16, 65535), Err(CoreError::UnexpectedEof));
        assert_eq!(br_lpc.bit_position(), 0);

        // 6. utf8_char_len OOB safety (no panic on pos >= bytes.len())
        assert_eq!(utf8_char_len(b"", 0), 0);
        assert_eq!(utf8_char_len(b"abc", 3), 0);
        assert_eq!(utf8_char_len(b"abc", 100), 0);
        assert_eq!(utf8_char_len(b"abc", 0), 1);

        // 7. MetadataBlock::StreamInfo(bad).encode leaves BitWriter completely untouched
        let bad_si = StreamInfo {
            min_blocksize: 4096,
            max_blocksize: 4096,
            min_framesize: 0,
            max_framesize: 0,
            sample_rate: 44_100,
            channels: 0, // invalid!
            bits_per_sample: 16,
            total_samples: 0,
            md5sum: [0u8; 16],
        };
        let mut bw = BitWriter::new();
        assert_eq!(
            MetadataBlock::StreamInfo(bad_si).encode(true, &mut bw),
            Err(CoreError::BadMetadata)
        );
        assert_eq!(bw.bit_len(), 0);
        assert_eq!(bw.byte_len(), 0);
    }
}

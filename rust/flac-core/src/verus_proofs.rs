//! End-to-End Cross-Module Verus Composition Theorems (`verus_proofs.rs`).
//!
//! Single-source-of-truth (0-gap): every theorem below calls the REAL production
//! `flac_core` functions directly — zero duplicated proof models, zero raw memory
//! operations, zero external bodies, and zero unproven proof obligations.
//!
//! Composes:
//!   - `bitstream` (`BitWriter`, `BitReader`, UTF-8 coded numbers, Rice/Rice2 + escape partitions)
//!   - `channels` (`ChannelAssignment`, stereo decorrelation `i32`/`i64`, wasted-bits shift/unshift)
//!   - `predictors` (`fixed_*`, `lpc_*`, AVX2 `Vec8I32` SIMD residual kernel)
//!   - `checksum` (`crc8`, `crc16`, `Md5Hasher`)
//!   - `format` (`FrameHeader`, `SubframeHeader`, `Subframe`, `FrameFooter`,
//!     `build_subframe_{i32,i64}`, `reconstruct_subframe_{i32,i64}`, `encode_frame`, `decode_frame`)

#![cfg(verus_only)]

use alloc::vec;
use alloc::vec::Vec;

use crate::CoreError;
use crate::bitmath::pow2;
use crate::bitstream::{
    BitReader, BitWriter, PartitionedRiceInfo, RiceCodingMethod, RicePartitionEncoding,
    bytes_to_bits, lemma_bitreader_wf_facts, lemma_bitwriter_wf_facts, signed_i32_fits,
    signed_i64_fits,
};
use crate::channels::{ChannelAssignment, has_wasted_bits_i32, has_wasted_bits_i64};
use crate::checksum::{Md5Hasher, crc8_seq_spec, crc16_seq_spec};
use crate::format::{
    DecodedFrame, FrameFooter, FrameHeader, FrameNumber, MAX_BITS_PER_SAMPLE, MAX_BLOCK_SIZE,
    MAX_CHANNELS, MAX_LPC_ORDER, MIN_BITS_PER_SAMPLE, StreamInfo, Subframe, SubframePlan,
    build_subframe_i32, build_subframe_i64, decode_frame, decoded_channels_seq_spec, encode_frame,
    fixed_residuals_i32_spec, frame_encode_valid_spec, frame_header_body_bytes_spec,
    frame_header_bytes_spec, frame_header_decode_compat_spec, frame_subframes_match_pcm_spec,
    frame_wire_bits_spec, is_subset_frame_header_spec, lemma_subframe_reconstructs_i32_equiv,
    lemma_subframe_reconstructs_i64_equiv, lemma_subset_frame_header_soundness,
    lpc_residuals_i32_spec, pcm_slices_seq_spec, reconstruct_subframe_i32,
    reconstruct_subframe_i64, shifted_i32_seq_spec, shifted_i64_seq_spec, stereo_ch0_i32_spec,
    stereo_ch0_i64_spec, stereo_ch1_i32_spec, stereo_ch1_i64_spec, stream_info_opt_spec,
    subframe_bits_spec, subframe_plan_valid_i32_spec, subframe_plan_valid_i64_spec,
    subframes_bits_prefix_spec,
};
use crate::predictors::{
    MAX_LPC_SHIFT, QLP_COEFF_MAX, QLP_COEFF_MIN, lemma_lpc_paths_bit_exact_equiv,
    lpc_compute_residual_i32, lpc_compute_residual_simd, lpc_compute_residual_wide, lpc_dot_spec,
    lpc_pred_spec, seq_i32_to_int,
};
use vstd::prelude::*;

verus! {

/// Theorem 1: End-to-end `FrameHeader::encode` -> `FrameHeader::decode` round-trip
/// with exact CRC-8 verification and exact bitstream exhaustion.
pub fn theorem_frame_header_roundtrip(
    header: &FrameHeader,
    stream_info: Option<&StreamInfo>,
) -> (decoded: FrameHeader)
    requires
        frame_header_decode_compat_spec(*header, stream_info_opt_spec(stream_info)),
    ensures
        decoded == (FrameHeader {
            crc: crc8_seq_spec(0u8, frame_header_body_bytes_spec(*header)),
            ..*header
        }),
{
    let mut bw = BitWriter::new();
    let crc_res = header.encode(&mut bw);
    assert(crc_res.is_ok());
    proof {
        lemma_bitwriter_wf_facts(bw);
    }
    let bytes = bw.as_bytes();
    let mut br = BitReader::new(bytes);
    proof {
        lemma_bitreader_wf_facts(br);
        assert(br.remaining_bits_spec() =~= bytes_to_bits(frame_header_bytes_spec(*header)) + Seq::<bool>::empty());
    }
    let dec_res = FrameHeader::decode(&mut br, stream_info);
    assert(dec_res.is_ok());
    assert(br.remaining_bits_spec().len() == 0);
    dec_res.unwrap()
}

/// Theorem 2: End-to-end `i32` subframe pipeline (`bps` in `1..=32`):
/// `build_subframe_i32` (Constant / Verbatim / Fixed 0..=4 / LPC 1..=32 AVX2 SIMD + wasted bits)
/// -> `Subframe::encode` -> `BitReader` -> `Subframe::decode` -> `reconstruct_subframe_i32`
/// unconditionally succeeds for any valid plan and recovers the exact input PCM slice bit-for-bit.
pub fn theorem_subframe_roundtrip_i32(
    samples: &[i32],
    bps: u8,
    plan: &SubframePlan,
) -> (res: Result<Vec<i32>, CoreError>)
    ensures
        res.is_ok() ==> res.unwrap()@ =~= samples@,
        subframe_plan_valid_i32_spec(samples@, bps, *plan) ==> res.is_ok(),
{
    let sf = build_subframe_i32(samples, bps, plan)?;
    let bs = samples.len() as u32;
    let mut bw = BitWriter::new();
    sf.encode(&mut bw, bps, bs)?;
    let ghost pad: nat = bw.pad_bits_spec();
    bw.flush_zero_pad();
    proof {
        lemma_bitwriter_wf_facts(bw);
    }
    let bytes = bw.as_bytes();
    let mut br = BitReader::new(bytes);
    proof {
        lemma_bitreader_wf_facts(br);
        assert(br.remaining_bits_spec() =~= subframe_bits_spec(sf, bps, bs) + Seq::new(pad, |_i: int| false));
    }
    let dec_sf_res = Subframe::decode(&mut br, bps, bs);
    assert(dec_sf_res.is_ok());
    let dec_sf = dec_sf_res.unwrap();
    proof {
        lemma_subframe_reconstructs_i32_equiv(sf, dec_sf, samples@, bps);
    }
    let out_res = reconstruct_subframe_i32(&dec_sf, bps, bs);
    assert(out_res.is_ok());
    let out = out_res.unwrap();
    assert(out@ =~= samples@);
    assert(br.remaining_bits_spec() =~= Seq::new(pad, |_i: int| false));
    Ok(out)
}

/// Theorem 3: End-to-end 33-bit `i64` stereo side subframe pipeline (`bps` in `1..=33`):
/// `build_subframe_i64` -> `Subframe::encode` -> `BitReader` -> `Subframe::decode`
/// -> `reconstruct_subframe_i64` unconditionally succeeds for any valid plan and recovers
/// the exact 33-bit input signal bit-for-bit.
pub fn theorem_subframe_roundtrip_i64(
    samples: &[i64],
    bps: u8,
    plan: &SubframePlan,
) -> (res: Result<Vec<i64>, CoreError>)
    ensures
        res.is_ok() ==> res.unwrap()@ =~= samples@,
        subframe_plan_valid_i64_spec(samples@, bps, *plan) ==> res.is_ok(),
{
    let sf = build_subframe_i64(samples, bps, plan)?;
    let bs = samples.len() as u32;
    let mut bw = BitWriter::new();
    sf.encode(&mut bw, bps, bs)?;
    let ghost pad: nat = bw.pad_bits_spec();
    bw.flush_zero_pad();
    proof {
        lemma_bitwriter_wf_facts(bw);
    }
    let bytes = bw.as_bytes();
    let mut br = BitReader::new(bytes);
    proof {
        lemma_bitreader_wf_facts(br);
        assert(br.remaining_bits_spec() =~= subframe_bits_spec(sf, bps, bs) + Seq::new(pad, |_i: int| false));
    }
    let dec_sf_res = Subframe::decode(&mut br, bps, bs);
    assert(dec_sf_res.is_ok());
    let dec_sf = dec_sf_res.unwrap();
    proof {
        lemma_subframe_reconstructs_i64_equiv(sf, dec_sf, samples@, bps);
    }
    let out_res = reconstruct_subframe_i64(&dec_sf, bps, bs);
    assert(out_res.is_ok());
    let out = out_res.unwrap();
    assert(out@ =~= samples@);
    Ok(out)
}

/// Theorem 4 (End-to-End FLAC Frame Codec Losslessness + Liveness):
/// Calling the real production `encode_frame` followed by `decode_frame` unconditionally
/// succeeds whenever `frame_encode_valid_spec` holds, and recovers:
///   - exact `FrameHeader` + CRC-8,
///   - exact `FrameFooter` + CRC-16,
///   - exact bit-for-bit PCM on every channel (`decoded.channels[c]@ =~= pcm[c]@`),
///   - exact bitstream exhaustion (`remaining_bits == 0`),
/// across ALL channel assignments (`Independent(1..=8)`, `LeftSide`, `RightSide`, `MidSide`),
/// ALL bit depths `4..=32` (including 33-bit stereo side at 32 bps), ALL subframe types
/// (`Constant`, `Verbatim`, `Fixed` 0..=4, `Lpc` 1..=32 via AVX2 `Vec8I32` SIMD), and all wasted bits.
pub fn theorem_frame_encode_decode_roundtrip(
    header: &FrameHeader,
    pcm: &[&[i32]],
    plans: &[SubframePlan],
    stream_info: Option<&StreamInfo>,
) -> (res: Result<(FrameFooter, DecodedFrame), CoreError>)
    requires
        frame_header_decode_compat_spec(*header, stream_info_opt_spec(stream_info)),
    ensures
        res.is_ok() ==> ({
            let (footer, decoded) = res.unwrap();
            MIN_BITS_PER_SAMPLE <= header.bits_per_sample && header.bits_per_sample <= MAX_BITS_PER_SAMPLE
            && (forall|c: int| 0 <= c < pcm@.len() ==> pcm@[c]@.len() == header.blocksize as nat)
            && decoded.header == (FrameHeader {
                crc: crc8_seq_spec(0u8, frame_header_body_bytes_spec(*header)),
                ..*header
            })
            && decoded.footer == footer
            && decoded_channels_seq_spec(decoded.channels) =~= pcm_slices_seq_spec(pcm)
        }),
        frame_encode_valid_spec(*header, pcm_slices_seq_spec(pcm), plans@) ==> res.is_ok(),
{
    let mut bw = BitWriter::new();
    let footer = encode_frame(header, pcm, plans, &mut bw)?;
    proof {
        lemma_bitwriter_wf_facts(bw);
    }
    let wire = bw.as_bytes();
    let mut br = BitReader::new(wire);
    proof {
        lemma_bitreader_wf_facts(br);
        let pre_crc = wire@.subrange(0, (wire@.len() - 2) as int);
        let (sfs, pad) = choose|sfs: Seq<Subframe>, pad: nat|
            pad < 8
            && frame_subframes_match_pcm_spec(*header, pcm_slices_seq_spec(pcm), sfs)
            && (bytes_to_bits(frame_header_bytes_spec(*header)).len()
                + subframes_bits_prefix_spec(
                    sfs,
                    header.channel_assignment,
                    header.bits_per_sample,
                    header.blocksize,
                    sfs.len(),
                ).len()
                + pad) == pre_crc.len() * 8
            && ((bytes_to_bits(frame_header_bytes_spec(*header)).len()
                + subframes_bits_prefix_spec(
                    sfs,
                    header.channel_assignment,
                    header.bits_per_sample,
                    header.blocksize,
                    sfs.len(),
                ).len()) % 8 == 0 ==> pad == 0)
            && bytes_to_bits(wire@) =~= frame_wire_bits_spec(*header, sfs, pad, pre_crc, 0nat);
        assert(br.data_spec().subrange(0, pre_crc.len() as int) =~= pre_crc);
        assert(br.remaining_bits_spec() =~= frame_wire_bits_spec(*header, sfs, pad, pre_crc, 0nat) + Seq::<bool>::empty());
        assert forall|c: int| 0 <= c < pcm@.len() implies pcm@[c]@.len() == header.blocksize as nat by {
            assert(pcm_slices_seq_spec(pcm)[c] =~= pcm@[c]@);
        };
    }
    let dec_res = decode_frame(&mut br, stream_info);
    assert(dec_res.is_ok());
    assert(br.is_aligned_spec());
    assert(br.remaining_bits_spec().len() == 0);
    let decoded = dec_res.unwrap();
    Ok((footer, decoded))
}

/// Theorem 5 (General Unconditional End-to-End Frame Round-Trip Liveness):
/// Calls REAL production `encode_frame` -> `decode_frame` and returns `(FrameFooter, DecodedFrame)`
/// unconditionally (no `Result`) for ANY valid `FrameHeader`, PCM channels, and `SubframePlan`s
/// across all 4 channel assignments, all bit depths `4..=32` (incl. 33-bit stereo side `i64`),
/// all 4 subframe types (incl. `Lpc` AVX2 SIMD), all wasted bits, and Rice/Rice2/Escaped coding.
pub fn theorem_frame_roundtrip_live(
    header: &FrameHeader,
    pcm: &[&[i32]],
    plans: &[SubframePlan],
    stream_info: Option<&StreamInfo>,
) -> (out: (FrameFooter, DecodedFrame))
    requires
        frame_header_decode_compat_spec(*header, stream_info_opt_spec(stream_info)),
        frame_encode_valid_spec(*header, pcm_slices_seq_spec(pcm), plans@),
    ensures
        out.1.header == (FrameHeader {
            crc: crc8_seq_spec(0u8, frame_header_body_bytes_spec(*header)),
            ..*header
        }),
        out.1.footer == out.0,
        decoded_channels_seq_spec(out.1.channels) =~= pcm_slices_seq_spec(pcm),
{
    let res = theorem_frame_encode_decode_roundtrip(header, pcm, plans, stream_info);
    assert(res.is_ok());
    res.unwrap()
}

/// Theorem 5b (Mono Verbatim Liveness — Delegates to REAL `encode_frame` via `theorem_frame_roundtrip_live`):
/// Preserved for symbol continuity; routes through the real production `encode_frame` -> `decode_frame`.
pub fn theorem_frame_roundtrip_verbatim_liveness(
    header: &FrameHeader,
    pcm: &[i32],
    stream_info: Option<&StreamInfo>,
) -> (decoded: DecodedFrame)
    requires
        frame_header_decode_compat_spec(*header, stream_info_opt_spec(stream_info)),
        MIN_BITS_PER_SAMPLE <= header.bits_per_sample && header.bits_per_sample <= MAX_BITS_PER_SAMPLE,
        1u32 <= header.blocksize && header.blocksize <= MAX_BLOCK_SIZE,
        header.channels == 1u8,
        header.channel_assignment == ChannelAssignment::Independent(1u8),
        pcm@.len() == header.blocksize as nat,
        forall|i: int| 0 <= i < pcm@.len() ==> signed_i32_fits(pcm@[i], header.bits_per_sample as nat),
    ensures
        decoded.header == (FrameHeader {
            crc: crc8_seq_spec(0u8, frame_header_body_bytes_spec(*header)),
            ..*header
        }),
        decoded.channels@.len() == 1,
        decoded.channels@[0]@ =~= pcm@,
{
    let pcm_arr = [pcm];
    let pcm_s = pcm_arr.as_slice();
    let plans_arr = [SubframePlan::Verbatim { wasted_bits: 0 }];
    let plans_s = plans_arr.as_slice();
    proof {
        let ps = pcm_slices_seq_spec(pcm_s);
        assert(ps.len() == 1 && ps[0] =~= pcm@);
        assert(plans_s@.len() == 1 && plans_s@[0] == SubframePlan::Verbatim { wasted_bits: 0 });
        assert forall|i: int| 0 <= i < ps[0].len() implies has_wasted_bits_i32(ps[0][i], 0u32) by {
            lemma_wasted0_i32(ps[0][i]);
        };
        assert(subframe_plan_valid_i32_spec(ps[0], header.bits_per_sample, plans_s@[0]));
        assert(frame_encode_valid_spec(*header, ps, plans_s@));
    }
    let (_footer, decoded) = theorem_frame_roundtrip_live(
        header,
        pcm_s,
        plans_s,
        stream_info,
    );
    proof {
        assert(decoded_channels_seq_spec(decoded.channels) =~= pcm_slices_seq_spec(pcm_s));
        assert(decoded.channels@.len() == 1);
        assert(decoded.channels@[0]@ =~= pcm@);
    }
    decoded
}

/// Theorem 6 (End-to-End Frame Codec + MD5 Integrity Composition + Liveness):
/// Encoding PCM channels into a FLAC frame via `encode_frame`, decoding via `decode_frame`,
/// and feeding the decoded channels into `Md5Hasher::update_samples` accumulates the EXACT
/// same sign-extended little-endian MD5 byte stream as hashing the original PCM channels directly.
pub fn theorem_frame_md5_composition(
    header: &FrameHeader,
    pcm: &[&[i32]],
    plans: &[SubframePlan],
    stream_info: Option<&StreamInfo>,
) -> (res: Result<(Md5Hasher, Md5Hasher), CoreError>)
    requires
        frame_header_decode_compat_spec(*header, stream_info_opt_spec(stream_info)),
    ensures
        res.is_ok() ==> ({
            let (orig_md5, dec_md5) = res.unwrap();
            orig_md5.well_formed()
            && dec_md5.well_formed()
            && dec_md5.bytes_view() =~= orig_md5.bytes_view()
        }),
        frame_encode_valid_spec(*header, pcm_slices_seq_spec(pcm), plans@) ==> res.is_ok(),
{
    let (_, decoded) = theorem_frame_encode_decode_roundtrip(header, pcm, plans, stream_info)?;
    let bs = header.blocksize as usize;
    let bps = header.bits_per_sample as u32;

    let mut orig_md5 = Md5Hasher::new();
    let r1 = orig_md5.update_samples(pcm, bs, bps);
    assert(r1.is_ok());

    // Build slice view of decoded channels.
    let nch = decoded.channels.len();
    proof {
        let ds = decoded_channels_seq_spec(decoded.channels);
        let ps = pcm_slices_seq_spec(pcm);
        assert(ds.len() == ps.len());
        assert forall|k: int| 0 <= k < nch implies decoded.channels@[k]@ =~= pcm@[k]@ by {
            assert(ds[k] =~= ps[k]);
        };
    }
    let mut dec_slices: Vec<&[i32]> = Vec::with_capacity(nch);
    let mut c: usize = 0;
    while c < nch
        invariant
            0 <= c <= nch,
            nch == decoded.channels@.len(),
            nch == pcm@.len(),
            dec_slices@.len() == c,
            forall|k: int| 0 <= k < nch ==> decoded.channels@[k]@ =~= pcm@[k]@,
            forall|k: int| 0 <= k < c ==> dec_slices@[k]@ =~= pcm@[k]@,
        decreases nch - c,
    {
        dec_slices.push(decoded.channels[c].as_slice());
        c += 1;
    }

    let mut dec_md5 = Md5Hasher::new();
    let r2 = dec_md5.update_samples(dec_slices.as_slice(), bs, bps);
    assert(r2.is_ok());
    proof {
        assert(Seq::new(dec_slices@.len(), |k: int| dec_slices@[k]@)
            =~= Seq::new(pcm@.len(), |k: int| pcm@[k]@));
        assert(dec_md5.bytes_view() =~= orig_md5.bytes_view());
    }
    Ok((orig_md5, dec_md5))
}

/// Corollary 7 (Streamable Subset Self-Contained Round-Trip):
/// Any RFC 9639 Streamable Subset frame header (`is_subset_frame_header_spec`) encodes and
/// decodes losslessly WITHOUT `StreamInfo` (`stream_info = None`), composing
/// `lemma_subset_frame_header_soundness` with `theorem_frame_roundtrip_live`.
pub fn theorem_subset_frame_roundtrip_self_contained(
    header: &FrameHeader,
    pcm: &[&[i32]],
    plans: &[SubframePlan],
) -> (out: (FrameFooter, DecodedFrame))
    requires
        is_subset_frame_header_spec(*header),
        frame_encode_valid_spec(*header, pcm_slices_seq_spec(pcm), plans@),
    ensures
        out.1.header == (FrameHeader {
            crc: crc8_seq_spec(0u8, frame_header_body_bytes_spec(*header)),
            ..*header
        }),
        out.1.footer == out.0,
        decoded_channels_seq_spec(out.1.channels) =~= pcm_slices_seq_spec(pcm),
{
    proof {
        lemma_subset_frame_header_soundness(*header);
    }
    theorem_frame_roundtrip_live(header, pcm, plans, None)
}

/// Corollary 8 (LPC AVX2 `Vec8I32` SIMD vs Scalar `i32` vs Wide `i64` Bit-Exact Equivalence):
/// Executes all three production LPC residual kernels on the same inputs and proves their
/// output vectors are element-for-element bit-exact identical (`simd@ =~= i32@ =~= wide@`).
pub fn theorem_lpc_simd_vs_scalar_bit_exact(
    signal: &[i32],
    coeffs: &[i32],
    shift: u32,
) -> (out: (Vec<i32>, Vec<i32>, Vec<i32>))
    requires
        1 <= coeffs@.len() && coeffs@.len() <= MAX_LPC_ORDER as nat,
        shift <= MAX_LPC_SHIFT,
        signal@.len() >= coeffs@.len(),
        forall|j: int| 0 <= j < coeffs@.len() ==> QLP_COEFF_MIN <= coeffs@[j] && coeffs@[j] <= QLP_COEFF_MAX,
        forall|k: int| 0 <= k < signal@.len() - coeffs@.len() ==> {
            let r = signal@[coeffs@.len() as int + k] as int
                - #[trigger] lpc_pred_spec(seq_i32_to_int(signal@), seq_i32_to_int(coeffs@), coeffs@.len() as int + k, shift as nat);
            (i32::MIN as int) < r && r <= i32::MAX as int
        },
    ensures
        out.0@ =~= out.1@,
        out.0@ =~= out.2@,
{
    let n = signal.len() - coeffs.len();
    let mut r_simd = vec![0i32; n];
    let mut r_i32 = vec![0i32; n];
    let mut r_wide = vec![0i32; n];
    let e1 = lpc_compute_residual_simd(signal, coeffs, shift, r_simd.as_mut_slice());
    let e2 = lpc_compute_residual_i32(signal, coeffs, shift, r_i32.as_mut_slice());
    let e3 = lpc_compute_residual_wide(signal, coeffs, shift, r_wide.as_mut_slice());
    assert(e1.is_ok() && e2.is_ok() && e3.is_ok());
    proof {
        lemma_lpc_paths_bit_exact_equiv(signal@, coeffs@, shift, r_simd@, r_i32@);
        lemma_lpc_paths_bit_exact_equiv(signal@, coeffs@, shift, r_simd@, r_wide@);
    }
    (r_simd, r_i32, r_wide)
}

// =========================================================================
// Concrete Non-Vacuous Proof Witnesses (Proving Real `encode_frame` -> `decode_frame`
// Satisfiability Across All 4 Channel Assignments, All 4 Subframe Types, AVX2 SIMD LPC,
// Wasted Bits, Rice/Rice2/Escaped(0), and 33-Bit Stereo Side `i64`)
// =========================================================================

proof fn lemma_wasted0_i32(v: i32)
    ensures
        has_wasted_bits_i32(v, 0u32),
        (v >> 0u32) == v,
{
    assert(((((v >> 0u32) as u32) << 0u32) as i32) == v && (v >> 0u32) == v) by (bit_vector);
}

proof fn lemma_wasted0_i64(v: i64)
    ensures
        has_wasted_bits_i64(v, 0u32),
        (v >> 0u64) == v,
{
    assert(((((v >> 0u64) as u64) << 0u64) as i64) == v && (v >> 0u64) == v) by (bit_vector);
}

proof fn lemma_even_i32_wasted1(v: i32, half: i32)
    requires
        -1_000_000_000i32 <= half && half <= 1_000_000_000i32,
        v == 2 * half,
    ensures
        has_wasted_bits_i32(v, 1u32),
        (v >> 1u32) == half,
{
    assert(
        -1_000_000_000i32 <= half && half <= 1_000_000_000i32 && v == add(half, half)
        ==> (((((v >> 1u32) as u32) << 1u32) as i32) == v && (v >> 1u32) == half)
    ) by (bit_vector);
}

proof fn lemma_even_i64_wasted1(v: i64, half: i64)
    requires
        -2_000_000_000i64 <= half && half <= 2_000_000_000i64,
        v == 2 * half,
    ensures
        has_wasted_bits_i64(v, 1u32),
        (v >> 1u64) == half,
{
    assert(
        -2_000_000_000i64 <= half && half <= 2_000_000_000i64 && v == add(half, half)
        ==> (((((v >> 1u64) as u64) << 1u64) as i64) == v && (v >> 1u64) == half)
    ) by (bit_vector);
}

/// Concrete Witness 1: `MidSide` 16-bit (`i32` stereo path), ch0 = `Lpc(1)` AVX2 SIMD
/// (`prec=5, shift=0, coeff=[1]`, `Rice(2)`, `wasted=1`), ch1 = `Fixed(1)` (`Rice(2)`, `wasted=1`).
pub fn witness_midside_16bit_lpc_simd_fixed_wasted1() -> (out: (FrameFooter, DecodedFrame))
    ensures
        out.1.channels@.len() == 2,
        out.1.channels@[0]@ =~= seq![4i32, 8i32, 16i32, 20i32],
        out.1.channels@[1]@ =~= seq![0i32, 4i32, 8i32, 12i32],
{
    let hdr = FrameHeader {
        blocksize: 4,
        sample_rate: 44_100,
        channels: 2,
        channel_assignment: ChannelAssignment::MidSide,
        bits_per_sample: 16,
        number: FrameNumber::Frame(0),
        crc: 0,
    };
    let left: [i32; 4] = [4, 8, 16, 20];
    let right: [i32; 4] = [0, 4, 8, 12];
    let pcm: [&[i32]; 2] = [&left, &right];
    let coeffs_vec = vec![1i32];
    let rice0_parts = vec![RicePartitionEncoding::Rice(2)];
    let plans = [
        SubframePlan::Lpc {
            wasted_bits: 1,
            qlp_coeff_precision: 5,
            quantization_level: 0,
            qlp_coeff: coeffs_vec,
            rice: PartitionedRiceInfo {
                method: RiceCodingMethod::Rice,
                partition_order: 0,
                partitions: rice0_parts,
            },
        },
        SubframePlan::Fixed {
            wasted_bits: 1,
            order: 1,
            rice: PartitionedRiceInfo {
                method: RiceCodingMethod::Rice,
                partition_order: 0,
                partitions: vec![RicePartitionEncoding::Rice(2)],
            },
        },
    ];
    let pcm_s = pcm.as_slice();
    let plans_s = plans.as_slice();
    proof {
        reveal_with_fuel(pow2, 1);
        reveal_with_fuel(lpc_dot_spec, 2);
        assert((1i32 << 15u32) == 32768i32 && (1i32 << 16u32) == 65536i32 && (1i32 << 4u32) == 16i32) by (bit_vector);
        let ps = pcm_slices_seq_spec(pcm_s);
        assert(ps.len() == 2);
        assert(ps[0] =~= seq![4i32, 8i32, 16i32, 20i32]);
        assert(ps[1] =~= seq![0i32, 4i32, 8i32, 12i32]);

        let c0 = stereo_ch0_i32_spec(ChannelAssignment::MidSide, ps[0], ps[1]);
        let c1 = stereo_ch1_i32_spec(ChannelAssignment::MidSide, ps[0], ps[1]);
        assert(c0 =~= seq![2i32, 6i32, 12i32, 16i32]);
        assert(c1 =~= seq![4i32, 4i32, 8i32, 8i32]);

        lemma_even_i32_wasted1(2, 1);
        lemma_even_i32_wasted1(6, 3);
        lemma_even_i32_wasted1(12, 6);
        lemma_even_i32_wasted1(16, 8);
        lemma_even_i32_wasted1(4, 2);
        lemma_even_i32_wasted1(8, 4);

        let sh0 = shifted_i32_seq_spec(c0, 1u8);
        let sh1 = shifted_i32_seq_spec(c1, 1u8);
        assert(sh0 =~= seq![1i32, 3i32, 6i32, 8i32]);
        assert(sh1 =~= seq![2i32, 2i32, 4i32, 4i32]);

        let coeffs = seq![1i32];
        assert(signed_i32_fits(1i32, 5nat));
        assert(match plans_s@[0] {
            SubframePlan::Lpc { qlp_coeff, rice, .. } => {
                qlp_coeff@ =~= coeffs && rice.partitions@ =~= seq![RicePartitionEncoding::Rice(2)]
            }
            _ => false,
        });
        assert forall|k: int| 0 <= k < 3 implies {
            let r = sh0[1int + k] as int
                - #[trigger] lpc_pred_spec(seq_i32_to_int(sh0), seq_i32_to_int(coeffs), 1int + k, 0nat);
            (i32::MIN as int) < r && r <= i32::MAX as int
        } by {
            assert(lpc_dot_spec(seq_i32_to_int(sh0), seq_i32_to_int(coeffs), 1int + k, 1nat) == sh0[k] as int);
        };
        assert(lpc_residuals_i32_spec(sh0, coeffs, 0i8).len() == 3);
        assert(fixed_residuals_i32_spec(sh1, 1u8).len() == 3);
        assert(is_subset_frame_header_spec(hdr));
        assert(subframe_plan_valid_i32_spec(c0, 16u8, plans_s@[0]));
        assert(subframe_plan_valid_i32_spec(c1, 17u8, plans_s@[1]));
        assert(frame_encode_valid_spec(hdr, ps, plans_s@));
    }
    let out = theorem_subset_frame_roundtrip_self_contained(&hdr, pcm_s, plans_s);
    proof {
        let ds = decoded_channels_seq_spec(out.1.channels);
        assert(ds =~= pcm_slices_seq_spec(pcm_s));
        assert(out.1.channels@.len() == 2);
        assert(out.1.channels@[0]@ =~= seq![4i32, 8i32, 16i32, 20i32]);
        assert(out.1.channels@[1]@ =~= seq![0i32, 4i32, 8i32, 12i32]);
    }
    out
}

/// Concrete Witness 2: `LeftSide` 32-bit (**33-bit stereo side `i64` path!**):
/// ch0 (`32`-bit) = `Constant { wasted_bits: 1 }`, ch1 (`33`-bit) = `Verbatim { wasted_bits: 0 }`
/// with side samples `4_000_000_000i64` and `3_500_000_000i64` (`> i32::MAX`!).
pub fn witness_leftside_32bit_side33_constant_verbatim_wasted1() -> (out: (FrameFooter, DecodedFrame))
    ensures
        out.1.channels@.len() == 2,
        out.1.channels@[0]@ =~= seq![2_000_000_000i32, 2_000_000_000i32],
        out.1.channels@[1]@ =~= seq![-2_000_000_000i32, -1_500_000_000i32],
{
    let hdr = FrameHeader {
        blocksize: 2,
        sample_rate: 48_000,
        channels: 2,
        channel_assignment: ChannelAssignment::LeftSide,
        bits_per_sample: 32,
        number: FrameNumber::Frame(0),
        crc: 0,
    };
    let left: [i32; 2] = [2_000_000_000, 2_000_000_000];
    let right: [i32; 2] = [-2_000_000_000, -1_500_000_000];
    let pcm: [&[i32]; 2] = [&left, &right];
    let plans = [
        SubframePlan::Constant { wasted_bits: 1 },
        SubframePlan::Verbatim { wasted_bits: 0 },
    ];
    let pcm_s = pcm.as_slice();
    let plans_s = plans.as_slice();
    proof {
        assert((1i64 << 31u64) == 2_147_483_648i64 && (1i64 << 32u64) == 4_294_967_296i64) by (bit_vector);
        let ps = pcm_slices_seq_spec(pcm_s);
        assert(ps.len() == 2);
        assert(ps[0] =~= seq![2_000_000_000i32, 2_000_000_000i32]);
        assert(ps[1] =~= seq![-2_000_000_000i32, -1_500_000_000i32]);

        let c0 = stereo_ch0_i64_spec(ChannelAssignment::LeftSide, ps[0], ps[1]);
        let c1 = stereo_ch1_i64_spec(ChannelAssignment::LeftSide, ps[0], ps[1]);
        assert(c0 =~= seq![2_000_000_000i64, 2_000_000_000i64]);
        assert(c1 =~= seq![4_000_000_000i64, 3_500_000_000i64]);

        lemma_even_i64_wasted1(2_000_000_000i64, 1_000_000_000i64);
        lemma_wasted0_i64(4_000_000_000i64);
        lemma_wasted0_i64(3_500_000_000i64);
        assert(signed_i64_fits(2_000_000_000i64, 32nat));
        assert(signed_i64_fits(4_000_000_000i64, 33nat));
        assert(signed_i64_fits(3_500_000_000i64, 33nat));
        let sh0 = shifted_i64_seq_spec(c0, 1u8);
        assert(sh0 =~= seq![1_000_000_000i64, 1_000_000_000i64]);
        assert(is_subset_frame_header_spec(hdr));
        assert(subframe_plan_valid_i64_spec(c0, 32u8, plans_s@[0]));
        assert(subframe_plan_valid_i64_spec(c1, 33u8, plans_s@[1]));
        assert(frame_encode_valid_spec(hdr, ps, plans_s@));
    }
    let out = theorem_subset_frame_roundtrip_self_contained(&hdr, pcm_s, plans_s);
    proof {
        let ds = decoded_channels_seq_spec(out.1.channels);
        assert(ds =~= pcm_slices_seq_spec(pcm_s));
        assert(out.1.channels@.len() == 2);
        assert(out.1.channels@[0]@ =~= seq![2_000_000_000i32, 2_000_000_000i32]);
        assert(out.1.channels@[1]@ =~= seq![-2_000_000_000i32, -1_500_000_000i32]);
    }
    out
}

/// Concrete Witness 3:
///   - Frame A (`RightSide`, 16-bit): ch0 (`17`-bit side) = `Fixed(1)` + `Rice2(2)` + `wasted_bits = 1`,
///     ch1 (`16`-bit) = `Constant { wasted_bits: 0 }`.
///   - Frame B (`Independent(1)`, 16-bit): ch0 = `Fixed(0)` + `Escaped(0)` + `wasted_bits = 0`
///     (proves all-zero escaped partition satisfiability!).
pub fn witness_rightside_16bit_rice2_and_independent_fixed0_escaped0() -> (out: (DecodedFrame, DecodedFrame))
    ensures
        out.0.channels@.len() == 2,
        out.0.channels@[0]@ =~= seq![10i32, 12i32, 14i32, 16i32],
        out.0.channels@[1]@ =~= seq![10i32, 10i32, 10i32, 10i32],
        out.1.channels@.len() == 1,
        out.1.channels@[0]@ =~= seq![0i32, 0i32, 0i32, 0i32],
{
    let hdr_a = FrameHeader {
        blocksize: 4,
        sample_rate: 44_100,
        channels: 2,
        channel_assignment: ChannelAssignment::RightSide,
        bits_per_sample: 16,
        number: FrameNumber::Frame(0),
        crc: 0,
    };
    let left_a: [i32; 4] = [10, 12, 14, 16];
    let right_a: [i32; 4] = [10, 10, 10, 10];
    let pcm_a: [&[i32]; 2] = [&left_a, &right_a];
    let plans_a = [
        SubframePlan::Fixed {
            wasted_bits: 1,
            order: 1,
            rice: PartitionedRiceInfo {
                method: RiceCodingMethod::Rice2,
                partition_order: 0,
                partitions: vec![RicePartitionEncoding::Rice(2)],
            },
        },
        SubframePlan::Constant { wasted_bits: 0 },
    ];
    let pcm_a_s = pcm_a.as_slice();
    let plans_a_s = plans_a.as_slice();
    proof {
        reveal_with_fuel(pow2, 1);
        assert((1i32 << 15u32) == 32768i32 && (1i32 << 16u32) == 65536i32) by (bit_vector);
        let ps_a = pcm_slices_seq_spec(pcm_a_s);
        assert(ps_a.len() == 2);
        assert(ps_a[0] =~= seq![10i32, 12i32, 14i32, 16i32]);
        assert(ps_a[1] =~= seq![10i32, 10i32, 10i32, 10i32]);
        let c0 = stereo_ch0_i32_spec(ChannelAssignment::RightSide, ps_a[0], ps_a[1]);
        let c1 = stereo_ch1_i32_spec(ChannelAssignment::RightSide, ps_a[0], ps_a[1]);
        assert(c0 =~= seq![0i32, 2i32, 4i32, 6i32]);
        assert(c1 =~= seq![10i32, 10i32, 10i32, 10i32]);
        lemma_even_i32_wasted1(0, 0);
        lemma_even_i32_wasted1(2, 1);
        lemma_even_i32_wasted1(4, 2);
        lemma_even_i32_wasted1(6, 3);
        lemma_wasted0_i32(10);
        let sh0 = shifted_i32_seq_spec(c0, 1u8);
        let sh1 = shifted_i32_seq_spec(c1, 0u8);
        assert(sh0 =~= seq![0i32, 1i32, 2i32, 3i32]);
        assert(sh1 =~= seq![10i32, 10i32, 10i32, 10i32]);
        assert(fixed_residuals_i32_spec(sh0, 1u8).len() == 3);
        assert(is_subset_frame_header_spec(hdr_a));
        assert(subframe_plan_valid_i32_spec(c0, 17u8, plans_a_s@[0]));
        assert(subframe_plan_valid_i32_spec(c1, 16u8, plans_a_s@[1]));
        assert(frame_encode_valid_spec(hdr_a, ps_a, plans_a_s@));
    }
    let (_, dec_a) = theorem_subset_frame_roundtrip_self_contained(&hdr_a, pcm_a_s, plans_a_s);

    let hdr_b = FrameHeader {
        blocksize: 4,
        sample_rate: 44_100,
        channels: 1,
        channel_assignment: ChannelAssignment::Independent(1),
        bits_per_sample: 16,
        number: FrameNumber::Frame(1),
        crc: 0,
    };
    let mono_b: [i32; 4] = [0, 0, 0, 0];
    let pcm_b: [&[i32]; 1] = [&mono_b];
    let pcm_b_s = pcm_b.as_slice();
    let plans_b = [SubframePlan::Fixed {
        wasted_bits: 0,
        order: 0,
        rice: PartitionedRiceInfo {
            method: RiceCodingMethod::Rice,
            partition_order: 0,
            partitions: vec![RicePartitionEncoding::Escaped(0)],
        },
    }];
    let plans_b_s = plans_b.as_slice();
    proof {
        reveal_with_fuel(pow2, 1);
        lemma_wasted0_i32(0);
        let ps_b = pcm_slices_seq_spec(pcm_b_s);
        assert(ps_b.len() == 1 && ps_b[0] =~= seq![0i32, 0i32, 0i32, 0i32]);
        let sh_b = shifted_i32_seq_spec(ps_b[0], 0u8);
        assert(sh_b =~= seq![0i32, 0i32, 0i32, 0i32]);
        let res_b = fixed_residuals_i32_spec(sh_b, 0u8);
        assert forall|k: int| 0 <= k < 4 implies res_b[k] == 0i32 by {};
        assert(res_b.subrange(0int, 4int) =~= res_b);
        assert(is_subset_frame_header_spec(hdr_b));
        assert(subframe_plan_valid_i32_spec(ps_b[0], 16u8, plans_b_s@[0]));
        assert(frame_encode_valid_spec(hdr_b, ps_b, plans_b_s@));
    }
    let (_, dec_b) = theorem_subset_frame_roundtrip_self_contained(&hdr_b, pcm_b_s, plans_b_s);

    proof {
        assert(decoded_channels_seq_spec(dec_a.channels) =~= pcm_slices_seq_spec(pcm_a_s));
        assert(dec_a.channels@.len() == 2);
        assert(dec_a.channels@[0]@ =~= seq![10i32, 12i32, 14i32, 16i32]);
        assert(dec_a.channels@[1]@ =~= seq![10i32, 10i32, 10i32, 10i32]);
        assert(decoded_channels_seq_spec(dec_b.channels) =~= pcm_slices_seq_spec(pcm_b_s));
        assert(dec_b.channels@.len() == 1);
        assert(dec_b.channels@[0]@ =~= seq![0i32, 0i32, 0i32, 0i32]);
    }
    (dec_a, dec_b)
}

} // verus!

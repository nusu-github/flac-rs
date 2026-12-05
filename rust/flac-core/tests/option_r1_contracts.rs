#![forbid(unsafe_code)]

//! Option R1 Contract Witnesses & Locked Golden FNV-1a Regression Suite
//! (`rust/flac-core/tests/option_r1_contracts.rs`).
//!
//! Exercises the verified single-source-of-truth production kernels in `flac_core`
//! under both portable scalar and AVX2+FMA+BMI2 release builds:
//!   - Suite A: Contract #1 (Zero aggressive FP relaxation — signed zeros, NaN, infinities, non-associativity).
//!   - Suite B: Contract #2 (`FP_CONTRACT OFF` & explicit FMA witness for `f32`, `Vec8F32`, and `f64`).
//!   - Suite C: Contract #3 (Strict IEEE-754 binary32/64 precision, RNE tie-to-even, no x87 double rounding).
//!   - Suite D: Contract #4 (Strict subnormals & `MXCSR = 0x0000_1F80` hardware check + `1e-40`/`1e-310` kernels).
//!   - Suite E: Hardcoded locked 64-bit FNV-1a golden digests across CRC, MD5, Rice, FIXED, LPC, stereo,
//!     FP `f32`/`f64` kernels, and wire-encoded FLAC frames (bit-exact across scalar & AVX2+FMA+BMI2).
//!   - Suite F: Exhaustive all 29 bit depths `4..=32`, `Fixed(0)` + `Lpc(shift=0)`, all 7 metadata blocks + `Unknown`,
//!     out-of-range PCM rejection, atomic `BitWriter` rollback on `Err`, and adversarial truncation/OOM/corrupt streams.

use core::hint::black_box;

use flac_core::CoreError;
use flac_core::bitstream::{
    BitReader, BitWriter, PartitionedRiceInfo, RiceCodingMethod, RicePartitionEncoding,
};
use flac_core::channels::{
    ChannelAssignment, decode_stereo_i32, decode_stereo_i64, encode_stereo_i32, encode_stereo_i64,
};
use flac_core::checksum::{Md5Hasher, crc8, crc16, crc16_update, crc16_update_slice};
use flac_core::format::{
    Application, CueSheet, CueSheetIndex, CueSheetTrack, FrameHeader, FrameNumber, MetadataBlock,
    Picture, PictureType, SeekPoint, SeekTable, StreamInfo, Subframe, SubframeData, SubframePlan,
    VerbatimSamples, VorbisComment, build_subframe_i32, build_subframe_i64, decode_frame,
    encode_frame, read_stream_sync, write_stream_sync,
};
use flac_core::fp_kernels::{
    BiquadCoeffsF32, BiquadCoeffsF64, BiquadStateF32, BiquadStateF64, apply_window_f32,
    apply_window_f64, autocorrelate_f32, autocorrelate_f32_to_f64, autocorrelate_f64,
    biquad_filter_f32, biquad_filter_f64, fir_dot_f32, fir_dot_f64, fma_f64, fma_f64_soft,
    iir_df1_step_f64,
};
use flac_core::predictors::{
    fixed_compute_residual_i32, fixed_compute_residual_i64, fixed_compute_residual_wide,
    fixed_restore_signal_i32, fixed_restore_signal_i64, lpc_compute_residual_i32,
    lpc_compute_residual_i64, lpc_compute_residual_simd, lpc_compute_residual_wide,
    lpc_restore_signal_i32,
};
use flac_core::simd_f32::{Vec8F32, fma_f32, fma_f32_soft};

// =========================================================================
// Deterministic FNV-1a 64-bit Hasher & SplitMix64 PRNG (Zero Dependencies)
// =========================================================================

struct Fnv1a64(u64);

impl Fnv1a64 {
    const OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
    const PRIME: u64 = 0x0000_0100_0000_01b3;

    const fn new() -> Self {
        Self(Self::OFFSET)
    }

    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 ^= b as u64;
            self.0 = self.0.wrapping_mul(Self::PRIME);
        }
    }

    fn write_u8(&mut self, v: u8) {
        self.write(&[v]);
    }

    fn write_u16(&mut self, v: u16) {
        self.write(&v.to_le_bytes());
    }

    fn write_i32(&mut self, v: i32) {
        self.write(&v.to_le_bytes());
    }

    fn write_i64(&mut self, v: i64) {
        self.write(&v.to_le_bytes());
    }

    fn write_f32(&mut self, v: f32) {
        self.write(&v.to_bits().to_le_bytes());
    }

    fn write_f64(&mut self, v: f64) {
        self.write(&v.to_bits().to_le_bytes());
    }

    const fn finish(&self) -> u64 {
        self.0
    }
}

struct SplitMix64(u64);

impl SplitMix64 {
    const fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn next_i32_range(&mut self, lo: i32, hi: i32) -> i32 {
        let span = (hi as i64 - lo as i64 + 1) as u64;
        (lo as i64 + (self.next_u64() % span) as i64) as i32
    }

    fn next_f32_unit(&mut self) -> f32 {
        let u = (self.next_u64() >> 40) as u32;
        (u as f32) / (16_777_216.0_f32) * 2.0_f32 - 1.0_f32
    }

    fn next_f64_unit(&mut self) -> f64 {
        let u = self.next_u64() >> 11;
        (u as f64) / (9_007_199_254_740_992.0_f64) * 2.0_f64 - 1.0_f64
    }
}

fn make_rice_info(
    method: RiceCodingMethod,
    partition_order: u8,
    enc: RicePartitionEncoding,
) -> PartitionedRiceInfo {
    let n = 1usize << (partition_order as usize);
    PartitionedRiceInfo {
        method,
        partition_order,
        partitions: vec![enc; n],
    }
}

fn roundtrip_and_check_md5(
    header: &FrameHeader,
    pcm: &[&[i32]],
    plans: &[SubframePlan],
    stream_info: Option<&StreamInfo>,
) {
    let mut bw = BitWriter::new();
    let footer = encode_frame(header, pcm, plans, &mut bw).expect("encode_frame must succeed");
    let wire = bw.as_bytes().to_vec();

    let mut br = BitReader::new(&wire);
    let decoded = decode_frame(&mut br, stream_info).expect("decode_frame must succeed");
    assert_eq!(decoded.header.blocksize, header.blocksize);
    assert_eq!(decoded.header.sample_rate, header.sample_rate);
    assert_eq!(decoded.header.channels, header.channels);
    assert_eq!(decoded.header.channel_assignment, header.channel_assignment);
    assert_eq!(decoded.header.bits_per_sample, header.bits_per_sample);
    assert_eq!(decoded.header.number, header.number);
    assert_eq!(decoded.footer, footer);
    assert_eq!(decoded.channels.len(), pcm.len());
    for (c, orig) in pcm.iter().enumerate() {
        assert_eq!(
            decoded.channels[c].as_slice(),
            *orig,
            "PCM mismatch on channel {c}"
        );
    }
    assert_eq!(br.byte_position(), wire.len(), "expected exact bitstream consumption");
    assert!(br.is_byte_aligned(), "expected byte-aligned reader at end of frame");

    let mut orig_md5 = Md5Hasher::new();
    orig_md5
        .update_samples(pcm, header.blocksize as usize, header.bits_per_sample as u32)
        .expect("orig MD5");
    let dec_slices: Vec<&[i32]> = decoded.channels.iter().map(Vec::as_slice).collect();
    let mut dec_md5 = Md5Hasher::new();
    dec_md5
        .update_samples(&dec_slices, header.blocksize as usize, header.bits_per_sample as u32)
        .expect("decoded MD5");
    assert_eq!(orig_md5.finalize(), dec_md5.finalize());

    let mut bad_crc16 = wire.clone();
    let last = bad_crc16.len() - 1;
    bad_crc16[last] ^= 0x01;
    let mut br_bad16 = BitReader::new(&bad_crc16);
    assert_eq!(
        decode_frame(&mut br_bad16, stream_info),
        Err(CoreError::CrcMismatch)
    );
    assert_eq!(br_bad16.byte_position(), 0);
    assert!(br_bad16.is_byte_aligned());

    let mut bad_hdr = wire;
    bad_hdr[2] ^= 0x01;
    let mut br_bad_hdr = BitReader::new(&bad_hdr);
    assert!(decode_frame(&mut br_bad_hdr, stream_info).is_err());
    assert_eq!(br_bad_hdr.byte_position(), 0);
    assert!(br_bad_hdr.is_byte_aligned());
}

// =========================================================================
// Suite A — Contract #1: Strict IEEE-754 Semantics (No Algebraic Reassociation)
// =========================================================================

#[test]
fn test_contract1_zero_fast_math() {
    // 1. Signed zeros (-0.0 vs +0.0) in f32 and f64
    assert_eq!((black_box(-0.0_f32) + black_box(-0.0_f32)).to_bits(), 0x8000_0000);
    assert_eq!((black_box(-0.0_f32) + black_box(0.0_f32)).to_bits(), 0x0000_0000);
    assert_eq!((black_box(-1.0_f32) * black_box(0.0_f32)).to_bits(), 0x8000_0000);
    assert_eq!((-black_box(0.0_f32)).to_bits(), 0x8000_0000);

    assert_eq!(
        (black_box(-0.0_f64) + black_box(-0.0_f64)).to_bits(),
        0x8000_0000_0000_0000
    );
    assert_eq!(
        (black_box(-0.0_f64) + black_box(0.0_f64)).to_bits(),
        0x0000_0000_0000_0000
    );
    assert_eq!(
        (black_box(-1.0_f64) * black_box(0.0_f64)).to_bits(),
        0x8000_0000_0000_0000
    );
    assert_eq!((-black_box(0.0_f64)).to_bits(), 0x8000_0000_0000_0000);

    let vneg = Vec8F32::splat(black_box(0.0_f32)).neg();
    let mut neg_lanes = [0.0_f32; 8];
    Vec8F32::store_array(&mut neg_lanes, vneg);
    for lane in neg_lanes {
        assert_eq!(lane.to_bits(), 0x8000_0000);
    }
    let mut win_out = [0.0_f32; 8];
    apply_window_f32(&[0.0_f32; 8], &[-1.0_f32; 8], &mut win_out).unwrap();
    for lane in win_out {
        assert_eq!(lane.to_bits(), 0x8000_0000);
    }

    // 2. NaN propagation & non-reflexivity
    let nan32 = black_box(f32::NAN);
    assert!((nan32 + black_box(1.0_f32)).is_nan());
    assert!((nan32 * black_box(0.0_f32)).is_nan());
    assert_ne!(nan32, nan32);
    assert!(fma_f32(nan32, black_box(0.0_f32), black_box(1.0_f32)).is_nan());
    assert!(fma_f32(black_box(0.0_f32), black_box(f32::INFINITY), black_box(1.0_f32)).is_nan());

    let nan64 = black_box(f64::NAN);
    assert!((nan64 + black_box(1.0_f64)).is_nan());
    assert!((nan64 * black_box(0.0_f64)).is_nan());
    assert_ne!(nan64, nan64);
    assert!(fma_f64(nan64, black_box(0.0_f64), black_box(1.0_f64)).is_nan());
    assert!(fma_f64(black_box(0.0_f64), black_box(f64::INFINITY), black_box(1.0_f64)).is_nan());

    // 3. Infinities
    assert_eq!(black_box(1.0_f32) / black_box(0.0_f32), f32::INFINITY);
    assert_eq!(black_box(1.0_f32) / black_box(-0.0_f32), f32::NEG_INFINITY);
    assert!((black_box(f32::INFINITY) + black_box(f32::NEG_INFINITY)).is_nan());

    assert_eq!(black_box(1.0_f64) / black_box(0.0_f64), f64::INFINITY);
    assert_eq!(black_box(1.0_f64) / black_box(-0.0_f64), f64::NEG_INFINITY);
    assert!((black_box(f64::INFINITY) + black_box(f64::NEG_INFINITY)).is_nan());

    // 4. True non-associativity in f32 and f64
    assert_eq!(
        (black_box(1e20_f32) + black_box(-1e20_f32)) + black_box(1.0_f32),
        1.0_f32
    );
    assert_eq!(
        black_box(1e20_f32) + (black_box(-1e20_f32) + black_box(1.0_f32)),
        0.0_f32
    );
    assert_eq!(
        (black_box(1e30_f64) + black_box(-1e30_f64)) + black_box(1.0_f64),
        1.0_f64
    );
    assert_eq!(
        black_box(1e30_f64) + (black_box(-1e30_f64) + black_box(1.0_f64)),
        0.0_f64
    );
}

// =========================================================================
// Suite B — Contract #2: FP_CONTRACT OFF & Explicit FMA Witness
// =========================================================================

#[test]
fn test_contract2_fp_contract_off_and_explicit_fma() {
    // f32 scalar witness: a = 1 + 2^-23, b = 1 - 2^-23, c = -1.0
    let a = black_box(f32::from_bits(0x3f80_0001));
    let b = black_box(f32::from_bits(0x3f7f_fffe));
    let c = black_box(-1.0_f32);
    assert_eq!((a * b + c).to_bits(), 0x0000_0000, "unfused mul+add must round twice to +0.0");
    assert_eq!(fma_f32(a, b, c).to_bits(), 0xa880_0000, "fma_f32 must equal -2^-46");
    assert_eq!(fma_f32_soft(a, b, c).to_bits(), 0xa880_0000, "fma_f32_soft must match hardware FMA");

    // Vec8F32 all 8 lanes
    let va = Vec8F32::load_array(&[a; 8]);
    let vb = Vec8F32::load_array(&[b; 8]);
    let vc = Vec8F32::load_array(&[c; 8]);
    let v1 = Vec8F32::splat(black_box(1.0_f32));

    let mut out = [0.0_f32; 8];
    Vec8F32::store_array(&mut out, va.fmadd(vb, vc));
    assert!(out.iter().all(|v| v.to_bits() == 0xa880_0000));

    Vec8F32::store_array(&mut out, va.fmsub(vb, v1));
    assert!(out.iter().all(|v| v.to_bits() == 0xa880_0000));

    Vec8F32::store_array(&mut out, va.fnmadd(vb, v1));
    assert!(out.iter().all(|v| v.to_bits() == 0x2880_0000));

    Vec8F32::store_array(&mut out, va.mul(vb).add(vc));
    assert!(out.iter().all(|v| v.to_bits() == 0x0000_0000));

    // f64 scalar witness: a64 = 1 + 2^-52, b64 = 1 - 2^-52, c64 = -1.0
    let a64 = black_box(f64::from_bits(0x3ff0_0000_0000_0001));
    let b64 = black_box(f64::from_bits(0x3fef_ffff_ffff_fffe));
    let c64 = black_box(-1.0_f64);
    assert_eq!((a64 * b64 + c64).to_bits(), 0x0000_0000_0000_0000);
    assert_eq!(fma_f64(a64, b64, c64).to_bits(), 0xb970_0000_0000_0000);
    assert_eq!(fma_f64_soft(a64, b64, c64).to_bits(), 0xb970_0000_0000_0000);
}

// =========================================================================
// Suite C — Contract #3: Strict IEEE-754 Binary32/64 Precision (No x87 80-bit)
// =========================================================================

#[test]
fn test_contract3_strict_ieee754_precision() {
    // Binary32 excess-precision detector (2^-25)
    assert_eq!(
        (black_box(1.0_f32) + black_box(f32::from_bits(0x3300_0000))) - black_box(1.0_f32),
        0.0_f32
    );
    // Binary32 RNE tie-to-even (2^-24)
    assert_eq!(
        (black_box(1.0_f32) + black_box(f32::from_bits(0x3380_0000))).to_bits(),
        0x3f80_0000
    );
    assert_eq!(
        (black_box(f32::from_bits(0x3f80_0001)) + black_box(f32::from_bits(0x3380_0000))).to_bits(),
        0x3f80_0002
    );

    // Binary64 excess-precision detector (2^-54)
    assert_eq!(
        (black_box(1.0_f64) + black_box(f64::from_bits(0x3c90_0000_0000_0000))) - black_box(1.0_f64),
        0.0_f64
    );
    // Binary64 x87 80-bit double-rounding killer
    assert_eq!(
        (black_box(f64::from_bits(0x3ff0_0000_0000_0001))
            + black_box(f64::from_bits(0x3c9f_ffff_ffff_fffe)))
        .to_bits(),
        0x3ff0_0000_0000_0001
    );
}

// =========================================================================
// Suite D — Contract #4: Strict Subnormals & MXCSR = 0x0000_1F80
// =========================================================================

#[test]
fn test_contract4_subnormals_and_mxcsr() {
    #[cfg(feature = "ffi")]
    {
        use flac_core::ffi::{
            FLAC_RS_OK, MXCSR_CONTROL_MASK, MXCSR_EXPECTED_CONTROL, flac_rs_check_mxcsr,
            flac_rs_get_mxcsr, is_mxcsr_control_valid,
        };
        assert_eq!(flac_rs_check_mxcsr(), FLAC_RS_OK);
        let raw_before = flac_rs_get_mxcsr();
        assert!(is_mxcsr_control_valid(raw_before));
        assert_eq!(raw_before & MXCSR_CONTROL_MASK, MXCSR_EXPECTED_CONTROL);

        // Trigger sticky PE and UE exception flags; control bits must stay 0x1F80.
        let _ = black_box(1.0_f32) / black_box(3.0_f32);
        let _ = black_box(1e-40_f32) * black_box(0.5_f32);
        assert_eq!(flac_rs_check_mxcsr(), FLAC_RS_OK);
        let raw_after = flac_rs_get_mxcsr();
        assert!(is_mxcsr_control_valid(raw_after));
        assert_eq!(raw_after & MXCSR_CONTROL_MASK, MXCSR_EXPECTED_CONTROL);
    }

    // 1. 1e-40_f32 subnormal through ALL 4 f32 fp_kernels (len = 17: SIMD + scalar tail)
    let sub = black_box(1e-40_f32);
    assert!(sub.is_subnormal() && sub != 0.0_f32);

    let half_sub = black_box(sub) * black_box(0.5_f32);
    assert!(half_sub.is_subnormal() && half_sub != 0.0_f32);

    let mut win_out = [0.0_f32; 17];
    apply_window_f32(&[sub; 17], &[0.5_f32; 17], &mut win_out).unwrap();
    for &v in &win_out {
        assert!(v.is_subnormal() && v != 0.0_f32);
        assert_eq!(v.to_bits(), half_sub.to_bits());
    }

    // autocorrelate_f32: lag 1 mixes 1.0 * sub inside BOTH 8-lane SIMD loops and scalar tail
    let mut ac_in = [0.0_f32; 17];
    ac_in[0] = 1.0_f32;
    ac_in[1] = sub;
    ac_in[8] = 1.0_f32;
    ac_in[9] = sub;
    ac_in[15] = 1.0_f32;
    ac_in[16] = sub;
    let mut autoc = [0.0_f32; 2];
    autocorrelate_f32(&ac_in, &mut autoc).unwrap();
    let expected_ac1 = (black_box(sub) + black_box(sub)) + black_box(sub);
    assert!(autoc[1].is_subnormal() && autoc[1] != 0.0_f32);
    assert_eq!(autoc[1].to_bits(), expected_ac1.to_bits());

    // biquad_filter_f32 with subnormal input
    let bq_c = BiquadCoeffsF32 {
        b0: 0.5,
        b1: 0.25,
        b2: 0.0,
        a1: 0.0,
        a2: 0.0,
    };
    let mut bq_s = BiquadStateF32::default();
    let mut bq_out = [0.0_f32; 17];
    biquad_filter_f32(&bq_c, &mut bq_s, &[sub; 17], &mut bq_out).unwrap();
    assert!(bq_out[0].is_subnormal() && bq_out[0] != 0.0_f32);
    assert_eq!(bq_out[0].to_bits(), half_sub.to_bits());
    let expected_bq1 = fma_f32(0.25_f32, sub, half_sub);
    assert!(expected_bq1.is_subnormal() && expected_bq1 != 0.0_f32);
    for &v in &bq_out[1..] {
        assert!(v.is_subnormal() && v != 0.0_f32);
        assert_eq!(v.to_bits(), expected_bq1.to_bits());
    }

    // fir_dot_f32 with subnormal input (17 taps = 2x8 SIMD + 1 tail)
    let dot32 = fir_dot_f32(&[sub; 17], &[0.5_f32; 17]).unwrap();
    assert!(dot32.is_subnormal() && dot32 != 0.0_f32);
    // Exact 8-lane binary-tree + tail reduction model
    let lane_sum = fma_f32(sub, 0.5_f32, fma_f32(sub, 0.5_f32, 0.0_f32));
    let pair = lane_sum + lane_sum;
    let quad = pair + pair;
    let oct = quad + quad;
    let expected_dot32 = fma_f32(sub, 0.5_f32, oct);
    assert_eq!(dot32.to_bits(), expected_dot32.to_bits());

    // 2. 1e-310_f64 subnormal through ALL f64 fp_kernels
    let sub64 = black_box(1e-310_f64);
    assert!(sub64.is_subnormal() && sub64 != 0.0_f64);
    let half_sub64 = black_box(sub64) * black_box(0.5_f64);
    assert!(half_sub64.is_subnormal() && half_sub64 != 0.0_f64);

    let mut win64 = [0.0_f64; 9];
    apply_window_f64(&[sub64; 9], &[0.5_f64; 9], &mut win64).unwrap();
    for &v in &win64 {
        assert!(v.is_subnormal() && v != 0.0_f64);
        assert_eq!(v.to_bits(), half_sub64.to_bits());
    }

    let mut ac64_in = [0.0_f64; 9];
    ac64_in[0] = 1.0_f64;
    ac64_in[1] = sub64;
    ac64_in[7] = 1.0_f64;
    ac64_in[8] = sub64;
    let mut autoc64 = [0.0_f64; 2];
    autocorrelate_f64(&ac64_in, &mut autoc64).unwrap();
    let expected_ac64 = black_box(sub64) + black_box(sub64);
    assert!(autoc64[1].is_subnormal() && autoc64[1] != 0.0_f64);
    assert_eq!(autoc64[1].to_bits(), expected_ac64.to_bits());

    let bq64_c = BiquadCoeffsF64 {
        b0: 0.5,
        b1: 0.25,
        b2: 0.0,
        a1: 0.0,
        a2: 0.0,
    };
    let mut bq64_s = BiquadStateF64::default();
    let mut bq64_out = [0.0_f64; 5];
    biquad_filter_f64(&bq64_c, &mut bq64_s, &[sub64; 5], &mut bq64_out).unwrap();
    assert!(bq64_out[0].is_subnormal() && bq64_out[0] != 0.0_f64);
    assert_eq!(bq64_out[0].to_bits(), half_sub64.to_bits());
    let expected_bq64_1 = fma_f64(0.25_f64, sub64, half_sub64);
    assert!(bq64_out[1].is_subnormal() && bq64_out[1].to_bits() == expected_bq64_1.to_bits());

    let df1 = iir_df1_step_f64(sub64, &[sub64, 0.0], &[0.0, 0.0], &[0.5, 0.25, 0.0], &[1.0, 0.0, 0.0])
        .unwrap();
    assert!(df1.is_subnormal() && df1 != 0.0_f64);
    assert_eq!(df1.to_bits(), expected_bq64_1.to_bits());

    let dot64 = fir_dot_f64(&[sub64; 5], &[0.5_f64; 5]).unwrap();
    assert!(dot64.is_subnormal() && dot64 != 0.0_f64);
}

// =========================================================================
// Suite E — Locked Constant Golden FNV-1a 64-bit Digests
// (MUST be bit-exact identical across portable scalar and AVX2+FMA+BMI2!)
// =========================================================================

const GOLDEN_SEED: u64 = 0x464C_4143_5F52_3101;
const GOLDEN_CRC_FNV1A: u64 = 0xb067_f0ce_2e9e_7cd5;
const GOLDEN_MD5_FNV1A: u64 = 0xabaa_8bca_e7b9_6e41;
const GOLDEN_RICE_FNV1A: u64 = 0xe511_aae3_a764_3b4d;
const GOLDEN_FIXED_FNV1A: u64 = 0xc212_4182_c1a3_f50e;
const GOLDEN_LPC_FNV1A: u64 = 0x3e12_35ec_1950_6428;
const GOLDEN_STEREO_FNV1A: u64 = 0xd0f2_a120_381b_809c;
const GOLDEN_FP_F32_FNV1A: u64 = 0xb5f2_369f_4941_b416;
const GOLDEN_FP_F64_FNV1A: u64 = 0xbac9_bfc9_ba97_e923;
const GOLDEN_FRAME_WIRE_FNV1A: u64 = 0xed06_1a59_68fe_2cb1;

#[test]
fn test_golden_fnv1a_crc() {
    let mut rng = SplitMix64::new(GOLDEN_SEED);
    let mut h = Fnv1a64::new();
    for len in 0..=63usize {
        let buf: Vec<u8> = (0..len).map(|_| rng.next_u64() as u8).collect();
        let c8 = crc8(&buf);
        let c16 = crc16(&buf);
        let c16_slice = crc16_update_slice(0, &buf);
        let mut c16_bw = 0u16;
        for &b in &buf {
            c16_bw = crc16_update(c16_bw, b);
        }
        assert_eq!(c16, c16_slice);
        assert_eq!(c16, c16_bw);
        h.write_u8(c8);
        h.write_u16(c16);
    }
    let big: Vec<u8> = (0..4096).map(|_| rng.next_u64() as u8).collect();
    let c8_big = crc8(&big);
    let c16_big = crc16(&big);
    let mut c16_bw_big = 0u16;
    for &b in &big {
        c16_bw_big = crc16_update(c16_bw_big, b);
    }
    assert_eq!(c16_big, c16_bw_big);
    h.write_u8(c8_big);
    h.write_u16(c16_big);
    assert_eq!(h.finish(), GOLDEN_CRC_FNV1A, "CRC golden digest = {:#018x}", h.finish());
}

#[test]
fn test_golden_fnv1a_md5() {
    let mut rng = SplitMix64::new(GOLDEN_SEED ^ 0x1111);
    let mut h = Fnv1a64::new();
    for &bps in &[4u32, 8, 12, 16, 20, 24, 32] {
        let lo: i32 = if bps == 32 { i32::MIN } else { -(1i32 << (bps - 1)) };
        let hi: i32 = if bps == 32 { i32::MAX } else { (1i32 << (bps - 1)) - 1 };
        for &nch in &[1usize, 2, 6, 8] {
            let nsamp = 37usize;
            let chs: Vec<Vec<i32>> = (0..nch)
                .map(|_| (0..nsamp).map(|_| rng.next_i32_range(lo, hi)).collect())
                .collect();
            let refs: Vec<&[i32]> = chs.iter().map(Vec::as_slice).collect();
            let mut m1 = Md5Hasher::new();
            m1.update_samples(&refs, nsamp, bps).unwrap();
            let d1 = m1.finalize();

            let mut m2 = Md5Hasher::new();
            let p1: Vec<&[i32]> = chs.iter().map(|c| &c[..13]).collect();
            let p2: Vec<&[i32]> = chs.iter().map(|c| &c[13..]).collect();
            m2.update_samples(&p1, 13, bps).unwrap();
            m2.update_samples(&p2, nsamp - 13, bps).unwrap();
            let d2 = m2.finalize();
            assert_eq!(d1, d2);
            h.write(&d1);
        }
    }
    assert_eq!(h.finish(), GOLDEN_MD5_FNV1A, "MD5 golden digest = {:#018x}", h.finish());
}

#[test]
fn test_golden_fnv1a_rice() {
    let mut rng = SplitMix64::new(GOLDEN_SEED ^ 0x2222);
    let mut h = Fnv1a64::new();
    for method in [RiceCodingMethod::Rice, RiceCodingMethod::Rice2] {
        for porder in 0u8..=4u8 {
            let nparts = 1usize << (porder as usize);
            let bs = 64usize;
            let pred_ord = 4usize; // when porder == 4, bs >> porder == 4 == pred_ord (empty partition 0!)
            let nres = bs - pred_ord;
            let mut parts = Vec::with_capacity(nparts);
            let mut residuals = vec![0i32; nres];
            let psamp = bs / nparts;
            let mut off = 0usize;
            for p in 0..nparts {
                let cnt = if p == 0 { psamp - pred_ord } else { psamp };
                let enc = match p % 4 {
                    0 => RicePartitionEncoding::Rice(if method == RiceCodingMethod::Rice { 4 } else { 10 }),
                    1 => RicePartitionEncoding::Escaped(0),
                    2 => RicePartitionEncoding::Escaped(9),
                    _ => RicePartitionEncoding::Rice(2),
                };
                for r in residuals.iter_mut().skip(off).take(cnt) {
                    *r = match enc {
                        RicePartitionEncoding::Escaped(0) => 0,
                        RicePartitionEncoding::Escaped(rb) => {
                            let half = 1i32 << (rb - 1);
                            rng.next_i32_range(-half, half - 1)
                        }
                        RicePartitionEncoding::Rice(_) => rng.next_i32_range(-128, 127),
                    };
                }
                parts.push(enc);
                off += cnt;
            }
            let info = PartitionedRiceInfo {
                method,
                partition_order: porder,
                partitions: parts,
            };
            let mut bw = BitWriter::new();
            bw.write_rice_block(&info, bs, pred_ord, &residuals).unwrap();
            bw.flush_zero_pad();
            let bytes = bw.as_bytes();
            h.write(bytes);

            let mut br = BitReader::new(bytes);
            let mut dec_res = vec![0i32; nres];
            let dec_info = br.read_rice_block(bs, pred_ord, &mut dec_res).unwrap();
            assert_eq!(dec_info, info);
            assert_eq!(dec_res, residuals);
            for &r in &dec_res {
                h.write_i32(r);
            }
        }
    }
    assert_eq!(h.finish(), GOLDEN_RICE_FNV1A, "Rice golden digest = {:#018x}", h.finish());
}

#[test]
fn test_golden_fnv1a_fixed() {
    let mut rng = SplitMix64::new(GOLDEN_SEED ^ 0x3333);
    let mut h = Fnv1a64::new();
    for order in 0u32..=4u32 {
        let len = 96usize;
        let sig32: Vec<i32> = (0..len).map(|_| rng.next_i32_range(-100_000, 100_000)).collect();
        let sig64: Vec<i64> = sig32.iter().map(|&v| v as i64).collect();
        let nres = len - order as usize;
        let mut r_i32 = vec![0i32; nres];
        let mut r_wide = vec![0i32; nres];
        let mut r_i64 = vec![0i32; nres];
        fixed_compute_residual_i32(&sig32, order, &mut r_i32).unwrap();
        fixed_compute_residual_wide(&sig32, order, &mut r_wide).unwrap();
        fixed_compute_residual_i64(&sig64, order, &mut r_i64).unwrap();
        assert_eq!(r_i32, r_wide);
        assert_eq!(r_i32, r_i64);

        let mut rest32 = vec![0i32; len];
        rest32[..order as usize].copy_from_slice(&sig32[..order as usize]);
        fixed_restore_signal_i32(&r_i32, order, &mut rest32).unwrap();
        assert_eq!(rest32, sig32);

        let mut rest64 = vec![0i64; len];
        rest64[..order as usize].copy_from_slice(&sig64[..order as usize]);
        fixed_restore_signal_i64(&r_i64, order, &mut rest64).unwrap();
        assert_eq!(rest64, sig64);

        for &r in &r_i32 {
            h.write_i32(r);
        }
    }
    assert_eq!(h.finish(), GOLDEN_FIXED_FNV1A, "FIXED golden digest = {:#018x}", h.finish());
}

#[test]
fn test_golden_fnv1a_lpc() {
    let mut rng = SplitMix64::new(GOLDEN_SEED ^ 0x4444);
    let mut h = Fnv1a64::new();
    for order in 1usize..=32usize {
        let extra_list: &[usize] = if order == 12 { &[0, 7, 8, 9, 37] } else { &[29] };
        for &extra in extra_list {
            let len = order + extra;
            let sig32: Vec<i32> = (0..len).map(|_| rng.next_i32_range(-32_768, 32_767)).collect();
            let sig64: Vec<i64> = sig32.iter().map(|&v| v as i64).collect();
            let coeffs: Vec<i32> = (0..order).map(|_| rng.next_i32_range(-4096, 4095)).collect();
            let shift = (order as u32) % 16;
            let mut r_simd = vec![0i32; extra];
            let mut r_i32 = vec![0i32; extra];
            let mut r_wide = vec![0i32; extra];
            let mut r_i64 = vec![0i32; extra];
            lpc_compute_residual_simd(&sig32, &coeffs, shift, &mut r_simd).unwrap();
            lpc_compute_residual_i32(&sig32, &coeffs, shift, &mut r_i32).unwrap();
            lpc_compute_residual_wide(&sig32, &coeffs, shift, &mut r_wide).unwrap();
            lpc_compute_residual_i64(&sig64, &coeffs, shift, &mut r_i64).unwrap();
            assert_eq!(r_simd, r_i32);
            assert_eq!(r_simd, r_wide);
            assert_eq!(r_simd, r_i64);

            let mut rest = vec![0i32; len];
            rest[..order].copy_from_slice(&sig32[..order]);
            lpc_restore_signal_i32(&r_simd, &coeffs, shift, &mut rest).unwrap();
            assert_eq!(rest, sig32);

            for &r in &r_simd {
                h.write_i32(r);
            }
        }
    }
    assert_eq!(h.finish(), GOLDEN_LPC_FNV1A, "LPC golden digest = {:#018x}", h.finish());
}

#[test]
fn test_golden_fnv1a_stereo() {
    let mut rng = SplitMix64::new(GOLDEN_SEED ^ 0x5555);
    let mut h = Fnv1a64::new();
    for bps in 4u8..=32u8 {
        let lo: i32 = if bps == 32 { i32::MIN } else { -(1i32 << (bps - 1)) };
        let hi: i32 = if bps == 32 { i32::MAX } else { (1i32 << (bps - 1)) - 1 };
        let mut left = vec![lo, hi, 0, -1, 1];
        let mut right = vec![hi, lo, 0, 1, -1];
        for _ in 0..11 {
            left.push(rng.next_i32_range(lo, hi));
            right.push(rng.next_i32_range(lo, hi));
        }
        let n = left.len();
        for ca in [
            ChannelAssignment::Independent(2),
            ChannelAssignment::LeftSide,
            ChannelAssignment::RightSide,
            ChannelAssignment::MidSide,
        ] {
            if bps <= 31 {
                let mut c0 = vec![0i32; n];
                let mut c1 = vec![0i32; n];
                encode_stereo_i32(ca, &left, &right, &mut c0, &mut c1).unwrap();
                for &v in &c0 {
                    h.write_i32(v);
                }
                for &v in &c1 {
                    h.write_i32(v);
                }
                decode_stereo_i32(ca, &mut c0, &mut c1).unwrap();
                assert_eq!(c0, left);
                assert_eq!(c1, right);
            } else {
                let l64: Vec<i64> = left.iter().map(|&v| v as i64).collect();
                let r64: Vec<i64> = right.iter().map(|&v| v as i64).collect();
                let mut c0 = vec![0i64; n];
                let mut c1 = vec![0i64; n];
                encode_stereo_i64(ca, &l64, &r64, &mut c0, &mut c1).unwrap();
                for &v in &c0 {
                    h.write_i64(v);
                }
                for &v in &c1 {
                    h.write_i64(v);
                }
                decode_stereo_i64(ca, &mut c0, &mut c1).unwrap();
                assert_eq!(c0, l64);
                assert_eq!(c1, r64);
            }
        }
    }
    assert_eq!(h.finish(), GOLDEN_STEREO_FNV1A, "Stereo golden digest = {:#018x}", h.finish());
}

#[test]
fn test_golden_fnv1a_fp_f32_and_f64() {
    let mut rng = SplitMix64::new(GOLDEN_SEED ^ 0x6666);
    let mut h32 = Fnv1a64::new();
    let mut h64 = Fnv1a64::new();

    for &n in &[17usize, 129usize] {
        let sig32: Vec<f32> = (0..n).map(|_| rng.next_f32_unit()).collect();
        let win32: Vec<f32> = (0..n).map(|_| rng.next_f32_unit().abs()).collect();
        let mut out32 = vec![0.0_f32; n];
        apply_window_f32(&sig32, &win32, &mut out32).unwrap();
        for &v in &out32 {
            h32.write_f32(v);
        }
        let mut ac32 = vec![0.0_f32; 13];
        autocorrelate_f32(&out32, &mut ac32).unwrap();
        for &v in &ac32 {
            h32.write_f32(v);
        }
        let bq32_c = BiquadCoeffsF32 {
            b0: 0.25,
            b1: 0.5,
            b2: 0.25,
            a1: -0.35,
            a2: 0.125,
        };
        let mut bq32_s = BiquadStateF32::default();
        let mut bq32_out = vec![0.0_f32; n];
        biquad_filter_f32(&bq32_c, &mut bq32_s, &out32, &mut bq32_out).unwrap();
        for &v in &bq32_out {
            h32.write_f32(v);
        }
        let dot32 = fir_dot_f32(&out32, &bq32_out).unwrap();
        h32.write_f32(dot32);

        // f64 kernels
        let sig64: Vec<f64> = (0..n).map(|_| rng.next_f64_unit()).collect();
        let win64: Vec<f64> = (0..n).map(|_| rng.next_f64_unit().abs()).collect();
        let mut out64 = vec![0.0_f64; n];
        apply_window_f64(&sig64, &win64, &mut out64).unwrap();
        for &v in &out64 {
            h64.write_f64(v);
        }
        let mut ac64 = vec![0.0_f64; 13];
        autocorrelate_f64(&out64, &mut ac64).unwrap();
        for &v in &ac64 {
            h64.write_f64(v);
        }
        let mut ac32_64 = vec![0.0_f64; 13];
        autocorrelate_f32_to_f64(&out32, &mut ac32_64).unwrap();
        for &v in &ac32_64 {
            h64.write_f64(v);
        }
        let bq64_c = BiquadCoeffsF64 {
            b0: 0.25,
            b1: 0.5,
            b2: 0.25,
            a1: -0.35,
            a2: 0.125,
        };
        let mut bq64_s = BiquadStateF64::default();
        let mut bq64_out = vec![0.0_f64; n];
        biquad_filter_f64(&bq64_c, &mut bq64_s, &out64, &mut bq64_out).unwrap();
        for &v in &bq64_out {
            h64.write_f64(v);
        }
        let df1 = iir_df1_step_f64(
            out64[2],
            &[out64[1], out64[0]],
            &[bq64_out[1], bq64_out[0]],
            &[0.25, 0.5, 0.25],
            &[1.0, -0.35, 0.125],
        )
        .unwrap();
        h64.write_f64(df1);
        let dot64 = fir_dot_f64(&out64, &bq64_out).unwrap();
        h64.write_f64(dot64);
    }

    assert_eq!(
        (h32.finish(), h64.finish()),
        (GOLDEN_FP_F32_FNV1A, GOLDEN_FP_F64_FNV1A),
        "FP golden digests: f32={:#018x}, f64={:#018x}",
        h32.finish(),
        h64.finish()
    );
}

#[test]
fn test_golden_fnv1a_frame_wire() {
    let mut h = Fnv1a64::new();
    let bs = 32usize;
    let ch0: Vec<i32> = (0..bs).map(|i| (((i as i32 * 29) % 256) - 128) << 1).collect();
    let ch1: Vec<i32> = (0..bs).map(|i| (((i as i32 * 41) % 256) - 128) << 1).collect();
    let cconst = vec![42i32 << 2; bs];

    type FrameCase<'a> = (FrameHeader, Vec<&'a [i32]>, Vec<SubframePlan>);
    let frames: &[FrameCase<'_>] = &[
        (
            FrameHeader {
                blocksize: bs as u32,
                sample_rate: 44_100,
                channels: 2,
                channel_assignment: ChannelAssignment::MidSide,
                bits_per_sample: 16,
                number: FrameNumber::Frame(0),
                crc: 0,
            },
            vec![&ch0, &ch1],
            vec![
                SubframePlan::Lpc {
                    wasted_bits: 1,
                    qlp_coeff_precision: 10,
                    quantization_level: 8,
                    qlp_coeff: vec![200, -40],
                    rice: make_rice_info(RiceCodingMethod::Rice, 1, RicePartitionEncoding::Rice(8)),
                },
                SubframePlan::Fixed {
                    wasted_bits: 1,
                    order: 2,
                    rice: make_rice_info(RiceCodingMethod::Rice2, 1, RicePartitionEncoding::Rice(9)),
                },
            ],
        ),
        (
            FrameHeader {
                blocksize: bs as u32,
                sample_rate: 48_000,
                channels: 3,
                channel_assignment: ChannelAssignment::Independent(3),
                bits_per_sample: 24,
                number: FrameNumber::Frame(1),
                crc: 0,
            },
            vec![&cconst, &ch0, &ch1],
            vec![
                SubframePlan::Constant { wasted_bits: 2 },
                SubframePlan::Verbatim { wasted_bits: 1 },
                SubframePlan::Fixed {
                    wasted_bits: 0,
                    order: 0,
                    rice: make_rice_info(RiceCodingMethod::Rice, 0, RicePartitionEncoding::Escaped(10)),
                },
            ],
        ),
    ];

    for (hdr, pcm, plans) in frames {
        let mut bw = BitWriter::new();
        let footer = encode_frame(hdr, pcm, plans, &mut bw).unwrap();
        let wire = bw.as_bytes();
        h.write(wire);
        h.write_u16(footer.crc);
        let mut br = BitReader::new(wire);
        let dec = decode_frame(&mut br, None).unwrap();
        assert_eq!(dec.footer, footer);
        for (c, orig) in pcm.iter().enumerate() {
            assert_eq!(dec.channels[c].as_slice(), *orig);
        }
    }
    assert_eq!(
        h.finish(),
        GOLDEN_FRAME_WIRE_FNV1A,
        "Frame wire golden digest = {:#018x}",
        h.finish()
    );
}

// =========================================================================
// Suite F — Exhaustive Format, All 29 Bit Depths, Edge Cases, PCM Rejection,
// Atomic BitWriter Rollback & Adversarial Streams
// =========================================================================

#[test]
fn test_frame_roundtrip_all_subframe_types_and_channel_assignments() {
    let bs: usize = 64;
    let mut ch0 = Vec::with_capacity(bs);
    let mut ch1 = Vec::with_capacity(bs);
    for i in 0..bs {
        let base = ((i as i32 * 37) % 512) - 256;
        ch0.push(base << 2);
        ch1.push(base * 3 + (i as i32 % 7) - 3);
    }
    let const_ch = vec![1234i32 << 3; bs];

    let hdr_ind = FrameHeader {
        blocksize: bs as u32,
        sample_rate: 48_000,
        channels: 3,
        channel_assignment: ChannelAssignment::Independent(3),
        bits_per_sample: 16,
        number: FrameNumber::Frame(42),
        crc: 0,
    };
    let plans_ind = vec![
        SubframePlan::Constant { wasted_bits: 3 },
        SubframePlan::Fixed {
            wasted_bits: 2,
            order: 2,
            rice: make_rice_info(RiceCodingMethod::Rice, 1, RicePartitionEncoding::Rice(8)),
        },
        SubframePlan::Lpc {
            wasted_bits: 0,
            qlp_coeff_precision: 12,
            quantization_level: 10,
            qlp_coeff: vec![900, -150, 40, -10],
            rice: make_rice_info(RiceCodingMethod::Rice2, 2, RicePartitionEncoding::Rice(12)),
        },
    ];
    roundtrip_and_check_md5(&hdr_ind, &[&const_ch, &ch0, &ch1], &plans_ind, None);

    for (idx, ca) in [
        ChannelAssignment::LeftSide,
        ChannelAssignment::RightSide,
        ChannelAssignment::MidSide,
    ]
    .into_iter()
    .enumerate()
    {
        let hdr = FrameHeader {
            blocksize: bs as u32,
            sample_rate: 44_100,
            channels: 2,
            channel_assignment: ca,
            bits_per_sample: 16,
            number: FrameNumber::Sample((idx as u64) * (bs as u64)),
            crc: 0,
        };
        let plans = vec![
            SubframePlan::Lpc {
                wasted_bits: 0,
                qlp_coeff_precision: 10,
                quantization_level: 8,
                qlp_coeff: vec![200, -50, 12],
                rice: make_rice_info(
                    RiceCodingMethod::Rice,
                    0,
                    RicePartitionEncoding::Escaped(16),
                ),
            },
            SubframePlan::Fixed {
                wasted_bits: 0,
                order: 3,
                rice: make_rice_info(RiceCodingMethod::Rice2, 1, RicePartitionEncoding::Rice(10)),
            },
        ];
        roundtrip_and_check_md5(&hdr, &[&ch0, &ch1], &plans, None);
    }
}

#[test]
fn test_frame_roundtrip_32bit_stereo_33bit_side_and_extremes() {
    let bs: usize = 32;
    let mut left = Vec::with_capacity(bs);
    let mut right = Vec::with_capacity(bs);
    for i in 0..bs {
        if i % 2 == 0 {
            left.push(i32::MAX - (i as i32) * 17);
            right.push(i32::MIN + (i as i32) * 23);
        } else {
            left.push(i32::MIN + (i as i32) * 31);
            right.push(i32::MAX - (i as i32) * 19);
        }
    }

    for ca in [
        ChannelAssignment::LeftSide,
        ChannelAssignment::RightSide,
        ChannelAssignment::MidSide,
    ] {
        let hdr = FrameHeader {
            blocksize: bs as u32,
            sample_rate: 96_000,
            channels: 2,
            channel_assignment: ca,
            bits_per_sample: 32,
            number: FrameNumber::Frame(7),
            crc: 0,
        };
        let plans = vec![
            SubframePlan::Verbatim { wasted_bits: 0 },
            SubframePlan::Verbatim { wasted_bits: 0 },
        ];
        roundtrip_and_check_md5(&hdr, &[&left, &right], &plans, None);
    }

    let mut l_smooth = Vec::with_capacity(bs);
    let mut r_smooth = Vec::with_capacity(bs);
    for i in 0..bs {
        l_smooth.push(1_500_000_000i32 + (i as i32) * 1000);
        r_smooth.push(-1_500_000_000i32 - (i as i32) * 500);
    }
    let hdr_32_fixed = FrameHeader {
        blocksize: bs as u32,
        sample_rate: 192_000,
        channels: 2,
        channel_assignment: ChannelAssignment::MidSide,
        bits_per_sample: 32,
        number: FrameNumber::Frame(9),
        crc: 0,
    };
    let plans_32_fixed = vec![
        SubframePlan::Fixed {
            wasted_bits: 0,
            order: 1,
            rice: make_rice_info(RiceCodingMethod::Rice2, 0, RicePartitionEncoding::Rice(14)),
        },
        SubframePlan::Fixed {
            wasted_bits: 0,
            order: 1,
            rice: make_rice_info(RiceCodingMethod::Rice2, 0, RicePartitionEncoding::Rice(14)),
        },
    ];
    roundtrip_and_check_md5(&hdr_32_fixed, &[&l_smooth, &r_smooth], &plans_32_fixed, None);
}

#[test]
fn test_frame_roundtrip_all_29_bit_depths_4_to_32() {
    let bs: u32 = 16;
    for bps in 4u8..=32u8 {
        let half: i64 = 1i64 << ((bps - 1) as u32);
        let lo = -half as i32;
        let hi = (half - 1) as i32;
        let mut ch0 = Vec::with_capacity(bs as usize);
        let mut ch1 = Vec::with_capacity(bs as usize);
        for i in 0..(bs as usize) {
            let v0 = match i % 4 {
                0 => lo,
                1 => hi,
                2 => 0,
                _ => (((i as i64 * 13) % half) - (half / 2)) as i32,
            };
            let v1 = match i % 4 {
                0 => hi,
                1 => lo,
                2 => -1,
                _ => (((i as i64 * 7) % half) - (half / 2)) as i32,
            };
            ch0.push(v0);
            ch1.push(v1);
        }

        // Mono
        let si_mono = StreamInfo {
            min_blocksize: bs as u16,
            max_blocksize: bs as u16,
            min_framesize: 0,
            max_framesize: 0,
            sample_rate: 44_100,
            channels: 1,
            bits_per_sample: bps,
            total_samples: bs as u64,
            md5sum: [0u8; 16],
        };
        let hdr_mono = FrameHeader {
            blocksize: bs,
            sample_rate: 44_100,
            channels: 1,
            channel_assignment: ChannelAssignment::Independent(1),
            bits_per_sample: bps,
            number: FrameNumber::Frame(0),
            crc: 0,
        };
        roundtrip_and_check_md5(
            &hdr_mono,
            &[&ch0],
            &[SubframePlan::Verbatim { wasted_bits: 0 }],
            Some(&si_mono),
        );

        // All 3 stereo modes across ALL 29 bit depths (incl. 32-bit 33-bit side!)
        let si_st = StreamInfo {
            channels: 2,
            ..si_mono
        };
        for ca in [
            ChannelAssignment::LeftSide,
            ChannelAssignment::RightSide,
            ChannelAssignment::MidSide,
        ] {
            let hdr_st = FrameHeader {
                blocksize: bs,
                sample_rate: 48_000,
                channels: 2,
                channel_assignment: ca,
                bits_per_sample: bps,
                number: FrameNumber::Frame(0),
                crc: 0,
            };
            roundtrip_and_check_md5(
                &hdr_st,
                &[&ch0, &ch1],
                &[
                    SubframePlan::Verbatim { wasted_bits: 0 },
                    SubframePlan::Verbatim { wasted_bits: 0 },
                ],
                Some(&si_st),
            );
        }
    }
}

#[test]
fn test_frame_roundtrip_fixed0_and_lpc_shift0() {
    let ch0 = [10i32, -5, 0, 12, -3, 7, 1, -1];
    let ch1 = [4i32, 8, 12, 16, 20, 24, 28, 32];
    let hdr = FrameHeader {
        blocksize: 8,
        sample_rate: 44_100,
        channels: 2,
        channel_assignment: ChannelAssignment::Independent(2),
        bits_per_sample: 16,
        number: FrameNumber::Frame(0),
        crc: 0,
    };
    let plans = [
        SubframePlan::Fixed {
            wasted_bits: 0,
            order: 0,
            rice: make_rice_info(RiceCodingMethod::Rice, 0, RicePartitionEncoding::Rice(4)),
        },
        SubframePlan::Lpc {
            wasted_bits: 0,
            qlp_coeff_precision: 5,
            quantization_level: 0,
            qlp_coeff: vec![1],
            rice: make_rice_info(RiceCodingMethod::Rice, 0, RicePartitionEncoding::Rice(3)),
        },
    ];
    roundtrip_and_check_md5(&hdr, &[&ch0, &ch1], &plans, None);
}

#[test]
fn test_exhaustive_metadata_blocks_roundtrip() {
    // 1. StreamInfo with total_samples >= 2^36 encodes as 0
    let si_ovf = StreamInfo {
        min_blocksize: 4096,
        max_blocksize: 4096,
        min_framesize: 14,
        max_framesize: 16384,
        sample_rate: 44_100,
        channels: 2,
        bits_per_sample: 16,
        total_samples: 1u64 << 36,
        md5sum: [0x11; 16],
    };
    let mut si_bw = BitWriter::new();
    MetadataBlock::StreamInfo(si_ovf)
        .encode(true, &mut si_bw)
        .unwrap();
    let mut si_br = BitReader::new(si_bw.as_bytes());
    let (blk, is_last) = MetadataBlock::decode(&mut si_br).unwrap();
    assert!(is_last);
    match blk {
        MetadataBlock::StreamInfo(d) => assert_eq!(d.total_samples, 0),
        _ => panic!("expected StreamInfo"),
    }

    // 2. SeekTable unsorted + duplicate + placeholder -> sort() -> is_legal()
    let mut st = SeekTable {
        points: vec![
            SeekPoint { sample_number: 8192, stream_offset: 200, frame_samples: 4096 },
            SeekPoint::placeholder(),
            SeekPoint { sample_number: 4096, stream_offset: 100, frame_samples: 4096 },
            SeekPoint { sample_number: 4096, stream_offset: 101, frame_samples: 4096 },
            SeekPoint { sample_number: 0, stream_offset: 0, frame_samples: 4096 },
        ],
    };
    assert!(!st.is_legal());
    let retained = st.sort();
    assert_eq!(retained, 4);
    assert!(st.is_legal());

    // 3. VorbisComment entry_is_legal positive & negative (field name bytes must be in [0x20..=0x7D] \ {'='})
    assert!(VorbisComment::entry_is_legal(b"TITLE=Verified FLAC"));
    assert!(!VorbisComment::entry_is_legal(b"BAD~NAME=tilde_out_of_range"));
    assert!(!VorbisComment::entry_is_legal(b"NO_EQUALS_SIGN"));
    assert!(!VorbisComment::entry_is_legal(b"BAD\x1fNAME=val"));
    assert!(!VorbisComment::entry_is_legal(b"TITLE=\xff\xfe"));

    // 4. CueSheet valid CD-DA + lead-out track 170 + cddb_id()
    let cs = CueSheet {
        media_catalog_number: [0u8; 128],
        lead_in: 88_200,
        is_cd: true,
        tracks: vec![
            CueSheetTrack {
                offset: 0,
                number: 1,
                isrc: *b"USRC17607839",
                is_audio: true,
                pre_emphasis: false,
                indices: vec![CueSheetIndex { offset: 0, number: 1 }],
            },
            CueSheetTrack {
                offset: 588 * 150,
                number: 170,
                isrc: [0u8; 12],
                is_audio: true,
                pre_emphasis: false,
                indices: vec![],
            },
        ],
    };
    assert!(cs.is_legal(true).is_ok());
    let cddb = cs.cddb_id();
    assert_ne!(cddb, 0);

    // 5. Full stream sync "fLaC" + chain of all 7 metadata blocks + Unknown(42) + all 21 PictureTypes
    let mut blocks = vec![
        MetadataBlock::StreamInfo(StreamInfo {
            min_blocksize: 4096,
            max_blocksize: 4096,
            min_framesize: 0,
            max_framesize: 0,
            sample_rate: 48_000,
            channels: 2,
            bits_per_sample: 24,
            total_samples: 48_000,
            md5sum: [0u8; 16],
        }),
        MetadataBlock::Padding(0),
        MetadataBlock::Padding(64),
        MetadataBlock::Application(Application {
            id: *b"riff",
            data: b"WAVEfmt ".to_vec(),
        }),
        MetadataBlock::SeekTable(st),
        MetadataBlock::VorbisComment(VorbisComment {
            vendor_string: b"flac-rs-verified".to_vec(),
            comments: vec![b"ARTIST=OptionR1".to_vec(), b"TITLE=ZeroGap".to_vec()],
        }),
        MetadataBlock::CueSheet(cs),
        MetadataBlock::Unknown {
            block_type: 42,
            data: vec![0xDE, 0xAD, 0xBE, 0xEF],
        },
    ];
    for t in 0u32..=20u32 {
        let ptype = PictureType::from_u32(t).expect("valid PictureType 0..=20");
        assert_eq!(ptype.as_u32(), t);
        let pic = Picture {
            picture_type: ptype,
            mime_type: b"image/png".to_vec(),
            description: b"cover".to_vec(),
            width: 32,
            height: 32,
            depth: 24,
            colors: 0,
            data: vec![0x89, 0x50, 0x4E, 0x47],
        };
        assert!(pic.is_legal().is_ok());
        blocks.push(MetadataBlock::Picture(pic));
    }

    let mut bw = BitWriter::new();
    write_stream_sync(&mut bw);
    for (i, blk) in blocks.iter().enumerate() {
        blk.encode(i + 1 == blocks.len(), &mut bw).unwrap();
    }
    let wire = bw.as_bytes();
    let mut br = BitReader::new(wire);
    read_stream_sync(&mut br).unwrap();
    let mut decoded_blocks = Vec::new();
    loop {
        let (blk, is_last) = MetadataBlock::decode(&mut br).unwrap();
        decoded_blocks.push(blk);
        if is_last {
            break;
        }
    }
    assert_eq!(decoded_blocks, blocks);
    assert_eq!(br.byte_position(), wire.len());
}

#[test]
fn test_out_of_range_pcm_rejected() {
    // bps = 4 allows signed range [-8, 7]; 1000 is strictly out of range across ALL subframe types!
    let bad_pcm = [0i32, 1000, 1000, 1000, 1000, 1000, 1000, 1000];
    let bad_const = [1000i32; 8];
    let hdr_mono = FrameHeader {
        blocksize: 8,
        sample_rate: 44_100,
        channels: 1,
        channel_assignment: ChannelAssignment::Independent(1),
        bits_per_sample: 4,
        number: FrameNumber::Frame(0),
        crc: 0,
    };

    let plans_to_reject = [
        (bad_const.as_slice(), SubframePlan::Constant { wasted_bits: 0 }),
        (bad_pcm.as_slice(), SubframePlan::Verbatim { wasted_bits: 0 }),
        (
            bad_pcm.as_slice(),
            SubframePlan::Fixed {
                wasted_bits: 0,
                order: 1,
                rice: make_rice_info(RiceCodingMethod::Rice, 0, RicePartitionEncoding::Rice(4)),
            },
        ),
        (
            bad_pcm.as_slice(),
            SubframePlan::Lpc {
                wasted_bits: 0,
                qlp_coeff_precision: 5,
                quantization_level: 0,
                qlp_coeff: vec![1],
                rice: make_rice_info(RiceCodingMethod::Rice, 0, RicePartitionEncoding::Rice(4)),
            },
        ),
    ];

    for (samples, plan) in &plans_to_reject {
        assert_eq!(
            build_subframe_i32(samples, 4, plan),
            Err(CoreError::OutOfBounds)
        );
        let mut bw = BitWriter::new();
        assert_eq!(
            encode_frame(&hdr_mono, &[samples], core::slice::from_ref(plan), &mut bw),
            Err(CoreError::OutOfBounds)
        );
        assert_eq!(bw.bit_len(), 0);
    }

    // MidSide at bps = 4 with out-of-range left/right
    let bad_l = [0i32, 5000, 0, 0, 0, 0, 0, 0];
    let bad_r = [0i32, -5000, 0, 0, 0, 0, 0, 0];
    let hdr_ms = FrameHeader {
        blocksize: 8,
        sample_rate: 44_100,
        channels: 2,
        channel_assignment: ChannelAssignment::MidSide,
        bits_per_sample: 4,
        number: FrameNumber::Frame(0),
        crc: 0,
    };
    let fixed1 = SubframePlan::Fixed {
        wasted_bits: 0,
        order: 1,
        rice: make_rice_info(RiceCodingMethod::Rice, 0, RicePartitionEncoding::Rice(4)),
    };
    let mut bw_ms = BitWriter::new();
    assert_eq!(
        encode_frame(&hdr_ms, &[&bad_l, &bad_r], &[fixed1.clone(), fixed1], &mut bw_ms),
        Err(CoreError::OutOfBounds)
    );
    assert_eq!(bw_ms.bit_len(), 0);

    // 33-bit i64 out-of-range rejection (> 2^32 - 1)
    let bad_i64 = [4_294_967_296i64; 4];
    assert_eq!(
        build_subframe_i64(&bad_i64, 33, &SubframePlan::Verbatim { wasted_bits: 0 }),
        Err(CoreError::OutOfBounds)
    );
}

#[test]
fn test_bitwriter_atomic_rollback_on_encode_error() {
    // 1. Seed BitWriter with prefix [0xA5] (bit_len == 8) and trigger encode_frame errors
    let mut bw = BitWriter::new();
    bw.write_bits(0xA5, 8).unwrap();
    assert_eq!(bw.bit_len(), 8);
    assert_eq!(bw.as_bytes(), &[0xA5]);

    // 1a. Independent(2) where ch0 succeeds as Constant, ch1 fails as non-constant Constant
    let hdr_ind2 = FrameHeader {
        blocksize: 8,
        sample_rate: 44_100,
        channels: 2,
        channel_assignment: ChannelAssignment::Independent(2),
        bits_per_sample: 16,
        number: FrameNumber::Frame(0),
        crc: 0,
    };
    let ch_zero = [0i32; 8];
    let ch_ramp = [1i32, 2, 3, 4, 5, 6, 7, 8];
    let res = encode_frame(
        &hdr_ind2,
        &[&ch_zero, &ch_ramp],
        &[
            SubframePlan::Constant { wasted_bits: 0 },
            SubframePlan::Constant { wasted_bits: 0 },
        ],
        &mut bw,
    );
    assert!(res.is_err());
    assert_eq!(bw.bit_len(), 8);
    assert_eq!(bw.as_bytes(), &[0xA5]);

    // 1b. Invalid Rice parameter (k = 15 for Rice method) fails on ch1 after ch0 builds
    let bad_rice = SubframePlan::Fixed {
        wasted_bits: 0,
        order: 1,
        rice: make_rice_info(RiceCodingMethod::Rice, 0, RicePartitionEncoding::Rice(15)),
    };
    let res2 = encode_frame(
        &hdr_ind2,
        &[&ch_zero, &ch_ramp],
        &[SubframePlan::Constant { wasted_bits: 0 }, bad_rice],
        &mut bw,
    );
    assert!(res2.is_err());
    assert_eq!(bw.bit_len(), 8);
    assert_eq!(bw.as_bytes(), &[0xA5]);

    // 1c. Out-of-range PCM at bps = 4 leaves bw completely untouched
    let hdr_4 = FrameHeader {
        blocksize: 8,
        sample_rate: 44_100,
        channels: 1,
        channel_assignment: ChannelAssignment::Independent(1),
        bits_per_sample: 4,
        number: FrameNumber::Frame(0),
        crc: 0,
    };
    let bad_pcm = [0i32, 1000, 0, 0, 0, 0, 0, 0];
    assert_eq!(
        encode_frame(&hdr_4, &[&bad_pcm], &[SubframePlan::Verbatim { wasted_bits: 0 }], &mut bw),
        Err(CoreError::OutOfBounds)
    );
    assert_eq!(bw.bit_len(), 8);
    assert_eq!(bw.as_bytes(), &[0xA5]);

    // 2. Subframe::encode atomic rollback even when writer is non-byte-aligned (e.g. 11 bits)
    bw.write_bits(0b101, 3).unwrap();
    assert_eq!(bw.bit_len(), 11);
    let bad_sf = Subframe {
        wasted_bits: 0,
        data: SubframeData::Verbatim {
            samples: VerbatimSamples::I32(vec![0, 1, 2, 1000]),
        },
    };
    assert_eq!(bad_sf.encode(&mut bw, 4, 4), Err(CoreError::OutOfBounds));
    assert_eq!(bw.bit_len(), 11);
}

#[test]
fn test_adversarial_truncated_corrupt_and_oom_streams() {
    // 1. Full prefix-truncation sweep over a valid encoded frame (0..wire.len())
    let hdr = FrameHeader {
        blocksize: 16,
        sample_rate: 44_100,
        channels: 2,
        channel_assignment: ChannelAssignment::MidSide,
        bits_per_sample: 16,
        number: FrameNumber::Frame(0),
        crc: 0,
    };
    let ch0: Vec<i32> = (0..16).map(|i| i * 31 - 200).collect();
    let ch1: Vec<i32> = (0..16).map(|i| i * 17 + 50).collect();
    let plans = [
        SubframePlan::Lpc {
            wasted_bits: 0,
            qlp_coeff_precision: 10,
            quantization_level: 8,
            qlp_coeff: vec![200, -40],
            rice: make_rice_info(RiceCodingMethod::Rice, 0, RicePartitionEncoding::Rice(6)),
        },
        SubframePlan::Fixed {
            wasted_bits: 0,
            order: 2,
            rice: make_rice_info(RiceCodingMethod::Rice2, 1, RicePartitionEncoding::Rice(6)),
        },
    ];
    let mut bw = BitWriter::new();
    encode_frame(&hdr, &[&ch0, &ch1], &plans, &mut bw).unwrap();
    let wire = bw.as_bytes().to_vec();

    for cut in 0..wire.len() {
        let mut br = BitReader::new(&wire[..cut]);
        assert!(
            decode_frame(&mut br, None).is_err(),
            "truncated frame prefix {cut}/{} must fail",
            wire.len()
        );
        assert_eq!(br.byte_position(), 0);
        assert!(br.is_byte_aligned());
    }

    // 2. Bad frame sync (flip top bit of 0x3FFE)
    let mut bad_sync = wire.clone();
    bad_sync[0] ^= 0x80;
    let mut br = BitReader::new(&bad_sync);
    assert_eq!(decode_frame(&mut br, None), Err(CoreError::InvalidSync));
    assert_eq!(br.byte_position(), 0);
    assert!(br.is_byte_aligned());

    // 3. Hand-crafted frame with 1 non-zero footer alignment pad bit before valid CRC-16
    let hdr_pad = FrameHeader {
        blocksize: 1,
        sample_rate: 44_100,
        channels: 1,
        channel_assignment: ChannelAssignment::Independent(1),
        bits_per_sample: 8,
        number: FrameNumber::Frame(0),
        crc: 0,
    };
    let mut pad_bw = BitWriter::new();
    hdr_pad.encode(&mut pad_bw).unwrap();
    // SubframeHeader: 0 pad, 000000 Constant, 1 wasted flag, 1 unary (= 1 wasted bit -> 7-bit constant)
    // Total bits = 8 + 1 + 7 = 16 -> wait: use 0 wasted bits (8 header bits) + 1 wasted bit = 9+7 = 16.
    // Instead use bps = 8 with 2 wasted bits: header = 0 + 000000 + 1 + 01 (10 bits) + 6-bit value = 16.
    // Better: use bps = 16, Constant with 1 wasted bit -> header = 0 + 000000 + 1 + 1 (9 bits) + 15-bit value = 24.
    // Use Fixed(0) + Rice(0) + 1 zero residual -> header 8 bits + 2 (method) + 4 (porder=0) + 4 (param=0) + 1 (unary 0) = 19 bits (5 pad bits)!
    pad_bw.write_bits(0b0001_0000, 8).unwrap(); // Fixed(0), wasted=0
    pad_bw.write_bits(0, 2).unwrap(); // Rice method 0
    pad_bw.write_bits(0, 4).unwrap(); // partition order 0
    pad_bw.write_bits(0, 4).unwrap(); // param 0
    pad_bw.write_bits(1, 1).unwrap(); // unary 0 (residual = 0)
    // Now 5 pad bits remain before byte boundary; write non-zero pad bit 0b00001!
    pad_bw.write_bits(0b00001, 5).unwrap();
    let crc = crc16(pad_bw.as_bytes());
    pad_bw.write_bits(crc as u32, 16).unwrap();
    let mut br_pad = BitReader::new(pad_bw.as_bytes());
    assert!(decode_frame(&mut br_pad, None).is_err());
    assert_eq!(br_pad.byte_position(), 0);
    assert!(br_pad.is_byte_aligned());

    // 4. Reserved Rice method (2 and 3)
    for reserved_method in [2u32, 3u32] {
        let mut rbw = BitWriter::new();
        rbw.write_bits(reserved_method, 2).unwrap();
        rbw.write_bits(0, 6).unwrap();
        let mut rbr = BitReader::new(rbw.as_bytes());
        let mut rbuf = [0i32; 8];
        assert_eq!(rbr.read_rice_block(8, 0, &mut rbuf), Err(CoreError::ReservedField));
        assert_eq!(rbr.byte_position(), 0);
        assert!(rbr.is_byte_aligned());
    }

    // 5. OOM/DoS bomb metadata streams
    // 5a. Metadata block type 127 (forbidden)
    let mut br_127 = BitReader::new(&[0xFF, 0x00, 0x00, 0x00]);
    assert_eq!(MetadataBlock::decode(&mut br_127), Err(CoreError::BadMetadata));
    assert_eq!(br_127.byte_position(), 0);

    // 5b. Metadata block claiming 0x00FF_FFFF bytes in 10B buffer
    let mut br_bomb = BitReader::new(&[0x81, 0xFF, 0xFF, 0xFF, 0, 0, 0, 0, 0, 0]);
    assert_eq!(MetadataBlock::decode(&mut br_bomb), Err(CoreError::UnexpectedEof));
    assert_eq!(br_bomb.byte_position(), 0);

    // 5c. VorbisComment claiming u32::MAX comments
    let vc_bomb = [
        0x84, 0x00, 0x00, 0x08, // last=1, type=4 (VorbisComment), len=8
        0x00, 0x00, 0x00, 0x00, // vendor_len = 0
        0xFF, 0xFF, 0xFF, 0xFF, // comment_count = u32::MAX
    ];
    let mut br_vc = BitReader::new(&vc_bomb);
    assert!(MetadataBlock::decode(&mut br_vc).is_err());
    assert_eq!(br_vc.byte_position(), 0);

    // 5d. Invalid UTF-8 coded number lead bytes (0x80..=0xBF, 0xFE for u32, 0xFF for both)
    for bad_lead in [0x80u8, 0xBF, 0xFE, 0xFF] {
        let buf = [bad_lead, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80];
        let mut br_u = BitReader::new(&buf);
        assert_eq!(br_u.read_utf8_u32(), Err(CoreError::InvalidUtf8Number));
        assert_eq!(br_u.byte_position(), 0);
        if bad_lead != 0xFE {
            assert_eq!(br_u.read_utf8_u64(), Err(CoreError::InvalidUtf8Number));
            assert_eq!(br_u.byte_position(), 0);
        }
    }
    // Bad continuation byte in multi-byte UTF-8 coded number
    let mut br_cont = BitReader::new(&[0xC2, 0x00, 0x80]);
    assert_eq!(br_cont.read_utf8_u32(), Err(CoreError::InvalidUtf8Number));
    assert_eq!(br_cont.byte_position(), 0);
    assert_eq!(br_cont.read_utf8_u64(), Err(CoreError::InvalidUtf8Number));
    assert_eq!(br_cont.byte_position(), 0);

    // 5e. Rice quotient overflow guard (> 32 zero bits)
    let zeros = [0u8; 16];
    let mut br_q = BitReader::new(&zeros);
    assert!(br_q.read_rice_signed(0).is_err());
    assert_eq!(br_q.byte_position(), 0);
    assert!(br_q.is_byte_aligned());
}

#[test]
fn test_lpc_simd_vs_scalar_bit_exact_and_restore_all_orders() {
    for order in 1..=32usize {
        let len = order + 97;
        let mut signal = Vec::with_capacity(len);
        for i in 0..len {
            let v = (((i as i32 * 97 + order as i32 * 13) % 4096) - 2048) * 3;
            signal.push(v);
        }
        let mut coeffs = Vec::with_capacity(order);
        for j in 0..order {
            let c = if j % 2 == 0 {
                (256 / (j as i32 + 1)).max(1)
            } else {
                -(192 / (j as i32 + 1)).max(1)
            };
            coeffs.push(c);
        }
        let shift = (order as u32 % 12) + 4;
        let mut res_scalar = vec![0i32; len - order];
        let mut res_simd = vec![0i32; len - order];

        lpc_compute_residual_i32(&signal, &coeffs, shift, &mut res_scalar).unwrap();
        lpc_compute_residual_simd(&signal, &coeffs, shift, &mut res_simd).unwrap();
        assert_eq!(res_simd, res_scalar, "SIMD vs scalar mismatch at order={order}");

        let mut restored = vec![0i32; len];
        restored[..order].copy_from_slice(&signal[..order]);
        lpc_restore_signal_i32(&res_simd, &coeffs, shift, &mut restored).unwrap();
        assert_eq!(restored, signal, "LPC restore mismatch at order={order}");
    }
}

#[test]
fn test_fp_kernels_gappa_bounds_and_fma_contracts() {
    for &n in &[0usize, 1, 7, 8, 9, 15, 16, 17, 63, 64, 257] {
        let signal: Vec<f32> = (0..n).map(|i| ((i as f32) * 0.013).sin() * 1000.0).collect();
        let window: Vec<f32> = (0..n)
            .map(|i| 0.5 - 0.5 * (std::f32::consts::TAU * (i as f32) / (n.max(1) as f32)).cos())
            .collect();
        let mut out = vec![0.0f32; n];
        apply_window_f32(&signal, &window, &mut out).unwrap();
        for i in 0..n {
            assert!(out[i].is_finite());
            assert_eq!(out[i].to_bits(), (signal[i] * window[i]).to_bits());
        }
    }
    assert_eq!(
        apply_window_f32(&[1.0; 3], &[1.0; 4], &mut [0.0; 4]),
        Err(CoreError::OutOfBounds)
    );

    let n = 131usize;
    let max_lag = 12usize;
    let sig: Vec<f32> = (0..n).map(|i| ((i as f32) * 0.17).sin() * 0.75).collect();
    let mut autoc = vec![0.0f32; max_lag + 1];
    autocorrelate_f32(&sig, &mut autoc).unwrap();
    for (lag, &val) in autoc.iter().enumerate() {
        assert!(val.is_finite());
        let mut ref64 = 0.0f64;
        for i in 0..(n - lag) {
            ref64 += (sig[i] as f64) * (sig[i + lag] as f64);
        }
        let err = (val as f64 - ref64).abs();
        assert!(err < 1e-4, "autocorrelate_f32 lag {lag}: err={err}");
    }

    let coeffs = BiquadCoeffsF32 {
        b0: 0.25,
        b1: 0.5,
        b2: 0.25,
        a1: -0.3,
        a2: 0.15,
    };
    let mut s_ref = BiquadStateF32::default();
    let mut s_dut = BiquadStateF32::default();
    let mut out_dut = vec![0.0f32; n];
    biquad_filter_f32(&coeffs, &mut s_dut, &sig, &mut out_dut).unwrap();
    for i in 0..n {
        let x = sig[i];
        let acc = coeffs.b0 * x;
        let acc = coeffs.b1.mul_add(s_ref.x1, acc);
        let acc = coeffs.b2.mul_add(s_ref.x2, acc);
        let acc = (-coeffs.a1).mul_add(s_ref.y1, acc);
        let y = (-coeffs.a2).mul_add(s_ref.y2, acc);
        s_ref.x2 = s_ref.x1;
        s_ref.x1 = x;
        s_ref.y2 = s_ref.y1;
        s_ref.y1 = y;
        assert!(out_dut[i].is_finite());
        assert_eq!(out_dut[i].to_bits(), y.to_bits(), "biquad bit mismatch at {i}");
    }
    assert_eq!(
        biquad_filter_f32(&coeffs, &mut s_dut, &[1.0; 3], &mut [0.0; 4]),
        Err(CoreError::OutOfBounds)
    );

    for &len in &[0usize, 1, 7, 8, 15, 16, 31, 32, 33, 129] {
        let a: Vec<f32> = (0..len).map(|i| ((i as f32) * 0.21).cos() * 0.9).collect();
        let b: Vec<f32> = (0..len).map(|i| ((i as f32) * 0.11).sin() * 0.8).collect();
        let dot = fir_dot_f32(&a, &b).unwrap();
        assert!(dot.is_finite());
        let ref64: f64 = a.iter().zip(b.iter()).map(|(&x, &y)| (x as f64) * (y as f64)).sum();
        assert!((dot as f64 - ref64).abs() < 1e-4, "fir_dot_f32 len={len}");
    }
    assert_eq!(fir_dot_f32(&[1.0, 2.0], &[1.0]), Err(CoreError::OutOfBounds));
}

#[test]
fn test_stereo_decorrelation_extremes_i32_and_i64() {
    let lo31 = -(1i32 << 30);
    let hi31 = (1i32 << 30) - 1;
    let l31 = [lo31, hi31, 0, -1, 1, lo31 + 1, hi31 - 1];
    let r31 = [hi31, lo31, 0, 1, -1, lo31, hi31];
    for ca in [
        ChannelAssignment::LeftSide,
        ChannelAssignment::RightSide,
        ChannelAssignment::MidSide,
    ] {
        let mut c0 = [0i32; 7];
        let mut c1 = [0i32; 7];
        encode_stereo_i32(ca, &l31, &r31, &mut c0, &mut c1).unwrap();
        decode_stereo_i32(ca, &mut c0, &mut c1).unwrap();
        assert_eq!(c0, l31);
        assert_eq!(c1, r31);
    }

    let l32 = [i32::MIN as i64, i32::MAX as i64, 0, -1, 1];
    let r32 = [i32::MAX as i64, i32::MIN as i64, 0, 1, -1];
    for ca in [
        ChannelAssignment::LeftSide,
        ChannelAssignment::RightSide,
        ChannelAssignment::MidSide,
    ] {
        let mut c0 = [0i64; 5];
        let mut c1 = [0i64; 5];
        encode_stereo_i64(ca, &l32, &r32, &mut c0, &mut c1).unwrap();
        decode_stereo_i64(ca, &mut c0, &mut c1).unwrap();
        assert_eq!(c0, l32);
        assert_eq!(c1, r32);
    }
}

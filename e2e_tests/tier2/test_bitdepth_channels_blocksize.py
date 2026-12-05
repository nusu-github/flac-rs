"""Tier 2: Extreme Bit Depths, Channel Counts, Blocksizes, Wasted Bits, Sample Rates & Shapes
(F03, F05, F12, F13, F14, F15, F16, F17, F32).
"""

from __future__ import annotations

import struct

from lib import (
    ExpectedCOracleBug,
    PcmAudio,
    TestContext,
    assert_cmd_fail,
    assert_cmd_ok,
    assert_pcm_equal,
    decode_to_pcm_via_oracle,
    gen_alternating_minmax,
    gen_constant,
    gen_full_scale_deflection,
    gen_impulses,
    gen_multitone,
    gen_quiet,
    gen_sine,
    gen_wasted_bits,
    parse_streaminfo,
    pcm_md5_hex,
    read_wav,
    test_case,
    write_raw,
    write_wav,
)


@test_case(tier=2, feature="F13", name="extreme_bit_depths_4_to_32_and_33bit_side")
def test_extreme_bit_depths_4_to_32_and_33bit_side(ctx: TestContext) -> None:
    # Subset bit depths: 8, 12, 16, 20, 24, 32; non-subset: 4 (--lax)
    for bps, need_lax in [(4, True), (8, False), (12, False), (16, False), (20, False), (24, False), (32, False)]:
        audio = gen_multitone(sample_rate=44100, bps=bps, channels=2, num_samples=2048)
        wav_in = write_wav(ctx.tmp_dir / f"bps_{bps}.wav", audio, extensible=True)
        flac_out = ctx.tmp_dir / f"bps_{bps}.flac"
        args = ["-s", "-o", flac_out, wav_in]
        if need_lax:
            args.insert(1, "--lax")

        assert_cmd_ok(ctx.run_target_flac(args), f"encode {bps}-bit")
        si = parse_streaminfo(flac_out)
        assert si.bps == bps and si.total_samples == 2048
        assert si.md5sum == pcm_md5_hex(audio), f"MD5 mismatch for {bps}-bit"

        wav_dec = ctx.tmp_dir / f"bps_{bps}_dec.wav"
        assert_cmd_ok(
            ctx.run_target_flac(["-d", "-s", "--force-extensible-wave-format", "-o", wav_dec, flac_out]),
            f"decode {bps}-bit",
        )
        assert_pcm_equal(audio, read_wav(wav_dec), f"{bps}-bit roundtrip")

    # 32-bit stereo with -m on full-scale opposite-polarity deflection (stresses 33-bit side channel L - R)
    audio32_fsd = gen_full_scale_deflection(sample_rate=48000, bps=32, channels=2, num_samples=4096)
    raw32_in = write_raw(ctx.tmp_dir / "fsd32s.raw", audio32_fsd, endian="little", signed=True)
    flac32_ms = ctx.tmp_dir / "fsd32s_ms.flac"
    assert_cmd_ok(
        ctx.run_target_flac(
            [
                "-s",
                "-8",
                "-m",
                "--force-raw-format",
                "--endian=little",
                "--sign=signed",
                "--channels=2",
                "--bps=32",
                "--sample-rate=48000",
                "-o",
                flac32_ms,
                raw32_in,
            ]
        ),
        "encode 32-bit stereo -m full-scale deflection",
    )
    assert parse_streaminfo(flac32_ms).md5sum == pcm_md5_hex(audio32_fsd)

    raw32_dec = ctx.tmp_dir / "fsd32s_dec.raw"
    assert_cmd_ok(
        ctx.run_target_flac(
            ["-d", "-s", "--force-raw-format", "--endian=little", "--sign=signed", "-o", raw32_dec, flac32_ms]
        ),
        "decode 32-bit stereo -m",
    )
    assert raw32_in.read_bytes() == raw32_dec.read_bytes(), "32-bit signed stereo -m not lossless"


@test_case(tier=2, feature="F32", name="raw_32bit_unsigned_roundtrip_bug4", c_oracle_bug="BUG-4")
def test_raw_32bit_unsigned_roundtrip_bug4(ctx: TestContext) -> None:
    audio = gen_multitone(sample_rate=44100, bps=32, channels=2, num_samples=2048)
    raw_in = write_raw(ctx.tmp_dir / "u32.raw", audio, endian="little", signed=False)
    flac_out = ctx.tmp_dir / "u32.flac"
    raw_dec = ctx.tmp_dir / "u32_dec.raw"

    enc = ctx.run_target_flac(
        [
            "-s",
            "--force-raw-format",
            "--endian=little",
            "--sign=unsigned",
            "--channels=2",
            "--bps=32",
            "--sample-rate=44100",
            "-o",
            flac_out,
            raw_in,
        ]
    )
    if not enc.ok:
        raise RuntimeError(f"Setup encode failed for 32-bit unsigned RAW: rc={enc.returncode} stderr={enc.stderr_text!r}")

    si = parse_streaminfo(flac_out)
    expected_md5 = pcm_md5_hex(audio)
    if si.md5sum != expected_md5:
        raise RuntimeError(
            f"Setup encode STREAMINFO MD5 mismatch for 32-bit unsigned RAW: "
            f"got {si.md5sum}, expected {expected_md5}"
        )

    dec = ctx.run_target_flac(
        ["-d", "-s", "--force-raw-format", "--endian=little", "--sign=unsigned", "-o", raw_dec, flac_out]
    )
    if not dec.ok:
        raise RuntimeError(f"Setup decode failed for 32-bit unsigned RAW: rc={dec.returncode} stderr={dec.stderr_text!r}")

    in_bytes = raw_in.read_bytes()
    out_bytes = raw_dec.read_bytes()
    if len(in_bytes) != len(out_bytes):
        raise RuntimeError(f"Unexpected length mismatch: in={len(in_bytes)} out={len(out_bytes)}")

    if in_bytes == out_bytes:
        return  # Fixed lossless behavior!

    # Check exact C oracle BUG-4 signature: every 32-bit LE sample has MSB flipped (^ 0x80000000)
    count = len(in_bytes) // 4
    in_words = struct.unpack(f"<{count}I", in_bytes)
    out_words = struct.unpack(f"<{count}I", out_bytes)
    if all((a ^ b) == 0x80000000 for a, b in zip(in_words, out_words)):
        raise ExpectedCOracleBug(
            "BUG-4 (src/flac/decode.c:1589): 32-bit unsigned RAW decode omits +0x80000000 MSB bias restoration",
            bug_id="BUG-4",
        )

    raise RuntimeError("32-bit unsigned RAW decode mismatch is NOT the known BUG-4 MSB-flip symptom")


@test_case(tier=2, feature="F17", name="all_channel_counts_1_through_8")
def test_all_channel_counts_1_through_8(ctx: TestContext) -> None:
    for ch in range(1, 9):
        audio = gen_sine(sample_rate=44100, bps=16, channels=ch, num_samples=2048)
        wav_in = write_wav(ctx.tmp_dir / f"ch_{ch}.wav", audio, extensible=(ch > 2))
        flac_out = ctx.tmp_dir / f"ch_{ch}.flac"
        assert_cmd_ok(ctx.run_target_flac(["-s", "-5", "-o", flac_out, wav_in]), f"encode {ch}ch")

        si = parse_streaminfo(flac_out)
        assert si.channels == ch and si.total_samples == 2048
        assert si.md5sum == pcm_md5_hex(audio), f"MD5 mismatch for {ch}ch"

        wav_dec = ctx.tmp_dir / f"ch_{ch}_dec.wav"
        assert_cmd_ok(
            ctx.run_target_flac(["-d", "-s", "--force-extensible-wave-format", "-o", wav_dec, flac_out]),
            f"decode {ch}ch",
        )
        assert_pcm_equal(audio, read_wav(wav_dec), f"{ch}-channel roundtrip")


@test_case(tier=2, feature="F12", name="extreme_blocksizes_16_to_65535_and_bounds")
def test_extreme_blocksizes_16_to_65535_and_bounds(ctx: TestContext) -> None:
    # Subset blocksizes at 44.1 kHz: 16, 17, 33, 192, 4608
    audio_44k = gen_multitone(sample_rate=44100, bps=16, channels=2, num_samples=8192)
    wav_44k = write_wav(ctx.tmp_dir / "bs_44k.wav", audio_44k)
    md5_44k = pcm_md5_hex(audio_44k)

    for bs in (16, 17, 33, 192, 4608):
        out = ctx.tmp_dir / f"bs44k_{bs}.flac"
        assert_cmd_ok(ctx.run_target_flac(["-s", "-b", str(bs), "-o", out, wav_44k]), f"44.1kHz -b {bs}")
        si = parse_streaminfo(out)
        assert (si.min_blocksize, si.max_blocksize) == (bs, bs)
        assert si.md5sum == md5_44k
        assert_pcm_equal(audio_44k, decode_to_pcm_via_oracle(ctx.oracle_flac, out, ctx.tmp_dir), f"44.1kHz -b {bs}")

    # 16384 is subset at 96 kHz, requires --lax at 44.1 kHz
    audio_96k = gen_multitone(sample_rate=96000, bps=16, channels=1, num_samples=20000)
    wav_96k = write_wav(ctx.tmp_dir / "bs_96k.wav", audio_96k)
    out_96k_16k = ctx.tmp_dir / "bs96k_16384.flac"
    assert_cmd_ok(ctx.run_target_flac(["-s", "-b", "16384", "-o", out_96k_16k, wav_96k]), "96kHz subset -b 16384")
    assert parse_streaminfo(out_96k_16k).max_blocksize == 16384
    assert_pcm_equal(audio_96k, decode_to_pcm_via_oracle(ctx.oracle_flac, out_96k_16k, ctx.tmp_dir), "96kHz -b 16384")

    # --lax blocksizes at 44.1 kHz: 16384, 32768, 65535
    audio_long = gen_sine(sample_rate=44100, bps=16, channels=1, num_samples=70000)
    wav_long = write_wav(ctx.tmp_dir / "bs_long.wav", audio_long)
    md5_long = pcm_md5_hex(audio_long)
    for bs in (16384, 32768, 65535):
        out = ctx.tmp_dir / f"bs_lax_{bs}.flac"
        assert_cmd_ok(
            ctx.run_target_flac(["-s", "--lax", "-b", str(bs), "-o", out, wav_long]),
            f"--lax -b {bs}",
        )
        si = parse_streaminfo(out)
        assert (si.min_blocksize, si.max_blocksize) == (bs, bs)
        assert si.md5sum == md5_long
        assert_pcm_equal(audio_long, decode_to_pcm_via_oracle(ctx.oracle_flac, out, ctx.tmp_dir), f"--lax -b {bs}")

    # Invalid out-of-range blocksizes 15 and 65536 rejected even with --lax
    for bad_bs in (15, 65536):
        assert_cmd_fail(
            ctx.run_target_flac(["-s", "--lax", "-b", str(bad_bs), "-o", ctx.tmp_dir / f"bad_{bad_bs}.flac", wav_44k]),
            f"out-of-range blocksize {bad_bs} must fail",
        )


@test_case(tier=2, feature="F13", name="wasted_bits_constant_and_identical_32bit_stereo")
def test_wasted_bits_constant_and_identical_32bit_stereo(ctx: TestContext) -> None:
    # 1. All-zero silence & constant non-zero
    for label, val in [("zero", 0), ("const_pos", 12345), ("const_neg", -32768)]:
        audio = gen_constant(sample_rate=44100, bps=16, channels=2, num_samples=4096, value=val)
        wav = write_wav(ctx.tmp_dir / f"{label}.wav", audio)
        flac = ctx.tmp_dir / f"{label}.flac"
        assert_cmd_ok(ctx.run_target_flac(["-s", "-o", flac, wav]), f"encode {label}")
        assert parse_streaminfo(flac).md5sum == pcm_md5_hex(audio)
        assert_pcm_equal(audio, decode_to_pcm_via_oracle(ctx.oracle_flac, flac, ctx.tmp_dir), label)

    # 2. 16-bit with 8 wasted bits and 15 wasted bits (1-bit effective)
    for wb in (8, 15):
        audio_wb = gen_wasted_bits(sample_rate=44100, bps=16, channels=1, num_samples=4096, wasted_bits=wb, seed=99)
        wav_wb = write_wav(ctx.tmp_dir / f"wb_{wb}.wav", audio_wb)
        flac_wb = ctx.tmp_dir / f"wb_{wb}.flac"
        assert_cmd_ok(ctx.run_target_flac(["-s", "-o", flac_wb, wav_wb]), f"encode wasted_bits={wb}")
        assert parse_streaminfo(flac_wb).md5sum == pcm_md5_hex(audio_wb)
        assert_pcm_equal(audio_wb, decode_to_pcm_via_oracle(ctx.oracle_flac, flac_wb, ctx.tmp_dir), f"wb={wb}")

        ana = ctx.tmp_dir / f"wb_{wb}.ana"
        assert_cmd_ok(ctx.run_target_flac(["-a", "-s", "-o", ana, flac_wb]), f"analyze wb={wb}")
        assert f"wasted_bits={wb}" in ana.read_text(encoding="utf-8", errors="replace"), (
            f"Expected wasted_bits={wb} in analysis output"
        )

    # 3. 32-bit identical stereo (L == R -> side channel is all zero CONSTANT)
    mono32 = gen_multitone(sample_rate=48000, bps=32, channels=1, num_samples=4096)
    ident_stereo32 = PcmAudio(sample_rate=48000, bps=32, channels=2, samples=[mono32.samples[0], list(mono32.samples[0])])
    wav_id = write_wav(ctx.tmp_dir / "ident32.wav", ident_stereo32, extensible=True)
    flac_id = ctx.tmp_dir / "ident32.flac"
    assert_cmd_ok(ctx.run_target_flac(["-s", "-8", "-m", "-o", flac_id, wav_id]), "encode 32-bit L==R stereo")
    assert parse_streaminfo(flac_id).md5sum == pcm_md5_hex(ident_stereo32)
    assert_pcm_equal(ident_stereo32, decode_to_pcm_via_oracle(ctx.oracle_flac, flac_id, ctx.tmp_dir), "32-bit L==R")


@test_case(tier=2, feature="F12", name="uncommon_sample_rates_1hz_to_1048575hz")
def test_uncommon_sample_rates_1hz_to_1048575hz(ctx: TestContext) -> None:
    rates = [
        (1, False),
        (8000, False),
        (11025, False),
        (22050, False),
        (44100, False),
        (48001, False),
        (96000, False),
        (192000, False),
        (655350, False),
        (65536, True),
        (1048575, True),
    ]
    for sr, need_lax in rates:
        audio = gen_sine(sample_rate=sr, bps=16, channels=1, num_samples=1152, freq_hz=max(1.0, min(440.0, sr / 4.0)))
        raw_in = write_raw(ctx.tmp_dir / f"sr_{sr}.raw", audio, endian="little", signed=True)
        flac_out = ctx.tmp_dir / f"sr_{sr}.flac"
        args = [
            "-s",
            "-b",
            "1152",
            "--force-raw-format",
            "--endian=little",
            "--sign=signed",
            "--channels=1",
            "--bps=16",
            f"--sample-rate={sr}",
            "-o",
            flac_out,
            raw_in,
        ]
        if need_lax:
            args.insert(1, "--lax")

        assert_cmd_ok(ctx.run_target_flac(args), f"encode sr={sr} lax={need_lax}")
        si = parse_streaminfo(flac_out)
        assert si.sample_rate == sr and si.total_samples == 1152
        assert si.md5sum == pcm_md5_hex(audio)

        raw_dec = ctx.tmp_dir / f"sr_{sr}_dec.raw"
        assert_cmd_ok(
            ctx.run_target_flac(
                ["-d", "-s", "--force-raw-format", "--endian=little", "--sign=signed", "-o", raw_dec, flac_out]
            ),
            f"decode sr={sr}",
        )
        assert raw_in.read_bytes() == raw_dec.read_bytes(), f"PCM mismatch for sr={sr}"

    # Verify 65536 and 1048575 require --lax (fail without --lax), and 1048576 fails even with --lax
    raw_dummy = ctx.tmp_dir / "sr_44100.raw"
    for non_subset_sr in (65536, 1048575):
        assert_cmd_fail(
            ctx.run_target_flac(
                [
                    "-s",
                    "-b",
                    "1152",
                    "--force-raw-format",
                    "--endian=little",
                    "--sign=signed",
                    "--channels=1",
                    "--bps=16",
                    f"--sample-rate={non_subset_sr}",
                    "-o",
                    ctx.tmp_dir / f"fail_sr_{non_subset_sr}.flac",
                    raw_dummy,
                ]
            ),
            f"sr={non_subset_sr} without --lax must fail",
        )

    assert_cmd_fail(
        ctx.run_target_flac(
            [
                "-s",
                "--lax",
                "-b",
                "1152",
                "--force-raw-format",
                "--endian=little",
                "--sign=signed",
                "--channels=1",
                "--bps=16",
                "--sample-rate=1048576",
                "-o",
                ctx.tmp_dir / "fail_sr_overflow.flac",
                raw_dummy,
            ]
        ),
        "sr=1048576 exceeds 20-bit max sample rate",
    )


@test_case(tier=2, feature="F14", name="extreme_audio_shapes_and_quiet_replaygain")
def test_extreme_audio_shapes_and_quiet_replaygain(ctx: TestContext) -> None:
    shapes = [
        ("one_sample", gen_sine(sample_rate=44100, bps=16, channels=2, num_samples=1)),
        ("sixteen_samples", gen_multitone(sample_rate=44100, bps=16, channels=2, num_samples=16)),
        ("full_scale", gen_full_scale_deflection(sample_rate=44100, bps=16, channels=2, num_samples=4096)),
        ("alt_minmax", gen_alternating_minmax(sample_rate=44100, bps=16, channels=2, num_samples=4096)),
        ("impulses", gen_impulses(sample_rate=44100, bps=24, channels=2, num_samples=4096)),
        ("quiet", gen_quiet(sample_rate=44100, bps=16, channels=2, num_samples=44100, max_abs=3, seed=7)),
    ]

    for label, audio in shapes:
        wav_in = write_wav(ctx.tmp_dir / f"shape_{label}.wav", audio)
        flac_out = ctx.tmp_dir / f"shape_{label}.flac"
        extra = ["--replay-gain"] if label == "quiet" else []
        assert_cmd_ok(ctx.run_target_flac(["-s", "-8", *extra, "-o", flac_out, wav_in]), f"encode {label}")
        si = parse_streaminfo(flac_out)
        assert si.total_samples == audio.num_samples
        assert si.md5sum == pcm_md5_hex(audio)
        assert_pcm_equal(audio, decode_to_pcm_via_oracle(ctx.oracle_flac, flac_out, ctx.tmp_dir), label)

        if label == "quiet":
            tags = ctx.run_oracle_metaflac(["--show-tag=REPLAYGAIN_TRACK_GAIN", flac_out])
            assert_cmd_ok(tags, "quiet RG tag")
            assert "REPLAYGAIN_TRACK_GAIN=" in tags.stdout_text

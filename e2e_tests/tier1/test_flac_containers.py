"""Tier 1: `flac` Container I/O & Ogg FLAC (F19, F32, F33).

Tests WAV (WAVE_FORMAT_PCM & WAVE_FORMAT_EXTENSIBLE + channel masks), RF64,
Wave64 (.w64), AIFF, AIFF-C (NONE & sowt), RAW PCM (endian, sign, channels,
bps, sample-rate, --input-size on stdin), all 8 --force-*-format decode flags,
FLAC-to-FLAC re-encoding, and Ogg FLAC (--ogg, --serial-number, .oga auto-detect,
and --ogg via stdin).
"""

from __future__ import annotations

import struct

from lib import (
    DEFAULT_WAV_CHANNEL_MASKS,
    W64_RIFF_GUID,
    TestContext,
    assert_cmd_fail,
    assert_cmd_ok,
    assert_pcm_equal,
    decode_to_pcm_via_oracle,
    gen_multitone,
    gen_sine,
    parse_streaminfo,
    pcm_md5_hex,
    read_aifc,
    read_aiff,
    read_raw,
    read_rf64,
    read_w64,
    read_wav,
    test_case,
    write_aifc,
    write_aiff,
    write_raw,
    write_rf64,
    write_w64,
    write_wav,
)


@test_case(tier=1, feature="F32", name="wav_pcm_and_extensible_roundtrip")
def test_wav_pcm_and_extensible_roundtrip(ctx: TestContext) -> None:
    # 16-bit stereo legacy WAVE_FORMAT_PCM
    audio16 = gen_multitone(sample_rate=44100, bps=16, channels=2, num_samples=6000)
    wav_pcm = write_wav(ctx.tmp_dir / "pcm16.wav", audio16, extensible=False)
    flac16 = ctx.tmp_dir / "pcm16.flac"
    assert_cmd_ok(ctx.run_target_flac(["-s", "-o", flac16, wav_pcm]), "encode legacy WAV")
    assert parse_streaminfo(flac16).md5sum == pcm_md5_hex(audio16)

    dec16 = ctx.tmp_dir / "pcm16_dec.wav"
    assert_cmd_ok(ctx.run_target_flac(["-d", "-s", "-o", dec16, flac16]), "decode legacy WAV")
    assert_pcm_equal(audio16, read_wav(dec16), "legacy WAV roundtrip")

    # 24-bit 6-channel WAVE_FORMAT_EXTENSIBLE with explicit channel mask
    audio24_6ch = gen_sine(sample_rate=48000, bps=24, channels=6, num_samples=4096)
    mask_6ch = DEFAULT_WAV_CHANNEL_MASKS[6]
    wav_ext = write_wav(ctx.tmp_dir / "ext24_6ch.wav", audio24_6ch, extensible=True, channel_mask=mask_6ch)
    flac_ext = ctx.tmp_dir / "ext24_6ch.flac"
    assert_cmd_ok(ctx.run_target_flac(["-s", "-o", flac_ext, wav_ext]), "encode extensible 6ch WAV")
    si = parse_streaminfo(flac_ext)
    assert (si.sample_rate, si.channels, si.bps, si.total_samples) == (48000, 6, 24, 4096)
    assert si.md5sum == pcm_md5_hex(audio24_6ch)

    # Verify WAVEFORMATEXTENSIBLE_CHANNEL_MASK tag was recorded
    tag_res = ctx.run_oracle_metaflac(["--show-tag=WAVEFORMATEXTENSIBLE_CHANNEL_MASK", flac_ext])
    assert_cmd_ok(tag_res, "show channel mask tag")
    assert f"0x{mask_6ch:04X}".lower() in tag_res.stdout_text.lower()

    dec_ext = ctx.tmp_dir / "ext24_6ch_dec.wav"
    assert_cmd_ok(ctx.run_target_flac(["-d", "-s", "-o", dec_ext, flac_ext]), "decode extensible 6ch WAV")
    assert_pcm_equal(audio24_6ch, read_wav(dec_ext), "extensible 6ch WAV roundtrip")


@test_case(tier=1, feature="F32", name="rf64_and_wave64_roundtrip")
def test_rf64_and_wave64_roundtrip(ctx: TestContext) -> None:
    audio = gen_multitone(sample_rate=48000, bps=24, channels=2, num_samples=4096)

    # RF64
    rf64_in = write_rf64(ctx.tmp_dir / "in.rf64", audio)
    rf64_flac = ctx.tmp_dir / "rf64.flac"
    assert_cmd_ok(ctx.run_target_flac(["-s", "-o", rf64_flac, rf64_in]), "encode RF64")
    assert parse_streaminfo(rf64_flac).md5sum == pcm_md5_hex(audio)

    rf64_out = ctx.tmp_dir / "out.rf64"
    assert_cmd_ok(ctx.run_target_flac(["-d", "-s", "--force-rf64-format", "-o", rf64_out, rf64_flac]), "decode RF64")
    assert rf64_out.read_bytes()[:4] == b"RF64"
    assert_pcm_equal(audio, read_rf64(rf64_out), "RF64 roundtrip")

    # Wave64 (.w64)
    w64_in = write_w64(ctx.tmp_dir / "in.w64", audio)
    w64_flac = ctx.tmp_dir / "w64.flac"
    assert_cmd_ok(ctx.run_target_flac(["-s", "-o", w64_flac, w64_in]), "encode Wave64")
    assert parse_streaminfo(w64_flac).md5sum == pcm_md5_hex(audio)

    w64_out = ctx.tmp_dir / "out.w64"
    assert_cmd_ok(ctx.run_target_flac(["-d", "-s", "--force-wave64-format", "-o", w64_out, w64_flac]), "decode Wave64")
    assert w64_out.read_bytes()[:16] == W64_RIFF_GUID
    assert_pcm_equal(audio, read_w64(w64_out), "Wave64 roundtrip")


@test_case(tier=1, feature="F32", name="aiff_and_aifc_none_sowt_roundtrip")
def test_aiff_and_aifc_none_sowt_roundtrip(ctx: TestContext) -> None:
    audio = gen_multitone(sample_rate=44100, bps=16, channels=2, num_samples=5000)

    # AIFF
    aiff_in = write_aiff(ctx.tmp_dir / "in.aiff", audio)
    aiff_flac = ctx.tmp_dir / "aiff.flac"
    assert_cmd_ok(ctx.run_target_flac(["-s", "-o", aiff_flac, aiff_in]), "encode AIFF")
    assert parse_streaminfo(aiff_flac).md5sum == pcm_md5_hex(audio)
    aiff_out = ctx.tmp_dir / "out.aiff"
    assert_cmd_ok(ctx.run_target_flac(["-d", "-s", "--force-aiff-format", "-o", aiff_out, aiff_flac]), "decode AIFF")
    assert_pcm_equal(audio, read_aiff(aiff_out), "AIFF roundtrip")

    # AIFF-C NONE (big-endian)
    aifc_none_in = write_aifc(ctx.tmp_dir / "in_none.aifc", audio, compression=b"NONE", include_fver=True)
    aifc_none_flac = ctx.tmp_dir / "aifc_none.flac"
    assert_cmd_ok(ctx.run_target_flac(["-s", "-o", aifc_none_flac, aifc_none_in]), "encode AIFF-C NONE")
    assert parse_streaminfo(aifc_none_flac).md5sum == pcm_md5_hex(audio)
    aifc_none_out = ctx.tmp_dir / "out_none.aifc"
    assert_cmd_ok(
        ctx.run_target_flac(["-d", "-s", "--force-aiff-c-none-format", "-o", aifc_none_out, aifc_none_flac]),
        "decode AIFF-C NONE",
    )
    assert_pcm_equal(audio, read_aifc(aifc_none_out), "AIFF-C NONE roundtrip")

    # AIFF-C sowt (little-endian)
    aifc_sowt_in = write_aifc(ctx.tmp_dir / "in_sowt.aifc", audio, compression=b"sowt", include_fver=True)
    aifc_sowt_flac = ctx.tmp_dir / "aifc_sowt.flac"
    assert_cmd_ok(ctx.run_target_flac(["-s", "-o", aifc_sowt_flac, aifc_sowt_in]), "encode AIFF-C sowt")
    assert parse_streaminfo(aifc_sowt_flac).md5sum == pcm_md5_hex(audio)
    aifc_sowt_out = ctx.tmp_dir / "out_sowt.aifc"
    assert_cmd_ok(
        ctx.run_target_flac(["-d", "-s", "--force-aiff-c-sowt-format", "-o", aifc_sowt_out, aifc_sowt_flac]),
        "decode AIFF-C sowt",
    )
    assert_pcm_equal(audio, read_aifc(aifc_sowt_out), "AIFF-C sowt roundtrip")


@test_case(tier=1, feature="F32", name="raw_pcm_variants_and_input_size_stdin")
def test_raw_pcm_variants_and_input_size_stdin(ctx: TestContext) -> None:
    configs = [
        ("le_s16", 16, 2, "little", True),
        ("be_s16", 16, 2, "big", True),
        ("le_u8", 8, 1, "little", False),
        ("be_u16", 16, 1, "big", False),
        ("le_s24", 24, 2, "little", True),
    ]
    for label, bps, ch, endian, signed in configs:
        audio = gen_multitone(sample_rate=44100, bps=bps, channels=ch, num_samples=3000)
        raw_in = write_raw(ctx.tmp_dir / f"{label}.raw", audio, endian=endian, signed=signed)
        flac_out = ctx.tmp_dir / f"{label}.flac"
        sign_str = "signed" if signed else "unsigned"

        assert_cmd_ok(
            ctx.run_target_flac(
                [
                    "-s",
                    "--force-raw-format",
                    f"--endian={endian}",
                    f"--sign={sign_str}",
                    f"--channels={ch}",
                    f"--bps={bps}",
                    "--sample-rate=44100",
                    "-o",
                    flac_out,
                    raw_in,
                ]
            ),
            f"encode raw {label}",
        )
        assert parse_streaminfo(flac_out).md5sum == pcm_md5_hex(audio), f"MD5 mismatch on {label}"

        raw_dec = ctx.tmp_dir / f"{label}_dec.raw"
        assert_cmd_ok(
            ctx.run_target_flac(
                ["-d", "-s", "--force-raw-format", f"--endian={endian}", f"--sign={sign_str}", "-o", raw_dec, flac_out]
            ),
            f"decode raw {label}",
        )
        assert raw_in.read_bytes() == raw_dec.read_bytes(), f"Raw bytes mismatch on {label}"
        assert_pcm_equal(
            audio,
            read_raw(raw_dec, sample_rate=44100, bps=bps, channels=ch, endian=endian, signed=signed),
            f"raw PCM {label}",
        )

    # --input-size on RAW stdin
    audio_stdin = gen_sine(sample_rate=44100, bps=16, channels=2, num_samples=4096)
    raw_path = write_raw(ctx.tmp_dir / "stdin.raw", audio_stdin, endian="little", signed=True)
    raw_bytes = raw_path.read_bytes()
    flac_stdin = ctx.tmp_dir / "stdin_raw.flac"
    assert_cmd_ok(
        ctx.run_target_flac(
            [
                "-s",
                "--force-raw-format",
                "--endian=little",
                "--sign=signed",
                "--channels=2",
                "--bps=16",
                "--sample-rate=44100",
                f"--input-size={len(raw_bytes)}",
                "-o",
                flac_stdin,
                "-",
            ],
            stdin_bytes=raw_bytes,
        ),
        "encode RAW stdin with --input-size",
    )
    si = parse_streaminfo(flac_stdin)
    assert si.total_samples == 4096
    assert si.md5sum == pcm_md5_hex(audio_stdin)


@test_case(tier=1, feature="F32", name="all_8_force_format_decode_flags")
def test_all_8_force_format_decode_flags(ctx: TestContext) -> None:
    audio = gen_multitone(sample_rate=44100, bps=16, channels=2, num_samples=4096)
    wav_in = write_wav(ctx.tmp_dir / "src.wav", audio)
    flac_path = ctx.tmp_dir / "src.flac"
    assert_cmd_ok(ctx.run_target_flac(["-s", "-o", flac_path, wav_in]), "encode base")

    # 1. --force-raw-format
    out_raw = ctx.tmp_dir / "f_raw.bin"
    assert_cmd_ok(
        ctx.run_target_flac(
            ["-d", "-s", "--force-raw-format", "--endian=little", "--sign=signed", "-o", out_raw, flac_path]
        ),
        "--force-raw-format",
    )
    assert out_raw.stat().st_size == 4096 * 2 * 2
    assert_pcm_equal(audio, read_raw(out_raw, sample_rate=44100, bps=16, channels=2, endian="little", signed=True))

    # 2. --force-aiff-format
    out_aiff = ctx.tmp_dir / "f_aiff.bin"
    assert_cmd_ok(ctx.run_target_flac(["-d", "-s", "--force-aiff-format", "-o", out_aiff, flac_path]), "--force-aiff")
    hdr = out_aiff.read_bytes()[:12]
    assert hdr[:4] == b"FORM" and hdr[8:12] == b"AIFF"
    assert_pcm_equal(audio, read_aiff(out_aiff))

    # 3. --force-rf64-format
    out_rf64 = ctx.tmp_dir / "f_rf64.bin"
    assert_cmd_ok(ctx.run_target_flac(["-d", "-s", "--force-rf64-format", "-o", out_rf64, flac_path]), "--force-rf64")
    hdr = out_rf64.read_bytes()[:12]
    assert hdr[:4] == b"RF64" and hdr[4:8] == b"\xff\xff\xff\xff" and hdr[8:12] == b"WAVE"
    assert_pcm_equal(audio, read_rf64(out_rf64))

    # 4. --force-wave64-format
    out_w64 = ctx.tmp_dir / "f_w64.bin"
    assert_cmd_ok(ctx.run_target_flac(["-d", "-s", "--force-wave64-format", "-o", out_w64, flac_path]), "--force-w64")
    assert out_w64.read_bytes()[:16] == W64_RIFF_GUID
    assert_pcm_equal(audio, read_w64(out_w64))

    # 5. --force-legacy-wave-format (wFormatTag == 0x0001)
    out_lwav = ctx.tmp_dir / "f_lwav.bin"
    assert_cmd_ok(
        ctx.run_target_flac(["-d", "-s", "--force-legacy-wave-format", "-o", out_lwav, flac_path]),
        "--force-legacy-wave-format",
    )
    lwav_bytes = out_lwav.read_bytes()
    assert lwav_bytes[:4] == b"RIFF" and lwav_bytes[8:12] == b"WAVE"
    fmt_pos = lwav_bytes.index(b"fmt ")
    w_format_tag = struct.unpack_from("<H", lwav_bytes, fmt_pos + 8)[0]
    assert w_format_tag == 0x0001, f"Expected legacy wFormatTag 0x0001, got 0x{w_format_tag:04X}"
    assert_pcm_equal(audio, read_wav(out_lwav))

    # 6. --force-extensible-wave-format (wFormatTag == 0xFFFE)
    out_ewav = ctx.tmp_dir / "f_ewav.bin"
    assert_cmd_ok(
        ctx.run_target_flac(["-d", "-s", "--force-extensible-wave-format", "-o", out_ewav, flac_path]),
        "--force-extensible-wave-format",
    )
    ewav_bytes = out_ewav.read_bytes()
    assert ewav_bytes[:4] == b"RIFF" and ewav_bytes[8:12] == b"WAVE"
    fmt_pos = ewav_bytes.index(b"fmt ")
    w_format_tag = struct.unpack_from("<H", ewav_bytes, fmt_pos + 8)[0]
    assert w_format_tag == 0xFFFE, f"Expected extensible wFormatTag 0xFFFE, got 0x{w_format_tag:04X}"
    assert_pcm_equal(audio, read_wav(out_ewav))

    # 7. --force-aiff-c-none-format
    out_none = ctx.tmp_dir / "f_aifc_none.bin"
    assert_cmd_ok(
        ctx.run_target_flac(["-d", "-s", "--force-aiff-c-none-format", "-o", out_none, flac_path]),
        "--force-aiff-c-none-format",
    )
    none_bytes = out_none.read_bytes()
    assert none_bytes[:4] == b"FORM" and none_bytes[8:12] == b"AIFC" and b"NONE" in none_bytes[:80]
    assert_pcm_equal(audio, read_aifc(out_none))

    # 8. --force-aiff-c-sowt-format
    out_sowt = ctx.tmp_dir / "f_aifc_sowt.bin"
    assert_cmd_ok(
        ctx.run_target_flac(["-d", "-s", "--force-aiff-c-sowt-format", "-o", out_sowt, flac_path]),
        "--force-aiff-c-sowt-format",
    )
    sowt_bytes = out_sowt.read_bytes()
    assert sowt_bytes[:4] == b"FORM" and sowt_bytes[8:12] == b"AIFC" and b"sowt" in sowt_bytes[:80]
    assert_pcm_equal(audio, read_aifc(out_sowt))


@test_case(tier=1, feature="F33", name="flac_to_flac_reencode_preserves_pcm_and_tags")
def test_flac_to_flac_reencode_preserves_pcm_and_tags(ctx: TestContext) -> None:
    audio = gen_multitone(sample_rate=44100, bps=16, channels=2, num_samples=8192)
    wav_in = write_wav(ctx.tmp_dir / "orig.wav", audio)
    flac_v0 = ctx.tmp_dir / "v0.flac"
    flac_v8 = ctx.tmp_dir / "v8.flac"

    assert_cmd_ok(
        ctx.run_target_flac(["-s", "-0", "-T", "TITLE=Original Track", "-T", "ARTIST=Test Artist", "-o", flac_v0, wav_in]),
        "encode initial -0 FLAC",
    )
    assert_cmd_ok(ctx.run_target_flac(["-s", "-8", "-o", flac_v8, flac_v0]), "re-encode FLAC->FLAC -8")

    si0 = parse_streaminfo(flac_v0)
    si8 = parse_streaminfo(flac_v8)
    assert si8.md5sum == si0.md5sum == pcm_md5_hex(audio)
    assert si8.total_samples == 8192

    # Verify Vorbis comments preserved across FLAC->FLAC re-encode
    tags = ctx.run_oracle_metaflac(["--show-all-tags", flac_v8])
    assert_cmd_ok(tags, "inspect tags after re-encode")
    assert "TITLE=Original Track" in tags.stdout_text
    assert "ARTIST=Test Artist" in tags.stdout_text

    # Verify PCM lossless via oracle decode
    assert_pcm_equal(audio, decode_to_pcm_via_oracle(ctx.oracle_flac, flac_v8, ctx.tmp_dir))


@test_case(tier=1, feature="F19", name="ogg_flac_encode_serial_autodetect_and_stdin")
def test_ogg_flac_encode_serial_autodetect_and_stdin(ctx: TestContext) -> None:
    audio = gen_multitone(sample_rate=44100, bps=16, channels=2, num_samples=8192)
    wav_in = write_wav(ctx.tmp_dir / "ogg_src.wav", audio)

    # Encode with --ogg and explicit --serial-number (default extension .oga)
    serial = 0x00123456
    assert_cmd_ok(
        ctx.run_target_flac(["-s", "--ogg", f"--serial-number={serial}", wav_in]),
        "encode --ogg default .oga",
    )
    oga_path = ctx.tmp_dir / "ogg_src.oga"
    assert oga_path.is_file(), "Expected default .oga output file when encoding with --ogg"

    oga_bytes = oga_path.read_bytes()
    assert oga_bytes[:4] == b"OggS", "Expected OggS page magic"
    got_serial = struct.unpack_from("<I", oga_bytes, 14)[0]
    assert got_serial == serial, f"Expected Ogg serial 0x{serial:08x}, got 0x{got_serial:08x}"

    # Decode .oga WITHOUT --ogg (auto-detected by extension)
    dec_auto = ctx.tmp_dir / "dec_auto.wav"
    assert_cmd_ok(ctx.run_target_flac(["-d", "-s", "-o", dec_auto, oga_path]), "decode .oga auto-detect")
    assert_pcm_equal(audio, read_wav(dec_auto), ".oga auto-detect decode")

    # Decode .oga WITH --ogg
    dec_explicit = ctx.tmp_dir / "dec_explicit.wav"
    assert_cmd_ok(ctx.run_target_flac(["-d", "-s", "--ogg", "-o", dec_explicit, oga_path]), "decode .oga --ogg")
    assert_pcm_equal(audio, read_wav(dec_explicit), ".oga explicit --ogg decode")

    # Test .oga via stdin WITH --ogg succeeds, WITHOUT --ogg fails
    assert_cmd_ok(ctx.run_target_flac(["-t", "-s", "--ogg", "-"], stdin_bytes=oga_bytes), "test Ogg stdin --ogg")
    assert_cmd_fail(ctx.run_target_flac(["-t", "-s", "-"], stdin_bytes=oga_bytes), "test Ogg stdin without --ogg fails")

    # Cross-verify Ogg FLAC decodes cleanly via C oracle
    assert_pcm_equal(audio, decode_to_pcm_via_oracle(ctx.oracle_flac, oga_path, ctx.tmp_dir, ogg=True))

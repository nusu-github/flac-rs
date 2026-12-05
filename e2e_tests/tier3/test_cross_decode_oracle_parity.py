"""Tier 3: Bidirectional cross-decode parity, golden FNV-1a hashes, metaflac parity,
and compression monotonicity sanity checks against the C reference oracle.

Pure Python 3.12 stdlib + `lib` only; strictly opaque-box CLI testing.
"""

from __future__ import annotations

import re
from pathlib import Path

from lib import (
    PcmAudio,
    TestContext,
    TestSuite,
    assert_cmd_ok,
    assert_pcm_equal,
    decode_to_pcm_via_oracle,
    fnv1a_64,
    gen_cuesheet,
    gen_full_scale_deflection,
    gen_multitone,
    gen_png,
    gen_prng_noise,
    gen_sine,
    gen_wasted_bits,
    parse_streaminfo,
    pcm_md5_hex,
    pcm_to_flac_md5_bytes,
    test_case,
    write_wav,
)

PRESETS = ("-0", "-3", "-5", "-8")

# Deduplicated (bps, channels) matrix covering:
# - All 6 bit depths (8, 12, 16, 20, 24, 32) x stereo (2ch)
# - All 5 channel counts (1, 2, 4, 6, 8) x 16-bit
# - Multi-axis extremes across every bit depth and channel count
CROSS_DECODE_MATRIX: list[tuple[int, int]] = [
    # 6 bit depths x stereo
    (8, 2),
    (12, 2),
    (16, 2),
    (20, 2),
    (24, 2),
    (32, 2),
    # 5 channel counts x 16-bit (16, 2 already above)
    (16, 1),
    (16, 4),
    (16, 6),
    (16, 8),
    # Multi-axis extremes
    (8, 8),
    (12, 4),
    (12, 6),
    (20, 6),
    (24, 6),
    (24, 8),
    (32, 1),
    (32, 8),
]


def _make_matrix_audio(bps: int, channels: int, num_samples: int = 2048) -> PcmAudio:
    """Create deterministic rich multitone audio for a given (bps, channels)."""
    return gen_multitone(
        sample_rate=44100,
        bps=bps,
        channels=channels,
        num_samples=num_samples,
        freqs_hz=(220.0, 587.33, 1318.5, 3520.0),
        amplitude=0.75,
    )


def _verify_bidirectional_cross_decode(
    ctx: TestContext,
    orig: PcmAudio,
    bps: int,
    channels: int,
    preset: str,
) -> None:
    """Verify Target->Oracle and Oracle->Target lossless cross-decode parity."""
    work = ctx.mktemp_dir(f"xdec_{bps}b_{channels}ch_{preset.lstrip('-')}_")
    in_wav = work / "input.wav"
    write_wav(in_wav, orig)

    orig_md5_bytes = pcm_to_flac_md5_bytes(orig)
    orig_md5 = pcm_md5_hex(orig)
    orig_fnv = fnv1a_64(orig_md5_bytes)
    label = f"bps={bps}, ch={channels}, preset={preset}"

    # Direction A: Target encodes -> C oracle decodes
    target_flac = work / "target.flac"
    res_ta = ctx.run_target_flac([preset, "-f", "-s", "-o", target_flac, in_wav])
    assert_cmd_ok(res_ta, f"Target encode failed ({label})")

    si_a = parse_streaminfo(target_flac)
    assert si_a.bps == bps, f"{label}: target STREAMINFO bps={si_a.bps}, expected {bps}"
    assert si_a.channels == channels, f"{label}: target STREAMINFO ch={si_a.channels}, expected {channels}"
    assert si_a.total_samples == orig.num_samples, (
        f"{label}: target STREAMINFO total_samples={si_a.total_samples}, expected {orig.num_samples}"
    )
    assert si_a.md5sum == orig_md5, f"{label}: target STREAMINFO md5={si_a.md5sum}, expected {orig_md5}"

    dec_a_dir = work / "dec_a"
    dec_a_dir.mkdir()
    decoded_a = decode_to_pcm_via_oracle(ctx.oracle_flac, target_flac, dec_a_dir)
    assert_pcm_equal(orig, decoded_a, label=f"Target->Oracle {label}")
    assert pcm_md5_hex(decoded_a) == orig_md5, f"Target->Oracle MD5 mismatch ({label})"
    assert fnv1a_64(pcm_to_flac_md5_bytes(decoded_a)) == orig_fnv, (
        f"Target->Oracle FNV-1a mismatch ({label})"
    )

    # Direction B: C oracle encodes -> Target decodes
    oracle_flac = work / "oracle.flac"
    res_ob = ctx.run_oracle_flac([preset, "-f", "-s", "-o", oracle_flac, in_wav])
    assert_cmd_ok(res_ob, f"Oracle encode failed ({label})")

    si_b = parse_streaminfo(oracle_flac)
    assert si_b.md5sum == orig_md5, f"{label}: oracle STREAMINFO md5={si_b.md5sum}, expected {orig_md5}"

    dec_b_dir = work / "dec_b"
    dec_b_dir.mkdir()
    decoded_b = decode_to_pcm_via_oracle(ctx.target_flac, oracle_flac, dec_b_dir)
    assert_pcm_equal(orig, decoded_b, label=f"Oracle->Target {label}")
    assert pcm_md5_hex(decoded_b) == orig_md5, f"Oracle->Target MD5 mismatch ({label})"
    assert fnv1a_64(pcm_to_flac_md5_bytes(decoded_b)) == orig_fnv, (
        f"Oracle->Target FNV-1a mismatch ({label})"
    )


def register_tests(suite: TestSuite) -> None:
    """Register parameterized bidirectional cross-decode parity matrix tests."""
    for bps, channels in CROSS_DECODE_MATRIX:
        def _make_fn(b: int, ch: int):
            def _test(ctx: TestContext) -> None:
                orig = _make_matrix_audio(b, ch, num_samples=2048)
                for preset in PRESETS:
                    _verify_bidirectional_cross_decode(ctx, orig, b, ch, preset)

            return _test

        suite.register(
            tier=3,
            feature="F23",
            name=f"cross_decode_parity_{bps}bit_{channels}ch_all_presets",
            fn=_make_fn(bps, channels),
        )


def _verify_golden_fnv1a_signal(ctx: TestContext, sig_name: str, orig: PcmAudio) -> None:
    """Check FNV-1a 64-bit and MD5 across all 3 encode/decode paths vs original PCM."""
    work = ctx.mktemp_dir(f"fnv_{sig_name}_{orig.bps}b_")
    in_wav = work / "in.wav"
    write_wav(in_wav, orig)

    orig_bytes = pcm_to_flac_md5_bytes(orig)
    orig_fnv = fnv1a_64(orig_bytes)
    orig_md5 = pcm_md5_hex(orig)
    label = f"{sig_name} ({orig.bps}b, {orig.channels}ch)"

    # Target encode
    t_flac = work / "target.flac"
    assert_cmd_ok(ctx.run_target_flac(["-5", "-f", "-s", "-o", t_flac, in_wav]), f"Target encode {label}")
    assert parse_streaminfo(t_flac).md5sum == orig_md5, f"Target STREAMINFO MD5 mismatch ({label})"

    # Oracle encode
    o_flac = work / "oracle.flac"
    assert_cmd_ok(ctx.run_oracle_flac(["-5", "-f", "-s", "-o", o_flac, in_wav]), f"Oracle encode {label}")
    assert parse_streaminfo(o_flac).md5sum == orig_md5, f"Oracle STREAMINFO MD5 mismatch ({label})"

    # 1. Target-encoded -> Oracle-decoded
    d1 = work / "t2o"
    d1.mkdir()
    pcm_t2o = decode_to_pcm_via_oracle(ctx.oracle_flac, t_flac, d1)
    assert_pcm_equal(orig, pcm_t2o, label=f"T->O {label}")
    assert fnv1a_64(pcm_to_flac_md5_bytes(pcm_t2o)) == orig_fnv, f"T->O FNV-1a mismatch ({label})"

    # 2. Oracle-encoded -> Target-decoded
    d2 = work / "o2t"
    d2.mkdir()
    pcm_o2t = decode_to_pcm_via_oracle(ctx.target_flac, o_flac, d2)
    assert_pcm_equal(orig, pcm_o2t, label=f"O->T {label}")
    assert fnv1a_64(pcm_to_flac_md5_bytes(pcm_o2t)) == orig_fnv, f"O->T FNV-1a mismatch ({label})"

    # 3. Target-encoded -> Target-decoded
    d3 = work / "t2t"
    d3.mkdir()
    pcm_t2t = decode_to_pcm_via_oracle(ctx.target_flac, t_flac, d3)
    assert_pcm_equal(orig, pcm_t2t, label=f"T->T {label}")
    assert fnv1a_64(pcm_to_flac_md5_bytes(pcm_t2t)) == orig_fnv, f"T->T FNV-1a mismatch ({label})"


@test_case(tier=3, feature="F05", name="golden_fnv1a_synthetic_streams_8_16_24_32bit")
def test_golden_fnv1a_synthetic_streams(ctx: TestContext) -> None:
    """Verify exact 64-bit FNV-1a hashes across 5 synthetic signal families x 4 bit depths."""
    for bps in (8, 16, 24, 32):
        wasted = 2 if bps == 8 else 4
        signals = [
            ("sine", gen_sine(sample_rate=44100, bps=bps, channels=2, num_samples=2048, freq_hz=440.0)),
            ("multitone", gen_multitone(sample_rate=44100, bps=bps, channels=2, num_samples=2048)),
            ("prng_noise", gen_prng_noise(sample_rate=44100, bps=bps, channels=2, num_samples=2048, seed=9001 + bps)),
            ("wasted_bits", gen_wasted_bits(sample_rate=44100, bps=bps, channels=2, num_samples=2048, wasted_bits=wasted, seed=42 + bps)),
            ("fsd", gen_full_scale_deflection(sample_rate=44100, bps=bps, channels=2, num_samples=2048)),
        ]
        for sig_name, audio in signals:
            _verify_golden_fnv1a_signal(ctx, sig_name, audio)


def _normalize_metaflac_list(text: str) -> str:
    """Normalize vendor string line for cross-implementation metaflac --list parity."""
    lines = []
    for line in text.splitlines():
        if re.match(r"^\s+vendor string: ", line):
            lines.append("  vendor string: <NORMALIZED>")
        else:
            lines.append(line)
    return "\n".join(lines)


@test_case(tier=3, feature="F37", name="metaflac_list_and_show_structural_parity")
def test_metaflac_list_and_show_structural_parity(ctx: TestContext) -> None:
    """Compare Target vs C oracle metaflac --list and --show-* on a rich FLAC fixture."""
    work = ctx.mktemp_dir("metaflac_parity_")
    # 47040 samples (80 CD sectors = 2 x 23520) for a valid CD-DA cuesheet
    audio = gen_multitone(sample_rate=44100, bps=16, channels=2, num_samples=47040)
    wav_path = work / "rich.wav"
    write_wav(wav_path, audio)

    cue_path = work / "album.cue"
    cue_path.write_text(
        gen_cuesheet(num_tracks=2, cdda=True, track_len_samples=23520, sample_rate=44100),
        encoding="utf-8",
    )
    icon_path = work / "icon32.png"
    icon_path.write_bytes(gen_png(32, 32, rgb=(0x11, 0x77, 0xCC)))
    cover_path = work / "cover.png"
    cover_path.write_bytes(gen_png(64, 48, rgb=(0xCC, 0x33, 0x22)))

    rich_flac = work / "rich.flac"
    res_enc = ctx.run_oracle_flac([
        "-5",
        "-f",
        "-s",
        "-P", "1024",
        "-S", "500",
        "-S", "2000",
        f"--cuesheet={cue_path}",
        f"--picture=1|image/png|Icon||{icon_path}",
        f"--picture=3|image/png|Front Cover||{cover_path}",
        "-T", "ARTIST=Test Artist",
        "-T", "ARTIST=Second Artist",
        "-T", "TITLE=Prøve שלום Track",
        "-T", "COMMENT=Parity Check 123",
        "-o", rich_flac,
        wav_path,
    ])
    assert_cmd_ok(res_enc, "Creating rich FLAC fixture failed")

    # Compare all --show-* scalar queries
    show_flags = [
        "--show-md5sum",
        "--show-min-blocksize",
        "--show-max-blocksize",
        "--show-min-framesize",
        "--show-max-framesize",
        "--show-sample-rate",
        "--show-channels",
        "--show-bps",
        "--show-total-samples",
        "--show-tag=ARTIST",
        "--show-tag=TITLE",
        "--show-tag=COMMENT",
        "--export-tags-to=-",
    ]
    for flag in show_flags:
        t_res = ctx.run_target_metaflac([flag, rich_flac])
        o_res = ctx.run_oracle_metaflac([flag, rich_flac])
        assert_cmd_ok(t_res, f"Target metaflac {flag} failed")
        assert_cmd_ok(o_res, f"Oracle metaflac {flag} failed")
        assert t_res.stdout == o_res.stdout, (
            f"metaflac {flag} output mismatch:\n"
            f"target: {t_res.stdout_text!r}\noracle: {o_res.stdout_text!r}"
        )

    # Compare normalized --list output
    t_list = ctx.run_target_metaflac(["--list", rich_flac])
    o_list = ctx.run_oracle_metaflac(["--list", rich_flac])
    assert_cmd_ok(t_list, "Target metaflac --list failed")
    assert_cmd_ok(o_list, "Oracle metaflac --list failed")

    t_norm = _normalize_metaflac_list(t_list.stdout_text)
    o_norm = _normalize_metaflac_list(o_list.stdout_text)
    assert t_norm == o_norm, (
        "metaflac --list structural parity mismatch:\n"
        f"--- target ---\n{t_norm[:2000]}\n--- oracle ---\n{o_norm[:2000]}"
    )

    # Verify all expected block types actually appear in --list
    for block_type in ("STREAMINFO", "SEEKTABLE", "VORBIS_COMMENT", "CUESHEET", "PICTURE", "PADDING"):
        assert f"type: " in t_norm and f"({block_type})" in t_norm, (
            f"Expected block type {block_type} in metaflac --list output"
        )


@test_case(tier=3, feature="F23", name="compression_monotonicity_sanity_noisy_sine")
def test_compression_monotonicity_sanity(ctx: TestContext) -> None:
    """Verify -0, -5, -8 target encodes are lossless via oracle and monotonically compress."""
    work = ctx.mktemp_dir("monotonicity_")
    n_samples = 44100
    sine = gen_sine(sample_rate=44100, bps=16, channels=2, num_samples=n_samples, freq_hz=440.0, amplitude=0.6)
    noise = gen_prng_noise(sample_rate=44100, bps=16, channels=2, num_samples=n_samples, seed=2026)

    # Combine sine + attenuated deterministic noise (gives realistic LPC gain across -0 -> -5 -> -8)
    combined_samples: list[list[int]] = []
    for ch in range(2):
        ch_data = [
            max(-32768, min(32767, sine.samples[ch][i] + (noise.samples[ch][i] >> 6)))
            for i in range(n_samples)
        ]
        combined_samples.append(ch_data)
    orig = PcmAudio(sample_rate=44100, bps=16, channels=2, samples=combined_samples)
    orig_md5 = pcm_md5_hex(orig)

    in_wav = work / "noisy_sine.wav"
    write_wav(in_wav, orig)

    sizes: dict[str, int] = {}
    for preset in ("-0", "-5", "-8"):
        out_flac = work / f"out{preset}.flac"
        res = ctx.run_target_flac([preset, "-f", "-s", "--no-padding", "-o", out_flac, in_wav])
        assert_cmd_ok(res, f"Target encode {preset} failed")
        si = parse_streaminfo(out_flac)
        assert si.md5sum == orig_md5, f"STREAMINFO MD5 mismatch on {preset}"

        dec_dir = work / f"dec{preset}"
        dec_dir.mkdir()
        decoded = decode_to_pcm_via_oracle(ctx.oracle_flac, out_flac, dec_dir)
        assert_pcm_equal(orig, decoded, label=f"Monotonicity decode {preset}")
        sizes[preset] = out_flac.stat().st_size

    s0, s5, s8 = sizes["-0"], sizes["-5"], sizes["-8"]
    assert s8 <= s5 * 1.02, f"Expected size(-8) <= size(-5)*1.02, got s8={s8}, s5={s5}"
    assert s5 <= s0 * 1.02, f"Expected size(-5) <= size(-0)*1.02, got s5={s5}, s0={s0}"
    assert s8 < s0, f"Expected size(-8) < size(-0), got s8={s8}, s0={s0}"

"""Tier 3: Ogg FLAC encode/decode cross-parity, chained Ogg FLAC streams,
and seeking accuracy across native FLAC (with/without seektable, total_samples=0)
and Ogg FLAC.

Pure Python 3.12 stdlib + `lib` only; strictly opaque-box CLI testing.
"""

from __future__ import annotations

import os
from pathlib import Path

from lib import (
    PcmAudio,
    TestContext,
    assert_cmd_fail,
    assert_cmd_ok,
    assert_pcm_equal,
    decode_to_pcm_via_oracle,
    fnv1a_64,
    gen_cuesheet,
    gen_multitone,
    gen_prng_noise,
    gen_sine,
    pack_pcm_samples,
    parse_streaminfo,
    pcm_md5_hex,
    pcm_to_flac_md5_bytes,
    read_raw,
    read_wav,
    test_case,
    write_wav,
)


def _concat_pcm(parts: list[PcmAudio]) -> PcmAudio:
    """Concatenate multiple PcmAudio objects with identical format."""
    first = parts[0]
    channels = first.channels
    merged: list[list[int]] = [[] for _ in range(channels)]
    for p in parts:
        assert p.sample_rate == first.sample_rate
        assert p.bps == first.bps
        assert p.channels == first.channels
        for ch in range(channels):
            merged[ch].extend(p.samples[ch])
    return PcmAudio(
        sample_rate=first.sample_rate,
        bps=first.bps,
        channels=channels,
        samples=merged,
    )


def _c_locale_env() -> dict[str, str]:
    return {**os.environ, "LC_ALL": "C", "LANG": "C"}


@test_case(tier=3, feature="F19", name="ogg_flac_encode_decode_cross_parity")
def test_ogg_flac_encode_decode_cross_parity(ctx: TestContext) -> None:
    """Bidirectional Ogg FLAC (--ogg --serial-number=12345) target<->oracle parity."""
    work = ctx.mktemp_dir("ogg_xparity_")

    for bps in (16, 24):
        sub = work / f"bps_{bps}"
        sub.mkdir()
        orig = gen_multitone(sample_rate=44100, bps=bps, channels=2, num_samples=8192)
        in_wav = sub / "in.wav"
        write_wav(in_wav, orig)

        orig_md5 = pcm_md5_hex(orig)
        orig_fnv = fnv1a_64(pcm_to_flac_md5_bytes(orig))

        # Target encodes Ogg FLAC -> Oracle decodes
        t_oga = sub / "target.oga"
        res_t = ctx.run_target_flac([
            "--ogg", "--serial-number=12345", "-5", "-f", "-s", "-o", t_oga, in_wav
        ])
        assert_cmd_ok(res_t, f"Target Ogg FLAC encode failed ({bps}b)")
        assert t_oga.read_bytes()[:4] == b"OggS", "Target Ogg FLAC missing OggS capture pattern"

        dec_o_dir = sub / "dec_o"
        dec_o_dir.mkdir()
        pcm_t2o = decode_to_pcm_via_oracle(ctx.oracle_flac, t_oga, dec_o_dir, ogg=True)
        assert_pcm_equal(orig, pcm_t2o, label=f"Ogg T->O ({bps}b)")
        assert pcm_md5_hex(pcm_t2o) == orig_md5
        assert fnv1a_64(pcm_to_flac_md5_bytes(pcm_t2o)) == orig_fnv

        # Oracle encodes Ogg FLAC -> Target decodes
        o_oga = sub / "oracle.oga"
        res_o = ctx.run_oracle_flac([
            "--ogg", "--serial-number=12345", "-5", "-f", "-s", "-o", o_oga, in_wav
        ])
        assert_cmd_ok(res_o, f"Oracle Ogg FLAC encode failed ({bps}b)")

        dec_t_dir = sub / "dec_t"
        dec_t_dir.mkdir()
        pcm_o2t = decode_to_pcm_via_oracle(ctx.target_flac, o_oga, dec_t_dir, ogg=True)
        assert_pcm_equal(orig, pcm_o2t, label=f"Ogg O->T ({bps}b)")
        assert pcm_md5_hex(pcm_o2t) == orig_md5
        assert fnv1a_64(pcm_to_flac_md5_bytes(pcm_o2t)) == orig_fnv


@test_case(tier=3, feature="F19", name="ogg_chained_streams_decode_test_serial_and_errors")
def test_ogg_chained_streams(ctx: TestContext) -> None:
    """Test 3-link chained Ogg FLAC: full chained decode, -t, single link, serial selection, and disallowed flags."""
    work = ctx.mktemp_dir("ogg_chained_")

    p1 = gen_sine(sample_rate=44100, bps=16, channels=2, num_samples=4096, freq_hz=440.0)
    p2 = gen_multitone(sample_rate=44100, bps=16, channels=2, num_samples=5000, freqs_hz=(330.0, 660.0, 1320.0))
    p3 = gen_prng_noise(sample_rate=44100, bps=16, channels=2, num_samples=3500, seed=777)
    all_pcm = _concat_pcm([p1, p2, p3])

    link_ogas: list[Path] = []
    for serial, pcm in ((1001, p1), (1002, p2), (1003, p3)):
        wav = work / f"link_{serial}.wav"
        oga = work / f"link_{serial}.oga"
        write_wav(wav, pcm)
        res = ctx.run_target_flac([
            "--ogg", f"--serial-number={serial}", "-5", "-f", "-s", "-o", oga, wav
        ])
        assert_cmd_ok(res, f"Encoding Ogg link serial={serial} failed")
        link_ogas.append(oga)

    chained = work / "chained.oga"
    chained.write_bytes(b"".join(p.read_bytes() for p in link_ogas))

    # 1. Target -d --decode-chained-stream -> full concatenation, matching C oracle
    # Decode to RAW because chained Ogg WAV headers reflect link 1's total_samples
    raw_all_t = work / "chained_target.raw"
    raw_all_o = work / "chained_oracle.raw"
    raw_dec_flags = [
        "-d", "-f", "-s", "--ogg", "--decode-chained-stream",
        "--force-raw-format", "--endian=little", "--sign=signed",
    ]
    assert_cmd_ok(
        ctx.run_target_flac([*raw_dec_flags, "-o", raw_all_t, chained]),
        "Target chained Ogg decode failed",
    )
    assert_cmd_ok(
        ctx.run_oracle_flac([*raw_dec_flags, "-o", raw_all_o, chained]),
        "Oracle chained Ogg decode failed",
    )
    dec_all_t = read_raw(raw_all_t, sample_rate=44100, bps=16, channels=2, endian="little", signed=True)
    dec_all_o = read_raw(raw_all_o, sample_rate=44100, bps=16, channels=2, endian="little", signed=True)
    assert_pcm_equal(all_pcm, dec_all_t, label="Target chained decode")
    assert_pcm_equal(dec_all_o, dec_all_t, label="Target vs Oracle chained decode")

    # 2. Target -t --decode-chained-stream -> exit 0
    res_test = ctx.run_target_flac(["-t", "-s", "--ogg", "--decode-chained-stream", chained])
    assert_cmd_ok(res_test, "Target -t --decode-chained-stream failed")

    # 3. Target -d WITHOUT --decode-chained-stream -> decodes ONLY link 1
    dec_first_dir = work / "dec_first"
    dec_first_dir.mkdir()
    dec_first = decode_to_pcm_via_oracle(ctx.target_flac, chained, dec_first_dir, ogg=True)
    assert_pcm_equal(p1, dec_first, label="Target non-chained decode (link 1 only)")

    # 4. Target -d --serial-number=1002 -> decodes ONLY link 2 (and 1003 -> link 3)
    dec_s2_dir = work / "dec_s2"
    dec_s2_dir.mkdir()
    dec_s2 = decode_to_pcm_via_oracle(
        ctx.target_flac, chained, dec_s2_dir, ogg=True, extra_args=["--serial-number=1002"]
    )
    assert_pcm_equal(p2, dec_s2, label="Target --serial-number=1002 (link 2)")

    dec_s3_dir = work / "dec_s3"
    dec_s3_dir.mkdir()
    dec_s3 = decode_to_pcm_via_oracle(
        ctx.target_flac, chained, dec_s3_dir, ogg=True, extra_args=["--serial-number=1003"]
    )
    assert_pcm_equal(p3, dec_s3, label="Target --serial-number=1003 (link 3)")

    # 5. Disallowed combinations with --decode-chained-stream must fail
    disallowed = [
        (["-d", "-f", "--ogg", "--decode-chained-stream", "--skip=100", "-o", work / "bad1.wav", chained], "--skip"),
        (["-d", "-f", "--ogg", "--decode-chained-stream", "--until=500", "-o", work / "bad2.wav", chained], "--until"),
        (["-d", "-f", "--ogg", "--decode-chained-stream", "--cue=1.1", "-o", work / "bad3.wav", chained], "--cue"),
        (["-d", "-f", "--ogg", "--decode-chained-stream", "-F", "-o", work / "bad4.wav", chained], "-F"),
    ]
    for args, label in disallowed:
        res_bad = ctx.run_target_flac(args)
        assert_cmd_fail(res_bad, f"--decode-chained-stream + {label} must exit non-zero")


def _check_seek_slice(
    ctx: TestContext,
    encoded_path: Path,
    orig: PcmAudio,
    extra_args: list[str],
    expected_start: int,
    expected_end: int,
    *,
    ogg: bool = False,
    label: str = "",
) -> None:
    """Decode slice via Target and Oracle and assert both match orig.slice(start, end)."""
    expected = orig.slice(expected_start, expected_end)
    work = ctx.mktemp_dir("seek_slice_")
    t_dir = work / "t"
    o_dir = work / "o"
    t_dir.mkdir()
    o_dir.mkdir()

    # Pass LC_ALL=C via decode helper? decode_to_pcm_via_oracle uses default env;
    # run explicit command if decimal timestamps are used to guarantee C locale.
    t_wav = t_dir / "out.wav"
    o_wav = o_dir / "out.wav"
    base_flags = ["-d", "-f", "-s", "--force-extensible-wave-format"]
    if ogg:
        base_flags.append("--ogg")

    env = _c_locale_env()
    res_t = ctx.run_target_flac([*base_flags, *extra_args, "-o", t_wav, encoded_path], env=env)
    assert_cmd_ok(res_t, f"Target seek decode failed ({label}: {extra_args})")
    res_o = ctx.run_oracle_flac([*base_flags, *extra_args, "-o", o_wav, encoded_path], env=env)
    assert_cmd_ok(res_o, f"Oracle seek decode failed ({label}: {extra_args})")

    pcm_t = read_wav(t_wav)
    pcm_o = read_wav(o_wav)
    assert_pcm_equal(expected, pcm_t, label=f"Target vs orig ({label})")
    assert_pcm_equal(pcm_o, pcm_t, label=f"Target vs oracle ({label})")


@test_case(tier=3, feature="F22", name="seeking_accuracy_native_with_and_without_seektable")
def test_seeking_accuracy_native(ctx: TestContext) -> None:
    """Verify --skip, --until (samples, mm:ss.ss, +N, -N) and --cue on native FLAC with default, custom, and no seektable."""
    work = ctx.mktemp_dir("seek_native_")
    # 3 CD-DA tracks x 23520 samples (40 CD sectors each) = 70560 samples (1.6s) at 44100 Hz
    n_total = 70560
    orig = gen_multitone(sample_rate=44100, bps=16, channels=2, num_samples=n_total)
    wav_path = work / "seek_src.wav"
    write_wav(wav_path, orig)

    cue_path = work / "seek.cue"
    cue_path.write_text(
        gen_cuesheet(num_tracks=3, cdda=True, track_len_samples=23520, sample_rate=44100),
        encoding="utf-8",
    )

    # Variant 1: Default seektable + cuesheet
    f_default = work / "default_st.flac"
    assert_cmd_ok(
        ctx.run_target_flac(["-5", "-f", "-s", f"--cuesheet={cue_path}", "-o", f_default, wav_path])
    )

    # Variant 2: Custom seekpoints (-S 500 -S 2000 -S 1s) + cuesheet
    f_custom = work / "custom_st.flac"
    assert_cmd_ok(
        ctx.run_target_flac([
            "-5", "-f", "-s",
            "-S", "500", "-S", "2000", "-S", "1s",
            f"--cuesheet={cue_path}",
            "-o", f_custom, wav_path,
        ])
    )

    # Variant 3: No seektable (--no-seektable --no-cued-seekpoints) + cuesheet
    f_nost = work / "no_st.flac"
    assert_cmd_ok(
        ctx.run_target_flac([
            "-5", "-f", "-s",
            "--no-seektable",
            "--no-cued-seekpoints",
            f"--cuesheet={cue_path}",
            "-o", f_nost, wav_path,
        ])
    )
    lst_nost = ctx.run_oracle_metaflac(["--list", f_nost])
    assert_cmd_ok(lst_nost)
    assert "(SEEKTABLE)" not in lst_nost.stdout_text, "Expected no SEEKTABLE with --no-seektable --no-cued-seekpoints"

    slices = [
        (["--skip=500", "--until=2500"], 500, 2500, "samples"),
        (["--skip=0:00.25", "--until=0:00.75"], 11025, 33075, "mmss"),
        (["--skip=1234", "--until=+5000"], 1234, 6234, "plus_N"),
        (["--skip=1000", "--until=-2000"], 1000, n_total - 2000, "minus_N"),
        (["--cue=1.1-2.1"], 0, 23520, "cue_1.1_2.1"),
        (["--cue=2.1-3.1"], 23520, 47040, "cue_2.1_3.1"),
        (["--cue=2.1"], 23520, n_total, "cue_2.1_to_end"),
    ]

    for variant_name, flac_file in (
        ("default_st", f_default),
        ("custom_st", f_custom),
        ("no_st", f_nost),
    ):
        for args, s, e, tag in slices:
            _check_seek_slice(ctx, flac_file, orig, args, s, e, ogg=False, label=f"{variant_name}_{tag}")


@test_case(tier=3, feature="F22", name="seeking_accuracy_total_samples_zero")
def test_seeking_accuracy_total_samples_zero(ctx: TestContext) -> None:
    """Verify seeking on native FLAC with STREAMINFO.total_samples == 0 (stdin raw encode)."""
    work = ctx.mktemp_dir("seek_ts0_")
    orig = gen_multitone(sample_rate=44100, bps=16, channels=2, num_samples=16384)
    raw_bytes = pack_pcm_samples(orig, endian="little", signed=True)

    # Encode from stdin without --input-size to produce total_samples == 0 in STREAMINFO
    res_enc = ctx.run_target_flac(
        [
            "-5", "-s", "-c",
            "--force-raw-format",
            "--endian=little",
            "--channels=2",
            "--bps=16",
            "--sample-rate=44100",
            "--sign=signed",
            "-",
        ],
        stdin_bytes=raw_bytes,
    )
    assert_cmd_ok(res_enc, "Target stdin raw encode for total_samples=0 failed")
    ts0_flac = work / "ts0.flac"
    ts0_flac.write_bytes(res_enc.stdout)

    si = parse_streaminfo(ts0_flac)
    assert si.total_samples == 0, f"Expected STREAMINFO.total_samples == 0, got {si.total_samples}"

    # Absolute --skip/--until and relative +N must succeed and match orig + oracle
    _check_seek_slice(ctx, ts0_flac, orig, ["--skip=500", "--until=1500"], 500, 1500, label="ts0_abs")
    _check_seek_slice(ctx, ts0_flac, orig, ["--skip=500", "--until=+1000"], 500, 1500, label="ts0_plus")

    # --until=-100 (relative to end) MUST fail cleanly when total_samples == 0
    res_bad = ctx.run_target_flac(["-d", "-f", "--until=-100", "-o", work / "bad.wav", ts0_flac])
    assert_cmd_fail(res_bad, "--until=-100 must fail when STREAMINFO.total_samples == 0")


@test_case(tier=3, feature="F22", name="seeking_accuracy_ogg_flac")
def test_seeking_accuracy_ogg_flac(ctx: TestContext) -> None:
    """Verify --skip, --until (samples, mm:ss.ss, +N, -N) and --cue on Ogg FLAC (.oga)."""
    work = ctx.mktemp_dir("seek_ogg_")
    n_total = 70560
    orig = gen_multitone(sample_rate=44100, bps=16, channels=2, num_samples=n_total)
    wav_path = work / "ogg_seek_src.wav"
    write_wav(wav_path, orig)

    cue_path = work / "ogg_seek.cue"
    cue_path.write_text(
        gen_cuesheet(num_tracks=3, cdda=True, track_len_samples=23520, sample_rate=44100),
        encoding="utf-8",
    )

    oga_path = work / "seek.oga"
    assert_cmd_ok(
        ctx.run_target_flac([
            "--ogg", "--serial-number=4242",
            "-5", "-f", "-s",
            f"--cuesheet={cue_path}",
            "-o", oga_path,
            wav_path,
        ]),
        "Target Ogg FLAC encode with cuesheet failed",
    )

    ogg_slices = [
        (["--skip=500", "--until=2500"], 500, 2500, "ogg_samples"),
        (["--skip=0:00.25", "--until=0:00.75"], 11025, 33075, "ogg_mmss"),
        (["--skip=1234", "--until=+5000"], 1234, 6234, "ogg_plus_N"),
        (["--skip=1000", "--until=-2000"], 1000, n_total - 2000, "ogg_minus_N"),
        (["--cue=1.1-2.1"], 0, 23520, "ogg_cue_1.1_2.1"),
        (["--cue=2.1-3.1"], 23520, 47040, "ogg_cue_2.1_3.1"),
    ]
    for args, s, e, tag in ogg_slices:
        _check_seek_slice(ctx, oga_path, orig, args, s, e, ogg=True, label=tag)

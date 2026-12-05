"""Tier 3: ReplayGain 1.0 golden accuracy across all 15 reference sample rates,
multi-track album ReplayGain via flac & metaflac, and ReplayGain synthesis
(`--apply-replaygain-which-is-not-lossless[=SPEC]`).

Pure Python 3.12 stdlib + `lib` only; strictly opaque-box CLI testing.
"""

from __future__ import annotations

import math
import os
import struct
from pathlib import Path

from lib import (
    KSDATAFORMAT_SUBTYPE_PCM,
    TestContext,
    assert_cmd_ok,
    assert_files_equal,
    gen_sine,
    read_wav,
    test_case,
    write_wav,
)

# Official ReplayGain 1.0 15-rate reference golden dB targets (test/test_replaygain.sh)
REPLAYGAIN_15_RATES: tuple[tuple[int, float], ...] = (
    (8000, -12.73),
    (11025, -12.91),
    (12000, -12.98),
    (16000, -13.27),
    (18900, -13.41),
    (22050, -13.77),
    (24000, -13.82),
    (28000, -14.06),
    (32000, -14.08),
    (36000, -14.12),
    (37800, -14.18),
    (44100, -14.17),
    (48000, -14.16),
    (96000, -14.16),
    (192000, -14.16),
)

RG_TONE_SAMPLES = 220500  # 5 * 44100, fixed across all 15 sample rates


def _c_locale_env() -> dict[str, str]:
    return {**os.environ, "LC_ALL": "C", "LANG": "C"}


def _write_24bit_mono_extensible_wav(path: Path, sample_rate: int, pcm_bytes: bytes) -> Path:
    """Write a canonical 68-byte WAVE_FORMAT_EXTENSIBLE header + 24-bit mono PCM payload."""
    channels = 1
    bps = 24
    bytes_per_sample = 3
    block_align = channels * bytes_per_sample
    byte_rate = sample_rate * block_align
    data_size = len(pcm_bytes)
    fmt_size = 40
    riff_size = 4 + (8 + fmt_size) + (8 + data_size)

    header = bytearray(68)
    struct.pack_into("<4sI4s", header, 0, b"RIFF", riff_size, b"WAVE")
    struct.pack_into(
        "<4sIHHIIHHHHI",
        header,
        12,
        b"fmt ",
        fmt_size,
        0xFFFE,  # WAVE_FORMAT_EXTENSIBLE
        channels,
        sample_rate,
        byte_rate,
        block_align,
        24,      # wBitsPerSample
        22,      # cbSize
        bps,     # wValidBitsPerSample
        0,       # dwChannelMask (mono unspecified, matching test_streams)
    )
    header[44:60] = KSDATAFORMAT_SUBTYPE_PCM
    struct.pack_into("<4sI", header, 60, b"data", data_size)

    with path.open("wb") as fh:
        fh.write(header)
        fh.write(pcm_bytes)
    return path


def _gen_rg_tone_wav(path: Path, sample_rate: int, num_samples: int = RG_TONE_SAMPLES) -> Path:
    """Generate exact 1 kHz full-scale 24-bit mono sine using truncation toward zero."""
    sin = math.sin
    factor = 2.0 * math.pi * 1000.0 / sample_rate
    scale = 0x7FFFFF
    buf = bytearray(num_samples * 3)
    pos = 0
    for k in range(num_samples):
        v = int(sin(factor * k) * scale)
        buf[pos] = v & 0xFF
        buf[pos + 1] = (v >> 8) & 0xFF
        buf[pos + 2] = (v >> 16) & 0xFF
        pos += 3
    return _write_24bit_mono_extensible_wav(path, sample_rate, bytes(buf))


def _parse_tags(stdout_text: str) -> dict[str, str]:
    tags: dict[str, str] = {}
    for line in stdout_text.splitlines():
        if "=" in line:
            k, v = line.split("=", 1)
            tags[k.upper()] = v
    return tags


def _parse_db_value(tag_val: str) -> float:
    assert tag_val.endswith(" dB"), f"Unexpected dB tag format: {tag_val!r}"
    return float(tag_val[:-3].strip())


def _rms_24bit(samples: list[int]) -> float:
    if not samples:
        return 0.0
    acc = sum(s * s for s in samples)
    return math.sqrt(acc / len(samples))


@test_case(tier=3, feature="F28", name="replaygain_golden_all_15_reference_sample_rates")
def test_replaygain_golden_all_15_rates(ctx: TestContext) -> None:
    """Verify ReplayGain 1.0 exact golden dB across all 15 reference sample rates via flac & metaflac."""
    work = ctx.mktemp_dir("rg_15rates_")
    env = _c_locale_env()

    for sr, expected_db in REPLAYGAIN_15_RATES:
        expected_str = f"{expected_db:+.2f} dB"
        wav_path = work / f"rpg_{sr}.wav"
        _gen_rg_tone_wav(wav_path, sr)

        # 1. Target `flac --replay-gain`
        t_flac = work / f"target_{sr}.flac"
        res_t = ctx.run_target_flac(["-0", "-f", "-s", "--replay-gain", "-o", t_flac, wav_path], env=env)
        assert_cmd_ok(res_t, f"Target flac --replay-gain failed at {sr} Hz")

        # 2. Oracle `flac --replay-gain`
        o_flac = work / f"oracle_{sr}.flac"
        res_o = ctx.run_oracle_flac(["-0", "-f", "-s", "--replay-gain", "-o", o_flac, wav_path], env=env)
        assert_cmd_ok(res_o, f"Oracle flac --replay-gain failed at {sr} Hz")

        t_tags_res = ctx.run_target_metaflac(["--export-tags-to=-", t_flac], env=env)
        o_tags_res = ctx.run_oracle_metaflac(["--export-tags-to=-", o_flac], env=env)
        assert_cmd_ok(t_tags_res)
        assert_cmd_ok(o_tags_res)

        t_tags = _parse_tags(t_tags_res.stdout_text)
        o_tags = _parse_tags(o_tags_res.stdout_text)

        assert t_tags.get("REPLAYGAIN_REFERENCE_LOUDNESS") == "89.0 dB", (
            f"{sr} Hz: bad REPLAYGAIN_REFERENCE_LOUDNESS: {t_tags}"
        )
        for key in ("REPLAYGAIN_TRACK_GAIN", "REPLAYGAIN_ALBUM_GAIN"):
            val = t_tags.get(key, "")
            actual_db = _parse_db_value(val)
            assert abs(actual_db - expected_db) <= 0.01, (
                f"{sr} Hz flac --replay-gain {key}: got {actual_db:.2f} dB, expected {expected_db:.2f} dB"
            )
            assert val == expected_str, (
                f"{sr} Hz flac --replay-gain {key}: got {val!r}, expected exact {expected_str!r}"
            )
            assert val == o_tags.get(key), (
                f"{sr} Hz flac --replay-gain {key} mismatch vs oracle: target={val!r}, oracle={o_tags.get(key)!r}"
            )

        # 3. Target `metaflac --remove-replay-gain` -> `--scan-replay-gain` -> `--add-replay-gain`
        assert_cmd_ok(ctx.run_target_metaflac(["--remove-replay-gain", t_flac], env=env))

        scan_t = ctx.run_target_metaflac(["--scan-replay-gain", t_flac], env=env)
        scan_o = ctx.run_oracle_metaflac(["--scan-replay-gain", o_flac], env=env)
        assert_cmd_ok(scan_t, f"Target metaflac --scan-replay-gain failed at {sr} Hz")
        assert_cmd_ok(scan_o, f"Oracle metaflac --scan-replay-gain failed at {sr} Hz")

        # Format: "<filename>: <album_gain> <album_peak> <track_gain> <track_peak>"
        t_fields = scan_t.stdout_text.strip().split(": ", 1)[1].split()
        o_fields = scan_o.stdout_text.strip().split(": ", 1)[1].split()
        assert len(t_fields) == 4 and len(o_fields) == 4, (
            f"{sr} Hz unexpected --scan-replay-gain fields: target={t_fields}, oracle={o_fields}"
        )
        t_ag, t_ap, t_tg, t_tp = map(float, t_fields)
        o_ag, o_ap, o_tg, o_tp = map(float, o_fields)
        assert abs(t_tg - expected_db) <= 0.01, f"{sr} Hz scan track gain {t_tg} vs {expected_db}"
        assert abs(t_ag - o_ag) <= 0.01 and abs(t_tg - o_tg) <= 0.01, (
            f"{sr} Hz scan gain vs oracle: target=({t_ag}, {t_tg}), oracle=({o_ag}, {o_tg})"
        )
        assert abs(t_ap - o_ap) <= 1e-5 and abs(t_tp - o_tp) <= 1e-5, (
            f"{sr} Hz scan peak vs oracle: target=({t_ap}, {t_tp}), oracle=({o_ap}, {o_tp})"
        )

        assert_cmd_ok(ctx.run_target_metaflac(["--add-replay-gain", t_flac], env=env))
        mf_tags_res = ctx.run_target_metaflac(["--export-tags-to=-", t_flac], env=env)
        assert_cmd_ok(mf_tags_res)
        mf_tags = _parse_tags(mf_tags_res.stdout_text)
        assert mf_tags.get("REPLAYGAIN_TRACK_GAIN") == expected_str, (
            f"{sr} Hz metaflac --add-replay-gain track gain: got {mf_tags.get('REPLAYGAIN_TRACK_GAIN')!r}, expected {expected_str!r}"
        )
        assert mf_tags.get("REPLAYGAIN_ALBUM_GAIN") == expected_str, (
            f"{sr} Hz metaflac --add-replay-gain album gain: got {mf_tags.get('REPLAYGAIN_ALBUM_GAIN')!r}, expected {expected_str!r}"
        )

        # Clean up large temporary WAVs inside loop to keep disk usage modest
        wav_path.unlink()


@test_case(tier=3, feature="F28", name="replaygain_multitrack_album_flac_and_metaflac")
def test_replaygain_multitrack_album(ctx: TestContext) -> None:
    """Verify 3-track album ReplayGain across loud/medium/quiet tracks via flac and metaflac."""
    work = ctx.mktemp_dir("rg_album_")
    env = _c_locale_env()

    # 3 distinct loudness levels (2 seconds each at 44.1kHz stereo 16-bit for stable 50ms RG windows)
    specs = [
        ("loud", 0.50, 1000.0),    # ~ -6 dBFS
        ("medium", 0.25, 1000.0),  # ~ -12 dBFS
        ("quiet", 0.10, 1000.0),   # ~ -20 dBFS
    ]
    wavs: list[Path] = []
    for label, amp, freq in specs:
        audio = gen_sine(
            sample_rate=44100, bps=16, channels=2, num_samples=88200,
            freq_hz=freq, amplitude=amp, channel_phase_offset=False,
        )
        w = work / f"{label}.wav"
        write_wav(w, audio)
        wavs.append(w)

    # Part A: `flac --replay-gain` single-track & multi-file invocation parity vs C oracle
    t_single_dir = work / "t_single"
    o_single_dir = work / "o_single"
    t_single_dir.mkdir()
    o_single_dir.mkdir()

    t_multi_wavs = []
    o_multi_wavs = []
    for w in wavs:
        tw = t_single_dir / w.name
        ow = o_single_dir / w.name
        tw.write_bytes(w.read_bytes())
        ow.write_bytes(w.read_bytes())
        t_multi_wavs.append(tw)
        o_multi_wavs.append(ow)

    # Multi-file flac --replay-gain invocation
    assert_cmd_ok(ctx.run_target_flac(["-5", "-f", "-s", "--replay-gain", *t_multi_wavs], cwd=t_single_dir, env=env))
    assert_cmd_ok(ctx.run_oracle_flac(["-5", "-f", "-s", "--replay-gain", *o_multi_wavs], cwd=o_single_dir, env=env))

    for label, _, _ in specs:
        tf = t_single_dir / f"{label}.flac"
        of = o_single_dir / f"{label}.flac"
        tt = ctx.run_target_metaflac(["--export-tags-to=-", tf], env=env)
        ot = ctx.run_oracle_metaflac(["--export-tags-to=-", of], env=env)
        assert_cmd_ok(tt)
        assert_cmd_ok(ot)
        assert _parse_tags(tt.stdout_text) == _parse_tags(ot.stdout_text), (
            f"Multi-file flac --replay-gain tags mismatch for {label}:\n"
            f"target={tt.stdout_text}\noracle={ot.stdout_text}"
        )

    # Part B: True multi-track album ReplayGain via `metaflac --add-replay-gain` and `--scan-replay-gain`
    t_alb = [work / f"t_alb_{label}.flac" for label, _, _ in specs]
    o_alb = [work / f"o_alb_{label}.flac" for label, _, _ in specs]
    for w, tf, of in zip(wavs, t_alb, o_alb):
        assert_cmd_ok(ctx.run_target_flac(["-5", "-f", "-s", "-o", tf, w], env=env))
        assert_cmd_ok(ctx.run_oracle_flac(["-5", "-f", "-s", "-o", of, w], env=env))

    scan_t = ctx.run_target_metaflac(["--scan-replay-gain", *t_alb], env=env)
    scan_o = ctx.run_oracle_metaflac(["--scan-replay-gain", *o_alb], env=env)
    assert_cmd_ok(scan_t, "Target metaflac --scan-replay-gain album failed")
    assert_cmd_ok(scan_o, "Oracle metaflac --scan-replay-gain album failed")

    t_scan_lines = scan_t.stdout_text.strip().splitlines()
    o_scan_lines = scan_o.stdout_text.strip().splitlines()
    assert len(t_scan_lines) == 3 and len(o_scan_lines) == 3
    for tl, ol in zip(t_scan_lines, o_scan_lines):
        t_nums = list(map(float, tl.split(": ", 1)[1].split()))
        o_nums = list(map(float, ol.split(": ", 1)[1].split()))
        for a, b in zip(t_nums, o_nums):
            assert abs(a - b) <= 0.01, f"Album scan mismatch: target={t_nums}, oracle={o_nums}"

    assert_cmd_ok(ctx.run_target_metaflac(["--add-replay-gain", *t_alb], env=env))
    assert_cmd_ok(ctx.run_oracle_metaflac(["--add-replay-gain", *o_alb], env=env))

    required_keys = (
        "REPLAYGAIN_REFERENCE_LOUDNESS",
        "REPLAYGAIN_TRACK_GAIN",
        "REPLAYGAIN_TRACK_PEAK",
        "REPLAYGAIN_ALBUM_GAIN",
        "REPLAYGAIN_ALBUM_PEAK",
    )
    track_gains: list[float] = []
    album_gains: set[str] = set()
    album_peaks: set[str] = set()

    for (label, _, _), tf, of in zip(specs, t_alb, o_alb):
        tt_res = ctx.run_target_metaflac(["--export-tags-to=-", tf], env=env)
        ot_res = ctx.run_oracle_metaflac(["--export-tags-to=-", of], env=env)
        assert_cmd_ok(tt_res)
        assert_cmd_ok(ot_res)
        tt = _parse_tags(tt_res.stdout_text)
        ot = _parse_tags(ot_res.stdout_text)

        for k in required_keys:
            assert k in tt, f"{label}: missing tag {k} in {tt}"
            assert tt[k] == ot[k], f"{label}: tag {k} mismatch: target={tt[k]!r}, oracle={ot[k]!r}"

        assert tt["REPLAYGAIN_REFERENCE_LOUDNESS"] == "89.0 dB"
        track_gains.append(_parse_db_value(tt["REPLAYGAIN_TRACK_GAIN"]))
        album_gains.add(tt["REPLAYGAIN_ALBUM_GAIN"])
        album_peaks.add(tt["REPLAYGAIN_ALBUM_PEAK"])

    # Loud track needs more attenuation (lower dB) than medium, which is lower than quiet
    assert track_gains[0] < track_gains[1] < track_gains[2], (
        f"Expected strictly increasing track gains loud < medium < quiet, got {track_gains}"
    )
    # All 3 tracks must share the exact same album gain and album peak
    assert len(album_gains) == 1, f"Expected shared REPLAYGAIN_ALBUM_GAIN across tracks, got {album_gains}"
    assert len(album_peaks) == 1, f"Expected shared REPLAYGAIN_ALBUM_PEAK across tracks, got {album_peaks}"


@test_case(tier=3, feature="F28", name="replaygain_synthesis_specs_limiting_and_album_vs_track")
def test_replaygain_synthesis_specs(ctx: TestContext) -> None:
    """Verify --apply-replaygain-which-is-not-lossless bare==0aLn1, explicit specs, limiting, and album vs track."""
    work = ctx.mktemp_dir("rg_synth_")
    env = _c_locale_env()

    # Build a 2-track 24-bit album (loud full-scale track + quiet -20 dB track)
    sr = 44100
    n_samples = 44100  # 1.0s
    loud_wav = work / "loud.wav"
    quiet_wav = work / "quiet.wav"

    loud_audio = gen_sine(
        sample_rate=sr, bps=24, channels=1, num_samples=n_samples,
        freq_hz=1000.0, amplitude=0.95, channel_phase_offset=False,
    )
    quiet_audio = gen_sine(
        sample_rate=sr, bps=24, channels=1, num_samples=n_samples,
        freq_hz=1000.0, amplitude=0.10, channel_phase_offset=False,
    )
    write_wav(loud_wav, loud_audio)
    write_wav(quiet_wav, quiet_audio)

    loud_flac = work / "loud.flac"
    quiet_flac = work / "quiet.flac"
    assert_cmd_ok(ctx.run_target_flac(["-5", "-f", "-s", "-o", loud_flac, loud_wav], env=env))
    assert_cmd_ok(ctx.run_target_flac(["-5", "-f", "-s", "-o", quiet_flac, quiet_wav], env=env))
    assert_cmd_ok(ctx.run_target_metaflac(["--add-replay-gain", loud_flac, quiet_flac], env=env))

    # 1. Bare flag MUST be 100% byte-identical to `=0aLn1` on target
    out_bare = work / "loud_bare.wav"
    out_0aln1 = work / "loud_0aLn1.wav"
    assert_cmd_ok(ctx.run_target_flac([
        "-d", "-f", "-s", "--force-extensible-wave-format",
        "--apply-replaygain-which-is-not-lossless",
        "-o", out_bare, loud_flac,
    ], env=env))
    assert_cmd_ok(ctx.run_target_flac([
        "-d", "-f", "-s", "--force-extensible-wave-format",
        "--apply-replaygain-which-is-not-lossless=0aLn1",
        "-o", out_0aln1, loud_flac,
    ], env=env))
    assert_files_equal(out_bare, out_0aln1, "Bare --apply-replaygain-which-is-not-lossless must equal =0aLn1")

    # 2. Verify synthesized output differs from lossless raw decode and attenuates RMS by expected dB
    raw_rms = _rms_24bit(loud_audio.samples[0])
    synth_bare = read_wav(out_bare)
    assert synth_bare.samples != loud_audio.samples, "RG synthesis output must differ from raw lossless PCM"
    bare_rms = _rms_24bit(synth_bare.samples[0])

    tags_loud = _parse_tags(ctx.run_target_metaflac(["--export-tags-to=-", loud_flac], env=env).stdout_text)
    alb_gain_db = _parse_db_value(tags_loud["REPLAYGAIN_ALBUM_GAIN"])
    measured_db_shift = 20.0 * math.log10(bare_rms / raw_rms)
    assert abs(measured_db_shift - alb_gain_db) <= 0.35, (
        f"Expected RMS shift ~{alb_gain_db:.2f} dB, measured {measured_db_shift:.2f} dB"
    )

    # 3. Test explicit specs `=0t`, `=-3an0`, `=6aLn3`, `=3al` and verify RMS closeness vs C oracle
    specs = ["0t", "-3an0", "6aLn3", "3al"]
    max_24 = (1 << 23) - 1
    min_24 = -(1 << 23)
    for spec in specs:
        t_out = work / f"t_{spec}.wav"
        o_out = work / f"o_{spec}.wav"
        assert_cmd_ok(ctx.run_target_flac([
            "-d", "-f", "-s", "--force-extensible-wave-format",
            f"--apply-replaygain-which-is-not-lossless={spec}",
            "-o", t_out, loud_flac,
        ], env=env), f"Target RG synthesis ={spec} failed")
        assert_cmd_ok(ctx.run_oracle_flac([
            "-d", "-f", "-s", "--force-extensible-wave-format",
            f"--apply-replaygain-which-is-not-lossless={spec}",
            "-o", o_out, loud_flac,
        ], env=env), f"Oracle RG synthesis ={spec} failed")

        t_pcm = read_wav(t_out)
        o_pcm = read_wav(o_out)
        assert t_pcm.num_samples == n_samples
        assert t_pcm.samples != loud_audio.samples, f"Spec ={spec} produced unchanged PCM"

        # Bounds / no wraparound check
        t_min, t_max = min(t_pcm.samples[0]), max(t_pcm.samples[0])
        assert min_24 <= t_min <= t_max <= max_24, f"Spec ={spec} out of 24-bit bounds: [{t_min}, {t_max}]"

        # RMS parity against C oracle (allows minor PRNG dither variance across implementations)
        t_rms = _rms_24bit(t_pcm.samples[0])
        o_rms = _rms_24bit(o_pcm.samples[0])
        rms_diff_db = abs(20.0 * math.log10(t_rms / o_rms))
        assert rms_diff_db <= 0.15, (
            f"Spec ={spec} RMS diverges from oracle: target={t_rms:.1f}, oracle={o_rms:.1f} ({rms_diff_db:.3f} dB)"
        )

    # 4. Album (`=0a`) vs Track (`=0t`) differentiation on the quiet track
    q_alb = work / "quiet_0a.wav"
    q_trk = work / "quiet_0t.wav"
    assert_cmd_ok(ctx.run_target_flac([
        "-d", "-f", "-s", "--force-extensible-wave-format",
        "--apply-replaygain-which-is-not-lossless=0a",
        "-o", q_alb, quiet_flac,
    ], env=env))
    assert_cmd_ok(ctx.run_target_flac([
        "-d", "-f", "-s", "--force-extensible-wave-format",
        "--apply-replaygain-which-is-not-lossless=0t",
        "-o", q_trk, quiet_flac,
    ], env=env))
    q_alb_pcm = read_wav(q_alb)
    q_trk_pcm = read_wav(q_trk)
    rms_q_alb = _rms_24bit(q_alb_pcm.samples[0])
    rms_q_trk = _rms_24bit(q_trk_pcm.samples[0])
    # Quiet track has much higher track gain than album gain (which is dominated by the loud track)
    assert rms_q_trk > rms_q_alb * 2.0, (
        f"Expected track-gain decode of quiet track to be much louder than album-gain decode: "
        f"track_rms={rms_q_trk:.1f}, album_rms={rms_q_alb:.1f}"
    )

    # 5. Peak-limiting amplification check on quiet track (+30 dB preamp with `l` and `L` limiters)
    rms_by_spec: dict[str, float] = {}
    for lim_spec in ("30tl", "30tL"):
        t_lim_wav = work / f"t_quiet_{lim_spec}.wav"
        o_lim_wav = work / f"o_quiet_{lim_spec}.wav"
        assert_cmd_ok(ctx.run_target_flac([
            "-d", "-f", "-s", "--force-extensible-wave-format",
            f"--apply-replaygain-which-is-not-lossless={lim_spec}",
            "-o", t_lim_wav, quiet_flac,
        ], env=env), f"Target limited decode ={lim_spec} failed")
        assert_cmd_ok(ctx.run_oracle_flac([
            "-d", "-f", "-s", "--force-extensible-wave-format",
            f"--apply-replaygain-which-is-not-lossless={lim_spec}",
            "-o", o_lim_wav, quiet_flac,
        ], env=env), f"Oracle limited decode ={lim_spec} failed")

        t_lim_pcm = read_wav(t_lim_wav)
        o_lim_pcm = read_wav(o_lim_wav)
        assert t_lim_pcm.num_samples == n_samples and o_lim_pcm.num_samples == n_samples
        t_s0 = t_lim_pcm.samples[0]
        o_s0 = o_lim_pcm.samples[0]

        # Verify peak > 50% FS, RMS parity vs oracle, and sample-wise agreement (catches wraparound & l/L aliasing)
        t_peak = max(abs(x) for x in t_s0)
        assert t_peak > max_24 // 2, (
            f"Spec ={lim_spec}: expected peak > 50% FS ({max_24 // 2}), got {t_peak}"
        )
        t_rms = _rms_24bit(t_s0)
        o_rms = _rms_24bit(o_s0)
        assert t_rms > _rms_24bit(quiet_audio.samples[0]) * 3.0, (
            f"Spec ={lim_spec}: expected strong amplification, got rms={t_rms:.1f}"
        )
        rms_diff_db = abs(20.0 * math.log10(t_rms / o_rms))
        assert rms_diff_db <= 0.15, (
            f"Spec ={lim_spec}: RMS diverges from oracle: target={t_rms:.1f}, oracle={o_rms:.1f} ({rms_diff_db:.3f} dB)"
        )
        max_sample_diff = max(abs(a - b) for a, b in zip(t_s0, o_s0))
        assert max_sample_diff < max_24 // 100, (
            f"Spec ={lim_spec}: sample-wise divergence from oracle too large "
            f"(max_diff={max_sample_diff} >= {max_24 // 100}; possible wraparound or l/L mismatch)"
        )
        rms_by_spec[lim_spec] = t_rms

    # 6 dB tanh hard limiter (`L`) must preserve significantly higher loudness than peak-attenuation limiter (`l`)
    assert rms_by_spec["30tL"] > rms_by_spec["30tl"] * 1.2, (
        f"Expected 30tL hard limiter RMS > 1.2x 30tl peak limiter RMS, "
        f"got 30tL={rms_by_spec['30tL']:.1f}, 30tl={rms_by_spec['30tl']:.1f}"
    )

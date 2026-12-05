"""Tier 3: Slicing (--skip/--until/--cue) across all 6 input container families,
multithreaded deterministic encoding (-j 1 vs -j 2 vs -j 4 bit-identical),
and metaflac 4-phase multi-pass execution ordering.

Pure Python 3.12 stdlib + `lib` only; strictly opaque-box CLI testing.
"""

from __future__ import annotations

import os
import re
from pathlib import Path

from lib import (
    TestContext,
    assert_cmd_ok,
    assert_files_equal,
    assert_pcm_equal,
    decode_to_pcm_via_oracle,
    gen_cuesheet,
    gen_multitone,
    gen_sine,
    parse_streaminfo,
    pcm_md5_hex,
    test_case,
    write_aiff,
    write_raw,
    write_rf64,
    write_w64,
    write_wav,
)


def _c_locale_env() -> dict[str, str]:
    return {**os.environ, "LC_ALL": "C", "LANG": "C"}


def _normalize_meta_list(text: str) -> str:
    lines = []
    for line in text.splitlines():
        if re.match(r"^\s+vendor string: ", line):
            lines.append("  vendor string: <VENDOR>")
            continue
        lines.append(line)
    return "\n".join(lines)


def _parse_tags(stdout_text: str) -> dict[str, str]:
    tags: dict[str, str] = {}
    for line in stdout_text.splitlines():
        if "=" in line:
            k, v = line.split("=", 1)
            tags[k.upper()] = v
    return tags


@test_case(tier=3, feature="F31", name="slicing_across_all_6_container_families")
def test_slicing_across_all_6_containers(ctx: TestContext) -> None:
    """Verify --skip/--until across WAV, AIFF, W64, RF64, RAW, and FLAC-to-FLAC, plus --cue on FLAC."""
    work = ctx.mktemp_dir("slice_6containers_")
    env = _c_locale_env()

    n_total = 47040  # 80 CD sectors = 2 x 23520 at 44.1kHz
    orig = gen_multitone(sample_rate=44100, bps=16, channels=2, num_samples=n_total)

    wav_in = write_wav(work / "src.wav", orig)
    aiff_in = write_aiff(work / "src.aiff", orig)
    w64_in = write_w64(work / "src.w64", orig)
    rf64_in = write_rf64(work / "src.rf64", orig)
    raw_in = write_raw(work / "src.raw", orig, endian="little", signed=True)

    cue_path = work / "album.cue"
    cue_path.write_text(
        gen_cuesheet(num_tracks=2, cdda=True, track_len_samples=23520, sample_rate=44100),
        encoding="utf-8",
    )
    flac_in = work / "src.flac"
    assert_cmd_ok(
        ctx.run_oracle_flac(["-5", "-f", "-s", f"--cuesheet={cue_path}", "-o", flac_in, wav_in], env=env)
    )

    raw_flags = [
        "--force-raw-format",
        "--endian=little",
        "--channels=2",
        "--bps=16",
        "--sample-rate=44100",
        "--sign=signed",
    ]

    containers: list[tuple[str, Path, list[str]]] = [
        ("wav", wav_in, []),
        ("aiff", aiff_in, []),
        ("w64", w64_in, []),
        ("rf64", rf64_in, []),
        ("raw", raw_in, raw_flags),
        ("flac", flac_in, []),
    ]

    start, end = 3456, 19876
    expected_slice = orig.slice(start, end)
    expected_md5 = pcm_md5_hex(expected_slice)

    for label, src_path, extra in containers:
        t_out = work / f"t_slice_{label}.flac"
        o_out = work / f"o_slice_{label}.flac"

        res_t = ctx.run_target_flac(
            ["-5", "-f", "-s", *extra, f"--skip={start}", f"--until={end}", "-o", t_out, src_path],
            env=env,
        )
        assert_cmd_ok(res_t, f"Target slice encode failed ({label})")

        res_o = ctx.run_oracle_flac(
            ["-5", "-f", "-s", *extra, f"--skip={start}", f"--until={end}", "-o", o_out, src_path],
            env=env,
        )
        assert_cmd_ok(res_o, f"Oracle slice encode failed ({label})")

        si_t = parse_streaminfo(t_out)
        assert si_t.total_samples == end - start, (
            f"{label}: expected {end - start} samples, got {si_t.total_samples}"
        )
        assert si_t.md5sum == expected_md5, f"{label}: STREAMINFO MD5 mismatch"

        dec_t_dir = work / f"dec_t_{label}"
        dec_o_dir = work / f"dec_o_{label}"
        dec_t_dir.mkdir()
        dec_o_dir.mkdir()

        pcm_t = decode_to_pcm_via_oracle(ctx.oracle_flac, t_out, dec_t_dir)
        pcm_o = decode_to_pcm_via_oracle(ctx.oracle_flac, o_out, dec_o_dir)
        assert_pcm_equal(expected_slice, pcm_t, label=f"Target slice {label} vs orig")
        assert_pcm_equal(pcm_o, pcm_t, label=f"Target slice {label} vs oracle")

    # Also test --cue on decode (`--cue` is a decode-only flag in flac; track 2: 23520..47040)
    expected_track2 = orig.slice(23520, 47040)
    dec_cue_t_dir = work / "dec_cue_t"
    dec_cue_o_dir = work / "dec_cue_o"
    dec_cue_t_dir.mkdir()
    dec_cue_o_dir.mkdir()
    pcm_cue_t = decode_to_pcm_via_oracle(ctx.target_flac, flac_in, dec_cue_t_dir, extra_args=["--cue=2.1"])
    pcm_cue_o = decode_to_pcm_via_oracle(ctx.oracle_flac, flac_in, dec_cue_o_dir, extra_args=["--cue=2.1"])
    assert_pcm_equal(expected_track2, pcm_cue_t, label="Target --cue=2.1 decode vs orig")
    assert_pcm_equal(pcm_cue_o, pcm_cue_t, label="Target --cue=2.1 decode vs oracle")

    # Also test --skip with mm:ss.ss and --until=+N on WAV
    t_rel = work / "t_rel_wav.flac"
    assert_cmd_ok(
        ctx.run_target_flac(["-5", "-f", "-s", "--skip=0:00.25", "--until=+4000", "-o", t_rel, wav_in], env=env)
    )
    exp_rel = orig.slice(11025, 15025)
    dec_rel_dir = work / "dec_rel"
    dec_rel_dir.mkdir()
    assert_pcm_equal(exp_rel, decode_to_pcm_via_oracle(ctx.oracle_flac, t_rel, dec_rel_dir), label="WAV mm:ss.ss +N")


@test_case(tier=3, feature="F25", name="multithreaded_deterministic_encoding_stereo_and_multichannel")
def test_multithreaded_deterministic_encoding(ctx: TestContext) -> None:
    """Verify -j 1, -j 2, -j 4 produce 100% bit-identical .flac outputs across -5 and -8."""
    work = ctx.mktemp_dir("mt_det_")

    # >= 65536 samples so many 4096-sample frames run concurrently across worker threads
    configs = [
        ("stereo_16bit", 44100, 16, 2, 73728),
        ("surround_6ch_24bit", 48000, 24, 6, 65536),
    ]

    for label, sr, bps, ch, n_samples in configs:
        orig = gen_multitone(
            sample_rate=sr,
            bps=bps,
            channels=ch,
            num_samples=n_samples,
            freqs_hz=(220.0, 440.0, 880.0, 1760.0),
        )
        in_wav = work / f"{label}.wav"
        write_wav(in_wav, orig)
        orig_md5 = pcm_md5_hex(orig)

        for preset in ("-5", "-8"):
            outputs: dict[int, Path] = {}
            for threads in (1, 2, 4):
                out_flac = work / f"{label}_{preset.lstrip('-')}_j{threads}.flac"
                res = ctx.run_target_flac([
                    preset, "-j", str(threads), "-f", "-s", "-o", out_flac, in_wav
                ])
                assert_cmd_ok(res, f"Target MT encode failed ({label}, {preset}, -j {threads})")
                si = parse_streaminfo(out_flac)
                assert si.md5sum == orig_md5, f"STREAMINFO MD5 mismatch ({label}, {preset}, -j {threads})"
                outputs[threads] = out_flac

            # 100% byte-identical .flac outputs across -j 1, -j 2, -j 4
            assert_files_equal(outputs[1], outputs[2], f"{label} {preset}: -j 1 vs -j 2")
            assert_files_equal(outputs[1], outputs[4], f"{label} {preset}: -j 1 vs -j 4")

            # Verify lossless decode via C oracle
            dec_dir = work / f"dec_{label}_{preset.lstrip('-')}"
            dec_dir.mkdir()
            decoded = decode_to_pcm_via_oracle(ctx.oracle_flac, outputs[4], dec_dir)
            assert_pcm_equal(orig, decoded, label=f"MT oracle decode ({label}, {preset}, -j 4)")


@test_case(tier=3, feature="F36", name="metaflac_4phase_multipass_ordering_2tracks")
def test_metaflac_4phase_multipass_ordering(ctx: TestContext) -> None:
    """Verify single metaflac command executes Phases 1..4 in exact order across 2 distinct tracks."""
    work = ctx.mktemp_dir("metaflac_4phase_")
    env = _c_locale_env()

    # 2 distinct tracks (47040 samples each = 80 CD sectors, loud vs quiet)
    t1_pcm = gen_sine(
        sample_rate=44100, bps=16, channels=2, num_samples=47040,
        freq_hz=1000.0, amplitude=0.60, channel_phase_offset=False,
    )
    t2_pcm = gen_sine(
        sample_rate=44100, bps=16, channels=2, num_samples=47040,
        freq_hz=1000.0, amplitude=0.15, channel_phase_offset=False,
    )
    w1 = write_wav(work / "track1.wav", t1_pcm)
    w2 = write_wav(work / "track2.wav", t2_pcm)

    cue_path = work / "mp.cue"
    cue_path.write_text(
        gen_cuesheet(num_tracks=2, cdda=True, track_len_samples=23520, sample_rate=44100),
        encoding="utf-8",
    )

    # Encode clean base FLACs without padding or seektable so Phase 1..4 effects are unambiguous
    t_single = work / "target_single.flac"
    o_single = work / "oracle_single.flac"
    assert_cmd_ok(
        ctx.run_oracle_flac(["-5", "-f", "-s", "--no-padding", "--no-seektable", "-o", t_single, w1], env=env)
    )
    o_single.write_bytes(t_single.read_bytes())

    # Part A (1-track full 4-phase including --import-cuesheet-from, which metaflac restricts to 1 file):
    # Intentionally scrambled CLI order: Phase 4 (--add-replay-gain) first, Phase 1/2/3 after
    single_ops = [
        "--add-replay-gain",
        "--add-padding=512",
        "--add-seekpoint=1000",
        f"--import-cuesheet-from={cue_path}",
        "--set-tag=ARTIST=MultiPassArtist",
        "--set-tag=ALBUM=FourPhaseAlbum",
    ]
    assert_cmd_ok(
        ctx.run_target_metaflac([*single_ops, t_single], env=env),
        "Target 4-phase single-track metaflac failed",
    )
    assert_cmd_ok(
        ctx.run_oracle_metaflac([*single_ops, o_single], env=env),
        "Oracle 4-phase single-track metaflac failed",
    )

    t_s_list = ctx.run_oracle_metaflac(["--list", t_single], env=env)
    o_s_list = ctx.run_oracle_metaflac(["--list", o_single], env=env)
    assert_cmd_ok(t_s_list)
    assert_cmd_ok(o_s_list)
    assert _normalize_meta_list(t_s_list.stdout_text) == _normalize_meta_list(o_s_list.stdout_text), (
        f"Single-track 4-phase metaflac --list mismatch vs C oracle:\n"
        f"--- target ---\n{t_s_list.stdout_text}\n--- oracle ---\n{o_s_list.stdout_text}"
    )
    assert "(CUESHEET)" in t_s_list.stdout_text, "Single-track: missing CUESHEET block"
    assert "(SEEKTABLE)" in t_s_list.stdout_text, "Single-track: missing SEEKTABLE block"
    assert "point 0:" in t_s_list.stdout_text and "point 1:" in t_s_list.stdout_text, (
        f"Single-track: expected cued + explicit seekpoints:\n{t_s_list.stdout_text}"
    )
    pad_s = re.search(r"type: 1 \(PADDING\)\n\s+is last: true\n\s+length: (\d+)", t_s_list.stdout_text)
    assert pad_s is not None and int(pad_s.group(1)) > 0, (
        f"Single-track: expected preserved trailing PADDING > 0:\n{t_s_list.stdout_text}"
    )

    # Part B (2-track album 4-phase: Phase 1 tags+padding, Phase 2 seekpoints, Phase 3 write, Phase 4 joint album RG)
    t_f1 = work / "target_t1.flac"
    t_f2 = work / "target_t2.flac"
    o_f1 = work / "oracle_t1.flac"
    o_f2 = work / "oracle_t2.flac"

    for wav, tf, of in ((w1, t_f1, o_f1), (w2, t_f2, o_f2)):
        assert_cmd_ok(
            ctx.run_oracle_flac(["-5", "-f", "-s", "--no-padding", "--no-seektable", "-o", tf, wav], env=env)
        )
        of.write_bytes(tf.read_bytes())

    album_ops = [
        "--add-replay-gain",
        "--add-padding=512",
        "--add-seekpoint=1000",
        "--add-seekpoint=20000",
        "--set-tag=ARTIST=MultiPassArtist",
        "--set-tag=ALBUM=FourPhaseAlbum",
    ]
    assert_cmd_ok(
        ctx.run_target_metaflac([*album_ops, t_f1, t_f2], env=env),
        "Target 4-phase 2-track metaflac failed",
    )
    assert_cmd_ok(
        ctx.run_oracle_metaflac([*album_ops, o_f1, o_f2], env=env),
        "Oracle 4-phase 2-track metaflac failed",
    )

    track_gains: list[str] = []
    album_gains: set[str] = set()
    album_peaks: set[str] = set()

    for idx, (tf, of) in enumerate(((t_f1, o_f1), (t_f2, o_f2)), start=1):
        t_list = ctx.run_oracle_metaflac(["--list", tf], env=env)
        o_list = ctx.run_oracle_metaflac(["--list", of], env=env)
        assert_cmd_ok(t_list)
        assert_cmd_ok(o_list)

        t_text = t_list.stdout_text
        o_text = o_list.stdout_text

        # Structural parity with C oracle
        assert _normalize_meta_list(t_text) == _normalize_meta_list(o_text), (
            f"Track {idx} 4-phase metaflac --list mismatch vs C oracle:\n"
            f"--- target ---\n{t_text}\n--- oracle ---\n{o_text}"
        )

        # Phase 1: tags present
        tags = _parse_tags(ctx.run_oracle_metaflac(["--export-tags-to=-", tf], env=env).stdout_text)
        assert tags.get("ARTIST") == "MultiPassArtist"
        assert tags.get("ALBUM") == "FourPhaseAlbum"

        # Phase 2: SEEKTABLE present with multiple seekpoints
        assert "(SEEKTABLE)" in t_text, f"Track {idx}: missing SEEKTABLE block"
        assert "point 0:" in t_text and "point 1:" in t_text, (
            f"Track {idx}: expected explicit seekpoints in SEEKTABLE:\n{t_text}"
        )

        # Phase 3: PADDING added and NOT wiped out (length > 0, matching oracle)
        pad_match = re.search(r"type: 1 \(PADDING\)\n\s+is last: true\n\s+length: (\d+)", t_text)
        assert pad_match is not None, f"Track {idx}: expected trailing PADDING block:\n{t_text}"
        pad_len = int(pad_match.group(1))
        assert pad_len > 0, f"Track {idx}: expected remaining padding > 0, got {pad_len}"

        # Phase 4: Album ReplayGain computed last across both tracks
        for rg_key in (
            "REPLAYGAIN_REFERENCE_LOUDNESS",
            "REPLAYGAIN_TRACK_GAIN",
            "REPLAYGAIN_TRACK_PEAK",
            "REPLAYGAIN_ALBUM_GAIN",
            "REPLAYGAIN_ALBUM_PEAK",
        ):
            assert rg_key in tags, f"Track {idx}: missing {rg_key} in {tags}"
        track_gains.append(tags["REPLAYGAIN_TRACK_GAIN"])
        album_gains.add(tags["REPLAYGAIN_ALBUM_GAIN"])
        album_peaks.add(tags["REPLAYGAIN_ALBUM_PEAK"])

    assert track_gains[0] != track_gains[1], (
        f"Expected distinct track gains for loud vs quiet track, got {track_gains}"
    )
    assert len(album_gains) == 1, f"Expected shared album gain across tracks, got {album_gains}"
    assert len(album_peaks) == 1, f"Expected shared album peak across tracks, got {album_peaks}"

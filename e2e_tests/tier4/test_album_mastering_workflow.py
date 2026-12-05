"""Tier 4: End-to-end real-world album mastering workflows (7-step 3-track studio
pipeline + multi-container RF64/AIFF/JPEG/padding/Ogg distribution pipeline).

Pure Python 3.12 stdlib + `lib` only; strictly opaque-box CLI testing.
"""

from __future__ import annotations

import math
import os
import re
import shutil
import struct
from pathlib import Path

from lib import (
    TestContext,
    assert_cmd_ok,
    assert_files_equal,
    assert_pcm_equal,
    decode_to_pcm_via_oracle,
    gen_cuesheet,
    gen_jpeg,
    gen_multitone,
    gen_png,
    gen_sine,
    parse_streaminfo,
    pcm_md5_hex,
    read_wav,
    test_case,
    write_aiff,
    write_rf64,
    write_wav,
)


def _c_locale_env() -> dict[str, str]:
    return {**os.environ, "LC_ALL": "C", "LANG": "C"}


def _make_bext_chunk(description: str) -> bytes:
    buf = bytearray(602)
    desc_bytes = description.encode("ascii")[:256]
    buf[0:len(desc_bytes)] = desc_bytes
    buf[256:272] = b"flac-rs Studio  "
    buf[320:330] = b"2026-12-04"
    buf[330:338] = b"18:00:00"
    struct.pack_into("<Q", buf, 338, 48000)
    struct.pack_into("<H", buf, 346, 1)
    return bytes(buf)


def _make_list_info(title: str, artist: str) -> bytes:
    def _sub(tag: bytes, text: str) -> bytes:
        raw = text.encode("ascii") + b"\x00"
        if len(raw) % 2 == 1:
            raw += b"\x00"
        return tag + struct.pack("<I", len(raw)) + raw

    return b"INFO" + _sub(b"INAM", title) + _sub(b"IART", artist)


def _normalize_meta_list(text: str) -> str:
    return "\n".join(
        "  vendor string: <VENDOR>" if re.match(r"^\s+vendor string: ", ln) else ln
        for ln in text.splitlines()
    )


def _parse_tags(text: str) -> dict[str, str]:
    tags: dict[str, str] = {}
    for line in text.splitlines():
        if "=" in line:
            k, v = line.split("=", 1)
            tags[k.upper()] = v
    return tags


def _parse_db_value(tag_val: str) -> float:
    assert tag_val.endswith(" dB"), f"Unexpected dB tag format: {tag_val!r}"
    return float(tag_val[:-3].strip())


def _rms(samples: list[int]) -> float:
    return math.sqrt(sum(s * s for s in samples) / max(1, len(samples)))


@test_case(tier=4, feature="F30", name="album_mastering_studio_pipeline_3track")
def test_album_mastering_studio_pipeline_3track(ctx: TestContext) -> None:
    """Full 7-step studio album mastering pipeline across 3 24-bit/48kHz BWF master tracks."""
    work = ctx.mktemp_dir("studio_mastering_")
    env = _c_locale_env()

    # Step 1: Generate 3 distinct 24-bit/48kHz stereo master WAVs with BWF bext + LIST chunks,
    # plus 32x32 PNG icon (type=1), front cover PNG (type=3), and non-CD-DA 48kHz CUE sheet.
    sr = 48000
    n_samples = 48000  # 1.0s per track
    track_pcms = [
        gen_multitone(sample_rate=sr, bps=24, channels=2, num_samples=n_samples, freqs_hz=(220.0, 440.0, 880.0), amplitude=0.80),
        gen_sine(sample_rate=sr, bps=24, channels=2, num_samples=n_samples, freq_hz=1000.0, amplitude=0.20, channel_phase_offset=False),
        gen_multitone(sample_rate=sr, bps=24, channels=2, num_samples=n_samples, freqs_hz=(330.0, 660.0, 1320.0), amplitude=0.50),
    ]

    master_wavs: list[Path] = []
    for i, pcm in enumerate(track_pcms, start=1):
        wav = work / f"master_track{i}.wav"
        write_wav(
            wav,
            pcm,
            foreign_before_fmt=[(b"bext", _make_bext_chunk(f"Studio Master Track {i}"))],
            foreign_after_data=[(b"LIST", _make_list_info(f"Track {i}", "Angstrom Quartet"))],
        )
        master_wavs.append(wav)

    icon_png = work / "icon32.png"
    icon_png.write_bytes(gen_png(32, 32, rgb=(0x10, 0x60, 0xB0)))
    cover_png = work / "front_cover.png"
    cover_png.write_bytes(gen_png(64, 64, rgb=(0xB0, 0x30, 0x20)))

    cue_path = work / "track1_48k.cue"
    cue_path.write_text(
        gen_cuesheet(num_tracks=2, cdda=False, track_len_samples=24000, sample_rate=sr),
        encoding="utf-8",
    )

    # Step 2: Encode all 3 tracks with target -8 -V --keep-foreign-metadata, UTF-8 tags, and pictures
    flac_dir = work / "flacs"
    flac_dir.mkdir()
    track_flacs: list[Path] = []
    utf8_artist = "Ångström Quartet"
    utf8_album = "Studio Master — שלום 2026"

    for i, wav in enumerate(master_wavs, start=1):
        out_flac = flac_dir / f"track{i}.flac"
        res = ctx.run_target_flac([
            "-8", "-V", "-f", "-s",
            "--no-utf8-convert",
            "--keep-foreign-metadata",
            "-T", f"ARTIST={utf8_artist}",
            "-T", f"ALBUM={utf8_album}",
            "-T", f"TITLE=Movement {i} — Prøve",
            "-T", f"TRACKNUMBER={i}",
            f"--picture=1|image/png|Album Icon||{icon_png}",
            f"--picture=3|image/png|Front Cover||{cover_png}",
            "-o", out_flac,
            wav,
        ], env=env)
        assert_cmd_ok(res, f"Step 2 target encode failed for track {i}")
        assert parse_streaminfo(out_flac).md5sum == pcm_md5_hex(track_pcms[i - 1])
        track_flacs.append(out_flac)

    # Step 3: 2-pass album+track ReplayGain via target metaflac --add-replay-gain,
    # embed CUE sheet + cued seekpoints on track 1, verify parity with oracle metaflac
    assert_cmd_ok(
        ctx.run_target_metaflac(["--add-replay-gain", *track_flacs], env=env),
        "Step 3 target metaflac --add-replay-gain failed",
    )
    assert_cmd_ok(
        ctx.run_target_metaflac([f"--import-cuesheet-from={cue_path}", track_flacs[0]], env=env),
        "Step 3 target metaflac --import-cuesheet-from failed",
    )

    oracle_scan = ctx.run_oracle_metaflac(["--scan-replay-gain", *track_flacs], env=env)
    assert_cmd_ok(oracle_scan, "Step 3 oracle metaflac --scan-replay-gain failed")
    oracle_scan_lines = oracle_scan.stdout_text.strip().splitlines()
    assert len(oracle_scan_lines) == len(track_flacs), (
        f"Step 3 unexpected oracle --scan-replay-gain output: {oracle_scan_lines!r}"
    )
    oracle_rg_expected: list[tuple[float, float, float, float]] = []
    for ln in oracle_scan_lines:
        fields = ln.split(": ", 1)[1].split()
        assert len(fields) == 4, f"Step 3 unexpected oracle --scan-replay-gain fields: {fields!r}"
        o_ag, o_ap, o_tg, o_tp = map(float, fields)
        oracle_rg_expected.append((o_ag, o_ap, o_tg, o_tp))

    required_rg_keys = (
        "REPLAYGAIN_REFERENCE_LOUDNESS",
        "REPLAYGAIN_TRACK_GAIN",
        "REPLAYGAIN_TRACK_PEAK",
        "REPLAYGAIN_ALBUM_GAIN",
        "REPLAYGAIN_ALBUM_PEAK",
    )

    album_gains: set[str] = set()
    track_gains: list[str] = []
    for i, tf in enumerate(track_flacs, start=1):
        t_list = ctx.run_target_metaflac(["--list", tf], env=env)
        o_list = ctx.run_oracle_metaflac(["--list", tf], env=env)
        assert_cmd_ok(t_list)
        assert_cmd_ok(o_list)
        assert _normalize_meta_list(t_list.stdout_text) == _normalize_meta_list(o_list.stdout_text), (
            f"Step 3 track {i}: metaflac --list parity mismatch between target and oracle"
        )
        assert t_list.stdout_text.count("type: 6 (PICTURE)") == 2
        assert "(APPLICATION)" in t_list.stdout_text
        if i == 1:
            assert "(CUESHEET)" in t_list.stdout_text
            assert "(SEEKTABLE)" in t_list.stdout_text

        t_md5 = ctx.run_target_metaflac(["--show-md5sum", tf], env=env)
        o_md5 = ctx.run_oracle_metaflac(["--show-md5sum", tf], env=env)
        assert_cmd_ok(t_md5)
        assert_cmd_ok(o_md5)
        assert t_md5.stdout == o_md5.stdout

        tags_res = ctx.run_target_metaflac(["--no-utf8-convert", "--export-tags-to=-", tf], env=env)
        assert_cmd_ok(tags_res, f"Step 3 track {i}: target --export-tags-to=- failed")
        tags = _parse_tags(tags_res.stdout_text)
        assert tags.get("ARTIST") == utf8_artist, f"Expected ARTIST={utf8_artist!r}, got {tags.get('ARTIST')!r}"
        assert tags.get("ALBUM") == utf8_album, f"Expected ALBUM={utf8_album!r}, got {tags.get('ALBUM')!r}"

        for rg_key in required_rg_keys:
            assert rg_key in tags, f"Step 3 track {i}: missing ReplayGain tag {rg_key} in {tags}"

        assert tags["REPLAYGAIN_REFERENCE_LOUDNESS"] == "89.0 dB", (
            f"Step 3 track {i}: bad REPLAYGAIN_REFERENCE_LOUDNESS={tags['REPLAYGAIN_REFERENCE_LOUDNESS']!r}"
        )

        o_ag, o_ap, o_tg, o_tp = oracle_rg_expected[i - 1]
        t_tg = _parse_db_value(tags["REPLAYGAIN_TRACK_GAIN"])
        t_tp = float(tags["REPLAYGAIN_TRACK_PEAK"])
        t_ag = _parse_db_value(tags["REPLAYGAIN_ALBUM_GAIN"])
        t_ap = float(tags["REPLAYGAIN_ALBUM_PEAK"])

        assert abs(t_tg - o_tg) <= 0.015, (
            f"Step 3 track {i}: REPLAYGAIN_TRACK_GAIN mismatch vs oracle scan: "
            f"target={t_tg:.2f} dB, oracle={o_tg:.4f} dB"
        )
        assert abs(t_tp - o_tp) <= 1e-5, (
            f"Step 3 track {i}: REPLAYGAIN_TRACK_PEAK mismatch vs oracle scan: "
            f"target={t_tp:.8f}, oracle={o_tp:.8f}"
        )
        assert abs(t_ag - o_ag) <= 0.015, (
            f"Step 3 track {i}: REPLAYGAIN_ALBUM_GAIN mismatch vs oracle scan: "
            f"target={t_ag:.2f} dB, oracle={o_ag:.4f} dB"
        )
        assert abs(t_ap - o_ap) <= 1e-5, (
            f"Step 3 track {i}: REPLAYGAIN_ALBUM_PEAK mismatch vs oracle scan: "
            f"target={t_ap:.8f}, oracle={o_ap:.8f}"
        )

        album_gains.add(tags["REPLAYGAIN_ALBUM_GAIN"])
        track_gains.append(tags["REPLAYGAIN_TRACK_GAIN"])

    assert len(album_gains) == 1, f"Expected shared album gain across 3 tracks, got {album_gains}"
    assert len(set(track_gains)) >= 2, f"Expected distinct track gains across loudness levels, got {track_gains}"

    # Step 4: Seek & extract partial highlight clip via --skip/--until AND --cue on track 1
    clip_dir_t = work / "clip_skip_t"
    clip_dir_o = work / "clip_skip_o"
    clip_dir_t.mkdir()
    clip_dir_o.mkdir()
    clip_t = decode_to_pcm_via_oracle(
        ctx.target_flac, track_flacs[0], clip_dir_t, extra_args=["--skip=4800", "--until=19200"]
    )
    clip_o = decode_to_pcm_via_oracle(
        ctx.oracle_flac, track_flacs[0], clip_dir_o, extra_args=["--skip=4800", "--until=19200"]
    )
    assert_pcm_equal(track_pcms[0].slice(4800, 19200), clip_t, label="Step 4 skip/until target")
    assert_pcm_equal(clip_o, clip_t, label="Step 4 skip/until vs oracle")

    cue_dir_t = work / "clip_cue_t"
    cue_dir_o = work / "clip_cue_o"
    cue_dir_t.mkdir()
    cue_dir_o.mkdir()
    cue_t = decode_to_pcm_via_oracle(ctx.target_flac, track_flacs[0], cue_dir_t, extra_args=["--cue=2.1"])
    cue_o = decode_to_pcm_via_oracle(ctx.oracle_flac, track_flacs[0], cue_dir_o, extra_args=["--cue=2.1"])
    assert_pcm_equal(track_pcms[0].slice(24000, 48000), cue_t, label="Step 4 --cue=2.1 target")
    assert_pcm_equal(cue_o, cue_t, label="Step 4 --cue=2.1 vs oracle")

    # Step 5: Decode track 2 with --apply-replaygain-which-is-not-lossless=0aLn1
    rg_t_wav = work / "track2_rg_target.wav"
    rg_o_wav = work / "track2_rg_oracle.wav"
    rg_args = [
        "-d", "-f", "-s", "--force-extensible-wave-format",
        "--apply-replaygain-which-is-not-lossless=0aLn1",
    ]
    assert_cmd_ok(ctx.run_target_flac([*rg_args, "-o", rg_t_wav, track_flacs[1]], env=env))
    assert_cmd_ok(ctx.run_oracle_flac([*rg_args, "-o", rg_o_wav, track_flacs[1]], env=env))
    rg_t_pcm = read_wav(rg_t_wav)
    rg_o_pcm = read_wav(rg_o_wav)
    assert rg_t_pcm.samples != track_pcms[1].samples, "RG synthesis output should differ from lossless PCM"
    max_24 = (1 << 23) - 1
    assert max(abs(x) for x in rg_t_pcm.samples[0]) <= max_24 + 1
    rms_diff_db = abs(20.0 * math.log10(_rms(rg_t_pcm.samples[0]) / _rms(rg_o_pcm.samples[0])))
    assert rms_diff_db <= 0.15, f"Step 5 RG synthesis RMS diff vs oracle too large: {rms_diff_db:.3f} dB"

    # Step 6: Restore all 3 tracks with -d --keep-foreign-metadata (both target and oracle) -> byte-exact WAVs
    for i, (orig_wav, tf) in enumerate(zip(master_wavs, track_flacs), start=1):
        restored_t = work / f"restored_target_{i}.wav"
        restored_o = work / f"restored_oracle_{i}.wav"
        assert_cmd_ok(
            ctx.run_target_flac(["-d", "-f", "-s", "--keep-foreign-metadata", "-o", restored_t, tf], env=env),
            f"Step 6 target foreign restore failed for track {i}",
        )
        assert_cmd_ok(
            ctx.run_oracle_flac(["-d", "-f", "-s", "--keep-foreign-metadata", "-o", restored_o, tf], env=env),
            f"Step 6 oracle foreign restore failed for track {i}",
        )
        assert_files_equal(orig_wav, restored_t, f"Step 6 target byte-exact restore track {i}")
        assert_files_equal(orig_wav, restored_o, f"Step 6 oracle byte-exact restore track {i}")

    # Step 7: In-place atomic re-encode of track 1 (`flac -f -5 track1.flac`)
    inplace_dir = work / "inplace_step7"
    inplace_dir.mkdir()
    t1_inplace = inplace_dir / "track1.flac"
    shutil.copy2(track_flacs[0], t1_inplace)
    pre_md5 = parse_streaminfo(t1_inplace).md5sum

    assert_cmd_ok(
        ctx.run_target_flac(["-f", "-5", "-s", t1_inplace], cwd=inplace_dir, env=env),
        "Step 7 atomic in-place re-encode failed",
    )
    entries = sorted(p.name for p in inplace_dir.iterdir())
    assert entries == ["track1.flac"], f"Step 7 leftover temp files found: {entries}"
    assert parse_streaminfo(t1_inplace).md5sum == pre_md5

    post_list = ctx.run_oracle_metaflac(["--list", t1_inplace], env=env)
    assert_cmd_ok(post_list)
    assert "(CUESHEET)" in post_list.stdout_text
    assert post_list.stdout_text.count("type: 6 (PICTURE)") == 2
    assert "(APPLICATION)" in post_list.stdout_text
    post_tags = _parse_tags(
        ctx.run_oracle_metaflac(["--no-utf8-convert", "--export-tags-to=-", t1_inplace], env=env).stdout_text
    )
    assert post_tags.get("ARTIST") == utf8_artist, (
        f"Expected preserved ARTIST={utf8_artist!r}, got {post_tags.get('ARTIST')!r}"
    )
    assert post_tags.get("REPLAYGAIN_ALBUM_GAIN") in album_gains, (
        f"Step 7 missing/changed REPLAYGAIN_ALBUM_GAIN: {post_tags.get('REPLAYGAIN_ALBUM_GAIN')!r} not in {album_gains}"
    )

    dec7_dir = work / "dec_step7"
    dec7_dir.mkdir()
    assert_pcm_equal(track_pcms[0], decode_to_pcm_via_oracle(ctx.oracle_flac, t1_inplace, dec7_dir))


@test_case(tier=4, feature="F32", name="album_mastering_multicontainer_and_ogg_distribution")
def test_album_mastering_multicontainer_and_ogg_distribution(ctx: TestContext) -> None:
    """Multi-container RF64 (6ch foreign) + AIFF + JPEG cover + padding sort/merge + Ogg FLAC distribution."""
    work = ctx.mktemp_dir("multicontainer_ogg_")
    env = _c_locale_env()

    # 1. RF64 24-bit 6-channel surround with foreign metadata
    rf64_pcm = gen_multitone(sample_rate=48000, bps=24, channels=6, num_samples=16384)
    rf64_path = work / "surround.rf64"
    write_rf64(
        rf64_path,
        rf64_pcm,
        foreign_before_fmt=[(b"bext", _make_bext_chunk("Surround 5.1 RF64 Master"))],
        foreign_after_data=[(b"LIST", _make_list_info("Surround Mix", "Master Eng"))],
    )

    # 2. AIFF 16-bit stereo master
    aiff_pcm = gen_multitone(sample_rate=44100, bps=16, channels=2, num_samples=16384)
    aiff_path = work / "stereo_master.aiff"
    write_aiff(
        aiff_path,
        aiff_pcm,
        foreign_before_comm=[(b"NAME", b"AIFF Master Track")],
        foreign_after_ssnd=[(b"ANNO", b"Mastered 2026")],
    )

    cover_jpg = work / "cover.jpg"
    cover_jpg.write_bytes(gen_jpeg(32, 32))

    # Encode RF64 with foreign metadata + JPEG cover art
    rf64_flac = work / "surround.flac"
    assert_cmd_ok(
        ctx.run_target_flac([
            "-5", "-V", "-f", "-s",
            "--keep-foreign-metadata",
            "-T", "ARTIST=Surround Artist",
            f"--picture=3|image/jpeg|JPEG Cover||{cover_jpg}",
            "-o", rf64_flac,
            rf64_path,
        ], env=env),
        "RF64 encode failed",
    )
    assert parse_streaminfo(rf64_flac).md5sum == pcm_md5_hex(rf64_pcm)

    # Restore RF64 byte-for-byte via target and oracle
    rf64_restored_t = work / "surround_restored_t.rf64"
    rf64_restored_o = work / "surround_restored_o.rf64"
    assert_cmd_ok(
        ctx.run_target_flac([
            "-d", "-f", "-s", "--keep-foreign-metadata", "--force-rf64-format",
            "-o", rf64_restored_t, rf64_flac,
        ], env=env)
    )
    assert_cmd_ok(
        ctx.run_oracle_flac([
            "-d", "-f", "-s", "--keep-foreign-metadata", "--force-rf64-format",
            "-o", rf64_restored_o, rf64_flac,
        ], env=env)
    )
    assert_files_equal(rf64_path, rf64_restored_t, "Target RF64 byte-exact restore")
    assert_files_equal(rf64_path, rf64_restored_o, "Oracle RF64 byte-exact restore")

    # Encode AIFF with JPEG cover, then exercise metaflac padding ops (--add-padding, --sort-padding, --merge-padding)
    aiff_flac = work / "stereo_master.flac"
    assert_cmd_ok(
        ctx.run_target_flac([
            "-8", "-f", "-s",
            "-P", "128",
            "-T", "ARTIST=AIFF Artist",
            f"--picture=3|image/jpeg|JPEG Cover||{cover_jpg}",
            "-o", aiff_flac,
            aiff_path,
        ], env=env),
        "AIFF encode failed",
    )
    assert_cmd_ok(ctx.run_target_metaflac(["--add-padding=256", aiff_flac], env=env))
    assert_cmd_ok(ctx.run_target_metaflac(["--sort-padding", aiff_flac], env=env))
    assert_cmd_ok(ctx.run_target_metaflac(["--merge-padding", aiff_flac], env=env))

    lst = ctx.run_oracle_metaflac(["--list", aiff_flac], env=env)
    assert_cmd_ok(lst)
    assert lst.stdout_text.count("type: 1 (PADDING)") == 1, (
        f"Expected single merged PADDING block after --sort-padding + --merge-padding:\n{lst.stdout_text}"
    )
    assert "image/jpeg" in lst.stdout_text

    # Transcode native FLAC -> Ogg FLAC (--ogg) distribution artifact and cross-decode via C oracle
    dist_oga = work / "stereo_dist.oga"
    assert_cmd_ok(
        ctx.run_target_flac(["--ogg", "--serial-number=2026", "-5", "-f", "-s", "-o", dist_oga, aiff_flac], env=env),
        "Transcode to Ogg FLAC failed",
    )
    assert dist_oga.read_bytes()[:4] == b"OggS"

    dec_oga_dir = work / "dec_oga"
    dec_oga_dir.mkdir()
    pcm_oga = decode_to_pcm_via_oracle(ctx.oracle_flac, dist_oga, dec_oga_dir, ogg=True)
    assert_pcm_equal(aiff_pcm, pcm_oga, label="Ogg distribution oracle cross-decode")

    # Also verify target decodes oracle-encoded Ogg FLAC
    o_oga = work / "oracle_dist.oga"
    assert_cmd_ok(
        ctx.run_oracle_flac(["--ogg", "--serial-number=2026", "-5", "-f", "-s", "-o", o_oga, aiff_flac], env=env)
    )
    dec_t_dir = work / "dec_oga_t"
    dec_t_dir.mkdir()
    pcm_oga_t = decode_to_pcm_via_oracle(ctx.target_flac, o_oga, dec_t_dir, ogg=True)
    assert_pcm_equal(aiff_pcm, pcm_oga_t, label="Oracle Ogg -> Target decode")

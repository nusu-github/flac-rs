"""Tier 1: `metaflac` Shorthand Operations (F09, F10, F11, F28, F29, F36).

Tests all 11 Vorbis comment ops, CUESHEET import/export + cued seekpoints,
PICTURE import/export + --block-number, ReplayGain (--add-replay-gain,
--scan-replay-gain, --remove-replay-gain), --add-seekpoint, and --add-padding.
"""

from __future__ import annotations

import re

from lib import (
    TestContext,
    assert_cmd_ok,
    gen_cuesheet,
    gen_jpeg,
    gen_multitone,
    gen_png,
    gen_sine,
    gen_vorbis_comment_file,
    test_case,
    write_wav,
)


def _make_flac(ctx: TestContext, name: str, *, num_samples: int = 88200, freq_hz: float = 1000.0, extra_args=()):
    audio = gen_sine(sample_rate=44100, bps=16, channels=2, num_samples=num_samples, freq_hz=freq_hz)
    wav_path = write_wav(ctx.tmp_dir / f"{name}.wav", audio)
    flac_path = ctx.tmp_dir / name
    assert_cmd_ok(
        ctx.run_oracle_flac(["-s", *extra_args, "-o", flac_path, wav_path]),
        f"encode {name}",
    )
    return flac_path


@test_case(tier=1, feature="F10", name="all_11_vorbis_comment_shorthand_ops")
def test_all_11_vorbis_comment_shorthand_ops(ctx: TestContext) -> None:
    flac_path = _make_flac(ctx, "vc.flac", num_samples=8192)

    # 1. --show-vendor-tag
    vendor = ctx.run_target_metaflac(["--show-vendor-tag", flac_path])
    assert_cmd_ok(vendor, "--show-vendor-tag")
    assert len(vendor.stdout_text.strip()) > 0

    # 2. --set-tag (including duplicate keys)
    assert_cmd_ok(
        ctx.run_target_metaflac(
            [
                "--set-tag=TITLE=First Title",
                "--set-tag=TITLE=Second Title",
                "--set-tag=ARTIST=Some Artist",
                "--set-tag=ALBUM=Some Album",
                "--set-tag=GENRE=Electronic",
                flac_path,
            ]
        ),
        "--set-tag",
    )

    # 3. --set-tag-from-file (multiline value)
    note_file = ctx.tmp_dir / "note.txt"
    note_file.write_text("line1\nline2", encoding="utf-8")
    assert_cmd_ok(ctx.run_target_metaflac([f"--set-tag-from-file=NOTES={note_file}", flac_path]), "--set-tag-from-file")

    # 4. --show-tag (case-insensitive)
    r_title = ctx.run_target_metaflac(["--show-tag=title", flac_path])
    assert_cmd_ok(r_title, "--show-tag=title")
    assert r_title.stdout_text == "TITLE=First Title\nTITLE=Second Title\n"

    # 5. --show-all-tags & 6. --export-tags-to
    r_all = ctx.run_target_metaflac(["--show-all-tags", flac_path])
    assert_cmd_ok(r_all, "--show-all-tags")
    exported_path = ctx.tmp_dir / "exported.tags"
    assert_cmd_ok(ctx.run_target_metaflac([f"--export-tags-to={exported_path}", flac_path]), "--export-tags-to")
    assert exported_path.read_bytes() == r_all.stdout, "--export-tags-to must match --show-all-tags"
    assert "NOTES=line1\nline2\n" in r_all.stdout_text

    # 7. --remove-first-tag (deletes only first TITLE)
    assert_cmd_ok(ctx.run_target_metaflac(["--remove-first-tag=title", flac_path]), "--remove-first-tag")
    r_after_first = ctx.run_target_metaflac(["--show-tag=TITLE", flac_path])
    assert_cmd_ok(r_after_first)
    assert r_after_first.stdout_text == "TITLE=Second Title\n"

    # 8. --remove-tag (deletes all matching GENRE)
    assert_cmd_ok(ctx.run_target_metaflac(["--remove-tag=genre", flac_path]), "--remove-tag")
    r_genre = ctx.run_target_metaflac(["--show-tag=GENRE", flac_path])
    assert_cmd_ok(r_genre)
    assert r_genre.stdout_text == ""

    # 9. --remove-all-tags-except (=-delimited list)
    assert_cmd_ok(
        ctx.run_target_metaflac(["--remove-all-tags-except=ARTIST=ALBUM", flac_path]),
        "--remove-all-tags-except",
    )
    r_exc = ctx.run_target_metaflac(["--show-all-tags", flac_path])
    assert_cmd_ok(r_exc)
    assert r_exc.stdout_text == "ARTIST=Some Artist\nALBUM=Some Album\n"

    # 10. --remove-all-tags
    assert_cmd_ok(ctx.run_target_metaflac(["--remove-all-tags", flac_path]), "--remove-all-tags")
    r_empty = ctx.run_target_metaflac(["--show-all-tags", flac_path])
    assert_cmd_ok(r_empty)
    assert r_empty.stdout_text == ""

    # 11. --import-tags-from (file and stdin '-')
    imp_file = ctx.tmp_dir / "import.tags"
    imp_file.write_bytes(gen_vorbis_comment_file([("TRACKNUMBER", "01"), ("DATE", "2026")]))
    assert_cmd_ok(ctx.run_target_metaflac([f"--import-tags-from={imp_file}", flac_path]), "--import-tags-from file")
    assert_cmd_ok(
        ctx.run_target_metaflac(["--import-tags-from=-", flac_path], stdin_bytes=b"COMPOSER=Bach\n"),
        "--import-tags-from stdin",
    )
    r_imp = ctx.run_target_metaflac(["--show-all-tags", flac_path])
    assert_cmd_ok(r_imp)
    assert r_imp.stdout_text == "TRACKNUMBER=01\nDATE=2026\nCOMPOSER=Bach\n"


@test_case(tier=1, feature="F29", name="cuesheet_import_export_and_cued_seekpoints")
def test_cuesheet_import_export_and_cued_seekpoints(ctx: TestContext) -> None:
    flac_path = _make_flac(ctx, "cue_test.flac", num_samples=88200, extra_args=("--no-seektable",))
    cue_in = ctx.tmp_dir / "in.cue"
    cue_in.write_text(gen_cuesheet(num_tracks=2, cdda=True, track_len_samples=44100), encoding="utf-8")

    # Import cuesheet (default adds cued seekpoints to SEEKTABLE)
    assert_cmd_ok(
        ctx.run_target_metaflac([f"--import-cuesheet-from={cue_in}", flac_path]),
        "--import-cuesheet-from",
    )

    lst = ctx.run_oracle_metaflac(["--list", "--block-type=CUESHEET,SEEKTABLE", flac_path])
    assert_cmd_ok(lst, "list cuesheet & seektable")
    assert "type: 5 (CUESHEET)" in lst.stdout_text
    assert "type: 3 (SEEKTABLE)" in lst.stdout_text
    assert "sample_number=40960" in lst.stdout_text

    # Export cuesheet to file and stdout '-'
    cue_out = ctx.tmp_dir / "out.cue"
    assert_cmd_ok(ctx.run_target_metaflac([f"--export-cuesheet-to={cue_out}", flac_path]), "--export-cuesheet-to file")
    cue_stdout = ctx.run_target_metaflac(["--export-cuesheet-to=-", flac_path])
    assert_cmd_ok(cue_stdout, "--export-cuesheet-to=-")
    assert cue_out.read_bytes() == cue_stdout.stdout

    cue_text = cue_out.read_text(encoding="utf-8")
    assert "TRACK 01 AUDIO" in cue_text and "TRACK 02 AUDIO" in cue_text
    assert "REM FLAC__lead-in" in cue_text and "REM FLAC__lead-out" in cue_text


@test_case(tier=1, feature="F11", name="picture_import_export_and_block_number")
def test_picture_import_export_and_block_number(ctx: TestContext) -> None:
    flac_path = _make_flac(ctx, "pic_test.flac", num_samples=8192)
    png_bytes = gen_png(32, 32, indexed=False, rgb=(0x11, 0x77, 0xCC))
    jpg_bytes = gen_jpeg(16, 16)
    png_in = ctx.tmp_dir / "icon.png"
    jpg_in = ctx.tmp_dir / "front.jpg"
    png_in.write_bytes(png_bytes)
    jpg_in.write_bytes(jpg_bytes)

    # Import two pictures (type 1 PNG icon and type 3 JPEG front cover)
    assert_cmd_ok(
        ctx.run_target_metaflac(
            [
                f"--import-picture-from=1|image/png|Icon||{png_in}",
                f"--import-picture-from={jpg_in}",
                flac_path,
            ]
        ),
        "import two pictures",
    )

    # Find exact block numbers of both PICTURE blocks
    lst = ctx.run_oracle_metaflac(["--list", "--block-type=PICTURE", flac_path])
    assert_cmd_ok(lst, "list pictures")
    block_nums = [int(m) for m in re.findall(r"METADATA block #(\d+)", lst.stdout_text)]
    assert len(block_nums) == 2, f"Expected 2 PICTURE blocks, found {block_nums}:\n{lst.stdout_text}"

    # Default --export-picture-to exports first PICTURE (PNG)
    exp_default = ctx.tmp_dir / "exp_first.bin"
    assert_cmd_ok(ctx.run_target_metaflac([f"--export-picture-to={exp_default}", flac_path]), "export first picture")
    assert exp_default.read_bytes() == png_bytes

    # Explicit --block-number selects the second PICTURE (JPEG)
    exp_second = ctx.tmp_dir / "exp_second.bin"
    assert_cmd_ok(
        ctx.run_target_metaflac([f"--block-number={block_nums[1]}", f"--export-picture-to={exp_second}", flac_path]),
        "export second picture via --block-number",
    )
    assert exp_second.read_bytes() == jpg_bytes


@test_case(tier=1, feature="F28", name="replaygain_scan_add_and_remove")
def test_replaygain_scan_add_and_remove(ctx: TestContext) -> None:
    f1 = _make_flac(ctx, "track1.flac", num_samples=44100, freq_hz=1000.0)
    f2 = _make_flac(ctx, "track2.flac", num_samples=44100, freq_hz=440.0)

    # --scan-replay-gain outputs stats without mutating files
    f1_before = f1.read_bytes()
    scan = ctx.run_target_metaflac(["--scan-replay-gain", f1, f2])
    assert_cmd_ok(scan, "--scan-replay-gain")
    lines = scan.stdout_text.strip().splitlines()
    assert len(lines) == 2, f"Expected 2 scan lines, got:\n{scan.stdout_text}"
    for line in lines:
        # Format: <file>: <album_gain> <album_peak> <title_gain> <title_peak>
        parts = line.split(":", 1)[1].strip().split()
        assert len(parts) == 4, f"Unexpected --scan-replay-gain line: {line!r}"
        for tok in parts:
            float(tok)  # must parse as float
    assert f1.read_bytes() == f1_before, "--scan-replay-gain must not modify files"

    # --add-replay-gain writes all 5 tags across both album files
    assert_cmd_ok(ctx.run_target_metaflac(["--add-replay-gain", f1, f2]), "--add-replay-gain")
    for fpath in (f1, f2):
        tags = ctx.run_target_metaflac(["--show-all-tags", fpath])
        assert_cmd_ok(tags)
        for key in (
            "REPLAYGAIN_REFERENCE_LOUDNESS=89.0 dB",
            "REPLAYGAIN_TRACK_GAIN=",
            "REPLAYGAIN_TRACK_PEAK=",
            "REPLAYGAIN_ALBUM_GAIN=",
            "REPLAYGAIN_ALBUM_PEAK=",
        ):
            assert key in tags.stdout_text, f"Missing {key} in {fpath.name}:\n{tags.stdout_text}"

    # --remove-replay-gain removes all 5 ReplayGain tags while preserving user tags
    assert_cmd_ok(ctx.run_target_metaflac(["--set-tag=KEEP=YES", f1]))
    assert_cmd_ok(ctx.run_target_metaflac(["--remove-replay-gain", f1]), "--remove-replay-gain")
    after = ctx.run_target_metaflac(["--show-all-tags", f1])
    assert_cmd_ok(after)
    assert "REPLAYGAIN_" not in after.stdout_text
    assert "KEEP=YES\n" in after.stdout_text


@test_case(tier=1, feature="F09", name="add_seekpoint_and_add_padding")
def test_add_seekpoint_and_add_padding(ctx: TestContext) -> None:
    audio = gen_multitone(sample_rate=44100, bps=16, channels=2, num_samples=88200)
    wav_in = write_wav(ctx.tmp_dir / "sp_pad.wav", audio)
    flac_path = ctx.tmp_dir / "sp_pad.flac"
    assert_cmd_ok(
        ctx.run_oracle_flac(["-s", "--no-seektable", "--no-padding", "-o", flac_path, wav_in]),
        "encode without seektable/padding",
    )

    # --add-seekpoint with #, #x, #s, and X placeholder
    assert_cmd_ok(
        ctx.run_target_metaflac(
            [
                "--add-seekpoint=1000",
                "--add-seekpoint=2x",
                "--add-seekpoint=1s",
                "--add-seekpoint=X",
                flac_path,
            ]
        ),
        "--add-seekpoint specs",
    )
    lst_sp = ctx.run_oracle_metaflac(["--list", "--block-type=SEEKTABLE", flac_path])
    assert_cmd_ok(lst_sp)
    assert "type: 3 (SEEKTABLE)" in lst_sp.stdout_text
    assert "sample_number=0" in lst_sp.stdout_text
    assert "PLACEHOLDER" in lst_sp.stdout_text

    # --add-padding appends exact requested padding length
    assert_cmd_ok(ctx.run_target_metaflac(["--add-padding=512", flac_path]), "--add-padding=512")
    lst_pad = ctx.run_oracle_metaflac(["--list", "--block-type=PADDING", flac_path])
    assert_cmd_ok(lst_pad)
    assert "type: 1 (PADDING)" in lst_pad.stdout_text
    assert "length: 512\n" in lst_pad.stdout_text

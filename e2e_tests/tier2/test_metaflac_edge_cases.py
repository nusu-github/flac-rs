"""Tier 2: `metaflac` Edge Cases, BUG-5, BUG-6, Padding Threshold, Hexdump, Tag/Picture Validation
& All 44 `test/cuesheets/bad.*.cue` Rejections (F08, F09, F10, F11, F27, F29, F35, F36, F37).
"""

from __future__ import annotations

import os
import re

from lib import (
    ExpectedCOracleBug,
    TestContext,
    assert_cmd_fail,
    assert_cmd_ok,
    gen_multitone,
    gen_png,
    test_case,
    write_wav,
)


def _make_flac(ctx: TestContext, name: str, *, padding: int = 0, extra_args=()):
    audio = gen_multitone(sample_rate=44100, bps=16, channels=2, num_samples=4096)
    wav_path = write_wav(ctx.tmp_dir / f"{name}.wav", audio)
    flac_path = ctx.tmp_dir / name
    args = ["-s", "--no-seektable"]
    if padding == 0:
        args.append("--no-padding")
    else:
        args += ["-P", str(padding)]
    args += list(extra_args) + ["-o", flac_path, wav_path]
    assert_cmd_ok(ctx.run_oracle_flac(args), f"encode {name}")
    return wav_path, flac_path


@test_case(tier=2, feature="F37", name="cli_validation_remove_streaminfo_and_append_rejections")
def test_cli_validation_remove_streaminfo_and_append_rejections(ctx: TestContext) -> None:
    _, flac_path = _make_flac(ctx, "mf_val.flac", padding=256)

    # 1. Mixing major & shorthand ops rejected
    assert_cmd_fail(
        ctx.run_target_metaflac(["--list", "--show-sample-rate", flac_path]),
        "mixing major and shorthand ops must fail",
    )
    # 2. >1 major op rejected
    assert_cmd_fail(
        ctx.run_target_metaflac(["--list", "--sort-padding", flac_path]),
        "more than one major op must fail",
    )
    # 3. 0 files rejected
    assert_cmd_fail(ctx.run_target_metaflac(["--list"]), "0 files with --list must fail")
    assert_cmd_fail(ctx.run_target_metaflac([]), "0 args/files must fail")
    # 4. --block-type + --except-block-type conflict rejected
    assert_cmd_fail(
        ctx.run_target_metaflac(["--list", "--block-type=STREAMINFO", "--except-block-type=PADDING", flac_path]),
        "--block-type + --except-block-type must fail",
    )

    # 5. --remove on STREAMINFO (--block-number=0 and --block-type=STREAMINFO) preserves STREAMINFO intact
    for sel in ("--block-number=0", "--block-type=STREAMINFO"):
        assert_cmd_ok(ctx.run_target_metaflac(["--remove", sel, flac_path]), f"--remove {sel}")
        lst = ctx.run_target_metaflac(["--list", "--block-number=0", flac_path])
        assert_cmd_ok(lst)
        assert "type: 0 (STREAMINFO)" in lst.stdout_text

    # 6. --append rejections: STREAMINFO, SEEKTABLE, duplicate VORBIS_COMMENT, multiple --block-number
    si_res = ctx.run_oracle_metaflac(["--list", "--data-format=binary", "--block-number=0", flac_path])
    assert_cmd_ok(si_res, "extract binary STREAMINFO block")
    si_bin = si_res.stdout
    assert len(si_bin) == 38, f"Expected 38-byte binary STREAMINFO block, got {len(si_bin)}"
    assert_cmd_fail(
        ctx.run_target_metaflac(["--append", flac_path], stdin_bytes=si_bin),
        "--append STREAMINFO must fail",
    )

    seektable_bin = bytes([3, 0, 0, 18]) + (b"\xff" * 8) + (b"\x00" * 10)
    assert_cmd_fail(
        ctx.run_target_metaflac(["--append", flac_path], stdin_bytes=seektable_bin),
        "--append SEEKTABLE must fail",
    )

    vc_res = ctx.run_oracle_metaflac(["--list", "--data-format=binary", "--block-type=VORBIS_COMMENT", flac_path])
    assert_cmd_ok(vc_res, "extract binary VORBIS_COMMENT block")
    vc_bin = vc_res.stdout
    assert len(vc_bin) > 4, f"Expected non-empty binary VORBIS_COMMENT block (>4B), got {len(vc_bin)}"
    assert_cmd_fail(
        ctx.run_target_metaflac(["--append", flac_path], stdin_bytes=vc_bin),
        "--append duplicate VORBIS_COMMENT must fail",
    )

    app_bin = bytes([2, 0, 0, 8]) + b"TEST" + b"1234"
    assert_cmd_fail(
        ctx.run_target_metaflac(["--append", "--block-number=0,1", flac_path], stdin_bytes=app_bin),
        "--append with multiple --block-number values must fail",
    )


@test_case(tier=2, feature="F35", name="set_channels_zero_rejected_bug6", c_oracle_bug="BUG-6")
def test_set_channels_zero_rejected_bug6(ctx: TestContext) -> None:
    _, flac_path = _make_flac(ctx, "bug6.flac", padding=0)

    # Setup sanity check: target metaflac must actually read STREAMINFO (blocks trivial exit-1 stub)
    show_init = ctx.run_target_metaflac(["--show-channels", flac_path])
    if not show_init.ok or show_init.stdout_text.strip() != "2":
        raise RuntimeError(
            f"Setup sanity check '--show-channels' failed: rc={show_init.returncode} "
            f"stdout={show_init.stdout_text!r} stderr={show_init.stderr_text!r}"
        )

    # Verify --set-channels=9 is rejected (setup sanity, never masked)
    res_9 = ctx.run_target_metaflac(["--set-channels=9", flac_path])
    if res_9.ok:
        raise RuntimeError("--set-channels=9 unexpectedly succeeded")

    orig_bytes = flac_path.read_bytes()

    # Now test --set-channels=0: MUST be rejected with exit code 1, stderr message, and input file untouched
    res_0 = ctx.run_target_metaflac(["--set-channels=0", flac_path])
    if not res_0.ok:
        if res_0.returncode != 1:
            raise RuntimeError(f"Expected exit code 1 for --set-channels=0, got {res_0.returncode}")
        assert res_0.stderr_text.strip() != "", (
            "--set-channels=0 rejection must emit a non-empty stderr error message (TEST_INFRA.md §4.1)"
        )
        assert flac_path.read_bytes() == orig_bytes, (
            "--set-channels=0 rejection must leave input FLAC file unmodified"
        )
        return  # Fixed behavior!

    # Check exact C oracle BUG-6 symptom: accepted 0 and corrupted STREAMINFO to 8 channels
    show_ch = ctx.run_oracle_metaflac(["--show-channels", flac_path])
    if show_ch.ok and show_ch.stdout_text.strip() == "8":
        raise ExpectedCOracleBug(
            "BUG-6 (src/metaflac/options.c:494): --set-channels=0 accepted and corrupted STREAMINFO to 8 channels",
            bug_id="BUG-6",
        )

    raise RuntimeError(
        f"--set-channels=0 succeeded with unexpected channels value: {show_ch.stdout_text!r}"
    )


@test_case(tier=2, feature="F37", name="list_no_utf8_convert_application_once_bug5", c_oracle_bug="BUG-5")
def test_list_no_utf8_convert_application_once_bug5(ctx: TestContext) -> None:
    audio = gen_multitone(sample_rate=44100, bps=16, channels=2, num_samples=4096)
    wav_in = write_wav(ctx.tmp_dir / "bug5.wav", audio)
    flac_path = ctx.tmp_dir / "bug5.flac"
    enc = ctx.run_oracle_flac(["-s", "--keep-foreign-metadata", "--no-seektable", "-o", flac_path, wav_in])
    if not enc.ok:
        raise RuntimeError(f"Setup encode failed: {enc.stderr_text!r}")

    # Locate first APPLICATION:riff block and its exact 12-byte raw payload
    app_list = ctx.run_oracle_metaflac(["--list", "--block-type=APPLICATION:riff", flac_path])
    if not app_list.ok:
        raise RuntimeError(f"Setup list failed: {app_list.stderr_text!r}")
    nums = [int(m) for m in re.findall(r"METADATA block #(\d+)", app_list.stdout_text)]
    if not nums:
        raise RuntimeError("Setup could not find APPLICATION:riff block")
    blk_num = nums[0]

    raw_payload_res = ctx.run_oracle_metaflac(
        ["--list", "--data-format=binary-headerless", f"--block-number={blk_num}", flac_path]
    )
    if not raw_payload_res.ok or len(raw_payload_res.stdout) != 12:
        raise RuntimeError(f"Unexpected setup payload len: {len(raw_payload_res.stdout)}")
    expected_payload = raw_payload_res.stdout

    # Run target metaflac --no-utf8-convert --list on that APPLICATION block
    res = ctx.run_target_metaflac(["--no-utf8-convert", "--list", f"--block-number={blk_num}", flac_path])
    if not res.ok:
        raise RuntimeError(f"metaflac --no-utf8-convert --list failed: {res.stderr_text!r}")

    marker = b"  data contents:\n"
    if marker not in res.stdout:
        raise RuntimeError(f"Missing '  data contents:\\n' marker in --list output: {res.stdout!r}")
    actual_data = res.stdout.split(marker, 1)[1]

    if actual_data == expected_payload:
        return  # Fixed behavior: payload written exactly once!

    if actual_data == expected_payload * len(expected_payload):
        raise ExpectedCOracleBug(
            f"BUG-5 (src/metaflac/operations.c:767): --no-utf8-convert --list wrote APPLICATION payload "
            f"{len(expected_payload)} times ({len(actual_data)} bytes instead of {len(expected_payload)})",
            bug_id="BUG-5",
        )

    raise RuntimeError(
        f"Unexpected APPLICATION data bytes (len={len(actual_data)} vs expected {len(expected_payload)}): {actual_data!r}"
    )


@test_case(tier=2, feature="F27", name="padding_threshold_hexdump_trailing_and_with_filename_quirk")
def test_padding_threshold_hexdump_trailing_and_with_filename_quirk(ctx: TestContext) -> None:
    # 1. --with-filename + --show-all-tags never prefixes filename (vs --show-tag which does)
    _, flac_fn = _make_flac(ctx, "fn_quirk.flac", padding=0, extra_args=("-T", "KEY=VAL"))
    r_all = ctx.run_target_metaflac(["--with-filename", "--show-all-tags", flac_fn])
    assert_cmd_ok(r_all)
    assert r_all.stdout_text == "KEY=VAL\n", f"--show-all-tags must not prefix filename: {r_all.stdout_text!r}"

    r_one = ctx.run_target_metaflac(["--with-filename", "--show-tag=KEY", flac_fn])
    assert_cmd_ok(r_one)
    assert r_one.stdout_text == f"{flac_fn}:KEY=VAL\n"

    # 2. Padding 1/2/3-byte shrink vs 4-byte in-place threshold (starting from 0 padding)
    for delta, expect_size_diff, expect_pad_lens in [
        (1, -1, []),
        (2, -2, []),
        (3, -3, []),
        (4, 0, [0]),
        (5, 0, [1]),
    ]:
        f_pad = ctx.tmp_dir / f"pad_delta_{delta}.flac"
        _, _ = _make_flac(ctx, f_pad.name, padding=0, extra_args=("-T", "TAG=0123456789"))
        size_before = f_pad.stat().st_size
        shorter = "0123456789"[:-delta]
        assert_cmd_ok(
            ctx.run_target_metaflac(["--remove-tag=TAG", f"--set-tag=TAG={shorter}", f_pad]),
            f"shrink tag by {delta} bytes",
        )
        size_after = f_pad.stat().st_size
        assert size_after - size_before == expect_size_diff, (
            f"delta={delta}: expected size diff {expect_size_diff}, got {size_after - size_before}"
        )
        lst = ctx.run_target_metaflac(["--list", "--block-type=PADDING", f_pad])
        assert_cmd_ok(lst)
        pads = [int(x) for x in re.findall(r"  length: (\d+)", lst.stdout_text)]
        assert pads == expect_pad_lens, f"delta={delta}: expected PADDING lengths {expect_pad_lens}, got {pads}"

    # 3. Hexdump trailing bytes past block length (12-byte payload -> 4 trailing '00' hex & 4 spaces ASCII)
    _, f_hex = _make_flac(ctx, "hex_trail.flac", padding=0)
    # Append APPLICATION block with 12-byte payload "ABCDEFGHIJKL"
    app_blk = bytes([2, 0, 0, 16]) + b"HEXD" + b"ABCDEFGHIJKL"
    assert_cmd_ok(ctx.run_target_metaflac(["--append", f_hex], stdin_bytes=app_blk), "append 12B app block")
    r_hex = ctx.run_target_metaflac(
        ["--list", "--application-data-format=hexdump", "--block-type=APPLICATION:HEXD", f_hex]
    )
    assert_cmd_ok(r_hex)
    expected_line = "    00000000: 41 42 43 44 45 46 47 48 49 4A 4B 4C 00 00 00 00 ABCDEFGHIJKL    "
    assert expected_line in r_hex.stdout_text.splitlines(), (
        f"Expected exact hexdump trailing format:\n  {expected_line!r}\nGot:\n{r_hex.stdout_text!r}"
    )


@test_case(tier=2, feature="F10", name="tag_validation_invalid_utf8_crlf_and_empty_value")
def test_tag_validation_invalid_utf8_crlf_and_empty_value(ctx: TestContext) -> None:
    _, flac_path = _make_flac(ctx, "tag_edge.flac", padding=512)

    # 1. Invalid UTF-8 rejected under --no-utf8-convert --import-tags-from
    bad_utf8 = ctx.tmp_dir / "bad_utf8.tags"
    bad_utf8.write_bytes(b"BADUTF=\xff\xfe\n")
    env_c = {**os.environ, "LC_ALL": "C", "LANG": "C"}
    assert_cmd_fail(
        ctx.run_target_metaflac(["--no-utf8-convert", f"--import-tags-from={bad_utf8}", flac_path], env=env_c),
        "invalid UTF-8 with --no-utf8-convert must fail",
    )

    # 2. Invalid tag field names rejected on --show-tag ('=', '~', control char) and --set-tag
    for bad_name in ("BAD=NAME", "BAD~NAME", "BAD\x01NAME"):
        assert_cmd_fail(
            ctx.run_target_metaflac([f"--show-tag={bad_name}", flac_path]),
            f"--show-tag={bad_name!r} must fail",
        )
    for bad_spec in ("NOEQUALS", "BAD~NAME=val", "BAD\x01NAME=val", "BAD\x1fNAME=val"):
        assert_cmd_fail(
            ctx.run_target_metaflac([f"--set-tag={bad_spec}", flac_path]),
            f"--set-tag={bad_spec!r} must fail",
        )

    # 3. CRLF & missing trailing newline in --import-tags-from accepted cleanly
    crlf_tags = ctx.tmp_dir / "crlf.tags"
    crlf_tags.write_bytes(b"A=one\r\nB=two")
    assert_cmd_ok(ctx.run_target_metaflac([f"--import-tags-from={crlf_tags}", flac_path]), "CRLF import")
    r_crlf = ctx.run_target_metaflac(["--show-all-tags", flac_path])
    assert_cmd_ok(r_crlf)
    assert r_crlf.stdout == b"A=one\nB=two\n"

    # 4. --set-tag="EMPTY=" accepted & preserved in metaflac (unlike flac -T)
    assert_cmd_ok(ctx.run_target_metaflac(["--set-tag=EMPTY=", flac_path]), "--set-tag=EMPTY=")
    r_emp = ctx.run_target_metaflac(["--show-tag=EMPTY", flac_path])
    assert_cmd_ok(r_emp)
    assert r_emp.stdout == b"EMPTY=\n"


@test_case(tier=2, feature="F29", name="all_44_upstream_bad_cuesheets_rejected")
def test_all_44_upstream_bad_cuesheets_rejected(ctx: TestContext) -> None:
    cue_dir = ctx.repo_root / "test" / "cuesheets"
    bad_cues = sorted(cue_dir.glob("bad.*.cue"))
    assert len(bad_cues) == 44, f"Expected 44 bad.*.cue files in {cue_dir}, found {len(bad_cues)}"

    # Fast tiny 44.1 kHz FLAC with STREAMINFO total_samples patched to 211680000 (CD-DA lead-out target)
    _, flac_path = _make_flac(ctx, "cue44_base.flac", padding=0)
    assert_cmd_ok(ctx.run_oracle_metaflac(["--set-total-samples=211680000", flac_path]), "set total_samples=211680000")

    for cue_file in bad_cues:
        res = ctx.run_target_metaflac(["--no-cued-seekpoints", f"--import-cuesheet-from={cue_file}", flac_path])
        assert not res.timed_out and res.returncode >= 0, f"Crash/timeout on {cue_file.name}"
        assert_cmd_fail(res, f"bad cuesheet {cue_file.name} must be rejected")
        assert res.returncode == 1, f"{cue_file.name}: expected rc=1, got {res.returncode}"


@test_case(tier=2, feature="F11", name="invalid_pictures_and_duplicate_type1_icon_rejected")
def test_invalid_pictures_and_duplicate_type1_icon_rejected(ctx: TestContext) -> None:
    _, flac_path = _make_flac(ctx, "pic_edge.flac", padding=512)

    # 1. Non-image file rejected
    not_img = ctx.tmp_dir / "not_an_image.txt"
    not_img.write_bytes(b"This is definitely not a PNG, JPEG, or GIF image.")
    assert_cmd_fail(
        ctx.run_target_metaflac([f"--import-picture-from={not_img}", flac_path]),
        "non-image file must be rejected",
    )

    # 2. Non-32x32 PNG rejected as type 1 (standard 32x32 file icon)
    png16 = ctx.tmp_dir / "small16.png"
    png16.write_bytes(gen_png(16, 16, indexed=False))
    assert_cmd_fail(
        ctx.run_target_metaflac([f"--import-picture-from=1|image/png|BadIcon||{png16}", flac_path]),
        "16x16 PNG as type 1 icon must be rejected",
    )

    # 3. Valid 32x32 PNG accepted once as type 1, then duplicate type 1 rejected
    png32 = ctx.tmp_dir / "icon32.png"
    png32.write_bytes(gen_png(32, 32, indexed=False))
    assert_cmd_ok(
        ctx.run_target_metaflac([f"--import-picture-from=1|image/png|Icon1||{png32}", flac_path]),
        "first 32x32 type 1 icon must succeed",
    )
    assert_cmd_fail(
        ctx.run_target_metaflac([f"--import-picture-from=1|image/png|Icon2||{png32}", flac_path]),
        "duplicate type 1 icon must be rejected",
    )

"""Tier 1: `metaflac` Major Operations & Selectors (F07, F27, F37).

Tests --list (text, --application-data-format=hexdump, --data-format=binary,
--data-format=binary-headerless), --append (incl. --block-number=0), --remove,
--remove-all, --merge-padding (+4B reclaimed per merged boundary),
--sort-padding, selector filters (--block-number, --block-type,
--except-block-type, APPLICATION:riff & APPLICATION:0x72696666), and Ogg FLAC
.oga major-op --list.
"""

from __future__ import annotations

import re

from lib import (
    TestContext,
    assert_cmd_ok,
    gen_multitone,
    test_case,
    write_wav,
)


def _make_rich_flac(ctx: TestContext, name: str = "rich.flac"):
    audio = gen_multitone(sample_rate=44100, bps=16, channels=2, num_samples=8192)
    wav_path = write_wav(
        ctx.tmp_dir / f"{name}.wav",
        audio,
        foreign_before_fmt=[(b"JUNK", b"APP_TEST_DATA")],
    )
    flac_path = ctx.tmp_dir / name
    assert_cmd_ok(
        ctx.run_oracle_flac(
            [
                "-s",
                "--keep-foreign-metadata",
                "-T",
                "TITLE=MajorOp",
                "-P",
                "1024",
                "-o",
                flac_path,
                wav_path,
            ]
        ),
        f"encode rich fixture {name}",
    )
    return wav_path, flac_path


def _block_types(list_text: str) -> list[str]:
    return re.findall(r"  type: \d+ \((\w+)\)", list_text)


@test_case(tier=1, feature="F37", name="list_text_hexdump_binary_and_binary_headerless")
def test_list_text_hexdump_binary_and_binary_headerless(ctx: TestContext) -> None:
    _, flac_path = _make_rich_flac(ctx, "list_modes.flac")

    # 1. Default text --list
    res_txt = ctx.run_target_metaflac(["--list", flac_path])
    assert_cmd_ok(res_txt, "--list text")
    types = _block_types(res_txt.stdout_text)
    assert types[0] == "STREAMINFO"
    assert "APPLICATION" in types and "VORBIS_COMMENT" in types and "PADDING" in types

    # Find first APPLICATION:riff block number (Block 0 foreign metadata = 12B RIFF....WAVE)
    res_app_txt = ctx.run_target_metaflac(["--list", "--block-type=APPLICATION:riff", flac_path])
    assert_cmd_ok(res_app_txt, "--list APPLICATION:riff")
    app_nums = [int(m) for m in re.findall(r"METADATA block #(\d+)", res_app_txt.stdout_text)]
    assert len(app_nums) >= 1, f"Expected APPLICATION:riff blocks:\n{res_app_txt.stdout_text}"
    first_app = app_nums[0]

    # 2. --application-data-format=hexdump
    res_hex = ctx.run_target_metaflac(
        ["--list", "--application-data-format=hexdump", f"--block-number={first_app}", flac_path]
    )
    assert_cmd_ok(res_hex, "--list hexdump")
    assert "    00000000: 52 49 46 46 " in res_hex.stdout_text, f"Expected RIFF hexdump:\n{res_hex.stdout_text}"
    assert "RIFF" in res_hex.stdout_text and "WAVE" in res_hex.stdout_text

    # 3. --data-format=binary: 4-byte header + 4-byte 'riff' ID + 12-byte payload = 20 bytes
    res_bin = ctx.run_target_metaflac(
        ["--list", "--data-format=binary", f"--block-number={first_app}", flac_path]
    )
    assert_cmd_ok(res_bin, "--list binary")
    bin_data = res_bin.stdout
    assert len(bin_data) == 20, f"Expected 20-byte binary APPLICATION block, got {len(bin_data)}"
    assert (bin_data[0] & 0x7F) == 2, f"Expected block type 2 (APPLICATION), got {bin_data[0] & 0x7F}"
    body_len = (bin_data[1] << 16) | (bin_data[2] << 8) | bin_data[3]
    assert body_len == 16
    assert bin_data[4:8] == b"riff"
    assert bin_data[8:12] == b"RIFF" and bin_data[16:20] == b"WAVE"

    # 4. --data-format=binary-headerless: omits 4B block header AND 4B app ID -> 12 bytes
    res_bh = ctx.run_target_metaflac(
        ["--list", "--data-format=binary-headerless", f"--block-number={first_app}", flac_path]
    )
    assert_cmd_ok(res_bh, "--list binary-headerless")
    assert len(res_bh.stdout) == 12
    assert res_bh.stdout[:4] == b"RIFF" and res_bh.stdout[8:12] == b"WAVE"
    assert res_bh.stdout == bin_data[8:]


@test_case(tier=1, feature="F27", name="append_binary_block_at_end_and_after_block_zero")
def test_append_binary_block_at_end_and_after_block_zero(ctx: TestContext) -> None:
    audio = gen_multitone(sample_rate=44100, bps=16, channels=2, num_samples=4096)
    wav_in = write_wav(ctx.tmp_dir / "app_base.wav", audio)
    flac_path = ctx.tmp_dir / "app_base.flac"
    assert_cmd_ok(
        ctx.run_oracle_flac(["-s", "--no-seektable", "-P", "256", "-o", flac_path, wav_in]),
        "encode base for append",
    )

    # Construct valid binary APPLICATION metadata block (type=2, id='TEST', payload=b'HELLO123')
    payload = b"TEST" + b"HELLO123"
    block_bytes = bytes([2, 0, 0, len(payload)]) + payload

    # Append after block #0 (STREAMINFO) -> becomes block #1
    assert_cmd_ok(
        ctx.run_target_metaflac(["--append", "--block-number=0", flac_path], stdin_bytes=block_bytes),
        "--append --block-number=0",
    )
    lst = ctx.run_target_metaflac(["--list", flac_path])
    assert_cmd_ok(lst)
    types = _block_types(lst.stdout_text)
    assert types[0] == "STREAMINFO" and types[1] == "APPLICATION", f"Expected APPLICATION at #1, got {types}"

    # Verify exact bytes via binary-headerless export
    check = ctx.run_target_metaflac(["--list", "--data-format=binary-headerless", "--block-number=1", flac_path])
    assert_cmd_ok(check)
    assert check.stdout == b"HELLO123"

    # Append a second APPLICATION block at the default position (end)
    payload2 = b"END!" + b"WORLD"
    block2 = bytes([2, 0, 0, len(payload2)]) + payload2
    assert_cmd_ok(ctx.run_target_metaflac(["--append", flac_path], stdin_bytes=block2), "--append default end")
    lst2 = ctx.run_target_metaflac(["--list", "--block-type=APPLICATION:END!", flac_path])
    assert_cmd_ok(lst2)
    assert "application ID: 454e4421" in lst2.stdout_text


@test_case(tier=1, feature="F27", name="remove_and_remove_all_with_and_without_padding")
def test_remove_and_remove_all_with_and_without_padding(ctx: TestContext) -> None:
    _, flac1 = _make_rich_flac(ctx, "rem1.flac")
    flac2 = ctx.tmp_dir / "rem2.flac"
    flac2.write_bytes(flac1.read_bytes())

    # --remove APPLICATION blocks (with --dont-use-padding)
    assert_cmd_ok(
        ctx.run_target_metaflac(["--dont-use-padding", "--remove", "--block-type=APPLICATION", flac1]),
        "--remove --block-type=APPLICATION",
    )
    lst1 = ctx.run_target_metaflac(["--list", flac1])
    assert_cmd_ok(lst1)
    assert "APPLICATION" not in _block_types(lst1.stdout_text)
    assert "VORBIS_COMMENT" in _block_types(lst1.stdout_text)

    # --remove-all --dont-use-padding leaves ONLY STREAMINFO
    assert_cmd_ok(ctx.run_target_metaflac(["--dont-use-padding", "--remove-all", flac2]), "--remove-all")
    lst2 = ctx.run_target_metaflac(["--list", flac2])
    assert_cmd_ok(lst2)
    assert _block_types(lst2.stdout_text) == ["STREAMINFO"]
    # File must still decode cleanly
    assert_cmd_ok(ctx.run_oracle_flac(["-t", "-s", flac2]), "oracle test after --remove-all")


@test_case(tier=1, feature="F27", name="merge_padding_reclaims_4_bytes_and_sort_padding")
def test_merge_padding_reclaims_4_bytes_and_sort_padding(ctx: TestContext) -> None:
    audio = gen_multitone(sample_rate=44100, bps=16, channels=2, num_samples=4096)
    wav_in = write_wav(ctx.tmp_dir / "pad_src.wav", audio)
    flac_merge = ctx.tmp_dir / "merge.flac"
    assert_cmd_ok(
        ctx.run_oracle_flac(["-s", "--no-seektable", "-P", "500", "-o", flac_merge, wav_in]),
        "encode base with 500B padding",
    )
    # Add two adjacent trailing padding blocks: 500 + 100 + 200 -> 2 boundaries -> +8 bytes reclaimed = 808
    assert_cmd_ok(ctx.run_target_metaflac(["--add-padding=100", flac_merge]), "add 100B padding")
    assert_cmd_ok(ctx.run_target_metaflac(["--add-padding=200", flac_merge]), "add 200B padding")

    size_before = flac_merge.stat().st_size
    assert_cmd_ok(ctx.run_target_metaflac(["--merge-padding", flac_merge]), "--merge-padding")
    assert flac_merge.stat().st_size == size_before, "--merge-padding must keep exact file size"

    lst_m = ctx.run_target_metaflac(["--list", "--block-type=PADDING", flac_merge])
    assert_cmd_ok(lst_m)
    pad_lens = [int(x) for x in re.findall(r"  length: (\d+)", lst_m.stdout_text)]
    assert pad_lens == [808], f"Expected merged PADDING length 500+100+200+2*4 = 808, got {pad_lens}"

    # --sort-padding moves a non-trailing PADDING block to the end and merges with trailing PADDING
    flac_sort = ctx.tmp_dir / "sort.flac"
    flac_sort.write_bytes(flac_merge.read_bytes())
    # Append an APPLICATION block AFTER the 808B padding without consuming it, then add another 100B padding after it
    app_blk = bytes([2, 0, 0, 8]) + b"SORT" + b"DATA"
    assert_cmd_ok(
        ctx.run_target_metaflac(["--dont-use-padding", "--append", flac_sort], stdin_bytes=app_blk),
        "append app after padding",
    )
    assert_cmd_ok(ctx.run_target_metaflac(["--add-padding=100", flac_sort]), "add trailing 100B padding")

    lst_before_sort = ctx.run_target_metaflac(["--list", flac_sort])
    assert_cmd_ok(lst_before_sort, "--list before --sort-padding")
    before_sort_types = _block_types(lst_before_sort.stdout_text)
    assert before_sort_types.count("PADDING") == 2

    assert_cmd_ok(ctx.run_target_metaflac(["--sort-padding", flac_sort]), "--sort-padding")
    lst_s = ctx.run_target_metaflac(["--list", flac_sort])
    assert_cmd_ok(lst_s)
    after_sort_types = _block_types(lst_s.stdout_text)
    assert after_sort_types.count("PADDING") == 1 and after_sort_types[-1] == "PADDING", (
        f"Expected single trailing PADDING after --sort-padding, got {after_sort_types}"
    )
    lst_pad_s = ctx.run_target_metaflac(["--list", "--block-type=PADDING", flac_sort])
    assert_cmd_ok(lst_pad_s, "--list PADDING after --sort-padding")
    pad_s = [int(x) for x in re.findall(r"  length: (\d+)", lst_pad_s.stdout_text)]
    assert pad_s == [808 + 100 + 4], f"Expected sorted+merged PADDING length 912, got {pad_s}"


@test_case(tier=1, feature="F07", name="selector_filters_application_id_and_ogg_list")
def test_selector_filters_application_id_and_ogg_list(ctx: TestContext) -> None:
    wav_in, flac_path = _make_rich_flac(ctx, "sel.flac")

    # --block-type=APPLICATION:riff and --block-type=APPLICATION:0x72696666 must match identically
    r_ascii = ctx.run_target_metaflac(["--list", "--block-type=APPLICATION:riff", flac_path])
    r_hex = ctx.run_target_metaflac(["--list", "--block-type=APPLICATION:0x72696666", flac_path])
    assert_cmd_ok(r_ascii, "APPLICATION:riff")
    assert_cmd_ok(r_hex, "APPLICATION:0x72696666")
    assert r_ascii.stdout == r_hex.stdout and "type: 2 (APPLICATION)" in r_ascii.stdout_text

    # --except-block-type excludes specified block types
    r_exc = ctx.run_target_metaflac(["--list", "--except-block-type=PADDING,APPLICATION", flac_path])
    assert_cmd_ok(r_exc, "--except-block-type")
    exc_types = _block_types(r_exc.stdout_text)
    assert "PADDING" not in exc_types and "APPLICATION" not in exc_types
    assert "STREAMINFO" in exc_types and "VORBIS_COMMENT" in exc_types

    # Logical AND of --block-number and --block-type
    r_and = ctx.run_target_metaflac(["--list", "--block-number=0,1", "--block-type=STREAMINFO", flac_path])
    assert_cmd_ok(r_and, "--block-number AND --block-type")
    assert _block_types(r_and.stdout_text) == ["STREAMINFO"]

    # Ogg FLAC (.oga) major-op --list succeeds
    oga_path = ctx.tmp_dir / "ogg_meta.oga"
    assert_cmd_ok(
        ctx.run_oracle_flac(["-s", "--ogg", "-T", "TITLE=OggTrack", "-o", oga_path, wav_in]),
        "encode .oga fixture",
    )
    r_ogg = ctx.run_target_metaflac(["--list", oga_path])
    assert_cmd_ok(r_ogg, "metaflac --list on .oga")
    ogg_types = _block_types(r_ogg.stdout_text)
    assert "STREAMINFO" in ogg_types and "VORBIS_COMMENT" in ogg_types
    assert "TITLE=OggTrack" in r_ogg.stdout_text

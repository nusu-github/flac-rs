"""Tier 1: `metaflac` Global Options & STREAMINFO Operations (F08, F27, F35).

Tests --version, --help, -o/--output-name (input untouched),
--preserve-modtime (default OFF vs ON), --with-filename/--no-filename,
--no-utf8-convert, --dont-use-padding, --no-cued-seekpoints, all 9 --show-*
STREAMINFO ops, and all 9 undocumented --set-* STREAMINFO ops.
"""

from __future__ import annotations

import os
import re

from lib import (
    TestContext,
    assert_cmd_ok,
    assert_files_equal,
    gen_cuesheet,
    gen_multitone,
    parse_streaminfo,
    pcm_md5_hex,
    test_case,
    write_wav,
)

VERSION_RE = re.compile(r"^metaflac (1\.5\.0|git-[0-9a-f]+ [0-9]{8})\n$")


def _make_base_flac(ctx: TestContext, name: str = "sample.flac", *, num_samples: int = 8192, padding: int = 4096):
    audio = gen_multitone(sample_rate=44100, bps=16, channels=2, num_samples=num_samples)
    wav_path = write_wav(ctx.tmp_dir / f"{name}.wav", audio)
    flac_path = ctx.tmp_dir / name
    assert_cmd_ok(
        ctx.run_oracle_flac(["-s", "-b", "4096", "-P", str(padding), "-o", flac_path, wav_path]),
        f"encode fixture {name}",
    )
    return audio, flac_path


@test_case(tier=1, feature="F35", name="version_and_help")
def test_version_and_help(ctx: TestContext) -> None:
    ver = ctx.run_target_metaflac(["--version"])
    assert_cmd_ok(ver, "metaflac --version")
    assert VERSION_RE.match(ver.stdout_text), f"Unexpected metaflac --version: {ver.stdout_text!r}"
    assert ver.stderr == b""

    hlp = ctx.run_target_metaflac(["--help"])
    assert_cmd_ok(hlp, "metaflac --help")
    assert len(hlp.stdout_text) > 2000
    assert "--show-md5sum" in hlp.stdout_text and "--list" in hlp.stdout_text
    assert hlp.stderr == b""


@test_case(tier=1, feature="F35", name="output_name_and_preserve_modtime")
def test_output_name_and_preserve_modtime(ctx: TestContext) -> None:
    _, flac_in = _make_base_flac(ctx, "orig.flac")
    orig_snapshot = ctx.tmp_dir / "orig_snapshot.flac"
    orig_snapshot.write_bytes(flac_in.read_bytes())

    # -o / --output-name writes mutated output while leaving input untouched
    out_flac = ctx.tmp_dir / "mutated.flac"
    assert_cmd_ok(
        ctx.run_target_metaflac(["-o", out_flac, "--set-tag=NEWKEY=NEWVAL", flac_in]),
        "metaflac -o --set-tag",
    )
    assert out_flac.is_file()
    assert_files_equal(orig_snapshot, flac_in, "input file must remain untouched with -o")
    tag_out = ctx.run_target_metaflac(["--show-tag=NEWKEY", out_flac])
    assert_cmd_ok(tag_out, "verify tag on -o output")
    assert tag_out.stdout_text == "NEWKEY=NEWVAL\n"

    # --preserve-modtime default is OFF in metaflac (opposite of flac)
    old_mtime = 1600000000
    f_default = ctx.tmp_dir / "mtime_default.flac"
    f_default.write_bytes(orig_snapshot.read_bytes())
    os.utime(f_default, (old_mtime, old_mtime))
    assert_cmd_ok(ctx.run_target_metaflac(["--set-tag=A=1", f_default]), "metaflac default mtime")
    assert int(f_default.stat().st_mtime) > old_mtime + 100000, "Default metaflac edit should update mtime"

    # Explicit --preserve-modtime preserves original mtime
    f_pres = ctx.tmp_dir / "mtime_preserve.flac"
    f_pres.write_bytes(orig_snapshot.read_bytes())
    os.utime(f_pres, (old_mtime, old_mtime))
    assert_cmd_ok(
        ctx.run_target_metaflac(["--preserve-modtime", "--set-tag=A=1", f_pres]),
        "metaflac --preserve-modtime",
    )
    assert int(f_pres.stat().st_mtime) == old_mtime, (
        f"Expected preserved mtime {old_mtime}, got {f_pres.stat().st_mtime}"
    )


@test_case(tier=1, feature="F35", name="with_filename_no_filename_and_global_modifiers")
def test_with_filename_no_filename_and_global_modifiers(ctx: TestContext) -> None:
    _, f1 = _make_base_flac(ctx, "one.flac", num_samples=88200, padding=2048)
    f2 = ctx.tmp_dir / "two.flac"
    f2.write_bytes(f1.read_bytes())

    # Single file default: no filename prefix
    r_single = ctx.run_target_metaflac(["--show-sample-rate", f1])
    assert_cmd_ok(r_single)
    assert r_single.stdout_text == "44100\n"

    # Single file + --with-filename
    r_with = ctx.run_target_metaflac(["--with-filename", "--show-sample-rate", f1])
    assert_cmd_ok(r_with)
    assert r_with.stdout_text == f"{f1}:44100\n"

    # Multi-file default: filename prefix ON
    r_multi = ctx.run_target_metaflac(["--show-sample-rate", f1, f2])
    assert_cmd_ok(r_multi)
    assert r_multi.stdout_text == f"{f1}:44100\n{f2}:44100\n"

    # Multi-file + --no-filename: suppresses prefix
    r_no = ctx.run_target_metaflac(["--no-filename", "--show-sample-rate", f1, f2])
    assert_cmd_ok(r_no)
    assert r_no.stdout_text == "44100\n44100\n"

    # --no-utf8-convert under LC_ALL=C preserves raw UTF-8 tag bytes
    env_c = {**os.environ, "LC_ALL": "C", "LANG": "C"}
    assert_cmd_ok(
        ctx.run_target_metaflac(["--no-utf8-convert", "--set-tag=TITLE=Café 日本語", f1], env=env_c),
        "--no-utf8-convert --set-tag",
    )
    r_utf8 = ctx.run_target_metaflac(["--no-utf8-convert", "--show-tag=TITLE", f1], env=env_c)
    assert_cmd_ok(r_utf8)
    assert r_utf8.stdout == "TITLE=Café 日本語\n".encode("utf-8")

    # --dont-use-padding grows file instead of consuming existing PADDING
    f_pad_reuse = ctx.tmp_dir / "pad_reuse.flac"
    f_pad_noreuse = ctx.tmp_dir / "pad_noreuse.flac"
    f_pad_reuse.write_bytes(f2.read_bytes())
    f_pad_noreuse.write_bytes(f2.read_bytes())
    orig_size = f_pad_reuse.stat().st_size

    assert_cmd_ok(ctx.run_target_metaflac(["--set-tag=COMMENT=" + "X" * 100, f_pad_reuse]))
    assert f_pad_reuse.stat().st_size == orig_size, "Default edit should consume PADDING in-place"

    assert_cmd_ok(ctx.run_target_metaflac(["--dont-use-padding", "--set-tag=COMMENT=" + "X" * 100, f_pad_noreuse]))
    assert f_pad_noreuse.stat().st_size > orig_size, "--dont-use-padding must not consume existing PADDING"

    # --no-cued-seekpoints suppresses SEEKTABLE insertion during --import-cuesheet-from
    cue_path = ctx.tmp_dir / "cd.cue"
    cue_path.write_text(gen_cuesheet(num_tracks=2, cdda=True, track_len_samples=44100), encoding="utf-8")
    f_nocue_sp = ctx.tmp_dir / "nocue_sp.flac"
    assert_cmd_ok(
        ctx.run_oracle_flac(["-s", "--no-seektable", "-o", f_nocue_sp, ctx.tmp_dir / "one.flac.wav"]),
        "encode without seektable",
    )
    assert_cmd_ok(
        ctx.run_target_metaflac(["--no-cued-seekpoints", f"--import-cuesheet-from={cue_path}", f_nocue_sp]),
        "import cuesheet with --no-cued-seekpoints",
    )
    lst = ctx.run_oracle_metaflac(["--list", f_nocue_sp])
    assert_cmd_ok(lst)
    assert "type: 5 (CUESHEET)" in lst.stdout_text
    assert "type: 3 (SEEKTABLE)" not in lst.stdout_text


@test_case(tier=1, feature="F08", name="all_9_show_streaminfo_ops")
def test_all_9_show_streaminfo_ops(ctx: TestContext) -> None:
    audio, flac_path = _make_base_flac(ctx, "show9.flac", num_samples=8192)
    si = parse_streaminfo(flac_path)
    expected_md5 = pcm_md5_hex(audio)
    assert si.md5sum == expected_md5

    checks = [
        ("--show-md5sum", expected_md5),
        ("--show-min-blocksize", str(si.min_blocksize)),
        ("--show-max-blocksize", str(si.max_blocksize)),
        ("--show-min-framesize", str(si.min_framesize)),
        ("--show-max-framesize", str(si.max_framesize)),
        ("--show-sample-rate", "44100"),
        ("--show-channels", "2"),
        ("--show-bps", "16"),
        ("--show-total-samples", "8192"),
    ]
    for opt, expected in checks:
        res = ctx.run_target_metaflac([opt, flac_path])
        assert_cmd_ok(res, f"metaflac {opt}")
        assert res.stdout_text == f"{expected}\n", f"{opt}: expected {expected!r}, got {res.stdout_text!r}"

    # All 9 in a single invocation print in exact CLI order
    all_res = ctx.run_target_metaflac([opt for opt, _ in checks] + [flac_path])
    assert_cmd_ok(all_res, "all 9 --show-* combined")
    assert all_res.stdout_text.splitlines() == [exp for _, exp in checks]


@test_case(tier=1, feature="F27", name="all_9_set_streaminfo_ops_and_caution_warning")
def test_all_9_set_streaminfo_ops_and_caution_warning(ctx: TestContext) -> None:
    _, flac_path = _make_base_flac(ctx, "set9.flac", num_samples=8192)

    mutations = [
        ("--set-md5sum", "0123456789abcdef0123456789abcdef", "--show-md5sum"),
        ("--set-min-blocksize", "1024", "--show-min-blocksize"),
        ("--set-max-blocksize", "8192", "--show-max-blocksize"),
        ("--set-min-framesize", "100", "--show-min-framesize"),
        ("--set-max-framesize", "9999", "--show-max-framesize"),
        ("--set-sample-rate", "48000", "--show-sample-rate"),
        ("--set-channels", "6", "--show-channels"),
        ("--set-bps", "24", "--show-bps"),
        ("--set-total-samples", "123456", "--show-total-samples"),
    ]

    for set_opt, new_val, show_opt in mutations:
        res = ctx.run_target_metaflac([f"{set_opt}={new_val}", flac_path])
        assert_cmd_ok(res, f"metaflac {set_opt}={new_val}")
        assert "warning" in res.stderr_text.lower() and "caution" in res.stderr_text.lower(), (
            f"Expected caution warning on stderr for {set_opt}, got: {res.stderr_text!r}"
        )

        check = ctx.run_target_metaflac([show_opt, flac_path])
        assert_cmd_ok(check, f"verify {show_opt}")
        assert check.stdout_text == f"{new_val}\n", f"After {set_opt}={new_val}, {show_opt} gave {check.stdout_text!r}"

    # Verify binary STREAMINFO header matches all 9 mutations
    si = parse_streaminfo(flac_path)
    assert si.md5sum == "0123456789abcdef0123456789abcdef"
    assert (si.min_blocksize, si.max_blocksize) == (1024, 8192)
    assert (si.min_framesize, si.max_framesize) == (100, 9999)
    assert (si.sample_rate, si.channels, si.bps, si.total_samples) == (48000, 6, 24, 123456)

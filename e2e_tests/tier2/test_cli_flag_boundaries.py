"""Tier 2: `flac` CLI Flag Boundaries, Rejections, Ordering Quirks & Unicode Filenames
(F18, F22, F23, F24, F25, F26, F28, F30, F31, F32, F33, F34).
"""

from __future__ import annotations

from lib import (
    TestContext,
    assert_cmd_fail,
    assert_cmd_ok,
    assert_files_equal,
    assert_pcm_equal,
    decode_to_pcm_via_oracle,
    gen_multitone,
    gen_sine,
    parse_streaminfo,
    pcm_md5_hex,
    read_wav,
    test_case,
    write_raw,
    write_wav,
)


def _make_wav_and_flac(ctx: TestContext, name: str = "cli_src", *, sr: int = 44100, num_samples: int = 8192):
    audio = gen_multitone(sample_rate=sr, bps=16, channels=2, num_samples=num_samples)
    wav_path = write_wav(ctx.tmp_dir / f"{name}.wav", audio)
    flac_path = ctx.tmp_dir / f"{name}.flac"
    assert_cmd_ok(ctx.run_oracle_flac(["-s", "-o", flac_path, wav_path]), f"encode {name}")
    return audio, wav_path, flac_path


@test_case(tier=2, feature="F30", name="invalid_cli_flags_and_incompatible_combinations")
def test_invalid_cli_flags_and_incompatible_combinations(ctx: TestContext) -> None:
    _, wav1, flac1 = _make_wav_and_flac(ctx, "inv1")
    wav2 = write_wav(ctx.tmp_dir / "inv2.wav", gen_sine(sample_rate=44100, bps=16, channels=2, num_samples=4096))
    oga1 = ctx.tmp_dir / "inv1.oga"
    assert_cmd_ok(ctx.run_oracle_flac(["-s", "--ogg", "-o", oga1, wav1]), "encode oga fixture")

    invalid_invocations = [
        # Reserved compression level 9
        ("dash_9", ["-s", "-9", "-o", ctx.tmp_dir / "e1.flac", wav1]),
        ("compression_level_9", ["-s", "--compression-level-9", "-o", ctx.tmp_dir / "e2.flac", wav1]),
        # Removed legacy 1.5.0 options
        ("removed_H", ["-H", wav1]),
        ("removed_explain", ["--explain", wav1]),
        ("removed_sector_align", ["--sector-align", wav1]),
        # Multiple mutually exclusive --force-*-format flags
        ("multi_force_fmt", ["-d", "-s", "--force-aiff-format", "--force-rf64-format", "-o", ctx.tmp_dir / "e3.bin", flac1]),
        # -o with multiple input files
        ("output_name_two_files", ["-s", "-o", ctx.tmp_dir / "e4.flac", wav1, wav2]),
        # -t incompatible with --skip, --until, --cue, --keep-foreign-metadata
        ("test_with_skip", ["-t", "-s", "--skip=100", flac1]),
        ("test_with_until", ["-t", "-s", "--until=1000", flac1]),
        ("test_with_cue", ["-t", "-s", "--cue=1.1", flac1]),
        ("test_with_keep_fm", ["-t", "-s", "--keep-foreign-metadata", flac1]),
        # --decode-chained-stream incompatibilities
        ("chained_with_F", ["-d", "-s", "--ogg", "--decode-chained-stream", "-F", "-o", ctx.tmp_dir / "e5.wav", oga1]),
        ("chained_with_skip", ["-d", "-s", "--ogg", "--decode-chained-stream", "--skip=10", "-o", ctx.tmp_dir / "e6.wav", oga1]),
        ("chained_on_encode", ["-s", "--decode-chained-stream", "-o", ctx.tmp_dir / "e7.flac", wav1]),
        # Invalid ReplayGain synthesis spec (extra '1' after 'a' and 'L' after 'n')
        ("bad_rg_spec", ["-d", "-s", "--apply-replaygain-which-is-not-lossless=0a1nL1", "-o", ctx.tmp_dir / "e8.wav", flac1]),
    ]
    for label, args in invalid_invocations:
        res = ctx.run_target_flac(args)
        assert_cmd_fail(res, f"invalid CLI combination '{label}' must fail")
        assert res.returncode == 1, f"{label}: expected rc=1, got {res.returncode}"


@test_case(tier=2, feature="F18", name="non_subset_rejected_without_lax")
def test_non_subset_rejected_without_lax(ctx: TestContext) -> None:
    _, wav44, _ = _make_wav_and_flac(ctx, "sub44", sr=44100, num_samples=8192)
    _, wav96, _ = _make_wav_and_flac(ctx, "sub96", sr=96000, num_samples=36000)

    cases = [
        ("b8192_at_44k", ["-s", "-b", "8192", "-o", ctx.tmp_dir / "ns1.flac", wav44]),
        ("l16_at_44k", ["-s", "-l", "16", "-o", ctx.tmp_dir / "ns2.flac", wav44]),
        ("r10_at_44k", ["-s", "-r", "10", "-o", ctx.tmp_dir / "ns3.flac", wav44]),
        ("b32768_at_96k", ["-s", "-b", "32768", "-o", ctx.tmp_dir / "ns4.flac", wav96]),
    ]
    for label, args in cases:
        res = ctx.run_target_flac(args)
        assert_cmd_fail(res, f"non-subset {label} without --lax must fail")
        assert res.returncode == 1


@test_case(tier=2, feature="F23", name="preset_first_override_ordering_and_threads_bounds")
def test_preset_first_override_ordering_and_threads_bounds(ctx: TestContext) -> None:
    _, wav_in, _ = _make_wav_and_flac(ctx, "order", num_samples=16384)

    # Preset-first ordering: -l 12 -6 must be bit-identical to -7 (both use blocksize=4096, lpc=12, etc.?
    # Verified empirically on C oracle: -l 12 -6 == -7, and -0M == -M0 == -1!)
    out_l12_6 = ctx.tmp_dir / "l12_6.flac"
    out_7 = ctx.tmp_dir / "lvl7.flac"
    assert_cmd_ok(ctx.run_target_flac(["-s", "-l", "12", "-6", "-o", out_l12_6, wav_in]), "-l 12 -6")
    assert_cmd_ok(ctx.run_target_flac(["-s", "-7", "-o", out_7, wav_in]), "-7")
    assert_files_equal(out_l12_6, out_7, "preset-first ordering: -l 12 -6 vs -7")

    out_0M = ctx.tmp_dir / "o_0M.flac"
    out_M0 = ctx.tmp_dir / "o_M0.flac"
    out_1 = ctx.tmp_dir / "o_1.flac"
    assert_cmd_ok(ctx.run_target_flac(["-s", "-0M", "-o", out_0M, wav_in]), "-0M")
    assert_cmd_ok(ctx.run_target_flac(["-s", "-M0", "-o", out_M0, wav_in]), "-M0")
    assert_cmd_ok(ctx.run_target_flac(["-s", "-1", "-o", out_1, wav_in]), "-1")
    assert_files_equal(out_0M, out_M0, "-0M vs -M0")
    assert_files_equal(out_0M, out_1, "-0M vs -1")

    # -j 0 bit-identical to -j 1
    out_j0 = ctx.tmp_dir / "j0.flac"
    out_j1 = ctx.tmp_dir / "j1.flac"
    assert_cmd_ok(ctx.run_target_flac(["-s", "-5", "-j", "0", "-o", out_j0, wav_in]), "-j 0")
    assert_cmd_ok(ctx.run_target_flac(["-s", "-5", "-j", "1", "-o", out_j1, wav_in]), "-j 1")
    assert_files_equal(out_j0, out_j1, "-j 0 vs -j 1")

    # -j 65 warns and succeeds (rc=0); with -w fails (rc=1)
    out_j65 = ctx.tmp_dir / "j65.flac"
    r_j65 = ctx.run_target_flac(["-s", "-5", "-j", "65", "-o", out_j65, wav_in])
    assert_cmd_ok(r_j65, "-j 65 without -w")
    assert "warning" in r_j65.stderr_text.lower()

    r_j65_w = ctx.run_target_flac(["-s", "-w", "-5", "-j", "65", "-o", ctx.tmp_dir / "j65w.flac", wav_in])
    assert_cmd_fail(r_j65_w, "-j 65 with -w must fail")
    assert r_j65_w.returncode == 1


@test_case(tier=2, feature="F31", name="tags_input_size_and_skip_until_boundaries")
def test_tags_input_size_and_skip_until_boundaries(ctx: TestContext) -> None:
    audio, wav_in, flac_in = _make_wav_and_flac(ctx, "bnd", num_samples=8192)

    # 1. Empty tag -T "ARTIST=" is silently skipped in flac (unlike metaflac)
    f_empty_tag = ctx.tmp_dir / "empty_tag.flac"
    assert_cmd_ok(ctx.run_target_flac(["-s", "-T", "ARTIST=", "-o", f_empty_tag, wav_in]), "-T ARTIST=")
    tags_out = ctx.run_oracle_metaflac(["--export-tags-to=-", f_empty_tag])
    assert_cmd_ok(tags_out)
    assert tags_out.stdout == b"", f"Expected empty tag to be skipped by flac, got {tags_out.stdout!r}"

    # 2. -T "NOEQUALS" rejected (rc=1)
    assert_cmd_fail(
        ctx.run_target_flac(["-s", "-T", "NOEQUALS", "-o", ctx.tmp_dir / "bad_t.flac", wav_in]),
        "-T NOEQUALS must fail",
    )

    # 3. --tag-from-file with embedded NUL byte and >= 1 MiB rejected (rc=1)
    nul_file = ctx.tmp_dir / "has_nul.txt"
    nul_file.write_bytes(b"hello\x00world")
    assert_cmd_fail(
        ctx.run_target_flac(["-s", f"--tag-from-file=DESC={nul_file}", "-o", ctx.tmp_dir / "t_nul.flac", wav_in]),
        "--tag-from-file with NUL byte must fail",
    )

    big_file = ctx.tmp_dir / "one_mib.txt"
    big_file.write_bytes(b"A" * (1024 * 1024))
    assert_cmd_fail(
        ctx.run_target_flac(["-s", f"--tag-from-file=BIG={big_file}", "-o", ctx.tmp_dir / "t_big.flac", wav_in]),
        "--tag-from-file >= 1 MiB must fail",
    )

    # 4. --input-size boundaries on RAW stdin vs regular file
    raw_in = write_raw(ctx.tmp_dir / "isize.raw", audio, endian="little", signed=True)
    raw_bytes = raw_in.read_bytes()  # 8192 * 4 = 32768 bytes
    raw_flags = [
        "-s",
        "--force-raw-format",
        "--endian=little",
        "--sign=signed",
        "--channels=2",
        "--bps=16",
        "--sample-rate=44100",
    ]
    # > stdin with -w fails (unexpected EOF warning promoted to error)
    assert_cmd_fail(
        ctx.run_target_flac(
            [*raw_flags, "-w", f"--input-size={len(raw_bytes) + 400}", "-o", ctx.tmp_dir / "is_big.flac", "-"],
            stdin_bytes=raw_bytes,
        ),
        "--input-size > stdin with -w must fail",
    )
    # Unaligned --input-size fails
    assert_cmd_fail(
        ctx.run_target_flac(
            [*raw_flags, f"--input-size={len(raw_bytes) - 1}", "-o", ctx.tmp_dir / "is_unaligned.flac", "-"],
            stdin_bytes=raw_bytes,
        ),
        "unaligned --input-size must fail",
    )
    # --input-size on regular file fails
    assert_cmd_fail(
        ctx.run_target_flac(
            [*raw_flags, f"--input-size={len(raw_bytes)}", "-o", ctx.tmp_dir / "is_reg.flac", raw_in]
        ),
        "--input-size on regular file must fail",
    )

    # 5. --until <= --skip rejected on both encode & decode
    for bad_until in ("1000", "500"):
        assert_cmd_fail(
            ctx.run_target_flac(["-s", "--skip=1000", f"--until={bad_until}", "-o", ctx.tmp_dir / "u1.flac", wav_in]),
            f"encode --skip=1000 --until={bad_until} must fail",
        )
        assert_cmd_fail(
            ctx.run_target_flac(["-d", "-s", "--skip=1000", f"--until={bad_until}", "-o", ctx.tmp_dir / "u2.wav", flac_in]),
            f"decode --skip=1000 --until={bad_until} must fail",
        )

    # 6. --skip >= total_samples on decode fails (both == and >)
    for bad_skip in ("8192", "9000"):
        assert_cmd_fail(
            ctx.run_target_flac(["-d", "-s", f"--skip={bad_skip}", "-o", ctx.tmp_dir / "s_dec.wav", flac_in]),
            f"decode --skip={bad_skip} (>= total_samples) must fail",
        )

    # 7. --skip on encode: == total_samples writes 0-sample FLAC (rc=0), > total_samples fails (rc=1)
    f_skip_eq = ctx.tmp_dir / "skip_eq.flac"
    assert_cmd_ok(ctx.run_target_flac(["-s", "--skip=8192", "-o", f_skip_eq, wav_in]), "encode --skip == total_samples")
    assert parse_streaminfo(f_skip_eq).total_samples == 0

    assert_cmd_fail(
        ctx.run_target_flac(["-s", "--skip=8193", "-o", ctx.tmp_dir / "skip_gt.flac", wav_in]),
        "encode --skip > total_samples must fail",
    )


@test_case(tier=2, feature="F30", name="unicode_filenames_roundtrip")
def test_unicode_filenames_roundtrip(ctx: TestContext) -> None:
    audio = gen_multitone(sample_rate=44100, bps=16, channels=2, num_samples=4096)
    expected_md5 = pcm_md5_hex(audio)

    for stem in ("שלום", "Prøve", "🤔"):
        wav_in = write_wav(ctx.tmp_dir / f"{stem}.wav", audio)
        flac_out = ctx.tmp_dir / f"{stem}.flac"
        wav_dec = ctx.tmp_dir / f"{stem}_dec.wav"

        assert_cmd_ok(ctx.run_target_flac(["-s", "-o", flac_out, wav_in]), f"encode {stem}.flac")
        assert flac_out.is_file()
        assert parse_streaminfo(flac_out).md5sum == expected_md5

        assert_cmd_ok(ctx.run_target_flac(["-t", "-s", flac_out]), f"test {stem}.flac")
        assert_cmd_ok(ctx.run_target_flac(["-d", "-s", "-o", wav_dec, flac_out]), f"decode {stem}.flac")
        assert_pcm_equal(audio, read_wav(wav_dec), f"unicode filename {stem}")
        assert_pcm_equal(audio, decode_to_pcm_via_oracle(ctx.oracle_flac, flac_out, ctx.tmp_dir), f"oracle {stem}")

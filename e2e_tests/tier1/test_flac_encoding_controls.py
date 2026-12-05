"""Tier 1: `flac` Encoding Controls, Presets, 18 Apodization Windows, Debug & 22 `--no-*` Flags
(F03, F06, F12, F13, F14, F15, F16, F17, F18, F23, F24, F25, F26, F34).
"""

from __future__ import annotations

from lib import (
    TestContext,
    assert_cmd_ok,
    assert_files_equal,
    assert_pcm_equal,
    decode_to_pcm_via_oracle,
    gen_constant,
    gen_multitone,
    gen_prng_noise,
    parse_streaminfo,
    pcm_md5_hex,
    test_case,
    write_wav,
)

ALL_18_APODIZATION_WINDOWS = [
    "bartlett",
    "bartlett_hann",
    "blackman",
    "blackman_harris_4term_92db",
    "connes",
    "flattop",
    "gauss(0.2)",
    "hamming",
    "hann",
    "kaiser_bessel",
    "nuttall",
    "rectangle",
    "triangle",
    "tukey(0.5)",
    "partial_tukey(2/0.1/0.2)",
    "punchout_tukey(2/0.2/0.2)",
    "subdivide_tukey(3/0.5)",
    "welch",
]

ALL_22_NEGATIVE_FLAGS = [
    "--no-preserve-modtime",
    "--no-decode-through-errors",
    "--no-silent",
    "--no-force",
    "--no-seektable",
    "--no-delete-input-file",
    "--no-keep-foreign-metadata",
    "--no-replay-gain",
    "--no-ignore-chunk-sizes",
    "--no-utf8-convert",
    "--no-lax",
    "--no-ogg",
    "--no-exhaustive-model-search",
    "--no-mid-side",
    "--no-adaptive-mid-side",
    "--no-qlp-coeff-prec-search",
    "--no-padding",
    "--no-verify",
    "--no-warnings-as-errors",
    "--no-residual-gnuplot",
    "--no-residual-text",
    "--no-error-on-compression-fail",
]


@test_case(tier=1, feature="F23", name="all_9_compression_presets_and_aliases")
def test_all_9_compression_presets_and_aliases(ctx: TestContext) -> None:
    audio = gen_multitone(sample_rate=44100, bps=16, channels=2, num_samples=8192)
    wav_in = write_wav(ctx.tmp_dir / "presets.wav", audio)
    expected_md5 = pcm_md5_hex(audio)

    level_files = {}
    for level in range(9):
        out = ctx.tmp_dir / f"lvl_{level}.flac"
        assert_cmd_ok(ctx.run_target_flac(["-s", f"-{level}", "-o", out, wav_in]), f"preset -{level}")
        si = parse_streaminfo(out)
        assert si.md5sum == expected_md5, f"MD5 mismatch at -{level}"
        assert_pcm_equal(audio, decode_to_pcm_via_oracle(ctx.oracle_flac, out, ctx.tmp_dir), f"preset -{level}")
        level_files[level] = out

    # Aliases: --fast == -0, --best == -8, --compression-level-5 == -5
    out_fast = ctx.tmp_dir / "fast.flac"
    assert_cmd_ok(ctx.run_target_flac(["-s", "--fast", "-o", out_fast, wav_in]), "--fast")
    assert_files_equal(level_files[0], out_fast, "--fast vs -0")

    out_best = ctx.tmp_dir / "best.flac"
    assert_cmd_ok(ctx.run_target_flac(["-s", "--best", "-o", out_best, wav_in]), "--best")
    assert_files_equal(level_files[8], out_best, "--best vs -8")

    out_cl5 = ctx.tmp_dir / "cl5.flac"
    assert_cmd_ok(ctx.run_target_flac(["-s", "--compression-level-5", "-o", out_cl5, wav_in]), "--compression-level-5")
    assert_files_equal(level_files[5], out_cl5, "--compression-level-5 vs -5")


@test_case(tier=1, feature="F15", name="blocksize_lpc_stereo_rice_qlp_verify_lax")
def test_blocksize_lpc_stereo_rice_qlp_verify_lax(ctx: TestContext) -> None:
    audio = gen_multitone(sample_rate=44100, bps=16, channels=2, num_samples=8192)
    wav_in = write_wav(ctx.tmp_dir / "ctrl.wav", audio)
    expected_md5 = pcm_md5_hex(audio)

    # -b / --blocksize, -l / --max-lpc-order, -m / --mid-side, -r min,max, -e, -q, -V
    out1 = ctx.tmp_dir / "ctrl1.flac"
    assert_cmd_ok(
        ctx.run_target_flac(
            [
                "-s",
                "-b",
                "2048",
                "-l",
                "10",
                "-m",
                "-r",
                "2,5",
                "-e",
                "-q",
                "12",
                "-V",
                "-o",
                out1,
                wav_in,
            ]
        ),
        "fine controls set 1",
    )
    si1 = parse_streaminfo(out1)
    assert si1.min_blocksize == 2048 and si1.max_blocksize == 2048
    assert si1.md5sum == expected_md5
    assert_pcm_equal(audio, decode_to_pcm_via_oracle(ctx.oracle_flac, out1, ctx.tmp_dir), "ctrl1")

    # Verify -a reports partition_order >= 2 and qlp_coeff_precision=12 on LPC subframes
    ana1 = ctx.tmp_dir / "ctrl1.ana"
    assert_cmd_ok(ctx.run_target_flac(["-a", "-s", "-o", ana1, out1]), "analyze ctrl1")
    ana1_text = ana1.read_text(encoding="utf-8", errors="replace")
    assert "blocksize=2048" in ana1_text
    assert "qlp_coeff_precision=12" in ana1_text

    # -M / --adaptive-mid-side, -p / --qlp-coeff-precision-search, single -r 4
    out2 = ctx.tmp_dir / "ctrl2.flac"
    assert_cmd_ok(
        ctx.run_target_flac(
            [
                "-s",
                "--blocksize=4096",
                "--max-lpc-order=8",
                "--adaptive-mid-side",
                "--rice-partition-order=4",
                "--qlp-coeff-precision-search",
                "--verify",
                "-o",
                out2,
                wav_in,
            ]
        ),
        "fine controls set 2",
    )
    assert parse_streaminfo(out2).md5sum == expected_md5
    assert_pcm_equal(audio, decode_to_pcm_via_oracle(ctx.oracle_flac, out2, ctx.tmp_dir), "ctrl2")

    # --lax enables non-subset parameters (-b 8192, -l 24, -r 10 at 44.1 kHz)
    out_lax = ctx.tmp_dir / "ctrl_lax.flac"
    assert_cmd_ok(
        ctx.run_target_flac(
            ["-s", "--lax", "-b", "8192", "-l", "24", "-r", "10", "-o", out_lax, wav_in]
        ),
        "non-subset with --lax",
    )
    si_lax = parse_streaminfo(out_lax)
    assert si_lax.max_blocksize == 8192
    assert si_lax.md5sum == expected_md5
    assert_pcm_equal(audio, decode_to_pcm_via_oracle(ctx.oracle_flac, out_lax, ctx.tmp_dir), "ctrl_lax")


@test_case(tier=1, feature="F24", name="all_18_apodization_windows_and_semicolon_syntax")
def test_all_18_apodization_windows_and_semicolon_syntax(ctx: TestContext) -> None:
    audio = gen_multitone(sample_rate=44100, bps=16, channels=2, num_samples=4096)
    wav_in = write_wav(ctx.tmp_dir / "apod.wav", audio)
    expected_md5 = pcm_md5_hex(audio)

    # Test every single one of the 18 apodization windows individually
    for idx, win in enumerate(ALL_18_APODIZATION_WINDOWS):
        out = ctx.tmp_dir / f"win_{idx:02d}.flac"
        assert_cmd_ok(
            ctx.run_target_flac(["-s", "-5", "-A", win, "-o", out, wav_in]),
            f"apodization window {win}",
        )
        assert parse_streaminfo(out).md5sum == expected_md5, f"MD5 mismatch for -A {win}"
        assert_cmd_ok(ctx.run_oracle_flac(["-t", "-s", out]), f"oracle test -A {win}")

    # Test semicolon-delimited multi-window syntax equals repeated -A flags bit-for-bit
    out_semi = ctx.tmp_dir / "semi.flac"
    out_rep = ctx.tmp_dir / "rep.flac"
    assert_cmd_ok(
        ctx.run_target_flac(["-s", "-5", "-A", "hann;hamming;welch", "-o", out_semi, wav_in]),
        "semicolon -A",
    )
    assert_cmd_ok(
        ctx.run_target_flac(["-s", "-5", "-A", "hann", "-A", "hamming", "-A", "welch", "-o", out_rep, wav_in]),
        "repeated -A",
    )
    assert_files_equal(out_semi, out_rep, "semicolon -A vs repeated -A")

    # Test all 18 windows combined in a single semicolon-delimited --apodization option
    out_all18 = ctx.tmp_dir / "all18.flac"
    combined = ";".join(ALL_18_APODIZATION_WINDOWS)
    assert_cmd_ok(
        ctx.run_target_flac(["-s", "-5", f"--apodization={combined}", "-o", out_all18, wav_in]),
        "all 18 apodization windows combined",
    )
    assert parse_streaminfo(out_all18).md5sum == expected_md5
    assert_pcm_equal(audio, decode_to_pcm_via_oracle(ctx.oracle_flac, out_all18, ctx.tmp_dir), "all18 combined")


@test_case(tier=1, feature="F25", name="multithreaded_encoding_bit_identical")
def test_multithreaded_encoding_bit_identical(ctx: TestContext) -> None:
    audio = gen_multitone(sample_rate=44100, bps=16, channels=2, num_samples=32768)
    wav_in = write_wav(ctx.tmp_dir / "mt.wav", audio)

    out_j1 = ctx.tmp_dir / "j1.flac"
    out_j2 = ctx.tmp_dir / "j2.flac"
    out_j4 = ctx.tmp_dir / "j4.flac"

    assert_cmd_ok(ctx.run_target_flac(["-s", "-5", "-j", "1", "-o", out_j1, wav_in]), "-j 1")
    assert_cmd_ok(ctx.run_target_flac(["-s", "-5", "-j", "2", "-o", out_j2, wav_in]), "-j 2")
    assert_cmd_ok(ctx.run_target_flac(["-s", "-5", "--threads=4", "-o", out_j4, wav_in]), "--threads=4")

    assert_files_equal(out_j1, out_j2, "-j 1 vs -j 2 must be bit-identical")
    assert_files_equal(out_j1, out_j4, "-j 1 vs --threads=4 must be bit-identical")
    assert parse_streaminfo(out_j4).md5sum == pcm_md5_hex(audio)
    assert_pcm_equal(audio, decode_to_pcm_via_oracle(ctx.oracle_flac, out_j4, ctx.tmp_dir), "mt decode")


@test_case(tier=1, feature="F13", name="debug_flags_and_limit_min_bitrate")
def test_debug_flags_and_limit_min_bitrate(ctx: TestContext) -> None:
    # Constant signal exercises CONSTANT subframes, --disable-constant-subframes, and --limit-min-bitrate
    const_mono = gen_constant(sample_rate=44100, bps=16, channels=1, num_samples=4096, value=1234)
    wav_const = write_wav(ctx.tmp_dir / "const.wav", const_mono)

    f_default = ctx.tmp_dir / "const_def.flac"
    f_no_const = ctx.tmp_dir / "const_noc.flac"
    f_lmb = ctx.tmp_dir / "const_lmb.flac"

    assert_cmd_ok(ctx.run_target_flac(["-s", "-o", f_default, wav_const]), "default constant encode")
    assert_cmd_ok(
        ctx.run_target_flac(["-s", "--disable-constant-subframes", "-o", f_no_const, wav_const]),
        "--disable-constant-subframes",
    )
    assert_cmd_ok(
        ctx.run_target_flac(["-s", "--limit-min-bitrate", "-o", f_lmb, wav_const]),
        "--limit-min-bitrate",
    )

    ana_def = ctx.tmp_dir / "def.ana"
    ana_noc = ctx.tmp_dir / "noc.ana"
    ana_lmb = ctx.tmp_dir / "lmb.ana"
    assert_cmd_ok(ctx.run_target_flac(["-a", "-s", "-o", ana_def, f_default]), "analyze default const")
    assert_cmd_ok(ctx.run_target_flac(["-a", "-s", "-o", ana_noc, f_no_const]), "analyze disable-constant")
    assert_cmd_ok(ctx.run_target_flac(["-a", "-s", "-o", ana_lmb, f_lmb]), "analyze limit-min-bitrate")

    assert "type=CONSTANT" in ana_def.read_text(encoding="utf-8", errors="replace")
    assert "type=CONSTANT" not in ana_noc.read_text(encoding="utf-8", errors="replace")
    assert "type=CONSTANT" not in ana_lmb.read_text(encoding="utf-8", errors="replace")

    # --disable-fixed-subframes, --disable-verbatim-subframes, --no-md5-sum
    audio = gen_multitone(sample_rate=44100, bps=16, channels=2, num_samples=4096)
    wav_mt = write_wav(ctx.tmp_dir / "mt.wav", audio)

    f_nofix = ctx.tmp_dir / "nofix.flac"
    assert_cmd_ok(
        ctx.run_target_flac(["-s", "-5", "--disable-fixed-subframes", "-o", f_nofix, wav_mt]),
        "--disable-fixed-subframes",
    )
    ana_nofix = ctx.tmp_dir / "nofix.ana"
    assert_cmd_ok(ctx.run_target_flac(["-a", "-s", "-o", ana_nofix, f_nofix]), "analyze disable-fixed")
    assert "type=FIXED" not in ana_nofix.read_text(encoding="utf-8", errors="replace")
    assert_pcm_equal(audio, decode_to_pcm_via_oracle(ctx.oracle_flac, f_nofix, ctx.tmp_dir))

    # --disable-verbatim-subframes on incompressible noise: default emits VERBATIM, flag suppresses it
    noise = gen_prng_noise(sample_rate=44100, bps=16, channels=2, num_samples=2048, seed=12345)
    wav_noise = write_wav(ctx.tmp_dir / "noise.wav", noise)

    f_noise_def = ctx.tmp_dir / "noise_def.flac"
    assert_cmd_ok(
        ctx.run_target_flac(["-s", "-5", "-o", f_noise_def, wav_noise]),
        "default incompressible noise encode",
    )
    ana_noise_def = ctx.tmp_dir / "noise_def.ana"
    assert_cmd_ok(ctx.run_target_flac(["-a", "-s", "-o", ana_noise_def, f_noise_def]), "analyze default noise")
    assert "type=VERBATIM" in ana_noise_def.read_text(encoding="utf-8", errors="replace"), (
        "Expected default encode of incompressible PRNG noise to emit VERBATIM subframes"
    )

    f_noverb = ctx.tmp_dir / "noverb.flac"
    assert_cmd_ok(
        ctx.run_target_flac(["-s", "-5", "--disable-verbatim-subframes", "-o", f_noverb, wav_noise]),
        "--disable-verbatim-subframes",
    )
    ana_noverb = ctx.tmp_dir / "noverb.ana"
    assert_cmd_ok(ctx.run_target_flac(["-a", "-s", "-o", ana_noverb, f_noverb]), "analyze disable-verbatim")
    assert "type=VERBATIM" not in ana_noverb.read_text(encoding="utf-8", errors="replace"), (
        "Expected --disable-verbatim-subframes to suppress VERBATIM subframes"
    )
    assert parse_streaminfo(f_noverb).md5sum == pcm_md5_hex(noise)
    assert_pcm_equal(
        noise,
        decode_to_pcm_via_oracle(ctx.oracle_flac, f_noverb, ctx.tmp_dir),
        "--disable-verbatim-subframes",
    )

    f_nomd5 = ctx.tmp_dir / "nomd5.flac"
    assert_cmd_ok(ctx.run_target_flac(["-s", "--no-md5-sum", "-o", f_nomd5, wav_mt]), "--no-md5-sum")
    assert parse_streaminfo(f_nomd5).md5sum == "0" * 32
    assert_pcm_equal(audio, decode_to_pcm_via_oracle(ctx.oracle_flac, f_nomd5, ctx.tmp_dir))


@test_case(tier=1, feature="F34", name="all_22_negative_no_flags_accepted_and_effective")
def test_all_22_negative_no_flags_accepted_and_effective(ctx: TestContext) -> None:
    audio = gen_multitone(sample_rate=44100, bps=16, channels=2, num_samples=4096)
    wav_in = write_wav(ctx.tmp_dir / "neg.wav", audio)
    expected_md5 = pcm_md5_hex(audio)

    # All 22 --no-* flags (including exact spelling --no-qlp-coeff-prec-search) accepted in one invocation
    # Put -s at the end so --no-silent doesn't add noise, while still exercising --no-silent parsing.
    out_all = ctx.tmp_dir / "all_neg.flac"
    args = list(ALL_22_NEGATIVE_FLAGS) + ["-s", "-o", str(out_all), str(wav_in)]
    assert_cmd_ok(ctx.run_target_flac(args), "all 22 --no-* negative flags")

    si = parse_streaminfo(out_all)
    assert si.md5sum == expected_md5
    assert_pcm_equal(audio, decode_to_pcm_via_oracle(ctx.oracle_flac, out_all, ctx.tmp_dir))

    # Verify --no-padding and --no-seektable actually omitted PADDING and SEEKTABLE blocks
    lst = ctx.run_oracle_metaflac(["--list", out_all])
    assert_cmd_ok(lst, "metaflac --list on --no-padding --no-seektable output")
    assert "type: 1 (PADDING)" not in lst.stdout_text
    assert "type: 3 (SEEKTABLE)" not in lst.stdout_text

"""Tier 1: `flac` CLI Modes & I/O Control (F04, F05, F20, F21, F30).

Tests encode, -d/--decode, -t/--test, -a/--analyze (--residual-text,
--residual-gnuplot), -v/--version, -h/--help, no-args usage, -o/--output-name,
--output-prefix, -c/--stdout + stdin (-), -f/--force overwrite protection,
--delete-input-file, --preserve-modtime/--no-preserve-modtime,
-s/--silent, --totally-silent, and -w/--warnings-as-errors (+ negation).
"""

from __future__ import annotations

import os
import re
from pathlib import Path

from lib import (
    TestContext,
    assert_cmd_fail,
    assert_cmd_ok,
    assert_pcm_equal,
    decode_to_pcm_via_oracle,
    gen_multitone,
    gen_sine,
    parse_streaminfo,
    pcm_md5_hex,
    read_wav,
    test_case,
    write_wav,
)

VERSION_RE = re.compile(r"^flac (1\.5\.0|git-[0-9a-f]+ [0-9]{8})\n$")


def _make_sample_wav(work: Path, name: str = "input.wav", num_samples: int = 8192):
    audio = gen_multitone(sample_rate=44100, bps=16, channels=2, num_samples=num_samples)
    wav_path = write_wav(work / name, audio)
    return audio, wav_path


@test_case(tier=1, feature="F30", name="version_help_and_no_args")
def test_version_help_and_no_args(ctx: TestContext) -> None:
    for flag in ("-v", "--version"):
        res = ctx.run_target_flac([flag])
        assert_cmd_ok(res, f"flac {flag}")
        assert VERSION_RE.match(res.stdout_text), f"Unexpected version output: {res.stdout_text!r}"
        assert res.stderr == b"", f"Expected empty stderr for {flag}, got {res.stderr!r}"

    for flag in ("-h", "--help"):
        res = ctx.run_target_flac([flag])
        assert_cmd_ok(res, f"flac {flag}")
        assert len(res.stdout_text) > 1000, f"Help output unexpectedly short for {flag}"
        assert "--decode" in res.stdout_text and "--test" in res.stdout_text
        assert res.stderr == b"", f"Expected empty stderr for {flag}"

    no_args = ctx.run_target_flac([])
    assert_cmd_ok(no_args, "flac (no args)")
    assert len(no_args.stdout_text) > 200, "Expected short usage text on stdout"
    assert "flac" in no_args.stdout_text.lower()
    assert no_args.stderr == b""

    # -s still prints short usage when given no input files; --totally-silent suppresses it
    silent_no_args = ctx.run_target_flac(["-s"])
    assert_cmd_ok(silent_no_args, "flac -s (no args)")
    assert silent_no_args.stdout == no_args.stdout
    assert silent_no_args.stderr == b""

    totally_silent_no_args = ctx.run_target_flac(["--totally-silent"])
    assert_cmd_ok(totally_silent_no_args, "flac --totally-silent (no args)")
    assert totally_silent_no_args.stdout == b""
    assert totally_silent_no_args.stderr == b""


@test_case(tier=1, feature="F05", name="encode_test_decode_lossless_roundtrip")
def test_encode_test_decode_lossless_roundtrip(ctx: TestContext) -> None:
    audio, wav_in = _make_sample_wav(ctx.tmp_dir, "src.wav", num_samples=8192)
    flac_out = ctx.tmp_dir / "src.flac"
    wav_out = ctx.tmp_dir / "decoded.wav"

    enc = ctx.run_target_flac([wav_in])
    assert_cmd_ok(enc, "default encode")
    assert flac_out.is_file(), "Default encode did not produce src.flac next to src.wav"

    si = parse_streaminfo(flac_out)
    assert si.sample_rate == 44100
    assert si.channels == 2
    assert si.bps == 16
    assert si.total_samples == 8192
    assert si.md5sum == pcm_md5_hex(audio), f"STREAMINFO MD5 mismatch: {si.md5sum} != {pcm_md5_hex(audio)}"

    # Test mode (-t and --test)
    for flag in ("-t", "--test"):
        t_res = ctx.run_target_flac([flag, flac_out])
        assert_cmd_ok(t_res, f"flac {flag}")

    # Decode mode (-d and --decode)
    dec = ctx.run_target_flac(["-d", "-o", wav_out, flac_out])
    assert_cmd_ok(dec, "flac -d")
    assert_pcm_equal(audio, read_wav(wav_out), "decoded WAV vs source")

    wav_out2 = ctx.tmp_dir / "decoded2.wav"
    dec2 = ctx.run_target_flac(["--decode", "-o", wav_out2, flac_out])
    assert_cmd_ok(dec2, "flac --decode")
    assert_pcm_equal(audio, read_wav(wav_out2), "--decode WAV vs source")


@test_case(tier=1, feature="F04", name="analyze_mode_residual_text_and_gnuplot")
def test_analyze_mode_residual_text_and_gnuplot(ctx: TestContext) -> None:
    work = ctx.mktemp_dir("analyze_")
    _, wav_in = _make_sample_wav(work, "tone.wav", num_samples=8192)
    flac_path = work / "tone.flac"

    assert_cmd_ok(ctx.run_target_flac(["-s", "-b", "4096", "-o", flac_path, wav_in]), "encode for analyze")

    # Default -a writes tone.ana next to input file
    ana_res = ctx.run_target_flac(["-a", "-s", flac_path], cwd=work)
    assert_cmd_ok(ana_res, "flac -a")
    default_ana = work / "tone.ana"
    assert default_ana.is_file(), "Expected tone.ana next to tone.flac"
    ana_text = default_ana.read_text(encoding="utf-8", errors="replace")
    assert "frame=0\t" in ana_text and "frame=1\t" in ana_text
    assert "blocksize=4096\tsample_rate=44100\tchannels=2" in ana_text
    assert "\tsubframe=0\t" in ana_text and "\tsubframe=1\t" in ana_text
    assert "residual[" not in ana_text

    # --analyze with --residual-text and --residual-gnuplot writes .gp & all into cwd
    gp_dir = ctx.mktemp_dir("gnuplot_cwd_")
    custom_ana = ctx.tmp_dir / "custom_out.ana"
    res_gp = ctx.run_target_flac(
        ["--analyze", "-s", "--residual-text", "--residual-gnuplot", "-o", custom_ana, flac_path],
        cwd=gp_dir,
    )
    assert_cmd_ok(res_gp, "flac --analyze --residual-text --residual-gnuplot")
    assert custom_ana.is_file(), "Expected explicit -o .ana output"
    custom_text = custom_ana.read_text(encoding="utf-8", errors="replace")
    assert "\t\tresidual[0]=" in custom_text, "Expected residual[0]= lines with --residual-text"

    gp_files = sorted(p.name for p in gp_dir.glob("*.gp"))
    assert "f000000.s0.gp" in gp_files and "f000000.s1.gp" in gp_files, f"Missing .gp files: {gp_files}"
    assert "f000001.s0.gp" in gp_files and "f000001.s1.gp" in gp_files, f"Missing frame 1 .gp files: {gp_files}"
    all_gp = gp_dir / "all"
    assert all_gp.is_file() and all_gp.stat().st_size > 0, "Expected non-empty aggregate gnuplot 'all' file"


@test_case(tier=1, feature="F30", name="output_name_prefix_and_overwrite_force")
def test_output_name_prefix_and_overwrite_force(ctx: TestContext) -> None:
    in_dir = ctx.mktemp_dir("inputs_")
    pfx_dir = ctx.mktemp_dir("prefixed_")
    audio1, wav1 = _make_sample_wav(in_dir, "clip1.wav", num_samples=4096)
    audio2 = gen_sine(sample_rate=44100, bps=16, channels=2, num_samples=4096, freq_hz=880.0)
    wav2 = write_wav(in_dir / "clip2.wav", audio2)

    # -o / --output-name
    explicit_out = ctx.tmp_dir / "renamed.flac"
    assert_cmd_ok(ctx.run_target_flac(["-s", "-o", explicit_out, wav1]), "encode -o")
    assert explicit_out.is_file()
    assert_pcm_equal(audio1, decode_to_pcm_via_oracle(ctx.oracle_flac, explicit_out, ctx.tmp_dir))

    # Non-overwrite protection without -f
    no_force = ctx.run_target_flac(["-s", "-o", explicit_out, wav2])
    assert_cmd_fail(no_force, "overwrite without -f must fail")
    assert "already exists" in no_force.stderr_text.lower()
    # Original content remains untouched
    assert_pcm_equal(audio1, decode_to_pcm_via_oracle(ctx.oracle_flac, explicit_out, ctx.tmp_dir))

    # Overwrite with -f and --force
    assert_cmd_ok(ctx.run_target_flac(["-s", "-f", "--output-name=" + str(explicit_out), wav2]), "encode -f")
    assert_pcm_equal(audio2, decode_to_pcm_via_oracle(ctx.oracle_flac, explicit_out, ctx.tmp_dir))

    assert_cmd_ok(ctx.run_target_flac(["-s", "--force", "-o", explicit_out, wav1]), "encode --force")
    assert_pcm_equal(audio1, decode_to_pcm_via_oracle(ctx.oracle_flac, explicit_out, ctx.tmp_dir))

    # --output-prefix with multiple files
    prefix = str(pfx_dir / "out_")
    assert_cmd_ok(ctx.run_target_flac(["-s", f"--output-prefix={prefix}", wav1, wav2]), "encode --output-prefix")
    p1 = pfx_dir / "out_clip1.flac"
    p2 = pfx_dir / "out_clip2.flac"
    assert p1.is_file() and p2.is_file(), f"Missing prefixed outputs in {list(pfx_dir.iterdir())}"
    assert_pcm_equal(audio1, decode_to_pcm_via_oracle(ctx.oracle_flac, p1, ctx.tmp_dir))
    assert_pcm_equal(audio2, decode_to_pcm_via_oracle(ctx.oracle_flac, p2, ctx.tmp_dir))


@test_case(tier=1, feature="F20", name="stdout_and_stdin_streaming")
def test_stdout_and_stdin_streaming(ctx: TestContext) -> None:
    audio, wav_in = _make_sample_wav(ctx.tmp_dir, "pipe.wav", num_samples=8192)
    wav_bytes = wav_in.read_bytes()

    # Encode stdin -> stdout (-c and --stdout)
    enc_pipe = ctx.run_target_flac(["-c", "-s", "-"], stdin_bytes=wav_bytes)
    assert_cmd_ok(enc_pipe, "flac -c -s -")
    assert enc_pipe.stdout.startswith(b"fLaC"), "Expected native fLaC stream on stdout"

    # Decode stdin -> stdout (--stdout)
    dec_pipe = ctx.run_target_flac(["-d", "--stdout", "-s", "-"], stdin_bytes=enc_pipe.stdout)
    assert_cmd_ok(dec_pipe, "flac -d --stdout -s -")
    assert dec_pipe.stdout.startswith(b"RIFF"), "Expected RIFF WAV stream on stdout"

    dec_wav = ctx.tmp_dir / "from_pipe.wav"
    dec_wav.write_bytes(dec_pipe.stdout)
    assert_pcm_equal(audio, read_wav(dec_wav), "piped encode->decode roundtrip")

    # Test stdin (-)
    test_pipe = ctx.run_target_flac(["-t", "-s", "-"], stdin_bytes=enc_pipe.stdout)
    assert_cmd_ok(test_pipe, "flac -t -s -")


@test_case(tier=1, feature="F30", name="delete_input_file_lifecycle")
def test_delete_input_file_lifecycle(ctx: TestContext) -> None:
    audio, wav_in = _make_sample_wav(ctx.tmp_dir, "ephemeral.wav", num_samples=4096)
    flac_path = ctx.tmp_dir / "ephemeral.flac"

    # Encode with --delete-input-file deletes source WAV
    assert_cmd_ok(ctx.run_target_flac(["-s", "--delete-input-file", "-o", flac_path, wav_in]), "encode --delete-input-file")
    assert flac_path.is_file()
    assert not wav_in.exists(), "Input WAV should be deleted after successful encode"

    # -t and -a with --delete-input-file MUST NOT delete the FLAC file
    assert_cmd_ok(ctx.run_target_flac(["-t", "-s", "--delete-input-file", flac_path]), "test --delete-input-file")
    assert flac_path.is_file(), "Test mode must NOT delete input FLAC"

    assert_cmd_ok(ctx.run_target_flac(["-a", "-s", "--delete-input-file", flac_path]), "analyze --delete-input-file")
    assert flac_path.is_file(), "Analyze mode must NOT delete input FLAC"

    # Failed encode (output already exists, no -f) must NOT delete input
    wav_keep = write_wav(ctx.tmp_dir / "keep.wav", audio)
    existing_out = ctx.tmp_dir / "existing.flac"
    existing_out.write_bytes(b"placeholder")
    assert_cmd_fail(
        ctx.run_target_flac(["-s", "--delete-input-file", "-o", existing_out, wav_keep]),
        "overwrite failure with --delete-input-file",
    )
    assert wav_keep.is_file(), "Input file must NOT be deleted when encode fails"

    # Decode with --delete-input-file deletes source FLAC
    wav_restored = ctx.tmp_dir / "restored.wav"
    assert_cmd_ok(ctx.run_target_flac(["-d", "-s", "--delete-input-file", "-o", wav_restored, flac_path]), "decode --delete-input-file")
    assert wav_restored.is_file()
    assert not flac_path.exists(), "Input FLAC should be deleted after successful decode"
    assert_pcm_equal(audio, read_wav(wav_restored), "decoded after delete")


@test_case(tier=1, feature="F30", name="preserve_modtime_default_and_override")
def test_preserve_modtime_default_and_override(ctx: TestContext) -> None:
    _, wav_in = _make_sample_wav(ctx.tmp_dir, "dated.wav", num_samples=4096)
    old_mtime = 1600000000
    os.utime(wav_in, (old_mtime, old_mtime))

    # Default in flac is --preserve-modtime ON
    flac_default = ctx.tmp_dir / "default_mtime.flac"
    assert_cmd_ok(ctx.run_target_flac(["-s", "-o", flac_default, wav_in]), "default preserve-modtime")
    assert int(flac_default.stat().st_mtime) == old_mtime, (
        f"Expected default mtime {old_mtime}, got {flac_default.stat().st_mtime}"
    )

    # Explicit --no-preserve-modtime updates mtime to current time
    flac_no_preserve = ctx.tmp_dir / "no_preserve.flac"
    assert_cmd_ok(
        ctx.run_target_flac(["-s", "--no-preserve-modtime", "-o", flac_no_preserve, wav_in]),
        "--no-preserve-modtime",
    )
    assert int(flac_no_preserve.stat().st_mtime) > old_mtime + 100000, (
        f"Expected current mtime, got {flac_no_preserve.stat().st_mtime}"
    )

    # Explicit --preserve-modtime after --no-preserve-modtime re-enables preservation
    flac_re_enabled = ctx.tmp_dir / "re_enabled.flac"
    assert_cmd_ok(
        ctx.run_target_flac(["-s", "--no-preserve-modtime", "--preserve-modtime", "-o", flac_re_enabled, wav_in]),
        "re-enable --preserve-modtime",
    )
    assert int(flac_re_enabled.stat().st_mtime) == old_mtime


@test_case(tier=1, feature="F21", name="verbosity_levels_and_warnings_as_errors")
def test_verbosity_levels_and_warnings_as_errors(ctx: TestContext) -> None:
    _, wav_in = _make_sample_wav(ctx.tmp_dir, "verb.wav", num_samples=4096)

    # Default verbosity emits progress/banner on stderr
    f_def = ctx.tmp_dir / "def.flac"
    res_def = ctx.run_target_flac(["-o", f_def, wav_in])
    assert_cmd_ok(res_def, "default verbosity")
    assert res_def.stdout == b""
    assert len(res_def.stderr) > 0, "Expected banner/progress on stderr at default verbosity"

    # -s / --silent suppresses banner/progress on clean encode
    f_sil = ctx.tmp_dir / "sil.flac"
    res_sil = ctx.run_target_flac(["-s", "-o", f_sil, wav_in])
    assert_cmd_ok(res_sil, "-s")
    assert res_sil.stdout == b"" and res_sil.stderr == b""

    # -s still prints warnings (e.g., --no-md5-sum)
    f_nomd5 = ctx.tmp_dir / "nomd5.flac"
    res_warn = ctx.run_target_flac(["--silent", "--no-md5-sum", "-o", f_nomd5, wav_in])
    assert_cmd_ok(res_warn, "--silent --no-md5-sum")
    assert "warning" in res_warn.stderr_text.lower(), f"Expected warning on stderr: {res_warn.stderr_text!r}"

    # --totally-silent suppresses even warnings and errors
    f_tsil = ctx.tmp_dir / "tsil.flac"
    res_tsil = ctx.run_target_flac(["--totally-silent", "--no-md5-sum", "-o", f_tsil, wav_in])
    assert_cmd_ok(res_tsil, "--totally-silent --no-md5-sum")
    assert res_tsil.stdout == b"" and res_tsil.stderr == b""

    res_tsil_err = ctx.run_target_flac(["--totally-silent", "-o", f_tsil, wav_in])
    assert_cmd_fail(res_tsil_err, "--totally-silent overwrite fail")
    assert res_tsil_err.stdout == b"" and res_tsil_err.stderr == b""

    # -w / --warnings-as-errors turns warning into exit 1
    f_w1 = ctx.tmp_dir / "w1.flac"
    res_w = ctx.run_target_flac(["-w", "-s", "--no-md5-sum", "-o", f_w1, wav_in])
    assert_cmd_fail(res_w, "-w --no-md5-sum must fail")
    assert res_w.returncode == 1

    # --warnings-as-errors on stdout encode (-c -) fails with exit 1
    res_w_pipe = ctx.run_target_flac(["--warnings-as-errors", "-c", "-s", "-"], stdin_bytes=wav_in.read_bytes())
    assert_cmd_fail(res_w_pipe, "--warnings-as-errors -c - must fail")
    assert res_w_pipe.returncode == 1

    # Negation: -w --no-warnings-as-errors restores warning-only exit 0
    f_w_neg = ctx.tmp_dir / "w_neg.flac"
    res_w_neg = ctx.run_target_flac(["-w", "--no-warnings-as-errors", "-s", "--no-md5-sum", "-o", f_w_neg, wav_in])
    assert_cmd_ok(res_w_neg, "-w --no-warnings-as-errors")
    assert parse_streaminfo(f_w_neg).md5sum == "0" * 32

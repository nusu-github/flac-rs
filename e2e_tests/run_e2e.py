#!/usr/bin/env python3
"""Standalone opaque-box E2E test runner for flac-rs (Tiers 1-4 & --self-check).

Pure Python 3.12 stdlib only; zero coupling to Cargo or Rust source internals.
"""

from __future__ import annotations

import argparse
import sys
from pathlib import Path
from typing import Sequence

E2E_ROOT = Path(__file__).resolve().parent
REPO_ROOT = E2E_ROOT.parent
if str(E2E_ROOT) not in sys.path:
    sys.path.insert(0, str(E2E_ROOT))

from lib import (  # noqa: E402
    W64_JUNK_GUID,
    PcmAudio,
    TestCase,
    TestContext,
    TestSuite,
    assert_cmd_fail,
    assert_cmd_ok,
    assert_pcm_equal,
    decode_sane80,
    decode_to_pcm_via_oracle,
    discover_binaries,
    encode_sane80,
    fnv1a_64,
    gen_alternating_minmax,
    gen_constant,
    gen_cuesheet,
    gen_full_scale_deflection,
    gen_gif,
    gen_impulses,
    gen_invalid_cuesheet,
    gen_jpeg,
    gen_multitone,
    gen_png,
    gen_prng_noise,
    gen_quiet,
    gen_sine,
    gen_vorbis_comment_file,
    gen_wasted_bits,
    parse_streaminfo,
    pcm_md5_hex,
    read_aifc,
    read_aiff,
    read_raw,
    read_rf64,
    read_w64,
    read_wav,
    run_suite,
    write_aifc,
    write_aiff,
    write_raw,
    write_rf64,
    write_w64,
    write_wav,
)

DEFAULT_ORACLE_DIR = Path("/home/antigravity/.cache/flac-c-ref-build")
DEFAULT_RFC_VECTORS_DIR = Path("/home/antigravity/.cache/ietf-flac-test-files")


# ---------------------------------------------------------------------------
# Built-in --self-check Test Suite (Exercises Real C Oracle & All Harness APIs)
# ---------------------------------------------------------------------------


def _build_self_check_tests() -> list[TestCase]:
    tests: list[TestCase] = []

    def add(feature: str, name: str, fn) -> None:
        tests.append(
            TestCase(
                tier=0,
                feature=feature,
                name=name,
                fn=fn,
                module="self_check",
            )
        )

    def sc_oracle_binaries_and_versions(ctx: TestContext) -> None:
        assert ctx.oracle_test_streams is not None, "oracle test_streams missing"
        assert ctx.oracle_test_seeking is not None, "oracle test_seeking missing"

        r_flac = ctx.run_oracle_flac(["--version"])
        assert_cmd_ok(r_flac, "oracle flac --version")
        flac_ver = r_flac.stdout_text.strip()
        assert flac_ver == "flac 1.5.0" or (
            flac_ver.startswith("flac git-") and len(flac_ver.split()) == 3
        ), f"Unexpected flac --version: {r_flac.stdout_text!r}"

        r_meta = ctx.run_oracle_metaflac(["--version"])
        assert_cmd_ok(r_meta, "oracle metaflac --version")
        meta_ver = r_meta.stdout_text.strip()
        assert meta_ver == "metaflac 1.5.0" or (
            meta_ver.startswith("metaflac git-") and len(meta_ver.split()) == 3
        ), f"Unexpected metaflac --version: {r_meta.stdout_text!r}"

        # Verify test_streams and test_seeking execute cleanly
        r_ts_help = ctx.run_oracle_test_streams(["--bad-arg-check"])
        assert not r_ts_help.timed_out and r_ts_help.returncode >= 0
        r_tseek_usage = ctx.run_oracle_test_seeking([])
        assert not r_tseek_usage.timed_out and r_tseek_usage.returncode != 0
        assert "usage" in (r_tseek_usage.stdout_text + r_tseek_usage.stderr_text).lower()

    def sc_oracle_ogg_roundtrip(ctx: TestContext) -> None:
        audio = gen_multitone(sample_rate=48000, bps=16, channels=2, num_samples=4800)
        wav_in = write_wav(ctx.tmp_dir / "in.wav", audio)
        oga_out = ctx.tmp_dir / "out.oga"
        r_enc = ctx.run_oracle_flac(["-s", "-f", "--ogg", "-o", oga_out, wav_in])
        assert_cmd_ok(r_enc, "oracle ogg encode")
        assert oga_out.read_bytes()[:4] == b"OggS", "output missing OggS header"

        r_tst = ctx.run_oracle_flac(["-t", "-s", "--ogg", oga_out])
        assert_cmd_ok(r_tst, "oracle ogg test")

        decoded = decode_to_pcm_via_oracle(
            ctx.oracle_flac, oga_out, ctx.tmp_dir, ogg=True
        )
        assert_pcm_equal(audio, decoded, "ogg_roundtrip")

    def sc_rfc9639_vectors_and_decode(ctx: TestContext) -> None:
        root = ctx.rfc_vectors_dir
        assert root.is_dir(), f"RFC 9639 vectors dir missing: {root}"
        expected_counts = {"subset": 64, "uncommon": 11, "faulty": 11}
        total_flac = 0
        for sub, exp in expected_counts.items():
            sub_dir = root / sub
            assert sub_dir.is_dir(), f"Missing RFC 9639 subdir: {sub_dir}"
            flacs = sorted(sub_dir.glob("*.flac"))
            assert len(flacs) == exp, (
                f"RFC 9639 {sub}/ expected {exp} .flac files, found {len(flacs)}"
            )
            total_flac += len(flacs)
        assert total_flac == 86

        sample_vec = root / "subset" / "60 - mono audio.flac"
        assert sample_vec.is_file(), f"Missing {sample_vec}"
        si = parse_streaminfo(sample_vec)
        assert si.channels == 1, f"Expected mono vector, got {si.channels}ch"

        r_test = ctx.run_oracle_flac(["-t", "-s", sample_vec])
        assert_cmd_ok(r_test, "RFC 9639 subset/60 - mono audio.flac -t")

        decoded = decode_to_pcm_via_oracle(ctx.oracle_flac, sample_vec, ctx.tmp_dir)
        assert decoded.channels == si.channels
        assert decoded.bps == si.bps
        assert decoded.sample_rate == si.sample_rate
        assert decoded.num_samples == si.total_samples
        assert pcm_md5_hex(decoded) == si.md5sum, (
            f"Decoded PCM MD5 {pcm_md5_hex(decoded)} != STREAMINFO MD5 {si.md5sum}"
        )

    def sc_wav_pcm_containers_and_md5(ctx: TestContext) -> None:
        cases = [
            ("wav_8b_mono", gen_sine(sample_rate=22050, bps=8, channels=1, num_samples=2048), None),
            (
                "wav_16b_stereo_foreign",
                gen_multitone(sample_rate=44100, bps=16, channels=2, num_samples=3000),
                (
                    [(b"JUNK", b"odd")],
                    [(b"PAD ", b"1234")],
                    [(b"id3 ", b"trailing_odd!")],
                ),
            ),
        ]
        for label, audio, foreign in cases:
            work = ctx.mktemp_dir(label + "_")
            wav_in = work / f"{label}.wav"
            if foreign:
                write_wav(
                    wav_in,
                    audio,
                    extensible=False,
                    foreign_before_fmt=foreign[0],
                    foreign_between=foreign[1],
                    foreign_after_data=foreign[2],
                )
            else:
                write_wav(wav_in, audio, extensible=False)
            assert_pcm_equal(audio, read_wav(wav_in), f"{label}_readback")

            flac_out = work / f"{label}.flac"
            args = ["-s", "-f", "-o", flac_out, wav_in]
            if foreign:
                args = ["-s", "-f", "--keep-foreign-metadata", "-o", flac_out, wav_in]
            assert_cmd_ok(ctx.run_oracle_flac(args), f"encode {label}")
            si = parse_streaminfo(flac_out)
            assert si.md5sum == pcm_md5_hex(audio), f"{label} MD5 mismatch"
            decoded = decode_to_pcm_via_oracle(ctx.oracle_flac, flac_out, work)
            assert_pcm_equal(audio, decoded, label)

    def sc_wav_extensible_and_md5_all_bitdepths(ctx: TestContext) -> None:
        cases = [
            ("ext_12b_mono", gen_prng_noise(sample_rate=44100, bps=12, channels=1, num_samples=1024)),
            ("ext_20b_stereo", gen_wasted_bits(sample_rate=48000, bps=20, channels=2, num_samples=1024, wasted_bits=3)),
            ("ext_24b_6ch", gen_sine(sample_rate=48000, bps=24, channels=6, num_samples=1024)),
            ("ext_32b_stereo", gen_full_scale_deflection(sample_rate=48000, bps=32, channels=2, num_samples=1024)),
        ]
        for label, audio in cases:
            work = ctx.mktemp_dir(label + "_")
            wav_in = write_wav(work / f"{label}.wav", audio, extensible=True)
            assert_pcm_equal(audio, read_wav(wav_in), f"{label}_readback")
            flac_out = work / f"{label}.flac"
            assert_cmd_ok(
                ctx.run_oracle_flac(["-s", "-f", "--lax", "-o", flac_out, wav_in]),
                f"encode {label}",
            )
            si = parse_streaminfo(flac_out)
            assert si.bps == audio.bps
            assert si.channels == audio.channels
            assert si.md5sum == pcm_md5_hex(audio), (
                f"{label} MD5 mismatch: computed {pcm_md5_hex(audio)} vs flac {si.md5sum}"
            )
            decoded = decode_to_pcm_via_oracle(ctx.oracle_flac, flac_out, work)
            assert_pcm_equal(audio, decoded, label)

    def sc_rf64_and_w64_roundtrip(ctx: TestContext) -> None:
        audio24 = gen_multitone(sample_rate=96000, bps=24, channels=2, num_samples=2048)
        work_rf64 = ctx.mktemp_dir("rf64_")
        rf64_in = write_rf64(
            work_rf64 / "in.rf64",
            audio24,
            foreign_after_data=[(b"JUNK", b"rf64_tail")],
        )
        assert_pcm_equal(audio24, read_rf64(rf64_in), "rf64_readback")
        flac_rf64 = work_rf64 / "out.flac"
        assert_cmd_ok(
            ctx.run_oracle_flac(
                ["-s", "-f", "--keep-foreign-metadata", "-o", flac_rf64, rf64_in]
            ),
            "encode rf64",
        )
        assert parse_streaminfo(flac_rf64).md5sum == pcm_md5_hex(audio24)
        assert_pcm_equal(
            audio24, decode_to_pcm_via_oracle(ctx.oracle_flac, flac_rf64, work_rf64), "rf64"
        )

        for label, audio in [
            ("w64_16b", gen_sine(sample_rate=44100, bps=16, channels=2, num_samples=1500)),
            ("w64_24b", audio24),
        ]:
            work = ctx.mktemp_dir(label + "_")
            w64_in = write_w64(
                work / f"{label}.w64",
                audio,
                foreign_after_data=[(W64_JUNK_GUID, b"wave64_pad!")],
            )
            assert_pcm_equal(audio, read_w64(w64_in), f"{label}_readback")
            flac_w64 = work / f"{label}.flac"
            assert_cmd_ok(
                ctx.run_oracle_flac(
                    ["-s", "-f", "--keep-foreign-metadata", "-o", flac_w64, w64_in]
                ),
                f"encode {label}",
            )
            assert parse_streaminfo(flac_w64).md5sum == pcm_md5_hex(audio)
            assert_pcm_equal(
                audio, decode_to_pcm_via_oracle(ctx.oracle_flac, flac_w64, work), label
            )

    def sc_aiff_and_aifc_roundtrip(ctx: TestContext) -> None:
        # Verify SANE80 round-trip on standard & high sample rates
        assert encode_sane80(44100) == bytes.fromhex("400eac44000000000000")
        for sr in (8000, 11025, 22050, 44100, 48000, 96000, 192000, 384000):
            assert decode_sane80(encode_sane80(sr)) == sr

        aiff_cases = [
            ("aiff_16b_stereo", gen_sine(sample_rate=44100, bps=16, channels=2, num_samples=1536)),
            ("aiff_12b_mono", gen_prng_noise(sample_rate=48000, bps=12, channels=1, num_samples=1536)),
        ]
        for label, audio in aiff_cases:
            work = ctx.mktemp_dir(label + "_")
            aiff_in = write_aiff(work / f"{label}.aiff", audio)
            assert_pcm_equal(audio, read_aiff(aiff_in), f"{label}_readback")
            flac_out = work / f"{label}.flac"
            assert_cmd_ok(
                ctx.run_oracle_flac(["-s", "-f", "-o", flac_out, aiff_in]),
                f"encode {label}",
            )
            assert parse_streaminfo(flac_out).md5sum == pcm_md5_hex(audio)
            assert_pcm_equal(
                audio, decode_to_pcm_via_oracle(ctx.oracle_flac, flac_out, work), label
            )

        audio_aifc = gen_multitone(sample_rate=44100, bps=16, channels=2, num_samples=1536)
        for comp, include_fver in [(b"NONE", False), (b"NONE", True), (b"sowt", False), (b"sowt", True)]:
            label = f"aifc_{comp.decode()}_{'fver' if include_fver else 'nofver'}"
            work = ctx.mktemp_dir(label + "_")
            aifc_in = write_aifc(
                work / f"{label}.aifc",
                audio_aifc,
                compression=comp,
                compression_name=b"not compressed" if comp == b"NONE" else b"PCM little-endian",
                include_fver=include_fver,
            )
            assert_pcm_equal(audio_aifc, read_aifc(aifc_in), f"{label}_readback")
            flac_out = work / f"{label}.flac"
            args = ["-s", "-f", "-o", flac_out, aifc_in]
            if include_fver:
                args = ["-s", "-f", "--keep-foreign-metadata", "-o", flac_out, aifc_in]
            assert_cmd_ok(ctx.run_oracle_flac(args), f"encode {label}")
            assert parse_streaminfo(flac_out).md5sum == pcm_md5_hex(audio_aifc)
            assert_pcm_equal(
                audio_aifc, decode_to_pcm_via_oracle(ctx.oracle_flac, flac_out, work), label
            )

    def sc_raw_pcm_roundtrip(ctx: TestContext) -> None:
        combos = [
            (8, "little", True),
            (8, "big", False),
            (16, "little", True),
            (16, "big", False),
            (24, "little", True),
            (24, "big", False),
            (32, "little", True),
            (32, "big", True),
        ]
        for bps, endian, signed in combos:
            sign_str = "signed" if signed else "unsigned"
            label = f"raw_{bps}b_{endian}_{sign_str}"
            work = ctx.mktemp_dir(label + "_")
            audio = gen_prng_noise(sample_rate=44100, bps=bps, channels=2, num_samples=512, seed=bps)
            raw_in = write_raw(work / f"{label}.raw", audio, endian=endian, signed=signed)
            assert_pcm_equal(
                audio,
                read_raw(
                    raw_in,
                    sample_rate=audio.sample_rate,
                    bps=bps,
                    channels=audio.channels,
                    endian=endian,
                    signed=signed,
                ),
                f"{label}_readback",
            )
            flac_out = work / f"{label}.flac"
            assert_cmd_ok(
                ctx.run_oracle_flac(
                    [
                        "-s",
                        "-f",
                        "--force-raw-format",
                        f"--endian={endian}",
                        f"--sign={sign_str}",
                        f"--channels={audio.channels}",
                        f"--bps={bps}",
                        f"--sample-rate={audio.sample_rate}",
                        "-o",
                        flac_out,
                        raw_in,
                    ]
                ),
                f"encode {label}",
            )
            assert parse_streaminfo(flac_out).md5sum == pcm_md5_hex(audio)
            raw_dec = work / f"{label}_dec.raw"
            assert_cmd_ok(
                ctx.run_oracle_flac(
                    [
                        "-d",
                        "-s",
                        "-f",
                        "--force-raw-format",
                        f"--endian={endian}",
                        f"--sign={sign_str}",
                        "-o",
                        raw_dec,
                        flac_out,
                    ]
                ),
                f"decode {label}",
            )
            assert raw_in.read_bytes() == raw_dec.read_bytes(), f"{label} raw round-trip diff"

    def sc_metadata_fixtures_validation(ctx: TestContext) -> None:
        # CD-DA audio: 44100 * 3 = 132300 = 225 * 588 samples
        audio = gen_sine(sample_rate=44100, bps=16, channels=2, num_samples=132300)
        wav_in = write_wav(ctx.tmp_dir / "meta.wav", audio)

        cue_file = ctx.tmp_dir / "album.cue"
        cue_file.write_text(
            gen_cuesheet(num_tracks=3, cdda=True, track_len_samples=44100),
            encoding="utf-8",
        )
        png32 = ctx.tmp_dir / "icon32.png"
        png32.write_bytes(gen_png(32, 32, indexed=False))
        png_idx = ctx.tmp_dir / "pal16.png"
        png_idx.write_bytes(gen_png(16, 16, indexed=True))
        jpg16 = ctx.tmp_dir / "cover.jpg"
        jpg16.write_bytes(gen_jpeg(16, 16))
        gif16 = ctx.tmp_dir / "anim.gif"
        gif16.write_bytes(gen_gif(16, 16))
        assert len(gif16.read_bytes()) >= 35

        flac_out = ctx.tmp_dir / "meta.flac"
        assert_cmd_ok(
            ctx.run_oracle_flac(
                [
                    "-s",
                    "-f",
                    f"--cuesheet={cue_file}",
                    f"--picture=1||||{png32}",
                    f"--picture=3||||{png_idx}",
                    f"--picture=4||||{jpg16}",
                    f"--picture=5||||{gif16}",
                    "-o",
                    flac_out,
                    wav_in,
                ]
            ),
            "encode with cuesheet + png/jpeg/gif pictures",
        )

        # Verify CUESHEET & all 4 PICTURE blocks with metaflac --list
        r_cue = ctx.run_oracle_metaflac(["--list", "--block-type=CUESHEET", flac_out])
        assert_cmd_ok(r_cue, "metaflac list cuesheet")
        assert "number of tracks: 4" in r_cue.stdout_text  # 3 tracks + lead-out

        r_pic = ctx.run_oracle_metaflac(["--list", "--block-type=PICTURE", flac_out])
        assert_cmd_ok(r_pic, "metaflac list picture")
        assert "MIME type: image/png" in r_pic.stdout_text
        assert "MIME type: image/jpeg" in r_pic.stdout_text
        assert "MIME type: image/gif" in r_pic.stdout_text

        # Validate UTF-8 LF and CRLF Vorbis Comment files
        for nl_name, nl in [("lf", "\n"), ("crlf", "\r\n")]:
            vc_file = ctx.tmp_dir / f"tags_{nl_name}.txt"
            vc_file.write_bytes(
                gen_vorbis_comment_file(
                    [("TITLE", "テスト曲"), ("ARTIST", f"Oracle-{nl_name}")],
                    newline=nl,
                )
            )
            assert_cmd_ok(
                ctx.run_oracle_metaflac(
                    ["--remove-all-tags", f"--import-tags-from={vc_file}", flac_out]
                ),
                f"import tags ({nl_name})",
            )
            r_tag = ctx.run_oracle_metaflac(["--show-tag=ARTIST", flac_out])
            assert_cmd_ok(r_tag, f"show ARTIST ({nl_name})")
            assert r_tag.stdout_text.strip() == f"ARTIST=Oracle-{nl_name}"

        # Boundary check: 1-CD-frame (588-sample) CD-DA track length accepted by C oracle flac
        boundary_wav = write_wav(
            ctx.tmp_dir / "cdda_588.wav",
            gen_sine(sample_rate=44100, bps=16, channels=2, num_samples=1176),
        )
        boundary_cue = ctx.tmp_dir / "cdda_588.cue"
        boundary_cue.write_text(
            gen_cuesheet(num_tracks=2, cdda=True, track_len_samples=588, sample_rate=44100),
            encoding="utf-8",
        )
        boundary_flac = ctx.tmp_dir / "cdda_588.flac"
        assert_cmd_ok(
            ctx.run_oracle_flac(
                ["-s", "-f", f"--cuesheet={boundary_cue}", "-o", boundary_flac, boundary_wav]
            ),
            "encode with 588-sample CD-DA boundary cuesheet",
        )

        # Negative checks: EVERY gen_invalid_cuesheet kind MUST fail on BOTH flac and metaflac
        base_no_cue_flac = ctx.tmp_dir / "base_no_cue.flac"
        assert_cmd_ok(
            ctx.run_oracle_flac(["-s", "-f", "-o", base_no_cue_flac, wav_in]),
            "encode base flac for invalid cuesheet checks",
        )
        invalid_kinds = (
            "bad_track_order",
            "bad_index",
            "empty",
            "missing_index",
            "index_before_track",
        )
        for kind in invalid_kinds:
            bad_cue = ctx.tmp_dir / f"invalid_{kind}.cue"
            bad_cue.write_text(gen_invalid_cuesheet(kind), encoding="utf-8")
            assert_cmd_fail(
                ctx.run_oracle_flac(
                    [
                        "-s",
                        "-f",
                        f"--cuesheet={bad_cue}",
                        "-o",
                        ctx.tmp_dir / f"bad_{kind}.flac",
                        wav_in,
                    ]
                ),
                f"oracle flac must reject invalid cuesheet kind={kind!r}",
            )
            assert_cmd_fail(
                ctx.run_oracle_metaflac(
                    [f"--import-cuesheet-from={bad_cue}", base_no_cue_flac]
                ),
                f"oracle metaflac must reject invalid cuesheet kind={kind!r}",
            )

    def sc_fnv1a_and_signal_generators(ctx: TestContext) -> None:
        # Official FNV-1a 64-bit reference test vectors (IETF draft-eastlake-fnv)
        assert fnv1a_64(b"") == 0xCBF29CE484222325
        assert fnv1a_64(b"a") == 0xAF63DC4C8601EC8C
        assert fnv1a_64(b"foobar") == 0x85944171F73967E8
        assert fnv1a_64(b"fLaC") != 0

        # Smoke-test every deterministic signal generator on 4-bit and 32-bit edges
        for bps in (4, 8, 12, 16, 20, 24, 32):
            for gen_audio in (
                gen_sine(bps=bps, channels=2, num_samples=64),
                gen_multitone(bps=bps, channels=2, num_samples=64),
                gen_full_scale_deflection(bps=bps, channels=2, num_samples=64),
                gen_alternating_minmax(bps=bps, channels=2, num_samples=64),
                gen_constant(bps=bps, channels=2, num_samples=64, value=0),
                gen_wasted_bits(bps=bps, channels=2, num_samples=64, wasted_bits=1),
                gen_prng_noise(bps=bps, channels=2, num_samples=64),
                gen_impulses(bps=bps, channels=2, num_samples=64, period=17),
                gen_quiet(bps=bps, channels=2, num_samples=64, max_abs=2),
            ):
                assert isinstance(gen_audio, PcmAudio)
                assert gen_audio.bps == bps
                assert gen_audio.num_samples == 64

    add("self_check", "oracle_binaries_and_versions", sc_oracle_binaries_and_versions)
    add("self_check", "oracle_ogg_roundtrip", sc_oracle_ogg_roundtrip)
    add("self_check", "rfc9639_vectors_and_decode", sc_rfc9639_vectors_and_decode)
    add("self_check", "wav_pcm_containers_and_md5", sc_wav_pcm_containers_and_md5)
    add("self_check", "wav_extensible_and_md5_all_bitdepths", sc_wav_extensible_and_md5_all_bitdepths)
    add("self_check", "rf64_and_w64_roundtrip", sc_rf64_and_w64_roundtrip)
    add("self_check", "aiff_and_aifc_roundtrip", sc_aiff_and_aifc_roundtrip)
    add("self_check", "raw_pcm_roundtrip", sc_raw_pcm_roundtrip)
    add("self_check", "metadata_fixtures_validation", sc_metadata_fixtures_validation)
    add("self_check", "fnv1a_and_signal_generators", sc_fnv1a_and_signal_generators)
    return tests


# ---------------------------------------------------------------------------
# CLI Argument Parsing & Entrypoint
# ---------------------------------------------------------------------------


def parse_args(argv: Sequence[str]) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Standalone opaque-box E2E test runner for flac-rs (Tiers 1-4)."
    )
    parser.add_argument(
        "--tier",
        choices=("1", "2", "3", "4", "all"),
        default="all",
        help="Test tier to run (default: all).",
    )
    parser.add_argument(
        "--target-bin-dir",
        type=Path,
        default=None,
        help="Directory containing target `flac` and `metaflac` binaries "
        "(defaults to --oracle-bin-dir when --mode=c-oracle; REQUIRED in --mode=rust).",
    )
    parser.add_argument(
        "--oracle-bin-dir",
        type=Path,
        default=DEFAULT_ORACLE_DIR,
        help=f"Out-of-tree C reference oracle build dir (default: {DEFAULT_ORACLE_DIR}).",
    )
    parser.add_argument(
        "--mode",
        choices=("c-oracle", "rust"),
        default="c-oracle",
        help="Execution mode: 'c-oracle' (oracle self-validation) or 'rust' (strict target verification).",
    )
    parser.add_argument(
        "--rfc-vectors-dir",
        type=Path,
        default=DEFAULT_RFC_VECTORS_DIR,
        help=f"Out-of-tree RFC 9639 flac-test-files clone (default: {DEFAULT_RFC_VECTORS_DIR}).",
    )
    parser.add_argument(
        "--filter",
        type=str,
        default=None,
        help="Case-insensitive substring or regex filter on tierN::feature::name.",
    )
    parser.add_argument(
        "--json-out",
        type=Path,
        default=None,
        help="Optional path to write structured JSON test report.",
    )
    parser.add_argument(
        "--keep-tmp",
        action="store_true",
        help="Keep per-run temporary workspace directory on disk after completion.",
    )
    parser.add_argument(
        "--self-check",
        action="store_true",
        help="Run harness self-check validating C oracle, Ogg, RFC 9639 vectors, containers & fixtures.",
    )
    return parser.parse_args(argv)


def main(argv: Sequence[str] | None = None) -> int:
    args = parse_args(sys.argv[1:] if argv is None else argv)

    if args.mode == "rust" and args.target_bin_dir is None:
        print(
            "ERROR: --target-bin-dir is REQUIRED when --mode=rust",
            file=sys.stderr,
        )
        return 2

    oracle_dir: Path = args.oracle_bin_dir
    target_dir: Path = args.target_bin_dir if args.target_bin_dir is not None else oracle_dir

    try:
        oracle_bins = discover_binaries(oracle_dir, require_helpers=args.self_check)
        target_bins = discover_binaries(target_dir, require_helpers=False)
    except FileNotFoundError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2

    if args.self_check:
        tiers = [0]
        suite = TestSuite()
        for tc in _build_self_check_tests():
            suite.add(tc)
    else:
        tiers = [1, 2, 3, 4] if args.tier == "all" else [int(args.tier)]
        suite = TestSuite()
        try:
            suite.discover(E2E_ROOT, tiers)
        except Exception as exc:
            print(f"ERROR during test discovery: {exc}", file=sys.stderr)
            return 2

    selected = suite.filter_tests(args.filter)
    if not selected:
        print(
            f"ERROR: No tests discovered/matched (tiers={tiers}, filter={args.filter!r}).",
            file=sys.stderr,
        )
        return 2

    report = run_suite(
        selected,
        target_bins=target_bins,
        oracle_bins=oracle_bins,
        mode=args.mode,
        repo_root=REPO_ROOT,
        rfc_vectors_dir=args.rfc_vectors_dir,
        tiers=tiers,
        target_bin_dir=target_dir,
        oracle_bin_dir=oracle_dir,
        keep_tmp=args.keep_tmp,
        stream=sys.stdout,
    )

    print(report.format_summary(), flush=True)
    if args.json_out is not None:
        report.write_json(args.json_out)
        print(f"JSON report written to: {args.json_out}", flush=True)

    return report.exit_code


if __name__ == "__main__":
    raise SystemExit(main())

"""Tier 3: FLAC-to-FLAC metadata preservation matrix, atomic in-place re-encoding,
and foreign metadata round-trip byte-for-byte identity across WAV, RF64, Wave64,
AIFF, AIFF-C, and upstream fixtures.

Pure Python 3.12 stdlib + `lib` only; strictly opaque-box CLI testing.
"""

from __future__ import annotations

import re
import shutil
import struct
from pathlib import Path

from lib import (
    W64_JUNK_GUID,
    TestContext,
    assert_cmd_fail,
    assert_cmd_ok,
    assert_files_equal,
    assert_pcm_equal,
    decode_to_pcm_via_oracle,
    gen_multitone,
    gen_png,
    gen_sine,
    parse_streaminfo,
    pcm_md5_hex,
    test_case,
    write_aifc,
    write_aiff,
    write_rf64,
    write_w64,
    write_wav,
)

FLAC_TO_FLAC_INPUTS = (
    "input-SCPAP.flac",
    "input-SCVA.flac",
    "input-SCVAUP.flac",
    "input-SCVPAP.flac",
    "input-SVAUP.flac",
    "input-VA.flac",
)

UTF8_FLAC_INPUTS = (
    "Prøve.flac",
    "שלום.flac",
    "🤔.flac",
)

UPSTREAM_FOREIGN_FIXTURES: tuple[tuple[str, str], ...] = (
    ("24bit-WaveFmtPCM.wav", ".wav"),
    ("BWF-WaveFmtEx.wav", ".wav"),
    ("AIFF-ID3.aiff", ".aiff"),
    ("AIFF-C-sowt-compression-type-name.aifc", ".aifc"),
    ("AIFF-C-sowt-tag.aifc", ".aifc"),
)


def _normalize_flac_to_flac_meta(text: str) -> str:
    """Normalize encoder-dependent fields (vendor string, frame sizes, stream_offset, length)
    while strictly preserving block order, types, tags, cuesheets, app blocks, and unknown blocks.
    """
    out_lines: list[str] = []
    for line in text.splitlines():
        if re.match(r"^\s+vendor string: ", line):
            out_lines.append("  vendor string: <VENDOR>")
            continue
        if re.match(r"^\s+m(?:in|ax)imum (?:block|frame)size: ", line):
            continue
        line = re.sub(r", stream_offset=\d+", ", stream_offset=<OFFSET>", line)
        line = re.sub(r"^(\s+length: )\d+$", r"\1<LEN>", line)
        out_lines.append(line)
    return "\n".join(out_lines)


def _copy_fixture(src: Path, dst_dir: Path) -> Path:
    """Copy a repo fixture into an isolated temp directory (never touching repo files)."""
    assert src.is_file(), f"Missing expected fixture: {src}"
    dst = dst_dir / src.name
    shutil.copy2(src, dst)
    return dst


@test_case(tier=3, feature="F33", name="flac_to_flac_metadata_preservation_matrix")
def test_flac_to_flac_metadata_preservation_matrix(ctx: TestContext) -> None:
    """Re-encode all 6 upstream FLAC-to-FLAC metadata fixtures; verify lossless PCM and oracle parity."""
    fixture_dir = ctx.repo_root / "test" / "flac-to-flac-metadata-test-files"
    work = ctx.mktemp_dir("f2f_matrix_")

    for name in FLAC_TO_FLAC_INPUTS:
        case_dir = work / Path(name).stem
        case_dir.mkdir()
        local_in = _copy_fixture(fixture_dir / name, case_dir)

        orig_si = parse_streaminfo(local_in)
        orig_dec_dir = case_dir / "orig_dec"
        orig_dec_dir.mkdir()
        orig_pcm = decode_to_pcm_via_oracle(ctx.oracle_flac, local_in, orig_dec_dir)

        target_out = case_dir / "target_reenc.flac"
        oracle_out = case_dir / "oracle_reenc.flac"

        res_t = ctx.run_target_flac(["-5", "-f", "-s", "-o", target_out, local_in])
        assert_cmd_ok(res_t, f"Target FLAC-to-FLAC re-encode failed for {name}")

        res_o = ctx.run_oracle_flac(["-5", "-f", "-s", "-o", oracle_out, local_in])
        assert_cmd_ok(res_o, f"Oracle FLAC-to-FLAC re-encode failed for {name}")

        # Verify lossless STREAMINFO MD5 and oracle cross-decode
        t_si = parse_streaminfo(target_out)
        assert t_si.md5sum == orig_si.md5sum, f"{name}: MD5 mismatch after re-encode"
        assert t_si.total_samples == orig_si.total_samples, f"{name}: total_samples mismatch"

        t_dec_dir = case_dir / "target_dec"
        t_dec_dir.mkdir()
        t_pcm = decode_to_pcm_via_oracle(ctx.oracle_flac, target_out, t_dec_dir)
        assert_pcm_equal(orig_pcm, t_pcm, label=f"FLAC-to-FLAC {name}")

        # Compare normalized metaflac --list against oracle re-encode
        t_meta = ctx.run_oracle_metaflac(["--list", target_out])
        o_meta = ctx.run_oracle_metaflac(["--list", oracle_out])
        assert_cmd_ok(t_meta, f"metaflac --list failed on target output for {name}")
        assert_cmd_ok(o_meta, f"metaflac --list failed on oracle output for {name}")

        t_norm = _normalize_flac_to_flac_meta(t_meta.stdout_text)
        o_norm = _normalize_flac_to_flac_meta(o_meta.stdout_text)
        assert t_norm == o_norm, (
            f"{name}: metadata preservation mismatch vs C oracle:\n"
            f"--- target ---\n{t_norm}\n--- oracle ---\n{o_norm}"
        )


@test_case(tier=3, feature="F33", name="flac_to_flac_utf8_filenames")
def test_flac_to_flac_utf8_filenames(ctx: TestContext) -> None:
    """Re-encode copied UTF-8 filename fixtures and verify lossless decode & preserved tags."""
    fixture_dir = ctx.repo_root / "test" / "flac-to-flac-metadata-test-files"
    work = ctx.mktemp_dir("f2f_utf8_")

    for idx, fname in enumerate(UTF8_FLAC_INPUTS):
        sub = work / f"case_{idx}"
        sub.mkdir()
        local_in = _copy_fixture(fixture_dir / fname, sub)
        orig_si = parse_streaminfo(local_in)

        orig_tags = ctx.run_oracle_metaflac(["--export-tags-to=-", local_in])
        assert_cmd_ok(orig_tags, f"Reading original tags failed for {fname}")

        orig_dec = sub / "orig_dec"
        orig_dec.mkdir()
        orig_pcm = decode_to_pcm_via_oracle(ctx.oracle_flac, local_in, orig_dec)

        out_path = sub / f"reenc_{fname}"
        res = ctx.run_target_flac(["-5", "-f", "-s", "-o", out_path, local_in])
        assert_cmd_ok(res, f"Target UTF-8 re-encode failed for {fname}")

        assert parse_streaminfo(out_path).md5sum == orig_si.md5sum, f"{fname}: MD5 mismatch"
        dec_dir = sub / "dec"
        dec_dir.mkdir()
        dec_pcm = decode_to_pcm_via_oracle(ctx.oracle_flac, out_path, dec_dir)
        assert_pcm_equal(orig_pcm, dec_pcm, label=f"UTF-8 re-encode {fname}")

        new_tags = ctx.run_target_metaflac(["--export-tags-to=-", out_path])
        assert_cmd_ok(new_tags, f"Reading target tags failed for {fname}")
        assert new_tags.stdout == orig_tags.stdout, (
            f"{fname}: tags not preserved:\nexpected={orig_tags.stdout_text!r}\ngot={new_tags.stdout_text!r}"
        )


@test_case(tier=3, feature="F33", name="flac_to_flac_tag_replace_and_warnings_as_errors")
def test_flac_to_flac_tag_replace_and_w(ctx: TestContext) -> None:
    """Verify -T replaces existing Vorbis comments with a warning, and -w fails."""
    fixture_dir = ctx.repo_root / "test" / "flac-to-flac-metadata-test-files"
    work = ctx.mktemp_dir("f2f_tag_replace_")
    local_in = _copy_fixture(fixture_dir / "input-SCVA.flac", work)

    out_replaced = work / "replaced.flac"
    res = ctx.run_target_flac([
        "-5", "-f",
        "-T", "ARTIST=NewArtist",
        "-T", "ALBUM=NewAlbum",
        "-o", out_replaced,
        local_in,
    ])
    assert_cmd_ok(res, "Target -T replace failed")
    assert "warning" in res.stderr_text.lower(), (
        f"Expected stderr warning when replacing existing tags, got: {res.stderr_text!r}"
    )

    tags_res = ctx.run_oracle_metaflac(["--export-tags-to=-", out_replaced])
    assert_cmd_ok(tags_res)
    tags_lines = tags_res.stdout_text.splitlines()
    assert "ARTIST=NewArtist" in tags_lines, f"Missing new ARTIST tag: {tags_lines}"
    assert "ALBUM=NewAlbum" in tags_lines, f"Missing new ALBUM tag: {tags_lines}"
    assert not any(line.lower() == "artist=1" for line in tags_lines), (
        f"Old artist=1 tag should have been replaced: {tags_lines}"
    )
    assert not any(line.lower() == "title=2" for line in tags_lines), (
        f"Old title=2 tag should have been replaced: {tags_lines}"
    )

    # With -w (--warnings-as-errors), replacing existing tags must fail
    out_w = work / "replaced_w.flac"
    res_w = ctx.run_target_flac([
        "-5", "-f", "-w",
        "-T", "ARTIST=ShouldFail",
        "-o", out_w,
        local_in,
    ])
    assert_cmd_fail(res_w, "Expected -w to fail when replacing existing Vorbis comments")


@test_case(tier=3, feature="F33", name="flac_to_flac_picture_append")
def test_flac_to_flac_picture_append(ctx: TestContext) -> None:
    """Verify --picture appends to existing PICTURE blocks during FLAC-to-FLAC re-encode."""
    work = ctx.mktemp_dir("f2f_pic_append_")
    audio = gen_sine(sample_rate=44100, bps=16, channels=2, num_samples=2048)
    wav_path = work / "base.wav"
    write_wav(wav_path, audio)

    pic1 = work / "pic1.png"
    pic1.write_bytes(gen_png(32, 32, rgb=(0xAA, 0x22, 0x22)))
    pic2 = work / "pic2.png"
    pic2.write_bytes(gen_png(48, 48, rgb=(0x22, 0xAA, 0x22)))

    first_flac = work / "with_one_pic.flac"
    assert_cmd_ok(
        ctx.run_oracle_flac([
            "-5", "-f", "-s",
            f"--picture=3|image/png|FirstCover||{pic1}",
            "-o", first_flac,
            wav_path,
        ])
    )

    second_flac = work / "with_two_pics.flac"
    assert_cmd_ok(
        ctx.run_target_flac([
            "-5", "-f", "-s",
            f"--picture=4|image/png|BackCover||{pic2}",
            "-o", second_flac,
            first_flac,
        ]),
        "Target FLAC-to-FLAC picture append failed",
    )

    lst = ctx.run_oracle_metaflac(["--list", "--block-type=PICTURE", second_flac])
    assert_cmd_ok(lst)
    out = lst.stdout_text
    pic_count = out.count("type: 6 (PICTURE)")
    assert pic_count == 2, f"Expected 2 PICTURE blocks after append, found {pic_count}:\n{out}"
    assert "description: FirstCover" in out, f"Existing picture missing:\n{out}"
    assert "description: BackCover" in out, f"Appended picture missing:\n{out}"

    dec_dir = work / "dec"
    dec_dir.mkdir()
    assert_pcm_equal(audio, decode_to_pcm_via_oracle(ctx.oracle_flac, second_flac, dec_dir))


@test_case(tier=3, feature="F33", name="flac_to_flac_skip_until_drops_cuesheet_regenerates_seektable")
def test_flac_to_flac_skip_until_cuesheet_seektable(ctx: TestContext) -> None:
    """Verify --skip/--until during FLAC-to-FLAC drops CUESHEET, regenerates SEEKTABLE, and slices bit-exact."""
    fixture_dir = ctx.repo_root / "test" / "flac-to-flac-metadata-test-files"
    work = ctx.mktemp_dir("f2f_slice_")
    local_in = _copy_fixture(fixture_dir / "input-SCVA.flac", work)

    orig_dec = work / "orig_dec"
    orig_dec.mkdir()
    orig_pcm = decode_to_pcm_via_oracle(ctx.oracle_flac, local_in, orig_dec)

    start, end = 500, 2500
    expected_slice = orig_pcm.slice(start, end)

    sliced_flac = work / "sliced.flac"
    res = ctx.run_target_flac([
        "-5", "-f",
        f"--skip={start}",
        f"--until={end}",
        "-o", sliced_flac,
        local_in,
    ])
    assert_cmd_ok(res, "Target FLAC-to-FLAC --skip/--until failed")

    lst = ctx.run_oracle_metaflac(["--list", sliced_flac])
    assert_cmd_ok(lst)
    text = lst.stdout_text
    assert "(CUESHEET)" not in text, f"CUESHEET should be dropped on length-changing slice:\n{text}"
    assert "(SEEKTABLE)" in text, f"SEEKTABLE should be regenerated on length-changing slice:\n{text}"

    si = parse_streaminfo(sliced_flac)
    assert si.total_samples == end - start, f"Expected {end - start} samples, got {si.total_samples}"
    assert si.md5sum == pcm_md5_hex(expected_slice), "Sliced STREAMINFO MD5 mismatch"

    dec_dir = work / "slice_dec"
    dec_dir.mkdir()
    dec_pcm = decode_to_pcm_via_oracle(ctx.oracle_flac, sliced_flac, dec_dir)
    assert_pcm_equal(expected_slice, dec_pcm, label="FLAC-to-FLAC slice")


@test_case(tier=3, feature="F33", name="flac_to_flac_atomic_in_place_reencode")
def test_flac_to_flac_atomic_in_place_reencode(ctx: TestContext) -> None:
    """Verify `flac -f -8 foo.flac` atomically re-encodes in place with zero tmp leftovers."""
    work = ctx.mktemp_dir("f2f_inplace_")
    orig = gen_multitone(sample_rate=44100, bps=16, channels=2, num_samples=16384)
    wav_path = work / "src.wav"
    write_wav(wav_path, orig)

    inplace_dir = work / "inplace_dir"
    inplace_dir.mkdir()
    foo_flac = inplace_dir / "foo.flac"

    assert_cmd_ok(
        ctx.run_oracle_flac([
            "-0", "-f", "-s",
            "-T", "ARTIST=InPlaceArtist",
            "-T", "TITLE=AtomicTest",
            "-o", foo_flac,
            wav_path,
        ])
    )
    orig_bytes = foo_flac.read_bytes()
    orig_si = parse_streaminfo(foo_flac)
    orig_md5 = orig_si.md5sum
    assert orig_md5 == pcm_md5_hex(orig)
    assert orig_si.max_blocksize == 1152, (
        f"Expected initial -0 encode max_blocksize==1152, got {orig_si.max_blocksize}"
    )

    # Atomic in-place re-encode with target flac -f -8 foo.flac
    res = ctx.run_target_flac(["-f", "-8", "-s", foo_flac], cwd=inplace_dir)
    assert_cmd_ok(res, "Target atomic in-place re-encode failed")

    # Verify zero .tmp,fl-ac+en'c leftovers in directory
    entries = sorted(p.name for p in inplace_dir.iterdir())
    assert entries == ["foo.flac"], f"Unexpected leftover files after in-place re-encode: {entries}"

    new_bytes = foo_flac.read_bytes()
    assert new_bytes != orig_bytes, (
        "In-place re-encode appears to be a no-op: foo.flac bytes unchanged"
    )
    new_si = parse_streaminfo(foo_flac)
    assert new_si.max_blocksize == 4096, (
        f"Expected -8 re-encode max_blocksize==4096, got {new_si.max_blocksize}"
    )
    assert len(new_bytes) < len(orig_bytes), (
        f"Expected -8 re-encode to compress smaller than -0: {len(new_bytes)} >= {len(orig_bytes)}"
    )
    assert new_si.md5sum == orig_md5, "MD5 changed after in-place re-encode"
    assert new_si.total_samples == orig.num_samples

    tags = ctx.run_oracle_metaflac(["--export-tags-to=-", foo_flac])
    assert_cmd_ok(tags)
    assert "ARTIST=InPlaceArtist" in tags.stdout_text.splitlines()
    assert "TITLE=AtomicTest" in tags.stdout_text.splitlines()

    dec_dir = work / "dec"
    dec_dir.mkdir()
    assert_pcm_equal(orig, decode_to_pcm_via_oracle(ctx.oracle_flac, foo_flac, dec_dir))


def _make_bwf_bext_payload() -> bytes:
    """Build a valid minimal Broadcast Wave Format `bext` chunk payload (602 bytes)."""
    buf = bytearray(602)
    buf[0:20] = b"E2E BWF Test Audio  "
    buf[256:270] = b"flac-rs e2e   "
    buf[320:330] = b"2026-12-04"
    buf[330:338] = b"12:00:00"
    struct.pack_into("<Q", buf, 338, 48000)
    struct.pack_into("<H", buf, 346, 1)  # Version 1
    return bytes(buf)


def _make_list_info_payload() -> bytes:
    """Build a valid RIFF LIST/INFO chunk payload."""
    in_name = b"INAM" + struct.pack("<I", 12) + b"ForeignTest\x00"
    in_art = b"IART" + struct.pack("<I", 8) + b"E2EBot\x00\x00"
    return b"INFO" + in_name + in_art


def _verify_foreign_roundtrip(
    ctx: TestContext,
    orig_file: Path,
    expected_ext: str,
    label: str,
) -> None:
    """Encode with target --keep-foreign-metadata, then restore via target & oracle and compare byte-for-byte."""
    work = ctx.mktemp_dir(f"fm_{label}_")
    flac_path = work / f"encoded_{label}.flac"

    res_enc = ctx.run_target_flac(["-5", "-f", "-s", "--keep-foreign-metadata", "-o", flac_path, orig_file])
    assert_cmd_ok(res_enc, f"Target foreign metadata encode failed ({label})")

    # 1. Target decode with auto-extension (no -o)
    auto_dir = work / "target_auto"
    auto_dir.mkdir()
    flac_copy = auto_dir / "sample.flac"
    shutil.copy2(flac_path, flac_copy)
    res_t_auto = ctx.run_target_flac(["-d", "-f", "-s", "--keep-foreign-metadata", flac_copy], cwd=auto_dir)
    assert_cmd_ok(res_t_auto, f"Target auto-ext foreign decode failed ({label})")
    restored_auto = auto_dir / f"sample{expected_ext}"
    assert restored_auto.is_file(), (
        f"{label}: expected auto-decoded file {restored_auto.name}, found {[p.name for p in auto_dir.iterdir()]}"
    )
    assert_files_equal(orig_file, restored_auto, f"Target auto-ext foreign restore ({label})")

    # 2. Target decode with explicit -o
    restored_t = work / f"target_explicit{expected_ext}"
    force_flag = {
        ".wav": [],
        ".rf64": ["--force-rf64-format"],
        ".w64": ["--force-wave64-format"],
        ".aiff": ["--force-aiff-format"],
        ".aifc": ["--force-aiff-c-none-format"],
    }[expected_ext]
    # Note: for AIFF-C sowt, auto-detection from foreign metadata handles format; only force for non-aifc
    # or pass no --force flag when using explicit -o with matching extension/foreign metadata
    # Wait: test explicit -o WITHOUT conflicting force flag (foreign metadata determines subtype!)
    t_explicit_args: list[str | Path] = ["-d", "-f", "-s", "--keep-foreign-metadata", "-o", restored_t, flac_path]
    if expected_ext in (".rf64", ".w64", ".aiff"):
        t_explicit_args = ["-d", "-f", "-s", "--keep-foreign-metadata", *force_flag, "-o", restored_t, flac_path]
    res_t_exp = ctx.run_target_flac(t_explicit_args)
    assert_cmd_ok(res_t_exp, f"Target explicit -o foreign decode failed ({label})")
    assert_files_equal(orig_file, restored_t, f"Target explicit -o foreign restore ({label})")

    # 3. C oracle decode with auto-extension (verifies target-written APPLICATION blocks are 100% oracle-compatible)
    oracle_dir = work / "oracle_auto"
    oracle_dir.mkdir()
    flac_copy_o = oracle_dir / "sample.flac"
    shutil.copy2(flac_path, flac_copy_o)
    res_o_auto = ctx.run_oracle_flac(["-d", "-f", "-s", "--keep-foreign-metadata", flac_copy_o], cwd=oracle_dir)
    assert_cmd_ok(res_o_auto, f"Oracle foreign decode of target FLAC failed ({label})")
    restored_o = oracle_dir / f"sample{expected_ext}"
    assert restored_o.is_file(), f"{label}: oracle did not produce {restored_o.name}"
    assert_files_equal(orig_file, restored_o, f"Oracle foreign restore of target FLAC ({label})")


@test_case(tier=3, feature="F33", name="foreign_metadata_synthetic_wav_rf64_w64_aiff_aifc")
def test_foreign_metadata_synthetic_containers(ctx: TestContext) -> None:
    """Byte-for-byte --keep-foreign-metadata round-trip across WAV, RF64, Wave64, AIFF, and AIFF-C."""
    work = ctx.mktemp_dir("fm_synth_")
    audio16 = gen_multitone(sample_rate=44100, bps=16, channels=2, num_samples=2048)
    audio24 = gen_multitone(sample_rate=48000, bps=24, channels=2, num_samples=2048)

    bext = _make_bwf_bext_payload()
    list_info = _make_list_info_payload()
    junk = b"JUNK_PADDING_DATA_0123456789ABCD"

    # 1. WAV with bext (before fmt), JUNK (between), LIST/INFO (after data)
    wav_path = work / "synth_foreign.wav"
    write_wav(
        wav_path,
        audio24,
        foreign_before_fmt=[(b"bext", bext)],
        foreign_between=[(b"JUNK", junk)],
        foreign_after_data=[(b"LIST", list_info)],
    )
    _verify_foreign_roundtrip(ctx, wav_path, ".wav", "wav")

    # 2. RF64 with foreign chunks
    rf64_path = work / "synth_foreign.rf64"
    write_rf64(
        rf64_path,
        audio24,
        foreign_before_fmt=[(b"bext", bext)],
        foreign_between=[(b"JUNK", junk)],
        foreign_after_data=[(b"LIST", list_info)],
    )
    _verify_foreign_roundtrip(ctx, rf64_path, ".rf64", "rf64")

    # 3. Wave64 with W64_JUNK_GUID foreign chunks
    w64_path = work / "synth_foreign.w64"
    write_w64(
        w64_path,
        audio16,
        foreign_before_fmt=[(W64_JUNK_GUID, b"W64_PRE_JUNK_123")],
        foreign_after_data=[(W64_JUNK_GUID, b"W64_POST_JUNK_99")],
    )
    _verify_foreign_roundtrip(ctx, w64_path, ".w64", "w64")

    # 4. AIFF with foreign chunks (NAME, AUTH, ANNO)
    aiff_path = work / "synth_foreign.aiff"
    write_aiff(
        aiff_path,
        audio16,
        foreign_before_comm=[(b"NAME", b"AIFF Foreign Name")],
        foreign_between=[(b"AUTH", b"E2E Author")],
        foreign_after_ssnd=[(b"ANNO", b"Post-SSND Annotation!")],
    )
    _verify_foreign_roundtrip(ctx, aiff_path, ".aiff", "aiff")

    # 5. AIFF-C NONE with foreign chunks
    aifc_none_path = work / "synth_foreign_none.aifc"
    write_aifc(
        aifc_none_path,
        audio16,
        compression=b"NONE",
        compression_name=b"not compressed",
        include_fver=True,
        foreign_before_comm=[(b"NAME", b"AIFC NONE")],
        foreign_after_ssnd=[(b"ANNO", b"Trailing AIFC NONE")],
    )
    _verify_foreign_roundtrip(ctx, aifc_none_path, ".aifc", "aifc_none")

    # 6. AIFF-C sowt with foreign chunks
    aifc_sowt_path = work / "synth_foreign_sowt.aifc"
    write_aifc(
        aifc_sowt_path,
        audio16,
        compression=b"sowt",
        compression_name=b"16-bit little-endian",
        include_fver=True,
        foreign_before_comm=[(b"NAME", b"AIFC sowt")],
        foreign_after_ssnd=[(b"ANNO", b"Trailing AIFC sowt")],
    )
    _verify_foreign_roundtrip(ctx, aifc_sowt_path, ".aifc", "aifc_sowt")


@test_case(tier=3, feature="F33", name="foreign_metadata_upstream_fixtures_and_if_present")
def test_foreign_metadata_upstream_fixtures_and_if_present(ctx: TestContext) -> None:
    """Round-trip all 5 upstream foreign-metadata fixtures and test --keep-foreign-metadata-if-present."""
    fixture_dir = ctx.repo_root / "test" / "foreign-metadata-test-files"
    work = ctx.mktemp_dir("fm_upstream_")

    for idx, (fname, ext) in enumerate(UPSTREAM_FOREIGN_FIXTURES):
        sub = work / f"fix_{idx}"
        sub.mkdir()
        local_src = _copy_fixture(fixture_dir / fname, sub)
        _verify_foreign_roundtrip(ctx, local_src, ext, f"up{idx}")

        # Also test --keep-foreign-metadata-if-present on a FLAC that HAS foreign metadata
        enc_if = sub / "if_present.flac"
        assert_cmd_ok(
            ctx.run_target_flac(["-5", "-f", "-s", "--keep-foreign-metadata-if-present", "-o", enc_if, local_src]),
            f"Target --keep-foreign-metadata-if-present encode failed for {fname}",
        )
        dec_if_dir = sub / "dec_if"
        dec_if_dir.mkdir()
        enc_if_copy = dec_if_dir / "item.flac"
        shutil.copy2(enc_if, enc_if_copy)
        assert_cmd_ok(
            ctx.run_target_flac(["-d", "-f", "-s", "--keep-foreign-metadata-if-present", enc_if_copy], cwd=dec_if_dir),
            f"Target --keep-foreign-metadata-if-present decode failed for {fname}",
        )
        restored_if = dec_if_dir / f"item{ext}"
        assert restored_if.is_file(), f"Missing restored file {restored_if.name}"
        assert_files_equal(local_src, restored_if, f"--keep-foreign-metadata-if-present restore ({fname})")

    # Test --keep-foreign-metadata vs --keep-foreign-metadata-if-present on a PLAIN FLAC (no foreign metadata)
    plain_dir = work / "plain"
    plain_dir.mkdir()
    plain_audio = gen_sine(sample_rate=44100, bps=16, channels=2, num_samples=2048)
    plain_wav = plain_dir / "plain.wav"
    write_wav(plain_wav, plain_audio)

    plain_flac = plain_dir / "plain.flac"
    assert_cmd_ok(ctx.run_target_flac(["-5", "-f", "-s", "-o", plain_flac, plain_wav]))

    # Strict --keep-foreign-metadata on plain FLAC MUST fail
    res_strict = ctx.run_target_flac([
        "-d", "-f", "--keep-foreign-metadata", "-o", plain_dir / "fail.wav", plain_flac
    ])
    assert_cmd_fail(res_strict, "Strict --keep-foreign-metadata must fail on plain FLAC without foreign metadata")

    # --keep-foreign-metadata-if-present on plain FLAC MUST succeed with stderr warning
    out_if_plain = plain_dir / "ok_if_present.wav"
    res_if = ctx.run_target_flac([
        "-d", "-f", "--keep-foreign-metadata-if-present", "-o", out_if_plain, plain_flac
    ])
    assert_cmd_ok(res_if, "--keep-foreign-metadata-if-present must succeed on plain FLAC")
    assert "warning" in res_if.stderr_text.lower(), (
        f"Expected warning on plain FLAC with --keep-foreign-metadata-if-present, got: {res_if.stderr_text!r}"
    )

    # With -w (--warnings-as-errors), --keep-foreign-metadata-if-present on plain FLAC MUST fail
    res_if_w = ctx.run_target_flac([
        "-d", "-f", "-w", "--keep-foreign-metadata-if-present", "-o", plain_dir / "fail_w.wav", plain_flac
    ])
    assert_cmd_fail(res_if_w, "-w + --keep-foreign-metadata-if-present must fail on plain FLAC")

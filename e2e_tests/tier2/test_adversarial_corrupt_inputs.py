"""Tier 2: Adversarial, Corrupt, ID3, `-F` Recovery, `oss-fuzz` Seed Corpus & RFC 9639
`uncommon/` + `faulty/` Boundary Inputs (F04, F06, F07, F12, F19, F20, F21).
"""

from __future__ import annotations

import struct
from pathlib import Path

from lib import (
    KSDATAFORMAT_SUBTYPE_PCM,
    TestContext,
    assert_cmd_fail,
    assert_cmd_ok,
    assert_pcm_equal,
    gen_multitone,
    md5_hex,
    read_wav,
    test_case,
    write_wav,
)


def _assert_no_crash(res, label: str) -> None:
    assert not res.timed_out, f"{label}: timed out"
    assert res.returncode >= 0, f"{label}: crashed with signal {-res.returncode}"


def _parse_wav_fmt_and_data(wav_path: Path, label: str) -> tuple[tuple[int, int, int, int], bytes]:
    """Validate RIFF/WAVE header, parse `fmt ` chunk, and return ((channels, sample_rate, bps, block_align), data)."""
    assert wav_path.is_file(), f"{label}: missing WAV output {wav_path}"
    raw = wav_path.read_bytes()
    assert len(raw) >= 44, f"{label}: WAV too short ({len(raw)} bytes)"
    assert raw[:4] == b"RIFF" and raw[8:12] == b"WAVE", (
        f"{label}: invalid RIFF/WAVE header magic={raw[:4]!r}/{raw[8:12]!r}"
    )

    fmt_info: tuple[int, int, int, int] | None = None
    data_payload: bytes | None = None
    pos = 12
    n = len(raw)
    while pos + 8 <= n:
        cid = raw[pos : pos + 4]
        csz = struct.unpack_from("<I", raw, pos + 4)[0]
        body_start = pos + 8
        body_end = body_start + csz
        assert body_end <= n, f"{label}: WAV chunk {cid!r} size {csz} exceeds file length {n}"
        body = raw[body_start:body_end]
        if cid == b"fmt ":
            assert len(body) >= 16, f"{label}: WAV fmt chunk too short ({len(body)} bytes)"
            audio_fmt, channels, sample_rate, _byte_rate, block_align, bits_per_sample = struct.unpack_from(
                "<HHIIHH", body, 0
            )
            if audio_fmt == 0xFFFE:
                assert len(body) >= 40, f"{label}: extensible WAV fmt chunk too short ({len(body)} bytes)"
                valid_bps = struct.unpack_from("<H", body, 18)[0]
                subformat = body[24:40]
                assert subformat == KSDATAFORMAT_SUBTYPE_PCM, f"{label}: unexpected WAV extensible subformat"
                bps = valid_bps
            else:
                assert audio_fmt == 1, f"{label}: unexpected WAV audio_format={audio_fmt}"
                bps = bits_per_sample
            assert channels > 0 and sample_rate > 0 and bps > 0 and block_align > 0, (
                f"{label}: invalid WAV fmt fields ch={channels} sr={sample_rate} bps={bps} align={block_align}"
            )
            fmt_info = (channels, sample_rate, bps, block_align)
        elif cid == b"data":
            data_payload = body
        pos = body_end + (csz & 1)

    assert fmt_info is not None, f"{label}: WAV missing 'fmt ' chunk"
    assert data_payload is not None and len(data_payload) > 0, f"{label}: WAV missing non-empty 'data' chunk"
    assert len(data_payload) % fmt_info[3] == 0, (
        f"{label}: WAV data length {len(data_payload)} not aligned to block_align {fmt_info[3]}"
    )
    return fmt_info, data_payload


def _make_clean_flac(ctx: TestContext, name: str = "clean.flac", *, num_samples: int = 88200, blocksize: int = 1152):
    audio = gen_multitone(sample_rate=44100, bps=16, channels=2, num_samples=num_samples)
    wav_path = write_wav(ctx.tmp_dir / f"{name}.wav", audio)
    flac_path = ctx.tmp_dir / name
    assert_cmd_ok(
        ctx.run_oracle_flac(["-s", "-b", str(blocksize), "--no-padding", "--no-seektable", "-o", flac_path, wav_path]),
        f"encode fixture {name}",
    )
    return audio, wav_path, flac_path


def _find_first_frame_offset(flac_bytes: bytes) -> int:
    """Walk metadata blocks from byte 4 to find the exact byte offset of audio frame 0."""
    assert flac_bytes[:4] == b"fLaC"
    pos = 4
    while pos + 4 <= len(flac_bytes):
        hdr = flac_bytes[pos]
        is_last = bool(hdr & 0x80)
        length = (flac_bytes[pos + 1] << 16) | (flac_bytes[pos + 2] << 8) | flac_bytes[pos + 3]
        pos += 4 + length
        if is_last:
            return pos
    raise AssertionError("Could not locate end of metadata blocks")


@test_case(tier=2, feature="F04", name="corrupt_empty_truncated_garbage_crc_sync_and_reserved")
def test_corrupt_empty_truncated_garbage_crc_sync_and_reserved(ctx: TestContext) -> None:
    _, _, clean_flac = _make_clean_flac(ctx, "base_corrupt.flac", num_samples=8192, blocksize=4096)
    clean_bytes = clean_flac.read_bytes()
    frame0_off = _find_first_frame_offset(clean_bytes)

    # 1. Empty 0-byte file
    empty_file = ctx.tmp_dir / "empty.flac"
    empty_file.write_bytes(b"")

    # 2. Truncated header (only "fLaC" + 10 bytes)
    trunc_hdr = ctx.tmp_dir / "trunc_hdr.flac"
    trunc_hdr.write_bytes(clean_bytes[:14])

    # 3. Truncated mid-frame
    trunc_frame = ctx.tmp_dir / "trunc_frame.flac"
    trunc_frame.write_bytes(clean_bytes[: frame0_off + 20])

    # 4. Random deterministic garbage bytes
    garbage = ctx.tmp_dir / "garbage.flac"
    garbage.write_bytes(bytes(((i * 73 + 19) & 0xFF) for i in range(4096)))

    # 5. Corrupted sync code in frame 0 (first byte 0xFF -> 0x00)
    bad_sync_data = bytearray(clean_bytes)
    bad_sync_data[frame0_off] ^= 0xFF
    bad_sync = ctx.tmp_dir / "bad_sync.flac"
    bad_sync.write_bytes(bad_sync_data)

    # 6. Flipped frame header byte (triggers CRC-8 mismatch)
    bad_crc8_data = bytearray(clean_bytes)
    bad_crc8_data[frame0_off + 2] ^= 0x01
    bad_crc8 = ctx.tmp_dir / "bad_crc8.flac"
    bad_crc8.write_bytes(bad_crc8_data)

    # 7. Flipped last 2 bytes of stream (CRC-16 footer of final frame)
    bad_crc16_data = bytearray(clean_bytes)
    bad_crc16_data[-1] ^= 0xFF
    bad_crc16 = ctx.tmp_dir / "bad_crc16.flac"
    bad_crc16.write_bytes(bad_crc16_data)

    # 8. Reserved frame header sample-rate code 0b1111 (invalid per RFC 9639 §9.1)
    bad_sr_code = bytearray(clean_bytes)
    bad_sr_code[frame0_off + 2] |= 0x0F
    bad_sr_file = ctx.tmp_dir / "bad_reserved_sr_code.flac"
    bad_sr_file.write_bytes(bad_sr_code)

    # 9. Reserved frame header reserved bit (bit 1 of byte frame0_off + 1 must be 0)
    bad_res_bit = bytearray(clean_bytes)
    bad_res_bit[frame0_off + 1] |= 0x02
    bad_res_file = ctx.tmp_dir / "bad_reserved_bit.flac"
    bad_res_file.write_bytes(bad_res_bit)

    for path in (
        empty_file,
        trunc_hdr,
        trunc_frame,
        garbage,
        bad_sync,
        bad_crc8,
        bad_crc16,
        bad_sr_file,
        bad_res_file,
    ):
        res_t = ctx.run_target_flac(["-t", "-s", path])
        _assert_no_crash(res_t, f"-t {path.name}")
        assert_cmd_fail(res_t, f"-t must reject {path.name}")
        assert res_t.returncode == 1, f"Expected exit 1 on {path.name}, got {res_t.returncode}"

    # 10. Reserved metadata block type 127 (0x7F): rejected by metaflac --list (rc=1) and flac -t -w (rc=1)
    bad_meta_type = bytearray(clean_bytes)
    bad_meta_type[4] = (bad_meta_type[4] & 0x80) | 127
    bad_mtype_file = ctx.tmp_dir / "bad_meta_type127.flac"
    bad_mtype_file.write_bytes(bad_meta_type)
    res_m127 = ctx.run_target_metaflac(["--list", bad_mtype_file])
    _assert_no_crash(res_m127, "metaflac --list bad_meta_type127")
    assert_cmd_fail(res_m127, "metaflac --list must reject metadata block type 127")
    res_tw127 = ctx.run_target_flac(["-t", "-w", "-s", bad_mtype_file])
    _assert_no_crash(res_tw127, "flac -t -w bad_meta_type127")
    assert_cmd_fail(res_tw127, "flac -t -w must fail when STREAMINFO type is corrupted to 127")

    # 11. Malformed WAV & AIFF headers rejected gracefully on encode
    bad_wav = ctx.tmp_dir / "malformed.wav"
    bad_wav.write_bytes(b"RIFF\x24\x00\x00\x00WAVEfmt \x10\x00\x00\x00\x01\x00")
    res_bw = ctx.run_target_flac(["-s", "-o", ctx.tmp_dir / "bw.flac", bad_wav])
    _assert_no_crash(res_bw, "malformed WAV")
    assert_cmd_fail(res_bw, "malformed WAV must fail")

    bad_aiff = ctx.tmp_dir / "malformed.aiff"
    bad_aiff.write_bytes(b"FORM\x00\x00\x00\x10AIFFCOMM\x00\x00\x00\x12")
    res_ba = ctx.run_target_flac(["-s", "-o", ctx.tmp_dir / "ba.flac", bad_aiff])
    _assert_no_crash(res_ba, "malformed AIFF")
    assert_cmd_fail(res_ba, "malformed AIFF must fail")


@test_case(tier=2, feature="F07", name="leading_id3v2_and_trailing_id3v1_handling")
def test_leading_id3v2_and_trailing_id3v1_handling(ctx: TestContext) -> None:
    audio, _, clean_flac = _make_clean_flac(ctx, "id3_base.flac", num_samples=44100, blocksize=1152)
    clean_bytes = clean_flac.read_bytes()

    # 1. Leading ID3v2 tag (10-byte header + 16-byte payload)
    id3v2_hdr = b"ID3\x03\x00\x00\x00\x00\x00\x10" + (b"\x00" * 16)
    id3v2_flac = ctx.tmp_dir / "with_id3v2.flac"
    id3v2_flac.write_bytes(id3v2_hdr + clean_bytes)

    # -t warns and succeeds
    r_t = ctx.run_target_flac(["-t", "-s", id3v2_flac])
    assert_cmd_ok(r_t, "-t on ID3v2-prefixed FLAC")
    assert "id3v2" in r_t.stderr_text.lower()

    # -t -w promotes warning to error (rc=1)
    r_tw = ctx.run_target_flac(["-t", "-w", "-s", id3v2_flac])
    assert_cmd_fail(r_tw, "-t -w on ID3v2-prefixed FLAC must fail")

    # -d decodes losslessly
    id3v2_wav = ctx.tmp_dir / "id3v2_dec.wav"
    assert_cmd_ok(ctx.run_target_flac(["-d", "-s", "-o", id3v2_wav, id3v2_flac]), "-d on ID3v2-prefixed FLAC")
    assert_pcm_equal(audio, read_wav(id3v2_wav), "ID3v2 decoded PCM")

    # Re-encode rejects ID3v2-prefixed FLAC
    r_enc = ctx.run_target_flac(["-s", "-o", ctx.tmp_dir / "reenc_id3.flac", id3v2_flac])
    assert_cmd_fail(r_enc, "re-encode ID3v2-prefixed FLAC must fail")

    # 2. Trailing ID3v1 TAG (128 bytes)
    id3v1_flac = ctx.tmp_dir / "with_id3v1.flac"
    id3v1_flac.write_bytes(clean_bytes + b"TAG" + b"X" * 125)

    r_t1 = ctx.run_target_flac(["-t", "-s", id3v1_flac])
    assert_cmd_fail(r_t1, "-t on trailing ID3v1 must fail")
    assert "id3v1" in r_t1.stderr_text.lower()

    r_d1 = ctx.run_target_flac(["-d", "-s", "-o", ctx.tmp_dir / "id3v1_fail.wav", id3v1_flac])
    assert_cmd_fail(r_d1, "-d on trailing ID3v1 must fail")

    id3v1_rec = ctx.tmp_dir / "id3v1_recovered.wav"
    assert_cmd_ok(ctx.run_target_flac(["-d", "-F", "-s", "-o", id3v1_rec, id3v1_flac]), "-d -F on trailing ID3v1")
    assert_pcm_equal(audio, read_wav(id3v1_rec), "ID3v1 -F recovered PCM")


@test_case(tier=2, feature="F21", name="decode_through_errors_midstream_bitflip_concealment")
def test_decode_through_errors_midstream_bitflip_concealment(ctx: TestContext) -> None:
    audio, orig_wav, clean_flac = _make_clean_flac(ctx, "conceal_src.flac", num_samples=88200, blocksize=1152)
    orig_wav_size = orig_wav.stat().st_size

    corrupt = bytearray(clean_flac.read_bytes())
    corrupt[len(corrupt) // 2] ^= 0xFF
    corrupt_flac = ctx.tmp_dir / "mid_bitflip.flac"
    corrupt_flac.write_bytes(corrupt)

    # -t fails
    r_t = ctx.run_target_flac(["-t", "-s", corrupt_flac])
    _assert_no_crash(r_t, "-t mid_bitflip")
    assert_cmd_fail(r_t, "-t must fail on mid-stream bit-flip")

    # -d fails AND unlinks partial output WAV
    partial_wav = ctx.tmp_dir / "partial_fail.wav"
    r_d = ctx.run_target_flac(["-d", "-s", "-o", partial_wav, corrupt_flac])
    _assert_no_crash(r_d, "-d mid_bitflip")
    assert_cmd_fail(r_d, "-d without -F must fail on mid-stream bit-flip")
    assert not partial_wav.exists(), "Partial WAV should be deleted when -d fails without -F"

    # -d -F (--decode-through-errors) succeeds and conceals missing frame to exact original WAV structure & length
    rec_wav = ctx.tmp_dir / "recovered.wav"
    r_df = ctx.run_target_flac(["-d", "-F", "-s", "-o", rec_wav, corrupt_flac])
    _assert_no_crash(r_df, "-d -F mid_bitflip")
    assert_cmd_ok(r_df, "-d -F must succeed on mid-stream bit-flip")
    assert rec_wav.is_file()
    assert rec_wav.stat().st_size == orig_wav_size, (
        f"Concealed WAV byte length mismatch: expected {orig_wav_size}, got {rec_wav.stat().st_size}"
    )

    rec_pcm = read_wav(rec_wav)
    assert rec_pcm.sample_rate == audio.sample_rate, (
        f"Concealed WAV sample_rate mismatch: expected {audio.sample_rate}, got {rec_pcm.sample_rate}"
    )
    assert rec_pcm.bps == audio.bps, f"Concealed WAV bps mismatch: expected {audio.bps}, got {rec_pcm.bps}"
    assert rec_pcm.channels == audio.channels, (
        f"Concealed WAV channels mismatch: expected {audio.channels}, got {rec_pcm.channels}"
    )
    assert rec_pcm.num_samples == audio.num_samples, (
        f"Concealed WAV num_samples mismatch: expected {audio.num_samples}, got {rec_pcm.num_samples}"
    )

    # Uncorrupted prefix & suffix (10 frames = 11520 samples each) must match original audio losslessly
    edge = 11520
    assert_pcm_equal(audio.slice(0, edge), rec_pcm.slice(0, edge), "bitflip -F prefix")
    assert_pcm_equal(
        audio.slice(audio.num_samples - edge, audio.num_samples),
        rec_pcm.slice(rec_pcm.num_samples - edge, rec_pcm.num_samples),
        "bitflip -F suffix",
    )

    # Confirm the bit-flip actually corrupted a mid-stream frame that was concealed
    mid_orig = audio.slice(edge, audio.num_samples - edge)
    mid_rec = rec_pcm.slice(edge, rec_pcm.num_samples - edge)
    assert mid_orig.samples != mid_rec.samples, (
        "Expected concealed middle section to differ from original audio after mid-stream bit-flip"
    )


@test_case(tier=2, feature="F20", name="oss_fuzz_seedcorpus_all_9_files_raw_and_unwrapped")
def test_oss_fuzz_seedcorpus_all_9_files_raw_and_unwrapped(ctx: TestContext) -> None:
    seed_root = ctx.repo_root / "oss-fuzz" / "seedcorpus"
    fuzz_files = sorted(seed_root.rglob("*.fuzz"))
    assert len(fuzz_files) == 9, f"Expected 9 oss-fuzz seedcorpus files, found {len(fuzz_files)}"

    # 1. Raw replay: zero crashes on all 9 raw .fuzz files under -t and -d
    for fpath in fuzz_files:
        for mode_flag in ("-t", "-d"):
            args = [mode_flag, "-s"]
            if mode_flag == "-d":
                args += ["-o", ctx.tmp_dir / f"raw_{fpath.stem}.wav"]
            args.append(fpath)
            res = ctx.run_target_flac(args, timeout=30.0)
            _assert_no_crash(res, f"raw {mode_flag} {fpath.name}")
            assert res.returncode == 1, f"Expected rc=1 on raw harness file {fpath.name}, got {res.returncode}"

    # 2. Unwrapped payload replay per oss-fuzz/seek.cc & oss-fuzz/tool_flac.c
    by_name = {p.name: p for p in fuzz_files}

    # fuzzer_seek: strip 16-byte header
    p_pic = ctx.tmp_dir / "unwrapped_pic.flac"
    p_pic.write_bytes(by_name["flac-with-picture.fuzz"].read_bytes()[16:])
    assert_cmd_ok(ctx.run_target_flac(["-t", "-s", p_pic]), "unwrapped flac-with-picture.fuzz")

    p_chained = ctx.tmp_dir / "unwrapped_chained.oga"
    p_chained.write_bytes(by_name["chained-and-multiplexed-with-vorbis-and-skeleton.fuzz"].read_bytes()[16:])
    assert_cmd_ok(ctx.run_target_flac(["-t", "-s", "--ogg", p_chained]), "unwrapped chained ogg -t --ogg")
    assert_cmd_ok(
        ctx.run_target_flac(["-t", "-s", "--ogg", "--decode-chained-stream", p_chained]),
        "unwrapped chained ogg --decode-chained-stream",
    )

    # fuzzer_tool_flac: extract embedded media payload by magic
    flac_tool_cases = [
        ("cuesheet.fuzz", b"fLaC", False),
        ("flac-foreign-metadata-aiff-8bps.fuzz", b"fLaC", False),
        ("flac-foreign-metadata-wav-8bps.fuzz", b"fLaC", False),
        ("replaygain-which-is-not-lossless.fuzz", b"fLaC", False),
        ("replaygain-which-is-not-lossless-ogg.fuzz", b"OggS", True),
    ]
    for fname, magic, is_ogg in flac_tool_cases:
        raw = by_name[fname].read_bytes()
        off = raw.index(magic)
        ext = ".oga" if is_ogg else ".flac"
        out_media = ctx.tmp_dir / f"unwrapped_{Path(fname).stem}{ext}"
        out_media.write_bytes(raw[off:])
        args = ["-t", "-s"] + (["--ogg"] if is_ogg else []) + [out_media]
        res = ctx.run_target_flac(args, timeout=30.0)
        _assert_no_crash(res, f"unwrapped {fname}")
        assert_cmd_ok(res, f"unwrapped {fname} -t")

    # Container input fuzz seeds (AIFF and WAV with foreign metadata) encode cleanly
    for fname, magic, ext in [
        ("aiff-with-foreign-metadata-8bps.fuzz", b"FORM", ".aiff"),
        ("wav-with-foreign-metadata-8bps.fuzz", b"RIFF", ".wav"),
    ]:
        raw = by_name[fname].read_bytes()
        off = raw.index(magic)
        in_media = ctx.tmp_dir / f"unwrapped_{Path(fname).stem}{ext}"
        in_media.write_bytes(raw[off:])
        out_flac = ctx.tmp_dir / f"reenc_{Path(fname).stem}.flac"
        res = ctx.run_target_flac(["-s", "--keep-foreign-metadata", "-o", out_flac, in_media], timeout=30.0)
        _assert_no_crash(res, f"unwrapped encode {fname}")
        assert_cmd_ok(res, f"unwrapped encode {fname}")


@test_case(tier=2, feature="F20", name="rfc9639_uncommon_all_11_vectors_boundary")
def test_rfc9639_uncommon_all_11_vectors_boundary(ctx: TestContext) -> None:
    uncommon_dir = ctx.rfc_vectors_dir / "uncommon"
    files = sorted(uncommon_dir.glob("*.flac"))
    assert len(files) == 11, f"Expected 11 RFC 9639 uncommon/ files in {uncommon_dir}, found {len(files)}"

    expected_t_rc = {
        "01": 1,
        "02": 1,
        "03": 1,
        "04": 1,
        "05": 0,
        "06": 0,
        "07": 0,
        "08": 0,
        "09": 0,
        "10": 0,
        "11": 1,
    }

    for fpath in files:
        prefix = fpath.name[:2]
        t_target = ctx.run_target_flac(["-t", "-s", fpath], timeout=120.0)
        t_oracle = ctx.run_oracle_flac(["-t", "-s", fpath], timeout=120.0)
        _assert_no_crash(t_target, f"uncommon -t {fpath.name}")
        assert t_target.returncode == expected_t_rc[prefix], (
            f"uncommon/{fpath.name} -t: expected rc={expected_t_rc[prefix]}, got {t_target.returncode}"
        )
        assert t_target.returncode == t_oracle.returncode, (
            f"uncommon/{fpath.name} -t parity mismatch: target={t_target.returncode} oracle={t_oracle.returncode}"
        )

        # Decode cleanly on 05..10 (use extensible WAV so 15-bit #07 and 32-bit #05 work cleanly)
        # and validate real RIFF/WAVE fmt + exact data payload parity against the C oracle.
        if prefix in ("05", "06", "07", "08", "09", "10"):
            out_wav = ctx.tmp_dir / f"uncommon_{prefix}_target.wav"
            ora_wav = ctx.tmp_dir / f"uncommon_{prefix}_oracle.wav"
            d_target = ctx.run_target_flac(
                ["-d", "-f", "-s", "--force-extensible-wave-format", "-o", out_wav, fpath],
                timeout=120.0,
            )
            _assert_no_crash(d_target, f"uncommon -d {fpath.name}")
            assert_cmd_ok(d_target, f"uncommon/{fpath.name} -d target")
            d_oracle = ctx.run_oracle_flac(
                ["-d", "-f", "-s", "--force-extensible-wave-format", "-o", ora_wav, fpath],
                timeout=120.0,
            )
            assert_cmd_ok(d_oracle, f"uncommon/{fpath.name} -d oracle")

            t_fmt, t_data = _parse_wav_fmt_and_data(out_wav, f"uncommon/{fpath.name} target")
            o_fmt, o_data = _parse_wav_fmt_and_data(ora_wav, f"uncommon/{fpath.name} oracle")
            assert t_fmt == o_fmt, f"uncommon/{fpath.name} WAV fmt mismatch: target={t_fmt} oracle={o_fmt}"
            assert t_data == o_data, (
                f"uncommon/{fpath.name} WAV PCM payload mismatch: "
                f"target len={len(t_data)} md5={md5_hex(t_data)} vs "
                f"oracle len={len(o_data)} md5={md5_hex(o_data)}"
            )

        # Vector 11 (unparsable leading multicast garbage) recovers under -d -F with exact oracle parity
        if prefix == "11":
            out_rec = ctx.tmp_dir / "uncommon_11_rec_target.wav"
            ora_rec = ctx.tmp_dir / "uncommon_11_rec_oracle.wav"
            d_rec = ctx.run_target_flac(
                ["-d", "-F", "-f", "-s", "--force-extensible-wave-format", "-o", out_rec, fpath],
                timeout=120.0,
            )
            _assert_no_crash(d_rec, "uncommon/11 -d -F")
            assert_cmd_ok(d_rec, "uncommon/11 must recover under -d -F")
            d_ora_rec = ctx.run_oracle_flac(
                ["-d", "-F", "-f", "-s", "--force-extensible-wave-format", "-o", ora_rec, fpath],
                timeout=120.0,
            )
            assert_cmd_ok(d_ora_rec, "uncommon/11 -d -F oracle")

            t_fmt, t_data = _parse_wav_fmt_and_data(out_rec, "uncommon/11 target")
            o_fmt, o_data = _parse_wav_fmt_and_data(ora_rec, "uncommon/11 oracle")
            assert t_fmt == o_fmt, f"uncommon/11 WAV fmt mismatch: target={t_fmt} oracle={o_fmt}"
            assert t_data == o_data, (
                f"uncommon/11 WAV PCM payload mismatch: "
                f"target len={len(t_data)} md5={md5_hex(t_data)} vs "
                f"oracle len={len(o_data)} md5={md5_hex(o_data)}"
            )


@test_case(tier=2, feature="F20", name="rfc9639_faulty_all_11_vectors_boundary")
def test_rfc9639_faulty_all_11_vectors_boundary(ctx: TestContext) -> None:
    faulty_dir = ctx.rfc_vectors_dir / "faulty"
    files = sorted(faulty_dir.glob("*.flac"))
    assert len(files) == 11, f"Expected 11 RFC 9639 faulty/ files in {faulty_dir}, found {len(files)}"

    expected_t_rc = {
        "01": 0,
        "02": 0,
        "03": 1,
        "04": 1,
        "05": 0,
        "06": 0,
        "07": 0,
        "08": 1,
        "09": 0,
        "10": 0,
        "11": 1,
    }
    expected_df_rc = {
        "01": 0,
        "02": 0,
        "03": 0,
        "04": 0,
        "05": 0,
        "06": 0,
        "07": 0,
        "08": 0,
        "09": 0,
        "10": 0,
        "11": 1,
    }

    for fpath in files:
        prefix = fpath.name[:2]

        # 1. flac -t: zero crashes + exact expected rc + exact oracle parity
        t_target = ctx.run_target_flac(["-t", "-s", fpath], timeout=60.0)
        t_oracle = ctx.run_oracle_flac(["-t", "-s", fpath], timeout=60.0)
        _assert_no_crash(t_target, f"faulty -t {fpath.name}")
        assert t_target.returncode == expected_t_rc[prefix], (
            f"faulty/{fpath.name} -t: expected rc={expected_t_rc[prefix]}, got {t_target.returncode}"
        )
        assert t_target.returncode == t_oracle.returncode, (
            f"faulty/{fpath.name} -t parity: target={t_target.returncode} oracle={t_oracle.returncode}"
        )

        # 2. flac -d -F: zero crashes + exact expected rc + oracle parity
        out_df = ctx.tmp_dir / f"faulty_{prefix}_df.wav"
        df_target = ctx.run_target_flac(["-d", "-F", "-s", "-o", out_df, fpath], timeout=60.0)
        df_oracle = ctx.run_oracle_flac(["-d", "-F", "-s", "-o", ctx.tmp_dir / f"ora_{prefix}.wav", fpath], timeout=60.0)
        _assert_no_crash(df_target, f"faulty -d -F {fpath.name}")
        assert df_target.returncode == expected_df_rc[prefix], (
            f"faulty/{fpath.name} -d -F: expected rc={expected_df_rc[prefix]}, got {df_target.returncode}"
        )
        assert df_target.returncode == df_oracle.returncode

        # 3. Warnings promoted to errors on faulty/01 & faulty/06 under -t -w
        if prefix in ("01", "06"):
            tw = ctx.run_target_flac(["-t", "-w", "-s", fpath], timeout=60.0)
            _assert_no_crash(tw, f"faulty -t -w {fpath.name}")
            assert tw.returncode == 1, f"faulty/{fpath.name} -t -w must fail with rc=1"

        # 4. faulty/10 (invalid Vorbis comment) rejected by metaflac --list
        if prefix == "10":
            ml = ctx.run_target_metaflac(["--list", fpath], timeout=60.0)
            _assert_no_crash(ml, "faulty/10 metaflac --list")
            assert ml.returncode == 1, f"faulty/10 metaflac --list must fail with rc=1, got {ml.returncode}"

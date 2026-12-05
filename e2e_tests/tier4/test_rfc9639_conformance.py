"""Tier 4: Official IETF RFC 9639 Conformance Test Suite over all 86 .flac vectors
(64 subset + 11 uncommon + 11 faulty) with streaming byte-for-byte C oracle parity.

Pure Python 3.12 stdlib + `lib` only; strictly opaque-box CLI testing.
"""

from __future__ import annotations

import hashlib
from pathlib import Path

from lib import (
    TestContext,
    assert_cmd_ok,
    parse_streaminfo,
    test_case,
)

CHUNK_SIZE = 65536

UNCOMMON_EXPECTED_PASS_PREFIXES = {"05", "06", "07", "08", "09", "10"}
UNCOMMON_EXPECTED_FAIL_PREFIXES = {"01", "02", "03", "04", "11"}

FAULTY_EXPECTED_FAIL_PREFIXES = {"03", "04", "08", "11"}
FAULTY_EXPECTED_PASS_PREFIXES = {"01", "02", "05", "06", "07", "09", "10"}
FAULTY_EXPECTED_DF_FAIL_PREFIXES = {"11"}


def _stream_compare_files(p1: Path, p2: Path, label: str) -> None:
    """Compare two potentially large files in 64 KiB chunks (byte-exact + SHA-256)."""
    s1 = p1.stat().st_size
    s2 = p2.stat().st_size
    if s1 != s2:
        raise AssertionError(f"[{label}] file size mismatch: target={s1} B vs oracle={s2} B")

    h1 = hashlib.sha256()
    h2 = hashlib.sha256()
    offset = 0
    with p1.open("rb") as f1, p2.open("rb") as f2:
        while True:
            b1 = f1.read(CHUNK_SIZE)
            b2 = f2.read(CHUNK_SIZE)
            if not b1 and not b2:
                break
            h1.update(b1)
            h2.update(b2)
            if b1 != b2:
                rel = next(
                    (i for i, (x, y) in enumerate(zip(b1, b2)) if x != y),
                    min(len(b1), len(b2)),
                )
                raise AssertionError(
                    f"[{label}] byte mismatch at offset {offset + rel} "
                    f"(target={b1[rel] if rel < len(b1) else None}, "
                    f"oracle={b2[rel] if rel < len(b2) else None})"
                )
            offset += len(b1)

    assert h1.hexdigest() == h2.hexdigest(), (
        f"[{label}] SHA-256 mismatch: target={h1.hexdigest()} vs oracle={h2.hexdigest()}"
    )


def _list_flac_vectors(base: Path, subdir: str) -> list[Path]:
    d = base / subdir
    assert d.is_dir(), f"Missing RFC 9639 vectors directory: {d}"
    return sorted(p for p in d.iterdir() if p.is_file() and p.suffix.lower() == ".flac")


@test_case(tier=4, feature="F39", name="rfc9639_inventory_86_vectors")
def test_rfc9639_inventory(ctx: TestContext) -> None:
    """Verify exact RFC 9639 corpus counts: 64 subset + 11 uncommon + 11 faulty = 86 total."""
    subset = _list_flac_vectors(ctx.rfc_vectors_dir, "subset")
    uncommon = _list_flac_vectors(ctx.rfc_vectors_dir, "uncommon")
    faulty = _list_flac_vectors(ctx.rfc_vectors_dir, "faulty")

    assert len(subset) == 64, f"Expected 64 subset .flac vectors, found {len(subset)}"
    assert len(uncommon) == 11, f"Expected 11 uncommon .flac vectors, found {len(uncommon)}"
    assert len(faulty) == 11, f"Expected 11 faulty .flac vectors, found {len(faulty)}"
    assert len(subset) + len(uncommon) + len(faulty) == 86


@test_case(tier=4, feature="F18", name="rfc9639_subset_64_vectors_test_and_byte_exact_decode")
def test_rfc9639_subset_64(ctx: TestContext) -> None:
    """All 64 subset/ vectors: target -t == 0, non-zero STREAMINFO MD5, and target -d == oracle -d byte-exact."""
    files = _list_flac_vectors(ctx.rfc_vectors_dir, "subset")
    assert len(files) == 64, f"Expected 64 subset vectors, found {len(files)}"

    work = ctx.mktemp_dir("rfc_subset_")
    t_wav = work / "target.wav"
    o_wav = work / "oracle.wav"

    for vec in files:
        name = vec.name
        # Verify non-zero STREAMINFO MD5
        si = parse_streaminfo(vec)
        assert si.md5sum != "0" * 32, f"subset/{name}: expected non-zero STREAMINFO MD5"

        # Target -t -s must exit 0 (verifies CRC-8, CRC-16, and embedded MD5 natively)
        res_t = ctx.run_target_flac(["-t", "-s", vec], timeout=300.0)
        assert_cmd_ok(res_t, f"Target flac -t failed on subset/{name}")

        # Target -d and Oracle -d to WAV, streaming byte-exact comparison
        try:
            res_td = ctx.run_target_flac(["-d", "-f", "-s", "-o", t_wav, vec], timeout=300.0)
            assert_cmd_ok(res_td, f"Target flac -d failed on subset/{name}")

            res_od = ctx.run_oracle_flac(["-d", "-f", "-s", "-o", o_wav, vec], timeout=300.0)
            assert_cmd_ok(res_od, f"Oracle flac -d failed on subset/{name}")

            _stream_compare_files(t_wav, o_wav, f"subset/{name}")
        finally:
            t_wav.unlink(missing_ok=True)
            o_wav.unlink(missing_ok=True)


@test_case(tier=4, feature="F20", name="rfc9639_uncommon_11_vectors_oracle_parity")
def test_rfc9639_uncommon_11(ctx: TestContext) -> None:
    """All 11 uncommon/ vectors: zero crashes, exact oracle exit parity on -t/-d/-dF, and byte-exact WAV parity."""
    files = _list_flac_vectors(ctx.rfc_vectors_dir, "uncommon")
    assert len(files) == 11, f"Expected 11 uncommon vectors, found {len(files)}"

    work = ctx.mktemp_dir("rfc_uncommon_")
    t_wav = work / "target.wav"
    o_wav = work / "oracle.wav"
    t_wav_f = work / "target_f.wav"
    o_wav_f = work / "oracle_f.wav"

    seen_pass: set[str] = set()
    seen_fail: set[str] = set()

    for vec in files:
        name = vec.name
        prefix = name[:2]

        # 1. -t -s
        t_test = ctx.run_target_flac(["-t", "-s", vec], timeout=300.0)
        o_test = ctx.run_oracle_flac(["-t", "-s", vec], timeout=300.0)
        assert not t_test.timed_out and t_test.returncode >= 0, (
            f"uncommon/{name} -t crashed or timed out: rc={t_test.returncode}, timed_out={t_test.timed_out}"
        )
        assert t_test.returncode == o_test.returncode, (
            f"uncommon/{name} -t exit-code mismatch: target={t_test.returncode}, oracle={o_test.returncode}"
        )

        # 2. -d -f -s -o out.wav
        try:
            t_dec = ctx.run_target_flac(["-d", "-f", "-s", "-o", t_wav, vec], timeout=300.0)
            o_dec = ctx.run_oracle_flac(["-d", "-f", "-s", "-o", o_wav, vec], timeout=300.0)
            assert not t_dec.timed_out and t_dec.returncode >= 0, (
                f"uncommon/{name} -d crashed or timed out: rc={t_dec.returncode}"
            )
            assert t_dec.returncode == o_dec.returncode, (
                f"uncommon/{name} -d exit-code mismatch: target={t_dec.returncode}, oracle={o_dec.returncode}"
            )
            if t_dec.returncode == 0:
                seen_pass.add(prefix)
                _stream_compare_files(t_wav, o_wav, f"uncommon/{name} -d")
            else:
                seen_fail.add(prefix)
        finally:
            t_wav.unlink(missing_ok=True)
            o_wav.unlink(missing_ok=True)

        # 3. -d -F -f -s -o out_f.wav (all 11 uncommon files must exit 0)
        try:
            t_df = ctx.run_target_flac(["-d", "-F", "-f", "-s", "-o", t_wav_f, vec], timeout=300.0)
            o_df = ctx.run_oracle_flac(["-d", "-F", "-f", "-s", "-o", o_wav_f, vec], timeout=300.0)
            assert not t_df.timed_out and t_df.returncode >= 0, (
                f"uncommon/{name} -d -F crashed or timed out: rc={t_df.returncode}"
            )
            assert t_df.returncode == o_df.returncode == 0, (
                f"uncommon/{name} -d -F expected exit 0: target={t_df.returncode}, oracle={o_df.returncode}"
            )
            _stream_compare_files(t_wav_f, o_wav_f, f"uncommon/{name} -d -F")
        finally:
            t_wav_f.unlink(missing_ok=True)
            o_wav_f.unlink(missing_ok=True)

    assert seen_pass == UNCOMMON_EXPECTED_PASS_PREFIXES, (
        f"Unexpected uncommon/ -d pass set: got {sorted(seen_pass)}, expected {sorted(UNCOMMON_EXPECTED_PASS_PREFIXES)}"
    )
    assert seen_fail == UNCOMMON_EXPECTED_FAIL_PREFIXES, (
        f"Unexpected uncommon/ -d fail set: got {sorted(seen_fail)}, expected {sorted(UNCOMMON_EXPECTED_FAIL_PREFIXES)}"
    )


@test_case(tier=4, feature="F20", name="rfc9639_faulty_11_vectors_safety_and_oracle_parity")
def test_rfc9639_faulty_11(ctx: TestContext) -> None:
    """All 11 faulty/ vectors: zero crashes/hangs, exact oracle exit parity on -t/-d/-dF, and WAV parity on exit 0."""
    files = _list_flac_vectors(ctx.rfc_vectors_dir, "faulty")
    assert len(files) == 11, f"Expected 11 faulty vectors, found {len(files)}"

    work = ctx.mktemp_dir("rfc_faulty_")
    t_wav = work / "target.wav"
    o_wav = work / "oracle.wav"
    t_wav_f = work / "target_f.wav"
    o_wav_f = work / "oracle_f.wav"

    seen_pass: set[str] = set()
    seen_fail: set[str] = set()
    seen_df_fail: set[str] = set()

    for vec in files:
        name = vec.name
        prefix = name[:2]

        # 1. -t -s
        t_test = ctx.run_target_flac(["-t", "-s", vec], timeout=120.0)
        o_test = ctx.run_oracle_flac(["-t", "-s", vec], timeout=120.0)
        assert not t_test.timed_out and t_test.returncode >= 0, (
            f"faulty/{name} -t crashed or timed out: rc={t_test.returncode}, timed_out={t_test.timed_out}"
        )
        assert t_test.returncode == o_test.returncode, (
            f"faulty/{name} -t exit-code mismatch: target={t_test.returncode}, oracle={o_test.returncode}"
        )

        # 2. -d -f -s -o out.wav
        try:
            t_dec = ctx.run_target_flac(["-d", "-f", "-s", "-o", t_wav, vec], timeout=120.0)
            o_dec = ctx.run_oracle_flac(["-d", "-f", "-s", "-o", o_wav, vec], timeout=120.0)
            assert not t_dec.timed_out and t_dec.returncode >= 0, (
                f"faulty/{name} -d crashed or timed out: rc={t_dec.returncode}"
            )
            assert t_dec.returncode == o_dec.returncode, (
                f"faulty/{name} -d exit-code mismatch: target={t_dec.returncode}, oracle={o_dec.returncode}"
            )
            if t_dec.returncode == 0:
                seen_pass.add(prefix)
                _stream_compare_files(t_wav, o_wav, f"faulty/{name} -d")
            else:
                seen_fail.add(prefix)
        finally:
            t_wav.unlink(missing_ok=True)
            o_wav.unlink(missing_ok=True)

        # 3. -d -F -f -s -o out_f.wav
        try:
            t_df = ctx.run_target_flac(["-d", "-F", "-f", "-s", "-o", t_wav_f, vec], timeout=120.0)
            o_df = ctx.run_oracle_flac(["-d", "-F", "-f", "-s", "-o", o_wav_f, vec], timeout=120.0)
            assert not t_df.timed_out and t_df.returncode >= 0, (
                f"faulty/{name} -d -F crashed or timed out: rc={t_df.returncode}"
            )
            assert t_df.returncode == o_df.returncode, (
                f"faulty/{name} -d -F exit-code mismatch: target={t_df.returncode}, oracle={o_df.returncode}"
            )
            if t_df.returncode == 0:
                _stream_compare_files(t_wav_f, o_wav_f, f"faulty/{name} -d -F")
            else:
                seen_df_fail.add(prefix)
        finally:
            t_wav_f.unlink(missing_ok=True)
            o_wav_f.unlink(missing_ok=True)

    assert seen_pass == FAULTY_EXPECTED_PASS_PREFIXES, (
        f"Unexpected faulty/ -d pass set: got {sorted(seen_pass)}, expected {sorted(FAULTY_EXPECTED_PASS_PREFIXES)}"
    )
    assert seen_fail == FAULTY_EXPECTED_FAIL_PREFIXES, (
        f"Unexpected faulty/ -d fail set: got {sorted(seen_fail)}, expected {sorted(FAULTY_EXPECTED_FAIL_PREFIXES)}"
    )
    assert seen_df_fail == FAULTY_EXPECTED_DF_FAIL_PREFIXES, (
        f"Unexpected faulty/ -d -F fail set: got {sorted(seen_df_fail)}, expected {sorted(FAULTY_EXPECTED_DF_FAIL_PREFIXES)}"
    )

"""Verification helpers: FNV-1a 64-bit, RFC 9639 FLAC MD5, STREAMINFO parser, assertions.

Pure Python 3.12 stdlib only; zero third-party dependencies or Rust coupling.
"""

from __future__ import annotations

import hashlib
import struct
from dataclasses import dataclass
from pathlib import Path
from typing import Optional, Sequence

from .audio_gen import PcmAudio, read_wav
from .cli import CmdResult, run_cmd


# ---------------------------------------------------------------------------
# Hashing & Canonical FLAC PCM MD5
# ---------------------------------------------------------------------------


def fnv1a_64(data: bytes) -> int:
    """Compute exact 64-bit FNV-1a hash (offset basis 0xcbf29ce484222325)."""
    h = 0xCBF29CE484222325
    prime = 0x100000001B3
    mask = 0xFFFFFFFFFFFFFFFF
    for b in data:
        h ^= b
        h = (h * prime) & mask
    return h


def md5_hex(data: bytes) -> str:
    """Return lowercase 32-char hexadecimal MD5 digest of `data`."""
    return hashlib.md5(data).hexdigest()


def pcm_to_flac_md5_bytes(audio: PcmAudio) -> bytes:
    """Serialize PcmAudio into canonical RFC 9639 §8.2 FLAC MD5 byte stream.

    In FLAC, each signed `bps`-bit sample is sign-extended (NOT left-shifted) to
    `ceil(bps / 8) * 8` bits and stored in little-endian byte order, interleaved
    by channel for every sample frame.
    """
    nbytes = (audio.bps + 7) // 8
    channels = audio.channels
    n_frames = audio.num_samples
    samples = audio.samples
    out = bytearray(n_frames * channels * nbytes)

    if nbytes == 1:
        pos = 0
        for i in range(n_frames):
            for ch in range(channels):
                out[pos] = samples[ch][i] & 0xFF
                pos += 1
        return bytes(out)

    if nbytes == 2:
        pack_into = struct.Struct("<h").pack_into
        pos = 0
        for i in range(n_frames):
            for ch in range(channels):
                pack_into(out, pos, samples[ch][i])
                pos += 2
        return bytes(out)

    if nbytes == 3:
        pos = 0
        for i in range(n_frames):
            for ch in range(channels):
                u = samples[ch][i] & 0xFFFFFF
                out[pos] = u & 0xFF
                out[pos + 1] = (u >> 8) & 0xFF
                out[pos + 2] = (u >> 16) & 0xFF
                pos += 3
        return bytes(out)

    # nbytes == 4
    pack_into = struct.Struct("<i").pack_into
    pos = 0
    for i in range(n_frames):
        for ch in range(channels):
            pack_into(out, pos, samples[ch][i])
            pos += 4
    return bytes(out)


def pcm_md5_hex(audio: PcmAudio) -> str:
    """Compute canonical RFC 9639 STREAMINFO MD5 hex digest for PcmAudio."""
    return md5_hex(pcm_to_flac_md5_bytes(audio))


# ---------------------------------------------------------------------------
# Pure-Python Native FLAC STREAMINFO Parser
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class StreamInfo:
    """Parsed RFC 9639 STREAMINFO metadata block."""

    min_blocksize: int
    max_blocksize: int
    min_framesize: int
    max_framesize: int
    sample_rate: int
    channels: int
    bps: int
    total_samples: int
    md5sum: str


def parse_streaminfo(flac_path: Path | str) -> StreamInfo:
    """Parse the STREAMINFO block from a native FLAC file (`fLaC` + block 0)."""
    path = Path(flac_path)
    with path.open("rb") as fh:
        header = fh.read(42)
    if len(header) < 42:
        raise ValueError(f"File too short to contain fLaC + STREAMINFO: {path}")
    if header[0:4] != b"fLaC":
        raise ValueError(f"Missing 'fLaC' magic header in {path}: got {header[0:4]!r}")
    block_type = header[4] & 0x7F
    block_len = (header[5] << 16) | (header[6] << 8) | header[7]
    if block_type != 0 or block_len != 34:
        raise ValueError(
            f"First metadata block in {path} is not 34-byte STREAMINFO "
            f"(type={block_type}, len={block_len})"
        )
    si = header[8:42]
    min_bs, max_bs = struct.unpack_from(">HH", si, 0)
    min_fs = (si[4] << 16) | (si[5] << 8) | si[6]
    max_fs = (si[7] << 16) | (si[8] << 8) | si[9]
    packed64 = struct.unpack_from(">Q", si, 10)[0]
    sample_rate = (packed64 >> 44) & 0xFFFFF
    channels = ((packed64 >> 41) & 0x7) + 1
    bps = ((packed64 >> 36) & 0x1F) + 1
    total_samples = packed64 & 0xFFFFFFFFF
    md5sum = si[18:34].hex()
    return StreamInfo(
        min_blocksize=min_bs,
        max_blocksize=max_bs,
        min_framesize=min_fs,
        max_framesize=max_fs,
        sample_rate=sample_rate,
        channels=channels,
        bps=bps,
        total_samples=total_samples,
        md5sum=md5sum,
    )


# ---------------------------------------------------------------------------
# Oracle Decode Helper
# ---------------------------------------------------------------------------


def decode_to_pcm_via_oracle(
    oracle_flac: Path,
    flac_path: Path | str,
    tmp_dir: Path | str,
    *,
    ogg: bool = False,
    extra_args: Optional[Sequence[str]] = None,
    timeout: float = 120.0,
) -> PcmAudio:
    """Decode a FLAC/Ogg-FLAC file via the C reference oracle into canonical PcmAudio.

    Uses `--force-extensible-wave-format` so exact 4..32 bps valid bit depth and
    1..8 channels are preserved losslessly through the temporary WAV container.
    """
    src = Path(flac_path)
    out_wav = Path(tmp_dir) / f"{src.stem}_oracle_decoded.wav"
    cmd: list[str | Path] = [
        oracle_flac,
        "-d",
        "-f",
        "-s",
        "--force-extensible-wave-format",
    ]
    if ogg:
        cmd.append("--ogg")
    if extra_args:
        cmd.extend(extra_args)
    cmd.extend(["-o", out_wav, src])
    res = run_cmd(cmd, cwd=tmp_dir, timeout=timeout)
    assert_cmd_ok(res, f"Oracle decode failed for {src}")
    return read_wav(out_wav)


# ---------------------------------------------------------------------------
# Assertion Helpers
# ---------------------------------------------------------------------------


def assert_pcm_equal(
    expected: PcmAudio,
    actual: PcmAudio,
    label: str = "",
) -> None:
    """Assert two PcmAudio instances match bit-for-bit on metadata and every sample."""
    prefix = f"[{label}] " if label else ""
    if expected.sample_rate != actual.sample_rate:
        raise AssertionError(
            f"{prefix}sample_rate mismatch: expected {expected.sample_rate}, got {actual.sample_rate}"
        )
    if expected.bps != actual.bps:
        raise AssertionError(
            f"{prefix}bps mismatch: expected {expected.bps}, got {actual.bps}"
        )
    if expected.channels != actual.channels:
        raise AssertionError(
            f"{prefix}channels mismatch: expected {expected.channels}, got {actual.channels}"
        )
    if expected.num_samples != actual.num_samples:
        raise AssertionError(
            f"{prefix}num_samples mismatch: expected {expected.num_samples}, got {actual.num_samples}"
        )
    for ch in range(expected.channels):
        exp_ch = expected.samples[ch]
        act_ch = actual.samples[ch]
        if exp_ch != act_ch:
            for idx, (e_val, a_val) in enumerate(zip(exp_ch, act_ch)):
                if e_val != a_val:
                    raise AssertionError(
                        f"{prefix}PCM sample mismatch at ch={ch}, frame={idx}: "
                        f"expected {e_val}, got {a_val}"
                    )


def assert_cmd_ok(res: CmdResult, msg: str = "") -> None:
    """Assert subprocess completed without timeout and exited 0."""
    if not res.ok:
        prefix = f"{msg}: " if msg else ""
        detail = "TIMED OUT" if res.timed_out else f"exit={res.returncode}"
        raise AssertionError(
            f"{prefix}command failed ({detail}): {' '.join(res.cmd)}\n"
            f"--- stderr ---\n{res.stderr_text[:2000]}\n"
            f"--- stdout ---\n{res.stdout_text[:1000]}"
        )


def assert_cmd_fail(res: CmdResult, msg: str = "") -> None:
    """Assert subprocess completed without timeout and exited non-zero."""
    if res.timed_out:
        prefix = f"{msg}: " if msg else ""
        raise AssertionError(
            f"{prefix}command timed out instead of failing cleanly: {' '.join(res.cmd)}"
        )
    if res.returncode == 0:
        prefix = f"{msg}: " if msg else ""
        raise AssertionError(
            f"{prefix}command unexpectedly succeeded (exit=0): {' '.join(res.cmd)}\n"
            f"--- stdout ---\n{res.stdout_text[:1000]}\n"
            f"--- stderr ---\n{res.stderr_text[:1000]}"
        )


def assert_files_equal(p1: Path | str, p2: Path | str, msg: str = "") -> None:
    """Assert two files have identical byte contents."""
    path1, path2 = Path(p1), Path(p2)
    b1 = path1.read_bytes()
    b2 = path2.read_bytes()
    if b1 != b2:
        prefix = f"{msg}: " if msg else ""
        first_diff = next(
            (i for i, (x, y) in enumerate(zip(b1, b2)) if x != y),
            min(len(b1), len(b2)),
        )
        raise AssertionError(
            f"{prefix}files differ ({path1} [{len(b1)} B] vs {path2} [{len(b2)} B]); "
            f"first diff at byte offset {first_diff}"
        )

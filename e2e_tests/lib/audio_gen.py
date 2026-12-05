"""Pure-Python deterministic PCM, container, and metadata fixture generators/parsers.

Verified against xiph/flac 1.5.0-35-g59fa340 (RFC 9639-aligned).
Pure Python 3.12 stdlib only; zero third-party dependencies.
"""

from __future__ import annotations

import math
import random
import struct
import zlib
from dataclasses import dataclass
from pathlib import Path
from typing import Optional, Sequence

# ---------------------------------------------------------------------------
# Constants
# ---------------------------------------------------------------------------

DEFAULT_WAV_CHANNEL_MASKS: dict[int, int] = {
    1: 0x0004,  # FC
    2: 0x0003,  # FL, FR
    3: 0x0007,  # FL, FR, FC
    4: 0x0033,  # FL, FR, BL, BR
    5: 0x0607,  # FL, FR, FC, SL, SR
    6: 0x060F,  # FL, FR, FC, LFE, SL, SR
    7: 0x070F,  # FL, FR, FC, LFE, BC, SL, SR
    8: 0x063F,  # FL, FR, FC, LFE, BL, BR, SL, SR
}

KSDATAFORMAT_SUBTYPE_PCM: bytes = (
    b"\x01\x00\x00\x00\x00\x00\x10\x00\x80\x00\x00\xaa\x00\x38\x9b\x71"
)

W64_RIFF_GUID: bytes = (
    b"\x72\x69\x66\x66\x2e\x91\xcf\x11\xa5\xd6\x28\xdb\x04\xc1\x00\x00"
)
W64_WAVE_GUID: bytes = (
    b"\x77\x61\x76\x65\xf3\xac\xd3\x11\x8c\xd1\x00\xc0\x4f\x8e\xdb\x8a"
)
W64_FMT_GUID: bytes = (
    b"\x66\x6d\x74\x20\xf3\xac\xd3\x11\x8c\xd1\x00\xc0\x4f\x8e\xdb\x8a"
)
W64_DATA_GUID: bytes = (
    b"\x64\x61\x74\x61\xf3\xac\xd3\x11\x8c\xd1\x00\xc0\x4f\x8e\xdb\x8a"
)
W64_JUNK_GUID: bytes = (
    b"\x6a\x75\x6e\x6b\xf3\xac\xd3\x11\x8c\xd1\x00\xc0\x4f\x8e\xdb\x8a"
)

AIFC_FVER_TIMESTAMP: int = 0xA2805140


def sample_bounds(bps: int) -> tuple[int, int]:
    """Return inclusive (min_val, max_val) for signed `bps`-bit PCM."""
    if not (4 <= bps <= 32):
        raise ValueError(f"Unsupported bps={bps} (must be in 4..32)")
    half = 1 << (bps - 1)
    return -half, half - 1


def clamp_sample(val: int, bps: int) -> int:
    lo, hi = sample_bounds(bps)
    if val < lo:
        return lo
    if val > hi:
        return hi
    return val


# ---------------------------------------------------------------------------
# Canonical PCM Representation
# ---------------------------------------------------------------------------


@dataclass
class PcmAudio:
    """Channel-major canonical signed PCM audio (`samples[ch][frame]`)."""

    sample_rate: int
    bps: int
    channels: int
    samples: list[list[int]]

    def __post_init__(self) -> None:
        if not (1 <= self.channels <= 8):
            raise ValueError(f"channels must be 1..8, got {self.channels}")
        if not (4 <= self.bps <= 32):
            raise ValueError(f"bps must be 4..32, got {self.bps}")
        if self.sample_rate <= 0:
            raise ValueError(f"sample_rate must be > 0, got {self.sample_rate}")
        if len(self.samples) != self.channels:
            raise ValueError(
                f"len(samples)={len(self.samples)} != channels={self.channels}"
            )
        lo, hi = sample_bounds(self.bps)
        expected_len = len(self.samples[0]) if self.samples else 0
        for ch_idx, ch_data in enumerate(self.samples):
            if len(ch_data) != expected_len:
                raise ValueError(
                    f"Channel {ch_idx} length {len(ch_data)} != channel 0 length {expected_len}"
                )
            if ch_data:
                ch_min = min(ch_data)
                ch_max = max(ch_data)
                if ch_min < lo or ch_max > hi:
                    raise ValueError(
                        f"Channel {ch_idx} sample out of range [{lo}, {hi}]: "
                        f"min={ch_min}, max={ch_max}"
                    )

    @property
    def num_samples(self) -> int:
        return len(self.samples[0]) if self.samples else 0

    def slice(self, start: int = 0, end: Optional[int] = None) -> PcmAudio:
        """Return a sample-range slice of this PcmAudio."""
        return PcmAudio(
            sample_rate=self.sample_rate,
            bps=self.bps,
            channels=self.channels,
            samples=[ch[start:end] for ch in self.samples],
        )


# ---------------------------------------------------------------------------
# Deterministic Signal Generators (all support 4..32 bps & 1..8 channels)
# ---------------------------------------------------------------------------


def gen_sine(
    sample_rate: int = 44100,
    bps: int = 16,
    channels: int = 2,
    num_samples: int = 4096,
    freq_hz: float = 440.0,
    amplitude: float = 0.8,
    channel_phase_offset: bool = True,
) -> PcmAudio:
    """Deterministic multi-channel sine wave."""
    _, hi = sample_bounds(bps)
    scale = hi * amplitude
    two_pi_f = 2.0 * math.pi * freq_hz / float(sample_rate)
    ch_samples: list[list[int]] = []
    for ch in range(channels):
        phase = (ch * math.pi / max(channels, 2)) if channel_phase_offset else 0.0
        freq_mult = 1.0 + 0.125 * ch if channel_phase_offset and channels > 1 else 1.0
        step = two_pi_f * freq_mult
        data = [
            clamp_sample(int(round(scale * math.sin(step * i + phase))), bps)
            for i in range(num_samples)
        ]
        ch_samples.append(data)
    return PcmAudio(sample_rate=sample_rate, bps=bps, channels=channels, samples=ch_samples)


def gen_multitone(
    sample_rate: int = 44100,
    bps: int = 16,
    channels: int = 2,
    num_samples: int = 4096,
    freqs_hz: Sequence[float] = (220.0, 440.0, 1000.0, 3520.0),
    amplitude: float = 0.8,
) -> PcmAudio:
    """Deterministic sum of harmonically distinct sine waves."""
    _, hi = sample_bounds(bps)
    per_tone = (hi * amplitude) / max(len(freqs_hz), 1)
    ch_samples: list[list[int]] = []
    for ch in range(channels):
        data: list[int] = []
        for i in range(num_samples):
            t = i / float(sample_rate)
            acc = 0.0
            for idx, f in enumerate(freqs_hz):
                acc += math.sin(2.0 * math.pi * f * t + 0.37 * ch + 0.51 * idx)
            data.append(clamp_sample(int(round(per_tone * acc)), bps))
        ch_samples.append(data)
    return PcmAudio(sample_rate=sample_rate, bps=bps, channels=channels, samples=ch_samples)


def gen_full_scale_deflection(
    sample_rate: int = 44100,
    bps: int = 16,
    channels: int = 2,
    num_samples: int = 4096,
) -> PcmAudio:
    """Deterministic full-scale min/max deflection (stresses 33-bit side & accumulators)."""
    lo, hi = sample_bounds(bps)
    pattern = (lo, hi, hi, lo, lo, 0, hi, -1)
    plen = len(pattern)
    ch_samples: list[list[int]] = []
    for ch in range(channels):
        if ch % 2 == 0:
            data = [pattern[(i + ch) % plen] for i in range(num_samples)]
        else:
            # Opposite polarity on odd channels maximizes L-R side range to 33 bits
            inv_map = {lo: hi, hi: lo, 0: hi, -1: lo}
            data = [inv_map[pattern[(i + ch - 1) % plen]] for i in range(num_samples)]
        ch_samples.append(data)
    return PcmAudio(sample_rate=sample_rate, bps=bps, channels=channels, samples=ch_samples)


def gen_alternating_minmax(
    sample_rate: int = 44100,
    bps: int = 16,
    channels: int = 2,
    num_samples: int = 4096,
) -> PcmAudio:
    """Strictly alternating [min, max, min, max, ...] (opposite phase on odd channels)."""
    lo, hi = sample_bounds(bps)
    ch_samples: list[list[int]] = []
    for ch in range(channels):
        pair = (lo, hi) if (ch % 2 == 0) else (hi, lo)
        ch_samples.append([pair[i & 1] for i in range(num_samples)])
    return PcmAudio(sample_rate=sample_rate, bps=bps, channels=channels, samples=ch_samples)


def gen_constant(
    sample_rate: int = 44100,
    bps: int = 16,
    channels: int = 2,
    num_samples: int = 4096,
    value: int = 0,
) -> PcmAudio:
    """Constant-value signal (exercises CONSTANT subframes and --limit-min-bitrate)."""
    clamped = clamp_sample(value, bps)
    return PcmAudio(
        sample_rate=sample_rate,
        bps=bps,
        channels=channels,
        samples=[[clamped] * num_samples for _ in range(channels)],
    )


def gen_wasted_bits(
    sample_rate: int = 44100,
    bps: int = 16,
    channels: int = 2,
    num_samples: int = 4096,
    wasted_bits: int = 4,
    seed: int = 42,
) -> PcmAudio:
    """Deterministic signal with exactly `wasted_bits` trailing zero LSBs."""
    if not (1 <= wasted_bits < bps):
        raise ValueError(f"wasted_bits={wasted_bits} must satisfy 1 <= wasted_bits < bps ({bps})")
    eff_bps = bps - wasted_bits
    eff_lo = -(1 << (eff_bps - 1))
    eff_hi = (1 << (eff_bps - 1)) - 1
    rng = random.Random(seed)
    ch_samples: list[list[int]] = []
    for ch in range(channels):
        data: list[int] = []
        for i in range(num_samples):
            v = rng.randint(eff_lo, eff_hi)
            # Ensure at least one odd top value so wasted_bits is exact, not larger
            if i == 0 and (v & 1) == 0:
                v |= 1
                if v > eff_hi:
                    v -= 2
            data.append(v << wasted_bits)
        ch_samples.append(data)
    return PcmAudio(sample_rate=sample_rate, bps=bps, channels=channels, samples=ch_samples)


def gen_prng_noise(
    sample_rate: int = 44100,
    bps: int = 16,
    channels: int = 2,
    num_samples: int = 4096,
    seed: int = 12345,
) -> PcmAudio:
    """Deterministic uniform PRNG noise across full signed `bps`-bit range."""
    lo, hi = sample_bounds(bps)
    rng = random.Random(seed)
    ch_samples = [
        [rng.randint(lo, hi) for _ in range(num_samples)]
        for _ in range(channels)
    ]
    return PcmAudio(sample_rate=sample_rate, bps=bps, channels=channels, samples=ch_samples)


def gen_impulses(
    sample_rate: int = 44100,
    bps: int = 16,
    channels: int = 2,
    num_samples: int = 4096,
    period: int = 257,
) -> PcmAudio:
    """Sparse alternating full-scale impulses against silence."""
    lo, hi = sample_bounds(bps)
    ch_samples: list[list[int]] = []
    for ch in range(channels):
        data = [0] * num_samples
        pos = (ch * 31) % max(period, 1)
        flip = ch & 1
        while pos < num_samples:
            data[pos] = hi if (flip == 0) else lo
            flip ^= 1
            pos += period
        ch_samples.append(data)
    return PcmAudio(sample_rate=sample_rate, bps=bps, channels=channels, samples=ch_samples)


def gen_quiet(
    sample_rate: int = 44100,
    bps: int = 16,
    channels: int = 2,
    num_samples: int = 4096,
    max_abs: int = 4,
    seed: int = 7,
) -> PcmAudio:
    """Deterministic low-amplitude signal within [-max_abs, +max_abs]."""
    lo, hi = sample_bounds(bps)
    q_lo = max(lo, -abs(max_abs))
    q_hi = min(hi, abs(max_abs))
    rng = random.Random(seed)
    ch_samples = [
        [rng.randint(q_lo, q_hi) for _ in range(num_samples)]
        for _ in range(channels)
    ]
    return PcmAudio(sample_rate=sample_rate, bps=bps, channels=channels, samples=ch_samples)


# ---------------------------------------------------------------------------
# Sample Packing & Unpacking (Exact 4..32 bps Left-Justified & RAW Rules)
# ---------------------------------------------------------------------------


def pack_pcm_samples(
    audio: PcmAudio,
    *,
    endian: str = "little",
    signed: bool = True,
    left_justify: bool = True,
) -> bytes:
    """Pack channel-major PcmAudio into interleaved container sample bytes."""
    if endian not in ("little", "big"):
        raise ValueError(f"endian must be 'little' or 'big', got {endian!r}")

    nbytes = (audio.bps + 7) // 8
    container_bits = nbytes * 8
    shift = (container_bits - audio.bps) if left_justify else 0
    bias = 0 if signed else (1 << (container_bits - 1))
    channels = audio.channels
    n_frames = audio.num_samples
    samples = audio.samples
    out = bytearray(n_frames * channels * nbytes)

    if nbytes == 1:
        pos = 0
        for i in range(n_frames):
            for ch in range(channels):
                v = (samples[ch][i] << shift) + bias
                out[pos] = v & 0xFF
                pos += 1
        return bytes(out)

    if nbytes == 2:
        fmt = ("<H" if endian == "little" else ">H") if not signed else (
            "<h" if endian == "little" else ">h"
        )
        pack_into = struct.Struct(fmt).pack_into
        pos = 0
        for i in range(n_frames):
            for ch in range(channels):
                pack_into(out, pos, (samples[ch][i] << shift) + bias)
                pos += 2
        return bytes(out)

    if nbytes == 3:
        pos = 0
        if endian == "little":
            for i in range(n_frames):
                for ch in range(channels):
                    u = ((samples[ch][i] << shift) + bias) & 0xFFFFFF
                    out[pos] = u & 0xFF
                    out[pos + 1] = (u >> 8) & 0xFF
                    out[pos + 2] = (u >> 16) & 0xFF
                    pos += 3
        else:
            for i in range(n_frames):
                for ch in range(channels):
                    u = ((samples[ch][i] << shift) + bias) & 0xFFFFFF
                    out[pos] = (u >> 16) & 0xFF
                    out[pos + 1] = (u >> 8) & 0xFF
                    out[pos + 2] = u & 0xFF
                    pos += 3
        return bytes(out)

    # nbytes == 4
    fmt = ("<I" if endian == "little" else ">I") if not signed else (
        "<i" if endian == "little" else ">i"
    )
    pack_into = struct.Struct(fmt).pack_into
    pos = 0
    for i in range(n_frames):
        for ch in range(channels):
            pack_into(out, pos, (samples[ch][i] << shift) + bias)
            pos += 4
    return bytes(out)


def unpack_pcm_samples(
    data: bytes,
    *,
    sample_rate: int,
    bps: int,
    channels: int,
    endian: str = "little",
    signed: bool = True,
    left_justified: bool = True,
) -> PcmAudio:
    """Unpack interleaved container sample bytes into canonical PcmAudio."""
    if endian not in ("little", "big"):
        raise ValueError(f"endian must be 'little' or 'big', got {endian!r}")
    if not (1 <= channels <= 8):
        raise ValueError(f"channels must be 1..8, got {channels}")
    if not (4 <= bps <= 32):
        raise ValueError(f"bps must be 4..32, got {bps}")

    nbytes = (bps + 7) // 8
    frame_bytes = nbytes * channels
    if len(data) % frame_bytes != 0:
        raise ValueError(
            f"PCM byte length {len(data)} is not a multiple of frame_bytes={frame_bytes}"
        )
    n_frames = len(data) // frame_bytes
    container_bits = nbytes * 8
    shift = (container_bits - bps) if left_justified else 0
    low_mask = (1 << shift) - 1
    bias = 0 if signed else (1 << (container_bits - 1))

    ch_samples: list[list[int]] = [[0] * n_frames for _ in range(channels)]
    mv = memoryview(data)

    if nbytes == 1:
        pos = 0
        for i in range(n_frames):
            for ch in range(channels):
                b = mv[pos]
                pos += 1
                v = (b - 256 if b >= 128 else b) if signed else (b - 128)
                if shift and (v & low_mask) != 0:
                    raise ValueError(
                        f"Non-zero low {shift} pad bit(s) in 8-bit sample at frame={i}, ch={ch}: {v}"
                    )
                ch_samples[ch][i] = v >> shift
    elif nbytes == 2:
        fmt = ("<H" if endian == "little" else ">H") if not signed else (
            "<h" if endian == "little" else ">h"
        )
        unpack_from = struct.Struct(fmt).unpack_from
        pos = 0
        for i in range(n_frames):
            for ch in range(channels):
                raw = unpack_from(mv, pos)[0]
                pos += 2
                v = raw - bias
                if shift and (v & low_mask) != 0:
                    raise ValueError(
                        f"Non-zero low {shift} pad bit(s) in 16-bit sample at frame={i}, ch={ch}: {v}"
                    )
                ch_samples[ch][i] = v >> shift
    elif nbytes == 3:
        pos = 0
        for i in range(n_frames):
            for ch in range(channels):
                if endian == "little":
                    u = mv[pos] | (mv[pos + 1] << 8) | (mv[pos + 2] << 16)
                else:
                    u = (mv[pos] << 16) | (mv[pos + 1] << 8) | mv[pos + 2]
                pos += 3
                if signed:
                    v = u - 0x1000000 if u >= 0x800000 else u
                else:
                    v = u - 0x800000
                if shift and (v & low_mask) != 0:
                    raise ValueError(
                        f"Non-zero low {shift} pad bit(s) in 24-bit sample at frame={i}, ch={ch}: {v}"
                    )
                ch_samples[ch][i] = v >> shift
    else:
        fmt = ("<I" if endian == "little" else ">I") if not signed else (
            "<i" if endian == "little" else ">i"
        )
        unpack_from = struct.Struct(fmt).unpack_from
        pos = 0
        for i in range(n_frames):
            for ch in range(channels):
                raw = unpack_from(mv, pos)[0]
                pos += 4
                v = raw - bias
                if shift and (v & low_mask) != 0:
                    raise ValueError(
                        f"Non-zero low {shift} pad bit(s) in 32-bit sample at frame={i}, ch={ch}: {v}"
                    )
                ch_samples[ch][i] = v >> shift

    return PcmAudio(
        sample_rate=sample_rate, bps=bps, channels=channels, samples=ch_samples
    )


# ---------------------------------------------------------------------------
# RIFF WAVE / RF64 Helpers
# ---------------------------------------------------------------------------


def _build_riff_chunk(fourcc: bytes, payload: bytes) -> bytes:
    if len(fourcc) != 4:
        raise ValueError(f"RIFF chunk fourcc must be 4 bytes, got {fourcc!r}")
    pad = b"\x00" if (len(payload) & 1) else b""
    return fourcc + struct.pack("<I", len(payload)) + payload + pad


def _build_wav_fmt_payload(
    audio: PcmAudio,
    *,
    extensible: bool,
    channel_mask: Optional[int] = None,
) -> bytes:
    nbytes = (audio.bps + 7) // 8
    container_bits = nbytes * 8
    block_align = audio.channels * nbytes
    avg_bytes_per_sec = audio.sample_rate * block_align
    if not extensible:
        if (audio.bps % 8) != 0:
            raise ValueError(
                "Non-byte-aligned bps requires extensible=True (WAVE_FORMAT_EXTENSIBLE)"
            )
        return struct.pack(
            "<HHIIHH",
            1,  # WAVE_FORMAT_PCM
            audio.channels,
            audio.sample_rate,
            avg_bytes_per_sec,
            block_align,
            container_bits,
        )
    mask = (
        channel_mask
        if channel_mask is not None
        else DEFAULT_WAV_CHANNEL_MASKS[audio.channels]
    )
    return (
        struct.pack(
            "<HHIIHH",
            0xFFFE,  # WAVE_FORMAT_EXTENSIBLE
            audio.channels,
            audio.sample_rate,
            avg_bytes_per_sec,
            block_align,
            container_bits,
        )
        + struct.pack("<HHI", 22, audio.bps, mask)
        + KSDATAFORMAT_SUBTYPE_PCM
    )


def _parse_wav_fmt_payload(payload: bytes) -> tuple[int, int, int, int, bool, Optional[int]]:
    """Return (channels, sample_rate, container_bits, valid_bps, extensible, channel_mask)."""
    if len(payload) < 16:
        raise ValueError(f"WAV fmt chunk too short: {len(payload)} bytes")
    fmt_tag, channels, sample_rate, _avg, _align, container_bits = struct.unpack_from(
        "<HHIIHH", payload, 0
    )
    if fmt_tag == 1:
        return channels, sample_rate, container_bits, container_bits, False, None
    if fmt_tag == 0xFFFE:
        if len(payload) < 40:
            raise ValueError(f"WAVE_FORMAT_EXTENSIBLE fmt chunk too short: {len(payload)}")
        cb_size, valid_bps, ch_mask = struct.unpack_from("<HHI", payload, 16)
        subformat = payload[24:40]
        if cb_size < 22:
            raise ValueError(f"Invalid WAVE_FORMAT_EXTENSIBLE cbSize={cb_size}")
        if subformat != KSDATAFORMAT_SUBTYPE_PCM:
            raise ValueError(f"Unsupported WAVE_FORMAT_EXTENSIBLE SubFormat: {subformat!r}")
        return channels, sample_rate, container_bits, valid_bps, True, ch_mask
    raise ValueError(f"Unsupported WAV format tag: 0x{fmt_tag:04x}")


def _wav_pack_pcm(audio: PcmAudio) -> bytes:
    nbytes = (audio.bps + 7) // 8
    return pack_pcm_samples(
        audio,
        endian="little",
        signed=(nbytes > 1),
        left_justify=True,
    )


def write_wav(
    path: Path | str,
    audio: PcmAudio,
    *,
    extensible: Optional[bool] = None,
    channel_mask: Optional[int] = None,
    foreign_before_fmt: Optional[Sequence[tuple[bytes, bytes]]] = None,
    foreign_between: Optional[Sequence[tuple[bytes, bytes]]] = None,
    foreign_after_data: Optional[Sequence[tuple[bytes, bytes]]] = None,
) -> Path:
    """Write a RIFF WAVE file (WAVE_FORMAT_PCM or WAVE_FORMAT_EXTENSIBLE)."""
    out_path = Path(path)
    use_ext = (
        extensible
        if extensible is not None
        else (audio.bps not in (8, 16) or audio.channels > 2 or channel_mask is not None)
    )
    chunks: list[bytes] = []
    for fourcc, payload in (foreign_before_fmt or ()):
        chunks.append(_build_riff_chunk(fourcc, payload))
    chunks.append(
        _build_riff_chunk(
            b"fmt ", _build_wav_fmt_payload(audio, extensible=use_ext, channel_mask=channel_mask)
        )
    )
    for fourcc, payload in (foreign_between or ()):
        chunks.append(_build_riff_chunk(fourcc, payload))
    pcm = _wav_pack_pcm(audio)
    chunks.append(_build_riff_chunk(b"data", pcm))
    for fourcc, payload in (foreign_after_data or ()):
        chunks.append(_build_riff_chunk(fourcc, payload))

    body = b"WAVE" + b"".join(chunks)
    out_path.write_bytes(b"RIFF" + struct.pack("<I", len(body)) + body)
    return out_path


def read_wav(path: Path | str) -> PcmAudio:
    """Read a RIFF WAVE file (PCM or Extensible) into canonical PcmAudio."""
    raw = Path(path).read_bytes()
    if len(raw) < 12 or raw[0:4] != b"RIFF" or raw[8:12] != b"WAVE":
        raise ValueError(f"Not a valid RIFF WAVE file: {path}")
    riff_size = struct.unpack_from("<I", raw, 4)[0]
    end_limit = min(len(raw), 8 + riff_size)
    pos = 12
    fmt_info = None
    data_bytes: Optional[bytes] = None
    while pos + 8 <= end_limit:
        fourcc = raw[pos : pos + 4]
        chunk_size = struct.unpack_from("<I", raw, pos + 4)[0]
        payload = raw[pos + 8 : pos + 8 + chunk_size]
        pos += 8 + chunk_size + (chunk_size & 1)
        if fourcc == b"fmt ":
            fmt_info = _parse_wav_fmt_payload(payload)
        elif fourcc == b"data":
            data_bytes = payload
    if fmt_info is None or data_bytes is None:
        raise ValueError(f"WAV file missing fmt or data chunk: {path}")
    channels, sample_rate, container_bits, valid_bps, _ext, _mask = fmt_info
    return unpack_pcm_samples(
        data_bytes,
        sample_rate=sample_rate,
        bps=valid_bps,
        channels=channels,
        endian="little",
        signed=(container_bits > 8),
        left_justified=True,
    )


def write_rf64(
    path: Path | str,
    audio: PcmAudio,
    *,
    extensible: Optional[bool] = None,
    channel_mask: Optional[int] = None,
    foreign_before_fmt: Optional[Sequence[tuple[bytes, bytes]]] = None,
    foreign_between: Optional[Sequence[tuple[bytes, bytes]]] = None,
    foreign_after_data: Optional[Sequence[tuple[bytes, bytes]]] = None,
) -> Path:
    """Write an RF64 file with 28-byte ds64 chunk and 0xFFFFFFFF sentinels."""
    out_path = Path(path)
    use_ext = (
        extensible
        if extensible is not None
        else (audio.bps not in (8, 16) or audio.channels > 2 or channel_mask is not None)
    )
    chunks_after_ds64: list[bytes] = []
    for fourcc, payload in (foreign_before_fmt or ()):
        chunks_after_ds64.append(_build_riff_chunk(fourcc, payload))
    chunks_after_ds64.append(
        _build_riff_chunk(
            b"fmt ", _build_wav_fmt_payload(audio, extensible=use_ext, channel_mask=channel_mask)
        )
    )
    for fourcc, payload in (foreign_between or ()):
        chunks_after_ds64.append(_build_riff_chunk(fourcc, payload))

    pcm = _wav_pack_pcm(audio)
    pcm_pad = b"\x00" if (len(pcm) & 1) else b""
    data_chunk = b"data" + struct.pack("<I", 0xFFFFFFFF) + pcm + pcm_pad
    chunks_after_ds64.append(data_chunk)

    for fourcc, payload in (foreign_after_data or ()):
        chunks_after_ds64.append(_build_riff_chunk(fourcc, payload))

    tail = b"".join(chunks_after_ds64)
    # 12B RF64 header + 36B ds64 chunk + tail => riffSize = total_size - 8 = 4 + 36 + len(tail)
    riff_size_64 = 4 + 36 + len(tail)
    ds64_payload = struct.pack(
        "<QQQI",
        riff_size_64,
        len(pcm),
        audio.num_samples,
        0,  # tableLength = 0
    )
    ds64_chunk = b"ds64" + struct.pack("<I", 28) + ds64_payload
    out_path.write_bytes(
        b"RF64" + struct.pack("<I", 0xFFFFFFFF) + b"WAVE" + ds64_chunk + tail
    )
    return out_path


def read_rf64(path: Path | str) -> PcmAudio:
    """Read an RF64 file into canonical PcmAudio."""
    raw = Path(path).read_bytes()
    if len(raw) < 48 or raw[0:4] != b"RF64" or raw[8:12] != b"WAVE":
        raise ValueError(f"Not a valid RF64 file: {path}")
    pos = 12
    ds64_data_size: Optional[int] = None
    fmt_info = None
    data_bytes: Optional[bytes] = None
    while pos + 8 <= len(raw):
        fourcc = raw[pos : pos + 4]
        chunk_size = struct.unpack_from("<I", raw, pos + 4)[0]
        if fourcc == b"data" and chunk_size == 0xFFFFFFFF:
            if ds64_data_size is None:
                raise ValueError("RF64 data chunk uses 0xFFFFFFFF without preceding ds64")
            actual_size = ds64_data_size
        else:
            actual_size = chunk_size
        payload = raw[pos + 8 : pos + 8 + actual_size]
        pos += 8 + actual_size + (actual_size & 1)
        if fourcc == b"ds64":
            if len(payload) < 28:
                raise ValueError(f"RF64 ds64 chunk too short: {len(payload)}")
            _riff64, ds64_data_size, _sample_count, _table_len = struct.unpack_from(
                "<QQQI", payload, 0
            )
        elif fourcc == b"fmt ":
            fmt_info = _parse_wav_fmt_payload(payload)
        elif fourcc == b"data":
            data_bytes = payload
    if fmt_info is None or data_bytes is None:
        raise ValueError(f"RF64 file missing fmt or data chunk: {path}")
    channels, sample_rate, container_bits, valid_bps, _ext, _mask = fmt_info
    return unpack_pcm_samples(
        data_bytes,
        sample_rate=sample_rate,
        bps=valid_bps,
        channels=channels,
        endian="little",
        signed=(container_bits > 8),
        left_justified=True,
    )


# ---------------------------------------------------------------------------
# Sony Wave64 (.w64)
# ---------------------------------------------------------------------------


def _build_w64_chunk(guid: bytes, payload: bytes) -> bytes:
    if len(guid) != 16:
        raise ValueError(f"Wave64 chunk GUID must be 16 bytes, got {len(guid)}")
    unpadded_size = 24 + len(payload)
    pad_len = (8 - (unpadded_size % 8)) % 8
    return guid + struct.pack("<Q", unpadded_size) + payload + (b"\x00" * pad_len)


def write_w64(
    path: Path | str,
    audio: PcmAudio,
    *,
    extensible: Optional[bool] = None,
    channel_mask: Optional[int] = None,
    foreign_before_fmt: Optional[Sequence[tuple[bytes, bytes]]] = None,
    foreign_between: Optional[Sequence[tuple[bytes, bytes]]] = None,
    foreign_after_data: Optional[Sequence[tuple[bytes, bytes]]] = None,
) -> Path:
    """Write a Sony Wave64 (.w64) file with 24-byte inclusive headers & 8-byte alignment."""
    out_path = Path(path)
    use_ext = (
        extensible
        if extensible is not None
        else (audio.bps not in (8, 16) or audio.channels > 2 or channel_mask is not None)
    )
    chunks: list[bytes] = []
    for guid, payload in (foreign_before_fmt or ()):
        chunks.append(_build_w64_chunk(guid, payload))
    chunks.append(
        _build_w64_chunk(
            W64_FMT_GUID,
            _build_wav_fmt_payload(audio, extensible=use_ext, channel_mask=channel_mask),
        )
    )
    for guid, payload in (foreign_between or ()):
        chunks.append(_build_w64_chunk(guid, payload))
    chunks.append(_build_w64_chunk(W64_DATA_GUID, _wav_pack_pcm(audio)))
    for guid, payload in (foreign_after_data or ()):
        chunks.append(_build_w64_chunk(guid, payload))

    body = b"".join(chunks)
    total_size = 40 + len(body)
    header = W64_RIFF_GUID + struct.pack("<Q", total_size) + W64_WAVE_GUID
    out_path.write_bytes(header + body)
    return out_path


def read_w64(path: Path | str) -> PcmAudio:
    """Read a Sony Wave64 (.w64) file into canonical PcmAudio."""
    raw = Path(path).read_bytes()
    if len(raw) < 40 or raw[0:16] != W64_RIFF_GUID or raw[24:40] != W64_WAVE_GUID:
        raise ValueError(f"Not a valid Wave64 file: {path}")
    total_size = struct.unpack_from("<Q", raw, 16)[0]
    end_limit = min(len(raw), total_size)
    pos = 40
    fmt_info = None
    data_bytes: Optional[bytes] = None
    while pos + 24 <= end_limit:
        guid = raw[pos : pos + 16]
        chunk_size = struct.unpack_from("<Q", raw, pos + 16)[0]
        if chunk_size < 24:
            raise ValueError(f"Invalid Wave64 chunk size {chunk_size} at offset {pos}")
        payload_len = chunk_size - 24
        payload = raw[pos + 24 : pos + 24 + payload_len]
        aligned = (chunk_size + 7) & ~7
        pos += aligned
        if guid == W64_FMT_GUID:
            fmt_info = _parse_wav_fmt_payload(payload)
        elif guid == W64_DATA_GUID:
            data_bytes = payload
    if fmt_info is None or data_bytes is None:
        raise ValueError(f"Wave64 file missing fmt or data chunk: {path}")
    channels, sample_rate, container_bits, valid_bps, _ext, _mask = fmt_info
    return unpack_pcm_samples(
        data_bytes,
        sample_rate=sample_rate,
        bps=valid_bps,
        channels=channels,
        endian="little",
        signed=(container_bits > 8),
        left_justified=True,
    )


# ---------------------------------------------------------------------------
# AIFF & AIFF-C (80-bit IEEE 754 SANE Extended Float)
# ---------------------------------------------------------------------------


def encode_sane80(sample_rate: int) -> bytes:
    """Encode a positive integer sample rate as 10-byte big-endian IEEE 754 SANE extended float."""
    if sample_rate <= 0:
        raise ValueError(f"sample_rate must be > 0, got {sample_rate}")
    bit_len = sample_rate.bit_length()
    exponent = 0x3FFF + (bit_len - 1)
    if bit_len <= 64:
        mantissa = sample_rate << (64 - bit_len)
    else:
        mantissa = sample_rate >> (bit_len - 64)
    return struct.pack(">HQ", exponent, mantissa)


def decode_sane80(data: bytes) -> int:
    """Decode a 10-byte big-endian IEEE 754 SANE extended float into an integer sample rate."""
    if len(data) != 10:
        raise ValueError(f"SANE extended float must be 10 bytes, got {len(data)}")
    exp_raw, mantissa = struct.unpack(">HQ", data)
    if exp_raw == 0 and mantissa == 0:
        return 0
    sign = -1 if (exp_raw & 0x8000) else 1
    exp = (exp_raw & 0x7FFF) - 0x3FFF
    if exp >= 63:
        val = mantissa << (exp - 63)
    elif exp >= 0:
        shift = 63 - exp
        val = (mantissa + (1 << (shift - 1))) >> shift
    else:
        val = 0
    return sign * val


def _build_iff_chunk(fourcc: bytes, payload: bytes) -> bytes:
    if len(fourcc) != 4:
        raise ValueError(f"IFF chunk fourcc must be 4 bytes, got {fourcc!r}")
    pad = b"\x00" if (len(payload) & 1) else b""
    return fourcc + struct.pack(">I", len(payload)) + payload + pad


def write_aiff(
    path: Path | str,
    audio: PcmAudio,
    *,
    foreign_before_comm: Optional[Sequence[tuple[bytes, bytes]]] = None,
    foreign_between: Optional[Sequence[tuple[bytes, bytes]]] = None,
    foreign_after_ssnd: Optional[Sequence[tuple[bytes, bytes]]] = None,
    ssnd_offset: int = 0,
) -> Path:
    """Write a standard FORM/AIFF file (big-endian signed left-justified PCM)."""
    out_path = Path(path)
    chunks: list[bytes] = []
    for fourcc, payload in (foreign_before_comm or ()):
        chunks.append(_build_iff_chunk(fourcc, payload))
    comm_payload = (
        struct.pack(">HIH", audio.channels, audio.num_samples, audio.bps)
        + encode_sane80(audio.sample_rate)
    )
    chunks.append(_build_iff_chunk(b"COMM", comm_payload))
    for fourcc, payload in (foreign_between or ()):
        chunks.append(_build_iff_chunk(fourcc, payload))
    pcm = pack_pcm_samples(audio, endian="big", signed=True, left_justify=True)
    ssnd_payload = struct.pack(">II", ssnd_offset, 0) + (b"\x00" * ssnd_offset) + pcm
    chunks.append(_build_iff_chunk(b"SSND", ssnd_payload))
    for fourcc, payload in (foreign_after_ssnd or ()):
        chunks.append(_build_iff_chunk(fourcc, payload))

    body = b"AIFF" + b"".join(chunks)
    out_path.write_bytes(b"FORM" + struct.pack(">I", len(body)) + body)
    return out_path


def write_aifc(
    path: Path | str,
    audio: PcmAudio,
    *,
    compression: bytes = b"NONE",
    compression_name: bytes = b"",
    include_fver: bool = False,
    foreign_before_comm: Optional[Sequence[tuple[bytes, bytes]]] = None,
    foreign_between: Optional[Sequence[tuple[bytes, bytes]]] = None,
    foreign_after_ssnd: Optional[Sequence[tuple[bytes, bytes]]] = None,
    ssnd_offset: int = 0,
) -> Path:
    """Write a FORM/AIFC file with compression b'NONE' (BE signed) or b'sowt' (LE signed)."""
    if compression not in (b"NONE", b"sowt"):
        raise ValueError(f"Unsupported AIFC compression: {compression!r}")
    if len(compression_name) > 255:
        raise ValueError("AIFC Pascal compression_name must be <= 255 bytes")

    out_path = Path(path)
    chunks: list[bytes] = []
    if include_fver:
        chunks.append(_build_iff_chunk(b"FVER", struct.pack(">I", AIFC_FVER_TIMESTAMP)))
    for fourcc, payload in (foreign_before_comm or ()):
        chunks.append(_build_iff_chunk(fourcc, payload))

    pstr = bytes([len(compression_name)]) + compression_name
    if len(pstr) & 1:
        pstr += b"\x00"
    comm_payload = (
        struct.pack(">HIH", audio.channels, audio.num_samples, audio.bps)
        + encode_sane80(audio.sample_rate)
        + compression
        + pstr
    )
    chunks.append(_build_iff_chunk(b"COMM", comm_payload))
    for fourcc, payload in (foreign_between or ()):
        chunks.append(_build_iff_chunk(fourcc, payload))

    endian = "big" if compression == b"NONE" else "little"
    pcm = pack_pcm_samples(audio, endian=endian, signed=True, left_justify=True)
    ssnd_payload = struct.pack(">II", ssnd_offset, 0) + (b"\x00" * ssnd_offset) + pcm
    chunks.append(_build_iff_chunk(b"SSND", ssnd_payload))
    for fourcc, payload in (foreign_after_ssnd or ()):
        chunks.append(_build_iff_chunk(fourcc, payload))

    body = b"AIFC" + b"".join(chunks)
    out_path.write_bytes(b"FORM" + struct.pack(">I", len(body)) + body)
    return out_path


def _read_aiff_or_aifc(path: Path | str, expected_form: Optional[bytes]) -> PcmAudio:
    raw = Path(path).read_bytes()
    if len(raw) < 12 or raw[0:4] != b"FORM":
        raise ValueError(f"Not a valid FORM/AIFF(C) file: {path}")
    form_type = raw[8:12]
    if expected_form is not None and form_type != expected_form:
        raise ValueError(f"Expected FORM type {expected_form!r}, got {form_type!r}: {path}")
    if form_type not in (b"AIFF", b"AIFC"):
        raise ValueError(f"Unsupported FORM type {form_type!r}: {path}")
    form_size = struct.unpack_from(">I", raw, 4)[0]
    end_limit = min(len(raw), 8 + form_size)
    pos = 12
    channels: Optional[int] = None
    num_frames: Optional[int] = None
    bps: Optional[int] = None
    sample_rate: Optional[int] = None
    endian = "big"
    pcm_bytes: Optional[bytes] = None

    while pos + 8 <= end_limit:
        fourcc = raw[pos : pos + 4]
        chunk_size = struct.unpack_from(">I", raw, pos + 4)[0]
        payload = raw[pos + 8 : pos + 8 + chunk_size]
        pos += 8 + chunk_size + (chunk_size & 1)
        if fourcc == b"COMM":
            if len(payload) < 18:
                raise ValueError(f"AIFF COMM chunk too short: {len(payload)}")
            channels, num_frames, bps = struct.unpack_from(">HIH", payload, 0)
            sample_rate = decode_sane80(payload[8:18])
            if form_type == b"AIFC":
                if len(payload) < 22:
                    raise ValueError(f"AIFC COMM chunk missing compression type: {len(payload)}")
                comp = payload[18:22]
                if comp == b"NONE":
                    endian = "big"
                elif comp == b"sowt":
                    endian = "little"
                else:
                    raise ValueError(f"Unsupported AIFC compression type: {comp!r}")
        elif fourcc == b"SSND":
            if len(payload) < 8:
                raise ValueError(f"AIFF SSND chunk too short: {len(payload)}")
            offset, _block_size = struct.unpack_from(">II", payload, 0)
            pcm_bytes = payload[8 + offset :]

    if channels is None or num_frames is None or bps is None or sample_rate is None:
        raise ValueError(f"AIFF/AIFC missing COMM chunk: {path}")
    if pcm_bytes is None:
        if num_frames == 0:
            pcm_bytes = b""
        else:
            raise ValueError(f"AIFF/AIFC missing SSND chunk: {path}")
    expected_pcm_len = num_frames * channels * ((bps + 7) // 8)
    pcm_bytes = pcm_bytes[:expected_pcm_len]
    return unpack_pcm_samples(
        pcm_bytes,
        sample_rate=sample_rate,
        bps=bps,
        channels=channels,
        endian=endian,
        signed=True,
        left_justified=True,
    )


def read_aiff(path: Path | str) -> PcmAudio:
    """Read a FORM/AIFF file into canonical PcmAudio."""
    return _read_aiff_or_aifc(path, b"AIFF")


def read_aifc(path: Path | str) -> PcmAudio:
    """Read a FORM/AIFC file into canonical PcmAudio."""
    return _read_aiff_or_aifc(path, b"AIFC")


# ---------------------------------------------------------------------------
# RAW PCM
# ---------------------------------------------------------------------------


def write_raw(
    path: Path | str,
    audio: PcmAudio,
    *,
    endian: str = "little",
    signed: bool = True,
) -> Path:
    """Write headerless RAW PCM (bps must be 8, 16, 24, or 32)."""
    if audio.bps not in (8, 16, 24, 32):
        raise ValueError(f"RAW PCM requires bps in {{8, 16, 24, 32}}, got {audio.bps}")
    out_path = Path(path)
    out_path.write_bytes(
        pack_pcm_samples(audio, endian=endian, signed=signed, left_justify=False)
    )
    return out_path


def read_raw(
    path: Path | str,
    *,
    sample_rate: int,
    bps: int,
    channels: int,
    endian: str = "little",
    signed: bool = True,
) -> PcmAudio:
    """Read headerless RAW PCM into canonical PcmAudio."""
    if bps not in (8, 16, 24, 32):
        raise ValueError(f"RAW PCM requires bps in {{8, 16, 24, 32}}, got {bps}")
    return unpack_pcm_samples(
        Path(path).read_bytes(),
        sample_rate=sample_rate,
        bps=bps,
        channels=channels,
        endian=endian,
        signed=signed,
        left_justified=False,
    )


# ---------------------------------------------------------------------------
# Metadata Fixtures (CUE, PNG, JPEG, GIF, Vorbis Comment)
# ---------------------------------------------------------------------------


def _samples_to_mmssff(samples: int) -> str:
    """Convert a 44.1 kHz CD-DA sample offset (multiple of 588) to MM:SS:FF."""
    frames = samples // 588
    ff = frames % 75
    total_sec = frames // 75
    ss = total_sec % 60
    mm = total_sec // 60
    return f"{mm:02d}:{ss:02d}:{ff:02d}"


def gen_cuesheet(
    num_tracks: int = 2,
    *,
    cdda: bool = True,
    track_len_samples: int = 44100,
    sample_rate: int = 44100,
    catalog: str = "1234567890123",
    filename: str = "audio.wav",
) -> str:
    """Generate a valid CD-DA or non-CD-DA CUE sheet string."""
    if num_tracks < 1 or num_tracks > 99:
        raise ValueError(f"num_tracks must be 1..99, got {num_tracks}")
    if track_len_samples <= 0:
        raise ValueError(f"track_len_samples must be > 0, got {track_len_samples}")
    if cdda and (sample_rate != 44100 or (track_len_samples % 588) != 0):
        raise ValueError(
            "CD-DA cuesheet requires sample_rate=44100 and track_len_samples % 588 == 0"
        )
    lines: list[str] = []
    if catalog:
        lines.append(f"CATALOG {catalog}")
    lines.append(f'FILE "{filename}" WAVE')
    for trk in range(1, num_tracks + 1):
        lines.append(f"  TRACK {trk:02d} AUDIO")
        if cdda and trk == 1:
            lines.append("    ISRC USRC17607839")
        offset = (trk - 1) * track_len_samples
        if cdda:
            # Emit 1-frame pre-gap INDEX 00 only when track_len_samples >= 2 * 588,
            # ensuring INDEX 00 (offset - 588) is strictly greater than the previous
            # track's INDEX 01 ((trk - 2) * track_len_samples).
            if trk > 1 and track_len_samples >= 1176:
                lines.append(f"    INDEX 00 {_samples_to_mmssff(offset - 588)}")
            lines.append(f"    INDEX 01 {_samples_to_mmssff(offset)}")
        else:
            lines.append(f"    INDEX 01 {offset}")
    return "\n".join(lines) + "\n"


def gen_invalid_cuesheet(kind: str = "bad_track_order") -> str:
    """Generate deterministic malformed CUE sheet fixtures rejected by FLAC/metaflac.

    Supported kinds:
      - "bad_track_order": track numbers decrease (02 followed by 01)
      - "bad_index": index offsets decrease within a track
      - "empty": empty file with no tracks
      - "missing_index": track declared without any INDEX entry
      - "index_before_track": INDEX directive appearing before any TRACK
    """
    if kind == "bad_track_order":
        return (
            'FILE "audio.wav" WAVE\n'
            "  TRACK 02 AUDIO\n"
            "    INDEX 01 00:00:00\n"
            "  TRACK 01 AUDIO\n"
            "    INDEX 01 00:01:00\n"
        )
    if kind == "bad_index":
        return (
            'FILE "audio.wav" WAVE\n'
            "  TRACK 01 AUDIO\n"
            "    INDEX 01 00:02:00\n"
            "    INDEX 02 00:01:00\n"
        )
    if kind == "empty":
        return "\n"
    if kind == "missing_index":
        return 'FILE "audio.wav" WAVE\n  TRACK 01 AUDIO\n'
    if kind == "index_before_track":
        return 'FILE "audio.wav" WAVE\n  INDEX 01 00:00:00\n'
    raise ValueError(f"Unknown invalid cuesheet kind: {kind!r}")


def _png_chunk(tag: bytes, data: bytes) -> bytes:
    crc = zlib.crc32(tag + data) & 0xFFFFFFFF
    return struct.pack(">I", len(data)) + tag + data + struct.pack(">I", crc)


def gen_png(
    width: int = 32,
    height: int = 32,
    *,
    indexed: bool = False,
    rgb: tuple[int, int, int] = (0x22, 0x88, 0xCC),
) -> bytes:
    """Generate a minimal valid PNG image (24-bit RGB or 8-bit indexed palette)."""
    if width <= 0 or height <= 0:
        raise ValueError("PNG width and height must be > 0")
    sig = b"\x89PNG\r\n\x1a\n"
    if indexed:
        ihdr = _png_chunk(
            b"IHDR", struct.pack(">IIBBBBB", width, height, 8, 3, 0, 0, 0)
        )
        plte = _png_chunk(b"PLTE", bytes(rgb) + b"\x00\x00\x00\xff\xff\xff")
        raw_scanlines = b"".join(b"\x00" + (b"\x00" * width) for _ in range(height))
        idat = _png_chunk(b"IDAT", zlib.compress(raw_scanlines))
        iend = _png_chunk(b"IEND", b"")
        return sig + ihdr + plte + idat + iend
    ihdr = _png_chunk(b"IHDR", struct.pack(">IIBBBBB", width, height, 8, 2, 0, 0, 0))
    px = bytes(rgb)
    raw_scanlines = b"".join(b"\x00" + (px * width) for _ in range(height))
    idat = _png_chunk(b"IDAT", zlib.compress(raw_scanlines))
    iend = _png_chunk(b"IEND", b"")
    return sig + ihdr + idat + iend


def gen_jpeg(width: int = 16, height: int = 16) -> bytes:
    """Generate a minimal valid baseline JFIF/SOF0 JPEG recognized by grabbag."""
    if not (1 <= width <= 65535 and 1 <= height <= 65535):
        raise ValueError("JPEG dimensions must be 1..65535")
    soi = b"\xff\xd8"
    app0 = b"\xff\xe0\x00\x10JFIF\x00\x01\x01\x00\x00\x01\x00\x01\x00\x00"
    sof0 = (
        b"\xff\xc0"
        + struct.pack(">HBHHB", 17, 8, height, width, 3)
        + b"\x01\x11\x00\x02\x11\x01\x03\x11\x01"
    )
    sos_eoi = b"\xff\xda\x00\x0c\x03\x01\x00\x02\x11\x03\x11\x00\x3f\x00\x00\xff\xd9"
    return soi + app0 + sof0 + sos_eoi


def gen_gif(width: int = 16, height: int = 16) -> bytes:
    """Generate a minimal valid GIF89a (>= 35 bytes) recognized by grabbag."""
    if not (1 <= width <= 65535 and 1 <= height <= 65535):
        raise ValueError("GIF dimensions must be 1..65535")
    # Header (6B) + Logical Screen Descriptor (7B): GCTF=1, color res=0, sort=0, size=0 (2 colors)
    header = b"GIF89a" + struct.pack("<HHBBB", width, height, 0x80, 0, 0)
    # Global color table: 2 entries * 3 bytes = 6 bytes
    gct = b"\x00\x00\x00\xff\xff\xff"
    # Image descriptor (10B) for a 1x1 region inside logical screen
    img_desc = b"\x2c" + struct.pack("<HHHHB", 0, 0, 1, 1, 0x00)
    # Minimal LZW image data (min code size = 2, clear code 4, pixel 0, EOI 5 => 2 bytes)
    img_data = b"\x02\x02\x44\x01\x00"
    trailer = b"\x3b"
    return header + gct + img_desc + img_data + trailer


def gen_vorbis_comment_file(
    tags: Sequence[tuple[str, str]],
    *,
    newline: str = "\n",
    trailing_newline: bool = True,
) -> bytes:
    """Encode a list of (FIELD, VALUE) Vorbis comments as UTF-8 bytes."""
    if newline not in ("\n", "\r\n"):
        raise ValueError(f"newline must be '\\n' or '\\r\\n', got {newline!r}")
    lines = [f"{k}={v}" for k, v in tags]
    text = newline.join(lines)
    if trailing_newline and lines:
        text += newline
    return text.encode("utf-8")

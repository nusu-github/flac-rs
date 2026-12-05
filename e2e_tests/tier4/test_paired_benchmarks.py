"""Tier 4: Paired C-oracle vs Target performance benchmarks (CD 16-bit/44.1kHz 30s
& Hi-Res 24-bit/96kHz 15s) across -0, -5, -8, -8 -j 2, and -d decode.

Follows Option R1 §4 & §7.1 numerical/benchmark hygiene:
- Deterministic multi-megabyte representative audio payloads (<0.25s generation).
- 1 warmup run per binary + 7 ABBA alternating paired iterations timed with
  time.perf_counter(), using median of per-iteration paired ratios (oracle / target)
  with 1 automatic 9-iter confirmation re-measurement in `--mode rust` for borderline
  VM jitter in [0.88, 0.95).
- Lossless correctness verification (STREAMINFO MD5 + C oracle cross-decode parity)
  plus compression anti-cheat size checks (strictly < raw PCM and <= 1.02x oracle).
- Reports structured table + JSON summary to stdout and saves `paired_benchmarks.json`
  inside `ctx.tmp_dir`.
- Enforces `ratio >= 0.95` in `--mode rust` and sanity bounds in `--mode c-oracle`.

Pure Python 3.12 stdlib + `lib` only; strictly opaque-box CLI testing.
"""

from __future__ import annotations

import hashlib
import json
import math
import statistics
import struct
import time
from pathlib import Path
from typing import Any

from lib import (
    KSDATAFORMAT_SUBTYPE_PCM,
    TestContext,
    assert_cmd_ok,
    parse_streaminfo,
    run_cmd,
    test_case,
)

WARMUP_RUNS = 1
PAIRED_ITERS = 7
CONFIRM_ITERS = 9
BORDERLINE_LOW = 0.88
RUST_RATIO_GATE = 0.95


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while chunk := fh.read(65536):
            h.update(chunk)
    return h.hexdigest()


def _generate_cd_wav_fast(path: Path, duration_s: int = 30) -> tuple[int, str]:
    """Generate deterministic 16-bit 44.1 kHz stereo WAV (~5.29 MB PCM) in <0.25s.

    Returns (pcm_byte_len, canonical_flac_md5_hex).
    """
    sr = 44100
    channels = 2
    total_frames = sr * duration_s  # 1,323,000 frames = 5,292,000 B

    # Build a rich 32,768-frame deterministic master bank (multi-harmonic + xorshift noise)
    bank_frames = 32768
    bank = bytearray(bank_frames * 4)
    pack_into = struct.Struct("<hh").pack_into
    sin = math.sin
    two_pi = 2.0 * math.pi
    f1 = two_pi * 220.0 / sr
    f2 = two_pi * 554.37 / sr
    f3 = two_pi * 1318.51 / sr
    f4 = two_pi * 3520.0 / sr
    state = 0x12345678

    pos = 0
    for i in range(bank_frames):
        # Xorshift32 PRNG for non-trivial residual entropy
        state ^= (state << 13) & 0xFFFFFFFF
        state ^= (state >> 17)
        state ^= (state << 5) & 0xFFFFFFFF
        n_l = ((state & 0xFFFF) - 32768) >> 5
        n_r = (((state >> 16) & 0xFFFF) - 32768) >> 5

        env = 0.55 + 0.35 * sin(two_pi * 0.75 * i / sr)
        base_l = (
            0.45 * sin(f1 * i)
            + 0.30 * sin(f2 * i + 0.4)
            + 0.15 * sin(f3 * i + 1.1)
            + 0.10 * sin(f4 * i)
        )
        base_r = (
            0.40 * sin(f1 * i + 0.7)
            + 0.32 * sin(f2 * i + 1.3)
            + 0.18 * sin(f3 * i + 2.2)
            + 0.10 * sin(f4 * i + 0.5)
        )
        sl = max(-32768, min(32767, int(base_l * env * 26000.0) + n_l))
        sr_s = max(-32768, min(32767, int(base_r * env * 26000.0) + n_r))
        pack_into(bank, pos, sl, sr_s)
        pos += 4

    bank_bytes = bytes(bank)
    # Assemble 30s PCM using prime-strided windows so consecutive FLAC frames vary naturally
    chunk_frames = 4096
    chunk_bytes = chunk_frames * 4
    pcm_size = total_frames * 4
    md5 = hashlib.md5()

    riff_size = 36 + pcm_size
    header = struct.pack(
        "<4sI4s4sIHHIIHH4sI",
        b"RIFF", riff_size, b"WAVE",
        b"fmt ", 16, 1, channels, sr, sr * 4, 4, 16,
        b"data", pcm_size,
    )

    written_frames = 0
    step_idx = 0
    with path.open("wb") as fh:
        fh.write(header)
        while written_frames < total_frames:
            take_frames = min(chunk_frames, total_frames - written_frames)
            start_frame = (step_idx * 4871) % (bank_frames - chunk_frames)
            byte_off = start_frame * 4
            seg = bank_bytes[byte_off:byte_off + take_frames * 4]
            fh.write(seg)
            md5.update(seg)
            written_frames += take_frames
            step_idx += 1

    return pcm_size, md5.hexdigest()


def _generate_hires_wav_fast(path: Path, duration_s: int = 15) -> tuple[int, str]:
    """Generate deterministic 24-bit 96 kHz stereo Extensible WAV (~8.64 MB PCM) in <0.25s.

    Returns (pcm_byte_len, canonical_flac_md5_hex).
    """
    sr = 96000
    channels = 2
    total_frames = sr * duration_s  # 1,440,000 frames = 8,640,000 B

    bank_frames = 32768
    bank = bytearray(bank_frames * 6)
    sin = math.sin
    two_pi = 2.0 * math.pi
    f1 = two_pi * 261.63 / sr
    f2 = two_pi * 659.25 / sr
    f3 = two_pi * 2093.0 / sr
    f4 = two_pi * 7040.0 / sr
    state = 0x9E3779B9

    pos = 0
    for i in range(bank_frames):
        state ^= (state << 13) & 0xFFFFFFFF
        state ^= (state >> 17)
        state ^= (state << 5) & 0xFFFFFFFF
        n_l = ((state & 0xFFFF) - 32768) << 2
        n_r = (((state >> 16) & 0xFFFF) - 32768) << 2

        env = 0.50 + 0.40 * sin(two_pi * 1.1 * i / sr)
        base_l = 0.45 * sin(f1 * i) + 0.30 * sin(f2 * i + 0.5) + 0.15 * sin(f3 * i) + 0.10 * sin(f4 * i)
        base_r = 0.42 * sin(f1 * i + 0.9) + 0.28 * sin(f2 * i + 1.4) + 0.20 * sin(f3 * i + 0.6) + 0.10 * sin(f4 * i + 1.2)
        sl = max(-8388608, min(8388607, int(base_l * env * 6500000.0) + n_l))
        sr_s = max(-8388608, min(8388607, int(base_r * env * 6500000.0) + n_r))

        bank[pos] = sl & 0xFF
        bank[pos + 1] = (sl >> 8) & 0xFF
        bank[pos + 2] = (sl >> 16) & 0xFF
        bank[pos + 3] = sr_s & 0xFF
        bank[pos + 4] = (sr_s >> 8) & 0xFF
        bank[pos + 5] = (sr_s >> 16) & 0xFF
        pos += 6

    bank_bytes = bytes(bank)
    chunk_frames = 4096
    pcm_size = total_frames * 6
    md5 = hashlib.md5()

    # 68-byte WAVE_FORMAT_EXTENSIBLE header (avoids legacy 24-bit WAV warning)
    fmt_size = 40
    riff_size = 4 + (8 + fmt_size) + (8 + pcm_size)
    header = bytearray(68)
    struct.pack_into("<4sI4s", header, 0, b"RIFF", riff_size, b"WAVE")
    struct.pack_into(
        "<4sIHHIIHHHHI",
        header,
        12,
        b"fmt ",
        fmt_size,
        0xFFFE,  # WAVE_FORMAT_EXTENSIBLE
        channels,
        sr,
        sr * 6,
        6,
        24,
        22,
        24,
        0x0003,  # FL | FR
    )
    header[44:60] = KSDATAFORMAT_SUBTYPE_PCM
    struct.pack_into("<4sI", header, 60, b"data", pcm_size)

    written_frames = 0
    step_idx = 0
    with path.open("wb") as fh:
        fh.write(header)
        while written_frames < total_frames:
            take_frames = min(chunk_frames, total_frames - written_frames)
            start_frame = (step_idx * 5113) % (bank_frames - chunk_frames)
            byte_off = start_frame * 6
            seg = bank_bytes[byte_off:byte_off + take_frames * 6]
            fh.write(seg)
            md5.update(seg)
            written_frames += take_frames
            step_idx += 1

    return pcm_size, md5.hexdigest()


def _run_interleaved_pair(
    oracle_cmd: list[str | Path],
    target_cmd: list[str | Path],
    cwd: Path,
    label: str,
    *,
    iters: int = PAIRED_ITERS,
    warmup: int = WARMUP_RUNS,
) -> tuple[list[float], list[float]]:
    """Run warmup + ABBA alternating paired iterations timed with time.perf_counter()."""
    for _ in range(warmup):
        assert_cmd_ok(run_cmd(oracle_cmd, cwd=cwd, timeout=120.0), f"Oracle warmup failed ({label})")
        assert_cmd_ok(run_cmd(target_cmd, cwd=cwd, timeout=120.0), f"Target warmup failed ({label})")

    oracle_times: list[float] = []
    target_times: list[float] = []
    for it in range(iters):
        if it % 2 == 0:
            t0 = time.perf_counter()
            ro = run_cmd(oracle_cmd, cwd=cwd, timeout=120.0)
            t1 = time.perf_counter()
            assert_cmd_ok(ro, f"Oracle iter {it} failed ({label})")

            t2 = time.perf_counter()
            rt = run_cmd(target_cmd, cwd=cwd, timeout=120.0)
            t3 = time.perf_counter()
            assert_cmd_ok(rt, f"Target iter {it} failed ({label})")

            oracle_times.append(t1 - t0)
            target_times.append(t3 - t2)
        else:
            t0 = time.perf_counter()
            rt = run_cmd(target_cmd, cwd=cwd, timeout=120.0)
            t1 = time.perf_counter()
            assert_cmd_ok(rt, f"Target iter {it} failed ({label})")

            t2 = time.perf_counter()
            ro = run_cmd(oracle_cmd, cwd=cwd, timeout=120.0)
            t3 = time.perf_counter()
            assert_cmd_ok(ro, f"Oracle iter {it} failed ({label})")

            target_times.append(t1 - t0)
            oracle_times.append(t3 - t2)

    return oracle_times, target_times


def _measure_paired_workload(
    ctx: TestContext,
    oracle_cmd: list[str | Path],
    target_cmd: list[str | Path],
    cwd: Path,
    label: str,
) -> tuple[list[float], list[float], float, bool]:
    """Run ABBA paired timing and compute median per-iteration ratio (oracle / target).

    In `--mode rust`, if the initial 7-iteration ratio lands in the narrow VM-jitter
    borderline band [0.88, 0.95), performs 1 automatic 9-iteration confirmation re-run.
    """
    o_times, t_times = _run_interleaved_pair(oracle_cmd, target_cmd, cwd, label, iters=PAIRED_ITERS)
    ratio = statistics.median(o / t for o, t in zip(o_times, t_times))
    confirmed = False

    if ctx.is_rust_mode and BORDERLINE_LOW <= ratio < RUST_RATIO_GATE:
        o_times, t_times = _run_interleaved_pair(
            oracle_cmd,
            target_cmd,
            cwd,
            f"{label} [confirm]",
            iters=CONFIRM_ITERS,
            warmup=1,
        )
        ratio = statistics.median(o / t for o, t in zip(o_times, t_times))
        confirmed = True

    return o_times, t_times, ratio, confirmed


def _benchmark_payload(
    ctx: TestContext,
    work: Path,
    payload_name: str,
    in_wav: Path,
    pcm_bytes: int,
    orig_md5: str,
    duration_s: float,
) -> list[dict[str, Any]]:
    """Benchmark -0, -5, -8, -8 -j 2 encode and -d decode (from -5) on one payload."""
    records: list[dict[str, Any]] = []
    mb = pcm_bytes / (1024.0 * 1024.0)

    encode_cases = [
        ("encode_-0", ["-0", "-f", "-s"]),
        ("encode_-5", ["-5", "-f", "-s"]),
        ("encode_-8", ["-8", "-f", "-s"]),
        ("encode_-8_j2", ["-8", "-j", "2", "-f", "-s"]),
    ]

    oracle_m5_flac = work / f"{payload_name}_oracle_encode_-5.flac"

    for op_name, flags in encode_cases:
        label = f"{payload_name}/{op_name}"
        o_flac = work / f"{payload_name}_oracle_{op_name}.flac"
        t_flac = work / f"{payload_name}_target_{op_name}.flac"

        o_cmd: list[str | Path] = [ctx.oracle_flac, *flags, "-o", o_flac, in_wav]
        t_cmd: list[str | Path] = [ctx.target_flac, *flags, "-o", t_flac, in_wav]
        o_times, t_times, ratio, confirmed = _measure_paired_workload(ctx, o_cmd, t_cmd, work, label)

        # Lossless correctness verification: target STREAMINFO MD5 + C oracle -t verify
        si_t = parse_streaminfo(t_flac)
        assert si_t.md5sum == orig_md5, (
            f"Benchmark correctness failure ({label}): target MD5 {si_t.md5sum} != orig {orig_md5}"
        )
        assert_cmd_ok(
            ctx.run_oracle_flac(["-t", "-s", t_flac], cwd=work, timeout=120.0),
            f"Benchmark correctness failure ({label}): C oracle -t rejected target FLAC",
        )

        # Compression anti-cheat verification: strictly smaller than raw PCM and within 2% of oracle
        t_size = t_flac.stat().st_size
        o_size = o_flac.stat().st_size
        assert t_size < pcm_bytes, (
            f"Benchmark anti-cheat failure ({label}): target FLAC ({t_size} B) is not smaller "
            f"than raw PCM ({pcm_bytes} B)"
        )
        max_allowed_size = int(o_size * 1.02)
        assert t_size <= max_allowed_size, (
            f"Benchmark anti-cheat failure ({label}): target FLAC ({t_size} B) exceeds "
            f"1.02x oracle size ({o_size} B; max allowed {max_allowed_size} B)"
        )

        o_med = statistics.median(o_times)
        t_med = statistics.median(t_times)
        o_mbps = mb / o_med
        t_mbps = mb / t_med
        rt_x = duration_s / t_med

        records.append({
            "workload": label,
            "pcm_bytes": pcm_bytes,
            "duration_s": duration_s,
            "oracle_median_s": round(o_med, 6),
            "target_median_s": round(t_med, 6),
            "oracle_mbps": round(o_mbps, 2),
            "target_mbps": round(t_mbps, 2),
            "target_realtime_x": round(rt_x, 2),
            "ratio": round(ratio, 4),
            "confirmed_rerun": confirmed,
            "target_flac_bytes": t_size,
            "oracle_flac_bytes": o_size,
        })

        # Remove non--5 flacs once verified to conserve disk space
        if op_name != "encode_-5":
            o_flac.unlink(missing_ok=True)
            t_flac.unlink(missing_ok=True)

    # Decode benchmark from oracle -5 .flac -> WAV
    dec_label = f"{payload_name}/decode_-d"
    o_dec_wav = work / f"{payload_name}_oracle_dec.wav"
    t_dec_wav = work / f"{payload_name}_target_dec.wav"
    o_dec_cmd: list[str | Path] = [ctx.oracle_flac, "-d", "-f", "-s", "-o", o_dec_wav, oracle_m5_flac]
    t_dec_cmd: list[str | Path] = [ctx.target_flac, "-d", "-f", "-s", "-o", t_dec_wav, oracle_m5_flac]
    o_times, t_times, ratio, confirmed = _measure_paired_workload(ctx, o_dec_cmd, t_dec_cmd, work, dec_label)

    # Lossless correctness verification: target decoded WAV matches oracle decoded WAV byte-for-byte
    assert _sha256_file(t_dec_wav) == _sha256_file(o_dec_wav), (
        f"Benchmark decode correctness failure ({dec_label}): target WAV differs from oracle WAV"
    )

    o_med = statistics.median(o_times)
    t_med = statistics.median(t_times)
    records.append({
        "workload": dec_label,
        "pcm_bytes": pcm_bytes,
        "duration_s": duration_s,
        "oracle_median_s": round(o_med, 6),
        "target_median_s": round(t_med, 6),
        "oracle_mbps": round(mb / o_med, 2),
        "target_mbps": round(mb / t_med, 2),
        "target_realtime_x": round(duration_s / t_med, 2),
        "ratio": round(ratio, 4),
        "confirmed_rerun": confirmed,
    })

    # Clean up large temporary files
    o_dec_wav.unlink(missing_ok=True)
    t_dec_wav.unlink(missing_ok=True)
    oracle_m5_flac.unlink(missing_ok=True)
    (work / f"{payload_name}_target_encode_-5.flac").unlink(missing_ok=True)

    return records


@test_case(tier=4, feature="F40", name="paired_benchmarks_cd_and_hires_encode_decode")
def test_paired_benchmarks_cd_and_hires(ctx: TestContext) -> None:
    """Paired interleaved benchmarks across CD (16b/44.1kHz 30s) & Hi-Res (24b/96kHz 15s)."""
    work = ctx.mktemp_dir("paired_bench_")

    cd_wav = work / "cd_30s.wav"
    t_gen0 = time.perf_counter()
    cd_pcm_bytes, cd_md5 = _generate_cd_wav_fast(cd_wav, duration_s=30)
    cd_gen_s = time.perf_counter() - t_gen0

    hires_wav = work / "hires_15s.wav"
    t_gen1 = time.perf_counter()
    hires_pcm_bytes, hires_md5 = _generate_hires_wav_fast(hires_wav, duration_s=15)
    hires_gen_s = time.perf_counter() - t_gen1

    all_records: list[dict[str, Any]] = []
    all_records.extend(
        _benchmark_payload(ctx, work, "cd_16b_44k1_30s", cd_wav, cd_pcm_bytes, cd_md5, 30.0)
    )
    cd_wav.unlink(missing_ok=True)

    all_records.extend(
        _benchmark_payload(ctx, work, "hires_24b_96k_15s", hires_wav, hires_pcm_bytes, hires_md5, 15.0)
    )
    hires_wav.unlink(missing_ok=True)

    summary = {
        "mode": ctx.mode,
        "warmup_runs": WARMUP_RUNS,
        "paired_iters": PAIRED_ITERS,
        "generation_s": {"cd_30s": round(cd_gen_s, 4), "hires_15s": round(hires_gen_s, 4)},
        "results": all_records,
    }

    out_json = ctx.tmp_dir / "paired_benchmarks.json"
    out_json.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    # Emit structured table + JSON summary to stdout
    print("\n" + "=" * 92, flush=True)
    print(
        f"Paired Benchmarks (mode={ctx.mode}, warmup={WARMUP_RUNS}, iters={PAIRED_ITERS}, "
        f"gen={cd_gen_s:.2f}s+{hires_gen_s:.2f}s)",
        flush=True,
    )
    print("-" * 92, flush=True)
    print(
        f"{'Workload':<32} {'Oracle s':>9} {'Target s':>9} {'Or MB/s':>9} {'Tg MB/s':>9} {'RT x':>8} {'Ratio':>8}",
        flush=True,
    )
    for rec in all_records:
        print(
            f"{rec['workload']:<32} "
            f"{rec['oracle_median_s']:>9.4f} "
            f"{rec['target_median_s']:>9.4f} "
            f"{rec['oracle_mbps']:>9.2f} "
            f"{rec['target_mbps']:>9.2f} "
            f"{rec['target_realtime_x']:>7.1f}x "
            f"{rec['ratio']:>7.3f}x",
            flush=True,
        )
    print("-" * 92, flush=True)
    print("BENCHMARK_JSON=" + json.dumps(summary), flush=True)
    print("=" * 92, flush=True)

    # Enforce thresholds
    failures: list[str] = []
    for rec in all_records:
        assert math.isfinite(rec["target_mbps"]) and rec["target_mbps"] > 0.0, (
            f"Non-positive throughput on {rec['workload']}: {rec}"
        )
        assert math.isfinite(rec["oracle_mbps"]) and rec["oracle_mbps"] > 0.0, (
            f"Non-positive oracle throughput on {rec['workload']}: {rec}"
        )
        ratio = rec["ratio"]
        if ctx.is_rust_mode:
            if ratio < RUST_RATIO_GATE:
                failures.append(
                    f"{rec['workload']}: ratio={ratio:.4f} < {RUST_RATIO_GATE:.2f} "
                    f"(target={rec['target_mbps']:.2f} MB/s vs oracle={rec['oracle_mbps']:.2f} MB/s)"
                )
        else:
            # Self-paired C-vs-C baseline sanity guard
            if not (0.50 <= ratio <= 2.00):
                failures.append(
                    f"{rec['workload']}: c-oracle self-ratio={ratio:.4f} outside sanity bounds [0.50, 2.00]"
                )

    assert not failures, "Paired benchmark threshold violations:\n  " + "\n  ".join(failures)

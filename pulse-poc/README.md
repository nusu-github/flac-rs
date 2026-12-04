# FLAC Formally Verified Kernels PoC (F* / Pulse + Custard)

Experimental proof-of-concept evaluating **F* (`fstar2`, `v2026.11.29`) + Pulse + Custard (`--codegen C` / `KrmlC` / `KrmlRust`)** on core RFC 9639 FLAC decoder/encoder kernels, verified with **zero `admit` / `assume` / `magic` / `--lax`**.

## Verified Modules

| File | Description |
|---|---|
| `Flac.Spec.fst` | Pure RFC 9639 §9.2 Fixed (orders 0..4) & LPC (orders 1..32) mathematical specs, roundtrip invertibility theorems, and 64-bit dot-product overflow bounds |
| `Flac.Fixed.fst` | Pulse implementation of `fixed_restore_signal_wide` (orders 0..4, 64-bit UB-free cascaded finite-difference running sums with 1-cycle loop-carried dependency) |
| `Flac.Lpc.fst` | Pulse implementation of `lpc_restore_signal_wide` (orders 1..32, specialized balanced-tree `order=12`/`order=8` fast paths + generic loop, proved RFC 15-bit coefficient overflow-freedom) |
| `Flac.Simd.fsti` / `flac_simd.h` | Minimal abstract 8-lane `int32` AVX2 SIMD model (`vec8_i32` -> `__m256i`) |
| `Flac.LpcSimd.fst` | Pulse `lpc_compute_residual_simd` (spill-free `order=12` AVX2 loop with preloaded `q0..q11` YMMs + generic 32-sample 4x-unrolled AVX2 loop + 8-sample/scalar tail, proved bit-identical to scalar spec) |
| `Flac.BitSpec.fst` | Pure RFC 9639 §9.2.5 MSB-first bitstream, unary, ZigZag bijection (all 2^32 values including `INT32_MIN`), Rice signed block spec, and algebraic 64-bit reservoir theorems |
| `Flac.BitOps.fsti` / `flac_bitops.h` | Minimal hardware intrinsics TCB (`clz64` via `__builtin_clzll`, `load_be64` via `memcpy` + `__builtin_bswap64`) |
| `Flac.BitReader.fst` | Pulse 64-bit left-aligned register-resident reservoir BitReader (branchless unaligned 64-bit refill, spill-free fast path + cold fallback) proved memory-safe, UB-free, and exact-equivalent (success & EOF/overflow failure) to `Flac.BitSpec.spec_read_rice_block` |
| `Flac.All.fst` | Umbrella module for Custard extraction |
| `bench_and_test.c` | Differential tests, adversarial EOF/truncation/DoS tests, End-to-End Subframe pipeline test, and head-to-head benchmarks against upstream `libFLAC` |

## Reproducing

```bash
# 1. Verify all F*/Pulse modules and extract C / KrmlC / KrmlRust
make all

# 2. Build and run differential + adversarial/EOF + E2E tests under ASan + UBSan
make asan

# 3. Build with -O3 -mavx2 -mbmi2 -mlzcnt and run tests + benchmarks vs libFLAC
make bench
```

Set `FSTAR_HOME` (default `~/.local/fstar/fstar`) and `FLAC_LIB` (default `/tmp/flac-build/src/libFLAC/libFLAC.a`) as needed.

## Measured Results (Intel Xeon @ 2.30 GHz, x86_64 AVX2/BMI2, GCC 13.3 `-O3 -mavx2 -mbmi2 -mlzcnt`)

- **Verification**: 0 `admit` / `assume` / `magic` / `unsafe_coerce` / `--lax` across all `.fst`/`.fsti` files.
- **Extraction**: Clean extraction via Custard `--codegen C`, `--codegen KrmlC` (KaRaMeL C), and `--codegen KrmlRust` (KaRaMeL Rust).
- **Sanitizers & Differential Tests (`make asan`)**: 2,290 cases & checks (Fixed 750 + LPC/AVX2 480 + Rice params 0..30 / offsets 0..7 941 + adversarial/EOF/truncation/DoS 87 + E2E Subframe 32 orders x 4096) — **0 mismatches, 0 ASan/UBSan/LSan errors**.

### Head-to-Head Throughput vs Upstream `libFLAC` (`blocksize=4096`)

| Kernel | Baseline Pulse PoC | **Optimized Pulse + Custard C** | Upstream `libFLAC` | vs Upstream |
|---|---:|---:|---:|---:|
| **Fixed restore (`order=4`)** | 415.0 M/s | **1,077.8 M/s** | 741.0 M/s (C) | **1.45x** |
| **LPC restore (`order=12`)** | 49.8 M/s | **153.4 M/s** | 154.8 M/s (unrolled C) | **0.99x** |
| **LPC residual (`order=12`)** | 536.9 M/s | **993.3 M/s** | 972.9 M/s (hand AVX2) / 267.1 M/s (scalar) | **1.02x** (3.72x scalar) |
| **Rice decode (`param=4`)** | 129.4 M/s | **220.8 M/s** | 187.5 M/s (hand BMI2) / 164.6 M/s (C) | **1.18x** (1.34x C) |
| **Rice decode (`param=8`)** | 116.9 M/s | **195.0 M/s** | 174.2 M/s (hand BMI2) / 153.5 M/s (C) | **1.12x** (1.27x C) |
| **Rice decode (`param=12`)** | 114.2 M/s | **181.2 M/s** | 160.6 M/s (hand BMI2) / 144.7 M/s (C) | **1.13x** (1.25x C) |
| **Subframe E2E (`p=8, o=12`)** | 34.8 M/s | **86.3 M/s** | 81.7 M/s (BMI2 + unrolled) | **1.06x** (~978x 44.1 kHz stereo RT) |

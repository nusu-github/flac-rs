# FLAC Formally Verified Kernels PoC (F* / Pulse + Custard)

Experimental proof-of-concept evaluating **F* (`fstar2`, `v2026.11.29`) + Pulse + Custard (`--codegen C` / `KrmlC` / `KrmlRust`)** on core RFC 9639 FLAC decoder/encoder kernels, verified with **zero `admit` / `assume` / `magic` / `--lax`**.

## Verified Modules

| File | Description |
|---|---|
| `Flac.Spec.fst` | Pure RFC 9639 §9.2 Fixed (orders 0..4) & LPC (orders 1..32) mathematical specs, roundtrip invertibility theorems, and 64-bit dot-product overflow bounds |
| `Flac.Fixed.fst` | Pulse implementation of `fixed_restore_signal_wide` (orders 0..4, 64-bit UB-free arithmetic) |
| `Flac.Lpc.fst` | Pulse implementation of `lpc_restore_signal_wide` (orders 1..32, 64-bit accumulator with proved RFC 15-bit coefficient overflow-freedom) |
| `Flac.Simd.fsti` / `flac_simd.h` | Minimal abstract 8-lane `int32` AVX2 SIMD model (`vec8_i32` -> `__m256i`) |
| `Flac.LpcSimd.fst` | Pulse `lpc_compute_residual_simd` (8-lane AVX2 loop + scalar tail proved bit-identical to scalar spec) |
| `Flac.BitSpec.fst` | Pure RFC 9639 §9.2.5 MSB-first bitstream, unary, ZigZag bijection (all 2^32 values including `INT32_MIN`), Rice signed block spec, and algebraic 64-bit reservoir theorems |
| `Flac.BitOps.fsti` / `flac_bitops.h` | Minimal hardware intrinsics TCB (`clz64` via `__builtin_clzll`, `load_be64` via `memcpy` + `__builtin_bswap64`) |
| `Flac.BitReader.fst` | Pulse 64-bit left-aligned register reservoir BitReader + `read_rice_signed_block` proved memory-safe, UB-free, and exact-equivalent (both success & EOF/overflow failure) to `Flac.BitSpec.spec_read_rice_block` |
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

## Measured Results (x86_64 AVX2/BMI2, GCC 13.3 `-O3 -mavx2 -mbmi2 -mlzcnt`)

- **Verification**: 0 `admit` / `assume` / `magic` / `--lax` across all `.fst`/`.fsti` files.
- **Sanitizers & Differential Tests**: 2,290 cases & checks (Fixed 750 + LPC/AVX2 480 + Rice params 0..30 / offsets 0..7 941 + adversarial/EOF/truncation/DoS 87 + E2E Subframe 32 orders x 4096) — **0 mismatches, 0 ASan/UBSan/LSan errors**.
- **Rice BitReader Throughput** (blocksize=4096, realistic Laplacian residuals):
  - `param=4`: **129.4 M samples/s** (84.9% of upstream `libFLAC` generic C `152.5 M/s`, 74.0% of BMI2 `174.8 M/s`)
  - `param=8`: **116.9 M samples/s** (81.3% of upstream `libFLAC` generic C `143.7 M/s`, 72.2% of BMI2 `161.9 M/s`)
  - `param=12`: **114.2 M samples/s** (86.7% of upstream `libFLAC` generic C `131.7 M/s`, 74.0% of BMI2 `154.3 M/s`)
- **LPC Residual AVX2** (`order=12`): **536.9 M samples/s** (2.08x upstream scalar unrolled `258.2 M/s`; upstream hand-unrolled AVX2 `906.9 M/s`).
- **End-to-End Subframe Decode** (Pulse Rice `p=8` + Pulse LPC `order=12`): **34.8 M samples/s** (~395x 44.1 kHz stereo real-time).

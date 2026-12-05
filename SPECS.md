# Option R1 Phase 0 Specification Freeze (`SPECS.md`)

**Project**: `flac-rs` — Formally Verified Pure-Rust Re-implementation of FLAC + CLI Tools (`flac`, `metaflac`)  
**Specification Status**: Frozen Phase 0 Contract (Option R1 §2–§4, §7.1–§7.2; `PROJECT.md` F01)  
**Upstream Reference Baseline**: `xiph/flac` `1.5.0-35-g59fa340` (`59fa3402cb19b6b7c85b916f138cfb03c7b27504`, RFC 9639–aligned)

---

## 1. Scope, Baseline & Host Architecture Freeze

### 1.1 Verification Stack (Option R1 Hybrid)
- **Tier-1 Fast PR Stack (M1+)**:
  - `rustc 1.100.0 (0ef1bc386 2026-11-09)` / `cargo 1.100.0 (3acc79c0c 2026-11-05)` (Rust Edition `2024`, Cargo `resolver = "3"`)
  - **Verus `release/0.2026.11.29.f823b28`** (`/opt/verus`, bundled `Z3 version 4.16.0 - 64 bit`) — 0-gap direct verification & compilation (`verus --compile`) of the exact executable Rust source in `rust/flac-core/src/*.rs`
  - **Standalone Gappa `1.4.1`** (`/usr/bin/gappa`, Ubuntu `1.4.1-1`) — strict half-ULP unit rounding oracle (`proofs/gappa/*.g`)
- **Tier-2 Deep DSP Stack (M6, isolated workspace per Risk R-2)**:
  - **Lean 4 `v4.36.0` + `Mathlib` + `FloatLib v4.3.0`** (`proofs/lean/`) — hex constant table verification, algebraic codec equivalences, concrete `Float32`/`Float64` finiteness & $\ell_2$/energy error bounds, strict `#print axioms` audit (`[propext, Classical.choice, Quot.sound]` only, `0 sorryAx`).

### 1.2 Host CPU & SIMD ISA Freeze
Observed ground truth from `/proc/cpuinfo` and `nproc` on the build/verification host:
- **CPU Model**: `Intel(R) Xeon(R) CPU @ 2.30GHz`
- **vCPUs**: `2`
- **Observed ISA Flags**: `fpu vme de pse tsc msr pae mce cx8 apic sep mtrr pge mca cmov pat pse36 clflush mmx fxsr sse sse2 ss ht syscall nx pdpe1gb rdtscp lm constant_tsc rep_good nopl xtopology nonstop_tsc cpuid tsc_known_freq pni pclmulqdq ssse3 fma cx16 pcid sse4_1 sse4_2 x2apic movbe popcnt tsc_deadline_timer aes xsave avx f16c rdrand hypervisor lahf_lm abm cpuid_fault pti ssbd ibrs ibpb stibp fsgsbase tsc_adjust bmi1 avx2 smep bmi2 erms invpcid xsaveopt arat umip md_clear arch_capabilities`
- **Absent ISA Extensions**: No `avx512*`.
- **Frozen Production SIMD Target Profile**: `-C opt-level=3 -C target-feature=+avx2,+fma,+bmi2`, paired with a 100% safe, bit-exact scalar fallback when AVX2/FMA target features are not enabled.

### 1.3 Upstream Reference Compatibility vs. Upstream Bug Fixes
- **Upstream C Bugs Fixed in Rust** (not replicated):
  1. `ogg_decoder_aspect.c:94` pointer `memcmp` bug → safe slice comparison.
  2. `ogg_decoder_aspect.c:267` `u32` chained-Ogg sample overflow → `u64`.
  3. `stream_encoder.c:4339` `subdivide_tukey` off-by-one lag copy → copy full `0..=max_order`.
  4. `src/flac/decode.c:1589` 32-bit unsigned raw decode missing `+0x8000_0000` → toggle MSB for exact lossless round-trip.
  5. `src/metaflac/operations.c:767` `--no-utf8-convert --list` quadratic `len * len` APPLICATION write → write `data` once.
  6. `src/metaflac/options.c:494` `--set-channels=0` missing zero check → reject `0`.
  7. `src/libFLAC/deduplication/bitreader_read_rice_signed_block.c:105-123` `process_tail` missing `msbs > limit` check → enforce `q <= (u32::MAX >> k)` uniformly on every symbol.
- **Upstream `xiph/flac` 1.5.0 Behaviors Preserved**:
  1. Foreign metadata block 0 layout (`foreign_metadata.c`: single 12-byte RIFF/RF64/AIFF or 40-byte Wave64 block).
  2. Compression presets (`-0`..`-8`) always apply before explicit CLI overrides regardless of argument order (`-l 12 -6` == `-7`).
  3. ReplayGain 1.0 exact 13 Yule-Walker + Butterworth filter tables (verified hex bit constants), `>48 kHz` decimation, 50 ms RMS window, 95th-percentile histogram.
  4. Exact `metaflac --list` / `hexdump` / `--show-*` / `--scan-replay-gain` / `binary` / `binary-headerless` and `flac -a` `.ana`/`.gp` output formats.
  5. `STREAMINFO.total_samples >= 2^36` stored as `0`; seektable `-S #s` clamped to `max(samples, sr / 2)`.

---

## 2. Option R1 Four-Quadrant (Q1–Q4) Classification Table

| Quadrant | FLAC Components | Crates / Modules | Verification Tooling | Core Guarantees | Translation Gap |
|---|---|---|---|---|---|
| **Q1: Adversarial Parsers, Bitstream & State Machines** | `bitmath`, `BitReader`/`BitWriter`, UTF-8 31/36-bit numbers, unary, Rice/Rice2, Frame/Subframe/Metadata codecs, Streamable Subset, SeekTable sort→legal, Ogg FLAC, Decoder 11-state FSM, binary-search seeking, Metadata L0/1/2 padding conservation, CLIs | `flac-core::{bitmath,bitstream,format,channels}`, `flac-ogg`, `flac-decoder`, `flac-metadata-io`, `flac-cli`, `metaflac-cli` | **Verus (`verus --compile`)**, pure Safe Rust (`0 unsafe`, `0 external_body`) | Memory safety, 0 bounds panics, 0 integer overflow/div-by-zero, exact EOF/truncation/DoS error semantics, termination, encode↔decode bijectivity | **Zero (0-gap)** |
| **Q2: Integer / Fixed-Point SIMD Kernels & Checksums** | `Vec8I32` minimal TCB, CRC-8 (`0x07`), CRC-16 (`0x8005` slice-by-8), MD5 + LE sample packer, FIXED (0–4) & LPC (1–32) 32/64/33-bit + AVX2 SIMD, stereo decorrelation | `flac-core::{simd_i32,checksum,predictors,channels}` | **Verus (`verus --compile`)** + frozen 8-op `Vec8I32` TCB (`<= 8 unsafe` lines) | OOB/UB freedom, intermediate MAC overflow freedom (`|sum| <= 2^51 < 2^63`), exact lossless invertibility, bit-exact equivalence to bitwise GF(2) / scalar math specs | **Zero (0-gap)** |
| **Q3: Floating-Point DSP & Numerical Transforms** | `Vec8F32` minimal TCB (explicit FMA + `#![no_std]` Boldo–Melquiond software FMA fallback), 18 apodization windows, windowed multiply & autocorrelation, Levinson–Durbin & QLP quantization, ReplayGain 1.0 IIR filterbank & 16th-order FIR noise-shaping synthesis | `flac-core::{simd_f32,fp_kernels}`, `flac-encoder`, `flac-share` | **① Verus (`verus --compile`)**: opaque `Vec8F32` bounds/termination safety<br>**② Standalone Gappa**: unit half-ULP bounds<br>**③ Lean 4 (`Mathlib` + `FloatLib`)**: hex constant tables, `isFinite`, $\ell_2$/energy bounds | Memory safety & `0 panic_bounds_check` (0-gap), no NaN/$\pm\infty$, strict rounding bounds, verified hex constant tables, explicit FMA discipline | **Memory safety: 0-gap**<br>**FP arithmetic**: audited 1:1 DAG + hex bit-sync + FMA count check (0-gap upon `hax`/`Aeneas` Lean v4.36 alignment) |
| **Q4: Host / C FFI Integration Boundary** | `#![no_std]` + `alloc` zero-copy core boundary; optional thin `extern "C"` ABI shim (`feature = "ffi"`) | `flac-core::{lib,ffi}` | Verus invariants inherited zero-copy across Q1/Q2/Q3; single entry validator in `ffi.rs` | NULL, length, alignment, non-aliasing, value-range, and `MXCSR = 0x1f80` checks at entry; no unwinding across FFI | **Audited entry validator only** |

---

## 3. Six Mandatory Numerical & Compiler Contracts (Option R1 §4)

| # | Contract | Rust (`rustc 1.100.0`) Enforcement | C Reference Oracle (`1.5.0-35-g59fa340`) Enforcement | Automated CI Verification |
|---|---|---|---|---|
| **1** | **Zero Fast-Math** | Forbid `fadd_fast`, `fmul_fast`, `fsub_fast`, `fdiv_fast`, `frem_fast` intrinsics via static audit & clippy. | Compile with `-O3 -mavx2 -mfma -mbmi2 -ffp-contract=off -mfpmath=sse`; forbid `-ffast-math`, `-Ofast`, `-funsafe-math-optimizations`, `-fno-signed-zeros`. | Static grep check + C build flag audit. |
| **2** | **No Implicit FMA Contraction & Explicit FMA Only** | Rust never auto-contracts `a * b + c`. Explicit FMA uses `Vec8F32::{fmadd,fmsub,fnmadd}` (`_mm256_fmadd_ps`/`_mm256_fmsub_ps`/`_mm256_fnmadd_ps`) or `simd_f32::fma_f32` (`_mm_fmadd_ss` on `+fma`, Boldo–Melquiond `#![no_std]` bit-exact `fma_f32_soft` fallback when FMA is unavailable, since `f32::mul_add` is `std`-only in `rustc 1.100.0`). | `-ffp-contract=off` + `#pragma STDC FP_CONTRACT OFF` (Clang). Explicit `fmaf` / `_mm256_fmadd_ps` only. | **Runtime Contract Witness**: For `a = f32::from_bits(0x3f80_0001)` ($1 + 2^{-23}$), `b = f32::from_bits(0x3f7f_fffe)` ($1 - 2^{-23}$), `c = -1.0f32` (`0xbf80_0000`), verify `(a * b + c) == 0.0f32` AND `fma(a, b, c).to_bits() == 0xa880_0000` ($-2^{-46}$) on both scalar fallback and AVX2+FMA. |
| **3** | **Strict IEEE-754 Binary32/64 Precision (No x87 80-bit)** | x86-64 SSE/AVX IEEE-754 `f32`/`f64` default. | `-mfpmath=sse` + `_Static_assert(FLT_EVAL_METHOD == 0)`. | Compile-time static check. |
| **4** | **Strict IEEE-754 Subnormals (`MXCSR = 0x0000_1f80`)** | Preserve `FTZ=0, DAZ=0, RC=00 (RNE)`. Q4 `ffi.rs` validates `MXCSR` on entry. | Same; save/restore if external caller may alter MXCSR. | Runtime witness checks `stmxcsr` bits `(mxcsr & 0xE040) == 0` and verifies subnormal `1e-40_f32` arithmetic does not flush to zero. |
| **5** | **Machine-Verified Hex Constant Tables** | Store all window, ReplayGain IIR, and ReplayGain FIR tables as exact `f32::from_bits(0x...)` / `f64::from_bits(0x...)` literals. | Hex float literals (`0x1.xxxxp+e`) in C reference. | Lean 4 `FloatLib` `Model.ofFields` + `toBits32`/`toBits64` (never `Float32.ofBits` with `by decide`) against Mathlib + automated Rust-vs-Lean bit-pattern sync script. |
| **6** | **$\ell_2$/Energy Scaling & `objdump -d` Disassembly Gate** | Multi-tap / multi-stage FP error proofs use $\ell_2$/Cauchy-Schwarz/Parseval energy bounds rather than naive $L_\infty$ blowup. `core::hint::black_box` placed ONLY outside inner benchmark loops. Never combine `#[inline(always)]` with `#[target_feature]` (`rustc 1.100+` compile error). | `-O3 -mavx2 -mfma -mbmi2 -ffp-contract=off -mfpmath=sse`. | `objdump -d` gate: (a) `0` `panic_bounds_check` / `panic_const` / `slice_index` in hot verified loops; (b) explicit `vfmadd`/`vfmsub`/`vfnmadd` presence & count match on `+avx2,+fma,+bmi2`. |

---

## 4. Frozen Minimal SIMD TCB & Chain-of-Trust / Seam Ledger

### 4.1 Zero-Escape & Confinement Policy
- `admit`, `assume`, `sorry`: **0 occurrences** anywhere in the repository.
- `#[verifier::external_body]` / `verus_verify(external_body)` and `unsafe`: **STRICTLY FORBIDDEN** outside:
  1. `rust/flac-core/src/simd_i32.rs` — Frozen Q2 `Vec8I32` (exact 8 `external_body` ops: `zero`, `splat`, `add`, `sub`, `mul`, `sra`, `pub(crate) loadu`, `pub(crate) storeu`; exact `8` `unsafe` lines under `all(target_arch = "x86_64", target_feature = "avx2")`; 0 `unsafe` in scalar `[i32; 8]` fallback; runtime `sra` via `_mm256_sra_epi32` with `requires shift < 32` and scalar clamp `shift >= 32 => 31` for bit-exact parity; Verus-checked `pub(crate) loadu`/`storeu` with `requires off <= slice@.len() && slice@.len() - off >= 8` for 0-panic in-crate hot loops; sound public Verus-verified wrappers `load_array`, `store_array`, `loadu_checked`, `storeu_checked` with 0 extra `unsafe`/`external_body`).
  2. `rust/flac-core/src/simd_f32.rs` — Frozen Q3 `Vec8F32` (exact 10 `external_body` ops: `splat`, `add`, `sub`, `mul`, `neg`, `fmadd`, `fmsub`, `fnmadd`, `pub(crate) loadu`, `pub(crate) storeu`, plus scalar `fma_f32` / `#![no_std]` Boldo–Melquiond `fma_f32_soft`; exact `11` `unsafe` lines total under `all(target_arch = "x86_64", target_feature = "avx2", target_feature = "fma")`; 0 `unsafe` in scalar `[f32; 8]` fallback; Verus-checked `pub(crate) loadu`/`storeu` with `requires off <= slice@.len() && slice@.len() - off >= 8` for 0-panic in-crate hot loops; sound public Verus-verified wrappers `load_array`, `store_array`, `loadu_checked`, `storeu_checked` with 0 extra `unsafe`/`external_body`).
  3. `rust/flac-core/src/ffi.rs` (M1b, `feature = "ffi"`) — Optional Q4 thin `extern "C"` ABI shim.
- All other modules in `rust/flac-core/src/` have **0 `unsafe`** and **0 `external_body`**.
- All 7 downstream crates (`flac-ogg`, `flac-decoder`, `flac-encoder`, `flac-metadata-io`, `flac-share`, `flac-cli`, `metaflac-cli`) enforce **`#![forbid(unsafe_code)]`**.
- Single-source-of-truth (0-gap): executable Rust functions MUST NOT be branched on `verus_only` or duplicated into shadow proof files; `verus_only` gates ONLY ghost specs, `proof!{}` blocks, and pure `verus!{}` spec/proof items.

### 4.2 Chain-of-Trust & Seam Ledger (Option R1 §3.4)

| Layer | Trusted Computing Base (TCB) | Translation Gap (Seam) | Mitigation & Audit |
|---|---|---|---|
| **Q1 (Bitstream, Rice, Format, Parsers)** | Verus `0.2026.11.29` + Z3 `4.16.0` + `rustc 1.100.0`/LLVM | **None (0-gap: `verus --compile`)** | Exhaustive unit tests + adversarial EOF/DoS tests + `objdump -d` `0 panic_bounds_check` |
| **Q2 (CRC, MD5, FIXED/LPC, `Vec8I32`)** | Above + 8-op `Vec8I32` (`<= 8 unsafe` lines in `simd_i32.rs`) | **None (0-gap: `verus --compile`)** | AVX2-vs-scalar bit-exact tests + `objdump -d` + upstream `xiph/flac` golden digests |
| **Q3 (FP Memory/Bounds Safety)** | Above + 10-op `Vec8F32` (`<= 11 unsafe` lines in `simd_f32.rs`) | **None (0-gap: `verus --compile`)** | `objdump -d` `0 panic_bounds_check` + AVX2+FMA vs Boldo–Melquiond scalar bit-exact tests |
| **Q3 (FP Arithmetic Error & Algebra)** | Lean 4 `v4.36.0` kernel + standard 3 axioms (`[propext, Classical.choice, Quot.sound]`) + `FloatLib v4.3.0` + Gappa `1.4.1` + IEEE-754 RNE HW | **Manual 1:1 DAG correspondence** (until `hax`/`Aeneas` aligns to Lean `v4.36.0`) | 1:1 structure audit + automated hex constant bit-sync + AVX2/scalar bit-exact differential tests + `objdump -d` FMA count gate + C oracle parity |
| **Q4 (Optional C FFI Boundary)** | Above + entry validation in `ffi.rs` | **Entry boundary check only** | NULL/length/alignment/non-aliasing/range/`MXCSR=0x1f80` checks once at entry |

---

## 5. Exact Mathematical Specifications, Value Ranges & Failure Semantics — Q1/Q2 Primitives

### 5.1 Global RFC 9639 & `include/FLAC/format.h` Bounds
- `MIN_BLOCK_SIZE = 16`, `MAX_BLOCK_SIZE = 65535`, `SUBSET_MAX_BLOCK_SIZE_48KHZ = 4608`
- `MAX_CHANNELS = 8`, `MIN_BITS_PER_SAMPLE = 4`, `MAX_BITS_PER_SAMPLE = 32` (33-bit signed `i64` for stereo side channel at 32 bps)
- `MAX_SAMPLE_RATE = 1_048_575` (`0xFFFFF`), `MAX_METADATA_TYPE_CODE = 126` (`127` forbidden)
- `MAX_FIXED_ORDER = 4`, `MAX_LPC_ORDER = 32`, `SUBSET_MAX_LPC_ORDER_48KHZ = 12`
- `MIN_QLP_COEFF_PRECISION = 5`, `MAX_QLP_COEFF_PRECISION = 15`, QLP shift `0..=15` (negative shifts forbidden by RFC 9639)
- `MAX_RICE_PARTITION_ORDER = 15`, `SUBSET_MAX_RICE_PARTITION_ORDER = 8`

### 5.2 Frozen `CoreError` Enum (`rust/flac-core/src/lib.rs`)
```rust
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CoreError {
    UnexpectedEof,
    InvalidSync,
    ReservedField,
    BadHeader,
    BadMetadata,
    CrcMismatch,
    InvalidRiceParam,
    PartitionError,
    Overflow,
    OutOfBounds,
    InvalidUtf8Number,
    InvalidFormat(&'static str),
}
```

### 5.3 Bitmath & Zigzag Folding (`bitmath.rs` — F03, Q1)
- `ilog2(v: u32) -> u32`: total-safe. Returns `0` for `v == 0`; for `v > 0`, returns unique $r \in [0, 31]$ such that `(v >> r) == 1` (equivalently $2^r \le v < 2^{r+1}$).
- `ilog2_u64(v: u64) -> u32`: total-safe. Returns `0` for `v == 0`; for `v > 0`, returns unique $r \in [0, 63]$ such that `(v >> r) == 1` (equivalently $2^r \le v < 2^{r+1}$).
- `silog2(v: i32) -> u32` & `silog2_i64(v: i64) -> u32`: matches `src/libFLAC/bitmath.c:63-73`:
  - `v == 0 => 0`
  - `v == -1 => 2`
  - `v > 0 => ilog2(v) + 2` (range `2..=32` for `i32`, `2..=64` for `i64`)
  - `v <= -2 => ilog2(-(v + 1)) + 2` (overflow-free even at `i32::MIN` and `i64::MIN`; `silog2(i32::MIN) == 32`, `silog2_i64(i64::MIN) == 64`).
  - Soundness property: for all $v \neq 0$, $-2^{r-1} \le v < 2^{r-1}$.
- `extra_mulbits(v: u32) -> u32` & alias `extra_mulbits_unsigned(v: u32) -> u32`:
  - **Upstream Signature Clarification**: Upstream `xiph/flac` (`src/libFLAC/bitmath.c:103`, `include/private/bitmath.h:209`) defines ONLY the 1-argument `FLAC__bitmath_extra_mulbits_unsigned(uint32_t v) -> uint32_t` (not a 2-argument signature). Both `extra_mulbits(v: u32) -> u32` and `extra_mulbits_unsigned(v: u32) -> u32` are exported with the canonical 1-argument upstream semantics:
  - `v == 0 => 0`; `v == 1 => 0`; for $v \ge 1$, returns $\lceil \log_2 v \rceil \in [0, 32]$ ($v \le 2^r$, and for $v > 1$, $2^{r-1} < v$).
- `zigzag_encode(v: i32) -> u32` & `zigzag_decode(u: u32) -> i32`:
  - `zigzag_encode(v) = ((v as u32) << 1) ^ ((v >> 31) as u32)` = $2v$ if $v \ge 0$, $-2v - 1$ if $v < 0$.
  - `zigzag_decode(u) = ((u >> 1) as i32) ^ -((u & 1) as i32)` = $u/2$ if $u$ even, $-\lfloor u/2 \rfloor - 1$ if $u$ odd.
  - Exact bijection over all $2^{32}$ values (`i32::MIN <-> u32::MAX`, `i32::MAX <-> 0xFFFF_FFFE`).

### 5.4 Checksums (`checksum.rs` — F04 & F05, Q2)
- **CRC-8**: Polynomial $x^8 + x^2 + x + 1$ (`0x07`), MSB-first, init `0x00`, no final XOR.
  - API (Rust `(crc, byte)` order): `crc8_update(crc: u8, byte: u8) -> u8`, `crc8(data: &[u8]) -> u8`.
  - Proven bit-exact to bitwise GF(2) specification via `CRC8_TABLE: [u8; 256]`.
- **CRC-16**: Polynomial $x^{16} + x^{15} + x^2 + 1$ (`0x8005`), MSB-first, init `0x0000`, no final XOR.
  - API: `crc16_update(crc: u16, byte: u8) -> u16`, `crc16_update_slice(crc: u16, data: &[u8]) -> u16` (slice-by-8), `crc16(data: &[u8]) -> u16`.
  - Proven bit-exact to bitwise GF(2) specification via `CRC16_TABLE: [[u16; 256]; 8]` and GF(2) XOR-linearity.
- **MD5 & FLAC LE Sample Packer (`Md5Hasher`)**:
  - Pure-Rust RFC 1321 MD5 (`new`, `update`, `update_samples`, `finalize`).
  - `update_samples(&mut self, channels: &[&[i32]], samples: usize, bps: u32) -> Result<(), CoreError>`:
    - Rejects `bps < 4 || bps > 32` with `CoreError::InvalidFormat`, and any `channels[ch].len() < samples` with `CoreError::OutOfBounds` (leaving hasher state unchanged on error).
    - Packs sign-extended `i32` samples interleaved (`s in 0..samples`, `ch in 0..channels.len()`) in little-endian width `bytes_per_sample = (bps + 7) / 8` $\in \{1, 2, 3, 4\}$ bytes using a zero-allocation 256-byte stack chunk buffer.
    - Proven memory-safe, terminating, and stream-equivalent to the mathematical interleaved LE byte-packing specification.

### 5.5 Bitstream, UTF-8 Numbers & Partitioned Rice / Rice2 (`bitstream.rs` — F06 & F16, Q1)
- **MSB-first `BitReader<'a>` & `BitWriter`**:
  - `BitReader` cursor `(byte_pos: usize, bit_offset: u8)` with invariant `byte_pos <= data.len() && bit_offset < 8 && (byte_pos == data.len() ==> bit_offset == 0)` (eliminates `data.len() * 8` overflow). Atomic on error (`*self == *old(self)` on `Err`).
  - `BitWriter` MSB-justified partial-byte accumulator `(buf: Vec<u8>, accum: u8, accum_bits: u8)` with invariant `accum_bits < 8` and low `8 - accum_bits` bits strictly zero.
  - Unsigned reads/writes: `0..=32` (`u32`) and `0..=64` (`u64`); `n == 0 => Ok(0)`; out-of-range `n` or unmasked upper bits on write => `Err(CoreError::OutOfBounds)`.
  - Signed two's-complement reads/writes: `1..=32` (`i32`) and `1..=64` (`i64`, including 1-bit `{-1, 0}` and 33-bit stereo side `[-2^32, 2^32 - 1]`); out-of-range `n` or value => `Err(CoreError::OutOfBounds)`.
  - Byte alignment: `align_to_byte_zero_checked()` returns `Err(CoreError::InvalidSync)` if any remaining `1..=7` padding bit is non-zero; `flush_zero_pad()` pads `0..=7` zero bits.
  - Truncated input on any read => `Err(CoreError::UnexpectedEof)`.
- **Unary Coding**:
  - Value $q$ encoded as $q$ zero bits followed by a single `1` bit.
  - `read_unary_unsigned_bounded(max_val: u32)` guarantees DoS-safe bounded scanning: returns `Err(CoreError::Overflow)` if zeros exceed `max_val`, `Err(CoreError::UnexpectedEof)` on EOF before `1`-bit.
- **UTF-8-Like Coded Numbers**:
  - 31-bit frame number (`0..=0x7FFF_FFFF`, 1..=6 bytes) and 36-bit sample number (`0..=0x000F_FFFF_FFFF`, 1..=7 bytes).
  - Canonical write rejects `>= 0x8000_0000` (`u32`) / `> 0x000F_FFFF_FFFF` (`u64`) with `Err(CoreError::Overflow)`.
  - Decode rejects invalid lead bytes (`0x80..=0xBF`, `0xFE`/`0xFF` for 31-bit, `0xFF` for 36-bit) and non-`10xxxxxx` continuation bytes with `Err(CoreError::InvalidUtf8Number)`, and truncation with `Err(CoreError::UnexpectedEof)`; permissively accepts overlong encodings matching `bitreader.c:928-1039` while proving exact bijection on all canonical values.
- **Partitioned Rice (Method 0) & Rice2 (Method 1)**:
  - 2-bit method code: `0 => Rice` (4-bit param, escape `15`), `1 => Rice2` (5-bit param, escape `31`), `2 | 3 => Err(CoreError::ReservedField)`.
  - Geometry validation: `blocksize > 0`, `predictor_order <= blocksize`, `partition_order <= 15`, `blocksize % (1 << partition_order) == 0`, `(blocksize >> partition_order) >= predictor_order`, `out.len() == blocksize - predictor_order` (else `Err(CoreError::PartitionError)`).
  - Empty partition 0 (`(blocksize >> partition_order) == predictor_order`): STILL reads/writes its partition parameter (and 5-bit `raw_bits` if escaped), then reads/writes 0 residual samples.
  - Escaped partition: 5-bit `raw_bits` in `0..=31`. `raw_bits == 0` emits/expects all-zero residuals without reading/writing sample bits; `1..=31` reads/writes `raw_bits`-bit signed integers.
  - Normal partition (`k < escape`): enforces `q <= (u32::MAX >> k)` (`Err(CoreError::Overflow)` otherwise) uniformly on every symbol, then unfolds via `zigzag_decode`.

### 5.6 Format, Predictors & Channel Decorrelation (M1b Contracts)
- **Format (`format.rs`)**: Stream sync `"fLaC"`, 4-byte metadata header (`type == 127` rejected), all 7 block types + `Unknown`, `STREAMINFO` (`total_samples >= 2^36 => 0`), `SEEKTABLE::sort` → `is_legal`, `VORBIS_COMMENT` field-name `[0x20..=0x7D] \ {'='}` & `<= 100_000` decoder cap, `CUESHEET` CD-DA & CDDB ID, `PICTURE` 21 APIC types, Frame sync `0x3FFE` + CRC-8/CRC-16, Subframe header + unary wasted bits `k < bps`, Streamable Subset predicates.
- **FIXED Predictors (`predictors.rs`, orders `0..=4`)**: Exact finite differences (`e_0..e_4`), residual guard `(i32::MIN, i32::MAX]`, exact invertibility `restore(compute(x)) == x`.
- **LPC Predictors (`predictors.rs`, orders `1..=32`)**: `r[i] = x[i] - ((sum_{j=0..order-1} qlp[j] * x[i-1-j]) >> shift)`; for `order <= 32`, `|qlp[j]| < 2^14`, `|x[k]| < 2^32`, `|sum| <= 32 * 2^14 * 2^32 = 2^51 < 2^63` (overflow-free in `i64`); 32-bit fast path when `bps + prec + ilog2(order) <= 32`; exact invertibility and bit-exact equivalence between `Vec8I32` AVX2 SIMD and scalar spec.
- **Channel Decorrelation & Wasted Bits (`channels.rs`)**: `INDEPENDENT`, `LEFT_SIDE` (`S = L - R`), `RIGHT_SIDE` (`S = L - R`), `MID_SIDE` (`M = (L + R) >> 1`, `S = L - R`; inverse `M' = (M << 1) | (S & 1)`, `L = (M' + S) >> 1`, `R = (M' - S) >> 1`), bijective across `4..=32` bps (with 33-bit `i64` side channel at 32 bps) + wasted-bits shift/unshift bijection.

---

## 6. Exact Mathematical Specifications & Error Budgets — Q3 FP DSP Kernels (M1b / M3 / M4 / M6)

- **Apodization Windows (18 windows, `src/libFLAC/window.c`)**:
  - 17 `FLAC__window_*` functions (`bartlett`, `bartlett_hann`, `blackman`, `blackman_harris_4term_92db_sidelobe`, `connes`, `flattop`, `gauss`, `hamming`, `hann`, `kaiser_bessel`, `nuttall`, `rectangle`, `triangle`, `tukey`, `partial_tukey`, `punchout_tukey`, `welch`) + `subdivide_tukey` (with full `0..=max_order` lag fix).
  - Range: `[0.0, 1.0]` (except `flattop` in `[-0.1, 1.0]`, always `|w[i]| <= 1.0`).
  - Error budget: unit multiply `|fl(x * w) - x * w| <= 0.5 ulp` (Gappa); hex constants `<= 2^-24` (`f32`) / `<= 2^-53` (`f64`) vs Mathlib `Real.cos`/`Real.exp` (Lean 4 M6).
- **Windowed Autocorrelation (`fp_kernels.rs`, `src/libFLAC/lpc.c`)**:
  - `autoc[lag] = sum_{i=lag}^{N-1} w_x[i] * w_x[i - lag]` using explicit FMA (`Vec8F32::fmadd` / `fma_f32`).
  - Verus 0-gap memory/bounds safety, termination, `0 panic_bounds_check`; Gappa half-ULP unit bound on FMA step; Lean 4 $\ell_2$/Cauchy-Schwarz bound for $N \le 65535$ (`<= 1e-5` relative error on `autoc[0]`).
- **ReplayGain 1.0 Analysis & Synthesis (`src/share/replaygain_*`)**:
  - 13 sample-rate filter tables (10th-order Yule-Walker + 2nd-order Butterworth IIR cascade), `RMS_WINDOW_TIME = 50 ms`, `STEPS_per_dB = 100`, `PINK_REF = 64.82`, 95th-percentile histogram, decimation for `> 48 kHz`, plus 4 16th-order FIR noise-shapers and 6 dB `tanh` limiter.
  - Exact hex bit constants verified in Lean 4; Gappa unit rounding error proofs on biquad/IIR step and FIR tap; final dB output matches all 15 upstream `test/test_replaygain.sh` golden targets within `±0.01 dB`.

---

## 7. Two-Tier CI Gates & Performance Targets

### Tier-1 Fast PR Gate (`proofs/tier1_gate.sh`, target `< 15s`)
1. Static zero-escape & TCB confinement audit: `0` occurrences of `admit`/`assume`/`sorry` anywhere in `rust/`; `0` occurrences of `external_body`/`unsafe` outside `simd_i32.rs`, `simd_f32.rs`, `ffi.rs`.
2. `verus --compile --edition=2024 --triggers-mode silent` on `rust/flac-core/src/lib.rs` under both `-C target-feature=+avx2,+fma,+bmi2` and portable scalar profile.
3. `gappa proofs/gappa/*.g` (`< 0.1s`).
4. `cargo check --workspace`, `cargo clippy --workspace --all-targets -- -D warnings`, `cargo test --release -p flac-core` (both scalar and `+avx2,+fma,+bmi2`, plus `--features ffi` in M1b/M1c) including Option R1 runtime contract witnesses (`MXCSR=0x1f80`, `FP_CONTRACT OFF` FMA witness, subnormal `1e-40`, golden digests).
5. `objdump -d` disassembly gate: `0` `panic_bounds_check`/`panic_const`/`slice_index` in verified hot loops + explicit FMA instruction check on `+avx2,+fma,+bmi2`.

### Tier-2 Deep DSP Gate (`proofs/tier2_lean_gate.sh`, M6)
1. Isolated `proofs/lean/` `lake build` (`0 sorry`).
2. Automated `#print axioms` audit: every public theorem depends ONLY on `[propext, Classical.choice, Quot.sound]`.
3. Automated Rust-vs-Lean hex constant table bit-pattern synchronization check.

---

## 8. Option R1 Kickoff Go/No-Go Checklist (§7.2)

### 1. Scope & Exception Track Assessment
- [x] Classified all FLAC kernels across the 4 quadrants (Q1 parsers / Q2 integer SIMD & checksums / Q3 FP-DSP / Q4 FFI boundary).
- [x] Pure-Rust crate workspace (`#![no_std]` core + optional `extern "C"` ABI) adopted without linking C.
- [x] Confirmed no legacy ARMv7 FTZ-only or `< 7 GB` FP-only constraint requiring Option R2 Rocq fallback.
- [x] Confirmed no constant-time cryptographic side-channel requirement (FLAC uses non-cryptographic CRC-8/16 & RFC 1321 integrity MD5).

### 2. Specification, Numerical Contracts & TCB Freeze (Phase 0 Exit Criteria)
- [x] Froze mathematical specifications, input ranges, EOF/truncation/DoS failure semantics, and FP error budgets in `SPECS.md`.
- [x] Defined all 6 Option R1 numerical/compiler contracts (zero fast-math, explicit FMA + `#![no_std]` Boldo–Melquiond fallback, strict SSE/AVX precision, `MXCSR=0x1f80`, hex constant tables, $\ell_2$ + `objdump -d` gate).
- [x] Isolated minimal SIMD TCB modules (`rust/flac-core/src/simd_i32.rs` 8 ops / `rust/flac-core/src/simd_f32.rs` 10 ops) with 0 `unsafe` / 0 `external_body` everywhere else.
- [ ] Out-of-tree C reference oracle (`1.5.0-35-g59fa340`) & paired benchmark harness (E2E Track / M1c / M7).

### 3. Two-Tier CI Gates (Phase 1–2 Exit Criteria)
- [ ] Tier-1 PR Gate `proofs/tier1_gate.sh` (`verus --compile` + `gappa` + `objdump -d` `0 panic_bounds_check` & FMA check) — M1c.
- [ ] Tier-2 Deep DSP Gate `proofs/tier2_lean_gate.sh` (`lake build` + `#print axioms` standard 3 axioms only + hex constant sync) — M6.
- [ ] Machine-verified hex constant tables & $\ell_2$/energy FP error proofs — M6.
- [ ] Full C oracle differential parity & paired benchmarks (`>= 0.95x` reference C/AVX2) — M7.

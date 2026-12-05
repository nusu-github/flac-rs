# `flac-rs` Formal Verification Proof Inventory (`proofs/PROOF_INVENTORY.md`)

**Project**: `flac-rs` — Option R1 Formally Verified Pure-Rust Re-implementation of FLAC (`xiph/flac 1.5.0-35-g59fa340`, RFC 9639–aligned)  
**Canonical Path**: `proofs/PROOF_INVENTORY.md` (enforced by `proofs/tier1_gate.sh` Step 0; repo-root duplicate forbidden)  
**Authoritative Architecture**: Option R1 Hybrid Stack (`SPECS.md`, `PROJECT.md`, `OPTION_R1_TECH_STACK_PROPOSAL.md`)

---

## 1. Executive Summary

`flac-rs` implements the **Option R1** hybrid formal verification architecture:

$$\textbf{Option R1} \;=\; \underbrace{\textbf{Rust 1.100.0 (Edition 2024) + Verus 0.2026.11.29.f823b28 (Z3 4.16.0)}}_{\text{0-gap Q1/Q2 functional proofs + Q3 FP memory/bounds safety}} \;\times\; \underbrace{\textbf{Lean 4 v4.36.0 + Mathlib + FloatLib v4.3.0}}_{\text{Tier-2 algebraic theorems, 424 hex constants, }\ell_2\text{ & IIR/limiter bounds}} \;\times\; \underbrace{\textbf{Standalone Gappa 1.4.1}}_{\text{Strict half-ULP unit FP rounding proofs}}$$

### Mechanically Verified Headline Metrics

| Verification Layer | Tooling & Profile | Ground-Truth Verified Metric |
|---|---|---|
| **Verus 0-Gap Verification & Compilation** | `verus --compile --edition=2024 --triggers-mode silent` (`Verus release/0.2026.11.29.f823b28`, `Z3 4.16.0`, `rustc 1.100.0`) | **`1,090 verified, 0 errors`** on **BOTH** `-C target-feature=+avx2,+fma,+bmi2` AND portable scalar (`0` `admit`, `0` `assume`, `0` `sorry`, `0` shadow models) |
| **Standalone Gappa Unit Half-ULP Proofs** | `Gappa 1.4.1` (`proofs/gappa/*.g`) | **`4/4` scripts PASS** (`0` warnings/errors, `~0.16s` total; all `4/4` reject contradiction `0 in [1, 2]` with exit code `1`) |
| **Tier-2 Lean 4 Deep DSP & Algebra Suite (M6)** | `leanprover/lean4:v4.36.0` + `Mathlib v4.36.0` + `FloatLib v4.3.0` (`proofs/lean/`) | **`163` public theorems** (`5,916` LOC, `0` `sorry`/`admit`/`axiom`), **`424` verified IEEE-754 hex constants** in `proofs/VERIFIED_HEX_CONSTANTS.json`, strictly standard 3 axioms `[propext, Classical.choice, Quot.sound]` |
| **Cargo Workspace & Option R1 Contract Tests** | `cargo check`, dual `clippy -D warnings`, `cargo test --release -p flac-core` | **`81` tests** (`58` unit + `23` `#![forbid(unsafe_code)]` contract tests, scalar) and **`84` tests** (`61` unit + `23` contract tests, scalar+`ffi` & AVX2+FMA+BMI2+`ffi`), **`0` failed**; **`9` locked bit-exact golden FNV-1a 64-bit digests** identical across scalar and AVX2+FMA+BMI2 |
| **Machine-Code Disassembly Gate (`objdump -dr --demangle`)** | `proofs/tier1_gate.sh` Step 4 on **BOTH** Verus AVX2 `.rlib` (`385` `flac_core::` syms) and Cargo release AVX2 `.rlib` (`123` `flac_core::` syms) | **`0` bounds/slice panic relocations** across all **22** audited hot-loop/codec symbols AND crate-wide across all **9** Q1/Q2/frame-codec modules; frozen `fp_kernels.rs` cold `f64` autocorr helpers = `2/2` (`0` in all `f32` hot loops); explicit AVX2 `vpmulld` / `vmulps` / `vfm*` / `vfm*ps` floors verified |
| **TCB Confinement & `#![forbid(unsafe_code)]`** | `proofs/tier1_gate.sh` Step 0 across all `20` `.rs` files (`31,137` LOC) | `external_body` strictly confined to frozen `simd_i32.rs` (`11/11`) and `simd_f32.rs` (`15/15`), `0` in `ffi.rs` and all other files; `unsafe` confined to `simd_i32.rs` (`8/8`), `simd_f32.rs` (`11/11`), and feature-gated `ffi.rs` (`36` prod + `2` test = `38`); **`7/7` downstream crates + `option_r1_contracts.rs`** enforce `#![forbid(unsafe_code)]` |

---

## 2. Option R1 §3.4 Chain-of-Trust & Seam Ledger

In accordance with Option R1 Hard Red Line #1 (no hidden translation gaps between verified artifacts and compiled production code; see `SPECS.md` §4.2), every layer's Trusted Computing Base (TCB), translation gap (Seam), and mitigation/audit controls are accounted for explicitly below:

| Layer | Trusted Computing Base (TCB) | Translation Gap (Seam) | Mitigation & Audit |
| :--- | :--- | :--- | :--- |
| **Q1: Parsers, Bitstream, Rice/Rice2, Format & Frame Codec** (`bitmath.rs`, `bitstream.rs`, `format.rs`, `channels.rs`, `verus_proofs.rs`) | Verus `0.2026.11.29` (`release/0.2026.11.29.f823b28`) + bundled Z3 `4.16.0` + `rustc 1.100.0` / LLVM (`0` `unsafe`, `0` `external_body`) | **0-gap** (`verus --compile` directly verifies and compiles the exact production Rust source) | Exhaustive unit & adversarial EOF/truncation/DoS tests + `9` hardcoded golden FNV-1a digests + dual-`.rlib` `objdump -dr --demangle` confirming `0` bounds/slice panic relocations |
| **Q2: Integer / Fixed-Point SIMD & Checksums** (`checksum.rs`, `predictors.rs`, `channels.rs`, `simd_i32.rs`) | Above + frozen 8-op `Vec8I32` TCB leaf in `simd_i32.rs` (`8` `unsafe` / `11` `external_body` tokens; `0` `unsafe` in scalar fallback) | **0-gap** (`verus --compile` directly verifies and compiles scalar + AVX2 `Vec8I32` paths) | Token-counted TCB cap enforcement (`tier1_gate.sh` Step 0) + scalar-vs-AVX2 bit-exact differential tests (`GOLDEN_LPC_FNV1A`, `GOLDEN_FIXED_FNV1A`, `GOLDEN_CRC_FNV1A`, `GOLDEN_MD5_FNV1A`) + dual-`.rlib` `objdump -dr` (`vpmulld` confirmed, `0` bounds panics) |
| **Q3: FP Memory / Bounds Safety** (`fp_kernels.rs`, `simd_f32.rs`) | Above + frozen 10-op `Vec8F32` + scalar `fma_f32`/`fma_f32_soft` TCB leaf in `simd_f32.rs` (`11` `unsafe` / `15` `external_body` tokens; `Vec8F32` lane values are opaque in Verus) | **0-gap** for memory/bounds safety, termination, and atomic error rollback (`verus --compile`) | Token-counted TCB cap enforcement (`tier1_gate.sh` Step 0) + dual-`.rlib` `objdump -dr` confirming `0` bounds panics in all verified `f32` hot loops + scalar Boldo–Melquiond vs AVX2+FMA bit-exact tests (`GOLDEN_FP_F32_FNV1A`, `GOLDEN_FP_F64_FNV1A`) |
| **Q3: FP Arithmetic Error & Algebra** (`proofs/gappa/*.g`, `proofs/lean/FlacLean/*.lean`) | Lean 4 `v4.36.0` kernel + standard 3 axioms (`[propext, Classical.choice, Quot.sound]`) + `Mathlib` (`v4.36.0`) + `FloatLib v4.3.0` + Standalone Gappa `1.4.1` + IEEE-754 RNE HW (`MXCSR = 0x0000_1F80`) | **Manual 1:1 DAG correspondence seam** between Lean 4 / Gappa FP models and Rust `fp_kernels.rs` / `simd_f32.rs` (until upstream `hax`/`Aeneas` aligns to Lean `v4.36.0` per Option R1 §8.2 M1) | 1:1 structural DAG audit + automated 3-way hex constant sync (`VERIFIED_HEX_CONSTANTS.json` <-> upstream C <-> `HexConstants.lean`, plus Rust `from_bits` sync in `tier2_lean_gate.sh` Step 4) + scalar/AVX2 locked FNV-1a parity + `objdump -dr` explicit `vfm*ps` FMA instruction count gate + `MXCSR` / `FP_CONTRACT OFF` runtime witnesses |
| **Q4: Optional C FFI Boundary** (`ffi.rs`, `#[cfg(feature = "ffi")]`) | Above + single audited entry validator in `ffi.rs` (`0` `external_body` tokens; `38` `unsafe` tokens [`36` prod + `2` test], gated behind `feature = "ffi"`) | **Entry boundary validation only** (in-crate Q1/Q2/Q3 handoff is zero-copy Safe Rust) | NULL, length, alignment, non-aliasing, value-range, and `MXCSR = 0x0000_1F80` (`FTZ=0, DAZ=0, RC=RNE`) checks performed once at entry; no unwinding across `extern "C"` |

---

## 3. Option R1 Four-Quadrant (Q1–Q4) × Two-Tier CI Gate Architecture

Option R1 partitions the codebase into **Four Verification Quadrants (Q1–Q4)** executed across **Two Isolated CI Verification Gates (Tier-1 & Tier-2)** (distinct from the separate opaque-box E2E test suite in `e2e_tests/`):

### 3.1 Four-Quadrant (Q1–Q4) Responsibility Map

- **Q1 (Adversarial Parsers, Bitstream & State Machines)**: `bitmath.rs`, `bitstream.rs`, `format.rs`, `channels.rs`, `verus_proofs.rs`, plus `#![forbid(unsafe_code)]` downstream crates — Pure Safe Rust (`0` `unsafe`, `0` `external_body`), verified 0-gap via `verus --compile`.
- **Q2 (Integer / Fixed-Point SIMD Kernels & Checksums)**: `checksum.rs`, `predictors.rs`, `channels.rs`, `simd_i32.rs` — Verified 0-gap via `verus --compile` over the frozen 8-op `Vec8I32` TCB leaf (`8` `unsafe` / `11` `external_body` tokens).
- **Q3 (Floating-Point DSP & Numerical Transforms)**: `fp_kernels.rs`, `simd_f32.rs` (+ M3/M4 `flac-encoder`/`flac-share`) — Dual-verified: **(i)** 0-gap memory/bounds safety, termination, and atomic error rollback via `verus --compile` over opaque 10-op `Vec8F32` (`11` `unsafe` / `15` `external_body` tokens); **(ii)** unit half-ULP rounding bounds via Standalone Gappa `1.4.1`; **(iii)** hex constant tables (`424` constants), `isFinite`, and $\ell_2$/energy/IIR/limiter error bounds via Lean 4 `v4.36.0` + `Mathlib` + `FloatLib v4.3.0`.
- **Q4 (Host / C FFI Integration Boundary)**: Single `#![no_std]` + `alloc` zero-copy `flac-core` crate passing verified invariants across Q1/Q2/Q3, with optional thin audited `extern "C"` boundary in `ffi.rs` (`feature = "ffi"`, `0` `external_body`).

### 3.2 Two-Tier CI Gate Separation (Option R1 §6.1 & Risk R-2)

| CI Gate | Script & Cadence | Isolated Stack | Enforced Steps |
| :--- | :--- | :--- | :--- |
| **Tier-1: Fast PR Gate** | `proofs/tier1_gate.sh` (`585` LOC; every PR / commit; `--avx2-only` local fast mode) | Rust `1.100.0` + Verus `0.2026.11.29` (Z3 `4.16.0`) + Standalone Gappa `1.4.1` | **Step 0**: Static zero-escape, canonical inventory path (`proofs/PROOF_INVENTORY.md`), and token-counted TCB cap audit -> **Step 1**: Dual `verus --compile` (AVX2+FMA+BMI2 & portable scalar, `1,090` verified, `0` errors) -> **Step 2**: Standalone Gappa `1.4.1` (`4/4` `.g` scripts) -> **Step 3**: `cargo check`, dual `clippy -D warnings` (default & `--all-features`), `cargo test --release` (scalar, scalar+`ffi`, AVX2+FMA+BMI2+`ffi`; `9` locked golden FNV-1a digests + Contracts #1–#4 runtime witnesses) -> **Step 4**: Dual-`.rlib` `objdump -dr --demangle` gate (`0` bounds panics across 22 hot-loop/codec symbols & all 9 Q1/Q2/frame-codec modules + AVX2/FMA instruction verification). |
| **Tier-2: Deep DSP & Algebra Gate** | `proofs/tier2_lean_gate.sh` (`1,166` LOC; nightly & DSP / constant-table PRs) | Isolated Lean 4 `v4.36.0` + `Mathlib` + `FloatLib v4.3.0` Lake workspace (`proofs/lean/`) | **Step 0**: Static zero-escape & pure-root-import audit -> **Step 1**: Bounded single-core `lake build` (`LEAN_NUM_THREADS=1`, `taskset -c 0`) -> **Step 2**: Fresh `#print axioms` (`AxiomsAudit.lean`) + Lean 4 kernel reflection completeness audit (`163/163` public theorems, `[propext, Classical.choice, Quot.sound]` only) -> **Step 3**: 3-way hex constant sync (`424/424` across JSON, upstream C, `HexConstants.lean`) -> **Step 4**: Rust-vs-Lean `from_bits` hex sync (`flac-encoder`/`flac-share`). |

---

## 4. TCB Confinement & Zero-Escape Audit Table

### 4.1 Complete Workspace LOC & `#![forbid(unsafe_code)]` Audit (All 20 `.rs` Files in `rust/`)

| File | Exact `wc -l` LOC | Quadrant / Role | `#![forbid(unsafe_code)]` | Code `unsafe` | Code `external_body` |
|---|---:|---|---:|---:|---:|
| `rust/flac-core/src/lib.rs` | `73` | `#![no_std]` root, `CoreError`, zero-dep Verus erasure shims | N/A (`flac-core` houses Q2/Q3/Q4 TCB) | `0` | `0` |
| `rust/flac-core/src/bitmath.rs` | `692` | Q1 safe scalar bitmath & zigzag bijection | pure safe | `0` | `0` |
| `rust/flac-core/src/checksum.rs` | `1,607` | Q1/Q2 safe CRC-8, slice-by-8 CRC-16, RFC 1321 MD5 (`Md5Hasher`) | pure safe | `0` | `0` |
| `rust/flac-core/src/bitstream.rs` | `5,847` | Q1 safe `BitReader`/`BitWriter`, UTF-8 u32/u64, Rice/Rice2 + escape | pure safe | `0` | `0` |
| `rust/flac-core/src/channels.rs` | `1,799` | Q1/Q2 safe stereo decorrelation (`i32`/`i64`, 33-bit side) & wasted bits | pure safe | `0` | `0` |
| `rust/flac-core/src/predictors.rs` | `4,534` | Q2 safe FIXED (`0..=4`) & LPC (`1..=32`, scalar + AVX2 `Vec8I32` SIMD) | pure safe | `0` | `0` |
| `rust/flac-core/src/format.rs` | `11,006` | Q1 safe metadata blocks, `FrameHeader`, `Subframe`, `FrameFooter`, `encode_frame`/`decode_frame` | pure safe | `0` | `0` |
| `rust/flac-core/src/fp_kernels.rs` | `1,160` | Q3 safe FP DSP kernels (window, autocorr, FIR, biquad/IIR, `fma_f64_soft`) | pure safe | `0` | `0` |
| `rust/flac-core/src/verus_proofs.rs` | `786` | `#[cfg(verus_only)]` 0-gap cross-module composition theorems & concrete witnesses | pure safe | `0` | `0` |
| `rust/flac-core/src/simd_i32.rs` | `436` | Q2 TCB: `Vec8I32` AVX2 / scalar wrapper (`ExM256i` + 8 ops + 4 verified wrappers) | TCB module | `8` (`10` raw incl. 2 doc comments) | `11` (`+1` `external_type_specification`) |
| `rust/flac-core/src/simd_f32.rs` | `561` | Q3 TCB: opaque `Vec8F32` AVX2+FMA / scalar wrapper + `fma_f32` / `fma_f32_soft` | TCB module | `11` (`14` raw incl. 3 doc comments) | `15` (`+1` `external_type_specification`) |
| `rust/flac-core/src/ffi.rs` | `851` | Q4 TCB: optional `#[cfg(all(feature = "ffi", not(verus_only)))]` C ABI (12 `extern "C"` fns) | TCB module (feature-gated) | `36` prod + `2` test = `38` | `0` |
| **Subtotal `rust/flac-core/src/` (12 files)** | **`29,352`** | — | — | **`57` code (`55` prod + `2` test)** | **`26`** |
| `rust/flac-core/tests/option_r1_contracts.rs` | `1,774` | Integration suite: 23 `#[test]` fns, Option R1 contracts, 9 locked golden FNV-1a digests | **YES** (line 1) | `0` | `0` |
| `rust/flac-ogg/src/lib.rs` | `1` | Downstream crate root (24 bytes) | **YES** (line 1) | `0` | `0` |
| `rust/flac-decoder/src/lib.rs` | `1` | Downstream crate root (24 bytes) | **YES** (line 1) | `0` | `0` |
| `rust/flac-encoder/src/lib.rs` | `1` | Downstream crate root (24 bytes) | **YES** (line 1) | `0` | `0` |
| `rust/flac-metadata-io/src/lib.rs` | `1` | Downstream crate root (24 bytes) | **YES** (line 1) | `0` | `0` |
| `rust/flac-share/src/lib.rs` | `1` | Downstream crate root (24 bytes) | **YES** (line 1) | `0` | `0` |
| `rust/flac-cli/src/main.rs` | `3` | Downstream binary crate root (38 bytes) | **YES** (line 1) | `0` | `0` |
| `rust/metaflac-cli/src/main.rs` | `3` | Downstream binary crate root (38 bytes) | **YES** (line 1) | `0` | `0` |
| **Grand Total (`rust/`, all 20 `.rs` files)** | **`31,137`** | **7/7 downstream crates (`11` LOC) + `option_r1_contracts.rs` enforce `#![forbid(unsafe_code)]`** | **8/8 non-core** | **`57` code (`62` raw)** | **`26`** |

- **Zero Proof Escapes Across All 20 Files**: `0` `admit`, `0` `assume`, `0` `sorry`, `0` `axiom`, `0` `external_fn_specification`, `0` `assume_specification`, `0` `exec_allows_no_decreases_clause`, `0` `verifier::external` / `verus_verify(external)`, `0` fast-math intrinsics (`fadd_fast`, `fmul_fast`, `fsub_fast`, `fdiv_fast`, `frem_fast`, `fast_math`).

### 4.2 Exact Frozen TCB Inventory (`simd_i32.rs`, `simd_f32.rs`, `ffi.rs`)

#### `rust/flac-core/src/simd_i32.rs` (`436` LOC)
- **Token Totals**: `unsafe = 8/8` executable (`10` raw incl. 2 doc comments at L4–L5); `external_body = 11/11` (`+1` `external_type_specification` at L25).
- **3 Type / Struct `external_body` Specs**:
  1. `pub struct ExM256i(__m256i)` (L25–27, `#[verifier::external_type_specification]` + `#[verifier::external_body]`, AVX2 cfg)
  2. `pub struct Vec8I32(__m256i)` (L32–35, `#[cfg_attr(verus_only, verus_verify(external_body))]`, AVX2 cfg)
  3. `pub struct Vec8I32([i32; 8])` (L38–41, `#[cfg_attr(verus_only, verus_verify(external_body))]`, non-AVX2 cfg)
  - Ghost lane model: `pub uninterp spec fn lane(self, i: int) -> i32` + `pub open spec fn view(self) -> Seq<i32>` (L50).
- **8 `Vec8I32` `external_body` Ops (`1` single-line `unsafe` AVX2 intrinsic call each under `+avx2`; `0` `unsafe` in scalar fallback)**:
  1. `Vec8I32::zero()` (L61/66, `unsafe` L69: `_mm256_setzero_si256`)
  2. `Vec8I32::splat(x: i32)` (L78/83, `unsafe` L86: `_mm256_set1_epi32`)
  3. `Vec8I32::add(self, rhs: Self)` (L95/101, `unsafe` L104: `_mm256_add_epi32`)
  4. `Vec8I32::sub(self, rhs: Self)` (L122/128, `unsafe` L131: `_mm256_sub_epi32`)
  5. `Vec8I32::mul(self, rhs: Self)` (L149/155, `unsafe` L158: 32-bit lane-wise wrapping multiply lowering to AVX2 `vpmulld`)
  6. `Vec8I32::sra(self, shift: u32)` (L176/182, `unsafe` L185: `_mm256_sra_epi32`)
  7. `pub(crate) Vec8I32::loadu(slice: &[i32], off: usize)` (L207/213, `unsafe` L216: `_mm256_loadu_si256`)
  8. `pub(crate) Vec8I32::storeu(slice: &mut [i32], off: usize, v: Self)` (L229/238, `unsafe` L241: `_mm256_storeu_si256`)
- **4 Verified Safe Public Wrappers (`0` `external_body`, `0` `unsafe`)**: `load_array` (L254), `store_array` (L263), `loadu_checked` (L278), `storeu_checked` (L302).

#### `rust/flac-core/src/simd_f32.rs` (`561` LOC)
- **Token Totals**: `unsafe = 11/11` executable (`14` raw incl. 3 doc comments at L6, L8, L47); `external_body = 15/15` (`+1` `external_type_specification` at L28).
- **Q3 Semantic Boundary**: `Vec8F32` is **opaque** in Verus — it defines NO `lane`/`view` spec fn and carries **zero** floating-point value postconditions; its Verus contracts specify only slice-bounds preconditions (`off + 8 <= slice.len()`) on `loadu`/`storeu`.
- **3 Type / Struct `external_body` Specs**:
  1. `pub struct ExM256(__m256)` (L28–30, `#[verifier::external_type_specification]` + `#[verifier::external_body]`, AVX2+FMA cfg)
  2. `pub struct Vec8F32(__m256)` (L35–38, `#[cfg_attr(verus_only, verus_verify(external_body))]`, AVX2+FMA cfg)
  3. `pub struct Vec8F32([f32; 8])` (L41–44, `#[cfg_attr(verus_only, verus_verify(external_body))]`, non-AVX2+FMA cfg)
- **2 Scalar FMA `external_body` Ops (`1` `unsafe` token total)**:
  1. `fma_f32_soft(a: f32, b: f32, c: f32) -> f32` (L55/57, `0` `unsafe` — pure safe `#![no_std]` Boldo–Melquiond 2008 round-to-odd `f64` software FMA)
  2. `fma_f32(a: f32, b: f32, c: f32) -> f32` (L81/83, `unsafe` L86: `_mm_cvtss_f32(_mm_fmadd_ss(...))` under `+avx2,+fma`; delegates to `fma_f32_soft` otherwise)
- **10 `Vec8F32` `external_body` Ops (`10` single-line `unsafe` AVX2+FMA intrinsic calls under `+avx2,+fma`; `0` `unsafe` in scalar fallback)**:
  1. `Vec8F32::splat(x: f32)` (L98/100, `unsafe` L103: `_mm256_set1_ps`)
  2. `Vec8F32::add(self, rhs: Self)` (L112/114, `unsafe` L117: `_mm256_add_ps`)
  3. `Vec8F32::sub(self, rhs: Self)` (L135/137, `unsafe` L140: `_mm256_sub_ps`)
  4. `Vec8F32::mul(self, rhs: Self)` (L158/160, `unsafe` L163: `_mm256_mul_ps`)
  5. `Vec8F32::neg(self)` (L181/183, `unsafe` L186: `_mm256_xor_ps(..., -0.0f32)`)
  6. `Vec8F32::fmadd(self, b: Self, c: Self)` (L198/200, `unsafe` L203: `_mm256_fmadd_ps`)
  7. `Vec8F32::fmsub(self, b: Self, c: Self)` (L221/223, `unsafe` L226: `_mm256_fmsub_ps`)
  8. `Vec8F32::fnmadd(self, b: Self, c: Self)` (L244/246, `unsafe` L249: `_mm256_fnmadd_ps`)
  9. `pub(crate) Vec8F32::loadu(slice: &[f32], off: usize)` (L270/275, `unsafe` L278: `_mm256_loadu_ps`)
  10. `pub(crate) Vec8F32::storeu(slice: &mut [f32], off: usize, v: Self)` (L291/297, `unsafe` L300: `_mm256_storeu_ps`)
- **4 Verified Safe Public Wrappers (`0` `external_body`, `0` `unsafe`)**: `load_array` (L310), `store_array` (L316), `loadu_checked` (L328), `storeu_checked` (L347).

#### `rust/flac-core/src/ffi.rs` (`851` LOC)
- **Feature Gate**: `#[cfg(all(feature = "ffi", not(verus_only)))]` (`lib.rs:65-66`).
- **Token Totals**: `external_body = 0`, `external_type_specification = 0`, `unsafe = 36` prod + `2` test (`mod tests` L660: L690, L745) = **`38` total**.
- **Exact 12 `extern "C"` Exported Functions**:
  1. `flac_rs_get_mxcsr` (L138, `pub extern "C"`)
  2. `flac_rs_check_mxcsr` (L145, `pub extern "C"`)
  3. `flac_rs_crc8` (L158, `pub unsafe extern "C"`)
  4. `flac_rs_crc16` (L186, `pub unsafe extern "C"`)
  5. `flac_rs_lpc_compute_residual_i32` (L217, `pub unsafe extern "C"`)
  6. `flac_rs_lpc_restore_i32` (L275, `pub unsafe extern "C"`)
  7. `flac_rs_lpc_restore_i64` (L334, `pub unsafe extern "C"`)
  8. `flac_rs_fixed_restore_i32` (L392, `pub unsafe extern "C"`)
  9. `flac_rs_apply_window_f32` (L437, `pub unsafe extern "C"`)
  10. `flac_rs_autocorrelate_f32` (L484, `pub unsafe extern "C"`)
  11. `flac_rs_biquad_filter_f32` (L528, `pub unsafe extern "C"`)
  12. `flac_rs_fir_dot_f32` (L613, `pub unsafe extern "C"`)

---

## 5. Verus 0-Gap Module-by-Module Inventory (`rust/flac-core/src/`)

Every executable function below is verified and compiled directly from its single-source-of-truth production definition via `verus --compile` (`1,090 verified, 0 errors` on both AVX2+FMA+BMI2 and portable scalar profiles; `0` shadow proof copies).

### 5.1 `rust/flac-core/src/lib.rs` (`73` LOC)
- `#![no_std]` + `extern crate alloc`, zero external crates.io runtime dependencies, zero-dependency Verus ghost-erasure macros (`verus!`, `proof!`, `proof_decl!`, `proof_with!`).
- Public enum: `CoreError` (L46–59: `UnexpectedEof`, `InvalidSync`, `ReservedField`, `BadHeader`, `BadMetadata`, `CrcMismatch`, `InvalidRiceParam`, `PartitionError`, `Overflow`, `OutOfBounds`, `InvalidUtf8Number`, `InvalidFormat(&'static str)`).
- Exports 11 submodules (`ffi` gated on `all(feature = "ffi", not(verus_only))`; `verus_proofs` gated on `verus_only`).

### 5.2 `rust/flac-core/src/bitmath.rs` (`692` LOC — Q1, `0` `unsafe`, `0` `external_body`)
- **Exact 8 Public `exec fn`s**: `ilog2` (L327), `ilog2_u64` (L367), `silog2` (L414), `silog2_i64` (L448), `extra_mulbits_unsigned` (L483), `extra_mulbits` (L514), `zigzag_encode` (L527), `zigzag_decode` (L545).
- **Specs (3) & Public Proof Lemmas (12; 14 total `proof fn`s in file)**: `pow2` (L14), `zigzag_encode_spec` (L25), `zigzag_decode_spec` (L30); `lemma_zigzag_encode_decode` (L35), `lemma_zigzag_decode_encode` (L49), `lemma_zigzag_encode_arith` (L63), `lemma_zigzag_decode_arith` (L75), `lemma_pow2_positive` (L97), `lemma_pow2_mono` (L108), `lemma_u32_shl1_is_pow2` (L121), `lemma_u64_shl1_is_pow2` (L140), `lemma_ilog2_pow2_bounds` (L159), `lemma_ilog2_u64_pow2_bounds` (L181), `lemma_silog2_range` (L204), `lemma_silog2_i64_range` (L229).

### 5.3 `rust/flac-core/src/checksum.rs` (`1,607` LOC — Q1/Q2, `0` `unsafe`, `0` `external_body`)
- **Public `exec fn`s & Struct**:
  - CRC-8 (`0x07`) & CRC-16 (`0x8005` slice-by-8): `crc8_update` (L591), `crc8` (L604), `crc16_update` (L634), `crc16_update_slice` (L647), `crc16` (L744).
  - RFC 1321 MD5 & LE Sample Packer: `pub struct Md5Hasher` (L967) with `Md5Hasher::new` (L1017), `Md5Hasher::update` (L1035), `Md5Hasher::update_samples` (L1131), `Md5Hasher::finalize` (L1291).
- **Specs & Proof Lemmas (12)**:
  - Specs: `crc8_bit_spec`/`crc8_bits_spec`/`crc8_byte_spec`/`crc8_seq_spec` (L20–42), `crc16_bit_spec`/`crc16_bits_spec`/`crc16_byte_spec`/`crc16_slice_spec`/`crc16_seq_spec` (L52–84), `pack_samples_le_spec` (L440), `Md5Hasher::{well_formed, bytes_view}` (L979–983).
  - Lemmas: `lemma_crc8_table_identity` (L94), `lemma_crc16_bit_xor_linear` (L101), `lemma_crc16_bits_xor_linear` (L112), `lemma_crc16_byte_xor_linear` (L124), `lemma_crc16_low_byte_shift` (L134), `lemma_crc16_byte_table0_identity` (L165), `lemma_crc16_byte_feed_zero_xor2` (L182), `lemma_crc16_byte_feed_b_xor` (L190), `lemma_crc16_slice8_step` (L199 — proves 8-byte slice-by-8 table step equals 8 sequential bitwise polynomial steps), `lemma_crc8_seq_push` (L361), `lemma_crc16_seq_push` (L369), `lemma_pack_samples_empty_channels` (L422).

### 5.4 `rust/flac-core/src/bitstream.rs` (`5,847` LOC — Q1, `0` `unsafe`, `0` `external_body`)
- **Public Types**: `RiceCodingMethod` (L26: `code`, `param_bits`, `escape_param`, `from_code`), `RicePartitionEncoding` (L95), `PartitionedRiceInfo` (L106), `BitReader<'a>` (L115), `BitWriter` (L124).
- **Public `BitReader<'a>` `exec fn`s (27)**: `new` (L1556), `data` (L1572), `is_byte_aligned` (L1581), `byte_position` (L1593), `bit_position` (L1603), `bits_remaining` (L1626), `align_to_byte` (L1652), `align_to_byte_zero_checked` (L1678), `read_bits_u64` (L1742), `read_bits` (L1884), `read_byte` (L1915), `read_bytes` (L1944), `read_bytes_aligned` (L2017), `read_u32_le` (L2055), `skip_bits` (L2097), `skip_bytes` (L2133), `read_signed_bits` (L2163), `read_signed_bits_i64` (L2197), `read_unary_unsigned_bounded` (L2244), `read_unary_unsigned` (L2378), `read_utf8_u32` (L2399), `read_utf8_u64` (L2627), `read_rice_signed` (L2871), `read_rice_partition_at` (L3009), `read_rice_partition` (L3360), `read_rice_block_into` (L3394), `read_rice_block` (L3671).
- **Public `BitWriter` `exec fn`s (24)**: `new` (L3703), `with_capacity` (L3724), `clear` (L3745), `is_byte_aligned` (L3760), `bit_len` (L3770), `byte_len` (L3788), `as_bytes` (L3797), `flush_zero_pad` (L3811), `into_bytes` (L3851), `write_bits_u64` (L3869), `write_bits` (L3943), `write_zeroes` (L3962), `write_byte` (L4047), `write_bytes` (L4075), `write_u32_le` (L4106), `write_signed_bits` (L4131), `write_signed_bits_i64` (L4168), `write_unary_unsigned` (L4201), `write_utf8_u32` (L4227), `write_utf8_u64` (L4293), `write_rice_signed` (L4371), `write_rice_partition_at` (L4664), `write_rice_partition` (L4691), `write_rice_block` (L4733).
- **Key Proof Lemmas**: `lemma_bytes_to_bits_push` (L517), `lemma_bytes_to_bits_concat` (L536), `lemma_uint_to_bits_roundtrip` (L617), `lemma_bits_to_nat_injective` (L656), `lemma_signed_i32_roundtrip` (L809), `lemma_signed_i64_roundtrip` (L849), `lemma_u32_le_roundtrip` (L1229), `lemma_utf8_u32_bijection_spec` (L1472), `lemma_utf8_u64_bijection_spec` (L1491), `lemma_bytes_to_bits_injective` (L4943), `lemma_bitreader_wf_facts` (L4981), `lemma_bitwriter_wf_facts` (L4997).

### 5.5 `rust/flac-core/src/channels.rs` (`1,799` LOC — Q1/Q2, `0` `unsafe`, `0` `external_body`)
- **Public Enum**: `ChannelAssignment` (L23: `channels`, `is_side_channel`, `subframe_bps`, `from_frame_header_code`, `to_frame_header_code`).
- **Exact 12 Public `exec fn`s**:
  - Stereo decorrelation: `encode_stereo_i32` (L466), `decode_stereo_i32` (L585), `encode_stereo_i64` (L724), `decode_stereo_i64` (L817).
  - Wasted-bits shift/unshift (incl. 33-bit side): `count_wasted_bits_i32` (L1011), `count_wasted_bits_i64` (L1072), `count_wasted_bits_side33` (L1135), `apply_wasted_bits_i32` (L1206), `unapply_wasted_bits_i32` (L1248), `apply_wasted_bits_i64` (L1290), `unapply_wasted_bits_i64` (L1334), `unapply_wasted_bits_i32_to_i64` (L1381).
- **Key Proof Lemmas (13)**: `lemma_stereo_encode_decode_int` (L204), `lemma_stereo_decode_encode_int` (L226), `lemma_i64_shr1_and_lsb` (L255), `lemma_mid_shifted_bitvec_i64` (L276), `lemma_stereo_range_4_to_32` (L298), `lemma_wasted_bits_transfer_i32` (L354), `lemma_wasted_bits_transfer_i64` (L369), `lemma_wasted_bits_lt_bps_i64` (L386), `lemma_wasted_bits_i32_to_i64_roundtrip` (L420), `lemma_stereo_i32_roundtrip` (L1416), `lemma_stereo_i64_roundtrip` (L1455), `lemma_wasted_bits_i32_roundtrip` (L1494), `lemma_wasted_bits_i64_roundtrip` (L1514).

### 5.6 `rust/flac-core/src/predictors.rs` (`4,534` LOC — Q2, `0` `unsafe`, `0` `external_body`)
- **Public `exec fn`s (16 + 1 `pub(crate)` kernel)**:
  - FIXED (`0..=4`): `fixed_compute_residual_wide` (L443), `fixed_compute_residual_i32` (L692), `fixed_compute_residual_i64` (L953), `fixed_restore_signal_wide` (L1230), `fixed_restore_signal_i32` (L1264), `fixed_restore_signal_i64` (L1559).
  - LPC bounds helpers: `lpc_max_prediction_value_before_shift` (L1909), `lpc_max_prediction_before_shift_bps` (L1945), `lpc_max_residual_bps` (L1982).
  - LPC (`1..=32`, scalar + AVX2 `Vec8I32` SIMD): `lpc_compute_residual_wide` (L2051), `lpc_compute_residual_i64` (L2192), `pub(crate) lpc_compute_residual_simd_kernel` (L2751), `lpc_compute_residual_simd` (L3014), `lpc_compute_residual_i32` (L3082), `lpc_restore_signal_wide` (L3251), `lpc_restore_signal_i32` (L3430), `lpc_restore_signal_i64` (L3762).
- **Key Proof Lemmas (19 listed of 25 total `pub proof fn`s in file)**: `lemma_i64_shr1` (L141), `lemma_i64_shr_is_arith_shr_int` (L155), `lemma_i32_shr_is_arith_shr_int` (L188), `lemma_arith_shr_abs_bound` (L201), `lemma_neg_shr_is_ceil_div_pow2` (L218), `lemma_lpc_dot_l1_bound` (L301), `lemma_lpc_dot_uniform_bound` (L335), `lemma_lpc_64bit_overflow_free` (L391), `lemma_fixed_invertible_prefix` (L3945), `lemma_fixed_roundtrip_i32` (L3979), `lemma_fixed_roundtrip_i64` (L4013), `lemma_lpc_invertible_prefix` (L4047), `lemma_lpc_roundtrip_i32` (L4082), `lemma_lpc_roundtrip_i64` (L4118), `lemma_lpc_paths_bit_exact_equiv` (L4155 — proves AVX2 `Vec8I32` SIMD, scalar `i32`, and wide `i64` LPC paths are bit-exact), `lemma_fixed_compute_restore_live_{i32,i64}` (L4181, L4208), `lemma_lpc_compute_restore_live_{i32,i64}` (L4238, L4268).

### 5.7 `rust/flac-core/src/format.rs` (`11,006` LOC — Q1, `0` `unsafe`, `0` `external_body`)
- **Public Types & Codec Entrypoints**:
  - Stream sync & metadata: `write_stream_sync` (L168), `read_stream_sync` (L180), `MetadataBlockType` (L200), `MetadataBlockHeader::{encode, decode}` (L285–328), `StreamInfo::{md5_is_zero, encode, decode}` (L455–528), `Application::{encode, decode}` (L643–670), `SeekPoint` (L704), `SeekTable::{is_legal, sort, encode, decode}` (L737–1314, verified heapsort + dedup + canonical placeholders), `utf8_char_len` (L1384), `VorbisComment::{entry_name_is_legal, entry_value_is_legal, entry_is_legal, byte_length, encode, decode}` (L1486–1624), `CueSheetIndex`/`CueSheetTrack`/`CueSheet::{is_legal, cddb_id, byte_length, encode, decode}` (L1729–1978), `PictureType`/`Picture::{is_legal, byte_length, encode, decode}` (L2174–2373), `MetadataBlock::{block_type, byte_length, encode, decode}` (L2513–2634).
  - Subset & Rice order validators: `sample_rate_is_valid` (L2917), `sample_rate_is_subset` (L2922), `blocksize_is_subset` (L2927), `bits_per_sample_is_subset` (L2932), `is_subset_stream` (L2940), `max_rice_partition_order_from_blocksize` (L2961), `max_rice_partition_order_for_predictor` (L2983), `is_subset_frame_header` (L3322).
  - Frame & subframe codecs: `FrameNumber` (L3010), `FrameHeader::{encode, decode}` (L3018–4231), `FrameFooter::{encode, decode}` (L4429–4529), `SubframeType`/`SubframeHeader::{encode, decode}` (L4629–4769), `ResidualCoding`/`VerbatimSamples`/`SubframeData`/`Subframe::{subframe_type, encode, decode}` (L4891–6069), `sample_fits_signed_i64` (L5365), `samples_fit_signed_i32` (L5386), `samples_fit_signed_i64` (L5432), `SubframePlan` (L7343), `DecodedFrame` (L7367), `build_subframe_i32` (L8155), `build_subframe_i64` (L8420), `reconstruct_subframe_i32` (L8685), `reconstruct_subframe_i64` (L9017), `encode_frame` (L9668 — staged atomic rollback + non-vacuous liveness), `decode_frame` (L10341).
- **Key Proof Lemmas**: `lemma_subset_sample_rate_self_contained` (L2795), `lemma_subset_bps_self_contained` (L2812), `lemma_subset_stream_soundness` (L2824), `lemma_frame_header_valid_facts` (L3256), `lemma_subset_frame_header_soundness` (L3304), `lemma_signed_i64_fits_as_i32` (L5075), `lemma_rice_block_bits_len_ge_10` (L5141), `lemma_subframe_reconstructs_{i32,i64}_equiv` (L7518, L7546), `lemma_stereo_{i32,i64}_fits_from_pcm` (L7705, L7744), `lemma_subframes_bits_prefix_tail` (L8033).

### 5.8 `rust/flac-core/src/fp_kernels.rs` (`1,160` LOC — Q3, `0` `unsafe`, `0` `external_body`)
- **Explicit Option R1 §3.4 Verification Boundary**:
  - `Vec8F32` is **opaque** in Verus (`simd_f32.rs` defines no floating-point lane-value specs).
  - Accordingly, **Verus proves 0-gap memory/bounds safety, loop termination (`decreases`), and atomic error rollback** (`Err` leaves output buffers unmodified) across all 16 public FP kernels (`25` `#[cfg_attr(verus_only, verus_verify)]` items).
  - Verus does **not** prove IEEE-754 floating-point lane arithmetic or AVX2+FMA vs scalar FP equivalence. Those properties are verified across the Option R1 seam by:
    1. **Standalone Gappa `1.4.1`** (`proofs/gappa/*.g`): strict half-ULP unit rounding bounds (§6).
    2. **Lean 4 `v4.36.0` + `FloatLib v4.3.0` + `Mathlib`** (`proofs/lean/FlacLean/{FpDspBounds,HexConstants}.lean`): `isFinite`, $\ell_2$/Cauchy-Schwarz/IIR/limiter error bounds, and `424` verified IEEE-754 hex constants (§9).
    3. **Runtime differential tests & locked golden FNV-1a digests** (`tests/option_r1_contracts.rs`): AVX2+FMA vs scalar Boldo–Melquiond bit-exactness across both targets (§7).
    4. **Machine-code `objdump -dr --demangle` gate** (`proofs/tier1_gate.sh` Step 4): explicit `vfm*` / `vfm*ps` FMA emission and `0` bounds panics in all `f32` hot loops (§8).
- **Public Structs (4)**: `BiquadCoeffsF32` (L704), `BiquadStateF32` (L715), `BiquadCoeffsF64` (L725), `BiquadStateF64` (L736).
- **Exact 16 Public `exec fn`s**:
  - Software / explicit `f64` FMA (2): `fma_f64_soft` (L157), `fma_f64` (L303).
  - Apodization windows (4): `apply_window_f32` (L321), `apply_window_f64` (L367), `apply_window_i32_to_f32` (L399), `apply_window_i64_to_f32` (L435).
  - Autocorrelation (3): `autocorrelate_f32` (L522), `autocorrelate_f64` (L559), `autocorrelate_f32_to_f64` (L610).
  - FIR dot product (2): `fir_dot_f32` (L659), `fir_dot_f64` (L673).
  - Biquad & DF1 IIR filters (5): `biquad_step_f32` (L746), `biquad_filter_f32` (L772), `biquad_step_f64` (L802), `biquad_filter_f64` (L828), `iir_df1_step_f64` (L872).

### 5.9 `rust/flac-core/src/verus_proofs.rs` (`786` LOC — Exact All 16 Items)
All 16 items (`#![cfg(verus_only)]`, `0` `unsafe`, `0` `external_body`, `0` shadow models — every theorem and witness invokes real production `flac_core` functions directly):

| # | Line | Kind | Exact Item Name | Role / Proven Statement |
|---:|---:|---|---|---|
| 1 | `L54` | `pub fn` | `theorem_frame_header_roundtrip` | Theorem 1: `FrameHeader::encode` -> `FrameHeader::decode` round-trip, exact CRC-8, exact bitstream exhaustion |
| 2 | `L88` | `pub fn` | `theorem_subframe_roundtrip_i32` | Theorem 2: `i32` subframe pipeline (`bps` `1..=32`, Constant/Verbatim/Fixed `0..=4`/LPC `1..=32` AVX2 SIMD + wasted bits) lossless + liveness |
| 3 | `L130` | `pub fn` | `theorem_subframe_roundtrip_i64` | Theorem 3: 33-bit `i64` stereo side subframe pipeline (`bps` `1..=33`) lossless + liveness |
| 4 | `L177` | `pub fn` | `theorem_frame_encode_decode_roundtrip` | Theorem 4: End-to-end FLAC frame codec (`encode_frame` -> `decode_frame`) losslessness + liveness |
| 5 | `L249` | `pub fn` | `theorem_frame_roundtrip_live` | Theorem 5: General unconditional end-to-end frame round-trip liveness |
| 6 | `L273` | `pub fn` | `theorem_frame_roundtrip_verbatim_liveness` | Theorem 5b: Mono verbatim liveness delegating to real `encode_frame` via `theorem_frame_roundtrip_live` |
| 7 | `L326` | `pub fn` | `theorem_frame_md5_composition` | Theorem 6: End-to-end frame codec + `Md5Hasher::update_samples` MD5 integrity composition + liveness |
| 8 | `L392` | `pub fn` | `theorem_subset_frame_roundtrip_self_contained` | Corollary 7: Streamable Subset self-contained round-trip (`stream_info = None`) |
| 9 | `L417` | `pub fn` | `theorem_lpc_simd_vs_scalar_bit_exact` | Corollary 8: LPC AVX2 `Vec8I32` SIMD vs scalar `i32` vs wide `i64` bit-exact equivalence |
| 10 | `L457` | `proof fn` | `lemma_wasted0_i32` | Helper lemma: `has_wasted_bits_i32(v, 0)` |
| 11 | `L465` | `proof fn` | `lemma_wasted0_i64` | Helper lemma: `has_wasted_bits_i64(v, 0)` |
| 12 | `L473` | `proof fn` | `lemma_even_i32_wasted1` | Helper lemma: even `i32` has 1 wasted bit (`v == 2 * half`) |
| 13 | `L487` | `proof fn` | `lemma_even_i64_wasted1` | Helper lemma: even `i64` has 1 wasted bit (`v == 2 * half`) |
| 14 | `L503` | `pub fn` | `witness_midside_16bit_lpc_simd_fixed_wasted1` | Non-vacuous concrete witness (`0` `requires`): MidSide 16-bit LPC SIMD + Fixed + wasted=1 via real `encode_frame` -> `decode_frame` |
| 15 | `L609` | `pub fn` | `witness_leftside_32bit_side33_constant_verbatim_wasted1` | Non-vacuous concrete witness (`0` `requires`): LeftSide 32-bit + 33-bit side Constant + Verbatim + wasted=1 |
| 16 | `L674` | `pub fn` | `witness_rightside_16bit_rice2_and_independent_fixed0_escaped0` | Non-vacuous concrete witness (`0` `requires`): RightSide 16-bit Rice2 + Independent Fixed0 + escaped partition 0 |

---

## 6. Standalone Gappa 1.4.1 Unit Half-ULP Proofs (`proofs/gappa/*.g`)

**Installed Tool**: `Gappa 1.4.1` (`/usr/bin/gappa`, Ubuntu `1.4.1-1`).  
**Consistency & Timing**: All `4/4` scripts exit `0` with `0` warnings/errors in `~0.16s` total (`window_mul_f32.g` `10ms`, `fir_tap_fma_f32.g` `19ms`, `autocorr_fma_f32.g` `23ms`, `biquad_fma_f64.g` `82ms`), and all `4/4` reject the contradiction goal `0 in [1, 2]` with exit code `1` (proving hypotheses are consistent and non-vacuous).

### 6.1 Verbatim Proof Summary Table

| Script (`proofs/gappa/`) | Target Rust Function(s) (`rust/flac-core/src/fp_kernels.rs`) | IEEE-754 Format (`@rnd`) | Exact Input Intervals | Exact Proven Error Bound(s) (Gappa Literal / Power of 2 / Decimal) | Exact Unfused Comparison Bound(s) | Exact Proven Output Enclosure(s) |
|---|---|---|---|---|---|---|
| `proofs/gappa/window_mul_f32.g` | `flac_core::fp_kernels::apply_window_f32` (L321; `Vec8F32::mul` / `input[i] * window[i]`) | `float<ieee_32, ne>` (binary32 RNE) | `x in [-1, 1]`, `w in [-1, 1]`, `x24 in [-8388608, 8388608]` ($\|x_{24}\| \le 2^{23}$) | 1. Normalized: `\|p_norm - M_norm\| <= 1b-25` = $2^{-25} \approx 2.980232 \times 10^{-8}$<br>2. 24-bit PCM: `\|p_pcm24 - M_pcm24\| <= 1b-2` = $2^{-2} = 0.25$ | N/A (single multiply; exact 0.5-ULP bound) | `p_norm in [-1, 1]`, `p_pcm24 in [-8388608, 8388608]` |
| `proofs/gappa/autocorr_fma_f32.g` | `flac_core::fp_kernels::autocorrelate_f32` (L522; `Vec8F32::fmadd` / `fma_f32`) | `float<ieee_32, ne>` (binary32 RNE) | `x in [-1, 1]`, `y in [-1, 1]`, `acc1 in [-1, 1]`, `acc in [-65535, 65535]` | 1. Unit acc: `\|r_fma1 - M1\| <= 1b-24` = $2^{-24} \approx 5.960464 \times 10^{-8}$<br>2. Max-blocksize acc: `\|r_fma - M\| <= 1b-9` = $2^{-9} = 0.001953125$ (`1.953125e-3`) | 1. Unit acc: `\|r_unfused1 - M1\| <= 3b-25` = $3 \cdot 2^{-25} \approx 8.940697 \times 10^{-8}$ (50% looser)<br>2. Max-blocksize: `\|r_unfused - M\| <= 65537b-25` = $65537 \cdot 2^{-25} \approx 1.953155 \times 10^{-3}$ | `r_fma1 in [-2, 2]`, `r_fma in [-65536, 65536]` |
| `proofs/gappa/fir_tap_fma_f32.g` | `flac_core::fp_kernels::fir_dot_f32` (L659; `Vec8F32::fmadd` / `fma_f32`, ReplayGain 16-tap FIR `F44_0..F44_3`) | `float<ieee_32, ne>` (binary32 RNE) | `c in [-4, 4]`, `x in [-1, 1]`, `acc_first in [-4, 4]`, `acc in [-64, 64]` (16-tap envelope: $16 \times 4 = 64$) | 1. First-tap: `\|r_fma_first - M_first\| <= 1b-22` = $2^{-22} \approx 2.384186 \times 10^{-7}$<br>2. 16-tap acc: `\|r_fma - M\| <= 1b-18` = $2^{-18} \approx 3.814697 \times 10^{-6}$ | 1. First-tap: `\|r_unfused_first - M_first\| <= 3b-23` = $3 \cdot 2^{-23} \approx 3.576279 \times 10^{-7}$ (50% looser)<br>2. 16-tap acc: `\|r_unfused - M\| <= 33b-23` = $33 \cdot 2^{-23} \approx 3.933907 \times 10^{-6}$ | `r_fma_first in [-8, 8]`, `r_fma in [-68, 68]` |
| `proofs/gappa/biquad_fma_f64.g` | `flac_core::fp_kernels::biquad_step_f64` (L802, used by `biquad_filter_f64` L828) & `flac_core::fp_kernels::iir_df1_step_f64` (L872, order = 2) | `float<ieee_64, ne>` (binary64 RNE) | `x0, x1, x2 in [-1, 1]`, `y1, y2 in [-2, 2]`, `b0, b2, a2 in [-1, 1]`, `b1, a1 in [-2, 2]` | 1. Exact negation: `\|na1 - (-a1)\| <= 0`, `\|na2 - (-a2)\| <= 0`<br>2. `biquad_step_f64`: `\|y_biquad - M_y\| <= 33b-54` = $33 \cdot 2^{-54} \approx 1.831868 \times 10^{-15}$<br>3. `iir_df1_step_f64` (order 2): `\|y_df1 - M_y\| <= 37b-54` = $37 \cdot 2^{-54} \approx 2.053913 \times 10^{-15}$ | Reference note in script comment (L13, not a Gappa goal): unfused binary64 mul+add is `42 * 2^-54 = 21 * 2^-53` ($\approx 2.331468 \times 10^{-15}$) | `y_biquad in [-10, 10]`, `y_df1 in [-10, 10]` |

### 6.2 Exact Arithmetic Reference Table

| Gappa Binary Literal | Exact Power-of-2 Expression | Scientific Notation | Decimal Value | Script Location |
|---|---|---|---|---|
| `1b-25` | $2^{-25}$ | `2.980232238770e-08` | `0.0000000298...` | `window_mul_f32.g:24` |
| `1b-2` | $2^{-2}$ | `2.500000000000e-01` | `0.25` | `window_mul_f32.g:25` |
| `1b-24` | $2^{-24}$ | `5.960464477539e-08` | `0.0000000596...` | `autocorr_fma_f32.g:33` |
| `3b-25` | $3 \cdot 2^{-25}$ | `8.940696716309e-08` | `0.0000000894...` | `autocorr_fma_f32.g:34` |
| `1b-9` | $2^{-9}$ | `1.953125000000e-03` | `0.001953125` | `autocorr_fma_f32.g:35` |
| `65537b-25` | $65537 \cdot 2^{-25}$ | `1.953154802322e-03` | `0.0019531548...` | `autocorr_fma_f32.g:36` |
| `1b-22` | $2^{-22}$ | `2.384185791016e-07` | `0.0000002384...` | `fir_tap_fma_f32.g:36` |
| `3b-23` | $3 \cdot 2^{-23}$ | `3.576278686523e-07` | `0.0000003576...` | `fir_tap_fma_f32.g:37` |
| `1b-18` | $2^{-18}$ | `3.814697265625e-06` | `0.0000038147...` | `fir_tap_fma_f32.g:34` |
| `33b-23` | $33 \cdot 2^{-23}$ | `3.933906555176e-06` | `0.0000039339...` | `fir_tap_fma_f32.g:35` |
| `33b-54` | $33 \cdot 2^{-54}$ | `1.831867990632e-15` | — | `biquad_fma_f64.g:54` |
| `37b-54` | $37 \cdot 2^{-54}$ | `2.053912595557e-15` | — | `biquad_fma_f64.g:55` |

---

## 7. Option R1 Six Mandatory Numerical & Compiler Contracts (§4 / `SPECS.md` §3) Traceability Matrix

### 7.1 Contracts #1–#6 Compliance Matrix

| # | Contract Name | Rust Enforcement (`rust/flac-core/src/`) | `option_r1_contracts.rs` Witness Test(s) | `proofs/tier1_gate.sh` Step | `proofs/tier2_lean_gate.sh` / Lean 4 Enforcement |
|---|---|---|---|---|---|
| **#1** | **Zero Fast-Math** (No algebraic reassociation; preserve signed zeros, NaNs, infinities) | Zero unstable fast-math intrinsics (`fadd_fast`, `fmul_fast`, `fsub_fast`, `fdiv_fast`, `frem_fast`, `fast_math`) across all 20 `.rs` files; strict IEEE-754 Rust semantics (`rustc 1.100.0`). | `test_contract1_zero_fast_math` (L206) | **Step 0** (L231–234): comment-stripped scan forbidding fast-math intrinsics across all `.rs` files under `rust/`; **Step 3** (L407–421): dual strict `clippy -D warnings` + scalar/AVX2 release tests. | Tier-2 models exact IEEE-754 binary32/64 rounding via `FloatLib v4.3.0`. |
| **#2** | **No Implicit FMA Contraction & Explicit FMA Only** (`FP_CONTRACT OFF`) | Rust never auto-contracts `a * b + c`. Explicit single-rounding FMA only via `simd_f32::Vec8F32::{fmadd,fmsub,fnmadd}` (`_mm256_fmadd_ps`/`_mm256_fmsub_ps`/`_mm256_fnmadd_ps`), `simd_f32::fma_f32` (`_mm_fmadd_ss` on `+fma` / `#![no_std]` Boldo–Melquiond `fma_f32_soft` fallback), and `fp_kernels::fma_f64` (unconditionally delegating to pure-safe `#![no_std]` `fma_f64_soft`). | `test_contract2_fp_contract_off_and_explicit_fma` (L287), `test_fp_kernels_gappa_bounds_and_fma_contracts` (L1667), `test_golden_fnv1a_fp_f32_and_f64` (L755) | **Step 2** (L379–393): Gappa proves single-rounding FMA bounds (`autocorr_fma_f32.g`, `fir_tap_fma_f32.g`, `biquad_fma_f64.g`); **Step 3** (L413–421): runs witness under both scalar & `+avx2,+fma,+bmi2`; **Step 4** (L512–514): `objdump -dr --demangle` verifies `vfm*` / packed `vfm*ps` FMA floors on `autocorrelate_f32` (`>=4` packed), `biquad_filter_f32` (`>=4` scalar/vector), `fir_dot_f32` (`>=4` packed). | `FlacLean.FpDspBounds` models explicit single-rounding FMA (`binary32_isFinite_fma`, `binary64_isFinite_fma`, `autocorr_fma_step_binary{32,64}_spec`, `modelFmaFold_finite_and_error`, `biquadStepF64_finite_and_error`, `iirDf1StepF64_finite_and_error`) vs unfused (`iirUnfusedStepF64_finite_and_error`). |
| **#3** | **Strict IEEE-754 Binary32/64 Precision** (RNE tie-to-even, no x87 80-bit double rounding) | x86-64 SSE/AVX IEEE-754 `f32`/`f64` native ABI; no x87 80-bit registers (`rustc 1.100.0` x86-64 target). | `test_contract3_strict_ieee754_precision` (L329) | **Step 2** (L379–393): Gappa `@rnd = float<ieee_32, ne>` & `float<ieee_64, ne>`; **Step 3** (L413–421): runs binary32 (`2^-25`/`2^-24` tie-to-even) & binary64 (`2^-54` + x87 double-rounding killer) witnesses under scalar & AVX2 release builds. | `FlacLean.FpDspBounds` proves exact IEEE-754 `Binary32`/`Binary64` `unitRoundoff` & `posMaxFinite` properties (`unitRoundoff_binary{32,64}_eq`, `posMaxFinite_binary{32,64}_eq`). |
| **#4** | **Strict IEEE-754 Subnormals (`MXCSR = 0x0000_1F80`, FTZ=0, DAZ=0, RC=00 RNE)** | `ffi.rs` enforces `(mxcsr & MXCSR_CONTROL_MASK) == MXCSR_EXPECTED_CONTROL` (`0xFFFF_FFC0` / `0x0000_1F80`) via `stmxcsr` (`flac_rs_get_mxcsr`, `flac_rs_check_mxcsr`, `is_mxcsr_control_valid`, returning `FLAC_RS_ERR_MXCSR = -6` on violation) at every Q4 FP FFI entry point; pure `fp_kernels` preserve subnormals without FTZ/DAZ. | `test_contract4_subnormals_and_mxcsr` (L364) | **Step 3** (L416–421): runs `--all-features` (`ffi` enabled) under both scalar & `+avx2,+fma,+bmi2`, checking hardware `MXCSR` before/after sticky PE/UE flags and `1e-40_f32` / `1e-310_f64` subnormal preservation across all 9 `f32`/`f64` `fp_kernels`. | `FlacLean.FpDspBounds` includes exact subnormal underflow error terms (`underflowError_binary32_eq`, `underflowError_binary64_eq`) under IEEE-754 RNE without FTZ/DAZ. |
| **#5** | **Machine-Verified Hex Constant Tables** (`f32::from_bits` / `f64::from_bits` + Lean `FloatLib` `Model.ofFields` + `toBits32`/`toBits64`) | Enforced in `flac-encoder` (M3 apodization windows) & `flac-share` (M4 ReplayGain 1.0 Yule-Walker + Butterworth IIR & scalar constants) using exact bit literals synced to `proofs/VERIFIED_HEX_CONSTANTS.json` (`424` verified constants: `394` `f64` + `30` `f32`). | *(Verified by Tier-2 automated 3-way & Rust-vs-Lean sync gates rather than Tier-1 unit test; `flac-core` carries no window/ReplayGain constant tables.)* | N/A (Tier-2 responsibility per Option R1 §6.1 / `SPECS.md` §7). | **M6 Complete**: `FlacLean.HexConstants` (`54` public theorems via `FloatLib v4.3.0` `Model.ofFields` + `toBits64`/`toBits32` & `Mathlib` `Real.cos`), exported to `proofs/VERIFIED_HEX_CONSTANTS.json`; **`proofs/tier2_lean_gate.sh` Step 3** (3-way sync: `VERIFIED_HEX_CONSTANTS.json` <-> upstream C `window.c`/`replaygain_analysis.c` <-> `FlacLean/HexConstants.lean`) and **Step 4** (Rust-vs-Lean sync on `rust/flac-encoder/src/` & `rust/flac-share/src/` — `SKIP` while stubbed in M1, hard gate once populated in M3/M4). |
| **#6** | **$\ell_2$/Energy Scaling & `objdump -dr --demangle` Disassembly Gate** (`0` bounds panics + SIMD/FMA emission floors + no `#[inline(always)]`+`#[target_feature]`) | Bounds-check-free verified hot loops across `flac-core` (`simd_i32`, `simd_f32`, `predictors`, `checksum`, `bitstream`, `channels`, `format`, `fp_kernels`), compiled with `-C opt-level=3 -C target-feature=+avx2,+fma,+bmi2` (never combining `#[inline(always)]` with `#[target_feature]`). | `test_lpc_simd_vs_scalar_bit_exact_and_restore_all_orders` (L1634), `test_fp_kernels_gappa_bounds_and_fma_contracts` (L1667), all 9 Suite E golden FNV-1a digests | **Step 4** (L427–579): `objdump -dr --demangle` on **BOTH** Verus AVX2 `.rlib` (`385` syms) and Cargo release AVX2 `.rlib` (`123` syms) — `0` bounds/slice panics on all 22 hot-loop/codec symbols, `0` panics crate-wide across all 9 Q1/Q2/frame-codec modules, frozen `fp_kernels` cold `f64` `<= 2` (`0` in all `f32` hot loops), plus `vpmulld`/`vfm*`/`vfm*ps`/`vmulps` floors. | **M6 Complete**: `FlacLean.FpDspBounds` proves $O(1)$-size $\ell_2$/Cauchy-Schwarz/energy bounds for $N \le 65535$ (`cauchy_schwarz_dot_le`, `autocorr_lag_abs_sum_le_energy`, `autocorr_lag_abs_le_autoc0`, `autocorrLagFma64_finite_and_energy_bound`, `autocorrLagFma64_specs_relative_bound`, `autocorrLagFma32_finite_and_energy_bound`, plus Butterworth/Yule-Walker IIR & `tanh` hard limiter); **`proofs/tier2_lean_gate.sh` Steps 0–2** (`lake build` + `#print axioms` + `Lean.collectAxioms` standard-3-axiom reflection audit). |

### 7.2 Complete Catalog of All 23 `option_r1_contracts.rs` Tests (`#![forbid(unsafe_code)]`, `1,774` LOC)

| # | Suite | Line | Exact `#[test] fn` Name | Coverage Summary |
|---:|---|---:|---|---|
| 1 | **Suite A** (Contract #1) | L206 | `test_contract1_zero_fast_math` | Signed zeros (`-0.0`/`+0.0` in `f32`/`f64`/`Vec8F32::neg`/`apply_window_f32`), NaN propagation & non-reflexivity (incl. `fma_f32`/`fma_f64`), infinities, true non-associativity in `f32` & `f64`. |
| 2 | **Suite B** (Contract #2) | L287 | `test_contract2_fp_contract_off_and_explicit_fma` | `a = 1 + 2^-23` (`0x3f80_0001`), `b = 1 - 2^-23` (`0x3f7f_fffe`), `c = -1.0`: unfused `a*b+c == 0x0000_0000`, `fma_f32`/`fma_f32_soft`/`Vec8F32::{fmadd,fmsub}` == `0xa880_0000` (`-2^-46`), `Vec8F32::fnmadd` == `0x2880_0000`, `Vec8F32::mul().add()` == `0x0000_0000`; plus `f64` witness `1 ± 2^-52` (`fma_f64`/`fma_f64_soft` == `0xb970_0000_0000_0000`). |
| 3 | **Suite C** (Contract #3) | L329 | `test_contract3_strict_ieee754_precision` | Binary32 excess-precision detector (`2^-25`), binary32 RNE tie-to-even (`2^-24`), binary64 excess-precision detector (`2^-54`), binary64 x87 80-bit double-rounding killer (`0x3ff0_0000_0000_0001 + 0x3c9f_ffff_ffff_fffe == 0x3ff0_0000_0000_0001`). |
| 4 | **Suite D** (Contract #4) | L364 | `test_contract4_subnormals_and_mxcsr` | `#[cfg(feature = "ffi")]` hardware `MXCSR` control validation (`flac_rs_check_mxcsr() == FLAC_RS_OK`, `(raw & 0xFFFF_FFC0) == 0x0000_1F80` before & after sticky PE/UE flags); `1e-40_f32` subnormals through all 4 `f32` `fp_kernels` (`len=17`); `1e-310_f64` subnormals through all 5 `f64` `fp_kernels` (`apply_window_f64`, `autocorrelate_f64`, `biquad_filter_f64`, `iir_df1_step_f64`, `fir_dot_f64`). |
| 5 | **Suite E** (Golden FNV-1a) | L509 | `test_golden_fnv1a_crc` | Locks `GOLDEN_CRC_FNV1A` across `crc8`, `crc16`, `crc16_update_slice`, `crc16_update` (`len 0..=63` + `4096`). |
| 6 | **Suite E** (Golden FNV-1a) | L540 | `test_golden_fnv1a_md5` | Locks `GOLDEN_MD5_FNV1A` across `Md5Hasher::update_samples` for `bps ∈ {4,8,12,16,20,24,32}`, `nch ∈ {1,2,6,8}`, single-shot vs chunked equivalence. |
| 7 | **Suite E** (Golden FNV-1a) | L570 | `test_golden_fnv1a_rice` | Locks `GOLDEN_RICE_FNV1A` across `Rice`/`Rice2`, `porder 0..=4` (incl. empty partition 0 at `porder=4, bs=64, pred_ord=4`), `Escaped(0)`, `Escaped(9)`, normal Rice. |
| 8 | **Suite E** (Golden FNV-1a) | L629 | `test_golden_fnv1a_fixed` | Locks `GOLDEN_FIXED_FNV1A` across FIXED orders `0..=4`, `i32`/`wide`/`i64` compute equality & exact restore. |
| 9 | **Suite E** (Golden FNV-1a) | L664 | `test_golden_fnv1a_lpc` | Locks `GOLDEN_LPC_FNV1A` across LPC orders `1..=32` (extra lengths `{0,7,8,9,37}` at `order=12`), `simd`/`i32`/`wide`/`i64` equality & restore. |
| 10 | **Suite E** (Golden FNV-1a) | L701 | `test_golden_fnv1a_stereo` | Locks `GOLDEN_STEREO_FNV1A` across all 29 bit depths `4..=32` (`i32` for `4..=31`, `i64` for `32`), all 4 `ChannelAssignment` modes. |
| 11 | **Suite E** (Golden FNV-1a) | L755 | `test_golden_fnv1a_fp_f32_and_f64` | Locks BOTH `GOLDEN_FP_F32_FNV1A` (`apply_window_f32`, `autocorrelate_f32`, `biquad_filter_f32`, `fir_dot_f32`) and `GOLDEN_FP_F64_FNV1A` (`apply_window_f64`, `autocorrelate_f64`, `autocorrelate_f32_to_f64`, `biquad_filter_f64`, `iir_df1_step_f64`, `fir_dot_f64`) at `n ∈ {17, 129}` — bit-exact across scalar & AVX2+FMA+BMI2. |
| 12 | **Suite E** (Golden FNV-1a) | L843 | `test_golden_fnv1a_frame_wire` | Locks `GOLDEN_FRAME_WIRE_FNV1A` across wire-encoded FLAC frames (`MidSide` 16-bit LPC+FIXED with wasted bits; `Independent(3)` 24-bit Constant+Verbatim+Fixed(0)+Escaped(10)) & decode parity. |
| 13 | **Suite F** (Format/Adversarial) | L928 | `test_frame_roundtrip_all_subframe_types_and_channel_assignments` | End-to-end `encode_frame` -> `decode_frame` + MD5 + corrupted CRC-16/header rejection across Constant, Fixed, LPC, Independent(3), LeftSide, RightSide, MidSide. |
| 14 | **Suite F** (Format/Adversarial) | L1005 | `test_frame_roundtrip_32bit_stereo_33bit_side_and_extremes` | 32-bit stereo with `i32::MIN`/`i32::MAX` (33-bit side channel) across LeftSide/RightSide/MidSide (Verbatim + Fixed(1)). |
| 15 | **Suite F** (Format/Adversarial) | L1071 | `test_frame_roundtrip_all_29_bit_depths_4_to_32` | Exhaustive roundtrip + MD5 across every bit depth `4..=32` (mono + LeftSide/RightSide/MidSide). |
| 16 | **Suite F** (Format/Adversarial) | L1157 | `test_frame_roundtrip_fixed0_and_lpc_shift0` | Edge cases `Fixed(order=0)` and `Lpc(quantization_level=0)`. |
| 17 | **Suite F** (Format/Adversarial) | L1187 | `test_exhaustive_metadata_blocks_roundtrip` | `StreamInfo` `total_samples >= 2^36 => 0`, `SeekTable::sort() -> is_legal()`, `VorbisComment::entry_is_legal`, `CueSheet` CD-DA + `cddb_id()`, `"fLaC"` stream sync + all 7 block types + `Unknown(42)` + all 21 `PictureType` (`0..=20`). |
| 18 | **Suite F** (Format/Adversarial) | L1330 | `test_out_of_range_pcm_rejected` | Out-of-range PCM rejection (`Err(CoreError::OutOfBounds)`) across Constant/Verbatim/Fixed/LPC, MidSide, and 33-bit `i64`. |
| 19 | **Suite F** (Format/Adversarial) | L1413 | `test_bitwriter_atomic_rollback_on_encode_error` | Verifies `encode_frame` and non-byte-aligned `Subframe::encode` leave `BitWriter` bit-for-bit untouched on `Err`. |
| 20 | **Suite F** (Format/Adversarial) | L1493 | `test_adversarial_truncated_corrupt_and_oom_streams` | Full byte-prefix truncation sweep `0..wire.len()`, bad frame sync `0x3FFE`, non-zero footer pad bit, reserved Rice methods `2`/`3`, metadata type `127`, 16 MiB OOM length bomb, `VorbisComment` `u32::MAX` count bomb, invalid UTF-8 lead/continuation bytes, Rice quotient overflow guard (`> 32` zero bits) — all atomic on `BitReader`. |
| 21 | **Suite F** (Format/Adversarial) | L1634 | `test_lpc_simd_vs_scalar_bit_exact_and_restore_all_orders` | Exhaustive `lpc_compute_residual_simd == lpc_compute_residual_i32` + `lpc_restore_signal_i32` across all LPC orders `1..=32`. |
| 22 | **Suite F** (Format/Adversarial) | L1667 | `test_fp_kernels_gappa_bounds_and_fma_contracts` | `apply_window_f32` exact bit match (`n ∈ {0,1,7,8,9,15,16,17,63,64,257}`), `autocorrelate_f32` vs `f64` ref (`< 1e-4`), `biquad_filter_f32` bit-exact match vs `f32::mul_add` ref, `fir_dot_f32` vs `f64` ref (`< 1e-4`), and OOB error checks. |
| 23 | **Suite F** (Format/Adversarial) | L1742 | `test_stereo_decorrelation_extremes_i32_and_i64` | Extreme `±2^30` (`i32` 31-bit) and `i32::MIN/MAX` (`i64` 32-bit) stereo encode/decode bijectivity across LeftSide/RightSide/MidSide. |

### 7.3 All 9 Locked Golden FNV-1a 64-Bit Digests (`option_r1_contracts.rs:497-506`)

Deterministic PRNG seed: `const GOLDEN_SEED: u64 = 0x464C_4143_5F52_3101;` (ASCII `"FLAC_R1\x01"`, L497). All 9 hardcoded constants below are bit-exact identical across portable scalar and `-C opt-level=3 -C target-feature=+avx2,+fma,+bmi2` release builds:

| # | Line | Constant Name | Exact Locked 64-Bit Hex Value | Verified By Test |
|---:|---:|---|---|---|
| 1 | L498 | `GOLDEN_CRC_FNV1A` | `0xb067_f0ce_2e9e_7cd5` | `test_golden_fnv1a_crc` |
| 2 | L499 | `GOLDEN_MD5_FNV1A` | `0xabaa_8bca_e7b9_6e41` | `test_golden_fnv1a_md5` |
| 3 | L500 | `GOLDEN_RICE_FNV1A` | `0xe511_aae3_a764_3b4d` | `test_golden_fnv1a_rice` |
| 4 | L501 | `GOLDEN_FIXED_FNV1A` | `0xc212_4182_c1a3_f50e` | `test_golden_fnv1a_fixed` |
| 5 | L502 | `GOLDEN_LPC_FNV1A` | `0x3e12_35ec_1950_6428` | `test_golden_fnv1a_lpc` |
| 6 | L503 | `GOLDEN_STEREO_FNV1A` | `0xd0f2_a120_381b_809c` | `test_golden_fnv1a_stereo` |
| 7 | L504 | `GOLDEN_FP_F32_FNV1A` | `0xb5f2_369f_4941_b416` | `test_golden_fnv1a_fp_f32_and_f64` |
| 8 | L505 | `GOLDEN_FP_F64_FNV1A` | `0xbac9_bfc9_ba97_e923` | `test_golden_fnv1a_fp_f32_and_f64` |
| 9 | L506 | `GOLDEN_FRAME_WIRE_FNV1A` | `0xed06_1a59_68fe_2cb1` | `test_golden_fnv1a_frame_wire` |

---

## 8. Machine-Code Disassembly Gate (`proofs/tier1_gate.sh` Step 4, `objdump -dr --demangle`)

### 8.1 Tier-1 Gate Steps 0–4 Overview (`proofs/tier1_gate.sh`, `585` LOC)

| Step | Lines | Exact Enforcement & Thresholds |
|---|---|---|
| **Step 0** | L189–297 | Static zero-escape, canonical `proofs/PROOF_INVENTORY.md` path (`! -e PROOF_INVENTORY.md`), zero fast-math intrinsics, comment-stripped token-based TCB caps (`simd_i32` `unsafe<=8` `ext_body<=11`, `simd_f32` `unsafe<=11` `ext_body<=15`, `ffi` `ext_body==0`), and `7/7` downstream crates `#![forbid(unsafe_code)]`. |
| **Step 1** | L302–362 | Dual `verus --compile --edition=2024 --triggers-mode silent` under `-C target-feature=+avx2,+fma,+bmi2` AND portable scalar (skipped under `--avx2-only`), asserting `errors == 0`, `verified >= 900`, and `SCALAR_VERIFIED == AVX2_VERIFIED` (`1,090 == 1,090`). |
| **Step 2** | L367–395 | Standalone Gappa `1.4.1` on all `>= 4` `proofs/gappa/*.g` scripts (`0` errors, `0` warnings). |
| **Step 3** | L400–424 | `cargo check --workspace`, dual strict `clippy -D warnings` (default & `--all-features`), and `cargo test --release -p flac-core` across scalar (`58+23=81`), scalar+`ffi` (`61+23=84`), and AVX2+FMA+BMI2+`ffi` (`61+23=84`). |
| **Step 4** | L429–579 | Dual-`.rlib` `objdump -dr --demangle` audit on **BOTH** the Verus AVX2 `.rlib` (`385` `flac_core::` syms) and the Cargo release AVX2 `.rlib` (`123` `flac_core::` syms). |

- **Exact `PANIC_RE` (`proofs/tier1_gate.sh:438`)**:
  ```text
  panic_bounds_check|panic_const|slice_index|slice_end_index|slice_start_index|index_len_fail|index_order_fail
  ```
- **Exact 9 Q1/Q2/Frame-Codec Modules in Crate-Wide `0`-Panic Sweep (`proofs/tier1_gate.sh:530`)**:
  `bitmath`, `bitstream`, `checksum`, `channels`, `predictors`, `format`, `simd_i32`, `simd_f32`, `verus_proofs`.
- **Transparent Frozen `fp_kernels` Cold-`f64` Accounting (`proofs/tier1_gate.sh:544-568`)**:
  - `rust/flac-core/src/fp_kernels.rs` is a frozen M1b file (`SHA-256: f355710270f116a8505d24c6cc7fad26abedcb3062799e5a9944d4eb44805d54`).
  - All 4 `f32` SIMD/scalar hot loops (`apply_window_f32`, `autocorrelate_f32`, `biquad_filter_f32`, `fir_dot_f32`) and all other non-cold-`f64`-autocorr functions in `fp_kernels` have **`0`** bounds/slice panic relocations (`fp_non_f64_panics == 0`).
  - Only the two cold `f64` autocorrelation helpers (`autocorrelate_f64` and `autocorrelate_f32_to_f64`) contain `2` total bounds-check panic relocations (`2/2` in both Verus AVX2 `.rlib` and Cargo release AVX2 `.rlib`), transparently capped at `<= 2` by Step 4 without weakening the `0`-panic contract on any hot loop or Q1/Q2/frame-codec module.

### 8.2 All 22 Audited Hot-Loop & Frame-Codec Symbols (`proofs/tier1_gate.sh:503-524`)

Instruction regexes in `check_hot_sym` (L470–473): `vpmulld` = `\bvpmulld\b`; `vfma` = `\bvfm(add|sub|nadd|nsub)[0-9]+(ps|ss|pd|sd)\b`; `packed_vfma` = `\bvfm(add|sub|nadd|nsub)[0-9]+ps\b`; `vmulps` = `\bvmulps\b`. Every symbol enforces `insns > 0` and `panics == 0` in BOTH the Verus AVX2 `.rlib` and Cargo release AVX2 `.rlib`:

| # | Line | Demangled Symbol (`flac_core::...`) | Quadrant / Module | Max Bounds Panics | Min `vpmulld` | Min `vfm*` (Any FMA) | Min `vfm*ps` (Packed FMA) | Min `vmulps` |
|---:|---:|---|---|---:|---:|---:|---:|---:|
| 1 | L503 | `flac_core::predictors::lpc_compute_residual_simd_kernel` | Q2 (`predictors`) | `0` | `>= 12` | `0` | `0` | `0` |
| 2 | L504 | `flac_core::predictors::lpc_compute_residual_i32` | Q2 (`predictors`) | `0` | `0` | `0` | `0` | `0` |
| 3 | L505 | `flac_core::predictors::lpc_restore_signal_i32` | Q2 (`predictors`) | `0` | `0` | `0` | `0` | `0` |
| 4 | L506 | `flac_core::predictors::fixed_compute_residual_i32` | Q2 (`predictors`) | `0` | `0` | `0` | `0` | `0` |
| 5 | L507 | `flac_core::predictors::fixed_restore_signal_i32` | Q2 (`predictors`) | `0` | `0` | `0` | `0` | `0` |
| 6 | L508 | `flac_core::checksum::crc16_update_slice` | Q2 (`checksum`) | `0` | `0` | `0` | `0` | `0` |
| 7 | L509 | `flac_core::checksum::md5_transform` | Q2 (`checksum`) | `0` | `0` | `0` | `0` | `0` |
| 8 | L510 | `<flac_core::checksum::Md5Hasher>::update_samples` | Q2 (`checksum`) | `0` | `0` | `0` | `0` | `0` |
| 9 | L511 | `flac_core::fp_kernels::apply_window_f32` | Q3 (`fp_kernels`) | `0` | `0` | `0` | `0` | `>= 4` |
| 10 | L512 | `flac_core::fp_kernels::autocorrelate_f32` | Q3 (`fp_kernels`) | `0` | `0` | `>= 4` | `>= 4` | `0` |
| 11 | L513 | `flac_core::fp_kernels::biquad_filter_f32` | Q3 (`fp_kernels`) | `0` | `0` | `>= 4` | `0` | `0` |
| 12 | L514 | `flac_core::fp_kernels::fir_dot_f32` | Q3 (`fp_kernels`) | `0` | `0` | `>= 4` | `>= 4` | `0` |
| 13 | L515 | `<flac_core::bitstream::BitReader>::read_rice_partition_at` | Q1 (`bitstream`) | `0` | `0` | `0` | `0` | `0` |
| 14 | L516 | `<flac_core::bitstream::BitReader>::read_rice_block_into` | Q1 (`bitstream`) | `0` | `0` | `0` | `0` | `0` |
| 15 | L517 | `flac_core::channels::encode_stereo_i32` | Q2 (`channels`) | `0` | `0` | `0` | `0` | `0` |
| 16 | L518 | `flac_core::channels::decode_stereo_i32` | Q2 (`channels`) | `0` | `0` | `0` | `0` | `0` |
| 17 | L519 | `flac_core::format::encode_frame` | Q1 (`format`) | `0` | `0` | `0` | `0` | `0` |
| 18 | L520 | `flac_core::format::decode_frame` | Q1 (`format`) | `0` | `0` | `0` | `0` | `0` |
| 19 | L521 | `flac_core::format::build_subframe_i32` | Q1 (`format`) | `0` | `0` | `0` | `0` | `0` |
| 20 | L522 | `flac_core::format::build_subframe_i64` | Q1 (`format`) | `0` | `0` | `0` | `0` | `0` |
| 21 | L523 | `flac_core::format::reconstruct_subframe_i32` | Q1 (`format`) | `0` | `0` | `0` | `0` | `0` |
| 22 | L524 | `flac_core::format::reconstruct_subframe_i64` | Q1 (`format`) | `0` | `0` | `0` | `0` | `0` |

### 8.3 Dual-`.rlib` Disassembly Verification Summary

| Audited Artifact | Total `flac_core::` Symbols | 22 Hot-Loop/Codec Symbols (`panics == 0` + SIMD/FMA Floors) | Q1/Q2/Frame-Codec Module-Wide Sweep (9 Modules) | Frozen `fp_kernels` Cold `f64` (`autocorrelate_{f64,f32_to_f64}`) | Frozen `fp_kernels` All Other / `f32` Hot Loops |
|---|---:|---:|---:|---:|---:|
| **Verus AVX2+FMA+BMI2 `.rlib`** (`verus --compile -C opt-level=3 -C target-feature=+avx2,+fma,+bmi2`) | `385` | **`22/22` PASS (`0` panics)** | **`0` panics** | `2/2` (capped `<= 2`) | **`0` panics** |
| **Cargo release AVX2+FMA+BMI2 `.rlib`** (`cargo build --release --lib -p flac-core --all-features`) | `123` | **`22/22` PASS (`0` panics)** | **`0` panics** | `2/2` (capped `<= 2`) | **`0` panics** |

---

## 9. Tier-2 Deep DSP & Mathematical Proof Suite Cross-Reference (M6 Parallel Track — Read-Only)

Isolated Lake workspace per Option R1 Risk R-2 (`proofs/lean/lean-toolchain` = **`leanprover/lean4:v4.36.0`**, `proofs/lean/lakefile.lean` [`16` LOC] requiring **`FloatLib v4.3.0`** + transitive **`Mathlib v4.36.0`** with `autoImplicit = false`, `relaxedAutoImplicit = false`, and `pp.unicode.fun = true`):

| File | LOC (`wc -l`) | Public Theorems | Private Helpers | `#print axioms` | Proven Domain & Actual Scope |
| :--- | ---: | ---: | ---: | ---: | :--- |
| `proofs/lean/FlacLean.lean` | `6` | `0` | `0` | — | Pure import-only root module (`FlacLean.{CodecAlgebra,HexConstants,FpDspBounds,AxiomsAudit}`). |
| `proofs/lean/FlacLean/CodecAlgebra.lean` | `1,556` | `53` | `41` | `53` | Pure `Init`-only Lean 4 (zero Mathlib/FloatLib imports): **(1)** Stereo channel decorrelation (`INDEPENDENT`, `LEFT_SIDE`, `RIGHT_SIDE`, `MID_SIDE`) exact `Int` bijections, `4..=32` bps bounds (incl. 33-bit side), and `BitVec 64` `(mid <<< 1) \|\|\| (side &&& 1#64)` round-trip; **(2)** FIXED (`0..=4`) & LPC (`1..=32`, `qlp_shift >= 0`) exact encode/restore inversion over `List Int` plus uniform (`2^51 < 2^63`), L1-norm, and exact asymmetric two's-complement 64-bit accumulator overflow-freedom bounds; **(3)** Rice/Rice2 zigzag `Int <-> Nat` & `BitVec 32` bijections, Rice quotient/remainder split-recombine, and canonical **31-bit (1–6B) & 36-bit (1–7B) UTF-8-like coded numbers** (round-trip, injectivity, length bounds, invalid-lead rejection); **(4)** CRC-8 (`0x07`) & CRC-16 (`0x8005`) bitwise GF(2) spec, pure-kernel XOR-linearity, single-byte lookup-table equivalence, stream concatenation linearity, and `rfl` golden vectors (`"123456789"` -> `0xF4` / `0xFEE8`). |
| `proofs/lean/FlacLean/HexConstants.lean` | `2,037` | `54` | `11` | `54` | Option R1 §4 Contract #5 verification of all **424 IEEE-754 floating-point hex constants** (`394` `binary64` + `30` `binary32`) derived verbatim from upstream `xiph/flac` 1.5.0 via `FloatLib` `Model.ofFields` + `ExecFloat.Binary.toBits64`/`toBits32` (never `Float*.ofBits` with `by decide`) and `Mathlib` `Real.cos`: **(a)** 8 FLAC apodization cosine/trigonometric windows (`bartlett_hann`, `blackman`, `blackman_harris_4term_92db`, `flattop`, `hamming`, `hann`, `kaiser_bessel`, `nuttall`: `28 × 2 = 56` `f64`/`f32` constants) with exact real range bounds and per-window coefficient quantization error propagation; **(b)** 2 ReplayGain 1.0 scalar calibration constants (`reference_loudness_db = 89.0`, `pink_ref = 64.82`: `2 × 2 = 4` `f64`/`f32` constants); **(c)** all 13 ReplayGain 1.0 sample-rate IIR tables (`8000`, `11025`, `12000`, `16000`, `18900`, `22050`, `24000`, `28000`, `32000`, `36000`, `37800`, `44100`, `48000` Hz; `yule_a[11]`, `yule_b[11]`, `butter_a[3]`, `butter_b[3]`: `13 × 28 = 364` `f64` constants) with uniform half-ULP bounds and monic denominators (`yule_a[0] = butter_a[0] = 1.0`). Exported to **`proofs/VERIFIED_HEX_CONSTANTS.json`** (`684` LOC). |
| `proofs/lean/FlacLean/FpDspBounds.lean` | `2,108` | `56` | `17` | `56` | Option R1 §4 Contract #6 verification via `FloatLib v4.3.0` (`Binary32` & `Binary64`) + `Mathlib`: **(Domain A)** FLAC windowed signal multiply & explicit-FMA autocorrelation (`isFinite` derived from input bounds, `halfUlpAt`/`MixedError` unit bounds, real $\ell_2$/Cauchy-Schwarz `\|autoc(lag)\| <= autoc(0)`, and $O(1)$-size inductive FMA fold instantiated for all FLAC block sizes `N <= 65535`, proving `Binary64` relative error `<= 2^-36 < 10^-5` on `autoc[0]` per `SPECS.md` §6); **(Domain B)** ReplayGain 1.0 2nd-order Butterworth HPF biquad (`biquadStepF64`), arbitrary-order Direct Form I FMA step (`iirDf1StepF64`, instantiated at `order = 10` for Yule-Walker), and unfused C step (`iirUnfusedStepF64`) `Binary64` finiteness & per-step roundoff bounds; **(Domain C)** ReplayGain synthesis `Binary32`/`Binary64` gain-scaling & output-scaling bounds plus exact real-analysis theorems for the 6 dB `tanh` hard limiter (`abs_tanh_lt_one`, `\|hardLimiter x\| < 1`, linear pass-through on `[-0.5, 0.5]`, odd symmetry, continuity, monotonicity). |
| `proofs/lean/FlacLean/AxiomsAudit.lean` | `209` | `0` | `0` | *(executes all `163`)* | Exhaustive `#print axioms` audit over all **163** public theorems (`53` `CodecAlgebra` + `54` `HexConstants` + `56` `FpDspBounds`), verified to depend ONLY on empty set or subsets of `[propext, Classical.choice, Quot.sound]`. |
| **Lean Library Total** | **`5,916`** | **`163`** | **`69`** | **`163 / 163`** | **`0` `sorry`, `0` `admit`, `0` custom `axiom`/`opaque`, verified by `proofs/tier2_lean_gate.sh` (`1,166` LOC)**. |

### Automated Tier-2 Lean Gate (`proofs/tier2_lean_gate.sh` — 5 Steps)

1. **Step 0 — Static Zero-Escape Audit**: Comment-stripped scan across `FlacLean.lean` and `FlacLean/**/*.lean` banning `sorry`, `admit`, `sorryAx`, `native_decide`, `bv_decide`, `unsafe`, `implemented_by`, `extern`, `skipKernelTC`, `trustCompiler`, `ofReduceBool`, `ofReduceNat`, `run_cmd`, `addDecl`, `axiomDecl`, `axiom`, `opaque`, `partial`, and `Float32.ofBits`/`Float.ofBits`; raw unstripped ban on `sorry`/`admit`/`native_decide`/`bv_decide` outside `AxiomsAudit.lean`; verifies `FlacLean.lean` contains strictly pure imports of all 4 modules.
2. **Step 1 — Bounded Single-Core `lake build`**: Runs `LEAN_NUM_THREADS=1 taskset -c 0 lake build` in `proofs/lean/`, failing on any compilation error or `declaration uses 'sorry'` warning.
3. **Step 2 — Fresh `#print axioms` + Lean 4 Kernel Reflection Completeness Audit**: Runs `lake env lean FlacLean/AxiomsAudit.lean` AND an independent `Lean.getEnv` + `Lean.collectAxioms` reflection check across all `FlacLean.*` kernel declarations, asserting 100% equality between `AxiomsAudit.lean`, kernel-reflected public theorems, and source-extracted public theorems (`163/163`), with `0` `axiomInfo`, `0` `opaqueInfo`, `0` non-standard axioms outside `[propext, Classical.choice, Quot.sound]`, `0` unsafe/partial defs, and `0` `extern`/`implemented_by`.
4. **Step 3 — Automated 3-Way Hex Constant Sync**: Verifies all **`424/424`** constants (`28 × 2` windows + `2 × 2` ReplayGain scalars + `13 × 28` ReplayGain IIR filter coefficients, plus monic `0x3ff0000000000000` denominators) are bit-identical across `proofs/VERIFIED_HEX_CONSTANTS.json`, upstream C (`src/libFLAC/window.c`, `src/share/replaygain_analysis/replaygain_analysis.c`), and `proofs/lean/FlacLean/HexConstants.lean`.
5. **Step 4 — Automated Rust-vs-Lean Hex Constant Sync**: Scans `f64::from_bits(0x...)` and `f32::from_bits(0x...)` literals across `rust/flac-encoder/src/` and `rust/flac-share/src/` against `proofs/VERIFIED_HEX_CONSTANTS.json` (`SKIP` while M3/M4 crates are still stubbed; hard gate as soon as tables are populated).

---

## 10. Canonical Reproducibility Commands

Run from `/home/antigravity/nusu-github/flac-rs`:

```bash
# 1. Full Tier-1 Fast PR Gate (dual Verus AVX2+FMA+BMI2 + scalar, Gappa 4/4, Cargo/Clippy/Tests, dual-rlib objdump)
bash proofs/tier1_gate.sh

# 2. Fast Tier-1 Gate (Verus AVX2+FMA+BMI2 only, full Gappa + Cargo/Clippy/Tests + dual-rlib objdump)
bash proofs/tier1_gate.sh --avx2-only

# 3. Full Tier-2 Deep DSP & Algebra Lean 4 Gate (isolated proofs/lean/ Lake workspace)
bash proofs/tier2_lean_gate.sh

# 4. Individual Cargo Debug / Release Check, Clippy & Test Profiles
cargo check --workspace
cargo clippy --workspace --all-targets -- -D warnings
cargo clippy --workspace --all-targets --all-features -- -D warnings
cargo test -p flac-core
cargo test --release -p flac-core
cargo test --release -p flac-core --all-features
RUSTFLAGS="-C opt-level=3 -C target-feature=+avx2,+fma,+bmi2" cargo test --release -p flac-core --all-features
```

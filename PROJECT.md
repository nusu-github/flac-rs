# Project: flac-rs (Option R1 Formally Verified Pure-Rust Re-implementation of FLAC + CLI Tools)

**Upstream Reference Baseline**: `xiph/flac` `1.5.0-35-g59fa340` (`59fa3402cb19b6b7c85b916f138cfb03c7b27504`, RFC 9639–aligned)  
**Original Request**: `/home/antigravity/nusu-github/flac-rs/.agents/teamwork/ORIGINAL_REQUEST.md`  
**Authoritative Tech Stack Specification**: `/home/antigravity/nusu-github/flac-rs/.agents/teamwork/sentinel/OPTION_R1_TECH_STACK_PROPOSAL.md` (verbatim in `ORIGINAL_REQUEST.md`)

---

## Architecture (Option R1 Reference Design)

### Core Tech Stack: Option R1 Hybrid Verification
$$\textbf{Option R1} = \textbf{Rust + Verus (0-gap)} \;\times\; \textbf{Lean 4 (v4.36.0 + Mathlib + FloatLib v4.3.0)} \;\times\; \textbf{Standalone Gappa (1.4.1)}$$

1. **Zero-Escape Pure-Rust Implementation**:
   - Rust Edition `2024` (`rustc 1.100.0`, exact match for **Verus `release/0.2026.11.29.f823b28`**).
   - Cargo **never** compiles or links upstream C code (`libFLAC`, `libogg`, etc.). Upstream `xiph/flac` tree (`src/`, `include/`, `test/`, `man/`, `doc/`, `CMakeLists.txt`, `COPYING.*`) stays untouched at repo root as provenance and independent differential test/benchmark oracle.
   - **Strict TCB & Zero-Escape Policy (Option R1 §6.1)**:
     - `admit` / `assume` / `sorry` = **0 occurrences** across the entire repo.
     - `#[verifier::external_body]` and `unsafe` are **strictly forbidden** everywhere EXCEPT inside the frozen minimal SIMD TCB modules (`rust/flac-core/src/simd_i32.rs` ≤8-op `Vec8I32` / `rust/flac-core/src/simd_f32.rs` ≤10-op `Vec8F32` with `unsafe` ≤ ~10–30 lines total) and the thin audited Q4 `extern "C"` FFI entry shim (`rust/flac-core/src/ffi.rs`, gated behind feature `ffi`). All Q1 parsers, decoders, encoders, metadata, share, and CLI crates use **`#![forbid(unsafe_code)]`** (0 `unsafe` lines).

2. **Option R1 Four-Quadrant (Q1–Q4) Mapping for FLAC**:
   - **Q1 (Adversarial Parsers, Bitstream, State Machines — Verus, `0 unsafe`, `verus --compile`, 0-gap)**:
     - `BitReader`/`BitWriter`, UTF-8-like 31/36-bit coded numbers, unary coding, Partitioned Rice / Rice2 codec (exact round-trip + EOF/truncation/DoS safety + overflow-free + termination).
     - Frame header/footer, Subframe header, Metadata block headers & parsers (all 7 types), Channel decorrelation (`LEFT_SIDE`/`RIGHT_SIDE`/`MID_SIDE`, 33-bit side), Wasted-bits shift, Streamable Subset predicates, Seektable sort→legal invariant, Level-2 Chain padding conservation, Binary-search seeking termination.
   - **Q2 (Integer / Fixed-Point SIMD Kernels — Verus + minimal 8-op `Vec8I32` TCB in `simd_i32.rs`, 0-gap)**:
     - FIXED (orders 0–4) & LPC (orders 1–32) residual computation & signal restoration (32-bit, 64-bit-wide, 33-bit side): unbounded overflow-freedom (`|sum| <= 2^51 < 2^63`), exact lossless round-trip invertibility, and bit-exact equivalence between SIMD (`Vec8I32` AVX2, with safe scalar fallback) and scalar mathematical specification.
     - CRC-8 (`0x07`) & CRC-16 (`0x8005` slice-by-8) + MD5 LE sample packer bit-exact equivalence to bitwise GF(2) / generic spec.
   - **Q3 (Floating-Point DSP & Numerical Transforms — Verus 0-gap memory/bounds safety + Lean 4 Mathlib/FloatLib + Standalone Gappa)**:
     - Encoder apodization windows (all 18 windows), windowed multiplication & autocorrelation (`simd_f32.rs` minimal 9–10 op `Vec8F32` TCB with explicit FMA, safe scalar fallback), Levinson-Durbin & QLP quantization.
     - ReplayGain 1.0 13-table 10th-order Yule-Walker + 2nd-order Butterworth IIR filterbank, 50 ms RMS window, and ReplayGain synthesis (16th-order FIR noise-shaping + 6 dB `tanh` limiter).
     - **Verus**: 0-gap memory/bounds safety, termination, and `0 panic_bounds_check` on FP DSP loops.
     - **Standalone Gappa (`proofs/gappa/*.g`, `< 0.1s`)**: Exact half-ULP / tight rounding bounds on unit FP expressions (window/autocorrelation FMA step, ReplayGain biquad/IIR step, synthesis scaling/FIR tap).
     - **Lean 4 (`proofs/lean/`, isolated `v4.36.0` + Mathlib + FloatLib `v4.3.0` per Risk R-2)**: Machine-checked hex constant table verification (`Model.ofFields` + `toBits32`/`toBits64`) against exact `Mathlib` functions, algebraic codec equivalence theorems, concrete `Float32`/`Float64` `isFinite` + roundoff & $\ell_2$/energy bounds, and strict `#print axioms` audit (standard 3 axioms `[propext, Classical.choice, Quot.sound]` only, `0 sorryAx`).
   - **Q4 (Host / C FFI Integration Boundary — single `#![no_std]` crate zero-copy seam + thin audited `extern "C"` shim)**:
     - `flac-core` is `#![no_std]` + `alloc`, passing verified slice-length & value-range invariants zero-copy between Q1/Q2 and Q3.
     - Thin optional `extern "C"` ABI shim (`feature = "ffi"`) validates NULL, length, alignment, non-aliasing, value ranges, and IEEE-754 `MXCSR = 0x1f80` once at entry.

3. **Option R1 Six Mandatory Numerical & Compiler Contracts (§4 — Mechanically Enforced in CI)**:
   1. **Zero Fast-Math**: No `fadd_fast`/`fmul_fast` in Rust; C reference oracle compiled with `-ffp-contract=off -mfpmath=sse` (NO `-ffast-math`).
   2. **No Implicit FMA Contraction & Explicit FMA Only**: Rust `f32::mul_add`/`f64::mul_add` or explicit `_mm256_fmadd_ps`/`_mm256_fmsub_ps`; runtime witness test proving `a=1+2^-23, b=1-2^-23, c=-1` yields `a*b+c == 0.0` AND `fma(a,b,c) == -2^-46`.
   3. **Strict IEEE-754 Precision (no x87 80-bit)**: x86-64 SSE/AVX `f32`/`f64` (`FLT_EVAL_METHOD == 0`).
   4. **Strict IEEE-754 Subnormals (`MXCSR = 0x00001f80`, `FTZ=0, DAZ=0, RC=RNE`)**: Verified by runtime witness + subnormal (`1e-40`) tests.
   5. **Machine-Verified Hex Constant Tables**: Exact bit-pattern constants (`f32::from_bits` / `f64::from_bits`) verified in Lean 4 and cross-checked against Rust source.
   6. **$\ell_2$/Energy Scaling & `objdump -d` Disassembly Gate**: Hot verified loops have **`0 panic_bounds_check` / `slice_index`**; FMA instruction counts verified when AVX2+FMA target is enabled; paired benchmarks against C reference use `black_box` ONLY outside inner loops.

4. **Option R1 Two-Tier CI Gates (§6.1)**:
   - **Tier-1 Fast PR Gate (`proofs/tier1_gate.sh`, target `< 15s`)**: Static `admit`/`assume`/`sorry` & `external_body`/`unsafe` confinement audit → `verus --compile` (Q1/Q2 + Q3 safety) → `gappa proofs/gappa/*.g` → `cargo test --release` (contract witnesses + golden FNV-1a + adversarial EOF/subnormals) → `objdump -d` (`0 panic_bounds_check` + FMA check) → paired C reference benchmark check.
   - **Tier-2 Deep DSP & Mathematical Gate (`proofs/tier2_lean_gate.sh`, isolated `proofs/lean/` workspace)**: `lake build` → `#print axioms` strict 3-axiom audit (`[propext, Classical.choice, Quot.sound]` only, `0 sorryAx`) → automated Rust-vs-Lean hex constant table bit-pattern cross-check.

5. **Acyclic Layered Crate DAG**:

```text
                    ┌──────────────────────────────────────────┐
                    │   flac-cli (`flac`)  |  metaflac-cli     │
                    │               (M5)                       │
                    └───────────┬──────────┴────────┬──────────┘
                                │                   │
                 ┌──────────────▼─────────┐  ┌──────▼──────────────────┐
                 │  flac-encoder (M3)     │  │ flac-metadata-io +      │
                 │  (0-8, 18 windows,     │  │ flac-share (M4)         │
                 │   LPC/LD, MT, verify)  │  │ (Lvl 0/1/2, RG, CUE/PIC)│
                 └───────────┬────────────┘  └──────┬──────────────────┘
                             │                      │
                             └──────────┬───────────┘
                                        ▼
                       ┌─────────────────────────────────┐
                       │   flac-ogg + flac-decoder (M2)  │
                       │ (Ogg 1.0, 11-state FSM, seek,   │
                       │  sync/rewind, conceal, MD5)     │
                       └────────────────┬────────────────┘
                                        ▼
                       ┌─────────────────────────────────┐
                       │      flac-core (M1, no_std)     │
                       │ Q1: bitmath, bitstream, format  │
                       │ Q2: fixed/lpc, channels, crc,   │
                       │     md5, simd_i32 (minimal TCB) │
                       │ Q3: simd_f32 (minimal TCB)      │
                       │ Q4: thin audited ffi (optional) │
                       └─────────────────────────────────┘

   Parallel Independent Tracks:
   • proofs/lean/ (M6: Lean 4 v4.36.0 + Mathlib + FloatLib v4.3.0 Tier-2 Deep Proofs)
   • e2e_tests/   (E2E Track: Opaque-box Tiers 1–4 + C Oracle Parity + Upstream test_*.sh + RFC 9639)
```

### Reference Compatibility vs. Upstream Bug Decisions
- **Upstream C bugs FIXED in Rust** (do not replicate):
  1. `ogg_decoder_aspect.c:94` pointer `memcmp` bug → safe slice comparison.
  2. `ogg_decoder_aspect.c:267` `u32` chained-Ogg sample overflow → `u64`.
  3. `stream_encoder.c:4339` `subdivide_tukey` off-by-one lag copy → copy full `0..=max_order`.
  4. `src/flac/decode.c:1589` 32-bit unsigned raw decode omitting `+0x80000000` → toggle MSB for exact lossless round-trip.
  5. `src/metaflac/operations.c:767` `--no-utf8-convert --list` quadratic `len * len` APPLICATION write → write `data` once.
  6. `src/metaflac/options.c:494` `--set-channels=0` missing zero check → reject `0`.
- **Actual `xiph/flac` 1.5.0 behaviors PRESERVED for compatibility**:
  1. Foreign metadata block 0 layout follows `foreign_metadata.c` (single 12-byte RIFF/RF64/AIFF or 40-byte Wave64 block, matching `test/test_flac.sh` & `test/test_metaflac.sh case65`).
  2. Compression presets (`-0`..`-8`) always apply before explicit overrides regardless of CLI order (`-l 12 -6` == `-7`).
  3. ReplayGain 1.0 exact 13 Yule-Walker + Butterworth filter tables (stored as verified hex bit constants), decimation for `>48 kHz`, 50 ms RMS window, 95th percentile histogram, matching `test/test_replaygain.sh` 15 golden dB targets.
  4. Exact `metaflac --list`/`hexdump`/`--show-*`/`--scan-replay-gain`/`binary`/`binary-headerless` and `flac -a` `.ana`/`.gp` output formats.
  5. `STREAMINFO.total_samples >= 2^36` stored as `0`; seektable `-S #s` clamped to `max(samples, sr / 2)`.
  6. Out-of-scope legacy non-Rust/non-tool artifacts: `libFLAC++` (C++ wrapper superseded by native Rust APIs), `flactimer` (Win32-only C++ dev timer), `loudness.sci` (Scilab script), unbuilt `iffscan`/`flacdiff` (`BUILD_UTILS=OFF`).

---

## Code Layout

```text
/home/antigravity/nusu-github/flac-rs/
├── Cargo.toml                      # Workspace root (edition 2024, members = ["rust/*"], exclude = ["e2e_tests"])
├── PROJECT.md                      # This architecture & milestone blueprint
├── SPECS.md                        # Option R1 Phase 0 frozen math specs, value ranges, error budgets & compiler contracts
├── TEST_INFRA.md                   # E2E testing track specification (owned by E2E Orchestrator)
├── TEST_READY.md                   # E2E completion signal + coverage summary (owned by E2E Orchestrator)
├── proofs/
│   ├── tier1_gate.sh               # Tier-1 Fast PR Gate (static audit + verus --compile + gappa + tests + objdump + bench)
│   ├── tier2_lean_gate.sh          # Tier-2 Deep DSP Gate (lake build + #print axioms 3-axiom audit + hex table sync)
│   ├── PROOF_INVENTORY.md          # Complete Chain-of-Trust & TCB/Seam ledger + proven theorems map
│   ├── gappa/                      # Standalone Gappa (.g) half-ULP unit proofs (window/autocorr, ReplayGain IIR/FIR)
│   └── lean/                       # Isolated Lean 4 v4.36.0 + Mathlib + FloatLib v4.3.0 Lake workspace (M6)
├── rust/
│   ├── flac-core/                  # M1: #![no_std] + alloc; 0 unsafe outside frozen simd_*.rs & optional ffi.rs
│   │   ├── Cargo.toml
│   │   └── src/
│   │       ├── lib.rs
│   │       ├── simd_i32.rs         # Frozen minimal Q2 SIMD TCB (8 ops Vec8I32 + scalar fallback, <=8 unsafe lines)
│   │       ├── simd_f32.rs         # Frozen minimal Q3 SIMD TCB (9-10 ops Vec8F32 explicit FMA + scalar fallback)
│   │       ├── ffi.rs              # Optional Q4 thin audited extern "C" ABI boundary (feature = "ffi")
│   │       ├── bitmath.rs          # ilog2, silog2, zigzag fold/unfold (Verus 0-gap verified)
│   │       ├── checksum.rs         # CRC-8 (0x07), CRC-16 (0x8005 slice-by-8), MD5 + LE packer (Verus verified)
│   │       ├── bitstream.rs        # BitReader, BitWriter, UTF-8 31/36-bit numbers, unary, Rice/Rice2 (Verus 0-gap)
│   │       ├── format.rs           # RFC 9639 constants, 7 metadata blocks, frame/subframe headers, subset (Verus)
│   │       ├── predictors.rs       # FIXED (0..4) & LPC (1..32) 32/64/33-bit + SIMD bit-exact equiv (Verus 0-gap)
│   │       ├── channels.rs         # L/S, R/S, M/S decorrelation + wasted bits 4..32-bit (Verus 0-gap)
│   │       ├── fp_kernels.rs       # Q3 verified FP window/autocorr/IIR/FIR safe loops (Verus 0-gap bounds/termination)
│   │       └── verus_proofs.rs     # Verus end-to-end subframe/frame lossless round-trip & invariant theorems
│   ├── flac-ogg/                   # M2: #![forbid(unsafe_code)] Pure Rust RFC 3533 Ogg + Ogg FLAC 1.0 + chained streams
│   ├── flac-decoder/               # M2: #![forbid(unsafe_code)] 11-state StreamDecoder FSM, seek, conceal, MD5
│   ├── flac-encoder/               # M3: #![forbid(unsafe_code)] StreamEncoder (0..8, 18 windows, LPC/LD, verify, MT)
│   ├── flac-metadata-io/           # M4: #![forbid(unsafe_code)] Metadata Levels 0, 1, 2 (atomic rewrite, padding)
│   ├── flac-share/                 # M4: #![forbid(unsafe_code)] ReplayGain 1.0 (hex tables) + synthesis + grabbag + utf8
│   ├── flac-cli/                   # M5: #![forbid(unsafe_code)] `flac` binary (full man/flac.md + 1.5.0 parity)
│   └── metaflac-cli/               # M5: #![forbid(unsafe_code)] `metaflac` binary (full man/metaflac.md + 1.5.0 parity)
├── e2e_tests/                      # E2E Track: standalone opaque-box test harness & Tiers 1–4 (+ Tier 5 in M7)
└── (upstream xiph/flac tree untouched: src/, include/, test/, man/, doc/, oss-fuzz/, CMakeLists.txt, COPYING.*)
```

---

## Feature Inventory

Every single feature from Survey 1, Survey 2 (29 `libFLAC` features), Survey 3 (38 CLI/shared features), and `OPTION_R1_TECH_STACK_PROPOSAL.md` is assigned to a milestone below (0 unassigned):

| # | Feature | Quadrant | Description | Milestone | Source |
|---|---------|----------|-------------|-----------|--------|
| F01 | Workspace, `SPECS.md` & Tier-1 Verification Toolchain | Q1–Q4 | Root `Cargo.toml` + crate stubs, `SPECS.md` frozen math/numerical/compiler contracts, Verus `0.2026.11.29` + Standalone Gappa `1.4.1` setup, `proofs/tier1_gate.sh` (static audit + `verus --compile` + `gappa` + `objdump -d` + witness tests) | M1 | survey_1, Option R1 |
| F02 | Frozen Minimal SIMD TCB (`simd_i32.rs`, `simd_f32.rs`) & Q4 FFI Seam | Q2/Q3/Q4 | `Vec8I32` (8 ops, ≤8 `unsafe` lines) + `Vec8F32` (9–10 ops explicit FMA) w/ scalar fallback; thin audited Q4 `extern "C"` ABI shim (`feature="ffi"`) w/ `MXCSR=0x1f80` & range checks | M1 | Option R1 §3.3, §4 |
| F03 | Bitmath & Zigzag Folding | Q1 | `ilog2`, `silog2`, `extra_mulbits`, zigzag `i32 <-> u32` bijection (Verus 0-gap proven) | M1 | survey_2 #19 |
| F04 | CRC-8 & CRC-16 Checksums | Q2 | CRC-8 (`0x07`) & CRC-16 (`0x8005` slice-by-8), bit-exact equivalence to bitwise GF(2) spec (Verus proven) | M1 | survey_2 #11 |
| F05 | MD5 Audio Checksum & LE Packer | Q2 | Pure Rust RFC 1321 MD5 + sign-extended LE `(bps+7)/8`-byte interleaved sample packing for 4–32 bps (Verus verified) | M1 | survey_2 #12 |
| F06 | BitReader & BitWriter + UTF-8 Numbers | Q1 | Pure safe bitstream I/O, 1–6B (31-bit) & 1–7B (36-bit) UTF-8-like coded integers, unary coding; EOF/truncation/DoS spec equivalence (Verus 0-gap) | M1 | survey_2 #10, Option R1 |
| F07 | Stream Sync & Metadata Block Header | Q1 | `"fLaC"` marker, 4-byte metadata block header (`is_last`, `type 0..126`, 24-bit `length`), reject `type == 127` | M1 | survey_2 #1, #2 |
| F08 | `STREAMINFO` & `PADDING` Blocks | Q1 | 34-byte BE STREAMINFO codec (incl. `>=2^36 -> 0` total_samples, all-zero MD5) & PADDING zero-byte block | M1 | survey_2 #3, #4 |
| F09 | `APPLICATION` & `SEEKTABLE` Blocks | Q1 | 4B ID + opaque data; 18B BE seekpoints, placeholder `0xFFFF...`, validation & sorting (Verus sort→legal proof) | M1 | survey_2 #5, #6 |
| F10 | `VORBIS_COMMENT` Block | Q1 | LE32 vendor & comment entries, field-name `[0x20..0x7D] \ {'='}` & UTF-8 validation, `<=100000` decoder cap | M1 | survey_2 #7 |
| F11 | `CUESHEET` & `PICTURE` Blocks | Q1 | CUESHEET binary layout, CD-DA subset validation, CDDB disc ID; PICTURE 21 APIC types, MIME/UTF-8 validation | M1 | survey_2 #8, #9 |
| F12 | Frame Header & Footer Codec | Q1 | Sync `0x3FFE`, all 16 blocksize/SR/channel & 8 bps codes, coded number, CRC-8, zero-pad + CRC-16 footer | M1 | survey_2 #13, #14 |
| F13 | Subframe Header, `CONSTANT`, `VERBATIM`, Wasted Bits | Q1 | Zero-pad bit, type/order decoding, unary wasted bits `k < bps`, CONSTANT & VERBATIM (`i32` & 33-bit `i64`) (Verus 0-gap) | M1 | survey_2 #15, #16 |
| F14 | `FIXED` Predictor (Orders 0–4) | Q2 | Finite-difference encode/decode across 32-bit, 64-bit-wide & 33-bit paths; residual `(INT32_MIN, INT32_MAX]` guard (Verus 0-gap) | M1 | survey_2 #17 |
| F15 | `LPC` Predictor (Orders 1–32) + SIMD Equivalence | Q2 | Quantized FIR encode/decode (prec `1..15`, shift `0..15`), 32/64/33-bit paths, `<=2^51` overflow-freedom + `Vec8I32` SIMD bit-exact equivalence (Verus 0-gap) | M1 | survey_2 #18, Option R1 |
| F16 | Partitioned Rice / Rice2 Entropy Codec | Q1 | 4-bit (esc 15) & 5-bit (esc 31) Rice coding, partition order `0..15`, escape `raw_bits 0..31`, overflow guard (Verus 0-gap) | M1 | survey_2 #19 |
| F17 | Channel Decorrelation (L/S, R/S, M/S) | Q1/Q2 | Exact integer stereo transforms & restoration across `4..=32` bps incl. 33-bit `i64` side channel (Verus 0-gap) | M1 | survey_2 #20 |
| F18 | Streamable Subset, Frame Round-Trip & Q3 FP Memory-Safety Kernels | Q1/Q3 | RFC 9639 subset predicates, Verus end-to-end `decode_frame(encode_frame(pcm)) == pcm`, Verus 0-gap bounds/termination proofs for `fp_kernels.rs` + initial Gappa unit proofs (`proofs/gappa/`) | M1 | survey_2 #24, Option R1 |
| F19 | Pure-Rust Ogg Container & Ogg FLAC 1.0 | Q1 | RFC 3533 Ogg pages (CRC-32 `0x04C11DB7`, lacing, BOS/EOS, page-0 backpatch), 51B BOS FLAC header, chained links | M2 | survey_2 #28 |
| F20 | Stream Decoder 11-State FSM & Metadata Filter | Q1 | Pull FSM, ID3v2 skip, raw frame sync, per-type & APPLICATION-ID filtering, false-sync rewind, `OUT_OF_BOUNDS` check, MD5 check | M2 | survey_2 #1, #21 |
| F21 | Missing-Frame Error Concealment | Q1 | Sample-gap detection & `CONSTANT(0)` silence synthesis capped at `min(5*sr, 50*bs)` | M2 | survey_2 #22 |
| F22 | Native, Ogg & Chained Seeking + Total Samples | Q1 | Interpolated binary search + SEEKTABLE, Ogg proportional→binary→linear seek, cross-link seek, `find_total_samples`, `get_link_lengths` (Verus interval-shrinking termination proven) | M2 | survey_2 #23 |
| F23 | Encoder Compression Presets (0–8) & Subset Validation | Q1/Q2 | All 9 presets (`-0`..`-8`), auto blocksize (`1152`/`4096`), auto QLP precision, strict subset validation (`--lax` override) | M3 | survey_2 #24 |
| F24 | Apodization (18 Windows) & LPC DSP Pipeline | Q3 | All 18 windows (incl. `subdivide_tukey` w/ full lags), hex constants, explicit-FMA windowed autocorrelation (`fp_kernels.rs`), Levinson-Durbin, order selection, error-diffusion QLP quantization, Rice partition search, loose/full M/S + Gappa half-ULP proofs | M3 | survey_2 #25, Option R1 |
| F25 | Multithreaded Deterministic Encoding & Async MD5 | Q1/Q2 | Up to 64 worker threads, chronological frame serialization, `OVERREAD=1` EOF lookahead, async MD5 accumulation | M3 | survey_2 #26 |
| F26 | Encoder Verify Mode, `limit_min_bitrate` & Backpatching | Q1 | Inline self-decoding verify mode, constant-frame guard, STREAMINFO/SEEKTABLE/Ogg page-0 backpatching | M3 | survey_2 #27 |
| F27 | Metadata Editing Levels 0, 1, 2 & Object CRUD | Q1 | Level 0 one-shot readers, Level 1 `SimpleIterator`, Level 2 `Chain`+`Iterator` (padding merge/sort/in-place solver, atomic tempfile + symlink-safe rename + stat preserve), `get_raw`/`set_raw` (Verus padding-conservation proven) | M4 | survey_2 #29 |
| F28 | ReplayGain 1.0 Analysis & Synthesis | Q3 | 13 Yule-Walker+Butterworth hex-constant tables, `>48 kHz` decimation, 50 ms RMS, 95th-percentile histogram, 5 `"C"`-locale tags; synthesis PRNG + 4 16th-order noise-shapers + 6 dB `tanh` limiter + Gappa FP error proofs | M4 | survey_3 #37, Option R1 |
| F29 | `grabbag` Cuesheet, Picture, Seektable, File & UTF-8 | Q1 | CUE parser/validator/emitter, PICTURE spec & PNG/JPEG/GIF sniffer, seektable spec builder (`sr/2` clamp), file identity/mtime/mode helpers, UTF-8 conversion | M4 | survey_3 #38 |
| F30 | `flac` CLI Modes & I/O Control | Q1/Q4 | Encode, `-d`, `-t`, `-a`, `-v`, `-h`, no-args usage, `-o`, `--output-prefix`, `-c`, `-f`, `--delete-input-file`, `--preserve-modtime`, `-s`/`--totally-silent`/`-w`, exit codes | M5 | survey_3 #1–#8 |
| F31 | `flac` CLI Slicing (`--skip`, `--until`, `--cue`) | Q1 | Sample/timecode/cuepoint slicing across all formats & modes with full validation | M5 | survey_3 #9 |
| F32 | `flac` Container I/O (WAVE, RF64, Wave64, AIFF, AIFF-C, RAW) | Q1 | All 8 input & 6 output formats, `WAVE_FORMAT_EXTENSIBLE` channel masks, 80-bit IEEE SANE extended floats, 8 mutually exclusive `--force-*-format` flags, `--input-size` | M5 | survey_3 #10–#14 |
| F33 | `flac` Foreign Metadata & FLAC-to-FLAC Re-encoding | Q1 | `"riff"`/`"aiff"`/`"w64 "` APPLICATION storage + byte-exact restore/verify; FLAC-to-FLAC metadata preservation, atomic `.tmp,fl-ac+en'c` in-place rewrite, MD5 cross-check | M5 | survey_3 #15, #17 |
| F34 | `flac` Ogg, Presets, Fine Controls, Metadata Gen, RG, Debug & Negatives | Q1–Q3 | `--ogg`/`--serial-number`/`--decode-chained-stream`, `-0`..`-8` override ordering, all `-b/-l/-m/-M/-r/-A/-e/-q/-p/-V/--lax/--limit-min-bitrate/-j`, `-T`/`--picture`/`--cuesheet`/`-S`/`-P`, `--replay-gain`/`--apply-replaygain-which-is-not-lossless`, `-F`, `--residual-text`/`--residual-gnuplot` (`.ana`/`.gp`), `--disable-*-subframes`/`--no-md5-sum`, all 22 `--no-*` flags | M5 | survey_3 #16, #18–#26 |
| F35 | `metaflac` Global Options & STREAMINFO Ops | Q1 | `-o`/`--output-name`, `--preserve-modtime` (default OFF), `--with/no-filename`, `--no-utf8-convert`, `--dont-use-padding`, `--no-cued-seekpoints`, all 9 `--show-*` & 9 `--set-*` STREAMINFO ops | M5 | survey_3 #27–#29 |
| F36 | `metaflac` Vorbis Comment, Cuesheet, Picture, RG, Seektable & Padding Shorthands | Q1/Q3 | All tag show/export/mutate ops, CUE import/export (w/ cued seekpoints), PICTURE import/export, 2-pass album `--add/scan/remove-replay-gain`, `--add-seekpoint`, `--add-padding`, exact multi-pass execution order | M5 | survey_3 #30–#35 |
| F37 | `metaflac` Major Operations & Exact Output Formatting | Q1 | `--list`, `--append`, `--remove`, `--remove-all`, `--merge-padding`, `--sort-padding`, `--help`, `--version`, `--block-number`/`--block-type`/`--except-block-type` AND-filtering, exact text/`hexdump`/`binary`/`binary-headerless` stdout | M5 | survey_3 #36 |
| F38 | Tier-2 Lean 4 (`v4.36.0` + Mathlib + FloatLib `v4.3.0`) Formal Proof Suite | Q1–Q3 | Isolated `proofs/lean/` Lake workspace: algebraic codec equivalences, hex constant table proofs (`Model.ofFields`/`toBits32`), concrete `Float32`/`Float64` `isFinite` + roundoff/$\ell_2$ bounds for windowing/autocorr/ReplayGain, `#print axioms` 3-axiom audit (`proofs/tier2_lean_gate.sh`), Rust-vs-Lean hex constant sync | M6 | Option R1 §1, §4, §6 |
| F39 | Opaque-Box E2E Test Suite (Tiers 1–4) + C Oracle + Upstream `test_*.sh` + RFC 9639 Vectors | Q1–Q4 | Full 4-tier requirement-driven E2E suite, out-of-tree C reference `1.5.0-35-g59fa340` oracle (`-ffp-contract=off -mfpmath=sse`), upstream `test_*.sh` compatibility, RFC 9639 `flac-test-files`, `oss-fuzz` corpus | E2E Track → M7 | survey_1, survey_3, Option R1 |
| F40 | Adversarial Hardening (Tier 5), Paired Benchmarks, Disassembly Gate & Whole-Project Audit | Q1–Q4 | White-box Tier 5 Challenger-initiated hardening, full `proofs/tier1_gate.sh` (`verus --compile`, `gappa`, `objdump -d` `0 panic_bounds_check`, paired benchmarks) + `proofs/tier2_lean_gate.sh` (`lake build` + `#print axioms`) + whole-project Forensic Audit | M7 | Option R1 §4, §6, §7 |

---

## Milestones

| # | Name | Scope | Dependencies | Owned Paths | Status | Sub-Orch Conv ID |
|---|------|-------|-------------|-------------|--------|-----------------|
| **M1** | `flac-core` & Option R1 Tier-1 Stack | Workspace root `Cargo.toml` + crate stubs, `SPECS.md`, Verus `0.2026.11.29` & Gappa `1.4.1` setup, frozen `simd_i32.rs`/`simd_f32.rs` TCB, optional `ffi.rs`, `#![no_std]` `flac-core` + 0-gap Verus Q1/Q2/Q3-safety proofs + initial Gappa proofs + `proofs/tier1_gate.sh` (F01–F18) | none | `Cargo.toml`, `SPECS.md`, `proofs/tier1_gate.sh`, `proofs/PROOF_INVENTORY.md`, `proofs/gappa/`, `rust/flac-core/` (+ initial empty stubs for `rust/*/Cargo.toml`) | **DONE** (`1,090` Verus 0-gap AVX2+scalar, 4/4 Gappa, `0` `objdump -dr` panic relocs, `81/84` tests, `tier1_gate.sh` PASS, 3/3 sub-milestones 5/5 unanimous, Auditor CLEAN) | `f779effed4ffd57c2860ab35136bfae6` |
| **M2** | `flac-ogg` & `flac-decoder` | Pure-Rust Ogg FLAC 1.0 + chained streams & 11-state `StreamDecoder` FSM, seeking, concealment, MD5, Verus seek-termination & parser safety proofs (F19–F22) | M1 | `rust/flac-ogg/`, `rust/flac-decoder/` | PLANNED | — |
| **M3** | `flac-encoder` | Full `StreamEncoder` (levels 0–8, 18 windows w/ hex constants & explicit-FMA autocorr, LPC/LD, Rice search, subset/`--lax`, verify, MT up to 64 threads, backpatch) + Verus FP safety & Gappa unit proofs (F23–F26) | M1, M2 | `rust/flac-encoder/`, `proofs/gappa/encoder_*.g` | PLANNED | — |
| **M4** | `flac-metadata-io` & `flac-share` | Metadata Levels 0/1/2 (atomic rewrite, Verus padding-conservation proof) + ReplayGain 1.0 (hex-constant 13 tables + synthesis + Gappa FP proofs) + `grabbag` CUE/PICTURE/SEEKTABLE/file + UTF-8 (F27–F29) | M1, M2 | `rust/flac-metadata-io/`, `rust/flac-share/`, `proofs/gappa/replaygain_*.g` | PLANNED | — |
| **M5** | CLI Tools (`flac-cli` & `metaflac-cli`) | Compound milestone (delegates parallel `flac-cli` & `metaflac-cli` sub-milestones): full `flac` 1.5.0 & `metaflac` 1.5.0 CLI parity (F30–F37) | M1, M2, M3, M4 | `rust/flac-cli/`, `rust/metaflac-cli/` | PLANNED | — |
| **M6** | Tier-2 Lean 4 Formal Proof Suite | Isolated `proofs/lean/` Lake workspace (Lean `v4.36.0` + Mathlib + FloatLib `v4.3.0`): algebraic codec theorems, hex constant table proofs + canonical `VERIFIED_HEX_CONSTANTS.json`, concrete `Float32`/`Float64` `isFinite` + roundoff/$\ell_2$ proofs, `#print axioms` 3-axiom gate `proofs/tier2_lean_gate.sh`, Rust-vs-Lean hex sync (F38) | none (parallel w/ M1..M5; Rust sync checked again in M7) | `proofs/lean/`, `proofs/tier2_lean_gate.sh`, `proofs/VERIFIED_HEX_CONSTANTS.json` | **DONE** (`163/163` Lean theorems, `1,149` decls kernel-reflected, `424/424` hex constants, `tier2_lean_gate.sh` exit 0, 5/5 unanimous, Auditor CLEAN) | `2d227a637e188c8cb8784710880a070a` |
| **E2E** | E2E Testing Track | Out-of-tree C reference oracle (`1.5.0-35-g59fa340`, `-ffp-contract=off -mfpmath=sse`), `TEST_INFRA.md`, opaque-box Tiers 1–4 E2E suite (incl. upstream `test_*.sh`, RFC 9639 vectors, `oss-fuzz` corpus), `TEST_READY.md` (F39) | none (parallel from start) | `TEST_INFRA.md`, `TEST_READY.md`, `e2e_tests/` | **DONE** (`TEST_READY.md` READY, 125 tests validated, 5/5 unanimous, Auditor CLEAN) | `36edc944cdad7cfafd7ea90fc7fddca9` |
| **M7** | Final Milestone (Phase 1 + Phase 2) | Phase 1: Sequential Tier 1→2→3→4 100% E2E pass. Phase 2: Tier 5 white-box adversarial hardening + full Tier-1 (`verus --compile`, `gappa`, `objdump -d`, paired benchmarks) & Tier-2 (`lake build`, `#print axioms`) CI gates + whole-project Forensic Audit (F39–F40) | M5, M6, E2E (`TEST_READY.md`) | Workspace-wide integration fixes & `e2e_tests/tier5/` | PLANNED | — |

---

## Interface Contracts

### `flac-core` (M1) Public Contract (consumed by M2, M3, M4, M5, M6)
- **Crate attributes**: `#![no_std]`, `extern crate alloc;`. Zero `unsafe` outside frozen `simd_i32.rs`, `simd_f32.rs`, and feature-gated `ffi.rs`. Zero runtime dependencies.
- **Error type**: `pub enum CoreError { UnexpectedEof, InvalidSync, ReservedField, BadHeader, BadMetadata, CrcMismatch, InvalidRiceParam, PartitionError, Overflow, OutOfBounds, InvalidUtf8Number, InvalidFormat(&'static str) }`.
- **`simd_i32` / `simd_f32` (frozen minimal TCB)**:
  - `Vec8I32` (8 ops: `zero, splat, add, sub, mul, sra, loadu, storeu`) w/ compile-time or runtime AVX2 dispatch + scalar fallback.
  - `Vec8F32` (9–10 ops: `splat, add, sub, mul, neg, fmadd, fmsub, fnmadd, loadu, storeu`) w/ explicit FMA + scalar fallback.
- **`bitmath`**: `ilog2`, `ilog2_u64`, `zigzag_encode(i32) -> u32`, `zigzag_decode(u32) -> i32`.
- **`checksum`**: `crc8`, `crc8_update`, `crc16` (slice-by-8), `crc16_update`, `Md5Hasher` (`new`, `update`, `update_samples`, `finalize`).
- **`bitstream`**: `BitReader<'a>`, `BitWriter` (bits, signed bits 32/64, unary, UTF-8 31/36-bit numbers, Rice/Rice2 blocks, zero-checked byte alignment).
- **`format`**: All `include/FLAC/format.h` constants, `MetadataBlock` (7 types + Unknown) `encode`/`decode`, `SeekTable::{is_legal, sort}`, `VorbisComment::entry_is_legal`, `CueSheet::{is_legal, cddb_id}`, `Picture::is_legal`, `is_subset_stream`, `FrameHeader`, `FrameFooter`, `Subframe`, `ChannelAssignment`, `ResidualCoding`.
- **`predictors`**: `fixed_compute_residual` / `fixed_restore_signal` (`32/64/33-bit`), `lpc_compute_residual` / `lpc_restore_signal` (`32/64/33-bit` + SIMD-accelerated path).
- **`channels`**: `encode_stereo_i32`/`decode_stereo_i32`, `encode_stereo_i64`/`decode_stereo_i64`, `count_wasted_bits_i32`/`_i64`, `apply_wasted_bits`/`unapply_wasted_bits`.
- **`fp_kernels`**: Verus memory/bounds-safe FP DSP primitives (windowed multiplication, autocorrelation inner loop, biquad/IIR/FIR step using explicit FMA `mul_add` / `Vec8F32`).
- **`ffi` (optional feature `ffi`)**: Thin `extern "C"` ABI boundary validating NULL, lengths, ranges, and `MXCSR = 0x1f80`.

### `flac-ogg` & `flac-decoder` (M2) Public Contract (consumed by M3, M4, M5)
- **`flac-ogg`**: `OggPage`, `OggPacket`, `OggPageReader<R>`, `OggPageWriter<W>`, `ogg_crc32`, `OggFlacBosHeader`, `OggLinkInfo`, `patch_ogg_page0_streaminfo`.
- **`flac-decoder`**: `StreamDecoder<R>` (`process_single`, `process_until_end_of_metadata`, `process_until_end_of_link`, `process_until_end_of_stream`, `skip_single_frame`, `skip_single_link`, `seek_absolute`, `find_total_samples`, `get_link_lengths`, `flush`, `reset`, `finish`), emitting `DecodedFrame` (header, subframes, offset/bits, PCM), `MetadataBlock`, `DecodeWarning`.

### `flac-encoder` (M3) Public Contract (consumed by M5, M6)
- `EncoderConfig` (levels `0..=8`, blocksize, channels, bps, sample_rate, total_samples_estimate, mid_side, loose_mid_side, max_lpc_order, qlp_coeff_precision/search, exhaustive_model_search, min/max_residual_partition_order, up to 32 apodization specs, streamable_subset, verify, limit_min_bitrate, num_threads `1..=64`, ogg + serial_number, debug subframe disables, md5_enabled, metadata blocks).
- `StreamEncoder<W>` (`init_native`, `init_ogg`, `process`, `process_interleaved`, `finish`) + Seek backpatching (STREAMINFO, SEEKTABLE, Ogg page 0).

### `flac-metadata-io` & `flac-share` (M4) Public Contract (consumed by M5, M6)
- **`flac-metadata-io`**: Level 0 (`get_streaminfo`, `get_tags`, `get_cuesheet`, `get_picture`), Level 1 (`SimpleIterator`), Level 2 (`MetadataChain` + `MetadataIterator` with padding merge/sort/in-place & atomic symlink-safe tempfile rewrite).
- **`flac-share`**: `ReplayGainAnalyzer` (13 hex-constant tables, `>48 kHz` decimation, 50 ms RMS, 95th percentile, 5 `"C"`-locale tags), `ReplayGainSynthesizer` (PRNG, 4 16th-order FIR noise-shapers, 6 dB `tanh` limiter), `cuesheet`, `picture`, `seektable`, `file`, `utf8`.

### CLI Binaries (M5), Verification Gates (M1, M6) & E2E Oracle (E2E Track)
- Rust binaries (`cargo build --release`): `target/release/flac`, `target/release/metaflac`.
- Verification gates: `proofs/tier1_gate.sh` (exit 0), `proofs/tier2_lean_gate.sh` (exit 0).
- C Reference Oracle (out-of-tree, never inside git repo, compiled with `-ffp-contract=off -mfpmath=sse`, NO `-ffast-math`): `/home/antigravity/.cache/flac-c-ref-build`.

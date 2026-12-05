# E2E Test Infrastructure Specification (`TEST_INFRA.md`)

- **Project**: `flac-rs` — Option R1 Formally Verified Pure-Rust Re-implementation of FLAC + CLI Tools (`flac`, `metaflac`)
- **Upstream Reference Baseline**: `xiph/flac` `1.5.0-35-g59fa340` (`59fa3402cb19b6b7c85b916f138cfb03c7b27504`, RFC 9639–aligned)
- **Authoritative Specifications**: `PROJECT.md`, `.agents/teamwork/ORIGINAL_REQUEST.md`, `.agents/teamwork/sentinel/OPTION_R1_TECH_STACK_PROPOSAL.md`
- **Owner**: E2E Testing Track (Feature `F39`)

---

## 1. Test Philosophy

1. **Requirement-Driven Opaque-Box Verification**:
   - Every E2E test in `e2e_tests/` treats `flac` and `metaflac` strictly as **opaque-box CLI executables** exercised through subprocess invocation, CLI arguments, stdin/stdout/stderr streams, exit codes, and filesystem I/O.
   - The harness (`e2e_tests/run_e2e.py`, `e2e_tests/lib/`) is written in **pure Python 3.12 standard library + POSIX shell** with **zero third-party Python dependencies** and **zero coupling to `Cargo.toml` or `rust/` source internals**.
2. **Independent Out-of-Tree C Reference Differential Oracle**:
   - The pinned upstream C implementation (`xiph/flac` `1.5.0-35-g59fa340`) is built **out-of-tree** at `/home/antigravity/.cache/flac-c-ref-build` (never inside the git repository, and zero upstream C/CMake files are modified).
   - The oracle is compiled under the exact **Option R1 §4 numerical & compiler contract**:
     - `-DCMAKE_BUILD_TYPE=Release`
     - `-DHAVE_ASSOC_MATH=OFF` (suppresses `src/libFLAC/CMakeLists.txt:101-109` `-fassociative-math -fno-signed-zeros -fno-trapping-math -freciprocal-math` without modifying `CMakeLists.txt`)
     - `-DCMAKE_C_FLAGS="-O3 -ffp-contract=off -mfpmath=sse"` (eliminates GCC's default `-ffp-contract=fast` and enforces strict IEEE-754 SSE evaluation)
     - `-DWITH_OGG=ON` (`libogg-dev` 1.3.5, `#define OGG_FOUND 1`)
     - `-DENABLE_MULTITHREADING=ON` (`HAVE_PTHREAD 1`)
     - `-DBUILD_SHARED_LIBS=OFF`, `-DBUILD_PROGRAMS=ON`, `-DBUILD_TESTING=ON`, `-DINSTALL_MANPAGES=OFF`
   - Differential testing cross-decodes target-encoded `.flac`/`.oga` streams with the C oracle and oracle-encoded streams with the target, checking bit-exact PCM equality, RFC 9639 `STREAMINFO` MD5 digests, metadata fidelity, and CLI behavior parity.
3. **Two Execution Modes (`--mode c-oracle` vs `--mode rust`)**:
   - `--mode c-oracle`: Runs the full E2E suite against the C reference oracle itself to self-validate test correctness before Rust binaries exist. Documented upstream C bugs (`BUG-1`..`BUG-6`) record `XFAIL_C_ORACLE`, and Rust-only Option R1 proof gates cleanly record `SKIP`.
   - `--mode rust`: Runs the full E2E suite against Rust `flac` and `metaflac` binaries (`--target-bin-dir` required). All 6 upstream C bugs MUST be **fixed** (hitting any `BUG-1`..`BUG-6` fails the test), and all Option R1 formal verification & compiler contract gates are strictly enforced.

---

## 2. Complete Feature Inventory (Zero Unmapped Features)

### 2.1 `PROJECT.md` Feature Matrix (`F01`–`F40`) → Tiers 1–4

| ID | Feature (`PROJECT.md`) | Quadrant | Tier 1 | Tier 2 | Tier 3 | Tier 4 |
|---|---|---|---|---|---|---|
| F01 | Workspace, `SPECS.md` & Tier-1 Verification Toolchain | Q1–Q4 | `test_option_r1_proof_gates.py` | — | — | `test_paired_benchmarks.py` |
| F02 | Frozen Minimal SIMD TCB (`simd_i32.rs`, `simd_f32.rs`) & Q4 FFI Seam | Q2/Q3/Q4 | `test_option_r1_proof_gates.py` | — | — | `test_paired_benchmarks.py` |
| F03 | Bitmath & Zigzag Folding | Q1 | `test_flac_encoding_controls.py` | `test_bitdepth_channels_blocksize.py` | `test_cross_decode_oracle_parity.py` | `test_rfc9639_conformance.py` |
| F04 | CRC-8 & CRC-16 Checksums | Q2 | `test_flac_modes_io.py` | `test_adversarial_corrupt_inputs.py` | `test_cross_decode_oracle_parity.py` | `test_rfc9639_conformance.py` |
| F05 | MD5 Audio Checksum & LE Packer (4–32 bps) | Q2 | `test_flac_modes_io.py` | `test_bitdepth_channels_blocksize.py` | `test_cross_decode_oracle_parity.py` | `test_rfc9639_conformance.py` |
| F06 | BitReader & BitWriter + UTF-8 Numbers | Q1 | `test_flac_encoding_controls.py` | `test_adversarial_corrupt_inputs.py` | `test_cross_decode_oracle_parity.py` | `test_rfc9639_conformance.py` |
| F07 | Stream Sync & Metadata Block Header (`fLaC`, ID3v2, `type 127`) | Q1 | `test_metaflac_major_ops.py` | `test_adversarial_corrupt_inputs.py` | `test_flac_to_flac_and_foreign_metadata.py` | `test_rfc9639_conformance.py` |
| F08 | `STREAMINFO` & `PADDING` Blocks | Q1 | `test_metaflac_global_streaminfo.py` | `test_metaflac_edge_cases.py` | `test_slicing_mt_and_metaflac_multipass.py` | `test_upstream_reference_scripts.py` |
| F09 | `APPLICATION` & `SEEKTABLE` Blocks | Q1 | `test_flac_metadata_slicing_rg.py`, `test_metaflac_shorthands.py` | `test_metaflac_edge_cases.py` | `test_flac_to_flac_and_foreign_metadata.py`, `test_ogg_chained_and_seeking.py` | `test_upstream_reference_scripts.py` |
| F10 | `VORBIS_COMMENT` Block | Q1 | `test_flac_metadata_slicing_rg.py`, `test_metaflac_shorthands.py` | `test_metaflac_edge_cases.py` | `test_slicing_mt_and_metaflac_multipass.py` | `test_album_mastering_workflow.py` |
| F11 | `CUESHEET` & `PICTURE` Blocks | Q1 | `test_flac_metadata_slicing_rg.py`, `test_metaflac_shorthands.py` | `test_metaflac_edge_cases.py` | `test_slicing_mt_and_metaflac_multipass.py` | `test_upstream_reference_scripts.py`, `test_album_mastering_workflow.py` |
| F12 | Frame Header & Footer Codec | Q1 | `test_flac_encoding_controls.py` | `test_bitdepth_channels_blocksize.py`, `test_adversarial_corrupt_inputs.py` | `test_cross_decode_oracle_parity.py` | `test_rfc9639_conformance.py` |
| F13 | Subframe Header, `CONSTANT`, `VERBATIM`, Wasted Bits | Q1 | `test_flac_encoding_controls.py` | `test_bitdepth_channels_blocksize.py` | `test_cross_decode_oracle_parity.py` | `test_rfc9639_conformance.py` |
| F14 | `FIXED` Predictor (Orders 0–4) | Q2 | `test_flac_encoding_controls.py` | `test_bitdepth_channels_blocksize.py` | `test_cross_decode_oracle_parity.py` | `test_upstream_reference_scripts.py` |
| F15 | `LPC` Predictor (Orders 1–32) + SIMD Equivalence | Q2 | `test_flac_encoding_controls.py` | `test_bitdepth_channels_blocksize.py` | `test_cross_decode_oracle_parity.py` | `test_rfc9639_conformance.py`, `test_paired_benchmarks.py` |
| F16 | Partitioned Rice / Rice2 Entropy Codec | Q1 | `test_flac_encoding_controls.py` | `test_bitdepth_channels_blocksize.py` | `test_cross_decode_oracle_parity.py` | `test_rfc9639_conformance.py` |
| F17 | Channel Decorrelation (L/S, R/S, M/S, 33-bit side) | Q1/Q2 | `test_flac_encoding_controls.py` | `test_bitdepth_channels_blocksize.py` | `test_cross_decode_oracle_parity.py` | `test_upstream_reference_scripts.py` |
| F18 | Streamable Subset, Frame Round-Trip & Q3 FP Safety | Q1/Q3 | `test_flac_encoding_controls.py`, `test_option_r1_proof_gates.py` | `test_cli_flag_boundaries.py` | `test_cross_decode_oracle_parity.py` | `test_rfc9639_conformance.py` |
| F19 | Pure-Rust Ogg Container & Ogg FLAC 1.0 | Q1 | `test_flac_containers.py` | `test_adversarial_corrupt_inputs.py` | `test_ogg_chained_and_seeking.py` | `test_upstream_reference_scripts.py`, `test_album_mastering_workflow.py` |
| F20 | Stream Decoder 11-State FSM & Metadata Filter | Q1 | `test_flac_modes_io.py` | `test_adversarial_corrupt_inputs.py` | `test_cross_decode_oracle_parity.py` | `test_rfc9639_conformance.py` |
| F21 | Missing-Frame Error Concealment (`-F`) | Q1 | `test_flac_modes_io.py` | `test_adversarial_corrupt_inputs.py` | `test_ogg_chained_and_seeking.py` | `test_upstream_reference_scripts.py` |
| F22 | Native, Ogg & Chained Seeking + Total Samples | Q1 | `test_flac_metadata_slicing_rg.py` | `test_cli_flag_boundaries.py` | `test_ogg_chained_and_seeking.py` | `test_upstream_reference_scripts.py` |
| F23 | Encoder Compression Presets (`-0`..`-8`) & Subset Validation | Q1/Q2 | `test_flac_encoding_controls.py` | `test_cli_flag_boundaries.py` | `test_cross_decode_oracle_parity.py` | `test_upstream_reference_scripts.py`, `test_paired_benchmarks.py` |
| F24 | Apodization (18 Windows) & LPC DSP Pipeline | Q3 | `test_flac_encoding_controls.py` | `test_cli_flag_boundaries.py` | `test_cross_decode_oracle_parity.py` | `test_upstream_reference_scripts.py` |
| F25 | Multithreaded Deterministic Encoding (`-j`) & Async MD5 | Q1/Q2 | `test_flac_encoding_controls.py` | `test_cli_flag_boundaries.py` | `test_slicing_mt_and_metaflac_multipass.py` | `test_paired_benchmarks.py` |
| F26 | Encoder Verify Mode (`-V`), `limit_min_bitrate` & Backpatching | Q1 | `test_flac_encoding_controls.py` | `test_cli_flag_boundaries.py` | `test_ogg_chained_and_seeking.py` | `test_upstream_reference_scripts.py` |
| F27 | Metadata Editing Levels 0, 1, 2 & Object CRUD | Q1 | `test_metaflac_global_streaminfo.py`, `test_metaflac_major_ops.py` | `test_metaflac_edge_cases.py` | `test_slicing_mt_and_metaflac_multipass.py` | `test_upstream_reference_scripts.py` |
| F28 | ReplayGain 1.0 Analysis & Synthesis | Q3 | `test_flac_metadata_slicing_rg.py`, `test_metaflac_shorthands.py` | `test_cli_flag_boundaries.py` | `test_replaygain_golden_and_synthesis.py` | `test_upstream_reference_scripts.py`, `test_album_mastering_workflow.py` |
| F29 | `grabbag` Cuesheet, Picture, Seektable, File & UTF-8 | Q1 | `test_flac_metadata_slicing_rg.py`, `test_metaflac_shorthands.py` | `test_metaflac_edge_cases.py` | `test_slicing_mt_and_metaflac_multipass.py` | `test_upstream_reference_scripts.py` |
| F30 | `flac` CLI Modes & I/O Control | Q1/Q4 | `test_flac_modes_io.py` | `test_cli_flag_boundaries.py` | `test_slicing_mt_and_metaflac_multipass.py` | `test_upstream_reference_scripts.py`, `test_album_mastering_workflow.py` |
| F31 | `flac` CLI Slicing (`--skip`, `--until`, `--cue`) | Q1 | `test_flac_metadata_slicing_rg.py` | `test_cli_flag_boundaries.py` | `test_slicing_mt_and_metaflac_multipass.py` | `test_album_mastering_workflow.py` |
| F32 | `flac` Container I/O (WAV, RF64, Wave64, AIFF, AIFF-C, RAW) | Q1 | `test_flac_containers.py` | `test_bitdepth_channels_blocksize.py`, `test_cli_flag_boundaries.py` | `test_cross_decode_oracle_parity.py` | `test_upstream_reference_scripts.py`, `test_album_mastering_workflow.py` |
| F33 | `flac` Foreign Metadata & FLAC-to-FLAC Re-encoding | Q1 | `test_flac_containers.py` | `test_cli_flag_boundaries.py` | `test_flac_to_flac_and_foreign_metadata.py` | `test_upstream_reference_scripts.py` |
| F34 | `flac` Ogg, Presets, Fine Controls, Metadata Gen, RG, Debug & Negatives | Q1–Q3 | `test_flac_encoding_controls.py`, `test_flac_metadata_slicing_rg.py` | `test_cli_flag_boundaries.py` | `test_cross_decode_oracle_parity.py`, `test_replaygain_golden_and_synthesis.py` | `test_upstream_reference_scripts.py` |
| F35 | `metaflac` Global Options & STREAMINFO Ops | Q1 | `test_metaflac_global_streaminfo.py` | `test_metaflac_edge_cases.py` | `test_slicing_mt_and_metaflac_multipass.py` | `test_upstream_reference_scripts.py` |
| F36 | `metaflac` VC, Cuesheet, Picture, RG, Seektable & Padding Shorthands | Q1/Q3 | `test_metaflac_shorthands.py` | `test_metaflac_edge_cases.py` | `test_slicing_mt_and_metaflac_multipass.py`, `test_replaygain_golden_and_synthesis.py` | `test_upstream_reference_scripts.py`, `test_album_mastering_workflow.py` |
| F37 | `metaflac` Major Operations & Exact Output Formatting | Q1 | `test_metaflac_major_ops.py` | `test_metaflac_edge_cases.py` | `test_slicing_mt_and_metaflac_multipass.py` | `test_upstream_reference_scripts.py` |
| F38 | Tier-2 Lean 4 Formal Proof Suite | Q1–Q3 | `test_option_r1_proof_gates.py` | — | — | — |
| F39 | Opaque-Box E2E Suite + C Oracle + Upstream `test_*.sh` + RFC 9639 Vectors | Q1–Q4 | All Tier 1 | All Tier 2 | All Tier 3 | All Tier 4 |
| F40 | Adversarial Hardening (Tier 5), Paired Benchmarks, Disassembly Gate & Audit | Q1–Q4 | `test_option_r1_proof_gates.py` | — | — | `test_paired_benchmarks.py` (+ Tier 5 in M7) |

### 2.2 Complete `flac` CLI Option Inventory (35 Short Flags, 102 Long Options)

- **Short options string (`src/flac/main.c:679`)**: `"0123456789aA:b:cdefFhj:l:mMo:pP:q:r:sS:tT:vVw"` (35 short flags: 10 digits + 25 letters).
- **Modes (6)**: Encode (default), `-d`/`--decode`, `-t`/`--test`, `-a`/`--analyze`, `-v`/`--version`, `-h`/`--help`, plus no-args short usage (exit `0`).
- **General & I/O (19)**: `-h`/`--help`, `-v`/`--version`, `-d`/`--decode`, `-a`/`--analyze`, `-t`/`--test`, `-c`/`--stdout`, `-s`/`--silent`, `--totally-silent`, `-w`/`--warnings-as-errors`, `-f`/`--force`, `--delete-input-file`, `--preserve-modtime`, `--keep-foreign-metadata`, `--keep-foreign-metadata-if-present`, `--output-prefix=STR`, `-o`/`--output-name=FILE`, `--skip={#|MM:SS[.sss]}`, `--until={#|[+|-]MM:SS[.sss]}`, `--channel-map=none`.
- **Decoding (3)**: `-F`/`--decode-through-errors`, `--cue=[#.#][-[#.#]]`, `--apply-replaygain-which-is-not-lossless[=SPEC]`.
- **Metadata & ReplayGain (9)**: `--cuesheet=FILE`, `--no-cued-seekpoints`, `--picture={FILE|SPEC}`, `-T`/`--tag=FIELD=VALUE`, `--tag-from-file=FIELD=FILE`, `--replay-gain`, `-S`/`--seekpoint={#|X|#x|#s}`, `-P`/`--padding=#`, `--no-utf8-convert`.
- **Presets (12)**: `-0`/`--compression-level-0`/`--fast`, `-1`..`-7`, `-8`/`--compression-level-8`/`--best`, `-9`/`--compression-level-9` (reserved → exit `1`).
- **8 Mutually Exclusive `--force-*-format` Flags**: `--force-raw-format`, `--force-aiff-format`, `--force-rf64-format`, `--force-wave64-format`, `--force-legacy-wave-format`, `--force-extensible-wave-format`, `--force-aiff-c-none-format`, `--force-aiff-c-sowt-format`.
- **Ogg Flags (3)**: `--ogg`, `--decode-chained-stream`, `--serial-number=#`.
- **Fine Encoder, RAW & Misc (20)**: `-V`/`--verify`, `--lax`, `--ignore-chunk-sizes`, `-b`/`--blocksize=#`, `-e`/`--exhaustive-model-search`, `-l`/`--max-lpc-order=#`, `-A`/`--apodization=FUNCS`, `-m`/`--mid-side`, `-M`/`--adaptive-mid-side`, `-p`/`--qlp-coeff-precision-search`, `-q`/`--qlp-coeff-precision=#`, `-r`/`--rice-partition-order=[min,]max`, `-j`/`--threads=#`, `--endian={big|little}`, `--channels=#`, `--bps=#`, `--sample-rate=#`, `--sign={signed|unsigned}`, `--input-size=#`, `--error-on-compression-fail`, `--limit-min-bitrate`.
- **Analysis (2)**: `--residual-gnuplot`, `--residual-text`.
- **All 18 `-A` Apodization Windows**: `bartlett`, `bartlett_hann`, `blackman`, `blackman_harris_4term_92db`, `connes`, `flattop`, `gauss(STDDEV)`, `hamming`, `hann`, `kaiser_bessel`, `nuttall`, `rectangle`, `triangle`, `tukey(P)`, `partial_tukey(N[/OV[/P]])`, `punchout_tukey(N[/OV[/P]])`, `subdivide_tukey(N[/P])`, `welch`.
  > **Delimiter Note**: Despite `man/flac.md` erroneously saying "comma-separated", `libFLAC` splits `-A` ONLY on **`';'`** (`src/libFLAC/stream_encoder.c:1953`). Always use `-A "hann;hamming"` or repeated `-A hann -A hamming`.
- **All 22+2 `--no-*` Negative Options**: `--no-preserve-modtime`, `--no-decode-through-errors`, `--no-silent`, `--no-force`, `--no-seektable`, `--no-delete-input-file`, `--no-keep-foreign-metadata`, `--no-replay-gain`, `--no-ignore-chunk-sizes`, `--no-utf8-convert`, `--no-lax`, `--no-ogg`, `--no-exhaustive-model-search`, `--no-mid-side`, `--no-adaptive-mid-side`, `--no-qlp-coeff-prec-search`, `--no-padding`, `--no-verify`, `--no-warnings-as-errors`, `--no-residual-gnuplot`, `--no-residual-text`, `--no-error-on-compression-fail`, plus `--no-cued-seekpoints` and `--no-md5-sum`.
- **Undocumented Debug Flags (4)**: `--disable-constant-subframes`, `--disable-fixed-subframes`, `--disable-verbatim-subframes`, `--no-md5-sum`.

### 2.3 Complete `metaflac` CLI Option Inventory (59 Options)

- **Global Options (7)**: `-o FILE`/`--output-name=FILE`, `--preserve-modtime` (default OFF), `--with-filename`, `--no-filename`, `--no-utf8-convert`, `--dont-use-padding`, `--no-cued-seekpoints`.
- **Shorthand Operations (38)**:
  - *STREAMINFO Show (9)*: `--show-md5sum`, `--show-min-blocksize`, `--show-max-blocksize`, `--show-min-framesize`, `--show-max-framesize`, `--show-sample-rate`, `--show-channels`, `--show-bps`, `--show-total-samples`.
  - *STREAMINFO Set (9)*: `--set-md5sum`, `--set-min-blocksize`, `--set-max-blocksize`, `--set-min-framesize`, `--set-max-framesize`, `--set-sample-rate`, `--set-channels` (**BUG-6** on `0`), `--set-bps`, `--set-total-samples`.
  - *Vorbis Comment (11)*: `--show-vendor-tag`, `--show-all-tags`, `--show-tag`, `--remove-all-tags`, `--remove-all-tags-except`, `--remove-tag`, `--remove-first-tag`, `--set-tag`, `--set-tag-from-file`, `--import-tags-from`, `--export-tags-to`.
  - *Cuesheet (2)*: `--import-cuesheet-from`, `--export-cuesheet-to`.
  - *Picture (2)*: `--import-picture-from`, `--export-picture-to`.
  - *Seektable (1)*: `--add-seekpoint`.
  - *ReplayGain (3)*: `--add-replay-gain`, `--scan-replay-gain`, `--remove-replay-gain`.
  - *Padding (1)*: `--add-padding`.
- **Major Operations (8)**: `--help`, `--version`, `--list`, `--append`, `--remove`, `--remove-all`, `--merge-padding`, `--sort-padding`.
- **Modifiers (6)**: `--block-number`, `--block-type`, `--except-block-type`, `--data-format={binary|binary-headerless|text}`, `--application-data-format={hexdump|text}`, `--from-file` (parsed, unimplemented upstream).
- **4-Phase Shorthand Execution Order (`src/metaflac/operations.c:407-471`)**:
  1. Per file: all shorthand operations in CLI order *except* `--add-seekpoint`, `--add-replay-gain`, `--scan-replay-gain`.
  2. Per file: `--add-seekpoint` (including cued seekpoints from `--import-cuesheet-from`).
  3. Per file: write if mutated (sorting padding if `use_padding`).
  4. Across all files jointly: `--add-replay-gain` / `--scan-replay-gain`.

### 2.4 Option R1 Proof & Contract Gates (`--mode rust` Only)

Executed externally by `e2e_tests/tier1/test_option_r1_proof_gates.py` (cleanly raises `SkipTest` in `--mode c-oracle`):
1. Static escape audit: `0` occurrences of `admit`, `assume`, or `sorry` across `rust/` and `proofs/`.
2. TCB confinement audit: `external_body` / `unsafe` confined strictly to `rust/flac-core/src/simd_*.rs` and feature-gated `rust/flac-core/src/ffi.rs`.
3. Pure-Rust no-C-link check: `ldd` / `nm` on target `flac` and `metaflac` confirms zero linkage to `libFLAC` or `libogg`.
4. `proofs/tier1_gate.sh` exits `0` (`verus --compile`, `gappa proofs/gappa/*.g`, `cargo test --release`, `objdump -d` `0 panic_bounds_check`).
5. `proofs/tier2_lean_gate.sh` exits `0` (`lake build`, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`, `0 sorryAx`).

---

## 3. Test Architecture & Contracts

### 3.1 Runner CLI (`e2e_tests/run_e2e.py`)

```bash
python3 e2e_tests/run_e2e.py \
  --tier {1|2|3|4|all} \
  [--target-bin-dir /path/to/bin_dir] \
  [--oracle-bin-dir /home/antigravity/.cache/flac-c-ref-build] \
  --mode {c-oracle|rust} \
  [--rfc-vectors-dir /home/antigravity/.cache/ietf-flac-test-files] \
  [--filter PATTERN] \
  [--json-out /tmp/e2e_results.json] \
  [--keep-tmp] \
  [--self-check]
```

- **Defaults & Validation**:
  - `--tier` defaults to `all`.
  - `--mode` defaults to `c-oracle`.
  - `--oracle-bin-dir` defaults to `/home/antigravity/.cache/flac-c-ref-build`.
  - `--rfc-vectors-dir` defaults to `/home/antigravity/.cache/ietf-flac-test-files`.
  - When `--mode c-oracle` and `--target-bin-dir` is omitted, `--target-bin-dir` defaults to `--oracle-bin-dir`.
  - When `--mode rust` and `--target-bin-dir` is omitted, the runner prints an error to stderr and exits `2`.
- **Result Statuses (`TestStatus`)**:
  - `PASS`: Test completed with no exception.
  - `FAIL`: Test raised `AssertionError` (without active `c-oracle` bug exemption), or raised `ExpectedCOracleBug` in `--mode rust`.
  - `ERROR`: Test raised an unexpected non-assertion exception.
  - `SKIP`: Test raised `SkipTest(reason)` (reserved for Rust-only proof gates under `--mode c-oracle` or genuinely absent optional third-party tools like `oggz`/`oggenc`).
  - `XFAIL_C_ORACLE`: In `--mode c-oracle`, test raised `ExpectedCOracleBug`, or raised `AssertionError` when decorated with `c_oracle_bug="BUG-N"`. Counts as non-failing for C oracle self-validation.
- **Exit Codes**:
  - `0`: `failed == 0` AND `errors == 0` AND `total > 0`.
  - `1`: `failed > 0` OR `errors > 0`.
  - `2`: CLI argument error, missing binaries, module import/discovery error, or `0` tests matched/executed.

### 3.2 Test Module Discovery Contract

- Modules live at `e2e_tests/tier{1,2,3,4}/test_*.py` and are discovered in deterministic sorted order `(tier, filename, registration_order)`.
- Each module registers tests using either (or both):
  1. Decorator `@test_case(tier=N, feature="FXX", name="...", c_oracle_bug=None)` on `def test_fn(ctx: TestContext) -> None: ...`
  2. Hook `def register_tests(suite: TestSuite) -> None:` calling `suite.register(tier=N, feature="FXX", name="...", fn=..., c_oracle_bug=None)`.
- Duplicate `tier{N}::{feature}::{name}` IDs raise `ValueError` at discovery time.
- `--filter PATTERN` matches case-insensitive regex (falling back to literal substring) against `tier{N}::{feature}::{name}` and `{module}::{name}`.

### 3.3 `e2e_tests/lib/` Public API Contract (For Downstream E2E-2 & E2E-3 Test Writers)

All symbols below are re-exported from `lib` (`from lib import ...`):

1. **`e2e_tests/lib/cli.py`**:
   - `CmdResult(returncode: int, stdout: bytes, stderr: bytes, elapsed_s: float, cmd: list[str], timed_out: bool = False)` with properties `ok`, `stdout_text`, `stderr_text`.
   - `BinaryPaths(flac: Path, metaflac: Path, test_streams: Optional[Path] = None, test_seeking: Optional[Path] = None)`.
   - `discover_binaries(bin_dir: Path | str, *, require_helpers: bool = False) -> BinaryPaths`: auto-detects `<dir>/<tool>`, `<dir>/objs/<tool>`, `<dir>/bin/<tool>`, `<dir>/src/<tool>/<tool>`, and `<dir.parent>/src/<tool>/<tool>` when `<dir>` is `objs` or `bin`; verifies `is_file()` and `os.access(..., os.X_OK)`.
   - `run_cmd(cmd, *, cwd=None, stdin_bytes=None, env=None, timeout=120.0) -> CmdResult`.
2. **`e2e_tests/lib/runner.py`**:
   - `SkipTest`, `ExpectedCOracleBug(message="", bug_id=None)`, `TestStatus`, `TestCase`, `TestResult`, `SuiteReport`, `TestSuite`, `GLOBAL_REGISTRY`, `@test_case(...)`, `run_suite(...)`.
   - `TestContext` fields: `target_flac`, `target_metaflac`, `oracle_flac`, `oracle_metaflac`, `oracle_test_streams`, `oracle_test_seeking`, `mode`, `repo_root`, `rfc_vectors_dir`, `tmp_dir`, `keep_tmp`; properties `is_c_oracle_mode`, `is_rust_mode`; methods `mktemp_dir(prefix="work_")`, `run_target_flac`, `run_target_metaflac`, `run_oracle_flac`, `run_oracle_metaflac`, `run_oracle_test_streams`, `run_oracle_test_seeking`.
   - Per-run root temp workspace is created via `tempfile.mkdtemp(prefix="flac_e2e_")`, with a fresh isolated subdir per test case, automatically cleaned up in `finally` unless `--keep-tmp` is passed.
3. **`e2e_tests/lib/audio_gen.py`**:
   - `PcmAudio(sample_rate: int, bps: int, channels: int, samples: list[list[int]])` (validates `1..8` ch, `4..32` bps, `sr > 0`, sample bounds; properties/methods `num_samples`, `slice(start, end)`).
   - Signal generators (all 4..32 bps, 1..8 ch): `gen_sine`, `gen_multitone`, `gen_full_scale_deflection`, `gen_alternating_minmax`, `gen_constant`, `gen_wasted_bits`, `gen_prng_noise`, `gen_impulses`, `gen_quiet`.
   - Packing/unpacking: `pack_pcm_samples`, `unpack_pcm_samples`, `sample_bounds`, `clamp_sample`.
   - Container writers & readers: `write_wav`/`read_wav` (PCM & Extensible + foreign chunks), `write_rf64`/`read_rf64` (`ds64` + sentinels + foreign chunks), `write_w64`/`read_w64` (Wave64 GUIDs + 8B alignment + foreign chunks), `encode_sane80`/`decode_sane80`, `write_aiff`/`read_aiff`, `write_aifc`/`read_aifc` (`NONE`/`sowt`, optional `FVER`), `write_raw`/`read_raw`.
   - Constants: `DEFAULT_WAV_CHANNEL_MASKS`, `KSDATAFORMAT_SUBTYPE_PCM`, `W64_RIFF_GUID`, `W64_WAVE_GUID`, `W64_FMT_GUID`, `W64_DATA_GUID`, `W64_JUNK_GUID`, `AIFC_FVER_TIMESTAMP`.
   - Metadata fixtures: `gen_cuesheet`, `gen_invalid_cuesheet` (`"bad_track_order"`, `"bad_index"`, `"empty"`, `"missing_index"`, `"index_before_track"`), `gen_png` (RGB & indexed, 32x32 type-1 icon), `gen_jpeg`, `gen_gif` (`>= 35` B), `gen_vorbis_comment_file` (UTF-8 LF & CRLF).
4. **`e2e_tests/lib/verify.py`**:
   - `fnv1a_64(data: bytes) -> int`, `md5_hex(data: bytes) -> str`.
   - `pcm_to_flac_md5_bytes(audio: PcmAudio) -> bytes` & `pcm_md5_hex(audio: PcmAudio) -> str` (canonical RFC 9639 §8.2 sign-extended LE interleaved sample stream for all 4..32 bps).
   - `StreamInfo` dataclass + `parse_streaminfo(flac_path) -> StreamInfo`.
   - `decode_to_pcm_via_oracle(oracle_flac, flac_path, tmp_dir, *, ogg=False, extra_args=None, timeout=120.0) -> PcmAudio`.
   - `assert_pcm_equal`, `assert_cmd_ok`, `assert_cmd_fail`, `assert_files_equal`.

### 3.4 Out-of-Tree Artifacts & Exact Vector Counts

1. **Out-of-Tree C Reference Oracle**: `/home/antigravity/.cache/flac-c-ref-build`
   - Built binaries:
     - `src/flac/flac`, `src/metaflac/metaflac`, `src/test_streams/test_streams`, `src/test_seeking/test_seeking`
     - Convenience symlinks in `objs/{flac,metaflac,test_streams,test_seeking}` (both `<build>` and `<build>/objs` are auto-detected by `discover_binaries`).
   - Verified `build.ninja`: **0** fast-math/associative-math flags; `-O3 -ffp-contract=off -mfpmath=sse` present.
   - Verified `config.h`: `#define OGG_FOUND 1`, `#define PACKAGE_VERSION "1.5.0"`, `#define GIT_COMMIT_HASH "59fa340"`.
2. **Official IETF RFC 9639 Conformance Vectors**: `/home/antigravity/.cache/ietf-flac-test-files` (shallow clone of `https://github.com/ietf-wg-cellar/flac-test-files.git`, branch `main`, CC0-1.0)
   - Root: `LICENSE.txt`, `README.txt` (2 files).
   - `subset/`: **64 `.flac`** + 3 helper files (`README.txt`, `playlist.html`, `playlist.m3u`) = 67 files (~280.7 MiB).
   - `uncommon/`: **11 `.flac`** + `README.txt` = 12 files (~13.3 MiB).
   - `faulty/`: **11 `.flac`** + `README.txt` = 12 files (~1.6 MiB).
   - **Total**: **86 `.flac` files** (93 non-`.git` files total, 0 `.md5`/`.sha256` sidecars — correctness is verified via embedded `STREAMINFO` MD5 + byte-exact C oracle differential decoding).

---

## 4. Documented C Oracle Exceptions & Preserved Upstream Reference Quirks

### 4.1 Known Upstream `xiph/flac` `1.5.0-35-g59fa340` C Bugs (Fixed in Rust)

Tests exercising these defects MUST annotate `c_oracle_bug="BUG-N"` (and/or raise `ExpectedCOracleBug` when detecting the C bug in `--mode c-oracle`). In `--mode rust`, the fixed behavior is strictly required (`FAIL` if bug persists).

| ID | Upstream Source (`file:line`) | Root Defect in C Oracle | `--mode c-oracle` Behavior | Strict `--mode rust` Requirement |
|---|---|---|---|---|
| **BUG-1** | `src/libFLAC/ogg_decoder_aspect.c:94` | `memcmp((&aspect->working_page.body) + 1, "FLAC", 4)` takes pointer-to-member address and omits `== 0`. | Non-FLAC Ogg BOS page starting with `0x7F` + non-`"FLAC"` magic is misidentified as FLAC BOS. | Safely check `&body[1..5] == b"FLAC"` and skip non-FLAC BOS pages. |
| **BUG-2** | `src/libFLAC/ogg_decoder_aspect.c:267` | `uint32_t total_samples = 0` overflows at `2^32` samples across chained Ogg links. | Chained Ogg link seeking wraps at `4,294,967,296` samples. | Use `u64` accumulator across all chained links. |
| **BUG-3** | `src/libFLAC/stream_encoder.c:4339-4340, 4370` | `subdivide_tukey` copies/subtracts only `max_order` lags instead of `max_order + 1` (off-by-one lag drop). | Still lossless, but lag `max_order` uses stale value in punchout autocorrelation. | Copy and subtract full `0..=max_order` (`max_order + 1` elements). |
| **BUG-4** | `src/flac/decode.c:1589-1593` | 32-bit unsigned RAW decode omits `+0x80000000` bias restoration. | 32-bit unsigned RAW encode→decode flips MSB of every sample (not lossless!). | Toggle MSB (`^ 0x8000_0000`) so 32-bit unsigned RAW round-trip is 100% byte-identical. |
| **BUG-5** | `src/metaflac/operations.c:767-769` | `for(i=0; i<data_len; i++) if(raw) local_fwrite(data, 1, data_len, stdout)` writes `L * L` bytes! | `metaflac --no-utf8-convert --list` repeats `APPLICATION` payload `L` times. | Write `APPLICATION` payload exactly once (`L` bytes total). |
| **BUG-6** | `src/metaflac/options.c:494` | Missing `value == 0` guard in `--set-channels=#`. | `metaflac --set-channels=0` exits `0` and corrupts `STREAMINFO` to 8 channels. | Reject `--set-channels=0` with exit code `1` and stderr error message. |

### 4.2 Preserved `xiph/flac` 1.5.0 Behaviors & Test Gotchas

1. **Foreign Metadata Block 0 Layout (`src/flac/foreign_metadata.c`)**: Block 0 is a single 12-byte `APPLICATION` block (`RIFF`/`RF64` + 4B size + `WAVE`, or `FORM` + 4B size + `AIFF`/`AIFC`), or a single 40-byte block for Wave64.
2. **Compression Preset Slot-0 Override Order (`src/flac/main.c:1227-1231`)**: Presets `-0`..`-8` always apply *before* explicit encoder flags regardless of CLI order (`-l 12 -6` == `-7`, `-0M` == `-M0` == `-1`).
3. **ReplayGain 1.0 Exact 15 Golden dB Targets (`test/test_replaygain.sh:93-105`)**: On a 1 kHz full-scale 24-bit mono sine (220,500 samples): `8000: -12.73`, `11025: -12.91`, `12000: -12.98`, `16000: -13.27`, `18900: -13.41`, `22050: -13.77`, `24000: -13.82`, `28000: -14.06`, `32000: -14.08`, `36000: -14.12`, `37800: -14.18`, `44100: -14.17`, `48000: -14.16`, `96000: -14.16`, `192000: -14.16`.
4. **`-A` Apodization Delimiter**: Semicolon `';'` ONLY (not comma).
5. **`--preserve-modtime` Default Difference**: ON by default in `flac`, OFF by default in `metaflac`.
6. **Empty Tag Value Difference**: `flac -T "ARTIST="` silently skips the tag; `metaflac --set-tag="ARTIST="` stores an empty-valued tag.
7. **`--version` String on Git vs Release Builds**: Because the upstream git baseline is `1.5.0-35-g59fa340` (untagged commit `59fa340`), CMake embeds `GIT_COMMIT_VERSION_HASH`, so the C oracle outputs `flac git-59fa340 20261028` and `metaflac git-59fa340 20261028`, while tagged/Rust `1.5.0` builds output `flac 1.5.0` and `metaflac 1.5.0`. Tests checking `--version` should accept `^(flac|metaflac) (1\.5\.0|git-[0-9a-f]+ [0-9]{8})$` (and `test_metaflac.sh` requires `git_commit_version_hash=yes` in `common.sh` to avoid hardcoded vendor-date mismatches on `case07`).
8. **Misc 1.5.0 Constraints**: `-S #s` / `--add-seekpoint=#s` clamps to `max(samples, sr / 2)`; AIFF >2ch requires `--channel-map=none`; `-9` is reserved (exit `1`); `-H`/`--explain` and `--sector-align` were removed in 1.5.0.

---

## 5. Real-World Application Scenarios (Tier 4)

1. **Isolated Sandbox Wrapper for Upstream `test_*.sh` (`tier4/test_upstream_reference_scripts.py`)**:
   - **PATH-Prepending Trap**: `test/common.sh.in` and all `test_*.sh` scripts prepend `../objs/$CMAKE_CONFIG_TYPE`, `../objs`, `../src/flac`, `../src/metaflac`, `../objs/$BUILD/bin` **ahead** of caller `$PATH`. Running them directly inside `/home/antigravity/.cache/flac-c-ref-build/test` would silently execute C binaries instead of target binaries!
   - **Required Isolation Protocol**: Create a clean temporary staging tree `<stage>/`:
     - `<stage>/test/common.sh` rendered from `test/common.sh.in` with `top_srcdir=/home/antigravity/nusu-github/flac-rs`, `top_builddir=<stage>`, `EXEEXT=""`, `GIT_COMMIT_VERSION_HASH=yes`.
     - Pre-create `<stage>/test/metaflac-test-files/` and `<stage>/test/cuesheets/`.
     - Populate symlinks cleanly separating target binaries (`<stage>/src/flac/flac` → target `flac`, `<stage>/src/metaflac/metaflac` → target `metaflac`) from C oracle fixture/seeking helpers (`<stage>/src/test_streams/test_streams` → oracle `test_streams`, `<stage>/src/test_seeking/test_seeking` → oracle `test_seeking`), with `<stage>/objs/debug/bin` symlinking the same 4 binaries so every script's `PATH` order resolves deterministically.
     - Execute `generate_streams.sh`, `test_flac.sh`, `test_metaflac.sh`, `test_replaygain.sh`, `test_seeking.sh`, `test_streams.sh`, and `test_compression.sh` with `cwd=<stage>/test`, `FLAC__TEST_LEVEL=1` (never `>1`, which streams 68.7 GB in `test_flac.sh`), `ECHO_N=-n`, `ECHO_C=""`. (Optional `oggz`/`oggenc` sub-blocks in `test_seeking.sh` skip cleanly when uninstalled.)
2. **Full RFC 9639 Conformance Suite (`tier4/test_rfc9639_conformance.py`)**:
   - Exercises all **86 `.flac` files** in `/home/antigravity/.cache/ietf-flac-test-files`:
     - `subset/` (64 files): Target `flac -t` exits `0`, embedded `STREAMINFO` MD5 passes, and target `flac -d` output matches C oracle decoded PCM **byte-for-byte** (provide generous timeout for `#44` [42.3 MB] and `#55` [87.3 MB]).
     - `uncommon/` (11 files): Zero crashes/hangs under `flac -t` and `flac -d`; exit-code parity with C oracle; byte-exact PCM parity on every file the C oracle decodes cleanly (`05`, `07`, `08`, `09`, `10`, `11`, etc.).
     - `faulty/` (11 files): Zero crashes (no signal/panic) and bounded completion under both `flac -t` and `flac -d -F`; exit-code parity with C oracle.
3. **Multi-Track Album Mastering Workflow (`tier4/test_album_mastering_workflow.py`)**:
   - Realistic end-to-end audio mastering pipeline: generate multi-track album inputs across WAV (16-bit & 24-bit Extensible 6ch), RF64 (with foreign chunks), and AIFF → encode with `-8 -V`, UTF-8 Vorbis comments, 32x32 PNG icon + JPEG cover art, CD-DA cuesheet, and seektable → compute album & track ReplayGain via `metaflac --add-replay-gain` → perform multi-pass `metaflac` tag/padding edits (`--sort-padding`, `--merge-padding`) → re-encode to Ogg FLAC (`--ogg`) → verify `--skip`/`--until`/`--cue` sliced lossless decoding and `--apply-replaygain-which-is-not-lossless` synthesis against the C oracle.
4. **Paired C-vs-Rust Performance Benchmark Protocol (`tier4/test_paired_benchmarks.py`)**:
   - Honors Option R1 §4 & §7.1 benchmark hygiene: both C oracle and Rust release binaries obey strict IEEE-754 (`-ffp-contract=off -mfpmath=sse`, zero fast-math).
   - Generates deterministic multi-megabyte representative audio payloads (CD 16-bit 44.1 kHz stereo & Hi-Res 24-bit 96 kHz stereo), performs warmup runs followed by interleaved paired C/Rust timing iterations for encode (`-0`, `-5`, `-8`) and decode (`-d`), computes median throughput (MB/s and real-time ratio), and enforces the Option R1 `≥ 0.95×` C reference target in `--mode rust` (reporting baseline metrics in `--mode c-oracle`).

---

## 6. Coverage Thresholds & Exit Criteria

| Tier | Scope | Minimum Coverage Threshold | Pass Requirement |
|---|---|---|---|
| **Tier 1** | Isolated Feature Happy Paths + Option R1 Proof Gates | **≥ 5 isolated tests per observable feature** across `F01`–`F40`, covering all `flac` modes/containers/presets/18 windows/metadata/RG and all `metaflac` globals/shorthands/major ops + Rust proof gates | **100% pass** (0 `FAIL`, 0 `ERROR`) |
| **Tier 2** | Boundary, Corner Cases & Adversarial Inputs | **≥ 5 tests per feature**: bit depths `4..32`, channels `1..8`, blocksizes `16..65535`, wasted bits, 33-bit side, CLI flag boundaries, corrupt/truncated/ID3/bad-CRC streams, `oss-fuzz/seedcorpus/` (all 9 `.fuzz` files both unwrapped per harness spec and raw/mutated) | **100% pass** (0 `FAIL`, 0 `ERROR`) |
| **Tier 3** | Cross-Feature Pairwise Combinations & C Oracle Parity | Bidirectional target↔oracle cross-decode parity matrix, FLAC-to-FLAC & foreign metadata round-trips (WAV/RF64/W64/AIFF/AIFC), Ogg chained & seeking, 15 ReplayGain golden targets + synthesis, slicing × MT (`-j 1` vs `-j 4` bit-identical) × multi-pass `metaflac` | **100% pass** (0 `FAIL`, 0 `ERROR`) |
| **Tier 4** | Real-World Scenarios, Upstream Scripts, RFC 9639 & Benchmarks | All 7 CLI upstream `test_*.sh` scripts (`FLAC__TEST_LEVEL=1`), all **86 RFC 9639 `.flac` vectors**, multi-track album mastering workflow, paired C-vs-Rust benchmarks | **100% pass** (0 `FAIL`, 0 `ERROR`) |

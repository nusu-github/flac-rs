# E2E Test Suite Readiness Report (`TEST_READY.md`)

- **Status**: `READY` *(Completion signal for the E2E Testing Track — Feature `F39`; ready to unblock Milestone **M7** once **M5** and **M6** complete)*
- **Validation Date (UTC)**: `2026-12-04` (`2026-12-04T19:56:18Z` – `2026-12-04T20:05:06Z`)
- **Target Repository Baseline**: `xiph/flac` `1.5.0-35-g59fa340` (short SHA `59fa340`, full SHA `59fa3402cb19b6b7c85b916f138cfb03c7b27504`, branch `master`)
- **Authoritative Specifications**:
  - [`PROJECT.md`](PROJECT.md) — Option R1 architecture, `F01`–`F40` feature inventory, and milestone blueprint
  - [`TEST_INFRA.md`](TEST_INFRA.md) — Opaque-box E2E test philosophy, CLI/module contracts, coverage thresholds, and C oracle exceptions
  - [`.agents/teamwork/sentinel/OPTION_R1_TECH_STACK_PROPOSAL.md`](.agents/teamwork/sentinel/OPTION_R1_TECH_STACK_PROPOSAL.md) — Option R1 hybrid verification & numerical/compiler contract
  - [`.agents/teamwork/ORIGINAL_REQUEST.md`](.agents/teamwork/ORIGINAL_REQUEST.md) — Original user request and verbatim Option R1 specification

---

## 1. Exact Runner Commands

All commands are run from the repository root (`/home/antigravity/nusu-github/flac-rs`) and prefixed with `PYTHONDONTWRITEBYTECODE=1` so zero `__pycache__` / `.pyc` artifacts are created inside `e2e_tests/`.

### 1.1 Harness & Oracle Self-Check (`tier0`, 10 Tests)

```bash
PYTHONDONTWRITEBYTECODE=1 python3 e2e_tests/run_e2e.py --self-check
```

### 1.2 C Reference Oracle Self-Validation (`--mode c-oracle`, 125 Tests)

```bash
# Unified full Tiers 1–4 validation against the out-of-tree C oracle (~8.5–10 min)
PYTHONDONTWRITEBYTECODE=1 python3 e2e_tests/run_e2e.py --tier all --mode c-oracle

# Individual tiers against C oracle
PYTHONDONTWRITEBYTECODE=1 python3 e2e_tests/run_e2e.py --tier 1 --mode c-oracle
PYTHONDONTWRITEBYTECODE=1 python3 e2e_tests/run_e2e.py --tier 2 --mode c-oracle
PYTHONDONTWRITEBYTECODE=1 python3 e2e_tests/run_e2e.py --tier 3 --mode c-oracle
PYTHONDONTWRITEBYTECODE=1 python3 e2e_tests/run_e2e.py --tier 4 --mode c-oracle
```

*(Note: `--oracle-bin-dir` defaults to `/home/antigravity/.cache/flac-c-ref-build`, and `--rfc-vectors-dir` defaults to `/home/antigravity/.cache/ietf-flac-test-files`. In `--mode c-oracle`, omitting `--target-bin-dir` automatically defaults it to `--oracle-bin-dir`.)*

### 1.3 Rust Release Binary Validation (Milestone M7 Phase 1, `--mode rust`)

```bash
# Sequential tier-by-tier gate (M7 Phase 1 prerequisite: cargo build --release)
PYTHONDONTWRITEBYTECODE=1 python3 e2e_tests/run_e2e.py --tier 1 --mode rust --target-bin-dir target/release
PYTHONDONTWRITEBYTECODE=1 python3 e2e_tests/run_e2e.py --tier 2 --mode rust --target-bin-dir target/release
PYTHONDONTWRITEBYTECODE=1 python3 e2e_tests/run_e2e.py --tier 3 --mode rust --target-bin-dir target/release
PYTHONDONTWRITEBYTECODE=1 python3 e2e_tests/run_e2e.py --tier 4 --mode rust --target-bin-dir target/release

# Unified full Tiers 1–4 Rust validation (explicit --oracle-bin-dir shown for clarity; matches default)
PYTHONDONTWRITEBYTECODE=1 python3 e2e_tests/run_e2e.py \
  --tier all \
  --mode rust \
  --target-bin-dir target/release \
  --oracle-bin-dir /home/antigravity/.cache/flac-c-ref-build \
  --json-out /tmp/e2e_rust_report.json
```

### 1.4 Filtering, JSON Reporting, Temp Retention & Exit Codes

```bash
# Regex/substring filter (case-insensitive against tier{N}::{feature}::{name} and {module}::{name})
PYTHONDONTWRITEBYTECODE=1 python3 e2e_tests/run_e2e.py --tier 2 --mode c-oracle --filter "bug[456]"

# Machine-readable JSON report + keep per-run /tmp/flac_e2e_* workspace for debugging
PYTHONDONTWRITEBYTECODE=1 python3 e2e_tests/run_e2e.py \
  --tier 3 --mode c-oracle --filter "replaygain" --json-out /tmp/e2e_rg.json --keep-tmp
```

- **Exit Code `0`**: `failed == 0` AND `errors == 0` AND `total > 0` (`PASS`, `SKIP`, and `XFAIL_C_ORACLE` permit exit `0`).
- **Exit Code `1`**: `failed > 0` OR `errors > 0` (any `AssertionError`, `ExpectedCOracleBug` in `--mode rust`, or unexpected exception).
- **Exit Code `2`**: Invalid CLI arguments (e.g., `--mode rust` without `--target-bin-dir`), missing/non-executable binaries, module import/discovery error, or `0` tests matched/executed.

---

## 2. Complete Test Inventory & Coverage Summary

The standalone harness comprises **27 pure Python 3.12 stdlib files** (`10,802` lines total: `e2e_tests/run_e2e.py`, 5 core library modules under `e2e_tests/lib/`, and **21 test modules** across `e2e_tests/tier{1,2,3,4}/`), with **0** third-party Python dependencies and **0** imports from `Cargo.toml` or `rust/` internals.

### 2.1 Per-Tier & Per-Module Inventory (125 Tier 1–4 Tests + 10 Self-Check = 135 Total)

| Tier | Module | Tests | `--mode c-oracle` (PASS / SKIP / XFAIL) | `--mode rust` Required (PASS / SKIP / XFAIL) | Live C-Oracle Time |
|---|---|---:|---|---|---:|
| `0` (`--self-check`) | `e2e_tests/run_e2e.py` (`self_check`) | **10** | **10** / 0 / 0 | **10** / 0 / 0 | `3.07s` |
| **Tier 1** | `tier1.test_flac_containers` | 7 | 7 / 0 / 0 | 7 / 0 / 0 | `0.710s` |
| **Tier 1** | `tier1.test_flac_encoding_controls` | 6 | 6 / 0 / 0 | 6 / 0 / 0 | `0.933s` |
| **Tier 1** | `tier1.test_flac_metadata_slicing_rg` | 6 | 6 / 0 / 0 | 6 / 0 / 0 | `3.157s` |
| **Tier 1** | `tier1.test_flac_modes_io` | 8 | 8 / 0 / 0 | 8 / 0 / 0 | `0.501s` |
| **Tier 1** | `tier1.test_metaflac_global_streaminfo` | 5 | 5 / 0 / 0 | 5 / 0 / 0 | `0.812s` |
| **Tier 1** | `tier1.test_metaflac_major_ops` | 5 | 5 / 0 / 0 | 5 / 0 / 0 | `0.328s` |
| **Tier 1** | `tier1.test_metaflac_shorthands` | 5 | 5 / 0 / 0 | 5 / 0 / 0 | `1.228s` |
| **Tier 1** | `tier1.test_option_r1_proof_gates` | 5 | 0 / **5** / 0 | **5** / 0 / 0 | `0.000s` |
| *Tier 1 Subtotal* | *8 modules* | **47** | **42 / 5 / 0** | **47 / 0 / 0** | **`7.670s`** |
| **Tier 2** | `tier2.test_adversarial_corrupt_inputs` | 6 | 6 / 0 / 0 | 6 / 0 / 0 | `3.704s` |
| **Tier 2** | `tier2.test_bitdepth_channels_blocksize` | 7 | 6 / 0 / **1** | 7 / 0 / 0 | `1.408s` |
| **Tier 2** | `tier2.test_cli_flag_boundaries` | 5 | 5 / 0 / 0 | 5 / 0 / 0 | `0.717s` |
| **Tier 2** | `tier2.test_metaflac_edge_cases` | 7 | 5 / 0 / **2** | 7 / 0 / 0 | `0.624s` |
| *Tier 2 Subtotal* | *4 modules* | **25** | **22 / 0 / 3** | **25 / 0 / 0** | **`6.454s`** |
| **Tier 3** | `tier3.test_cross_decode_oracle_parity` | 21 | 21 / 0 / 0 | 21 / 0 / 0 | `6.617s` |
| **Tier 3** | `tier3.test_flac_to_flac_and_foreign_metadata` | 8 | 8 / 0 / 0 | 8 / 0 / 0 | `0.706s` |
| **Tier 3** | `tier3.test_ogg_chained_and_seeking` | 5 | 5 / 0 / 0 | 5 / 0 / 0 | `3.683s` |
| **Tier 3** | `tier3.test_replaygain_golden_and_synthesis` | 3 | 3 / 0 / 0 | 3 / 0 / 0 | `6.391s` |
| **Tier 3** | `tier3.test_slicing_mt_and_metaflac_multipass` | 3 | 3 / 0 / 0 | 3 / 0 / 0 | `4.022s` |
| *Tier 3 Subtotal* | *5 modules* | **40** | **40 / 0 / 0** | **40 / 0 / 0** | **`21.419s`** |
| **Tier 4** | `tier4.test_album_mastering_workflow` | 2 | 2 / 0 / 0 | 2 / 0 / 0 | `1.982s` |
| **Tier 4** | `tier4.test_paired_benchmarks` | 1 | 1 / 0 / 0 | 1 / 0 / 0 | `31.635s` |
| **Tier 4** | `tier4.test_rfc9639_conformance` | 4 | 4 / 0 / 0 | 4 / 0 / 0 | `14.947s` |
| **Tier 4** | `tier4.test_upstream_reference_scripts` | 6 | 6 / 0 / 0 | 6 / 0 / 0 | `432.516s` |
| *Tier 4 Subtotal* | *4 modules* | **13** | **13 / 0 / 0** | **13 / 0 / 0** | **`481.081s`** |
| **TOTAL (Tiers 1–4)** | **21 test modules** | **125** | **117 PASS / 5 SKIP / 3 XFAIL** | **125 PASS / 0 SKIP / 0 XFAIL** | **`516.99s`** *(incl. 0.37s harness overhead)* |
| **TOTAL (incl. `--self-check`)** | **21 modules + `run_e2e.py`** | **135** | **127 PASS / 5 SKIP / 3 XFAIL** | **135 PASS / 0 SKIP / 0 XFAIL** | — |

### 2.2 Verification Against `TEST_INFRA.md` Coverage Thresholds

| Coverage Dimension (`TEST_INFRA.md §2 & §6`) | Required Threshold | Verified Implemented Coverage | Status |
|---|---|---|---|
| **Tier 1 Isolation** | `>= 5` tests per observable feature area | **47 tests across 8 modules** (5–8 tests/module) | **PASS** |
| **Apodization Windows (`-A`)** | All **18** windows + `';'` delimiter | All 18 (`bartlett`, `bartlett_hann`, `blackman`, `blackman_harris_4term_92db`, `connes`, `flattop`, `gauss`, `hamming`, `hann`, `kaiser_bessel`, `nuttall`, `rectangle`, `triangle`, `tukey`, `partial_tukey`, `punchout_tukey`, `subdivide_tukey`, `welch`) + `';'` & repeated `-A` | **PASS** |
| **Negative `--no-*` Flags** | All **24** (`22 + 2`) `--no-*` flags | All 22 standard `--no-*` flags in `tier1::F34::all_22_negative_no_flags_accepted_and_effective` + `--no-cued-seekpoints` + `--no-md5-sum` | **PASS** |
| **Format Force Flags** | All **8** `--force-*-format` flags | All 8 (`raw`, `aiff`, `rf64`, `wave64`, `legacy-wave`, `extensible-wave`, `aiff-c-none`, `aiff-c-sowt`) + mutual-exclusion rejections | **PASS** |
| **`metaflac` Options** | All **58** implemented options (`59` total incl. unimplemented `--from-file`) | All 7 global, 9 `--show-*`, 9 `--set-*`, 11 Vorbis comment, 2 cuesheet, 2 picture, 3 ReplayGain, `--add-seekpoint`, `--add-padding`, 8 major ops, 5 active modifiers | **PASS** |
| **Upstream Bad Cuesheets** | All **44** `test/cuesheets/bad.*.cue` | All 44 verified rejected in `tier2::F29::all_44_upstream_bad_cuesheets_rejected` | **PASS** |
| **OSS-Fuzz Seed Corpus** | All **9** `oss-fuzz/seedcorpus/**/*.fuzz` | All 9 exercised both raw (`-t`/`-d`) and unwrapped per upstream harness spec in `tier2::F20::oss_fuzz_seedcorpus_all_9_files_raw_and_unwrapped`; sibling Tier 2 tests cover truncated/bit-flipped/corrupt CRC/sync mutations | **PASS** |
| **Tier 2 Boundaries** | `>= 5` tests per boundary area | **25 tests across 4 modules**: bit depths `4,8,12,16,20,24,32` + 33-bit side, channels `1..8`, blocksizes `16..65535` (+ `15`/`65536` rejection), sample rates `1..1048575` (+ `1048576` rejection), wasted bits (`8`,`15`), ID3v2/ID3v1, `-F` concealment, Unicode filenames, `BUG-4`/`BUG-5`/`BUG-6` | **PASS** |
| **Tier 3 Cross-Decode Matrix** | Bidirectional target↔oracle parity | **18 `(bps, ch)` × 4 presets (`-0,-3,-5,-8`) = 72 pairs (144 cross-decodes)** + 20 golden FNV-1a streams + `metaflac` structural parity + monotonicity | **PASS** |
| **ReplayGain 1.0 Golden Rates** | All **15** reference sample rates | All 15 exact dB targets (`8000`–`192000` Hz) via both `flac` & `metaflac` + 3-track album + synthesis specs/limiter | **PASS** |
| **Upstream CLI Reference Scripts** | All **7** upstream CLI scripts (`FLAC__TEST_LEVEL=1`) | **6** Tier 4 test cases (`test_compression.sh`, `test_replaygain.sh`, `test_seeking.sh`, `test_metaflac.sh`, `test_flac.sh`, `test_streams.sh`) executing `generate_streams.sh` as sandbox fixture generator = **7/7 scripts** with anti-bypass PATH verification | **PASS** |
| **Official RFC 9639 Vectors** | All **86** `.flac` vectors | `64 subset/` + `11 uncommon/` + `11 faulty/` = **86/86 vectors** with streaming SHA-256 WAV oracle parity | **PASS** |
| **Real-World Mastering Workflows** | Multi-track album pipelines | **2** full pipelines (3-track 24b/48kHz BWF studio album; multi-container RF64 6ch + AIFF + JPEG + padding sort/merge + Ogg distribution) | **PASS** |
| **Paired Performance Benchmarks** | CD + Hi-Res encode/decode paired runs | **10** ABBA paired workloads (`cd_16b_44k1_30s` & `hires_24b_96k_15s` × `-0`, `-5`, `-8`, `-8 -j 2`, `-d`) enforcing `>= 0.95x` in `--mode rust` | **PASS** |

### 2.3 Complete `PROJECT.md` Feature Coverage Map (`F01`–`F40`, Zero Gaps)

All **40 / 40** features in `PROJECT.md` are covered: **36** appear directly as primary `feature="FXX"` tags on registered tests, and **4** core codec/encoder capabilities (`F03`, `F06`, `F16`, `F26`) are exercised directly inside multi-feature tests whose primary tag is an adjacent feature (marked *Indirect*\* below).

| ID | Feature (`PROJECT.md`) | Tag Type | Tiers | Covering Modules & Primary / Representative Test IDs |
|---|---|---|---|---|
| **F01** | Workspace, `SPECS.md` & Tier-1 Verification Toolchain | Direct (2) | T1, T4 | `tier1::F01::static_zero_escape_audit`, `tier1::F01::pure_rust_zero_c_link_audit`, `tier4::F40::paired_benchmarks_cd_and_hires_encode_decode` |
| **F02** | Frozen Minimal SIMD TCB (`simd_i32.rs`, `simd_f32.rs`) & Q4 FFI Seam | Direct (1) | T1, T4 | `tier1::F02::static_tcb_confinement_audit`, `tier1::F18::tier1_fast_pr_gate`, `tier4::F40::paired_benchmarks_cd_and_hires_encode_decode` |
| **F03** | Bitmath & Zigzag Folding | Indirect\* | T1–T4 | `tier1::F15::blocksize_lpc_stereo_rice_qlp_verify_lax`, `tier2::F13::extreme_bit_depths_4_to_32_and_33bit_side`, `tier2::F14::extreme_audio_shapes_and_quiet_replaygain`, `tier3::F23::cross_decode_parity_*` (18), `tier4::F18::rfc9639_subset_64_vectors_test_and_byte_exact_decode` |
| **F04** | CRC-8 & CRC-16 Checksums | Direct (2) | T1–T4 | `tier1::F04::analyze_mode_residual_text_and_gnuplot`, `tier2::F04::corrupt_empty_truncated_garbage_crc_sync_and_reserved`, `tier3::F23::cross_decode_parity_*`, `tier4::F18::rfc9639_subset_64_vectors_test_and_byte_exact_decode` |
| **F05** | MD5 Audio Checksum & LE Packer (4–32 bps) | Direct (2) | T1–T4 | `tier1::F05::encode_test_decode_lossless_roundtrip`, `tier2::F13::extreme_bit_depths_4_to_32_and_33bit_side`, `tier3::F05::golden_fnv1a_synthetic_streams_8_16_24_32bit`, `tier4::F18::rfc9639_subset_64_vectors_test_and_byte_exact_decode` |
| **F06** | BitReader & BitWriter + UTF-8 Numbers | Indirect\* | T1–T4 | `tier1::F15::blocksize_lpc_stereo_rice_qlp_verify_lax`, `tier2::F04::corrupt_empty_truncated_garbage_crc_sync_and_reserved`, `tier2::F12::extreme_blocksizes_16_to_65535_and_bounds`, `tier2::F20::oss_fuzz_seedcorpus_all_9_files_raw_and_unwrapped`, `tier3::F23::cross_decode_parity_*`, `tier4::F18::rfc9639_subset_64_vectors_test_and_byte_exact_decode` |
| **F07** | Stream Sync & Metadata Block Header (`fLaC`, ID3v2, `type 127`) | Direct (2) | T1–T4 | `tier1::F07::selector_filters_application_id_and_ogg_list`, `tier2::F07::leading_id3v2_and_trailing_id3v1_handling`, `tier2::F04::corrupt_empty_truncated_garbage_crc_sync_and_reserved`, `tier3::F33::flac_to_flac_metadata_preservation_matrix`, `tier4::F20::rfc9639_faulty_11_vectors_safety_and_oracle_parity` |
| **F08** | `STREAMINFO` & `PADDING` Blocks | Direct (1) | T1–T4 | `tier1::F08::all_9_show_streaminfo_ops`, `tier1::F27::all_9_set_streaminfo_ops_and_caution_warning`, `tier1::F27::merge_padding_reclaims_4_bytes_and_sort_padding`, `tier2::F27::padding_threshold_hexdump_trailing_and_with_filename_quirk`, `tier3::F36::metaflac_4phase_multipass_ordering_2tracks`, `tier4::F37::upstream_test_metaflac_sh` |
| **F09** | `APPLICATION` & `SEEKTABLE` Blocks | Direct (2) | T1–T4 | `tier1::F09::cuesheet_cued_seekpoints_seekpoint_specs_and_padding`, `tier1::F09::add_seekpoint_and_add_padding`, `tier2::F37::list_no_utf8_convert_application_once_bug5`, `tier3::F33::foreign_metadata_synthetic_wav_rf64_w64_aiff_aifc`, `tier3::F22::seeking_accuracy_native_with_and_without_seektable`, `tier4::F37::upstream_test_metaflac_sh` |
| **F10** | `VORBIS_COMMENT` Block | Direct (3) | T1–T4 | `tier1::F10::tags_tag_from_file_and_no_utf8_convert`, `tier1::F10::all_11_vorbis_comment_shorthand_ops`, `tier2::F10::tag_validation_invalid_utf8_crlf_and_empty_value`, `tier3::F36::metaflac_4phase_multipass_ordering_2tracks`, `tier4::F30::album_mastering_studio_pipeline_3track` |
| **F11** | `CUESHEET` & `PICTURE` Blocks | Direct (3) | T1–T4 | `tier1::F11::pictures_png_jpeg_gif_url_and_type1_icon`, `tier1::F11::picture_import_export_and_block_number`, `tier2::F11::invalid_pictures_and_duplicate_type1_icon_rejected`, `tier2::F29::all_44_upstream_bad_cuesheets_rejected`, `tier3::F33::flac_to_flac_picture_append`, `tier4::F30::album_mastering_studio_pipeline_3track` |
| **F12** | Frame Header & Footer Codec | Direct (2) | T1–T4 | `tier1::F15::blocksize_lpc_stereo_rice_qlp_verify_lax`, `tier2::F12::extreme_blocksizes_16_to_65535_and_bounds`, `tier2::F12::uncommon_sample_rates_1hz_to_1048575hz`, `tier3::F23::cross_decode_parity_*`, `tier4::F18::rfc9639_subset_64_vectors_test_and_byte_exact_decode` |
| **F13** | Subframe Header, `CONSTANT`, `VERBATIM`, Wasted Bits | Direct (3) | T1–T4 | `tier1::F13::debug_flags_and_limit_min_bitrate`, `tier2::F13::extreme_bit_depths_4_to_32_and_33bit_side`, `tier2::F13::wasted_bits_constant_and_identical_32bit_stereo`, `tier3::F05::golden_fnv1a_synthetic_streams_8_16_24_32bit`, `tier4::F18::rfc9639_subset_64_vectors_test_and_byte_exact_decode` |
| **F14** | `FIXED` Predictor (Orders 0–4) | Direct (1) | T1–T4 | `tier1::F23::all_9_compression_presets_and_aliases`, `tier2::F14::extreme_audio_shapes_and_quiet_replaygain`, `tier3::F23::cross_decode_parity_*` (`-0`), `tier4::F39::upstream_test_streams_sh` |
| **F15** | `LPC` Predictor (Orders 1–32) + SIMD Equivalence | Direct (1) | T1–T4 | `tier1::F15::blocksize_lpc_stereo_rice_qlp_verify_lax`, `tier2::F13::extreme_bit_depths_4_to_32_and_33bit_side`, `tier3::F23::cross_decode_parity_*` (`-3,-5,-8`), `tier4::F18::rfc9639_subset_64_vectors_test_and_byte_exact_decode`, `tier4::F40::paired_benchmarks_cd_and_hires_encode_decode` |
| **F16** | Partitioned Rice / Rice2 Entropy Codec | Indirect\* | T1–T4 | `tier1::F15::blocksize_lpc_stereo_rice_qlp_verify_lax` (`-r 2,5`, `--rice-partition-order=4`, `--lax -r 10`), `tier2::F18::non_subset_rejected_without_lax` (`-r 10`), `tier2::F13::extreme_bit_depths_4_to_32_and_33bit_side` (24/32b Rice2), `tier3::F23::cross_decode_parity_*`, `tier4::F18::rfc9639_subset_64_vectors_test_and_byte_exact_decode` |
| **F17** | Channel Decorrelation (L/S, R/S, M/S, 33-bit side) | Direct (1) | T1–T4 | `tier1::F15::blocksize_lpc_stereo_rice_qlp_verify_lax` (`-m`/`-M`), `tier2::F17::all_channel_counts_1_through_8`, `tier2::F13::extreme_bit_depths_4_to_32_and_33bit_side`, `tier3::F23::cross_decode_parity_*`, `tier4::F39::upstream_test_streams_sh` |
| **F18** | Streamable Subset, Frame Round-Trip & Q3 FP Safety | Direct (3) | T1–T4 | `tier1::F18::tier1_fast_pr_gate`, `tier2::F18::non_subset_rejected_without_lax`, `tier3::F23::cross_decode_parity_*`, `tier4::F18::rfc9639_subset_64_vectors_test_and_byte_exact_decode` |
| **F19** | Pure-Rust Ogg Container & Ogg FLAC 1.0 | Direct (3) | T1–T4 | `tier1::F19::ogg_flac_encode_serial_autodetect_and_stdin`, `tier2::F20::oss_fuzz_seedcorpus_all_9_files_raw_and_unwrapped`, `tier3::F19::ogg_flac_encode_decode_cross_parity`, `tier3::F19::ogg_chained_streams_decode_test_serial_and_errors`, `tier4::F32::album_mastering_multicontainer_and_ogg_distribution`, `tier4::F22::upstream_test_seeking_sh` |
| **F20** | Stream Decoder 11-State FSM & Metadata Filter | Direct (6) | T1–T4 | `tier1::F20::stdout_and_stdin_streaming`, `tier2::F20::oss_fuzz_seedcorpus_all_9_files_raw_and_unwrapped`, `tier2::F20::rfc9639_uncommon_all_11_vectors_boundary`, `tier2::F20::rfc9639_faulty_all_11_vectors_boundary`, `tier4::F20::rfc9639_uncommon_11_vectors_oracle_parity`, `tier4::F20::rfc9639_faulty_11_vectors_safety_and_oracle_parity` |
| **F21** | Missing-Frame Error Concealment (`-F`) | Direct (2) | T1, T2, T4 | `tier1::F21::verbosity_levels_and_warnings_as_errors`, `tier2::F21::decode_through_errors_midstream_bitflip_concealment`, `tier4::F20::rfc9639_faulty_11_vectors_safety_and_oracle_parity`, `tier4::F34::upstream_test_flac_sh` |
| **F22** | Native, Ogg & Chained Seeking + Total Samples | Direct (4) | T1–T4 | `tier1::F31::skip_until_and_cue_slicing_exact_pcm`, `tier2::F31::tags_input_size_and_skip_until_boundaries`, `tier3::F22::seeking_accuracy_native_with_and_without_seektable`, `tier3::F22::seeking_accuracy_total_samples_zero`, `tier3::F22::seeking_accuracy_ogg_flac`, `tier4::F22::upstream_test_seeking_sh` |
| **F23** | Encoder Compression Presets (`-0`..`-8`) & Subset Validation | Direct (22) | T1–T4 | `tier1::F23::all_9_compression_presets_and_aliases`, `tier2::F23::preset_first_override_ordering_and_threads_bounds`, `tier3::F23::compression_monotonicity_sanity_noisy_sine`, `tier3::F23::cross_decode_parity_*` (18), `tier4::F23::upstream_test_compression_sh` |
| **F24** | Apodization (18 Windows) & LPC DSP Pipeline | Direct (1) | T1, T3, T4 | `tier1::F24::all_18_apodization_windows_and_semicolon_syntax`, `tier3::F23::cross_decode_parity_*` (`-5`/`-8`), `tier4::F34::upstream_test_flac_sh` |
| **F25** | Multithreaded Deterministic Encoding (`-j`) & Async MD5 | Direct (2) | T1–T4 | `tier1::F25::multithreaded_encoding_bit_identical`, `tier2::F23::preset_first_override_ordering_and_threads_bounds` (`-j 0`/`-j 65`), `tier3::F25::multithreaded_deterministic_encoding_stereo_and_multichannel`, `tier4::F40::paired_benchmarks_cd_and_hires_encode_decode` (`-8 -j 2`) |
| **F26** | Encoder Verify Mode (`-V`), `limit_min_bitrate` & Backpatching | Indirect\* | T1, T3, T4 | `tier1::F15::blocksize_lpc_stereo_rice_qlp_verify_lax` (`-V`), `tier1::F13::debug_flags_and_limit_min_bitrate` (`--limit-min-bitrate`), `tier1::F34::all_22_negative_no_flags_accepted_and_effective` (`--no-verify`), `tier1::F19::ogg_flac_encode_serial_autodetect_and_stdin` (Ogg page-0 backpatch), `tier3::F22::seeking_accuracy_native_with_and_without_seektable` (SEEKTABLE backpatch), `tier4::F30::album_mastering_studio_pipeline_3track` (`-8 -V`) |
| **F27** | Metadata Editing Levels 0, 1, 2 & Object CRUD | Direct (5) | T1–T4 | `tier1::F27::all_9_set_streaminfo_ops_and_caution_warning`, `tier1::F27::append_binary_block_at_end_and_after_block_zero`, `tier1::F27::remove_and_remove_all_with_and_without_padding`, `tier1::F27::merge_padding_reclaims_4_bytes_and_sort_padding`, `tier2::F27::padding_threshold_hexdump_trailing_and_with_filename_quirk`, `tier4::F37::upstream_test_metaflac_sh` |
| **F28** | ReplayGain 1.0 Analysis & Synthesis | Direct (6) | T1–T4 | `tier1::F28::replaygain_encode_and_apply_synthesis`, `tier1::F28::replaygain_scan_add_and_remove`, `tier2::F14::extreme_audio_shapes_and_quiet_replaygain`, `tier3::F28::replaygain_golden_all_15_reference_sample_rates`, `tier3::F28::replaygain_multitrack_album_flac_and_metaflac`, `tier3::F28::replaygain_synthesis_specs_limiting_and_album_vs_track`, `tier4::F28::upstream_test_replaygain_sh` |
| **F29** | `grabbag` Cuesheet, Picture, Seektable, File & UTF-8 | Direct (2) | T1–T4 | `tier1::F29::cuesheet_import_export_and_cued_seekpoints`, `tier2::F29::all_44_upstream_bad_cuesheets_rejected`, `tier3::F36::metaflac_4phase_multipass_ordering_2tracks`, `tier4::F37::upstream_test_metaflac_sh` |
| **F30** | `flac` CLI Modes & I/O Control | Direct (7) | T1, T2, T4 | `tier1::F30::version_help_and_no_args`, `tier1::F30::output_name_prefix_and_overwrite_force`, `tier1::F30::delete_input_file_lifecycle`, `tier1::F30::preserve_modtime_default_and_override`, `tier2::F30::invalid_cli_flags_and_incompatible_combinations`, `tier2::F30::unicode_filenames_roundtrip`, `tier4::F30::album_mastering_studio_pipeline_3track` |
| **F31** | `flac` CLI Slicing (`--skip`, `--until`, `--cue`) | Direct (3) | T1–T4 | `tier1::F31::skip_until_and_cue_slicing_exact_pcm`, `tier2::F31::tags_input_size_and_skip_until_boundaries`, `tier3::F31::slicing_across_all_6_container_families`, `tier4::F30::album_mastering_studio_pipeline_3track` |
| **F32** | `flac` Container I/O (WAV, RF64, Wave64, AIFF, AIFF-C, RAW) | Direct (7) | T1–T4 | `tier1::F32::wav_pcm_and_extensible_roundtrip`, `tier1::F32::rf64_and_wave64_roundtrip`, `tier1::F32::aiff_and_aifc_none_sowt_roundtrip`, `tier1::F32::raw_pcm_variants_and_input_size_stdin`, `tier1::F32::all_8_force_format_decode_flags`, `tier2::F32::raw_32bit_unsigned_roundtrip_bug4`, `tier4::F32::album_mastering_multicontainer_and_ogg_distribution` |
| **F33** | `flac` Foreign Metadata & FLAC-to-FLAC Re-encoding | Direct (10) | T1, T3, T4 | `tier1::F33::flac_to_flac_reencode_preserves_pcm_and_tags`, `tier1::F33::foreign_metadata_ignore_chunk_sizes_channel_map_and_compression_fail`, all 8 `tier3::F33::*` tests in `tier3.test_flac_to_flac_and_foreign_metadata`, `tier4::F34::upstream_test_flac_sh` |
| **F34** | `flac` Ogg, Presets, Fine Controls, Metadata Gen, RG, Debug & Negatives | Direct (2) | T1–T4 | `tier1::F34::all_22_negative_no_flags_accepted_and_effective`, `tier1::F24::all_18_apodization_windows_and_semicolon_syntax`, `tier4::F34::upstream_test_flac_sh` |
| **F35** | `metaflac` Global Options & STREAMINFO Ops | Direct (4) | T1–T4 | `tier1::F35::version_and_help`, `tier1::F35::output_name_and_preserve_modtime`, `tier1::F35::with_filename_no_filename_and_global_modifiers`, `tier2::F35::set_channels_zero_rejected_bug6`, `tier4::F37::upstream_test_metaflac_sh` |
| **F36** | `metaflac` VC, Cuesheet, Picture, RG, Seektable & Padding Shorthands | Direct (1) | T1–T4 | All 5 tests in `tier1.test_metaflac_shorthands`, `tier3::F36::metaflac_4phase_multipass_ordering_2tracks`, `tier4::F30::album_mastering_studio_pipeline_3track`, `tier4::F37::upstream_test_metaflac_sh` |
| **F37** | `metaflac` Major Operations & Exact Output Formatting | Direct (5) | T1–T4 | `tier1::F37::list_text_hexdump_binary_and_binary_headerless`, `tier2::F37::cli_validation_remove_streaminfo_and_append_rejections`, `tier2::F37::list_no_utf8_convert_application_once_bug5`, `tier3::F37::metaflac_list_and_show_structural_parity`, `tier4::F37::upstream_test_metaflac_sh` |
| **F38** | Tier-2 Lean 4 Formal Proof Suite | Direct (1) | T1 | `tier1::F38::tier2_deep_dsp_lean_gate` |
| **F39** | Opaque-Box E2E Suite (Tiers 1–4) + C Oracle + Upstream `test_*.sh` + RFC 9639 Vectors | Direct (2) | T0–T4 | All 125 Tier 1–4 tests + 10 `--self-check` tests; explicitly tagged `tier4::F39::rfc9639_inventory_86_vectors`, `tier4::F39::upstream_test_streams_sh` |
| **F40** | Adversarial Hardening (Tier 5), Paired Benchmarks, Disassembly Gate & Whole-Project Audit | Direct (1) | T1, T4 *(+ T5 in M7)* | `tier4::F40::paired_benchmarks_cd_and_hires_encode_decode`, `tier1::F18::tier1_fast_pr_gate`, `tier1::F01::static_zero_escape_audit`, `tier1::F02::static_tcb_confinement_audit`, `tier1::F38::tier2_deep_dsp_lean_gate` |

### 2.4 Accounting of Documented Upstream C Bugs (`BUG-1`..`BUG-6`)

| Bug ID | Upstream C Source (`TEST_INFRA.md §4.1`) | E2E Coverage / Test ID | `--mode c-oracle` Status | `--mode rust` Requirement |
|---|---|---|---|---|
| **BUG-1** | `src/libFLAC/ogg_decoder_aspect.c:94` (pointer `memcmp` on `0x7F` + non-`"FLAC"` Ogg BOS) | Internal `libFLAC` Ogg BOS edge case; verified in M2 unit tests & scheduled for M7 Tier 5 white-box testing | N/A | Must safely compare `&body[1..5] == b"FLAC"` |
| **BUG-2** | `src/libFLAC/ogg_decoder_aspect.c:267` (`u32` chained-Ogg sample overflow at `>= 2^32`) | Impractical >17 GB stream for opaque-box CLI E2E; verified in M2 unit/Verus proofs & M7 Tier 5 | N/A | Must use `u64` sample accumulator across chained links |
| **BUG-3** | `src/libFLAC/stream_encoder.c:4339-4340, 4370` (`subdivide_tukey` off-by-one lag copy) | Exercised losslessly in `tier1::F24::all_18_apodization_windows_and_semicolon_syntax` (C oracle still lossless); exact lag copy verified in M3 unit/Verus tests | `PASS` (lossless) | `PASS` (lossless) + exact `0..=max_order` copy in M3 |
| **BUG-4** | `src/flac/decode.c:1589-1593` (32-bit unsigned RAW decode omits `+0x80000000`) | `tier2::F32::raw_32bit_unsigned_roundtrip_bug4` | **`XFAIL_C_ORACLE`** (verifies exact `^ 0x80000000` MSB flip) | **Strict `PASS`** (byte-identical lossless round-trip) |
| **BUG-5** | `src/metaflac/operations.c:767-769` (`--no-utf8-convert --list` quadratic `L * L` APPLICATION write) | `tier2::F37::list_no_utf8_convert_application_once_bug5` | **`XFAIL_C_ORACLE`** (verifies exact `12 * 12 = 144`-byte repetition) | **Strict `PASS`** (exact 12-byte payload written once) |
| **BUG-6** | `src/metaflac/options.c:494` (`--set-channels=0` accepted, corrupts `STREAMINFO` to 8ch) | `tier2::F35::set_channels_zero_rejected_bug6` | **`XFAIL_C_ORACLE`** (verifies exit `0` + corrupted `8` channels) | **Strict `PASS`** (exit `1`, stderr message, input untouched) |

---

## 3. Verified C Oracle Self-Validation Results

All metrics below are taken verbatim from the live unified E2E-4 validation runs executed on `2026-12-04`.

### 3.1 Canonical Runs Summary

| Command | Exit Code | Aggregate Counts | Wall-Clock Time |
|---|---:|---|---:|
| `PYTHONDONTWRITEBYTECODE=1 python3 e2e_tests/run_e2e.py --self-check` | **`0`** | `TOTAL: 10 \| PASS: 10 \| FAIL: 0 \| ERROR: 0 \| SKIP: 0 \| XFAIL_C_ORACLE: 0` | `3.07s` |
| `PYTHONDONTWRITEBYTECODE=1 python3 e2e_tests/run_e2e.py --tier all --mode c-oracle --json-out /tmp/e2e_full_oracle_report.json` | **`0`** | `TOTAL: 125 \| PASS: 117 \| FAIL: 0 \| ERROR: 0 \| SKIP: 5 \| XFAIL_C_ORACLE: 3` | **`516.99s`** (`516.993s`) |

### 3.2 Per-Tier Breakdown (`--tier all --mode c-oracle`)

| Tier | Total | PASS | FAIL | ERROR | SKIP | XFAIL_C_ORACLE | Sum of Test Durations |
|---|---:|---:|---:|---:|---:|---:|---:|
| **Tier 1** | 47 | 42 | 0 | 0 | 5 | 0 | `7.670s` |
| **Tier 2** | 25 | 22 | 0 | 0 | 0 | 3 | `6.454s` |
| **Tier 3** | 40 | 40 | 0 | 0 | 0 | 0 | `21.419s` |
| **Tier 4** | 13 | 13 | 0 | 0 | 0 | 0 | `481.081s` |
| **Total** | **125** | **117** | **0** | **0** | **5** | **3** | **`516.624s`** *(total wall `516.993s`)* |

### 3.3 Exact `5 SKIP` Test IDs Observed in `--mode c-oracle`

All 5 belong strictly to `tier1.test_option_r1_proof_gates` (Rust-only Option R1 formal proof & compiler contract gates):
1. `tier1::F01::static_zero_escape_audit` — *Rust-only Option R1 proof gate (skipped in c-oracle mode)*
2. `tier1::F02::static_tcb_confinement_audit` — *Rust-only Option R1 proof gate (skipped in c-oracle mode)*
3. `tier1::F01::pure_rust_zero_c_link_audit` — *Rust-only Option R1 proof gate (skipped in c-oracle mode)*
4. `tier1::F18::tier1_fast_pr_gate` — *Rust-only Option R1 proof gate (skipped in c-oracle mode)*
5. `tier1::F38::tier2_deep_dsp_lean_gate` — *Rust-only Option R1 proof gate (skipped in c-oracle mode)*

### 3.4 Exact `3 XFAIL_C_ORACLE` Test IDs Observed in `--mode c-oracle`

All 3 belong strictly to Tier 2 documented upstream C oracle defects (`BUG-4`, `BUG-5`, `BUG-6`):
1. `tier2::F32::raw_32bit_unsigned_roundtrip_bug4` (`BUG-4`, `0.022s`) — `src/flac/decode.c:1589`: 32-bit unsigned RAW decode omits `+0x80000000` MSB bias restoration.
2. `tier2::F35::set_channels_zero_rejected_bug6` (`BUG-6`, `0.038s`) — `src/metaflac/options.c:494`: `--set-channels=0` accepted and corrupted `STREAMINFO` to 8 channels.
3. `tier2::F37::list_no_utf8_convert_application_once_bug5` (`BUG-5`, `0.035s`) — `src/metaflac/operations.c:767`: `--no-utf8-convert --list` wrote `APPLICATION` payload 12 times (144 bytes instead of 12).

### 3.5 Exact Tier 4 Breakdown (`13/13 PASS`, `481.081s`)

| Tier 4 Test ID | Category | Status | Observed Duration |
|---|---|---|---:|
| `tier4::F30::album_mastering_studio_pipeline_3track` | Album Mastering (1/2) | `PASS` | `1.455s` |
| `tier4::F32::album_mastering_multicontainer_and_ogg_distribution` | Album Mastering (2/2) | `PASS` | `0.527s` |
| `tier4::F40::paired_benchmarks_cd_and_hires_encode_decode` | Paired Benchmarks (10 workloads) | `PASS` | `31.635s` |
| `tier4::F39::rfc9639_inventory_86_vectors` | RFC 9639 Inventory (86 vectors) | `PASS` | `0.002s` |
| `tier4::F18::rfc9639_subset_64_vectors_test_and_byte_exact_decode` | RFC 9639 `subset/` (64/64) | `PASS` | `10.397s` |
| `tier4::F20::rfc9639_uncommon_11_vectors_oracle_parity` | RFC 9639 `uncommon/` (11/11) | `PASS` | `3.892s` |
| `tier4::F20::rfc9639_faulty_11_vectors_safety_and_oracle_parity` | RFC 9639 `faulty/` (11/11) | `PASS` | `0.656s` |
| `tier4::F23::upstream_test_compression_sh` | Upstream Script (`test_compression.sh` + `generate_streams.sh`) | `PASS` | `6.029s` |
| `tier4::F28::upstream_test_replaygain_sh` | Upstream Script (`test_replaygain.sh` + `generate_streams.sh`) | `PASS` | `2.904s` |
| `tier4::F22::upstream_test_seeking_sh` | Upstream Script (`test_seeking.sh` + `generate_streams.sh`) | `PASS` | `3.036s` |
| `tier4::F37::upstream_test_metaflac_sh` | Upstream Script (`test_metaflac.sh`) | `PASS` | `1.923s` |
| `tier4::F34::upstream_test_flac_sh` | Upstream Script (`test_flac.sh` + `generate_streams.sh`) | `PASS` | `27.732s` |
| `tier4::F39::upstream_test_streams_sh` | Upstream Script (`test_streams.sh` + `generate_streams.sh`, `FLAC__TEST_LEVEL=1`) | `PASS` | `390.892s` |

### 3.6 Observed 10-Workload Paired Benchmark Baseline (`--mode c-oracle`, Live E2E-4 Run)

Protocol: `warmup_runs=1`, `paired_iters=7` interleaved ABBA (`(O,T)` / `(T,O)`), payload generation `0.1518s` (CD 30s) + `0.1749s` (Hi-Res 15s), `confirmed_rerun=false` on all 10 workloads, C-vs-C self-paired sanity band `[0.50x, 2.00x]`, lossless MD5/`-t`/WAV SHA-256 verified.

| Workload | PCM Bytes | Oracle Median (s) | Target Median (s) | Oracle MB/s | Target MB/s | Target RT× | C-vs-C Ratio | FLAC Bytes |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `cd_16b_44k1_30s/encode_-0` | 5,292,000 | 0.054487 | 0.052224 | 92.62 | 96.64 | 574.45× | 0.9984× | 4,155,455 |
| `cd_16b_44k1_30s/encode_-5` | 5,292,000 | 0.111139 | 0.110433 | 45.41 | 45.70 | 271.66× | 1.0130× | 4,039,499 |
| `cd_16b_44k1_30s/encode_-8` | 5,292,000 | 0.352296 | 0.350555 | 14.33 | 14.40 | 85.58× | 1.0015× | 4,022,009 |
| `cd_16b_44k1_30s/encode_-8_j2` | 5,292,000 | 0.336616 | 0.324363 | 14.99 | 15.56 | 92.49× | 1.0293× | 4,022,009 |
| `cd_16b_44k1_30s/decode_-d` | 5,292,000 | 0.053228 | 0.053378 | 94.82 | 94.55 | 562.03× | 0.9929× | — |
| `hires_24b_96k_15s/encode_-0` | 8,640,000 | 0.078470 | 0.080679 | 105.01 | 102.13 | 185.92× | 0.9687× | 7,151,931 |
| `hires_24b_96k_15s/encode_-5` | 8,640,000 | 0.143984 | 0.140986 | 57.23 | 58.44 | 106.39× | 1.0007× | 6,972,502 |
| `hires_24b_96k_15s/encode_-8` | 8,640,000 | 0.464926 | 0.464379 | 17.72 | 17.74 | 32.30× | 1.0000× | 6,930,679 |
| `hires_24b_96k_15s/encode_-8_j2` | 8,640,000 | 0.245536 | 0.244814 | 33.56 | 33.66 | 61.27× | 1.0158× | 6,930,679 |
| `hires_24b_96k_15s/decode_-d` | 8,640,000 | 0.085712 | 0.080055 | 96.13 | 102.93 | 187.37× | 1.0047× | — |

---

## 4. Out-of-Tree Reference Artifacts

Both external oracle artifacts live strictly outside `/home/antigravity/nusu-github/flac-rs` so zero tracked upstream files or repository contents are polluted.

### 4.1 C Reference Oracle (`/home/antigravity/.cache/flac-c-ref-build`)

- **Executables & Symlinks**:
  - `src/flac/flac` (`624,304` B) & symlink `objs/flac -> ../src/flac/flac` — `--version`: `flac git-59fa340 20261028`
  - `src/metaflac/metaflac` (`420,552` B) & symlink `objs/metaflac -> ../src/metaflac/metaflac` — `--version`: `metaflac git-59fa340 20261028`
  - `src/test_streams/test_streams` (`38,096` B) & symlink `objs/test_streams -> ../src/test_streams/test_streams`
  - `src/test_seeking/test_seeking` (`296,216` B) & symlink `objs/test_seeking -> ../src/test_seeking/test_seeking`
- **Build Configuration (`CMakeCache.txt` & `config.h`)**:
  - `CMAKE_BUILD_TYPE=Release`, `CMAKE_GENERATOR=Ninja`, GCC `13.3.0` (`/usr/bin/cc`)
  - `HAVE_ASSOC_MATH=OFF` (suppresses `-fassociative-math`, `-fno-signed-zeros`, `-fno-trapping-math`, `-freciprocal-math`)
  - `CMAKE_C_FLAGS="-O3 -ffp-contract=off -mfpmath=sse"`
  - `WITH_OGG=ON` (`libogg 1.3.5`, `#define OGG_FOUND 1`), `ENABLE_MULTITHREADING=ON` (`#define HAVE_PTHREAD 1`), `BUILD_SHARED_LIBS=OFF`, `BUILD_PROGRAMS=ON`, `BUILD_TESTING=ON`
  - `PACKAGE_VERSION "1.5.0"`, `GIT_COMMIT_HASH "59fa340"`, `GIT_COMMIT_DATE "20261028"`
- **Option R1 §4 `build.ninja` Compiler Contract Audit**:
  - Forbidden flags (`-ffast-math`, `-Ofast`, `-fassociative-math`, `-funsafe-math-optimizations`, `-fno-signed-zeros`, `-fno-trapping-math`, `-freciprocal-math`, `-ffinite-math-only`, `-ffp-contract=fast`, `-ffp-contract=on`): **`0` occurrences**.
  - Required strict IEEE-754 flags (`-O3 -ffp-contract=off -mfpmath=sse`): **`87/87` (100%)** C compile edges (`101` total occurrences across `FLAGS =` and `LANGUAGE_COMPILE_FLAGS =`).

### 4.2 Official IETF RFC 9639 Conformance Vectors (`/home/antigravity/.cache/ietf-flac-test-files`)

- **Git Remote**: `https://github.com/ietf-wg-cellar/flac-test-files.git` (CC0-1.0)
- **Branch & Commit**: `main` at `aa7b0c6cf32994c106ae517a08134c28a96ff5b2` (short `aa7b0c6`, `2023-08-03`)
- **Vector Counts & Footprint**:
  - `subset/`: **64** `.flac` (`280.70 MiB`)
  - `uncommon/`: **11** `.flac` (`13.32 MiB`)
  - `faulty/`: **11** `.flac` (`1.63 MiB`)
  - **Total**: **86** `.flac` files (**`295.66 MiB`**, `310,020,077` B exact sum; `93` non-`.git` files total, `0` checksum sidecars — validated via embedded `STREAMINFO` MD5 + byte-exact C oracle differential decoding).

---

## 5. Milestone M7 Final Integration Notes

### 5.1 Behavioral Transitions Under `--mode rust --target-bin-dir target/release`

Switching from `--mode c-oracle` to `--mode rust` enforces three strict upgrades automatically:

1. **All 5 `SKIP` Option R1 Proof & Compiler Contract Gates (`tier1.test_option_r1_proof_gates`) Activate and MUST `PASS`**:
   - `tier1::F01::static_zero_escape_audit`: Comment/string-stripped scan across `rust/**/*.rs`, `proofs/**/*.lean`, and `proofs/**/*.g` enforcing `0` `admit`/`assume`/`sorry`/`sorryAx` and `0` Rust fast-math intrinsics (`fadd_fast`, `fmul_fast`, `fsub_fast`, `fdiv_fast`, `frem_fast`).
   - `tier1::F02::static_tcb_confinement_audit`: Enforces `external_body` and `unsafe` strictly confined to `rust/flac-core/src/{simd_i32.rs,simd_f32.rs,ffi.rs}` and verifies `#![forbid(unsafe_code)]` in all 7 downstream crates (`flac-ogg`, `flac-decoder`, `flac-encoder`, `flac-metadata-io`, `flac-share`, `flac-cli`, `metaflac-cli`).
   - `tier1::F01::pure_rust_zero_c_link_audit`: Audits workspace `Cargo.toml` manifests and `build.rs` files against C/FFI crates (`cc`, `cmake`, `pkg-config`, `bindgen`, `*-sys`, `libflac`, `libogg`), confirms real ELF binaries (`\x7fELF`, no wrapper scripts), and verifies via `ldd`/`readelf -d`/`nm` that neither `flac` nor `metaflac` links `libFLAC` or `libogg`.
   - `tier1::F18::tier1_fast_pr_gate`: Verifies `proofs/tier1_gate.sh` and `proofs/gappa/*.g` exist and executes `bash proofs/tier1_gate.sh` (exit `0`; runs `verus --compile`, `gappa`, `cargo test --release` contract witnesses, and `objdump -d` `0 panic_bounds_check` / FMA check).
   - `tier1::F38::tier2_deep_dsp_lean_gate`: Verifies `proofs/tier2_lean_gate.sh` and `proofs/lean/**/*.lean` exist, executes `bash proofs/tier2_lean_gate.sh` (exit `0`), and verifies `0` `sorryAx` plus `#print axioms` output strictly within `{propext, Classical.choice, Quot.sound}`.
2. **All 3 `XFAIL_C_ORACLE` Tests (`BUG-4`, `BUG-5`, `BUG-6`) Become Strict `PASS` Assertions**:
   - In `--mode rust`, raising `ExpectedCOracleBug` or hitting the buggy C behavior fails the suite (`FAIL`, exit `1`).
   - `BUG-1`, `BUG-2`, and `BUG-3` should additionally be verified in crate unit/Verus tests (M2/M3) and M7 Phase 2 Tier 5 white-box tests.
3. **Tier 4 Paired Benchmark Throughput & Anti-Cheat Gate (`tier4::F40::paired_benchmarks_cd_and_hires_encode_decode`)**:
   - Enforces the Option R1 **`>= 0.95×`** median throughput floor vs the C reference oracle on **all 10** CD and Hi-Res encode/decode workloads (with 1 automatic 9-iteration confirmation rerun strictly when an initial 7-iteration ratio falls in the `[0.88, 0.95)` VM-jitter band).
   - Enforces compression anti-cheat (`target_flac_bytes < pcm_bytes` and `target_flac_bytes <= int(oracle_flac_bytes * 1.02)`) and lossless `STREAMINFO` MD5 / C-oracle `-t` / decoded WAV SHA-256 parity.

### 5.2 M7 Execution Checklist

- **M7 Phase 1 (Opaque-Box Full Parity — 100% Pass Target)**:
  1. Ensure **M5** (`cargo build --release` producing `target/release/flac` and `target/release/metaflac`) and **M6** (`proofs/tier2_lean_gate.sh` passing) are complete.
  2. Run `PYTHONDONTWRITEBYTECODE=1 python3 e2e_tests/run_e2e.py --self-check` (confirm oracle and harness healthy: `10/10 PASS`).
  3. Run sequentially:
     - `--tier 1 --mode rust --target-bin-dir target/release` → require **`47/47 PASS`** (`0 SKIP`)
     - `--tier 2 --mode rust --target-bin-dir target/release` → require **`25/25 PASS`** (`0 XFAIL_C_ORACLE`)
     - `--tier 3 --mode rust --target-bin-dir target/release` → require **`40/40 PASS`**
     - `--tier 4 --mode rust --target-bin-dir target/release` → require **`13/13 PASS`** (all 6 upstream CLI test cases / 7 scripts, 86/86 RFC 9639 vectors, 2/2 album workflows, 10/10 benchmarks `>= 0.95×`)
  4. Run unified `--tier all --mode rust --target-bin-dir target/release` → require **`125/125 PASS | 0 FAIL | 0 ERROR | 0 SKIP | 0 XFAIL_C_ORACLE`** (`exit 0`).
- **M7 Phase 2 (Tier 5 White-Box Hardening & Whole-Project Audit)**:
  - Author Challenger-initiated white-box adversarial tests under `e2e_tests/tier5/` (isolated from opaque-box Tiers 1–4), including targeted tests for `BUG-1`, `BUG-2`, `BUG-3`, internal decoder/encoder corner cases, and fuzz/crash regression cases.
  - Re-run `proofs/tier1_gate.sh`, `proofs/tier2_lean_gate.sh`, paired benchmarks, `objdump -d` disassembly gate, and the final Forensic Integrity Audit.
- **Preserved `xiph/flac` 1.5.0 Compatibility Reminders for M5/M7**:
  - `-A` apodization delimiter is semicolon `';'` only; presets `-0`..`-8` always apply before explicit encoder overrides (`-l 12 -6 == -7`); `--preserve-modtime` defaults ON in `flac` and OFF in `metaflac`; `flac -T "K="` skips empty tags while `metaflac --set-tag="K="` stores them; foreign metadata block 0 is 12B (`RIFF`/`RF64`/`AIFF`) or 40B (`Wave64`); `metaflac` uses exact 4-phase shorthand ordering; ReplayGain 1.0 matches all 15 golden dB targets.

#!/usr/bin/env bash
# Option R1 Tier-1 Fast PR Verification Gate (`proofs/tier1_gate.sh`)
# Enforces:
#   Step 0: Hardened static zero-escape, zero fast-math, inventory path & token-based TCB audit
#   Step 1: 0-gap Verus direct verification & compilation (AVX2+FMA+BMI2 & portable scalar)
#   Step 2: Standalone Gappa 1.4.1 unit half-ULP rounding proofs (`proofs/gappa/*.g`)
#   Step 3: Cargo check, dual strict clippy (-D warnings) & release test matrix (Option R1 contracts)
#   Step 4: `objdump -dr --demangle` disassembly gate on BOTH Verus & Cargo AVX2 `.rlib`s
#           (0 bounds/slice panic relocations on all 22 hot-loop/codec symbols + strict
#            module-wide 0-panic sweep across Q1/Q2/frame-codec + SIMD/FMA emission floors)
#
# Usage:
#   ./proofs/tier1_gate.sh             # Full CI gate (both AVX2+FMA+BMI2 and scalar Verus)
#   ./proofs/tier1_gate.sh --avx2-only # Fast dev iteration (skips duplicate scalar Verus pass)

set -euo pipefail

AVX2_ONLY=0
for arg in "$@"; do
  case "$arg" in
    --avx2-only) AVX2_ONLY=1 ;;
    -h|--help)
      echo "Usage: $0 [--avx2-only]"
      exit 0
      ;;
    *)
      echo "FAIL: unknown argument: $arg" >&2
      exit 2
      ;;
  esac
done

SCRIPT_DIR=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
REPO_ROOT=$(cd -- "$SCRIPT_DIR/.." && pwd)
cd "$REPO_ROOT"

TMPD=$(mktemp -d -- "${TMPDIR:-/tmp}/flac_tier1_gate.XXXXXX")
trap 'rm -rf "$TMPD"' EXIT

now_ms() {
  date +%s%3N
}

fmt_secs() {
  local ms="$1"
  awk -v ms="$ms" 'BEGIN { printf "%.2fs", ms / 1000.0 }'
}

strip_rust_comments() {
  # Strips Rust // line comments and nested /* ... */ block comments while:
  #   1. Persisting `in_str` across lines (multi-line `"...\n/*"` cannot open a comment)
  #   2. Tracking raw string literals r"...", r#"..."#, br#"..."#, cr#"..."# across lines
  #      (no backslash escaping inside raw strings; terminates only on `"` + exact `#` count)
  #   3. Handling char literals ('/', '"', '\'', '\\') and nested /* /* */ */ comments
  #   4. Emitting a space when closing /* ... */ so adjacent tokens never merge.
  awk '
    BEGIN {
      blk = 0
      in_str = 0
      in_raw = 0
      raw_hashes = 0
    }
    function is_ident_char(ch) {
      return (ch ~ /^[A-Za-z0-9_]$/)
    }
    {
      line = $0
      out = ""
      n = length(line)
      i = 1
      while (i <= n) {
        c = substr(line, i, 1)
        c2 = (i < n) ? substr(line, i, 2) : ""

        if (blk > 0) {
          if (c2 == "/*") { blk++; i += 2; continue }
          if (c2 == "*/") {
            blk--
            i += 2
            if (blk == 0) { out = out " " }
            continue
          }
          i++
          continue
        }

        if (in_raw) {
          out = out c
          if (c == "\"") {
            ok = 1
            for (h = 1; h <= raw_hashes; h++) {
              if (i + h > n || substr(line, i + h, 1) != "#") { ok = 0; break }
            }
            if (ok) {
              if (raw_hashes > 0) {
                out = out substr(line, i + 1, raw_hashes)
              }
              in_raw = 0
              i += 1 + raw_hashes
              continue
            }
          }
          i++
          continue
        }

        if (in_str) {
          out = out c
          if (c == "\\" && i < n) {
            out = out substr(line, i + 1, 1)
            i += 2
            continue
          }
          if (c == "\"") { in_str = 0 }
          i++
          continue
        }

        if (c2 == "//") { break }
        if (c2 == "/*") { blk++; i += 2; continue }

        # Rust raw string literals: r"...", r#"..."#, br#"..."#, cr#"..."#
        # Must NOT be preceded by an identifier char (prevents false trigger on `bar"..."`).
        prev_ch = (i > 1) ? substr(line, i - 1, 1) : ""
        if (!is_ident_char(prev_ch)) {
          r_start = 0
          if (c == "r") {
            r_start = i + 1
          } else if ((c == "b" || c == "c") && i < n && substr(line, i + 1, 1) == "r") {
            r_start = i + 2
          }
          if (r_start > 0 && r_start <= n) {
            j = r_start
            while (j <= n && substr(line, j, 1) == "#") { j++ }
            if (j <= n && substr(line, j, 1) == "\"") {
              in_raw = 1
              raw_hashes = j - r_start
              out = out substr(line, i, j - i + 1)
              i = j + 1
              continue
            }
          }
        }

        # Char literals (and byte char literals after b): single-char and escaped-char forms
        if (c == "'"'"'") {
          if (i + 3 <= n && substr(line, i + 1, 1) == "\\" && substr(line, i + 3, 1) == "'"'"'") {
            out = out substr(line, i, 4)
            i += 4
            continue
          }
          if (i + 2 <= n && substr(line, i + 1, 1) != "\\" && substr(line, i + 1, 1) != "'"'"'" && substr(line, i + 2, 1) == "'"'"'") {
            out = out substr(line, i, 3)
            i += 3
            continue
          }
        }

        if (c == "\"") {
          in_str = 1
          out = out c
          i++
          continue
        }

        out = out c
        i++
      }
      print out
    }
  ' "$1"
}

count_tokens() {
  local file="$1"
  local pattern="$2"
  { strip_rust_comments "$file" | grep -oE "$pattern" || true; } | wc -l | tr -d '[:space:]'
}

GATE_T0=$(now_ms)
echo "========================================================================"
echo " Option R1 Tier-1 Verification Gate (flac-rs)"
echo " Repo: $REPO_ROOT"
echo "========================================================================"

# ----------------------------------------------------------------------------
# Step 0: Hardened Static Zero-Escape, Zero Fast-Math & TCB Confinement Audit
# ----------------------------------------------------------------------------
T0=$(now_ms)
echo ""
echo "[Step 0] Static Zero-Escape, Inventory Path & Token-Based TCB Audit..."

if [ ! -f proofs/PROOF_INVENTORY.md ]; then
  echo "FAIL: required proofs/PROOF_INVENTORY.md is missing!" >&2
  exit 1
fi
if [ -e PROOF_INVENTORY.md ]; then
  echo "FAIL: misplaced repo-root PROOF_INVENTORY.md must not exist (canonical path is proofs/PROOF_INVENTORY.md)!" >&2
  exit 1
fi

# Strict raw grep inside rust/flac-core/src/ (0 escape keywords even in comments)
if grep -rnE '\b(admit|assume|sorry|axiom)\b' rust/flac-core/src/; then
  echo "FAIL: forbidden proof-escape keyword found in rust/flac-core/src/!" >&2
  exit 1
fi

mapfile -t RS_FILES < <(find rust -name '*.rs' | sort)
if [ "${#RS_FILES[@]}" -eq 0 ]; then
  echo "FAIL: no Rust source files found under rust/!" >&2
  exit 1
fi

ESCAPE_RE='\b(admit|assume|sorry|axiom|external_fn_specification|assume_specification|exec_allows_no_decreases_clause)\b|verifier[[:space:]]*::[[:space:]]*external\b|verus_verify[[:space:]]*\([[:space:]]*external[[:space:]]*\)'
ATTR_ESCAPE_RE='verifier[[:space:]]*::[[:space:]]*external\b|verus_verify[[:space:]]*\([[:space:]]*external[[:space:]]*\)'

for f in "${RS_FILES[@]}"; do
  stripped="$TMPD/stripped.rs"
  strip_rust_comments "$f" > "$stripped"

  if grep -nE "$ESCAPE_RE" "$stripped"; then
    echo "FAIL: forbidden Verus escape hatch found in $f!" >&2
    exit 1
  fi

  if tr '\n' ' ' < "$stripped" | grep -qE "$ATTR_ESCAPE_RE"; then
    echo "FAIL: forbidden multi-line Verus attribute escape hatch found in $f!" >&2
    exit 1
  fi

  if grep -nE '\b(fadd_fast|fmul_fast|fsub_fast|fdiv_fast|frem_fast|fast_math)\b' "$stripped"; then
    echo "FAIL: forbidden fast-math intrinsic found in $f!" >&2
    exit 1
  fi

  if [ "$f" != "rust/flac-core/src/simd_i32.rs" ] && [ "$f" != "rust/flac-core/src/simd_f32.rs" ]; then
    if grep -nE '\bexternal_body\b' "$stripped"; then
      echo "FAIL: external_body leaked outside frozen simd_i32.rs / simd_f32.rs: $f!" >&2
      exit 1
    fi
  fi

  if [ "$f" != "rust/flac-core/src/simd_i32.rs" ] \
    && [ "$f" != "rust/flac-core/src/simd_f32.rs" ] \
    && [ "$f" != "rust/flac-core/src/ffi.rs" ]; then
    if grep -nE '\bunsafe\b' "$stripped"; then
      echo "FAIL: unsafe leaked outside frozen simd_i32.rs / simd_f32.rs / ffi.rs: $f!" >&2
      exit 1
    fi
  fi
done

simd_i32_unsafe=$(count_tokens rust/flac-core/src/simd_i32.rs '\bunsafe\b')
simd_f32_unsafe=$(count_tokens rust/flac-core/src/simd_f32.rs '\bunsafe\b')
simd_i32_ext_body=$(count_tokens rust/flac-core/src/simd_i32.rs '\bexternal_body\b')
simd_f32_ext_body=$(count_tokens rust/flac-core/src/simd_f32.rs '\bexternal_body\b')
ffi_ext_body=$(count_tokens rust/flac-core/src/ffi.rs '\bexternal_body\b')

if [ "$simd_i32_unsafe" -gt 8 ]; then
  echo "FAIL: simd_i32.rs unsafe tokens ($simd_i32_unsafe) exceeds cap (8)!" >&2
  exit 1
fi
if [ "$simd_f32_unsafe" -gt 11 ]; then
  echo "FAIL: simd_f32.rs unsafe tokens ($simd_f32_unsafe) exceeds cap (11)!" >&2
  exit 1
fi
if [ "$simd_i32_ext_body" -gt 11 ]; then
  echo "FAIL: simd_i32.rs external_body tokens ($simd_i32_ext_body) exceeds cap (11)!" >&2
  exit 1
fi
if [ "$simd_f32_ext_body" -gt 15 ]; then
  echo "FAIL: simd_f32.rs external_body tokens ($simd_f32_ext_body) exceeds cap (15)!" >&2
  exit 1
fi
if [ "$ffi_ext_body" -ne 0 ]; then
  echo "FAIL: ffi.rs must have 0 external_body tokens, got $ffi_ext_body!" >&2
  exit 1
fi

DOWNSTREAM_ROOTS=(
  "rust/flac-ogg/src/lib.rs"
  "rust/flac-decoder/src/lib.rs"
  "rust/flac-encoder/src/lib.rs"
  "rust/flac-metadata-io/src/lib.rs"
  "rust/flac-share/src/lib.rs"
  "rust/flac-cli/src/main.rs"
  "rust/metaflac-cli/src/main.rs"
)
for root in "${DOWNSTREAM_ROOTS[@]}"; do
  if ! grep -q '^#!\[forbid(unsafe_code)\]' "$root"; then
    echo "FAIL: missing #![forbid(unsafe_code)] in $root!" >&2
    exit 1
  fi
done

T1=$(now_ms)
echo "  OK static audit: ${#RS_FILES[@]} .rs files, 0 escapes, 0 fast-math, proofs/PROOF_INVENTORY.md present (no root duplicate), simd_i32 unsafe=${simd_i32_unsafe}/8 ext_body=${simd_i32_ext_body}/11, simd_f32 unsafe=${simd_f32_unsafe}/11 ext_body=${simd_f32_ext_body}/15, ffi ext_body=0, 7/7 downstream forbid(unsafe_code) ($(fmt_secs $((T1 - T0))))"

# ----------------------------------------------------------------------------
# Step 1: 0-Gap Verus Direct Verification & Compilation
# ----------------------------------------------------------------------------
T0=$(now_ms)
echo ""
echo "[Step 1] Verus 0-Gap Direct Verification & Compilation..."

parse_verus_results() {
  local log="$1"
  local line verified errors
  line=$(grep -E 'verification results:: [0-9]+ verified, [0-9]+ errors' "$log" | tail -n 1 || true)
  if [ -z "$line" ]; then
    echo "FAIL: could not parse Verus verification results from $log!" >&2
    cat "$log" >&2
    exit 1
  fi
  verified=$(printf '%s\n' "$line" | sed -E 's/.*verification results:: ([0-9]+) verified, ([0-9]+) errors.*/\1/')
  errors=$(printf '%s\n' "$line" | sed -E 's/.*verification results:: ([0-9]+) verified, ([0-9]+) errors.*/\2/')
  if [ "$errors" -ne 0 ]; then
    echo "FAIL: Verus reported $errors error(s)!" >&2
    exit 1
  fi
  if [ "$verified" -lt 900 ]; then
    echo "FAIL: expected >= 900 verified items, got $verified!" >&2
    exit 1
  fi
  echo "$verified"
}

TA0=$(now_ms)
if ! env -u RUSTUP_TOOLCHAIN verus --compile --edition=2024 --triggers-mode silent \
  rust/flac-core/src/lib.rs -- \
  --crate-type=rlib --crate-name flac_core \
  -C opt-level=3 -C target-feature=+avx2,+fma,+bmi2 \
  -o "$TMPD/libflac_core_avx2.rlib" > "$TMPD/verus_avx2.log" 2>&1; then
  cat "$TMPD/verus_avx2.log" >&2
  exit 1
fi
TA1=$(now_ms)
AVX2_VERIFIED=$(parse_verus_results "$TMPD/verus_avx2.log")
echo "  OK Verus AVX2+FMA+BMI2: ${AVX2_VERIFIED} verified, 0 errors ($(fmt_secs $((TA1 - TA0))))"

if [ "$AVX2_ONLY" -eq 0 ]; then
  TS0=$(now_ms)
  if ! env -u RUSTUP_TOOLCHAIN verus --compile --edition=2024 --triggers-mode silent \
    rust/flac-core/src/lib.rs -- \
    --crate-type=rlib --crate-name flac_core \
    -C opt-level=3 \
    -o "$TMPD/libflac_core_scalar.rlib" > "$TMPD/verus_scalar.log" 2>&1; then
    cat "$TMPD/verus_scalar.log" >&2
    exit 1
  fi
  TS1=$(now_ms)
  SCALAR_VERIFIED=$(parse_verus_results "$TMPD/verus_scalar.log")
  if [ "$SCALAR_VERIFIED" -ne "$AVX2_VERIFIED" ]; then
    echo "FAIL: AVX2 verified count ($AVX2_VERIFIED) != scalar verified count ($SCALAR_VERIFIED)!" >&2
    exit 1
  fi
  echo "  OK Verus Portable Scalar: ${SCALAR_VERIFIED} verified, 0 errors ($(fmt_secs $((TS1 - TS0))))"
else
  echo "  NOTE: skipped portable scalar Verus pass (--avx2-only)"
fi
T1=$(now_ms)
echo "  Step 1 elapsed: $(fmt_secs $((T1 - T0)))"

# ----------------------------------------------------------------------------
# Step 2: Standalone Gappa Unit Half-ULP Proofs
# ----------------------------------------------------------------------------
T0=$(now_ms)
echo ""
echo "[Step 2] Standalone Gappa 1.4.1 Unit Half-ULP Proofs..."

shopt -s nullglob
GAPPA_FILES=(proofs/gappa/*.g)
shopt -u nullglob
if [ "${#GAPPA_FILES[@]}" -lt 4 ]; then
  echo "FAIL: expected >= 4 proofs/gappa/*.g scripts, found ${#GAPPA_FILES[@]}!" >&2
  exit 1
fi

for g in "${GAPPA_FILES[@]}"; do
  tg0=$(now_ms)
  if ! gappa "$g" > "$TMPD/gappa.out" 2>&1; then
    echo "FAIL: Gappa failed for $g:" >&2
    cat "$TMPD/gappa.out" >&2
    exit 1
  fi
  tg1=$(now_ms)
  if grep -qiE 'warning|error' "$TMPD/gappa.out"; then
    echo "FAIL: Gappa emitted warnings/errors for $g:" >&2
    cat "$TMPD/gappa.out" >&2
    exit 1
  fi
  printf '  OK %-40s (%dms)\n' "$g" "$((tg1 - tg0))"
done
T1=$(now_ms)
echo "  Step 2 elapsed: $(fmt_secs $((T1 - T0))) (${#GAPPA_FILES[@]} proofs passed)"

# ----------------------------------------------------------------------------
# Step 3: Cargo Check, Dual Strict Clippy & Release Test Matrix
# ----------------------------------------------------------------------------
T0=$(now_ms)
echo ""
echo "[Step 3] Cargo Check, Dual Strict Clippy & Release Test Matrix..."

cargo check --workspace --quiet
echo "  OK cargo check --workspace"

cargo clippy --workspace --all-targets --quiet -- -D warnings
echo "  OK cargo clippy --workspace --all-targets -- -D warnings"

cargo clippy --workspace --all-targets --all-features --quiet -- -D warnings
echo "  OK cargo clippy --workspace --all-targets --all-features -- -D warnings"

cargo test --release -p flac-core --quiet
echo "  OK cargo test --release -p flac-core (scalar)"

cargo test --release -p flac-core --all-features --quiet
echo "  OK cargo test --release -p flac-core --all-features (scalar + ffi)"

RUSTFLAGS="-C opt-level=3 -C target-feature=+avx2,+fma,+bmi2" \
  cargo test --release -p flac-core --all-features --quiet
echo "  OK cargo test --release -p flac-core --all-features (AVX2+FMA+BMI2 + ffi)"

T1=$(now_ms)
echo "  Step 3 elapsed: $(fmt_secs $((T1 - T0)))"

# ----------------------------------------------------------------------------
# Step 4: `objdump -dr --demangle` Machine-Code Contract Gate (Verus + Cargo)
# ----------------------------------------------------------------------------
T0=$(now_ms)
echo ""
echo "[Step 4] objdump -dr --demangle Machine-Code Contract Gate (Verus + Cargo AVX2 .rlib)..."

RUSTFLAGS="-C opt-level=3 -C target-feature=+avx2,+fma,+bmi2" \
  cargo build --release --lib -p flac-core --all-features \
  --target-dir "$TMPD/cargo_avx2_target" --quiet
CARGO_AVX2_RLIB="$TMPD/cargo_avx2_target/release/libflac_core.rlib"

PANIC_RE='panic_bounds_check|panic_const|slice_index|slice_end_index|slice_start_index|index_len_fail|index_order_fail'

extract_sym() {
  local dis="$1"
  local sym="$2"
  awk -v sym="$sym" '
    /^[0-9a-f]+ <.*>:$/ {
      hdr = $0
      sub(/^[0-9a-f]+ </, "", hdr)
      sub(/>:$/, "", hdr)
      in_fn = (hdr == sym || (index(hdr, sym "::h") == 1 && length(hdr) == length(sym) + 19))
    }
    in_fn { print }
    in_fn && /^[[:space:]]*$/ { in_fn = 0 }
  ' "$dis"
}

check_hot_sym() {
  local dis="$1" sym="$2" min_vpmulld="$3" min_vfma="$4" min_packed_vfma="$5" min_vmulps="$6"
  local body insns panics vpmulld vfma packed_vfma vmulps
  body=$(extract_sym "$dis" "$sym")
  insns=$(printf '%s\n' "$body" | grep -E '^[[:space:]]+[0-9a-f]+:' | grep -cvE 'R_[A-Z0-9_]+' || true)
  if [ "$insns" -eq 0 ]; then
    echo "FAIL: symbol not found or empty disassembly: $sym" >&2
    exit 1
  fi
  panics=$(printf '%s\n' "$body" | grep -cE "$PANIC_RE" || true)
  if [ "$panics" -ne 0 ]; then
    echo "FAIL: $sym contains $panics bounds/index panic relocation(s)!" >&2
    printf '%s\n' "$body" | grep -E "$PANIC_RE" >&2
    exit 1
  fi
  vpmulld=$(printf '%s\n' "$body" | grep -cE '\bvpmulld\b' || true)
  vfma=$(printf '%s\n' "$body" | grep -cE '\bvfm(add|sub|nadd|nsub)[0-9]+(ps|ss|pd|sd)\b' || true)
  packed_vfma=$(printf '%s\n' "$body" | grep -cE '\bvfm(add|sub|nadd|nsub)[0-9]+ps\b' || true)
  vmulps=$(printf '%s\n' "$body" | grep -cE '\bvmulps\b' || true)
  if [ "$vpmulld" -lt "$min_vpmulld" ]; then
    echo "FAIL: $sym expected >= $min_vpmulld vpmulld, got $vpmulld" >&2
    exit 1
  fi
  if [ "$vfma" -lt "$min_vfma" ]; then
    echo "FAIL: $sym expected >= $min_vfma vfm* FMA, got $vfma" >&2
    exit 1
  fi
  if [ "$packed_vfma" -lt "$min_packed_vfma" ]; then
    echo "FAIL: $sym expected >= $min_packed_vfma packed vfm*ps FMA, got $packed_vfma" >&2
    exit 1
  fi
  if [ "$vmulps" -lt "$min_vmulps" ]; then
    echo "FAIL: $sym expected >= $min_vmulps vmulps, got $vmulps" >&2
    exit 1
  fi
  printf '  OK %-58s insns=%-4d panics=0 vpmulld=%-2d vfma=%-2d (ps=%-2d) vmulps=%-2d\n' \
    "$sym" "$insns" "$vpmulld" "$vfma" "$packed_vfma" "$vmulps"
}

audit_rlib_disasm() {
  local rlib="$1"
  local label="$2"
  local dis="$TMPD/dis_$(printf '%s' "$label" | tr ' /+()' '_____').txt"

  echo "  --- Auditing ${label} (${rlib}) ---"
  objdump -dr --demangle "$rlib" > "$dis"

  # All 22 verified hot-loop & frame-codec symbols: strict panics == 0 + SIMD/FMA floors
  check_hot_sym "$dis" "flac_core::predictors::lpc_compute_residual_simd_kernel" 12 0 0 0
  check_hot_sym "$dis" "flac_core::predictors::lpc_compute_residual_i32"          0 0 0 0
  check_hot_sym "$dis" "flac_core::predictors::lpc_restore_signal_i32"            0 0 0 0
  check_hot_sym "$dis" "flac_core::predictors::fixed_compute_residual_i32"        0 0 0 0
  check_hot_sym "$dis" "flac_core::predictors::fixed_restore_signal_i32"          0 0 0 0
  check_hot_sym "$dis" "flac_core::checksum::crc16_update_slice"                  0 0 0 0
  check_hot_sym "$dis" "flac_core::checksum::md5_transform"                       0 0 0 0
  check_hot_sym "$dis" "<flac_core::checksum::Md5Hasher>::update_samples"         0 0 0 0
  check_hot_sym "$dis" "flac_core::fp_kernels::apply_window_f32"                  0 0 0 4
  check_hot_sym "$dis" "flac_core::fp_kernels::autocorrelate_f32"                 0 4 4 0
  check_hot_sym "$dis" "flac_core::fp_kernels::biquad_filter_f32"                 0 4 0 0
  check_hot_sym "$dis" "flac_core::fp_kernels::fir_dot_f32"                       0 4 4 0
  check_hot_sym "$dis" "<flac_core::bitstream::BitReader>::read_rice_partition_at" 0 0 0 0
  check_hot_sym "$dis" "<flac_core::bitstream::BitReader>::read_rice_block_into"  0 0 0 0
  check_hot_sym "$dis" "flac_core::channels::encode_stereo_i32"                   0 0 0 0
  check_hot_sym "$dis" "flac_core::channels::decode_stereo_i32"                   0 0 0 0
  check_hot_sym "$dis" "flac_core::format::encode_frame"                          0 0 0 0
  check_hot_sym "$dis" "flac_core::format::decode_frame"                          0 0 0 0
  check_hot_sym "$dis" "flac_core::format::build_subframe_i32"                    0 0 0 0
  check_hot_sym "$dis" "flac_core::format::build_subframe_i64"                    0 0 0 0
  check_hot_sym "$dis" "flac_core::format::reconstruct_subframe_i32"              0 0 0 0
  check_hot_sym "$dis" "flac_core::format::reconstruct_subframe_i64"              0 0 0 0

  # Strict module-wide 0-panic sweep across EVERY symbol in Q1/Q2/frame-codec modules
  local q12_panics
  q12_panics=$(awk -v re="$PANIC_RE" '
    /^[0-9a-f]+ <.*>:$/ {
      in_mod = ($0 ~ /flac_core::(bitmath|bitstream|checksum|channels|predictors|format|simd_i32|simd_f32|verus_proofs)::/ || $0 ~ /<flac_core::(bitmath|bitstream|checksum|channels|predictors|format|simd_i32|simd_f32|verus_proofs)::/)
      cur = $0
    }
    in_mod && $0 ~ re {
      print cur " -> " $0 > "/dev/stderr"
      cnt++
    }
    END { print cnt + 0 }
  ' "$dis")
  if [ "$q12_panics" -ne 0 ]; then
    echo "FAIL: [${label}] module-wide Q1/Q2/frame-codec sweep found $q12_panics bounds/index panic relocation(s)!" >&2
    exit 1
  fi

  # Transparent audit of frozen fp_kernels module (0 in all f32 hot loops; <= 2 in cold f64 autocorrelate helpers)
  local fp_panics fp_non_f64_panics
  fp_panics=$(awk -v re="$PANIC_RE" '
    /^[0-9a-f]+ <.*>:$/ {
      in_fp = ($0 ~ /flac_core::fp_kernels::/)
      cur = $0
    }
    in_fp && $0 ~ re { cnt++ }
    END { print cnt + 0 }
  ' "$dis")
  fp_non_f64_panics=$(awk -v re="$PANIC_RE" '
    /^[0-9a-f]+ <.*>:$/ {
      in_fp = ($0 ~ /flac_core::fp_kernels::/ && $0 !~ /autocorrelate_(f64|f32_to_f64)/)
      cur = $0
    }
    in_fp && $0 ~ re {
      print cur " -> " $0 > "/dev/stderr"
      cnt++
    }
    END { print cnt + 0 }
  ' "$dis")
  if [ "$fp_non_f64_panics" -ne 0 ] || [ "$fp_panics" -gt 2 ]; then
    echo "FAIL: [${label}] frozen fp_kernels audit exceeded cap (total=${fp_panics}, non-f64-autocorr=${fp_non_f64_panics})!" >&2
    exit 1
  fi

  local crate_syms
  crate_syms=$(grep -cE '^[0-9a-f]+ <.*flac_core::.*>:$' "$dis" || true)
  echo "  OK [${label}] module-wide sweep: ${crate_syms} flac_core:: symbols, 0 bounds/slice panics in Q1/Q2/frame-codec (bitmath/bitstream/checksum/channels/predictors/format/simd/verus_proofs), frozen fp_kernels cold f64 autocorr=${fp_panics}/2 (0 in all f32 hot loops)"
}

audit_rlib_disasm "$TMPD/libflac_core_avx2.rlib" "Verus AVX2+FMA+BMI2 .rlib"
audit_rlib_disasm "$CARGO_AVX2_RLIB" "Cargo release AVX2+FMA+BMI2 .rlib"

T1=$(now_ms)
echo "  Step 4 elapsed: $(fmt_secs $((T1 - T0)))"

GATE_T1=$(now_ms)
echo ""
echo "========================================================================"
echo " TIER-1 GATE: PASS (total elapsed: $(fmt_secs $((GATE_T1 - GATE_T0))))"
echo "========================================================================"

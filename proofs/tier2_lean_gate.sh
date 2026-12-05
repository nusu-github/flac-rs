#!/usr/bin/env bash
# Option R1 Tier-2 Deep DSP & Lean 4 Verification Gate (`proofs/tier2_lean_gate.sh`)
# Enforces:
#   Step 0: Static zero-escape audit across `proofs/lean/FlacLean/**` & `FlacLean.lean`
#   Step 1: Bounded single-core `lake build` (`LEAN_NUM_THREADS=1`, `taskset -c 0`)
#   Step 2: Fresh `#print axioms` + Lean 4 kernel reflection audit (`Lean.getEnv`
#           + `Lean.collectAxioms` across all `FlacLean.*` declarations) + 100%
#           public-theorem completeness check (ONLY empty set or subsets of
#           `[propext, Classical.choice, Quot.sound]`)
#   Step 3: Automated 3-way hex constant sync:
#           `VERIFIED_HEX_CONSTANTS.json` <-> upstream C <-> `FlacLean/HexConstants.lean`
#   Step 4: Automated Rust-vs-Lean hex constant sync on `rust/flac-encoder/src/`
#           and `rust/flac-share/src/` (`SKIP` while stubbed; hard gate once populated)
#
# Usage:
#   ./proofs/tier2_lean_gate.sh

set -euo pipefail

if [ "$#" -gt 0 ]; then
  case "$1" in
    -h|--help)
      echo "Usage: $0"
      exit 0
      ;;
    *)
      echo "FAIL: unknown argument: $1" >&2
      exit 2
      ;;
  esac
fi

SCRIPT_DIR=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
REPO_ROOT=$(cd -- "$SCRIPT_DIR/.." && pwd)
LEAN_DIR="$REPO_ROOT/proofs/lean"
cd "$REPO_ROOT"

# Isolated out-of-tree toolchain & strict single-core concurrency discipline
unset FLOATLIB_BUILD_DIR
export ELAN_HOME="${ELAN_HOME:-/home/antigravity/.elan}"
export PATH="$ELAN_HOME/bin:$PATH"
export LEAN_NUM_THREADS=1

TMPD=$(mktemp -d -- "${TMPDIR:-/tmp}/flac_tier2_lean_gate.XXXXXX")
trap 'rm -rf "$TMPD"' EXIT

now_ms() {
  date +%s%3N
}

fmt_secs() {
  local ms="$1"
  awk -v ms="$ms" 'BEGIN { printf "%.2fs", ms / 1000.0 }'
}

GATE_T0=$(now_ms)
echo "========================================================================"
echo " Option R1 Tier-2 Lean 4 Verification Gate (flac-rs)"
echo " Repo: $REPO_ROOT"
echo "========================================================================"

# Pre-flight toolchain check
TOOLCHAIN_PIN=$(tr -d '[:space:]' < "$LEAN_DIR/lean-toolchain")
LEAN_VER=$(lean --version 2>&1 || true)
case "$LEAN_VER" in
  *"4.36.0"*) ;;
  *)
    echo "FAIL: expected Lean 4.36.0 (matching $TOOLCHAIN_PIN), got: $LEAN_VER" >&2
    exit 1
    ;;
esac
echo "  Toolchain: $LEAN_VER ($TOOLCHAIN_PIN)"

# ----------------------------------------------------------------------------
# Step 0: Static Zero-Escape Audit
# ----------------------------------------------------------------------------
T0=$(now_ms)
echo ""
echo "[Step 0] Static Zero-Escape Audit..."

python3 - "$REPO_ROOT" <<'PY'
import glob
import os
import re
import sys

repo = sys.argv[1]
lean_dir = os.path.join(repo, "proofs", "lean")
files = sorted(glob.glob(os.path.join(lean_dir, "FlacLean", "**", "*.lean"), recursive=True))
root_file = os.path.join(lean_dir, "FlacLean.lean")
if not os.path.isfile(root_file):
    sys.exit("FAIL: missing proofs/lean/FlacLean.lean")
axioms_audit_path = os.path.normpath(os.path.join(lean_dir, "FlacLean", "AxiomsAudit.lean"))
all_files = [root_file] + files

lean_raw_str_start = re.compile(r'r(#*)"')
lean_char_lit = re.compile(r"'(?:\\(?:u[0-9a-fA-F]{4}|x[0-9a-fA-F]{2}|.)|[^'\\\n])'")

def strip_lean_comments(src: str) -> str:
    out = []
    i, n = 0, len(src)
    blk = 0
    in_str = False
    while i < n:
        c = src[i]
        c2 = src[i:i+2]
        if blk > 0:
            if c2 == "/-":
                blk += 1
                i += 2
            elif c2 == "-/":
                blk -= 1
                i += 2
                if blk == 0:
                    out.append(" ")
            else:
                if c == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            out.append(c)
            if c == "\\" and i + 1 < n:
                out.append(src[i+1])
                i += 2
            elif c == '"':
                in_str = False
                i += 1
            else:
                i += 1
        else:
            if c2 == "/-":
                blk += 1
                i += 2
            elif c2 == "--":
                while i < n and src[i] != "\n":
                    i += 1
            elif c == "r" and (i == 0 or not (src[i-1].isalnum() or src[i-1] in "_?!'")):
                mr = lean_raw_str_start.match(src, i)
                if mr:
                    close_delim = '"' + mr.group(1)
                    end_idx = src.find(close_delim, mr.end())
                    if end_idx == -1:
                        out.append(src[i:])
                        break
                    end_pos = end_idx + len(close_delim)
                    out.append(src[i:end_pos])
                    i = end_pos
                else:
                    out.append(c)
                    i += 1
            elif c == "'" and (i == 0 or not (src[i-1].isalnum() or src[i-1] in "_?!'")):
                mc = lean_char_lit.match(src, i)
                if mc:
                    out.append(mc.group(0))
                    i = mc.end()
                else:
                    out.append(c)
                    i += 1
            elif c == '"':
                in_str = True
                out.append(c)
                i += 1
            else:
                out.append(c)
                i += 1
    if blk != 0:
        raise ValueError("unclosed /- comment")
    return "".join(out)

# 1. Comment-stripped scan over ALL Lean files (root + FlacLean/**/*.lean)
forbidden_patterns = [
    ("escape keyword", re.compile(r"\b(sorry|admit|sorryAx|native_decide|bv_decide|unsafe|implemented_by|skipKernelTC|trustCompiler|ofReduceBool|ofReduceNat)\b")),
    ("extern/implemented_by keyword", re.compile(r"\b(?:extern|implemented_by)\b")),
    ("metaprogramming decl escape", re.compile(r"\b(run_cmd|addDecl|axiomDecl)\b")),
    ("axiom/opaque declaration", re.compile(r"\b(?:axiom|opaque)\b")),
    ("partial declaration", re.compile(r"\bpartial\b")),
    ("Float/Float32.ofBits", re.compile(r"\b(?:Float32|Float)\.ofBits\b")),
]
forbidden_multiline_patterns = [
    ("extern/implemented_by attribute", re.compile(r"(?:@\[|\battribute\s*\[)[^\]]*\b(?:implemented_by|extern)\b", re.S)),
    ("partial multiline declaration", re.compile(r"\bpartial\s+(?:(?:private|protected|local|scoped|noncomputable)\s+)*(?:def|instance|mutual)\b", re.S)),
]

violations = []
for path in all_files:
    rel = os.path.relpath(path, repo)
    with open(path, "r", encoding="utf-8") as f:
        raw = f.read()
    stripped = strip_lean_comments(raw)
    for lineno, line in enumerate(stripped.splitlines(), 1):
        for label, pat in forbidden_patterns:
            if pat.search(line):
                violations.append(f"{rel}:{lineno}: forbidden {label}: {line.strip()}")
    for label, pat in forbidden_multiline_patterns:
        for m in pat.finditer(stripped):
            lineno = stripped.count("\n", 0, m.start()) + 1
            snippet = " ".join(m.group(0).split())
            violations.append(f"{rel}:{lineno}: forbidden {label}: {snippet}")

# 2. Strict raw (unstripped) scan over FlacLean.lean + ALL FlacLean/**/*.lean
#    except FlacLean/AxiomsAudit.lean (0 occurrences even in comments)
for mod in ("CodecAlgebra.lean", "HexConstants.lean", "FpDspBounds.lean", "AxiomsAudit.lean"):
    req_path = os.path.join(lean_dir, "FlacLean", mod)
    if not os.path.isfile(req_path):
        sys.exit(f"FAIL: missing required proof module {req_path}")

raw_forbidden = re.compile(r"\b(sorry|admit|native_decide|bv_decide)\b")
for path in all_files:
    if os.path.normpath(path) == axioms_audit_path:
        continue
    rel = os.path.relpath(path, repo)
    with open(path, "r", encoding="utf-8") as f:
        for lineno, line in enumerate(f, 1):
            if raw_forbidden.search(line):
                violations.append(f"{rel}:{lineno}: forbidden token in raw text: {line.strip()}")

# 3. Verify FlacLean.lean contains ONLY pure import statements (and imports all 4 required modules)
with open(root_file, "r", encoding="utf-8") as f:
    root_stripped = strip_lean_comments(f.read())

import_only_pat = re.compile(r"^\s*import\s+[A-Za-z_][A-Za-z0-9_.]*\s*$")
for lineno, line in enumerate(root_stripped.splitlines(), 1):
    if line.strip() and not import_only_pat.match(line):
        violations.append(f"proofs/lean/FlacLean.lean:{lineno}: non-import statement in root module: {line.strip()}")

if violations:
    print("FAIL: static zero-escape audit detected violation(s):", file=sys.stderr)
    for v in violations:
        print("  " + v, file=sys.stderr)
    sys.exit(1)

for req in ("FlacLean.CodecAlgebra", "FlacLean.HexConstants", "FlacLean.FpDspBounds", "FlacLean.AxiomsAudit"):
    if not re.search(rf"^\s*import\s+{re.escape(req)}\s*$", root_stripped, re.M):
        sys.exit(f"FAIL: FlacLean.lean does not import {req}")

print(f"  OK static audit: {len(all_files)} Lean files scanned, 0 escapes, 0 axioms/opaques, 0 Float*.ofBits, 4/4 root imports verified")
PY

T1=$(now_ms)
echo "  Step 0 elapsed: $(fmt_secs $((T1 - T0)))"

# ----------------------------------------------------------------------------
# Step 1: Bounded Single-Core `lake build`
# ----------------------------------------------------------------------------
T0=$(now_ms)
echo ""
echo "[Step 1] Bounded Single-Core Lake Build (LEAN_NUM_THREADS=1, taskset -c 0)..."

BUILD_LOG="$TMPD/lake_build.log"
if ! (cd "$LEAN_DIR" && taskset -c 0 lake build) > "$BUILD_LOG" 2>&1; then
  echo "FAIL: lake build failed!" >&2
  tail -n 80 "$BUILD_LOG" >&2
  exit 1
fi

if grep -qE "declaration uses 'sorry'" "$BUILD_LOG"; then
  echo "FAIL: lake build emitted 'declaration uses sorry' warning!" >&2
  grep -nE "declaration uses 'sorry'" "$BUILD_LOG" >&2
  exit 1
fi

T1=$(now_ms)
echo "  OK lake build completed cleanly with 0 errors and 0 sorry warnings ($(fmt_secs $((T1 - T0))))"

# ----------------------------------------------------------------------------
# Step 2: Fresh `#print axioms` + Lean 4 Kernel Reflection Completeness Audit
# ----------------------------------------------------------------------------
T0=$(now_ms)
echo ""
echo "[Step 2] Fresh #print axioms + Lean 4 Kernel Reflection Audit..."

AXIOMS_LOG="$TMPD/axioms.log"
if ! (cd "$LEAN_DIR" && taskset -c 0 lake env lean FlacLean/AxiomsAudit.lean) > "$AXIOMS_LOG" 2>&1; then
  echo "FAIL: lake env lean FlacLean/AxiomsAudit.lean failed!" >&2
  cat "$AXIOMS_LOG" >&2
  exit 1
fi

KERNEL_AUDIT="$TMPD/kernel_audit.lean"
KERNEL_LOG="$TMPD/kernel_audit.log"
cat > "$KERNEL_AUDIT" <<'LEAN_EOF'
import Lean
import FlacLean

open Lean

private def isCompilerAuxThm (env : Environment) (n : Name) : Bool :=
  if isPrivateName n then true
  else
    let parent := n.getPrefix
    let last := match n with | .str _ s => s | _ => ""
    if n.isInternalDetail && env.contains parent then true
    else
      match env.find? parent with
      | some (.ctorInfo _) =>
          last == "sizeOf_spec" || last == "inj" || last == "injEq"
      | some (.inductInfo _) =>
          last == "ofNat_ctorIdx" || last == "noConfusion" || last == "noConfusionType"
      | some (.defnInfo _) =>
          last == "eq_def" || last == "eq_unfold" ||
          (last.startsWith "eq_" && last.length > 3 && (last.drop 3).all Char.isDigit)
      | _ => false

private def isAllowedNonSafeDef (env : Environment) (n : Name) (di : DefinitionVal) : Bool :=
  let parent := n.getPrefix
  let last := match n with | .str _ s => s | _ => ""
  if last == "_unsafe_rec" then
    di.safety == .partial &&
    match env.find? parent with
    | some (.defnInfo pdi) =>
        pdi.safety == .safe && di.type == pdi.type && di.levelParams == pdi.levelParams
    | _ => false
  else if last == "_impl" then
    di.safety == .unsafe &&
    match parent with
    | .str indName "ctorIdx" =>
        match env.find? indName, env.find? parent with
        | some (.inductInfo ii), some (.defnInfo pdi) =>
            ii.numCtors > 1 && pdi.safety == .safe && di.type == pdi.type && di.levelParams == pdi.levelParams
        | _, _ => false
    | _ => false
  else
    false

private def isAllowedImplementedBy (env : Environment) (name target : Name) : Bool :=
  match name with
  | .str indName "ctorIdx" =>
      if target == .str name "_impl" then
        match env.find? indName with
        | some (.inductInfo ii) => ii.numCtors > 1
        | _ => false
      else false
  | _ => false

#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : Std.HashSet Name := ({} : Std.HashSet Name)
    |>.insert ``propext
    |>.insert ``Classical.choice
    |>.insert ``Quot.sound

  let mut loadedMods : Array Name := #[]
  for modName in env.header.moduleNames do
    if modName == `FlacLean || (`FlacLean).isPrefixOf modName then
      loadedMods := loadedMods.push modName

  let mut totalDecls : Nat := 0
  let mut totalThms : Nat := 0
  let mut axiomDecls : Array Name := #[]
  let mut opaqueDecls : Array Name := #[]
  let mut badAxioms : Array (Name × List Name) := #[]
  let mut unsafeDefs : Array (Name × String) := #[]
  let mut externDecls : Array Name := #[]
  let mut implByDecls : Array (Name × Name) := #[]
  let mut publicThms : Array Name := #[]

  for (name, cinfo) in env.constants.map₁.toList do
    match env.getModuleIdxFor? name with
    | none => pure ()
    | some modIdx =>
      let modName := env.header.moduleNames[modIdx.toNat]!
      if modName == `FlacLean || (`FlacLean).isPrefixOf modName then
        totalDecls := totalDecls + 1
        if Lean.isExtern env name then
          externDecls := externDecls.push name
        if let some target := Lean.Compiler.getImplementedBy? env name then
          if !(isAllowedImplementedBy env name target) then
            implByDecls := implByDecls.push (name, target)
        match cinfo with
        | .axiomInfo _ => axiomDecls := axiomDecls.push name
        | .opaqueInfo _ => opaqueDecls := opaqueDecls.push name
        | .thmInfo _ =>
            totalThms := totalThms + 1
            if !(isCompilerAuxThm env name) then
              publicThms := publicThms.push name
        | .defnInfo di =>
            if di.safety != .safe && !(isAllowedNonSafeDef env name di) then
              unsafeDefs := unsafeDefs.push (name, toString (repr di.safety))
        | .inductInfo ii =>
            if ii.isUnsafe then
              unsafeDefs := unsafeDefs.push (name, "unsafe_inductive")
        | .ctorInfo ci =>
            if ci.isUnsafe then
              unsafeDefs := unsafeDefs.push (name, "unsafe_ctor")
        | .recInfo ri =>
            if ri.isUnsafe then
              unsafeDefs := unsafeDefs.push (name, "unsafe_recursor")
        | _ => pure ()
        let axs ← Lean.collectAxioms name
        let bad := axs.toList.filter (fun a => !allowed.contains a)
        if !bad.isEmpty then
          badAxioms := badAxioms.push (name, bad)

  IO.println s!"KERNEL_SUMMARY decls={totalDecls} thms={totalThms} public_thms={publicThms.size} axiom_decls={axiomDecls.size} opaque_decls={opaqueDecls.size} bad_axioms={badAxioms.size} unsafe_defs={unsafeDefs.size} extern_decls={externDecls.size} impl_by_decls={implByDecls.size}"
  for m in loadedMods.qsort (fun a b => a.toString < b.toString) do
    IO.println s!"KERNEL_MODULE {m}"
  for n in publicThms.qsort (fun a b => a.toString < b.toString) do
    IO.println s!"KERNEL_PUBTHM {n}"
  for n in axiomDecls.qsort (fun a b => a.toString < b.toString) do
    IO.println s!"KERNEL_FAIL_AXIOM {n}"
  for n in opaqueDecls.qsort (fun a b => a.toString < b.toString) do
    IO.println s!"KERNEL_FAIL_OPAQUE {n}"
  for (n, bad) in badAxioms.qsort (fun a b => a.1.toString < b.1.toString) do
    let bstr := String.intercalate "," (bad.map Name.toString)
    IO.println s!"KERNEL_FAIL_BAD_AXIOMS {n} {bstr}"
  for (n, sf) in unsafeDefs.qsort (fun a b => a.1.toString < b.1.toString) do
    IO.println s!"KERNEL_FAIL_UNSAFE_DEF {n} {sf}"
  for n in externDecls.qsort (fun a b => a.toString < b.toString) do
    IO.println s!"KERNEL_FAIL_EXTERN {n}"
  for (n, t) in implByDecls.qsort (fun a b => a.1.toString < b.1.toString) do
    IO.println s!"KERNEL_FAIL_IMPLEMENTED_BY {n} {t}"

  if !axiomDecls.isEmpty || !opaqueDecls.isEmpty || !badAxioms.isEmpty || !unsafeDefs.isEmpty || !externDecls.isEmpty || !implByDecls.isEmpty then
    throwError "Lean 4 kernel reflection audit detected forbidden declarations or axioms"
LEAN_EOF

if ! (cd "$LEAN_DIR" && taskset -c 0 lake env lean "$KERNEL_AUDIT") > "$KERNEL_LOG" 2>&1; then
  echo "FAIL: Lean 4 kernel reflection audit failed!" >&2
  cat "$KERNEL_LOG" >&2
  exit 1
fi

python3 - "$REPO_ROOT" "$AXIOMS_LOG" "$KERNEL_LOG" <<'PY'
import glob
import os
import re
import sys

repo = sys.argv[1]
axioms_log = sys.argv[2]
kernel_log = sys.argv[3]
lean_dir = os.path.join(repo, "proofs", "lean")

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

with open(axioms_log, "r", encoding="utf-8") as f:
    raw_out = f.read()

# Multi-line safe parser for both axiom output forms
pat_dep = re.compile(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", re.S)
pat_none = re.compile(r"'([^']+)'\s+does not depend on any axioms")

audited = {}
spans = []

for m in pat_dep.finditer(raw_out):
    thm = m.group(1).strip()
    ax_list = [a.strip() for a in m.group(2).split(",") if a.strip()]
    audited[thm] = set(ax_list)
    spans.append(m.span())

for m in pat_none.finditer(raw_out):
    thm = m.group(1).strip()
    audited[thm] = set()
    spans.append(m.span())

# Strip matched spans and ensure ZERO unexpected residual lines (errors/warnings)
spans.sort()
residual_parts = []
pos = 0
for s, e in spans:
    if s > pos:
        residual_parts.append(raw_out[pos:s])
    pos = max(pos, e)
residual_parts.append(raw_out[pos:])
residual = "".join(residual_parts).strip()
if residual:
    print("FAIL: unexpected residual output in AxiomsAudit.lean:", file=sys.stderr)
    print(residual, file=sys.stderr)
    sys.exit(1)

if not audited:
    sys.exit("FAIL: 0 #print axioms entries parsed from AxiomsAudit.lean!")

bad = []
for thm, axs in sorted(audited.items()):
    disallowed = axs - ALLOWED_AXIOMS
    if disallowed:
        bad.append(f"{thm}: disallowed axioms {sorted(disallowed)}")

if bad:
    print("FAIL: non-standard axioms detected:", file=sys.stderr)
    for b in bad:
        print("  " + b, file=sys.stderr)
    sys.exit(1)

# Parse and strictly validate Lean 4 kernel reflection output
with open(kernel_log, "r", encoding="utf-8") as f:
    kernel_lines = [ln.rstrip("\n") for ln in f]

kernel_summary = None
kernel_modules = set()
kernel_public = set()
kernel_fails = []
kernel_unexpected = []

pat_ksum = re.compile(
    r"^KERNEL_SUMMARY decls=(\d+) thms=(\d+) public_thms=(\d+) axiom_decls=(\d+) opaque_decls=(\d+) bad_axioms=(\d+) unsafe_defs=(\d+) extern_decls=(\d+) impl_by_decls=(\d+)$"
)

for ln in kernel_lines:
    if not ln.strip():
        continue
    ms = pat_ksum.match(ln)
    if ms:
        kernel_summary = {
            "decls": int(ms.group(1)),
            "thms": int(ms.group(2)),
            "public_thms": int(ms.group(3)),
            "axiom_decls": int(ms.group(4)),
            "opaque_decls": int(ms.group(5)),
            "bad_axioms": int(ms.group(6)),
            "unsafe_defs": int(ms.group(7)),
            "extern_decls": int(ms.group(8)),
            "impl_by_decls": int(ms.group(9)),
        }
    elif ln.startswith("KERNEL_MODULE "):
        kernel_modules.add(ln[len("KERNEL_MODULE "):].strip())
    elif ln.startswith("KERNEL_PUBTHM "):
        kernel_public.add(ln[len("KERNEL_PUBTHM "):].strip())
    elif ln.startswith("KERNEL_FAIL_"):
        kernel_fails.append(ln)
    else:
        kernel_unexpected.append(ln)

if kernel_unexpected:
    print("FAIL: unexpected output from Lean 4 kernel reflection audit:", file=sys.stderr)
    for u in kernel_unexpected:
        print("  " + u, file=sys.stderr)
    sys.exit(1)

if kernel_fails or kernel_summary is None:
    print("FAIL: Lean 4 kernel reflection audit reported violations:", file=sys.stderr)
    for kf in kernel_fails:
        print("  " + kf, file=sys.stderr)
    sys.exit(1)

if (
    kernel_summary["decls"] <= 0
    or kernel_summary["thms"] <= 0
    or kernel_summary["public_thms"] <= 0
    or kernel_summary["public_thms"] != len(kernel_public)
    or kernel_summary["axiom_decls"] != 0
    or kernel_summary["opaque_decls"] != 0
    or kernel_summary["bad_axioms"] != 0
    or kernel_summary["unsafe_defs"] != 0
    or kernel_summary["extern_decls"] != 0
    or kernel_summary["impl_by_decls"] != 0
):
    sys.exit(f"FAIL: invalid kernel reflection summary: {kernel_summary}")

# Independently extract ALL public theorems from every proof module under FlacLean/
lean_raw_str_start = re.compile(r'r(#*)"')
lean_char_lit = re.compile(r"'(?:\\(?:u[0-9a-fA-F]{4}|x[0-9a-fA-F]{2}|.)|[^'\\\n])'")

def strip_lean_comments(src: str) -> str:
    out = []
    i, n = 0, len(src)
    blk = 0
    in_str = False
    while i < n:
        c = src[i]
        c2 = src[i:i+2]
        if blk > 0:
            if c2 == "/-":
                blk += 1; i += 2
            elif c2 == "-/":
                blk -= 1; i += 2
                if blk == 0:
                    out.append(" ")
            else:
                if c == "\n": out.append("\n")
                i += 1
        elif in_str:
            out.append(c)
            if c == "\\" and i + 1 < n:
                out.append(src[i+1]); i += 2
            elif c == '"':
                in_str = False; i += 1
            else:
                i += 1
        else:
            if c2 == "/-":
                blk += 1; i += 2
            elif c2 == "--":
                while i < n and src[i] != "\n":
                    i += 1
            elif c == "r" and (i == 0 or not (src[i-1].isalnum() or src[i-1] in "_?!'")):
                mr = lean_raw_str_start.match(src, i)
                if mr:
                    close_delim = '"' + mr.group(1)
                    end_idx = src.find(close_delim, mr.end())
                    if end_idx == -1:
                        out.append(src[i:])
                        break
                    end_pos = end_idx + len(close_delim)
                    out.append(src[i:end_pos])
                    i = end_pos
                else:
                    out.append(c); i += 1
            elif c == "'" and (i == 0 or not (src[i-1].isalnum() or src[i-1] in "_?!'")):
                mc = lean_char_lit.match(src, i)
                if mc:
                    out.append(mc.group(0)); i = mc.end()
                else:
                    out.append(c); i += 1
            elif c == '"':
                in_str = True; out.append(c); i += 1
            else:
                out.append(c); i += 1
    return "".join(out)

attr_prefix = r'(?:@\[(?:[^\]"]|"(?:\\.|[^"\\])*")*\]\s*)*'
pat_mod_only = re.compile(rf"^{attr_prefix}((?:(?:private|protected|local|scoped|noncomputable)\s*)+)$")
pat_thm_full = re.compile(
    rf"^{attr_prefix}((?:(?:private|protected|local|scoped|noncomputable)\s+)*)(theorem|lemma)\s+([A-Za-z0-9_.']+)"
)
pat_thm_head = re.compile(
    rf"^{attr_prefix}((?:(?:private|protected|local|scoped|noncomputable)\s+)*)(theorem|lemma)\s*$"
)

def extract_public_theorems(path: str):
    with open(path, "r", encoding="utf-8") as f:
        s = strip_lean_comments(f.read())
    block_stack = []
    ns_stack = []
    thms = []
    pending_thm_mods = None
    pending_mods = []
    for line in s.splitlines():
        st = line.strip()
        if not st:
            continue
        if pending_thm_mods is not None:
            m_name = re.match(r"^([A-Za-z0-9_.']+)", st)
            if m_name:
                name = m_name.group(1)
                if "private" not in pending_thm_mods:
                    full = ".".join(ns_stack + [name]) if ns_stack else name
                    thms.append(full)
            pending_thm_mods = None
            pending_mods = []
            continue
        m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.]+)", st)
        if m_ns:
            pending_mods = []
            parts = m_ns.group(1).split(".")
            block_stack.append(("ns", parts))
            ns_stack.extend(parts)
            continue
        m_sec = re.match(r"^(?:noncomputable\s+)?section(?:\s+([A-Za-z0-9_.]+))?\b", st)
        if m_sec and not re.search(r"\bin\b", st):
            pending_mods = []
            block_stack.append(("sec", m_sec.group(1) or ""))
            continue
        m_end = re.match(r"^end(?:\s+([A-Za-z0-9_.]+))?\b", st)
        if m_end:
            pending_mods = []
            if block_stack:
                kind, val = block_stack.pop()
                if kind == "ns":
                    for _ in val:
                        if ns_stack:
                            ns_stack.pop()
            continue
        decl_st = re.sub(
            r"^(?:(?:open|set_option|variable|universe|section|include|omit)\b.*?\bin\s+)+",
            "",
            st,
        )
        m_thm = pat_thm_full.match(decl_st)
        if m_thm:
            mods = pending_mods + m_thm.group(1).split()
            pending_mods = []
            name = m_thm.group(3)
            if "private" not in mods:
                full = ".".join(ns_stack + [name]) if ns_stack else name
                thms.append(full)
            continue
        m_head = pat_thm_head.match(decl_st)
        if m_head:
            pending_thm_mods = pending_mods + m_head.group(1).split()
            pending_mods = []
            continue
        m_mod = pat_mod_only.match(decl_st)
        if m_mod:
            pending_mods.extend(m_mod.group(1).split())
        else:
            pending_mods = []
    return thms

axioms_audit_path = os.path.normpath(os.path.join(lean_dir, "FlacLean", "AxiomsAudit.lean"))
root_file = os.path.join(lean_dir, "FlacLean.lean")
flac_dir = os.path.join(lean_dir, "FlacLean")
sub_files = sorted(glob.glob(os.path.join(flac_dir, "**", "*.lean"), recursive=True))
scan_files = [root_file] + sub_files

# Ensure EVERY .lean module under FlacLean/ is actually compiled & loaded in FlacLean's kernel env
expected_modules = {"FlacLean"}
for path in sub_files:
    rel_mod = os.path.relpath(path, flac_dir).replace(os.sep, "/")
    expected_modules.add("FlacLean." + rel_mod[:-5].replace("/", "."))

unloaded_mods = sorted(expected_modules - kernel_modules)
if unloaded_mods:
    print("FAIL: .lean module(s) on disk not imported into FlacLean kernel environment:", file=sys.stderr)
    for um in unloaded_mods:
        print("  " + um, file=sys.stderr)
    sys.exit(1)

public_by_mod = {}
source_public = set()
for path in scan_files:
    if os.path.normpath(path) == axioms_audit_path:
        continue
    ts = extract_public_theorems(path)
    if os.path.normpath(path) == os.path.normpath(root_file):
        if ts:
            public_by_mod["FlacLean.lean"] = ts
    else:
        rel_mod = os.path.relpath(path, flac_dir).replace(os.sep, "/")
        public_by_mod[rel_mod] = ts
    source_public.update(ts)

# Authoritative completeness: 100% of kernel-discovered AND source-discovered public theorems
# MUST be present in AxiomsAudit.lean's live #print axioms output
missing_kernel = sorted(kernel_public - set(audited.keys()))
if missing_kernel:
    print(f"FAIL: {len(missing_kernel)} kernel-discovered public theorem(s) missing from AxiomsAudit.lean:", file=sys.stderr)
    for m in missing_kernel:
        print("  " + m, file=sys.stderr)
    sys.exit(1)

missing_source = sorted(source_public - set(audited.keys()))
if missing_source:
    print(f"FAIL: {len(missing_source)} source-discovered public theorem(s) missing from AxiomsAudit.lean:", file=sys.stderr)
    for m in missing_source:
        print("  " + m, file=sys.stderr)
    sys.exit(1)

extra = sorted(set(audited.keys()) - kernel_public)
if extra:
    print(f"FAIL: {len(extra)} unexpected theorem(s) in AxiomsAudit.lean not matching kernel public declarations:", file=sys.stderr)
    for e in extra:
        print("  " + e, file=sys.stderr)
    sys.exit(1)

if source_public != kernel_public:
    only_k = sorted(kernel_public - source_public)
    only_s = sorted(source_public - kernel_public)
    print("FAIL: mismatch between kernel-reflected and source-extracted public theorem sets:", file=sys.stderr)
    if only_k:
        print(f"  kernel-only ({len(only_k)}): {only_k[:10]}", file=sys.stderr)
    if only_s:
        print(f"  source-only ({len(only_s)}): {only_s[:10]}", file=sys.stderr)
    sys.exit(1)

# Enforce non-trivial module minimums
for mod, min_cnt in [("CodecAlgebra.lean", 53), ("HexConstants.lean", 50), ("FpDspBounds.lean", 50)]:
    cnt = len(public_by_mod.get(mod, []))
    if cnt < min_cnt:
        sys.exit(f"FAIL: {mod} has {cnt} public theorems (expected >= {min_cnt})")

summary = ", ".join(f"{k[:-5]}={len(v)}" for k, v in sorted(public_by_mod.items()))
print(f"  OK axioms audit: {len(audited)}/{len(kernel_public)} public theorems verified ({summary}), 0 forbidden axioms, 0 missing")
print(
    f"  OK kernel reflection: {kernel_summary['decls']} decls, {kernel_summary['thms']} thms, "
    f"{len(kernel_public)}/{len(audited)} public theorems matched, "
    f"{kernel_summary['axiom_decls']} axiomInfo, {kernel_summary['opaque_decls']} opaqueInfo, "
    f"{kernel_summary['bad_axioms']} bad axioms, {kernel_summary['unsafe_defs']} unsafe/partial defs, "
    f"{kernel_summary['extern_decls']} extern, {kernel_summary['impl_by_decls']} implemented_by"
)
PY

T1=$(now_ms)
echo "  Step 2 elapsed: $(fmt_secs $((T1 - T0)))"

# ----------------------------------------------------------------------------
# Step 3: Automated 3-Way Hex Constant Sync (JSON <-> Upstream C <-> Lean)
# ----------------------------------------------------------------------------
T0=$(now_ms)
echo ""
echo "[Step 3] 3-Way Hex Constant Sync (JSON <-> Upstream C <-> FlacLean/HexConstants.lean)..."

python3 - "$REPO_ROOT" <<'PY'
import json
import os
import re
import struct
import sys

repo = sys.argv[1]
json_path = os.path.join(repo, "proofs", "VERIFIED_HEX_CONSTANTS.json")
lean_path = os.path.join(repo, "proofs", "lean", "FlacLean", "HexConstants.lean")
win_c_path = os.path.join(repo, "src", "libFLAC", "window.c")
rg_c_path = os.path.join(repo, "src", "share", "replaygain_analysis", "replaygain_analysis.c")

with open(json_path, "r", encoding="utf-8") as f:
    doc = json.load(f)

# 1. Validate canonical schema
assert doc.get("schema_version") == "1.0", "bad schema_version"
assert doc.get("source_lean_module") == "FlacLean.HexConstants", "bad source_lean_module"

re_f64 = re.compile(r"^0x[0-9a-f]{16}$")
re_f32 = re.compile(r"^0x[0-9a-f]{8}$")

def rne_f64(dec_str: str) -> str:
    bits = struct.unpack(">Q", struct.pack(">d", float(dec_str)))[0]
    return f"0x{bits:016x}"

def rne_f32(dec_str: str) -> str:
    bits = struct.unpack(">I", struct.pack(">f", float(dec_str)))[0]
    return f"0x{bits:08x}"

# 2. Parse upstream C window.c
with open(win_c_path, "r", encoding="utf-8") as f:
    win_c = f.read()

win_specs = [
    ("bartlett_hann", "FLAC__window_bartlett_hann", ["a0", "a1", "center", "a2"]),
    ("blackman", "FLAC__window_blackman", ["a0", "a1", "a2"]),
    ("blackman_harris_4term_92db", "FLAC__window_blackman_harris_4term_92db_sidelobe", ["a0", "a1", "a2", "a3"]),
    ("flattop", "FLAC__window_flattop", ["a0", "a1", "a2", "a3", "a4"]),
    ("hamming", "FLAC__window_hamming", ["a0", "a1"]),
    ("hann", "FLAC__window_hann", ["a0", "a1"]),
    ("kaiser_bessel", "FLAC__window_kaiser_bessel", ["a0", "a1", "a2", "a3"]),
    ("nuttall", "FLAC__window_nuttall", ["a0", "a1", "a2", "a3"]),
]

c_windows = {}
for wname, cfunc, coeff_order in win_specs:
    m = re.search(rf"void\s+{re.escape(cfunc)}\s*\([^)]*\)\s*\{{(.*?)\n\}}", win_c, re.S)
    assert m, f"missing {cfunc} in window.c"
    stmt = re.search(r"window\[n\]\s*=\s*\(FLAC__real\)\((.*)\);", m.group(1))
    assert stmt, f"missing window[n] formula in {cfunc}"
    expr = re.sub(r"cosf\([^)]*(?:\([^)]*\)[^)]*)*\)", "cosf()", stmt.group(1))
    lits = re.findall(r"(\d+\.\d+)f", expr)
    assert len(lits) == len(coeff_order), f"coeff count mismatch for {wname}"
    raw_map = dict(zip(coeff_order, lits))
    ordered_keys = [k for k in ["a0", "a1", "a2", "a3", "a4", "center"] if k in raw_map]
    c_windows[wname] = {k: raw_map[k] for k in ordered_keys}

# Cross-check JSON windows vs upstream C & RNE
j_windows = doc.get("windows", {})
assert set(j_windows.keys()) == set(c_windows.keys()), "window key set mismatch"

expected_win_f64 = []
expected_win_f32 = []
for wname in sorted(c_windows.keys()):
    assert set(j_windows[wname].keys()) == set(c_windows[wname].keys()), f"coeff keys mismatch for {wname}"
    for cname, dec in c_windows[wname].items():
        entry = j_windows[wname][cname]
        assert entry["decimal"] == dec, f"decimal mismatch for {wname}.{cname}"
        assert re_f64.match(entry["f64_bits"]), f"bad f64_bits format for {wname}.{cname}"
        assert re_f32.match(entry["f32_bits"]), f"bad f32_bits format for {wname}.{cname}"
        assert entry["f64_bits"] == rne_f64(dec), f"f64 RNE mismatch for {wname}.{cname}"
        assert entry["f32_bits"] == rne_f32(dec), f"f32 RNE mismatch for {wname}.{cname}"
        expected_win_f64.append((f"{wname}.{cname}", entry["f64_bits"]))
        expected_win_f32.append((f"{wname}.{cname}", entry["f32_bits"]))

# 3. Parse upstream C replaygain_analysis.c
with open(rg_c_path, "r", encoding="utf-8") as f:
    rg_c = f.read()

ref_loud_c = re.search(r"ReplayGainReferenceLoudness\s*=\s*([0-9.]+)\s*;", rg_c).group(1)
pink_ref_c = re.search(r"#define\s+PINK_REF\s+([0-9.]+)", rg_c).group(1)

j_rg = doc.get("replaygain", {})
for jkey, cval in [("reference_loudness_db", ref_loud_c), ("pink_ref", pink_ref_c)]:
    ent = j_rg[jkey]
    assert ent["decimal"] == cval, f"decimal mismatch for replaygain.{jkey}"
    assert re_f64.match(ent["f64_bits"]) and ent["f64_bits"] == rne_f64(cval), f"f64 mismatch for {jkey}"
    assert re_f32.match(ent["f32_bits"]) and ent["f32_bits"] == rne_f32(cval), f"f32 mismatch for {jkey}"

expected_rg_scalars_f64 = [
    ("reference_loudness_db", j_rg["reference_loudness_db"]["f64_bits"]),
    ("pink_ref", j_rg["pink_ref"]["f64_bits"]),
]
expected_rg_scalars_f32 = [
    ("reference_loudness_db", j_rg["reference_loudness_db"]["f32_bits"]),
    ("pink_ref", j_rg["pink_ref"]["f32_bits"]),
]

arr_body = re.search(
    r"static\s+const\s+struct\s+ReplayGainFilter\s+ReplayGainFilters\[\]\s*=\s*\{(.*?)\n\};",
    rg_c, re.S
).group(1)
arr_body = re.sub(r"/\*.*?\*/", "", arr_body, flags=re.S)
entry_pat = re.compile(
    r"\{\s*(\d+)\s*,\s*(\d+)\s*,\s*\{([^}]*)\}\s*,\s*\{([^}]*)\}\s*,\s*\{([^}]*)\}\s*,\s*\{([^}]*)\}\s*,?\s*\}",
    re.S
)
c_rates = {}
for m in entry_pat.finditer(arr_body):
    sr = str(int(m.group(1)))
    # Upstream C struct order: BYule, AYule, BButter, AButter
    c_rates[sr] = {
        "yule_b": [rne_f64(x.strip()) for x in m.group(3).split(",") if x.strip()],
        "yule_a": [rne_f64(x.strip()) for x in m.group(4).split(",") if x.strip()],
        "butter_b": [rne_f64(x.strip()) for x in m.group(5).split(",") if x.strip()],
        "butter_a": [rne_f64(x.strip()) for x in m.group(6).split(",") if x.strip()],
    }

expected_rates = ["8000", "11025", "12000", "16000", "18900", "22050", "24000",
                  "28000", "32000", "36000", "37800", "44100", "48000"]
j_rates = j_rg.get("sample_rates", {})
assert sorted(c_rates.keys(), key=int) == expected_rates, "unexpected C sample rates"
assert sorted(j_rates.keys(), key=int) == expected_rates, "JSON sample rates mismatch"

for sr in expected_rates:
    for field, exp_len in [("yule_a", 11), ("yule_b", 11), ("butter_a", 3), ("butter_b", 3)]:
        arr = j_rates[sr][field]
        assert len(arr) == exp_len, f"{sr}.{field} len {len(arr)} != {exp_len}"
        for hx in arr:
            assert re_f64.match(hx), f"bad hex format {sr}.{field}: {hx}"
        assert arr == c_rates[sr][field], f"JSON vs upstream C mismatch at {sr}.{field}"
    assert j_rates[sr]["yule_a"][0] == "0x3ff0000000000000", f"{sr}.yule_a[0] != 1.0"
    assert j_rates[sr]["butter_a"][0] == "0x3ff0000000000000", f"{sr}.butter_a[0] != 1.0"

# 4. Parse comment-stripped FlacLean/HexConstants.lean and enforce 1-to-1 positional sync
lean_raw_str_start = re.compile(r'r(#*)"')
lean_char_lit = re.compile(r"'(?:\\(?:u[0-9a-fA-F]{4}|x[0-9a-fA-F]{2}|.)|[^'\\\n])'")

def strip_lean_comments(src: str) -> str:
    out = []
    i, n = 0, len(src)
    blk = 0
    in_str = False
    while i < n:
        c = src[i]
        c2 = src[i:i+2]
        if blk > 0:
            if c2 == "/-": blk += 1; i += 2
            elif c2 == "-/":
                blk -= 1; i += 2
                if blk == 0: out.append(" ")
            else:
                if c == "\n": out.append("\n")
                i += 1
        elif in_str:
            out.append(c)
            if c == "\\" and i + 1 < n: out.append(src[i+1]); i += 2
            elif c == '"': in_str = False; i += 1
            else: i += 1
        else:
            if c2 == "/-": blk += 1; i += 2
            elif c2 == "--":
                while i < n and src[i] != "\n": i += 1
            elif c == "r" and (i == 0 or not (src[i-1].isalnum() or src[i-1] in "_?!'")):
                mr = lean_raw_str_start.match(src, i)
                if mr:
                    close_delim = '"' + mr.group(1)
                    end_idx = src.find(close_delim, mr.end())
                    if end_idx == -1:
                        out.append(src[i:])
                        break
                    end_pos = end_idx + len(close_delim)
                    out.append(src[i:end_pos])
                    i = end_pos
                else:
                    out.append(c); i += 1
            elif c == "'" and (i == 0 or not (src[i-1].isalnum() or src[i-1] in "_?!'")):
                mc = lean_char_lit.match(src, i)
                if mc:
                    out.append(mc.group(0)); i = mc.end()
                else:
                    out.append(c); i += 1
            elif c == '"': in_str = True; out.append(c); i += 1
            else: out.append(c); i += 1
    return "".join(out)

with open(lean_path, "r", encoding="utf-8") as f:
    lean_src = strip_lean_comments(f.read())

def extract_named_list_body(name: str) -> str:
    m = re.search(rf"def\s+{re.escape(name)}\s*:[^\n]*:=\s*\[(.*?)\n\]", lean_src, re.S)
    assert m, f"could not locate def {name} in HexConstants.lean"
    return m.group(1)

pair_pat = re.compile(r'\("([^"]+)",\s*⟨(?:true|false),\s*\d+,\s*\d+,\s*(0x[0-9a-f]+),')
entry_hex_pat = re.compile(r'⟨(?:true|false),\s*\d+,\s*\d+,\s*(0x[0-9a-f]+),')

lean_win_f64 = pair_pat.findall(extract_named_list_body("windowEntriesF64"))
lean_win_f32 = pair_pat.findall(extract_named_list_body("windowEntriesF32"))
lean_rg_sc_f64 = pair_pat.findall(extract_named_list_body("replayGainScalarsF64"))
lean_rg_sc_f32 = pair_pat.findall(extract_named_list_body("replayGainScalarsF32"))

assert lean_win_f64 == expected_win_f64, "windowEntriesF64 mismatch between JSON and Lean!"
assert lean_win_f32 == expected_win_f32, "windowEntriesF32 mismatch between JSON and Lean!"
assert lean_rg_sc_f64 == expected_rg_scalars_f64, "replayGainScalarsF64 mismatch between JSON and Lean!"
assert lean_rg_sc_f32 == expected_rg_scalars_f32, "replayGainScalarsF32 mismatch between JSON and Lean!"

rg_checked = 0
for sr in expected_rates:
    for field in ("yule_a", "yule_b", "butter_a", "butter_b"):
        def_name = f"rg_{sr}_{field}"
        lean_hexes = entry_hex_pat.findall(extract_named_list_body(def_name))
        assert lean_hexes == j_rates[sr][field], f"Lean vs JSON mismatch at {def_name}!"
        rg_checked += len(lean_hexes)

total_synced = len(lean_win_f64) + len(lean_win_f32) + len(lean_rg_sc_f64) + len(lean_rg_sc_f32) + rg_checked
assert total_synced == 424, f"expected 424 synced constants, got {total_synced}"
assert doc["summary"]["total_verified_constants"] == 424

print(f"  OK 3-way hex sync: {total_synced}/424 constants bit-identical across upstream C, VERIFIED_HEX_CONSTANTS.json, and FlacLean/HexConstants.lean (28x2 windows + 2x2 RG scalars + 13x28 RG filters)")
PY

T1=$(now_ms)
echo "  Step 3 elapsed: $(fmt_secs $((T1 - T0)))"

# ----------------------------------------------------------------------------
# Step 4: Automated Rust-vs-Lean Hex Constant Sync (`flac-encoder` & `flac-share`)
# ----------------------------------------------------------------------------
T0=$(now_ms)
echo ""
echo "[Step 4] Rust-vs-Lean Hex Constant Sync (rust/flac-encoder/src & rust/flac-share/src)..."

python3 - "$REPO_ROOT" <<'PY'
import glob
import json
import os
import re
import sys

repo = sys.argv[1]
json_path = os.path.join(repo, "proofs", "VERIFIED_HEX_CONSTANTS.json")

with open(json_path, "r", encoding="utf-8") as f:
    doc = json.load(f)

verified_f64 = set()
verified_f32 = set()

for wname, coeffs in doc["windows"].items():
    for cname, ent in coeffs.items():
        verified_f64.add(ent["f64_bits"].lower())
        verified_f32.add(ent["f32_bits"].lower())

for key in ("reference_loudness_db", "pink_ref"):
    verified_f64.add(doc["replaygain"][key]["f64_bits"].lower())
    verified_f32.add(doc["replaygain"][key]["f32_bits"].lower())

for sr, tbl in doc["replaygain"]["sample_rates"].items():
    for field in ("yule_a", "yule_b", "butter_a", "butter_b"):
        for hx in tbl[field]:
            verified_f64.add(hx.lower())

rust_raw_str_start = re.compile(r'(?:[bc])?r(#*)"')
rust_char_lit = re.compile(r"(?:b)?'(?:\\(?:u\{[0-9a-fA-F_]+\}|x[0-9a-fA-F]{2}|.)|[^'\\\n])'")

def strip_rust_comments(src: str) -> str:
    out = []
    i, n = 0, len(src)
    blk = 0
    in_str = False
    while i < n:
        c = src[i]
        c2 = src[i:i+2]
        if blk > 0:
            if c2 == "/*": blk += 1; i += 2
            elif c2 == "*/":
                blk -= 1; i += 2
                if blk == 0: out.append(" ")
            else:
                if c == "\n": out.append("\n")
                i += 1
        elif in_str:
            out.append(c)
            if c == "\\" and i + 1 < n: out.append(src[i+1]); i += 2
            elif c == '"': in_str = False; i += 1
            else: i += 1
        else:
            if c2 == "/*": blk += 1; i += 2
            elif c2 == "//":
                while i < n and src[i] != "\n": i += 1
            elif c in ("r", "b", "c") and (i == 0 or not (src[i-1].isalnum() or src[i-1] == "_")):
                mr = rust_raw_str_start.match(src, i)
                if mr:
                    close_delim = '"' + mr.group(1)
                    end_idx = src.find(close_delim, mr.end())
                    if end_idx == -1:
                        out.append(src[i:])
                        break
                    end_pos = end_idx + len(close_delim)
                    out.append(src[i:end_pos])
                    i = end_pos
                    continue
                if c == "b":
                    mc = rust_char_lit.match(src, i)
                    if mc:
                        out.append(mc.group(0))
                        i = mc.end()
                        continue
                out.append(c); i += 1
            elif c == "'":
                mc = rust_char_lit.match(src, i)
                if mc:
                    out.append(mc.group(0))
                    i = mc.end()
                else:
                    out.append(c); i += 1
            elif c == '"': in_str = True; out.append(c); i += 1
            else: out.append(c); i += 1
    return "".join(out)

scan_roots = [
    os.path.join(repo, "rust", "flac-encoder", "src"),
    os.path.join(repo, "rust", "flac-share", "src"),
]

pat_f64 = re.compile(r"\bf64\s*::\s*from_bits\s*\(\s*0x([0-9a-fA-F_]+)(?:_?u64)?(?:\s+as\s+u64)?\s*,?\s*\)")
pat_f32 = re.compile(r"\bf32\s*::\s*from_bits\s*\(\s*0x([0-9a-fA-F_]+)(?:_?u32)?(?:\s+as\s+u32)?\s*,?\s*\)")

found_f64 = 0
found_f32 = 0
mismatches = []

for root in scan_roots:
    if not os.path.isdir(root):
        continue
    for path in sorted(glob.glob(os.path.join(root, "**", "*.rs"), recursive=True)):
        rel = os.path.relpath(path, repo)
        rel_posix = rel.replace(os.sep, "/")
        with open(path, "r", encoding="utf-8") as f:
            stripped = strip_rust_comments(f.read())
        is_rg_synthesis = (
            rel_posix.startswith("rust/flac-share/src/")
            and "replaygain_synthesis" in os.path.basename(path).lower()
        )
        for m in pat_f64.finditer(stripped):
            lineno = stripped.count("\n", 0, m.start()) + 1
            raw_hex = m.group(1).replace("_", "").lower()
            norm = f"0x{int(raw_hex, 16):016x}"
            found_f64 += 1
            if norm not in verified_f64:
                mismatches.append(f"{rel}:{lineno}: unverified f64::from_bits({norm})")
        if not is_rg_synthesis:
            for m in pat_f32.finditer(stripped):
                lineno = stripped.count("\n", 0, m.start()) + 1
                raw_hex = m.group(1).replace("_", "").lower()
                norm = f"0x{int(raw_hex, 16):08x}"
                found_f32 += 1
                if norm not in verified_f32:
                    mismatches.append(f"{rel}:{lineno}: unverified f32::from_bits({norm})")

if mismatches:
    print("FAIL: Rust-vs-Lean hex constant mismatch(es) detected:", file=sys.stderr)
    for mm in mismatches:
        print("  " + mm, file=sys.stderr)
    sys.exit(1)

if found_f64 == 0 and found_f32 == 0:
    print("  SKIP (Rust crates not yet populated — 0 f32/f64::from_bits tables in rust/flac-encoder/src and rust/flac-share/src; M3/M4 pending)")
else:
    print(f"  OK Rust-vs-Lean hex sync: {found_f64} f64 + {found_f32} f32 Rust from_bits literals verified 100% bit-identical to VERIFIED_HEX_CONSTANTS.json")
PY

T1=$(now_ms)
echo "  Step 4 elapsed: $(fmt_secs $((T1 - T0)))"

GATE_T1=$(now_ms)
echo ""
echo "========================================================================"
echo " TIER-2 LEAN GATE: PASS (total elapsed: $(fmt_secs $((GATE_T1 - GATE_T0))))"
echo "========================================================================"

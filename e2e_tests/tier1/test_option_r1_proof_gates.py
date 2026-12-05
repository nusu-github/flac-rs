"""Tier 1: Option R1 Formal Proof, TCB Confinement & Pure-Rust Contract Gates
(F01, F02, F18, F38, F40).

Every test in this module is strictly enforced in `--mode rust` and cleanly
records `SKIP` in `--mode c-oracle` (since the upstream C oracle does not have
the Rust workspace or formal proof gates).
"""

from __future__ import annotations

import re
import tomllib
from pathlib import Path

from lib import SkipTest, TestContext, assert_cmd_ok, run_cmd, test_case

ALLOWED_TCB_REL_PATHS = frozenset(
    {
        "rust/flac-core/src/simd_i32.rs",
        "rust/flac-core/src/simd_f32.rs",
        "rust/flac-core/src/ffi.rs",
    }
)

DOWNSTREAM_FORBID_UNSAFE_CRATES = (
    "flac-ogg",
    "flac-decoder",
    "flac-encoder",
    "flac-metadata-io",
    "flac-share",
    "flac-cli",
    "metaflac-cli",
)

FORBIDDEN_C_CRATES = frozenset(
    {
        "cc",
        "cmake",
        "pkg-config",
        "bindgen",
        "flac-sys",
        "libflac-sys",
        "ogg-sys",
        "libogg-sys",
        "libflac",
        "libogg",
    }
)

FORBIDDEN_C_CRATE_RE = re.compile(r"(?i)(flac|ogg).*sys")
STANDARD_LEAN_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})


def _skip_if_c_oracle(ctx: TestContext) -> None:
    if ctx.is_c_oracle_mode:
        raise SkipTest("Rust-only Option R1 proof gate (skipped in c-oracle mode)")


def _strip_rust_comments_and_strings(src: str) -> str:
    """Strip Rust // comments, nested /* */ comments, regular and raw string literals,
    preserving line breaks so reported line numbers remain accurate."""
    out: list[str] = []
    i = 0
    n = len(src)
    while i < n:
        ch = src[i]
        # Line comment //
        if ch == "/" and i + 1 < n and src[i + 1] == "/":
            i += 2
            while i < n and src[i] != "\n":
                i += 1
            continue
        # Nested block comment /* ... */
        if ch == "/" and i + 1 < n and src[i + 1] == "*":
            depth = 1
            i += 2
            while i < n and depth > 0:
                if src[i] == "/" and i + 1 < n and src[i + 1] == "*":
                    depth += 1
                    i += 2
                elif src[i] == "*" and i + 1 < n and src[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    if src[i] == "\n":
                        out.append("\n")
                    i += 1
            out.append(" ")
            continue
        # Raw string literal r#*"..."#* or br#*"..."#* or cr#*"..."#*
        if (ch == "r" or (ch in ("b", "c") and i + 1 < n and src[i + 1] == "r")) and (
            i == 0 or not (src[i - 1].isalnum() or src[i - 1] == "_")
        ):
            j = i + (2 if ch in ("b", "c") else 1)
            hashes = 0
            while j < n and src[j] == "#":
                hashes += 1
                j += 1
            if j < n and src[j] == '"':
                j += 1
                closing = '"' + ("#" * hashes)
                while j < n:
                    if src.startswith(closing, j):
                        j += len(closing)
                        break
                    if src[j] == "\n":
                        out.append("\n")
                    j += 1
                out.append(" ")
                i = j
                continue
        # Character literal ('x', '\"', '\'', '\u{...}') — distinct from lifetimes ('a)
        if ch == "'":
            if i + 3 < n and src[i + 1] == "\\":
                end_q = src.find("'", i + 3, min(n, i + 16))
                if end_q != -1 and "\n" not in src[i:end_q]:
                    out.append(" ")
                    i = end_q + 1
                    continue
            elif i + 2 < n and src[i + 1] not in ("'", "\n") and src[i + 2] == "'":
                out.append(" ")
                i += 3
                continue
        # Regular string literal "..." (also handles b"..." / c"...")
        if ch == '"':
            i += 1
            while i < n:
                if src[i] == "\\" and i + 1 < n:
                    if src[i + 1] == "\n":
                        out.append("\n")
                    i += 2
                    continue
                if src[i] == '"':
                    i += 1
                    break
                if src[i] == "\n":
                    out.append("\n")
                i += 1
            out.append(" ")
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def _strip_lean_comments_and_strings(src: str) -> str:
    """Strip Lean 4 -- line comments, nested /- ... -/ block comments, and "..." strings."""
    out: list[str] = []
    i = 0
    n = len(src)
    while i < n:
        ch = src[i]
        # Line comment --
        if ch == "-" and i + 1 < n and src[i + 1] == "-":
            i += 2
            while i < n and src[i] != "\n":
                i += 1
            continue
        # Nested block comment /- ... -/
        if ch == "/" and i + 1 < n and src[i + 1] == "-":
            depth = 1
            i += 2
            while i < n and depth > 0:
                if src[i] == "/" and i + 1 < n and src[i + 1] == "-":
                    depth += 1
                    i += 2
                elif src[i] == "-" and i + 1 < n and src[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    if src[i] == "\n":
                        out.append("\n")
                    i += 1
            out.append(" ")
            continue
        # Character literal ('x', '\"', '\'') — avoid Lean prime identifiers (x', h'')
        if ch == "'" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in ("_", "'"))):
            if i + 3 < n and src[i + 1] == "\\":
                end_q = src.find("'", i + 3, min(n, i + 16))
                if end_q != -1 and "\n" not in src[i:end_q]:
                    out.append(" ")
                    i = end_q + 1
                    continue
            elif i + 2 < n and src[i + 1] not in ("'", "\n") and src[i + 2] == "'":
                out.append(" ")
                i += 3
                continue
        # String literal "..."
        if ch == '"':
            i += 1
            while i < n:
                if src[i] == "\\" and i + 1 < n:
                    if src[i + 1] == "\n":
                        out.append("\n")
                    i += 2
                    continue
                if src[i] == '"':
                    i += 1
                    break
                if src[i] == "\n":
                    out.append("\n")
                i += 1
            out.append(" ")
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def _strip_gappa_comments(src: str) -> str:
    """Strip Gappa # line comments."""
    lines = []
    for line in src.splitlines(keepends=True):
        idx = line.find("#")
        if idx >= 0:
            lines.append(line[:idx] + ("\n" if line.endswith("\n") else ""))
        else:
            lines.append(line)
    return "".join(lines)


def _iter_files_excluding(root: Path, suffix: str, excluded_dir_names: frozenset[str]) -> list[Path]:
    if not root.is_dir():
        return []
    matched: list[Path] = []
    for path in sorted(root.rglob(f"*{suffix}")):
        if not path.is_file():
            continue
        rel_parts = path.relative_to(root).parts[:-1]
        if any(part in excluded_dir_names for part in rel_parts):
            continue
        matched.append(path)
    return matched


@test_case(tier=1, feature="F01", name="static_zero_escape_audit")
def test_static_zero_escape_audit(ctx: TestContext) -> None:
    _skip_if_c_oracle(ctx)

    rust_root = ctx.repo_root / "rust"
    proofs_root = ctx.repo_root / "proofs"

    rs_files = _iter_files_excluding(rust_root, ".rs", frozenset({"target"}))
    assert len(rs_files) > 0, f"No .rs files found under {rust_root}"

    escape_rs_re = re.compile(r"\b(admit|assume|sorry)\b")
    fast_math_re = re.compile(r"\b(fadd_fast|fmul_fast|fsub_fast|fdiv_fast|frem_fast)\b")
    escape_lean_re = re.compile(r"\b(sorry|admit|assume|sorryAx)\b")

    violations: list[str] = []

    for rs_path in rs_files:
        stripped = _strip_rust_comments_and_strings(rs_path.read_text(encoding="utf-8", errors="replace"))
        rel = rs_path.relative_to(ctx.repo_root).as_posix()
        for lineno, line in enumerate(stripped.splitlines(), 1):
            m = escape_rs_re.search(line)
            if m:
                violations.append(f"{rel}:{lineno}: forbidden proof escape '{m.group(1)}'")
            mf = fast_math_re.search(line)
            if mf:
                violations.append(f"{rel}:{lineno}: forbidden fast-math intrinsic '{mf.group(1)}'")

    for lean_path in _iter_files_excluding(proofs_root, ".lean", frozenset({".lake"})):
        stripped = _strip_lean_comments_and_strings(lean_path.read_text(encoding="utf-8", errors="replace"))
        rel = lean_path.relative_to(ctx.repo_root).as_posix()
        for lineno, line in enumerate(stripped.splitlines(), 1):
            m = escape_lean_re.search(line)
            if m:
                violations.append(f"{rel}:{lineno}: forbidden Lean proof escape '{m.group(1)}'")

    for gappa_path in _iter_files_excluding(proofs_root, ".g", frozenset({".lake", "target"})):
        stripped = _strip_gappa_comments(gappa_path.read_text(encoding="utf-8", errors="replace"))
        rel = gappa_path.relative_to(ctx.repo_root).as_posix()
        for lineno, line in enumerate(stripped.splitlines(), 1):
            m = escape_rs_re.search(line)
            if m:
                violations.append(f"{rel}:{lineno}: forbidden Gappa escape '{m.group(1)}'")

    assert not violations, "Option R1 zero-escape / zero-fast-math audit failed:\n" + "\n".join(violations[:30])


@test_case(tier=1, feature="F02", name="static_tcb_confinement_audit")
def test_static_tcb_confinement_audit(ctx: TestContext) -> None:
    _skip_if_c_oracle(ctx)

    rust_root = ctx.repo_root / "rust"
    rs_files = _iter_files_excluding(rust_root, ".rs", frozenset({"target"}))
    assert len(rs_files) > 0, f"No .rs files found under {rust_root}"

    tcb_leak_re = re.compile(r"\b(external_body|unsafe)\b")
    violations: list[str] = []

    for rs_path in rs_files:
        rel = rs_path.relative_to(ctx.repo_root).as_posix()
        if rel in ALLOWED_TCB_REL_PATHS:
            continue
        stripped = _strip_rust_comments_and_strings(rs_path.read_text(encoding="utf-8", errors="replace"))
        for lineno, line in enumerate(stripped.splitlines(), 1):
            m = tcb_leak_re.search(line)
            if m:
                violations.append(f"{rel}:{lineno}: '{m.group(1)}' leaked outside frozen TCB allowlist")

    # Verify all 7 downstream crates explicitly declare #![forbid(unsafe_code)]
    forbid_re = re.compile(r"#!\[\s*forbid\s*\(\s*unsafe_code\s*\)\s*\]")
    for crate_name in DOWNSTREAM_FORBID_UNSAFE_CRATES:
        crate_src = rust_root / crate_name / "src"
        roots = [p for p in (crate_src / "lib.rs", crate_src / "main.rs") if p.is_file()]
        if not roots:
            violations.append(f"rust/{crate_name}/src: missing crate root (lib.rs/main.rs)")
            continue
        for root_rs in roots:
            stripped = _strip_rust_comments_and_strings(root_rs.read_text(encoding="utf-8", errors="replace"))
            if not forbid_re.search(stripped):
                rel = root_rs.relative_to(ctx.repo_root).as_posix()
                violations.append(f"{rel}: missing #![forbid(unsafe_code)]")

    assert not violations, "Option R1 TCB confinement audit failed:\n" + "\n".join(violations[:30])


@test_case(tier=1, feature="F01", name="pure_rust_zero_c_link_audit")
def test_pure_rust_zero_c_link_audit(ctx: TestContext) -> None:
    _skip_if_c_oracle(ctx)

    # 1. Cargo.toml audit (root workspace + all rust/*/Cargo.toml)
    manifests: list[Path] = []
    root_cargo = ctx.repo_root / "Cargo.toml"
    assert root_cargo.is_file(), f"Missing workspace Cargo.toml at {root_cargo}"
    manifests.append(root_cargo)
    crate_manifests = sorted((ctx.repo_root / "rust").glob("*/Cargo.toml"))
    assert len(crate_manifests) > 0, "Expected at least one rust/*/Cargo.toml"
    manifests.extend(crate_manifests)

    violations: list[str] = []

    def _check_dep_table(rel: str, section: str, table: object) -> None:
        if not isinstance(table, dict):
            return
        for dep_name, dep_val in table.items():
            candidates = [dep_name]
            if isinstance(dep_val, dict) and isinstance(dep_val.get("package"), str):
                candidates.append(dep_val["package"])
            for cand in candidates:
                lower = cand.lower()
                if lower in FORBIDDEN_C_CRATES or FORBIDDEN_C_CRATE_RE.search(lower):
                    suffix = f" (package='{cand}')" if cand != dep_name else ""
                    violations.append(
                        f"{rel} [{section}]: forbidden C/FFI build dependency '{dep_name}'{suffix}"
                    )
                    break

    for mf in manifests:
        rel = mf.relative_to(ctx.repo_root).as_posix()
        data = tomllib.loads(mf.read_text(encoding="utf-8"))
        for sec in ("dependencies", "dev-dependencies", "build-dependencies"):
            _check_dep_table(rel, sec, data.get(sec))
        ws = data.get("workspace")
        if isinstance(ws, dict):
            _check_dep_table(rel, "workspace.dependencies", ws.get("dependencies"))
        target_tbl = data.get("target")
        if isinstance(target_tbl, dict):
            for tgt_key, tgt_val in target_tbl.items():
                if isinstance(tgt_val, dict):
                    for sec in ("dependencies", "dev-dependencies", "build-dependencies"):
                        _check_dep_table(rel, f"target.{tgt_key}.{sec}", tgt_val.get(sec))

    # Inspect any rust/*/build.rs for C linking
    build_link_re = re.compile(r"rustc-link-lib[^\n]*(FLAC|ogg)|cc::Build|\bcmake\b", re.IGNORECASE)
    for build_rs in sorted((ctx.repo_root / "rust").glob("*/build.rs")):
        stripped = _strip_rust_comments_and_strings(build_rs.read_text(encoding="utf-8", errors="replace"))
        # Also inspect raw content since rustc-link-lib is inside a string literal!
        raw = build_rs.read_text(encoding="utf-8", errors="replace")
        if build_link_re.search(raw) or build_link_re.search(stripped):
            rel = build_rs.relative_to(ctx.repo_root).as_posix()
            violations.append(f"{rel}: forbidden C/FLAC/ogg linkage in build.rs")

    # 2. Target binary linkage & symbol audit (both flac and metaflac)
    c_lib_re = re.compile(r"(?i)lib(flac|ogg)")
    c_sym_re = re.compile(r"\b(FLAC__stream_|FLAC__metadata_|ogg_sync_|ogg_stream_|ogg_page_)")

    for bin_path in (ctx.target_flac, ctx.target_metaflac):
        if not bin_path.is_file():
            violations.append(f"{bin_path}: target binary does not exist or is not a regular file")
            continue
        with bin_path.open("rb") as fh:
            magic = fh.read(4)
        if magic != b"\x7fELF":
            violations.append(
                f"{bin_path}: target binary is not an ELF executable (magic={magic!r}; wrapper scripts are forbidden)"
            )
            continue

        ldd_res = run_cmd(["ldd", bin_path])
        if ldd_res.ok:
            if c_lib_re.search(ldd_res.stdout_text):
                violations.append(f"ldd {bin_path}: forbidden libFLAC/libogg linkage:\n{ldd_res.stdout_text}")

        readelf_res = run_cmd(["readelf", "-d", bin_path])
        if readelf_res.ok:
            for line in readelf_res.stdout_text.splitlines():
                if "(NEEDED)" in line and c_lib_re.search(line):
                    violations.append(f"readelf -d {bin_path}: forbidden NEEDED entry: {line.strip()}")

        if not (ldd_res.ok or readelf_res.ok):
            violations.append(
                f"{bin_path}: both 'ldd' (rc={ldd_res.returncode}) and 'readelf -d' "
                f"(rc={readelf_res.returncode}) failed; cannot verify zero C linkage"
            )

        for nm_args in (["nm", "-D", bin_path], ["nm", bin_path]):
            nm_res = run_cmd(nm_args)
            if nm_res.ok:
                m = c_sym_re.search(nm_res.stdout_text)
                if m:
                    violations.append(f"{' '.join(map(str, nm_args))}: found C symbol prefix '{m.group(1)}'")

    assert not violations, "Pure-Rust zero-C-link audit failed:\n" + "\n".join(violations[:30])


@test_case(tier=1, feature="F18", name="tier1_fast_pr_gate")
def test_tier1_fast_pr_gate(ctx: TestContext) -> None:
    _skip_if_c_oracle(ctx)

    gate_script = ctx.repo_root / "proofs" / "tier1_gate.sh"
    assert gate_script.is_file(), f"Missing Tier-1 gate script: {gate_script}"

    gappa_files = _iter_files_excluding(ctx.repo_root / "proofs" / "gappa", ".g", frozenset({".lake", "target"}))
    assert len(gappa_files) > 0, "Expected at least one Standalone Gappa proof file in proofs/gappa/*.g"

    res = run_cmd(["bash", gate_script], cwd=ctx.repo_root, timeout=300.0)
    assert_cmd_ok(res, "proofs/tier1_gate.sh")


@test_case(tier=1, feature="F38", name="tier2_deep_dsp_lean_gate")
def test_tier2_deep_dsp_lean_gate(ctx: TestContext) -> None:
    _skip_if_c_oracle(ctx)

    gate_script = ctx.repo_root / "proofs" / "tier2_lean_gate.sh"
    assert gate_script.is_file(), f"Missing Tier-2 Lean gate script: {gate_script}"

    lean_dir = ctx.repo_root / "proofs" / "lean"
    lean_files = _iter_files_excluding(lean_dir, ".lean", frozenset({".lake"}))
    assert len(lean_files) > 0, f"No .lean proof files found under {lean_dir}"

    print_axioms_re = re.compile(r"#print\s+axioms\b")
    has_print_axioms = False
    for lf in lean_files:
        stripped = _strip_lean_comments_and_strings(lf.read_text(encoding="utf-8", errors="replace"))
        if print_axioms_re.search(stripped):
            has_print_axioms = True
            break
    assert has_print_axioms, "No Lean proof file contains '#print axioms' audit checks"

    res = run_cmd(["bash", gate_script], cwd=ctx.repo_root, timeout=600.0)
    assert_cmd_ok(res, "proofs/tier2_lean_gate.sh")

    combined = res.stdout_text + "\n" + res.stderr_text
    assert "sorryAx" not in combined, f"Forbidden 'sorryAx' appeared in Tier-2 Lean gate output:\n{combined[-2000:]}"

    axiom_re = re.compile(r"depends on axioms:\s*\[([^\]]*)\]")
    zero_axiom_re = re.compile(r"does not depend on any axioms\b")
    matches = list(axiom_re.finditer(combined))
    zero_axiom_matches = list(zero_axiom_re.finditer(combined))
    assert len(matches) + len(zero_axiom_matches) > 0, (
        "Expected at least one '#print axioms' output line "
        "('depends on axioms: [...]' or 'does not depend on any axioms') "
        "from proofs/tier2_lean_gate.sh"
    )
    for m in matches:
        raw_list = m.group(1).strip()
        axioms = [tok.strip() for tok in raw_list.split(",") if tok.strip()]
        bad = [ax for ax in axioms if ax not in STANDARD_LEAN_AXIOMS]
        assert not bad, f"Non-standard Lean axioms detected: {bad} in '{m.group(0)}'"

"""Tier 4: Isolated sandbox wrapper executing all 6 upstream CLI reference test scripts
(`test_compression.sh`, `test_replaygain.sh`, `test_seeking.sh`, `test_metaflac.sh`,
`test_flac.sh`, `test_streams.sh`) with strict anti-bypass verification and zero repo mutation.

Pure Python 3.12 stdlib + `lib` only; strictly opaque-box CLI testing.
"""

from __future__ import annotations

import os
import re
import shutil
from pathlib import Path

from lib import (
    TestContext,
    assert_cmd_ok,
    run_cmd,
    test_case,
)


def _stage_upstream_sandbox(ctx: TestContext, tag: str) -> tuple[Path, Path, dict[str, str]]:
    """Create a completely isolated staging tree under ctx.tmp_dir.

    Returns (fake_srcdir, build_test_dir, env).
    Guarantees:
    - Zero files inside ctx.repo_root/test/ are ever modified or chmod'd.
    - Target flac/metaflac are symlinked into all 3 upstream PATH tiers, while
      oracle test_streams/test_seeking helpers are symlinked into their slots.
    - Never symlinks objs/ to the oracle build tree.
    """
    assert ctx.oracle_test_streams is not None and ctx.oracle_test_streams.is_file(), (
        "C oracle test_streams helper is required for upstream Tier 4 scripts"
    )
    assert ctx.oracle_test_seeking is not None and ctx.oracle_test_seeking.is_file(), (
        "C oracle test_seeking helper is required for upstream Tier 4 scripts"
    )

    stage = ctx.mktemp_dir(f"upstream_{tag}_")
    fake_srcdir = stage / "fake_srcdir"
    fake_test_dir = fake_srcdir / "test"
    fake_test_dir.mkdir(parents=True)

    repo_test_dir = ctx.repo_root / "test"
    # Copy flac-to-flac-metadata-test-files because test_flac.sh runs `chmod u+w` on it
    f2f_name = "flac-to-flac-metadata-test-files"
    shutil.copytree(repo_test_dir / f2f_name, fake_test_dir / f2f_name)

    # Symlink all other entries in repo/test read-only into fake_srcdir/test
    for entry in sorted(repo_test_dir.iterdir()):
        if entry.name == f2f_name:
            continue
        (fake_test_dir / entry.name).symlink_to(entry.resolve())

    build_dir = stage / "build"
    build_test_dir = build_dir / "test"
    (build_test_dir / "metaflac-test-files").mkdir(parents=True)
    (build_test_dir / "cuesheets").mkdir(parents=True)

    # Render common.sh from test/common.sh.in
    common_in = (repo_test_dir / "common.sh.in").read_text(encoding="utf-8")
    common_rendered = (
        common_in
        .replace("@EXEEXT@", "")
        .replace("@top_srcdir@", str(fake_srcdir))
        .replace("@top_builddir@", str(build_dir))
        .replace("@GIT_COMMIT_VERSION_HASH@", "yes")
    )
    (build_test_dir / "common.sh").write_text(common_rendered, encoding="utf-8")

    # Populate all 3 PATH tiers cleanly separating target CLI binaries from oracle helpers
    tool_map: dict[str, Path] = {
        "flac": ctx.target_flac.resolve(),
        "metaflac": ctx.target_metaflac.resolve(),
        "test_streams": ctx.oracle_test_streams.resolve(),
        "test_seeking": ctx.oracle_test_seeking.resolve(),
    }

    tier_dirs = [
        build_dir / "objs",
        build_dir / "objs" / "debug" / "bin",
    ]
    for d in tier_dirs:
        d.mkdir(parents=True, exist_ok=True)
        for name, real_bin in tool_map.items():
            (d / name).symlink_to(real_bin)

    for name, real_bin in tool_map.items():
        src_tool_dir = build_dir / "src" / name
        src_tool_dir.mkdir(parents=True, exist_ok=True)
        (src_tool_dir / name).symlink_to(real_bin)

    env = dict(os.environ)
    env.pop("CMAKE_CONFIG_TYPE", None)
    env.pop("WIN32BUSYBOX", None)
    env["FLAC__TEST_LEVEL"] = "1"
    env["FLAC__TEST_WITH_VALGRIND"] = "no"
    env["ECHO_N"] = "-n"
    env["ECHO_C"] = ""

    # Pre-flight anti-bypass check: verify common.sh + script PATH prepends resolve
    # `flac` and `metaflac` to ctx.target_flac / ctx.target_metaflac!
    preflight_sh = (
        ". ./common.sh\n"
        'PATH="$(pwd)/../src/flac:$PATH"\n'
        'PATH="$(pwd)/../src/metaflac:$PATH"\n'
        'PATH="$(pwd)/../src/test_streams:$PATH"\n'
        'PATH="$(pwd)/../src/test_seeking:$PATH"\n'
        'PATH="$(pwd)/../objs/$BUILD/bin:$PATH"\n'
        "command -v flac\n"
        "command -v metaflac\n"
        "command -v test_streams\n"
        "command -v test_seeking\n"
    )
    pre_res = run_cmd(["/bin/sh", "-c", preflight_sh], cwd=build_test_dir, env=env, timeout=30.0)
    assert_cmd_ok(pre_res, f"Pre-flight PATH check failed for {tag}")
    resolved_lines = [line.strip() for line in pre_res.stdout_text.splitlines() if line.strip()]
    assert len(resolved_lines) == 4, f"Unexpected pre-flight PATH output: {resolved_lines}"

    res_flac, res_metaflac, res_ts, res_tseek = [Path(p) for p in resolved_lines]
    assert res_flac.resolve() == ctx.target_flac.resolve(), (
        f"ANTI-BYPASS FAILURE: flac resolved to {res_flac} -> {res_flac.resolve()}, "
        f"expected target {ctx.target_flac.resolve()}"
    )
    assert res_metaflac.resolve() == ctx.target_metaflac.resolve(), (
        f"ANTI-BYPASS FAILURE: metaflac resolved to {res_metaflac} -> {res_metaflac.resolve()}, "
        f"expected target {ctx.target_metaflac.resolve()}"
    )
    assert res_ts.resolve() == ctx.oracle_test_streams.resolve(), (
        f"test_streams resolved to {res_ts.resolve()}, expected {ctx.oracle_test_streams.resolve()}"
    )
    assert res_tseek.resolve() == ctx.oracle_test_seeking.resolve(), (
        f"test_seeking resolved to {res_tseek.resolve()}, expected {ctx.oracle_test_seeking.resolve()}"
    )

    return fake_srcdir, build_test_dir, env


def _run_upstream_script(
    ctx: TestContext,
    script_name: str,
    tag: str,
    *,
    needs_streams: bool,
    timeout: float,
) -> str:
    """Stage sandbox, optionally run generate_streams.sh, then run upstream script."""
    fake_srcdir, build_test_dir, env = _stage_upstream_sandbox(ctx, tag)

    if needs_streams:
        gen_script = fake_srcdir / "test" / "generate_streams.sh"
        gen_res = run_cmd(["/bin/sh", "-e", str(gen_script)], cwd=build_test_dir, env=env, timeout=180.0)
        assert_cmd_ok(gen_res, f"generate_streams.sh failed before {script_name}")

    script_path = fake_srcdir / "test" / script_name
    res = run_cmd(["/bin/sh", "-e", str(script_path)], cwd=build_test_dir, env=env, timeout=timeout)
    assert_cmd_ok(res, f"Upstream {script_name} failed")
    return res.stdout_text


@test_case(tier=4, feature="F23", name="upstream_test_compression_sh")
def test_upstream_compression_sh(ctx: TestContext) -> None:
    """Run upstream test/test_compression.sh in isolated sandbox and verify reported binary path."""
    stdout_text = _run_upstream_script(
        ctx, "test_compression.sh", "compression", needs_streams=True, timeout=180.0
    )
    m = re.search(r"Using FLAC binary\s*:\s*(\S+)", stdout_text)
    assert m is not None, f"Could not find 'Using FLAC binary :' in test_compression.sh stdout:\n{stdout_text[:1000]}"
    reported_bin = Path(m.group(1))
    assert reported_bin.resolve() == ctx.target_flac.resolve(), (
        f"ANTI-BYPASS FAILURE in test_compression.sh: reported {reported_bin} -> {reported_bin.resolve()}, "
        f"expected target {ctx.target_flac.resolve()}"
    )
    for k in range(9):
        lm = re.search(rf"Compression level {k}, file size\s+(\d+)\s+bytes\.", stdout_text)
        assert lm is not None, (
            f"Missing 'Compression level {k}, file size <N> bytes.' in test_compression.sh stdout:\n{stdout_text[:1000]}"
        )
        size_bytes = int(lm.group(1))
        assert size_bytes > 0, f"Compression level {k} reported non-positive size: {size_bytes}"


@test_case(tier=4, feature="F28", name="upstream_test_replaygain_sh")
def test_upstream_replaygain_sh(ctx: TestContext) -> None:
    """Run upstream test/test_replaygain.sh in isolated sandbox (all 15 golden sample rates)."""
    _run_upstream_script(
        ctx, "test_replaygain.sh", "replaygain", needs_streams=True, timeout=180.0
    )


@test_case(tier=4, feature="F22", name="upstream_test_seeking_sh")
def test_upstream_seeking_sh(ctx: TestContext) -> None:
    """Run upstream test/test_seeking.sh in isolated sandbox (native, Ogg, chained, total_samples=0)."""
    _run_upstream_script(
        ctx, "test_seeking.sh", "seeking", needs_streams=True, timeout=180.0
    )


@test_case(tier=4, feature="F37", name="upstream_test_metaflac_sh")
def test_upstream_metaflac_sh(ctx: TestContext) -> None:
    """Run upstream test/test_metaflac.sh in isolated sandbox (case00..case67)."""
    _run_upstream_script(
        ctx, "test_metaflac.sh", "metaflac", needs_streams=False, timeout=180.0
    )


@test_case(tier=4, feature="F34", name="upstream_test_flac_sh")
def test_upstream_flac_sh(ctx: TestContext) -> None:
    """Run upstream test/test_flac.sh in isolated sandbox (full CLI suite incl. threads & UTF-8)."""
    _run_upstream_script(
        ctx, "test_flac.sh", "flac", needs_streams=True, timeout=360.0
    )


@test_case(tier=4, feature="F39", name="upstream_test_streams_sh")
def test_upstream_streams_sh(ctx: TestContext) -> None:
    """Run upstream test/test_streams.sh at FLAC__TEST_LEVEL=1 in isolated sandbox."""
    _run_upstream_script(
        ctx, "test_streams.sh", "streams", needs_streams=True, timeout=1200.0
    )

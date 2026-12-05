"""Opaque-box CLI subprocess wrapper and binary discovery for flac-rs E2E tests.

Pure Python 3.12 stdlib only; zero coupling to Rust internals or Cargo.
"""

from __future__ import annotations

import os
import subprocess
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Mapping, Optional, Sequence


@dataclass(frozen=True)
class CmdResult:
    """Captured result of a single CLI subprocess invocation."""

    returncode: int
    stdout: bytes
    stderr: bytes
    elapsed_s: float
    cmd: list[str]
    timed_out: bool = False

    @property
    def ok(self) -> bool:
        return not self.timed_out and self.returncode == 0

    @property
    def stdout_text(self) -> str:
        return self.stdout.decode("utf-8", errors="replace")

    @property
    def stderr_text(self) -> str:
        return self.stderr.decode("utf-8", errors="replace")


@dataclass(frozen=True)
class BinaryPaths:
    """Resolved executable paths for flac, metaflac, and optional C test helpers."""

    flac: Path
    metaflac: Path
    test_streams: Optional[Path] = None
    test_seeking: Optional[Path] = None


def _is_executable_file(path: Path) -> bool:
    return path.is_file() and os.access(path, os.X_OK)


def _find_tool(bin_dir: Path, tool_name: str) -> tuple[Optional[Path], list[Path]]:
    """Locate an executable under common build/install directory layouts.

    Layouts searched in order:
      1. <bin_dir>/<tool>
      2. <bin_dir>/objs/<tool>
      3. <bin_dir>/bin/<tool>
      4. <bin_dir>/src/<tool>/<tool>
      5. If bin_dir is named 'objs' or 'bin': <bin_dir.parent>/src/<tool>/<tool>
    """
    candidates: list[Path] = [
        bin_dir / tool_name,
        bin_dir / "objs" / tool_name,
        bin_dir / "bin" / tool_name,
        bin_dir / "src" / tool_name / tool_name,
    ]
    if bin_dir.name in ("objs", "bin"):
        candidates.append(bin_dir.parent / "src" / tool_name / tool_name)

    for candidate in candidates:
        if _is_executable_file(candidate):
            return candidate.absolute(), candidates
    return None, candidates


def discover_binaries(
    bin_dir: Path | str,
    *,
    require_helpers: bool = False,
) -> BinaryPaths:
    """Auto-detect flac, metaflac, and optional test_streams/test_seeking binaries.

    Raises FileNotFoundError with all searched candidate paths if required tools
    cannot be found or are not executable.
    """
    root = Path(os.path.abspath(Path(bin_dir).expanduser()))
    if not root.exists():
        raise FileNotFoundError(f"Binary directory does not exist: {root}")
    if not root.is_dir():
        raise FileNotFoundError(f"Binary path is not a directory: {root}")

    missing_msgs: list[str] = []

    flac_path, flac_cands = _find_tool(root, "flac")
    if flac_path is None:
        searched = ", ".join(str(p) for p in flac_cands)
        missing_msgs.append(f"flac (searched: {searched})")

    metaflac_path, metaflac_cands = _find_tool(root, "metaflac")
    if metaflac_path is None:
        searched = ", ".join(str(p) for p in metaflac_cands)
        missing_msgs.append(f"metaflac (searched: {searched})")

    test_streams_path, ts_cands = _find_tool(root, "test_streams")
    if require_helpers and test_streams_path is None:
        searched = ", ".join(str(p) for p in ts_cands)
        missing_msgs.append(f"test_streams (searched: {searched})")

    test_seeking_path, tseek_cands = _find_tool(root, "test_seeking")
    if require_helpers and test_seeking_path is None:
        searched = ", ".join(str(p) for p in tseek_cands)
        missing_msgs.append(f"test_seeking (searched: {searched})")

    if missing_msgs:
        raise FileNotFoundError(
            f"Missing required executable(s) under {root}:\n  - "
            + "\n  - ".join(missing_msgs)
        )

    assert flac_path is not None
    assert metaflac_path is not None
    return BinaryPaths(
        flac=flac_path,
        metaflac=metaflac_path,
        test_streams=test_streams_path,
        test_seeking=test_seeking_path,
    )


def _coerce_bytes(value: bytes | str | None) -> bytes:
    if value is None:
        return b""
    if isinstance(value, bytes):
        return value
    return value.encode("utf-8", errors="replace")


def run_cmd(
    cmd: Sequence[str | Path],
    *,
    cwd: Optional[Path | str] = None,
    stdin_bytes: Optional[bytes] = None,
    env: Optional[Mapping[str, str]] = None,
    timeout: Optional[float] = 120.0,
) -> CmdResult:
    """Execute a subprocess command and capture stdout, stderr, returncode, and timing."""
    cmd_list = [str(arg) for arg in cmd]
    cwd_str = str(cwd) if cwd is not None else None
    env_dict = dict(env) if env is not None else None

    start = time.perf_counter()
    try:
        proc = subprocess.run(
            cmd_list,
            input=stdin_bytes,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            cwd=cwd_str,
            env=env_dict,
            timeout=timeout,
            check=False,
        )
        elapsed = time.perf_counter() - start
        return CmdResult(
            returncode=proc.returncode,
            stdout=proc.stdout,
            stderr=proc.stderr,
            elapsed_s=elapsed,
            cmd=cmd_list,
            timed_out=False,
        )
    except subprocess.TimeoutExpired as exc:
        elapsed = time.perf_counter() - start
        return CmdResult(
            returncode=-1,
            stdout=_coerce_bytes(exc.stdout),
            stderr=_coerce_bytes(exc.stderr),
            elapsed_s=elapsed,
            cmd=cmd_list,
            timed_out=True,
        )

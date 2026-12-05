"""Test registry, discovery, execution engine, and reporting for flac-rs E2E suite.

Pure Python 3.12 stdlib only; zero coupling to Rust internals or Cargo.
"""

from __future__ import annotations

import importlib.util
import json
import os
import re
import shutil
import sys
import tempfile
import time
import traceback
from dataclasses import dataclass, field
from enum import Enum
from pathlib import Path
from typing import Any, Callable, Mapping, Optional, Sequence, TextIO

from .cli import BinaryPaths, CmdResult, run_cmd


class SkipTest(Exception):
    """Raised by a test case to record a clean SKIP."""


class ExpectedCOracleBug(Exception):
    """Raised when hitting a documented upstream C oracle bug (BUG-1..BUG-6).

    In `--mode c-oracle`, this records XFAIL_C_ORACLE (non-failing).
    In `--mode rust`, this records FAIL (Rust MUST fix the upstream bug).
    """

    def __init__(self, message: str = "", bug_id: Optional[str] = None) -> None:
        super().__init__(message)
        self.bug_id = bug_id


class TestStatus(str, Enum):
    PASS = "PASS"
    FAIL = "FAIL"
    ERROR = "ERROR"
    SKIP = "SKIP"
    XFAIL_C_ORACLE = "XFAIL_C_ORACLE"


@dataclass
class TestContext:
    """Execution context injected into every E2E test function."""

    target_flac: Path
    target_metaflac: Path
    oracle_flac: Path
    oracle_metaflac: Path
    oracle_test_streams: Optional[Path]
    oracle_test_seeking: Optional[Path]
    mode: str
    repo_root: Path
    rfc_vectors_dir: Path
    tmp_dir: Path
    keep_tmp: bool = False
    _sub_counter: int = field(default=0, init=False, repr=False)

    @property
    def is_c_oracle_mode(self) -> bool:
        return self.mode == "c-oracle"

    @property
    def is_rust_mode(self) -> bool:
        return self.mode == "rust"

    def mktemp_dir(self, prefix: str = "work_") -> Path:
        """Create a fresh isolated subdirectory inside this test's temp dir."""
        self._sub_counter += 1
        safe = re.sub(r"[^A-Za-z0-9_.-]+", "_", prefix)
        path = self.tmp_dir / f"{safe}{self._sub_counter:03d}"
        path.mkdir(parents=True, exist_ok=True)
        return path

    def run_target_flac(
        self,
        args: Sequence[str | Path],
        *,
        cwd: Optional[Path | str] = None,
        stdin_bytes: Optional[bytes] = None,
        env: Optional[Mapping[str, str]] = None,
        timeout: Optional[float] = 120.0,
    ) -> CmdResult:
        return run_cmd(
            [self.target_flac, *args],
            cwd=cwd or self.tmp_dir,
            stdin_bytes=stdin_bytes,
            env=env,
            timeout=timeout,
        )

    def run_target_metaflac(
        self,
        args: Sequence[str | Path],
        *,
        cwd: Optional[Path | str] = None,
        stdin_bytes: Optional[bytes] = None,
        env: Optional[Mapping[str, str]] = None,
        timeout: Optional[float] = 120.0,
    ) -> CmdResult:
        return run_cmd(
            [self.target_metaflac, *args],
            cwd=cwd or self.tmp_dir,
            stdin_bytes=stdin_bytes,
            env=env,
            timeout=timeout,
        )

    def run_oracle_flac(
        self,
        args: Sequence[str | Path],
        *,
        cwd: Optional[Path | str] = None,
        stdin_bytes: Optional[bytes] = None,
        env: Optional[Mapping[str, str]] = None,
        timeout: Optional[float] = 120.0,
    ) -> CmdResult:
        return run_cmd(
            [self.oracle_flac, *args],
            cwd=cwd or self.tmp_dir,
            stdin_bytes=stdin_bytes,
            env=env,
            timeout=timeout,
        )

    def run_oracle_metaflac(
        self,
        args: Sequence[str | Path],
        *,
        cwd: Optional[Path | str] = None,
        stdin_bytes: Optional[bytes] = None,
        env: Optional[Mapping[str, str]] = None,
        timeout: Optional[float] = 120.0,
    ) -> CmdResult:
        return run_cmd(
            [self.oracle_metaflac, *args],
            cwd=cwd or self.tmp_dir,
            stdin_bytes=stdin_bytes,
            env=env,
            timeout=timeout,
        )

    def run_oracle_test_streams(
        self,
        args: Sequence[str | Path] = (),
        *,
        cwd: Optional[Path | str] = None,
        env: Optional[Mapping[str, str]] = None,
        timeout: Optional[float] = 120.0,
    ) -> CmdResult:
        if self.oracle_test_streams is None:
            raise RuntimeError(
                "oracle_test_streams binary is not available in oracle_bin_dir"
            )
        return run_cmd(
            [self.oracle_test_streams, *args],
            cwd=cwd or self.tmp_dir,
            env=env,
            timeout=timeout,
        )

    def run_oracle_test_seeking(
        self,
        args: Sequence[str | Path] = (),
        *,
        cwd: Optional[Path | str] = None,
        env: Optional[Mapping[str, str]] = None,
        timeout: Optional[float] = 120.0,
    ) -> CmdResult:
        if self.oracle_test_seeking is None:
            raise RuntimeError(
                "oracle_test_seeking binary is not available in oracle_bin_dir"
            )
        return run_cmd(
            [self.oracle_test_seeking, *args],
            cwd=cwd or self.tmp_dir,
            env=env,
            timeout=timeout,
        )


@dataclass(frozen=True)
class TestCase:
    """Registered opaque-box E2E test case."""

    tier: int
    feature: str
    name: str
    fn: Callable[[TestContext], None]
    c_oracle_bug: Optional[str] = None
    module: str = ""

    @property
    def full_id(self) -> str:
        return f"tier{self.tier}::{self.feature}::{self.name}"


@dataclass(frozen=True)
class TestResult:
    """Outcome of a single executed TestCase."""

    tier: int
    feature: str
    name: str
    module: str
    status: TestStatus
    elapsed_s: float
    message: str = ""
    c_oracle_bug: Optional[str] = None
    traceback: Optional[str] = None

    @property
    def full_id(self) -> str:
        return f"tier{self.tier}::{self.feature}::{self.name}"

    def to_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "id": self.full_id,
            "tier": self.tier,
            "feature": self.feature,
            "name": self.name,
            "module": self.module,
            "status": self.status.value,
            "elapsed_s": round(self.elapsed_s, 6),
        }
        if self.message:
            out["message"] = self.message
        if self.c_oracle_bug:
            out["c_oracle_bug"] = self.c_oracle_bug
        if self.traceback:
            out["traceback"] = self.traceback
        return out


@dataclass
class SuiteReport:
    """Aggregated E2E test execution report."""

    mode: str
    tiers: list[int]
    target_bin_dir: str
    oracle_bin_dir: str
    rfc_vectors_dir: str
    results: list[TestResult]
    total_elapsed_s: float
    tmp_dir: Optional[str] = None

    @property
    def total(self) -> int:
        return len(self.results)

    @property
    def passed(self) -> int:
        return sum(1 for r in self.results if r.status == TestStatus.PASS)

    @property
    def failed(self) -> int:
        return sum(1 for r in self.results if r.status == TestStatus.FAIL)

    @property
    def errors(self) -> int:
        return sum(1 for r in self.results if r.status == TestStatus.ERROR)

    @property
    def skipped(self) -> int:
        return sum(1 for r in self.results if r.status == TestStatus.SKIP)

    @property
    def xfail_c_oracle(self) -> int:
        return sum(1 for r in self.results if r.status == TestStatus.XFAIL_C_ORACLE)

    @property
    def exit_code(self) -> int:
        if self.total == 0:
            return 2
        if self.failed > 0 or self.errors > 0:
            return 1
        return 0

    def to_dict(self) -> dict[str, Any]:
        return {
            "mode": self.mode,
            "tiers": self.tiers,
            "target_bin_dir": self.target_bin_dir,
            "oracle_bin_dir": self.oracle_bin_dir,
            "rfc_vectors_dir": self.rfc_vectors_dir,
            "tmp_dir": self.tmp_dir,
            "elapsed_s": round(self.total_elapsed_s, 6),
            "counts": {
                "total": self.total,
                "passed": self.passed,
                "failed": self.failed,
                "errors": self.errors,
                "skipped": self.skipped,
                "xfail_c_oracle": self.xfail_c_oracle,
            },
            "exit_code": self.exit_code,
            "results": [r.to_dict() for r in self.results],
        }

    def write_json(self, path: Path | str) -> None:
        out_path = Path(path)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(
            json.dumps(self.to_dict(), indent=2, sort_keys=False) + "\n",
            encoding="utf-8",
        )

    def format_summary(self) -> str:
        lines = [
            "",
            "=" * 78,
            f"E2E Summary (mode={self.mode}, tiers={self.tiers}, elapsed={self.total_elapsed_s:.2f}s)",
            f"  TOTAL: {self.total} | PASS: {self.passed} | FAIL: {self.failed} "
            f"| ERROR: {self.errors} | SKIP: {self.skipped} | XFAIL_C_ORACLE: {self.xfail_c_oracle}",
        ]
        if self.tmp_dir:
            lines.append(f"  KEPT TMP DIR: {self.tmp_dir}")
        failures = [
            r for r in self.results if r.status in (TestStatus.FAIL, TestStatus.ERROR)
        ]
        if failures:
            lines.append("-" * 78)
            lines.append("Failures / Errors:")
            for r in failures:
                lines.append(f"  [{r.status.value}] {r.full_id} ({r.module})")
                if r.message:
                    lines.append(f"    {r.message}")
                if r.traceback:
                    for tb_line in r.traceback.rstrip().splitlines():
                        lines.append(f"      {tb_line}")
        lines.append("=" * 78)
        return "\n".join(lines)


class TestSuite:
    """Collection of registered TestCases with deterministic discovery."""

    def __init__(self) -> None:
        self._tests: list[TestCase] = []
        self._seen_ids: set[str] = set()

    @property
    def tests(self) -> list[TestCase]:
        return list(self._tests)

    def add(self, tc: TestCase) -> None:
        if tc.full_id in self._seen_ids:
            raise ValueError(f"Duplicate test ID registered: {tc.full_id}")
        self._seen_ids.add(tc.full_id)
        self._tests.append(tc)

    def register(
        self,
        tier: int,
        feature: str,
        name: str,
        fn: Callable[[TestContext], None],
        *,
        c_oracle_bug: Optional[str] = None,
        module: str = "",
    ) -> TestCase:
        tc = TestCase(
            tier=tier,
            feature=feature,
            name=name,
            fn=fn,
            c_oracle_bug=c_oracle_bug,
            module=module,
        )
        self.add(tc)
        return tc

    def discover(self, e2e_root: Path, tiers: Sequence[int]) -> None:
        """Discover and import e2e_tests/tier{N}/test_*.py in deterministic order."""
        global _ACTIVE_DISCOVERY_BUFFER

        for tier in sorted(set(tiers)):
            tier_dir = e2e_root / f"tier{tier}"
            if not tier_dir.is_dir():
                continue
            test_files = sorted(
                p for p in tier_dir.glob("test_*.py") if p.is_file()
            )
            for test_file in test_files:
                mod_label = f"tier{tier}.{test_file.stem}"
                mod_name = f"e2e_discovered_tier{tier}_{test_file.stem}"

                captured: list[TestCase] = []
                prev_buffer = _ACTIVE_DISCOVERY_BUFFER
                _ACTIVE_DISCOVERY_BUFFER = captured
                try:
                    spec = importlib.util.spec_from_file_location(mod_name, test_file)
                    if spec is None or spec.loader is None:
                        raise ImportError(f"Unable to load test module: {test_file}")
                    module = importlib.util.module_from_spec(spec)
                    sys.modules[mod_name] = module
                    spec.loader.exec_module(module)
                finally:
                    _ACTIVE_DISCOVERY_BUFFER = prev_buffer

                for tc in captured:
                    if not tc.module:
                        tc = TestCase(
                            tier=tc.tier,
                            feature=tc.feature,
                            name=tc.name,
                            fn=tc.fn,
                            c_oracle_bug=tc.c_oracle_bug,
                            module=mod_label,
                        )
                    self.add(tc)

                reg_hook = getattr(module, "register_tests", None)
                if callable(reg_hook):
                    before_len = len(self._tests)
                    reg_hook(self)
                    for idx in range(before_len, len(self._tests)):
                        tc = self._tests[idx]
                        if not tc.module:
                            self._tests[idx] = TestCase(
                                tier=tc.tier,
                                feature=tc.feature,
                                name=tc.name,
                                fn=tc.fn,
                                c_oracle_bug=tc.c_oracle_bug,
                                module=mod_label,
                            )

    def filter_tests(self, pattern: Optional[str]) -> list[TestCase]:
        if not pattern:
            return list(self._tests)
        try:
            rx = re.compile(pattern, re.IGNORECASE)
        except re.error:
            needle = pattern.lower()
            return [
                tc
                for tc in self._tests
                if needle in tc.full_id.lower()
                or needle in f"{tc.module}::{tc.name}".lower()
            ]
        return [
            tc
            for tc in self._tests
            if rx.search(tc.full_id) or rx.search(f"{tc.module}::{tc.name}")
        ]


# Global registry captured during TestSuite.discover() and accessible directly.
GLOBAL_REGISTRY: list[TestCase] = []
_ACTIVE_DISCOVERY_BUFFER: Optional[list[TestCase]] = None


def test_case(
    tier: int,
    feature: str,
    name: Optional[str] = None,
    *,
    c_oracle_bug: Optional[str] = None,
) -> Callable[[Callable[[TestContext], None]], Callable[[TestContext], None]]:
    """Decorator to register an E2E test case."""

    def decorator(fn: Callable[[TestContext], None]) -> Callable[[TestContext], None]:
        tc_name = name or fn.__name__
        tc = TestCase(
            tier=tier,
            feature=feature,
            name=tc_name,
            fn=fn,
            c_oracle_bug=c_oracle_bug,
            module="",
        )
        GLOBAL_REGISTRY.append(tc)
        if _ACTIVE_DISCOVERY_BUFFER is not None:
            _ACTIVE_DISCOVERY_BUFFER.append(tc)
        return fn

    return decorator


def _sanitize_dirname(text: str) -> str:
    return re.sub(r"[^A-Za-z0-9_.-]+", "_", text)[:80]


def _rmtree_force(root: Path) -> None:
    """Remove temporary workspace tree even if tests created read-only subdirs/files."""
    if not root.exists():
        return
    root_resolved = root.resolve()

    def _onexc(func: Any, path: str, _exc: BaseException) -> None:
        p = Path(path)
        try:
            parent = p.parent.resolve()
            if parent == root_resolved or root_resolved in parent.parents:
                os.chmod(parent, 0o700)
        except OSError:
            pass
        try:
            if not p.is_symlink():
                if p.is_dir():
                    os.chmod(p, 0o700)
                elif p.exists():
                    os.chmod(p, 0o600)
        except OSError:
            pass
        try:
            if p.is_dir() and not p.is_symlink() and func is not os.rmdir:
                shutil.rmtree(p, onexc=_onexc)
            else:
                func(path)
        except OSError:
            pass

    shutil.rmtree(root, onexc=_onexc)


def run_suite(
    tests: Sequence[TestCase],
    *,
    target_bins: BinaryPaths,
    oracle_bins: BinaryPaths,
    mode: str,
    repo_root: Path,
    rfc_vectors_dir: Path,
    tiers: Sequence[int],
    target_bin_dir: Path,
    oracle_bin_dir: Path,
    keep_tmp: bool = False,
    stream: Optional[TextIO] = sys.stdout,
) -> SuiteReport:
    """Execute a sequence of TestCases in isolated temp workspaces."""
    if mode not in ("c-oracle", "rust"):
        raise ValueError(f"Unsupported mode: {mode!r} (expected 'c-oracle' or 'rust')")

    root_tmp = Path(tempfile.mkdtemp(prefix="flac_e2e_"))
    results: list[TestResult] = []
    suite_start = time.perf_counter()

    try:
        for idx, tc in enumerate(tests, start=1):
            case_tmp = root_tmp / f"case_{idx:04d}_{_sanitize_dirname(tc.name)}"
            case_tmp.mkdir(parents=True, exist_ok=True)
            ctx = TestContext(
                target_flac=target_bins.flac,
                target_metaflac=target_bins.metaflac,
                oracle_flac=oracle_bins.flac,
                oracle_metaflac=oracle_bins.metaflac,
                oracle_test_streams=oracle_bins.test_streams,
                oracle_test_seeking=oracle_bins.test_seeking,
                mode=mode,
                repo_root=repo_root,
                rfc_vectors_dir=rfc_vectors_dir,
                tmp_dir=case_tmp,
                keep_tmp=keep_tmp,
            )

            t0 = time.perf_counter()
            status = TestStatus.PASS
            message = ""
            tb_str: Optional[str] = None
            resolved_bug: Optional[str] = tc.c_oracle_bug

            try:
                tc.fn(ctx)
            except SkipTest as exc:
                status = TestStatus.SKIP
                message = str(exc)
            except ExpectedCOracleBug as exc:
                resolved_bug = exc.bug_id or tc.c_oracle_bug
                bug_tag = resolved_bug or "C_ORACLE_BUG"
                if mode == "c-oracle":
                    status = TestStatus.XFAIL_C_ORACLE
                    message = f"[{bug_tag}] {exc}" if str(exc) else f"[{bug_tag}]"
                else:
                    status = TestStatus.FAIL
                    message = (
                        f"Expected fixed behavior in rust mode, but hit {bug_tag}: {exc}"
                    )
                    tb_str = traceback.format_exc()
            except AssertionError as exc:
                if mode == "c-oracle" and tc.c_oracle_bug:
                    status = TestStatus.XFAIL_C_ORACLE
                    message = f"[{tc.c_oracle_bug}] {exc}"
                else:
                    status = TestStatus.FAIL
                    message = str(exc)
                    tb_str = traceback.format_exc()
            except Exception as exc:
                status = TestStatus.ERROR
                message = f"{type(exc).__name__}: {exc}"
                tb_str = traceback.format_exc()

            elapsed = time.perf_counter() - t0
            res = TestResult(
                tier=tc.tier,
                feature=tc.feature,
                name=tc.name,
                module=tc.module,
                status=status,
                elapsed_s=elapsed,
                message=message,
                c_oracle_bug=resolved_bug,
                traceback=tb_str,
            )
            results.append(res)

            if stream is not None:
                detail = f" -- {message}" if message and status != TestStatus.PASS else ""
                print(
                    f"[{status.value:14s}] {tc.full_id} ({elapsed:.3f}s){detail}",
                    file=stream,
                    flush=True,
                )
    finally:
        if not keep_tmp:
            _rmtree_force(root_tmp)

    total_elapsed = time.perf_counter() - suite_start
    return SuiteReport(
        mode=mode,
        tiers=list(tiers),
        target_bin_dir=str(target_bin_dir),
        oracle_bin_dir=str(oracle_bin_dir),
        rfc_vectors_dir=str(rfc_vectors_dir),
        results=results,
        total_elapsed_s=total_elapsed,
        tmp_dir=str(root_tmp) if keep_tmp else None,
    )

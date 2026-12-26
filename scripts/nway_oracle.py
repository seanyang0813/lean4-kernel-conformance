#!/usr/bin/env python3
"""N-Way Independent & Formally Verified Lean 4 Kernel Oracle Harness.

Enforces the `lean-kernel-arena` 3-valued exit contract:
  0 = accept
  1 = reject (type/soundness error)
  2 = decline (unsupported feature or bounded resource limit)
  crash / timeout / other exit = HARD FAILURE (never treated as reject!)

Auto-discovers independent & formally verified Lean 4 NDJSON 3.1.0 kernels on PATH
and inside `~/.elan/toolchains/*/bin/`:
  - `con-leche --verified`  (Formally verified in Lean 4: `ConLeche.no_proof_of_False`)
  - `con-ron --verified`    (Formally verified Rust port: `conron.no_proof_of_False`)
  - `nanoda_bin`            (Independent Rust external checker via JSON config)
Plus any user-provided `--oracle name=cmd` entries.
"""

from __future__ import annotations

import argparse
import glob
import json
import os
import pathlib
import resource
import shlex
import shutil
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from typing import Dict, List, Optional, Sequence


@dataclass(frozen=True)
class RunResult:
    verdict: str  # "accept", "reject", "decline", "crash", "timeout"
    exit_code: int
    elapsed_ms: float
    peak_rss_kb: int
    stderr: str

    @property
    def is_hard_failure(self) -> bool:
        return self.verdict in ("crash", "timeout")


@dataclass(frozen=True)
class OracleSpec:
    name: str
    kind: str  # "cli", "nanoda"
    cmd: List[str]
    verified: bool = False  # True for formally verified kernels (con-leche, con-ron)
    extra_env: Optional[Dict[str, str]] = None


def classify_exit(rc: int) -> str:
    if rc == 0:
        return "accept"
    if rc == 1:
        return "reject"
    if rc == 2:
        return "decline"
    return "crash"


def run_process_with_rusage(
    cmd: Sequence[str],
    *,
    stdin_path: Optional[pathlib.Path] = None,
    timeout_s: float = 30.0,
    env: Optional[Dict[str, str]] = None,
    stack_kb: Optional[int] = None,
) -> RunResult:
    """Run a child process and capture exit code, wall time, and child peak RSS (Linux wait4)."""
    merged_env = os.environ.copy()
    if env:
        merged_env.update(env)

    def _preexec() -> None:
        if stack_kb is not None:
            lim = stack_kb * 1024
            try:
                _, hard = resource.getrlimit(resource.RLIMIT_STACK)
                if hard != resource.RLIM_INFINITY and lim > hard:
                    lim = hard
                resource.setrlimit(resource.RLIMIT_STACK, (lim, hard))
            except Exception:
                pass

    t0 = time.monotonic()
    stdin_f = open(stdin_path, "rb") if stdin_path is not None else subprocess.DEVNULL
    try:
        proc = subprocess.Popen(
            list(cmd),
            stdin=stdin_f,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            env=merged_env,
            preexec_fn=_preexec if stack_kb is not None else None,
        )
        # Wait with timeout using wait4 if possible to collect exact per-child peak RSS.
        deadline = t0 + timeout_s
        peak_rss_kb = 0
        rc: Optional[int] = None
        while True:
            pid, status, rusage = os.wait4(proc.pid, os.WNOHANG)
            if pid != 0:
                peak_rss_kb = int(rusage.ru_maxrss)
                if os.WIFEXITED(status):
                    rc = os.WEXITSTATUS(status)
                elif os.WIFSIGNALED(status):
                    rc = -os.WTERMSIG(status)
                else:
                    rc = 128
                break
            if time.monotonic() >= deadline:
                proc.kill()
                try:
                    _, _, rusage = os.wait4(proc.pid, 0)
                    peak_rss_kb = int(rusage.ru_maxrss)
                except ChildProcessError:
                    pass
                elapsed = (time.monotonic() - t0) * 1000.0
                err_txt = ""
                if proc.stderr:
                    err_txt = proc.stderr.read().decode("utf-8", errors="replace")[:400]
                return RunResult("timeout", -9, elapsed, peak_rss_kb, err_txt.strip())
            time.sleep(0.002)

        elapsed = (time.monotonic() - t0) * 1000.0
        err_txt = ""
        if proc.stderr:
            err_txt = proc.stderr.read().decode("utf-8", errors="replace")[:500].strip()
        if proc.stdout:
            proc.stdout.read()
        proc.returncode = rc
        assert rc is not None
        return RunResult(classify_exit(rc), rc, elapsed, peak_rss_kb, err_txt)
    finally:
        if stdin_path is not None and stdin_f is not subprocess.DEVNULL:
            stdin_f.close()


def run_oracle(
    oracle: OracleSpec,
    ndjson_path: pathlib.Path,
    *,
    timeout_s: float = 30.0,
    stack_kb: Optional[int] = None,
) -> RunResult:
    if oracle.kind == "nanoda":
        with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as tf:
            json.dump(
                {
                    "use_stdin": True,
                    "nat_extension": True,
                    "string_extension": True,
                    "unpermitted_axiom_hard_error": False,
                    "unsafe_permit_all_axioms": True,
                    "num_threads": 1,
                    "stack_size_bytes": 268435456,
                },
                tf,
            )
            cfg_path = tf.name
        try:
            res = run_process_with_rusage(
                oracle.cmd + [cfg_path],
                stdin_path=ndjson_path,
                timeout_s=timeout_s,
                env=oracle.extra_env,
                stack_kb=stack_kb,
            )
            # Nanoda uses non-zero (often 101) for rejections; map 101 -> reject per Arena nanoda.yaml,
            # while still flagging signals (<0) as crashes.
            if res.exit_code > 2:
                return RunResult("reject", 1, res.elapsed_ms, res.peak_rss_kb, res.stderr)
            return res
        finally:
            try:
                os.unlink(cfg_path)
            except OSError:
                pass
    else:
        cmd = [str(ndjson_path) if tok == "{IN}" else tok for tok in oracle.cmd]
        if "{IN}" not in oracle.cmd:
            cmd.append(str(ndjson_path))
        return run_process_with_rusage(
            cmd,
            timeout_s=timeout_s,
            env=oracle.extra_env,
            stack_kb=stack_kb,
        )


def _find_binary(name: str) -> Optional[str]:
    found = shutil.which(name)
    if found:
        return found
    home = os.path.expanduser("~")
    candidates = sorted(glob.glob(f"{home}/.elan/toolchains/*/bin/{name}"), reverse=True)
    for c in candidates:
        if os.access(c, os.X_OK):
            return c
    return None


def discover_official_leanchecker() -> Optional[OracleSpec]:
    """Discover the official Lean 4 `leanchecker --from-export` binary from PATH or ~/.elan/toolchains."""
    lc = _find_binary("leanchecker")
    if not lc:
        return None
    return OracleSpec("official-leanchecker", "cli", [lc, "--from-export"], verified=False)


def discover_oracles(
    custom: Sequence[str] = (),
    *,
    include_official: bool = False,
) -> List[OracleSpec]:
    """Auto-discover bundled independent & formally verified kernels, plus custom `--oracle name=cmd`."""
    oracles: List[OracleSpec] = []
    if include_official:
        official = discover_official_leanchecker()
        if official:
            oracles.append(official)
    con_leche = _find_binary("con-leche")
    if con_leche:
        oracles.append(OracleSpec("con-leche", "cli", [con_leche, "--verified"], verified=True))
    con_ron = _find_binary("con-ron")
    if con_ron:
        oracles.append(OracleSpec("con-ron", "cli", [con_ron, "--verified"], verified=True))
    nanoda = _find_binary("nanoda_bin")
    if nanoda:
        oracles.append(OracleSpec("nanoda", "nanoda", [nanoda], verified=False))

    for spec in custom:
        if "=" not in spec:
            raise ValueError(f"Invalid --oracle '{spec}'; expected name=command")
        name, cmd_str = spec.split("=", 1)
        oracles.append(OracleSpec(name.strip(), "cli", shlex.split(cmd_str), verified=False))
    return oracles


@dataclass(frozen=True)
class NWayJudgment:
    results: Dict[str, RunResult]
    verified_rejects: List[str]
    verified_accepts: List[str]
    all_rejects: List[str]
    all_accepts: List[str]
    all_declines: List[str]
    all_crashes: List[str]

    def consensus(self) -> str:
        """Conservative PL consensus:
        - If ANY formally verified oracle accepts -> 'accept' (unless another verified oracle rejects -> 'conflict')
        - If ANY formally verified oracle rejects and none accept -> 'reject'
        - Otherwise fall back to majority of non-declining oracles.
        """
        if self.verified_accepts and self.verified_rejects:
            return "conflict"
        if self.verified_rejects:
            return "reject"
        if self.verified_accepts:
            return "accept"
        if self.all_accepts and not self.all_rejects:
            return "accept"
        if self.all_rejects and not self.all_accepts:
            return "reject"
        if self.all_accepts and self.all_rejects:
            return "conflict"
        return "decline"


def evaluate_nway(
    oracles: Sequence[OracleSpec],
    ndjson_path: pathlib.Path,
    *,
    timeout_s: float = 30.0,
) -> NWayJudgment:
    results: Dict[str, RunResult] = {}
    v_acc, v_rej, a_acc, a_rej, a_dec, a_cr = [], [], [], [], [], []
    for o in oracles:
        r = run_oracle(o, ndjson_path, timeout_s=timeout_s)
        results[o.name] = r
        if r.verdict == "accept":
            a_acc.append(o.name)
            if o.verified:
                v_acc.append(o.name)
        elif r.verdict == "reject":
            a_rej.append(o.name)
            if o.verified:
                v_rej.append(o.name)
        elif r.verdict == "decline":
            a_dec.append(o.name)
        else:
            a_cr.append(o.name)
    return NWayJudgment(results, v_acc, v_rej, a_rej, a_acc, a_dec, a_cr)


def main() -> int:
    ap = argparse.ArgumentParser(description="Run N-way Lean 4 kernel oracles on an NDJSON export")
    ap.add_argument("ndjson", type=pathlib.Path)
    ap.add_argument("--oracle", action="append", default=[], help="Extra oracle as name=command")
    ap.add_argument("--timeout", type=float, default=30.0)
    args = ap.parse_args()
    oracles = discover_oracles(args.oracle)
    if not oracles:
        print("No oracles found!", file=sys.stderr)
        return 2
    j = evaluate_nway(oracles, args.ndjson, timeout_s=args.timeout)
    for name, r in j.results.items():
        print(
            f"{name:14s} verdict={r.verdict:8s} rc={r.exit_code:3d} "
            f"time={r.elapsed_ms:7.1f}ms rss={r.peak_rss_kb/1024.0:6.1f}MB"
        )
    print(f"consensus={j.consensus()}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""Gate 3: Systems Hygiene, Multi-Thread Determinism & Resource/Torture Suite.

Verifies:
  1. Multi-thread determinism: identical verdicts under `-j 1`, `-j 2`, and `-j 4`
     across all conformance vectors (when `--jobs-flag` is enabled).
  2. Resource & torture suite:
     - Runs all `12-stack-safety-stress` vectors under tight stack (`--stack-mb`, default 4 MiB)
       AND logs exact Peak RSS (`ru_maxrss`).
     - Synthesizes an exponential shift / resource torture vector (`Nat.shiftLeft 1 (2^30)`)
       and verifies the checker returns a clean `0`/`1`/`2` verdict (ZERO crashes, OOMs, or hangs!).
  3. Optional sanitizer / static-hygiene command hook (e.g. `cargo clippy`, Miri, ASan/UBSan/TSan).
"""

from __future__ import annotations

import argparse
import json
import os
import pathlib
import shlex
import subprocess
import sys
import tempfile
from typing import Dict, List, Optional

SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
ROOT = SCRIPT_DIR.parent
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(SCRIPT_DIR))

from generator.ndjson_builder import ExportBuilder  # noqa: E402
from nway_oracle import OracleSpec, run_oracle  # noqa: E402


def build_huge_pow_torture() -> str:
    """Synthesize a `Nat.pow 2 (2^30)` OOM/resource torture vector using official `Nat.pow`
    definition (must decline/reject cleanly, NEVER OOM/crash)."""
    b = ExportBuilder()
    p = b.emit_eq_and_nat()
    ops = b.emit_nat_basic_ops(p)
    x_n, y_n, ih_n = b.name_str(0, "x"), b.name_str(0, "y"), b.name_str(0, "ih")
    bv0, bv1, bv3 = b.bvar(0), b.bvar(1), b.bvar(3)
    nat_rec_1 = b.cnst(p.nat_rec_n, [p.l1])
    bin_ty = b.forall_e(x_n, p.nat_c, b.forall_e(y_n, p.nat_c, p.nat_c))
    mot = b.lam(x_n, p.nat_c, p.nat_c)
    # Official Lean 4 `Nat.pow a b := Nat.rec (fun _ => Nat) 1 (fun _ ih => Nat.mul ih a) b`
    pow_n = b.name_str(p.nat_n, "pow")
    pow_val = b.lam(
        x_n,
        p.nat_c,
        b.lam(
            y_n,
            p.nat_c,
            b.apps(
                nat_rec_1,
                [
                    mot,
                    b.nat_lit(1),
                    b.lam(x_n, p.nat_c, b.lam(ih_n, p.nat_c, b.apps(ops.mul_c, [bv0, bv3]))),
                    bv0,
                ],
            ),
        ),
    )
    b.add_def(pow_n, [], bin_ty, pow_val, {"regular": 3})
    huge = b.apps(b.cnst(pow_n), [b.nat_lit(2), b.nat_lit(1 << 30)])
    b.add_eq_check_thm(p, "torture_huge_pow", p.nat_c, huge, b.nat_lit(0))
    return b.finish()


def main() -> int:
    ap = argparse.ArgumentParser(description="Gate 3: Systems hygiene, determinism & torture suite")
    ap.add_argument("--bin", required=True, help="Target checker command")
    ap.add_argument("--manifest", type=pathlib.Path, default=ROOT / "manifest.json")
    ap.add_argument("--jobs", nargs="*", type=int, default=[1, 2, 4], help="Thread counts for determinism test")
    ap.add_argument("--no-jobs-flag", action="store_true", help="Checker does not support `-j N`")
    ap.add_argument("--stack-mb", type=int, default=4, help="Tight stack limit (MiB) for torture suite")
    ap.add_argument("--timeout", type=float, default=20.0)
    ap.add_argument("--sanitizer-cmd", default="", help="Optional sanitizer/hygiene command (e.g. 'cargo clippy ...')")
    ap.add_argument("--sanitizer-cwd", default=".", help="Working directory for --sanitizer-cmd")
    ap.add_argument("--json-out", type=pathlib.Path, default=None)
    args = ap.parse_args()

    base_cmd = shlex.split(args.bin)
    manifest = json.load(open(args.manifest, encoding="utf-8"))

    report = {
        "determinism_checked": 0,
        "determinism_mismatches": [],
        "torture_checked": 0,
        "torture_crashes": [],
        "torture_declines": 0,
        "max_peak_rss_mb": 0.0,
        "stack_mb": args.stack_mb,
        "sanitizer_rc": None,
    }

    # 1. Multi-thread determinism across `-j 1`, `-j 2`, `-j 4`
    if not args.no_jobs_flag and len(args.jobs) > 1:
        print(f"[Gate 3 Hygiene] Multi-thread determinism check across -j {args.jobs}...")
        for entry in manifest["tests"]:
            p = ROOT / entry["path"]
            verdicts: Dict[int, str] = {}
            for j in args.jobs:
                spec = OracleSpec(f"target-j{j}", "cli", base_cmd + ["-j", str(j)])
                r = run_oracle(spec, p, timeout_s=args.timeout)
                verdicts[j] = r.verdict
                report["max_peak_rss_mb"] = max(report["max_peak_rss_mb"], round(r.peak_rss_kb / 1024.0, 2))
                if r.is_hard_failure:
                    report["torture_crashes"].append(
                        {"id": entry["id"], "jobs": j, "verdict": r.verdict, "rc": r.exit_code, "stderr": r.stderr}
                    )
            report["determinism_checked"] += 1
            if len(set(verdicts.values())) > 1:
                report["determinism_mismatches"].append({"id": entry["id"], "verdicts": verdicts})

    # 2. Tight-stack torture suite (`12-stack-safety-stress` + synthesized huge-shift OOM bomb)
    print(f"[Gate 3 Hygiene] Tight-stack torture suite ({args.stack_mb} MiB stack, timeout={args.timeout}s)...")
    stack_env = {"HYPERLEAN_STACK_MB": str(args.stack_mb)}
    tight_spec = OracleSpec("target-tight", "cli", base_cmd, extra_env=stack_env)

    stress_entries = [t for t in manifest["tests"] if "12-stack-safety-stress" in t["category"]]
    for entry in stress_entries:
        p = ROOT / entry["path"]
        r = run_oracle(tight_spec, p, timeout_s=args.timeout, stack_kb=args.stack_mb * 1024)
        report["torture_checked"] += 1
        report["max_peak_rss_mb"] = max(report["max_peak_rss_mb"], round(r.peak_rss_kb / 1024.0, 2))
        if r.verdict == "decline":
            report["torture_declines"] += 1
        elif r.is_hard_failure:
            report["torture_crashes"].append(
                {
                    "id": entry["id"],
                    "stack_mb": args.stack_mb,
                    "verdict": r.verdict,
                    "rc": r.exit_code,
                    "stderr": r.stderr,
                }
            )
        elif r.verdict != entry["expected"]:
            report["torture_crashes"].append(
                {
                    "id": entry["id"],
                    "stack_mb": args.stack_mb,
                    "verdict": f"wrong({r.verdict}!=exp:{entry['expected']})",
                    "rc": r.exit_code,
                    "stderr": r.stderr,
                }
            )

    # Synthesized huge exponent OOM/resource bomb (`Nat.pow 2 (2^30)`): must decline/reject cleanly, NEVER OOM/crash!
    with tempfile.NamedTemporaryFile("w", suffix=".ndjson", delete=False, encoding="utf-8") as tf:
        tf.write(build_huge_pow_torture())
        bomb_path = pathlib.Path(tf.name)
    try:
        r = run_oracle(tight_spec, bomb_path, timeout_s=min(args.timeout, 10.0), stack_kb=args.stack_mb * 1024)
        report["torture_checked"] += 1
        report["max_peak_rss_mb"] = max(report["max_peak_rss_mb"], round(r.peak_rss_kb / 1024.0, 2))
        if r.verdict == "decline":
            report["torture_declines"] += 1
        elif r.verdict == "accept" or r.is_hard_failure:
            report["torture_crashes"].append(
                {
                    "id": "torture_huge_pow_2p30",
                    "verdict": r.verdict,
                    "rc": r.exit_code,
                    "stderr": r.stderr,
                }
            )
    finally:
        try:
            os.unlink(bomb_path)
        except OSError:
            pass

    # 3. Optional sanitizer/hygiene command
    if args.sanitizer_cmd:
        print(f"[Gate 3 Hygiene] Running sanitizer/hygiene hook: {args.sanitizer_cmd}")
        sp = subprocess.run(args.sanitizer_cmd, shell=True, cwd=args.sanitizer_cwd)
        report["sanitizer_rc"] = sp.returncode

    failed = (
        bool(report["determinism_mismatches"])
        or bool(report["torture_crashes"])
        or (report["sanitizer_rc"] not in (None, 0))
    )
    print(
        f"[Gate 3 Hygiene] Determinism={report['determinism_checked'] - len(report['determinism_mismatches'])}"
        f"/{report['determinism_checked']} | Torture={report['torture_checked'] - len(report['torture_crashes'])}"
        f"/{report['torture_checked']} (declines={report['torture_declines']}) | "
        f"PeakRSS={report['max_peak_rss_mb']:.1f}MB"
    )
    for m in report["determinism_mismatches"][:5]:
        print(f"  NONDETERMINISM {m['id']}: {m['verdicts']}")
    for c in report["torture_crashes"][:5]:
        print(f"  TORTURE FAIL {c['id']}: {c['verdict']} rc={c['rc']} {c.get('stderr','')[:120]}")

    if args.json_out:
        args.json_out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""Universal Multi-Checker Lean 4 Kernel Conformance Scorecard & Regression Scanner.

Evaluates 1 or more `lean4export 3.1.0` kernel checkers across all 12 spec/bug
categories in `manifest.json` AND any auto-shrunk reproducers in `regressions/`,
explicitly distinguishing:
  - Soundness Failures (False Accepts: accepted a `reject` vector — CRITICAL!)
  - Completeness Failures (False Rejects: rejected an `accept` vector)
  - Declines (`rc=2`: unsupported feature or bounded resource limit)
  - Hard Failures (Crash / SIGABRT / SIGSEGV / Panic / Timeout — CRITICAL!)
"""

from __future__ import annotations

import argparse
import json
import pathlib
import shlex
import sys
from typing import Dict, List

SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
ROOT = SCRIPT_DIR.parent
sys.path.insert(0, str(SCRIPT_DIR))

from nway_oracle import OracleSpec, discover_oracles, run_oracle  # noqa: E402


def load_all_cases(manifest_path: pathlib.Path, regressions_dir: pathlib.Path) -> List[dict]:
    manifest = json.load(open(manifest_path, encoding="utf-8"))
    cases = list(manifest["tests"])
    if regressions_dir.exists():
        for p in sorted(regressions_dir.glob("*.ndjson")):
            meta_p = p.with_suffix(".meta.json")
            expected = "reject"
            origin = "auto-shrunk fuzz regression"
            if meta_p.exists():
                m = json.load(open(meta_p, encoding="utf-8"))
                expected = m.get("expected", "reject")
                origin = f"fuzz:{','.join(m.get('mutations', []))}"
            cases.append(
                {
                    "id": p.stem,
                    "category": "99-regressions",
                    "path": str(p.relative_to(ROOT)),
                    "expected": expected,
                    "origin": origin,
                    "spec_rule": "regression",
                    "description": "Auto-shrunk regression reproducer",
                }
            )
    return cases


def main() -> int:
    ap = argparse.ArgumentParser(description="Score 1 or more Lean 4 kernel checkers across the conformance suite")
    ap.add_argument("--checker", action="append", required=True, help="Checker as name=command (repeatable)")
    ap.add_argument("--include-bundled-oracles", action="store_true", help="Also score discovered con-leche/con-ron/nanoda")
    ap.add_argument("--manifest", type=pathlib.Path, default=ROOT / "manifest.json")
    ap.add_argument("--regressions-dir", type=pathlib.Path, default=ROOT / "regressions")
    ap.add_argument("--stack-mb", type=int, default=None, help="Optional tight stack limit in MiB")
    ap.add_argument("--timeout", type=float, default=20.0)
    ap.add_argument("--json-out", type=pathlib.Path, default=None)
    ap.add_argument("--md-out", type=pathlib.Path, default=None)
    args = ap.parse_args()

    checkers: List[OracleSpec] = []
    extra_env = {"HYPERLEAN_STACK_MB": str(args.stack_mb)} if args.stack_mb else None
    for spec in args.checker:
        if "=" not in spec:
            raise ValueError(f"Expected name=command for --checker, got '{spec}'")
        name, cmd_str = spec.split("=", 1)
        checkers.append(OracleSpec(name.strip(), "cli", shlex.split(cmd_str), extra_env=extra_env))
    if args.include_bundled_oracles:
        existing = {c.name for c in checkers}
        for o in discover_oracles():
            if o.name not in existing:
                checkers.append(o)

    cases = load_all_cases(args.manifest, args.regressions_dir)
    stack_kb = args.stack_mb * 1024 if args.stack_mb else None

    summary: Dict[str, dict] = {}
    for ch in checkers:
        st = {
            "total": len(cases),
            "passed": 0,
            "false_accept": 0,
            "false_reject": 0,
            "decline": 0,
            "crash": 0,
            "timeout": 0,
            "peak_rss_mb": 0.0,
            "total_ms": 0.0,
            "by_category": {},
            "failures": [],
        }
        for entry in cases:
            p = ROOT / entry["path"]
            exp = entry["expected"]
            cat = entry["category"]
            cst = st["by_category"].setdefault(
                cat, {"total": 0, "passed": 0, "false_accept": 0, "false_reject": 0, "decline": 0, "crash": 0}
            )
            cst["total"] += 1
            r = run_oracle(ch, p, timeout_s=args.timeout, stack_kb=stack_kb)
            st["total_ms"] += r.elapsed_ms
            st["peak_rss_mb"] = max(st["peak_rss_mb"], round(r.peak_rss_kb / 1024.0, 2))
            if r.verdict == exp:
                st["passed"] += 1
                cst["passed"] += 1
            elif r.verdict == "accept" and exp == "reject":
                st["false_accept"] += 1
                cst["false_accept"] += 1
                st["failures"].append({"id": entry["id"], "category": cat, "kind": "FALSE_ACCEPT", "rc": r.exit_code})
            elif r.verdict == "reject" and exp == "accept":
                st["false_reject"] += 1
                cst["false_reject"] += 1
                st["failures"].append({"id": entry["id"], "category": cat, "kind": "FALSE_REJECT", "rc": r.exit_code, "stderr": r.stderr[:160]})
            elif r.verdict == "decline":
                st["decline"] += 1
                cst["decline"] += 1
                st["failures"].append({"id": entry["id"], "category": cat, "kind": "DECLINE", "rc": r.exit_code, "stderr": r.stderr[:120]})
            elif r.verdict == "timeout":
                st["timeout"] += 1
                cst["crash"] += 1
                st["failures"].append({"id": entry["id"], "category": cat, "kind": "TIMEOUT", "rc": r.exit_code})
            else:
                st["crash"] += 1
                cst["crash"] += 1
                st["failures"].append({"id": entry["id"], "category": cat, "kind": "CRASH", "rc": r.exit_code, "stderr": r.stderr[:160]})
        summary[ch.name] = st

    # Render Markdown table
    lines = [
        "# Lean 4 Kernel Conformance Scorecard",
        "",
        "| Checker | Passed | False Accept (Soundness!) | False Reject (Completeness) | Decline (`2`) | Crash/Timeout | Peak RSS | Total Time |",
        "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    for name, st in summary.items():
        pct = 100.0 * st["passed"] / max(1, st["total"])
        lines.append(
            f"| `{name}` | **{st['passed']}/{st['total']}** ({pct:.1f}%) | "
            f"{st['false_accept']} | {st['false_reject']} | {st['decline']} | "
            f"{st['crash'] + st['timeout']} | {st['peak_rss_mb']:.1f} MB | {st['total_ms']/1000.0:.2f}s |"
        )
    lines.append("")
    first_name = checkers[0].name
    lines.append(f"## Category Breakdown (`{first_name}`)")
    lines.append("")
    lines.append("| Category | Passed | False Accept | False Reject | Decline | Crash/Timeout |")
    lines.append("| --- | ---: | ---: | ---: | ---: | ---: |")
    for cat, cst in sorted(summary[first_name]["by_category"].items()):
        lines.append(
            f"| `{cat}` | {cst['passed']}/{cst['total']} | {cst['false_accept']} | "
            f"{cst['false_reject']} | {cst['decline']} | {cst['crash']} |"
        )

    md = "\n".join(lines) + "\n"
    print(md)
    if args.md_out:
        args.md_out.write_text(md, encoding="utf-8")
    if args.json_out:
        args.json_out.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    primary = summary[first_name]
    # Hard fail on ANY false accept, false reject, or crash/timeout for primary target!
    return 1 if (primary["false_accept"] > 0 or primary["false_reject"] > 0 or primary["crash"] > 0 or primary["timeout"] > 0) else 0


if __name__ == "__main__":
    raise SystemExit(main())

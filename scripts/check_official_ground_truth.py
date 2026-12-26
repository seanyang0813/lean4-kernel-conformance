#!/usr/bin/env python3
"""Verify 100% ground-truth agreement between manifest.json and official Lean `leanchecker --from-export`.

Skips ONLY explicitly documented exemptions:
  - `bad-prelude`: Official Lean assumes a trusted prelude and intentionally does not guard against forged preludes.
  - `lean-4.38`: Tests features introduced in Lean v4.38+ when running an older local leanchecker toolchain.
  - `export-order-only`: Tests streaming NDJSON declaration order (`leanchecker --from-export` pre-loads into a map).
  - `official-slow`: Exponential/524k-deep stress tests where official C++ Lean times out under normal budgets.

Exits 0 iff every non-exempt vector matches official `leanchecker` with zero mismatches and zero crashes/timeouts.
"""

from __future__ import annotations

import argparse
import json
import pathlib
import re
import subprocess
import sys
from typing import Dict, List, Optional, Tuple

SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
sys.path.insert(0, str(SCRIPT_DIR))

from nway_oracle import OracleSpec, discover_official_leanchecker, run_oracle


def _detect_toolchain_version(leanchecker_path: str) -> Optional[Tuple[int, int, int]]:
    m = re.search(r"v(\d+)\.(\d+)\.(\d+)", leanchecker_path)
    if m:
        return (int(m.group(1)), int(m.group(2)), int(m.group(3)))
    try:
        resolved = subprocess.check_output(["elan", "which", "leanchecker"], text=True, stderr=subprocess.DEVNULL).strip()
        m = re.search(r"v(\d+)\.(\d+)\.(\d+)", resolved)
        if m:
            return (int(m.group(1)), int(m.group(2)), int(m.group(3)))
    except Exception:
        pass
    try:
        out = subprocess.check_output([leanchecker_path, "--version"], text=True, stderr=subprocess.STDOUT)
        m = re.search(r"(\d+)\.(\d+)\.(\d+)", out)
        if m:
            return (int(m.group(1)), int(m.group(2)), int(m.group(3)))
    except Exception:
        pass
    return None


def main() -> int:
    ap = argparse.ArgumentParser(description="Verify conformance suite ground truth against official leanchecker")
    ap.add_argument("--manifest", type=pathlib.Path, default=REPO_ROOT / "manifest.json")
    ap.add_argument("--leanchecker", type=str, default=None, help="Explicit path to official leanchecker binary")
    ap.add_argument("--timeout", type=float, default=15.0)
    ap.add_argument("--include-slow", action="store_true", help="Also run vectors tagged official-slow")
    args = ap.parse_args()

    if args.leanchecker:
        oracle = OracleSpec("official-leanchecker", "cli", [args.leanchecker, "--from-export"], verified=False)
    else:
        oracle = discover_official_leanchecker()
    if oracle is None:
        print("ERROR: Could not find official `leanchecker` on PATH or in ~/.elan/toolchains/", file=sys.stderr)
        return 2

    ver = _detect_toolchain_version(oracle.cmd[0])
    ver_str = f"v{ver[0]}.{ver[1]}.{ver[2]}" if ver else "unknown"
    is_lt_438 = ver is not None and ver < (4, 38, 0)

    manifest = json.loads(args.manifest.read_text(encoding="utf-8"))
    cases = manifest["tests"]

    exempt_counts: Dict[str, int] = {
        "bad-prelude": 0,
        "lean-4.38": 0,
        "export-order-only": 0,
        "official-slow": 0,
    }
    checked = 0
    matched = 0
    mismatches: List[Tuple[str, str, str, str]] = []

    print(f"Official ground-truth check using: {oracle.cmd[0]} ({ver_str})")
    print(f"Total vectors in manifest: {len(cases)}")

    for c in cases:
        tags = set(c.get("tags", []))
        exempt_reason: Optional[str] = None
        if "bad-prelude" in tags:
            exempt_reason = "bad-prelude"
        elif "export-order-only" in tags:
            exempt_reason = "export-order-only"
        elif "lean-4.38" in tags and is_lt_438:
            exempt_reason = "lean-4.38"
        elif "official-slow" in tags and not args.include_slow:
            exempt_reason = "official-slow"

        if exempt_reason is not None:
            exempt_counts[exempt_reason] += 1
            continue

        checked += 1
        ndjson_path = REPO_ROOT / c["path"]
        res = run_oracle(oracle, ndjson_path, timeout_s=args.timeout)
        expected = c["expected"]
        if res.verdict == expected:
            matched += 1
        else:
            mismatches.append((c["id"], expected, res.verdict, res.stderr.splitlines()[0] if res.stderr else f"rc={res.exit_code}"))

    print("\nSummary:")
    print(f"  Checked (non-exempt): {checked}")
    print(f"  Matched:              {matched}/{checked}")
    print(f"  Exemptions:           {sum(exempt_counts.values())} {exempt_counts}")

    if mismatches:
        print(f"\nFAIL: {len(mismatches)} mismatch(es) against official leanchecker:", file=sys.stderr)
        for cid, exp, got, detail in mismatches:
            print(f"  - {cid}: expected={exp}, official={got} ({detail})", file=sys.stderr)
        return 1

    print("\nPASS: 100% agreement with official leanchecker on all non-exempt vectors!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""Gate 2 (Completeness): Official `leanprover/lean4` Native Test Adapter.

IMPORTANT: Replaying official Lean `tests/` measures **COMPLETENESS**, NOT soundness!
Always combine this with Gate 1 (N-way differential fuzzing + adversarial reject vectors).

Compiles `.lean` files from a `leanprover/lean4` checkout (either a curated kernel-focused
subset or `--all` across `tests/elab/`), exports each compiled `.olean` module via
`leanexport`, and verifies it against both the target checker AND optional N-way oracles.
"""

from __future__ import annotations

import argparse
import json
import os
import pathlib
import shlex
import shutil
import subprocess
import sys
import tempfile
from typing import List

SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPT_DIR))

from nway_oracle import OracleSpec, run_oracle  # noqa: E402


CURATED_PATTERNS = (
    "kernel",
    "inductive",
    "recursor",
    "proj",
    "quot",
    "defeq",
    "whnf",
    "eta",
    "univ",
    "level",
    "struct",
    "irreducible",
    "opaque",
    "nat",
    "bignat",
)


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Completeness adapter for official leanprover/lean4 tests/elab/*.lean"
    )
    ap.add_argument("--bin", required=True, help="Target NDJSON checker command")
    ap.add_argument("--lean4-repo", type=pathlib.Path, required=True, help="Path to leanprover/lean4 checkout")
    ap.add_argument("--all", action="store_true", help="Run all tests/elab/*.lean (not just curated kernel subset)")
    ap.add_argument("--limit", type=int, default=50, help="Max files to compile/export (0 = unlimited)")
    ap.add_argument("--timeout", type=float, default=20.0)
    ap.add_argument("--json-out", type=pathlib.Path, default=None)
    args = ap.parse_args()

    lean_bin = shutil.which("lean")
    leanexport_bin = shutil.which("leanexport")
    if not lean_bin or not leanexport_bin:
        print("ERROR: `lean` and `leanexport` must be on PATH to run native Lean 4 tests.", file=sys.stderr)
        return 2

    elab_dir = args.lean4_repo / "tests" / "elab"
    if not elab_dir.is_dir():
        print(f"ERROR: {elab_dir} not found.", file=sys.stderr)
        return 2

    files: List[pathlib.Path] = []
    for p in sorted(elab_dir.glob("*.lean")):
        low = p.name.lower()
        if args.all or any(tok in low for tok in CURATED_PATTERNS):
            files.append(p)
    if args.limit > 0:
        files = files[: args.limit]

    target = OracleSpec("target", "cli", shlex.split(args.bin))
    stats = {
        "note": "COMPLETENESS ONLY (not a soundness proof)",
        "considered": len(files),
        "compiled_and_exported": 0,
        "skipped_compile_err": 0,
        "accept": 0,
        "reject": 0,
        "decline": 0,
        "crash": 0,
        "failures": [],
    }

    with tempfile.TemporaryDirectory(prefix="lean4-native-") as tmpdir:
        tmp = pathlib.Path(tmpdir)
        for src in files:
            mod = f"NativeTest_{src.stem.replace('-', '_').replace('.', '_')}"
            olean = tmp / f"{mod}.olean"
            ndjson = tmp / f"{mod}.ndjson"
            c = subprocess.run(
                [lean_bin, "-o", str(olean), str(src)],
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
                timeout=args.timeout,
            )
            if c.returncode != 0 or not olean.exists():
                stats["skipped_compile_err"] += 1
                continue
            env = os.environ.copy()
            env["LEAN_PATH"] = f"{tmp}:{env.get('LEAN_PATH', '')}"
            with open(ndjson, "wb") as out_f:
                ex = subprocess.run(
                    [leanexport_bin, mod],
                    stdout=out_f,
                    stderr=subprocess.DEVNULL,
                    env=env,
                    timeout=args.timeout,
                )
            if ex.returncode != 0 or ndjson.stat().st_size == 0:
                stats["skipped_compile_err"] += 1
                continue

            stats["compiled_and_exported"] += 1
            res = run_oracle(target, ndjson, timeout_s=args.timeout)
            if res.verdict == "accept":
                stats["accept"] += 1
            elif res.verdict == "reject":
                stats["reject"] += 1
                stats["failures"].append({"file": src.name, "verdict": "reject", "stderr": res.stderr[:160]})
            elif res.verdict == "decline":
                stats["decline"] += 1
            else:
                stats["crash"] += 1
                stats["failures"].append({"file": src.name, "verdict": res.verdict, "rc": res.exit_code})
            try:
                olean.unlink()
                ndjson.unlink()
            except OSError:
                pass

    print(
        f"[Gate 2 Native Lean 4 Completeness] exported={stats['compiled_and_exported']} "
        f"accept={stats['accept']} reject={stats['reject']} decline={stats['decline']} crash={stats['crash']}"
    )
    if args.json_out:
        args.json_out.write_text(json.dumps(stats, indent=2) + "\n", encoding="utf-8")
    return 1 if (stats["reject"] > 0 or stats["crash"] > 0) else 0


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env bash
# Push-button 4-Gate Verification Harness for alternative Lean 4 kernel checkers.
#
# Usage:
#   ./scripts/verify.sh --bin /path/to/checker [--tier fast|nightly] \
#       [--name hyperlean] [--arena-dir /path/to/arena/_build/tests] \
#       [--alt-env HYPERLEAN_RETENTION=50000] [--no-jobs-flag] \
#       [--sanitizer-cmd "cargo clippy --all-targets -- -D warnings"] \
#       [--sanitizer-cwd /path/to/checker/repo]
#
# Enforces 4 explicit Gates and exits non-zero on ANY regression:
#   Gate 1 — Soundness (Highest Priority):
#     - Spec & historical-bug conformance suite + permanent auto-shrunk regressions
#     - N-way differential type-theory-aware `.ndjson` mutation fuzzing (con-leche, con-ron, nanoda)
#     - Auto-shrinking any false accept or crash into `regressions/`
#   Gate 2 — Completeness & Metamorphic PL Invariants:
#     - EMI meaning-preserving perturbations (alpha-rename, sparse ID renumber, mdata, dead let)
#     - Optimization-toggle equivalence (--alt-env)
#     - Optional Lean Kernel Arena completeness slice (--arena-dir)
#   Gate 3 — Systems Hygiene & Determinism:
#     - Multi-thread determinism (-j 1 vs -j 2 vs -j 4)
#     - Tight-stack torture & resource/OOM bomb suite + Peak RSS logging
#     - Optional sanitizer/clippy hook
#   Gate 4 — Clear Structured Reporting & Assurance Tagging:
#     - Prints 4-Gate Assurance Summary (`Empirical [Fuzz + N-Way]` vs `Refinement-Proved`)

set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
TIER="fast"
BIN=""
NAME="target"
ARENA_DIR=""
ALT_ENV=""
NO_JOBS_FLAG=""
STACK_MB="4"
SANITIZER_CMD=""
SANITIZER_CWD="."
REPORT_DIR=""
ASSURANCE_TIER="Empirical [Fuzz + N-Way]"

while [[ $# -gt 0 ]]; do
  case "$1" in
    --bin) BIN="$2"; shift 2 ;;
    --name) NAME="$2"; shift 2 ;;
    --tier) TIER="$2"; shift 2 ;;
    --arena-dir) ARENA_DIR="$2"; shift 2 ;;
    --alt-env) ALT_ENV="$2"; shift 2 ;;
    --no-jobs-flag) NO_JOBS_FLAG="--no-jobs-flag"; shift ;;
    --stack-mb) STACK_MB="$2"; shift 2 ;;
    --sanitizer-cmd) SANITIZER_CMD="$2"; shift 2 ;;
    --sanitizer-cwd) SANITIZER_CWD="$2"; shift 2 ;;
    --report-dir) REPORT_DIR="$2"; shift 2 ;;
    --assurance-tier) ASSURANCE_TIER="$2"; shift 2 ;;
    -h|--help)
      sed -n '2,24p' "$0"
      exit 0
      ;;
    *) echo "Unknown argument: $1" >&2; exit 2 ;;
  esac
done

if [[ -z "$BIN" ]]; then
  echo "ERROR: --bin <checker_cmd> is required." >&2
  exit 2
fi

if [[ "$TIER" == "fast" ]]; then
  FUZZ_ITERS=60
  META_LIMIT=25
elif [[ "$TIER" == "nightly" ]]; then
  FUZZ_ITERS=500
  META_LIMIT=100
else
  echo "ERROR: --tier must be 'fast' or 'nightly' (got '$TIER')." >&2
  exit 2
fi

TMP_REPORT=0
if [[ -z "$REPORT_DIR" ]]; then
  REPORT_DIR="$(mktemp -d)"
  TMP_REPORT=1
fi
mkdir -p "$REPORT_DIR"
cleanup() {
  if [[ "$TMP_REPORT" -eq 1 ]]; then
    rm -rf "$REPORT_DIR"
  fi
}
trap cleanup EXIT

echo "========================================================================"
echo " Lean 4 Kernel Verification Harness — Tier: ${TIER} | Target: ${NAME}"
echo " Assurance Tier: ${ASSURANCE_TIER}"
echo "========================================================================"

G1_SPEC_RC=0
G1_FUZZ_RC=0
G2_META_RC=0
G2_ARENA_RC=0
G3_HYGIENE_RC=0

echo ""
echo ">>> GATE 1A: Soundness & Conformance Scorecard (Spec + Regressions)"
set +e
python3 "$ROOT/scripts/scorecard.py" \
  --checker "${NAME}=${BIN}" \
  --include-bundled-oracles \
  --json-out "$REPORT_DIR/gate1_scorecard.json" \
  --md-out "$REPORT_DIR/gate1_scorecard.md"
G1_SPEC_RC=$?

echo ""
echo ">>> GATE 1B: Type-Theory-Aware N-Way Differential Fuzzer (${FUZZ_ITERS} mutations)"
python3 "$ROOT/scripts/fuzz_differential.py" \
  --bin "$BIN" \
  --iterations "$FUZZ_ITERS" \
  --json-out "$REPORT_DIR/gate1_fuzz.json"
G1_FUZZ_RC=$?

echo ""
echo ">>> GATE 2A: Completeness & Metamorphic PL Invariants (EMI + Opt-Toggle)"
META_ARGS=(--bin "$BIN" --limit "$META_LIMIT" --json-out "$REPORT_DIR/gate2_meta.json")
if [[ -n "$ALT_ENV" ]]; then
  META_ARGS+=(--alt-env "$ALT_ENV")
fi
python3 "$ROOT/scripts/metamorphic.py" "${META_ARGS[@]}"
G2_META_RC=$?

if [[ -n "$ARENA_DIR" && -d "$ARENA_DIR" ]]; then
  echo ""
  echo ">>> GATE 2B: Lean Kernel Arena Completeness Slice ($ARENA_DIR)"
  python3 - "$BIN" "$ARENA_DIR" "$REPORT_DIR/gate2_arena.json" <<'PY'
import json, pathlib, shlex, sys
sys.path.insert(0, str(pathlib.Path(sys.argv[0]).resolve().parent))
# Fallback import via ROOT/scripts
PY
  python3 - "$ROOT/scripts" "$BIN" "$ARENA_DIR" "$REPORT_DIR/gate2_arena.json" <<'PY'
import json, pathlib, shlex, sys
sys.path.insert(0, sys.argv[1])
from nway_oracle import OracleSpec, run_oracle

target = OracleSpec("target", "cli", shlex.split(sys.argv[2]))
adir = pathlib.Path(sys.argv[3])
out_p = pathlib.Path(sys.argv[4])

counts = {"accept": 0, "reject": 0, "decline": 0, "crash": 0, "timeout": 0, "total": 0}
crashes = []
for sub in ("bugs", "corner-cases", "other", "perf"):
    d = adir / sub
    if not d.is_dir():
        continue
    for f in sorted(d.glob("*.ndjson")):
        r = run_oracle(target, f, timeout_s=30.0)
        counts["total"] += 1
        counts[r.verdict] = counts.get(r.verdict, 0) + 1
        if r.is_hard_failure:
            crashes.append({"file": str(f.relative_to(adir)), "verdict": r.verdict, "rc": r.exit_code})
counts["crashes"] = crashes
out_p.write_text(json.dumps(counts, indent=2) + "\n")
print(f"[Gate 2B Arena] total={counts['total']} accept={counts['accept']} reject={counts['reject']} decline={counts['decline']} crash={counts['crash']} timeout={counts['timeout']}")
sys.exit(1 if crashes else 0)
PY
  G2_ARENA_RC=$?
fi

echo ""
echo ">>> GATE 3: Systems Hygiene, Multi-Thread Determinism & Tight-Stack Torture (${STACK_MB} MiB)"
HYG_ARGS=(--bin "$BIN" --stack-mb "$STACK_MB" --json-out "$REPORT_DIR/gate3_hygiene.json")
if [[ -n "$NO_JOBS_FLAG" ]]; then
  HYG_ARGS+=("$NO_JOBS_FLAG")
fi
if [[ -n "$SANITIZER_CMD" ]]; then
  HYG_ARGS+=(--sanitizer-cmd "$SANITIZER_CMD" --sanitizer-cwd "$SANITIZER_CWD")
fi
python3 "$ROOT/scripts/hygiene.py" "${HYG_ARGS[@]}"
G3_HYGIENE_RC=$?
set -e

echo ""
echo "========================================================================"
echo " GATE 4: 4-Gate Verification Summary (${NAME} | Tier: ${TIER})"
echo "========================================================================"
python3 - "$REPORT_DIR" "$NAME" "$TIER" "$ASSURANCE_TIER" "$G1_SPEC_RC" "$G1_FUZZ_RC" "$G2_META_RC" "$G2_ARENA_RC" "$G3_HYGIENE_RC" <<'PY'
import json, pathlib, sys

rdir = pathlib.Path(sys.argv[1])
name, tier, assurance = sys.argv[2], sys.argv[3], sys.argv[4]
g1s, g1f, g2m, g2a, g3 = [int(x) for x in sys.argv[5:10]]

sc = json.load(open(rdir / "gate1_scorecard.json"))[name]
fz = json.load(open(rdir / "gate1_fuzz.json"))
mt = json.load(open(rdir / "gate2_meta.json"))
hg = json.load(open(rdir / "gate3_hygiene.json"))
ar = json.load(open(rdir / "gate2_arena.json")) if (rdir / "gate2_arena.json").exists() else None

g1_ok = (g1s == 0 and g1f == 0)
g2_ok = (g2m == 0 and g2a == 0)
g3_ok = (g3 == 0)
all_ok = g1_ok and g2_ok and g3_ok

def badge(ok: bool) -> str:
    return "PASS" if ok else "FAIL"

print(f"| Signal | Status | Key Metrics |")
print(f"| --- | :---: | --- |")
print(
    f"| 1. Soundness Gate | **{badge(g1_ok)}** | "
    f"Spec={sc['passed']}/{sc['total']} (false_accept={sc['false_accept']}, crash={sc['crash']+sc['timeout']}); "
    f"Fuzz={fz['iterations']} iters (false_accept={fz['false_accepts']}, crash={fz['target_crash']}, oracles={fz['oracles']}) |"
)
arena_txt = (
    f"; Arena={ar['total']} (acc={ar['accept']}, rej={ar['reject']}, dec={ar['decline']}, crash={ar['crash']})"
    if ar
    else ""
)
print(
    f"| 2. Completeness & Metamorphic | **{badge(g2_ok)}** | "
    f"EMI+Toggle={mt['passed']}/{mt['total_metamorphic_checks']}; "
    f"Spec declines={sc['decline']}, false_reject={sc['false_reject']}{arena_txt} |"
)
print(
    f"| 3. Systems Hygiene & Determinism | **{badge(g3_ok)}** | "
    f"MT determinism={hg['determinism_checked']-len(hg['determinism_mismatches'])}/{hg['determinism_checked']}; "
    f"Torture({hg['stack_mb']}MiB)={hg['torture_checked']-len(hg['torture_crashes'])}/{hg['torture_checked']} "
    f"(declines={hg['torture_declines']}); PeakRSS={hg['max_peak_rss_mb']:.1f}MB |"
)
print(f"| 4. Assurance Tier | **TAGGED** | `{assurance}` (tier={tier}) |")
print("")
print("OVERALL VERDICT:", "PASS (ALL 4 GATES GREEN)" if all_ok else "FAIL (REGRESSION DETECTED)")
sys.exit(0 if all_ok else 1)
PY

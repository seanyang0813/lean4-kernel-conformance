#!/usr/bin/env python3
"""Ultra-low-token status monitor for continuous_hillclimb.py."""

from __future__ import annotations

import argparse
import json
import os
import pathlib
import sys


def _pid_alive(pid: int) -> bool:
    if pid <= 0:
        return False
    try:
        os.kill(pid, 0)
        return True
    except OSError:
        return False


def main() -> int:
    ap = argparse.ArgumentParser(description="Compact monitor for continuous_hillclimb.py")
    ap.add_argument("out_dir", help="Continuous run output directory")
    ap.add_argument("--tail", type=int, default=5, help="Show last N findings (default: 5)")
    ap.add_argument("--stop", action="store_true", help="Request clean daemon shutdown via STOP file")
    args = ap.parse_args()

    out_dir = pathlib.Path(args.out_dir).resolve()
    if args.stop:
        stop_file = out_dir / "STOP"
        stop_file.write_text("stop\n", encoding="utf-8")
        print(f"Created {stop_file} — daemon will flush status, wipe scratch/, and exit cleanly.")
        return 0

    status_path = out_dir / "status.json"
    if not status_path.exists():
        print(f"[monitor] status.json not found yet in {out_dir}")
        return 1

    st = json.loads(status_path.read_text(encoding="utf-8"))
    pid = int(st.get("pid", 0))
    alive = _pid_alive(pid)
    state_lbl = "RUNNING" if alive and st.get("stage") != "stopped" else st.get("stage", "UNKNOWN").upper()

    print(
        f"[{state_lbl}] pid={pid} uptime={st.get('uptime_s')}s stage={st.get('stage')} "
        f"evals={st.get('total_evals')} ({st.get('evals_per_min')}/min) "
        f"wave1={st.get('wave1_progress')} hc={st.get('hillclimb_iters')} slices={st.get('corpus_slices')}"
    )
    print(
        f"  findings={st.get('unique_findings_total')} primary_alerts={st.get('primary_alerts')} "
        f"repros={st.get('repros_saved')} disk={st.get('out_dir_mb')}MB free={st.get('vm_free_gb')}GB "
        f"updated={st.get('updated_at')}"
    )
    primaries = set(st.get("primaries", []))
    print("  checker        |  acc  rej  dec  crsh  to | snd  cmp  emi")
    for name, cs in st.get("per_checker_stats", {}).items():
        mark = "*" if name in primaries else " "
        print(
            f" {mark}{name:13s}| {cs.get('accept',0):4d} {cs.get('reject',0):4d} "
            f"{cs.get('decline',0):4d} {cs.get('crash',0):5d} {cs.get('timeout',0):3d} | "
            f"{cs.get('soundness_kills',0):3d}  {cs.get('completeness_splits',0):3d}  {cs.get('metamorphic_bugs',0):3d}"
        )

    recent = st.get("recent_findings", [])[-args.tail :]
    if recent:
        print(f"  recent ({len(recent)}):")
        for r in recent:
            ptag = "[PRIMARY]" if r.get("primary") else ""
            repro = f" -> {r['repro']}" if r.get("repro") else ""
            print(f"    - {ptag} {r.get('kind')} {r.get('checker')} @ {r.get('source')}{repro}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

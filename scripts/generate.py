#!/usr/bin/env python3
"""Deterministically generate all `vectors/<category>/<id>.ndjson` files and `manifest.json`."""

from __future__ import annotations

import hashlib
import json
import pathlib
import shutil
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from generator.suites import all_test_cases  # noqa: E402


def main() -> int:
    vectors_dir = ROOT / "vectors"
    if vectors_dir.exists():
        shutil.rmtree(vectors_dir)
    vectors_dir.mkdir(parents=True, exist_ok=True)

    cases = all_test_cases()
    manifest_entries = []
    by_cat: dict[str, dict[str, int]] = {}

    for c in cases:
        cat_dir = vectors_dir / c.category
        cat_dir.mkdir(parents=True, exist_ok=True)
        payload = c.build()
        rel_path = f"vectors/{c.category}/{c.id}.ndjson"
        out_path = ROOT / rel_path
        out_path.write_text(payload, encoding="utf-8")
        sha = hashlib.sha256(payload.encode("utf-8")).hexdigest()[:16]
        manifest_entries.append(
            {
                "id": c.id,
                "category": c.category,
                "path": rel_path,
                "expected": c.expected,
                "origin": c.origin,
                "spec_rule": c.spec_rule,
                "description": c.description,
                "tags": list(c.tags),
                "bytes": len(payload.encode("utf-8")),
                "lines": payload.count("\n"),
                "sha256_16": sha,
            }
        )
        stat = by_cat.setdefault(c.category, {"accept": 0, "reject": 0})
        stat[c.expected] += 1

    manifest = {
        "schema_version": "1.0",
        "export_format": "lean4export 3.1.0",
        "total": len(manifest_entries),
        "accept": sum(1 for e in manifest_entries if e["expected"] == "accept"),
        "reject": sum(1 for e in manifest_entries if e["expected"] == "reject"),
        "categories": by_cat,
        "tests": manifest_entries,
    }
    (ROOT / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(
        f"Generated {manifest['total']} vectors ({manifest['accept']} accept, {manifest['reject']} reject) "
        f"across {len(by_cat)} categories -> manifest.json"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

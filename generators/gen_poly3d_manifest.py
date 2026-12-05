#!/usr/bin/env python3
# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Zero-Copy `Poly3D` Shard & Leaf Inventory / Manifest Builder for YuQ9 Slabs `00..36`.

Audits all `37 / 37` slabs directly from `q9_cover.json.gz` + local `YuQ9/Interior/Slab*Poly3D/`
(ZERO remote SSH, ZERO file copying!), and can be run directly on a large-disk workstation
to emit the exact `poly3d_manifest.json` needed by `gen_int_assembly.py --stage poly3d`!
"""
from __future__ import annotations

import argparse
import gzip
import json
import re
import time
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
INT_DIR = ROOT / "YuQ9" / "Interior"
OLEAN_DIR = ROOT / ".lake" / "build" / "lib" / "lean" / "YuQ9" / "Interior"
COVER_GZ = Path(__file__).resolve().parent.parent / "refs" / "q9_audit_bundle" / "q9_cover.json.gz"

_RE_LEAF_ID = re.compile(r"def leaf(\d+)_cm1_spec\b")


def scan_poly3d_dir(poly_dir: Path, ole_dir: Path) -> dict[str, Any]:
    lean_files = sorted(poly_dir.glob("S*.lean")) if poly_dir.exists() else []
    ole_files = sorted(ole_dir.glob("S*.olean")) if ole_dir.exists() else []
    shards: list[dict[str, Any]] = []
    total_lids = 0
    for lf in lean_files:
        txt = lf.read_text(errors="ignore")
        lids = sorted({int(m.group(1)) for m in _RE_LEAF_ID.finditer(txt)})
        if not lids:
            sub_dir = poly_dir / lf.stem
            if sub_dir.is_dir():
                sub_lids: set[int] = set()
                for pf in sorted(sub_dir.glob("P*.lean")):
                    ptxt = pf.read_text(errors="ignore")
                    for m in _RE_LEAF_ID.finditer(ptxt):
                        sub_lids.add(int(m.group(1)))
                lids = sorted(sub_lids)
        total_lids += len(lids)
        shards.append({"name": lf.stem, "lids": lids, "has_olean": (ole_dir / f"{lf.stem}.olean").exists()})
    return {
        "n_lean": len(lean_files),
        "n_olean": len(ole_files),
        "has_umbrella_lean": (poly_dir.parent / f"{poly_dir.name}.lean").exists(),
        "has_umbrella_olean": (ole_dir.parent / f"{ole_dir.name}.olean").exists(),
        "total_lean_lids": total_lids,
        "shards": shards,
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--cover", type=Path, default=COVER_GZ)
    ap.add_argument("--int-dir", type=Path, default=INT_DIR)
    ap.add_argument("--olean-dir", type=Path, default=OLEAN_DIR)
    ap.add_argument("--out", type=Path, default=ROOT / "generators" / "poly3d_local_audit.json")
    ap.add_argument("--include-shards", action="store_true", help="Include per-shard lid lists (for the large-disk workstation manifest)")
    args = ap.parse_args()

    t0 = time.time()
    with gzip.open(args.cover, "rt") as f:
        cov = json.load(f)

    # Count std vs smooth certified leaves per slab from q9_cover.json.gz
    by_slab: dict[int, dict[str, Any]] = {}
    for k, s in enumerate(cov["slabs"]):
        cnt = {"std_leaves": 0, "smooth_leaves": 0, "excl_non_fourier": 0, "excl_fourier": 0}

        def walk(nd: dict[str, Any]) -> None:
            st = nd.get("status")
            if st == "split":
                for ch in nd["children"]:
                    walk(ch)
            elif st == "certified":
                cert = nd["cert"]
                if cert.get("exp_y") or cert.get("erf_lin"):
                    cnt["smooth_leaves"] += 1
                else:
                    cnt["std_leaves"] += 1
            elif nd.get("excl_kind") == "fourier_w1d" or nd.get("reason") == "fourier_w1d":
                cnt["excl_fourier"] += 1
            else:
                cnt["excl_non_fourier"] += 1

        for root in s["roots"]:
            walk(root["tree"])
        by_slab[k] = {"r": s.get("r", []), **cnt}

    report: dict[str, Any] = {"generated_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), "slabs": {}}
    tot_std = tot_lean = tot_ole = 0
    print(f"{'Slab':>4} {'StdLvs':>7} {'SmLvs':>6} {'S*.lean':>8} {'S*.olean':>9} {'LeanLids':>9} {'Umbr':>5}")
    print("-" * 56)
    for k in range(37):
        tag = f"Slab{k:02d}"
        info = by_slab[k]
        scan = scan_poly3d_dir(args.int_dir / f"{tag}Poly3D", args.olean_dir / f"{tag}Poly3D")
        tot_std += info["std_leaves"]
        tot_lean += scan["n_lean"]
        tot_ole += scan["n_olean"]
        umbr = ("O" if scan["has_umbrella_olean"] else "-") + ("L" if scan["has_umbrella_lean"] else "-")
        print(
            f"{k:02d}   {info['std_leaves']:7d} {info['smooth_leaves']:6d} "
            f"{scan['n_lean']:8d} {scan['n_olean']:9d} {scan['total_lean_lids']:9d}   {umbr}"
        )
        entry = {**info, **{kk: vv for kk, vv in scan.items() if kk != "shards" or args.include_shards}}
        report["slabs"][tag] = entry

    print("-" * 56)
    print(f"TOT  {tot_std:7d} {'':6s} {tot_lean:8d} {tot_ole:9d}   ({time.time() - t0:.1f}s)")
    args.out.write_text(json.dumps(report, indent=2))
    print(f"Wrote {args.out}")


if __name__ == "__main__":
    main()

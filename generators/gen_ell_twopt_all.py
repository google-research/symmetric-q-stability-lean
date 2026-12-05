#!/usr/bin/env python3
# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""
Emit `YuQ9/Ell/EllTwoPtAll.lean` wiring all completed `YuQ9.Ell.TwoPtFast.R<Tag>.EllR<Tag>TwoPt`
theorems cleanly into `YuQ9.Interior.EllAnchor.EllAnchorTwoPtHyp` and `All48EllTwoPtHyp`.

Usage:
  # Emit wiring for whichever of the 48 anchors have compiled `EllR<Tag>TwoPt.olean` (or `--all`):
  python3 generators/gen_ell_twopt_all.py --all --out YuQ9/Ell/EllTwoPtAll.lean
  python3 generators/gen_ell_twopt_all.py --tags r0465,r0778 --out YuQ9/Ell/EllTwoPtPilot.lean
"""

from __future__ import annotations

import argparse
import os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

ALL_48_ANCHORS = [
    "r0465", "r0495", "r0514", "r0530", "r0542", "r0548", "r0556", "r0564", "r0572",
    "r05760", "r0580", "r05840", "r0588", "r05920", "r0596", "r06000", "r0604", "r06080",
    "r0612", "r06160", "r0620", "r06245", "r0629", "r06330", "r0637", "r06410", "r0645",
    "r06490", "r0653", "r06570", "r0661", "r06650", "r0669", "r06725", "r0676", "r06815",
    "r0687", "r06925", "r0698", "r07040", "r0710", "r07165", "r0723", "r07305", "r0738",
    "r07470", "r0756", "r0778",
]


def tag_to_camel(tag: str) -> str:
    return "R" + tag[1:]


def emit_wiring(tags: list[str], out_path: str) -> None:
    lines = ["import YuQ9.Ell.EllTwoPtBridgeSpec"]
    for t in tags:
        ct = tag_to_camel(t)
        lines.append(f"import YuQ9.Ell.TwoPtFast.{ct}.Ell{ct}TwoPt")
    lines += [
        "",
        f"/-! Auto-generated unconditional Stage-2 `EllAnchorTwoPtHyp` wiring ({len(tags)} / 48 anchors). -/",
        "",
        "set_option autoImplicit false",
        "",
        "namespace YuQ9.Ell.TwoPtAll",
        "",
        "open YuQ9.Ell",
        "open YuQ9.Ell.TwoPtBridge",
        "open YuQ9.Interior.EllAnchor",
        "",
    ]
    for t in tags:
        ct = tag_to_camel(t)
        lines.append(f"theorem ellAnchorTwoPtHyp_{t}_uncond : EllAnchorTwoPtHyp .{t} :=")
        lines.append(f"  ellAnchorTwoPtHyp_{t}_of_twoPt Ell{ct}_twoPointValid")
        lines.append("")
    if set(tags) == set(ALL_48_ANCHORS):
        lines.append("/-- **100% Unconditional Stage-2 `TwoPointValid` across ALL `48 / 48` needed anchors!** -/")
        lines.append("theorem all48EllTwoPtHyp_uncond : All48EllTwoPtHyp where")
        for t in ALL_48_ANCHORS:
            lines.append(f"  {t:6s} := ellAnchorTwoPtHyp_{t}_uncond")
        lines.append("")
    lines.append("end YuQ9.Ell.TwoPtAll\n")
    with open(out_path, "w") as f:
        f.write("\n".join(lines))
    print(f"Wrote {out_path} ({len(tags)} anchors, {len(lines)} lines)")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--all", action="store_true", help="Emit wiring for all 48 anchors")
    ap.add_argument("--tags", default="", help="Comma-separated anchor tags")
    ap.add_argument("--out", default=os.path.join(ROOT, "YuQ9", "Ell", "EllTwoPtAll.lean"))
    args = ap.parse_args()
    if args.all:
        tags = list(ALL_48_ANCHORS)
    elif args.tags:
        tags = [x.strip() for x in args.tags.split(",") if x.strip()]
    else:
        # Auto-detect built .oleans
        tags = [
            t for t in ALL_48_ANCHORS
            if os.path.exists(os.path.join(ROOT, ".lake", "build", "lib", "lean", "YuQ9", "Ell", "TwoPtFast", tag_to_camel(t), f"Ell{tag_to_camel(t)}TwoPt.olean"))
        ]
    emit_wiring(tags, args.out)


if __name__ == "__main__":
    main()

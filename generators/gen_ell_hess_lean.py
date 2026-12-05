#!/usr/bin/env python3
# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""
Generate pure-Init Lean 4 2D Global Hessian certificates (`YuQ9.Ell.Hess2DTree`)
from `refs/q9_audit_bundle/anchors/phi_ell_cert_*.json`.

Usage:
  # Audit all mid-r anchors (exact leaf counts, depth, tail params):
  python3 generators/gen_ell_hess_lean.py --audit-all-midr

  # Emit Lean certificate for r0637 (single file or sharded):
  python3 generators/gen_ell_hess_lean.py \
      --anchor refs/q9_audit_bundle/anchors/phi_ell_cert_r0637.json \
      --mod-prefix EllR0637Hess \
      --shards 4
"""

from __future__ import annotations

import argparse
import glob
import json
import math
import os
import sys
import time
from fractions import Fraction as Q
from typing import List, Tuple, Union

from flint import arb, ctx

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ELL_DIR = os.path.join(ROOT, "YuQ9", "Ell")

HALF = arb("0.5")


def q_to_arb(q: Q) -> arb:
    return arb(q.numerator) / arb(q.denominator)


def q_to_lean(q: Q) -> str:
    n, d = q.numerator, q.denominator
    if n < 0:
        return f"(({n}), {d})"
    return f"({n}, {d})"


def load_anchor_spec(path: str) -> dict:
    with open(path) as f:
        data = json.load(f)
    sp = data["spec"]
    params = data["params"]
    gh = params["global_hess"]
    return {
        "path": path,
        "r": Q(sp["r"]),
        "c": Q(sp["c"]),
        "r0": Q(sp["r0"]),
        "r1": Q(sp["r1"]),
        "r_sb": Q(params["r_sb_hi"]),
        "au": Q(sp["au"]),
        "av": Q(sp["av"]),
        "d": Q(sp["d"]),
        "eps": Q(sp["eps"]),
        "R0": Q(gh["R0"]),
        "U0": Q(gh["U0"]),
        "V0": Q(gh["V0"]),
        "ref_nodes": gh.get("nodes", 0),
        "total_proc": data.get("total_proc", 0),
    }


def eval_tilde_uv_arb(
    ui: arb,
    vi: arb,
    r0: arb,
    delta: arb,
    au: arb,
    av: arb,
    d: arb,
    d2: arb,
    auav: arb,
    apd2: arb,
    amd2: arb,
):
    u2 = ui * ui
    v2 = vi * vi
    R2 = au * u2 + av * v2 + d2
    R = R2.sqrt()
    invR = arb(1) / R
    invR3 = arb(1) / (R2 * R)
    ex = (-(R - d)).exp()
    dex = delta * ex
    rho = r0 + dex
    rho2 = rho * rho
    s2 = 1 - rho2
    invS2 = arb(1) / s2
    auu = au * ui
    avv = av * vi
    sx = (auu + avv) * invR
    sy = (auu - avv) * invR
    upv = ui + vi
    umv = ui - vi
    x = upv * HALF
    y = umv * HALF
    sxx = (auav * (umv * umv) + apd2) * invR3
    syy = (auav * (upv * upv) + apd2) * invR3
    sxy = (auav * (v2 - u2) + amd2) * invR3
    x2py2 = (u2 + v2) * HALF
    xy = (u2 - v2) * (HALF * HALF)
    K = (rho * s2 - rho * x2py2 - (1 + rho2) * xy) * (invS2 * invS2)
    xp = (x + rho * y) * invS2
    yp = (y + rho * x) * invS2
    sx2 = sx * sx
    sy2 = sy * sy
    sxsy = sx * sy
    Kdex = K * dex
    At = r0 + dex * (1 - (2 * xp - x) * sx - (sx2 - sxx) - Kdex * sx2)
    Bt = r0 + dex * (1 - (2 * yp - y) * sy - (sy2 - syy) - Kdex * sy2)
    Ct = 1 + dex * (-xp * sy - yp * sx - (sxsy - sxy) - Kdex * sxsy)
    return At, Bt, Ct


# Tree node representation:
#   "T" (tail), "L" (leaf), ("U", lo, hi), ("V", lo, hi)
TreeNode = Union[str, Tuple[str, "TreeNode", "TreeNode"]]


def build_hess_tree(
    spec: dict, ul: Q, uh: Q, vl: Q, vh: Q, dps: int = 24
) -> Tuple[TreeNode, dict]:
    """Build adaptive 2D binary split tree matching `YuQ9.Ell.checkHess2DTreeAux` verbatim.

    Uses `dps=24` (~80 bits), strictly more conservative than Lean's 96-bit `Ball96` arithmetic,
    guaranteeing that every generated leaf passes `decide +kernel` in Lean on the first try.
    """
    old_dps = ctx.dps
    ctx.dps = dps
    try:
        r_a = q_to_arb(spec["r"])
        r2_a = r_a * r_a
        r0_a = q_to_arb(spec["r0"])
        r1_a = q_to_arb(spec["r1"])
        delta_a = r1_a - r0_a
        au_a = q_to_arb(spec["au"])
        av_a = q_to_arb(spec["av"])
        d_a = q_to_arb(spec["d"])
        d2_a = d_a * d_a
        auav_a = au_a * av_a
        apd2_a = (au_a + av_a) * d2_a
        amd2_a = (au_a - av_a) * d2_a
        R0_a = q_to_arb(spec["R0"])
        R0Sq_a = R0_a * R0_a
        au_q = spec["au"]
        av_q = spec["av"]

        stats = {"leaves": 0, "tails": 0, "splits": 0, "max_depth": 0}

        def rec(u0: Q, u1: Q, v0: Q, v1: Q, depth: int) -> TreeNode:
            if depth > stats["max_depth"]:
                stats["max_depth"] = depth
            ui = q_to_arb(u0).union(q_to_arb(u1))
            vi = q_to_arb(v0).union(q_to_arb(v1))

            # Fast tail check: R0^2 <= au*u^2 + av*v^2 + d^2
            R2 = au_a * (ui * ui) + av_a * (vi * vi) + d2_a
            if bool(R0Sq_a <= R2):
                stats["tails"] += 1
                return "T"

            # Direct leaf check matching `checkHess2DLeaf`
            At, Bt, Ct = eval_tilde_uv_arb(
                ui, vi, r0_a, delta_a, au_a, av_a, d_a, d2_a, auav_a, apd2_a, amd2_a
            )
            if bool(At > 0) and bool(Bt > 0) and bool(Ct > 0):
                if bool(r2_a * (Ct * Ct) < At * Bt):
                    stats["leaves"] += 1
                    return "L"

            if depth > 40:
                raise RuntimeError(
                    f"Depth > 40 at u=[{u0},{u1}] v=[{v0},{v1}] "
                    f"At={At} Bt={Bt} Ct={Ct}"
                )

            stats["splits"] += 1
            if (u1 - u0) * au_q >= (v1 - v0) * av_q:
                um = (u0 + u1) / 2
                lo = rec(u0, um, v0, v1, depth + 1)
                hi = rec(um, u1, v0, v1, depth + 1)
                return ("U", lo, hi)
            else:
                vm = (v0 + v1) / 2
                lo = rec(u0, u1, v0, vm, depth + 1)
                hi = rec(u0, u1, vm, v1, depth + 1)
                return ("V", lo, hi)

        tree = rec(ul, uh, vl, vh, 0)
        return tree, stats
    finally:
        ctx.dps = old_dps


def tree_size(node: TreeNode) -> int:
    if isinstance(node, str):
        return 1
    return 1 + tree_size(node[1]) + tree_size(node[2])


def format_tree_expr(node: TreeNode) -> str:
    if node == "T":
        return "T"
    if node == "L":
        return "L"
    tag, lo, hi = node
    return f"({tag} {format_tree_expr(lo)} {format_tree_expr(hi)})"


def emit_tree_with_subdefs(node: TreeNode, chunk_limit: int = 250) -> Tuple[List[str], str]:
    """Break a large tree into `private def s_k : Hess2DTree := ...` chunks so Lean's
    parser/elaborator stays shallow and fast."""
    defs: List[str] = []

    def lower(n: TreeNode) -> str:
        if isinstance(n, str):
            return n
        sz = tree_size(n)
        if sz <= chunk_limit:
            return format_tree_expr(n)
        tag, lo, hi = n
        e_lo = lower(lo)
        e_hi = lower(hi)
        # If child expression itself is big enough to wrap, bind it
        if len(e_lo) > 80:
            name = f"s{len(defs)}"
            defs.append(f"private def {name} : Hess2DTree := {e_lo}")
            e_lo = name
        if len(e_hi) > 80:
            name = f"s{len(defs)}"
            defs.append(f"private def {name} : Hess2DTree := {e_hi}")
            e_hi = name
        return f"({tag} {e_lo} {e_hi})"

    root_expr = lower(node)
    return defs, root_expr


def spec_to_lean_def(name: str, spec: dict) -> str:
    return "\n".join(
        [
            f"def {name} : EllSpecQ where",
            f"  r := {q_to_lean(spec['r'])}",
            f"  r_ell0 := {q_to_lean(spec['r0'])}",
            f"  r_ell1 := {q_to_lean(spec['r1'])}",
            f"  r_sb := {q_to_lean(spec['r_sb'])}",
            f"  c_ell := {q_to_lean(spec['c'])}",
            f"  a_u := {q_to_lean(spec['au'])}",
            f"  a_v := {q_to_lean(spec['av'])}",
            f"  d_ell := {q_to_lean(spec['d'])}",
            f"  eps := {q_to_lean(spec['eps'])}",
        ]
    )


def leaf_count(node: TreeNode) -> int:
    if isinstance(node, str):
        return 1
    return leaf_count(node[1]) + leaf_count(node[2])


def balanced_shard_tree(
    node: TreeNode, ul: Q, uh: Q, vl: Q, vh: Q, n_shards: int, max_leaves_per_shard: int = 0
):
    """Split the full `Hess2DTree` along its heaviest internal splits into balanced sub-rectangles.
    If `max_leaves_per_shard > 0`, splits until every shard has `<= max_leaves_per_shard` leaves;
    otherwise splits until `len(leaves) == n_shards`."""
    # Dispatch node: either ["L", idx, ul, uh, vl, vh, subtree]
    # or ["U", cut_q, left_disp, right_disp] or ["V", cut_q, left_disp, right_disp]
    root = ["L", 0, ul, uh, vl, vh, node]
    leaves = [root]

    while True:
        # Pick the leaf with largest leaf_count that is splittable
        best_i = -1
        best_c = 1
        for i, lf in enumerate(leaves):
            sub = lf[6]
            if not isinstance(sub, str):
                c = leaf_count(sub)
                if c > best_c:
                    best_c = c
                    best_i = i
        if best_i < 0:
            break
        if max_leaves_per_shard > 0:
            if best_c <= max_leaves_per_shard and len(leaves) >= max(1, n_shards):
                break
        else:
            if len(leaves) >= n_shards:
                break
        lf = leaves.pop(best_i)
        _, u0, u1, v0, v1, sub = lf[1], lf[2], lf[3], lf[4], lf[5], lf[6]
        tag, lo, hi = sub
        if tag == "U":
            um = (u0 + u1) / 2
            l_node = ["L", 0, u0, um, v0, v1, lo]
            r_node = ["L", 0, um, u1, v0, v1, hi]
            lf[:] = ["U", um, l_node, r_node]
        else:
            vm = (v0 + v1) / 2
            l_node = ["L", 0, u0, u1, v0, vm, lo]
            r_node = ["L", 0, u0, u1, vm, v1, hi]
            lf[:] = ["V", vm, l_node, r_node]
        leaves.append(l_node)
        leaves.append(r_node)

    # Number leaves in DFS order
    ordered = []

    def number(d):
        if d[0] == "L":
            d[1] = len(ordered)
            ordered.append(d)
        else:
            number(d[2])
            number(d[3])

    number(root)
    return root, ordered


def emit_anchor_hess(
    spec: dict,
    mod_prefix: str,
    n_shards: int,
    out_dir: str,
    dps: int = 18,
    mod_root: str = "YuQ9.Ell",
    quiet: bool = False,
    max_leaves_per_shard: int = 900,
):
    os.makedirs(out_dir, exist_ok=True)
    t0 = time.time()
    full_tree, full_st = build_hess_tree(spec, -spec["U0"], Q(0), -spec["V0"], Q(0), dps=dps)
    if n_shards <= 0:
        disp_root, ordered_shards = balanced_shard_tree(
            full_tree, -spec["U0"], Q(0), -spec["V0"], Q(0), 2, max_leaves_per_shard=max_leaves_per_shard
        )
    else:
        disp_root, ordered_shards = balanced_shard_tree(
            full_tree, -spec["U0"], Q(0), -spec["V0"], Q(0), n_shards
        )

    # First emit pure-Init spec & header shard (tiny, shared by all rect shards)
    spec_mod = f"{mod_prefix}Spec"
    spec_path = os.path.join(out_dir, f"{spec_mod}.lean")
    spec_lines = [
        "import YuQ9.Ell.EllHessEval",
        "",
        f"/-! Pure-`Init` anchor spec & header certificate for `{mod_prefix}`. -/",
        "",
        "namespace YuQ9.Ell",
        "",
        spec_to_lean_def(f"{mod_prefix}_spec", spec),
        "",
        f"def {mod_prefix}_R0 : QPair := {q_to_lean(spec['R0'])}",
        f"def {mod_prefix}_U0 : QPair := {q_to_lean(spec['U0'])}",
        f"def {mod_prefix}_V0 : QPair := {q_to_lean(spec['V0'])}",
        "",
        f"theorem {mod_prefix}_header_ok :",
        f"    checkEllHessHeader {mod_prefix}_spec {mod_prefix}_R0 {mod_prefix}_U0 {mod_prefix}_V0 = true := by",
        "  decide +kernel",
        "",
        "end YuQ9.Ell",
        "",
    ]
    with open(spec_path, "w") as f:
        f.write("\n".join(spec_lines))

    shard_mods = []
    shard_paths = []
    max_lc = 0
    for d in ordered_shards:
        idx, ul, uh, vl, vh, tree = d[1], d[2], d[3], d[4], d[5], d[6]
        lc = leaf_count(tree)
        if lc > max_lc:
            max_lc = lc
        defs, root_expr = emit_tree_with_subdefs(tree, chunk_limit=200)
        smod = f"{mod_prefix}Data{idx}"
        shard_mods.append(smod)
        spath = os.path.join(out_dir, f"{smod}.lean")
        shard_paths.append(spath)
        lines = [
            f"import {mod_root}.{spec_mod}",
            "",
            f"/-! Pure-`Init` 2D Hessian shard `{idx}` for `{mod_prefix}`:",
            f"u ∈ [{ul}, {uh}], v ∈ [{vl}, {vh}], leaves={lc}. -/",
            "",
            "namespace YuQ9.Ell",
            "",
            "private abbrev T : Hess2DTree := Hess2DTree.tail",
            "private abbrev L : Hess2DTree := Hess2DTree.leaf",
            "private abbrev U : Hess2DTree → Hess2DTree → Hess2DTree := Hess2DTree.splitU",
            "private abbrev V : Hess2DTree → Hess2DTree → Hess2DTree := Hess2DTree.splitV",
            "",
        ]
        lines.extend(defs)
        lines.extend(
            [
                "",
                f"def {smod}_uLo : QPair := {q_to_lean(ul)}",
                f"def {smod}_uHi : QPair := {q_to_lean(uh)}",
                f"def {smod}_vLo : QPair := {q_to_lean(vl)}",
                f"def {smod}_vHi : QPair := {q_to_lean(vh)}",
                "",
                f"def {smod}_tree : Hess2DTree :=",
                f"  {root_expr}",
                "",
                "set_option maxHeartbeats 8000000 in",
                f"theorem {smod}_ok :",
                f"    checkHess2DRect {mod_prefix}_spec {mod_prefix}_R0",
                f"      {smod}_uLo {smod}_uHi {smod}_vLo {smod}_vHi {smod}_tree = true := by",
                "  decide +kernel",
                "",
                "end YuQ9.Ell",
                "",
            ]
        )
        with open(spath, "w") as f:
            f.write("\n".join(lines))
        if not quiet:
            sz_kb = os.path.getsize(spath) / 1024.0
            print(
                f"  emitted {smod}.lean: {sz_kb:.1f} KB "
                f"(u=[{ul},{uh}], v=[{vl},{vh}], leaves={lc})"
            )

    # Emit umbrella soundness module importing EllHessSound + all shards
    umb_path = os.path.join(out_dir, f"{mod_prefix}.lean")
    umb_lines = [
        "import YuQ9.Ell.EllHessSound",
        f"import {mod_root}.{spec_mod}",
    ]
    for smod in shard_mods:
        umb_lines.append(f"import {mod_root}.{smod}")
    umb_lines.extend(
        [
            "",
            f"/-! # `{mod_root}.{mod_prefix}`: Verified Global 2D Hessian Positivity (`EllGlobalHessPos`) -/",
            "",
            "namespace YuQ9.Ell",
            "",
            f"noncomputable def {mod_prefix}_specReal : EllSpec :=",
            f"  ellSpecQToReal {mod_prefix}_spec",
            "",
            f"theorem {mod_prefix}_globalHessPos :",
            f"    EllSpecValid {mod_prefix}_specReal ∧",
            f"    Real.sin (Real.pi * {mod_prefix}_specReal.r / 2) ≤ {mod_prefix}_specReal.r_sb ∧",
            f"    EllGlobalHessPos {mod_prefix}_specReal := by",
            f"  refine ellGlobalHessPos_of_rectCover {mod_prefix}_header_ok fun x y hu1 hu2 hv1 hv2 => ?_",
            f"  unfold {mod_prefix}_U0 qToReal at hu1",
            f"  unfold {mod_prefix}_V0 qToReal at hv1",
            "  norm_num at hu1 hv1",
        ]
    )

    def emit_disp(d, indent: str) -> List[str]:
        if d[0] == "L":
            smod = f"{mod_prefix}Data{d[1]}"
            return [
                f"{indent}refine ⟨{smod}_uLo, {smod}_uHi, {smod}_vLo, {smod}_vHi, {smod}_tree,",
                f"{indent}  ?_, ?_, ?_, ?_, {smod}_ok⟩",
                f"{indent}· unfold {smod}_uLo qToReal; norm_num; linarith",
                f"{indent}· unfold {smod}_uHi qToReal; norm_num; linarith",
                f"{indent}· unfold {smod}_vLo qToReal; norm_num; linarith",
                f"{indent}· unfold {smod}_vHi qToReal; norm_num; linarith",
            ]
        tag, cut_q, left, right = d[0], d[1], d[2], d[3]
        cut = f"({cut_q.numerator} : ℝ) / {cut_q.denominator}"
        expr = "x + y" if tag == "U" else "x - y"
        out = [f"{indent}rcases le_total ({expr}) ({cut}) with hcut | hcut"]
        out.append(f"{indent}·")
        out.extend(emit_disp(left, indent + "  "))
        out.append(f"{indent}·")
        out.extend(emit_disp(right, indent + "  "))
        return out

    umb_lines.extend(emit_disp(disp_root, "  "))
    umb_lines.extend(
        [
            "",
            f"theorem {mod_prefix}_specValid : EllSpecValid {mod_prefix}_specReal :=",
            f"  {mod_prefix}_globalHessPos.1",
            "",
            f"theorem {mod_prefix}_sin_le_rsb :",
            f"    Real.sin (Real.pi * {mod_prefix}_specReal.r / 2) ≤ {mod_prefix}_specReal.r_sb :=",
            f"  {mod_prefix}_globalHessPos.2.1",
            "",
            f"theorem {mod_prefix}_hessPos : EllGlobalHessPos {mod_prefix}_specReal :=",
            f"  {mod_prefix}_globalHessPos.2.2",
            "",
            "end YuQ9.Ell",
            "",
        ]
    )
    with open(umb_path, "w") as f:
        f.write("\n".join(umb_lines))
    print(
        f"Done {mod_prefix}: total_leaves={full_st['leaves']}, total_tails={full_st['tails']}, "
        f"shards={len(ordered_shards)}, max_leaves/shard={max_lc}, elapsed={time.time()-t0:.2f}s"
    )
    return {
        "mod_prefix": mod_prefix,
        "r": str(spec["r"]),
        "r_float": float(spec["r"]),
        "leaves": full_st["leaves"],
        "tails": full_st["tails"],
        "shards": len(ordered_shards),
        "max_leaves_per_shard": max_lc,
        "spec_file": os.path.relpath(spec_path, ROOT),
        "data_files": [os.path.relpath(p, ROOT) for p in shard_paths],
        "umbrella_file": os.path.relpath(umb_path, ROOT),
    }


def emit_all_shards(dps: int = 18, max_leaves_per_shard: int = 900, include_ends: bool = True):
    paths = sorted(glob.glob(os.path.join(ROOT, "refs/q9_audit_bundle/anchors/phi_ell_cert_*.json")))
    out_dir = os.path.join(ELL_DIR, "Hess")
    os.makedirs(out_dir, exist_ok=True)
    spec_files: List[str] = []
    data_files: List[str] = []
    umbrella_files: List[str] = []
    per_anchor = []
    t0 = time.time()
    for p in paths:
        tag = os.path.basename(p).replace("phi_ell_cert_", "").replace(".json", "")
        # r0637 is already emitted & compiled at YuQ9/Ell/EllR0637Hess*
        if tag == "r0637":
            continue
        sp = load_anchor_spec(p)
        if not include_ends and not (Q(48, 100) < sp["r"] < Q(72, 100)):
            continue
        mod_prefix = f"Ell{tag[0].upper()}{tag[1:]}Hess"
        info = emit_anchor_hess(
            sp,
            mod_prefix,
            0,
            out_dir,
            dps=dps,
            mod_root="YuQ9.Ell.Hess",
            quiet=True,
            max_leaves_per_shard=max_leaves_per_shard,
        )
        info["tag"] = tag
        per_anchor.append(info)
        spec_files.append(info["spec_file"])
        data_files.extend(info["data_files"])
        umbrella_files.append(info["umbrella_file"])

    base_oleans = [
        "../yu_qhalf_full/.lake/build/lib/lean/YuHalf/Cert/Ball96.olean",
        ".lake/build/lib/lean/YuQ9/Cert/Ball96Ext.olean",
        ".lake/build/lib/lean/YuQ9/Ell/EllHessEval.olean",
    ] + [
        ".lake/build/lib/lean/" + f.replace(".lean", ".olean") for f in spec_files
    ]
    manifest = {
        "include_pkgs": False,
        "dps": dps,
        "max_leaves_per_shard": max_leaves_per_shard,
        "already_compiled_anchors": ["r0637"],
        "anchors_emitted": len(per_anchor),
        "total_leaves": sum(x["leaves"] for x in per_anchor),
        "total_tails": sum(x["tails"] for x in per_anchor),
        "total_spec_files": len(spec_files),
        "total_data_files": len(data_files),
        "total_umbrella_files": len(umbrella_files),
        "base_oleans_wave1_data": base_oleans,
        "spec_files": spec_files,
        "data_files": data_files,
        "umbrella_files": umbrella_files,
        "per_anchor": per_anchor,
    }
    mpath = os.path.join(ROOT, "generators", "ell_hess_stage1_manifest.json")
    with open(mpath, "w") as f:
        json.dump(manifest, f, indent=2)
    tpath = os.path.join(ROOT, "generators", "ell_hess_stage1_data_files.txt")
    with open(tpath, "w") as f:
        f.write("\n".join(data_files) + "\n")
    spath_txt = os.path.join(ROOT, "generators", "ell_hess_stage1_spec_files.txt")
    with open(spath_txt, "w") as f:
        f.write("\n".join(spec_files) + "\n")
    upath_txt = os.path.join(ROOT, "generators", "ell_hess_stage1_umbrella_files.txt")
    with open(upath_txt, "w") as f:
        f.write("\n".join(umbrella_files) + "\n")
    print(
        f"\nEMITTED ALL {len(per_anchor)} ANCHORS ({len(spec_files)} spec + {len(data_files)} data + "
        f"{len(umbrella_files)} umbrella files, {manifest['total_leaves']:,} leaves) in {time.time()-t0:.1f}s"
    )
    print(f"Manifest written to {mpath}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--emit-all-shards", action="store_true")
    ap.add_argument("--max-leaves-per-shard", type=int, default=900)
    ap.add_argument("--anchor", type=str)
    ap.add_argument("--mod-prefix", type=str, default="EllR0637Hess")
    ap.add_argument("--shards", type=int, default=4)
    ap.add_argument("--dps", type=int, default=18)
    args = ap.parse_args()

    if args.emit_all_shards:
        emit_all_shards(dps=args.dps, max_leaves_per_shard=args.max_leaves_per_shard)
    elif args.anchor:
        sp = load_anchor_spec(args.anchor)
        emit_anchor_hess(sp, args.mod_prefix, args.shards, ELL_DIR, dps=args.dps)
    else:
        ap.print_help()


if __name__ == "__main__":
    main()

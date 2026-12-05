# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Sibling-leaf coarsening benchmark on representative slabs (Slabs 0, 15, 30) of q9_cover.json.gz.

Measures how many certified leaves can be re-merged bottom-up into parent boxes:
  - Axis R merges (no erf_lin): right child's cert already has valid pointwise positivity at r0;
    only anchor_expectation_q9(merged) < 0 needs checking!
  - Axis B / V merges: test child0, child1, and convex blend (with optimal h[0] margin shift
    using half the expectation slack |upper_gap|/2), verified rigorously by exact_q9.verify()!
"""
from __future__ import annotations

import copy
import json
import sys
import time
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path

BUNDLE = Path(__file__).resolve().parent.parent / "refs" / "q9_audit_bundle"
for _p in (str(BUNDLE), str(BUNDLE / "base_modules")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import exact_q9 as EQ9


def _has_erf_lin(cert: dict) -> bool:
    return any(
        x.get("w_pos", "0") not in ("0", 0) or x.get("w_neg", "0") not in ("0", 0)
        for x in cert.get("erf_lin", [])
    )


def _blend_certs(c0: dict, c1: dict, parent_box: dict, alpha: Q = Q(1, 2)) -> dict | None:
    """Convex combination alpha*c0 + (1-alpha)*c1 on parent_box (only if compatible r0/anchor/weven)."""
    if c0.get("r0") != c1.get("r0"):
        return None
    if c0.get("anchor") != c1.get("anchor"):
        return None
    if c0.get("weven") is not None or c1.get("weven") is not None:
        return None
    beta = Q(1) - alpha
    out = {
        "q": 9,
        "R": list(parent_box["R"]),
        "B": list(parent_box["B"]),
        "V": list(parent_box["V"]),
        "r0": c0["r0"],
        "Y": c0.get("Y", 6),
        "h": [str(alpha * Q(a) + beta * Q(b)) for a, b in zip(c0["h"], c1["h"])],
        "lam": [str(alpha * Q(a) + beta * Q(b)) for a, b in zip(c0["lam"], c1["lam"])],
        "w1d_tilt": max(int(c0.get("w1d_tilt", 0)), int(c1.get("w1d_tilt", 0))),
    }
    if "anchor" in c0:
        out["anchor"] = copy.deepcopy(c0["anchor"])
    # Merge lorenz
    lor_map: dict[tuple[str, str], Q] = {}
    for wt_c, cc in ((alpha, c0), (beta, c1)):
        for it in cc.get("lorenz", []):
            key = (it["ch"], str(Q(it["tau"])))
            lor_map[key] = lor_map.get(key, Q(0)) + wt_c * Q(it["w"])
    if lor_map:
        out["lorenz"] = [{"ch": ch, "tau": tau, "w": str(w)} for (ch, tau), w in sorted(lor_map.items()) if w > 0]
    # Merge ep3
    ep_map: dict[str, Q] = {}
    for wt_c, cc in ((alpha, c0), (beta, c1)):
        for it in cc.get("ep3", []):
            k = str(Q(it["t"]))
            ep_map[k] = ep_map.get(k, Q(0)) + wt_c * Q(it["w"])
    if ep_map:
        out["ep3"] = [{"t": t, "w": str(w)} for t, w in sorted(ep_map.items()) if w > 0]
    # Merge exp_y
    ex_map: dict[str, list[Q]] = {}
    for wt_c, cc in ((alpha, c0), (beta, c1)):
        for it in cc.get("exp_y", []):
            k = str(Q(it["g"]))
            cur = ex_map.setdefault(k, [Q(0), Q(0)])
            cur[0] += wt_c * Q(it.get("w_pos", "0"))
            cur[1] += wt_c * Q(it.get("w_neg", "0"))
    if ex_map:
        out["exp_y"] = [{"g": g, "w_pos": str(v[0]), "w_neg": str(v[1])} for g, v in sorted(ex_map.items()) if v[0] or v[1]]
    # Merge erf_lin
    er_map: dict[str, list[Q]] = {}
    for wt_c, cc in ((alpha, c0), (beta, c1)):
        for it in cc.get("erf_lin", []):
            k = str(Q(it["beta"]))
            cur = er_map.setdefault(k, [Q(0), Q(0)])
            cur[0] += wt_c * Q(it.get("w_pos", "0"))
            cur[1] += wt_c * Q(it.get("w_neg", "0"))
    if er_map:
        out["erf_lin"] = [{"beta": b, "w_pos": str(v[0]), "w_neg": str(v[1])} for b, v in sorted(er_map.items()) if v[0] or v[1]]
    return out


def try_merge_siblings(
    axis: str,
    parent_box: dict,
    c0: dict,
    c1: dict,
    allow_bv_verify: bool = True,
    maxnodes: int = 8000,
) -> tuple[dict | None, str]:
    """Attempt to merge two certified sibling leaves into parent_box.
    Returns (merged_cert_or_None, reason)."""
    # Fast R-axis merge: right child c1 has r0 >= parent R[1]; without erf_lin, pointwise positivity is IDENTICAL!
    if axis == "R":
        cand = copy.deepcopy(c1)
        cand["R"] = list(parent_box["R"])
        try:
            exp = EQ9.anchor_expectation_q9(cand)
        except Exception:
            exp = {"pass": False}
        if exp.get("pass"):
            if not _has_erf_lin(cand):
                return cand, "R_exact_reuse"
            if allow_bv_verify:
                res = EQ9.verify(cand, maxnodes=maxnodes)
                if res.get("pass"):
                    return cand, "R_erf_verified"
        # Also try upgrading w1d_tilt to 4 if c1 had lower tilt
        if int(cand.get("w1d_tilt", 0)) < 4:
            cand2 = copy.deepcopy(cand)
            cand2["w1d_tilt"] = 4
            try:
                exp2 = EQ9.anchor_expectation_q9(cand2)
            except Exception:
                exp2 = {"pass": False}
            if exp2.get("pass"):
                res2 = EQ9.verify(cand2, maxnodes=maxnodes)
                if res2.get("pass"):
                    return cand2, "R_tilt4_verified"
        return None, "R_failed"

    # B or V axis merge: try c1, c0, and midpoint blend (each with h[0] slack boost if expectation passes!)
    if not allow_bv_verify:
        return None, "BV_skipped"

    cands = []
    for tag, src in (("child1", c1), ("child0", c0)):
        cc = copy.deepcopy(src)
        cc["R"] = list(parent_box["R"])
        cc["B"] = list(parent_box["B"])
        cc["V"] = list(parent_box["V"])
        cands.append((tag, cc))
    bl = _blend_certs(c0, c1, parent_box, Q(1, 2))
    if bl is not None:
        cands.append(("blend", bl))

    for tag, cc in cands:
        try:
            exp = EQ9.anchor_expectation_q9(cc)
        except Exception:
            continue
        if not exp.get("pass"):
            continue
        gap = Q(exp["upper_gap"])
        # Shift h[0] up by |gap|/2 to maximize pointwise positivity margin while preserving upper_gap = gap/2 < 0!
        cc_boost = copy.deepcopy(cc)
        cc_boost["h"][0] = str(Q(cc["h"][0]) + (-gap) / 2)
        try:
            res = EQ9.verify(cc_boost, maxnodes=maxnodes)
        except Exception:
            continue
        if res.get("pass"):
            return cc_boost, f"{axis}_{tag}_boost"
    return None, f"{axis}_failed"


def coarsen_slab_sample(
    slab_dict: dict,
    slab_id: int,
    max_roots: int | None = None,
    allow_bv_verify: bool = True,
) -> dict:
    """Recursively coarsen a slab (or first max_roots trees) bottom-up and report exact merge counts."""
    EQ9.set_bnb_backend("gmp")
    t0 = time.perf_counter()
    roots = slab_dict["roots"]
    if max_roots is not None:
        # Stratified stride across roots
        step = max(1, len(roots) // max_roots)
        roots = [roots[i] for i in range(0, len(roots), step)][:max_roots]

    orig_cert = 0
    orig_excl = 0
    new_cert = 0
    merges_by_reason: Counter[str] = Counter()
    attempts_by_axis: Counter[str] = Counter()

    def walk(node: dict) -> tuple[str, dict | None]:
        nonlocal orig_cert, orig_excl, new_cert
        st = node["status"]
        if st == "excluded":
            orig_excl += 1
            return "excluded", None
        if st == "certified":
            orig_cert += 1
            return "certified", node["cert"]
        # split node
        c0_st, c0_cert = walk(node["children"][0])
        c1_st, c1_cert = walk(node["children"][1])
        if c0_st == "certified" and c1_st == "certified":
            ax = node["axis"]
            attempts_by_axis[ax] += 1
            pbox = {"R": node["R"], "B": node["B"], "V": node["V"]}
            merged, reason = try_merge_siblings(ax, pbox, c0_cert, c1_cert, allow_bv_verify=allow_bv_verify)
            if merged is not None:
                merges_by_reason[reason] += 1
                return "certified", merged
        return "split", None

    # Count final leaves by counting orig_cert - total_merges!
    for rt in roots:
        walk(rt["tree"])

    total_merges = sum(merges_by_reason.values())
    new_cert = orig_cert - total_merges
    return {
        "slab_id": slab_id,
        "roots_tested": len(roots),
        "roots_total": len(slab_dict["roots"]),
        "orig_cert": orig_cert,
        "orig_excl": orig_excl,
        "new_cert": new_cert,
        "total_merges": total_merges,
        "reduction_pct": 100.0 * total_merges / max(1, orig_cert),
        "compression_ratio": orig_cert / max(1, new_cert),
        "attempts_by_axis": dict(attempts_by_axis),
        "merges_by_reason": dict(merges_by_reason),
        "wall_sec": time.perf_counter() - t0,
    }

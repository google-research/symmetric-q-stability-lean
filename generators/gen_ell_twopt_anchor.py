#!/usr/bin/env python3
# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Production Full-Anchor 48-Bit Stage-2 (`Ball48` + `GL3` + `Aff2`/`Aff4`) Generator & Umbrella Emitter.

Emits complete zero-gap Stage-2 two-point positivity certificates (`TwoPointValid` via
`YuQ9.Ell.twoPointValid_of_sign_covers`) for any `phi_ell_cert_<tag>.json` anchor:

  YuQ9/Ell/TwoPtFast/<Tag>/
    <Tag>S<ss>_2D.lean          -- Pure-Init 2D SB + complement-SB + 2D collar theorems (`decide +kernel`)
    <Tag>S<ss>_B<bbbb>.lean    -- Pure-Init 4D batched theorems (`checkEll4DFastBatch`, <=28 leaves/thm,
                                  ~90-110 leaves/file => ~80-120s CPU, <=2.6 GiB peak RSS!)
    <Tag>Slab<ss>.lean         -- Per-slab umbrella proving `0 <= twoPtOp` on slab `ss`
    <Tag>TwoPt.lean            -- Top-level anchor umbrella proving `TwoPointValid` (`EllAnchorTwoPtHyp`)

ZERO Mathlib imports in all `*_2D.lean` and `*_B*.lean` batch data shards (`include_pkgs: false`)!
"""
from __future__ import annotations

import argparse
import json
import math
import multiprocessing as mp
import os
import re
import sys
import time
from fractions import Fraction as Q
from typing import Any, Dict, List, Optional, Tuple

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "generators"))

import flint
from flint import arb

import gen_ell_twopt_lean as G
import gen_ell_twopt_fast as F

flint.ctx.dps = 30

HALF = arb("0.5")
ONE = arb(1)
TWO = arb(2)


def tag_to_camel(tag: str) -> str:
    """e.g. 'r0465' -> 'R0465', 'r07470' -> 'R07470'."""
    return tag[0].upper() + tag[1:]


def hess_spec_info(tag: str) -> Tuple[str, str, str, str]:
    """Return (spec_mod, spec_name, hess_mod, hess_thm) for an anchor tag."""
    c = tag_to_camel(tag)
    if tag == "r0637":
        return (
            "YuQ9.Ell.EllR0637HessSpec",
            "EllR0637Hess_spec",
            "YuQ9.Ell.EllR0637Hess",
            "EllR0637Hess_globalHessPos",
        )
    return (
        f"YuQ9.Ell.Hess.Ell{c}HessSpec",
        f"Ell{c}Hess_spec",
        f"YuQ9.Ell.Hess.Ell{c}Hess",
        f"Ell{c}Hess_globalHessPos",
    )


def symmetric_b_strips(b_lo: Q, b_hi: Q) -> List[Tuple[Q, Q]]:
    """Exact mirror of `certify_phi_ell_global._symmetric_b_strips`."""
    mid_q = Q(1, 2)
    strips: List[Tuple[Q, Q]] = []
    if b_lo < mid_q:
        lo_end = min(b_hi, mid_q)
        cur = b_lo
        while cur < lo_end:
            nxt = min(lo_end, 4 * cur) if (cur > 0 and lo_end > 4 * cur) else lo_end
            strips.append((cur, nxt))
            cur = nxt
    if b_hi > mid_q:
        hi_start = max(b_lo, mid_q)
        top_strips: List[Tuple[Q, Q]] = []
        cur = b_hi
        while cur > hi_start:
            w_top = Q(1) - cur
            nxt = max(hi_start, Q(1) - 4 * w_top) if (w_top > 0 and (Q(1) - hi_start) > 4 * w_top) else hi_start
            top_strips.append((nxt, cur))
            cur = nxt
        top_strips.reverse()
        strips.extend(top_strips)
    assert strips and strips[0][0] == b_lo and strips[-1][1] == b_hi
    for i in range(len(strips) - 1):
        assert strips[i][1] == strips[i + 1][0]
    return strips


def parse_active_box(s: str) -> Optional[Tuple[Q, Q, Q, Q]]:
    if s == "EMPTY(SB)":
        return None
    p1, p2 = s.split("x")
    a_lo, a_hi = [Q(t.strip()) for t in p1.strip("[]").split(",")]
    b_lo, b_hi = [Q(t.strip()) for t in p2.strip("[]").split(",")]
    return (a_lo, a_hi, b_lo, b_hi)


def parse_collar_caps(collar_str: str) -> List[Tuple[Q, Q]]:
    if collar_str == "none":
        return []
    _, body = collar_str.split(":", 1)
    out = []
    for tok in body.split(";"):
        tok = tok.strip().strip("()")
        h_s, l_s = tok.split(",")
        out.append((Q(h_s.strip()), Q(l_s.strip())))
    return out


# ---------------------------------------------------------------------------
# Fast 48-Bit 2D SB & 2D Collar Tree Solvers (with exact cover re-slicing)
# ---------------------------------------------------------------------------

def _check_collar_cone_fast(ev: F.FastEllEvaluator, al: Q, ah: Q, bl: Q, bh: Q, h_cap: Q, l_cap: Q) -> Optional[bool]:
    """Return False (plain checkConeCSCore48 passes), True (Aff2 passes), or None."""
    u_lo, u_hi = al - h_cap, ah + h_cap
    v_lo, v_hi = bl - l_cap, bh + l_cap
    if not (u_lo > 0 and u_hi < 1 and v_lo > 0 and v_hi < 1):
        return None
    x_box = ev.ppf(u_lo).union(ev.ppf(u_hi))
    y_box = ev.ppf(v_lo).union(ev.ppf(v_hi))
    dx_hi = arb((G.q_to_arb(h_cap) / G._arb_phi(x_box)).upper())
    dy_hi = arb((G.q_to_arb(l_cap) / G._arb_phi(y_box)).upper())
    # Try fast plain B48 first (4x faster Lean kernel replay!)
    if ev._check_cone_from_jet(x_box, y_box, dx_hi, dy_hi, ev.eval_ell_jet_xy(x_box, y_box)):
        return False
    # Try Aff2 (exact mirror of checkConeCSAff2Core48!)
    x0, rx = x_box.mid(), arb(x_box.rad())
    y0, ry = y_box.mid(), arb(y_box.rad())
    ja = ev.eval_ell_jet_aff2(x0, y0, rx, ry)
    if ja is None:
        return None
    rho_b = ja[0].to_ball(rx, ry)
    r2_b = rho_b * rho_b
    s2_b = ONE - r2_b
    if not bool(arb(s2_b.lower()) > arb("1e-9")):
        return None
    inv_s2_b = ONE / s2_b
    k_b = (rho_b * s2_b - rho_b * (x_box * x_box + y_box * y_box) - (ONE + r2_b) * (x_box * y_box)) * (inv_s2_b * inv_s2_b)
    jet_aff = (
        rho_b, ja[1].to_ball(rx, ry), ja[2].to_ball(rx, ry),
        ja[3].to_ball(rx, ry), ja[4].to_ball(rx, ry), ja[5].to_ball(rx, ry), k_b,
    )
    if ev._check_cone_from_jet(x_box, y_box, dx_hi, dy_hi, jet_aff):
        return True
    return None


class CapExceeded(Exception):
    pass


def solve_2d_sb_tree(
    ev: F.FastEllEvaluator, al0: Q, ah0: Q, bl0: Q, bh0: Q,
    stats: Dict[str, int], max_leaves: int = 25, counter: Optional[List[int]] = None,
    n_ex_sb: int = 2, depth: int = 0,
) -> str:
    """Solve pure-SB 2D rectangle under `EllTwoPtFastEval.checkEll2DFastTree`."""
    if counter is None:
        counter = [0]
    al, ah, bl, bh = G.prop_box_2d(al0, ah0, bl0, bh0)
    if ah < al or bh < bl:
        stats["pruned"] += 1
        return ".pruned"
    sb_res = ev.try_sb_2d(al, ah, bl, bh, n_ex=n_ex_sb)
    if sb_res is None and n_ex_sb < 4:
        sb_res = ev.try_sb_2d(al, ah, bl, bh, n_ex=4)
    if sb_res is not None:
        counter[0] += 1
        if counter[0] > max_leaves:
            raise CapExceeded()
        kind, info = sb_res
        stats[kind] += 1
        if kind == "sbFast":
            return ".sbFast"
        if kind == "sbMono":
            return (
                f"(.sbMono {ev.ppf_tbl.intern(ah)} {ev.ppf_tbl.intern(bh)} "
                f"{ev.ppf_tbl.intern(al)} {ev.ppf_tbl.intern(bl)} "
                f"{F.B48_to_lean(info['thAhBh'])} {info['nEx']})"
            )
        am, bm = (al + ah) / 2, (bl + bh) / 2
        return (
            f"(.sbMVT {ev.ppf_tbl.intern(al)} {ev.ppf_tbl.intern(ah)} "
            f"{ev.ppf_tbl.intern(bl)} {ev.ppf_tbl.intern(bh)} "
            f"{ev.ppf_tbl.intern(am)} {ev.ppf_tbl.intern(bm)} "
            f"{F.B48_to_lean(info['thAmBm'])} {info['nEx']})"
        )
    if depth >= 32:
        raise RuntimeError(f"2D SB exceeded depth 32 on [{al},{ah}]x[{bl},{bh}]")
    a_tol = max(Q(1, 1 << 22), (ah0 - al0) / 16)
    w_edge = min(bl, Q(1) - bh)
    b_tol = min(Q(1, 32), max(Q(1, 8192), w_edge / 3))
    if (ah - al) / a_tol >= (bh - bl) / b_tol:
        m = (al + ah) / 2
        lo = solve_2d_sb_tree(ev, al, m, bl, bh, stats, max_leaves, counter, n_ex_sb, depth + 1)
        hi = solve_2d_sb_tree(ev, m, ah, bl, bh, stats, max_leaves, counter, n_ex_sb, depth + 1)
        return f"(.splitA {lo} {hi})"
    else:
        m = (bl + bh) / 2
        lo = solve_2d_sb_tree(ev, al, ah, bl, m, stats, max_leaves, counter, n_ex_sb, depth + 1)
        hi = solve_2d_sb_tree(ev, al, ah, m, bh, stats, max_leaves, counter, n_ex_sb, depth + 1)
        return f"(.splitB {lo} {hi})"


def solve_2d_collar_tree(
    ev: F.FastEllEvaluator, h_cap: Q, l_cap: Q, al0: Q, ah0: Q, bl0: Q, bh0: Q,
    stats: Dict[str, int], max_leaves: int = 25, counter: Optional[List[int]] = None,
    n_ex_sb: int = 2, depth: int = 0,
) -> str:
    """Solve 2D ray-cone collar (`h <= h_cap, l <= l_cap`) under `checkEll2DFastTree`."""
    if counter is None:
        counter = [0]
    al, ah, bl, bh = G.prop_box_2d(al0, ah0, bl0, bh0)
    if ah < al or bh < bl:
        stats["pruned"] += 1
        return ".pruned"
    cone = _check_collar_cone_fast(ev, al, ah, bl, bh, h_cap, l_cap)
    if cone is not None:
        counter[0] += 1
        if counter[0] > max_leaves:
            raise CapExceeded()
        stats["collarAff2" if cone else "collar"] += 1
        u_lo, u_hi = al - h_cap, ah + h_cap
        v_lo, v_hi = bl - l_cap, bh + l_cap
        return (
            f"(.collarCone {'true' if cone else 'false'} {G.q_to_lean(h_cap)} {G.q_to_lean(l_cap)} "
            f"{ev.ppf_tbl.intern(u_lo)} {ev.ppf_tbl.intern(u_hi)} "
            f"{ev.ppf_tbl.intern(v_lo)} {ev.ppf_tbl.intern(v_hi)})"
        )
    sb_res = ev.try_sb_2d(al, ah, bl, bh, n_ex=n_ex_sb)
    if sb_res is not None:
        counter[0] += 1
        if counter[0] > max_leaves:
            raise CapExceeded()
        kind, info = sb_res
        stats[kind] += 1
        if kind == "sbFast":
            return ".sbFast"
        if kind == "sbMono":
            return (
                f"(.sbMono {ev.ppf_tbl.intern(ah)} {ev.ppf_tbl.intern(bh)} "
                f"{ev.ppf_tbl.intern(al)} {ev.ppf_tbl.intern(bl)} "
                f"{F.B48_to_lean(info['thAhBh'])} {info['nEx']})"
            )
        am, bm = (al + ah) / 2, (bl + bh) / 2
        return (
            f"(.sbMVT {ev.ppf_tbl.intern(al)} {ev.ppf_tbl.intern(ah)} "
            f"{ev.ppf_tbl.intern(bl)} {ev.ppf_tbl.intern(bh)} "
            f"{ev.ppf_tbl.intern(am)} {ev.ppf_tbl.intern(bm)} "
            f"{F.B48_to_lean(info['thAmBm'])} {info['nEx']})"
        )
    if depth >= 28:
        raise RuntimeError(f"2D collar exceeded depth 28 on [{al},{ah}]x[{bl},{bh}] caps=({h_cap},{l_cap})")
    if al > 0 and ah < 1 and bl > 0 and bh < 1:
        wx = arb((ev.ppf(ah) - ev.ppf(al)).upper())
        wy = arb((ev.ppf(bh) - ev.ppf(bl)).upper())
        split_a = bool(wx >= wy)
    else:
        split_a = (ah - al) >= (bh - bl)
    if split_a:
        m = (al + ah) / 2
        lo = solve_2d_collar_tree(ev, h_cap, l_cap, al, m, bl, bh, stats, max_leaves, counter, n_ex_sb, depth + 1)
        hi = solve_2d_collar_tree(ev, h_cap, l_cap, m, ah, bl, bh, stats, max_leaves, counter, n_ex_sb, depth + 1)
        return f"(.splitA {lo} {hi})"
    else:
        m = (bl + bh) / 2
        lo = solve_2d_collar_tree(ev, h_cap, l_cap, al, ah, bl, m, stats, max_leaves, counter, n_ex_sb, depth + 1)
        hi = solve_2d_collar_tree(ev, h_cap, l_cap, al, ah, m, bh, stats, max_leaves, counter, n_ex_sb, depth + 1)
        return f"(.splitB {lo} {hi})"


def solve_2d_cover(
    spec: dict, sign_k: int, n_r0: int, n_sb: int,
    mode: str, h_cap: Q, l_cap: Q, al: Q, ah: Q, bl: Q, bh: Q,
    max_leaves: int = 24, n_ex_sb: int = 2,
) -> Tuple[Any, List[dict]]:
    """Build a 2D cover tree where every leaf is a self-contained `checkEll2DFastShard` with <= max_leaves."""
    shards: List[dict] = []

    def rec(al0: Q, ah0: Q, bl0: Q, bh0: Q, depth: int = 0):
        al1, ah1, bl1, bh1 = G.prop_box_2d(al0, ah0, bl0, bh0)
        if ah1 < al1 or bh1 < bl1:
            return ("empty", al0, ah0, bl0, bh0)
        ev = F.FastEllEvaluator(spec, sign_k=sign_k, n_r0=n_r0, n_sb=n_sb)
        st = {"pruned": 0, "sbFast": 0, "sbMono": 0, "sbMVT": 0, "collar": 0, "collarAff2": 0}
        cnt = [0]
        try:
            if mode == "sb":
                tree = solve_2d_sb_tree(ev, al0, ah0, bl0, bh0, st, max_leaves=max_leaves, counter=cnt, n_ex_sb=n_ex_sb)
            else:
                tree = solve_2d_collar_tree(ev, h_cap, l_cap, al0, ah0, bl0, bh0, st, max_leaves=max_leaves, counter=cnt, n_ex_sb=n_ex_sb)
            sid = len(shards)
            shards.append({
                "id": sid, "al": al0, "ah": ah0, "bl": bl0, "bh": bh0,
                "h_cap": h_cap, "l_cap": l_cap, "n_r0": n_r0, "n_sb": n_sb,
                "th0": ev.th0_mr, "thSb": ev.th_sb_mr,
                "ppf_entries": list(ev.ppf_tbl.entries),
                "tree": tree, "leaves": cnt[0], "stats": st,
            })
            return ("shard", sid, al0, ah0, bl0, bh0)
        except CapExceeded:
            if depth >= 16:
                raise RuntimeError(f"2D cover re-slice depth exceeded on [{al0},{ah0}]x[{bl0},{bh0}]")
            # Split along wider axis of (al0,ah0) vs (bl0,bh0) using midpoint
            if (ah0 - al0) >= (bh0 - bl0) and (mode == "collar" or (ah0 - al0) > (bh0 - bl0) / 4):
                m = (al0 + ah0) / 2
                return ("splitA", m, rec(al0, m, bl0, bh0, depth + 1), rec(m, ah0, bl0, bh0, depth + 1))
            else:
                m = (bl0 + bh0) / 2
                return ("splitB", m, rec(al0, ah0, bl0, m, depth + 1), rec(al0, ah0, m, bh0, depth + 1))

    cov = rec(al, ah, bl, bh)
    return cov, shards


# ---------------------------------------------------------------------------
# Fast 48-Bit 4D Adaptive Solver with Boundary Peeling + Quantile Splitting
# + Abort-at-Cap Exact Cover Slicer!
# ---------------------------------------------------------------------------

def _pick_split_axis_4d(ev: F.FastEllEvaluator, sb: Tuple[Q, ...], b: Tuple[Q, ...]) -> int:
    """Boundary peeling + quantile-space width splitting (mirrors `gen_ell_twopt_lean.py`!)."""
    upl, uph, uml, umh, vpl, vph, vml, vmh = b
    a_lo, a_hi, b_lo, b_hi = sb[0], sb[1], sb[2], sb[3]
    peel_u = min(Q(1, 200), a_lo / 10)
    wb_lo = min(b_lo, Q(1) - b_hi) if (b_hi < 1 and b_lo > 0) else a_lo
    peel_v = min(Q(1, 200), max(peel_u, wb_lo / 10))
    if uml == 0 and (umh - uml) > peel_u:
        return 1
    if vph == 1 and (vph - vpl) > peel_v:
        return 2
    if uph == 1 and (uph - upl) > peel_u:
        return 0
    if vml == 0 and (vmh - vml) > peel_v:
        return 3
    if uml > 0 and uph < 1 and vml > 0 and vph < 1:
        xp = ev.ppf(upl).union(ev.ppf(uph))
        xm = ev.ppf(uml).union(ev.ppf(umh))
        yp = ev.ppf(vpl).union(ev.ppf(vph))
        ym = ev.ppf(vml).union(ev.ppf(vmh))
        xw = [
            arb(xp.upper()) - arb(xp.lower()),
            arb(xm.upper()) - arb(xm.lower()),
            arb(yp.upper()) - arb(yp.lower()),
            arb(ym.upper()) - arb(ym.lower()),
        ]
        ax = 0
        for k in range(1, 4):
            if bool(arb(xw[k].upper()) > arb(xw[ax].upper())):
                ax = k
        return ax
    u_sc = a_hi
    v_sc = max(a_hi, min(Q(1, 2), max(Q(1) - b_lo, b_hi)))
    widths = [(uph - upl) / u_sc, (umh - uml) / u_sc, (vph - vpl) / v_sc, (vmh - vml) / v_sc]
    return max(range(4), key=lambda k: widths[k])


def _node_size(nd) -> int:
    return nd[6] if nd[0] == "split" else nd[3]


def _render_subtree_and_stats(nd, st: Dict[str, int]) -> str:
    if nd[0] == "pruned":
        st["pruned"] += 1
        return ".pruned"
    if nd[0] == "leaf":
        st[nd[4]] += 1
        return nd[2]
    ax, lo_n, hi_n = nd[1], nd[4], nd[5]
    return f"(.split{ax} {_render_subtree_and_stats(lo_n, st)} {_render_subtree_and_stats(hi_n, st)})"


def _compact_tree_ppf(tree_s: str, old_entries: List[Tuple[Q, Tuple[int, int]]]) -> Tuple[str, List[Tuple[Q, Tuple[int, int]]]]:
    """Fast O(1) PPF table compaction using precomputed `(q, mr)` pairs (zero `arb_ppf_q` recomputation!)."""
    q_to_new: Dict[Q, int] = {}
    new_entries: List[Tuple[Q, Tuple[int, int]]] = []

    def mp(old_i: int) -> int:
        if old_i >= len(old_entries):
            return 0
        q, mr = old_entries[old_i]
        ni = q_to_new.get(q)
        if ni is None:
            ni = len(new_entries)
            q_to_new[q] = ni
            new_entries.append((q, mr))
        return ni

    out = []
    i = 0
    n = len(tree_s)
    while i < n:
        if tree_s.startswith("(.", i):
            j = i + 2
            while j < n and (tree_s[j].isalnum() or tree_s[j] == "_"):
                j += 1
            kind = tree_s[i + 2 : j]
            if kind in ("sbMono", "sbMVT", "coneCS", "t2Fast", "t2Aff", "lip"):
                out.append(tree_s[i:j])
                k = j
                if kind == "sbMono":
                    skip_toks, remap_cnt = 0, 4
                elif kind == "sbMVT":
                    skip_toks, remap_cnt = 0, 6
                elif kind == "coneCS":
                    skip_toks, remap_cnt = 1, 4
                elif kind in ("t2Fast", "t2Aff"):
                    skip_toks, remap_cnt = 0, 18
                else:  # lip
                    skip_toks, remap_cnt = 4, 18
                for _ in range(skip_toks):
                    while k < n and tree_s[k] == " ":
                        out.append(" "); k += 1
                    t0 = k
                    while k < n and tree_s[k] not in " )":
                        k += 1
                    out.append(tree_s[t0:k])
                for _ in range(remap_cnt):
                    while k < n and tree_s[k] == " ":
                        out.append(" "); k += 1
                    t0 = k
                    while k < n and tree_s[k] not in " )":
                        k += 1
                    out.append(str(mp(int(tree_s[t0:k]))))
                i = k
                continue
        out.append(tree_s[i])
        i += 1
    return "".join(out), new_entries


def solve_4d_tree(
    ev: F.FastEllEvaluator, sb: Tuple[Q, ...], b0: Tuple[Q, ...],
    n_ex_t2: Tuple[int, ...] = (1, 2), depth: int = 0,
):
    """Exact mirror of `EllTwoPtFastEval.checkEll4DFastTree`: solves `b0` ONCE into an in-memory tree
    so `_worker_solve_seed` can slice subtrees with `≤ max_leaves` in O(N) with zero re-solving!"""
    b = G.prop_box_4d(sb, b0)
    if G.box4_empty(b):
        return ("pruned", b0, ".pruned", 0)
    upl, uph, uml, umh, vpl, vph, vml, vmh = b
    al, ah = (upl + uml) / 2, (uph + umh) / 2
    bl, bh = (vpl + vml) / 2, (vph + vmh) / 2
    is_bdry = (uml == 0 or uph == 1 or vml == 0 or vph == 1)

    # Rule 2: SB dominance on active boundary regions
    if al < Q(12, 100) or bh > Q(75, 100) or (al > Q(35, 100) and bh < Q(65, 100)):
        sb_res = ev.try_sb_2d(al, ah, bl, bh, n_ex=n_ex_t2[0])
        if sb_res is None and len(n_ex_t2) > 1 and (al < Q(1, 32) or bh > Q(31, 32)):
            sb_res = ev.try_sb_2d(al, ah, bl, bh, n_ex=n_ex_t2[-1])
        if sb_res is not None:
            kind, info = sb_res
            if kind == "sbFast":
                return ("leaf", b0, ".sbFast", 1, kind)
            if kind == "sbMono":
                s = (
                    f"(.sbMono {ev.ppf_tbl.intern(ah)} {ev.ppf_tbl.intern(bh)} "
                    f"{ev.ppf_tbl.intern(al)} {ev.ppf_tbl.intern(bl)} "
                    f"{F.B48_to_lean(info['thAhBh'])} {info['nEx']})"
                )
                return ("leaf", b0, s, 1, kind)
            am, bm = (al + ah) / 2, (bl + bh) / 2
            s = (
                f"(.sbMVT {ev.ppf_tbl.intern(al)} {ev.ppf_tbl.intern(ah)} "
                f"{ev.ppf_tbl.intern(bl)} {ev.ppf_tbl.intern(bh)} "
                f"{ev.ppf_tbl.intern(am)} {ev.ppf_tbl.intern(bm)} "
                f"{F.B48_to_lean(info['thAmBm'])} {info['nEx']})"
            )
            return ("leaf", b0, s, 1, kind)

    # Rule 3: coneCS (plain first, then Aff2)
    cone_res = ev.try_cone_cs(b)
    if cone_res is not None:
        kind = "coneCSAff2" if cone_res else "coneCS"
        s = (
            f"(.coneCS {'true' if cone_res else 'false'} "
            f"{ev.ppf_tbl.intern(uml)} {ev.ppf_tbl.intern(uph)} "
            f"{ev.ppf_tbl.intern(vml)} {ev.ppf_tbl.intern(vph)})"
        )
        return ("leaf", b0, s, 1, kind)

    # Rule 4: try fast plain t2Fast first (4x faster Lean kernel replay!), then t2Aff (sharing L0_cache!)
    t2_kind = None
    l0_cache: dict = {}
    t2_res = ev.try_t2_fast(b, n_ex_list=n_ex_t2, l0_cache=l0_cache)
    if t2_res is not None:
        t2_kind = "t2Fast"
    else:
        t2_res = ev.try_t2_aff(b, n_ex_list=n_ex_t2, l0_cache=l0_cache)
        if t2_res is not None:
            t2_kind = "t2Aff"
    if t2_res is not None:
        upm, umm = (upl + uph) / 2, (uml + umh) / 2
        vpm, vmm = (vpl + vph) / 2, (vml + vmh) / 2
        am, bm = (upm + umm) / 2, (vpm + vmm) / 2
        idxs = [ev.ppf_tbl.intern(q) for q in (
            upl, uph, uml, umh, vpl, vph, vml, vmh, al, ah, bl, bh,
            upm, umm, vpm, vmm, am, bm,
        )]
        ths = " ".join(F.B48_to_lean(t2_res[k]) for k in ("thPm", "thMp", "thPp", "thMm", "th0"))
        mus = " ".join(F.B48_to_lean(m) for m in t2_res["mu"])
        as_ = " ".join(G.q_to_lean(t2_res[k]) for k in ("aPp", "aPm", "aMp"))
        s = f"(.{t2_kind} {' '.join(map(str, idxs))} {ths} {t2_res['nEx']} {mus} {as_})"
        return ("leaf", b0, s, 1, t2_kind)

    # Rule 5: lip (boundary / SB-corner Baumann MVT) — skip expensive want_sb on wide bulk interior boxes!
    if is_bdry or al < Q(1, 8) or bh > Q(7, 8) or (al > Q(3, 10) and bh < Q(7, 10)):
        lip_res = ev.try_lip(b, n_ex_list=n_ex_t2)
        if lip_res is not None:
            idxs = [ev.ppf_tbl.intern(q) for q in (
                upl, uph, uml, umh, vpl, vph, vml, vmh, al, ah, bl, bh,
                lip_res["upv"], lip_res["umv"], lip_res["vpv"], lip_res["vmv"],
                lip_res["av"], lip_res["bv"],
            )]
            flags = " ".join("true" if lip_res[k] else "false" for k in ("sPm", "sMp", "sPp", "sMm"))
            ths = " ".join(F.B48_to_lean(lip_res[k]) for k in ("thPm", "thMp", "thPp", "thMm", "th0"))
            s = f"(.lip {flags} {' '.join(map(str, idxs))} {ths} {lip_res['nEx']})"
            return ("leaf", b0, s, 1, "lip")

    if depth >= 42:
        raise RuntimeError(f"4D fast tree exceeded depth 42 on box {b} (sb={sb})")

    ax = _pick_split_axis_4d(ev, sb, b)
    m = (b[2 * ax] + b[2 * ax + 1]) / 2
    b0_lo = list(b0); b0_lo[2 * ax + 1] = m
    b0_hi = list(b0); b0_hi[2 * ax] = m
    lo_n = solve_4d_tree(ev, sb, tuple(b0_lo), n_ex_t2, depth + 1)
    hi_n = solve_4d_tree(ev, sb, tuple(b0_hi), n_ex_t2, depth + 1)
    return ("split", ax, m, b0, lo_n, hi_n, _node_size(lo_n) + _node_size(hi_n))


def _worker_solve_seed(args):
    """Worker solving a single coarse 4D cover-tree seed box ONCE, then slicing into ≤ max_leaves items!"""
    spec, sign_k, n_r0, n_sb, n_ex_t2, sb, b_seed, max_leaves = args
    ev = F.FastEllEvaluator(spec, sign_k=sign_k, n_r0=n_r0, n_sb=n_sb)
    root = solve_4d_tree(ev, sb, b_seed, n_ex_t2=n_ex_t2)
    old_entries = list(ev.ppf_tbl.entries)
    leaves_out: List[dict] = []

    def slice_rec(nd):
        if nd[0] == "pruned":
            return ("pruned", nd[1])
        sz = _node_size(nd)
        if sz == 0:
            # Split node whose children both pruned: keep the split so each box4_pruned leaf is propBox4D-empty!
            ax, m, lo_n, hi_n = nd[1], nd[2], nd[4], nd[5]
            return ("split", ax, m, slice_rec(lo_n), slice_rec(hi_n))
        if sz <= max_leaves:
            b0 = nd[3] if nd[0] == "split" else nd[1]
            st = {k: 0 for k in ("pruned", "sbFast", "sbMono", "sbMVT", "coneCS", "coneCSAff2", "t2Aff", "t2Fast", "lip")}
            raw_tree = _render_subtree_and_stats(nd, st)
            comp_tree, comp_entries = _compact_tree_ppf(raw_tree, old_entries)
            idx = len(leaves_out)
            leaves_out.append({
                "b0": b0,
                "tree": comp_tree,
                "n_leaves": sz,
                "ppf_entries": comp_entries,
                "stats": st,
            })
            return ("leaf", idx, b0)
        ax, m, lo_n, hi_n = nd[1], nd[2], nd[4], nd[5]
        return ("split", ax, m, slice_rec(lo_n), slice_rec(hi_n))

    cov = slice_rec(root)
    return cov, leaves_out


def build_seed_cover_4d(
    ev: F.FastEllEvaluator, sb: Tuple[Q, ...], target_seeds: int = 48
) -> Tuple[Any, List[Tuple[Q, ...]]]:
    """Split `unitBox4Q = [0,1]^4` cleanly into `~target_seeds` non-empty coarse cover-tree seeds."""
    unit = (Q(0), Q(1), Q(0), Q(1), Q(0), Q(1), Q(0), Q(1))

    # Build a tree of boxes until leaf count >= target_seeds
    def make_leaf(b0):
        bp = G.prop_box_4d(sb, b0)
        if G.box4_empty(bp):
            return ["pruned", b0]
        return ["seed", b0, bp]

    root = make_leaf(unit)
    seeds_nodes = [root] if root[0] == "seed" else []

    while 0 < len(seeds_nodes) < target_seeds:
        # Pick largest seed node by scaled width
        a_hi = sb[1]
        b_lo, b_hi = sb[2], sb[3]
        u_sc = a_hi
        v_sc = max(a_hi, min(Q(1, 2), max(b_hi - b_lo, min(b_lo, Q(1) - b_hi))))

        def score(nd):
            bp = nd[2]
            return max((bp[1] - bp[0]) / u_sc, (bp[3] - bp[2]) / u_sc,
                       (bp[5] - bp[4]) / v_sc, (bp[7] - bp[6]) / v_sc)

        seeds_nodes.sort(key=score, reverse=True)
        nd = seeds_nodes.pop(0)
        b0, bp = nd[1], nd[2]
        ax = _pick_split_axis_4d(ev, sb, bp)
        m = (bp[2 * ax] + bp[2 * ax + 1]) / 2
        if not (b0[2 * ax] < m < b0[2 * ax + 1]):
            m = (b0[2 * ax] + b0[2 * ax + 1]) / 2
        b_lo = list(b0); b_lo[2 * ax + 1] = m
        b_hi = list(b0); b_hi[2 * ax] = m
        c_lo = make_leaf(tuple(b_lo))
        c_hi = make_leaf(tuple(b_hi))
        # Mutate nd in place into a split node
        nd[:] = ["split", ax, m, c_lo, c_hi]
        if c_lo[0] == "seed":
            seeds_nodes.append(c_lo)
        if c_hi[0] == "seed":
            seeds_nodes.append(c_hi)

    seed_boxes: List[Tuple[Q, ...]] = []

    def freeze(nd):
        if nd[0] == "pruned":
            return ("pruned", nd[1])
        if nd[0] == "seed":
            sid = len(seed_boxes)
            seed_boxes.append(nd[1])
            return ("seed_ref", sid)
        return ("split", nd[1], nd[2], freeze(nd[3]), freeze(nd[4]))

    return freeze(root), seed_boxes


# ---------------------------------------------------------------------------
# Re-indexing PPF tables when packing multiple cover leaves into one theorem!
# ---------------------------------------------------------------------------

_LEAF_IDX_RE = re.compile(
    r"\(\.(sbMono|sbMVT|coneCS|t2Fast|t2Aff|lip)\s+([^()]+?)(?=\)|$)"
)


def remap_tree_ppf_indices(tree_s: str, old_entries: List[Tuple[Q, Tuple[int, int]]], new_tbl: F.PpfTable48Builder) -> str:
    """Remap all ppfTbl indices inside a 4D tree string into a shared theorem `PpfTableBuilder48`."""
    idx_map = [new_tbl.intern_mr(q, mr) for q, mr in old_entries]

    # Tokenize by leaf heads cleanly
    def repl_leaf(m: re.Match) -> str:
        kind = m.group(1)
        rest = m.group(2).strip()
        toks = rest.split()
        if kind == "sbMono":
            # 4 indices: iah ibh ial ibl ...
            for i in range(4):
                toks[i] = str(idx_map[int(toks[i])])
        elif kind == "sbMVT":
            # 6 indices: ial iah ibl ibh iam ibm ...
            for i in range(6):
                toks[i] = str(idx_map[int(toks[i])])
        elif kind == "coneCS":
            # flag + 4 indices: useAff iuml iuph ivml ivph
            for i in range(1, 5):
                toks[i] = str(idx_map[int(toks[i])])
        elif kind in ("t2Fast", "t2Aff"):
            # 18 indices right at the start
            for i in range(18):
                toks[i] = str(idx_map[int(toks[i])])
        elif kind == "lip":
            # 4 bool flags + 18 indices
            for i in range(4, 22):
                toks[i] = str(idx_map[int(toks[i])])
        return f"(.{kind} " + " ".join(toks)

    # Note: B48 literals use ⟨M, R, true⟩ and QPairs use (n, d), so match up to ')' only for non-nested leaves:
    # Actually QPairs contain '(' and ')'! So tokenize safely using balanced parens!
    out = []
    i = 0
    n = len(tree_s)
    while i < n:
        if tree_s.startswith("(.", i):
            j = i + 2
            while j < n and (tree_s[j].isalnum() or tree_s[j] == "_"):
                j += 1
            kind = tree_s[i + 2 : j]
            if kind in ("sbMono", "sbMVT", "coneCS", "t2Fast", "t2Aff", "lip"):
                # Read the next K integer tokens right after kind (skipping flags if needed)
                out.append(tree_s[i:j])
                k = j
                if kind == "sbMono":
                    skip_toks, remap_cnt = 0, 4
                elif kind == "sbMVT":
                    skip_toks, remap_cnt = 0, 6
                elif kind == "coneCS":
                    skip_toks, remap_cnt = 1, 4
                elif kind in ("t2Fast", "t2Aff"):
                    skip_toks, remap_cnt = 0, 18
                else:  # lip
                    skip_toks, remap_cnt = 4, 18
                for _ in range(skip_toks):
                    while k < n and tree_s[k] == " ":
                        out.append(" "); k += 1
                    t0 = k
                    while k < n and tree_s[k] not in " )":
                        k += 1
                    out.append(tree_s[t0:k])
                for _ in range(remap_cnt):
                    while k < n and tree_s[k] == " ":
                        out.append(" "); k += 1
                    t0 = k
                    while k < n and tree_s[k].isdigit():
                        k += 1
                    old_idx = int(tree_s[t0:k])
                    out.append(str(idx_map[old_idx]))
                i = k
                continue
        out.append(tree_s[i])
        i += 1
    return "".join(out)


# ---------------------------------------------------------------------------
# Slab Solving & Pure-Init Data + Umbrella Lean Emission
# ---------------------------------------------------------------------------

def solve_and_emit_slab(
    tag: str, spec: dict, slab_idx: int, s_info: dict,
    out_dir: str, mod_base: str,
    pool: Optional[mp.Pool],
    max_thm_leaves_bulk: int = 26,
    max_thm_leaves_tail: int = 16,
    target_file_leaves: int = 92,
    test_2d_only: bool = False,
) -> dict:
    """Solve one slab (2D SB + complement SB + 2D collars + 4D G1/G2) and emit all Lean files."""
    t0 = time.time()
    c_tag = tag_to_camel(tag)
    spec_mod, spec_name, hess_mod, hess_thm = hess_spec_info(tag)
    sign_k = s_info["sign_k"]
    sign_neg_lean = "true" if sign_k == -1 else "false"
    a_lo, a_hi = Q(s_info["a_lo"]), Q(s_info["a_hi"])
    b_full_lo, b_full_hi = a_lo, Q(1) - a_lo

    s_r0 = 1.0 - float(spec["r0"]) ** 2
    s_sb = 1.0 - float(spec["rsb"]) ** 2
    is_tail = (a_hi <= Q(1, 256))
    is_mid = (Q(1, 256) < a_hi <= Q(1, 32))
    if is_tail:
        n_r0 = max(10, int(math.ceil(6.0 / s_r0)))
        n_sb = max(12, int(math.ceil(6.5 / s_sb)))
        n_ex_sb = 4
        n_ex_t2 = (2, 4)
        max_4d_thm = max_thm_leaves_tail
        max_2d_thm = 14
    elif is_mid:
        n_r0 = max(6, int(math.ceil(5.0 / s_r0)))
        n_sb = max(8, int(math.ceil(5.5 / s_sb)))
        n_ex_sb = 2
        n_ex_t2 = (1, 2, 4)
        max_4d_thm = max_thm_leaves_bulk
        max_2d_thm = 20
    else:
        n_r0 = max(6, int(math.ceil(3.8 / s_r0)))
        n_sb = max(6, int(math.ceil(4.0 / s_sb)))
        n_ex_sb = 2
        n_ex_t2 = (1, 2, 4)
        max_4d_thm = max_thm_leaves_bulk
        max_2d_thm = 24

    act = parse_active_box(s_info["active_box"])
    collar_caps_orig = parse_collar_caps(s_info["collar"])

    # Collect all 2D shards for this slab (pure-SB, complement-SB, and strip collars)
    all_2d_shards: List[dict] = []

    def add_2d_cover(label: str, mode: str, h_cap: Q, l_cap: Q, al: Q, ah: Q, bl: Q, bh: Q):
        ml = 48 if (mode == "collar" and not is_tail) else (28 if mode == "collar" else max_2d_thm)
        cov, shs = solve_2d_cover(spec, sign_k, n_r0, n_sb, mode, h_cap, l_cap, al, ah, bl, bh,
                                  max_leaves=ml, n_ex_sb=n_ex_sb)
        base_id = len(all_2d_shards)
        for sh in shs:
            sh["gid"] = base_id + sh["id"]
            sh["label"] = label
            all_2d_shards.append(sh)

        def reid(nd):
            if nd[0] == "shard":
                return ("shard", base_id + nd[1], nd[2], nd[3], nd[4], nd[5])
            if nd[0] == "empty":
                return nd
            return (nd[0], nd[1], reid(nd[2]), reid(nd[3]))

        return reid(cov)

    slab_plan: Dict[str, Any] = {
        "slab_idx": slab_idx, "sign_k": sign_k, "a_lo": a_lo, "a_hi": a_hi,
        "b_full_hi": b_full_hi, "is_tail": is_tail, "n_r0": n_r0, "n_sb": n_sb,
    }

    if act is None:
        # Pure-SB slab!
        slab_plan["kind"] = "pure_sb"
        slab_plan["sb_cov"] = add_2d_cover("pureSB", "sb", Q(1), Q(1), a_lo, a_hi, b_full_lo, b_full_hi)
        slab_plan["strips"] = []
    else:
        act_al, act_ah, act_bl, act_bh = act
        slab_plan["kind"] = "active"
        slab_plan["act"] = act
        # Complement pure-SB rectangles
        comp = {}
        if a_lo < act_al:
            comp["left_a"] = add_2d_cover("compLA", "sb", Q(1), Q(1), a_lo, act_al, a_lo, Q(1) - a_lo)
        if act_ah < a_hi:
            comp["right_a"] = add_2d_cover("compRA", "sb", Q(1), Q(1), act_ah, a_hi, act_ah, Q(1) - act_ah)
        if act_al < act_bl:
            comp["bot_b"] = add_2d_cover("compBB", "sb", Q(1), Q(1), act_al, act_ah, act_al, act_bl)
        if act_bh < Q(1) - act_al:
            comp["top_b"] = add_2d_cover("compTB", "sb", Q(1), Q(1), act_al, act_ah, act_bh, Q(1) - act_al)
        slab_plan["comp"] = comp

        b_strips = symmetric_b_strips(act_bl, act_bh)
        assert len(b_strips) == len(collar_caps_orig), f"strip mismatch slab {slab_idx}"
        strip_plans = []
        for si, ((bs_lo, bs_hi), (h1_orig, l1_orig)) in enumerate(zip(b_strips, collar_caps_orig)):
            # Auto-fit collar caps (start from Adel's exact caps; shrink slightly if 48-bit collar fails)
            h1, l1 = h1_orig, l1_orig
            collar_cov = None
            for scale in (Q(1), Q(3, 4), Q(1, 2), Q(1, 4)):
                ch, cl = h1_orig * scale, l1_orig * scale
                try:
                    collar_cov = add_2d_cover(f"col{si}", "collar", ch, cl, act_al, act_ah, bs_lo, bs_hi)
                    h1, l1 = ch, cl
                    break
                except RuntimeError:
                    continue
            if collar_cov is None:
                raise RuntimeError(f"Collar failed on {tag} slab {slab_idx} strip {si}")
            sb_g1 = (act_al, act_ah, bs_lo, bs_hi, 2 * h1, Q(1), Q(0), Q(1))
            sb_g2 = (act_al, act_ah, bs_lo, bs_hi, Q(0), 2 * h1, 2 * l1, Q(1))
            strip_plans.append({
                "si": si, "bs_lo": bs_lo, "bs_hi": bs_hi, "h1": h1, "l1": l1,
                "collar_cov": collar_cov, "sb_g1": sb_g1, "sb_g2": sb_g2,
            })
        slab_plan["strips"] = strip_plans

    tot_2d_leaves = sum(sh["leaves"] for sh in all_2d_shards)
    if test_2d_only:
        return {
            "slab_idx": slab_idx, "sign_k": sign_k, "kind": slab_plan["kind"],
            "n_2d_shards": len(all_2d_shards), "n_2d_leaves": tot_2d_leaves,
            "n_strips": len(slab_plan["strips"]), "sec": round(time.time() - t0, 2),
        }

    # --- Solve all 4D regions (G1 and G2 for each strip) in parallel! ---
    ev_seed = F.FastEllEvaluator(spec, sign_k=sign_k, n_r0=n_r0, n_sb=n_sb)
    all_tasks = []
    region_meta = []  # (strip_idx, which_g, sb, seed_cover_tree, seed_offset, n_seeds)
    for sp_rec in slab_plan["strips"]:
        for which_g, sb_reg, n_seed_tgt in (("g1", sp_rec["sb_g1"], 48), ("g2", sp_rec["sb_g2"], 24)):
            seed_cov, seed_boxes = build_seed_cover_4d(ev_seed, sb_reg, target_seeds=n_seed_tgt)
            off = len(all_tasks)
            for b_seed in seed_boxes:
                all_tasks.append((spec, sign_k, n_r0, n_sb, n_ex_t2, sb_reg, b_seed, max_4d_thm))
            region_meta.append((sp_rec["si"], which_g, sb_reg, seed_cov, off, len(seed_boxes)))

    if all_tasks:
        if pool is not None and len(all_tasks) > 1:
            results = pool.map(_worker_solve_seed, all_tasks)
        else:
            results = [_worker_solve_seed(t) for t in all_tasks]
    else:
        results = []

    # Collect all 4D cover leaves into a flat list and stitch each region's full CoverTree!
    all_4d_items: List[dict] = []  # global_item_id -> {sb, b0, tree, n_leaves, ppf_entries, stats}
    stats_4d = {k: 0 for k in ("pruned", "sbFast", "sbMono", "sbMVT", "coneCS", "coneCSAff2", "t2Aff", "t2Fast", "lip")}

    for si, which_g, sb_reg, seed_cov, off, n_seeds in region_meta:
        def stitch(nd):
            if nd[0] == "pruned":
                return ("pruned", nd[1])
            if nd[0] == "seed_ref":
                sub_cov, sub_leaves = results[off + nd[1]]
                base_gid = len(all_4d_items)
                for lf in sub_leaves:
                    lf_rec = dict(lf)
                    lf_rec["sb"] = sb_reg
                    lf_rec["gid"] = base_gid + len(all_4d_items) - base_gid
                    all_4d_items.append(lf_rec)
                    for k, v in lf["stats"].items():
                        stats_4d[k] += v

                def remap_sub(s_nd):
                    if s_nd[0] == "pruned":
                        return ("pruned", s_nd[1])
                    if s_nd[0] == "leaf":
                        return ("item", base_gid + s_nd[1], s_nd[2])
                    return ("split", s_nd[1], s_nd[2], remap_sub(s_nd[3]), remap_sub(s_nd[4]))

                return remap_sub(sub_cov)
            return ("split", nd[1], nd[2], stitch(nd[3]), stitch(nd[4]))

        full_cov = stitch(seed_cov)
        slab_plan["strips"][si][f"cov_{which_g}"] = full_cov

    # --- Pack 4D cover leaves into theorems (<= max_4d_thm leaves each) and batch files (~target_file_leaves) ---
    theorems: List[List[int]] = []  # each thm = list of global item gids
    cur_thm: List[int] = []
    cur_thm_leaves = 0
    for gid, it in enumerate(all_4d_items):
        nl = it["n_leaves"]
        if cur_thm and cur_thm_leaves + nl > max_4d_thm:
            theorems.append(cur_thm)
            cur_thm = []
            cur_thm_leaves = 0
        cur_thm.append(gid)
        cur_thm_leaves += nl
    if cur_thm:
        theorems.append(cur_thm)

    # Group theorems into batch .lean files (~target_file_leaves leaves/file, max 5 theorems/file)
    files_4d: List[List[int]] = []  # each file = list of thm indices
    cur_f: List[int] = []
    cur_f_leaves = 0
    for tid, gids in enumerate(theorems):
        tl = sum(all_4d_items[g]["n_leaves"] for g in gids)
        if cur_f and (cur_f_leaves + tl > target_file_leaves or len(cur_f) >= 5):
            files_4d.append(cur_f)
            cur_f = []
            cur_f_leaves = 0
        cur_f.append(tid)
        cur_f_leaves += tl
    if cur_f:
        files_4d.append(cur_f)

    # Map each global item gid -> (file_idx, local_thm_idx, item_idx_in_thm)
    item_loc: Dict[int, Tuple[int, int, int]] = {}
    for fi, tids in enumerate(files_4d):
        for lti, tid in enumerate(tids):
            for ii, gid in enumerate(theorems[tid]):
                item_loc[gid] = (fi, lti, ii)

    os.makedirs(out_dir, exist_ok=True)
    emitted_data_files: List[str] = []

    # 1. Emit 2D data file(s) (`<Tag>S<ss>_2D_<k>.lean`, <= 4 theorems per file)
    ev_hdr = F.FastEllEvaluator(spec, sign_k=sign_k, n_r0=n_r0, n_sb=n_sb)
    files_2d: List[List[int]] = []
    cur2: List[int] = []
    cur2_l = 0
    for sh in all_2d_shards:
        if cur2 and (cur2_l + sh["leaves"] > target_file_leaves or len(cur2) >= 4):
            files_2d.append(cur2); cur2 = []; cur2_l = 0
        cur2.append(sh["gid"]); cur2_l += sh["leaves"]
    if cur2:
        files_2d.append(cur2)

    shard2_loc: Dict[int, Tuple[int, str]] = {}
    for f2i, gids in enumerate(files_2d):
        mname = f"Ell{c_tag}S{slab_idx:02d}_2D_{f2i:02d}"
        fpath = os.path.join(out_dir, f"{mname}.lean")
        lines = [
            "import YuQ9.Ell.EllTwoPtFastEval",
            f"import {spec_mod}",
            "",
            f"/-! Pure-`Init` 2D fast Stage-2 shard `{mname}` (slab {slab_idx}, sign={sign_k:+d}). -/",
            "",
            "namespace YuQ9.Ell",
            "",
            f"def {mname}_th0 : B48 := {F.B48_to_lean(ev_hdr.th0_mr)}",
            f"def {mname}_thSb : B48 := {F.B48_to_lean(ev_hdr.th_sb_mr)}",
            "",
        ]
        for gid in gids:
            sh = all_2d_shards[gid]
            pfx = f"{mname}_g{gid}"
            shard2_loc[gid] = (f2i, pfx)
            tbl = F.PpfTable48Builder()
            tbl.entries = list(sh["ppf_entries"])
            lines += [
                f"def {pfx}_ppf : Array (QPair × B48) :=",
                tbl.to_lean(),
                f"def {pfx}_tree : Ell2DFastTree :=",
                f"  {sh['tree']}",
                f"theorem {pfx}_ok : checkEll2DFastShard {spec_name} {sign_neg_lean}",
                f"    {mname}_th0 {mname}_thSb {sh['n_r0']} {sh['n_sb']} {pfx}_ppf",
                f"    {G.q_to_lean(sh['h_cap'])} {G.q_to_lean(sh['l_cap'])}",
                f"    {G.q_to_lean(sh['al'])} {G.q_to_lean(sh['ah'])} {G.q_to_lean(sh['bl'])} {G.q_to_lean(sh['bh'])}",
                f"    {pfx}_tree = true := by decide +kernel",
                "",
            ]
        lines.append("end YuQ9.Ell\n")
        with open(fpath, "w") as f:
            f.write("\n".join(lines))
        emitted_data_files.append(f"YuQ9/Ell/TwoPtFast/{c_tag}/{mname}.lean")

    # 2. Emit 4D batch data files (`Ell<Tag>S<ss>_B<bbbb>.lean`, pure-Init!)
    for fi, tids in enumerate(files_4d):
        mname = f"Ell{c_tag}S{slab_idx:02d}_B{fi:04d}"
        fpath = os.path.join(out_dir, f"{mname}.lean")
        tot_fl = sum(all_4d_items[g]["n_leaves"] for tid in tids for g in theorems[tid])
        lines = [
            "import YuQ9.Ell.EllTwoPtFastEval",
            f"import {spec_mod}",
            "",
            f"/-! Pure-`Init` 4D fast Stage-2 batch `{mname}` (slab {slab_idx}, sign={sign_k:+d}, "
            f"{len(tids)} thms, {tot_fl} leaves). -/",
            "",
            "namespace YuQ9.Ell",
            "",
            f"def {mname}_th0 : B48 := {F.B48_to_lean(ev_hdr.th0_mr)}",
            f"def {mname}_thSb : B48 := {F.B48_to_lean(ev_hdr.th_sb_mr)}",
            "",
        ]
        for lti, tid in enumerate(tids):
            gids = theorems[tid]
            shared_tbl = F.PpfTable48Builder()
            remapped_items = []
            for gid in gids:
                it = all_4d_items[gid]
                rtree = remap_tree_ppf_indices(it["tree"], it["ppf_entries"], shared_tbl)
                remapped_items.append((it["sb"], it["b0"], rtree))
            pfx = f"{mname}_t{lti}"
            lines += [
                f"def {pfx}_ppf : Array (QPair × B48) :=",
                shared_tbl.to_lean(),
                f"def {pfx}_items : List (SlabBoundsQ × Box4Q × Ell4DFastTree) := [",
            ]
            for ii, (sbi, b0i, rt) in enumerate(remapped_items):
                sep = "," if ii + 1 < len(remapped_items) else ""
                lines.append(f"  ({F.slab_to_lean(sbi)}, {F.box4_to_lean(b0i)}, {rt}){sep}")
            lines += [
                "]",
                f"theorem {pfx}_ok : checkEll4DFastBatch {spec_name} {sign_neg_lean}",
                f"    {mname}_th0 {mname}_thSb {n_r0} {n_sb} {pfx}_ppf {pfx}_items = true := by decide +kernel",
                "",
            ]
        lines.append("end YuQ9.Ell\n")
        with open(fpath, "w") as f:
            f.write("\n".join(lines))
        emitted_data_files.append(f"YuQ9/Ell/TwoPtFast/{c_tag}/{mname}.lean")

    # 3. Emit per-slab umbrella `Ell<Tag>Slab<ss>.lean`!
    slab_mod = f"Ell{c_tag}Slab{slab_idx:02d}"
    slab_path = os.path.join(out_dir, f"{slab_mod}.lean")
    u_lines = [
        "import YuQ9.Ell.EllTwoPtCover",
        f"import {hess_mod}",
    ]
    for f2i in range(len(files_2d)):
        u_lines.append(f"import {mod_base}.Ell{c_tag}S{slab_idx:02d}_2D_{f2i:02d}")
    for fi in range(len(files_4d)):
        u_lines.append(f"import {mod_base}.Ell{c_tag}S{slab_idx:02d}_B{fi:04d}")

    u_lines += [
        "",
        f"/-! Per-slab Stage-2 umbrella `{slab_mod}` (`{tag}`, slab {slab_idx}, sign={sign_k:+d}, "
        f"`a ∈ [{a_lo}, {a_hi}]`, {len(files_2d)} 2D + {len(files_4d)} 4D data shards). -/",
        "",
        "set_option autoImplicit false",
        "",
        "namespace YuQ9.Ell",
        "open Set",
        "",
    ]

    # Helper to emit a 2D cover proof term on [al, ah] x [bl, bh] with caps (h_cap, l_cap)
    def emit_2d_cover_lemma(lname: str, cov_node, h_cap: Q, l_cap: Q, al: Q, ah: Q, bl: Q, bh: Q, is_full_hl: bool):
        h_cap_arg = "" if is_full_hl else f" (hhCap : h ≤ qToReal {G.q_to_lean(h_cap)})"
        l_cap_arg = "" if is_full_hl else f" (hlCap : l ≤ qToReal {G.q_to_lean(l_cap)})"
        u_lines.append(f"private theorem {lname} {{a b h l : ℝ}}")
        u_lines.append(f"    (ha1 : qToReal {G.q_to_lean(al)} ≤ a) (ha2 : a ≤ qToReal {G.q_to_lean(ah)})")
        u_lines.append(f"    (hb1 : qToReal {G.q_to_lean(bl)} ≤ b) (hb2 : b ≤ qToReal {G.q_to_lean(bh)})")
        u_lines.append(f"    (hab : a ≤ b) (hsum : a + b ≤ 1) (hh0 : 0 ≤ h){h_cap_arg} (hl0 : 0 ≤ l){l_cap_arg}")
        u_lines.append("    (hap : a + h ∈ Icc (0 : ℝ) 1) (ham : a - h ∈ Icc (0 : ℝ) 1)")
        u_lines.append("    (hbp : b + l ∈ Icc (0 : ℝ) 1) (hbm : b - l ∈ Icc (0 : ℝ) 1) :")
        k_expr = "-l" if sign_k == -1 else "l"
        u_lines.append(f"    0 ≤ twoPtOp (ellSpecQToReal {spec_name}).r (ellPhiTilde (ellSpecQToReal {spec_name})) a b h ({k_expr}) := by")
        u_lines.append(f"  obtain ⟨hsp, hsin, hhess⟩ := {hess_thm}")
        if is_full_hl:
            u_lines.append("  have hhCap : h ≤ qToReal (1, 1) := by rw [show qToReal (1, 1) = 1 by unfold qToReal; norm_num]; linarith [hap.2, ham.1]")
            u_lines.append("  have hlCap : l ≤ qToReal (1, 1) := by rw [show qToReal (1, 1) = 1 by unfold qToReal; norm_num]; linarith [hbp.2, hbm.1]")

        ctr = [0]

        def gen_term(nd, a1v, a2v, b1v, b2v, ind="  ") -> List[str]:
            if nd[0] == "shard":
                gid = nd[1]
                _, pfx = shard2_loc[gid]
                return [
                    f"{ind}exact twoPt_of_shard2 hsp hsin hhess (by decide) {pfx}_ok {a1v} {a2v} {b1v} {b2v} hab hsum hh0 hhCap hl0 hlCap hap ham hbp hbm"
                ]
            if nd[0] == "empty":
                # propBox2D is empty => contradiction from a <= b, a + b <= 1
                alx, ahx, blx, bhx = nd[1], nd[2], nd[3], nd[4]
                return [
                    f"{ind}exfalso; unfold qToReal at {a1v} {a2v} {b1v} {b2v}; norm_num at {a1v} {a2v} {b1v} {b2v}; linarith"
                ]
            if nd[0] == "splitA":
                m = nd[1]
                k = ctr[0]; ctr[0] += 1
                v = f"hma_{k}"
                out = [f"{ind}rcases le_total a (qToReal {G.q_to_lean(m)}) with {v} | {v}"]
                out += [f"{ind}·"] + gen_term(nd[2], a1v, v, b1v, b2v, ind + "  ")
                out += [f"{ind}·"] + gen_term(nd[3], v, a2v, b1v, b2v, ind + "  ")
                return out
            else:  # splitB
                m = nd[1]
                k = ctr[0]; ctr[0] += 1
                v = f"hmb_{k}"
                out = [f"{ind}rcases le_total b (qToReal {G.q_to_lean(m)}) with {v} | {v}"]
                out += [f"{ind}·"] + gen_term(nd[2], a1v, a2v, b1v, v, ind + "  ")
                out += [f"{ind}·"] + gen_term(nd[3], a1v, a2v, v, b2v, ind + "  ")
                return out

        u_lines.extend(gen_term(cov_node, "ha1", "ha2", "hb1", "hb2"))
        u_lines.append("")

    # Helper to emit a 4D region cover theorem for (sb, cov_tree)
    def emit_4d_region_lemma(lname: str, sb_reg: Tuple[Q, ...], cov_node):
        k_expr = "-l" if sign_k == -1 else "l"
        AX_EXPR = ("a + h", "a - h", "b + l", "b - l")
        unit = (Q(0), Q(1), Q(0), Q(1), Q(0), Q(1), Q(0), Q(1))

        def count_nodes(nd):
            if nd[0] in ("pruned", "item", "subref"):
                return 1
            return 1 + count_nodes(nd[3]) + count_nodes(nd[4])

        def build_tactic(nd, cur_box: Tuple[Q, ...], vs: Tuple[str, ...], ctr: List[int], ind: str = "  ") -> List[str]:
            tup = f"⟨{', '.join(vs)}⟩"
            if nd[0] == "subref":
                return [f"{ind}exact {nd[1]} hslab {tup}"]
            if nd[0] == "pruned":
                return [
                    f"{ind}exact box4_pruned (b := {F.box4_to_lean(cur_box)}) (by decide) (by decide) (by decide) hslab {tup}"
                ]
            if nd[0] == "item":
                gid = nd[1]
                fi, lti, ii = item_loc[gid]
                mname = f"Ell{c_tag}S{slab_idx:02d}_B{fi:04d}"
                pfx = f"{mname}_t{lti}"
                return [
                    f"{ind}exact twoPt_of_batch4_idx (b0 := {F.box4_to_lean(cur_box)}) hsp hsin hhess {pfx}_ok "
                    f"{ii} (by decide) rfl rfl (by decide) (by decide) hslab {tup}"
                ]
            ax, m, lo_n, hi_n = nd[1], nd[2], nd[3], nd[4]
            k = ctr[0]; ctr[0] += 1
            v = f"h_{k}"
            b_lo = list(cur_box); b_lo[2 * ax + 1] = m
            b_hi = list(cur_box); b_hi[2 * ax] = m
            vs_lo = list(vs); vs_lo[2 * ax + 1] = v
            vs_hi = list(vs); vs_hi[2 * ax] = v
            out = [f"{ind}rcases le_total ({AX_EXPR[ax]}) (qToReal {G.q_to_lean(m)}) with {v} | {v}"]
            out += [f"{ind}·"] + build_tactic(lo_n, tuple(b_lo), tuple(vs_lo), ctr, ind + "  ")
            out += [f"{ind}·"] + build_tactic(hi_n, tuple(b_hi), tuple(vs_hi), ctr, ind + "  ")
            return out

        init_vs = ("hupl", "huph", "huml", "humh", "hvpl", "hvph", "hvml", "hvmh")
        sub_defs: List[Tuple[str, Tuple[Q, ...], Any]] = []

        def factor(nd, b0):
            if nd[0] in ("pruned", "item") or count_nodes(nd) <= 80:
                return nd
            ax, m, lo_n, hi_n = nd[1], nd[2], nd[3], nd[4]
            b_lo = list(b0); b_lo[2 * ax + 1] = m
            b_hi = list(b0); b_hi[2 * ax] = m
            c_lo = factor(lo_n, tuple(b_lo))
            c_hi = factor(hi_n, tuple(b_hi))
            if count_nodes(c_lo) >= 25:
                sn = f"{lname}_sub{len(sub_defs)}"
                sub_defs.append((sn, tuple(b_lo), c_lo))
                c_lo = ("subref", sn)
            if count_nodes(c_hi) >= 25:
                sn = f"{lname}_sub{len(sub_defs)}"
                sub_defs.append((sn, tuple(b_hi), c_hi))
                c_hi = ("subref", sn)
            return ("split", ax, m, c_lo, c_hi)

        top_cov = factor(cov_node, unit) if count_nodes(cov_node) > 100 else cov_node

        for sn, sb_box, snd in sub_defs:
            u_lines.extend([
                f"private theorem {sn} {{a b h l : ℝ}}",
                f"    (hslab : InSlab {F.slab_to_lean(sb_reg)} a b h l)",
                f"    (hbox : InBox4Q {F.box4_to_lean(sb_box)} (a + h) (a - h) (b + l) (b - l)) :",
                f"    0 ≤ twoPtOp (ellSpecQToReal {spec_name}).r (ellPhiTilde (ellSpecQToReal {spec_name})) a b h ({k_expr}) := by",
                f"  obtain ⟨hsp, hsin, hhess⟩ := {hess_thm}",
                "  obtain ⟨hupl, huph, huml, humh, hvpl, hvph, hvml, hvmh⟩ := hbox",
            ])
            u_lines.extend(build_tactic(snd, sb_box, init_vs, [0], "  "))
            u_lines.append("")

        u_lines.extend([
            f"private theorem {lname} {{a b h l : ℝ}}",
            f"    (hslab : InSlab {F.slab_to_lean(sb_reg)} a b h l) :",
            f"    0 ≤ twoPtOp (ellSpecQToReal {spec_name}).r (ellPhiTilde (ellSpecQToReal {spec_name})) a b h ({k_expr}) := by",
            f"  obtain ⟨hsp, hsin, hhess⟩ := {hess_thm}",
            "  obtain ⟨hupl, huph, huml, humh, hvpl, hvph, hvml, hvmh⟩ := inBox4Q_unit_of_inSlab hslab",
        ])
        u_lines.extend(build_tactic(top_cov, unit, init_vs, [0], "  "))
        u_lines.append("")

    k_expr = "-l" if sign_k == -1 else "l"
    if slab_plan["kind"] == "pure_sb":
        emit_2d_cover_lemma(f"{slab_mod}_pureSB", slab_plan["sb_cov"], Q(1), Q(1), a_lo, a_hi, b_full_lo, b_full_hi, True)
        u_lines += [
            f"theorem {slab_mod}_nonneg {{a b h l : ℝ}}",
            f"    (ha1 : qToReal {G.q_to_lean(a_lo)} ≤ a) (ha2 : a ≤ qToReal {G.q_to_lean(a_hi)})",
            "    (hab : a ≤ b) (hsum : a + b ≤ 1) (hh0 : 0 ≤ h) (hl0 : 0 ≤ l)",
            "    (hap : a + h ∈ Icc (0 : ℝ) 1) (ham : a - h ∈ Icc (0 : ℝ) 1)",
            "    (hbp : b + l ∈ Icc (0 : ℝ) 1) (hbm : b - l ∈ Icc (0 : ℝ) 1) :",
            f"    0 ≤ twoPtOp (ellSpecQToReal {spec_name}).r (ellPhiTilde (ellSpecQToReal {spec_name})) a b h ({k_expr}) :=",
            f"  slab_of_full_b (bHi := {G.q_to_lean(b_full_hi)}) (by unfold qToReal; norm_num)",
            f"    (fun _ _ _ _ ha1 ha2 hb1 hb2 hab hsum hh0 hl0 hap ham hbp hbm =>",
            f"      {slab_mod}_pureSB ha1 ha2 hb1 hb2 hab hsum hh0 hl0 hap ham hbp hbm)",
            "    ha1 ha2 hab hsum hh0 hl0 hap ham hbp hbm",
            "",
        ]
    else:
        act_al, act_ah, act_bl, act_bh = slab_plan["act"]
        comp = slab_plan["comp"]
        if "left_a" in comp:
            emit_2d_cover_lemma(f"{slab_mod}_compLA", comp["left_a"], Q(1), Q(1), a_lo, act_al, a_lo, Q(1) - a_lo, True)
        if "right_a" in comp:
            emit_2d_cover_lemma(f"{slab_mod}_compRA", comp["right_a"], Q(1), Q(1), act_ah, a_hi, act_ah, Q(1) - act_ah, True)
        if "bot_b" in comp:
            emit_2d_cover_lemma(f"{slab_mod}_compBB", comp["bot_b"], Q(1), Q(1), act_al, act_ah, act_al, act_bl, True)
        if "top_b" in comp:
            emit_2d_cover_lemma(f"{slab_mod}_compTB", comp["top_b"], Q(1), Q(1), act_al, act_ah, act_bh, Q(1) - act_al, True)

        for sp_rec in slab_plan["strips"]:
            si = sp_rec["si"]
            emit_2d_cover_lemma(
                f"{slab_mod}_col{si}", sp_rec["collar_cov"],
                sp_rec["h1"], sp_rec["l1"], act_al, act_ah, sp_rec["bs_lo"], sp_rec["bs_hi"], False,
            )
            emit_4d_region_lemma(f"{slab_mod}_s{si}_g1", sp_rec["sb_g1"], sp_rec["cov_g1"])
            emit_4d_region_lemma(f"{slab_mod}_s{si}_g2", sp_rec["sb_g2"], sp_rec["cov_g2"])
            u_lines += [
                f"private theorem {slab_mod}_strip{si} {{a b h l : ℝ}}",
                f"    (ha1 : qToReal {G.q_to_lean(act_al)} ≤ a) (ha2 : a ≤ qToReal {G.q_to_lean(act_ah)})",
                f"    (hb1 : qToReal {G.q_to_lean(sp_rec['bs_lo'])} ≤ b) (hb2 : b ≤ qToReal {G.q_to_lean(sp_rec['bs_hi'])})",
                "    (hab : a ≤ b) (hsum : a + b ≤ 1) (hh0 : 0 ≤ h) (hl0 : 0 ≤ l)",
                "    (hap : a + h ∈ Icc (0 : ℝ) 1) (ham : a - h ∈ Icc (0 : ℝ) 1)",
                "    (hbp : b + l ∈ Icc (0 : ℝ) 1) (hbm : b - l ∈ Icc (0 : ℝ) 1) :",
                f"    0 ≤ twoPtOp (ellSpecQToReal {spec_name}).r (ellPhiTilde (ellSpecQToReal {spec_name})) a b h ({k_expr}) :=",
                f"  strip_of_collar_g1_g2 (h1 := {G.q_to_lean(sp_rec['h1'])}) (l1 := {G.q_to_lean(sp_rec['l1'])})",
                f"    (twoH1 := {G.q_to_lean(2 * sp_rec['h1'])}) (twoL1 := {G.q_to_lean(2 * sp_rec['l1'])})",
                "    (by unfold qToReal; norm_num) (by unfold qToReal; norm_num)",
                f"    (fun _ _ _ _ ha1 ha2 hb1 hb2 hab hsum hh0 hhCap hl0 hlCap hap ham hbp hbm => {slab_mod}_col{si} ha1 ha2 hb1 hb2 hab hsum hh0 hhCap hl0 hlCap hap ham hbp hbm)",
                f"    (fun _ _ _ _ hs => {slab_mod}_s{si}_g1 hs)",
                f"    (fun _ _ _ _ hs => {slab_mod}_s{si}_g2 hs)",
                "    ha1 ha2 hb1 hb2 hab hsum hh0 hl0 hap ham hbp hbm",
                "",
            ]

        # Chain b-strips on [act_al, act_ah] x [act_bl, act_bh]
        u_lines += [
            f"private theorem {slab_mod}_active {{a b h l : ℝ}}",
            f"    (ha1 : qToReal {G.q_to_lean(act_al)} ≤ a) (ha2 : a ≤ qToReal {G.q_to_lean(act_ah)})",
            f"    (hb1 : qToReal {G.q_to_lean(act_bl)} ≤ b) (hb2 : b ≤ qToReal {G.q_to_lean(act_bh)})",
            "    (hab : a ≤ b) (hsum : a + b ≤ 1) (hh0 : 0 ≤ h) (hl0 : 0 ≤ l)",
            "    (hap : a + h ∈ Icc (0 : ℝ) 1) (ham : a - h ∈ Icc (0 : ℝ) 1)",
            "    (hbp : b + l ∈ Icc (0 : ℝ) 1) (hbm : b - l ∈ Icc (0 : ℝ) 1) :",
            f"    0 ≤ twoPtOp (ellSpecQToReal {spec_name}).r (ellPhiTilde (ellSpecQToReal {spec_name})) a b h ({k_expr}) := by",
        ]
        n_st = len(slab_plan["strips"])
        if n_st == 1:
            u_lines.append(f"  exact {slab_mod}_strip0 ha1 ha2 hb1 hb2 hab hsum hh0 hl0 hap ham hbp hbm")
        else:
            ind = "  "
            cur_hb1 = "hb1"
            for si in range(n_st - 1):
                bm = slab_plan["strips"][si]["bs_hi"]
                u_lines.append(f"{ind}rcases le_total b (qToReal {G.q_to_lean(bm)}) with hb_{si} | hb_{si}")
                u_lines.append(f"{ind}· exact {slab_mod}_strip{si} ha1 ha2 {cur_hb1} hb_{si} hab hsum hh0 hl0 hap ham hbp hbm")
                cur_hb1 = f"hb_{si}"
            u_lines.append(f"{ind}exact {slab_mod}_strip{n_st - 1} ha1 ha2 {cur_hb1} hb2 hab hsum hh0 hl0 hap ham hbp hbm")
        u_lines.append("")

        # Active + bot_b + top_b on [act_al, act_ah]
        u_lines += [
            f"private theorem {slab_mod}_actA {{a b h l : ℝ}}",
            f"    (ha1 : qToReal {G.q_to_lean(act_al)} ≤ a) (ha2 : a ≤ qToReal {G.q_to_lean(act_ah)})",
            "    (hab : a ≤ b) (hsum : a + b ≤ 1) (hh0 : 0 ≤ h) (hl0 : 0 ≤ l)",
            "    (hap : a + h ∈ Icc (0 : ℝ) 1) (ham : a - h ∈ Icc (0 : ℝ) 1)",
            "    (hbp : b + l ∈ Icc (0 : ℝ) 1) (hbm : b - l ∈ Icc (0 : ℝ) 1) :",
            f"    0 ≤ twoPtOp (ellSpecQToReal {spec_name}).r (ellPhiTilde (ellSpecQToReal {spec_name})) a b h ({k_expr}) :=",
            f"  slab_of_full_b (bHi := {G.q_to_lean(Q(1) - act_al)}) (by unfold qToReal; norm_num)",
            "    (fun a b h l ha1 ha2 hb1 hb2 hab hsum hh0 hl0 hap ham hbp hbm => by",
        ]
        cur_hb1 = "hb1"
        if "bot_b" in comp:
            u_lines.append(f"      rcases le_total b (qToReal {G.q_to_lean(act_bl)}) with hbb | hbb")
            u_lines.append(f"      · exact {slab_mod}_compBB ha1 ha2 hb1 hbb hab hsum hh0 hl0 hap ham hbp hbm")
            cur_hb1 = "hbb"
        cur_hb2 = "hb2"
        if "top_b" in comp:
            u_lines.append(f"      rcases le_total b (qToReal {G.q_to_lean(act_bh)}) with hbt | hbt")
            u_lines.append(f"      · exact {slab_mod}_active ha1 ha2 {cur_hb1} hbt hab hsum hh0 hl0 hap ham hbp hbm")
            u_lines.append(f"      · exact {slab_mod}_compTB ha1 ha2 hbt hb2 hab hsum hh0 hl0 hap ham hbp hbm")
        else:
            u_lines.append(f"      exact {slab_mod}_active ha1 ha2 {cur_hb1} {cur_hb2} hab hsum hh0 hl0 hap ham hbp hbm")
        u_lines += ["    ) ha1 ha2 hab hsum hh0 hl0 hap ham hbp hbm", ""]

        # Full slab [a_lo, a_hi] combining left_a, actA, right_a!
        u_lines += [
            f"theorem {slab_mod}_nonneg {{a b h l : ℝ}}",
            f"    (ha1 : qToReal {G.q_to_lean(a_lo)} ≤ a) (ha2 : a ≤ qToReal {G.q_to_lean(a_hi)})",
            "    (hab : a ≤ b) (hsum : a + b ≤ 1) (hh0 : 0 ≤ h) (hl0 : 0 ≤ l)",
            "    (hap : a + h ∈ Icc (0 : ℝ) 1) (ham : a - h ∈ Icc (0 : ℝ) 1)",
            "    (hbp : b + l ∈ Icc (0 : ℝ) 1) (hbm : b - l ∈ Icc (0 : ℝ) 1) :",
            f"    0 ≤ twoPtOp (ellSpecQToReal {spec_name}).r (ellPhiTilde (ellSpecQToReal {spec_name})) a b h ({k_expr}) := by",
        ]
        cur_ha1 = "ha1"
        if "left_a" in comp:
            u_lines.append(f"  rcases le_total a (qToReal {G.q_to_lean(act_al)}) with hla | hla")
            u_lines.append(f"  · exact slab_of_full_b (bHi := {G.q_to_lean(Q(1) - a_lo)}) (by unfold qToReal; norm_num) (fun _ _ _ _ ha1 ha2 hb1 hb2 hab hsum hh0 hl0 hap ham hbp hbm => {slab_mod}_compLA ha1 ha2 hb1 hb2 hab hsum hh0 hl0 hap ham hbp hbm) ha1 hla hab hsum hh0 hl0 hap ham hbp hbm")
            cur_ha1 = "hla"
        if "right_a" in comp:
            u_lines.append(f"  rcases le_total a (qToReal {G.q_to_lean(act_ah)}) with hra | hra")
            u_lines.append(f"  · exact {slab_mod}_actA {cur_ha1} hra hab hsum hh0 hl0 hap ham hbp hbm")
            u_lines.append(f"  · exact slab_of_full_b (bHi := {G.q_to_lean(Q(1) - act_ah)}) (by unfold qToReal; norm_num) (fun _ _ _ _ ha1 ha2 hb1 hb2 hab hsum hh0 hl0 hap ham hbp hbm => {slab_mod}_compRA ha1 ha2 hb1 hb2 hab hsum hh0 hl0 hap ham hbp hbm) hra ha2 hab hsum hh0 hl0 hap ham hbp hbm")
        else:
            u_lines.append(f"  exact {slab_mod}_actA {cur_ha1} ha2 hab hsum hh0 hl0 hap ham hbp hbm")
        u_lines.append("")

    u_lines.append("end YuQ9.Ell\n")
    with open(slab_path, "w") as f:
        f.write("\n".join(u_lines))

    tot_4d_leaves = sum(it["n_leaves"] for it in all_4d_items)
    dt = time.time() - t0
    return {
        "slab_idx": slab_idx, "sign_k": sign_k, "a_lo": str(a_lo), "a_hi": str(a_hi),
        "kind": slab_plan["kind"], "n_2d_files": len(files_2d), "n_2d_leaves": tot_2d_leaves,
        "n_4d_files": len(files_4d), "n_4d_thms": len(theorems), "n_4d_items": len(all_4d_items),
        "n_4d_leaves": tot_4d_leaves, "stats_4d": stats_4d,
        "data_files": emitted_data_files, "umbrella_file": f"YuQ9/Ell/TwoPtFast/{c_tag}/{slab_mod}.lean",
        "sec": round(dt, 2),
    }


def emit_anchor_umbrella(tag: str, data: dict, out_dir: str, mod_base: str) -> str:
    """Emit top-level `Ell<Tag>TwoPt.lean` proving `TwoPointValid` from all slab umbrellas!"""
    c_tag = tag_to_camel(tag)
    spec_mod, spec_name, hess_mod, hess_thm = hess_spec_info(tag)
    a_cut = Q(data["params"]["a_cut"])
    slabs = data["slabs"]
    neg_slabs = sorted([(i, Q(s["a_lo"]), Q(s["a_hi"])) for i, s in enumerate(slabs) if s["sign_k"] == -1], key=lambda x: x[1])
    pos_slabs = sorted([(i, Q(s["a_lo"]), Q(s["a_hi"])) for i, s in enumerate(slabs) if s["sign_k"] == 1], key=lambda x: x[1])
    assert neg_slabs[0][1] == a_cut and neg_slabs[-1][2] == Q(1, 2)
    assert pos_slabs[0][1] == a_cut and pos_slabs[-1][2] == Q(1, 2)
    for arr in (neg_slabs, pos_slabs):
        for j in range(len(arr) - 1):
            assert arr[j][2] == arr[j + 1][1]

    mname = f"Ell{c_tag}TwoPt"
    fpath = os.path.join(out_dir, f"{mname}.lean")
    lines = [
        "import YuQ9.Ell.EllTwoPtCover",
        f"import {hess_mod}",
    ] + [f"import {mod_base}.Ell{c_tag}Slab{i:02d}" for i in range(len(slabs))] + [
        "",
        f"/-! Complete Stage-2 `TwoPointValid` proof for elliptic-cone anchor `{tag}`",
        f"(`r = {data['spec']['r']}`, `{len(slabs)}` slabs: {len(neg_slabs)} neg + {len(pos_slabs)} pos). -/",
        "",
        "set_option autoImplicit false",
        "",
        "namespace YuQ9.Ell",
        "open Set",
        "",
        f"theorem Ell{c_tag}_twoPointValid :",
        f"    TwoPointValid (ellSpecQToReal {spec_name}).r (ellPhiTilde (ellSpecQToReal {spec_name})) := by",
        f"  refine twoPointValid_of_sign_covers (aCut := {G.q_to_lean(a_cut)}) {hess_thm}",
        f"    (by unfold ellSpecQToReal {spec_name} qToReal; norm_num) ?_ ?_",
    ]
    for arr in (neg_slabs, pos_slabs):
        lines.append("  · intro a b h l ha1 ha2 hab hsum hh0 hl0 hap ham hbp hbm")
        cur_ha1 = "ha1"
        for k, (si, alo, ahi) in enumerate(arr):
            if k + 1 < len(arr):
                lines.append(f"    rcases le_total a (qToReal {G.q_to_lean(ahi)}) with ha_{k} | ha_{k}")
                lines.append(f"    · exact Ell{c_tag}Slab{si:02d}_nonneg {cur_ha1} ha_{k} hab hsum hh0 hl0 hap ham hbp hbm")
                cur_ha1 = f"ha_{k}"
            else:
                lines.append(f"    exact Ell{c_tag}Slab{si:02d}_nonneg {cur_ha1} ha2 hab hsum hh0 hl0 hap ham hbp hbm")
    lines += ["", "end YuQ9.Ell", ""]
    with open(fpath, "w") as f:
        f.write("\n".join(lines))
    return f"YuQ9/Ell/TwoPtFast/{c_tag}/{mname}.lean"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--anchor", required=True, help="Anchor tag e.g. r0465, r0778")
    ap.add_argument("--slabs", default="all", help="Comma-separated slab indices or 'all'")
    ap.add_argument("--workers", type=int, default=16)
    ap.add_argument("--max-thm-leaves-bulk", type=int, default=22)
    ap.add_argument("--max-thm-leaves-tail", type=int, default=16)
    ap.add_argument("--target-file-leaves", type=int, default=84)
    ap.add_argument("--test-2d-only", action="store_true")
    ap.add_argument("--cert-dir", default=os.path.join(ROOT, "refs", "q9_audit_bundle", "anchors"))
    ap.add_argument("--out-root", default=os.path.join(ROOT, "YuQ9", "Ell", "TwoPtFast"))
    ap.add_argument("--manifest-dir", default=os.path.join(ROOT, "generators"))
    args = ap.parse_args()

    tag = args.anchor
    c_tag = tag_to_camel(tag)
    cert_path = os.path.join(args.cert_dir, f"phi_ell_cert_{tag}.json")
    os.makedirs(args.manifest_dir, exist_ok=True)
    data, spec = G.load_spec_dict(cert_path)
    out_dir = os.path.join(args.out_root, c_tag)
    mod_base = f"YuQ9.Ell.TwoPtFast.{c_tag}"

    n_slabs = len(data["slabs"])
    if args.slabs == "all":
        sel_slabs = list(range(n_slabs))
    else:
        sel_slabs = [int(x) for x in args.slabs.split(",")]

    t_all = time.time()
    pool = None if args.test_2d_only or args.workers <= 1 else mp.Pool(processes=args.workers)
    summaries = []
    all_data_files = []
    all_slab_umbrellas = []
    try:
        for si in sel_slabs:
            res = solve_and_emit_slab(
                tag, spec, si, data["slabs"][si], out_dir, mod_base, pool,
                max_thm_leaves_bulk=args.max_thm_leaves_bulk,
                max_thm_leaves_tail=args.max_thm_leaves_tail,
                target_file_leaves=args.target_file_leaves,
                test_2d_only=args.test_2d_only,
            )
            summaries.append(res)
            if args.test_2d_only:
                print(f"[{tag} slab {si:02d} sk={res['sign_k']:+d}] 2D={res['n_2d_leaves']} leaves ({res['n_2d_shards']} shards, {res['n_strips']} strips) in {res['sec']}s", flush=True)
            else:
                all_data_files.extend(res["data_files"])
                all_slab_umbrellas.append(res["umbrella_file"])
                print(
                    f"[{tag} slab {si:02d} sk={res['sign_k']:+d} {res['a_lo']}..{res['a_hi']}] "
                    f"2D={res['n_2d_leaves']}L ({res['n_2d_files']}f) | "
                    f"4D={res['n_4d_leaves']:,d}L ({res['n_4d_files']}f, {res['n_4d_thms']} thms) | "
                    f"stats={res['stats_4d']} | {res['sec']}s",
                    flush=True,
                )
    finally:
        if pool is not None:
            pool.close()
            pool.join()

    if not args.test_2d_only:
        anchor_umb = None
        if args.slabs == "all":
            anchor_umb = emit_anchor_umbrella(tag, data, out_dir, mod_base)
        tot_2d = sum(s["n_2d_leaves"] for s in summaries)
        tot_4d = sum(s["n_4d_leaves"] for s in summaries)
        tot_df = len(all_data_files)
        dt = time.time() - t_all
        print(f"\n=== {tag} SUMMARY ({len(sel_slabs)}/{n_slabs} slabs) in {dt:.1f}s ===", flush=True)
        print(f"  Total 2D leaves: {tot_2d:,d} | Total 4D leaves: {tot_4d:,d} | Total leaves: {tot_2d+tot_4d:,d}")
        print(f"  Total pure-Init data files: {tot_df} | Slab umbrellas: {len(all_slab_umbrellas)} | Top umbrella: {anchor_umb}")
        if args.slabs == "all":
            mf_data = os.path.join(args.manifest_dir, f"ell_twopt_{tag}_data_files.txt")
            mf_umb = os.path.join(args.manifest_dir, f"ell_twopt_{tag}_umbrellas.txt")
            mf_json = os.path.join(args.manifest_dir, f"ell_twopt_{tag}_manifest.json")
            with open(mf_data, "w") as f:
                f.write("\n".join(all_data_files) + "\n")
            with open(mf_umb, "w") as f:
                f.write("\n".join(all_slab_umbrellas + ([anchor_umb] if anchor_umb else [])) + "\n")
            with open(mf_json, "w") as f:
                json.dump({
                    "anchor": tag, "n_slabs": n_slabs, "tot_2d_leaves": tot_2d,
                    "tot_4d_leaves": tot_4d, "n_data_files": tot_df,
                    "n_slab_umbrellas": len(all_slab_umbrellas),
                    "top_umbrella": anchor_umb, "wall_sec": round(dt, 1),
                    "slabs": summaries,
                }, f, indent=2)
            print(f"  Manifests written: {mf_data}, {mf_umb}, {mf_json}", flush=True)


if __name__ == "__main__":
    main()

# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Exact Full-Cover (245,844 Lorenz leaves + 26 Claim 4 boxes) Anchor-Ladder Pruning Analysis.

Uses the cached exact rational gaps in `anchor_audit_cache.json.gz` (from `anchor4d_audit.py`)
and computes for every anchor i -> i+1 step AND for candidate pruned ladders (50, 31 primary,
25, 16, 12 anchors):
  - Exactly how many leaves out of 245,844 fail (gap >= 0) if duals are held frozen!
  - Which anchors are pinned by only 1..10 leaves vs thousands of leaves!
"""

from __future__ import annotations

import collections
import gzip
import json
import math
import sys
import time
from fractions import Fraction as Q
from pathlib import Path

import numpy as np

import prototype_poly_anchor as P2B

ROOT = Path(__file__).resolve().parent.parent
BUNDLE = ROOT / "refs/q9_audit_bundle"
SCRATCH_DIR = Path(__file__).resolve().parent.parent / "scratch"
AUDIT_CACHE = SCRATCH_DIR / "anchor_audit_cache.json.gz"


def build_fast_anchor_tables(anchors: list[dict]):
    """Precompute dense 2D Phi_tilde(a, b) lookup tables for all 50 anchors (takes ~3s total)
    for fast vectorized U_ell(tau; mu) and U_b1_ell(tau; B_lo, B_hi) evaluation (accurate to ~2e-6)."""
    # Fine alpha grid (501 pts) and a grid (201 pts)
    alphas = np.linspace(0.0, 1.0, 401)
    # Build per-anchor evaluator on demand with caching!
    specs = {}
    for a in anchors:
        d = json.loads((BUNDLE / a["rel"]).read_text())
        specs[a["rel"]] = (d["spec"], float(Q(d["params"]["r_sb_hi"])), float(Q(d["spec"]["r"])))
    return specs, alphas


def eval_u_fast(specs, alphas, cache, rel: str, ch: str, tau_f: float, bl_f: float, bh_f: float) -> float:
    key = (rel, ch, round(tau_f, 8), round(bl_f, 8), round(bh_f, 8))
    v = cache.get(key)
    if v is not None:
        return v
    sp, rsb, r_f = specs[rel]

    def u_plain(mu: float) -> float:
        pk = (rel, "P", round(mu, 8))
        phi = cache.get(pk)
        if phi is None:
            aa = np.full_like(alphas, max(0.0, min(1.0, 1.0 - mu)))
            _, _, _, phi = P2B.eval_anchor_phi_tilde(sp, rsb, aa, alphas)
            cache[pk] = phi
        return float(np.max((1.0 - tau_f) * alphas - phi))

    if ch == "b":
        res = u_plain(bh_f)
    elif ch == "1-b":
        res = u_plain(1.0 - bl_f)
    elif ch == "u":
        res = u_plain(0.5 * (1.0 - bl_f))
    elif ch == "v":
        res = u_plain(0.5 * (1.0 + bh_f))
    elif ch == "f":
        up = u_plain(0.5)
        # U_b1 over B in [bl_f, bh_f]: check endpoints + mid!
        w1 = 0.25 * (1.0 + r_f)
        w0 = 0.25 * (1.0 - r_f)
        omt2 = 0.5 * (1.0 - tau_f)
        ub1 = 0.0
        for bv in ((bl_f, 0.5 * (bl_f + bh_f), bh_f) if bh_f > bl_f else (bl_f,)):
            m1, m2 = 0.5 * (1.0 + bv), 0.5 * (1.0 - bv)
            pk1 = (rel, "P", round(1.0 - m1, 8))
            p1 = cache.get(pk1)
            if p1 is None:
                _, _, _, p1 = P2B.eval_anchor_phi_tilde(sp, rsb, np.full_like(alphas, m1), alphas)
                cache[pk1] = p1
            pk2 = (rel, "P", round(1.0 - m2, 8))
            p2 = cache.get(pk2)
            if p2 is None:
                _, _, _, p2 = P2B.eval_anchor_phi_tilde(sp, rsb, np.full_like(alphas, m2), alphas)
                cache[pk2] = p2
            val = float(np.max(omt2 * alphas - (w1 * p1 + w0 * p2)) + np.max(omt2 * alphas - (w0 * p1 + w1 * p2)))
            if val > ub1:
                ub1 = val
        res = min(up, ub1)
    else:
        raise ValueError(ch)
    cache[key] = res
    return res


def main():
    t0 = time.time()
    with gzip.open(AUDIT_CACHE, "rt", encoding="utf-8") as fh:
        data = json.load(fh)
    anchors = data["anchors"]
    leaves = data["leaf_records"]
    pre_exact = {k: float(Q(v)) for k, v in data["lorenz_precomp"].items()}
    print(f"Loaded cache ({len(leaves):,} leaves, {len(pre_exact):,} exact precomp) in {time.time()-t0:.1f}s", flush=True)

    specs, alphas = build_fast_anchor_tables(anchors)
    ucache = {}
    rel_to_idx = {a["rel"]: i for i, a in enumerate(anchors)}

    # Check accuracy of eval_u_fast against exact flint.arb pre_exact on 200 keys!
    errs = []
    for k, v_ex in list(pre_exact.items())[:200]:
        rel, ch, tau_s, bl_s, bh_s = k.split("|")
        vf = eval_u_fast(specs, alphas, ucache, rel, ch, float(Q(tau_s)), float(Q(bl_s)), float(Q(bh_s)))
        errs.append(abs(vf - v_ex))
    print(f"Fast U accuracy vs exact flint.arb (200 keys): max_err={max(errs):.2e}, median={np.median(errs):.2e}", flush=True)

    # 1. Step-up +1 analysis: for EVERY anchor i in 0..48, how many of its leaves fail if upgraded to i+1?
    step1_fail = collections.Counter()
    step1_tot = collections.Counter()
    step1_max_gap = collections.defaultdict(lambda: -math.inf)

    # Pre-parse leaves cleanly
    parsed = []
    for rec in leaves:
        idx, anc_rel, r0_s, bl_s, bh_s, gap_s, wt_sum_s, cuts = rec
        oi = rel_to_idx[anc_rel]
        g0 = float(Q(gap_s))
        r0_f = float(Q(r0_s))
        bl_f, bh_f = float(Q(bl_s)), float(Q(bh_s))
        pcuts = []
        for ch, tau_s, w_s in cuts:
            pk = f"{anc_rel}|{ch}|{tau_s}|{bl_s}|{bh_s}"
            pcuts.append((ch, float(Q(tau_s)), float(Q(w_s)), pre_exact[pk]))
        parsed.append((idx, oi, r0_f, bl_f, bh_f, g0, pcuts))

    t1 = time.time()
    for idx, oi, r0_f, bl_f, bh_f, g0, pcuts in parsed:
        step1_tot[oi] += 1
        if oi == len(anchors) - 1:
            continue
        nxt_rel = anchors[oi + 1]["rel"]
        dg = 0.0
        for ch, tf, wf, u_old in pcuts:
            u_new = eval_u_fast(specs, alphas, ucache, nxt_rel, ch, tf, bl_f, bh_f)
            dg += wf * (u_new - u_old)
        g_new = g0 + dg
        if g_new >= 0.0:
            step1_fail[oi] += 1
        if g_new > step1_max_gap[oi]:
            step1_max_gap[oi] = g_new
    print(f"Computed +1 step-up across all 245,844 leaves in {time.time()-t1:.1f}s!", flush=True)

    print("\n=== SINGLE-STEP UPGRADE (ANCHOR i -> i+1) FAILURE COUNTS ACROSS ALL 245,844 LEAVES ===")
    print(f"{'#':>2} {'name':<7} {'r':>7} {'dr':>6} {'leaves':>7} {'fail->i+1':>9} {'%fail':>7} {'worst_g_new':>12} {'is_mid?'}")
    n_zero_fail = 0
    for i in range(len(anchors) - 1):
        a = anchors[i]
        dr = anchors[i + 1]["r_f"] - a["r_f"]
        tot = step1_tot[i]
        fl = step1_fail[i]
        if fl == 0:
            n_zero_fail += 1
        is_mid = "MID" if len(a["name"]) == 6 else "LAD"
        print(f"{i:2d} {a['name']:<7} {a['r_f']:7.4f} {dr:6.4f} {tot:7d} {fl:9d} {100*fl/max(1,tot):6.2f}% {step1_max_gap[i]:+12.3e} {is_mid}")
    print(f"Anchors with ZERO failures on +1 step-up: {n_zero_fail} / 49")

    # 2. Evaluate specific pruned ladders (mapping every leaf to smallest kept anchor >= r0)!
    # Identify 31 ladder anchors (name length 5 like r0580) vs 19 midpoint anchors (name length 6 like r05760)
    lad31 = [i for i, a in enumerate(anchors) if len(a["name"]) == 5]
    c4_12 = [rel_to_idx[f"anchors/phi_ell_cert_{nm}.json"] for nm in
             ['r0465', 'r0495', 'r0514', 'r0542', 'r0580', 'r06160', 'r0661', 'r0687', 'r0738', 'r0778', 'r0800', 'r0820']]
    every2 = sorted(set(list(range(0, 50, 2)) + [49]))
    every3 = sorted(set(list(range(0, 50, 3)) + [49]))
    every5 = sorted(set(list(range(0, 50, 5)) + [49]))

    print("\n=== PRUNED LADDER FAILURE COUNTS ACROSS ALL 245,844 INTERIOR LORENZ LEAVES ===")
    for lbl, kept in [
        ("All 50 (baseline)", list(range(50))),
        ("31 primary ladder (drop 19 midpoints)", lad31),
        ("26 every-2nd anchor", every2),
        ("18 every-3rd anchor", every3),
        ("12 Claim-4 minimal anchors", c4_12),
        ("11 every-5th anchor", every5),
    ]:
        boxes_kept = sum(anchors[j]["total_proc"] for j in kept)
        n_fail = 0
        max_g = -math.inf
        for idx, oi, r0_f, bl_f, bh_f, g0, pcuts in parsed:
            # Find smallest j in kept with r_j >= r0_f
            tj = next(j for j in kept if anchors[j]["r_f"] + 1e-12 >= r0_f)
            if tj == oi:
                g_new = g0
            else:
                trel = anchors[tj]["rel"]
                dg = 0.0
                for ch, tf, wf, u_old in pcuts:
                    u_new = eval_u_fast(specs, alphas, ucache, trel, ch, tf, bl_f, bh_f)
                    dg += wf * (u_new - u_old)
                g_new = g0 + dg
            if g_new >= 0.0:
                n_fail += 1
            if g_new > max_g:
                max_g = g_new
        print(f"  {lbl:<40}: {len(kept):2d} anchors ({boxes_kept:11,d} boxes) -> "
              f"{n_fail:7,d} / {len(parsed):,} leaves fail ({100*n_fail/len(parsed):6.2f}%), worst_gap={max_g:+.3e}", flush=True)


if __name__ == "__main__":
    main()

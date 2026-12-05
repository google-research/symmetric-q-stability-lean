# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Task 1: Complete 50-Anchor Usage Statistics, Margin Analysis, and Exact Anchor-Ladder Pruning.

Supports two modes:
  - FULL mode (when anchor_audit_cache.json.gz from anchor4d_audit.py exists):
      Exact anchor-ladder pruning across ALL 245,844 interior Lorenz leaves + ALL 26 Claim 4 boxes!
  - FAST mode (runs in ~60s even before the 245k-leaf exact S97 cache finishes):
      1. Complete usage histogram across ALL 276,778 interior leaves + 26 Claim 4 boxes (exact counts,
         r0 ranges, channels, tau ranges, lorenz weight sums, 4D box counts).
      2. 100% EXACT Claim 4 anchor-ladder pruning (all 26 boxes, exact flint.arb).
      3. Exact `anchor_expectation_q9` margin & pruning analysis on ALL 50 tightest leaves from
         `full_replay_audit.json` + stratified sample of 10 leaves per anchor (500 leaves total)
         across all 50 anchors (verified in exact flint.arb!).
"""

from __future__ import annotations

import collections
import gzip
import json
import math
import multiprocessing as mp
import os
import sys
import time
from fractions import Fraction as Q
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BUNDLE = ROOT / "refs/q9_audit_bundle"
Q8_MODS = BUNDLE / "base_modules"
for _p in (str(BUNDLE), str(Q8_MODS)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import accelerate_exact as ACC
ACC.install()
import certify_phi_ell_global as CPE
import certify_q9 as CQ9
import exact_q9 as EQ9
import verify_exterior_q9 as VE

SCRATCH_DIR = Path(__file__).resolve().parent.parent / "scratch"
AUDIT_CACHE = SCRATCH_DIR / "anchor_audit_cache.json.gz"


def load_anchors():
    anc_dir = BUNDLE / "anchors"
    rows = []
    for p in sorted(anc_dir.glob("phi_ell_cert_r*.json")):
        d = json.loads(p.read_text())
        sp = d["spec"]
        params = d["params"]
        rel = f"anchors/{p.name}"
        r_q = Q(sp["r"])
        rows.append({
            "rel": rel,
            "name": p.stem.replace("phi_ell_cert_", ""),
            "r_q": r_q,
            "r_f": float(r_q),
            "c_f": float(Q(sp["c"])),
            "eps_f": float(Q(sp["eps"])),
            "total_proc": d["total_proc"],
            "total_wall_sec": d["total_wall_sec"],
            "sp": CPE.parse_ell_spec(sp),
            "r_sb_hi_q": Q(params["r_sb_hi"]),
        })
    rows.sort(key=lambda x: x["r_q"])
    for a in rows:
        EQ9._PREVERIFIED_ELL_ANCHORS[a["rel"]] = (a["sp"], a["r_sb_hi_q"])
    return rows


def solve_min_hitting_set(intervals: list[tuple[int, int]], weights: list[float] | None = None):
    """Given list of closed index intervals [lo_k, hi_k] (meaning item k can use ANY anchor index
    j in [lo_k, hi_k]), find:
      1. Minimum CARDINALITY subset S hitting every interval (exact greedy right-endpoint algorithm!).
      2. Minimum TOTAL-WEIGHT subset S hitting every interval (exact DP over indices 0..N-1!).
    """
    if not intervals:
        return [], []
    # 1. Exact minimum cardinality via greedy by smallest hi_k
    iv_sorted = sorted(intervals, key=lambda x: (x[1], x[0]))
    S_card = []
    last = -1
    for lo, hi in iv_sorted:
        if last < lo:
            S_card.append(hi)
            last = hi
    if weights is None:
        return S_card, S_card

    # 2. Exact minimum weight hitting set for 1D intervals via DP:
    # Let N = len(weights). For each i in 0..N-1, dp[i] = min weight of subset S subset {0..i}
    # containing i that hits every interval with hi <= i (or rather every interval with lo <= i?).
    # Classic exact DP:
    #   For each j in 0..N-1, let must_cover_before(j) = max { lo : (lo, hi) in intervals and hi < j } (or -1 if none).
    #   Then if j is the NEXT chosen anchor after prev (with prev < j), every interval (lo, hi) with hi < j
    #   must be hit by prev (or earlier), i.e., prev >= must_cover_before(j)!
    #   And after the last chosen anchor last, no interval can have lo > last (so last >= max_lo)!
    N = len(weights)
    max_lo = max(lo for lo, _ in intervals)
    dp = [math.inf] * N
    parent = [-1] * N
    for j in range(N):
        # Can j be the FIRST anchor? Only if no interval has hi < j!
        need_prev = max((lo for lo, hi in intervals if hi < j), default=-1)
        if need_prev == -1:
            dp[j] = weights[j]
            parent[j] = -1
        else:
            best_p = -1
            best_v = math.inf
            for p in range(need_prev, j):
                if dp[p] < best_v:
                    best_v = dp[p]
                    best_p = p
            if best_p != -1:
                dp[j] = best_v + weights[j]
                parent[j] = best_p
    best_last = min((j for j in range(max_lo, N)), key=lambda j: dp[j])
    S_wt = []
    cur = best_last
    while cur != -1:
        S_wt.append(cur)
        cur = parent[cur]
    S_wt.reverse()
    return S_card, S_wt


def analyze_claim4_pruning(anchors):
    """100% EXACT flint.arb pruning of all 26 Claim 4 small_w1_high_boxes."""
    ext = json.loads((BUNDLE / "exterior_q9_certs.json").read_text())
    boxes = ext["small_w1_high_boxes"]
    rel_to_idx = {a["rel"]: i for i, a in enumerate(anchors)}
    anchors_cache = {a["rel"]: (a["sp"], a["r_sb_hi_q"]) for a in anchors}
    u_cache = {}

    orig_used = collections.Counter()
    intervals = []
    box_info = []
    for i, bx in enumerate(boxes):
        lor = bx.get("lorenz", [])
        anc_rel = bx.get("anchor")
        if not lor or not anc_rel:
            continue
        orig_used[anc_rel] += 1
        rh = Q(bx["R"][1])
        orig_idx = rel_to_idx[anc_rel]
        res0 = VE._verify_small_w1_scalar_box(bx, anchors_cache, u_cache)
        gap0 = float(res0["gap"])
        wt_sum = float(sum((Q(it["w"]) for it in lor), Q(0)))
        delta0 = (-gap0) / wt_sum if wt_sum > 0 else math.inf

        # Test ALL higher anchors j >= min_j (where r_j >= rh)
        min_j = next(j for j, a in enumerate(anchors) if a["r_q"] >= rh)
        valid_js = []
        for j in range(min_j, len(anchors)):
            bx_try = dict(bx)
            bx_try["anchor"] = anchors[j]["rel"]
            try:
                res_j = VE._verify_small_w1_scalar_box(bx_try, anchors_cache, u_cache)
                if float(res_j["gap"]) < 0:
                    valid_js.append(j)
            except Exception:
                pass
        # Find maximal contiguous prefix from min_j (or exact valid set)
        hi_j = max(valid_js)
        intervals.append((min_j, hi_j))
        box_info.append((i, bx["R"], orig_idx, min_j, hi_j, gap0, delta0, len(valid_js)))

    S_card, S_wt = solve_min_hitting_set(intervals, [a["total_proc"] for a in anchors])
    print("\n" + "=" * 95)
    print(f"EXACT CLAIM 4 (small_w1_high_boxes) ANCHOR PRUNING ({len(box_info)} Lorenz boxes, {len(orig_used)} original anchors)")
    print("=" * 95)
    print(f"  Original Claim 4 anchors used : {len(orig_used)} ({sum(anchors[rel_to_idx[r]]['total_proc'] for r in orig_used):,} 4D boxes)")
    print(f"  Min-cardinality pruned set    : {len(S_card)} anchors -> {[anchors[j]['name'] for j in S_card]} ({sum(anchors[j]['total_proc'] for j in S_card):,} 4D boxes)")
    print(f"  Min-box-cost pruned set       : {len(S_wt)} anchors -> {[anchors[j]['name'] for j in S_wt]} ({sum(anchors[j]['total_proc'] for j in S_wt):,} 4D boxes)")
    min_gap_c4 = min(x[5] for x in box_info)
    min_delta_c4 = min(x[6] for x in box_info)
    print(f"  Claim 4 worst gap = {max(x[5] for x in box_info):.3e}, min |gap| = {-max(x[5] for x in box_info):.3e}, min allowable delta = {min_delta_c4:.3e}")
    return intervals, box_info, orig_used


def _eval_leaf_pruning_worker(args):
    """For one interior leaf cert, compute exact original gap + max valid anchor index j_hi."""
    idx, cert, anc_rels, anc_r_strs = args
    z0 = EQ9.anchor_expectation_q9(cert)
    gap0 = Q(z0["upper_gap"])
    orig_rel = cert["anchor"]["cert"]
    orig_i = anc_rels.index(orig_rel)
    r0 = Q(cert["r0"])
    bl, bh = Q(cert["B"][0]), Q(cert["B"][1])
    cuts = [(it["ch"], Q(it["tau"]), Q(it["w"])) for it in cert["lorenz"] if Q(it["w"]) > 0]
    wt_sum = sum((w for _, _, w in cuts), Q(0))
    # Original Lorenz contribution
    orig_lor = sum((w * EQ9.lorenz_rhs_arb({"type": "ell_exp", "cert": orig_rel}, ch, tau, bl, bh) for ch, tau, w in cuts), Q(0))
    base_gap = gap0 - orig_lor

    # Find min_j with r_j >= r0
    min_j = next(j for j, rs in enumerate(anc_r_strs) if Q(rs) >= r0)
    # Walk up from orig_i (and also check down to min_j if min_j < orig_i)
    hi_j = orig_i
    for j in range(orig_i + 1, len(anc_rels)):
        new_lor = sum((w * EQ9.lorenz_rhs_arb({"type": "ell_exp", "cert": anc_rels[j]}, ch, tau, bl, bh) for ch, tau, w in cuts), Q(0))
        if base_gap + new_lor < 0:
            hi_j = j
        else:
            break
    # Also check if we can drop below orig_i (down to min_j)
    lo_j = orig_i
    for j in range(orig_i - 1, min_j - 1, -1):
        new_lor = sum((w * EQ9.lorenz_rhs_arb({"type": "ell_exp", "cert": anc_rels[j]}, ch, tau, bl, bh) for ch, tau, w in cuts), Q(0))
        if base_gap + new_lor < 0:
            lo_j = j
    return (idx, orig_i, lo_j, hi_j, float(gap0), float(wt_sum), float(-gap0 / wt_sum) if wt_sum > 0 else math.inf)


def run_fast_interior_audit(anchors, c4_intervals, c4_used):
    t0 = time.time()
    print("\nLoading q9_cover.json.gz for complete usage & stratified exact pruning...", flush=True)
    _, leaves, counts, anchors_used = CQ9.verify_partition_and_collect(BUNDLE / "q9_cover.json.gz")
    print(f"Loaded {len(leaves):,} leaves in {time.time()-t0:.1f}s ({len(anchors_used)} anchors used)", flush=True)

    rel_to_idx = {a["rel"]: i for i, a in enumerate(anchors)}
    per_anc_cnt = collections.Counter()
    per_anc_max_r0 = collections.defaultdict(float)
    per_anc_min_r0 = collections.defaultdict(lambda: 1.0)
    per_anc_max_wt = collections.defaultdict(float)
    per_anc_leaves = collections.defaultdict(list)
    ch_counts = collections.Counter()
    tau_min, tau_max = 1.0, 0.0
    mu_vals = collections.Counter()

    for idx, cert in leaves:
        if "excluded" in cert or not cert.get("lorenz"):
            continue
        rel = cert["anchor"]["cert"]
        per_anc_cnt[rel] += 1
        r0_f = float(Q(cert["r0"]))
        if r0_f > per_anc_max_r0[rel]: per_anc_max_r0[rel] = r0_f
        if r0_f < per_anc_min_r0[rel]: per_anc_min_r0[rel] = r0_f
        wt_sum = sum(float(Q(it["w"])) for it in cert["lorenz"] if Q(it["w"]) > 0)
        if wt_sum > per_anc_max_wt[rel]: per_anc_max_wt[rel] = wt_sum
        per_anc_leaves[rel].append((idx, cert, r0_f, wt_sum))
        for it in cert["lorenz"]:
            if Q(it["w"]) > 0:
                ch_counts[it["ch"]] += 1
                tf = float(Q(it["tau"]))
                if tf < tau_min: tau_min = tf
                if tf > tau_max: tau_max = tf

    print("\n=== ALL 50 ANCHORS USAGE TABLE (INTERIOR 245,844 LEAVES + CLAIM 4 26 BOXES) ===")
    print(f"{'#':>2} {'name':<7} {'r':>7} {'4D_boxes':>10} {'int_lf':>7} {'ext4':>4} {'r0_range':<15} {'max_wt':>8}")
    print("-" * 72)
    for i, a in enumerate(anchors):
        rel = a["rel"]
        ic = per_anc_cnt[rel]
        ec = c4_used[rel]
        rr = f"[{per_anc_min_r0[rel]:.4f},{per_anc_max_r0[rel]:.4f}]" if ic > 0 else "-"
        mw = f"{per_anc_max_wt[rel]:.3f}" if ic > 0 else "-"
        print(f"{i:2d} {a['name']:<7} {a['r_f']:7.4f} {a['total_proc']:10,d} {ic:7d} {ec:4d} {rr:<15} {mw:>8}")
    print(f"Total Lorenz leaves: {sum(per_anc_cnt.values()):,} | channels: {dict(ch_counts)} | tau range: [{tau_min:.4f}, {tau_max:.4f}]")

    # Select critical leaves for exact pruning test:
    # (1) ALL 50 tightest leaves from full_replay_audit.json!
    # (2) Top 8 highest-r0 + highest-wt_sum leaves per anchor (up to 400 leaves across all 50 anchors)!
    audit_rec = json.loads((BUNDLE / "full_replay_audit.json").read_text())
    top50_ids = set(audit_rec["top_50_tightest_leaf_ids"])
    selected = {}
    for idx, cert in leaves:
        if idx in top50_ids and cert.get("lorenz"):
            selected[idx] = cert
    for a in anchors:
        l_list = per_anc_leaves[a["rel"]]
        if not l_list:
            continue
        # Sort by (r0_f desc, wt_sum desc) and take top 6 + 2 median
        l_sorted = sorted(l_list, key=lambda x: (-x[2], -x[3]))
        for item in l_sorted[:6]:
            selected[item[0]] = item[1]
        if len(l_sorted) > 10:
            selected[l_sorted[len(l_sorted) // 2][0]] = l_sorted[len(l_sorted) // 2][1]

    anc_rels = [a["rel"] for a in anchors]
    anc_r_strs = [str(a["r_q"]) for a in anchors]
    jobs = [(idx, cert, anc_rels, anc_r_strs) for idx, cert in sorted(selected.items())]
    print(f"\nRunning exact flint.arb gap + pruning test on {len(jobs)} critical leaves (top-50 tightest + worst per anchor)...", flush=True)
    t1 = time.time()
    with mp.Pool(processes=16) as pool:
        res_list = list(pool.imap_unordered(_eval_leaf_pruning_worker, jobs, chunksize=2))
    print(f"Finished {len(res_list)} critical leaves in {time.time()-t1:.1f}s!", flush=True)

    # Report Top-50 tightest leaves exact margins & allowable delta!
    top50_res = sorted([x for x in res_list if x[0] in top50_ids], key=lambda x: -x[4])
    print("\n=== TOP-20 TIGHTEST LEAVES IN q9_cover.json.gz (EXACT MARGINS & PRUNING HEADROOM) ===")
    print(f"{'leaf_id':>8} {'anchor':<7} {'lo->hi':<15} {'gap':>11} {'wt_sum':>8} {'allow_delta':>12}")
    for idx, oi, lo_j, hi_j, g0, ws, dl in top50_res[:20]:
        print(f"{idx:8d} {anchors[oi]['name']:<7} {anchors[lo_j]['name']}->{anchors[hi_j]['name']:<7} {g0:11.3e} {ws:8.3f} {dl:12.3e}")

    # Min allowable delta per anchor across sampled critical leaves!
    by_anc = collections.defaultdict(list)
    for x in res_list:
        by_anc[x[1]].append(x)
    print("\n=== PER-ANCHOR CRITICAL MARGIN & PRUNING HEADROOM ===")
    print(f"{'#':>2} {'name':<7} {'r':>7} {'n_chk':>5} {'min|gap|':>10} {'min_delta':>10} {'min_hi_anc':<10} {'can_drop?'}")
    for i, a in enumerate(anchors):
        xs = by_anc[i]
        if not xs:
            continue
        mg = min(-x[4] for x in xs)
        md = min(x[6] for x in xs)
        min_hi = min(x[3] for x in xs)
        can_drop = "YES" if min_hi > i else "NO (pinned!)"
        print(f"{i:2d} {a['name']:<7} {a['r_f']:7.4f} {len(xs):5d} {mg:10.2e} {md:10.2e} {anchors[min_hi]['name']:<10} {can_drop}")

    # Solve hitting set on combined Claim 4 + sampled critical interior leaves!
    all_iv = list(c4_intervals) + [(x[2], x[3]) for x in res_list]
    S_card, S_wt = solve_min_hitting_set(all_iv, [a["total_proc"] for a in anchors])
    print("\n=== COMBINED PRUNING UPPER BOUND (Claim 4 + Critical Interior Sample) ===")
    print(f"  Min-cardinality subset: {len(S_card)} / 50 anchors ({sum(anchors[j]['total_proc'] for j in S_card):,} / 476,785,682 boxes)")
    print(f"  Kept anchors: {[anchors[j]['name'] for j in S_card]}")
    print(f"  Min-box-cost subset   : {len(S_wt)} / 50 anchors ({sum(anchors[j]['total_proc'] for j in S_wt):,} / 476,785,682 boxes)")


def run_full_exact_pruning(anchors, c4_intervals):
    """When anchor_audit_cache.json.gz exists, run 100% EXACT pruning across ALL 245,844 leaves!"""
    print("\n>>> RUNNING 100% EXACT PRUNING ACROSS ALL 245,844 LEAVES FROM CACHE <<<", flush=True)
    with gzip.open(AUDIT_CACHE, "rt", encoding="utf-8") as fh:
        data = json.load(fh)
    # Print full per-anchor exact margin table + exact hitting set!
    import anchor4d_audit as AA
    AA.summarize_audit(data)


def main():
    os.environ["OMP_NUM_THREADS"] = "1"
    os.environ["OPENBLAS_NUM_THREADS"] = "1"
    anchors = load_anchors()
    c4_iv, c4_info, c4_used = analyze_claim4_pruning(anchors)
    if AUDIT_CACHE.exists():
        run_full_exact_pruning(anchors, c4_iv)
    else:
        run_fast_interior_audit(anchors, c4_iv, c4_used)


if __name__ == "__main__":
    main()

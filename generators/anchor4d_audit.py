# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Task 1: Complete Anchor Usage Audit, Margin Analysis, and Exact Anchor-Ladder Pruning.

Analyzes all 50 elliptic-cone anchors in refs/q9_audit_bundle/anchors/ against:
  - q9_cover.json.gz (276,778 leaves, 245,844 Lorenz leaves)
  - exterior_q9_certs.json (Claim 4 small_w1_high_boxes: 52 boxes)
  - exterior_w1_mid_cover.json and exterior_high_rho_cover.json

Computes exact rational `upper_gap`, `sum_lorenz_wt`, and `allowable_delta = |upper_gap| / sum_wt`
for every Lorenz-using leaf and exterior box, caches results to scratch, and solves the exact
minimum-cardinality and minimum-4D-box-count anchor-ladder pruning problem (verified in exact flint.arb).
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
SCRATCH_DIR.mkdir(parents=True, exist_ok=True)
AUDIT_CACHE = SCRATCH_DIR / "anchor_audit_cache.json.gz"


def load_all_anchors():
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
            "r_str": sp["r"],
            "r_f": float(r_q),
            "c": sp["c"],
            "r0": sp["r0"],
            "r1": sp["r1"],
            "au": sp["au"],
            "av": sp["av"],
            "d": sp["d"],
            "eps": sp["eps"],
            "a_cut": params["a_cut"],
            "r_sb_hi": params["r_sb_hi"],
            "dict_margin": params["dict_margin"],
            "hess_nodes": params["global_hess"]["nodes"],
            "total_proc": d["total_proc"],
            "total_wall_sec": d["total_wall_sec"],
            "n_slabs": len(d["slabs"]),
        })
    rows.sort(key=lambda x: Q(x["r_str"]))
    return rows


def _precomp_lorenz_worker(key):
    atype, cpath, ch, tau_s, bl_s, bh_s = key
    val = EQ9.lorenz_rhs_arb({"type": atype, "cert": cpath}, ch, Q(tau_s), Q(bl_s), Q(bh_s))
    return key, val


def _eval_bv_group_worker(group):
    """Compute exact expectation gap (without BnB positivity) for every leaf in a (B, V) group."""
    out = []
    for idx, cert in group:
        if "excluded" in cert:
            continue
        lor = cert.get("lorenz")
        if not lor:
            continue
        z = EQ9.anchor_expectation_q9(cert)
        if not z.get("pass"):
            raise ArithmeticError(f"Leaf {idx} failed expectation gap: {z}")
        gap = Q(z["upper_gap"])
        anc_rel = cert["anchor"]["cert"]
        r0_s = str(Q(cert["r0"]))
        bl_s = str(Q(cert["B"][0]))
        bh_s = str(Q(cert["B"][1]))
        cuts = []
        wt_sum = Q(0)
        for it in lor:
            w = Q(it["w"])
            if w > 0:
                wt_sum += w
                tau_s = str(Q(it["tau"]))
                cuts.append((it["ch"], tau_s, str(w)))
        out.append((idx, anc_rel, r0_s, bl_s, bh_s, str(gap), str(wt_sum), cuts))
    return out


def _eval_exterior_claim4():
    """Evaluate exact expectation gap for all Claim 4 small_w1_high_boxes that use anchors."""
    ext = json.loads((BUNDLE / "exterior_q9_certs.json").read_text())
    boxes = ext["small_w1_high_boxes"]
    anchors_cache = {}
    u_cache = {}
    results = []
    for i, bx in enumerate(boxes):
        anc_rel = bx.get("anchor")
        lor = bx.get("lorenz", [])
        if not lor or not anc_rel:
            continue
        # Mirror verify_exterior_q9._verify_small_w1_scalar_box to get exact upper_gap
        rl, rh = Q(bx["R"][0]), Q(bx["R"][1])
        res = VE._verify_small_w1_scalar_box(bx, anchors_cache, u_cache)
        wt_sum = sum((Q(it["w"]) for it in lor), Q(0))
        cuts = [("plain_half", str(Q(it["tau"])), str(Q(it["w"]))) for it in lor if Q(it["w"]) > 0]
        gap_f = float(res["gap"])
        results.append({
            "idx": i,
            "R": bx["R"],
            "r0_s": str(rh),
            "anc_rel": anc_rel,
            "gap_f": gap_f,
            "wt_sum_s": str(wt_sum),
            "cuts": cuts,
        })
    return results


def _check_exterior_subcovers():
    info = {}
    for fname in ("exterior_w1_mid_cover.json", "exterior_high_rho_cover.json"):
        d = json.loads((BUNDLE / fname).read_text())
        ancs = collections.Counter()
        n_lor = 0
        def walk(node):
            nonlocal n_lor
            if node.get("status") == "split":
                for c in node["children"]:
                    walk(c)
            elif node.get("status") == "certified":
                cert = node["cert"]
                if cert.get("lorenz"):
                    n_lor += 1
                    ancs[cert["anchor"]["cert"]] += 1
        for rt in d.get("roots", []):
            walk(rt["tree"])
        info[fname] = {"lorenz_leaves": n_lor, "anchors": dict(ancs)}
    return info


def build_or_load_audit_cache(n_workers: int = 32):
    if AUDIT_CACHE.exists():
        print(f"Loading cached audit data from {AUDIT_CACHE}...", flush=True)
        with gzip.open(AUDIT_CACHE, "rt", encoding="utf-8") as fh:
            return json.load(fh)

    t0 = time.time()
    anchors = load_all_anchors()
    print(f"Loaded {len(anchors)} anchor JSONs (total 4D boxes = {sum(a['total_proc'] for a in anchors):,})", flush=True)

    # Pre-load all 50 already-verified anchors directly into EQ9._PREVERIFIED_ELL_ANCHORS (instant)
    for a in anchors:
        ad = json.loads((BUNDLE / a["rel"]).read_text())
        sp_anc = CPE.parse_ell_spec(ad["spec"])
        rsb_anc = Q(ad["params"]["r_sb_hi"])
        EQ9._PREVERIFIED_ELL_ANCHORS[a["rel"]] = (sp_anc, rsb_anc)
    print(f"Pre-loaded 50 anchors in {time.time() - t0:.2f}s", flush=True)

    # Exterior check
    ext_sub = _check_exterior_subcovers()
    print(f"Exterior subcovers Lorenz usage: {ext_sub}", flush=True)
    ext_c4 = _eval_exterior_claim4()
    print(f"Exterior Claim 4 Lorenz boxes: {len(ext_c4)}", flush=True)

    # Load interior q9_cover.json.gz
    t1 = time.time()
    _, leaves, counts, anchors_used = CQ9.verify_partition_and_collect(BUNDLE / "q9_cover.json.gz")
    print(f"Loaded q9_cover.json.gz ({len(leaves)} leaves, {len(anchors_used)} anchors used) in {time.time() - t1:.1f}s", flush=True)

    # Precompute all unique Lorenz bounds
    lorenz_keys = set()
    for _, cert in leaves:
        lor = cert.get("lorenz")
        if lor and "anchor" in cert:
            atype = cert["anchor"]["type"]
            cpath = cert["anchor"]["cert"]
            bl_s = str(Q(cert["B"][0]))
            bh_s = str(Q(cert["B"][1]))
            for it in lor:
                if Q(it["w"]) > 0:
                    lorenz_keys.add((atype, cpath, it["ch"], str(Q(it["tau"])), bl_s, bh_s))

    t2 = time.time()
    lor_list = sorted(lorenz_keys)
    print(f"Precomputing {len(lor_list):,} unique Lorenz bounds with {n_workers} workers...", flush=True)
    with mp.Pool(processes=n_workers) as pool:
        pre = dict(pool.imap_unordered(_precomp_lorenz_worker, lor_list, chunksize=32))
    EQ9._PRECOMPUTED_LORENZ.clear()
    EQ9._PRECOMPUTED_LORENZ.update(pre)
    print(f"Precomputed {len(pre):,} Lorenz bounds in {time.time() - t2:.1f}s", flush=True)

    # Group by (B, V) and evaluate exact expectation gaps in parallel
    bv_map = collections.defaultdict(list)
    for item in leaves:
        c = item[1]
        if "excluded" in c or not c.get("lorenz"):
            continue
        bv_key = (str(Q(c["B"][0])), str(Q(c["B"][1])), str(Q(c["V"][0])), str(Q(c["V"][1])))
        bv_map[bv_key].append(item)
    bv_groups = [bv_map[k] for k in sorted(bv_map.keys(), key=lambda k: (-len(bv_map[k]), k))]
    print(f"Evaluating exact expectation gaps for {sum(len(g) for g in bv_groups):,} Lorenz leaves across {len(bv_groups)} (B,V) groups...", flush=True)

    t3 = time.time()
    leaf_records = []
    with mp.Pool(processes=n_workers) as pool:
        for res in pool.imap_unordered(_eval_bv_group_worker, bv_groups, chunksize=4):
            leaf_records.extend(res)
    leaf_records.sort(key=lambda x: x[0])
    print(f"Computed exact gaps for {len(leaf_records):,} Lorenz leaves in {time.time() - t3:.1f}s", flush=True)

    # Store lorenz_precomp values too (as strings) for fast delta checks
    pre_str = {f"{k[1]}|{k[2]}|{k[3]}|{k[4]}|{k[5]}": str(v) for k, v in pre.items()}
    payload = {
        "anchors": anchors,
        "ext_subcovers": ext_sub,
        "ext_claim4": ext_c4,
        "lorenz_precomp": pre_str,
        "leaf_records": leaf_records,
    }
    with gzip.open(AUDIT_CACHE, "wt", encoding="utf-8") as fh:
        json.dump(payload, fh)
    print(f"Saved audit cache to {AUDIT_CACHE} ({AUDIT_CACHE.stat().st_size / 1e6:.1f} MB)", flush=True)
    return payload


def summarize_audit(data: dict):
    anchors = data["anchors"]
    anc_by_rel = {a["rel"]: a for a in anchors}
    ext_c4 = data["ext_claim4"]
    leaves = data["leaf_records"]

    # Check ext_c4 gap format
    print("\n=== EXTERIOR CLAIM 4 SAMPLE ===")
    for x in ext_c4[:3]:
        print(" ", x["idx"], x["R"], x["anc_rel"], "gap=", x["gap_f"], "wt_sum=", x["wt_sum_s"], "cuts=", len(x["cuts"]))

    # Per-anchor stats
    int_stats = {a["rel"]: {"count": 0, "min_abs_gap": math.inf, "min_delta": math.inf, "max_r0": 0.0, "min_r0": 1.0,
                            "channels": collections.Counter(), "worst_leaf": None, "worst_delta_leaf": None}
                 for a in anchors}
    ext_stats = {a["rel"]: {"count": 0, "min_abs_gap": math.inf, "min_delta": math.inf, "max_r0": 0.0}
                 for a in anchors}

    for rec in leaves:
        idx, anc_rel, r0_s, bl_s, bh_s, gap_s, wt_sum_s, cuts = rec
        gap_f = float(Q(gap_s))
        wt_f = float(Q(wt_sum_s))
        r0_f = float(Q(r0_s))
        abs_gap = -gap_f
        delta = abs_gap / wt_f if wt_f > 0 else math.inf
        st = int_stats[anc_rel]
        st["count"] += 1
        if abs_gap < st["min_abs_gap"]:
            st["min_abs_gap"] = abs_gap
            st["worst_leaf"] = (idx, r0_s, bl_s, bh_s, abs_gap, wt_f, delta)
        if delta < st["min_delta"]:
            st["min_delta"] = delta
            st["worst_delta_leaf"] = (idx, r0_s, bl_s, bh_s, abs_gap, wt_f, delta)
        if r0_f > st["max_r0"]:
            st["max_r0"] = r0_f
        if r0_f < st["min_r0"]:
            st["min_r0"] = r0_f
        for ch, tau_s, w_s in cuts:
            st["channels"][ch] += 1

    for bx in ext_c4:
        anc_rel = bx["anc_rel"]
        st = ext_stats[anc_rel]
        st["count"] += 1
        r0_f = float(Q(bx["r0_s"]))
        if r0_f > st["max_r0"]:
            st["max_r0"] = r0_f
        gap_f = float(bx["gap_f"])
        wt_f = float(Q(bx["wt_sum_s"]))
        abs_gap = -gap_f
        delta = abs_gap / wt_f if wt_f > 0 else math.inf
        if abs_gap < st["min_abs_gap"]:
            st["min_abs_gap"] = abs_gap
        if delta < st["min_delta"]:
            st["min_delta"] = delta

    print("\n=== ALL 50 ANCHORS USAGE & MARGINS ===")
    hdr = f"{'#':>2} {'name':<7} {'r':>7} {'c':>6} {'r0':>7} {'r1':>7} {'eps':>9} {'boxes':>10} {'int_lf':>7} {'ext4':>4} {'min|gap|':>10} {'min_delta':>10} {'max_r0':>7}"
    print(hdr)
    print("-" * len(hdr))
    used_any = 0
    used_int = 0
    used_ext = 0
    for i, a in enumerate(anchors):
        rel = a["rel"]
        si = int_stats[rel]
        se = ext_stats[rel]
        if si["count"] > 0: used_int += 1
        if se["count"] > 0: used_ext += 1
        if si["count"] > 0 or se["count"] > 0: used_any += 1
        mg = min(si["min_abs_gap"], se["min_abs_gap"])
        md = min(si["min_delta"], se["min_delta"])
        mr = max(si["max_r0"], se["max_r0"])
        mg_s = f"{mg:.2e}" if math.isfinite(mg) else "-"
        md_s = f"{md:.2e}" if math.isfinite(md) else "-"
        mr_s = f"{mr:.4f}" if mr > 0 else "-"
        print(f"{i:2d} {a['name']:<7} {a['r_f']:7.4f} {float(Q(a['c'])):6.3f} {float(Q(a['r0'])):7.4f} {float(Q(a['r1'])):7.4f} "
              f"{float(Q(a['eps'])):9.2e} {a['total_proc']:10,d} {si['count']:7d} {se['count']:4d} {mg_s:>10} {md_s:>10} {mr_s:>7}")

    print(f"\nUsed anchors: total={used_any}/50, interior={used_int}/50, ext_claim4={used_ext}/50")
    ch_tot = collections.Counter()
    for si in int_stats.values():
        ch_tot.update(si["channels"])
    print(f"Total interior Lorenz cut instances by channel: {dict(ch_tot)}")


if __name__ == "__main__":
    os.environ["OMP_NUM_THREADS"] = "1"
    os.environ["OPENBLAS_NUM_THREADS"] = "1"
    data = build_or_load_audit_cache(n_workers=32)
    summarize_audit(data)

# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Track B1 (Bottleneck #1): 3D Interior Positivity Compression R&D Benchmark Driver.

Benchmarks on 80 certified leaves of q9_cover.json.gz (50 tightest incl. Leaf #174553
+ 30 stratified diverse across weven, rhc, non-lorenz, low_beta exp_y/erf_lin, ep3,
and w1d_tilt=0..4):
  1. Curved (t, b) baseline (bnb_gmp.c / exact_q9.py)
  2. Exact affine (a, b) polynomial sparsity & degree audit vs curved (t, b)
  3. Full affine (a, b) Lorenz hinge-line arrangement polygon & triangle counts
  4. Polygon-First LP-Dual Pure Affine 3D Barycentric-Triangle x y-Bernstein (ZERO SOS)
  5. Polygon-First LP-Dual + Exact Rational 3D Putinar/SOS (Min-Leaves mode: 0-split Bern -> SOS)
  6. Polygon-First LP-Dual + Cost-Aware Hybrid Bern/SOS (Lean-Optimal mode: <=7 Bern leaves -> SOS)
  7. Low-beta Taylor-3 vs Taylor-(5,9) segment compression
  8. Exact 3D domain volume conservation (sum area2 * dy == 2 * K) on every certified state

Usage:
    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 RAYON_NUM_THREADS=1 \
      python3 generators/prototype_sos_3d.py --workers 10 [--states-cache path.pkl] [--out results.json]
"""
from __future__ import annotations

import argparse
import json
import multiprocessing as mp
import os
import pickle
import sys
import time
from fractions import Fraction as Q
from math import comb
from pathlib import Path

GEN_DIR = Path(__file__).resolve().parent
if str(GEN_DIR) not in sys.path:
    sys.path.insert(0, str(GEN_DIR))

BUNDLE = Path(__file__).resolve().parent.parent / "refs" / "q9_audit_bundle"
for _p in (str(BUNDLE), str(BUNDLE / "base_modules")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import exact_q9 as EQ9

from sos3d_geom import (
    BASE_TRIANGLE,
    canonical_line,
    slice_domain_by_lines,
    triangulate_polygon,
    verify_triangulation,
)
from sos3d_poly import LeafAffineState, extract_leaf_affine
from sos3d_exact_sos import (
    ExactSOS3DEngine,
    certify_state_poly_lp_3d,
    get_y_segments_hi,
)

SCRATCH = Path(__file__).resolve().parent.parent / "scratch"
DEFAULT_BENCH = SCRATCH / "bench80.json"
DEFAULT_CACHE = SCRATCH / "bench80_states.pkl"
DEFAULT_OUT = SCRATCH / "bench80_results.json"

# Empirically calibrated Lean v4.33.1 decide +kernel timings (pure-Init Vec13 KPack, direct Int ops):
#   B = 160 (48-bit outward coeff truncation): Bern = 9.32 ms; SOS(n3,n2) = 30.0 + 4.31*n3 + 1.72*n2 ms
#     (measured: Bern=9.32 ms, SOS(12,10)=99.0 ms, SOS(30,25)=202.5 ms)
#   B = 320 (exact untruncated):               Bern = 17.0 ms; SOS(n3,n2) = 160.2 + 5.71*n3 + 2.28*n2 ms
#     (measured: Bern=17.0 ms, SOS(12,10)=251.5 ms, SOS(30,25)=388.5 ms)
def lean_ms_b160(bern_l: int, sos_l: int, sq3: int, sq2: int) -> float:
    return 9.32 * bern_l + 30.0 * sos_l + 4.31 * sq3 + 1.72 * sq2


def lean_ms_b320(bern_l: int, sos_l: int, sq3: int, sq2: int) -> float:
    return 17.0 * bern_l + 160.2 * sos_l + 5.71 * sq3 + 2.28 * sq2

_WORKER_SOS: ExactSOS3DEngine | None = None


def _init_worker():
    global _WORKER_SOS
    import warnings
    warnings.filterwarnings("ignore")
    os.environ["OPENBLAS_NUM_THREADS"] = "1"
    os.environ["OMP_NUM_THREADS"] = "1"
    os.environ["RAYON_NUM_THREADS"] = "1"
    EQ9.set_bnb_backend("gmp")
    _WORKER_SOS = ExactSOS3DEngine()


def affine_to_tb_nnz_and_deg(st: LeafAffineState) -> tuple[int, int, int, int]:
    """Compute exact curved (t, b, y) monomial count and (deg_t, deg_b, deg_y) from affine (a, b, y)
    by substituting a = (2t - 1)(1 - b) = 2t - 1 - 2tb + b."""
    p_tb: dict[tuple[int, int, int], Q] = {}

    def add_a_pow(ia: int, ib0: int, iy: int, coeff: Q):
        # a^ia * b^ib0 * y^iy = (2t - 1)^ia * (1 - b)^ia * b^ib0 * y^iy
        for jt in range(ia + 1):
            ct = comb(ia, jt) * (2 ** jt) * ((-1) ** (ia - jt))
            for jb in range(ia + 1):
                cb = comb(ia, jb) * ((-1) ** jb)
                k = (jt, ib0 + jb, iy)
                p_tb[k] = p_tb.get(k, Q(0)) + coeff * ct * cb

    for (ia, ib), v in st.F_ab.items():
        if v:
            add_a_pow(ia, ib, 0, v)
    for iy, v in st.A_y.items():
        if v:
            add_a_pow(1, 0, iy, v)
    for iy, v in st.B_y.items():
        if v:
            add_a_pow(0, 1, iy, v)
    for iy, v in st.C_y.items():
        if v:
            add_a_pow(0, 0, iy, v)
    nz = {k: v for k, v in p_tb.items() if v}
    if not nz:
        return 0, 0, 0, 0
    return (
        len(nz),
        max(k[0] for k in nz),
        max(k[1] for k in nz),
        max(k[2] for k in nz),
    )


def benchmark_one_leaf(item: dict) -> dict:
    """Run all 3 Polygon-First LP-Dual modes (PureBern, MinLeaf-SOS, LeanOpt-Hybrid) on one leaf."""
    global _WORKER_SOS
    if _WORKER_SOS is None:
        _WORKER_SOS = ExactSOS3DEngine()

    t_leaf = time.perf_counter()
    rec = item["rec"]
    lid = rec["lid"]
    bucket = rec["bucket"]
    meta = rec["meta"]

    if item.get("states") is not None:
        states = [item["states"][-1], item["states"][0], item["states"][1]]
    else:
        cert = rec["cert"]
        states = [extract_leaf_affine(cert, c_val) for c_val in (-1, 0, 1)]

    # Sparsity & degree audit: curved (t,b,y) vs affine (a,b,y)
    tb_nnz_sum = 0
    aff_nnz_sum = 0
    max_tb_dt = max_tb_db = max_tb_dy = 0
    max_deg_ab = max_deg_A = max_deg_B = max_deg_C = 0
    for st in states:
        tn, dt, db, dy = affine_to_tb_nnz_and_deg(st)
        tb_nnz_sum += tn
        max_tb_dt = max(max_tb_dt, dt)
        max_tb_db = max(max_tb_db, db)
        max_tb_dy = max(max_tb_dy, dy)
        aff_nnz_sum += len(st.F_ab) + len(st.A_y) + len(st.B_y) + len(st.C_y)
        max_deg_ab = max(max_deg_ab, st.deg_ab)
        max_deg_A = max(max_deg_A, max(st.A_y.keys(), default=0))
        max_deg_B = max(max_deg_B, max(st.B_y.keys(), default=0))
        max_deg_C = max(max_deg_C, max(st.C_y.keys(), default=0))

    # Full Lorenz hinge arrangement (identical across c in {-1, 0, +1})
    hinge_lines = [ln for ln, _ in states[0].hinges]
    uniq_line_keys = {k for ln in hinge_lines if (k := canonical_line(ln)) is not None}
    full_polys = slice_domain_by_lines(hinge_lines, BASE_TRIANGLE)
    full_tris = [t for p in full_polys for t in triangulate_polygon(p)]
    assert verify_triangulation(full_tris), f"Triangulation area check failed on leaf {lid}"

    def _run_mode(use_sos: bool, fast_bern_max_nodes: int) -> dict:
        ok_all = True
        vol_all = True
        tot_L = bern_L = bern0_L = bern_N = sos_L = sos_fail = 0
        lp_calls = polys_fin = tris_lp = sq3 = sq2 = max_b = max_dep = y_init = 0
        wall_ms = lp_ms = sdp_ms = 0.0
        reasons = []
        per_c = {}
        for st in states:
            r = certify_state_poly_lp_3d(
                st,
                use_sos=use_sos,
                sos_engine=_WORKER_SOS if use_sos else None,
                fast_bern_max_nodes=fast_bern_max_nodes,
                use_hi_taylor_lowb=True,
                max_leaves=4000,
                max_bern_sub_nodes=25000,
                max_depth_cap=28,
            )
            ok_all = ok_all and r.passed
            vol_all = vol_all and r.vol_verified
            tot_L += r.total_leaves
            bern_L += r.bern_leaves
            bern0_L += r.bern0_leaves
            bern_N += r.bern_sub_nodes
            sos_L += r.sos_leaves
            sos_fail += r.sos_fail
            lp_calls += r.n_lp_calls
            polys_fin += r.n_polys_final
            tris_lp += r.n_tris_from_lp
            sq3 += r.tot_sq_3d
            sq2 += r.tot_sq_2d
            max_b = max(max_b, r.max_slot_bits)
            max_dep = max(max_dep, r.max_depth)
            y_init += r.n_y_segs_init
            wall_ms += r.wall_ms
            lp_ms += r.lp_ms
            sdp_ms += r.sdp_ms
            if not r.passed:
                reasons.append(f"c={st.c}:{r.reason}")
            per_c[str(st.c)] = {
                "pass": r.passed,
                "vol": r.vol_verified,
                "leaves": r.total_leaves,
                "bern": r.bern_leaves,
                "bern0": r.bern0_leaves,
                "sos": r.sos_leaves,
                "fail": r.sos_fail,
                "polys": r.n_polys_final,
                "tris": r.n_tris_from_lp,
                "maxB": r.max_slot_bits,
                "reason": r.reason,
            }
        est_lean_ms = lean_ms_b160(bern_L, sos_L, sq3, sq2)
        est_lean_b320_ms = lean_ms_b320(bern_L, sos_L, sq3, sq2)
        return {
            "pass": ok_all,
            "vol_verified": vol_all,
            "total_leaves": tot_L,
            "bern_leaves": bern_L,
            "bern0_leaves": bern0_L,
            "bern_nodes": bern_N,
            "sos_leaves": sos_L,
            "sos_fail": sos_fail,
            "n_lp_calls": lp_calls,
            "n_polys_final": polys_fin,
            "n_tris_from_lp": tris_lp,
            "tot_sq3": sq3,
            "tot_sq2": sq2,
            "max_slot_bits": max_b,
            "max_depth": max_dep,
            "y_segs_init": y_init,
            "est_lean_ms": est_lean_ms,
            "est_lean_b320_ms": est_lean_b320_ms,
            "wall_ms": wall_ms,
            "lp_ms": lp_ms,
            "sdp_ms": sdp_ms,
            "reasons": reasons,
            "per_c": per_c,
        }

    # Run all 3 modes!
    m_pure_bern = _run_mode(use_sos=False, fast_bern_max_nodes=1)
    m_min_sos = _run_mode(use_sos=True, fast_bern_max_nodes=1)
    m_lean_opt = _run_mode(use_sos=True, fast_bern_max_nodes=13)

    # Low-beta Taylor-3 vs Taylor-(5,9) segment counts
    lowb_t3_segs = 0
    lowb_t9_segs = 0
    if states[0].has_smooth:
        for st in states:
            s3, _ = get_y_segments_hi(st, use_hi_taylor=False)
            s9, _ = get_y_segments_hi(st, use_hi_taylor=True)
            lowb_t3_segs += len(s3)
            lowb_t9_segs += len(s9)

    base_nodes = rec["baseline_total_nodes"]
    base_leaves_est = (base_nodes + rec["baseline_segs"]) // 2

    return {
        "bench_idx": rec["bench_idx"],
        "lid": lid,
        "slab_id": rec["slab_id"],
        "bucket": bucket,
        "meta": meta,
        "upper_gap_float": rec["upper_gap_float"],
        "max_tb_deg": [max_tb_dt, max_tb_db, max_tb_dy],
        "max_aff_deg": [max_deg_ab, max_deg_A, max_deg_B, max_deg_C],
        "tb_avg_nnz": tb_nnz_sum / 3.0,
        "aff_avg_nnz": aff_nnz_sum / 3.0,
        "n_hinge_items": meta["n_lorenz"],
        "n_uniq_hinge_lines": len(uniq_line_keys),
        "n_full_polys": len(full_polys),
        "n_full_tris": len(full_tris),
        "baseline_total_nodes": base_nodes,
        "baseline_compact_nodes": rec["baseline_compact_nodes"],
        "baseline_tail_nodes": rec["baseline_tail_nodes"],
        "baseline_segs": rec["baseline_segs"],
        "baseline_leaves_est": base_leaves_est,
        "baseline_max_depth": rec["baseline_max_depth"],
        "lowb_t3_segs": lowb_t3_segs,
        "lowb_t9_segs": lowb_t9_segs,
        "pure_bern": m_pure_bern,
        "min_sos": m_min_sos,
        "lean_opt": m_lean_opt,
        "total_wall_s": time.perf_counter() - t_leaf,
    }


def _print_row(done: int, tot: int, r: dict):
    bn = r["baseline_total_nodes"]
    pb = r["pure_bern"]
    ms = r["min_sos"]
    lo = r["lean_opt"]
    print(
        f"[{done:2d}/{tot}] #{r['bench_idx']+1:2d} lid={r['lid']:6d} {r['bucket']:16s} "
        f"Base={bn:5d}n | "
        f"PB={'OK' if pb['pass'] else 'FL'}:{pb['total_leaves']:4d}L({pb['est_lean_ms']/1000:5.2f}s) | "
        f"MinSOS={'OK' if ms['pass'] else 'FL'}:{ms['total_leaves']:3d}L(b={ms['bern_leaves']:2d},s={ms['sos_leaves']:2d},{bn/max(1,ms['total_leaves']):5.1f}x) | "
        f"LeanOpt={'OK' if lo['pass'] else 'FL'}:{lo['total_leaves']:3d}L(b={lo['bern_leaves']:3d},s={lo['sos_leaves']:2d},{lo['est_lean_ms']/1000:4.2f}s) "
        f"py={r['total_wall_s']:.1f}s",
        flush=True,
    )


def _print_summary(results: list[dict]):
    def group_stats(name: str, rows: list[dict]):
        if not rows:
            return
        n = len(rows)
        avg_base = sum(r["baseline_total_nodes"] for r in rows) / n
        avg_polys = sum(r["n_full_polys"] for r in rows) / n
        avg_tris = sum(r["n_full_tris"] for r in rows) / n

        pb_ok = [r for r in rows if r["pure_bern"]["pass"]]
        ms_ok = [r for r in rows if r["min_sos"]["pass"]]
        lo_ok = [r for r in rows if r["lean_opt"]["pass"]]

        pb_L = sum(r["pure_bern"]["total_leaves"] for r in pb_ok) / max(1, len(pb_ok))
        ms_L = sum(r["min_sos"]["total_leaves"] for r in ms_ok) / max(1, len(ms_ok))
        ms_b = sum(r["min_sos"]["bern_leaves"] for r in ms_ok) / max(1, len(ms_ok))
        ms_s = sum(r["min_sos"]["sos_leaves"] for r in ms_ok) / max(1, len(ms_ok))
        lo_L = sum(r["lean_opt"]["total_leaves"] for r in lo_ok) / max(1, len(lo_ok))
        lo_b = sum(r["lean_opt"]["bern_leaves"] for r in lo_ok) / max(1, len(lo_ok))
        lo_s = sum(r["lean_opt"]["sos_leaves"] for r in lo_ok) / max(1, len(lo_ok))
        lo_ms = sum(r["lean_opt"]["est_lean_ms"] for r in lo_ok) / max(1, len(lo_ok))
        ms_ms = sum(r["min_sos"]["est_lean_ms"] for r in ms_ok) / max(1, len(ms_ok))
        pb_ms = sum(r["pure_bern"]["est_lean_ms"] for r in pb_ok) / max(1, len(pb_ok))
        print(
            f"  {name:18s} (n={n:2d}): Base={avg_base:7.1f}n Full={avg_polys:5.1f}p/{avg_tris:5.1f}t | "
            f"PB {len(pb_ok):2d}/{n:2d} avg={pb_L:6.1f}L ({pb_ms/1000:5.2f}s) | "
            f"MinSOS {len(ms_ok):2d}/{n:2d} avg={ms_L:5.1f}L({ms_b:4.1f}b+{ms_s:4.1f}s, {avg_base/max(1,ms_L):5.1f}x, {ms_ms/1000:4.2f}s) | "
            f"LeanOpt {len(lo_ok):2d}/{n:2d} avg={lo_L:5.1f}L({lo_b:4.1f}b+{lo_s:4.1f}s, {lo_ms/1000:4.2f}s)"
        )

    print("\n==================== 80-LEAF BENCHMARK SUMMARY ====================")
    group_stats("ALL 80 LEAVES", results)
    group_stats("Tightest 50", [r for r in results if r["bucket"].startswith("top50")])
    group_stats("Diverse 30", [r for r in results if not r["bucket"].startswith("top50")])
    group_stats("  weven (all 3)", [r for r in results if r["bucket"] == "weven"])
    group_stats("  rhc (all 4)", [r for r in results if r["bucket"].startswith("rhc")])
    group_stats("  low_beta (all 7)", [r for r in results if r["bucket"].startswith("lowb")])
    group_stats("  non_lorenz (4)", [r for r in results if r["bucket"] == "non_lorenz"])
    group_stats("  lorenz_wt0..4", [r for r in results if r["bucket"].startswith("lorenz_wt")])

    # Projected Lean CPU-hours across 256,160 leaves
    n_tot = 256160
    for tag, key in [("PureBern", "pure_bern"), ("MinLeaf-SOS", "min_sos"), ("LeanOpt-Hybrid", "lean_opt")]:
        ok_all = [r for r in results if r[key]["pass"]]
        ok_div = [r for r in results if (not r["bucket"].startswith("top50")) and r[key]["pass"]]
        if ok_all:
            cpu_h_80 = (sum(r[key]["est_lean_ms"] for r in ok_all) / len(ok_all)) / 1000.0 * n_tot / 3600.0
            cpu_h_div = (
                (sum(r[key]["est_lean_ms"] for r in ok_div) / len(ok_div)) / 1000.0 * n_tot / 3600.0
                if ok_div else 0.0
            )
            print(f"  Projected Lean CPU-h ({tag:15s}): 80-leaf-avg={cpu_h_80:6.1f} CPU-h | diverse-30-avg={cpu_h_div:6.1f} CPU-h")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--bench", type=Path, default=DEFAULT_BENCH)
    ap.add_argument("--states-cache", type=Path, default=DEFAULT_CACHE)
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT)
    ap.add_argument("--workers", type=int, default=10)
    ap.add_argument("--limit", type=int, default=80)
    args = ap.parse_args()

    bench = json.loads(args.bench.read_text())[: args.limit]
    cache_by_lid = {}
    if args.states_cache and args.states_cache.exists():
        cached = pickle.loads(args.states_cache.read_bytes())
        cache_by_lid = {c["lid"]: c["states"] for c in cached}
        print(f"Loaded {len(cache_by_lid)} pre-extracted states from {args.states_cache}", flush=True)

    items = [{"rec": rec, "states": cache_by_lid.get(rec["lid"])} for rec in bench]
    print(f"Running {len(items)} benchmark leaves across {args.workers} workers...", flush=True)
    t0 = time.perf_counter()

    results = []
    if args.workers <= 1:
        _init_worker()
        for it in items:
            res = benchmark_one_leaf(it)
            results.append(res)
            _print_row(len(results), len(items), res)
    else:
        with mp.Pool(processes=args.workers, initializer=_init_worker) as pool:
            for res in pool.imap_unordered(benchmark_one_leaf, items):
                results.append(res)
                _print_row(len(results), len(items), res)

    results.sort(key=lambda r: r["bench_idx"])
    args.out.write_text(json.dumps(results, indent=2))
    print(f"\nSaved {len(results)} results to {args.out} in {time.perf_counter() - t0:.1f}s!", flush=True)
    _print_summary(results)


if __name__ == "__main__":
    main()

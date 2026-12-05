# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Reproducible two-sided differential parity audit between the optional C/GMP pure-integer
BnB accelerator (bnb_gmp.c) and the strict pure-Python reference kernel (--reference).

Checks:
  1. >= 300 diverse valid certified leaves spanning all 37 slabs, covering Lorenz hinges,
     sqrt-RHC radicals (Hellinger rows 38, 39, 67 are hard-forbidden), exp_y/erf_lin
     (including 2D y-projection), W_even, EP3, and w1d_tilt in {0, 1, 2, 3, 4}: bit-for-bit
     identical pass, upper_gap, and per-segment (nodes, depth, proj_2d) across all 3 source
     states c in {-1, 0, +1} (compact + tail), with genuine bnb_gmp.c node invocations
     counted separately from pure-Python C.positive tail/hinge-free nodes.
  2. Two-sided tamper parity:
     (a) Fixed perturbation h[0] - 1/10000 (tests pass/reject parity; exact rejection count
         explicitly reported since high-slack leaves may remain valid under -1e-4).
     (b) Razor-edge barely-failing BnB tamper (smallest decrement on h[0] inducing a genuine
         BnB rejection under the trusted pure-Python --reference oracle, never the C/GMP
         accelerator under test): bit-for-bit identical rejection (pass=False, reason, source,
         part, nodes, depth, point/candidate_point).
  3. Full `certify_q9.py --falsify` suite passing identically under BOTH C/GMP and --reference.

Writes `backend_parity_audit.json` in this directory (all paths portable/relative).
"""

from __future__ import annotations

if not __debug__:
    raise SystemExit("REFUSED: parity audit requires nonoptimized Python (no -O)")

import argparse
import collections
import copy
import hashlib
import json
import multiprocessing as mp
import random
import subprocess
import sys
import time
from fractions import Fraction as Q
from pathlib import Path

BASE_DIR = Path(__file__).resolve().parent
Q8_MODS = BASE_DIR / "base_modules"
for _p in (str(BASE_DIR), str(Q8_MODS)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import bnb_gmp_loader as BNB_GMP
import certify_q9 as CQ9
import exact_q9 as EQ9


def _has_rad_cert(cert: dict) -> bool:
    """Return True iff the certificate activates any radical row (Borell sqrt-RHC rows 99..102,
    or legacy Hellinger rows 38, 39, 67 which are hard-forbidden in the remediated cover)."""
    la = [Q(x) for x in cert.get("lam", [])]
    if len(la) >= 103 and any(la[99:103]):
        return True
    if len(la) >= 68 and (la[38] or la[39] or la[67]):
        return True
    return False


def _count_gmp_nodes(res: dict) -> tuple[int, int]:
    """Return (genuine_bnb_gmp_nodes, other_python_nodes) from a C/GMP verify() result."""
    if not res.get("pass"):
        n = int(res.get("nodes", 0) or 0)
        return (n, 0) if res.get("bnb_engine") == "gmp" else (0, n)
    gmp_n = 0
    py_n = 0
    for pr in res.get("proofs", []):
        for s in pr.get("compact", []):
            n = int(s.get("nodes", 0))
            if s.get("bnb_engine") == "gmp":
                gmp_n += n
            else:
                py_n += n
        for s in pr.get("tail", []):
            n = int(s.get("nodes", 0))
            if s.get("bnb_engine") == "gmp":
                gmp_n += n
            else:
                py_n += n
    return gmp_n, py_n


def _extract_signature(res: dict) -> dict:
    if not res.get("pass"):
        return {
            "pass": False,
            "reason": res.get("reason"),
            "source": res.get("source"),
            "part": res.get("part"),
            "nodes": res.get("nodes"),
            "depth": res.get("depth"),
            "point": res.get("point"),
            "candidate_point": res.get("candidate_point"),
        }
    segs = []
    tot_nodes = 0
    max_depth = 0
    any_proj2d = False
    for pr in res.get("proofs", []):
        c_list = []
        for s in pr.get("compact", []):
            n = int(s.get("nodes", 0))
            d = int(s.get("depth", 0))
            p2 = bool(s.get("proj_2d", False))
            tot_nodes += n
            if d > max_depth:
                max_depth = d
            if p2:
                any_proj2d = True
            c_list.append((s.get("y_range"), True, n, d, p2))
        t_list = []
        for s in pr.get("tail", []):
            n = int(s.get("nodes", 0))
            d = int(s.get("depth", 0))
            p2 = bool(s.get("proj_2d", False))
            tot_nodes += n
            if d > max_depth:
                max_depth = d
            if p2:
                any_proj2d = True
            t_list.append((True, n, d, p2))
        segs.append((c_list, t_list))
    return {
        "pass": True,
        "upper_gap": res["expectation"]["upper_gap"],
        "segs": segs,
        "total_nodes": tot_nodes,
        "max_depth": max_depth,
        "proj_2d": any_proj2d,
    }


def _parity_worker(item):
    leaf_id, slab_idx, cert, tamper_spec = item
    # Warm up Fourier/Lorenz/anchor caches once so timing compares BnB backends apples-to-apples
    EQ9.anchor_expectation_q9(cert)

    used_delta = None
    if tamper_spec is None:
        c_eval = cert
    elif tamper_spec == "barely_fail":
        # Find smallest dyadic/decimal decrement on h[0] that induces a genuine BnB failure
        # strictly under the trusted pure-Python --reference oracle (never under C/GMP!).
        c_eval = None
        for d_s in ("1/10000", "1/1000", "1/200", "1/50", "1/10", "1/2", "2"):
            cand = copy.deepcopy(cert)
            cand["h"][0] = str(Q(cand["h"][0]) - Q(d_s))
            EQ9.set_bnb_backend("reference")
            r_probe = EQ9.verify(cand)
            if not r_probe["pass"] and r_probe.get("reason") != "anchored expectation gap":
                c_eval = cand
                used_delta = d_s
                break
        if c_eval is None:
            cand = copy.deepcopy(cert)
            cand["h"][0] = str(Q(cand["h"][0]) - Q(10))
            c_eval = cand
            used_delta = "10"
    elif tamper_spec == "lorenz_w":
        c_eval = copy.deepcopy(cert)
        for it in c_eval.get("lorenz", []):
            if Q(it["w"]) > 0:
                it["w"] = str(Q(it["w"]) / 2)
                break
        used_delta = "lorenz_w/2"
    elif tamper_spec == "lorenz_tau":
        c_eval = copy.deepcopy(cert)
        for it in c_eval.get("lorenz", []):
            if Q(it["w"]) > 0:
                tq = Q(it["tau"])
                it["tau"] = str((tq + Q(1)) / 2)
                break
        used_delta = "lorenz_tau_up"
    elif tamper_spec == "lam_active":
        c_eval = copy.deepcopy(cert)
        best_j = max(
            (j for j, v in enumerate(c_eval.get("lam", [])) if Q(v) > 0),
            key=lambda j: Q(c_eval["lam"][j]),
            default=None,
        )
        if best_j is not None:
            c_eval["lam"][best_j] = str(Q(c_eval["lam"][best_j]) / 2)
            used_delta = f"lam[{best_j}]/2"
        else:
            c_eval["h"][0] = str(Q(c_eval["h"][0]) - Q(1, 100))
            used_delta = "h[0]-1/100"
    else:
        c_eval = copy.deepcopy(cert)
        c_eval["h"][0] = str(Q(c_eval["h"][0]) - Q(tamper_spec))
        used_delta = tamper_spec

    EQ9.set_bnb_backend("reference")
    t0 = time.perf_counter()
    r_ref = EQ9.verify(c_eval)
    dt_ref = time.perf_counter() - t0
    sig_ref = _extract_signature(r_ref)

    EQ9.set_bnb_backend("gmp")
    t1 = time.perf_counter()
    r_gmp = EQ9.verify(c_eval)
    dt_gmp = time.perf_counter() - t1
    sig_gmp = _extract_signature(r_gmp)
    gmp_nodes, py_nodes = _count_gmp_nodes(r_gmp)

    return {
        "leaf_id": leaf_id,
        "slab_idx": slab_idx,
        "tampered": tamper_spec is not None,
        "tamper_delta": used_delta,
        "match": (sig_ref == sig_gmp),
        "sig_ref": sig_ref,
        "sig_gmp": sig_gmp if sig_ref != sig_gmp else None,
        "dt_ref": dt_ref,
        "dt_gmp": dt_gmp,
        "gmp_nodes": gmp_nodes,
        "py_nodes": py_nodes,
        "rejected_via_gmp": (not r_gmp.get("pass")) and (r_gmp.get("bnb_engine") == "gmp"),
        "has_rad": _has_rad_cert(cert),
        "has_lorenz": bool(cert.get("lorenz")),
        "has_exp_y": bool(cert.get("exp_y")),
        "has_erf_lin": bool(cert.get("erf_lin")),
        "has_weven": bool(cert.get("weven")),
        "has_ep3": bool(cert.get("ep3")),
        "w1d_tilt": int(cert.get("w1d_tilt", 0)),
    }


def _collect_slab_tagged_leaves(cover_path: Path):
    data = CQ9._load_json_maybe_gz(cover_path)
    tagged = []

    def walk(node, s_idx):
        if node["status"] == "split":
            for ch in node["children"]:
                walk(ch, s_idx)
        elif node["status"] == "certified":
            tagged.append((len(tagged), s_idx, node["cert"]))

    for s_idx, slab in enumerate(data["slabs"]):
        for rt in slab["roots"]:
            walk(rt["tree"], s_idx)
    return tagged


def main():
    ap = argparse.ArgumentParser(description="Two-sided differential parity audit: C/GMP vs pure-Python --reference")
    ap.add_argument("--cover", default=str(CQ9._default_cover_path()))
    ap.add_argument("--workers", type=int, default=32)
    ap.add_argument("--n-valid", type=int, default=360)
    ap.add_argument("--n-tampered", type=int, default=80)
    ap.add_argument("--skip-falsify", action="store_true", help="Skip subprocess certify_q9.py --falsify checks")
    ap.add_argument("--out", default=str(BASE_DIR / "backend_parity_audit.json"))
    args = ap.parse_args()

    t0_all = time.time()
    lib = BNB_GMP.load_bnb_gmp()
    if lib is None:
        raise SystemExit(f"ERROR: C/GMP backend failed to load: {BNB_GMP.gmp_status()}")
    print(f"Loaded C/GMP backend: {BNB_GMP.gmp_status()}", flush=True)

    cover_p = Path(args.cover).resolve()
    all_cert = _collect_slab_tagged_leaves(cover_p)
    print(f"Collected {len(all_cert):,} certified leaves across slabs from {cover_p.name}", flush=True)

    rng = random.Random(202609)
    chosen = {}

    def _add_pool(pool, k):
        pool_new = [x for x in pool if x[0] not in chosen]
        if not pool_new:
            return
        rng.shuffle(pool_new)
        for x in pool_new[:k]:
            chosen[x[0]] = x

    # 1) Guaranteed per-slab coverage across all 37 slabs
    by_slab = collections.defaultdict(list)
    for item in all_cert:
        by_slab[item[1]].append(item)
    per_slab = 4 if args.n_valid >= 360 else 1
    for s_idx in sorted(by_slab):
        _add_pool(by_slab[s_idx], per_slab)

    # 2) Guaranteed stratified regime coverage (exact original quotas when --n-valid >= 360;
    #    deficit-filling quotas when --n-valid < 360 so small runs honor --n-valid closely)
    if args.n_valid >= 360:
        _add_pool([x for x in all_cert if x[2].get("lorenz") and not _has_rad_cert(x[2])], 50)
        _add_pool([x for x in all_cert if _has_rad_cert(x[2])], 30)
        _add_pool([x for x in all_cert if x[2].get("exp_y")], 25)
        _add_pool([x for x in all_cert if x[2].get("erf_lin")], 25)
        _add_pool([x for x in all_cert if x[2].get("weven")], 20)
        _add_pool([x for x in all_cert if x[2].get("ep3")], 20)
        for wt in (0, 1, 2, 3, 4):
            _add_pool([x for x in all_cert if int(x[2].get("w1d_tilt", 0)) == wt], 20)
    else:
        def _ensure(pred, target):
            have = sum(1 for x in chosen.values() if pred(x))
            if have < target:
                _add_pool([x for x in all_cert if pred(x)], target - have)
        _ensure(lambda x: x[2].get("weven"), 3)
        _ensure(lambda x: _has_rad_cert(x[2]), 6)
        _ensure(lambda x: x[2].get("exp_y"), 6)
        _ensure(lambda x: x[2].get("erf_lin"), 6)
        _ensure(lambda x: x[2].get("ep3"), 6)
        for wt in (0, 1, 2, 3, 4):
            _ensure(lambda x, _w=wt: int(x[2].get("w1d_tilt", 0)) == _w, 4)
        _ensure(lambda x: x[2].get("lorenz") and not _has_rad_cert(x[2]), 15)

    # Fill up to n_valid
    if len(chosen) < args.n_valid:
        _add_pool(all_cert, args.n_valid - len(chosen))
    valid_sample = sorted(chosen.values(), key=lambda x: x[0])
    print(f"Selected {len(valid_sample)} diverse valid leaves across {len({x[1] for x in valid_sample})} slabs", flush=True)

    # Pre-populate all verified anchors + unique Lorenz bounds in parallel before fork()
    anchors_needed = sorted({(c["anchor"]["type"], c["anchor"]["cert"]) for _, _, c in valid_sample if "anchor" in c})
    if anchors_needed:
        with mp.Pool(processes=min(args.workers, len(anchors_needed))) as apool:
            for atype, apath, ok, msg, payload in apool.map(CQ9._verify_anchor_job, anchors_needed):
                if not ok:
                    raise SystemExit(msg)
                if atype == "ell_exp" and payload is not None:
                    EQ9._PREVERIFIED_ELL_ANCHORS[apath] = payload
    lor_keys = sorted({
        (c["anchor"]["type"], c["anchor"]["cert"], it["ch"], str(Q(it["tau"])), str(Q(c["B"][0])), str(Q(c["B"][1])))
        for _, _, c in valid_sample if c.get("lorenz") and "anchor" in c
        for it in c["lorenz"] if Q(it["w"]) > 0
    })
    if lor_keys:
        with mp.Pool(processes=min(args.workers, len(lor_keys))) as lpool:
            for k, v in lpool.imap_unordered(CQ9._precompute_lorenz_job, lor_keys, chunksize=8):
                EQ9._PRECOMPUTED_LORENZ[k] = v

    # Run valid-leaf parity across workers
    valid_jobs = [(lid, sidx, cert, None) for lid, sidx, cert in valid_sample]
    n_w = min(args.workers, max(1, len(valid_jobs)))
    with mp.Pool(processes=n_w) as pool:
        valid_res = list(pool.imap_unordered(_parity_worker, valid_jobs, chunksize=4))

    valid_mismatches = [r for r in valid_res if (not r["match"]) or (not r["sig_ref"]["pass"])]
    if valid_mismatches:
        raise SystemExit(f"PARITY FAILURE on valid leaves ({len(valid_mismatches)}): {valid_mismatches[0]}")

    # Select tampered leaves (tightest-margin mix across non-radical Lorenz, exp_y/erf_lin, w1d_tilt=1..4, radicals)
    valid_by_id = {x[0]: x for x in valid_sample}
    ranked_tight = sorted(valid_res, key=lambda r: Q(r["sig_ref"]["upper_gap"]), reverse=True)
    t_scale = 1.0 if args.n_tampered >= 80 else max(0.1, args.n_tampered / 80.0)
    def _tq(base: int) -> int:
        return base if args.n_tampered >= 80 else max(2, int(round(base * t_scale)))
    tamp_ids = []
    for pred, quota in (
        (lambda r: r["has_lorenz"] and not r["has_rad"] and r["w1d_tilt"] == 4, _tq(25)),
        (lambda r: r["has_lorenz"] and not r["has_rad"] and r["w1d_tilt"] in (1, 2, 3), _tq(20)),
        (lambda r: (r["has_exp_y"] or r["has_erf_lin"]) and not r["has_rad"], _tq(15)),
        (lambda r: r["has_rad"], _tq(12)),
        (lambda r: True, args.n_tampered),
    ):
        cnt = 0
        for r in ranked_tight:
            if len(tamp_ids) >= args.n_tampered or cnt >= quota:
                break
            if r["leaf_id"] not in tamp_ids and pred(r):
                tamp_ids.append(r["leaf_id"])
                cnt += 1

    # 2a) Fixed h[0] - 1/10000 perturbation parity across all tamp_ids
    fixed_jobs = [(*valid_by_id[lid], "1/10000") for lid in tamp_ids]
    # 2b) Razor-edge barely-failing BnB rejection parity (smallest delta inducing pass==False in BnB)
    edge_jobs = [(*valid_by_id[lid], "barely_fail") for lid in tamp_ids]
    # 2c) Diverse non-h[0] tampers (Lorenz weight, Lorenz tau, active lam[j]) on non-radical Lorenz leaves
    lor_norad_ids = [lid for lid in tamp_ids if valid_by_id[lid][2].get("lorenz") and not _has_rad_cert(valid_by_id[lid][2])]
    n_div_each = min(4, len(lor_norad_ids))
    diverse_jobs = (
        [(*valid_by_id[lid], "lorenz_w") for lid in lor_norad_ids[:n_div_each]]
        + [(*valid_by_id[lid], "lorenz_tau") for lid in lor_norad_ids[:n_div_each]]
        + [(*valid_by_id[lid], "lam_active") for lid in lor_norad_ids[:n_div_each]]
    )
    with mp.Pool(processes=min(args.workers, max(1, len(fixed_jobs)))) as pool:
        fixed_res = list(pool.imap_unordered(_parity_worker, fixed_jobs, chunksize=2))
        edge_res = list(pool.imap_unordered(_parity_worker, edge_jobs, chunksize=2))
        diverse_res = list(pool.imap_unordered(_parity_worker, diverse_jobs, chunksize=1)) if diverse_jobs else []

    fixed_mismatches = [r for r in fixed_res if not r["match"]]
    edge_mismatches = [r for r in edge_res if not r["match"]]
    diverse_mismatches = [r for r in diverse_res if not r["match"]]
    if fixed_mismatches:
        raise SystemExit(f"PARITY FAILURE on fixed h[0]-1/10000 tampered leaves ({len(fixed_mismatches)}): {fixed_mismatches[0]}")
    if edge_mismatches:
        raise SystemExit(f"PARITY FAILURE on barely-failing tampered leaves ({len(edge_mismatches)}): {edge_mismatches[0]}")
    if diverse_mismatches:
        raise SystemExit(f"PARITY FAILURE on diverse Lorenz/lam tampered leaves ({len(diverse_mismatches)}): {diverse_mismatches[0]}")

    edge_rejected = [r for r in edge_res if not r["sig_ref"]["pass"]]
    edge_rejected_norad = [r for r in edge_rejected if not r["has_rad"]]
    min_req_norad = min(40, max(1, len(tamp_ids) // 2))
    if len(edge_rejected_norad) < min_req_norad:
        raise SystemExit(f"Too few rejected non-radical barely-failing leaves ({len(edge_rejected_norad)} < {min_req_norad})!")

    # 3) Run certify_q9.py --falsify under BOTH C/GMP and --reference
    falsify_reports = {}
    if not args.skip_falsify:
        for mode_name, extra_args in (("gmp", []), ("reference", ["--reference"])):
            cmd = [sys.executable, str(BASE_DIR / "certify_q9.py"), str(cover_p), "--falsify"] + extra_args
            p = subprocess.run(cmd, capture_output=True, text=True, timeout=600)
            ok_f = (p.returncode == 0) and ("NEGATIVE-CONTROL FALSIFICATION SUITE PASSED." in p.stdout)
            falsify_reports[mode_name] = {
                "returncode": p.returncode,
                "passed": ok_f,
                "tail_lines": [ln for ln in p.stdout.splitlines() if ln.strip()][-6:],
            }
            if not ok_f:
                raise SystemExit(f"--falsify failed under {mode_name}: rc={p.returncode}\n{p.stdout}\n{p.stderr}")

    # Summarize regime breakdown & speedup
    regime_counts = {
        "lorenz_norad_gmp": sum(1 for r in valid_res if r["has_lorenz"] and not r["has_rad"]),
        "has_rad_python_fallback": sum(1 for r in valid_res if r["has_rad"]),
        "exp_y": sum(1 for r in valid_res if r["has_exp_y"]),
        "erf_lin": sum(1 for r in valid_res if r["has_erf_lin"]),
        "proj_2d_triggered": sum(1 for r in valid_res if r["sig_ref"]["proj_2d"]),
        "weven": sum(1 for r in valid_res if r["has_weven"]),
        "ep3": sum(1 for r in valid_res if r["has_ep3"]),
        "w1d_tilt_histogram": dict(sorted(collections.Counter(r["w1d_tilt"] for r in valid_res).items())),
    }
    norad_valid = [r for r in valid_res if not r["has_rad"]]
    gmp_active_valid = [r for r in valid_res if r["gmp_nodes"] > 0]
    ref_time_norad = sum(r["dt_ref"] for r in norad_valid)
    gmp_time_norad = sum(r["dt_gmp"] for r in norad_valid)
    ref_time_gmp_active = sum(r["dt_ref"] for r in gmp_active_valid)
    gmp_time_gmp_active = sum(r["dt_gmp"] for r in gmp_active_valid)
    total_nodes_valid = sum(r["sig_ref"]["total_nodes"] for r in valid_res)
    norad_nodes_valid = sum(r["sig_ref"]["total_nodes"] for r in norad_valid)
    genuine_gmp_nodes_valid = sum(r["gmp_nodes"] for r in valid_res)
    rad_fallback_nodes_valid = sum(r["sig_ref"]["total_nodes"] for r in valid_res if r["has_rad"])
    c_positive_nodes_valid = sum(r["py_nodes"] for r in norad_valid)
    edge_rejected_genuine_gmp = [r for r in edge_rejected if r["rejected_via_gmp"]]

    report = {
        "audit": "two_sided_bnb_backend_parity",
        "bnb_gmp_c_sha256": hashlib.sha256((BASE_DIR / "bnb_gmp.c").read_bytes()).hexdigest(),
        "gmp_status": BNB_GMP.gmp_status(),
        "cover_file": cover_p.name,
        "slabs_covered": len({r["slab_idx"] for r in valid_res}),
        "valid_leaves_tested": len(valid_res),
        "valid_leaves_exact_match": len(valid_res) - len(valid_mismatches),
        "valid_mismatches": len(valid_mismatches),
        "valid_total_bnb_nodes_matched": total_nodes_valid,
        "valid_genuine_bnb_gmp_nodes_matched": genuine_gmp_nodes_valid,
        "valid_norad_c_positive_nodes_matched": c_positive_nodes_valid,
        "valid_rad_fallback_nodes_matched": rad_fallback_nodes_valid,
        "valid_norad_gmp_nodes_matched": norad_nodes_valid,
        "valid_gmp_active_leaves": len(gmp_active_valid),
        "valid_regime_counts": regime_counts,
        "norad_timing_sec": {
            "pure_python_reference": round(ref_time_norad, 3),
            "c_gmp_accelerator": round(gmp_time_norad, 3),
            "speedup_ratio": round(ref_time_norad / max(1e-9, gmp_time_norad), 2),
        },
        "gmp_active_timing_sec": {
            "pure_python_reference": round(ref_time_gmp_active, 3),
            "c_gmp_accelerator": round(gmp_time_gmp_active, 3),
            "speedup_ratio": round(ref_time_gmp_active / max(1e-9, gmp_time_gmp_active), 2),
        },
        "fixed_tamper_1e4": {
            "delta": "h[0] - 1/10000",
            "tested": len(fixed_res),
            "exact_match": len(fixed_res) - len(fixed_mismatches),
            "mismatches": len(fixed_mismatches),
            "rejected": sum(1 for r in fixed_res if not r["sig_ref"]["pass"]),
        },
        "barely_failing_bnb_tamper": {
            "oracle": "reference",
            "tested": len(edge_res),
            "exact_match": len(edge_res) - len(edge_mismatches),
            "mismatches": len(edge_mismatches),
            "rejected_total": len(edge_rejected),
            "rejected_norad_gmp": len(edge_rejected_norad),
            "rejected_genuine_bnb_gmp": len(edge_rejected_genuine_gmp),
            "delta_histogram": dict(collections.Counter(r["tamper_delta"] for r in edge_rejected)),
            "rejection_reasons": dict(collections.Counter(r["sig_ref"]["reason"] for r in edge_rejected)),
        },
        "diverse_tamper_parity": {
            "kinds": ["lorenz_w/2", "lorenz_tau_up", "lam_active/2"],
            "tested": len(diverse_res),
            "exact_match": len(diverse_res) - len(diverse_mismatches),
            "mismatches": len(diverse_mismatches),
            "rejected": sum(1 for r in diverse_res if not r["sig_ref"]["pass"]),
            "rejected_genuine_bnb_gmp": sum(1 for r in diverse_res if r["rejected_via_gmp"]),
        },
        "falsify_suite": falsify_reports,
        "all_checks_passed": True,
        "wall_sec": round(time.time() - t0_all, 2),
    }

    out_p = Path(args.out).resolve()
    out_p.write_text(json.dumps(report, indent=2) + "\n")
    falsify_str = "falsify SKIPPED" if args.skip_falsify else "falsify BOTH PASSED"
    print(
        f"WROTE {out_p.name}: valid={len(valid_res)}/{len(valid_res)} exact match "
        f"({total_nodes_valid:,} BnB nodes, speedup={report['norad_timing_sec']['speedup_ratio']}x), "
        f"fixed_1e4={len(fixed_res)}/{len(fixed_res)} exact match, "
        f"barely_failing={len(edge_rejected)}/{len(edge_res)} rejected "
        f"({len(edge_rejected_norad)} non-radical / {len(edge_rejected_genuine_gmp)} genuine bnb_gmp.c, 0 mismatches), "
        f"diverse_tampers={len(diverse_res)}/{len(diverse_res)} exact match, "
        f"{falsify_str} in {report['wall_sec']}s!",
        flush=True,
    )


if __name__ == "__main__":
    main()

# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Tier-1 Fast Adversarial Zero-Float Audit Runner for the q = 9 Stability Bundle.

Exercises the full adversarial verification surface in ~7-12 minutes on a multi-core host
without mutating any tracked file in the bundle:

  1. Bundle integrity: verifies SHA256SUMS against every file in the bundle and cross-checks
     full_replay_audit.json metadata.
  2. Assert-stripping refusal: confirms `python3 -O certify_q9.py` exits nonzero with REFUSED.
  3. Structural & anchor audit: runs `certify_q9.py --structure-only --workers <W>` (audits all
     analytic constants, self-contained zero-Hellinger exterior Lemma 1.2(3) via
     `verify_exterior_q9.py`, exact gap-free/overlap-free 3D rational partition of all 37 slabs,
     and Tier-1 metadata + 2D global Hessian + cutoff verification for all 50 ell_exp anchors;
     full 4D anchor replay is available via `certify_q9.py --recertify-anchors`).
  4. Negative-control falsification: runs `certify_q9.py --falsify` AND
     `certify_q9.py --falsify --reference` (all tamper rejections + exact rational Boolean
     spot-checks under both C/GMP and strict pure Python).
  5. Targeted adversarial pure-Python (--reference) leaf replay:
       - Confirms zero certified leaves use forbidden rows (38, 39, 67, 68, 69..75, 97).
       - Independently replays from scratch under strict pure Python (--reference):
           * the 50 tightest-gap leaves recorded in `full_replay_audit.json` (asserting exact
             bit-for-bit reproduction of the global worst gap),
           * all 3 W_even leaves,
           * extreme boundary/corner/seam leaves (B -> 0, 1/16, 1/10; V -> 0;
             R -> 3/20, 15/16; low-r/high-r and midpoint anchor seams),
           * a stratified random sample across all 37 slabs, all certified regimes
             (w1d_tilt=0..4, exp_y, erf_lin, radicals, ep3, lorenz), and all 6 exclusion classes.
  6. Two-sided C/GMP vs pure-Python differential parity: runs
     `audit_bnb_parity.py --n-valid 60 --n-tampered 20 --skip-falsify --workers <W>` into a
     temporary output path (zero bundle mutation).
"""

from __future__ import annotations

if not __debug__:
    raise SystemExit("REFUSED: fast adversarial audit requires nonoptimized Python (no -O)")

import argparse
import collections
import hashlib
import json
import multiprocessing as mp
import os
import random
import subprocess
import sys
import tempfile
import time
from fractions import Fraction as Q
from pathlib import Path

for _env_k in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_env_k, "1")

BASE_DIR = Path(__file__).resolve().parent
Q8_MODS = BASE_DIR / "base_modules"
for _p in (str(BASE_DIR), str(Q8_MODS)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import accelerate_exact as ACC
ACC.install()
import certify_q9 as CQ9
import exact_q9 as EQ9

# Untrusted fallback selection list of the 50 tightest-gap leaves synchronized verbatim
# with full_replay_audit.json (Leaf #174553 attains the global worst gap -2.628678e-06).
# Every leaf below is independently verified from scratch in pure Python (--reference);
# zero stored gaps are trusted.
TIGHTEST_50_LEAF_IDS: tuple[int, ...] = (
    174553, 110964, 91837, 90287, 143755, 90152, 173754, 174463, 191134, 89490,
    174470, 175431, 89469, 89977, 88423, 174970, 88204, 92216, 27778, 27714,
    174738, 111289, 180618, 89380, 247432, 174797, 153493, 92156, 110024, 173791,
    175339, 90004, 128560, 87464, 88532, 88537, 262384, 111139, 174632, 174422,
    111116, 257722, 174517, 128339, 91847, 175356, 90078, 71456, 95349, 62569,
)


def _need(cond: bool, msg: str):
    if not cond:
        raise SystemExit(f"AUDIT FAILED: {msg}")


def _subproc_env() -> dict[str, str]:
    env = os.environ.copy()
    env["OMP_NUM_THREADS"] = "1"
    env["OPENBLAS_NUM_THREADS"] = "1"
    env["MKL_NUM_THREADS"] = "1"
    return env


def _run_cmd(cmd: list[str], *, expect_nonzero: bool = False, cwd: Path = BASE_DIR) -> tuple[int, str, str]:
    p = subprocess.run(cmd, cwd=str(cwd), env=_subproc_env(), capture_output=True, text=True)
    if expect_nonzero:
        _need(p.returncode != 0, f"Expected nonzero exit for {cmd}, got 0\n{p.stdout}\n{p.stderr}")
    else:
        if p.returncode != 0:
            sys.stdout.write(p.stdout)
            sys.stderr.write(p.stderr)
            raise SystemExit(f"Command failed (rc={p.returncode}): {' '.join(cmd)}")
    return p.returncode, p.stdout, p.stderr


def _has_rad_cert(cert: dict) -> bool:
    la = [Q(x) for x in cert.get("lam", [])]
    if len(la) >= 103 and any(la[99:103]):
        return True
    if len(la) >= 68 and (la[38] != 0 or la[39] != 0 or la[67] != 0):
        return True
    return False


def _verify_sha256sums() -> int:
    sums_path = BASE_DIR / "SHA256SUMS"
    _need(sums_path.exists(), f"Missing {sums_path}")
    lines = [ln.strip() for ln in sums_path.read_text().splitlines() if ln.strip()]
    _need(len(lines) > 0, "Empty SHA256SUMS")
    for ln in lines:
        parts = ln.split(None, 1)
        _need(len(parts) == 2, f"Malformed SHA256SUMS line: {ln!r}")
        expected_hex, rel = parts[0].strip(), parts[1].strip()
        if rel.startswith("*"):
            rel = rel[1:]
        fpath = (BASE_DIR / rel).resolve()
        _need(fpath.exists() and BASE_DIR in fpath.parents, f"Invalid SHA256SUMS target: {rel}")
        h = hashlib.sha256()
        with open(fpath, "rb") as fh:
            for chunk in iter(lambda: fh.read(1 << 20), b""):
                h.update(chunk)
        actual_hex = h.hexdigest()
        _need(actual_hex == expected_hex, f"SHA-256 mismatch for {rel}: got {actual_hex}, expected {expected_hex}")
    return len(lines)


def _verify_ref_bv_group(group: list[tuple[int, dict]]) -> list[tuple[int, bool, str, bool]]:
    """Full strict pure-Python (--reference) replay of every leaf in an atomic (B, V) group."""
    EQ9.set_bnb_backend("reference")
    out = []
    for idx, cert in group:
        res = EQ9.verify(cert)
        if not res.get("pass"):
            out.append((idx, False, str(res.get("reason", res)), "excluded" in cert))
        elif "excluded" in cert:
            out.append((idx, True, str(cert["excluded"]), True))
        else:
            out.append((idx, True, str(res["expectation"]["upper_gap"]), False))
    return out


def main():
    ap = argparse.ArgumentParser(description="Tier-1 Fast Adversarial Zero-Float Audit for q = 9")
    ap.add_argument("--cover", default=str(CQ9._default_cover_path()), help="Path to q9_cover.json.gz or q9_cover.json")
    ap.add_argument("--workers", type=int, default=min(56, os.cpu_count() or 8), help="Parallel worker count")
    ap.add_argument("--parity-valid", type=int, default=60, help="Valid leaves for C/GMP parity check")
    ap.add_argument("--parity-tampered", type=int, default=20, help="Tampered leaves for C/GMP parity check")
    ap.add_argument("--seed", type=int, default=20260911, help="RNG seed for stratified random sample")
    ap.add_argument("--out", default="", help="Optional path to write JSON audit summary (kept outside bundle if desired)")
    args = ap.parse_args()

    t0_all = time.time()
    cover_path = Path(args.cover).resolve()
    timings: dict[str, float] = {}

    print("====================================================================", flush=True)
    print("  TIER-1 FAST ADVERSARIAL ZERO-FLOAT AUDIT — CONJECTURE 1.4 (q = 9)", flush=True)
    print("====================================================================", flush=True)

    # ------------------------------------------------------------------
    # Stage 1: SHA256SUMS integrity & full_replay_audit.json cross-check
    # ------------------------------------------------------------------
    t1 = time.time()
    n_hashed = _verify_sha256sums()
    full_audit = json.loads((BASE_DIR / "full_replay_audit.json").read_text())
    expected_worst_gap = Q(full_audit["worst_gap_exact"])
    _need(full_audit["slabs_total"] == 37 and full_audit["anchors_verified"] == 50, "Unexpected full_replay_audit.json header")
    _need(full_audit["leaves_verified"] > 270000 and expected_worst_gap < 0, "Unexpected full_replay_audit.json counts/gap")
    tight50_ids = tuple(full_audit.get("top_50_tightest_leaf_ids", TIGHTEST_50_LEAF_IDS))
    timings["stage1_sha256_sec"] = round(time.time() - t1, 2)
    print(f"[Stage 1/6] SHA256SUMS OK ({n_hashed} files verified) + full_replay_audit.json consistent ({timings['stage1_sha256_sec']:.2f}s)", flush=True)

    # ------------------------------------------------------------------
    # Stage 2: Confirm python3 -O refusal across ALL active Python modules in the bundle
    # ------------------------------------------------------------------
    t2 = time.time()
    minus_o_mods = sorted(
        str(p.relative_to(BASE_DIR))
        for p in BASE_DIR.rglob("*.py")
        if "__pycache__" not in p.parts
    )
    _need(len(minus_o_mods) >= 21, f"Expected >= 21 active Python modules, found {len(minus_o_mods)}")
    for mod_rel in minus_o_mods:
        rc_o, out_o, err_o = _run_cmd([sys.executable, "-O", str(BASE_DIR / mod_rel)], expect_nonzero=True)
        _need("REFUSED" in (out_o + err_o), f"-O {mod_rel} did not print REFUSED: {out_o + err_o}")
    timings["stage2_minus_O_refusal_sec"] = round(time.time() - t2, 2)
    print(f"[Stage 2/6] python3 -O REFUSED across all {len(minus_o_mods)} active Python modules ({timings['stage2_minus_O_refusal_sec']:.2f}s)", flush=True)

    # ------------------------------------------------------------------
    # Stage 3: certify_q9.py --structure-only --workers <W>
    # ------------------------------------------------------------------
    t3 = time.time()
    _, out_s, _ = _run_cmd([
        sys.executable, str(BASE_DIR / "certify_q9.py"), str(cover_path),
        "--structure-only", "--workers", str(args.workers),
    ])
    _need("STRUCTURE-ONLY VERIFICATION PASSED" in out_s, "Structure-only verification did not pass")
    timings["stage3_structure_only_sec"] = round(time.time() - t3, 2)
    print(f"[Stage 3/6] --structure-only PASSED (constants + exterior Lemma 1.2(3) + 37-slab 3D partition + 50 anchor metadata/2D-Hessian, {timings['stage3_structure_only_sec']:.2f}s)", flush=True)

    # ------------------------------------------------------------------
    # Stage 4: certify_q9.py --falsify (both C/GMP and --reference)
    # ------------------------------------------------------------------
    t4 = time.time()
    for label, extra in (("C/GMP", []), ("pure-Python --reference", ["--reference"])):
        _, out_f, _ = _run_cmd([
            sys.executable, str(BASE_DIR / "certify_q9.py"), str(cover_path),
            "--falsify", "--workers", str(args.workers),
        ] + extra)
        _need("NEGATIVE-CONTROL FALSIFICATION SUITE PASSED." in out_f, f"--falsify failed under {label}")
    timings["stage4_falsify_both_sec"] = round(time.time() - t4, 2)
    print(f"[Stage 4/6] --falsify PASSED under BOTH C/GMP and --reference ({timings['stage4_falsify_both_sec']:.2f}s)", flush=True)

    # ------------------------------------------------------------------
    # Stage 5: Targeted adversarial pure-Python (--reference) leaf replay
    # ------------------------------------------------------------------
    t5 = time.time()
    EQ9.set_bnb_backend("reference")
    _, leaves, _, _, leaf_slab_ids = CQ9.verify_partition_and_collect(cover_path, return_slab_ids=True)
    _need(len(leaves) == full_audit["leaves_verified"], f"Leaf count mismatch: {len(leaves)}")

    cert_by_id: dict[int, tuple[int, dict]] = {}
    excl_by_id: dict[int, tuple[int, dict]] = {}
    for (idx, cert), s_id in zip(leaves, leaf_slab_ids):
        if "excluded" in cert:
            excl_by_id[idx] = (s_id, cert)
        else:
            la = [Q(x) for x in cert.get("lam", [])]
            for fj in EQ9.FORBIDDEN_ROWS:
                _need(fj >= len(la) or la[fj] == 0, f"Forbidden row {fj} nonzero on leaf {idx}")
            cert_by_id[idx] = (s_id, cert)

    selected: dict[int, set[str]] = collections.defaultdict(set)

    def _pick(ids, tag: str, limit: int | None = None):
        n_add = 0
        for lid in ids:
            if limit is not None and n_add >= limit:
                break
            selected[lid].add(tag)
            n_add += 1

    # (i) 50 tightest-gap leaves (including exact global worst leaf from full_replay_audit.json)
    for lid in tight50_ids:
        _need(lid in cert_by_id, f"Tightest leaf {lid} not found in certified leaves")
    _pick(tight50_ids, "top50_tightest")

    # (ii) All W_even leaves (100%)
    wev_ids = [idx for idx, (_, c) in cert_by_id.items() if c.get("weven")]
    _pick(wev_ids, "all_weven")

    # (iii) Extreme boundary, corner, and anchor-seam leaves (exact rational comparisons, zero float)
    # Sort candidate corners by smallest box volume (deepest subdivision = tightest corners)
    def _box_vol(c: dict) -> Q:
        return (Q(c["R"][1]) - Q(c["R"][0])) * (Q(c["B"][1]) - Q(c["B"][0])) * (Q(c["V"][1]) - Q(c["V"][0]))

    cert_deep = sorted(cert_by_id.keys(), key=lambda i: (_box_vol(cert_by_id[i][1]), i))

    _pick([i for i in cert_deep if Q(cert_by_id[i][1]["B"][0]) == Q(0)], "corner_B0", limit=6)
    _pick([i for i, (_, c) in excl_by_id.items() if Q(c["B"][0]) == Q(0)], "corner_B0_excl", limit=3)

    b16_lo = sorted(
        [i for i in cert_deep if Q(cert_by_id[i][1]["B"][1]) <= Q(1, 16)],
        key=lambda i: (Q(1, 16) - Q(cert_by_id[i][1]["B"][1]), _box_vol(cert_by_id[i][1]), i),
    )
    b16_hi = sorted(
        [i for i in cert_deep if Q(cert_by_id[i][1]["B"][0]) >= Q(1, 16)],
        key=lambda i: (Q(cert_by_id[i][1]["B"][0]) - Q(1, 16), _box_vol(cert_by_id[i][1]), i),
    )
    _need(len(b16_lo) > 0 and len(b16_hi) > 0, "Empty seam_B_1_16 nearest-neighbor bucket")
    _pick(b16_lo, "seam_B_1_16_lo", limit=3)
    _pick(b16_hi, "seam_B_1_16_hi", limit=3)

    b10_lo = sorted(
        [i for i in cert_deep if Q(cert_by_id[i][1]["B"][1]) <= Q(1, 10)],
        key=lambda i: (Q(1, 10) - Q(cert_by_id[i][1]["B"][1]), _box_vol(cert_by_id[i][1]), i),
    )
    b10_hi = sorted(
        [i for i in cert_deep if Q(cert_by_id[i][1]["B"][0]) >= Q(1, 10)],
        key=lambda i: (Q(cert_by_id[i][1]["B"][0]) - Q(1, 10), _box_vol(cert_by_id[i][1]), i),
    )
    _pick(b10_lo, "seam_B_1_10_lo", limit=3)
    _pick(b10_hi, "seam_B_1_10_hi", limit=3)

    v_small = sorted(cert_deep, key=lambda i: (Q(cert_by_id[i][1]["V"][0]), _box_vol(cert_by_id[i][1]), i))
    _pick(v_small, "corner_V0", limit=4)
    _pick([i for i, (_, c) in excl_by_id.items() if Q(c["V"][0]) == Q(0)], "corner_V0_excl", limit=3)

    _pick([i for i in cert_deep if Q(cert_by_id[i][1]["R"][0]) == Q(3, 20)], "corner_R_3_20", limit=4)
    _pick([i for i in cert_deep if Q(cert_by_id[i][1]["R"][1]) == Q(15, 16)], "corner_R_15_16", limit=4)

    # Anchor seams: low-r transition (34/100), high-r transition (41/50), and midpoint anchor seams
    seam_r_vals = (
        Q(34, 100), Q(93, 200), Q(72, 125), Q(3, 5), Q(1249, 2000),
        Q(277, 400), Q(1461, 2000), Q(41, 50),
    )
    for rv in seam_r_vals:
        _pick([i for i in cert_deep if Q(cert_by_id[i][1]["R"][1]) == rv], f"seam_R_{rv}_lo", limit=1)
        _pick([i for i in cert_deep if Q(cert_by_id[i][1]["R"][0]) == rv], f"seam_R_{rv}_hi", limit=1)

    # (iv) Stratified random sample across all 37 slabs, all certified regimes, and all 6 exclusion classes
    rng = random.Random(args.seed)

    def _pick_random_deficit(pool: list[int], tag: str, target: int):
        have = sum(1 for lid in pool if lid in selected)
        if have >= target:
            return
        avail = [lid for lid in pool if lid not in selected]
        rng.shuffle(avail)
        _pick(avail, tag, limit=target - have)

    by_slab_cert: dict[int, list[int]] = collections.defaultdict(list)
    for idx, (s_id, _) in cert_by_id.items():
        by_slab_cert[s_id].append(idx)
    for s_id in sorted(by_slab_cert):
        _pick_random_deficit(by_slab_cert[s_id], f"slab_{s_id:02d}", target=2)

    for wt in (0, 1, 2, 3, 4):
        _pick_random_deficit([i for i, (_, c) in cert_by_id.items() if int(c.get("w1d_tilt", 0)) == wt], f"w1d_tilt_{wt}", target=10)
    _pick_random_deficit([i for i, (_, c) in cert_by_id.items() if c.get("exp_y")], "regime_exp_y", target=12)
    _pick_random_deficit([i for i, (_, c) in cert_by_id.items() if c.get("erf_lin")], "regime_erf_lin", target=12)
    _pick_random_deficit([i for i, (_, c) in cert_by_id.items() if _has_rad_cert(c)], "regime_radicals", target=12)
    _pick_random_deficit([i for i, (_, c) in cert_by_id.items() if c.get("ep3")], "regime_ep3", target=12)
    _pick_random_deficit([i for i, (_, c) in cert_by_id.items() if c.get("lorenz")], "regime_lorenz", target=20)

    excl_by_kind: dict[str, list[int]] = collections.defaultdict(list)
    for idx, (_, c) in excl_by_id.items():
        excl_by_kind[str(c["excluded"])].append(idx)
    for ek in sorted(excl_by_kind):
        _pick_random_deficit(excl_by_kind[ek], f"excl_{ek}", target=5)

    # Pre-cache ONLY the anchors and Lorenz bounds actually needed by selected leaves before fork()
    leaf_lookup = {idx: cert for idx, cert in leaves}
    sel_certs = [leaf_lookup[lid] for lid in sorted(selected)]
    anchors_needed = sorted({(c["anchor"]["type"], c["anchor"]["cert"]) for c in sel_certs if "anchor" in c})
    if anchors_needed:
        with mp.Pool(processes=min(args.workers, max(1, len(anchors_needed)))) as apool:
            for atype, apath, ok, msg, payload in apool.map(CQ9._verify_anchor_job, anchors_needed):
                _need(ok, msg)
                if atype == "ell_exp" and payload is not None:
                    EQ9._PREVERIFIED_ELL_ANCHORS[apath] = payload

    lorenz_keys = sorted({
        (c["anchor"]["type"], c["anchor"]["cert"], it["ch"], str(Q(it["tau"])), str(Q(c["B"][0])), str(Q(c["B"][1])))
        for c in sel_certs if c.get("lorenz") and "anchor" in c
        for it in c["lorenz"] if Q(it["w"]) > 0
    })
    if lorenz_keys:
        with mp.Pool(processes=min(args.workers, max(1, len(lorenz_keys)))) as lpool:
            for k, val in lpool.imap_unordered(CQ9._precompute_lorenz_job, lorenz_keys, chunksize=8):
                EQ9._PRECOMPUTED_LORENZ[k] = val

    # Group selected leaves by canonical (B, V) and replay strictly under pure-Python (--reference)
    sel_bv: dict[tuple[str, str, str, str], list[tuple[int, dict]]] = collections.defaultdict(list)
    for lid in sorted(selected):
        c = leaf_lookup[lid]
        sel_bv[(str(Q(c["B"][0])), str(Q(c["B"][1])), str(Q(c["V"][0])), str(Q(c["V"][1])))].append((lid, c))
    ref_groups = [sel_bv[k] for k in sorted(sel_bv, key=lambda k: (-len(sel_bv[k]), k))]

    ref_results = []
    with mp.Pool(processes=min(args.workers, max(1, len(ref_groups)))) as rpool:
        for grp_res in rpool.imap_unordered(_verify_ref_bv_group, ref_groups, chunksize=1):
            ref_results.extend(grp_res)

    _need(len(ref_results) == len(selected), f"Replay count mismatch: {len(ref_results)} vs {len(selected)}")
    n_ref_cert = 0
    n_ref_excl = 0
    verified_gaps: dict[int, Q] = {}
    for lid, ok, info, is_excl in ref_results:
        _need(ok, f"Pure-Python --reference replay FAILED on leaf {lid} (tags={sorted(selected[lid])}): {info}")
        if is_excl:
            n_ref_excl += 1
        else:
            n_ref_cert += 1
            gq = Q(info)
            _need(gq < 0, f"Non-negative gap on leaf {lid}: {gq}")
            verified_gaps[lid] = gq

    tight50_gaps = [verified_gaps[lid] for lid in tight50_ids]
    worst_replayed = max(verified_gaps.values())
    _need(
        worst_replayed == expected_worst_gap,
        f"Replayed worst gap mismatch vs full_replay_audit.json: got {worst_replayed}, expected {expected_worst_gap}",
    )
    _need(
        max(tight50_gaps) < 0,
        f"Non-negative gap in TIGHTEST_50: max gap = {float(max(tight50_gaps)):+.6e}",
    )

    timings["stage5_targeted_ref_replay_sec"] = round(time.time() - t5, 2)
    slabs_hit = len({(cert_by_id[i][0] if i in cert_by_id else excl_by_id[i][0]) for i in selected})
    _need(slabs_hit == 37, f"Expected all 37 slabs covered, got {slabs_hit}")
    print(
        f"[Stage 5/6] Pure-Python --reference adversarial replay PASSED: {len(selected)} leaves "
        f"({n_ref_cert} certified + {n_ref_excl} excluded across all {slabs_hit}/37 slabs; "
        f"50 tightest [{float(max(tight50_gaps)):+.6e} .. {float(min(tight50_gaps)):+.6e}], "
        f"exact global worst gap verified, {len(wev_ids)} weven, corners/seams, all regimes, "
        f"{timings['stage5_targeted_ref_replay_sec']:.2f}s)",
        flush=True,
    )

    # ------------------------------------------------------------------
    # Stage 6: Two-sided C/GMP vs pure-Python parity (temp output, zero bundle mutation)
    # ------------------------------------------------------------------
    t6 = time.time()
    with tempfile.TemporaryDirectory(prefix="q9_fast_audit_") as tmpd:
        parity_out = Path(tmpd) / "fast_parity_report.json"
        _run_cmd([
            sys.executable, str(BASE_DIR / "audit_bnb_parity.py"),
            "--cover", str(cover_path),
            "--workers", str(args.workers),
            "--n-valid", str(args.parity_valid),
            "--n-tampered", str(args.parity_tampered),
            "--skip-falsify",
            "--out", str(parity_out),
        ])
        p_rep = json.loads(parity_out.read_text())
        _need(p_rep.get("all_checks_passed") is True, "Parity audit did not pass")
        _need(p_rep["valid_mismatches"] == 0, f"Valid parity mismatches: {p_rep['valid_mismatches']}")
        _need(p_rep["fixed_tamper_1e4"]["mismatches"] == 0, "Fixed tamper parity mismatch")
        _need(p_rep["barely_failing_bnb_tamper"]["mismatches"] == 0, "Barely-failing tamper parity mismatch")
        _need(p_rep["diverse_tamper_parity"]["mismatches"] == 0, "Diverse Lorenz/lam tamper parity mismatch")
    timings["stage6_parity_sec"] = round(time.time() - t6, 2)
    print(
        f"[Stage 6/6] Two-sided C/GMP parity PASSED: valid={p_rep['valid_leaves_exact_match']}/{p_rep['valid_leaves_tested']} "
        f"({p_rep['valid_total_bnb_nodes_matched']:,} BnB nodes, 0 mismatches), "
        f"fixed_1e4={p_rep['fixed_tamper_1e4']['exact_match']}/{p_rep['fixed_tamper_1e4']['tested']}, "
        f"barely_failing={p_rep['barely_failing_bnb_tamper']['rejected_total']}/{p_rep['barely_failing_bnb_tamper']['tested']} "
        f"({p_rep['barely_failing_bnb_tamper']['rejected_norad_gmp']} non-radical / "
        f"{p_rep['barely_failing_bnb_tamper']['rejected_genuine_bnb_gmp']} genuine bnb_gmp.c, 0 mismatches), "
        f"diverse={p_rep['diverse_tamper_parity']['exact_match']}/{p_rep['diverse_tamper_parity']['tested']} "
        f"({timings['stage6_parity_sec']:.2f}s)",
        flush=True,
    )

    total_sec = round(time.time() - t0_all, 2)
    timings["total_sec"] = total_sec
    summary = {
        "audit": "tier1_fast_adversarial_audit_q9",
        "all_checks_passed": True,
        "sha256_files_verified": n_hashed,
        "minus_O_refused": True,
        "structure_only_passed": True,
        "falsify_gmp_and_reference_passed": True,
        "worst_gap_exact": str(worst_replayed),
        "worst_gap_approx": f"{worst_replayed.numerator / worst_replayed.denominator:+.6e}",
        "targeted_reference_replay": {
            "total_leaves": len(selected),
            "certified_leaves": n_ref_cert,
            "excluded_leaves": n_ref_excl,
            "slabs_covered": slabs_hit,
            "top_tightest_verified": len(tight50_ids),
            "top_tightest_range": [
                f"{max(tight50_gaps).numerator / max(tight50_gaps).denominator:+.6e}",
                f"{min(tight50_gaps).numerator / min(tight50_gaps).denominator:+.6e}",
            ],
            "weven_verified": len(wev_ids),
            "exclusion_classes_verified": sorted(excl_by_kind.keys()),
        },
        "two_sided_parity": {
            "valid_exact_match": p_rep["valid_leaves_exact_match"],
            "valid_total_bnb_nodes": p_rep["valid_total_bnb_nodes_matched"],
            "fixed_1e4_exact_match": p_rep["fixed_tamper_1e4"]["exact_match"],
            "barely_failing_rejected": p_rep["barely_failing_bnb_tamper"]["rejected_total"],
            "barely_failing_norad_gmp": p_rep["barely_failing_bnb_tamper"]["rejected_norad_gmp"],
            "barely_failing_genuine_bnb_gmp": p_rep["barely_failing_bnb_tamper"]["rejected_genuine_bnb_gmp"],
            "diverse_tamper_exact_match": p_rep["diverse_tamper_parity"]["exact_match"],
            "mismatches": 0,
        },
        "timings": timings,
    }
    if args.out:
        Path(args.out).resolve().write_text(json.dumps(summary, indent=2) + "\n")

    print("====================================================================", flush=True)
    print(f"  TIER-1 FAST ADVERSARIAL AUDIT PASSED 100% in {total_sec:.2f}s ({total_sec/60:.2f} min)!", flush=True)
    print("====================================================================", flush=True)


if __name__ == "__main__":
    main()

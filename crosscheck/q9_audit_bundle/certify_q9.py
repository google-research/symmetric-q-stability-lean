# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Standalone ZERO-FLOAT full-suite verifier and partition checker for Conjecture 1.4 at q = 9.

Verifies from scratch (zero floating-point trust, zero optimization):
  1. Constants audits:
       - exact_fourier_w1d.audit_body_polynomial_constant() (+ negative-control falsification),
       - exact_stein97.constants_audit(), exact_refined.constants_audit(), island_exclusion.constants().
  2. Exact 3D partition completeness:
       - Verifies that the binary partition forest over [3/20, 15/16] x [0, 15/16] x [0, 29/32]
         has ZERO gaps, ZERO overlaps, ZERO pending nodes, portable relative anchor paths,
         and exact rational containment.
  3. Parallel verified anchor ladder:
       - Audits EVERY closed-form ell_exp subsolution JSON via
         certify_phi_ell_global.verify_ell_cert_json() (metadata, cutoffs, dictator corner,
         global 2D factored Hessian on R^2, and recorded 4D slab summary); use
         `--recertify-anchors [--anchor-shard i/N]` for full offline 4D [0, 1]^4 replay.
  4. Parallel exact box replay:
       - Re-verifies EVERY certified or excluded leaf box via exact_q9.verify() across worker pool.
  5. Optional negative-control falsification (`--falsify`):
       - Verifies that tampering the Fourier body constant, an anchor parameter, a box dual h[0],
         or a W_even witness causes immediate rejection, and cross-checks exact Boolean functions
         (Dict, Maj_3..Maj_11).
"""

from __future__ import annotations

if not __debug__:
    raise SystemExit("REFUSED: standalone q=9 certification requires nonoptimized Python (no -O)")

import argparse
import collections
import gzip
import json
import math
import multiprocessing as mp
import sys
import tempfile
import time
from fractions import Fraction as Q
from pathlib import Path

BASE_DIR = Path(__file__).resolve().parent
Q8_MODS = BASE_DIR / "base_modules"
for _p in (str(BASE_DIR), str(Q8_MODS)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import accelerate_exact as ACC
ACC.install()
import certify_phi_ell_global as CPE
import exact_fourier_w1d as W1D
import exact_q9 as EQ9
import exact_quadratic as QUAD
import exact_refined as REF
import exact_stein97 as S97
import island_exclusion as ISL
import stein_kernel as SK
import verify_exterior_q9 as VE

AXES = ("R", "B", "V")


def _need(cond: bool, msg: str):
    if not cond:
        raise ArithmeticError(msg)


def _reject_json_float(s: str):
    raise ArithmeticError(f"Raw JSON float rejected in certified cover: {s!r}")


def _q_exact_str_int(x, name: str = "value") -> Q:
    _need(isinstance(x, (str, int)) and not isinstance(x, bool), f"Expected exact str/int for {name}, got {x!r}")
    return Q(x)


def _interval(x) -> tuple[Q, Q]:
    _need(
        isinstance(x, list) and len(x) == 2
        and all(isinstance(a, (str, int)) and not isinstance(a, bool) for a in x),
        f"bad interval {x}",
    )
    lo, hi = Q(x[0]), Q(x[1])
    _need(lo <= hi, f"reversed interval {x}")
    return lo, hi


def _load_json_maybe_gz(path: Path):
    if path.suffix == ".gz":
        with gzip.open(path, "rt", encoding="utf-8") as fh:
            return json.load(fh, parse_float=_reject_json_float)
    return json.loads(path.read_text(), parse_float=_reject_json_float)


def _default_cover_path() -> Path:
    raw = BASE_DIR / "q9_cover.json"
    gz = BASE_DIR / "q9_cover.json.gz"
    return raw if raw.exists() else gz


def verify_partition_and_collect(cover_path: Path, return_slab_ids: bool = False):
    """Verify exact 3D partition completeness over [3/20, 15/16] x [0, 15/16] x [0, 29/32].
    Supports BOTH a single uniform grid (`R_partition`, `B_partition`, `V_partition`, `roots`)
    and a slab-partitioned cover (`slabs`: list of exact R-slabs each with its own B/V grid)."""
    data = _load_json_maybe_gz(cover_path)
    _need(data.get("q") == 9, "Cover must target q == 9")

    counts = collections.Counter()
    leaves = []
    leaf_slab_ids = []
    anchors_used = set()

    def walk(node: dict, expected: dict, s_idx: int):
        box = {a: _interval(node[a]) for a in AXES}
        _need(box == expected, f"Partition mismatch: got {box}, expected {expected}")
        st = node["status"]
        counts[st] += 1
        if st == "split":
            ax = node["axis"]
            _need(ax in AXES, f"Bad split axis {ax}")
            ch = node["children"]
            _need(len(ch) == 2, "Must be binary split")
            cb = [{a: _interval(c[a]) for a in AXES} for c in ch]
            _need(all(cb[0][a] == box[a] == cb[1][a] for a in AXES if a != ax), "Non-split coordinate changed")
            _need(
                cb[0][ax][0] == box[ax][0]
                and cb[0][ax][1] == cb[1][ax][0]
                and cb[1][ax][1] == box[ax][1]
                and cb[0][ax][0] < cb[0][ax][1] < cb[1][ax][1],
                f"Split gap/overlap on axis {ax}: {cb}",
            )
            walk(ch[0], cb[0], s_idx)
            walk(ch[1], cb[1], s_idx)
        elif st in ("certified", "excluded"):
            cert = node["cert"]
            _need(type(cert.get("q")) is int and cert.get("q") == 9, "Leaf cert q != 9")
            _need((st == "excluded") == ("excluded" in cert), f"Leaf status/cert mismatch: status={st!r}")
            for a in AXES:
                c_lo, c_hi = _interval(cert[a])
                _need(c_lo <= box[a][0] <= box[a][1] <= c_hi, f"Leaf cert fails to contain box on {a}")
            if "anchor" in cert:
                anchors_used.add((cert["anchor"]["type"], cert["anchor"]["cert"]))
            leaves.append((len(leaves), cert))
            leaf_slab_ids.append(s_idx)
        else:
            raise ArithmeticError(f"Unfinished or invalid leaf status: {st}")

    def _verify_grid(r_part, b_part, v_part, roots, s_idx: int):
        roots_map = {}
        for rt in roots:
            key = (_interval(rt["R"]), _interval(rt["B"]), _interval(rt["V"]))
            _need(key not in roots_map, f"Duplicate root box {key}")
            roots_map[key] = rt["tree"]
        expected_roots = (len(r_part) - 1) * (len(b_part) - 1) * (len(v_part) - 1)
        _need(len(roots_map) == expected_roots, f"Root count mismatch: {len(roots_map)} != {expected_roots}")
        for ir in range(len(r_part) - 1):
            for ib in range(len(b_part) - 1):
                for iv in range(len(v_part) - 1):
                    key = ((r_part[ir], r_part[ir + 1]), (b_part[ib], b_part[ib + 1]), (v_part[iv], v_part[iv + 1]))
                    _need(key in roots_map, f"Missing root box {key}")
                    walk(roots_map[key], {"R": key[0], "B": key[1], "V": key[2]}, s_idx)

    if "slabs" in data:
        slabs = data["slabs"]
        _need(len(slabs) > 0, "Empty slabs list")
        prev_r = Q(3, 20)
        for s_idx, slab in enumerate(slabs):
            r_part = [_q_exact_str_int(x, f"slab[{s_idx}].R_partition") for x in slab["R_partition"]]
            b_part = [_q_exact_str_int(x, f"slab[{s_idx}].B_partition") for x in slab["B_partition"]]
            v_part = [_q_exact_str_int(x, f"slab[{s_idx}].V_partition") for x in slab["V_partition"]]
            _need(r_part[0] == prev_r and all(a < b for a, b in zip(r_part, r_part[1:])), f"Slab {s_idx} R gap/order")
            _need(b_part[0] == Q(0) and b_part[-1] == Q(15, 16) and all(a < b for a, b in zip(b_part, b_part[1:])), f"Slab {s_idx} bad B")
            _need(v_part[0] == Q(0) and v_part[-1] == Q(29, 32) and all(a < b for a, b in zip(v_part, v_part[1:])), f"Slab {s_idx} bad V")
            _verify_grid(r_part, b_part, v_part, slab["roots"], s_idx)
            prev_r = r_part[-1]
        _need(prev_r == Q(15, 16), f"Final slab ends at {prev_r} != 15/16")
    else:
        r_part = [_q_exact_str_int(x, "R_partition") for x in data["R_partition"]]
        b_part = [_q_exact_str_int(x, "B_partition") for x in data["B_partition"]]
        v_part = [_q_exact_str_int(x, "V_partition") for x in data["V_partition"]]
        _need(r_part[0] == Q(3, 20) and r_part[-1] == Q(15, 16) and all(a < b for a, b in zip(r_part, r_part[1:])), "Bad R_partition")
        _need(b_part[0] == Q(0) and b_part[-1] == Q(15, 16) and all(a < b for a, b in zip(b_part, b_part[1:])), "Bad B_partition")
        _need(v_part[0] == Q(0) and v_part[-1] == Q(29, 32) and all(a < b for a, b in zip(v_part, v_part[1:])), "Bad V_partition")
        _verify_grid(r_part, b_part, v_part, data["roots"], 0)

    if return_slab_ids:
        return data, leaves, dict(counts), sorted(anchors_used), leaf_slab_ids
    return data, leaves, dict(counts), sorted(anchors_used)


def _verify_anchor_job(item):
    atype, apath = item
    p = Path(apath)
    if p.is_absolute():
        return (atype, apath, False, f"Non-portable absolute anchor path: {apath}", None)
    p_abs = (BASE_DIR / p).resolve()
    if BASE_DIR not in p_abs.parents:
        return (atype, apath, False, f"Anchor path escapes bundle directory: {apath}", None)
    if atype == "ell_exp":
        try:
            payload = EQ9._load_verified_ell_anchor(apath)
            return (atype, apath, True, "", payload)
        except Exception as exc:
            return (atype, apath, False, f"Ell-exp anchor failed ({p_abs}): {exc}", None)
    return (atype, apath, False, f"Unexpected anchor type {atype}", None)


def _precompute_lorenz_job(key):
    atype, cpath, ch, tau_s, bl_s, bh_s = key
    val = EQ9.lorenz_rhs_arb({"type": atype, "cert": cpath}, ch, Q(tau_s), Q(bl_s), Q(bh_s))
    return (key, val)


def _exact_boolean_spot_checks():
    """Exact rational verification of E[F_9(T_r f)] <= F_9(r) on Dictator and Maj_3..Maj_11
    at r in {3/10, 1/2, 31/50, 3/4, 9/10} using exact binomial expectation (zero floats!)."""
    def f9_q(u: Q) -> Q:
        u2 = u * u
        return u2 * (Q(36) + u2 * (Q(126) + u2 * (Q(84) + Q(9) * u2)))

    def maj_tr_expectation_q(n: int, r: Q) -> Q:
        # For odd n, Maj_n(x) depends only on k = #{x_i = +1} in 0..n;
        # conditioned on k ones, T_r(Maj_n) = sum_{j=0}^n P(k' >= (n+1)/2 | k) * 2 - 1.
        half = (n + 1) // 2
        p_same = (Q(1) + r) / 2
        p_diff = (Q(1) - r) / 2
        pow_same = [p_same ** i for i in range(n + 1)]
        pow_diff = [p_diff ** i for i in range(n + 1)]
        comb = [[math.comb(a, b) for b in range(a + 1)] for a in range(n + 1)]
        acc = Q(0)
        for k in range(n + 1):
            # Number of ones k' = a (kept from k) + b (flipped from n-k)
            prob_pos = Q(0)
            for a in range(k + 1):
                for b in range(max(0, half - a), n - k + 1):
                    prob_pos += comb[k][a] * pow_same[a] * pow_diff[k - a] * comb[n - k][b] * pow_diff[b] * pow_same[n - k - b]
            u = Q(2) * prob_pos - Q(1)
            acc += comb[n][k] * f9_q(u)
        return acc / (1 << n)

    for r in (Q(3, 10), Q(1, 2), Q(31, 50), Q(3, 4), Q(9, 10)):
        rhs = f9_q(r)
        # Dictator achieves exact equality
        _need(maj_tr_expectation_q(1, r) == rhs, f"Dictator identity failed at r={r}")
        for n in (3, 5, 7, 9, 11):
            lhs = maj_tr_expectation_q(n, r)
            _need(lhs < rhs, f"Maj_{n} violated F_9 bound at r={r}: {lhs} >= {rhs}")

    # Cross-check NEW_c + Fourier-Khintchine d0_min against exact Boolean functions (Dict, Maj_3..11, Halfspaces, non-odd)
    w1d_d, d0_d, _ = W1D.certify_ey4_w1d_envelope_arb(("1", "1"), ("0", "0"))
    _need(w1d_d >= 0 and d0_d == 0, f"Dict violated Fourier envelope: w1d={w1d_d}, d0={d0_d}")
    for n in (3, 5, 7, 9, 11):
        Bq = Q(math.comb(n - 1, (n - 1) // 2), 2 ** (n - 1))
        Vq = (n - 1) * Bq * Bq
        exact_2s4 = 2 * (n - 1) * (Bq ** 4)
        w1d_m, d0_m, _ = W1D.certify_ey4_w1d_envelope_arb((str(Bq), str(Bq)), (str(Vq), str(Vq)))
        _need(w1d_m >= 0 and d0_m <= exact_2s4, f"Maj_{n} violated d0_min: w1d={w1d_m}, d0={d0_m} > {exact_2s4}")
        # Also verify tilted (tilde_x, dw0) v1 and 2D sub-cell v2 envelopes on a finite box containing Maj_n!
        bl_t = max(Q(0), Bq - Q(1, 200)); bh_t = min(Q(15, 16), Bq + Q(1, 200))
        vl_t = max(Q(0), Vq - Q(1, 200)); vh_t = min(Q(29, 32), Vq + Q(1, 200))
        L_m = 2 * bl_t * (Bq - bl_t) + (Vq - vl_t)
        wt_u, wt_gw, wt_d0, wt_gd0, wt_lns = W1D.certify_ey4_w1d_tilted_arb(
            (str(bl_t), str(bh_t)), (str(vl_t), str(vh_t)), use_cos2pi=False,
        )
        _need(wt_u >= 0 and wt_gw * L_m <= wt_u and exact_2s4 >= wt_d0 + wt_gd0 * L_m, f"Maj_{n} violated tilted v1 box envelope")
        for m_s, B_s, g_s in wt_lns:
            _need(-exact_2s4 + g_s * L_m <= B_s, f"Maj_{n} violated tilted v1 line m={m_s}")
        dB_m, dV_m = Bq - bl_t, Vq - vl_t
        v2_u, (v2_gBw, v2_gVw), v2_d0, (v2_gBd, v2_gVd), v2_lns = W1D.certify_ey4_w1d_tilted_v2_arb(
            (str(bl_t), str(bh_t)), (str(vl_t), str(vh_t)),
        )
        _need(v2_u >= 0 and v2_gBw * dB_m + v2_gVw * dV_m <= v2_u, f"Maj_{n} violated tilted v2 w1d bound")
        _need(exact_2s4 >= v2_d0 + v2_gBd * dB_m + v2_gVd * dV_m, f"Maj_{n} violated tilted v2 d0 bound")
        for m_s, B_s, gBs, gVs in v2_lns:
            _need(-exact_2s4 + gBs * dB_m + gVs * dV_m <= B_s, f"Maj_{n} violated tilted v2 line m={m_s}")
        v3_u, (v3_gBw, v3_gVw), v3_d0, (v3_gBd, v3_gVd), v3_lns = W1D.certify_ey4_w1d_tilted_v3_arb(
            (str(bl_t), str(bh_t)), (str(vl_t), str(vh_t)),
        )
        _need(v3_u >= 0 and v3_gBw * dB_m + v3_gVw * dV_m <= v3_u, f"Maj_{n} violated tilted v3 (S4-Lagrange) w1d bound")
        _need(exact_2s4 >= v3_d0 + v3_gBd * dB_m + v3_gVd * dV_m, f"Maj_{n} violated tilted v3 (S4-Lagrange) d0 bound")
        for m_s, B_s, gBs, gVs in v3_lns:
            _need(-exact_2s4 + gBs * dB_m + gVs * dV_m <= B_s, f"Maj_{n} violated tilted v3 line m={m_s}")
        d0_c_pt, excl_c_pt = W1D.certify_cos2pi_d0_arb(Bq, Bq, Vq, Vq)
        _need((not excl_c_pt) and d0_c_pt <= exact_2s4, f"Maj_{n} violated cos2pi point bound: {d0_c_pt} > {exact_2s4}")
    # Weighted halfspaces sgn(w1*x1 + sum_{j=1}^m z_j) with w1 + m odd
    for w1, m in ((2, 5), (2, 7), (3, 8), (2, 13), (3, 14)):
        num_b = sum(math.comb(m, k) for k in range(m + 1) if abs(2 * k - m) < w1)
        Bq = Q(num_b, 2 ** m)
        k_hit = (m - 1 + w1) // 2
        aj = Q(math.comb(m - 1, k_hit), 2 ** (m - 1))
        Vq = m * aj * aj
        exact_2s4 = 2 * m * (aj ** 4)
        w1d_h, d0_h, _ = W1D.certify_ey4_w1d_envelope_arb((str(Bq), str(Bq)), (str(Vq), str(Vq)))
        _need(w1d_h >= 0 and d0_h <= exact_2s4, f"Halfspace({w1},{m}) violated d0_min: w1d={w1d_h}, d0={d0_h} > {exact_2s4}")
        # Also verify exact rational q=9 stability E[F_9(T_r f)] < F_9(r) on weighted halfspaces (m <= 8)
        if m <= 8:
            for r in (Q(1, 2), Q(3, 4)):
                ps, pd = (Q(1) + r) / 2, (Q(1) - r) / 2
                p_s = [ps ** i for i in range(m + 1)]
                p_d = [pd ** i for i in range(m + 1)]
                cm = [[math.comb(a, b) for b in range(a + 1)] for a in range(m + 1)]
                acc = Q(0)
                for sgn1 in (-1, 1):
                    for k in range(m + 1):
                        prob_pos = Q(0)
                        for sgn1_p in (-1, 1):
                            p1 = ps if sgn1_p == sgn1 else pd
                            for a in range(k + 1):
                                for b in range(m - k + 1):
                                    kp = a + b
                                    if w1 * sgn1_p + (2 * kp - m) > 0:
                                        prob_pos += p1 * cm[k][a] * p_s[a] * p_d[k - a] * cm[m - k][b] * p_d[b] * p_s[m - k - b]
                        acc += cm[m][k] * f9_q(Q(2) * prob_pos - Q(1))
                _need(acc / (1 << (m + 1)) < f9_q(r), f"Halfspace({w1},{m}) violated F_9 at r={r}")

    # Non-odd balanced monotone Boolean function on n = 6 variables (x_1, z_1..z_5) with W_1(d) > 0 and W_even(c) > 0:
    # Letting k(z) := #{j in {1..5} : z_j = +1}:
    #   g(+1, z) = +1 iff (k(z) >= 2) or (z == (+1,-1,-1,-1,-1))   [27/32 ones]
    #   g(-1, z) = +1 iff (k(z) >= 4) and (z != (+1,+1,+1,+1,-1))  [ 5/32 ones]
    g_vals = {}
    for x1 in (-1, 1):
        for mask in range(32):
            z = tuple(1 if (mask >> j) & 1 else -1 for j in range(5))
            k = sum(1 for v in z if v == 1)
            if x1 == 1:
                gv = 1 if (k >= 2 or z == (1, -1, -1, -1, -1)) else -1
            else:
                gv = 1 if (k >= 4 and z != (1, 1, 1, 1, -1)) else -1
            g_vals[(x1, z)] = gv
    _need(sum(g_vals.values()) == 0, "Non-odd test function not balanced")
    # Check monotonicity and non-oddness explicitly
    for (x1, z), gv in g_vals.items():
        if x1 == -1:
            _need(g_vals[(1, z)] >= gv, "Non-odd test function not monotone in x1")
        for j in range(5):
            if z[j] == -1:
                z2 = z[:j] + (1,) + z[j + 1:]
                _need(g_vals[(x1, z2)] >= gv, "Non-odd test function not monotone in z")
    _need(any(g_vals[(x1, z)] == g_vals[(-x1, tuple(-v for v in z))] for x1, z in g_vals), "Test function unexpectedly odd")
    # Exact section Fourier parameters B, V, W_1(d), 2*S_4(c)
    c_fn = {z: Q(g_vals[(1, z)] + g_vals[(-1, z)], 2) for _, z in g_vals}
    d_fn = {z: Q(g_vals[(1, z)] - g_vals[(-1, z)], 2) for _, z in g_vals}
    B_no = sum(d_fn.values(), Q(0)) / 32
    a_no = [sum(c_fn[z] * z[j] for z in c_fn) / 32 for j in range(5)]
    dh_no = [sum(d_fn[z] * z[j] for z in d_fn) / 32 for j in range(5)]
    V_no = sum(x * x for x in a_no)
    W1d_no = sum(x * x for x in dh_no)
    two_s4_no = Q(2) * sum(x ** 4 for x in a_no)
    _need(W1d_no > 0, "Expected strictly positive W_1(d) on non-odd test function")
    # Check all Fourier modes 0..4 on a box containing (B_no, V_no)
    bl_n, bh_n = max(Q(0), B_no - Q(1, 200)), min(Q(15, 16), B_no + Q(1, 200))
    vl_n, vh_n = max(Q(0), V_no - Q(1, 200)), min(Q(29, 32), V_no + Q(1, 200))
    w1d_0, d0_0, _ = W1D.certify_ey4_w1d_envelope_arb((str(bl_n), str(bh_n)), (str(vl_n), str(vh_n)))
    _need(W1d_no <= w1d_0 and d0_0 <= two_s4_no, "Non-odd function violated mode-0 Fourier envelope")
    dBn, dVn = B_no - bl_n, V_no - vl_n
    for fn_t in (W1D.certify_ey4_w1d_tilted_v2_arb, W1D.certify_ey4_w1d_tilted_v3_arb):
        tu, (gBw, gVw), td0, (gBd, gVd), tlns = fn_t((str(bl_n), str(bh_n)), (str(vl_n), str(vh_n)))
        _need(W1d_no + gBw * dBn + gVw * dVn <= tu, "Non-odd function violated tilted W1d bound")
        _need(two_s4_no >= td0 + gBd * dBn + gVd * dVn, "Non-odd function violated tilted d0 bound")
        for m_s, B_s, gBs, gVs in tlns:
            _need(m_s * W1d_no - two_s4_no + gBs * dBn + gVs * dVn <= B_s, f"Non-odd function violated tilted line m={m_s}")
    # Check exact rational q=9 stability on non-odd function at r in {1/2, 3/4}
    for r in (Q(1, 2), Q(3, 4)):
        ps, pd = (Q(1) + r) / 2, (Q(1) - r) / 2
        acc = Q(0)
        items_g = list(g_vals.items())
        for (x1, z), _ in items_g:
            u = Q(0)
            for (y1, w), gv in items_g:
                ham = (0 if x1 == y1 else 1) + sum(0 if z[j] == w[j] else 1 for j in range(5))
                u += gv * (ps ** (6 - ham)) * (pd ** ham)
            acc += f9_q(u)
        _need(acc / 64 < f9_q(r), f"Non-odd function violated F_9 at r={r}")


def _verify_leaf_job(item):
    idx, cert = item
    res = EQ9.verify(cert)
    if not res["pass"]:
        return (idx, False, res, None)
    if "excluded" in res:
        return (idx, True, res["excluded"], None)
    return (idx, True, res["expectation"]["upper_gap"], res["seconds"])


def _verify_bv_group_job(group):
    """Verify all leaves sharing one exact (B, V) box atomically inside a single worker so
    every unique (B, V, w1d_tilt) Fourier arb envelope is computed ONCE across the entire pool."""
    out = []
    for item in group:
        out.append(_verify_leaf_job(item))
    return out


def _parse_shard(spec: str) -> tuple[int, int]:
    parts = spec.split("/")
    if len(parts) != 2:
        raise SystemExit(f"Invalid --shard {spec!r}; expected k/N with 1 <= k <= N")
    k, n = int(parts[0]), int(parts[1])
    if not (1 <= k <= n):
        raise SystemExit(f"Invalid --shard {spec!r}; need 1 <= k <= N")
    return k, n


def main():
    ap = argparse.ArgumentParser(description="Standalone zero-float verifier for Conjecture 1.4 at q = 9")
    ap.add_argument("cover", nargs="?", default=str(_default_cover_path()), help="Path to q9_cover.json or q9_cover.json.gz")
    ap.add_argument("--workers", type=int, default=32, help="Parallel verification workers")
    ap.add_argument("--falsify", action="store_true", help="Run negative-control falsification suite")
    ap.add_argument("--reference", action="store_true", help="Use strict pure-Python exact_q9 BnB reference kernel (disable C/GMP)")
    ap.add_argument("--structure-only", action="store_true", help="Audit constants, exterior Lemma 1.2(3), 3D partition, and anchor metadata/2D-Hessian; skip leaf replay")
    ap.add_argument("--recertify-anchors", action="store_true", help="Full 4D [0,1]^4 replay of ell_exp anchors via certify_phi_ell_global.py (writes to temp dir)")
    ap.add_argument("--anchor-shard", default="", help="Optional 1-based anchor shard i/N for --recertify-anchors (e.g. 1/10); exits after anchor sharding unless --shard/--slabs/--falsify is also passed")
    ap.add_argument("--max-wall-slab", type=float, default=0.0, help="Per-slab wall-clock limit in seconds for --recertify-anchors (<=0 means unbounded; default: 0)")
    ap.add_argument("--max-bisect-depth", type=int, default=6, help="Max recursive slab bisection depth for --recertify-anchors when --max-wall-slab > 0 (default: 6)")
    ap.add_argument("--shard", default="", help="Deterministic atomic (B,V)-group shard k/N (1-based, e.g. 1/4)")
    ap.add_argument("--slabs", default=None, help="Optional comma-separated 0-based slab indices to replay")
    ap.add_argument("--out", default="", help="Optional path to write JSON verification summary")
    args = ap.parse_args()
    _need(args.workers >= 1, f"--workers must be >= 1, got {args.workers}")
    if args.anchor_shard:
        _need(args.recertify_anchors, "--anchor-shard requires --recertify-anchors")
        _parse_shard(args.anchor_shard)
    if args.shard:
        _parse_shard(args.shard)
    pre_sel_slabs: set[int] | None = None
    if args.slabs is not None:
        raw_parts = [z.strip() for z in args.slabs.split(",") if z.strip()]
        _need(len(raw_parts) > 0, f"--slabs must specify at least one integer slab index, got {args.slabs!r}")
        pre_sel_slabs = set()
        for z in raw_parts:
            try:
                zi = int(z)
            except ValueError as exc:
                raise ArithmeticError(f"Invalid integer slab index in --slabs: {z!r}") from exc
            _need(zi >= 0, f"Negative slab index {zi} in --slabs")
            pre_sel_slabs.add(zi)

    t0 = time.time()
    bnb_mode = "reference" if args.reference else "gmp"
    backend_desc = EQ9.set_bnb_backend(bnb_mode)
    print("=== STANDALONE ZERO-FLOAT CONJECTURE 1.4 (q = 9) VERIFIER ===", flush=True)
    print(f"0. BnB backend: {backend_desc}", flush=True)

    # 1. Constants audits
    ISL.constants()
    QUAD.constants_audit()
    REF.constants_audit()
    S97.constants_audit()
    SK.check()
    _need(bool(W1D.audit_body_polynomial_constant()), "Fourier body constant audit failed")
    _need(bool(W1D.audit_exp_body_constant()), "Fourier exp-body constant audit failed")
    print(f"1. Constants audited: Island/Quadratic/Refined/Stein97/SteinKernel OK, Fourier body constants ({W1D.C4_BODY_Q}, exp 1/5) OK", flush=True)

    if args.falsify:
        for lbl_c, fn_c in (
            ("exact_quadratic", lambda: QUAD.constants_audit(falsify=True)),
            ("exact_refined", lambda: REF.constants_audit(falsify=True)),
            ("exact_stein97", lambda: S97.constants_audit(falsify=True)),
            ("stein_kernel", lambda: SK.check(falsify=True)),
        ):
            try:
                fn_c()
                raise SystemExit(f"ERROR: Base97 {lbl_c} falsification failed to trigger!")
            except (ArithmeticError, ValueError) as e:
                print(f"   [FALSIFY OK] Base97 {lbl_c} rejected: {e}", flush=True)
        VE.verify_all_exterior(falsify=True)
        try:
            W1D.audit_body_polynomial_constant(falsify=True)
            raise SystemExit("ERROR: Fourier body falsification failed to trigger!")
        except ArithmeticError as e:
            print(f"   [FALSIFY OK] Fourier body constant rejected: {e}", flush=True)
        try:
            W1D.audit_exp_body_constant(falsify=True)
            raise SystemExit("ERROR: Fourier exp-body falsification failed to trigger!")
        except ArithmeticError as e:
            print(f"   [FALSIFY OK] Fourier exp-body constant rejected: {e}", flush=True)
        # Negative controls for NEW_c (direct c-only averaged Neyman-Pearson 2*S_4(c) bound)
        try:
            W1D.verify_direct_c_witness_arb(Q(1, 2), Q(1, 2), Q(1, 2), Q(1, 2), Q(1, 2), Q(1, 10))
            raise SystemExit("ERROR: NEW_c degenerate [a, b] was NOT rejected!")
        except ArithmeticError as e:
            print(f"   [FALSIFY OK] NEW_c degenerate witness rejected: {e}", flush=True)
        try:
            W1D.verify_direct_c_witness_arb(Q(1, 2), Q(1, 2), Q(1, 2), Q(1, 5), Q(4, 5), Q(1, 10), falsify=True)
            raise SystemExit("ERROR: NEW_c tampered body constant was NOT rejected!")
        except ArithmeticError as e:
            print(f"   [FALSIFY OK] NEW_c tampered body constant rejected: {e}", flush=True)
        # Negative controls for exp_y and erf_lin bounds (invalid parameters)
        try:
            EQ9.exp_gy2_bounds_arb("0", "1/50", "5/8", "63/100")
            raise SystemExit("ERROR: exp_y g=0 was NOT rejected!")
        except ArithmeticError as e:
            print(f"   [FALSIFY OK] exp_y g=0 rejected: {e}", flush=True)
        try:
            EQ9.erf_lin_err_arb("0", "619/1000", "31/50", "0", "1/50", "5/8", "63/100")
            raise SystemExit("ERROR: erf_lin beta=0 was NOT rejected!")
        except ArithmeticError as e:
            print(f"   [FALSIFY OK] erf_lin beta=0 rejected: {e}", flush=True)
        # Verify exact alpha == 0 Gaussian-limit branch of exp_y and erf_lin
        lb0, ub0 = EQ9.exp_gy2_bounds_arb("2", "0", "5/8", "63/100")
        err0 = EQ9.erf_lin_err_arb("7", "619/1000", "31/50", "0", "0", "5/8", "63/100")
        _need(Q(0) < lb0 < ub0 <= Q(1) and err0 > 0, f"alpha=0 branch sanity failed: {(lb0, ub0, err0)}")
        print(f"   [CHECK OK] exp_y & erf_lin exact alpha=0 branch OK (lb={float(lb0):.5f}, ub={float(ub0):.5f}, err={float(err0):.2e})", flush=True)

    # 2. Exact 3D partition completeness
    cover_path = Path(args.cover).resolve()
    data, leaves, counts, anchors_used, leaf_slab_ids = verify_partition_and_collect(cover_path, return_slab_ids=True)
    n_slabs_tot = len(data["slabs"]) if "slabs" in data else 1
    if pre_sel_slabs is not None:
        for zi in sorted(pre_sel_slabs):
            _need(0 <= zi < n_slabs_tot, f"Out-of-range slab index {zi} in --slabs (valid: 0..{n_slabs_tot - 1})")
    print(
        f"2. Exact 3D partition [3/20,15/16]x[0,15/16]x[0,29/32] COMPLETE ({n_slabs_tot} slabs): "
        f"{counts}, total leaves={len(leaves)}",
        flush=True,
    )

    # 3. Re-verify every used Phi_tilde anchor JSON (parallelized across workers) and pre-populate
    #    the verified anchor cache in the parent BEFORE fork() so zero workers re-verify anchors!
    t_anc_sec = 0.0
    if args.falsify and anchors_used:
        # Negative controls on anchor metadata/cutoffs/Hessian/r_sb binding:
        _, first_ap = anchors_used[0]
        base_anc = json.loads((BASE_DIR / first_ap).resolve().read_text())

        def _check_anc_reject(mutated_obj: dict, label: str):
            with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as tf:
                json.dump(mutated_obj, tf)
                tmp_anc_p = Path(tf.name)
            try:
                try:
                    ok_tamper = CPE.verify_ell_cert_json(tmp_anc_p)
                except (AssertionError, ArithmeticError):
                    ok_tamper = False
                _need(not ok_tamper, f"ERROR: Tampered ell_exp anchor ({label}) was NOT rejected!")
                print(f"   [FALSIFY OK] Tampered anchor {first_ap} ({label}) rejected", flush=True)
            finally:
                tmp_anc_p.unlink(missing_ok=True)

        raw_c = json.loads(json.dumps(base_anc))
        raw_c["spec"]["c"] = str(Q(raw_c["spec"]["c"]) + Q(1, 20))
        _check_anc_reject(raw_c, "c + 1/20")

        raw_gh = json.loads(json.dumps(base_anc))
        raw_gh["params"]["global_hess"] = {"R0": "999", "U0": "1", "V0": "1", "nodes": 1, "min_det_lo": -999.0}
        _check_anc_reject(raw_gh, "forged params.global_hess")

        raw_rsb = json.loads(json.dumps(base_anc))
        raw_rsb["params"]["r_sb_hi"] = "99/100"
        _check_anc_reject(raw_rsb, "mismatched params.r_sb_hi")
    else:
        t_anc0 = time.time()
        n_anc_w = min(args.workers, max(1, len(anchors_used)))
        if n_anc_w <= 1:
            anc_res = list(map(_verify_anchor_job, anchors_used))
        else:
            with mp.Pool(processes=n_anc_w) as pool:
                anc_res = list(pool.map(_verify_anchor_job, anchors_used))
        for atype, apath, ok, msg, payload in anc_res:
            _need(ok, msg)
            if atype == "ell_exp" and payload is not None:
                EQ9._PREVERIFIED_ELL_ANCHORS[apath] = payload
        t_anc_sec = time.time() - t_anc0
        print(
            f"3. Audited metadata + cutoffs + 2D global Hessian + slab summaries for {len(anchors_used)} "
            f"ell_exp anchors in {t_anc_sec:.2f}s: ALL OK "
            f"(use --recertify-anchors [--anchor-shard i/N] for full 4D [0,1]^4 replay)",
            flush=True,
        )

    anchors_4d_recertified = False
    anchor_shard_desc = args.anchor_shard or None
    if args.recertify_anchors:
        anc_list = list(anchors_used)
        if args.anchor_shard:
            ak, an = _parse_shard(args.anchor_shard)
            anc_list = [item for idx_a, item in enumerate(anc_list) if (idx_a % an) == (ak - 1)]
            print(f"3b. Full 4D [0,1]^4 anchor re-certification shard {ak}/{an}: {len(anc_list)} anchor(s)", flush=True)
        else:
            print(f"3b. Full 4D [0,1]^4 anchor re-certification: all {len(anc_list)} anchor(s)", flush=True)
        t_rec0 = time.time()
        with tempfile.TemporaryDirectory(prefix="q9_recert_anchors_") as td:
            td_p = Path(td)
            for idx_a, (atype, apath) in enumerate(anc_list, 1):
                _need(atype == "ell_exp", f"Unexpected anchor type {atype}")
                src_p = (BASE_DIR / apath).resolve()
                raw_spec = json.loads(src_p.read_text())["spec"]
                out_p = td_p / src_p.name
                print(
                    f"   [{idx_a}/{len(anc_list)}] 4D re-certifying {apath} "
                    f"(max_wall_slab={'unbounded' if args.max_wall_slab <= 0 else f'{args.max_wall_slab}s'}, "
                    f"max_bisect_depth={args.max_bisect_depth}) ...",
                    flush=True,
                )
                res_anc = CPE.certify_ell_anchor(
                    raw_spec, out_p, n_workers=args.workers,
                    max_wall_slab=args.max_wall_slab,
                    max_bisect_depth=args.max_bisect_depth,
                )
                _need(res_anc.get("done") is True and res_anc.get("total_left") == 0, f"4D re-certification failed for {apath}")
        t_rec_sec = time.time() - t_rec0
        print(f"3b. Full 4D [0,1]^4 anchor re-certification PASSED ({len(anc_list)} anchor(s)) in {t_rec_sec:.2f}s.", flush=True)
        if not args.anchor_shard:
            anchors_4d_recertified = True
        # If --anchor-shard was given without explicit interior subset flags (--shard/--slabs) or --falsify,
        # exit cleanly after anchor sharding rather than falling through into a redundant 3.6h full interior replay!
        if args.anchor_shard and not args.shard and not args.slabs and not args.falsify:
            t_ext_as = 0.0
            if args.structure_only:
                t_ext0 = time.time()
                ext_res = VE.verify_all_exterior(workers=args.workers)
                _need(ext_res.get("pass") is True, "Exterior Lemma 1.2(3) verification failed")
                t_ext_as = time.time() - t_ext0
                print(f"3c. Exterior Lemma 1.2(3) zero-float verification PASSED in {t_ext_as:.2f}s.", flush=True)
            if args.out:
                summary_as = {
                    "scope": (
                        f"structure-only + anchor_shard {args.anchor_shard}"
                        if args.structure_only else f"anchor_shard {args.anchor_shard}"
                    ),
                    "backend": backend_desc,
                    "slabs_total": n_slabs_tot,
                    "anchors_verified": len(anchors_used),
                    "anchors_4d_recertified": False,
                    "anchor_shard": anchor_shard_desc,
                    "anchors_4d_recertified_count": len(anc_list),
                    "anchor_audit_sec": round(t_anc_sec, 2),
                    "anchor_4d_sec": round(t_rec_sec, 2),
                    "exterior_sec": round(t_ext_as, 2),
                    "wall_sec": round(time.time() - t0, 2),
                }
                Path(args.out).resolve().write_text(json.dumps(summary_as, indent=2) + "\n")
            print(f"ANCHOR 4D SHARD ({args.anchor_shard}) RE-CERTIFICATION PASSED in {time.time() - t0:.2f}s.", flush=True)
            return
        if args.structure_only and not args.falsify:
            t_ext0 = time.time()
            ext_res = VE.verify_all_exterior(workers=args.workers)
            _need(ext_res.get("pass") is True, "Exterior Lemma 1.2(3) verification failed")
            t_ext_so = time.time() - t_ext0
            print(f"3c. Exterior Lemma 1.2(3) zero-float verification PASSED in {t_ext_so:.2f}s.", flush=True)
            if args.out:
                summary_so = {
                    "scope": "structure-only + recertify-anchors",
                    "backend": backend_desc,
                    "slabs_total": n_slabs_tot,
                    "anchors_verified": len(anchors_used),
                    "anchors_4d_recertified": anchors_4d_recertified,
                    "anchor_shard": anchor_shard_desc,
                    "partition_counts": counts,
                    "anchor_audit_sec": round(t_anc_sec, 2),
                    "anchor_4d_sec": round(t_rec_sec, 2),
                    "exterior_sec": round(t_ext_so, 2),
                    "wall_sec": round(time.time() - t0, 2),
                }
                Path(args.out).resolve().write_text(json.dumps(summary_so, indent=2) + "\n")
            print(f"STRUCTURE-ONLY + ANCHOR 4D RE-CERTIFICATION PASSED in {time.time() - t0:.2f}s.", flush=True)
            return

    t_ext_sec = 0.0
    if not args.falsify:
        t_ext0 = time.time()
        ext_res = VE.verify_all_exterior(workers=args.workers)
        _need(ext_res.get("pass") is True, "Exterior Lemma 1.2(3) verification failed")
        t_ext_sec = time.time() - t_ext0
        print(
            f"3c. Exterior Lemma 1.2(3) zero-float verification PASSED in {t_ext_sec:.2f}s "
            f"(structural W1<=29/32, rho<=3/20, d<=1/32, W1<=2/5, rho>=15/16 + Courtade-Kumar).",
            flush=True,
        )

    if args.structure_only and not args.falsify:
        if args.out:
            summary_so = {
                "scope": "structure-only",
                "backend": backend_desc,
                "slabs_total": n_slabs_tot,
                "anchors_verified": len(anchors_used),
                "anchors_4d_recertified": anchors_4d_recertified,
                "anchor_shard": anchor_shard_desc,
                "partition_counts": counts,
                "anchor_audit_sec": round(t_anc_sec, 2),
                "exterior_sec": round(t_ext_sec, 2),
                "wall_sec": round(time.time() - t0, 2),
            }
            Path(args.out).resolve().write_text(json.dumps(summary_so, indent=2) + "\n")
        print(f"STRUCTURE-ONLY VERIFICATION PASSED in {time.time() - t0:.2f}s.", flush=True)
        return

    if args.falsify:
        # Negative controls on 3D partition checker (root gap/overlap, internal split gap/overlap/non-split-axis,
        # slab R-seam gap, leaf box containment failure, and raw JSON float literal MUST raise ArithmeticError)
        def _check_part_reject(payload_text: str, p_label: str):
            with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as tfp:
                tfp.write(payload_text)
                tmp_cov_p = Path(tfp.name)
            try:
                try:
                    verify_partition_and_collect(tmp_cov_p)
                    raise SystemExit(f"ERROR: Synthetic partition {p_label} was NOT rejected!")
                except ArithmeticError as e:
                    print(f"   [FALSIFY OK] Partition {p_label} rejected: {e}", flush=True)
            finally:
                tmp_cov_p.unlink(missing_ok=True)

        for p_kind, r_mid0, r_mid1 in (("root_gap", "1/2", "51/100"), ("root_overlap", "51/100", "1/2")):
            fake_cov = {
                "q": 9,
                "domain": {"R": ["3/20", "15/16"], "B": ["0", "15/16"], "V": ["0", "29/32"]},
                "R_partition": ["3/20", r_mid0, "15/16"],
                "B_partition": ["0", "15/16"],
                "V_partition": ["0", "29/32"],
                "roots": [
                    {"R": ["3/20", r_mid0], "B": ["0", "15/16"], "V": ["0", "29/32"],
                     "tree": {"status": "excluded", "R": ["3/20", r_mid0], "B": ["0", "15/16"], "V": ["0", "29/32"],
                              "cert": {"q": 9, "R": ["3/20", r_mid0], "B": ["0", "15/16"], "V": ["0", "29/32"], "r0": r_mid0, "excluded": "source_parseval"}}},
                    {"R": [r_mid1, "15/16"], "B": ["0", "15/16"], "V": ["0", "29/32"],
                     "tree": {"status": "excluded", "R": [r_mid1, "15/16"], "B": ["0", "15/16"], "V": ["0", "29/32"],
                              "cert": {"q": 9, "R": [r_mid1, "15/16"], "B": ["0", "15/16"], "V": ["0", "29/32"], "r0": "15/16", "excluded": "source_parseval"}}},
                ],
            }
            _check_part_reject(json.dumps(fake_cov), p_kind)

        def _make_split_cov(c0_r, c1_r, c0_b=("0", "15/16"), c0_cert_r=None):
            return {
                "q": 9,
                "R_partition": ["3/20", "15/16"], "B_partition": ["0", "15/16"], "V_partition": ["0", "29/32"],
                "roots": [{
                    "R": ["3/20", "15/16"], "B": ["0", "15/16"], "V": ["0", "29/32"],
                    "tree": {
                        "status": "split", "axis": "R",
                        "R": ["3/20", "15/16"], "B": ["0", "15/16"], "V": ["0", "29/32"],
                        "children": [
                            {"status": "excluded", "R": list(c0_r), "B": list(c0_b), "V": ["0", "29/32"],
                             "cert": {"q": 9, "R": list(c0_cert_r or c0_r), "B": list(c0_b), "V": ["0", "29/32"], "r0": c0_r[1], "excluded": "source_parseval"}},
                            {"status": "excluded", "R": list(c1_r), "B": ["0", "15/16"], "V": ["0", "29/32"],
                             "cert": {"q": 9, "R": list(c1_r), "B": ["0", "15/16"], "V": ["0", "29/32"], "r0": c1_r[1], "excluded": "source_parseval"}},
                        ],
                    },
                }],
            }

        _check_part_reject(json.dumps(_make_split_cov(("3/20", "1/2"), ("51/100", "15/16"))), "internal_split_gap")
        _check_part_reject(json.dumps(_make_split_cov(("3/20", "51/100"), ("1/2", "15/16"))), "internal_split_overlap")
        _check_part_reject(json.dumps(_make_split_cov(("3/20", "1/2"), ("1/2", "15/16"), c0_b=("0", "1/2"))), "internal_split_nonsplit_axis")
        _check_part_reject(json.dumps(_make_split_cov(("3/20", "1/2"), ("1/2", "15/16"), c0_cert_r=("1/4", "1/2"))), "leaf_cert_containment")
        slab_gap_cov = {
            "q": 9,
            "slabs": [
                {"R_partition": ["3/20", "1/2"], "B_partition": ["0", "15/16"], "V_partition": ["0", "29/32"],
                 "roots": [{"R": ["3/20", "1/2"], "B": ["0", "15/16"], "V": ["0", "29/32"],
                            "tree": {"status": "excluded", "R": ["3/20", "1/2"], "B": ["0", "15/16"], "V": ["0", "29/32"],
                                     "cert": {"q": 9, "R": ["3/20", "1/2"], "B": ["0", "15/16"], "V": ["0", "29/32"], "r0": "1/2", "excluded": "source_parseval"}}}]},
                {"R_partition": ["51/100", "15/16"], "B_partition": ["0", "15/16"], "V_partition": ["0", "29/32"],
                 "roots": [{"R": ["51/100", "15/16"], "B": ["0", "15/16"], "V": ["0", "29/32"],
                            "tree": {"status": "excluded", "R": ["51/100", "15/16"], "B": ["0", "15/16"], "V": ["0", "29/32"],
                                     "cert": {"q": 9, "R": ["51/100", "15/16"], "B": ["0", "15/16"], "V": ["0", "29/32"], "r0": "15/16", "excluded": "source_parseval"}}}]},
            ],
        }
        _check_part_reject(json.dumps(slab_gap_cov), "slab_R_seam_gap")
        _check_part_reject('{"q": 9, "R_partition": [0.15, "15/16"]}', "raw_json_float")

        for idx, cert in leaves:
            if "h" in cert:
                # Pointwise failure (h[0] - 1000)
                bad = json.loads(json.dumps(cert))
                bad["h"][0] = str(Q(bad["h"][0]) - 1000)
                r_bad = EQ9.verify(bad)
                _need(not r_bad["pass"], "ERROR: Tampered box dual (h[0]-1000) was NOT rejected!")
                print(f"   [FALSIFY OK] Tampered leaf {idx} (h[0]-1000) rejected: {r_bad.get('reason')}", flush=True)
                # Expectation-gap failure (h[0] + 1000)
                bad_p = json.loads(json.dumps(cert))
                bad_p["h"][0] = str(Q(bad_p["h"][0]) + 1000)
                r_bp = EQ9.verify(bad_p)
                _need(not r_bp["pass"] and r_bp.get("reason") == "anchored expectation gap", "ERROR: h[0]+1000 expectation gap was NOT rejected!")
                print(f"   [FALSIFY OK] Tampered leaf {idx} (h[0]+1000) rejected: {r_bp.get('reason')}", flush=True)
                # Negative multiplier (lam[0] = -1/1000)
                bad_neg = json.loads(json.dumps(cert))
                bad_neg["lam"][0] = "-1/1000"
                try:
                    EQ9.verify(bad_neg)
                    raise SystemExit("ERROR: Negative lam[0] was NOT rejected!")
                except ArithmeticError as e:
                    print(f"   [FALSIFY OK] Negative multiplier lam[0]=-1/1000 rejected: {e}", flush=True)
                # Forbidden Hellinger (38, 39, 67), banked q=7/q=8 (68, 97), and disabled rows (69..75)
                for fj in EQ9.FORBIDDEN_ROWS:
                    bad_f_row = json.loads(json.dumps(cert))
                    bad_f_row["lam"][fj] = "1/100"
                    try:
                        EQ9.verify(bad_f_row)
                        raise SystemExit(f"ERROR: Forbidden row lam[{fj}] was NOT rejected!")
                    except ArithmeticError as e:
                        print(f"   [FALSIFY OK] Forbidden row lam[{fj}] rejected: {e}", flush=True)
                # Invalid ep3 parameters (t=0 and w=-1)
                for ep_bad, ep_lbl in (({"t": "0", "w": "1"}, "t=0"), ({"t": "1", "w": "-1"}, "w=-1")):
                    bad_ep = json.loads(json.dumps(cert))
                    bad_ep["ep3"] = [ep_bad]
                    try:
                        EQ9.verify(bad_ep)
                        raise SystemExit(f"ERROR: Invalid ep3 ({ep_lbl}) was NOT rejected!")
                    except ArithmeticError as e:
                        print(f"   [FALSIFY OK] Invalid ep3 ({ep_lbl}) rejected: {e}", flush=True)
                break
        # Negative control on r_anc < r0 (anchor correlation below box upper endpoint)
        for idx, cert in leaves:
            if cert.get("lorenz") and "anchor" in cert and Q(cert["r0"]) > Q(93, 200):
                bad_anc = json.loads(json.dumps(cert))
                bad_anc["anchor"]["cert"] = "anchors/phi_ell_cert_r0465.json"
                try:
                    EQ9.verify(bad_anc)
                    raise SystemExit("ERROR: Anchor with r_anc < r0 was NOT rejected!")
                except ArithmeticError as e:
                    print(f"   [FALSIFY OK] Anchor r_anc < r0 rejected on leaf {idx}: {e}", flush=True)
                break
        # Negative controls across ALL 6 exclusion classes on Maj_3 box [49/100,51/100]^2
        for ex_cls in ("w1_range", "source_parseval", "island_khintchine", "refined", "stein97", "fourier_w1d"):
            bad_ex = {
                "q": 9, "R": ["1/2", "13/25"], "B": ["49/100", "51/100"], "V": ["49/100", "51/100"],
                "r0": "13/25", "excluded": ex_cls,
            }
            r_ex = EQ9.verify(bad_ex)
            _need(not r_ex["pass"], f"ERROR: False {ex_cls} exclusion on Maj_3 was NOT rejected!")
            print(f"   [FALSIFY OK] False {ex_cls} exclusion on Maj_3 rejected: {r_ex.get('reason')}", flush=True)
        # Negative control on W_even invalid witness (sigma <= 0 must raise ArithmeticError)
        for idx, cert in leaves:
            if "weven" in cert:
                bad_w = json.loads(json.dumps(cert))
                bad_w["weven"]["sigma"] = "0"
                try:
                    EQ9.verify(bad_w)
                    raise SystemExit("ERROR: Invalid weven sigma=0 was NOT rejected!")
                except ArithmeticError as e:
                    print(f"   [FALSIFY OK] Tampered weven leaf {idx} rejected: {e}", flush=True)
                break
        # Negative control on exp_y leaf (negative weight must raise ArithmeticError; h[0] tamper rejected)
        for idx, cert in leaves:
            if cert.get("exp_y"):
                bad_e = json.loads(json.dumps(cert))
                bad_e["exp_y"][0]["w_neg"] = "-1"
                try:
                    EQ9.verify(bad_e)
                    raise SystemExit("ERROR: Invalid exp_y w_neg=-1 was NOT rejected!")
                except ArithmeticError as e:
                    print(f"   [FALSIFY OK] Tampered exp_y leaf {idx} (w_neg=-1) rejected: {e}", flush=True)
                bad_e2 = json.loads(json.dumps(cert))
                bad_e2["h"][0] = str(Q(bad_e2["h"][0]) - 5)
                r_e2 = EQ9.verify(bad_e2)
                _need(not r_e2["pass"], "ERROR: Tampered exp_y leaf (h[0]-5) was NOT rejected!")
                print(f"   [FALSIFY OK] Tampered exp_y leaf {idx} (h[0]-5) rejected: {r_e2.get('reason')}", flush=True)
                break
        # Negative control on erf_lin leaf (negative weight must raise ArithmeticError; sign flip rejected)
        for idx, cert in leaves:
            if cert.get("erf_lin"):
                bad_f = json.loads(json.dumps(cert))
                bad_f["erf_lin"][0]["w_pos"] = "-1"
                try:
                    EQ9.verify(bad_f)
                    raise SystemExit("ERROR: Invalid erf_lin w_pos=-1 was NOT rejected!")
                except ArithmeticError as e:
                    print(f"   [FALSIFY OK] Tampered erf_lin leaf {idx} (w_pos=-1) rejected: {e}", flush=True)
                bad_f2 = json.loads(json.dumps(cert))
                it0 = bad_f2["erf_lin"][0]
                it0["w_pos"], it0["w_neg"] = it0.get("w_neg", "0"), it0.get("w_pos", "0")
                r_f2 = EQ9.verify(bad_f2)
                _need(not r_f2["pass"], "ERROR: Tampered erf_lin leaf (sign flip) was NOT rejected!")
                print(f"   [FALSIFY OK] Tampered erf_lin leaf {idx} (sign flip) rejected: {r_f2.get('reason')}", flush=True)
                break
        # Negative control on w1d_tilt (v1 & v2 Cosine-Lattice): false fourier_w1d exclusions MUST be rejected!
        bad_tilt_excl = {
            "q": 9, "R": ["3/5", "31/50"], "B": ["37/100", "38/100"], "V": ["56/100", "57/100"],
            "r0": "31/50", "excluded": "fourier_w1d", "w1d_tilt": True,
        }
        r_te = EQ9.verify(bad_tilt_excl)
        _need(not r_te["pass"], "ERROR: False w1d_tilt fourier_w1d exclusion on Maj_5 was NOT rejected!")
        print(f"   [FALSIFY OK] False w1d_tilt exclusion on Maj_5 rejected: {r_te.get('reason')}", flush=True)
        bad_cos_excl = {
            "q": 9, "R": ["1/2", "13/25"], "B": ["49/100", "51/100"], "V": ["49/100", "51/100"],
            "r0": "13/25", "excluded": "fourier_w1d", "w1d_tilt": 2,
        }
        r_ce = EQ9.verify(bad_cos_excl)
        _need(not r_ce["pass"], "ERROR: False w1d_tilt=2 (Cosine-Lattice) exclusion on Maj_3 was NOT rejected!")
        print(f"   [FALSIFY OK] False w1d_tilt=2 exclusion on Maj_3 rejected: {r_ce.get('reason')}", flush=True)
        bad_v2_excl = {
            "q": 9, "R": ["1/2", "13/25"], "B": ["49/100", "51/100"], "V": ["49/100", "51/100"],
            "r0": "13/25", "excluded": "fourier_w1d", "w1d_tilt": 3,
        }
        r_v2 = EQ9.verify(bad_v2_excl)
        _need(not r_v2["pass"], "ERROR: False w1d_tilt=3 (2D sub-cell tilted v2) exclusion on Maj_3 was NOT rejected!")
        print(f"   [FALSIFY OK] False w1d_tilt=3 exclusion on Maj_3 rejected: {r_v2.get('reason')}", flush=True)
        bad_v3_excl = {
            "q": 9, "R": ["3/5", "31/50"], "B": ["37/100", "38/100"], "V": ["56/100", "57/100"],
            "r0": "31/50", "excluded": "fourier_w1d", "w1d_tilt": 4,
        }
        r_v3 = EQ9.verify(bad_v3_excl)
        _need(not r_v3["pass"], "ERROR: False w1d_tilt=4 (S4-Lagrange v3) exclusion on Maj_5 was NOT rejected!")
        print(f"   [FALSIFY OK] False w1d_tilt=4 exclusion on Maj_5 rejected: {r_v3.get('reason')}", flush=True)
        for idx, cert in leaves:
            if cert.get("w1d_tilt") and "h" in cert:
                bad_t = json.loads(json.dumps(cert))
                bad_t["h"][0] = str(Q(bad_t["h"][0]) - 5)
                r_t = EQ9.verify(bad_t)
                _need(not r_t["pass"], "ERROR: Tampered w1d_tilt leaf (h[0]-5) was NOT rejected!")
                print(f"   [FALSIFY OK] Tampered w1d_tilt leaf {idx} (h[0]-5) rejected: {r_t.get('reason')}", flush=True)
                break
        _exact_boolean_spot_checks()
        print("   [CHECK OK] Exact rational Boolean spot-checks (Dict, Maj_3..Maj_11, Halfspaces, non-odd n=6, tilted) PASSED", flush=True)
        print("NEGATIVE-CONTROL FALSIFICATION SUITE PASSED.")
        return

    # 4. Select target leaves (full cover, --slabs subset, and/or deterministic --shard k/N)
    selected_leaves = leaves
    scope_desc = "ALL"
    if pre_sel_slabs is not None:
        sel_slabs = pre_sel_slabs
        selected_leaves = [lf for lf, s_id in zip(leaves, leaf_slab_ids) if s_id in sel_slabs]
        scope_desc = f"slabs={sorted(sel_slabs)}"

    # Group leaves atomically by exact canonical (B, V) box and sort largest-group-first (LPT scheduling)
    # so every unique (B, V, w1d_tilt) Fourier arb envelope is computed ONCE across the pool!
    bv_map: dict[tuple[str, str, str, str], list] = collections.defaultdict(list)
    for item in selected_leaves:
        c = item[1]
        bv_key = (str(Q(c["B"][0])), str(Q(c["B"][1])), str(Q(c["V"][0])), str(Q(c["V"][1])))
        bv_map[bv_key].append(item)
    bv_groups = [bv_map[k] for k in sorted(bv_map.keys(), key=lambda k: (-len(bv_map[k]), k))]

    if args.shard:
        shard_k, shard_n = _parse_shard(args.shard)
        bv_groups = [g for i, g in enumerate(bv_groups) if (i % shard_n) == (shard_k - 1)]
        selected_leaves = [item for g in bv_groups for item in g]
        scope_desc = f"{scope_desc} shard {shard_k}/{shard_n}"

    _need(len(selected_leaves) > 0, f"No leaves selected for verification ({scope_desc})")

    # Pre-compute ALL unique (anchor, ch, tau, B_lo, B_hi) Lorenz bounds ONCE in parallel BEFORE fork()
    # so zero workers recompute shared Lorenz tail bounds!
    lorenz_keys = set()
    for _, cert in selected_leaves:
        lor = cert.get("lorenz")
        if lor and "anchor" in cert:
            atype = cert["anchor"]["type"]
            cpath = cert["anchor"]["cert"]
            bl_s = str(Q(cert["B"][0]))
            bh_s = str(Q(cert["B"][1]))
            for it in lor:
                if Q(it["w"]) > 0:
                    lorenz_keys.add((atype, cpath, it["ch"], str(Q(it["tau"])), bl_s, bh_s))
    t_lor_sec = 0.0
    if lorenz_keys:
        t_lor0 = time.time()
        lor_list = sorted(lorenz_keys)
        n_lw = min(args.workers, max(1, len(lor_list)))
        if n_lw <= 1:
            lor_res = list(map(_precompute_lorenz_job, lor_list))
        else:
            with mp.Pool(processes=n_lw) as lpool:
                lor_res = list(lpool.imap_unordered(_precompute_lorenz_job, lor_list, chunksize=16))
        for k, val in lor_res:
            EQ9._PRECOMPUTED_LORENZ[k] = val
        t_lor_sec = time.time() - t_lor0
        print(
            f"3b. Pre-computed {len(lor_list):,} unique zero-float arb Lorenz bounds before fork() "
            f"in {t_lor_sec:.2f}s",
            flush=True,
        )

    # Full parallel replay of EVERY selected leaf box (atomic (B,V)-grouped, zero cross-worker Fourier/Lorenz duplication)
    n_workers = min(args.workers, max(1, len(bv_groups)))
    t_rep0 = time.time()
    results = []
    done_leaves = 0
    next_log = 5000
    if n_workers <= 1:
        for grp_i, grp_res in enumerate(map(_verify_bv_group_job, bv_groups), 1):
            results.extend(grp_res)
            done_leaves += len(grp_res)
            if done_leaves >= next_log or grp_i == len(bv_groups):
                print(
                    f"   replay: {done_leaves}/{len(selected_leaves)} leaves "
                    f"({grp_i}/{len(bv_groups)} BV-groups, {time.time() - t_rep0:.1f}s)",
                    flush=True,
                )
                while next_log <= done_leaves:
                    next_log += 5000
    else:
        with mp.Pool(
            processes=n_workers,
            initializer=EQ9.set_bnb_backend,
            initargs=(bnb_mode,),
        ) as pool:
            for grp_i, grp_res in enumerate(pool.imap_unordered(_verify_bv_group_job, bv_groups, chunksize=1), 1):
                results.extend(grp_res)
                done_leaves += len(grp_res)
                if done_leaves >= next_log or grp_i == len(bv_groups):
                    print(
                        f"   replay: {done_leaves}/{len(selected_leaves)} leaves "
                        f"({grp_i}/{len(bv_groups)} BV-groups, {time.time() - t_rep0:.1f}s)",
                        flush=True,
                    )
                    while next_log <= done_leaves:
                        next_log += 5000
    _need(
        len(results) == len(selected_leaves) and len({r[0] for r in results}) == len(selected_leaves),
        f"Leaf replay count/ID mismatch: got {len(results)} vs expected {len(selected_leaves)}!",
    )

    excl_counts = collections.Counter()
    gaps = []
    gap_pairs = []
    for idx, ok, info, sec in results:
        if not ok:
            raise SystemExit(f"VERIFICATION FAILED on leaf {idx}: {info}")
        if sec is None:
            excl_counts[info] += 1
        else:
            gq = Q(info)
            gaps.append(gq)
            gap_pairs.append((gq, idx))

    gap_pairs.sort(key=lambda t: (-t[0], t[1]))
    top50_ids = [idx for _, idx in gap_pairs[:50]]

    n_lor = sum(1 for _, c in selected_leaves if c.get("lorenz"))
    n_wev = sum(1 for _, c in selected_leaves if c.get("weven"))
    n_lowb = sum(1 for _, c in selected_leaves if c.get("exp_y") or c.get("erf_lin"))
    n_tilt = sum(1 for _, c in selected_leaves if c.get("w1d_tilt") and "h" in c)
    w1d_hist = dict(sorted(collections.Counter(int(c.get("w1d_tilt", 0)) for _, c in selected_leaves if "h" in c).items()))
    worst_gap = max(gaps) if gaps else Q(0)
    elapsed_tot = time.time() - t0
    t_rep_sec = time.time() - t_rep0
    print(f"4. {scope_desc}: {len(selected_leaves):,} LEAVES INDEPENDENTLY VERIFIED in {elapsed_tot:.2f}s!", flush=True)
    print(
        f"   Certified leaves: {len(gaps):,} (lorenz={n_lor:,}, weven={n_wev:,}, lowb={n_lowb:,}, w1d_tilt={n_tilt:,}) "
        f"| Exclusions: {dict(excl_counts)}",
        flush=True,
    )
    print(f"   w1d_tilt histogram (certified): {w1d_hist}", flush=True)
    print(
        f"   Worst (maximum) certified expectation gap across verified boxes: {worst_gap} "
        f"(approx {worst_gap.numerator / worst_gap.denominator:+.6e})",
        flush=True,
    )
    if gaps:
        _need(worst_gap < 0, "Non-negative worst gap!")
    if args.out:
        summary = {
            "scope": scope_desc,
            "backend": backend_desc,
            "slabs_total": n_slabs_tot,
            "anchors_verified": len(anchors_used),
            "anchors_4d_recertified": anchors_4d_recertified,
            "anchor_shard": anchor_shard_desc,
            "partition_counts": counts,
            "unique_bv_groups": len(bv_groups),
            "unique_lorenz_bounds_precomputed": len(lorenz_keys),
            "leaves_verified": len(selected_leaves),
            "certified_verified": len(gaps),
            "lorenz_leaves": n_lor,
            "weven_leaves": n_wev,
            "lowb_leaves": n_lowb,
            "w1d_tilt_leaves": n_tilt,
            "w1d_tilt_histogram": w1d_hist,
            "exclusions": dict(excl_counts),
            "worst_gap_exact": str(worst_gap),
            "worst_gap_approx": f"{worst_gap.numerator / worst_gap.denominator:+.6e}",
            "top_50_tightest_leaf_ids": top50_ids,
            "anchor_audit_sec": round(t_anc_sec, 2),
            "exterior_sec": round(t_ext_sec, 2),
            "lorenz_precompute_sec": round(t_lor_sec, 2),
            "leaf_replay_sec": round(t_rep_sec, 2),
            "wall_sec": round(elapsed_tot, 2),
        }
        Path(args.out).resolve().write_text(json.dumps(summary, indent=2) + "\n")
    full_interior = (not args.slabs and not args.shard)
    if full_interior and anchors_4d_recertified:
        print(
            "CONJECTURE 1.4 (SYMMETRIC q-STABILITY) AT q = 9: 100% CERTIFIED "
            "(FULL TIER-2: ALL LEAVES + ALL 4D ANCHORS).",
            flush=True,
        )
    elif full_interior:
        print(
            "CONJECTURE 1.4 (SYMMETRIC q-STABILITY) AT q = 9: FULL INTERIOR + EXTERIOR REPLAY PASSED "
            "(Tier-1 anchor audit: 2D Hessian & slab summaries verified; pass --recertify-anchors for full Tier-2 4D anchor replay).",
            flush=True,
        )
    else:
        print(f"SUBSET VERIFICATION ({scope_desc}) PASSED.", flush=True)


if __name__ == "__main__":
    main()

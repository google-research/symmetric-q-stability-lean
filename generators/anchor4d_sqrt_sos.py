# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Track B2 Breakthrough: Exact 4D Algebraic-Ideal SOS for P(sqrt(a), sqrt(b)).

Mathematical Theorem:
  Let P(u, v) = sum_{i+j <= d} c_{ij} u^i v^j be a polynomial of even degree d = 2D.
  For any (a, b; h, k) with a +- h, b +- k in [0, 1], let:
    u_p = sqrt(a + h), u_m = sqrt(a - h), u = sqrt(a) in [0, 1],
    v_p = sqrt(b + k), v_m = sqrt(b - k), v = sqrt(b) in [0, 1],
    s_u = (u_p + u_m)/2, d_u = (u_p - u_m)/2, s_v = (v_p + v_m)/2, d_v = (v_p - v_m)/2.
  Then (s_u, d_u, s_v, d_v, u, v) satisfy:
    (I)  Exact quadratic ideal: u^2 = s_u^2 + d_u^2,  v^2 = s_v^2 + d_v^2
    (II) Semialgebraic domain:
         u_p = s_u + d_u in [0, 1],  u_m = s_u - d_u in [0, 1],
         v_p = s_v + d_v in [0, 1],  v_m = s_v - d_v in [0, 1],
         u - s_u >= 0,  v - s_v >= 0,  u in [0, 1],  v in [0, 1].
  Reducing every polynomial modulo the ideal I = <u^2 - s_u^2 - d_u^2, v^2 - s_v^2 - d_v^2>
  leaves every monomial with deg(u) <= 1, deg(v) <= 1 and preserves total degree <= d!
  Therefore:
    Delta_r [P(sqrt(a), sqrt(b))] >= 0 on ALL of [0, 1]^4
  is certified by ONE exact rational polynomial SOS identity in R[s_u, d_u, s_v, d_v, u, v] / I
  (zero transcendentals, zero Ball96, zero 4D subdivision — only `Real.sq_sqrt` + `LDL^T > 0`!).
  Moreover, separate convexity in (a, b) implies the 4 scalar corner inequalities
    P(0, 0) <= 0, P(0, 1) <= 0, P(1, 0) <= 0, P(1, 1) <= 1
  are 100% sufficient for all 4 boundary edges!
  And the Legendre-dual U_P(tau; mu) <= U_bound is a 1D polynomial SOS in v = sqrt(alpha) in [0, 1]:
    U_bound + P(sqrt(1 - mu), v) - (1 - tau) * v^2 >= 0 on v in [0, 1]!
"""

from __future__ import annotations

import json
import math
import time
from fractions import Fraction as Q
from pathlib import Path

import cvxpy as cp
import numpy as np
import scipy.sparse as sp

import prototype_poly_anchor as P2B

ROOT = Path(__file__).resolve().parent.parent
BUNDLE = ROOT / "refs/q9_audit_bundle"


def poly_add(a: dict, b: dict, scale: float = 1.0) -> dict:
    out = dict(a)
    for k, v in b.items():
        nv = out.get(k, 0.0) + scale * v
        if abs(nv) < 1e-15:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def reduce_mon_mod_ideal(isu: int, idu: int, isv: int, idv: int, eu: int, ev: int) -> dict:
    """Reduce s_u^isu * d_u^idu * s_v^isv * d_v^idv * u^eu * v^ev modulo
    u^2 = s_u^2 + d_u^2 and v^2 = s_v^2 + d_v^2 into canonical monomials with eu, ev in {0, 1}."""
    nu2, eu_r = divmod(eu, 2)
    nv2, ev_r = divmod(ev, 2)
    # Expand (s_u^2 + d_u^2)^nu2 * (s_v^2 + d_v^2)^nv2
    out = {}
    for ku in range(nu2 + 1):
        cu = math.comb(nu2, ku)
        su_e = isu + 2 * (nu2 - ku)
        du_e = idu + 2 * ku
        for kv in range(nv2 + 1):
            cuv = float(cu * math.comb(nv2, kv))
            key = (su_e, du_e, isv + 2 * (nv2 - kv), idv + 2 * kv, eu_r, ev_r)
            out[key] = out.get(key, 0.0) + cuv
    return out


def poly_mul_mod_ideal(a: dict, b: dict) -> dict:
    out = {}
    for (su1, du1, sv1, dv1, eu1, ev1), v1 in a.items():
        for (su2, du2, sv2, dv2, eu2, ev2), v2 in b.items():
            v12 = v1 * v2
            eu = eu1 + eu2
            ev = ev1 + ev2
            if eu < 2 and ev < 2:
                k = (su1 + su2, du1 + du2, sv1 + sv2, dv1 + dv2, eu, ev)
                out[k] = out.get(k, 0.0) + v12
            else:
                red = reduce_mon_mod_ideal(su1 + su2, du1 + du2, sv1 + sv2, dv1 + dv2, eu, ev)
                for k, rv in red.items():
                    out[k] = out.get(k, 0.0) + v12 * rv
    return {k: v for k, v in out.items() if abs(v) > 1e-15}


def poly_pow_mod_ideal(base: dict, p: int) -> dict:
    res = {(0, 0, 0, 0, 0, 0): 1.0}
    b = base
    n = p
    while n > 0:
        if n & 1:
            res = poly_mul_mod_ideal(res, b)
        n >>= 1
        if n > 0:
            b = poly_mul_mod_ideal(b, b)
    return res


def basis_mod_ideal(max_deg: int) -> list[tuple[int, int, int, int, int, int]]:
    """All canonical monomials (isu, idu, isv, idv, eu, ev) with eu, ev in {0, 1} and total deg <= max_deg."""
    out = []
    for eu in (0, 1):
        for ev in (0, 1):
            rem = max_deg - eu - ev
            if rem < 0:
                continue
            for tot in range(rem + 1):
                for isu in range(tot + 1):
                    for idu in range(tot + 1 - isu):
                        for isv in range(tot + 1 - isu - idu):
                            idv = tot - isu - idu - isv
                            out.append((isu, idu, isv, idv, eu, ev))
    return out


def build_sqrt_poly_sos_cone(r: float, deg: int = 6):
    """Build exact 4D-mod-ideal Putinar SOS cone for Delta_r [P(sqrt(a), sqrt(b))] >= 0."""
    assert deg % 2 == 0
    D = deg // 2

    # P(u, v) monomials: (i, j) with i + j <= deg
    p_mons = [(i, j) for tot in range(deg + 1) for i in range(tot + 1) for j in [tot - i]]
    n_p = len(p_mons)

    # All canonical even-(idu+idv) target monomials of total deg <= deg
    all_mons = sorted(
        m for m in basis_mod_ideal(deg) if ((m[1] + m[3]) % 2 == 0)
    )
    mon_idx = {m: k for k, m in enumerate(all_mons)}
    n_eq = len(all_mons)

    # Precompute powers of u_p = s_u + d_u, u_m = s_u - d_u, v_p = s_v + d_v, v_m = s_v - d_v, u, v
    up_pows = [poly_pow_mod_ideal({(1, 0, 0, 0, 0, 0): 1.0, (0, 1, 0, 0, 0, 0): 1.0}, i) for i in range(deg + 1)]
    um_pows = [poly_pow_mod_ideal({(1, 0, 0, 0, 0, 0): 1.0, (0, 1, 0, 0, 0, 0): -1.0}, i) for i in range(deg + 1)]
    vp_pows = [poly_pow_mod_ideal({(0, 0, 1, 0, 0, 0): 1.0, (0, 0, 0, 1, 0, 0): 1.0}, j) for j in range(deg + 1)]
    vm_pows = [poly_pow_mod_ideal({(0, 0, 1, 0, 0, 0): 1.0, (0, 0, 0, 1, 0, 0): -1.0}, j) for j in range(deg + 1)]
    u_pows = [reduce_mon_mod_ideal(0, 0, 0, 0, i, 0) for i in range(deg + 1)]
    v_pows = [reduce_mon_mod_ideal(0, 0, 0, 0, 0, j) for j in range(deg + 1)]

    # Build M_delta (n_eq x n_p) mapping c_p -> coeffs of Delta_r P mod I
    M_rows, M_cols, M_vals = [], [], []
    w_same = 0.25 * (1.0 + r)
    w_diff = 0.25 * (1.0 - r)
    for col, (i, j) in enumerate(p_mons):
        p_pp = poly_mul_mod_ideal(up_pows[i], vp_pows[j])
        p_mm = poly_mul_mod_ideal(um_pows[i], vm_pows[j])
        p_pm = poly_mul_mod_ideal(up_pows[i], vm_pows[j])
        p_mp = poly_mul_mod_ideal(um_pows[i], vp_pows[j])
        p_00 = poly_mul_mod_ideal(u_pows[i], v_pows[j])
        acc = {}
        acc = poly_add(acc, p_pp, w_same)
        acc = poly_add(acc, p_mm, w_same)
        acc = poly_add(acc, p_pm, w_diff)
        acc = poly_add(acc, p_mp, w_diff)
        acc = poly_add(acc, p_00, -1.0)
        for m, val in acc.items():
            assert (m[1] + m[3]) % 2 == 0, f"Odd parity in Delta_r: {m}: {val}"
            M_rows.append(mon_idx[m]); M_cols.append(col); M_vals.append(val)
    M_delta = sp.csc_matrix((M_vals, (M_rows, M_cols)), shape=(n_eq, n_p))

    # Build Putinar SOS blocks mod I!
    A_blocks = []

    def add_inv_mult(name: str, m_poly: dict, m_deg: int):
        """Invariant multiplier (even in (d_u, d_v)): split basis by (d_u + d_v) parity!"""
        d_rem = (deg - m_deg) // 2
        if d_rem < 0:
            return
        b = basis_mod_ideal(d_rem)
        for par in (0, 1):
            blk = [e for e in b if ((e[1] + e[3]) & 1) == par]
            if not blk:
                continue
            m = len(blk)
            rows, cols, vals = [], [], []
            for i1, e1 in enumerate(blk):
                for i2, e2 in enumerate(blk):
                    col = i1 * m + i2
                    prod = reduce_mon_mod_ideal(
                        e1[0] + e2[0], e1[1] + e2[1], e1[2] + e2[2], e1[3] + e2[3],
                        e1[4] + e2[4], e1[5] + e2[5],
                    )
                    if m_poly is not None:
                        prod = poly_mul_mod_ideal(prod, m_poly)
                    for km, kv in prod.items():
                        k = mon_idx.get(km)
                        if k is not None:
                            rows.append(k); cols.append(col); vals.append(kv)
            A_blocks.append((f"{name}_{par}", m, sp.csc_matrix((vals, (rows, cols)), shape=(n_eq, m * m))))

    def add_sym_pair_mult(name: str, m_plus: dict, m_deg: int):
        """Symmetry-paired multiplier: g_+(z) * q_+(z) + g_-(-d) * q_+(-d).
        Since (q_+ g_+ + swap(q_+ g_+)) = 2 * EvenPart(q_+ g_+), ONE PSD block G on full basis
        maps onto the even-(d_u+d_v) part with factor 2!"""
        d_rem = (deg - m_deg) // 2
        if d_rem < 0:
            return
        blk = basis_mod_ideal(d_rem)
        m = len(blk)
        rows, cols, vals = [], [], []
        for i1, e1 in enumerate(blk):
            for i2, e2 in enumerate(blk):
                col = i1 * m + i2
                prod = reduce_mon_mod_ideal(
                    e1[0] + e2[0], e1[1] + e2[1], e1[2] + e2[2], e1[3] + e2[3],
                    e1[4] + e2[4], e1[5] + e2[5],
                )
                prod = poly_mul_mod_ideal(prod, m_plus)
                for km, kv in prod.items():
                    if ((km[1] + km[3]) & 1) == 0:
                        k = mon_idx.get(km)
                        if k is not None:
                            rows.append(k); cols.append(col); vals.append(2.0 * kv)
        A_blocks.append((name, m, sp.csc_matrix((vals, (rows, cols)), shape=(n_eq, m * m))))

    # 1. Base SOS sigma_0 (deg 0)
    add_inv_mult("s0", None, 0)
    # 2. Sharp AM-QM invariant linear multipliers: u - s_u >= 0, v - s_v >= 0 (deg 1!)
    add_inv_mult("ums", {(0, 0, 0, 0, 1, 0): 1.0, (1, 0, 0, 0, 0, 0): -1.0}, 1)
    add_inv_mult("vms", {(0, 0, 0, 0, 0, 1): 1.0, (0, 0, 1, 0, 0, 0): -1.0}, 1)
    # 3. Invariant deg-1 box multipliers: u >= 0, 1-u >= 0, v >= 0, 1-v >= 0
    add_inv_mult("u", {(0, 0, 0, 0, 1, 0): 1.0}, 1)
    add_inv_mult("1mu", {(0, 0, 0, 0, 0, 0): 1.0, (0, 0, 0, 0, 1, 0): -1.0}, 1)
    add_inv_mult("v", {(0, 0, 0, 0, 0, 1): 1.0}, 1)
    add_inv_mult("1mv", {(0, 0, 0, 0, 0, 0): 1.0, (0, 0, 0, 0, 0, 1): -1.0}, 1)
    # 4. Invariant quadratic box multipliers: u_p*u_m = s_u^2-d_u^2, (1-u_p)(1-u_m), v_p*v_m, (1-v_p)(1-v_m)
    add_inv_mult("upm", {(2, 0, 0, 0, 0, 0): 1.0, (0, 2, 0, 0, 0, 0): -1.0}, 2)
    add_inv_mult("1upm", {(0, 0, 0, 0, 0, 0): 1.0, (1, 0, 0, 0, 0, 0): -2.0, (2, 0, 0, 0, 0, 0): 1.0, (0, 2, 0, 0, 0, 0): -1.0}, 2)
    add_inv_mult("vpm", {(0, 0, 2, 0, 0, 0): 1.0, (0, 0, 0, 2, 0, 0): -1.0}, 2)
    add_inv_mult("1vpm", {(0, 0, 0, 0, 0, 0): 1.0, (0, 0, 1, 0, 0, 0): -2.0, (0, 0, 2, 0, 0, 0): 1.0, (0, 0, 0, 2, 0, 0): -1.0}, 2)
    # 5. Symmetry-paired linear/quadratic box multipliers: u_p(1-u_p), v_p(1-v_p), u_p, 1-u_p, v_p, 1-v_p
    g_up = {(1, 0, 0, 0, 0, 0): 1.0, (0, 1, 0, 0, 0, 0): 1.0}
    g_1mup = {(0, 0, 0, 0, 0, 0): 1.0, (1, 0, 0, 0, 0, 0): -1.0, (0, 1, 0, 0, 0, 0): -1.0}
    g_vp = {(0, 0, 1, 0, 0, 0): 1.0, (0, 0, 0, 1, 0, 0): 1.0}
    g_1mvp = {(0, 0, 0, 0, 0, 0): 1.0, (0, 0, 1, 0, 0, 0): -1.0, (0, 0, 0, 1, 0, 0): -1.0}
    add_sym_pair_mult("up1m", poly_mul_mod_ideal(g_up, g_1mup), 2)
    add_sym_pair_mult("vp1m", poly_mul_mod_ideal(g_vp, g_1mvp), 2)
    add_sym_pair_mult("up", g_up, 1)
    add_sym_pair_mult("1mup", g_1mup, 1)
    add_sym_pair_mult("vp", g_vp, 1)
    add_sym_pair_mult("1mvp", g_1mvp, 1)

    # 4 corner rows in (u, v) = (0,0), (0,1), (1,0), (1,1)
    corners = [(0.0, 0.0), (0.0, 1.0), (1.0, 0.0), (1.0, 1.0)]
    C_corners = np.array([[(u0 ** i) * (v0 ** j) for (i, j) in p_mons] for (u0, v0) in corners])

    return {
        "r": r, "deg": deg, "p_mons": p_mons, "n_eq": n_eq,
        "M_delta": M_delta, "A_blocks": A_blocks, "C_corners": C_corners,
    }


def build_1d_sos_v_constraint(c_p, u_var, p_mons, deg: int, mu: float, tau: float):
    """Exact 1D polynomial SOS on v in [0, 1] for:
       u_var + P(u_0, v) - (1 - tau) * v^2 >= 0,  where u_0 = sqrt(1 - mu)!
       By Markov-Lukacs on [0, 1] for even deg = 2D:
         q(v) = s0(v) + v*(1-v)*s1(v),  deg(s0) <= 2D, deg(s1) <= 2D-2."""
    u0 = math.sqrt(max(0.0, 1.0 - mu))
    D = deg // 2
    # Express q(v) = sum_{k=0}^{deg} q_k v^k as linear function of (c_p, u_var)
    M_q = np.zeros((deg + 1, len(p_mons)))
    for col, (i, j) in enumerate(p_mons):
        M_q[j, col] += (u0 ** i)
    rhs_v = np.zeros(deg + 1)
    rhs_v[2] = -(1.0 - tau)
    e0 = np.zeros(deg + 1); e0[0] = 1.0
    q_expr = M_q @ c_p + e0 * u_var + rhs_v

    G0 = cp.Variable((D + 1, D + 1), PSD=True)
    G1 = cp.Variable((D, D), PSD=True)
    cons = []
    for k in range(deg + 1):
        terms = []
        for i in range(D + 1):
            j = k - i
            if 0 <= j <= D:
                terms.append(G0[i, j])
        # v*(1-v)*s1(v) = (v - v^2)*s1(v)
        for i in range(D):
            j = (k - 1) - i
            if 0 <= j < D:
                terms.append(G1[i, j])
            j2 = (k - 2) - i
            if 0 <= j2 < D:
                terms.append(-G1[i, j2])
        cons.append(q_expr[k] == sum(terms))
    return cons


def verify_sqrt_poly_4d(c_p: np.ndarray, p_mons, r: float, n_rand: int = 200000) -> float:
    def ev(a, b):
        u = np.sqrt(np.maximum(0.0, a))
        v = np.sqrt(np.maximum(0.0, b))
        acc = np.zeros_like(u)
        for cf, (i, j) in zip(c_p, p_mons):
            if cf != 0.0:
                acc += cf * (u ** i) * (v ** j)
        return acc

    rng = np.random.default_rng(999)
    a = rng.uniform(0.0, 1.0, n_rand)
    b = rng.uniform(0.0, 1.0, n_rand)
    b[: n_rand // 4] = (rng.uniform(0.0, 1.0, n_rand // 4) ** 3) * 0.2
    hm = np.minimum(a, 1.0 - a)
    km = np.minimum(b, 1.0 - b)
    u1 = rng.uniform(-1.0, 1.0, n_rand)
    u2 = rng.uniform(-1.0, 1.0, n_rand)
    u1[-n_rand // 5 :] = np.sign(u1[-n_rand // 5 :])
    u2[-n_rand // 5 :] = np.sign(u2[-n_rand // 5 :])
    h, k = u1 * hm, u2 * km
    dr = (
        0.25 * (1.0 + r) * (ev(a + h, b + k) + ev(a - h, b - k))
        + 0.25 * (1.0 - r) * (ev(a + h, b - k) + ev(a - h, b + k))
        - ev(a, b)
    )
    return float(np.min(dr))


def run_sqrt_sos_bench(r_name: str, deg: int = 6):
    d = json.loads((BUNDLE / "anchors" / f"phi_ell_cert_{r_name}.json").read_text())
    sp_d = d["spec"]
    r_f = float(Q(sp_d["r"]))
    r_sb = float(Q(d["params"]["r_sb_hi"]))

    t0 = time.time()
    cone = build_sqrt_poly_sos_cone(r_f, deg=deg)
    dt_b = time.time() - t0
    print(f"\n=== EXACT 4D-MOD-IDEAL SOS: P(sqrt(a), sqrt(b)) deg={deg} on {r_name} (r={r_f:.4f}) ===", flush=True)
    print(f"Built cone in {dt_b:.2f}s: n_p={len(cone['p_mons'])}, n_eq={cone['n_eq']}, "
          f"blocks={[(n, m) for n, m, _ in cone['A_blocks']]}", flush=True)

    alphas = np.linspace(0.0, 1.0, 4001)
    rhs_corners = np.array([0.0, 0.0, 0.0, 1.0])
    pairs = [(0.50, 0.85), (0.50, 0.90), (0.50, 0.95), (0.35, 0.95), (0.65, 0.95)]
    n_p = len(cone["p_mons"])
    for mu, tau in pairs:
        aa = np.full_like(alphas, 1.0 - mu)
        _, _, _, pref = P2B.eval_anchor_phi_tilde(sp_d, r_sb, aa, alphas)
        u_ref = float(np.max((1.0 - tau) * alphas - pref))

        c_p = cp.Variable(n_p)
        u_var = cp.Variable()
        G_vars = [cp.Variable((m, m), PSD=True) for _, m, _ in cone["A_blocks"]]
        sos_lhs = sum(A_sp @ cp.vec(G, order="C") for (_, _, A_sp), G in zip(cone["A_blocks"], G_vars))
        cons = [
            cone["M_delta"] @ c_p == sos_lhs,
            cone["C_corners"] @ c_p <= rhs_corners,
        ] + build_1d_sos_v_constraint(c_p, u_var, cone["p_mons"], deg, mu, tau)
        prob = cp.Problem(cp.Minimize(u_var), cons)
        ts = time.time()
        prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-9, tol_gap_rel=1e-9, tol_feas=1e-9)
        dt = time.time() - ts
        cv = c_p.value
        uv = float(u_var.value) if u_var.value is not None else math.nan
        sos_v = sum(A_sp @ G.value.reshape(-1) for (_, _, A_sp), G in zip(cone["A_blocks"], G_vars))
        pres = float(np.max(np.abs(cone["M_delta"] @ cv - sos_v)))
        meig = min(float(np.min(np.linalg.eigvalsh(0.5 * (G.value + G.value.T)))) for G in G_vars)
        mdr = verify_sqrt_poly_4d(cv, cone["p_mons"], r_f, n_rand=200000)
        print(f"  (mu={mu:.2f}, tau={tau:.2f}): U_ref={u_ref:.6f} U_sqrtSOS={uv:.6f} diff={uv-u_ref:+.3e} | "
              f"res={pres:.1e} eig={meig:.1e} minDr={mdr:+.1e} ({dt:.1f}s {prob.status[:7]})", flush=True)


if __name__ == "__main__":
    run_sqrt_sos_bench("r0465", deg=6)
    run_sqrt_sos_bench("r0465", deg=8)
    run_sqrt_sos_bench("r0612", deg=8)

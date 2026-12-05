# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Track B2 Breakthrough Test: Asymmetric Linear-Denominator Rational Subsolution
    P(a, b) = N(x, y) / D(x, y),   D(x, y) = delta + alpha*(1+x) + beta*(1-y) > 0 on [-1, 1]^2!

Key mathematical magic:
  - Because deg(D) = 1, clearing the 5 positive denominators in Delta_r(N / D) >= 0 produces
    a SINGLE polynomial Num(Delta_r(N/D)) of total degree ONLY deg(N) + 4!
      * deg(N) = 4, deg(D) = 1  ==>  deg-8 4D SOS (SAME tiny 12-block cone, 0.07s exact Q verify!)
      * deg(N) = 6, deg(D) = 1  ==>  deg-10 4D SOS!
  - Num(Delta_r(N/D)) is STILL linear in N, even in (H, K), and vanishes identically at H = K = 0!
  - The linear denominator D puts a tunable pole right outside the corner (a=0, b=1) (or edge a=0),
    capturing the non-analytic corner singularity a - C*a^{2/(1+r)} of Lambda_{-r}!
  - And the 4 symmetric copies P(a,b), P(b,a), P(1-a,1-b)+s, P(1-b,1-a)+s cover ALL 4 corners for free!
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

import anchor4d_sos_variants as VAR
import prototype_poly_anchor as P2B

ROOT = Path(__file__).resolve().parent.parent
BUNDLE = ROOT / "refs/q9_audit_bundle"


def build_rational_linD_cone(r: float, deg_N: int, delta: float, alpha: float, beta: float, use_cross: bool = False):
    """Build 4D SOS cone of total degree deg_tot = deg_N + 4 for P(x, y) = N(x, y) / D(x, y)
    with D(x, y) = delta + alpha*(1+x) + beta*(1-y)."""
    deg_tot = deg_N + 4
    assert deg_tot % 2 == 0
    D_half = deg_tot // 2

    # Monomials of N(x, y) of total degree <= deg_N
    n_mons = [(i, j) for tot in range(deg_N + 1) for i in range(tot + 1) for j in [tot - i]]

    # Linear forms in (x, y, H, K)
    x_pp = VAR.lin4(0, 1, 0, 1, 0)
    x_mm = VAR.lin4(0, 1, 0, -1, 0)
    y_pp = VAR.lin4(0, 0, 1, 0, 1)
    y_mm = VAR.lin4(0, 0, 1, 0, -1)
    x_0 = VAR.lin4(0, 1, 0, 0, 0)
    y_0 = VAR.lin4(0, 0, 1, 0, 0)

    # D(x, y) = (delta + alpha + beta) + alpha*x - beta*y
    c0 = delta + alpha + beta
    D1 = VAR.lin4(c0, alpha, -beta, alpha, -beta)     # D(x+H, y+K)
    D2 = VAR.lin4(c0, alpha, -beta, -alpha, beta)     # D(x-H, y-K)
    D3 = VAR.lin4(c0, alpha, -beta, alpha, beta)      # D(x+H, y-K)
    D4 = VAR.lin4(c0, alpha, -beta, -alpha, -beta)    # D(x-H, y+K)
    D0 = VAR.lin4(c0, alpha, -beta, 0, 0)             # D(x, y)

    # 4-factor products
    P2340 = P2B.poly_mul_dict(P2B.poly_mul_dict(D2, D3), P2B.poly_mul_dict(D4, D0))
    P1340 = P2B.poly_mul_dict(P2B.poly_mul_dict(D1, D3), P2B.poly_mul_dict(D4, D0))
    P1240 = P2B.poly_mul_dict(P2B.poly_mul_dict(D1, D2), P2B.poly_mul_dict(D4, D0))
    P1230 = P2B.poly_mul_dict(P2B.poly_mul_dict(D1, D2), P2B.poly_mul_dict(D3, D0))
    P1234 = P2B.poly_mul_dict(P2B.poly_mul_dict(D1, D2), P2B.poly_mul_dict(D3, D4))

    xpp_p = [P2B.poly_pow_dict(x_pp, i) for i in range(deg_N + 1)]
    xmm_p = [P2B.poly_pow_dict(x_mm, i) for i in range(deg_N + 1)]
    ypp_p = [P2B.poly_pow_dict(y_pp, j) for j in range(deg_N + 1)]
    ymm_p = [P2B.poly_pow_dict(y_mm, j) for j in range(deg_N + 1)]
    x0_p = [P2B.poly_pow_dict(x_0, i) for i in range(deg_N + 1)]
    y0_p = [P2B.poly_pow_dict(y_0, j) for j in range(deg_N + 1)]

    w1 = (1.0 + r) / 4.0
    w0 = (1.0 - r) / 4.0

    # All 4D monomials of total deg <= deg_tot with iH+iK >= 2 and even
    all_mons = sorted([
        (ix, iy, iH, iK)
        for ix in range(deg_tot + 1)
        for iy in range(deg_tot + 1 - ix)
        for iH in range(deg_tot + 1 - ix - iy)
        for iK in range(deg_tot + 1 - ix - iy - iH)
        if ((iH + iK) % 2 == 0) and (iH + iK >= 2)
    ])
    mon_idx = {m: k for k, m in enumerate(all_mons)}
    n_eq = len(all_mons)

    M_num = np.zeros((n_eq, len(n_mons)), dtype=np.float64)
    corners_xy = [(-1.0, -1.0), (-1.0, 1.0), (1.0, -1.0), (1.0, 1.0)]
    C_corners = np.zeros((4, len(n_mons)), dtype=np.float64)
    rhs_corners = np.array([
        0.0,
        0.0,
        0.0,
        1.0 * (c0 + alpha * 1.0 - beta * 1.0),  # 1 * D(1, 1)
    ])

    for col, (i, j) in enumerate(n_mons):
        t = {}
        t = P2B.poly_add_dict(t, P2B.poly_mul_dict(P2B.poly_mul_dict(xpp_p[i], ypp_p[j]), P2340), w1)
        t = P2B.poly_add_dict(t, P2B.poly_mul_dict(P2B.poly_mul_dict(xmm_p[i], ymm_p[j]), P1340), w1)
        t = P2B.poly_add_dict(t, P2B.poly_mul_dict(P2B.poly_mul_dict(xpp_p[i], ymm_p[j]), P1240), w0)
        t = P2B.poly_add_dict(t, P2B.poly_mul_dict(P2B.poly_mul_dict(xmm_p[i], ypp_p[j]), P1230), w0)
        t = P2B.poly_add_dict(t, P2B.poly_mul_dict(P2B.poly_mul_dict(x0_p[i], y0_p[j]), P1234), -1.0)
        for e, v in t.items():
            if abs(v) < 1e-12:
                continue
            assert ((e[2] + e[3]) % 2 == 0) and (e[2] + e[3] >= 2), f"Unexpected monomial {e}: {v}"
            M_num[mon_idx[e], col] = v
        for ci, (cx, cy) in enumerate(corners_xy):
            C_corners[ci, col] = (cx ** i) * (cy ** j)

    # Reuse the EXACT same 4D SOS blocks of degree deg_tot!
    base_cone = VAR.build_asym_poly_sos_cone(r, deg=deg_tot, symmetric_swap=False, use_cross=use_cross)
    return {
        "r": r, "deg_N": deg_N, "deg_tot": deg_tot,
        "delta": delta, "alpha": alpha, "beta": beta, "c0": c0,
        "n_mons": n_mons, "M_num": M_num, "C_corners": C_corners, "rhs_corners": rhs_corners,
        "A_blocks": base_cone["A_blocks"], "n_eq": n_eq,
    }


def eval_D(cone: dict, a: np.ndarray, b: np.ndarray) -> np.ndarray:
    x = 2.0 * a - 1.0
    y = 2.0 * b - 1.0
    return cone["c0"] + cone["alpha"] * x - cone["beta"] * y


def test_rational_envelope_and_legendre(r_name: str, deg_N: int, pole_configs: list[tuple[str, float, float, float]]):
    d = json.loads((BUNDLE / "anchors" / f"phi_ell_cert_{r_name}.json").read_text())
    sp_d = d["spec"]
    r_f = float(Q(sp_d["r"]))
    r_sb = float(Q(d["params"]["r_sb_hi"]))

    test_pts = [
        (0.50, 0.50), (0.50, 0.70), (0.50, 0.90),
        (0.30, 0.70), (0.20, 0.80), (0.20, 0.90),
        (0.10, 0.90), (0.10, 0.95), (0.05, 0.97), (0.02, 0.98),
    ]
    prefs = [float(P2B.eval_anchor_phi_tilde(sp_d, r_sb, np.array([a0]), np.array([b0]))[3][0]) for a0, b0 in test_pts]

    print(f"\n{'='*95}")
    print(f"RATIONAL N(x,y)/D(x,y) [deg_N={deg_N}, deg_D=1 => deg-{deg_N+4} 4D SOS!] on {r_name} (r={r_f:.4f})")
    print(f"{'='*95}")

    best_vals = [-math.inf] * len(test_pts)
    best_lbl = [""] * len(test_pts)

    for lbl, delta, alpha, beta in pole_configs:
        t0 = time.time()
        cone = build_rational_linD_cone(r_f, deg_N, delta, alpha, beta, use_cross=False)
        n_p = len(cone["n_mons"])
        c_n = cp.Variable(n_p)
        G_vars = [cp.Variable((m, m), PSD=True) for _, m, _ in cone["A_blocks"]]
        sos_lhs = sum(A_sp @ cp.vec(G, order="C") for (_, _, A_sp), G in zip(cone["A_blocks"], G_vars))
        cons = [
            cone["M_num"] @ c_n == sos_lhs,
            cone["C_corners"] @ c_n <= cone["rhs_corners"],
        ]
        w_param = cp.Parameter(n_p)
        prob = cp.Problem(cp.Maximize(w_param @ c_n), cons)
        row_diffs = []
        for idx_pt, (a0, b0) in enumerate(test_pts):
            x0, y0 = 2.0 * a0 - 1.0, 2.0 * b0 - 1.0
            d0 = cone["c0"] + alpha * x0 - beta * y0
            row = np.array([(x0 ** i) * (y0 ** j) / d0 for i, j in cone["n_mons"]])
            w_param.value = row
            prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-9, tol_gap_rel=1e-9, tol_feas=1e-9)
            val = float(row @ c_n.value) if c_n.value is not None else -math.inf
            if val > best_vals[idx_pt]:
                best_vals[idx_pt] = val
                best_lbl[idx_pt] = lbl
            row_diffs.append(val - prefs[idx_pt])
        dt = time.time() - t0
        print(f"  Pole {lbl:<18} (tot {dt:5.1f}s): diffs = " + " ".join(f"{x:+.2e}" for x in row_diffs), flush=True)

    print(f"\n  >>> BEST OVER {len(pole_configs)} POLES vs Phi_ref (deg_N={deg_N}, deg_tot={deg_N+4}):")
    print(f"  {'(a, b)':<12} {'Phi_ref':>10} {'Rat_Env':>10} {'Rat-ref':>10} {'best_pole':<18}")
    for (a0, b0), pr, bv, bl in zip(test_pts, prefs, best_vals, best_lbl):
        print(f"  ({a0:4.2f},{b0:4.2f}) {pr:10.6f} {bv:10.6f} {bv - pr:+10.2e} {bl:<18}", flush=True)


def main():
    poles = [
        ("d=0.30 (1,1)",     0.30, 1.0, 1.0),
        ("d=0.10 (1,1)",     0.10, 1.0, 1.0),
        ("d=0.04 (1,1)",     0.04, 1.0, 1.0),
        ("d=0.06 (2,1)",     0.06, 2.0, 1.0),
        ("d=0.06 (1,2)",     0.06, 1.0, 2.0),
        ("d=0.08 edge_a",    0.08, 1.0, 0.0),
    ]
    # Test deg_N=4 (deg-8 4D SOS!) on r0723 and r0465!
    test_rational_envelope_and_legendre("r0723", deg_N=4, pole_configs=poles)
    test_rational_envelope_and_legendre("r0465", deg_N=4, pole_configs=poles[:4])
    # Test deg_N=6 (deg-10 4D SOS!) on r0723 with the strongest poles!
    test_rational_envelope_and_legendre("r0723", deg_N=6, pole_configs=[
        ("d=0.10 (1,1)", 0.10, 1.0, 1.0),
        ("d=0.04 (1,1)", 0.04, 1.0, 1.0),
    ])


if __name__ == "__main__":
    main()

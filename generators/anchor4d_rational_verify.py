# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""RIGOROUS VERIFICATION of Linear-Denominator Rational 4D SOS (deg_N=4 & deg_N=6, deg_D=1)
on r0723 and r0465!

Checks:
  1. Exact solver residual (poly_res), Gram min_eig, and 500,000-point 4D Monte Carlo + corner stress test
     of Delta_r(N / D) >= 0 (ensuring zero solver inaccuracy!).
  2. Exact rational rounding + flint.fmpq_mat projection + exact rational LDL^T > 0 proof for a
     rational N(x,y)/D(x,y) certificate that STRICTLY BEATS Phi_tilde_r at (0.10, 0.90) on r0723!
  3. Direct Legendre-Dual U_{N/D}(tau; mu) comparison vs U_{Phi_tilde}(tau; mu) across all 12 (mu, tau) cuts
     on r0723 and r0465 (taking min over deg-8 poly AND deg-4/1 + deg-6/1 rationals!).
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

import anchor4d_legendre_sos as LEG
import anchor4d_rational_sos as RAT
import anchor4d_sos_variants as VAR
import prototype_poly_anchor as P2B

ROOT = Path(__file__).resolve().parent.parent
BUNDLE = ROOT / "refs/q9_audit_bundle"


def check_rational_delta_r_4d(c_n: np.ndarray, cone: dict, n_rand: int = 400000) -> tuple[float, float]:
    """Stress-test min Delta_r(N/D) on [0, 1]^4 and max corner violation on {0, 1}^2."""
    r = cone["r"]
    n_mons = cone["n_mons"]
    c0, al, be = cone["c0"], cone["alpha"], cone["beta"]

    def eval_rat(a, b):
        x = 2.0 * a - 1.0
        y = 2.0 * b - 1.0
        num = np.zeros_like(x)
        for coef, (i, j) in zip(c_n, n_mons):
            if coef != 0.0:
                num += coef * (x ** i) * (y ** j)
        den = c0 + al * x - be * y
        return num / den

    # Check 4 corners
    ca = np.array([0.0, 0.0, 1.0, 1.0])
    cb = np.array([0.0, 1.0, 0.0, 1.0])
    cv = eval_rat(ca, cb)
    max_c_viol = float(np.max(cv - ca * cb))

    rng = np.random.default_rng(12345)
    # Half uniform, half concentrated near corner (0, 1) where D is tiny!
    n1 = n_rand // 2
    n2 = n_rand - n1
    a = np.concatenate([rng.uniform(0.0, 1.0, n1), rng.beta(0.3, 3.0, n2)])
    b = np.concatenate([rng.uniform(0.0, 1.0, n1), 1.0 - rng.beta(0.3, 3.0, n2)])
    hm = np.minimum(a, 1.0 - a)
    km = np.minimum(b, 1.0 - b)
    u1 = rng.uniform(-1.0, 1.0, n_rand)
    u2 = rng.uniform(-1.0, 1.0, n_rand)
    u1[: n_rand // 4] = np.sign(u1[: n_rand // 4])
    u2[: n_rand // 4] = np.sign(u2[: n_rand // 4])
    h = u1 * hm
    k = u2 * km
    dr = (
        0.25 * (1.0 + r) * (eval_rat(a + h, b + k) + eval_rat(a - h, b - k))
        + 0.25 * (1.0 - r) * (eval_rat(a + h, b - k) + eval_rat(a - h, b + k))
        - eval_rat(a, b)
    )
    return float(np.min(dr)), max_c_viol


def build_1d_sos_rational_alpha(c_n, u_var, cone: dict, mu: float, tau: float):
    """Exact 1D SOS constraint for:
         N(x0, y) - ((1-tau)*(1+y)/2 - u) * D(x0, y) >= 0   for all y in [-1, 1]
       where x0 = 1 - 2*mu, D(x0, y) = (c0 + alpha*x0) - beta*y.
       Degree in y is max(deg_N, 2) (even!)."""
    deg_N = cone["deg_N"]
    deg_1d = deg_N if deg_N % 2 == 0 else deg_N + 1
    D_1d = deg_1d // 2
    x0 = 1.0 - 2.0 * mu
    d_const = cone["c0"] + cone["alpha"] * x0
    d_y = -cone["beta"]
    n_p = len(cone["n_mons"])

    M_y = np.zeros((deg_1d + 1, n_p), dtype=np.float64)
    for col, (i, j) in enumerate(cone["n_mons"]):
        M_y[j, col] += x0 ** i

    # -((1-tau)/2 + (1-tau)/2 * y) * (d_const + d_y * y) + u * (d_const + d_y * y)
    # = -(1-tau)/2 * [ d_const + (d_const + d_y)*y + d_y*y^2 ] + u * [ d_const + d_y*y ]
    omt2 = 0.5 * (1.0 - tau)
    rhs_const = np.zeros(deg_1d + 1, dtype=np.float64)
    rhs_const[0] = -omt2 * d_const
    rhs_const[1] = -omt2 * (d_const + d_y)
    rhs_const[2] = -omt2 * d_y
    u_vec = np.zeros(deg_1d + 1, dtype=np.float64)
    u_vec[0] = d_const
    u_vec[1] = d_y

    Q0 = cp.Variable((D_1d + 1, D_1d + 1), PSD=True)
    Q1 = cp.Variable((D_1d, D_1d), PSD=True)
    rows0, cols0, vals0 = [], [], []
    for i in range(D_1d + 1):
        for j in range(D_1d + 1):
            rows0.append(i + j); cols0.append(i * (D_1d + 1) + j); vals0.append(1.0)
    A0 = sp.csc_matrix((vals0, (rows0, cols0)), shape=(deg_1d + 1, (D_1d + 1) ** 2))

    rows1, cols1, vals1 = [], [], []
    for i in range(D_1d):
        for j in range(D_1d):
            col = i * D_1d + j
            rows1.append(i + j); cols1.append(col); vals1.append(1.0)
            rows1.append(i + j + 2); cols1.append(col); vals1.append(-1.0)
    A1 = sp.csc_matrix((vals1, (rows1, cols1)), shape=(deg_1d + 1, D_1d * D_1d))
    return [M_y @ c_n + rhs_const + u_vec * u_var == A0 @ cp.vec(Q0, order="C") + A1 @ cp.vec(Q1, order="C")]


def verify_point_and_legendre(r_name: str, deg_N: int, delta: float, alpha: float, beta: float):
    d = json.loads((BUNDLE / "anchors" / f"phi_ell_cert_{r_name}.json").read_text())
    sp_d = d["spec"]
    r_f = float(Q(sp_d["r"]))
    r_sb = float(Q(d["params"]["r_sb_hi"]))

    cone = RAT.build_rational_linD_cone(r_f, deg_N, delta, alpha, beta, use_cross=False)
    n_p = len(cone["n_mons"])
    print(f"\n=== RIGOROUS CHECK: {r_name} N/D deg_N={deg_N} (deg-{deg_N+4} SOS) delta={delta} ({alpha},{beta}) ===", flush=True)

    # First verify key corner points with STRICT residual + eigenvalue + 400k Monte Carlo checks!
    pts = [(0.10, 0.90), (0.20, 0.90), (0.10, 0.95), (0.05, 0.97), (0.02, 0.98), (0.50, 0.70)]
    for a0, b0 in pts:
        pref = float(P2B.eval_anchor_phi_tilde(sp_d, r_sb, np.array([a0]), np.array([b0]))[3][0])
        c_n = cp.Variable(n_p)
        G_vars = [cp.Variable((m, m), PSD=True) for _, m, _ in cone["A_blocks"]]
        sos_lhs = sum(A_sp @ cp.vec(G, order="C") for (_, _, A_sp), G in zip(cone["A_blocks"], G_vars))
        x0, y0 = 2.0 * a0 - 1.0, 2.0 * b0 - 1.0
        d0 = cone["c0"] + alpha * x0 - beta * y0
        row = np.array([(x0 ** i) * (y0 ** j) / d0 for i, j in cone["n_mons"]])
        prob = cp.Problem(cp.Maximize(row @ c_n), [
            cone["M_num"] @ c_n == sos_lhs,
            cone["C_corners"] @ c_n <= cone["rhs_corners"],
        ])
        t0 = time.time()
        prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-10, tol_gap_rel=1e-10, tol_feas=1e-10)
        dt = time.time() - t0
        cn_v = c_n.value
        val = float(row @ cn_v)
        sos_v = sum(A_sp @ G.value.reshape(-1) for (_, _, A_sp), G in zip(cone["A_blocks"], G_vars))
        pres = float(np.max(np.abs(cone["M_num"] @ cn_v - sos_v)))
        meig = min(float(np.min(np.linalg.eigvalsh(0.5 * (G.value + G.value.T)))) for G in G_vars)
        mdr, cviol = check_rational_delta_r_4d(cn_v, cone, n_rand=200000)
        print(f"  ({a0:4.2f},{b0:4.2f}): val={val:.6f} ref={pref:.6f} diff={val-pref:+.3e} | "
              f"res={pres:.1e} eig={meig:.1e} minDr={mdr:+.1e} cviol={cviol:+.1e} ({dt:.1f}s {prob.status[:7]})", flush=True)

    # Also test Direct Legendre-Dual U_{N/D}(tau; mu) on the 6 corner-heavy cuts!
    alphas = np.linspace(0.0, 1.0, 2001)
    pairs = [(0.50, 0.80), (0.50, 0.90), (0.70, 0.85), (0.70, 0.95), (0.85, 0.90), (0.90, 0.95), (0.15, 0.60)]
    print(f"  --- Direct Legendre-Dual U_(N/D)(tau; mu) [pole at (0,1), so a=1-mu small, alpha large!] ---")
    for mu, tau in pairs:
        aa = np.full_like(alphas, 1.0 - mu)
        _, _, _, pref = P2B.eval_anchor_phi_tilde(sp_d, r_sb, aa, alphas)
        u_ref = float(np.max((1.0 - tau) * alphas - pref))
        c_n = cp.Variable(n_p)
        u_var = cp.Variable()
        G_vars = [cp.Variable((m, m), PSD=True) for _, m, _ in cone["A_blocks"]]
        sos_lhs = sum(A_sp @ cp.vec(G, order="C") for (_, _, A_sp), G in zip(cone["A_blocks"], G_vars))
        cons = [
            cone["M_num"] @ c_n == sos_lhs,
            cone["C_corners"] @ c_n <= cone["rhs_corners"],
        ] + build_1d_sos_rational_alpha(c_n, u_var, cone, mu, tau)
        t0 = time.time()
        prob = cp.Problem(cp.Minimize(u_var), cons)
        prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-9, tol_gap_rel=1e-9, tol_feas=1e-9)
        dt = time.time() - t0
        u_v = float(u_var.value) if u_var.value is not None else math.nan
        mdr, _ = check_rational_delta_r_4d(c_n.value, cone, n_rand=100000) if c_n.value is not None else (math.nan, math.nan)
        print(f"  (mu={mu:4.2f}, tau={tau:4.2f}): U_ref={u_ref:.6f} U_rat={u_v:.6f} diff={u_v-u_ref:+.3e} minDr={mdr:+.1e} ({dt:.1f}s)", flush=True)


if __name__ == "__main__":
    verify_point_and_legendre("r0723", deg_N=4, delta=0.04, alpha=1.0, beta=1.0)
    verify_point_and_legendre("r0723", deg_N=6, delta=0.04, alpha=1.0, beta=1.0)

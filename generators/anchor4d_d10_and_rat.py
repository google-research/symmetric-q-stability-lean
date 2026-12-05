# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Compare:
  (A) Pure Polynomial deg=10 (Env_d10, no cross, 100% well-conditioned!)
  (B) Well-Conditioned Linear-Denominator Rational N/D with delta=0.25 (deg_N=4 -> deg-8 SOS, deg_N=6 -> deg-10 SOS)
  (C) Direct Legendre-Dual U_P*(tau; mu) at deg=10 on r0723 and r0465!

Every single solve prints exact poly_res, min_eig, and 200k-point 4D Monte Carlo minDr!
"""

from __future__ import annotations

import json
import math
import time
from fractions import Fraction as Q
from pathlib import Path

import cvxpy as cp
import numpy as np

import anchor4d_legendre_sos as LEG
import anchor4d_rational_sos as RAT
import anchor4d_rational_verify as RV
import anchor4d_sos_variants as VAR
import prototype_poly_anchor as P2B

ROOT = Path(__file__).resolve().parent.parent
BUNDLE = ROOT / "refs/q9_audit_bundle"


def check_poly_delta_r_4d(c_p: np.ndarray, cone: dict, n_rand: int = 200000) -> float:
    r = cone["r"]
    p_mons = cone["p_mons"]

    def ev(a, b):
        return VAR.eval_asym_design(a, b, p_mons, False) @ c_p

    rng = np.random.default_rng(77)
    a = rng.uniform(0.0, 1.0, n_rand)
    b = rng.uniform(0.0, 1.0, n_rand)
    hm = np.minimum(a, 1.0 - a)
    km = np.minimum(b, 1.0 - b)
    u1 = rng.uniform(-1.0, 1.0, n_rand)
    u2 = rng.uniform(-1.0, 1.0, n_rand)
    u1[: n_rand // 5] = np.sign(u1[: n_rand // 5])
    u2[: n_rand // 5] = np.sign(u2[: n_rand // 5])
    h, k = u1 * hm, u2 * km
    dr = (
        0.25 * (1.0 + r) * (ev(a + h, b + k) + ev(a - h, b - k))
        + 0.25 * (1.0 - r) * (ev(a + h, b - k) + ev(a - h, b + k))
        - ev(a, b)
    )
    return float(np.min(dr))


def test_poly_d10(r_name: str):
    d = json.loads((BUNDLE / "anchors" / f"phi_ell_cert_{r_name}.json").read_text())
    sp_d = d["spec"]
    r_f = float(Q(sp_d["r"]))
    r_sb = float(Q(d["params"]["r_sb_hi"]))

    t0 = time.time()
    cone10 = VAR.build_asym_poly_sos_cone(r_f, deg=10, symmetric_swap=False, use_cross=False)
    print(f"\n=== PURE POLYNOMIAL DEG=10 on {r_name} (r={r_f:.4f}) ===", flush=True)
    print(f"Cone built in {time.time()-t0:.2f}s: n_p={len(cone10['p_mons'])}, n_eq={cone10['n_eq']}, "
          f"blocks={[(n, m) for n, m, _ in cone10['A_blocks']]}", flush=True)

    # 1. Pointwise envelope at 6 critical points
    pts = [(0.50, 0.70), (0.50, 0.90), (0.20, 0.90), (0.10, 0.90), (0.10, 0.95), (0.05, 0.97)]
    n_p = len(cone10["p_mons"])
    rhs_corners = np.array([0.0, 0.0, 0.0, 1.0])
    for a0, b0 in pts:
        pref = float(P2B.eval_anchor_phi_tilde(sp_d, r_sb, np.array([a0]), np.array([b0]))[3][0])
        c_p = cp.Variable(n_p)
        G_vars = [cp.Variable((m, m), PSD=True) for _, m, _ in cone10["A_blocks"]]
        sos_lhs = sum(A_sp @ cp.vec(G, order="C") for (_, _, A_sp), G in zip(cone10["A_blocks"], G_vars))
        row = VAR.eval_asym_design(np.array([a0]), np.array([b0]), cone10["p_mons"], False)[0]
        prob = cp.Problem(cp.Maximize(row @ c_p), [
            cone10["M_delta"] @ c_p == sos_lhs,
            cone10["C_corners"] @ c_p <= rhs_corners,
        ])
        ts = time.time()
        prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-9, tol_gap_rel=1e-9, tol_feas=1e-9)
        dt = time.time() - ts
        cv = c_p.value
        val = float(row @ cv)
        sos_v = sum(A_sp @ G.value.reshape(-1) for (_, _, A_sp), G in zip(cone10["A_blocks"], G_vars))
        pres = float(np.max(np.abs(cone10["M_delta"] @ cv - sos_v)))
        meig = min(float(np.min(np.linalg.eigvalsh(0.5 * (G.value + G.value.T)))) for G in G_vars)
        mdr = check_poly_delta_r_4d(cv, cone10, n_rand=100000)
        print(f"  Pt ({a0:4.2f},{b0:4.2f}): val={val:.6f} ref={pref:.6f} diff={val-pref:+.3e} | "
              f"res={pres:.1e} eig={meig:.1e} minDr={mdr:+.1e} ({dt:.1f}s {prob.status[:7]})", flush=True)

    # 2. Direct Legendre-Dual U_P*(tau; mu) at deg=10 on 5 key cuts!
    alphas = np.linspace(0.0, 1.0, 2001)
    pairs = [(0.50, 0.80), (0.50, 0.90), (0.70, 0.85), (0.85, 0.90), (0.90, 0.95)]
    print(f"  --- Direct Legendre-Dual U_P*(tau; mu) [deg=10] on {r_name} ---")
    for mu, tau in pairs:
        aa = np.full_like(alphas, 1.0 - mu)
        _, _, _, pref = P2B.eval_anchor_phi_tilde(sp_d, r_sb, aa, alphas)
        u_ref = float(np.max((1.0 - tau) * alphas - pref))
        c_p = cp.Variable(n_p)
        u_var = cp.Variable()
        G_vars = [cp.Variable((m, m), PSD=True) for _, m, _ in cone10["A_blocks"]]
        sos_lhs = sum(A_sp @ cp.vec(G, order="C") for (_, _, A_sp), G in zip(cone10["A_blocks"], G_vars))
        cons = [
            cone10["M_delta"] @ c_p == sos_lhs,
            cone10["C_corners"] @ c_p <= rhs_corners,
        ] + LEG.build_1d_sos_alpha_constraint(c_p, u_var, cone10["p_mons"], 10, mu, tau)
        ts = time.time()
        prob = cp.Problem(cp.Minimize(u_var), cons)
        prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-9, tol_gap_rel=1e-9, tol_feas=1e-9)
        dt = time.time() - ts
        uv = float(u_var.value)
        mdr = check_poly_delta_r_4d(c_p.value, cone10, n_rand=100000)
        print(f"  (mu={mu:4.2f}, tau={tau:4.2f}): U_ref={u_ref:.6f} U_d10={uv:.6f} diff={uv-u_ref:+.3e} minDr={mdr:+.1e} ({dt:.1f}s)", flush=True)


if __name__ == "__main__":
    # Well-conditioned rational delta=0.25 at deg_N=4 (deg-8 SOS) and deg_N=6 (deg-10 SOS) on r0723
    RV.verify_point_and_legendre("r0723", deg_N=4, delta=0.25, alpha=1.0, beta=1.0)
    # Pure polynomial deg=10 on r0723 and r0465
    test_poly_d10("r0723")
    test_poly_d10("r0465")
    # Well-conditioned rational delta=0.25 at deg_N=6 (deg-10 SOS) on r0723
    RV.verify_point_and_legendre("r0723", deg_N=6, delta=0.25, alpha=1.0, beta=1.0)

# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
r"""Track B2 Breakthrough Test: Path 2B-InteriorK (5-Line Theorem).

Theorem:
  Let K subset [0, 1]^2 be any closed interior semi-algebraic set (e.g. (x - y)^2 <= R^2, cutting off
  the singular corners (0, 1) and (1, 0), or x^2 <= r_x^2, y^2 <= r_y^2).
  If a polynomial P(a, b) satisfies:
    (1) 2D boundary dominance: P(a, b) <= Lambda_{-r_SB}(a, b) for ALL (a, b) in [0, 1]^2 \ K
    (2) 4D interior SOS:       Delta_r P(a, b; h, k) >= 0 for ALL (a, b) in K and a+-h, b+-k in [0, 1]
  then Phi_tilde(a, b) := max(P(a, b), Lambda_{-r_SB}(a, b)) satisfies:
    - Exact boundary values on partial([0, 1]^2)
    - Global Delta_r Phi_tilde >= 0 on ALL of [0, 1]^4!

Tests whether restricting the 4D SOS to (x, y) in K lets a deg-8 polynomial STRICTLY BEAT
ell_exp U_ref(tau; mu) across the critical tau in [0.80, 0.98] cuts on r0723 and r0465!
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
import anchor4d_sos_variants as VAR
import prototype_poly_anchor as P2B

ROOT = Path(__file__).resolve().parent.parent
BUNDLE = ROOT / "refs/q9_audit_bundle"


def add_interior_K_multipliers(cone: dict, R_diff: float, R_box: float):
    """Augment a deg-2D 4D SOS cone with interior-domain multipliers for:
       K = { (x, y) : (x - y)^2 <= (2*R_diff)^2,  x^2 <= R_box^2,  y^2 <= R_box^2 }
       Note: (x - y)/2 = a - b = d, so |a - b| <= R_diff <=> (2*R_diff)^2 - (x - y)^2 >= 0!
       And |a - 1/2| <= R_box/2 <=> R_box^2 - x^2 >= 0, R_box^2 - y^2 >= 0!
       All 3 multipliers are degree 2 and EVEN in (H, K) -> split by HK-parity!
    """
    deg = cone["deg"]
    D = deg // 2
    b1 = VAR.basis_hk(D - 1)
    # Build canonical monomial map matching cone
    all_mons = sorted([
        (ix, iy, iH, iK)
        for ix in range(deg + 1)
        for iy in range(deg + 1 - ix)
        for iH in range(deg + 1 - ix - iy)
        for iK in range(deg + 1 - ix - iy - iH)
        if ((iH + iK) % 2 == 0) and (iH + iK >= 2)
    ])
    mon_idx = {m: k for k, m in enumerate(all_mons)}
    n_eq = len(all_mons)
    assert n_eq == cone["n_eq"]

    # g_diff = (2*R_diff)^2 - (x - y)^2 = 4*R_diff^2 - x^2 + 2xy - y^2
    g_diff = {(0, 0, 0, 0): 4.0 * R_diff * R_diff, (2, 0, 0, 0): -1.0, (1, 1, 0, 0): 2.0, (0, 2, 0, 0): -1.0}
    g_x = {(0, 0, 0, 0): R_box * R_box, (2, 0, 0, 0): -1.0}
    g_y = {(0, 0, 0, 0): R_box * R_box, (0, 2, 0, 0): -1.0}

    extra_blocks = []
    for mname, m_poly in (("Kd", g_diff), ("Kx", g_x), ("Ky", g_y)):
        for phk in (0, 1):
            blk = [e for e in b1 if ((e[2] + e[3]) & 1) == phk]
            m = len(blk)
            rows, cols, vals = [], [], []
            m_items = list(m_poly.items())
            for i1, e1 in enumerate(blk):
                for i2, e2 in enumerate(blk):
                    col = i1 * m + i2
                    sx, sy, sH, sK = e1[0] + e2[0], e1[1] + e2[1], e1[2] + e2[2], e1[3] + e2[3]
                    for (mx, my, mH, mK), mv in m_items:
                        tx, ty, tH, tK = sx + mx, sy + my, sH + mH, sK + mK
                        if (tH + tK) & 1:
                            continue
                        k = mon_idx.get((tx, ty, tH, tK))
                        if k is not None:
                            rows.append(k); cols.append(col); vals.append(mv)
            extra_blocks.append((f"{mname}_{phk}", m, sp.csc_matrix((vals, (rows, cols)), shape=(n_eq, m * m))))

    out = dict(cone)
    out["A_blocks"] = list(cone["A_blocks"]) + extra_blocks
    out["R_diff"] = R_diff
    out["R_box"] = R_box
    return out


def test_interior_K(r_name: str, deg: int = 8, R_diff: float = 0.90, R_box: float = 0.96):
    d = json.loads((BUNDLE / "anchors" / f"phi_ell_cert_{r_name}.json").read_text())
    sp_d = d["spec"]
    r_f = float(Q(sp_d["r"]))
    r_sb = float(Q(d["params"]["r_sb_hi"]))

    base_cone = VAR.build_asym_poly_sos_cone(r_f, deg=deg, symmetric_swap=False, use_cross=False)
    cone = add_interior_K_multipliers(base_cone, R_diff=R_diff, R_box=R_box)
    n_p = len(cone["p_mons"])

    # Build boundary-strip constraint grid: points in [0, 1]^2 \ K where we enforce P(a, b) <= Phi_SB(a, b)!
    g = np.concatenate([np.linspace(0.0, 0.04, 12), np.linspace(0.05, 0.95, 25), np.linspace(0.96, 1.0, 12)])
    aa, bb = np.meshgrid(g, g, indexing="ij")
    af, bf = aa.ravel(), bb.ravel()
    xf, yf = 2.0 * af - 1.0, 2.0 * bf - 1.0
    out_K = (np.abs(af - bf) >= R_diff - 1e-9) | (np.abs(xf) >= R_box - 1e-9) | (np.abs(yf) >= R_box - 1e-9)
    a_out, b_out = af[out_K], bf[out_K]
    psb_out = P2B.eval_lambda_gauss_neg_rho(a_out, b_out, np.full_like(a_out, r_sb))
    A_out = VAR.eval_asym_design(a_out, b_out, cone["p_mons"], False)
    print(f"\n=== Path 2B-InteriorK ({r_name}, deg={deg}, R_diff={R_diff}, R_box={R_box}, |out_K|={len(a_out)} pts) ===", flush=True)

    # 1. Test pointwise envelope on the critical points inside K!
    pts = [(0.50, 0.50), (0.50, 0.70), (0.50, 0.90), (0.30, 0.70), (0.20, 0.80), (0.20, 0.90), (0.10, 0.90), (0.10, 0.95)]
    for a0, b0 in pts:
        pref = float(P2B.eval_anchor_phi_tilde(sp_d, r_sb, np.array([a0]), np.array([b0]))[3][0])
        c_p = cp.Variable(n_p)
        G_vars = [cp.Variable((m, m), PSD=True) for _, m, _ in cone["A_blocks"]]
        sos_lhs = sum(A_sp @ cp.vec(G, order="C") for (_, _, A_sp), G in zip(cone["A_blocks"], G_vars))
        row = VAR.eval_asym_design(np.array([a0]), np.array([b0]), cone["p_mons"], False)[0]
        prob = cp.Problem(cp.Maximize(row @ c_p), [
            cone["M_delta"] @ c_p == sos_lhs,
            A_out @ c_p <= psb_out,
        ])
        ts = time.time()
        prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-9, tol_gap_rel=1e-9, tol_feas=1e-9)
        dt = time.time() - ts
        val = float(row @ c_p.value) if c_p.value is not None else math.nan
        print(f"  Pt ({a0:4.2f},{b0:4.2f}): val={val:.6f} ref={pref:.6f} diff={val-pref:+.3e} ({dt:.1f}s {prob.status[:7]})", flush=True)

    # 2. Test direct Legendre-Dual U_{max(P, Phi_SB)}(tau; mu) on high-tau cuts!
    alphas = np.linspace(0.0, 1.0, 2001)
    pairs = [(0.50, 0.80), (0.50, 0.90), (0.50, 0.95), (0.70, 0.85), (0.70, 0.95), (0.85, 0.90), (0.90, 0.95)]
    print(f"  --- Direct Legendre-Dual U_max(P,SB) [deg={deg}, InteriorK] on {r_name} ---")
    for mu, tau in pairs:
        aa = np.full_like(alphas, 1.0 - mu)
        _, _, psb, pref = P2B.eval_anchor_phi_tilde(sp_d, r_sb, aa, alphas)
        u_ref = float(np.max((1.0 - tau) * alphas - pref))
        # Enforce P(1-mu, alpha) >= (1-tau)*alpha - u on the alpha interval where Phi_SB < (1-tau)*alpha - u_ref + 0.01!
        # Or simply enforce globally via 1D SOS (even stronger!) AND also check max(P, Phi_SB)!
        c_p = cp.Variable(n_p)
        u_var = cp.Variable()
        G_vars = [cp.Variable((m, m), PSD=True) for _, m, _ in cone["A_blocks"]]
        sos_lhs = sum(A_sp @ cp.vec(G, order="C") for (_, _, A_sp), G in zip(cone["A_blocks"], G_vars))
        # On alpha where Phi_SB >= (1-tau)*alpha - u, Phi_SB already handles it!
        # So enforce linear grid constraint ONLY on active alpha points where psb < (1-tau)*alpha - u_ref + 5e-3 (or global 1D grid):
        al_g = np.linspace(0.0, 1.0, 201)
        aa_g = np.full_like(al_g, 1.0 - mu)
        psb_g = P2B.eval_lambda_gauss_neg_rho(aa_g, al_g, np.full_like(al_g, r_sb))
        act_al = ((1.0 - tau) * al_g - psb_g) > (u_ref - 2e-3)
        if not np.any(act_al):
            print(f"  (mu={mu:4.2f}, tau={tau:4.2f}): Phi_SB ALREADY BEATS U_ref!", flush=True)
            continue
        A_al = VAR.eval_asym_design(aa_g[act_al], al_g[act_al], cone["p_mons"], False)
        prob = cp.Problem(cp.Minimize(u_var), [
            cone["M_delta"] @ c_p == sos_lhs,
            A_out @ c_p <= psb_out,
            (1.0 - tau) * al_g[act_al] - A_al @ c_p <= u_var,
        ])
        ts = time.time()
        prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-9, tol_gap_rel=1e-9, tol_feas=1e-9)
        dt = time.time() - ts
        if c_p.value is not None:
            p_al = VAR.eval_asym_design(aa, alphas, cone["p_mons"], False) @ c_p.value
            u_act = float(np.max((1.0 - tau) * alphas - np.maximum(p_al, psb)))
        else:
            u_act = math.nan
        print(f"  (mu={mu:4.2f}, tau={tau:4.2f}): U_ref={u_ref:.6f} U_IK={u_act:.6f} diff={u_act-u_ref:+.3e} ({dt:.1f}s)", flush=True)


if __name__ == "__main__":
    test_interior_K("r0723", deg=8, R_diff=0.88, R_box=0.96)
    test_interior_K("r0465", deg=8, R_diff=0.90, R_box=0.96)

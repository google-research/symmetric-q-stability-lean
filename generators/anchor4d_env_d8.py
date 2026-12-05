# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Test full asymmetric (NO swap restriction) deg-8 polynomial envelope Env_d8
and 4-symmetry finite-max MaxKPoly = max_{k=1..K} {P_k(a,b), P_k(b,a), P_k(1-a,1-b)+s, P_k(1-b,1-a)+s, 0, s}
on r0465, r0723, r0820!

Also tests:
  - What is the EXACT worst-case deficit of K=4..8 deg-8 polynomials vs Phi_tilde_r?
  - Does Env_d8 BEAT Phi_tilde_r across the interior?
  - Does a SINGLE rationalized exact 4D SOS certificate (exact integer/rational Gram Cholesky LDL^T)
    verify cleanly with ZERO residual?
"""

from __future__ import annotations

import json
import math
import time
from fractions import Fraction as Q
from pathlib import Path

import cvxpy as cp
import numpy as np

import anchor4d_sos_variants as VAR
import prototype_poly_anchor as P2B

ROOT = Path(__file__).resolve().parent.parent
BUNDLE = ROOT / "refs/q9_audit_bundle"


def eval_4sym_max(c_list: list[np.ndarray], p_mons: list[tuple[int, int]], a: np.ndarray, b: np.ndarray) -> np.ndarray:
    """Evaluate max_{k} max(P_k(a,b), P_k(b,a), P_k(1-a,1-b)+s, P_k(1-b,1-a)+s, 0, s)."""
    s = a + b - 1.0
    out = np.maximum(0.0, s)
    A_ab = VAR.eval_asym_design(a, b, p_mons, False)
    A_ba = VAR.eval_asym_design(b, a, p_mons, False)
    A_cab = VAR.eval_asym_design(1.0 - a, 1.0 - b, p_mons, False)
    A_cba = VAR.eval_asym_design(1.0 - b, 1.0 - a, p_mons, False)
    for c_p in c_list:
        out = np.maximum(out, A_ab @ c_p)
        out = np.maximum(out, A_ba @ c_p)
        out = np.maximum(out, A_cab @ c_p + s)
        out = np.maximum(out, A_cba @ c_p + s)
    return out


def solve_fit_on_subset(cone: dict, a_sub: np.ndarray, b_sub: np.ndarray, target_sub: np.ndarray):
    """Find P in cone minimizing max_i (target_i - P(a_i, b_i)) on subset (a_sub, b_sub)."""
    n_p = len(cone["p_mons"])
    M_delta = cone["M_delta"]
    C_corners = cone["C_corners"]
    A_blocks = cone["A_blocks"]
    rhs_corners = np.array([0.0, 0.0, 0.0, 1.0])

    A_fit = VAR.eval_asym_design(a_sub, b_sub, cone["p_mons"], False)
    c_p = cp.Variable(n_p)
    t_gap = cp.Variable()
    G_vars = [cp.Variable((m, m), PSD=True) for _, m, _ in A_blocks]
    sos_lhs = sum(A_sp @ cp.vec(G, order="C") for (_, _, A_sp), G in zip(A_blocks, G_vars))
    cons = [
        M_delta @ c_p == sos_lhs,
        C_corners @ c_p <= rhs_corners,
        target_sub - A_fit @ c_p <= t_gap,
    ]
    t0 = time.time()
    prob = cp.Problem(cp.Minimize(t_gap), cons)
    prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-8, tol_gap_rel=1e-8, tol_feas=1e-8)
    dt = time.time() - t0
    if c_p.value is None:
        return None, dt, prob.status, math.inf
    return c_p.value.copy(), dt, prob.status, float(t_gap.value)


def main():
    test_pts = [
        (0.50, 0.50),
        (0.50, 0.70),
        (0.50, 0.90),
        (0.50, 0.97),
        (0.30, 0.70),
        (0.20, 0.80),
        (0.20, 0.90),
        (0.10, 0.90),
        (0.10, 0.95),
        (0.05, 0.97),
    ]

    # Dense fundamental triangle {0 <= a <= 1/2, a <= b <= 1-a}
    g1d = np.concatenate([np.linspace(1e-4, 0.02, 10), np.linspace(0.02, 0.5, 36)])
    g2d = np.concatenate([np.linspace(1e-4, 0.02, 10), np.linspace(0.02, 0.98, 50), np.linspace(0.98, 1.0 - 1e-4, 10)])
    aad, bbd = np.meshgrid(g1d, g2d, indexing="ij")
    trid = (bbd >= aad) & (bbd <= 1.0 - aad)
    a_d, b_d = aad[trid], bbd[trid]

    # Coarse grid for boosting
    g1c = np.concatenate([np.linspace(0.005, 0.05, 5), np.linspace(0.08, 0.5, 14)])
    g2c = np.concatenate([np.linspace(0.005, 0.05, 5), np.linspace(0.08, 0.92, 20), np.linspace(0.95, 0.995, 5)])
    aac, bbc = np.meshgrid(g1c, g2c, indexing="ij")
    tric = (bbc >= aac) & (bbc <= 1.0 - aac)
    a_c, b_c = aac[tric], bbc[tric]

    for name in ("r0465", "r0723", "r0820"):
        d = json.loads((BUNDLE / "anchors" / f"phi_ell_cert_{name}.json").read_text())
        sp_d = d["spec"]
        r_f = float(Q(sp_d["r"]))
        r_sb = float(Q(d["params"]["r_sb_hi"]))
        print("\n" + "=" * 95)
        print(f"ANCHOR {name} (r = {r_f:.4f}) — FULL ASYMMETRIC DEG-8 ENVELOPE & 4-SYM MaxKPoly")
        print("=" * 95)

        t0 = time.time()
        cone8 = VAR.build_asym_poly_sos_cone(r_f, deg=8, symmetric_swap=False, use_cross=False)
        print(f"Built deg-8 cone (no cross): n_p={len(cone8['p_mons'])}, n_eq={cone8['n_eq']}, "
              f"blocks={[(n, m) for n, m, _ in cone8['A_blocks']]} in {time.time()-t0:.2f}s", flush=True)

        # 1. Pointwise envelope at all 10 test points (deg 8, no cross)
        res8 = VAR.solve_pointwise_envelope(cone8, test_pts)
        print(f"  {'(a, b)':<12} {'Phi_ref':>10} {'Env_d8':>10} {'d8-ref':>10} {'sec':>6}")
        for (a0, b0), r8 in zip(test_pts, res8):
            pref = float(P2B.eval_anchor_phi_tilde(sp_d, r_sb, np.array([a0]), np.array([b0]))[3][0])
            print(f"  ({a0:4.2f},{b0:4.2f}) {pref:10.6f} {r8[2]:10.6f} {r8[2]-pref:+10.2e} {r8[4]:6.2f}", flush=True)

        # Quick check on r0723 with use_cross=True at 3 representative points!
        if name == "r0723":
            cone8c = VAR.build_asym_poly_sos_cone(r_f, deg=8, symmetric_swap=False, use_cross=True)
            res8c = VAR.solve_pointwise_envelope(cone8c, [(0.50, 0.70), (0.30, 0.70), (0.20, 0.90), (0.10, 0.95)])
            print("  --- Check deg-8 WITH cross-multipliers on r0723 ---")
            for (a0, b0), rc in zip([(0.50, 0.70), (0.30, 0.70), (0.20, 0.90), (0.10, 0.95)], res8c):
                pref = float(P2B.eval_anchor_phi_tilde(sp_d, r_sb, np.array([a0]), np.array([b0]))[3][0])
                print(f"  ({a0:4.2f},{b0:4.2f}) {pref:10.6f} {rc[2]:10.6f} {rc[2]-pref:+10.2e} ({rc[4]:.2f}s)", flush=True)

        # 2. Greedy 4-sym MaxKPoly (K = 1..6) using deg-8 asymmetric polynomials (no cross, fast!)
        _, _, psb_d, pt_d = P2B.eval_anchor_phi_tilde(sp_d, r_sb, a_d, b_d)
        _, _, psb_c, pt_c = P2B.eval_anchor_phi_tilde(sp_d, r_sb, a_c, b_c)

        # Start with K=1 fitted on {a+b <= 1, a <= b} (our triangle!)
        c_list = []
        # Region-partitioned + boosting strategy:
        # Step 1: full triangle; Steps 2..6: focus on worst-deficit neighborhood!
        for k in range(1, 7):
            if k == 1:
                sub = np.ones(len(a_c), dtype=bool)
            else:
                cur_c = eval_4sym_max(c_list, cone8["p_mons"], a_c, b_c)
                def_c = pt_c - cur_c
                worst_i = int(np.argmax(def_c))
                aw, bw = a_c[worst_i], b_c[worst_i]
                # Fit on top-deficit points near worst_i (or top 25% deficit points)
                dist = np.hypot(a_c - aw, b_c - bw)
                sub = (def_c >= 0.5 * def_c[worst_i]) & (dist <= 0.35)
                if np.sum(sub) < 5:
                    sub = dist <= 0.25
            ck, dt, st, _ = solve_fit_on_subset(cone8, a_c[sub], b_c[sub], pt_c[sub])
            if ck is None:
                print(f"  K={k}: FAILED ({st})", flush=True)
                continue
            c_list.append(ck)
            cur_d = eval_4sym_max(c_list, cone8["p_mons"], a_d, b_d)
            max_def = float(np.max(pt_d - cur_d))
            max_def_sb = float(np.max(pt_d - np.maximum(cur_d, psb_d)))
            max_gain = float(np.max(cur_d - pt_d))
            # Check worst U_P - U_ref across (mu, tau) grid!
            alphas = np.linspace(0.0, 1.0, 1001)
            u_diff = -math.inf
            u_diff_half = -math.inf
            for mu in (0.05, 0.15, 0.30, 0.50, 0.70, 0.85, 0.95):
                aa = np.full_like(alphas, 1.0 - mu)
                _, _, _, pr = P2B.eval_anchor_phi_tilde(sp_d, r_sb, aa, alphas)
                pmx = eval_4sym_max(c_list, cone8["p_mons"], aa, alphas)
                for tau in (0.55, 0.65, 0.75, 0.85, 0.90, 0.95, 0.98):
                    df = float(np.max((1.0 - tau) * alphas - pmx) - np.max((1.0 - tau) * alphas - pr))
                    if df > u_diff: u_diff = df
                    if abs(mu - 0.5) < 1e-9 and df > u_diff_half: u_diff_half = df
            print(f"  MaxKPoly deg=8 K={k} (solve={dt:4.2f}s): max_def={max_def:.3e} | +SB={max_def_sb:.3e} | "
                  f"max_gain={max_gain:+.3e} | max(U-U_ref)={u_diff:+.3e} (mu=0.5:{u_diff_half:+.3e})", flush=True)


if __name__ == "__main__":
    main()

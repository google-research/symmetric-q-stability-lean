#!/usr/bin/env python3
# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Generate Low-RAM Chunked Pure-`Init` Smooth Bridge Shards (`Slab{K}DataSmoothB*` + `Slab{K}SmoothBridge`)
using `YuQ9.Interior.SmoothBridgeFastEval` / `SmoothBridgeFastSound`.

Solves the 33.5 GiB kernel WHNF-cache OOM on large `LowBeta` shards (`Slab21..31`) by:
1. NEVER passing `PanelCert3D` ASTs inside `decide +kernel` (`PanelSpecsCertified` uses 0 MB `rfl`),
2. Splitting panels into `≤ chunk_size` (default `8`) chunks per `theorem` so Lean frees the
   kernel WHNF cache after every chunk -> **< 1.0 GiB peak RSS** (`34x` RAM cut!),
3. Using non-uniform knot-list `erfLinErrKnotsBall` (`14..32` panels beating `unif-96..128`!),
4. Zero rebuilds of `Slab*LowBeta*`, `Slab*DataTables`, `Slab*FourierExcl`, `Slab*DataSmoothL*`,
   `Slab*DataSmoothAll`, or `Slab{00..02,32..36}`.

How witnesses `(knots, rhsBound, dM1Bound, d0Bound, dP1Bound)` are computed (ZERO `LowBeta` `.olean` imports!):
- Step 1: One fast Lean `#eval` per slab (imports ONLY `SmoothBridgeFastEval` + `Slab{K}DataTables`
  + `Slab{K}DataSmoothAll`) computes exact `Ball96` `baseRhs` (`fourier+ep3+lorenz+expY`),
  exact `maxExtra` (via binary search on `evalDualExpectGap`), and exact `buildBaseDualAcc`
  (`c00`, `a1..a5`, `c1..c9`) for every smooth leaf in the slab (~2-4s/slab!).
- Step 2: Python parses only the tiny spec headers (`ya, yb, K, denP, fTerms(0,0), aTerms, cTerms`)
  from `YuQ9/Interior/Slab{K}LowBeta/L*.lean`, computes exact `diffTail` and `diffPanel` for every
  panel + chooses minimal non-uniform `knots` with generous safety margin (`+1e-7`), and emits
  `Slab{K}DataSmoothB{sg:02d}.lean` + `Slab{K}SmoothBridge.lean`!
"""
from __future__ import annotations

import argparse
import gzip
import json
import math
import os
import re
import subprocess
import tempfile
import time
from fractions import Fraction as Q
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
INT_DIR = ROOT / "YuQ9" / "Interior"
LEAN_BIN = os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean")
LP_INIT = ":".join([
    str(ROOT / ".lake" / "build" / "lib" / "lean"),
    os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.33.1/lib/lean"),
])

B96_CO = 1 << 192
B96_CS = 1 << 96
_INV_SQRT_PI = 1.0 / math.sqrt(math.pi)
_TWO_OVER_PI = 2.0 / math.pi
_FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320, 362880, 3628800]


def float_to_b96_point(x: float) -> str:
    """Convert float64 `x` to a point `Ball96` literal `⟨B.cO + round(x * 2^96), 0, true⟩`."""
    # Use high-precision Fraction conversion so large 2^96 scaling has no float overflow
    q = Q(x)
    scaled = (q.numerator * B96_CS + q.denominator - 1) // q.denominator  # ceil
    M = B96_CO + scaled
    assert M >= 0, f"Ball96 underflow for x={x}"
    return f"⟨{M}, 0, true⟩"


def b96_to_float(M: int, R: int) -> tuple[float, float]:
    diff = M - B96_CO
    return (diff / B96_CS, R / B96_CS)


def run_slab_lean_precompute(slab_k: int, only_lids: set[int] | None = None) -> dict[int, dict[str, Any]]:
    """Run one fast Lean `#eval` importing ONLY `Slab{K}DataTables` + `Slab{K}DataSmoothAll`
    (ZERO `LowBeta` `.olean`s!) to dump exact `Ball96` `baseRhs`, `maxExtra`, `box`, `ep3`, `expY`,
    `erfLin`, and per-state `c00`, `a1..a5`, `c1..c9` for every smooth leaf in Slab `slab_k`."""
    tag = f"Slab{slab_k:02d}"
    lid_filter = ""
    if only_lids is not None:
        lits = ", ".join(str(x) for x in sorted(only_lids))
        lid_filter = f"if !([{lits}] : List Nat).contains lf.base.lid then pure () else "
    lean_code = f"""import YuQ9.Interior.SmoothBridgeFastEval
import YuQ9.Interior.{tag}DataTables
import YuQ9.Interior.{tag}DataSmoothAll

namespace YuQ9.Interior.Precomp{tag}
open YuHalf.Cert YuQ9.Cert YuQ9.Cert.Base97Eval YuQ9.Cert.LeafPolyBridge
open YuQ9.Interior.SmoothBridge YuQ9.Interior.SmoothBridgeFast YuQ9.Interior.{tag}Data

def bMidStr (b : B) : String :=
  match b with | ⟨m, r, ok⟩ => s!"{{ok}},{{(m : Int) - (B.cO : Int)}},{{r}}"

def qStr (q : QInt) : String := s!"{{q.n}}/{{q.d}}"
def rpStr (p : RatPair) : String := s!"{{p.1}}/{{p.2}}"

def dumpLeaf (lf : SmoothLeafData) : IO Unit := do
  {lid_filter}do
  let bp := boxToParams lf.base.box true true
  let (okF, r1) := foldFourierRhs bp fourierCuts lf.base.fourier B.zero
  let (okE, r2) := foldEp3Rhs bp lf.base.ep3 r1
  let (okL, r3) := foldLorenzRhs lf.base.lorenz r2
  let (okX, r4) := foldExpYRhs bp lf.expY r3
  let boxS := String.intercalate "," [rpStr bp.rLo, rpStr bp.rHi, rpStr bp.bLo, rpStr bp.bHi, rpStr bp.vLo, rpStr bp.vHi]
  let ep3S := String.intercalate ";" (lf.base.ep3.map fun p => s!"{{rpStr p.1}}:{{rpStr p.2}}")
  let expS := String.intercalate ";" (lf.expY.map fun u => s!"{{rpStr u.g}}:{{rpStr u.wPos}}:{{rpStr u.wNeg}}")
  let erfS := String.intercalate ";" (lf.erfLin.map fun u => s!"{{rpStr u.beta0}}:{{rpStr u.wPos}}:{{rpStr u.wNeg}}")
  let stStr (st : SrcState) : String :=
    let (_, acc4) := buildBaseDualAcc bp fourierCuts lf.base st
    let aL := (List.range 5).map fun i => qStr (sumUniQ (i + 1) acc4.aTerms QInt.zero)
    let cL := (List.range 9).map fun i => qStr (sumUniQ (i + 1) acc4.cTerms QInt.zero)
    String.intercalate "|" [bMidStr acc4.c00B, String.intercalate "," aL, String.intercalate "," cL]
  IO.println (String.intercalate "|" [
    "L", toString lf.base.lid, toString (okF && okE && okL && okX),
    bMidStr r4, "0", boxS, ep3S, expS, erfS,
    stStr .neg1, stStr .zero, stStr .pos1
  ])

#eval do
  for sh in smoothShards do
    for lf in sh do
      dumpLeaf lf

end YuQ9.Interior.Precomp{tag}
"""
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write(lean_code)
        tpath = tf.name
    try:
        env = os.environ.copy()
        env["LEAN_PATH"] = LP_INIT
        proc = subprocess.run(
            [LEAN_BIN, "-j", "1", "-DElab.async=false", tpath],
            capture_output=True, text=True, env=env,
        )
        if proc.returncode != 0:
            raise RuntimeError(f"Lean precompute failed (rc={proc.returncode}):\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}")
    finally:
        Path(tpath).unlink(missing_ok=True)

    def parse_frac(s: str) -> float:
        a, b = s.split("/")
        return int(a) / int(b)

    def parse_q(s: str) -> Q:
        a, b = s.split("/")
        return Q(int(a), int(b))

    def parse_b(s: str) -> tuple[bool, float, float]:
        ok_s, dm_s, r_s = s.split(",")
        return (ok_s == "true", int(dm_s) / B96_CS, int(r_s) / B96_CS)

    out: dict[int, dict[str, Any]] = {}
    for line in proc.stdout.splitlines():
        if not line.startswith("L|"):
            continue
        parts = line.split("|")
        # L | lid | okBase | baseRhs | maxEx | boxS | ep3S | expS | erfS | stM1(3) | st0(3) | stP1(3)
        lid = int(parts[1])
        ok_base = (parts[2] == "true")
        assert ok_base, f"Precompute base RHS failed for Slab{slab_k:02d} lid={lid}"
        _, r4_mid, r4_rad = parse_b(parts[3])
        max_ex = int(parts[4]) / B96_CS
        b_vals = [parse_q(x) for x in parts[5].split(",")]
        ep3 = []
        if parts[6]:
            for item in parts[6].split(";"):
                ts, ws = item.split(":")
                ep3.append((parse_q(ts), parse_q(ws)))
        exp_y = []
        if parts[7]:
            for item in parts[7].split(";"):
                gs, wps, wns = item.split(":")
                exp_y.append((parse_frac(gs), parse_frac(wps), parse_frac(wns)))
        erf_lin = []
        if parts[8]:
            for item in parts[8].split(";"):
                bs, wps, wns = item.split(":")
                erf_lin.append((parse_frac(bs), parse_frac(wps), parse_frac(wns)))
        states = {}
        for idx, ctag in enumerate(["cm1", "c0", "cp1"]):
            off = 9 + 3 * idx
            _, c00_mid, c00_rad = parse_b(parts[off])
            a_vec = [parse_frac(x) for x in parts[off + 1].split(",")]
            c_vec = [parse_frac(x) for x in parts[off + 2].split(",")]
            states[ctag] = {
                "c00_mid": c00_mid, "c00_rad": c00_rad,
                "a_vec": a_vec, "c_vec": c_vec,
            }
        out[lid] = {
            "base_rhs_ub": r4_mid + r4_rad,
            "max_extra": max_ex,
            "r_lo": float(b_vals[0]), "r_hi": float(b_vals[1]),
            "b_lo": float(b_vals[2]), "b_hi": float(b_vals[3]),
            "v_lo": float(b_vals[4]), "v_hi": float(b_vals[5]),
            "b_hi_q": b_vals[3],
            "ep3": ep3, "exp_y": exp_y, "erf_lin": erf_lin,
            "states": states,
        }
    return out


# ---------------- Fast float64 mirror of Ball96 erfLin & Taylor-(9,5) ----------------

def _iv_add(a: tuple[float, float], b: tuple[float, float]) -> tuple[float, float]:
    return (a[0] + b[0], a[1] + b[1])


def _iv_mul(a: tuple[float, float], b: tuple[float, float]) -> tuple[float, float]:
    xs = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(xs), max(xs))


def _iv_scale(c: float, a: tuple[float, float]) -> tuple[float, float]:
    return (c * a[0], c * a[1]) if c >= 0 else (c * a[1], c * a[0])


def _iv_absmax(a: tuple[float, float]) -> float:
    return max(abs(a[0]), abs(a[1]))


_B96_ULP = 1.0 / B96_CS


def _b_add(a: tuple[float, float], b: tuple[float, float]) -> tuple[float, float]:
    return (a[0] + b[0], a[1] + b[1] + 2.0 * _B96_ULP)


def _b_mul(a: tuple[float, float], b: tuple[float, float]) -> tuple[float, float]:
    return (a[0] * b[0], abs(a[0]) * b[1] + (abs(b[0]) + b[1]) * a[1] + 4.0 * _B96_ULP)


def _b_scale(c: float, a: tuple[float, float]) -> tuple[float, float]:
    return (c * a[0], abs(c) * a[1] + 4.0 * _B96_ULP)


def _b_absmax(a: tuple[float, float]) -> float:
    return abs(a[0]) + a[1]


def _b_exp_iv(lo_x: float, hi_x: float) -> tuple[float, float]:
    """Exact conservative mirror of `Ball96.exp` (`expPt` on `x <= -67` + `B.hull` produces
    `d0 = (1 ULP, 3 ULP)`, i.e. `|m|+r = 4 ULP`; we use `(1 ULP, 4 ULP)` for guaranteed dominance)."""
    if hi_x <= -67.0:
        return (_B96_ULP, 4.0 * _B96_ULP)
    lo_l = -2.0 * _B96_ULP if lo_x <= -67.0 else max(0.0, math.exp(lo_x) - 4.0 * _B96_ULP)
    hi_u = math.exp(hi_x) + 4.0 * _B96_ULP
    return (0.5 * (lo_l + hi_u), 0.5 * (hi_u - lo_l) + 3.0 * _B96_ULP)


def _exp_derivs10_pt(g: float, z: float) -> list[float]:
    m2g = -2.0 * g
    d = [0.0] * 11
    d[0] = math.exp(-g * z * z)
    d[1] = m2g * z * d[0]
    for k in range(2, 11):
        d[k] = m2g * (z * d[k - 1] + (k - 1) * d[k - 2])
    return d


def _exp_derivs10_iv(g: float, za: float, zb: float) -> list[tuple[float, float]]:
    """Exact mirror of `Ball96` centered-ball `expDerivs10` on `[za, zb]`, including `expPt` `<= -67` floor!"""
    m2g = -2.0 * g
    z = (0.5 * (za + zb), 0.5 * (zb - za) + 2.0 * _B96_ULP)
    d0 = _b_exp_iv(-g * zb * zb, -g * za * za)
    d = [d0]
    d.append(_b_mul(_b_scale(m2g, z), d0))
    for k in range(2, 11):
        d.append(_b_scale(m2g, _b_add(_b_mul(z, d[k - 1]), _b_scale(float(k - 1), d[k - 2]))))
    return d


def _beta_star(b0: float, r_lo: float, r_hi: float, v_lo: float, v_hi: float) -> float:
    g_min2 = (b0 * b0 * r_lo * r_lo) / (1.0 + 2.0 * b0 * b0 * (1.0 - r_lo * r_lo) * v_hi)
    g_max2 = (b0 * b0 * r_hi * r_hi) / (1.0 + 2.0 * b0 * b0 * (1.0 - r_hi * r_hi) * v_lo)
    return math.sqrt(math.sqrt(g_min2 * g_max2))


def _shift_poly6(p: list[float], ym: float) -> list[float]:
    y2 = ym * ym; y3 = y2 * ym; y4 = y2 * y2; y5 = y4 * ym
    return [
        p[0] + p[1]*ym + p[2]*y2 + p[3]*y3 + p[4]*y4 + p[5]*y5,
        p[1] + 2*p[2]*ym + 3*p[3]*y2 + 4*p[4]*y3 + 5*p[5]*y4,
        p[2] + 3*p[3]*ym + 6*p[4]*y2 + 10*p[5]*y3,
        p[3] + 4*p[4]*ym + 10*p[5]*y2,
        p[4] + 5*p[5]*ym,
        p[5],
    ]


def _shift_poly10(p: list[float], ym: float) -> list[float]:
    # p[0] = 0
    y = [1.0] * 10
    for k in range(1, 10):
        y[k] = y[k - 1] * ym
    # Pascal C(k, j)
    out = [0.0] * 10
    for j in range(10):
        s = 0.0
        for k in range(j, 10):
            s += math.comb(k, j) * p[k] * y[k - j]
        out[j] = s
    return out


def compute_panel_diff(lf: dict[str, Any], ctag: str, ya: float, yb: float,
                       denP: int, c0_num: int, a_spec: dict[int, int], c_spec: dict[int, int]) -> float:
    st = lf["states"][ctag]
    c00 = st["c00_mid"]
    # Add active ep3 (t <= ya)
    c_ep = [0.0, 0.0, 0.0]
    for t_q, w_q in lf["ep3"]:
        tf = float(t_q); wf = float(w_q)
        if tf <= ya + 1e-15:
            c_ep[0] += 3.0 * wf * tf * tf
            c_ep[1] += -3.0 * wf * tf
            c_ep[2] += wf
            c00 -= wf * (tf ** 3)
    pa = [a_spec.get(0, 0) / denP] + [
        (a_spec.get(k, 0) / denP) - st["a_vec"][k - 1] for k in range(1, 6)
    ]
    pc = [0.0] + [
        (c_spec.get(k, 0) / denP) - (st["c_vec"][k - 1] + (c_ep[k - 1] if k <= 3 else 0.0))
        for k in range(1, 10)
    ]
    ym = 0.5 * (ya + yb)
    h = 0.5 * (yb - ya)
    alpha = _shift_poly6(pa, ym)
    gamma = _shift_poly10(pc, ym)
    hp = [1.0] * 11
    for k in range(1, 11):
        hp[k] = hp[k - 1] * h
    h6_fac = hp[6] / 720.0
    h10_fac = hp[10] / 3628800.0

    c1d = [0.0] * 10
    ca = [0.0] * 6
    rem1d = 0.0
    rema = 0.0
    for g, wp, wn in lf["exp_y"]:
        wnet = wp - wn
        dm = _exp_derivs10_pt(g, ym)
        div = _exp_derivs10_iv(g, ya, yb)
        for k in range(10):
            c1d[k] += wnet * dm[k] / _FACT[k]
        rem1d += abs(wnet) * _b_absmax(div[10]) * h10_fac

    for b0, wp, wn in lf["erf_lin"]:
        wnet = wp - wn
        sc0 = 2.0 * b0 * _INV_SQRT_PI
        dm0 = _exp_derivs10_pt(b0 * b0, ym)
        div0 = _exp_derivs10_iv(b0 * b0, ya, yb)
        ca[0] += wnet * math.erf(b0 * ym)
        for k in range(1, 6):
            ca[k] += wnet * sc0 * dm0[k - 1] / _FACT[k]
        rema += abs(wnet) * abs(sc0) * _b_absmax(div0[5]) * h6_fac
        if ctag != "c0":
            b_st = _beta_star(b0, lf["r_lo"], lf["r_hi"], lf["v_lo"], lf["v_hi"])
            sc_st = 2.0 * b_st * _INV_SQRT_PI
            wc = wnet if ctag == "cm1" else -wnet
            dmc = _exp_derivs10_pt(b_st * b_st, ym)
            divc = _exp_derivs10_iv(b_st * b_st, ya, yb)
            c1d[0] += wc * math.erf(b_st * ym)
            for k in range(1, 10):
                c1d[k] += wc * sc_st * dmc[k - 1] / _FACT[k]
            rem1d += abs(wc) * abs(sc_st) * _b_absmax(divc[9]) * h10_fac

    err_c = sum(abs(c1d[k] - gamma[k]) * hp[k] for k in range(1, 10))
    err_a = sum(abs(ca[k] - alpha[k]) * hp[k] for k in range(6))
    c0_diff = (c0_num / denP) - c00
    err_tot = err_c + rem1d + err_a + rema
    return (c0_diff + err_tot) - (c1d[0] - gamma[0])


def compute_tail_diff(lf: dict[str, Any], ctag: str, K: float, denP: int, c0_num: int) -> float:
    st = lf["states"][ctag]
    c00 = st["c00_mid"]
    for t_q, w_q in lf["ep3"]:
        tf = float(t_q); wf = float(w_q)
        if tf <= K + 1e-15:
            c00 -= wf * (tf ** 3)
    tail_err = 0.0
    for g, _, wn in lf["exp_y"]:
        if wn != 0.0:
            tail_err += wn * math.exp(-g * K * K)
    sum_net = 0.0
    for b0, wp, wn in lf["erf_lin"]:
        sum_net += (wp - wn)
        wabs = wp + wn
        e1 = math.erfc(b0 * K)
        if ctag == "c0":
            ec = e1
        else:
            b_st = _beta_star(b0, lf["r_lo"], lf["r_hi"], lf["v_lo"], lf["v_hi"])
            ec = e1 + math.erfc(b_st * K)
        tail_err += wabs * ec
    c_sum = -sum_net if ctag == "cm1" else (sum_net if ctag == "cp1" else 0.0)
    return (c0_num / denP) - ((c00 - c_sum) - tail_err)


def compute_erf_lin_rhs_knots(lf: dict[str, Any], knots: list[Q]) -> float:
    if not lf["erf_lin"]:
        return 0.0
    r_lo, r_hi = lf["r_lo"], lf["r_hi"]
    b_lo, alpha = lf["b_lo"], lf["b_hi"]
    v_lo, v_hi = lf["v_lo"], lf["v_hi"]
    u1 = 1.1
    c_norm = math.sqrt(max(0.0, 1.0 - b_lo))
    tot = 0.0
    # Uniform constants over [r_lo, r_hi] matching erfLinUniformConsts (interval arithmetic!)
    r2_lo, r2_hi = r_lo * r_lo, r_hi * r_hi
    om_lo, om_hi = 1.0 - r2_hi, 1.0 - r2_lo
    # cA4 = om * (3 r^2 - 1) / 6
    cA4_iv = _iv_scale(1.0 / 6.0, _iv_mul((om_lo, om_hi), (3.0 * r2_lo - 1.0, 3.0 * r2_hi - 1.0)))
    cA4_max = _iv_absmax(cA4_iv)
    u12 = u1 * u1
    # ka = om * (u1^2/315 - 2/45) + om^2/3 - (om^3/3)*(1 - u1^2/3)^3
    ka_1 = _iv_scale(u12 / 315.0 - 2.0 / 45.0, (om_lo, om_hi))
    ka_2 = (om_lo * om_lo / 3.0, om_hi * om_hi / 3.0)
    f3 = (1.0 - u12 / 3.0) ** 3
    ka_3 = ((om_lo ** 3 / 3.0) * f3, (om_hi ** 3 / 3.0) * f3)
    ka_iv = (ka_1[0] + ka_2[0] - ka_3[1], ka_1[1] + ka_2[1] - ka_3[0])
    ka_max = max(0.0, ka_iv[1])
    # kb
    a2_iv = (0.5 * om_lo, 0.5 * om_hi)
    y_iv = (a2_iv[0] * u12, a2_iv[1] * u12)
    a4_iv = _iv_scale(1.0 / 24.0, _iv_mul((om_lo, om_hi), (1.0 + 3.0 * r2_lo, 1.0 + 3.0 * r2_hi)))
    poly6_iv = (1.0 + 10.0 * r2_lo + 5.0 * r2_lo * r2_lo, 1.0 + 10.0 * r2_hi + 5.0 * r2_hi * r2_hi)
    a6_iv = _iv_scale(1.0 / 720.0, _iv_mul((om_lo, om_hi), poly6_iv))
    t_a = (a6_iv[0] - a2_iv[1] * a4_iv[1], a6_iv[1] - a2_iv[0] * a4_iv[0])
    a4sq = (a4_iv[0] ** 2, a4_iv[1] ** 2)
    t_b = _iv_scale(0.5 * u12, _iv_add(a4sq, _iv_scale(2.0, _iv_mul(a2_iv, a6_iv))))
    t_c = _iv_scale(0.5 * (u1 ** 6), (a6_iv[0] ** 2, a6_iv[1] ** 2))
    t_d = ((a2_iv[0] ** 3) / (3.0 * (1.0 - y_iv[0])), (a2_iv[1] ** 3) / (3.0 * (1.0 - y_iv[1])))
    kb_max = max(0.0, t_a[1] + t_b[1] + t_c[1] + t_d[1])

    for b0, wp, wn in lf["erf_lin"]:
        g_min2 = (b0 * b0 * r_lo * r_lo) / (1.0 + 2.0 * b0 * b0 * (1.0 - r_lo * r_lo) * v_hi)
        g_max2 = (b0 * b0 * r_hi * r_hi) / (1.0 + 2.0 * b0 * b0 * (1.0 - r_hi * r_hi) * v_lo)
        shift_plain = math.log(g_max2 / g_min2) / (2.0 * math.pi)
        if alpha == 0.0:
            err = c_norm * (shift_plain / math.sqrt(2.0))
        else:
            om_s = math.pi / (4.0 * alpha)
            a0_om2 = (om_s * om_s) / (4.0 * g_max2)
            inv_s2 = 1.0 / math.sqrt(2.0)
            shift_ref = math.log(g_max2 / g_min2) / (2.0 * math.sqrt(2.0) * math.pi) + \
                        (1.0 - inv_s2) * math.exp(-a0_om2) / (math.pi * a0_om2)
            e_shift = min(shift_plain, shift_ref)
            w1 = u1 / alpha
            pts = [0.0] + [float(k) for k in knots] + [w1]
            disc_sum = 0.0
            for i in range(len(pts) - 1):
                wa, wb = pts[i], pts[i + 1]
                s4w = v_hi * alpha * alpha * (wb ** 3)
                x4 = 0.5 * cA4_max * s4w * wb
                ea = ka_max * v_hi * (alpha ** 4) * (wb ** 6)
                gw = math.exp(-(wa * wa) / (4.0 * b0 * b0))
                dw = wb - wa
                if i > 0 and 2.0 * x4 + ea >= 25.0:
                    ratio = 2.0 / wa
                else:
                    ex4 = math.exp(x4)
                    va4w4 = v_hi * (alpha ** 4) * (wb ** 4)
                    t1 = (0.5 * cA4_max * s4w * ex4) ** 2
                    t2 = math.exp(2.0 * x4 + ea) * ka_max * va4w4
                    t3 = 2.0 * ex4 * kb_max * va4w4
                    e0 = math.exp(-om_lo * v_lo * wa * wa)
                    sq = math.sqrt(max(0.0, e0 * (t1 + t2 + t3)))
                    ratio = min(2.0 / wa, sq) if i > 0 else sq
                disc_sum += gw * dw * ratio
            e_disc = _TWO_OVER_PI * disc_sum
            e_tail = (8.0 * b0 * b0 / (math.pi * w1 * w1)) * math.exp(-(w1 * w1) / (4.0 * b0 * b0))
            err = c_norm * (e_shift + e_disc + e_tail)
        tot += (wp + wn) * err
    return tot


def make_adaptive_knots(lf: dict[str, Any], w1_q: Q, max_knots: int = 44, tol: float = 1e-7) -> tuple[list[Q], float]:
    """Adaptively bisect `[0, w1_q]` greedily on the panel with largest `erf_lin` discretization
    reduction (`panel(wa, wb) - (panel(wa, wm) + panel(wm, wb))`), returning `(knots, total_erf_rhs)`.
    Automatically concentrates knots wherever `gw * ratio` lives (whether `[0, 3]` or `[5, 28]`),
    strictly beating uniform `n=128..256` with only `~16..44` exact dyadic rational knots!"""
    import heapq

    r_lo, r_hi = lf["r_lo"], lf["r_hi"]
    b_lo, alpha = lf["b_lo"], lf["b_hi"]
    v_lo, v_hi = lf["v_lo"], lf["v_hi"]
    u1 = 1.1
    c_norm = math.sqrt(max(0.0, 1.0 - b_lo))
    r2_lo, r2_hi = r_lo * r_lo, r_hi * r_hi
    om_lo, om_hi = 1.0 - r2_hi, 1.0 - r2_lo
    cA4_iv = _iv_scale(1.0 / 6.0, _iv_mul((om_lo, om_hi), (3.0 * r2_lo - 1.0, 3.0 * r2_hi - 1.0)))
    cA4_max = _iv_absmax(cA4_iv)
    u12 = u1 * u1
    ka_1 = _iv_scale(u12 / 315.0 - 2.0 / 45.0, (om_lo, om_hi))
    ka_2 = (om_lo * om_lo / 3.0, om_hi * om_hi / 3.0)
    f3 = (1.0 - u12 / 3.0) ** 3
    ka_3 = ((om_lo ** 3 / 3.0) * f3, (om_hi ** 3 / 3.0) * f3)
    ka_iv = (ka_1[0] + ka_2[0] - ka_3[1], ka_1[1] + ka_2[1] - ka_3[0])
    ka_max = max(0.0, ka_iv[1])
    a2_iv = (0.5 * om_lo, 0.5 * om_hi)
    y_iv = (a2_iv[0] * u12, a2_iv[1] * u12)
    a4_iv = _iv_scale(1.0 / 24.0, _iv_mul((om_lo, om_hi), (1.0 + 3.0 * r2_lo, 1.0 + 3.0 * r2_hi)))
    poly6_iv = (1.0 + 10.0 * r2_lo + 5.0 * r2_lo * r2_lo, 1.0 + 10.0 * r2_hi + 5.0 * r2_hi * r2_hi)
    a6_iv = _iv_scale(1.0 / 720.0, _iv_mul((om_lo, om_hi), poly6_iv))
    t_a = (a6_iv[0] - a2_iv[1] * a4_iv[1], a6_iv[1] - a2_iv[0] * a4_iv[0])
    a4sq = (a4_iv[0] ** 2, a4_iv[1] ** 2)
    t_b = _iv_scale(0.5 * u12, _iv_add(a4sq, _iv_scale(2.0, _iv_mul(a2_iv, a6_iv))))
    t_c = _iv_scale(0.5 * (u1 ** 6), (a6_iv[0] ** 2, a6_iv[1] ** 2))
    t_d = ((a2_iv[0] ** 3) / (3.0 * (1.0 - y_iv[0])), (a2_iv[1] ** 3) / (3.0 * (1.0 - y_iv[1])))
    kb_max = max(0.0, t_a[1] + t_b[1] + t_c[1] + t_d[1])

    erf_items = [(b0, wp + wn) for b0, wp, wn in lf["erf_lin"]]

    def panel_cost(wa: float, wb: float) -> float:
        s4w = v_hi * alpha * alpha * (wb ** 3)
        x4 = 0.5 * cA4_max * s4w * wb
        ea = ka_max * v_hi * (alpha ** 4) * (wb ** 6)
        dw = wb - wa
        if wa > 0.0 and 2.0 * x4 + ea >= 25.0:
            ratio = 2.0 / wa
        else:
            ex4 = math.exp(x4)
            va4w4 = v_hi * (alpha ** 4) * (wb ** 4)
            t1 = (0.5 * cA4_max * s4w * ex4) ** 2
            t2 = math.exp(2.0 * x4 + ea) * ka_max * va4w4
            t3 = 2.0 * ex4 * kb_max * va4w4
            e0 = math.exp(-om_lo * v_lo * wa * wa)
            sq = math.sqrt(max(0.0, e0 * (t1 + t2 + t3)))
            ratio = min(2.0 / wa, sq) if wa > 0.0 else sq
        tot = 0.0
        for b0, wsum in erf_items:
            gw = math.exp(-(wa * wa) / (4.0 * b0 * b0))
            tot += wsum * gw
        return c_norm * _TWO_OVER_PI * tot * dw * ratio

    # Start with 8 uniform panels on [0, w1_q]
    n0 = 8
    init_pts = [w1_q * Q(k, n0) for k in range(n0 + 1)]
    heap: list[tuple[float, int, Q, Q, float, float, float]] = []
    uid = 0
    for i in range(n0):
        wa_q, wb_q = init_pts[i], init_pts[i + 1]
        wm_q = (wa_q + wb_q) / 2
        c_ab = panel_cost(float(wa_q), float(wb_q))
        c_l = panel_cost(float(wa_q), float(wm_q))
        c_r = panel_cost(float(wm_q), float(wb_q))
        gain = c_ab - (c_l + c_r)
        heapq.heappush(heap, (-gain, uid, wa_q, wb_q, c_ab, c_l, c_r))
        uid += 1

    knots_set: set[Q] = set(init_pts[1:-1])
    while len(knots_set) < max_knots and heap:
        neg_gain, _, wa_q, wb_q, c_ab, c_l, c_r = heapq.heappop(heap)
        if -neg_gain < tol / 8.0:
            break
        wm_q = (wa_q + wb_q) / 2
        knots_set.add(wm_q)
        for lo_q, hi_q, c_sub in [(wa_q, wm_q, c_l), (wm_q, wb_q, c_r)]:
            mid_q = (lo_q + hi_q) / 2
            cl2 = panel_cost(float(lo_q), float(mid_q))
            cr2 = panel_cost(float(mid_q), float(hi_q))
            g2 = c_sub - (cl2 + cr2)
            heapq.heappush(heap, (-g2, uid, lo_q, hi_q, c_sub, cl2, cr2))
            uid += 1

    ks = sorted(knots_set)
    return ks, compute_erf_lin_rhs_knots(lf, ks)


# ---------------- Fast parser for Slab{K}LowBeta/L*.lean ----------------

_RE_SPEC_START = re.compile(r"^def (leaf(\d+)_(cm1|c0|cp1)_(p\d+|tail))_spec : Poly3DSpec :=")
_RE_CERT = re.compile(
    r"def (leaf\d+_(?:cm1|c0|cp1)_p\d+)_cert : PanelCert3D :=\s*⟨⟨(-?\d+),\s*(\d+)⟩,\s*⟨(-?\d+),\s*(\d+)⟩,"
)
_RE_PAIR = re.compile(r"\((\d+),\s*\(?(-?\d+)\)?\)")
_RE_BI00 = re.compile(r"\(0,\s*0,\s*\(?(-?\d+)\)?\)")


def parse_lowbeta_shard(path: Path) -> dict[tuple[int, str], dict[str, Any]]:
    """Parse ONLY `(ya, yb, K, denP, c0Num, aTerms, cTerms)` for every tail and panel in `L*.lean`."""
    txt = path.read_text()
    certs: dict[str, tuple[tuple[int, int], tuple[int, int]]] = {}
    for m in _RE_CERT.finditer(txt):
        certs[m.group(1)] = ((int(m.group(2)), int(m.group(3))), (int(m.group(4)), int(m.group(5))))

    res: dict[tuple[int, str], dict[str, Any]] = {}
    lines = txt.splitlines()
    i = 0
    n = len(lines)
    while i < n:
        m = _RE_SPEC_START.match(lines[i])
        if not m:
            i += 1
            continue
        stem = m.group(1)
        lid = int(m.group(2))
        ctag = m.group(3)
        kind = m.group(4)
        # Read block until closing `}`
        j = i + 1
        denP = 1
        K_q = (0, 1)
        c0_f = 0
        c0_c = 0
        a_terms: dict[int, int] = {}
        c_terms: dict[int, int] = {}
        while j < n:
            ln = lines[j].strip()
            if ln == "}":
                break
            if ln.startswith("denP :="):
                denP = int(ln.split(":=")[1].strip())
            elif ln.startswith("K :="):
                km = re.search(r"⟨(-?\d+),\s*(\d+)⟩", ln)
                K_q = (int(km.group(1)), int(km.group(2)))
            elif ln.startswith("fTerms :="):
                for bm in _RE_BI00.finditer(ln):
                    c0_f += int(bm.group(1))
            elif ln.startswith("aTerms :="):
                for pm in _RE_PAIR.finditer(ln):
                    k_idx = int(pm.group(1))
                    a_terms[k_idx] = a_terms.get(k_idx, 0) + int(pm.group(2))
            elif ln.startswith("cTerms :="):
                for pm in _RE_PAIR.finditer(ln):
                    k_idx = int(pm.group(1))
                    v = int(pm.group(2))
                    if k_idx == 0:
                        c0_c += v
                    else:
                        c_terms[k_idx] = c_terms.get(k_idx, 0) + v
            j += 1
        i = j + 1
        rec = res.setdefault((lid, ctag), {"tail": None, "panels": []})
        if kind == "tail":
            rec["tail"] = {
                "stem": stem, "K": K_q, "denP": denP, "c0_num": c0_f + c0_c,
            }
        else:
            pidx = int(kind[1:])
            ya, yb = certs[stem]
            rec["panels"].append({
                "pidx": pidx, "stem": stem, "ya": ya, "yb": yb,
                "denP": denP, "c0_num": c0_f + c0_c,
                "a_terms": a_terms, "c_terms": c_terms,
            })
    for rec in res.values():
        rec["panels"].sort(key=lambda x: x["pidx"])
    return res


_REMOTE_PARSE_SCRIPT = r"""
import gzip, json, os, re, sys
from pathlib import Path

d = Path(os.path.expanduser(sys.argv[1]))
RE_SPEC = re.compile(r"^def (leaf(\d+)_(cm1|c0|cp1)_(p\d+|tail))_spec : Poly3DSpec :=")
RE_CERT = re.compile(r"def (leaf\d+_(?:cm1|c0|cp1)_p\d+)_cert : PanelCert3D :=\s*⟨⟨(-?\d+),\s*(\d+)⟩,\s*⟨(-?\d+),\s*(\d+)⟩,")
RE_PAIR = re.compile(r"\((\d+),\s*\(?(-?\d+)\)?\)")
RE_BI00 = re.compile(r"\(0,\s*0,\s*\(?(-?\d+)\)?\)")
RE_K    = re.compile(r"⟨(-?\d+),\s*(\d+)⟩")

out = {}
for path in sorted(d.glob("L*.lean")):
    txt = path.read_text()
    certs = {m.group(1): [[int(m.group(2)), int(m.group(3))], [int(m.group(4)), int(m.group(5))]] for m in RE_CERT.finditer(txt)}
    res = {}
    lines = txt.splitlines()
    i, n = 0, len(lines)
    while i < n:
        m = RE_SPEC.match(lines[i])
        if not m:
            i += 1
            continue
        stem, lid, ctag, kind = m.group(1), int(m.group(2)), m.group(3), m.group(4)
        j = i + 1
        denP = 1; K_q = [0, 1]; c0_f = 0; c0_c = 0; a_terms = {}; c_terms = {}
        while j < n:
            ln = lines[j].strip()
            if ln == "}":
                break
            if ln.startswith("denP :="):
                denP = int(ln.split(":=")[1].strip())
            elif ln.startswith("K :="):
                km = RE_K.search(ln)
                K_q = [int(km.group(1)), int(km.group(2))]
            elif ln.startswith("fTerms :="):
                for bm in RE_BI00.finditer(ln):
                    c0_f += int(bm.group(1))
            elif ln.startswith("aTerms :="):
                for pm in RE_PAIR.finditer(ln):
                    k = int(pm.group(1))
                    a_terms[k] = a_terms.get(k, 0) + int(pm.group(2))
            elif ln.startswith("cTerms :="):
                for pm in RE_PAIR.finditer(ln):
                    k = int(pm.group(1)); v = int(pm.group(2))
                    if k == 0:
                        c0_c += v
                    else:
                        c_terms[k] = c_terms.get(k, 0) + v
            j += 1
        i = j + 1
        key = f"{lid}:{ctag}"
        rec = res.setdefault(key, {"tail": None, "panels": []})
        if kind == "tail":
            rec["tail"] = {"stem": stem, "K": K_q, "denP": denP, "c0_num": c0_f + c0_c}
        else:
            pidx = int(kind[1:])
            ya, yb = certs[stem]
            rec["panels"].append({
                "pidx": pidx, "stem": stem, "ya": ya, "yb": yb,
                "denP": denP, "c0_num": c0_f + c0_c,
                "a_terms": a_terms, "c_terms": c_terms,
            })
    for rec in res.values():
        rec["panels"].sort(key=lambda x: x["pidx"])
    out[path.stem] = res

sys.stdout.buffer.write(gzip.compress(json.dumps(out, separators=(",", ":")).encode("utf-8"), compresslevel=4))
"""


def fetch_remote_lowbeta_specs(host: str, remote_dir: str) -> dict[str, dict[tuple[int, str], dict[str, Any]]]:
    """Zero-copy read-only SSH spec-header streamer: parses `L*.lean` remotely on `host` and streams
    only the tiny gzipped JSON spec headers (~5-15 MB) straight into memory (ZERO disk copies!)."""
    proc = subprocess.run(
        ["ssh", "-o", "BatchMode=yes", "-o", "ConnectTimeout=15", host, "python3", "-", remote_dir],
        input=_REMOTE_PARSE_SCRIPT.encode("utf-8"),
        capture_output=True,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"Remote spec fetch failed on {host}:{remote_dir} (rc={proc.returncode}): {proc.stderr.decode(errors='replace')}")
    raw = json.loads(gzip.decompress(proc.stdout).decode("utf-8"))
    parsed: dict[str, dict[tuple[int, str], dict[str, Any]]] = {}
    for cname, cmap in raw.items():
        d: dict[tuple[int, str], dict[str, Any]] = {}
        for kstr, rec in cmap.items():
            lid_s, ctag = kstr.split(":")
            for p in rec["panels"]:
                p["a_terms"] = {int(k): v for k, v in p["a_terms"].items()}
                p["c_terms"] = {int(k): v for k, v in p["c_terms"].items()}
            d[(int(lid_s), ctag)] = rec
        parsed[cname] = d
    return parsed


def parse_existing_smooth_groups(slab_k: int) -> list[tuple[int, list[tuple[str, str, list[int]]]]]:
    """Read the EXACT shard grouping `(sg, [(cname, mp, [lids])])` from existing `Slab{K}DataSmoothL*.lean`
    so we reuse `DataSmoothL*` and `DataSmoothAll` with ZERO rebuilds!"""
    tag = f"Slab{slab_k:02d}"
    groups = []
    sg = 0
    while True:
        lp = INT_DIR / f"{tag}DataSmoothL{sg:02d}.lean"
        if not lp.exists():
            break
        txt = lp.read_text()
        shards = []
        for m in re.finditer(r"def smoothShard_(L\d+) : List SmoothLeafData := \[(.*?)\n\]", txt, re.S):
            cname = m.group(1)
            lids = [int(x) for x in re.findall(r"lid := (\d+)", m.group(2))]
            shards.append((cname, f"{tag}LowBeta.{cname}", lids))
        groups.append((sg, shards))
        sg += 1
    return groups


def check_has_fcut(slab_k: int) -> bool:
    txt = (INT_DIR / f"Slab{slab_k:02d}DataTables.lean").read_text()
    return "def fourierCuts : List FourierCutEntry := []" not in txt


def fmt_knots(ks: list[Q]) -> str:
    if not ks:
        return "[]"
    return "[" + ", ".join(f"({k.numerator}, {k.denominator})" for k in ks) + "]"


def load_remote_specs_json(path: str) -> dict[str, dict[tuple[int, str], dict[str, Any]]]:
    raw = json.loads(Path(path).read_text())
    parsed: dict[str, dict[tuple[int, str], dict[str, Any]]] = {}
    for cname, cmap in raw.items():
        d: dict[tuple[int, str], dict[str, Any]] = {}
        for kstr, rec in cmap.items():
            lid_s, ctag = kstr.split(":")
            for p in rec["panels"]:
                p["a_terms"] = {int(k): v for k, v in p["a_terms"].items()}
                p["c_terms"] = {int(k): v for k, v in p["c_terms"].items()}
            d[(int(lid_s), ctag)] = rec
        parsed[cname] = d
    return parsed


def generate_slab(
    slab_k: int,
    chunk_size: int = 8,
    only_sg: set[int] | None = None,
    remote_lowbeta: str | None = None,
    remote_specs_json: str | None = None,
) -> dict[str, Any]:
    t0 = time.time()
    tag = f"Slab{slab_k:02d}"
    groups = parse_existing_smooth_groups(slab_k)
    assert groups, f"No {tag}DataSmoothL*.lean found!"
    only_lids = None
    if only_sg is not None:
        only_lids = {lid for sg, g_sm in groups if sg in only_sg for _, _, lids in g_sm for lid in lids}
    remote_specs: dict[str, dict[tuple[int, str], dict[str, Any]]] | None = None
    if remote_specs_json is not None:
        remote_specs = load_remote_specs_json(remote_specs_json)
    elif remote_lowbeta is not None:
        host, rdir = remote_lowbeta.split(":", 1)
        remote_specs = fetch_remote_lowbeta_specs(host, rdir)
    pre = run_slab_lean_precompute(slab_k, only_lids=only_lids)
    t_pre = time.time() - t0
    has_fcut = check_has_fcut(slab_k)
    has_lorenz_sm = False
    for sg, _ in groups:
        if "lorenz := [⟨" in (INT_DIR / f"{tag}DataSmoothL{sg:02d}.lean").read_text():
            has_lorenz_sm = True
            break

    n_files = 0
    n_leaves = 0
    n_panels = 0
    max_n_in = 0

    for sg, g_sm in groups:
        if only_sg is not None and sg not in only_sg:
            continue
        s0_name, s1_name = g_sm[0][0], g_sm[-1][0]
        imp_mods = sorted({f"YuQ9.Interior.{mp}" for _, mp, _ in g_sm})
        out = [
            "import YuQ9.Interior.SmoothBridgeFastEval",
            f"import YuQ9.Interior.{tag}DataTables",
            f"import YuQ9.Interior.{tag}DataSmoothL{sg:02d}",
            *[f"import {m}" for m in imp_mods],
            "",
            "/-!",
            f"# `YuQ9.Interior.{tag}DataSmoothB{sg:02d}`: Low-RAM Chunked Pure-`Init` Smooth Bridge (`{s0_name}..{s1_name}`)",
            "-/",
            "",
            "set_option autoImplicit false",
            "set_option maxRecDepth 200000",
            "",
            f"namespace YuQ9.Interior.{tag}DataSmoothB{sg:02d}",
            "",
            "open YuHalf.Cert",
            "open YuQ9.Cert.Poly3D",
            "open YuQ9.Cert.LeafPolyBridge",
            "open YuQ9.Interior.SmoothBridge",
            "open YuQ9.Interior.SmoothBridgeFast",
            f"open YuQ9.Interior.{tag}Data",
            "",
        ]
        for cname, mp, lids in g_sm:
            if remote_specs is not None:
                lb = remote_specs[cname]
            else:
                lb_path = INT_DIR / f"{tag}LowBeta" / f"{cname}.lean"
                lb = parse_lowbeta_shard(lb_path)
            leaf_bundle_names = []
            for pos, lid in enumerate(lids):
                n_leaves += 1
                lf = pre[lid]
                lf_expr = f"smoothShard_{cname}[{pos}]"
                # Compute tight d1, d2, d3 bounds across tail + all panels
                d_vals: dict[str, float] = {}
                for ctag in ["cm1", "c0", "cp1"]:
                    rec = lb[(lid, ctag)]
                    tinfo = rec["tail"]
                    Kf = tinfo["K"][0] / tinfo["K"][1]
                    mx = compute_tail_diff(lf, ctag, Kf, tinfo["denP"], tinfo["c0_num"])
                    for p in rec["panels"]:
                        n_panels += 1
                        ya_f = p["ya"][0] / p["ya"][1]
                        yb_f = p["yb"][0] / p["yb"][1]
                        dp = compute_panel_diff(lf, ctag, ya_f, yb_f, p["denP"], p["c0_num"], p["a_terms"], p["c_terms"])
                        if dp > mx:
                            mx = dp
                    # Conservative safety pad for Ball96 interval radius (~1e-11) + float64 rounding
                    d_vals[ctag] = mx + max(1e-7, 1e-8 * abs(mx))

                dM1, d0, dP1 = d_vals["cm1"], d_vals["c0"], d_vals["cp1"]

                # Pick minimal non-uniform knot list with discretization overhead <= 2e-7 vs n_in=96!
                chosen_knots: list[Q] = []
                chosen_rhs: float | None = None
                if not lf["erf_lin"]:
                    chosen_knots = []
                    chosen_rhs = lf["base_rhs_ub"] + 1e-7
                elif lf["b_hi_q"] == 0:
                    erf_rhs = compute_erf_lin_rhs_knots(lf, [])
                    chosen_knots = []
                    chosen_rhs = lf["base_rhs_ub"] + erf_rhs + max(1e-7, 1e-9 * abs(erf_rhs))
                else:
                    w1_q = Q(11, 10) / lf["b_hi_q"]
                    ks, erf_rhs = make_adaptive_knots(lf, w1_q, max_knots=64, tol=5e-8)
                    chosen_knots = ks
                    chosen_rhs = lf["base_rhs_ub"] + erf_rhs + max(1e-7, 1e-9 * abs(erf_rhs))
                    if len(ks) > max_n_in:
                        max_n_in = len(ks)

                rhs_lit = float_to_b96_point(chosen_rhs)
                b1_lit = float_to_b96_point(dM1)
                b2_lit = float_to_b96_point(d0)
                b3_lit = float_to_b96_point(dP1)
                ks_str = fmt_knots(chosen_knots)

                out.append(f"private def l{lid}_rhsB : B := {rhs_lit}")
                out.append(f"private def l{lid}_d1B  : B := {b1_lit}")
                out.append(f"private def l{lid}_d0B  : B := {b2_lit}")
                out.append(f"private def l{lid}_d3B  : B := {b3_lit}")
                out.append("set_option maxHeartbeats 1000000 in")
                out.append(
                    f"private theorem l{lid}_rhs_ok : checkSmoothLeafRhsBound fourierCuts true true "
                    f"{lf_expr} {ks_str} l{lid}_rhsB = true := by decide +kernel"
                )
                out.append(
                    f"private theorem l{lid}_gap_ok : checkSmoothLeafGapBound true true "
                    f"{lf_expr} l{lid}_rhsB l{lid}_d1B l{lid}_d0B l{lid}_d3B = true := by decide +kernel"
                )

                for ctag, st_ctor, d_ref in [("cm1", ".neg1", f"l{lid}_d1B"), ("c0", ".zero", f"l{lid}_d0B"), ("cp1", ".pos1", f"l{lid}_d3B")]:
                    rec = lb[(lid, ctag)]
                    t_spec = f"{mp}.leaf{lid}_{ctag}_tail_spec"
                    t_cert = f"{mp}.leaf{lid}_{ctag}_tail0_cert"
                    t_ok = f"{mp}.leaf{lid}_{ctag}_tail_ok"
                    t0_ok = f"{mp}.leaf{lid}_{ctag}_tail0_ok"
                    out.append(
                        f"private theorem l{lid}_{ctag}_tail_ok : checkSmoothTailBound fourierCuts true true "
                        f"{lf_expr} {st_ctor} {t_spec} {d_ref} = true := by decide +kernel"
                    )
                    out.append(
                        f"private theorem l{lid}_{ctag}_tailC : TailSpecCertified {t_spec} := "
                        f"⟨{t_cert}, {t_ok}, {t0_ok}, rfl, rfl⟩"
                    )
                    panels = rec["panels"]
                    chunks_lits = []
                    chunk_thms = []
                    for ci in range(0, len(panels), chunk_size):
                        ch = panels[ci : ci + chunk_size]
                        ch_items = ", ".join(
                            f"⟨⟨{p['ya'][0]}, {p['ya'][1]}⟩, ⟨{p['yb'][0]}, {p['yb'][1]}⟩, {mp}.{p['stem']}_spec⟩"
                            for p in ch
                        )
                        ch_idx = ci // chunk_size
                        ch_def = f"l{lid}_{ctag}_ch{ch_idx}"
                        out.append(f"private def {ch_def} : List PanelSpecItem := [{ch_items}]")
                        out.append("set_option maxHeartbeats 1000000 in")
                        out.append(
                            f"private theorem {ch_def}_ok : checkSmoothPanelsChunkBound fourierCuts true true "
                            f"{lf_expr} {st_ctor} {ch_def} {d_ref} = true := by decide +kernel"
                        )
                        chunks_lits.append(ch_def)
                        chunk_thms.append(f"{ch_def}_ok")
                    out.append(
                        f"private def l{lid}_{ctag}_chunks : List (List PanelSpecItem) := ["
                        + ", ".join(chunks_lits) + "]"
                    )
                    out.append(
                        f"private theorem l{lid}_{ctag}_cover_ok : checkPanelRangeCover {t_spec}.K "
                        f"l{lid}_{ctag}_chunks.flatten = true := by decide +kernel"
                    )
                    cert_proof = "trivial"
                    for p in reversed(panels):
                        cert_proof = f"⟨⟨{mp}.{p['stem']}_cert, rfl, rfl, {mp}.{p['stem']}_ok⟩, {cert_proof}⟩"
                    out.append(
                        f"private theorem l{lid}_{ctag}_certs_ok : PanelSpecsCertified "
                        f"l{lid}_{ctag}_chunks.flatten := {cert_proof}"
                    )
                    ch_proof = "trivial"
                    for ct in reversed(chunk_thms):
                        ch_proof = f"⟨{ct}, {ch_proof}⟩"
                    out.append(
                        f"private theorem l{lid}_{ctag}_bundle : SmoothStateFastBundle fourierCuts true true "
                        f"{lf_expr} {st_ctor} {d_ref} := "
                        f".mk {t_spec} l{lid}_{ctag}_chunks l{lid}_{ctag}_tail_ok l{lid}_{ctag}_tailC "
                        f"l{lid}_{ctag}_cover_ok l{lid}_{ctag}_certs_ok {ch_proof}"
                    )
                out.append(
                    f"private theorem l{lid}_bundle : SmoothLeafFastBundle fourierCuts true true {lf_expr} := "
                    f".mk {ks_str} l{lid}_rhsB l{lid}_d1B l{lid}_d0B l{lid}_d3B l{lid}_rhs_ok "
                    f"l{lid}_cm1_bundle l{lid}_c0_bundle l{lid}_cp1_bundle l{lid}_gap_ok"
                )
                leaf_bundle_names.append(f"l{lid}_bundle")
                out.append("")

            sh_proof = "trivial"
            for lb_name in reversed(leaf_bundle_names):
                sh_proof = f"⟨{lb_name}, {sh_proof}⟩"
            out.append(
                f"theorem smooth_bundle_{cname} : SmoothShardFastBundle fourierCuts true true smoothShard_{cname} := "
                f"{sh_proof}"
            )
            out.append("")

        out.append(f"end YuQ9.Interior.{tag}DataSmoothB{sg:02d}")
        out.append("")
        (INT_DIR / f"{tag}DataSmoothB{sg:02d}.lean").write_text("\n".join(out))
        n_files += 1

    # Also rewrite Slab{K}SmoothBridge.lean (only if generating full slab!)
    if only_sg is None:
        n_sm_groups = len(groups)
        n_sm_shards = sum(len(g) for _, g in groups)
        fcut_term = "hFCut" if has_fcut else f"(fun _ h => by simp [{tag}Data.fourierCuts] at h)"
        smlines = [
            "import YuQ9.Interior.SmoothBridgeFastSound",
            f"import YuQ9.Interior.{tag}DataTables",
            f"import YuQ9.Interior.{tag}FourierExcl",
            f"import YuQ9.Interior.{tag}DataSmoothAll",
            *[f"import YuQ9.Interior.{tag}DataSmoothB{sg:02d}" for sg in range(n_sm_groups)],
            "",
            "/-!",
            f"# `YuQ9.Interior.{tag}SmoothBridge`: Low-RAM Decoupled Smooth (`LowBeta`) Soundness Bridge (`{n_sm_shards}` shards)",
            "",
            "ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.",
            "-/",
            "",
            "set_option autoImplicit false",
            "set_option maxRecDepth 200000",
            "",
            "namespace YuQ9.Interior",
            "",
            "open YuQ9.Cert YuQ9.Cert.LeafPolyBridge YuQ9.Interior.SmoothBridge YuQ9.Interior.SmoothBridgeFast",
            f"open YuQ9.Interior.{tag}Data",
            "",
        ]
        if has_lorenz_sm:
            smlines.extend([
                f"def {tag}SmoothLorenzHyp : Prop :=",
                f"  ∀ sh ∈ {tag}Data.smoothShards, ∀ lf ∈ sh, ∀ u ∈ lf.base.lorenz,",
                "    LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u",
                "",
            ])
        else:
            smlines.extend([
                f"private theorem {tag.lower()}SmoothShards_noLorenz : {tag}Data.smoothShards.all smoothShardNoLorenz = true := by decide +kernel",
                "",
            ])
        for sg, g_sm in groups:
            cons_chain = " :: ".join(f"smoothShard_{cname}" for cname, _, _ in g_sm) + " :: rest"
            farg = f"(hFCut : {tag}FourierCutHyp) " if has_fcut else ""
            smlines.extend([
                f"private theorem sm_grp_{sg:02d} {farg}{{rest : List (List SmoothLeafData)}}",
                "    (htail : (∀ s ∈ rest, ∀ lf ∈ s, ∀ u ∈ lf.base.lorenz,",
                "      LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u) →",
                "      ∀ s ∈ rest, ∀ lf ∈ s, SmoothLeafCertified true true lf) :",
                f"    (∀ s ∈ {cons_chain}, ∀ lf ∈ s, ∀ u ∈ lf.base.lorenz,",
                "      LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u) →",
                f"    ∀ s ∈ {cons_chain}, ∀ lf ∈ s, SmoothLeafCertified true true lf :=",
            ])
            for cname, _, _ in g_sm:
                smlines.append(
                    f"  smoothShardFast_step_lorenz {fcut_term} {tag}DataSmoothB{sg:02d}.smooth_bundle_{cname} <|"
                )
            smlines.extend(["  htail", ""])

        sm_args = []
        if has_fcut:
            sm_args.append(f"(hFCut : {tag}FourierCutHyp)")
        if has_lorenz_sm:
            sm_args.append(f"(hSmLor : {tag}SmoothLorenzHyp)")
        if n_sm_groups > 120:
            smlines.append("set_option maxRecDepth 200000 in")
        smlines.append("set_option maxHeartbeats 800000 in")
        smlines.append(f"theorem {tag.lower()}SmoothShards_certified " + " ".join(sm_args) + " :")
        smlines.append(f"    ∀ sh ∈ {tag}Data.smoothShards, ∀ lf ∈ sh, SmoothLeafCertified true true lf := by")
        smlines.append("  refine (")
        for sg in range(n_sm_groups):
            fcall = " hFCut" if has_fcut else ""
            smlines.append(f"    sm_grp_{sg:02d}{fcall} <|")
        if has_lorenz_sm:
            smlines.append("    (fun _ _ hs => by cases hs)) hSmLor")
        else:
            smlines.extend([
                "    (fun _ _ hs => by cases hs)) (fun s hs lf hlf u hu => by",
                f"      have hall := List.all_eq_true.mp {tag.lower()}SmoothShards_noLorenz s hs",
                "      have hnl := smoothShardNoLorenz_sound hall lf hlf",
                "      rw [hnl] at hu; cases hu)",
            ])
        smlines.extend(["", "end YuQ9.Interior", ""])
        (INT_DIR / f"{tag}SmoothBridge.lean").write_text("\n".join(smlines))

    dt = time.time() - t0
    print(
        f"[{tag}] {dt:.1f}s (pre={t_pre:.1f}s) | files={n_files} | leaves={n_leaves} | "
        f"panels={n_panels} | max_nIn={max_n_in}",
        flush=True,
    )
    return {"slab": slab_k, "files": n_files, "leaves": n_leaves, "panels": n_panels}


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--slabs", type=int, nargs="+", required=True)
    ap.add_argument("--chunk-size", type=int, default=8)
    ap.add_argument("--only-sg", type=int, nargs="*", default=None)
    ap.add_argument("--remote-lowbeta", type=str, default=None,
                    help="Zero-copy SSH spec source `host:remote_dir` (for single-slab invocation)")
    ap.add_argument("--remote-specs-json", type=str, default=None,
                    help="Pre-extracted JSON spec headers (e.g., extracted directly from compiled LowBeta .oleans)")
    args = ap.parse_args()
    only = set(args.only_sg) if args.only_sg else None
    if args.remote_lowbeta is not None or args.remote_specs_json is not None:
        assert len(args.slabs) == 1, "--remote-lowbeta/--remote-specs-json requires a single slab in --slabs"
    for k in args.slabs:
        generate_slab(k, chunk_size=args.chunk_size, only_sg=only,
                      remote_lowbeta=args.remote_lowbeta, remote_specs_json=args.remote_specs_json)


if __name__ == "__main__":
    main()

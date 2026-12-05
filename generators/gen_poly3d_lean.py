#!/usr/bin/env python3
# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Production Poly3D Certificate Generator & Lean Exporter for YuQ9.

Converts Track B1's affine (a, b, y) states into 100% pure-Init `Poly3DSpec` /
`Poly3DCert` Lean 4 certificates checked by `YuQ9.Cert.Poly3DKernel.checkPoly3D`,
with bit-exact Python kernel self-verification before emitting Lean.

Usage:
  OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 RAYON_NUM_THREADS=1 \
    python3 generators/gen_poly3d_lean.py --leaf-id 174553 --out YuQ9/Cert/Poly3DPilot.lean

  OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 RAYON_NUM_THREADS=1 \
    python3 generators/gen_poly3d_lean.py \
      --cover refs/q9_audit_bundle/exterior_w1_mid_cover.json \
      --workers 8 --stats-out /path/to/stats.json
"""
from __future__ import annotations

import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("RAYON_NUM_THREADS", "1")

import argparse
import concurrent.futures
import gzip
import json
import math
import sys
import time
from dataclasses import dataclass, field
from fractions import Fraction as Q
from math import comb, gcd, isqrt, lcm
from pathlib import Path
from typing import Any, Sequence

import numpy as np

GEN_DIR = Path(__file__).resolve().parent
if str(GEN_DIR) not in sys.path:
    sys.path.insert(0, str(GEN_DIR))

from sos3d_geom import (
    BASE_TRIANGLE,
    Line,
    Point,
    Polygon,
    Triangle,
    clip_polygon_halfplane,
    eval_line,
)
from sos3d_poly import (
    LeafAffineState,
    Poly1D,
    Poly2D,
    add_linear_to_poly2d,
    add_poly1d,
    add_poly2d,
    expand_shifted_poly1d,
    extract_leaf_affine,
    tri_monomial_index,
)
from sos3d_exact_sos import (
    ExactSOS3DEngine,
    _classify_hinges_on_poly,
    _solve_opt_theta_dual,
)

# ============================================================================
# 1. Exact Data Structures Mirroring YuQ9/Cert/Poly3DDefs.lean
# ============================================================================

@dataclass(frozen=True)
class RatQ:
    num: int
    den: int

    def to_q(self) -> Q:
        return Q(self.num, self.den)

    @staticmethod
    def from_q(q: Q) -> "RatQ":
        return RatQ(q.numerator, q.denominator)


@dataclass(frozen=True)
class LineI:
    c0: int
    ca: int
    cb: int

    def neg(self) -> "LineI":
        return LineI(-self.c0, -self.ca, -self.cb)

    def to_q(self) -> Line:
        return (Q(self.c0), Q(self.ca), Q(self.cb))


@dataclass(frozen=True)
class TriI:
    den: int
    a0: int
    b0: int
    a1: int
    b1: int
    a2: int
    b2: int

    def to_triangle(self) -> Triangle:
        return (
            (Q(self.a0, self.den), Q(self.b0, self.den)),
            (Q(self.a1, self.den), Q(self.b1, self.den)),
            (Q(self.a2, self.den), Q(self.b2, self.den)),
        )


@dataclass(frozen=True)
class HingeSpec:
    line: LineI
    wNum: int
    wDen: int


@dataclass(frozen=True)
class Ep3Spec:
    t: RatQ
    wNum: int
    wDen: int


@dataclass(frozen=True)
class RhcSpec:
    line: LineI
    rDen: int
    wNum: int
    wDen: int


@dataclass
class Poly3DSpec:
    denP: int
    K: RatQ
    fTerms: list[tuple[int, int, int]]
    aTerms: list[tuple[int, int]]
    bTerms: list[tuple[int, int]]
    cTerms: list[tuple[int, int]]
    hinges: list[HingeSpec]
    ep3s: list[Ep3Spec]
    rhcs: list[RhcSpec]


@dataclass
class LeafMinorant:
    thetaDen: int
    thetaH: list[int]
    thetaE: list[int]
    rhcS: list[RatQ]


@dataclass
class Q0Sq:
    d: int
    packed: int


@dataclass
class QsSq:
    d: int
    packed: int


@dataclass
class Q2DSq:
    d: int
    packed: int


@dataclass
class BernCert:
    truncBits: int
    ctxBits: int


@dataclass
class SOSCert:
    truncBits: int
    ctxBits: int
    pBits: int
    dShift: int
    q0: list[Q0Sq]
    qs: list[QsSq]
    quv: list[Q2DSq]
    qvw: list[Q2DSq]
    qwu: list[Q2DSq]


# TriTree variants
@dataclass
class TriCutY:
    ym: RatQ
    lo: Any
    hi: Any


@dataclass
class TriBisect:
    edge: int
    l: Any
    r: Any


@dataclass
class TriLeafBern:
    cert: BernCert


@dataclass
class TriLeafSOS:
    cert: SOSCert


# SplitTree variants
@dataclass
class SplitCutLine:
    L: LineI
    pos: Any
    neg: Any


@dataclass
class SplitCutY:
    t: RatQ
    lo: Any
    hi: Any


@dataclass
class SplitTriNode:
    T: TriI
    i0: int
    i1: int
    i2: int
    minor: LeafMinorant
    sub: Any


@dataclass
class Poly3DCert:
    specT: Poly3DSpec
    tree: Any


@dataclass
class PanelCert3D:
    ya: RatQ
    yb: RatQ
    specT: Poly3DSpec
    tree: Any


BASE_LINES: list[LineI] = [
    LineI(0, 0, 1),
    LineI(1, -1, -1),
    LineI(1, 1, -1),
]


# ============================================================================
# 2. Bit-Exact Python Mirror of Poly3DKernel / Poly3DSOS
# ============================================================================

def tri_det(T: TriI) -> int:
    return (T.a1 - T.a0) * (T.b2 - T.b0) - (T.b1 - T.b0) * (T.a2 - T.a0)


def tri_edge0(T: TriI) -> LineI:
    return LineI(T.a1 * T.b2 - T.b1 * T.a2, (T.b1 - T.b2) * T.den, (T.a2 - T.a1) * T.den)


def tri_edge1(T: TriI) -> LineI:
    return LineI(T.a2 * T.b0 - T.b2 * T.a0, (T.b2 - T.b0) * T.den, (T.a0 - T.a2) * T.den)


def tri_edge2(T: TriI) -> LineI:
    return LineI(T.a0 * T.b1 - T.b0 * T.a1, (T.b0 - T.b1) * T.den, (T.a1 - T.a0) * T.den)


def is_pos_mul(E: LineI, L: LineI) -> bool:
    return (
        E.c0 * L.ca == E.ca * L.c0
        and E.c0 * L.cb == E.cb * L.c0
        and E.ca * L.cb == E.cb * L.ca
        and (E.c0 * L.c0 + E.ca * L.ca + E.cb * L.cb) > 0
    )


def bisect_tri(T: TriI, edge: int) -> tuple[TriI, TriI]:
    d2 = T.den + T.den
    a0_2, b0_2 = T.a0 + T.a0, T.b0 + T.b0
    a1_2, b1_2 = T.a1 + T.a1, T.b1 + T.b1
    a2_2, b2_2 = T.a2 + T.a2, T.b2 + T.b2
    if edge == 0:
        ma, mb = T.a0 + T.a1, T.b0 + T.b1
        return (TriI(d2, a0_2, b0_2, ma, mb, a2_2, b2_2), TriI(d2, ma, mb, a1_2, b1_2, a2_2, b2_2))
    if edge == 1:
        ma, mb = T.a1 + T.a2, T.b1 + T.b2
        return (TriI(d2, a0_2, b0_2, a1_2, b1_2, ma, mb), TriI(d2, a0_2, b0_2, ma, mb, a2_2, b2_2))
    ma, mb = T.a2 + T.a0, T.b2 + T.b0
    return (TriI(d2, ma, mb, a1_2, b1_2, a2_2, b2_2), TriI(d2, a0_2, b0_2, a1_2, b1_2, ma, mb))


def fterms_to_dense(terms: Sequence[tuple[int, int, int]]) -> list[list[int]]:
    rows: list[list[int]] = []
    for ia, ib, c in terms:
        if c == 0:
            continue
        while len(rows) <= ib:
            rows.append([])
        row = rows[ib]
        while len(row) <= ia:
            row.append(0)
        row[ia] += c
    return rows


def yterms_to_dense(terms: Sequence[tuple[int, int]]) -> list[int]:
    out: list[int] = []
    for iy, c in terms:
        if c == 0:
            continue
        while len(out) <= iy:
            out.append(0)
        out[iy] += c
    return out


def get1d(p: Sequence[int], k: int) -> int:
    return p[k] if k < len(p) else 0


def get2d(P: Sequence[Sequence[int]], ia: int, ib: int) -> int:
    if ib < len(P):
        row = P[ib]
        if ia < len(row):
            return row[ia]
    return 0


def add1d(p: list[int], q: list[int]) -> list[int]:
    n = max(len(p), len(q))
    return [get1d(p, i) + get1d(q, i) for i in range(n)]


def scale1d(c: int, p: list[int]) -> list[int]:
    return [c * x for x in p]


def add_monom1d(p: list[int], iy: int, c: int) -> list[int]:
    if c == 0:
        return list(p)
    out = list(p)
    while len(out) <= iy:
        out.append(0)
    out[iy] += c
    return out


def add_monom2d(P: list[list[int]], ia: int, ib: int, c: int) -> list[list[int]]:
    if c == 0:
        return [list(r) for r in P]
    out = [list(r) for r in P]
    while len(out) <= ib:
        out.append([])
    while len(out[ib]) <= ia:
        out[ib].append(0)
    out[ib][ia] += c
    return out


def scale2d(c: int, P: list[list[int]]) -> list[list[int]]:
    return [[c * x for x in r] for r in P]


def mul_lin1d(p: list[int], c0: int, c1: int) -> list[int]:
    if not p:
        return []
    out = [0] * (len(p) + 1)
    for i, v in enumerate(p):
        out[i] += c0 * v
        out[i + 1] += c1 * v
    return out


def mul_lin2d(P: list[list[int]], c0: int, cv: int, cw: int) -> list[list[int]]:
    if not P:
        return []
    out: list[list[int]] = []
    for ib in range(len(P) + 1):
        r_cur = mul_lin1d(P[ib], c0, cv) if ib < len(P) else []
        r_prev = scale1d(cw, P[ib - 1]) if ib > 0 else []
        out.append(add1d(r_cur, r_prev))
    return out


def add2d(P: list[list[int]], Qp: list[list[int]]) -> list[list[int]]:
    n = max(len(P), len(Qp))
    return [add1d(P[i] if i < len(P) else [], Qp[i] if i < len(Qp) else []) for i in range(n)]


def expand_1d_hom(p: list[int], c0: int, c1: int, den: int, max_deg: int) -> list[int]:
    top = get1d(p, max_deg)
    acc: list[int] = [] if top == 0 else [top]
    d_pow = den
    for k in range(max_deg - 1, -1, -1):
        ck = get1d(p, k) * d_pow
        if not acc:
            acc = [] if ck == 0 else [ck]
        else:
            acc = mul_lin1d(acc, c0, c1)
            acc[0] += ck
        d_pow *= den
    return acc


def expand_row_2d_hom(row: list[int], a0: int, da1: int, da2: int, den_v: int, deg: int) -> list[list[int]]:
    top = get1d(row, deg)
    acc: list[list[int]] = [] if top == 0 else [[top]]
    d_pow = den_v
    for k in range(deg - 1, -1, -1):
        ck = get1d(row, k) * d_pow
        if not acc:
            acc = [] if ck == 0 else [[ck]]
        else:
            acc = mul_lin2d(acc, a0, da1, da2)
            if not acc:
                acc = [[ck]]
            else:
                if not acc[0]:
                    acc[0] = [ck]
                else:
                    acc[0][0] += ck
        d_pow *= den_v
    return acc


def expand_f2d_hom(F: list[list[int]], T: TriI) -> list[list[int]]:
    da1, da2 = T.a1 - T.a0, T.a2 - T.a0
    db1, db2 = T.b1 - T.b0, T.b2 - T.b0
    row8 = F[8] if 8 < len(F) else []
    c8 = get1d(row8, 0)
    acc: list[list[int]] = [] if c8 == 0 else [[c8]]
    for q in range(7, -1, -1):
        row_q = F[q] if q < len(F) else []
        Qq = expand_row_2d_hom(row_q, T.a0, da1, da2, T.den, 8 - q)
        if not acc:
            acc = Qq
        else:
            acc = add2d(mul_lin2d(acc, T.b0, db1, db2), Qq)
    return acc


def trunc_f2d(Fvw: list[list[int]], D1: int, trunc_bits: int) -> list[list[int]]:
    return [[(c << trunc_bits) // D1 for c in r] for r in Fvw]


def fold_hinges(
    F0: list[list[int]], den0: int, hinges: Sequence[HingeSpec], theta_den: int, theta_h: Sequence[int]
) -> tuple[list[list[int]], int]:
    assert theta_den > 0 and len(hinges) == len(theta_h)
    F, d = F0, den0
    for h, th in zip(hinges, theta_h):
        assert h.wDen > 0 and 0 <= th <= theta_den
        if th == 0 or h.wNum == 0:
            continue
        dh = h.wDen * theta_den
        g = gcd(d, dh)
        sF = dh // g
        sH = d // g
        d = d * sF
        if sF != 1:
            F = scale2d(sF, F)
        fac = h.wNum * th * sH
        F = add_monom2d(F, 0, 0, fac * h.line.c0)
        F = add_monom2d(F, 1, 0, fac * h.line.ca)
        F = add_monom2d(F, 0, 1, fac * h.line.cb)
    return F, d


def eval_line_at_verts(L: LineI, T: TriI) -> tuple[int, int, int]:
    c0d = L.c0 * T.den
    return (
        c0d + L.ca * T.a0 + L.cb * T.b0,
        c0d + L.ca * T.a1 + L.cb * T.b1,
        c0d + L.ca * T.a2 + L.cb * T.b2,
    )


def fold_rhcs(
    F0: list[list[int]], den0: int, T: TriI, rhcs: Sequence[RhcSpec], rhc_s: Sequence[RatQ]
) -> tuple[list[list[int]], int]:
    assert len(rhcs) == len(rhc_s)
    F, d = F0, den0
    for r, s in zip(rhcs, rhc_s):
        assert r.rDen > 0 and r.wDen > 0 and s.den > 0 and s.num >= 0
        if r.wNum == 0:
            continue
        v0, v1, v2 = eval_line_at_verts(r.line, T)
        if s.num == 0:
            assert v0 <= 0 and v1 <= 0 and v2 <= 0
            continue
        sN = s.num
        sd2 = s.den * s.den
        rhs_shift = r.rDen * sN * sN * T.den
        assert v0 * sd2 + rhs_shift >= 0 and v1 * sd2 + rhs_shift >= 0 and v2 * sd2 + rhs_shift >= 0
        dr = 2 * r.wDen * r.rDen * sN * s.den
        g = gcd(d, dr)
        sF = dr // g
        sR = d // g
        d = d * sF
        if sF != 1:
            F = scale2d(sF, F)
        fac = r.wNum * sR
        F = add_monom2d(F, 0, 0, -(fac * (r.line.c0 * sd2 + r.rDen * sN * sN)))
        F = add_monom2d(F, 1, 0, -(fac * (r.line.ca * sd2)))
        F = add_monom2d(F, 0, 1, -(fac * (r.line.cb * sd2)))
    return F, d


def fold_ep3s(
    C0: list[int], den0: int, ep3s: Sequence[Ep3Spec], theta_den: int, theta_e: Sequence[int]
) -> tuple[list[int], int]:
    assert theta_den > 0 and len(ep3s) == len(theta_e)
    C, d = C0, den0
    for e, th in zip(ep3s, theta_e):
        assert e.t.den > 0 and e.wDen > 0 and 0 <= th <= theta_den
        if th == 0 or e.wNum == 0:
            continue
        td = e.t.den
        td2 = td * td
        td3 = td2 * td
        de = e.wDen * theta_den * td3
        g = gcd(d, de)
        sC = de // g
        sE = d // g
        d = d * sC
        if sC != 1:
            C = scale1d(sC, C)
        fac = e.wNum * th * sE
        tn = e.t.num
        tn2 = tn * tn
        tn3 = tn2 * tn
        C = add_monom1d(C, 0, fac * (-tn3))
        C = add_monom1d(C, 1, fac * (3 * td * tn2))
        C = add_monom1d(C, 2, fac * (-3 * td2 * tn))
        C = add_monom1d(C, 3, fac * td3)
    return C, d


def build_trunc_y_part(
    A_d: list[int], B_d: list[int], C_d: list[int], denP: int, denC: int,
    T: TriI, ya: RatQ, yb: RatQ, trunc_bits: int
) -> tuple[list[int], list[int], list[int]]:
    """Bit-exact mirror of Poly3DKernel.buildTruncYPart returning (q0[13], qv[13], qw[13])."""
    gY = gcd(ya.den, yb.den)
    sYa = yb.den // gY
    sYb = ya.den // gY
    dy = ya.den * sYa
    yaN = ya.num * sYa
    ybN = yb.num * sYb
    yM = yaN + ybN
    yH = ybN - yaN
    den2Y = 2 * dy

    gPC = gcd(denP, denC)
    sP = denC // gPC
    sC = denP // gPC
    dPC = denP * sP

    p7 = den2Y ** 7
    p8 = p7 * den2Y
    p12 = p8 * (den2Y ** 4)
    D2 = dPC * T.den * p12

    As = scale1d(sP * p7, expand_1d_hom(A_d, yM, yH, den2Y, 5))
    Bs = scale1d(sP * p8, expand_1d_hom(B_d, yM, yH, den2Y, 4))
    Cs = scale1d(sC * T.den, expand_1d_hom(C_d, yM, yH, den2Y, 12))

    da1, da2 = T.a1 - T.a0, T.a2 - T.a0
    db1, db2 = T.b1 - T.b0, T.b2 - T.b0

    raw0 = [T.a0 * get1d(As, k) + T.b0 * get1d(Bs, k) + get1d(Cs, k) for k in range(13)]
    rawV = [da1 * get1d(As, k) + db1 * get1d(Bs, k) for k in range(13)]
    rawW = [da2 * get1d(As, k) + db2 * get1d(Bs, k) for k in range(13)]

    err_odd = 0
    for k in (1, 3, 5, 7, 9, 11):
        err_odd += (raw0[k] << trunc_bits) % D2
        err_odd += (rawV[k] << trunc_bits) % D2
        err_odd += (rawW[k] << trunc_bits) % D2

    q0 = [((raw0[0] << trunc_bits) - err_odd) // D2] + [((raw0[k] << trunc_bits) // D2) for k in range(1, 13)]
    qv = [((rawV[k] << trunc_bits) // D2) for k in range(13)]
    qw = [((rawW[k] << trunc_bits) // D2) for k in range(13)]
    return q0, qv, qw


def l1_poly2d(P: Sequence[Sequence[int]]) -> int:
    return sum(abs(c) for r in P for c in r)


def l1_vec13(v: Sequence[int]) -> int:
    return sum(abs(c) for c in v)


# Precomputed pure-int 3D Bernstein conversion tables for (dab=8, dy=12)
_IDXS8 = tri_monomial_index(8)
_POS8 = {t: i for i, t in enumerate(_IDXS8)}
_S_TAB12: list[list[int]] = []
for _k in range(13):
    _p1 = [comb(_k, _j) * ((-1) ** (_k - _j)) for _j in range(_k + 1)]
    _m = 12 - _k
    _p2 = [comb(_m, _j) for _j in range(_m + 1)]
    _row = [0] * 13
    for _i1, _v1 in enumerate(_p1):
        for _i2, _v2 in enumerate(_p2):
            _row[_i1 + _i2] += _v1 * _v2
    _S_TAB12.append(_row)

# Precompute (iv, iw) -> list of (pos_idx, multinomial_coeff) for homogenizing deg <= 8
_HOM8_MAP: dict[tuple[int, int], list[tuple[int, int]]] = {}
for _iv in range(9):
    for _iw in range(9 - _iv):
        _m = 8 - _iv - _iw
        _entries = []
        for _b in range(_m + 1):
            _cb = comb(_m, _b)
            for _c in range(_m - _b + 1):
                _a = _m - _b - _c
                _entries.append((_POS8[(_a, _iv + _b, _iw + _c)], _cb * comb(_m - _b, _c)))
        _HOM8_MAP[(_iv, _iw)] = _entries


def p_int_dict_from_trunc(
    QF: list[list[int]], q0: list[int], qv: list[int], qw: list[int]
) -> dict[tuple[int, int, int], int]:
    out: dict[tuple[int, int, int], int] = {}
    for iw, row in enumerate(QF):
        for iv, c in enumerate(row):
            if c:
                out[(iv, iw, 0)] = out.get((iv, iw, 0), 0) + c
    for k in range(13):
        if q0[k]:
            out[(0, 0, k)] = out.get((0, 0, k), 0) + q0[k]
        if qv[k]:
            out[(1, 0, k)] = out.get((1, 0, k), 0) + qv[k]
        if qw[k]:
            out[(0, 1, k)] = out.get((0, 1, k), 0) + qw[k]
    return {k: v for k, v in out.items() if v}


def p_int_dict_to_homog_bern_int(p_int: dict[tuple[int, int, int], int]) -> list[int]:
    """Pure Python `int` 3D homogeneous Bernstein transform for (dab=8, dy=12): length 45*13 = 585."""
    # Group by (iv, iw) -> 13-vec of s-Bernstein coeffs first (super fast!)
    by_vw: dict[tuple[int, int], list[int]] = {}
    for (iv, iw, is_), c in p_int.items():
        if not c:
            continue
        vec = by_vw.get((iv, iw))
        if vec is None:
            vec = [0] * 13
            by_vw[(iv, iw)] = vec
        srow = _S_TAB12[is_]
        for l in range(13):
            sv = srow[l]
            if sv:
                vec[l] += c * sv
    out = [0] * (45 * 13)
    for (iv, iw), vec in by_vw.items():
        for p_idx, tr in _HOM8_MAP[(iv, iw)]:
            base = p_idx * 13
            for l in range(13):
                vl = vec[l]
                if vl:
                    out[base + l] += vl * tr
    return out


# ============================================================================
# 3. Bit-Exact Kronecker Verifier Mirror (matches Poly3DKernel.lean verbatim!)
# ============================================================================

def _mul_sab(B: int, B9: int, z: int) -> int:
    return z + (z << B) + (z << B9)


def _mul_sab2(B: int, B9: int, z: int) -> int:
    return _mul_sab(B, B9, _mul_sab(B, B9, z))


def _mul_sab3(B: int, B9: int, z: int) -> int:
    return _mul_sab(B, B9, _mul_sab2(B, B9, z))


def _mul_sab4(B: int, B9: int, z: int) -> int:
    return _mul_sab2(B, B9, _mul_sab2(B, B9, z))


def _mul_sab7(B: int, B9: int, z: int) -> int:
    return _mul_sab4(B, B9, _mul_sab3(B, B9, z))


def _mul_sab8(B: int, B9: int, z: int) -> int:
    return _mul_sab4(B, B9, _mul_sab4(B, B9, z))


def _mk_ctx_top(B: int) -> tuple[int, int]:
    Xnat = 1 << B
    ones = ((1 << (81 * B)) - 1) // (Xnat - 1)
    TOP = ones << (B - 1)
    return Xnat, TOP


def _check_packed_nonneg(TOP: int, z: int) -> bool:
    return z >= 0 and (z & TOP) == 0


def _check_bern_slices_packed(TOP: int, v: list[int]) -> bool:
    p0, m0 = v[0] + v[12], v[0] - v[12]
    p1, m1 = v[1] + v[11], v[1] - v[11]
    p2, m2 = v[2] + v[10], v[2] - v[10]
    p3, m3 = v[3] + v[9],  v[3] - v[9]
    p4, m4 = v[4] + v[8],  v[4] - v[8]
    p5, m5 = v[5] + v[7],  v[5] - v[7]
    c6 = v[6]
    pairs = [
        (p0 + p2 + p4 + c6, -(p1 + p3 + p5)),
        (12 * m0 + 8 * m2 + 4 * m4, -10 * m1 - 6 * m3 - 2 * m5),
        (66 * p0 + 26 * p2 + 2 * p4 - 6 * c6, -44 * p1 - 12 * p3 + 4 * p5),
        (220 * m0 + 40 * m2 - 12 * m4, -110 * m1 - 2 * m3 + 10 * m5),
        (495 * p0 + 15 * p2 - 17 * p4 + 15 * c6, -165 * p1 + 27 * p3 - 5 * p5),
        (792 * m0 - 48 * m2 + 8 * m4, -132 * m1 + 36 * m3 - 20 * m5),
    ]
    for e, o in pairs:
        if not (_check_packed_nonneg(TOP, e + o) and _check_packed_nonneg(TOP, e - o)):
            return False
    e6 = 924 * p0 - 84 * p2 + 28 * p4 - 20 * c6
    return _check_packed_nonneg(TOP, e6)


def _eval_trunc_packed_py(B: int, QF: list[list[int]], q0: list[int], qv: list[int], qw: list[int]) -> tuple[list[int], int]:
    B9 = 9 * B
    s = []
    for d in range(9):
        acc = 0
        for iw in range(d + 1):
            c = get2d(QF, d - iw, iw)
            if c:
                acc += c << ((d - iw) * B + iw * B9)
        s.append(acc)
    hF = s[0]
    for d in range(1, 9):
        hF = _mul_sab(B, B9, hF) + s[d]

    def lin8(c0: int, cv: int, cw: int) -> int:
        if c0 == 0 and cv == 0 and cw == 0:
            return 0
        return _mul_sab7(B, B9, _mul_sab(B, B9, c0) + (cv << B) + (cw << B9))

    vec = [hF + lin8(q0[0], qv[0], qw[0])] + [lin8(q0[k], qv[k], qw[k]) for k in range(1, 13)]
    maj = 6561 * (l1_poly2d(QF) + l1_vec13(q0) + l1_vec13(qv) + l1_vec13(qw))
    return vec, maj


def _unpack_lanes(packed: int, n: int, W: int) -> list[int]:
    half = 1 << (W - 1)
    mask = (1 << W) - 1
    out = []
    x = packed
    for _ in range(n):
        out.append((x & mask) - half)
        x >>= W
    return out


def pack_lanes(coeffs: Sequence[int], W: int) -> int:
    half = 1 << (W - 1)
    lim = 1 << W
    packed = 0
    for i, c in enumerate(coeffs):
        u = c + half
        if not (0 <= u < lim):
            raise OverflowError(f"Lane {i} value {c} out of signed {W}-bit range")
        packed |= u << (i * W)
    return packed


def _eval_q0_list_py(B: int, W: int, sqs: Sequence[Q0Sq]) -> tuple[list[int], int]:
    B9 = 9 * B
    B2, B3, B4 = 2 * B, 3 * B, 4 * B
    B9_2, B9_3, B9_4 = 2 * B9, 3 * B9, 4 * B9
    f = [0] * 5
    m = [0] * 6  # m3..m8
    sc = [0] * 7  # sc6..sc12
    maj = 0
    for sq in sqs:
        cs = _unpack_lanes(sq.packed, 25, W)
        s_tot = sum(abs(c) for c in cs)
        maj += sq.d * s_tot * s_tot
        d1 = (cs[1] << B9) + (cs[2] << B)
        d2 = (cs[3] << B9_2) + (cs[4] << (B + B9)) + (cs[5] << B2)
        d3 = (cs[6] << B9_3) + (cs[7] << (B + B9_2)) + (cs[8] << (B2 + B9)) + (cs[9] << B3)
        d4 = (cs[10] << B9_4) + (cs[11] << (B + B9_3)) + (cs[12] << (B2 + B9_2)) + (cs[13] << (B3 + B9)) + (cs[14] << B4)
        p0H = _mul_sab(B, B9, _mul_sab(B, B9, _mul_sab(B, B9, _mul_sab(B, B9, cs[0]) + d1) + d2) + d3) + d4
        p1H = _mul_sab3(B, B9, _mul_sab(B, B9, cs[15]) + (cs[21] << B) + (cs[22] << B9))
        p2H = _mul_sab3(B, B9, _mul_sab(B, B9, cs[16]) + (cs[23] << B) + (cs[24] << B9))
        dI = sq.d
        d2I = 2 * dI
        f[0] += dI * p0H * p0H
        f[1] += d2I * p0H * p1H
        f[2] += dI * (2 * p0H * p2H + p1H * p1H)
        f[3] += d2I * p1H * p2H
        f[4] += dI * p2H * p2H
        k3, k4, k5, k6 = cs[17], cs[18], cs[19], cs[20]
        m[0] += d2I * (k3 * p0H)
        m[1] += d2I * (k4 * p0H + k3 * p1H)
        m[2] += d2I * (k5 * p0H + k4 * p1H + k3 * p2H)
        m[3] += d2I * (k6 * p0H + k5 * p1H + k4 * p2H)
        m[4] += d2I * (k6 * p1H + k5 * p2H)
        m[5] += d2I * (k6 * p2H)
        sc[0] += dI * (k3 * k3)
        sc[1] += d2I * (k3 * k4)
        sc[2] += dI * (2 * k3 * k5 + k4 * k4)
        sc[3] += d2I * (k3 * k6 + k4 * k5)
        sc[4] += dI * (2 * k4 * k6 + k5 * k5)
        sc[5] += d2I * (k5 * k6)
        sc[6] += dI * (k6 * k6)
    v = [
        f[0], f[1], f[2],
        f[3] + _mul_sab4(B, B9, m[0]),
        f[4] + _mul_sab4(B, B9, m[1]),
        _mul_sab4(B, B9, m[2]),
        _mul_sab4(B, B9, m[3]) + _mul_sab8(B, B9, sc[0]),
        _mul_sab4(B, B9, m[4]) + _mul_sab8(B, B9, sc[1]),
        _mul_sab4(B, B9, m[5]) + _mul_sab8(B, B9, sc[2]),
        _mul_sab8(B, B9, sc[3]),
        _mul_sab8(B, B9, sc[4]),
        _mul_sab8(B, B9, sc[5]),
        _mul_sab8(B, B9, sc[6]),
    ]
    return v, 6561 * maj


def _eval_qs_list_py(B: int, W: int, sqs: Sequence[QsSq]) -> tuple[list[int], int]:
    B9 = 9 * B
    B2, B9_2 = 2 * B, 2 * B9
    u = [0] * 3
    m = [0] * 5  # m2..m6
    sc = [0] * 7  # sc4..sc10
    maj = 0
    for sq in sqs:
        cs = _unpack_lanes(sq.packed, 13, W)
        s_tot = sum(abs(c) for c in cs)
        maj += sq.d * s_tot * s_tot
        d1 = (cs[1] << B) + (cs[2] << B9)
        d2 = (cs[3] << B2) + (cs[4] << (B + B9)) + (cs[5] << B9_2)
        r0H = _mul_sab2(B, B9, _mul_sab(B, B9, _mul_sab(B, B9, cs[0]) + d1) + d2)
        r1H = _mul_sab3(B, B9, _mul_sab(B, B9, cs[6]) + (cs[11] << B) + (cs[12] << B9))
        dI = sq.d
        d2I = 2 * dI
        u[0] += dI * r0H * r0H
        u[1] += d2I * r0H * r1H
        u[2] += dI * r1H * r1H
        k2, k3, k4, k5 = cs[7], cs[8], cs[9], cs[10]
        m[0] += d2I * (k2 * r0H)
        m[1] += d2I * (k3 * r0H + k2 * r1H)
        m[2] += d2I * (k4 * r0H + k3 * r1H)
        m[3] += d2I * (k5 * r0H + k4 * r1H)
        m[4] += d2I * (k5 * r1H)
        sc[0] += dI * (k2 * k2)
        sc[1] += d2I * (k2 * k3)
        sc[2] += dI * (2 * k2 * k4 + k3 * k3)
        sc[3] += d2I * (k2 * k5 + k3 * k4)
        sc[4] += dI * (2 * k3 * k5 + k4 * k4)
        sc[5] += d2I * (k4 * k5)
        sc[6] += dI * (k5 * k5)
    U = [
        u[0], u[1],
        u[2] + _mul_sab4(B, B9, m[0]),
        _mul_sab4(B, B9, m[1]),
        _mul_sab4(B, B9, m[2]) + _mul_sab8(B, B9, sc[0]),
        _mul_sab4(B, B9, m[3]) + _mul_sab8(B, B9, sc[1]),
        _mul_sab4(B, B9, m[4]) + _mul_sab8(B, B9, sc[2]),
        _mul_sab8(B, B9, sc[3]),
        _mul_sab8(B, B9, sc[4]),
        _mul_sab8(B, B9, sc[5]),
        _mul_sab8(B, B9, sc[6]),
    ]
    v = [
        U[0], U[1], U[2] - U[0], U[3] - U[1], U[4] - U[2], U[5] - U[3], U[6] - U[4],
        U[7] - U[5], U[8] - U[6], U[9] - U[7], U[10] - U[8], -U[9], -U[10],
    ]
    return v, 13122 * maj


def _eval_q2d_list_py(B: int, W: int, sqs: Sequence[Q2DSq]) -> tuple[int, int]:
    B9 = 9 * B
    B2, B3 = 2 * B, 3 * B
    B9_2, B9_3 = 2 * B9, 3 * B9
    acc = 0
    maj = 0
    for sq in sqs:
        cs = _unpack_lanes(sq.packed, 10, W)
        s_tot = sum(abs(c) for c in cs)
        maj += sq.d * s_tot * s_tot
        d1 = (cs[1] << B9) + (cs[2] << B)
        d2 = (cs[3] << B9_2) + (cs[4] << (B + B9)) + (cs[5] << B2)
        d3 = (cs[6] << B9_3) + (cs[7] << (B + B9_2)) + (cs[8] << (B2 + B9)) + (cs[9] << B3)
        pH = _mul_sab(B, B9, _mul_sab(B, B9, _mul_sab(B, B9, cs[0]) + d1) + d2) + d3
        acc += sq.d * pH * pH
    return acc, 729 * maj


def verify_state_lower_bound_py(spec: Poly3DSpec, specT: Poly3DSpec, yMax: RatQ) -> bool:
    """Bit-exact mirror of Poly3DKernel.checkStateLowerBoundOn."""
    if not (spec.denP > 0 and specT.denP > 0 and spec.K.den > 0 and specT.K.den > 0 and spec.K.num >= 0 and specT.K.num >= 0):
        return False
    if not (yMax.den > 0 and yMax.num >= 0):
        return False
    if len(spec.hinges) != len(specT.hinges) or len(spec.ep3s) != len(specT.ep3s) or len(spec.rhcs) != len(specT.rhcs):
        return False
    for h, hT in zip(spec.hinges, specT.hinges):
        if h.line != hT.line or h.wDen <= 0 or hT.wDen <= 0 or hT.wNum * h.wDen > h.wNum * hT.wDen:
            return False
    for e, eT in zip(spec.ep3s, specT.ep3s):
        if e.t != eT.t or e.t.den <= 0 or e.wDen <= 0 or eT.wDen <= 0 or eT.wNum * e.wDen > e.wNum * eT.wDen:
            return False
    for r, rT in zip(spec.rhcs, specT.rhcs):
        if r.line != rT.line or r.rDen != rT.rDen or r.rDen <= 0 or r.wDen <= 0 or rT.wDen <= 0 or r.wNum * rT.wDen > rT.wNum * r.wDen:
            return False
    g = gcd(spec.denP, specT.denP)
    s1 = specT.denP // g
    s2 = spec.denP // g
    F1, F2 = fterms_to_dense(spec.fTerms), fterms_to_dense(specT.fTerms)
    A1, A2 = yterms_to_dense(spec.aTerms), yterms_to_dense(specT.aTerms)
    B1, B2 = yterms_to_dense(spec.bTerms), yterms_to_dense(specT.bTerms)
    C1, C2 = yterms_to_dense(spec.cTerms), yterms_to_dense(specT.cTerms)
    Kn, Kd = yMax.num, yMax.den
    Kd12 = Kd ** 12
    constDiff = ((s1 * get2d(F1, 0, 0) - s2 * get2d(F2, 0, 0)) + (s1 * get1d(C1, 0) - s2 * get1d(C2, 0))) * Kd12
    sumF = 0
    for ib in range(9):
        for ia in range(9 - ib):
            if ia == 0 and ib == 0:
                continue
            sumF += abs(s1 * get2d(F1, ia, ib) - s2 * get2d(F2, ia, ib))
    errF = sumF * Kd12
    errA = sum(abs(s1 * get1d(A1, k) - s2 * get1d(A2, k)) * (Kn ** k) * (Kd ** (12 - k)) for k in range(6))
    errB = sum(abs(s1 * get1d(B1, k) - s2 * get1d(B2, k)) * (Kn ** k) * (Kd ** (12 - k)) for k in range(5))
    errC = sum(abs(s1 * get1d(C1, k) - s2 * get1d(C2, k)) * (Kn ** k) * (Kd ** (12 - k)) for k in range(1, 13))
    return (errF + errA + errB + errC) <= constDiff


def verify_tail_py(spec: Poly3DSpec) -> bool:
    """Bit-exact mirror of Poly3DKernel.checkTail3D."""
    A0 = yterms_to_dense(spec.aTerms)
    B0 = yterms_to_dense(spec.bTerms)
    C0 = yterms_to_dense(spec.cTerms)
    C_tail, denT = C0, spec.denP
    for e in spec.ep3s:
        if e.t.den <= 0 or e.wDen <= 0:
            return False
        if e.wNum == 0 or e.t.num * spec.K.den > spec.K.num * e.t.den:
            continue
        td = e.t.den
        de = e.wDen * (td ** 3)
        g = gcd(denT, de)
        sC = de // g
        sE = denT // g
        denT *= sC
        if sC != 1:
            C_tail = scale1d(sC, C_tail)
        fac = e.wNum * sE
        tn = e.t.num
        C_tail = add_monom1d(C_tail, 0, fac * (-(tn ** 3)))
        C_tail = add_monom1d(C_tail, 1, fac * (3 * td * (tn ** 2)))
        C_tail = add_monom1d(C_tail, 2, fac * (-3 * (td ** 2) * tn))
        C_tail = add_monom1d(C_tail, 3, fac * (td ** 3))
    sc = denT // spec.denP
    A_tail = scale1d(sc, A0)
    B_tail = scale1d(sc, B0)
    Kn, Kd = spec.K.num, spec.K.den

    def tcoeff(P: list[int], j: int) -> int:
        return sum(get1d(P, k) * comb(k, j) * (Kn ** (k - j)) * (Kd ** (12 - k)) for k in range(j, 13))

    for j in range(1, 13):
        aj, bj, cj = tcoeff(A_tail, j), tcoeff(B_tail, j), tcoeff(C_tail, j)
        if not (cj - aj >= 0 and cj + aj >= 0 and cj + bj >= 0):
            return False
    return True


def verify_split_tree_py(st: Poly3DSpec, ya_init: RatQ, yb_init: RatQ, tree: Any) -> bool:
    """100% bit-exact Python mirror of Poly3DKernel.checkSplitTree on `BASE_LINES` and `[ya_init, yb_init]`."""
    F_d = fterms_to_dense(st.fTerms)
    A_d = yterms_to_dense(st.aTerms)
    B_d = yterms_to_dense(st.bTerms)
    C_d = yterms_to_dense(st.cTerms)

    def check_tri(F_eff, denF, C_eff, denC, T: TriI, ya: RatQ, yb: RatQ, node: Any) -> bool:
        if isinstance(node, TriCutY):
            if not (node.ym.den > 0 and ya.num * node.ym.den <= node.ym.num * ya.den and node.ym.num * yb.den <= yb.num * node.ym.den):
                return False
            return check_tri(F_eff, denF, C_eff, denC, T, ya, node.ym, node.lo) and check_tri(F_eff, denF, C_eff, denC, T, node.ym, yb, node.hi)
        if isinstance(node, TriBisect):
            tL, tR = bisect_tri(T, node.edge)
            return check_tri(F_eff, denF, C_eff, denC, tL, ya, yb, node.l) and check_tri(F_eff, denF, C_eff, denC, tR, ya, yb, node.r)
        if isinstance(node, TriLeafBern):
            c = node.cert
            if c.ctxBits == 0:
                return False
            Fvw = expand_f2d_hom(F_eff, T)
            D1 = denF * (T.den ** 8)
            QF = trunc_f2d(Fvw, D1, c.truncBits)
            q0, qv, qw = build_trunc_y_part(A_d, B_d, C_eff, st.denP, denC, T, ya, yb, c.truncBits)
            pVec, majP = _eval_trunc_packed_py(c.ctxBits, QF, q0, qv, qw)
            Xnat, TOP = _mk_ctx_top(c.ctxBits)
            return 2 * 924 * majP < Xnat and _check_bern_slices_packed(TOP, pVec)
        if isinstance(node, TriLeafSOS):
            c = node.cert
            if c.ctxBits == 0 or c.pBits == 0:
                return False
            Fvw = expand_f2d_hom(F_eff, T)
            D1 = denF * (T.den ** 8)
            QF = trunc_f2d(Fvw, D1, c.truncBits)
            q0, qv, qw = build_trunc_y_part(A_d, B_d, C_eff, st.denP, denC, T, ya, yb, c.truncBits)
            pVec, majP = _eval_trunc_packed_py(c.ctxBits, QF, q0, qv, qw)
            pScaled = [x << c.dShift for x in pVec] if c.dShift else pVec
            majP_s = majP << c.dShift
            vQ0, mQ0 = _eval_q0_list_py(c.ctxBits, c.pBits, c.q0)
            vQs, mQs = _eval_qs_list_py(c.ctxBits, c.pBits, c.qs)
            vUV, mUV = _eval_q2d_list_py(c.ctxBits, c.pBits, c.quv)
            vVW, mVW = _eval_q2d_list_py(c.ctxBits, c.pBits, c.qvw)
            vWU, mWU = _eval_q2d_list_py(c.ctxBits, c.pBits, c.qwu)
            B = c.ctxBits
            B9 = 9 * B
            sos2D = (vUV << B) + (vVW << (B + B9)) + (vWU << B9)
            sosAll = [vQ0[0] + vQs[0] + sos2D] + [vQ0[k] + vQs[k] for k in range(1, 13)]
            remVec = [pScaled[k] - sosAll[k] for k in range(13)]
            majSOS = mQ0 + mQs + mUV + mVW + mWU
            Xnat, TOP = _mk_ctx_top(c.ctxBits)
            return 2 * 924 * (majP_s + majSOS) < Xnat and _check_bern_slices_packed(TOP, remVec)
        return False

    def check_split(H: list[LineI], ya: RatQ, yb: RatQ, node: Any) -> bool:
        if isinstance(node, SplitCutLine):
            return check_split([node.L] + H, ya, yb, node.pos) and check_split([node.L.neg()] + H, ya, yb, node.neg)
        if isinstance(node, SplitCutY):
            if not (node.t.den > 0 and ya.num * node.t.den <= node.t.num * ya.den and node.t.num * yb.den <= yb.num * node.t.den):
                return False
            return check_split(H, ya, node.t, node.lo) and check_split(H, node.t, yb, node.hi)
        if isinstance(node, SplitTriNode):
            T = node.T
            if not (T.den > 0 and tri_det(T) > 0):
                return False
            if not (node.i0 < len(H) and is_pos_mul(tri_edge0(T), H[node.i0])):
                return False
            if not (node.i1 < len(H) and is_pos_mul(tri_edge1(T), H[node.i1])):
                return False
            if not (node.i2 < len(H) and is_pos_mul(tri_edge2(T), H[node.i2])):
                return False
            F1, d1 = fold_hinges(F_d, st.denP, st.hinges, node.minor.thetaDen, node.minor.thetaH)
            F_eff, denF = fold_rhcs(F1, d1, T, st.rhcs, node.minor.rhcS)
            C_eff, denC = fold_ep3s(C_d, st.denP, st.ep3s, node.minor.thetaDen, node.minor.thetaE)
            return check_tri(F_eff, denF, C_eff, denC, T, ya, yb, node.sub)
        return False

    return check_split(BASE_LINES, ya_init, yb_init, tree)


def verify_cert_py(spec: Poly3DSpec, cert: Poly3DCert) -> bool:
    """100% bit-exact Python verification mirroring Poly3DKernel.checkPoly3D."""
    if not verify_state_lower_bound_py(spec, cert.specT, spec.K):
        return False
    if not verify_tail_py(spec):
        return False
    return verify_split_tree_py(cert.specT, RatQ(0, 1), spec.K, cert.tree)


def verify_panel3d_py(spec: Poly3DSpec, panel: PanelCert3D) -> bool:
    """100% bit-exact Python verification mirroring Poly3DKernel.checkPanel3D."""
    if not (panel.ya.den > 0 and panel.yb.den > 0 and panel.ya.num >= 0):
        return False
    if panel.ya.num * panel.yb.den > panel.yb.num * panel.ya.den:
        return False
    if not verify_state_lower_bound_py(spec, panel.specT, panel.yb):
        return False
    return verify_split_tree_py(panel.specT, panel.ya, panel.yb, panel.tree)


# ============================================================================
# 4. Spec Conversion & State-Level Pre-Truncation (`build_spec_and_specT`)
# ============================================================================

def line_q_to_primitive_int(line: Line) -> tuple[LineI, Q]:
    """Convert rational line (c0, ca, cb) to primitive integer LineI plus positive scale factor `fac`
    such that `line(a, b) = fac * LineI(a, b)`."""
    c0, ca, cb = line
    den = lcm(c0.denominator, ca.denominator, cb.denominator)
    i0, ia, ib = int(c0 * den), int(ca * den), int(cb * den)
    g = gcd(gcd(abs(i0), abs(ia)), abs(ib))
    if g == 0:
        return LineI(0, 0, 0), Q(1)
    return LineI(i0 // g, ia // g, ib // g), Q(g, den)


def state_to_spec(st: LeafAffineState) -> Poly3DSpec:
    """Convert exact LeafAffineState (non-smooth) into exact Poly3DSpec."""
    if st.has_smooth:
        raise ValueError("state_to_spec expects non-smooth state; use panel mode for smooth leaves")
    dens = [1]
    for d in (st.F_ab,):
        dens.extend(v.denominator for v in d.values() if v)
    for d in (st.A_y, st.B_y, st.C_y):
        dens.extend(v.denominator for v in d.values() if v)
    denP = lcm(*dens)

    fTerms = [(ia, ib, int(v * denP)) for (ia, ib), v in sorted(st.F_ab.items()) if v]
    aTerms = [(iy, int(v * denP)) for iy, v in sorted(st.A_y.items()) if v]
    bTerms = [(iy, int(v * denP)) for iy, v in sorted(st.B_y.items()) if v]
    cTerms = [(iy, int(v * denP)) for iy, v in sorted(st.C_y.items()) if v]

    hinges: list[HingeSpec] = []
    for ln, w in st.hinges:
        if w == 0:
            continue
        li, fac = line_q_to_primitive_int(ln)
        w_eff = w * fac
        assert w_eff > 0
        hinges.append(HingeSpec(li, w_eff.numerator, w_eff.denominator))

    ep3s: list[Ep3Spec] = []
    for t_q, w in st.ep3:
        if w == 0:
            continue
        assert w > 0
        ep3s.append(Ep3Spec(RatQ.from_q(t_q), w.numerator, w.denominator))

    rhcs: list[RhcSpec] = []
    for ln, w in st.rhcs:
        if w == 0:
            continue
        assert w > 0
        c0, ca, cb = ln
        rden = lcm(c0.denominator, ca.denominator, cb.denominator)
        i0, ia, ib = int(c0 * rden), int(ca * rden), int(cb * rden)
        g = gcd(gcd(abs(i0), abs(ia)), gcd(abs(ib), rden))
        rhcs.append(RhcSpec(LineI(i0 // g, ia // g, ib // g), rden // g, w.numerator, w.denominator))

    return Poly3DSpec(
        denP=denP, K=RatQ.from_q(st.K),
        fTerms=fTerms, aTerms=aTerms, bTerms=bTerms, cTerms=cTerms,
        hinges=hinges, ep3s=ep3s, rhcs=rhcs,
    )


def build_specT(spec: Poly3DSpec, poly_bits: int = 64, w_bits: int = 48) -> Poly3DSpec:
    """Build compact pre-truncated lower bound `specT <= spec` on `T_0 x [0, K]`."""
    # Fast path: if spec is already compact, keep specT = spec!
    max_w_bits = max(
        [1]
        + [h.wDen.bit_length() for h in spec.hinges]
        + [e.wDen.bit_length() for e in spec.ep3s]
        + [r.wDen.bit_length() for r in spec.rhcs]
    )
    if spec.denP.bit_length() <= poly_bits and max_w_bits <= w_bits:
        return spec

    denT = 1 << poly_bits
    F1 = fterms_to_dense(spec.fTerms)
    A1 = yterms_to_dense(spec.aTerms)
    B1 = yterms_to_dense(spec.bTerms)
    C1 = yterms_to_dense(spec.cTerms)

    def round_nearest(c: int) -> int:
        # round(c * denT / spec.denP)
        num = (c << (poly_bits + 1)) + spec.denP
        return num // (2 * spec.denP)

    fT_dict: dict[tuple[int, int], int] = {}
    for ib in range(9):
        for ia in range(9 - ib):
            if ia == 0 and ib == 0:
                continue
            v = get2d(F1, ia, ib)
            if v:
                rv = round_nearest(v)
                if rv:
                    fT_dict[(ia, ib)] = rv

    aT_dict = {k: round_nearest(get1d(A1, k)) for k in range(6) if get1d(A1, k)}
    aT_dict = {k: v for k, v in aT_dict.items() if v}
    bT_dict = {k: round_nearest(get1d(B1, k)) for k in range(5) if get1d(B1, k)}
    bT_dict = {k: v for k, v in bT_dict.items() if v}
    cT_dict = {k: round_nearest(get1d(C1, k)) for k in range(1, 13) if get1d(C1, k)}
    cT_dict = {k: v for k, v in cT_dict.items() if v}

    # Compute exact errTot in common-denominator arithmetic matching checkStateLowerBoundOn!
    g = gcd(spec.denP, denT)
    s1 = denT // g
    s2 = spec.denP // g
    Kn, Kd = spec.K.num, spec.K.den
    Kd12 = Kd ** 12
    sumF = 0
    for ib in range(9):
        for ia in range(9 - ib):
            if ia == 0 and ib == 0:
                continue
            sumF += abs(s1 * get2d(F1, ia, ib) - s2 * fT_dict.get((ia, ib), 0))
    errF = sumF * Kd12
    errA = sum(abs(s1 * get1d(A1, k) - s2 * aT_dict.get(k, 0)) * (Kn ** k) * (Kd ** (12 - k)) for k in range(6))
    errB = sum(abs(s1 * get1d(B1, k) - s2 * bT_dict.get(k, 0)) * (Kn ** k) * (Kd ** (12 - k)) for k in range(5))
    errC = sum(abs(s1 * get1d(C1, k) - s2 * cT_dict.get(k, 0)) * (Kn ** k) * (Kd ** (12 - k)) for k in range(1, 13))
    errTot = errF + errA + errB + errC

    # Need: (s1 * (F1(0,0) + C1(0)) - s2 * (F2(0,0) + C2(0))) * Kd12 >= errTot
    # Put all constant into F2(0,0), set C2(0) = 0:
    # s2 * F2(0,0) * Kd12 <= s1 * (F1(0,0) + C1(0)) * Kd12 - errTot
    rhs = s1 * (get2d(F1, 0, 0) + get1d(C1, 0)) * Kd12 - errTot
    f00_T = rhs // (s2 * Kd12)
    if f00_T:
        fT_dict[(0, 0)] = f00_T

    # Round hinge & ep3 weights DOWN to 2^(-w_bits), rhc weights UP to 2^(-w_bits)
    wDenT = 1 << w_bits
    hingesT = []
    for h in spec.hinges:
        if h.wDen.bit_length() <= w_bits:
            hingesT.append(h)
        else:
            wn = (h.wNum << w_bits) // h.wDen
            hingesT.append(HingeSpec(h.line, wn, wDenT))
    ep3sT = []
    for e in spec.ep3s:
        if e.wDen.bit_length() <= w_bits:
            ep3sT.append(e)
        else:
            wn = (e.wNum << w_bits) // e.wDen
            ep3sT.append(Ep3Spec(e.t, wn, wDenT))
    rhcsT = []
    for r in spec.rhcs:
        if r.wDen.bit_length() <= w_bits:
            rhcsT.append(r)
        else:
            wn = ((r.wNum << w_bits) + r.wDen - 1) // r.wDen
            rhcsT.append(RhcSpec(r.line, r.rDen, wn, wDenT))

    specT = Poly3DSpec(
        denP=denT, K=spec.K,
        fTerms=[(ia, ib, c) for (ia, ib), c in sorted(fT_dict.items())],
        aTerms=[(iy, c) for iy, c in sorted(aT_dict.items())],
        bTerms=[(iy, c) for iy, c in sorted(bT_dict.items())],
        cTerms=[(iy, c) for iy, c in sorted(cT_dict.items())],
        hinges=hingesT, ep3s=ep3sT, rhcs=rhcsT,
    )
    assert verify_state_lower_bound_py(spec, specT, spec.K), "build_specT failed self-check!"
    return specT


def spec_to_affine_state(spec: Poly3DSpec, c: int = 0) -> LeafAffineState:
    """Build a LeafAffineState from Poly3DSpec (so LP/geometry operates directly on specT)."""
    F_ab = {(ia, ib): Q(val, spec.denP) for ia, ib, val in spec.fTerms}
    A_y = {iy: Q(val, spec.denP) for iy, val in spec.aTerms}
    B_y = {iy: Q(val, spec.denP) for iy, val in spec.bTerms}
    C_y = {iy: Q(val, spec.denP) for iy, val in spec.cTerms}
    hinges = [(h.line.to_q(), Q(h.wNum, h.wDen)) for h in spec.hinges]
    rhcs = [
        ((Q(r.line.c0, r.rDen), Q(r.line.ca, r.rDen), Q(r.line.cb, r.rDen)), Q(r.wNum, r.wDen))
        for r in spec.rhcs
    ]
    ep3 = tuple((e.t.to_q(), Q(e.wNum, e.wDen)) for e in spec.ep3s)
    return LeafAffineState(
        c=c, r0=Q(0), K=spec.K.to_q(), R=(Q(0), Q(0)), B=(Q(0), Q(0)), V=(Q(0), Q(0)),
        F_ab=F_ab, A_y=A_y, B_y=B_y, C_y=C_y,
        hinges=hinges, rhcs=rhcs, ep3=ep3, exp_y=(), erf_lin=(),
    )


# ============================================================================
# 5. Geometry Helpers: Clean Convex Polygon, Fan Diagonal Cuts, H-Rep Witnesses
# ============================================================================

def clean_convex_poly(poly: Polygon) -> Polygon:
    """Remove duplicate and collinear vertices from a CCW convex rational polygon."""
    pts: list[Point] = []
    for p in poly:
        if not pts or pts[-1] != p:
            pts.append(p)
    if len(pts) > 1 and pts[0] == pts[-1]:
        pts.pop()
    changed = True
    while changed and len(pts) >= 3:
        changed = False
        n = len(pts)
        for i in range(n):
            p_prev = pts[(i - 1) % n]
            p_curr = pts[i]
            p_next = pts[(i + 1) % n]
            cross = (p_curr[0] - p_prev[0]) * (p_next[1] - p_curr[1]) - (p_curr[1] - p_prev[1]) * (p_next[0] - p_curr[0])
            if cross == 0:
                pts.pop(i)
                changed = True
                break
    return tuple(pts)


def triangle_to_tri_i(tr: Triangle) -> TriI:
    (a0, b0), (a1, b1), (a2, b2) = tr
    den = lcm(a0.denominator, b0.denominator, a1.denominator, b1.denominator, a2.denominator, b2.denominator)
    T = TriI(den, int(a0 * den), int(b0 * den), int(a1 * den), int(b1 * den), int(a2 * den), int(b2 * den))
    if tri_det(T) < 0:
        T = TriI(den, T.a0, T.b0, T.a2, T.b2, T.a1, T.b1)
    assert tri_det(T) > 0, f"Degenerate triangle {tr}"
    return T


def line_through_points(p1: Point, p2: Point, pos_pt: Point) -> LineI:
    """Exact primitive integer line vanishing on p1, p2 and positive on pos_pt."""
    den = lcm(p1[0].denominator, p1[1].denominator, p2[0].denominator, p2[1].denominator)
    x1, y1 = int(p1[0] * den), int(p1[1] * den)
    x2, y2 = int(p2[0] * den), int(p2[1] * den)
    # Line: (x1*y2 - y1*x2) + (y1 - y2)*den*a + (x2 - x1)*den*b
    c0 = x1 * y2 - y1 * x2
    ca = (y1 - y2) * den
    cb = (x2 - x1) * den
    g = gcd(gcd(abs(c0), abs(ca)), abs(cb))
    assert g > 0
    L = LineI(c0 // g, ca // g, cb // g)
    val = eval_line(L.to_q(), pos_pt)
    if val < 0:
        L = L.neg()
    assert eval_line(L.to_q(), pos_pt) > 0
    return L


def find_edge_witness(H: Sequence[LineI], E: LineI) -> int:
    for idx, L in enumerate(H):
        if is_pos_mul(E, L):
            return idx
    raise RuntimeError(f"Edge {E} not found in H-rep stack of length {len(H)}")


def longest_edge_index(T: TriI) -> int:
    d0 = (T.a1 - T.a0) ** 2 + (T.b1 - T.b0) ** 2
    d1 = (T.a2 - T.a1) ** 2 + (T.b2 - T.b1) ** 2
    d2 = (T.a0 - T.a2) ** 2 + (T.b0 - T.b2) ** 2
    if d0 >= d1 and d0 >= d2:
        return 0
    if d1 >= d2:
        return 1
    return 2


# ============================================================================
# 6. Direct Integer 5-Block SOS Rounder & Fast-Bernstein TriTree Certifier
# ============================================================================

def _choose_ctx_bits(maj_inner: int) -> int:
    """Choose ctxBits >= 160 (preferring 160!) such that 2 * 924 * maj_inner < 2^ctxBits."""
    bound = 2 * 924 * maj_inner
    if bound < (1 << 160):
        return 160
    bits = bound.bit_length() + 4
    # Round up to multiple of 32 for clean context sizes
    return ((bits + 31) // 32) * 32


def prove_leaf_sos_direct(
    sos_engine: ExactSOS3DEngine,
    p_int: dict[tuple[int, int, int], int],
    majP: int,
    trunc_bits: int,
) -> tuple[SOSCert | None, float, float]:
    """Solve Clarabel 5-block 3D SOS directly against `p_int` (= 2^trunc_bits * P_trunc)
    and round directly to packed `SOSCert` with exact integer Bernstein remainder >= 0!
    Returns (cert_or_None, sdp_ms, tv_scaled)."""
    vec = np.zeros(len(sos_engine.mons))
    for k, v in p_int.items():
        if k not in sos_engine.mon_idx:
            return None, 0.0, -1e9
        vec[sos_engine.mon_idx[k]] = float(v)
    sc = max(1.0, float(np.max(np.abs(vec))))
    sos_engine.p_param.value = vec / sc

    # Estimate minimum value for trace penalty selection
    from sos3d_exact_sos import _SV, _SW, _SS
    val = np.zeros_like(_SV * _SS)
    for (iv, iw, is_), c in p_int.items():
        val += (float(c) / sc) * (_SV ** iv) * (_SW ** iw) * (_SS ** is_)
    rel_m = float(np.min(val))
    if rel_m > 2e-3:
        sos_engine.tr_pen.value = 5e-5
    elif rel_m > 5e-5:
        sos_engine.tr_pen.value = 2e-6
    else:
        sos_engine.tr_pen.value = 1e-8

    t0 = time.perf_counter()
    import cvxpy as cp
    try:
        sos_engine.prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-7, tol_gap_rel=1e-7, tol_feas=1e-7, max_iter=80)
    except Exception:
        return None, (time.perf_counter() - t0) * 1000.0, -1e9
    tv = float(sos_engine.t_var.value) * sc if (
        sos_engine.prob.status in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE) and sos_engine.t_var.value is not None
    ) else -1e9
    if tv <= 1e-7 * sc and tv > -10.0 * sc:
        try:
            sos_engine.tr_pen.value = 1e-8
            sos_engine.prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-9, tol_gap_rel=1e-9, tol_feas=1e-9, max_iter=120)
            if sos_engine.prob.status in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE) and sos_engine.t_var.value is not None:
                tv = float(sos_engine.t_var.value) * sc
        except Exception:
            pass
    ms = (time.perf_counter() - t0) * 1000.0
    if sos_engine.prob.status not in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE) or sos_engine.t_var.value is None:
        return None, ms, -1e9
    if tv <= 1e-10 * sc:
        return None, ms, tv

    # Pre-eigendecompose all 5 blocks ONCE
    block_eigs = []
    for name, mult, basis, has_s, Qv in sos_engine.Q_vars:
        Qm = Qv.value
        if Qm is None:
            block_eigs.append((name, mult, basis, []))
            continue
        Qsym = 0.5 * (Qm + Qm.T)
        evals, evecs = np.linalg.eigh(Qsym)
        pairs = []
        for lam, evec in zip(evals, evecs.T):
            if lam <= 1e-13:
                continue
            mx = float(np.max(np.abs(evec)))
            if mx <= 0:
                continue
            pairs.append((float(lam) * mx * mx, evec / mx))
        block_eigs.append((name, mult, basis, pairs))

    sc_bits = max(1, int(math.ceil(math.log2(sc))))
    # Schedule: (eig_cut, p_round_bits, d_prec_bits)
    # Note: p_i has |p_i| <= 2^p_round_bits, so pBits = 32 works for p_round_bits <= 30!
    schedule = [
        (1e-5, 14, 14),
        (1e-7, 18, 18),
        (1e-9, 24, 24),
        (1e-11, 30, 30),
        (1e-13, 38, 38),
    ]
    for eig_cut, p_rbits, d_prec in schedule:
        pBits = 32 if p_rbits <= 30 else 48
        # Choose dShift >= 0 so d_i ≈ lam_eff * sc * 2^(dShift - 2*p_rbits) has ~d_prec bits!
        dShift = max(0, 2 * p_rbits + d_prec - sc_bits)
        scale_p = 1 << p_rbits
        # Exact float multiplier for d_i: sc * 2^(dShift - 2*p_rbits)
        d_mult = math.ldexp(sc, dShift - 2 * p_rbits)

        sos_poly: dict[tuple[int, int, int], int] = {}
        blocks_out: dict[str, list[Any]] = {"Q0": [], "Qs": [], "Quv": [], "Qvw": [], "Qwu": []}
        maj_blocks = {"Q0": 0, "Qs": 0, "Quv": 0, "Qvw": 0, "Qwu": 0}

        for name, mult, basis, pairs in block_eigs:
            for lam_eff, vn in pairs:
                if lam_eff <= eig_cut:
                    continue
                d_i = int(round(lam_eff * d_mult))
                if d_i <= 0:
                    continue
                p_i = [int(round(float(x) * scale_p)) for x in vn]
                if not any(p_i):
                    continue
                s_abs = sum(abs(x) for x in p_i)
                maj_blocks[name] += d_i * s_abs * s_abs
                packed = pack_lanes(p_i, pBits)
                if name == "Q0":
                    blocks_out[name].append(Q0Sq(d_i, packed))
                elif name == "Qs":
                    blocks_out[name].append(QsSq(d_i, packed))
                else:
                    blocks_out[name].append(Q2DSq(d_i, packed))

                # Accumulate exact integer polynomial sos_poly += d_i * mult * (sum p_i m_i)^2
                nz = [(r, val) for r, val in enumerate(p_i) if val]
                sq: dict[tuple[int, int, int], int] = {}
                for i_a, (r1, v1) in enumerate(nz):
                    m1 = basis[r1]
                    k0 = (2 * m1[0], 2 * m1[1], 2 * m1[2])
                    sq[k0] = sq.get(k0, 0) + v1 * v1
                    for r2, v2 in nz[i_a + 1:]:
                        m2 = basis[r2]
                        k = (m1[0] + m2[0], m1[1] + m2[1], m1[2] + m2[2])
                        sq[k] = sq.get(k, 0) + 2 * v1 * v2
                for ks, vs in sq.items():
                    if not vs:
                        continue
                    dv = d_i * vs
                    for km, vm in mult.items():
                        k = (ks[0] + km[0], ks[1] + km[1], ks[2] + km[2])
                        sos_poly[k] = sos_poly.get(k, 0) + dv * vm

        rem_int: dict[tuple[int, int, int], int] = {}
        for k, v in p_int.items():
            rem_int[k] = v << dShift
        for k, v in sos_poly.items():
            if v:
                nv = rem_int.get(k, 0) - v
                if nv:
                    rem_int[k] = nv
                elif k in rem_int:
                    del rem_int[k]

        h_rem = p_int_dict_to_homog_bern_int(rem_int)
        if min(h_rem) >= 0:
            majSOS = (
                6561 * maj_blocks["Q0"]
                + 13122 * maj_blocks["Qs"]
                + 729 * (maj_blocks["Quv"] + maj_blocks["Qvw"] + maj_blocks["Qwu"])
            )
            majP_s = majP << dShift
            ctxBits = _choose_ctx_bits(majP_s + majSOS)
            cert = SOSCert(
                truncBits=trunc_bits, ctxBits=ctxBits, pBits=pBits, dShift=dShift,
                q0=blocks_out["Q0"], qs=blocks_out["Qs"],
                quv=blocks_out["Quv"], qvw=blocks_out["Qvw"], qwu=blocks_out["Qwu"],
            )
            return cert, ms, tv

    return None, ms, tv


# ============================================================================
# 7. Recursive SplitTree + TriTree Certifier (`certify_spec_to_poly3d`)
# ============================================================================

@dataclass
class CertStats:
    bern_leaves: int = 0
    bern0_leaves: int = 0
    sos_leaves: int = 0
    tot_sq_3d: int = 0
    tot_sq_2d: int = 0
    max_ctx_bits: int = 160
    max_p_bits: int = 32
    max_depth: int = 0
    n_lp: int = 0
    lp_ms: float = 0.0
    sdp_ms: float = 0.0
    wall_ms: float = 0.0


def _certify_state_on_y_interval(
    st_exact: LeafAffineState,
    ya_q: Q,
    yb_q: Q,
    sos_engine: ExactSOS3DEngine,
    fast_bern_max_leaves: int = 7,
    trunc_bits: int = 48,
    max_depth_cap: int = 24,
    check_tail: bool = False,
    poly_bits: int = 64,
    w_bits: int = 48,
) -> tuple[Poly3DSpec, Poly3DSpec, Any, CertStats]:
    """Certify a non-smooth LeafAffineState on `T_0 x [ya_q, yb_q]`, returning `(spec, specT, tree, stats)`."""
    t0 = time.perf_counter()
    spec = state_to_spec(st_exact)
    if check_tail and not verify_tail_py(spec):
        raise RuntimeError("checkTail3D failed on exact spec!")

    # Build compact specT (64-bit poly, 48-bit weights), falling back to 80/64 if needed
    specT = build_specT(spec, poly_bits=poly_bits, w_bits=w_bits)
    st = spec_to_affine_state(specT, c=st_exact.c)
    F_d = fterms_to_dense(specT.fTerms)
    A_d = yterms_to_dense(specT.aTerms)
    B_d = yterms_to_dense(specT.bTerms)
    C_d = yterms_to_dense(specT.cTerms)
    stats = CertStats()

    def try_fast_bern_tree(
        F_eff, denF, C_eff, denC, T: TriI, ya: RatQ, yb: RatQ, budget: int, depth: int
    ) -> tuple[Any | None, int]:
        """Try to certify (T, [ya, yb]) using at most `budget` Bern leaves (exact trunc48!)."""
        Fvw = expand_f2d_hom(F_eff, T)
        D1 = denF * (T.den ** 8)
        QF = trunc_f2d(Fvw, D1, trunc_bits)
        q0, qv, qw = build_trunc_y_part(A_d, B_d, C_eff, specT.denP, denC, T, ya, yb, trunc_bits)
        p_int = p_int_dict_from_trunc(QF, q0, qv, qw)
        H0 = p_int_dict_to_homog_bern_int(p_int)
        if min(H0) >= 0:
            majP = 6561 * (l1_poly2d(QF) + l1_vec13(q0) + l1_vec13(qv) + l1_vec13(qw))
            ctxB = _choose_ctx_bits(majP)
            stats.max_ctx_bits = max(stats.max_ctx_bits, ctxB)
            return TriLeafBern(BernCert(trunc_bits, ctxB)), 1
        if budget <= 1 or depth >= 4:
            return None, 0

        # Choose split axis: y vs longest triangle edge (based on worst negative Bernstein index)
        dy_q = yb.to_q() - ya.to_q()
        v0, v1, v2 = T.to_triangle()
        max_d2 = max(
            (v0[0] - v1[0]) ** 2 + (v0[1] - v1[1]) ** 2,
            (v1[0] - v2[0]) ** 2 + (v1[1] - v2[1]) ** 2,
            (v2[0] - v0[0]) ** 2 + (v2[1] - v0[1]) ** 2,
        )
        # Split y if wide and deg_y > 0, else bisect longest edge
        if dy_q > Q(0) and (dy_q * dy_q > max_d2 * Q(2) or (depth % 2 == 1 and dy_q > Q(1, 2))):
            ym = RatQ.from_q((ya.to_q() + yb.to_q()) / 2)
            tL, nL = try_fast_bern_tree(F_eff, denF, C_eff, denC, T, ya, ym, budget - 1, depth + 1)
            if tL is None:
                return None, 0
            tR, nR = try_fast_bern_tree(F_eff, denF, C_eff, denC, T, ym, yb, budget - nL, depth + 1)
            if tR is None:
                return None, 0
            return TriCutY(ym, tL, tR), nL + nR
        else:
            edge = longest_edge_index(T)
            t_left, t_right = bisect_tri(T, edge)
            tL, nL = try_fast_bern_tree(F_eff, denF, C_eff, denC, t_left, ya, yb, budget - 1, depth + 1)
            if tL is None:
                return None, 0
            tR, nR = try_fast_bern_tree(F_eff, denF, C_eff, denC, t_right, ya, yb, budget - nL, depth + 1)
            if tR is None:
                return None, 0
            return TriBisect(edge, tL, tR), nL + nR

    def certify_tri_fixed_minor(
        F_eff, denF, C_eff, denC, T: TriI, ya: RatQ, yb: RatQ,
        has_crossing: bool, base_dep: int, t_dep: int
    ) -> Any | None:
        """Certify triangle T x [ya, yb] under fixed minorant, returning a TriTree or None
        (None signals caller to fall back to SplitTree with fresh LP-dual/hinge cut)."""
        stats.max_depth = max(stats.max_depth, t_dep)
        Fvw = expand_f2d_hom(F_eff, T)
        D1 = denF * (T.den ** 8)
        QF = trunc_f2d(Fvw, D1, trunc_bits)
        q0, qv, qw = build_trunc_y_part(A_d, B_d, C_eff, specT.denP, denC, T, ya, yb, trunc_bits)
        p_int = p_int_dict_from_trunc(QF, q0, qv, qw)

        # 1) Always try 0-split 3D homogeneous Bernstein first!
        H0 = p_int_dict_to_homog_bern_int(p_int)
        if min(H0) >= 0:
            majP = 6561 * (l1_poly2d(QF) + l1_vec13(q0) + l1_vec13(qv) + l1_vec13(qw))
            ctxB = _choose_ctx_bits(majP)
            stats.bern0_leaves += 1
            stats.bern_leaves += 1
            stats.max_ctx_bits = max(stats.max_ctx_bits, ctxB)
            return TriLeafBern(BernCert(trunc_bits, ctxB))

        # 2) Fast Bernstein subtree (up to fast_bern_max_leaves leaves) before invoking Clarabel!
        if fast_bern_max_leaves > 1:
            fb_tree, n_fb = try_fast_bern_tree(F_eff, denF, C_eff, denC, T, ya, yb, fast_bern_max_leaves, 0)
            if fb_tree is not None:
                stats.bern_leaves += n_fb
                return fb_tree

        # 3) 1-shot Exact Rational 5-Block 3D Putinar/SOS!
        majP = 6561 * (l1_poly2d(QF) + l1_vec13(q0) + l1_vec13(qv) + l1_vec13(qw))
        sos_cert, ms, tv = prove_leaf_sos_direct(sos_engine, p_int, majP, trunc_bits)
        stats.sdp_ms += ms
        if sos_cert is not None:
            stats.sos_leaves += 1
            stats.tot_sq_3d += len(sos_cert.q0) + len(sos_cert.qs)
            stats.tot_sq_2d += len(sos_cert.quv) + len(sos_cert.qvw) + len(sos_cert.qwu)
            stats.max_ctx_bits = max(stats.max_ctx_bits, sos_cert.ctxBits)
            stats.max_p_bits = max(stats.max_p_bits, sos_cert.pBits)
            return TriLeafSOS(sos_cert)

        # 4) Failed: if negative or stalled under crossing terms, ask SplitTree to re-split & re-optimize!
        if (tv <= 0.0 or t_dep >= base_dep + 3) and has_crossing:
            return None
        if t_dep >= max_depth_cap:
            return None

        # Otherwise clean dyadic split inside TriTree!
        dy_q = yb.to_q() - ya.to_q()
        if dy_q > Q(1) or (dy_q > Q(1, 16) and t_dep % 2 == 0):
            ym = RatQ.from_q((ya.to_q() + yb.to_q()) / 2)
            lo = certify_tri_fixed_minor(F_eff, denF, C_eff, denC, T, ya, ym, has_crossing, base_dep, t_dep + 1)
            if lo is None:
                return None
            hi = certify_tri_fixed_minor(F_eff, denF, C_eff, denC, T, ym, yb, has_crossing, base_dep, t_dep + 1)
            if hi is None:
                return None
            return TriCutY(ym, lo, hi)
        else:
            edge = longest_edge_index(T)
            tL, tR = bisect_tri(T, edge)
            lo = certify_tri_fixed_minor(F_eff, denF, C_eff, denC, tL, ya, yb, has_crossing, base_dep, t_dep + 1)
            if lo is None:
                return None
            hi = certify_tri_fixed_minor(F_eff, denF, C_eff, denC, tR, ya, yb, has_crossing, base_dep, t_dep + 1)
            if hi is None:
                return None
            return TriBisect(edge, lo, hi)

    def _rhc_max_err(w_q: Q, s_q: Q, lo: Q, hi: Q) -> float:
        """Exact upper bound on max_{R in [lo, hi]} w * ((R + s^2)/(2s) - sqrt(max(0, R)))."""
        wf = float(w_q)
        sf = float(s_q)
        if sf <= 0.0 or wf <= 0.0:
            return 0.0
        lo_f = max(0.0, float(lo))
        hi_f = max(0.0, float(hi))
        err_lo = (lo_f + sf * sf) / (2.0 * sf) - math.sqrt(lo_f)
        err_hi = (hi_f + sf * sf) / (2.0 * sf) - math.sqrt(hi_f)
        base = wf * max(err_lo, err_hi, 0.0)
        if lo < 0 < hi:
            base += wf * math.sqrt(hi_f)
        return base

    def _rhc_split_level(lo: Q, hi: Q) -> Q:
        """Choose an exact rational split level in (lo, hi) that bisects sqrt(R) cleanly."""
        if lo < 0 < hi:
            return Q(0)
        if lo <= 0:
            return hi / 4
        if hi > 4 * lo:
            return (lo + hi) / 4
        return (lo + hi) / 2

    def build_rhc_s_on_poly(poly: Polygon, s_bits: int) -> tuple[Poly2D, list[RatQ], list[tuple[Line, Q, Q, Q, Q]]]:
        """Compute exact rational minimax AM-GM tangent points s_q ≈ (sqrt(lo_+) + sqrt(hi)) / 2
        for every rhc in specT.rhcs (minimizing max error on [lo_+, hi])."""
        F_add: Poly2D = {}
        rhc_s_list: list[RatQ] = []
        active: list[tuple[Line, Q, Q, Q, Q]] = []
        s_den = 1 << s_bits
        s_den2 = s_den * s_den
        for r, (ln_q, w_q) in zip(specT.rhcs, st.rhcs):
            vals = [eval_line(ln_q, v) for v in poly]
            lo, hi = min(vals), max(vals)
            if hi <= 0:
                rhc_s_list.append(RatQ(0, 1))
                continue
            lo_pos = max(Q(0), lo)
            m_lo = isqrt((lo_pos.numerator * s_den2) // lo_pos.denominator) if lo_pos > 0 else 0
            m_hi = isqrt((hi.numerator * s_den2) // hi.denominator)
            if m_hi * m_hi * hi.denominator < hi.numerator * s_den2:
                m_hi += 1
            m_i = max(1, (m_lo + m_hi + 1) // 2)
            s_q = Q(m_i, s_den)
            # Ensure lo + s_q^2 >= 0 (guaranteed when lo >= 0; if lo < 0 bump s_q >= sqrt(-lo))
            if lo + s_q * s_q < 0:
                need = (-lo).numerator * s_den2
                m2 = isqrt(need // (-lo).denominator) + 1
                s_q = Q(m2, s_den)
            rhc_s_list.append(RatQ.from_q(s_q))
            active.append((ln_q, w_q, s_q, lo, hi))
            c0, ca, cb = ln_q
            F_add = add_linear_to_poly2d(F_add, (c0 + s_q * s_q, ca, cb), -w_q / (2 * s_q))
        return F_add, rhc_s_list, active

    def emit_split_by_line(poly: Polygon, H: list[LineI], ya: RatQ, yb: RatQ, L_int: LineI, dep: int) -> Any:
        L_q = L_int.to_q()
        p_pos = clean_convex_poly(clip_polygon_halfplane(poly, L_q, keep_ge=True))
        p_neg = clean_convex_poly(clip_polygon_halfplane(poly, L_q, keep_ge=False))
        assert len(p_pos) >= 3 and len(p_neg) >= 3, f"Degenerate line split on {poly} by {L_int}"
        return SplitCutLine(
            L_int,
            certify_poly(p_pos, [L_int] + H, ya, yb, dep + 1),
            certify_poly(p_neg, [L_int.neg()] + H, ya, yb, dep + 1),
        )

    def peel_and_certify_poly(
        poly: Polygon, H: list[LineI], ya: RatQ, yb: RatQ,
        minor: LeafMinorant, has_crossing: bool, dep: int
    ) -> Any:
        """Peel a CCW convex k-gon into triangles via cutLine diagonals, certifying each triangle
        under `minor` (or falling back to fresh `certify_poly` if a triangle needs refinement!)."""
        poly = clean_convex_poly(poly)
        if len(poly) == 3:
            T = triangle_to_tri_i(poly)
            i0 = find_edge_witness(H, tri_edge0(T))
            i1 = find_edge_witness(H, tri_edge1(T))
            i2 = find_edge_witness(H, tri_edge2(T))
            F1, d1 = fold_hinges(F_d, specT.denP, specT.hinges, minor.thetaDen, minor.thetaH)
            F_eff, denF = fold_rhcs(F1, d1, T, specT.rhcs, minor.rhcS)
            C_eff, denC = fold_ep3s(C_d, specT.denP, specT.ep3s, minor.thetaDen, minor.thetaE)
            sub = certify_tri_fixed_minor(F_eff, denF, C_eff, denC, T, ya, yb, has_crossing, dep, dep)
            if sub is not None:
                return SplitTriNode(T, i0, i1, i2, minor, sub)
            # Fallback: refine this triangle at the SplitTree level (forced cut!)
            return force_split_poly(poly, H, ya, yb, dep)

        # k >= 4: cut along diagonal (v_0, v_2) with v_1 on pos side!
        L_diag = line_through_points(poly[0], poly[2], poly[1])
        tri_poly = (poly[0], poly[1], poly[2])
        rest_poly = (poly[0],) + poly[2:]
        pos_node = peel_and_certify_poly(tri_poly, [L_diag] + H, ya, yb, minor, has_crossing, dep)
        neg_node = peel_and_certify_poly(rest_poly, [L_diag.neg()] + H, ya, yb, minor, has_crossing, dep)
        return SplitCutLine(L_diag, pos_node, neg_node)

    def force_split_poly(poly: Polygon, H: list[LineI], ya: RatQ, yb: RatQ, dep: int,
                         cut_kind: str | None = None, cut_payload: Any = None,
                         crossing_h=None, crossing_ep3=None, active_rhc=None) -> Any:
        if crossing_h is None or crossing_ep3 is None or active_rhc is None:
            _, crossing_h = _classify_hinges_on_poly(st.hinges, poly)
            _, _, active_rhc = build_rhc_s_on_poly(poly, 18 if dep < 6 else 24)
            ya_q, yb_q = ya.to_q(), yb.to_q()
            crossing_ep3 = [(t_q, wt) for t_q, wt in st.ep3 if ya_q < t_q < yb_q]

        ya_q, yb_q = ya.to_q(), yb.to_q()
        if cut_kind == "ep3" and cut_payload is not None and ya_q < cut_payload < yb_q:
            t_rat = RatQ.from_q(cut_payload)
            return SplitCutY(t_rat, certify_poly(poly, H, ya, t_rat, dep + 1), certify_poly(poly, H, t_rat, yb, dep + 1))
        if cut_kind == "hinge" and cut_payload is not None:
            L_int, _ = line_q_to_primitive_int(cut_payload)
            p_pos = clean_convex_poly(clip_polygon_halfplane(poly, L_int.to_q(), keep_ge=True))
            p_neg = clean_convex_poly(clip_polygon_halfplane(poly, L_int.to_q(), keep_ge=False))
            if len(p_pos) >= 3 and len(p_neg) >= 3:
                return SplitCutLine(
                    L_int,
                    certify_poly(p_pos, [L_int] + H, ya, yb, dep + 1),
                    certify_poly(p_neg, [L_int.neg()] + H, ya, yb, dep + 1),
                )
        if cut_kind == "rhc" and cut_payload is not None:
            ln_q, _w, _sq, lo, hi = cut_payload
            c0, ca, cb = ln_q
            lvl = _rhc_split_level(lo, hi)
            L_int, _ = line_q_to_primitive_int((c0 - lvl, ca, cb))
            p_pos = clean_convex_poly(clip_polygon_halfplane(poly, L_int.to_q(), keep_ge=True))
            p_neg = clean_convex_poly(clip_polygon_halfplane(poly, L_int.to_q(), keep_ge=False))
            if len(p_pos) >= 3 and len(p_neg) >= 3:
                return SplitCutLine(
                    L_int,
                    certify_poly(p_pos, [L_int] + H, ya, yb, dep + 1),
                    certify_poly(p_neg, [L_int.neg()] + H, ya, yb, dep + 1),
                )
        # Fallbacks: crossing hinge -> ep3 -> worst-error rhc -> y-split -> geometric diagonal/median
        if crossing_h:
            bh = max(crossing_h, key=lambda it: it[1] * it[3] * (-it[2]) / (it[3] - it[2]))
            L_int, _ = line_q_to_primitive_int(bh[0])
            p_pos = clean_convex_poly(clip_polygon_halfplane(poly, L_int.to_q(), keep_ge=True))
            p_neg = clean_convex_poly(clip_polygon_halfplane(poly, L_int.to_q(), keep_ge=False))
            if len(p_pos) >= 3 and len(p_neg) >= 3:
                return SplitCutLine(
                    L_int,
                    certify_poly(p_pos, [L_int] + H, ya, yb, dep + 1),
                    certify_poly(p_neg, [L_int.neg()] + H, ya, yb, dep + 1),
                )
        if crossing_ep3:
            t_pick = crossing_ep3[len(crossing_ep3) // 2][0]
            t_rat = RatQ.from_q(t_pick)
            return SplitCutY(t_rat, certify_poly(poly, H, ya, t_rat, dep + 1), certify_poly(poly, H, t_rat, yb, dep + 1))
        if active_rhc:
            best_r = max(active_rhc, key=lambda it: _rhc_max_err(it[1], it[2], it[3], it[4]))
            best_err = _rhc_max_err(best_r[1], best_r[2], best_r[3], best_r[4])
            # Don't starve y-splitting or geometric splitting once RHC error is tiny
            allow_rhc_cut = (best_err >= 1e-4) and not (
                (yb_q - ya_q) > Q(1) and (best_err < 0.05 or (dep >= 4 and dep % 3 == 2))
            )
            if allow_rhc_cut:
                ln_q, _w, _sq, lo, hi = best_r
                c0, ca, cb = ln_q
                lvl = _rhc_split_level(lo, hi)
                L_int, _ = line_q_to_primitive_int((c0 - lvl, ca, cb))
                p_pos = clean_convex_poly(clip_polygon_halfplane(poly, L_int.to_q(), keep_ge=True))
                p_neg = clean_convex_poly(clip_polygon_halfplane(poly, L_int.to_q(), keep_ge=False))
                if len(p_pos) >= 3 and len(p_neg) >= 3:
                    return SplitCutLine(
                        L_int,
                        certify_poly(p_pos, [L_int] + H, ya, yb, dep + 1),
                        certify_poly(p_neg, [L_int.neg()] + H, ya, yb, dep + 1),
                    )
        if (yb_q - ya_q) > Q(1, 4):
            xs = [p[0] for p in poly]
            ys_p = [p[1] for p in poly]
            diam2 = (max(xs) - min(xs)) ** 2 + (max(ys_p) - min(ys_p)) ** 2
            dy_w = yb_q - ya_q
            if dy_w * dy_w > diam2 * Q(2) or (dep % 2 == 0 and dy_w > Q(1)):
                ym = RatQ.from_q((ya_q + yb_q) / 2)
                return SplitCutY(ym, certify_poly(poly, H, ya, ym, dep + 1), certify_poly(poly, H, ym, yb, dep + 1))
        # Peel diagonal if k >= 4, else median split longest edge of triangle!
        poly = clean_convex_poly(poly)
        if len(poly) >= 4:
            L_diag = line_through_points(poly[0], poly[2], poly[1])
            return emit_split_by_line(poly, H, ya, yb, L_diag, dep)
        T = triangle_to_tri_i(poly)
        edge = longest_edge_index(T)
        v0, v1, v2 = poly
        if edge == 0:
            mid = ((v0[0] + v1[0]) / 2, (v0[1] + v1[1]) / 2)
            L_med = line_through_points(v2, mid, v0)
        elif edge == 1:
            mid = ((v1[0] + v2[0]) / 2, (v1[1] + v2[1]) / 2)
            L_med = line_through_points(v0, mid, v1)
        else:
            mid = ((v2[0] + v0[0]) / 2, (v2[1] + v0[1]) / 2)
            L_med = line_through_points(v1, mid, v2)
        return emit_split_by_line(poly, H, ya, yb, L_med, dep)

    def certify_poly(poly: Polygon, H: list[LineI], ya: RatQ, yb: RatQ, dep: int) -> Any:
        if dep > max_depth_cap:
            raise RuntimeError(f"max_depth_cap={max_depth_cap} exceeded")
        stats.max_depth = max(stats.max_depth, dep)
        poly = clean_convex_poly(poly)
        ya_q, yb_q = ya.to_q(), yb.to_q()

        # Classify hinges (tracking exact index in specT.hinges!)
        F_base = dict(st.F_ab)
        hinge_status: list[int] = []  # -1=dropped, -2=folded, >=0=index in crossing_h
        crossing_h: list[tuple[Line, Q, Q, Q]] = []
        for ln_q, w_q in st.hinges:
            vals = [eval_line(ln_q, v) for v in poly]
            lo, hi = min(vals), max(vals)
            if lo >= 0:
                F_base = add_linear_to_poly2d(F_base, ln_q, w_q)
                hinge_status.append(-2)
            elif hi > 0:
                hinge_status.append(len(crossing_h))
                crossing_h.append((ln_q, w_q, lo, hi))
            else:
                hinge_status.append(-1)

        # RHC tangents
        F_rhc, rhc_s_list, active_rhc = build_rhc_s_on_poly(poly, 18 if dep < 6 else 24)
        if F_rhc:
            F_base = add_poly2d(F_base, F_rhc)

        # Classify ep3 (tracking exact index in specT.ep3s!)
        C_base_loc = dict(st.C_y)
        ep3_status: list[int] = []
        crossing_ep3: list[tuple[Q, Q]] = []
        for t_q, wt in st.ep3:
            if t_q <= ya_q:
                C_base_loc = add_poly1d(C_base_loc, expand_shifted_poly1d([Q(0), Q(0), Q(0), wt], t_q))
                ep3_status.append(-2)
            elif t_q < yb_q:
                ep3_status.append(len(crossing_ep3))
                crossing_ep3.append((t_q, wt))
            else:
                ep3_status.append(-1)

        has_crossing = bool(crossing_h or crossing_ep3 or active_rhc)

        # Fast path: ZERO crossing hinges/ep3 and NO active RHC -> go straight to peel_and_certify!
        if not crossing_h and not crossing_ep3:
            thetaH = [1 if s == -2 else 0 for s in hinge_status]
            thetaE = [1 if s == -2 else 0 for s in ep3_status]
            minor = LeafMinorant(thetaDen=1, thetaH=thetaH, thetaE=thetaE, rhcS=rhc_s_list)
            # If active_rhc present, quick LP/sample check first so we split RHC early if negative
            if active_rhc:
                tl0 = time.perf_counter()
                stats.n_lp += 1
                t_opt, _, _, cut_kind, cut_payload = _solve_opt_theta_dual(
                    F_base, st.A_y, st.B_y, C_base_loc, [], [], active_rhc, poly, ya_q, yb_q, False, []
                )
                stats.lp_ms += (time.perf_counter() - tl0) * 1000.0
                if t_opt <= (1e-6 if dep < 10 else 1e-9):
                    return force_split_poly(poly, H, ya, yb, dep, cut_kind, cut_payload, crossing_h, crossing_ep3, active_rhc)
            return peel_and_certify_poly(poly, H, ya, yb, minor, has_crossing, dep)

        # Counterexample-refined LP loop on polygon `poly`
        extra_pts: list[tuple[float, float, float]] = []
        accepted_minor: LeafMinorant | None = None
        cut_kind = None
        cut_payload = None

        from sos3d_exact_sos import build_3d_vw_s, fast_min_3d_pt
        from sos3d_geom import triangulate_polygon

        for _round in range(3):
            tl0 = time.perf_counter()
            stats.n_lp += 1
            t_opt, th_h, th_e, cut_kind, cut_payload = _solve_opt_theta_dual(
                F_base, st.A_y, st.B_y, C_base_loc,
                crossing_h, crossing_ep3, active_rhc,
                poly, ya_q, yb_q, False, extra_pts,
            )
            stats.lp_ms += (time.perf_counter() - tl0) * 1000.0

            t_thresh = 1e-6 if dep < 10 else 1e-9
            if t_opt <= t_thresh:
                break

            q_den = 4096 if t_opt < 1e-3 else 1024
            F_eff = dict(F_base)
            th_h_int = [max(0, min(q_den, int(round(th * q_den)))) for th in th_h]
            for (ln_q, w_q, _lo, _hi), ti in zip(crossing_h, th_h_int):
                if ti > 0:
                    F_eff = add_linear_to_poly2d(F_eff, ln_q, w_q * Q(ti, q_den))
            C_eff = dict(C_base_loc)
            th_e_int = [max(0, min(q_den, int(round(th * q_den)))) for th in th_e]
            for (t_q, wt), ti in zip(crossing_ep3, th_e_int):
                if ti > 0:
                    C_eff = add_poly1d(C_eff, expand_shifted_poly1d([Q(0), Q(0), Q(0), wt * Q(ti, q_den)], t_q))

            tris = triangulate_polygon(poly)
            worst_fmin = 1e30
            worst_pt = None
            for tr in tris:
                pd = build_3d_vw_s(F_eff, st.A_y, st.B_y, C_eff, tr, ya_q, yb_q)
                fm, vm, wm, sm = fast_min_3d_pt(pd)
                if fm < worst_fmin:
                    worst_fmin = fm
                    um = 1.0 - vm - wm
                    a_s = um * float(tr[0][0]) + vm * float(tr[1][0]) + wm * float(tr[2][0])
                    b_s = um * float(tr[0][1]) + vm * float(tr[1][1]) + wm * float(tr[2][1])
                    y_s = 0.5 * float(ya_q + yb_q) + 0.5 * float(yb_q - ya_q) * sm
                    worst_pt = (a_s, b_s, y_s)

            if worst_fmin >= -1e-10:
                thetaH = [q_den if s == -2 else (0 if s == -1 else th_h_int[s]) for s in hinge_status]
                thetaE = [q_den if s == -2 else (0 if s == -1 else th_e_int[s]) for s in ep3_status]
                accepted_minor = LeafMinorant(thetaDen=q_den, thetaH=thetaH, thetaE=thetaE, rhcS=rhc_s_list)
                break
            if worst_pt is not None:
                extra_pts.append(worst_pt)
            else:
                break

        if accepted_minor is None:
            return force_split_poly(poly, H, ya, yb, dep, cut_kind, cut_payload, crossing_h, crossing_ep3, active_rhc)

        return peel_and_certify_poly(poly, H, ya, yb, accepted_minor, has_crossing, dep)

    ya_rat = RatQ.from_q(ya_q)
    yb_rat = RatQ.from_q(yb_q)
    tree = certify_poly(BASE_TRIANGLE, BASE_LINES, ya_rat, yb_rat, 0)
    stats.wall_ms = (time.perf_counter() - t0) * 1000.0
    return spec, specT, tree, stats


def certify_state_to_poly3d(
    st_exact: LeafAffineState,
    sos_engine: ExactSOS3DEngine,
    fast_bern_max_leaves: int = 7,
    trunc_bits: int = 48,
    max_depth_cap: int = 24,
) -> tuple[Poly3DSpec, Poly3DCert, CertStats]:
    """Certify a non-smooth LeafAffineState into verified `(spec, Poly3DCert, stats)`."""
    spec, specT, tree, stats = _certify_state_on_y_interval(
        st_exact, Q(0), st_exact.K, sos_engine,
        fast_bern_max_leaves=fast_bern_max_leaves,
        trunc_bits=trunc_bits,
        max_depth_cap=max_depth_cap,
        check_tail=True,
    )
    cert = Poly3DCert(specT=specT, tree=tree)
    if not verify_cert_py(spec, cert):
        raise RuntimeError("Bit-exact Python kernel self-check FAILED!")
    return spec, cert, stats


def certify_panel_to_poly3d(
    st_panel: LeafAffineState,
    ya_q: Q,
    yb_q: Q,
    sos_engine: ExactSOS3DEngine,
    fast_bern_max_leaves: int = 7,
    trunc_bits: int = 48,
    max_depth_cap: int = 16,
    poly_bits: int = 64,
    w_bits: int = 48,
) -> tuple[Poly3DSpec, PanelCert3D, CertStats]:
    """Certify a non-smooth panel LeafAffineState on `T_0 x [ya_q, yb_q]` into verified `(spec, PanelCert3D, stats)`."""
    spec, specT, tree, stats = _certify_state_on_y_interval(
        st_panel, ya_q, yb_q, sos_engine,
        fast_bern_max_leaves=fast_bern_max_leaves,
        trunc_bits=trunc_bits,
        max_depth_cap=max_depth_cap,
        check_tail=False,
        poly_bits=poly_bits,
        w_bits=w_bits,
    )
    panel = PanelCert3D(ya=RatQ.from_q(ya_q), yb=RatQ.from_q(yb_q), specT=specT, tree=tree)
    if not verify_panel3d_py(spec, panel):
        raise RuntimeError(f"Bit-exact Python checkPanel3D self-check FAILED on [{ya_q}, {yb_q}]!")
    return spec, panel, stats


@dataclass
class SmoothStateCert:
    c: int
    K: RatQ
    panels: list[tuple[Poly3DSpec, PanelCert3D, CertStats]]
    tail_spec: Poly3DSpec
    tail0_panel: PanelCert3D
    tail0_stats: CertStats


def _compute_smooth_tail_info(st: LeafAffineState) -> tuple[Poly1D, Poly1D, Poly1D, Q, Q]:
    """Exact tail data `(A_tail, B_tail, C_tail, sum_erf_net, tail_err_q)` for smooth state `st` on `y >= K`."""
    from flint import arb, ctx
    import certify_phi_subsolution as M
    import exact_q9 as EQ9

    C_tail = dict(st.C_y)
    for t_q, wt in st.ep3:
        if t_q <= st.K:
            C_tail = add_poly1d(C_tail, expand_shifted_poly1d([Q(0), Q(0), Q(0), wt], t_q))

    erf_terms = tuple((b_q, wp_q - wn_q) for b_q, wp_q, wn_q in st.erf_lin if wp_q != wn_q)
    old_dps = ctx.dps
    ctx.dps = 40
    try:
        K_a = M.q_to_arb(st.K)
        tail_err_a = arb(0)
        for g_q, _, wn_q in st.exp_y:
            if wn_q > 0:
                tail_err_a += M.q_to_arb(wn_q) * (-M.q_to_arb(g_q) * K_a * K_a).exp()
        for b_q, wp_q, wn_q in st.erf_lin:
            w_abs = wp_q + wn_q
            if w_abs > 0:
                ba = M.q_to_arb(b_q)
                err_c = (ba * K_a).erfc()
                if st.c != 0:
                    bra = EQ9.erf_beta_star_arb(b_q, st.R[0], st.R[1], st.V[0], st.V[1])
                    err_c += (bra * K_a).erfc()
                tail_err_a += M.q_to_arb(w_abs) * err_c
        tail_err_q = Q(0) if bool(arb(tail_err_a.upper()) <= 0) else EQ9._arb_upper_to_q_safe(tail_err_a, bits=24)
    finally:
        ctx.dps = old_dps
    sum_erf_net = sum((wnet for _, wnet in erf_terms), Q(0))
    return dict(st.A_y), dict(st.B_y), C_tail, sum_erf_net, tail_err_q


def certify_smooth_state_to_panels(
    st_exact: LeafAffineState,
    sos_engine: ExactSOS3DEngine,
    fast_bern_max_leaves: int = 7,
    trunc_bits: int = 48,
) -> SmoothStateCert:
    """Certify a smooth `low_beta` (`exp_y`/`erf_lin`) LeafAffineState via adaptive exact
    Taylor-(5,9) `PanelCert3D` panels tiling `[0, K]` plus exact `tail_spec` (`checkTail3D` + `tail0` slice)."""
    from sos3d_exact_sos import taylor_hi_lower_on_seg_arb, build_3d_vw_s, fast_min_3d_pt

    # 1. Tail y >= K: checkTail3D on tail_spec + 2D PanelCert3D slice at ya = yb = K
    A_tail, B_tail, C_tail, sum_erf_net, tail_err_q = _compute_smooth_tail_info(st_exact)
    F_tail = add_linear_to_poly2d(
        st_exact.F_ab, (-(st_exact.c * sum_erf_net + tail_err_q), sum_erf_net, Q(0))
    )
    tail_st = LeafAffineState(
        c=st_exact.c, r0=st_exact.r0, K=st_exact.K,
        R=st_exact.R, B=st_exact.B, V=st_exact.V,
        F_ab=F_tail, A_y=A_tail, B_y=B_tail, C_y=C_tail,
        hinges=list(st_exact.hinges), rhcs=list(st_exact.rhcs),
        ep3=(), exp_y=(), erf_lin=(),
    )
    tail_spec, tail0_panel, tail0_stats = certify_panel_to_poly3d(
        tail_st, st_exact.K, st_exact.K, sos_engine,
        fast_bern_max_leaves=fast_bern_max_leaves, trunc_bits=trunc_bits, max_depth_cap=24,
    )
    if not verify_tail_py(tail_spec):
        raise RuntimeError(f"checkTail3D failed on smooth tail_spec (c={st_exact.c})!")

    # 2. Adaptive Taylor-(5,9) y-panels covering [0, K]
    base_knots = sorted(set([Q(0), st_exact.K] + [t_q for t_q, _ in st_exact.ep3]))
    exp_terms = tuple((g_q, wp_q - wn_q) for g_q, wp_q, wn_q in st_exact.exp_y if wp_q != wn_q)
    erf_terms = tuple((b_q, wp_q - wn_q) for b_q, wp_q, wn_q in st_exact.erf_lin if wp_q != wn_q)

    def _add_ep3_to_C(C_base: Poly1D, ya: Q) -> Poly1D:
        out = dict(C_base)
        for t_q, wt in st_exact.ep3:
            if t_q <= ya:
                out = add_poly1d(out, expand_shifted_poly1d([Q(0), Q(0), Q(0), wt], t_q))
        return out

    work: list[tuple[Q, Q]] = list(zip(base_knots[:-1], base_knots[1:]))
    panels: list[tuple[Poly3DSpec, PanelCert3D, CertStats]] = []
    min_width = Q(1, 256)

    while work:
        ya, yb = work.pop(0)
        ym_q, q1d, qa, dq = taylor_hi_lower_on_seg_arb(
            ya, yb, st_exact.c, exp_terms, erf_terms,
            st_exact.R[0], st_exact.R[1], st_exact.V[0], st_exact.V[1],
            deg_1d=9, deg_a=5,
        )
        # If Taylor error is huge and we can split, bisect immediately without calling SDP
        if dq > Q(1, 10) and (yb - ya) > min_width:
            mid = (ya + yb) / 2
            work.insert(0, (mid, yb))
            work.insert(0, (ya, mid))
            continue

        A_seg = add_poly1d(st_exact.A_y, expand_shifted_poly1d(qa, ym_q))
        C_seg = add_poly1d(_add_ep3_to_C(st_exact.C_y, ya), expand_shifted_poly1d(q1d, ym_q))
        C_seg[0] = C_seg.get(0, Q(0)) - dq

        # Fast sample negativity check when no hinges/rhcs: bisect early if Taylor error ate margin
        if not st_exact.hinges and not st_exact.rhcs and (yb - ya) > min_width:
            pd = build_3d_vw_s(st_exact.F_ab, A_seg, st_exact.B_y, C_seg, BASE_TRIANGLE, ya, yb)
            fm, _, _, _ = fast_min_3d_pt(pd)
            if fm <= 1e-8:
                mid = (ya + yb) / 2
                work.insert(0, (mid, yb))
                work.insert(0, (ya, mid))
                continue

        panel_st = LeafAffineState(
            c=st_exact.c, r0=st_exact.r0, K=yb,
            R=st_exact.R, B=st_exact.B, V=st_exact.V,
            F_ab=dict(st_exact.F_ab), A_y=A_seg, B_y=dict(st_exact.B_y), C_y=C_seg,
            hinges=list(st_exact.hinges), rhcs=list(st_exact.rhcs),
            ep3=(), exp_y=(), erf_lin=(),
        )
        can_split = (yb - ya) > min_width
        try:
            pspec, pcert, pstats = certify_panel_to_poly3d(
                panel_st, ya, yb, sos_engine,
                fast_bern_max_leaves=fast_bern_max_leaves,
                trunc_bits=trunc_bits,
                max_depth_cap=8 if can_split else 24,
                poly_bits=64,
            )
            panels.append((pspec, pcert, pstats))
        except Exception:
            if can_split:
                mid = (ya + yb) / 2
                work.insert(0, (mid, yb))
                work.insert(0, (ya, mid))
            else:
                # Final fallback with higher specT precision
                pspec, pcert, pstats = certify_panel_to_poly3d(
                    panel_st, ya, yb, sos_engine,
                    fast_bern_max_leaves=fast_bern_max_leaves,
                    trunc_bits=trunc_bits,
                    max_depth_cap=24,
                    poly_bits=80,
                )
                panels.append((pspec, pcert, pstats))

    # Verify exact contiguous tiling of [0, K]
    assert panels and panels[0][1].ya.to_q() == Q(0), "Panels do not start at 0"
    for i in range(len(panels) - 1):
        assert panels[i][1].yb.to_q() == panels[i + 1][1].ya.to_q(), "Non-contiguous panels"
    assert panels[-1][1].yb.to_q() == st_exact.K, "Panels do not end at K"

    return SmoothStateCert(
        c=st_exact.c, K=RatQ.from_q(st_exact.K),
        panels=panels, tail_spec=tail_spec,
        tail0_panel=tail0_panel, tail0_stats=tail0_stats,
    )


# ============================================================================
# 8. Clean Lean 4 Code Exporter (pure Init!)
# ============================================================================

def fmt_int(x: int) -> str:
    return f"({x})" if x < 0 else str(x)


def fmt_rat(q: RatQ) -> str:
    return f"⟨{fmt_int(q.num)}, {q.den}⟩"


def fmt_line(L: LineI) -> str:
    return f"⟨{fmt_int(L.c0)}, {fmt_int(L.ca)}, {fmt_int(L.cb)}⟩"


def fmt_tri(T: TriI) -> str:
    return f"⟨{fmt_int(T.a0)}, {fmt_int(T.b0)}, {fmt_int(T.a1)}, {fmt_int(T.b1)}, {fmt_int(T.a2)}, {fmt_int(T.b2)}, {T.den}⟩"


def fmt_spec(spec: Poly3DSpec, indent: str = "  ") -> str:
    lines = ["{"]
    lines.append(f"{indent}denP := {spec.denP}")
    lines.append(f"{indent}K := {fmt_rat(spec.K)}")
    f_str = ", ".join(f"({ia}, {ib}, {fmt_int(c)})" for ia, ib, c in spec.fTerms)
    a_str = ", ".join(f"({iy}, {fmt_int(c)})" for iy, c in spec.aTerms)
    b_str = ", ".join(f"({iy}, {fmt_int(c)})" for iy, c in spec.bTerms)
    c_str = ", ".join(f"({iy}, {fmt_int(c)})" for iy, c in spec.cTerms)
    lines.append(f"{indent}fTerms := [{f_str}]")
    lines.append(f"{indent}aTerms := [{a_str}]")
    lines.append(f"{indent}bTerms := [{b_str}]")
    lines.append(f"{indent}cTerms := [{c_str}]")
    if spec.hinges:
        h_items = ",\n".join(f"{indent}  ⟨{fmt_line(h.line)}, {h.wNum}, {h.wDen}⟩" for h in spec.hinges)
        lines.append(f"{indent}hinges := [\n{h_items}\n{indent}]")
    else:
        lines.append(f"{indent}hinges := []")
    if spec.ep3s:
        e_items = ", ".join(f"⟨{fmt_rat(e.t)}, {e.wNum}, {e.wDen}⟩" for e in spec.ep3s)
        lines.append(f"{indent}ep3s := [{e_items}]")
    else:
        lines.append(f"{indent}ep3s := []")
    if spec.rhcs:
        r_items = ", ".join(f"⟨{fmt_line(r.line)}, {r.rDen}, {r.wNum}, {r.wDen}⟩" for r in spec.rhcs)
        lines.append(f"{indent}rhcs := [{r_items}]")
    else:
        lines.append(f"{indent}rhcs := []")
    lines.append("}")
    return "\n".join(lines)


def fmt_minor(m: LeafMinorant) -> str:
    th = ", ".join(str(x) for x in m.thetaH)
    te = ", ".join(str(x) for x in m.thetaE)
    rs = ", ".join(fmt_rat(q) for q in m.rhcS)
    return f"⟨{m.thetaDen}, [{th}], [{te}], [{rs}]⟩"


def fmt_tri_tree(node: Any, ind: int = 2) -> str:
    sp = " " * ind
    if isinstance(node, TriLeafBern):
        c = node.cert
        return f"{sp}.triLeafBern ⟨{c.truncBits}, {c.ctxBits}⟩"
    if isinstance(node, TriLeafSOS):
        c = node.cert
        def fmt_sqs(lst):
            return "[" + ", ".join(f"⟨{sq.d}, {sq.packed}⟩" for sq in lst) + "]"
        return (
            f"{sp}.triLeafSOS ⟨{c.truncBits}, {c.ctxBits}, {c.dShift}, {c.pBits},\n"
            f"{sp}  {fmt_sqs(c.q0)},\n"
            f"{sp}  {fmt_sqs(c.qs)},\n"
            f"{sp}  {fmt_sqs(c.quv)},\n"
            f"{sp}  {fmt_sqs(c.qvw)},\n"
            f"{sp}  {fmt_sqs(c.qwu)}⟩"
        )
    if isinstance(node, TriCutY):
        return (
            f"{sp}.triCutY {fmt_rat(node.ym)}\n"
            f"{sp}  (\n{fmt_tri_tree(node.lo, ind + 4)}\n{sp}  )\n"
            f"{sp}  (\n{fmt_tri_tree(node.hi, ind + 4)}\n{sp}  )"
        )
    if isinstance(node, TriBisect):
        return (
            f"{sp}.triBisect {node.edge}\n"
            f"{sp}  (\n{fmt_tri_tree(node.l, ind + 4)}\n{sp}  )\n"
            f"{sp}  (\n{fmt_tri_tree(node.r, ind + 4)}\n{sp}  )"
        )
    raise TypeError(node)


def fmt_split_tree(node: Any, ind: int = 2) -> str:
    sp = " " * ind
    if isinstance(node, SplitCutLine):
        return (
            f"{sp}.cutLine {fmt_line(node.L)}\n"
            f"{sp}  (\n{fmt_split_tree(node.pos, ind + 4)}\n{sp}  )\n"
            f"{sp}  (\n{fmt_split_tree(node.neg, ind + 4)}\n{sp}  )"
        )
    if isinstance(node, SplitCutY):
        return (
            f"{sp}.cutY {fmt_rat(node.t)}\n"
            f"{sp}  (\n{fmt_split_tree(node.lo, ind + 4)}\n{sp}  )\n"
            f"{sp}  (\n{fmt_split_tree(node.hi, ind + 4)}\n{sp}  )"
        )
    if isinstance(node, SplitTriNode):
        return (
            f"{sp}.triNode {fmt_tri(node.T)} {node.i0} {node.i1} {node.i2}\n"
            f"{sp}  {fmt_minor(node.minor)}\n"
            f"{sp}  (\n{fmt_tri_tree(node.sub, ind + 4)}\n{sp}  )"
        )
    raise TypeError(node)


def _count_split_nodes(node: Any) -> int:
    if isinstance(node, SplitCutLine):
        return 1 + _count_split_nodes(node.pos) + _count_split_nodes(node.neg)
    if isinstance(node, SplitCutY):
        return 1 + _count_split_nodes(node.lo) + _count_split_nodes(node.hi)
    return 1


def emit_split_tree_hoisted(node: Any, prefix: str, max_inline: int = 8) -> tuple[list[str], str]:
    """Emit a SplitTree bottom-up, hoisting large subtrees into `private def`s so Lean
    never hits `maxRecDepth` during term elaboration."""
    defs: list[str] = []
    counter = [0]

    def go(n: Any, depth: int) -> str:
        if isinstance(n, SplitTriNode):
            body = fmt_split_tree(n, 2)
            if depth >= 3:
                name = f"{prefix}_t{counter[0]}"
                counter[0] += 1
                defs.append(f"private def {name} : SplitTree :=\n{body}\n")
                return name
            return body
        if isinstance(n, SplitCutLine):
            s_pos = go(n.pos, depth + 1)
            s_neg = go(n.neg, depth + 1)
            expr = f"  .cutLine {fmt_line(n.L)}\n    ({s_pos.strip()})\n    ({s_neg.strip()})"
            if depth >= 3 or _count_split_nodes(n) >= max_inline:
                name = f"{prefix}_t{counter[0]}"
                counter[0] += 1
                defs.append(f"private def {name} : SplitTree :=\n{expr}\n")
                return name
            return expr
        if isinstance(n, SplitCutY):
            s_lo = go(n.lo, depth + 1)
            s_hi = go(n.hi, depth + 1)
            expr = f"  .cutY {fmt_rat(n.t)}\n    ({s_lo.strip()})\n    ({s_hi.strip()})"
            if depth >= 3 or _count_split_nodes(n) >= max_inline:
                name = f"{prefix}_t{counter[0]}"
                counter[0] += 1
                defs.append(f"private def {name} : SplitTree :=\n{expr}\n")
                return name
            return expr
        raise TypeError(n)

    root_expr = go(node, 0)
    return defs, root_expr


def _count_tri_leaves(node: Any) -> int:
    if isinstance(node, (TriLeafBern, TriLeafSOS)):
        return 1
    if isinstance(node, TriCutY):
        return _count_tri_leaves(node.lo) + _count_tri_leaves(node.hi)
    if isinstance(node, TriBisect):
        return _count_tri_leaves(node.l) + _count_tri_leaves(node.r)
    return 1


def _count_split_leaves(node: Any) -> int:
    if isinstance(node, SplitCutLine):
        return _count_split_leaves(node.pos) + _count_split_leaves(node.neg)
    if isinstance(node, SplitCutY):
        return _count_split_leaves(node.lo) + _count_split_leaves(node.hi)
    if isinstance(node, SplitTriNode):
        return _count_tri_leaves(node.sub)
    return 1


def emit_split_tree_chunked(
    node: Any,
    tag: str,
    spec_k: RatQ,
    max_chunk_leaves: int = 12,
    max_inline: int = 8,
    ya_init: RatQ | None = None,
) -> tuple[list[str], str, list[str], str]:
    """Emit a SplitTree bottom-up, hoisting large subtrees into `private def`s AND emitting
    chunked `private theorem`s (each ≤ max_chunk_leaves leaves, verified by `decide +kernel`)
    plus a compact zero-axiom combinator proof term for the whole tree."""
    defs: list[str] = []
    thms: list[str] = []
    t_counter = [0]
    c_counter = [0]

    def emit_def_only(n: Any, depth: int) -> str:
        if isinstance(n, SplitTriNode):
            body = fmt_split_tree(n, 2)
            if depth >= 2:
                name = f"{tag}_t{t_counter[0]}"
                t_counter[0] += 1
                defs.append(f"private def {name} : SplitTree :=\n{body}\n")
                return name
            return body
        if isinstance(n, SplitCutLine):
            s_pos = emit_def_only(n.pos, depth + 1)
            s_neg = emit_def_only(n.neg, depth + 1)
            expr = f"  .cutLine {fmt_line(n.L)}\n    ({s_pos.strip()})\n    ({s_neg.strip()})"
            if depth >= 2 or _count_split_nodes(n) >= max_inline:
                name = f"{tag}_t{t_counter[0]}"
                t_counter[0] += 1
                defs.append(f"private def {name} : SplitTree :=\n{expr}\n")
                return name
            return expr
        if isinstance(n, SplitCutY):
            s_lo = emit_def_only(n.lo, depth + 1)
            s_hi = emit_def_only(n.hi, depth + 1)
            expr = f"  .cutY {fmt_rat(n.t)}\n    ({s_lo.strip()})\n    ({s_hi.strip()})"
            if depth >= 2 or _count_split_nodes(n) >= max_inline:
                name = f"{tag}_t{t_counter[0]}"
                t_counter[0] += 1
                defs.append(f"private def {name} : SplitTree :=\n{expr}\n")
                return name
            return expr
        raise TypeError(n)

    def fmt_H(h_expr: str) -> str:
        return h_expr

    def walk(n: Any, h_expr: str, ya: RatQ, yb: RatQ) -> tuple[str, str]:
        """Returns (tree_expr, proof_expr) for `checkSplitTree ... h_expr ya yb tree = true`."""
        n_leaves = _count_split_leaves(n)
        if n_leaves <= max_chunk_leaves or isinstance(n, SplitTriNode):
            sub_expr = emit_def_only(n, 2)
            sub_name = sub_expr.strip()
            if not sub_name.startswith(f"{tag}_t"):
                sub_name = f"{tag}_t{t_counter[0]}"
                t_counter[0] += 1
                defs.append(f"private def {sub_name} : SplitTree :=\n{sub_expr}\n")
            chk_name = f"{tag}_chk{c_counter[0]}"
            c_counter[0] += 1
            thms.append(
                f"set_option maxHeartbeats 1000000 in\n"
                f"private theorem {chk_name} :\n"
                f"    checkSplitTree ctx160 {tag}_specT {tag}_F {tag}_A {tag}_B {tag}_C\n"
                f"      ({h_expr}) {fmt_rat(ya)} {fmt_rat(yb)} {sub_name} = true := by\n"
                f"  decide +kernel\n"
            )
            return sub_name, chk_name
        if isinstance(n, SplitCutLine):
            l_str = fmt_line(n.L)
            e_pos, p_pos = walk(n.pos, f"{l_str} :: {h_expr}", ya, yb)
            e_neg, p_neg = walk(n.neg, f"negLine {l_str} :: {h_expr}", ya, yb)
            name = f"{tag}_t{t_counter[0]}"
            t_counter[0] += 1
            defs.append(
                f"private def {name} : SplitTree :=\n"
                f"  .cutLine {l_str} ({e_pos}) ({e_neg})\n"
            )
            return name, f"split_cutLine_ok (rfl : {name} = _) ({p_pos}) ({p_neg})"
        if isinstance(n, SplitCutY):
            t_str = fmt_rat(n.t)
            e_lo, p_lo = walk(n.lo, h_expr, ya, n.t)
            e_hi, p_hi = walk(n.hi, h_expr, n.t, yb)
            name = f"{tag}_t{t_counter[0]}"
            t_counter[0] += 1
            defs.append(
                f"private def {name} : SplitTree :=\n"
                f"  .cutY {t_str} ({e_lo}) ({e_hi})\n"
            )
            return name, f"split_cutY_ok (rfl : {name} = _) (by decide +kernel) ({p_lo}) ({p_hi})"
        raise TypeError(n)

    root_name, proof_expr = walk(node, "baseLines", ya_init if ya_init is not None else RatQ(0, 1), spec_k)
    return defs, root_name, thms, proof_expr


def _emit_panel_defs(
    tag: str,
    spec: Poly3DSpec,
    panel: PanelCert3D,
    st: CertStats,
    parts: list[str],
    emit_spec: bool = True,
    spec_name: str | None = None,
    chunk_thresh: int = 12,
) -> bool:
    """Append Lean definitions and `decide +kernel` proof for one `PanelCert3D`."""
    tot_leaves = st.bern_leaves + st.sos_leaves
    sname = spec_name or f"{tag}_spec"
    parts.append(
        f"-- Panel [{panel.ya.to_q()}, {panel.yb.to_q()}]: {tot_leaves} leaves "
        f"({st.bern_leaves} Bern + {st.sos_leaves} SOS), "
        f"sq3={st.tot_sq_3d}, sq2={st.tot_sq_2d}, max_ctxBits={st.max_ctx_bits}"
    )
    if emit_spec:
        parts.append(f"def {sname} : Poly3DSpec :=")
        parts.append(fmt_spec(spec))
        parts.append("")
    parts.append(f"def {tag}_specT : Poly3DSpec :=")
    parts.append(fmt_spec(panel.specT))
    parts.append("")
    if tot_leaves <= chunk_thresh:
        sub_defs, root_expr = emit_split_tree_hoisted(panel.tree, tag)
        if sub_defs:
            parts.extend(sub_defs)
        parts.append(f"def {tag}_cert : PanelCert3D :=")
        parts.append(f"  ⟨{fmt_rat(panel.ya)}, {fmt_rat(panel.yb)}, {tag}_specT,")
        parts.append(f"    {root_expr.strip()}")
        parts.append("  ⟩")
        parts.append("")
        parts.append("set_option maxHeartbeats 1000000 in")
        parts.append(f"theorem {tag}_ok : checkPanel3D {sname} {tag}_cert = true := by")
        parts.append("  decide +kernel")
        parts.append("")
        return False
    parts.append(f"private def {tag}_F : Poly2DInt := fTermsToDense {tag}_specT.fTerms")
    parts.append(f"private def {tag}_A : Poly1DInt := yTermsToDense {tag}_specT.aTerms")
    parts.append(f"private def {tag}_B : Poly1DInt := yTermsToDense {tag}_specT.bTerms")
    parts.append(f"private def {tag}_C : Poly1DInt := yTermsToDense {tag}_specT.cTerms")
    parts.append("")
    sub_defs, root_name, chk_thms, proof_expr = emit_split_tree_chunked(
        panel.tree, tag, panel.yb, max_chunk_leaves=chunk_thresh, ya_init=panel.ya
    )
    parts.extend(sub_defs)
    parts.append(f"def {tag}_cert : PanelCert3D := ⟨{fmt_rat(panel.ya)}, {fmt_rat(panel.yb)}, {tag}_specT, {root_name}⟩")
    parts.append("")
    parts.append("set_option maxHeartbeats 1000000 in")
    parts.append(
        f"private theorem {tag}_hdr :\n"
        f"    (Nat.blt 0 {tag}_cert.ya.den && Nat.blt 0 {tag}_cert.yb.den\n"
        f"     && intLe 0 {tag}_cert.ya.num && ratLe {tag}_cert.ya {tag}_cert.yb\n"
        f"     && checkStateLowerBoundOn {sname} {tag}_specT {tag}_cert.yb) = true := by\n"
        f"  decide +kernel\n"
    )
    parts.extend(chk_thms)
    parts.append(f"theorem {tag}_ok : checkPanel3D {sname} {tag}_cert = true :=")
    parts.append(f"  panel3D_ok_of rfl rfl rfl rfl {tag}_hdr ({proof_expr})")
    parts.append("")
    return True


def emit_lowbeta_lean(
    module_name: str,
    cover_name: str,
    leaf_items: list[tuple[int, list[SmoothStateCert]]],
    out_path: Path,
) -> None:
    """Emit a pure-Init Lean file verifying all smooth `low_beta` Taylor-(5,9) panels and tails
    via `checkPanel3D` and `checkTail3D` (`decide +kernel`, `[propext]` only, ZERO Mathlib imports)."""
    c_names = {-1: "cm1", 0: "c0", 1: "cp1"}
    body: list[str] = []
    state_panel_list_names: list[str] = []
    tail_entry_lines: list[str] = []
    tail_ok_exprs: list[str] = []
    range_lines: list[str] = []
    used_chunked = False
    tot_panels = 0
    tot_bern = 0
    tot_sos = 0

    for lid, states_res in leaf_items:
        for sc in states_res:
            cn = c_names[sc.c]
            st_tag = f"leaf{lid}_{cn}"
            p_entries: list[str] = []
            p_oks: list[str] = []
            p_ranges: list[str] = []
            for p_idx, (pspec, pcert, pst) in enumerate(sc.panels):
                ptag = f"{st_tag}_p{p_idx}"
                tot_panels += 1
                tot_bern += pst.bern_leaves
                tot_sos += pst.sos_leaves
                if _emit_panel_defs(ptag, pspec, pcert, pst, body, chunk_thresh=12):
                    used_chunked = True
                p_entries.append(f"  ({lid}, {sc.c}, {ptag}_spec, {ptag}_cert)")
                p_oks.append(f"{ptag}_ok")
                p_ranges.append(f"({fmt_rat(pcert.ya)}, {fmt_rat(pcert.yb)})")

            # Per-state panel list & proof (keeps right-nesting tiny!)
            body.append(f"def {st_tag}_panels : List (Nat × Int × Poly3DSpec × PanelCert3D) := [")
            body.append(",\n".join(p_entries))
            body.append("]")
            body.append("")
            body.append(f"theorem {st_tag}_panels_length : {st_tag}_panels.length = {len(p_entries)} := rfl")
            body.append("")
            body.append(f"theorem {st_tag}_panels_ok : {st_tag}_panels.all (fun e => checkPanel3D e.2.2.1 e.2.2.2) = true :=")
            for i, ok_name in enumerate(p_oks):
                if i == len(p_oks) - 1:
                    body.append(f"  all_cons_ok {ok_name} rfl" + ")" * i)
                else:
                    body.append(f"  all_cons_ok {ok_name} (")
            body.append("")
            state_panel_list_names.append(f"{st_tag}_panels")
            range_lines.append(f"  ({lid}, {sc.c}, {fmt_rat(sc.K)}, [{', '.join(p_ranges)}])")

            # Tail (y >= K): tail_spec + checkTail3D + tail0 slice at ya = yb = K
            ttag = f"{st_tag}_tail0"
            tspec_name = f"{st_tag}_tail_spec"
            tot_bern += sc.tail0_stats.bern_leaves
            tot_sos += sc.tail0_stats.sos_leaves
            if _emit_panel_defs(ttag, sc.tail_spec, sc.tail0_panel, sc.tail0_stats, body, emit_spec=True, spec_name=tspec_name, chunk_thresh=12):
                used_chunked = True
            body.append("set_option maxHeartbeats 1000000 in")
            body.append(f"theorem {st_tag}_tail_ok : checkTail3D {tspec_name} = true := by")
            body.append("  decide +kernel")
            body.append("")
            tail_entry_lines.append(f"  ({lid}, {sc.c}, {tspec_name}, {ttag}_cert)")
            tail_ok_exprs.append(f"(bool_and_ok {st_tag}_tail_ok {ttag}_ok)")

    parts = [
        "import YuQ9.Cert.Poly3DKernel",
        "",
        "/-!",
        f"# `{module_name}`: Pure-`Init` Smooth `low_beta` Taylor-(5,9) `PanelCert3D` Certificates",
        "",
        f"Auto-generated from `{cover_name}`: `{len(leaf_items)}` smooth leaves (`{len(tail_entry_lines)}` states),",
        f"`{tot_panels}` Taylor-(5,9) `y`-panels + `{len(tail_entry_lines)}` `tail0` slices (`{tot_bern}` Bern + `{tot_sos}` SOS sub-leaves).",
        "ZERO Mathlib imports, ZERO `native_decide`, ZERO `sorry` (`[propext]` only).",
        "-/",
        "",
        f"namespace {module_name}",
        "",
        "open YuQ9.Cert.Poly3D",
        "",
        "private theorem bool_and_ok {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by",
        "  cases a",
        "  · cases ha",
        "  · cases b",
        "    · cases hb",
        "    · rfl",
        "",
        "private theorem all_cons_ok {α : Type} {f : α → Bool} {x : α} {xs : List α}",
        "    (hx : f x = true) (hxs : xs.all f = true) : (x :: xs).all f = true := by",
        "  simp only [List.all_cons, hx, hxs, Bool.and_true]",
        "",
        "private theorem len_flatten_cons {α : Type} {x : List α} {xs : List (List α)} {m n : Nat}",
        "    (hx : x.length = m) (hxs : xs.flatten.length = n) :",
        "    (x :: xs).flatten.length = m + n := by",
        "  simp only [List.flatten_cons, List.length_append, hx, hxs]",
        "",
        "private theorem all_flatten_cons {α : Type} {f : α → Bool} {x : List α} {xs : List (List α)}",
        "    (hx : x.all f = true) (hxs : xs.flatten.all f = true) :",
        "    (x :: xs).flatten.all f = true := by",
        "  simp only [List.flatten_cons, List.all_append, hx, hxs, Bool.and_true]",
        "",
    ]
    if used_chunked:
        parts.extend([
            "private theorem split_cutLine_ok {spec F A B C H ya yb tree L pos neg}",
            "    (heq : tree = .cutLine L pos neg)",
            "    (h1 : checkSplitTree ctx160 spec F A B C (L :: H) ya yb pos = true)",
            "    (h2 : checkSplitTree ctx160 spec F A B C (negLine L :: H) ya yb neg = true) :",
            "    checkSplitTree ctx160 spec F A B C H ya yb tree = true := by",
            "  cases heq; exact bool_and_ok h1 h2",
            "",
            "private theorem split_cutY_ok {spec F A B C H ya yb tree t lo hi}",
            "    (heq : tree = .cutY t lo hi)",
            "    (ht : (Nat.blt 0 t.den && ratLe ya t && ratLe t yb) = true)",
            "    (h1 : checkSplitTree ctx160 spec F A B C H ya t lo = true)",
            "    (h2 : checkSplitTree ctx160 spec F A B C H t yb hi = true) :",
            "    checkSplitTree ctx160 spec F A B C H ya yb tree = true := by",
            "  cases heq; exact bool_and_ok (bool_and_ok ht h1) h2",
            "",
            "private theorem panel3D_ok_of {spec panel F A B C}",
            "    (hF : F = fTermsToDense panel.specT.fTerms)",
            "    (hA : A = yTermsToDense panel.specT.aTerms)",
            "    (hB : B = yTermsToDense panel.specT.bTerms)",
            "    (hC : C = yTermsToDense panel.specT.cTerms)",
            "    (hhdr : (Nat.blt 0 panel.ya.den && Nat.blt 0 panel.yb.den",
            "      && intLe 0 panel.ya.num && ratLe panel.ya panel.yb",
            "      && checkStateLowerBoundOn spec panel.specT panel.yb) = true)",
            "    (htree : checkSplitTree ctx160 panel.specT F A B C",
            "      baseLines panel.ya panel.yb panel.tree = true) :",
            "    checkPanel3D spec panel = true := by",
            "  cases hF; cases hA; cases hB; cases hC",
            "  exact bool_and_ok hhdr htree",
            "",
        ])
    parts.extend(body)

    # Aggregated panelEntries (via List.flatten for fast O(N) elaboration!)
    parts.append("def panelEntries : List (Nat × Int × Poly3DSpec × PanelCert3D) :=")
    parts.append("  List.flatten [")
    parts.append("    " + ",\n    ".join(state_panel_list_names))
    parts.append("  ]")
    parts.append("")
    parts.append(f"theorem panelEntries_length : panelEntries.length = {tot_panels} := by")
    parts.append("  unfold panelEntries")
    parts.append(
        "  exact "
        + "".join(f"len_flatten_cons {nm}_length (" for nm in state_panel_list_names)
        + "rfl"
        + ")" * len(state_panel_list_names)
    )
    parts.append("")
    parts.append("theorem panelEntries_ok : panelEntries.all (fun e => checkPanel3D e.2.2.1 e.2.2.2) = true := by")
    parts.append("  unfold panelEntries")
    parts.append(
        "  exact "
        + "".join(f"all_flatten_cons {nm}_ok (" for nm in state_panel_list_names)
        + "rfl"
        + ")" * len(state_panel_list_names)
    )
    parts.append("")

    # Aggregated tailEntries (checkTail3D && checkPanel3D at y = K)
    parts.append("def tailEntries : List (Nat × Int × Poly3DSpec × PanelCert3D) := [")
    parts.append(",\n".join(tail_entry_lines))
    parts.append("]")
    parts.append("")
    parts.append(f"theorem tailEntries_length : tailEntries.length = {len(tail_entry_lines)} := rfl")
    parts.append("")
    parts.append("theorem tailEntries_ok : tailEntries.all (fun e => checkTail3D e.2.2.1 && checkPanel3D e.2.2.1 e.2.2.2) = true :=")
    if not tail_ok_exprs:
        parts.append("  rfl")
    else:
        for i, ok_expr in enumerate(tail_ok_exprs):
            if i == len(tail_ok_exprs) - 1:
                parts.append(f"  all_cons_ok {ok_expr} rfl" + ")" * i)
            else:
                parts.append(f"  all_cons_ok {ok_expr} (")
    parts.append("")

    # Exact contiguous [0, K] panel tiling check for every (lid, c)
    parts.extend([
        "def panelCoversFrom (cur K : RatQ) : List (RatQ × RatQ) → Bool",
        "  | [] => decide (cur = K)",
        "  | (ya, yb) :: rest => decide (cur = ya) && ratLe ya yb && panelCoversFrom yb K rest",
        "",
        "def statePanelRanges : List (Nat × Int × RatQ × List (RatQ × RatQ)) := [",
        ",\n".join(range_lines),
        "]",
        "",
        f"theorem statePanelRanges_length : statePanelRanges.length = {len(range_lines)} := rfl",
        "",
        "set_option maxHeartbeats 1000000 in",
        "theorem statePanelRanges_ok : statePanelRanges.all (fun s => panelCoversFrom ⟨0, 1⟩ s.2.2.1 s.2.2.2) = true := by",
        "  decide +kernel",
        "",
        f"end {module_name}",
        "",
    ])
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text("\n".join(parts))


def _emit_state_defs(
    tag: str,
    c: int,
    spec: Poly3DSpec,
    cert: Poly3DCert,
    st: CertStats,
    parts: list[str],
    chunk_thresh: int = 12,
) -> bool:
    """Append Lean definitions and `decide +kernel` proof for one state `(tag, c)`.
    Returns True if chunked combinators (`poly3D_ok_of`, etc.) were used."""
    tot_leaves = st.bern_leaves + st.sos_leaves
    parts.append(
        f"-- State c = {c}: {tot_leaves} leaves "
        f"({st.bern_leaves} Bern + {st.sos_leaves} SOS), "
        f"sq3={st.tot_sq_3d}, sq2={st.tot_sq_2d}, max_ctxBits={st.max_ctx_bits}"
    )
    parts.append(f"def {tag}_spec : Poly3DSpec :=")
    parts.append(fmt_spec(spec))
    parts.append("")
    parts.append(f"def {tag}_specT : Poly3DSpec :=")
    parts.append(fmt_spec(cert.specT))
    parts.append("")
    if tot_leaves <= chunk_thresh:
        sub_defs, root_expr = emit_split_tree_hoisted(cert.tree, tag)
        if sub_defs:
            parts.extend(sub_defs)
        parts.append(f"def {tag}_cert : Poly3DCert :=")
        parts.append(f"  ⟨{tag}_specT,")
        parts.append(f"    {root_expr.strip()}")
        parts.append("  ⟩")
        parts.append("")
        parts.append("set_option maxHeartbeats 1000000 in")
        parts.append(f"theorem {tag}_ok : checkPoly3D {tag}_spec {tag}_cert = true := by")
        parts.append("  decide +kernel")
        parts.append("")
        return False
    parts.append(f"private def {tag}_F : Poly2DInt := fTermsToDense {tag}_specT.fTerms")
    parts.append(f"private def {tag}_A : Poly1DInt := yTermsToDense {tag}_specT.aTerms")
    parts.append(f"private def {tag}_B : Poly1DInt := yTermsToDense {tag}_specT.bTerms")
    parts.append(f"private def {tag}_C : Poly1DInt := yTermsToDense {tag}_specT.cTerms")
    parts.append("")
    sub_defs, root_name, chk_thms, proof_expr = emit_split_tree_chunked(
        cert.tree, tag, spec.K, max_chunk_leaves=chunk_thresh
    )
    parts.extend(sub_defs)
    parts.append(f"def {tag}_cert : Poly3DCert := ⟨{tag}_specT, {root_name}⟩")
    parts.append("")
    parts.append("set_option maxHeartbeats 1000000 in")
    parts.append(
        f"private theorem {tag}_lb : checkStateLowerBoundOn {tag}_spec {tag}_specT {tag}_spec.K = true := by\n"
        f"  decide +kernel\n"
    )
    parts.append("set_option maxHeartbeats 1000000 in")
    parts.append(
        f"private theorem {tag}_tail : checkTail3D {tag}_spec = true := by\n"
        f"  decide +kernel\n"
    )
    parts.extend(chk_thms)
    parts.append(f"theorem {tag}_ok : checkPoly3D {tag}_spec {tag}_cert = true :=")
    parts.append(f"  poly3D_ok_of rfl rfl rfl rfl {tag}_lb {tag}_tail ({proof_expr})")
    parts.append("")
    return True


def emit_pilot_lean(leaf_id: int, results: list[tuple[int, Poly3DSpec, Poly3DCert, CertStats]], out_path: Path) -> None:
    """Emit a pure-Init Lean pilot file verifying all 3 states via `decide +kernel`."""
    c_names = {-1: "cm1", 0: "c0", 1: "cp1"}
    body: list[str] = []
    used_chunked = False
    for c, spec, cert, st in results:
        tag = f"leaf{leaf_id}_{c_names[c]}"
        if _emit_state_defs(tag, c, spec, cert, st, body, chunk_thresh=12):
            used_chunked = True

    parts = [
        "import YuQ9.Cert.Poly3DKernel",
        "",
        "/-!",
        f"# `YuQ9.Cert.Poly3DPilot`: Live `decide +kernel` Verification of Leaf `#{leaf_id}`",
        "",
        "Pure `Init` computational pilot (ZERO Mathlib imports, ZERO `native_decide`, ZERO `sorry`).",
        f"Verifies all 3 discrete source states `c ∈ {{-1, 0, +1}}` of Leaf `#{leaf_id}` via",
        "`YuQ9.Cert.Poly3D.checkPoly3D` under Lean's kernel (`decide +kernel`).",
        "-/",
        "",
        "namespace YuQ9.Cert.Poly3D.Pilot",
        "",
    ]
    if used_chunked:
        parts.extend([
            "private theorem bool_and_ok {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by",
            "  cases a",
            "  · cases ha",
            "  · cases b",
            "    · cases hb",
            "    · rfl",
            "",
            "private theorem split_cutLine_ok {spec F A B C H ya yb tree L pos neg}",
            "    (heq : tree = .cutLine L pos neg)",
            "    (h1 : checkSplitTree ctx160 spec F A B C (L :: H) ya yb pos = true)",
            "    (h2 : checkSplitTree ctx160 spec F A B C (negLine L :: H) ya yb neg = true) :",
            "    checkSplitTree ctx160 spec F A B C H ya yb tree = true := by",
            "  cases heq; exact bool_and_ok h1 h2",
            "",
            "private theorem split_cutY_ok {spec F A B C H ya yb tree t lo hi}",
            "    (heq : tree = .cutY t lo hi)",
            "    (ht : (Nat.blt 0 t.den && ratLe ya t && ratLe t yb) = true)",
            "    (h1 : checkSplitTree ctx160 spec F A B C H ya t lo = true)",
            "    (h2 : checkSplitTree ctx160 spec F A B C H t yb hi = true) :",
            "    checkSplitTree ctx160 spec F A B C H ya yb tree = true := by",
            "  cases heq; exact bool_and_ok (bool_and_ok ht h1) h2",
            "",
            "private theorem poly3D_ok_of {spec cert F A B C}",
            "    (hF : F = fTermsToDense cert.specT.fTerms)",
            "    (hA : A = yTermsToDense cert.specT.aTerms)",
            "    (hB : B = yTermsToDense cert.specT.bTerms)",
            "    (hC : C = yTermsToDense cert.specT.cTerms)",
            "    (hlb : checkStateLowerBoundOn spec cert.specT spec.K = true)",
            "    (htail : checkTail3D spec = true)",
            "    (htree : checkSplitTree ctx160 cert.specT F A B C",
            "      baseLines ⟨0, 1⟩ spec.K cert.tree = true) :",
            "    checkPoly3D spec cert = true := by",
            "  cases hF; cases hA; cases hB; cases hC",
            "  exact bool_and_ok (bool_and_ok hlb htail) htree",
            "",
        ])
    parts.extend(body)
    parts.append("end YuQ9.Cert.Poly3D.Pilot")
    parts.append("")
    out_path.write_text("\n".join(parts))


def emit_shard_lean(
    shard_idx: int,
    module_prefix: str,
    cover_name: str,
    leaf_items: list[tuple[int, list[tuple[int, Poly3DSpec, Poly3DCert, CertStats]]]],
    out_path: Path,
) -> None:
    """Emit one pure-Init shard Lean file `S{shard_idx:02d}.lean` verifying all assigned leaves."""
    c_names = {-1: "cm1", 0: "c0", 1: "cp1"}
    shard_name = f"S{shard_idx:02d}"
    ns = f"{module_prefix}.{shard_name}"
    body: list[str] = []
    entry_lines: list[str] = []
    ok_tags: list[str] = []
    used_chunked = False
    tot_bern = 0
    tot_sos = 0

    for lid, states_res in leaf_items:
        for c, spec, cert, st in states_res:
            tag = f"leaf{lid}_{c_names[c]}"
            tot_bern += st.bern_leaves
            tot_sos += st.sos_leaves
            if _emit_state_defs(tag, c, spec, cert, st, body, chunk_thresh=12):
                used_chunked = True
            entry_lines.append(f"  ({lid}, {c}, {tag}_spec, {tag}_cert)")
            ok_tags.append(f"{tag}_ok")

    parts = [
        "import YuQ9.Cert.Poly3DKernel",
        "",
        "/-!",
        f"# `{ns}`: Pure-`Init` 3D Positivity Shard ({len(leaf_items)} leaves, {len(ok_tags)} states)",
        "",
        f"Auto-generated from `{cover_name}` (`{tot_bern}` Bern + `{tot_sos}` SOS sub-leaves).",
        "ZERO Mathlib imports, ZERO `native_decide`, ZERO `sorry` (`[propext]` only).",
        "-/",
        "",
        f"namespace {ns}",
        "",
        "open YuQ9.Cert.Poly3D",
        "",
        "private theorem all_cons_ok {α : Type} {f : α → Bool} {x : α} {xs : List α}",
        "    (hx : f x = true) (hxs : xs.all f = true) : (x :: xs).all f = true := by",
        "  simp only [List.all_cons, hx, hxs, Bool.and_true]",
        "",
    ]
    if used_chunked:
        parts.extend([
            "private theorem bool_and_ok {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by",
            "  cases a",
            "  · cases ha",
            "  · cases b",
            "    · cases hb",
            "    · rfl",
            "",
            "private theorem split_cutLine_ok {spec F A B C H ya yb tree L pos neg}",
            "    (heq : tree = .cutLine L pos neg)",
            "    (h1 : checkSplitTree ctx160 spec F A B C (L :: H) ya yb pos = true)",
            "    (h2 : checkSplitTree ctx160 spec F A B C (negLine L :: H) ya yb neg = true) :",
            "    checkSplitTree ctx160 spec F A B C H ya yb tree = true := by",
            "  cases heq; exact bool_and_ok h1 h2",
            "",
            "private theorem split_cutY_ok {spec F A B C H ya yb tree t lo hi}",
            "    (heq : tree = .cutY t lo hi)",
            "    (ht : (Nat.blt 0 t.den && ratLe ya t && ratLe t yb) = true)",
            "    (h1 : checkSplitTree ctx160 spec F A B C H ya t lo = true)",
            "    (h2 : checkSplitTree ctx160 spec F A B C H t yb hi = true) :",
            "    checkSplitTree ctx160 spec F A B C H ya yb tree = true := by",
            "  cases heq; exact bool_and_ok (bool_and_ok ht h1) h2",
            "",
            "private theorem poly3D_ok_of {spec cert F A B C}",
            "    (hF : F = fTermsToDense cert.specT.fTerms)",
            "    (hA : A = yTermsToDense cert.specT.aTerms)",
            "    (hB : B = yTermsToDense cert.specT.bTerms)",
            "    (hC : C = yTermsToDense cert.specT.cTerms)",
            "    (hlb : checkStateLowerBoundOn spec cert.specT spec.K = true)",
            "    (htail : checkTail3D spec = true)",
            "    (htree : checkSplitTree ctx160 cert.specT F A B C",
            "      baseLines ⟨0, 1⟩ spec.K cert.tree = true) :",
            "    checkPoly3D spec cert = true := by",
            "  cases hF; cases hA; cases hB; cases hC",
            "  exact bool_and_ok (bool_and_ok hlb htail) htree",
            "",
        ])
    parts.extend(body)
    parts.append("def entries : List (Nat × Int × Poly3DSpec × Poly3DCert) := [")
    parts.append(",\n".join(entry_lines))
    parts.append("]")
    parts.append("")
    parts.append(f"theorem entries_length : entries.length = {len(ok_tags)} := rfl")
    parts.append("")
    parts.append("theorem entries_ok : entries.all (fun e => checkPoly3D e.2.2.1 e.2.2.2) = true :=")
    # Build right-nested all_cons_ok chain (zero re-evaluation of checkPoly3D!)
    if not ok_tags:
        parts.append("  rfl")
    else:
        for i, ok_name in enumerate(ok_tags):
            indent = "  " + ("  " if i > 0 else "")
            if i == len(ok_tags) - 1:
                parts.append(f"  all_cons_ok {ok_name} rfl" + ")" * i)
            else:
                parts.append(f"  all_cons_ok {ok_name} (")
    parts.append("")
    parts.append(f"end {ns}")
    parts.append("")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text("\n".join(parts))


def emit_aggregator_lean(
    module_prefix: str,
    cover_name: str,
    n_shards: int,
    n_leaves: int,
    out_path: Path,
) -> None:
    """Emit pure-Init aggregator Lean file combining `S00..S{n_shards-1}` with ZERO re-evaluation."""
    shard_names = [f"S{i:02d}" for i in range(n_shards)]
    parts = [f"import {module_prefix}.{sn}" for sn in shard_names]
    parts.extend([
        "",
        "/-!",
        f"# `{module_prefix}`: Aggregated Pure-`Init` 3D Positivity Certificates",
        "",
        f"Combines all `{n_shards}` shards (`{n_leaves}` certified leaves, `{3 * n_leaves}` states)",
        f"exported from `{cover_name}` via `decide +kernel` (`[propext]` only, ZERO Mathlib imports).",
        "-/",
        "",
        f"namespace {module_prefix}",
        "",
        "open YuQ9.Cert.Poly3D",
        "",
        "private theorem len_flatten_cons {α : Type} {x : List α} {xs : List (List α)} {m n : Nat}",
        "    (hx : x.length = m) (hxs : xs.flatten.length = n) :",
        "    (x :: xs).flatten.length = m + n := by",
        "  simp only [List.flatten_cons, List.length_append, hx, hxs]",
        "",
        "private theorem all_flatten_cons {α : Type} {f : α → Bool} {x : List α} {xs : List (List α)}",
        "    (hx : x.all f = true) (hxs : xs.flatten.all f = true) :",
        "    (x :: xs).flatten.all f = true := by",
        "  simp only [List.flatten_cons, List.all_append, hx, hxs, Bool.and_true]",
        "",
        "def allEntries : List (Nat × Int × Poly3DSpec × Poly3DCert) :=",
        "  List.flatten [",
        "    " + ",\n    ".join(f"{sn}.entries" for sn in shard_names),
        "  ]",
        "",
        f"theorem allEntries_length : allEntries.length = {3 * n_leaves} := by",
        "  unfold allEntries",
        "  exact " + "".join(f"len_flatten_cons {sn}.entries_length (" for sn in shard_names)
        + "rfl" + ")" * len(shard_names),
        "",
        "theorem allEntries_ok : allEntries.all (fun e => checkPoly3D e.2.2.1 e.2.2.2) = true := by",
        "  unfold allEntries",
        "  exact " + "".join(f"all_flatten_cons {sn}.entries_ok (" for sn in shard_names)
        + "rfl" + ")" * len(shard_names),
        "",
        f"end {module_prefix}",
        "",
    ])
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text("\n".join(parts))


# ============================================================================
# 9. Batch Cover Runner & CLI
# ============================================================================

_WORKER_ENGINE: ExactSOS3DEngine | None = None


def _init_worker():
    global _WORKER_ENGINE
    os.environ["OPENBLAS_NUM_THREADS"] = "1"
    os.environ["OMP_NUM_THREADS"] = "1"
    os.environ["RAYON_NUM_THREADS"] = "1"
    _WORKER_ENGINE = ExactSOS3DEngine()


def _certify_leaf_worker(args: tuple[int, dict, int, bool]) -> tuple[dict, list[tuple[int, Poly3DSpec, Poly3DCert, CertStats]] | None]:
    idx, leaf, fast_bern, keep_certs = args
    global _WORKER_ENGINE
    if _WORKER_ENGINE is None:
        _WORKER_ENGINE = ExactSOS3DEngine()
    t0 = time.perf_counter()
    row: dict[str, Any] = {
        "idx": idx,
        "passed": True,
        "bern_leaves": 0,
        "bern0_leaves": 0,
        "sos_leaves": 0,
        "tot_sq_3d": 0,
        "tot_sq_2d": 0,
        "max_ctx_bits": 160,
        "max_p_bits": 32,
        "max_depth": 0,
        "sdp_ms": 0.0,
        "lp_ms": 0.0,
        "wall_ms": 0.0,
        "error": "",
        "states": {},
    }
    kept: list[tuple[int, Poly3DSpec, Poly3DCert, CertStats]] | None = [] if keep_certs else None
    try:
        for c in (-1, 0, 1):
            st = extract_leaf_affine(leaf, c)
            spec, cert, cs = certify_state_to_poly3d(st, _WORKER_ENGINE, fast_bern_max_leaves=fast_bern)
            if kept is not None:
                kept.append((c, spec, cert, cs))
            row["bern_leaves"] += cs.bern_leaves
            row["bern0_leaves"] += cs.bern0_leaves
            row["sos_leaves"] += cs.sos_leaves
            row["tot_sq_3d"] += cs.tot_sq_3d
            row["tot_sq_2d"] += cs.tot_sq_2d
            row["max_ctx_bits"] = max(row["max_ctx_bits"], cs.max_ctx_bits)
            row["max_p_bits"] = max(row["max_p_bits"], cs.max_p_bits)
            row["max_depth"] = max(row["max_depth"], cs.max_depth)
            row["sdp_ms"] += cs.sdp_ms
            row["lp_ms"] += cs.lp_ms
            row["states"][str(c)] = {
                "bern": cs.bern_leaves,
                "sos": cs.sos_leaves,
                "sq3": cs.tot_sq_3d,
                "sq2": cs.tot_sq_2d,
                "ctxBits": cs.max_ctx_bits,
                "ms": round(cs.wall_ms, 1),
            }
    except Exception as exc:
        row["passed"] = False
        row["error"] = f"{type(exc).__name__}: {exc}"
        kept = None
    row["wall_ms"] = (time.perf_counter() - t0) * 1000.0
    return row, kept


def _certify_smooth_leaf_worker(args: tuple[int, dict, int, bool]) -> tuple[dict, list[SmoothStateCert] | None]:
    idx, leaf, fast_bern, keep_certs = args
    global _WORKER_ENGINE
    if _WORKER_ENGINE is None:
        _WORKER_ENGINE = ExactSOS3DEngine()
    t0 = time.perf_counter()
    row: dict[str, Any] = {
        "idx": idx,
        "passed": True,
        "n_panels": 0,
        "bern_leaves": 0,
        "bern0_leaves": 0,
        "sos_leaves": 0,
        "tot_sq_3d": 0,
        "tot_sq_2d": 0,
        "max_ctx_bits": 160,
        "max_p_bits": 32,
        "max_depth": 0,
        "sdp_ms": 0.0,
        "lp_ms": 0.0,
        "wall_ms": 0.0,
        "error": "",
        "states": {},
    }
    kept: list[SmoothStateCert] | None = [] if keep_certs else None
    try:
        for c in (-1, 0, 1):
            st = extract_leaf_affine(leaf, c)
            sc = certify_smooth_state_to_panels(st, _WORKER_ENGINE, fast_bern_max_leaves=fast_bern)
            if kept is not None:
                kept.append(sc)
            row["n_panels"] += len(sc.panels)
            all_st = [pst for _, _, pst in sc.panels] + [sc.tail0_stats]
            s_bern = sum(cs.bern_leaves for cs in all_st)
            s_bern0 = sum(cs.bern0_leaves for cs in all_st)
            s_sos = sum(cs.sos_leaves for cs in all_st)
            s_sq3 = sum(cs.tot_sq_3d for cs in all_st)
            s_sq2 = sum(cs.tot_sq_2d for cs in all_st)
            s_ctx = max((cs.max_ctx_bits for cs in all_st), default=160)
            s_pb = max((cs.max_p_bits for cs in all_st), default=32)
            row["bern_leaves"] += s_bern
            row["bern0_leaves"] += s_bern0
            row["sos_leaves"] += s_sos
            row["tot_sq_3d"] += s_sq3
            row["tot_sq_2d"] += s_sq2
            row["max_ctx_bits"] = max(row["max_ctx_bits"], s_ctx)
            row["max_p_bits"] = max(row["max_p_bits"], s_pb)
            row["max_depth"] = max(row["max_depth"], max((cs.max_depth for cs in all_st), default=0))
            row["sdp_ms"] += sum(cs.sdp_ms for cs in all_st)
            row["lp_ms"] += sum(cs.lp_ms for cs in all_st)
            row["states"][str(c)] = {
                "n_panels": len(sc.panels),
                "bern": s_bern,
                "sos": s_sos,
                "sq3": s_sq3,
                "sq2": s_sq2,
                "ctxBits": s_ctx,
            }
    except Exception as exc:
        row["passed"] = False
        row["error"] = f"{type(exc).__name__}: {exc}"
        kept = None
    row["wall_ms"] = (time.perf_counter() - t0) * 1000.0
    return row, kept


def _walk_cover_tree(node: dict, out: list[tuple[int, dict]], counter: list[int]) -> None:
    st = node.get("status")
    if st == "split":
        for ch in node.get("children", []):
            _walk_cover_tree(ch, out, counter)
        for k in ("left", "right"):
            if k in node and isinstance(node[k], dict):
                _walk_cover_tree(node[k], out, counter)
    else:
        lid = counter[0]
        counter[0] += 1
        if st == "certified" and "cert" in node:
            out.append((lid, node["cert"]))


def load_certified_leaves(path: Path, slab_idx: int | None = None) -> list[tuple[int, dict]]:
    """Load all certified `(leaf_id, cert_dict)` pairs from any YuQ9 cover or benchmark JSON.
    If `slab_idx` is provided on a multi-slab cover (such as `q9_cover.json.gz`), walks ONLY
    `data["slabs"][slab_idx]` with slab-local DFS leaf IDs starting at `0`."""
    if path.suffix == ".gz":
        with gzip.open(path, "rt") as f:
            data = json.load(f)
    else:
        with open(path) as f:
            data = json.load(f)

    out: list[tuple[int, dict]] = []
    counter = [0]
    if isinstance(data, list):
        if slab_idx is not None:
            raise ValueError(f"--slab {slab_idx} not supported for list JSON {path}")
        for i, item in enumerate(data):
            if isinstance(item, dict) and "cert" in item:
                out.append((int(item.get("lid", i)), item["cert"]))
            elif isinstance(item, dict) and item.get("status") == "certified" and "cert" in item:
                out.append((i, item["cert"]))
            elif isinstance(item, dict) and "lam" in item and "r0" in item:
                out.append((i, item))
        return out

    if isinstance(data, dict):
        if "roots" in data:
            if slab_idx is not None:
                raise ValueError(f"--slab {slab_idx} not supported for single-root cover {path}")
            for r in data["roots"]:
                _walk_cover_tree(r["tree"] if "tree" in r else r, out, counter)
            return out
        if "slabs" in data:
            slabs_to_walk = [data["slabs"][slab_idx]] if slab_idx is not None else data["slabs"]
            for slab in slabs_to_walk:
                if "roots" in slab:
                    for r in slab["roots"]:
                        _walk_cover_tree(r["tree"] if "tree" in r else r, out, counter)
                elif "tree" in slab:
                    _walk_cover_tree(slab["tree"], out, counter)
                elif "leaves" in slab:
                    for lf in slab["leaves"]:
                        lid = counter[0]
                        counter[0] += 1
                        if lf.get("status", lf.get("kind")) == "certified":
                            out.append((lid, lf["cert"] if "cert" in lf else lf))
            return out
        if "leaves" in data:
            if slab_idx is not None:
                raise ValueError(f"--slab {slab_idx} not supported for flat-leaves cover {path}")
            for i, lf in enumerate(data["leaves"]):
                if lf.get("status", lf.get("kind")) == "certified":
                    out.append((i, lf["cert"] if "cert" in lf else lf))
            return out
    raise ValueError(f"Unrecognized cover JSON format in {path}")


def main() -> None:
    ap = argparse.ArgumentParser(description="YuQ9 Poly3D Lean Certificate Generator")
    ap.add_argument("--leaf-id", type=int, default=None, help="Single leaf ID from cover/bench80 JSON to export")
    ap.add_argument("--cover", type=Path, default=None, help="Cover JSON / JSON.GZ / bench80.json path")
    ap.add_argument("--slab", type=int, default=None, help="Optional slab index inside multi-slab cover (e.g. q9_cover.json.gz)")
    ap.add_argument("--out", type=Path, default=None, help="Output Lean file (for --leaf-id)")
    ap.add_argument("--stats-out", type=Path, default=None, help="Output JSON stats file (for --cover)")
    ap.add_argument("--workers", type=int, default=4, help="Parallel worker processes for --cover")
    ap.add_argument("--fast-bern", type=int, default=7, help="Fast Bern max leaves before SOS (default: 7)")
    ap.add_argument("--limit", type=int, default=None, help="Optional limit on certified leaves processed")
    ap.add_argument("--only-rhc", action="store_true", help="Only process certified leaves with RHC terms")
    ap.add_argument("--skip-smooth", action="store_true", help="Skip smooth low_beta (exp_y/erf_lin) leaves")
    ap.add_argument("--only-smooth", action="store_true", help="Only process smooth low_beta (exp_y/erf_lin) leaves via PanelCert3D")
    ap.add_argument("--emit-shards-dir", type=Path, default=None, help="Directory to write S00..S{n-1}.lean shards")
    ap.add_argument("--module-prefix", type=str, default=None, help="Lean module prefix (e.g. YuQ9.Exterior.MidPoly3D)")
    ap.add_argument("--n-shards", type=int, default=16, help="Number of load-balanced shards (default: 16)")
    ap.add_argument("--emit-aggregator", type=Path, default=None, help="Output aggregator Lean file")
    ap.add_argument("--emit-lowbeta", type=Path, default=None, help="Output pure-Init PanelCert3D Lean file for --only-smooth")
    ap.add_argument("--lowbeta-module", type=str, default=None, help="Lean module name for --emit-lowbeta (e.g. YuQ9.Interior.Slab34LowBeta)")
    args = ap.parse_args()

    if args.leaf_id is not None:
        cover_path = args.cover or (Path(__file__).resolve().parent.parent / "refs" / "q9_audit_bundle" / "q9_cover.json.gz")
        print(f"Loading leaf #{args.leaf_id} from {cover_path} (slab={args.slab}) ...", flush=True)
        cert_leaves = load_certified_leaves(cover_path, slab_idx=args.slab)
        by_id = {lid: cert for lid, cert in cert_leaves}
        if args.leaf_id not in by_id:
            raise KeyError(f"Certified leaf #{args.leaf_id} not found in {cover_path} ({len(by_id)} certified leaves)")
        leaf = by_id[args.leaf_id]
        engine = ExactSOS3DEngine()
        results = []
        for c in (-1, 0, 1):
            st = extract_leaf_affine(leaf, c)
            spec, cert, cs = certify_state_to_poly3d(st, engine, fast_bern_max_leaves=args.fast_bern)
            print(
                f"  Leaf #{args.leaf_id} c={c:+d}: PASS (py-kernel verified!) | "
                f"{cs.bern_leaves + cs.sos_leaves}L ({cs.bern_leaves}b+{cs.sos_leaves}s), "
                f"sq3={cs.tot_sq_3d}, sq2={cs.tot_sq_2d}, ctxBits={cs.max_ctx_bits}, "
                f"pBits={cs.max_p_bits}, wall={cs.wall_ms:.1f}ms",
                flush=True,
            )
            results.append((c, spec, cert, cs))
        if args.out is not None:
            emit_pilot_lean(args.leaf_id, results, args.out)
            size_kb = args.out.stat().st_size / 1024.0
            print(f"Wrote {args.out} ({size_kb:.1f} KB)", flush=True)
        return

    if args.cover is not None:
        if args.only_smooth:
            keep_certs = args.emit_lowbeta is not None
            cert_leaves = load_certified_leaves(args.cover, slab_idx=args.slab)
            cover_label = f"{args.cover.name}[slab={args.slab}]" if args.slab is not None else args.cover.name
            smooth_tasks = [
                (lid, cert, args.fast_bern, keep_certs)
                for lid, cert in cert_leaves
                if cert.get("exp_y") or cert.get("erf_lin")
            ]
            if args.limit is not None:
                smooth_tasks = smooth_tasks[: args.limit]
            print(f"Certifying {len(smooth_tasks)} smooth low_beta leaves from {cover_label} with {args.workers} workers ...", flush=True)
            t_all = time.perf_counter()
            rows = []
            kept_smooth: dict[int, list[SmoothStateCert]] = {}
            if args.workers <= 1:
                _init_worker()
                for t in smooth_tasks:
                    r, kept = _certify_smooth_leaf_worker(t)
                    rows.append(r)
                    if kept is not None:
                        kept_smooth[r["idx"]] = kept
                    print(f"  [{len(rows)}/{len(smooth_tasks)}] idx={r['idx']} ok={r['passed']} panels={r['n_panels']} L={r['bern_leaves']+r['sos_leaves']} ({r['bern_leaves']}b+{r['sos_leaves']}s) err={r['error']!r}", flush=True)
            else:
                with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers, initializer=_init_worker) as ex:
                    for r, kept in ex.map(_certify_smooth_leaf_worker, smooth_tasks):
                        rows.append(r)
                        if kept is not None:
                            kept_smooth[r["idx"]] = kept
                        print(f"  [{len(rows)}/{len(smooth_tasks)}] idx={r['idx']} ok={r['passed']} panels={r['n_panels']} L={r['bern_leaves']+r['sos_leaves']} ({r['bern_leaves']}b+{r['sos_leaves']}s) err={r['error']!r}", flush=True)

            wall_s = time.perf_counter() - t_all
            n_ok = sum(1 for r in rows if r["passed"])
            n_fail = len(rows) - n_ok
            tot_panels = sum(r["n_panels"] for r in rows if r["passed"])
            tot_bern = sum(r["bern_leaves"] for r in rows if r["passed"])
            tot_bern0 = sum(r["bern0_leaves"] for r in rows if r["passed"])
            tot_sos = sum(r["sos_leaves"] for r in rows if r["passed"])
            tot_sq3 = sum(r["tot_sq_3d"] for r in rows if r["passed"])
            tot_sq2 = sum(r["tot_sq_2d"] for r in rows if r["passed"])
            max_ctx = max((r["max_ctx_bits"] for r in rows if r["passed"]), default=160)
            max_pb = max((r["max_p_bits"] for r in rows if r["passed"]), default=32)
            summary = {
                "cover": str(args.cover),
                "slab": args.slab,
                "mode": "low_beta_panels",
                "n_smooth": len(rows),
                "n_passed": n_ok,
                "n_failed": n_fail,
                "tot_panels": tot_panels,
                "tot_tail0": n_ok * 3,
                "tot_leaves": tot_bern + tot_sos,
                "tot_bern_leaves": tot_bern,
                "tot_bern0_leaves": tot_bern0,
                "tot_sos_leaves": tot_sos,
                "tot_sq_3d": tot_sq3,
                "tot_sq_2d": tot_sq2,
                "max_ctx_bits": max_ctx,
                "max_p_bits": max_pb,
                "python_wall_s": round(wall_s, 2),
                "failures": [r for r in rows if not r["passed"]],
                "per_leaf": rows,
            }
            print(
                f"\nLOW_BETA SUMMARY ({cover_label}): {n_ok}/{len(rows)} PASS ({n_ok*3}/{len(rows)*3} states) in {wall_s:.2f}s | "
                f"panels={tot_panels} + {n_ok*3} tail0 | leaves={tot_bern+tot_sos} ({tot_bern} Bern [{tot_bern0} bern0] + {tot_sos} SOS), "
                f"sq3={tot_sq3}, sq2={tot_sq2}, max_ctxBits={max_ctx}, max_pBits={max_pb}",
                flush=True,
            )
            if args.stats_out is not None:
                args.stats_out.parent.mkdir(parents=True, exist_ok=True)
                args.stats_out.write_text(json.dumps(summary, indent=2))
                print(f"Saved stats to {args.stats_out}", flush=True)
            if args.emit_lowbeta is not None:
                if n_fail > 0:
                    raise RuntimeError(f"Refusing to emit low_beta Lean: {n_fail} leaves failed!")
                if not args.lowbeta_module:
                    raise ValueError("--lowbeta-module is required with --emit-lowbeta")
                items = [(r["idx"], kept_smooth[r["idx"]]) for r in sorted(rows, key=lambda x: x["idx"])]
                emit_lowbeta_lean(args.lowbeta_module, cover_label, items, args.emit_lowbeta)
                size_kb = args.emit_lowbeta.stat().st_size / 1024.0
                print(f"Emitted {args.emit_lowbeta} ({size_kb:.1f} KB)", flush=True)
            return

        keep_certs = args.emit_shards_dir is not None
        cert_leaves = load_certified_leaves(args.cover, slab_idx=args.slab)
        cover_label = f"{args.cover.name}[slab={args.slab}]" if args.slab is not None else args.cover.name
        cert_tasks = []
        for lid, cert in cert_leaves:
            if args.skip_smooth and (cert.get("exp_y") or cert.get("erf_lin")):
                continue
            if args.only_rhc:
                lam = cert.get("lam", ())
                if not any(len(lam) > idx and str(lam[idx]) not in ("0", "0/1", "") for idx in (99, 100, 101, 102)):
                    continue
            cert_tasks.append((lid, cert, args.fast_bern, keep_certs))
        if args.limit is not None:
            cert_tasks = cert_tasks[: args.limit]

        print(f"Certifying {len(cert_tasks)} certified leaves from {cover_label} with {args.workers} workers ...", flush=True)
        t_all = time.perf_counter()
        rows = []
        kept_by_id: dict[int, list[tuple[int, Poly3DSpec, Poly3DCert, CertStats]]] = {}
        if args.workers <= 1:
            _init_worker()
            for t in cert_tasks:
                r, kept = _certify_leaf_worker(t)
                rows.append(r)
                if kept is not None:
                    kept_by_id[r["idx"]] = kept
        else:
            with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers, initializer=_init_worker) as ex:
                for r, kept in ex.map(_certify_leaf_worker, cert_tasks):
                    rows.append(r)
                    if kept is not None:
                        kept_by_id[r["idx"]] = kept
                    if len(rows) % 25 == 0 or not r["passed"]:
                        ok_so_far = sum(1 for x in rows if x["passed"])
                        print(f"  [{len(rows)}/{len(cert_tasks)}] ok={ok_so_far} last_idx={r['idx']} err={r['error']!r}", flush=True)

        wall_s = time.perf_counter() - t_all
        n_ok = sum(1 for r in rows if r["passed"])
        n_fail = len(rows) - n_ok
        tot_bern = sum(r["bern_leaves"] for r in rows if r["passed"])
        tot_bern0 = sum(r["bern0_leaves"] for r in rows if r["passed"])
        tot_sos = sum(r["sos_leaves"] for r in rows if r["passed"])
        tot_sq3 = sum(r["tot_sq_3d"] for r in rows if r["passed"])
        tot_sq2 = sum(r["tot_sq_2d"] for r in rows if r["passed"])
        max_ctx = max((r["max_ctx_bits"] for r in rows if r["passed"]), default=160)
        max_pb = max((r["max_p_bits"] for r in rows if r["passed"]), default=32)
        summary = {
            "cover": str(args.cover),
            "slab": args.slab,
            "n_certified": len(rows),
            "n_passed": n_ok,
            "n_failed": n_fail,
            "tot_leaves": tot_bern + tot_sos,
            "tot_bern_leaves": tot_bern,
            "tot_bern0_leaves": tot_bern0,
            "tot_sos_leaves": tot_sos,
            "tot_sq_3d": tot_sq3,
            "tot_sq_2d": tot_sq2,
            "max_ctx_bits": max_ctx,
            "max_p_bits": max_pb,
            "python_wall_s": round(wall_s, 2),
            "failures": [r for r in rows if not r["passed"]],
            "per_leaf": rows,
        }
        print(
            f"\nSUMMARY ({cover_label}): {n_ok}/{len(rows)} PASS ({n_ok*3}/{len(rows)*3} states) in {wall_s:.2f}s | "
            f"leaves={tot_bern+tot_sos} ({tot_bern} Bern [{tot_bern0} bern0] + {tot_sos} SOS), "
            f"sq3={tot_sq3}, sq2={tot_sq2}, max_ctxBits={max_ctx}, max_pBits={max_pb}",
            flush=True,
        )
        if args.stats_out is not None:
            args.stats_out.parent.mkdir(parents=True, exist_ok=True)
            args.stats_out.write_text(json.dumps(summary, indent=2))
            print(f"Saved stats to {args.stats_out}", flush=True)

        if args.emit_shards_dir is not None:
            if n_fail > 0:
                raise RuntimeError(f"Refusing to emit shards: {n_fail} leaves failed!")
            if not args.module_prefix:
                raise ValueError("--module-prefix is required with --emit-shards-dir")
            n_shards = max(1, min(args.n_shards, len(rows)))
            # LPT greedy load balancing by total sub-leaf weight (SOS counts 2x Bern)
            weighted = []
            for r in rows:
                w = r["bern_leaves"] + 2 * r["sos_leaves"]
                weighted.append((w, r["idx"]))
            weighted.sort(key=lambda x: (-x[0], x[1]))
            bins: list[list[int]] = [[] for _ in range(n_shards)]
            loads = [0] * n_shards
            for w, lid in weighted:
                b = min(range(n_shards), key=lambda i: (loads[i], len(bins[i])))
                bins[b].append(lid)
                loads[b] += w
            for b in range(n_shards):
                bins[b].sort()
                shard_items = [(lid, kept_by_id[lid]) for lid in bins[b]]
                shard_path = args.emit_shards_dir / f"S{b:02d}.lean"
                emit_shard_lean(b, args.module_prefix, cover_label, shard_items, shard_path)
            print(
                f"Emitted {n_shards} shards under {args.emit_shards_dir} "
                f"(leaf loads min={min(loads)}, max={max(loads)})",
                flush=True,
            )
            if args.emit_aggregator is not None:
                emit_aggregator_lean(args.module_prefix, cover_label, n_shards, len(rows), args.emit_aggregator)
                print(f"Emitted aggregator {args.emit_aggregator}", flush=True)
        return

    ap.print_help()


if __name__ == "__main__":
    main()

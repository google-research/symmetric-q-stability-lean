#!/usr/bin/env python3
# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Exact bit-for-bit Python reference mirror of YuHalf.Cert.{Ball96,Jet,KernelEval,ProfileEval}
used by generators/export_certs.py to guarantee 100% exact witness compatibility with Lean's kernel."""

from dataclasses import dataclass

CS = 1 << 96
CO = 1 << 192
CO2 = 1 << 193
CC = (1 << 384) + (1 << 288)

def nsub(a: int, b: int) -> int:
    return a - b if a > b else 0

@dataclass(frozen=True)
class B:
    M: int
    R: int
    ok: bool

    def lowerBall(self) -> "B":
        return B(nsub(self.M, self.R), nsub(self.R, self.M), self.ok)

    def upperBall(self) -> "B":
        return B(self.M + self.R, 0, self.ok)

    def lower01(self) -> "B":
        lo = nsub(self.M, CO + self.R)
        return B(CO + min(CS, lo), 0, self.ok)

    def upper01(self) -> "B":
        hi = nsub(self.M + self.R, CO)
        return B(CO + min(CS, hi), 0, self.ok)

    def loNat(self) -> int:
        return nsub(self.M, CO + self.R)

    def hiNat(self) -> int:
        return nsub(self.M + self.R, CO)

    def absMax(self) -> "B":
        return B(CO + am(self) + self.R, 0, self.ok)

ZERO = B(CO, 0, True)
ONE = B(CO + CS, 0, True)
TWO = B(CO + (CS << 1), 0, True)
THREE = B(CO + 3 * CS, 0, True)
FOUR = B(CO + (CS << 2), 0, True)
FIVE = B(CO + 5 * CS, 0, True)
SIX = B(CO + 6 * CS, 0, True)
EIGHT = B(CO + (CS << 3), 0, True)
HALF = B(CO + (CS >> 1), 0, True)

def am(a: B) -> int:
    return nsub(a.M, CO) + nsub(CO, a.M)

def ofRat(n: int, d: int) -> B:
    if d == 0:
        return ZERO if n >= 0 else B(CO, 0, True)
    if n >= 0:
        num = n << 96
        return B(CO + (num // d), 0 if (num % d == 0) else 1, True)
    else:
        k1 = -n
        num = k1 << 96
        q = num // d
        r = 0 if (num % d == 0) else 1
        return B(nsub(CO, q), r + nsub(q, CO), True)

def ofInt(n: int) -> B:
    return ofRat(n, 1)

def fromShifted(loShift: int, hiExact: int, shift: int, k: bool) -> B:
    m = nsub(loShift + hiExact, shift) >> 1
    r = ((nsub(hiExact + shift, loShift) >> 1) + 2
         + nsub(shift, loShift + hiExact)
         + nsub(loShift, hiExact + shift))
    return B(m, r, k)

def b_hull(a: B, b: B) -> B:
    return fromShifted(min(a.M + b.R, b.M + a.R), max(a.M + a.R, b.M + b.R), a.R + b.R, a.ok and b.ok)

def b_max(a: B, b: B) -> B:
    return fromShifted(max(a.M + b.R, b.M + a.R), max(a.M + a.R, b.M + b.R), a.R + b.R, a.ok and b.ok)

def b_min(a: B, b: B) -> B:
    return fromShifted(min(a.M + b.R, b.M + a.R), min(a.M + a.R, b.M + b.R), a.R + b.R, a.ok and b.ok)

def b_inter(a: B, b: B) -> B:
    return fromShifted(max(a.M + b.R, b.M + a.R), min(a.M + a.R, b.M + b.R), a.R + b.R, a.ok and b.ok)

def b_interOpt(a: B, b: B) -> B:
    return fromShifted(max(a.M + b.R, b.M + a.R), min(a.M + a.R, b.M + b.R), a.R + b.R, a.ok) if b.ok else a

def b_add(a: B, b: B) -> B:
    s = a.M + b.M
    return B(nsub(s, CO), a.R + b.R + nsub(CO, s), a.ok and b.ok)

def b_neg(a: B) -> B:
    return B(nsub(CO2, a.M), a.R + nsub(a.M, CO2), a.ok)

def b_sub(a: B, b: B) -> B:
    nb = B(nsub(CO2, b.M), b.R + nsub(b.M, CO2), True)
    s = a.M + nb.M
    return B(nsub(s, CO), a.R + nb.R + nsub(CO, s), a.ok and b.ok)

def fromNonnegBounds(lo: int, hi: int, k: bool) -> B:
    mid = (lo + hi + 1) >> 1
    rad = max(nsub(mid, lo), nsub(hi, mid))
    return B(CO + mid, rad, k)

def b_mul(a: B, b: B) -> B:
    k = a.ok and b.ok
    if (CO + a.R <= a.M) and (CO + b.R <= b.M):
        loA, hiA = nsub(a.M, CO + a.R), nsub(a.M + a.R, CO)
        loB, hiB = nsub(b.M, CO + b.R), nsub(b.M + b.R, CO)
        if hiA == 0 or hiB == 0:
            return B(CO, 0, k)
        return fromNonnegBounds((loA * loB) >> 96, ((hiA * hiB) >> 96) + 1, k)
    p = a.M * b.M + CC
    sh = (a.M + b.M) << 192
    m = nsub(p, sh) >> 96
    r = (((am(a) * b.R + (am(b) + b.R) * a.R) >> 96) + 3 + (nsub(sh, p) >> 96))
    return B(m, r, k)

def b_sq(a: B) -> B:
    loAbs = nsub(am(a), a.R)
    hiAbs = am(a) + a.R
    if hiAbs == 0:
        return B(CO, 0, a.ok)
    return fromNonnegBounds((loAbs * loAbs) >> 96, ((hiAbs * hiAbs) >> 96) + 1, a.ok)

def b_inv(a: B) -> B:
    ama = am(a)
    v = a.R < ama
    invD = nsub(ama * ama, a.R * a.R)
    if invD == 0:
        return B(CO, 3, False)
    tpos = (nsub(a.M, CO) << 192) // invD
    tneg = (nsub(CO, a.M) << 192) // invD
    m = nsub(CO + tpos, tneg)
    r = ((a.R << 192) // invD) + 3 + nsub(tneg, CO + tpos)
    return B(m, r, a.ok and v)

def b_div(a: B, b: B) -> B:
    return b_mul(a, b_inv(b))

def initSqrt(N: int) -> int:
    acc = 0
    cur = N
    for sh, bit in [(192, 96), (128, 64), (64, 32), (32, 16), (16, 8), (8, 4), (4, 2), (2, 1)]:
        s = 0 if (cur >> sh) < 1 else bit
        cur = cur >> (s << 1)
        acc += s
    return 1 << acc

def newton(N: int) -> int:
    x = initSqrt(N)
    for _ in range(7):
        x = (x + (N // x if x > 0 else 0)) >> 1
    return x

def sqrtE(s: int, N: int) -> int:
    if s == 0:
        return 1
    diff = abs(s * s - N)
    return (diff // s) + 1

def sqrtPtV(X: int) -> bool:
    return True if X == 0 else (0 < newton(X << 96))

def sqrtLoNat(X: int) -> int:
    if X == 0:
        return 0
    N = X << 96
    s = newton(N)
    return nsub(s, sqrtE(s, N))

def sqrtHiNat(X: int) -> int:
    if X == 0:
        return 0
    N = X << 96
    s = newton(N)
    return s + sqrtE(s, N)

def b_sqrtNonneg(a: B) -> B:
    lo = nsub(a.M, CO + a.R)
    hi = nsub(a.M + a.R, CO)
    v = sqrtPtV(lo) and sqrtPtV(hi)
    return fromNonnegBounds(sqrtLoNat(lo), sqrtHiNat(hi), a.ok and v)

def b_sqrt(a: B) -> B:
    lo = nsub(a.M, CO + a.R)
    hi = nsub(a.M + a.R, CO)
    v = (a.R < nsub(a.M, CO)) and sqrtPtV(lo) and sqrtPtV(hi)
    return fromNonnegBounds(sqrtLoNat(lo), sqrtHiNat(hi), a.ok and v)

def b_exactEq(a: B, b: B) -> bool:
    return a.ok and b.ok and a.R == 0 and b.R == 0 and a.M == b.M

def b_midPt(a: B, b: B) -> B:
    return B((a.M + b.M) >> 1, 0, a.ok and b.ok)

def b_pos(a: B) -> bool:
    return a.ok and (CO + a.R < a.M)

def b_nonneg(a: B) -> bool:
    return a.ok and (CO + a.R <= a.M)

def b_lt(a: B, b: B) -> bool:
    return a.ok and b.ok and (a.M + a.R + b.R < b.M)

def b_le(a: B, b: B) -> bool:
    return a.ok and b.ok and (a.M + a.R + b.R <= b.M)

def b_negPred(a: B) -> bool:
    return b_lt(a, ZERO)

def b_nonpos(a: B) -> bool:
    return b_le(a, ZERO)

PI = b_hull(ofRat(314159265358979323846, 100000000000000000000),
            ofRat(314159265358979323847, 100000000000000000000))
SQRT_PI = b_sqrt(PI)

def to_float(a: B) -> tuple[float, float, bool]:
    return ((a.M - CO) / CS, a.R / CS, a.ok)

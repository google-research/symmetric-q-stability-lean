# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Exact-rational 2D affine (a, b) polygon geometry for YuQ9 3D positivity R&D.

Domain triangle: T = { (a, b) : |a| + b <= 1, b >= 0 }
                 = conv( (-1, 0), (1, 0), (0, 1) )  (area = 1).

All operations use exact Python Fractions (zero floating-point contamination).
"""
from __future__ import annotations

from fractions import Fraction as Q
from math import gcd, lcm
from typing import Iterable, Sequence

Point = tuple[Q, Q]
Line = tuple[Q, Q, Q]        # (c0, ca, cb) representing L(a, b) = c0 + ca*a + cb*b
Polygon = tuple[Point, ...]  # CCW convex polygon vertices
Triangle = tuple[Point, Point, Point]

BASE_TRIANGLE: Triangle = ((Q(-1), Q(0)), (Q(1), Q(0)), (Q(0), Q(1)))


def eval_line(line: Line, pt: Point) -> Q:
    c0, ca, cb = line
    return c0 + ca * pt[0] + cb * pt[1]


def canonical_line(line: Line) -> tuple[int, int, int] | None:
    """Normalize line c0 + ca*a + cb*b = 0 to primitive integer triple with canonical sign.
    Returns None if ca == cb == 0 (degenerate constant)."""
    c0, ca, cb = line
    if ca == 0 and cb == 0:
        return None
    den = lcm(c0.denominator, ca.denominator, cb.denominator)
    i0, ia, ib = int(c0 * den), int(ca * den), int(cb * den)
    g = gcd(gcd(abs(i0), abs(ia)), abs(ib))
    i0 //= g
    ia //= g
    ib //= g
    # Canonical sign: first nonzero of (ia, ib, i0) is positive
    if ia < 0 or (ia == 0 and ib < 0) or (ia == 0 and ib == 0 and i0 < 0):
        i0, ia, ib = -i0, -ia, -ib
    return (i0, ia, ib)


def poly_area2(poly: Sequence[Point]) -> Q:
    """Twice the signed area of a polygon (positive for CCW)."""
    n = len(poly)
    if n < 3:
        return Q(0)
    acc = Q(0)
    for i in range(n):
        x0, y0 = poly[i]
        x1, y1 = poly[(i + 1) % n]
        acc += x0 * y1 - x1 * y0
    return acc


def clip_polygon_halfplane(poly: Sequence[Point], line: Line, keep_ge: bool = True) -> Polygon:
    """Exact Sutherland-Hodgman clip of convex polygon to {L(a,b) >= 0} (or <= 0 if keep_ge=False)."""
    if not poly:
        return ()
    sgn = 1 if keep_ge else -1
    vals = [sgn * eval_line(line, p) for p in poly]
    if all(v >= 0 for v in vals):
        return tuple(poly)
    if all(v <= 0 for v in vals):
        return ()
    out: list[Point] = []
    n = len(poly)
    for i in range(n):
        p0, v0 = poly[i], vals[i]
        p1, v1 = poly[(i + 1) % n], vals[(i + 1) % n]
        if v0 >= 0:
            out.append(p0)
        if (v0 > 0 and v1 < 0) or (v0 < 0 and v1 > 0):
            # Exact intersection point p0 + t*(p1 - p0) where v0 + t*(v1 - v0) = 0
            t = v0 / (v0 - v1)
            inter = (p0[0] + t * (p1[0] - p0[0]), p0[1] + t * (p1[1] - p0[1]))
            out.append(inter)
    # Remove consecutive duplicate vertices
    cleaned: list[Point] = []
    for p in out:
        if not cleaned or cleaned[-1] != p:
            cleaned.append(p)
    if len(cleaned) >= 2 and cleaned[0] == cleaned[-1]:
        cleaned.pop()
    if len(cleaned) < 3 or poly_area2(cleaned) <= 0:
        return ()
    return tuple(cleaned)


def split_polygon_by_line(poly: Polygon, line: Line) -> list[Polygon]:
    """Split convex polygon by line L = 0 into 1 (uncut) or 2 exact convex polygons."""
    vals = [eval_line(line, p) for p in poly]
    has_pos = any(v > 0 for v in vals)
    has_neg = any(v < 0 for v in vals)
    if not (has_pos and has_neg):
        return [poly]
    p_pos = clip_polygon_halfplane(poly, line, keep_ge=True)
    p_neg = clip_polygon_halfplane(poly, line, keep_ge=False)
    res = []
    if p_pos:
        res.append(p_pos)
    if p_neg:
        res.append(p_neg)
    return res


def slice_domain_by_lines(lines: Iterable[Line], init_poly: Polygon = BASE_TRIANGLE) -> list[Polygon]:
    """Slice init_poly by all distinct lines into kink-free exact convex polygons."""
    seen: set[tuple[int, int, int]] = set()
    uniq_lines: list[Line] = []
    for ln in lines:
        key = canonical_line(ln)
        if key is not None and key not in seen:
            seen.add(key)
            uniq_lines.append((Q(key[0]), Q(key[1]), Q(key[2])))

    polys: list[Polygon] = [init_poly]
    for ln in uniq_lines:
        nxt: list[Polygon] = []
        for poly in polys:
            nxt.extend(split_polygon_by_line(poly, ln))
        polys = nxt
    return polys


def triangulate_polygon(poly: Polygon) -> list[Triangle]:
    """Exact fan triangulation of a convex k-gon into (k - 2) CCW triangles."""
    n = len(poly)
    assert n >= 3
    if n == 3:
        return [(poly[0], poly[1], poly[2])]
    # Choose vertex that minimizes max edge length / keeps aspect ratio decent (fan from v0 is exact)
    v0 = poly[0]
    tris: list[Triangle] = []
    for i in range(1, n - 1):
        tri = (v0, poly[i], poly[i + 1])
        if poly_area2(tri) > 0:
            tris.append(tri)
    return tris


def split_triangle_by_line(tri: Triangle, line: Line) -> list[Triangle]:
    """Slice a triangle by line L = 0 and triangulate both halves (returns 1, 2, or 3 triangles)."""
    polys = split_polygon_by_line(tri, line)
    if len(polys) == 1:
        return [tri]
    out: list[Triangle] = []
    for p in polys:
        out.extend(triangulate_polygon(p))
    return out


def bisect_triangle_longest_edge(tri: Triangle) -> tuple[Triangle, Triangle]:
    """Bisect a triangle at the exact rational midpoint of its longest Euclidean edge."""
    v0, v1, v2 = tri
    edges = [
        ((v0[0] - v1[0]) ** 2 + (v0[1] - v1[1]) ** 2, 0, 1, 2),
        ((v1[0] - v2[0]) ** 2 + (v1[1] - v2[1]) ** 2, 1, 2, 0),
        ((v2[0] - v0[0]) ** 2 + (v2[1] - v0[1]) ** 2, 2, 0, 1),
    ]
    _, i, j, k = max(edges, key=lambda e: e[0])
    vi, vj, vk = tri[i], tri[j], tri[k]
    mid = ((vi[0] + vj[0]) / 2, (vi[1] + vj[1]) / 2)
    t1 = (vi, mid, vk)
    t2 = (mid, vj, vk)
    if poly_area2(t1) < 0:
        t1 = (t1[0], t1[2], t1[1])
    if poly_area2(t2) < 0:
        t2 = (t2[0], t2[2], t2[1])
    return t1, t2


def verify_triangulation(tris: Sequence[Triangle], expected_area2: Q = Q(2)) -> bool:
    """Exact sanity check: all triangles have positive CCW area and sum to expected_area2."""
    tot = Q(0)
    for tri in tris:
        a2 = poly_area2(tri)
        if a2 <= 0:
            return False
        tot += a2
    return tot == expected_area2

# Copyright 2026 Google LLC
# SPDX-License-Identifier: Apache-2.0
"""Exact algebra-preserving speedups. No change to any certificate inequality.
The ordinary unmodified verifier remains a reference backend.
"""
if not __debug__:raise SystemExit('REFUSED: optimized Python')
from functools import lru_cache
import exact_coupled as C

def power(self,n):
    if n<0 or int(n)!=n:raise ArithmeticError('nonnegative integer polynomial power required')
    n=int(n);out=C.P(1);a=self
    while n:
        if n%2:out=out*a
        n//=2
        if n:a=a*a
    return out

_original=C.section_rows
@lru_cache(maxsize=128)
def _cached(B,V,c,q):
    # Return immutable containers; callers receive fresh outer lists below.
    z=_original(B,V,c,q)
    return tuple(tuple(x) for x in z[:4])+(z[4],)
def rows(B,V,c,q=8):
    z=_cached(tuple(map(C.Q,B)),tuple(map(C.Q,V)),c,q)
    return tuple([C.P(p) for p in x] for x in z[:4])+(C.P(z[4]),)
def install(cache=True):
    C.P.__pow__=power
    if cache:C.section_rows=rows

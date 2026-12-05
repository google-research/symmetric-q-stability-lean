# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""EXACT global polynomial minorants of I_3(|x|), used in Stein's identity."""
if not __debug__:raise SystemExit('REFUSED: optimized Python')
from pathlib import Path
from fractions import Fraction as Q
from math import factorial
import json
import exact_coupled as C
from functools import lru_cache
def _reject_json_float(s):
 raise ArithmeticError(f'Raw JSON float rejected in stein_minorants: {s!r}')
DATA=json.loads(Path(__file__).with_name('stein_minorants.json').read_text(),parse_float=_reject_json_float)
CO=[tuple(map(Q,z['coefficients'])) for z in DATA['minorants']]

def need(x,m):
 if not x:raise ArithmeticError(m)
@lru_cache(None)
def check(falsify=False):
 need(DATA['Taylor_order']==181 and DATA['integral_endpoint']==5 and DATA['compact_endpoint']==8,'minorant integral constants')
 co=[]
 for l in range(182):
  co.append(sum((Q((-1)**(l+k)*5**(l+2*k+4),factorial(l)*factorial(k)*2**k*(l+2*k+4)) for k in range(182-l)),Q()))
 H=C.P({(j,0,0,0):v for j,v in enumerate(co) if v});x=C.variable(0);nodes=0
 for i,(a,b,c,d) in enumerate(CO):
  if falsify and i==0:a+=Q(1,10)
  P=a-b*x+c*x*x-d*x**4
  need(min(b,c,d)>=0 and c<=128*d and P.at([Q(8),0,0,0])<=0,'minorant entire tail')
  z=C.positive(H-P,[(0,8),(0,0),(0,0),(0,0)],axes=(0,),maxnodes=50000,maxdepth=30)
  need(z['pass'],'falsified Stein-kernel minorant');nodes+=z['nodes']
 return {'minorants':len(CO),'Taylor_degree':181,'nodes':nodes,'scope':'all real x, not a sampled interval test'}
check()

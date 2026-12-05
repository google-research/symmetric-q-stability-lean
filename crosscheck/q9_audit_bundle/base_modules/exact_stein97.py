# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""EXACT refined Stein/Fourier coefficient-cap rows, 97-inequality interface."""
if not __debug__:raise SystemExit('REFUSED: optimized Python')
import exact_quadratic as J
import exact_refined as R
from stein_kernel import CO,check
import exact_enhanced as E
import exact_coupled as C
from exact_coupled import P,Q,variable,F
from exact_envelope import TS
from functools import lru_cache
from math import comb,factorial
import time
KAPPA=R.KAPPA
STEIN_DROP=Q(1,8)

def constants_audit(falsify=False):
 J.constants_audit()
 low=sum((Q((-1)**j,factorial(j))*sum((Q(comb(j,k),2**k)*Q(4**(j+k+4),j+k+4) for k in range(j+1)),Q()) for j in range(62)),Q())
 cut=3*(Q(2,15) if falsify else STEIN_DROP)
 if not low>cut:raise ArithmeticError('falsified Stein integral constant')
 if not Q(22,7)**2<12:raise ArithmeticError('Fourier kernel majorization constant')
 return {'integral_lower':str(low),'integral_comparison':str(cut),'kappa':str(KAPPA),'error':'kappa*(1/(2*sqrt(1-delta^2))-1/8)*delta^2'}
constants_audit()

@lru_cache(None)
def cap_constant(BB,VV):
 bl,bh=map(Q,BB);vl,vh=map(Q,VV);wmin=max(Q(2,5),bl*bl+vl);C0=J.cap_constant(BB,VV)
 if C0 is None:return None
 delta2=bh*bh/wmin;M=min(Q(1),KAPPA*(1+(C0/2-Q(1,8))*delta2))
 I=min(Q(3,4),max([Q(3,8)]+[a-b*M+c*(1-delta2)-3*d for a,b,c,d in CO]))
 return KAPPA*(C0/2-I/3)

def kernel_rows(BB,VV,c):
 bl,bh=map(Q,BB);bm=(bl+bh)/2;cap=cap_constant(tuple(map(str,BB)),tuple(map(str,VV)));y=variable(2);d=1-c*c
 if cap is None:return [P() for _ in TS],[Q() for _ in TS]
 rows=[];rhs=[]
 for s in TS:
  A=Q(3,2)*s-KAPPA;D=A-cap
  if not A>0 or not cap>0:raise ArithmeticError('refined tangent signs')
  if D<0:
   rows.append(A*y*y+D*(bl+bh)*d);rhs.append(s**3/2+D*bl*bh)
  else:
   rows.append(A*y*y+D*2*bm*d);rhs.append(s**3/2+D*bm*bm)
 return rows,rhs

def exclusion(BB,VV):
 bl,bh=map(Q,BB);vl,vh=map(Q,VV);cap=cap_constant(tuple(map(str,BB)),tuple(map(str,VV)))
 if cap is None:return False
 for s in TS:
  A=Q(3,2)*s-KAPPA;D=A-cap
  if A*vl+D*(bl*bl if D>=0 else bh*bh)-s**3/2>0:return True
 return False

def split_base(cert):
 la=list(map(Q,cert['lam']))
 if len(la)!=97 or min(la)<0:raise ArithmeticError('Stein-kernel source interface')
 base=cert.copy();base['lam']=base['lam'][:90];return base,la

def combined(cert,c):
 base,la=split_base(cert);pp,bd,weights=R.combined(base,c);rows,rhs=kernel_rows(cert['B'],cert['V'],c)
 pp+=sum((x*z for x,z in zip(la[90:],rows)),P());bd+=sum((x*z for x,z in zip(la[90:],rhs)),Q())
 return pp,bd,weights

def anchor_expectation(cert):
 base,la=split_base(cert);z=R.anchor_expectation(base)
 if 'upper_gap' not in z:return z
 _,rhs=kernel_rows(cert['B'],cert['V'],0);gap=Q(z['upper_gap'])+sum((x*z for x,z in zip(la[90:],rhs)),Q())
 return {'pass':gap<0,'upper_gap':str(gap),'method':'actual source upper anchor plus refined Fourier-Stein envelopes'}

def verify(cert,maxnodes=30000):
 R=list(map(Q,cert['R']));BB=list(map(Q,cert['B']));VV=list(map(Q,cert['V']));r0=Q(cert['r0']);K=Q(cert.get('Y',6))
 if not Q(3,20)<=R[0]<=R[1]<=r0<=Q(15,16):raise ArithmeticError('rho box')
 if not(0<=BB[0]<=BB[1]<=Q(15,16) and 0<=VV[0]<=VV[1]<=Q(29,32) and K>0):raise ArithmeticError('source box')
 expectation=anchor_expectation(cert)
 if not expectation['pass']:return dict(expectation,reason='anchored expectation gap')
 t,b,y,r=[variable(i) for i in range(4)];a=(2*t-1)*(1-b)
 args=[a-b,a+b,2*b-1,a-r0*b,a+r0*b]
 start=time.time();proofs=[]
 for c in [-1,0,1]:
  pp,bd,weights=combined(cert,c);bounds=[(0,1),(0,1),(0,K),(r0,r0)]
  zz=E.positive_radical(pp,weights,bounds,maxnodes=maxnodes,args=args)
  if not zz['pass']:return dict(zz,source=c,part='compact',seconds=time.time()-start)
  tail=[]
  for j in range(1,max(k[2] for k in pp.p)+1):
   z=C.positive(C.tail_coeff(pp,K,j),[(0,1),(0,1),(0,0),(r0,r0)],axes=(0,1),maxnodes=maxnodes)
   if not z['pass']:return dict(z,source=c,part='tail'+str(j),seconds=time.time()-start)
   tail.append(z)
  proofs.append({'compact':zz,'tail':tail})
 return {'pass':True,'proofs':proofs,'expectation':expectation,'seconds':time.time()-start}

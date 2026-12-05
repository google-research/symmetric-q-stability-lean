# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""EXACT explicit quadratic Khintchine envelopes; 83 source inequalities."""
if not __debug__:raise SystemExit('REFUSED: optimized Python')
import exact_envelope as K
import exact_enhanced as E
import exact_coupled as C
from exact_coupled import P,Q,variable,F
from functools import lru_cache
import time,json
KAPPA=Q(399,500)

def constants_audit(falsify=False):
 k=Q(797,1000) if falsify else KAPPA
 lo=16*(Q(1,5)-Q(1,5)**3/3+Q(1,5)**5/5-Q(1,5)**7/7)-Q(4,239)
 if not (lo>0 and k>0):raise ArithmeticError('pi enclosure')
 if not k*k*lo>2 or not Q(22,7)**3<32:raise ArithmeticError('falsified quadratic Khintchine constant')
 # Machin's rational tangent identity and the positive-integral upper bound for pi.
 if (Q(120,119)-Q(1,239))/(1+Q(120,119)*Q(1,239))!=1:raise ArithmeticError('Machin identity')
 return {'kappa':str(k),'pi_lower':str(lo),'pi_upper':'22/7','quadratic_constant':'1/sqrt(1-delta^2)'}
constants_audit()

@lru_cache(None)
def cap_constant(BB,VV):
 bl,bh=map(Q,BB);vl,vh=map(Q,VV);wmin=max(Q(2,5),bl*bl+vl)
 if wmin<=bh*bh:return None
 return C.sqrtup(wmin/(wmin-bh*bh))

def quadratic_rows(BB,VV,c):
 bl,bh=map(Q,BB);cap=cap_constant(tuple(map(str,BB)),tuple(map(str,VV)));y=variable(2);d=1-c*c
 if cap is None:return [P() for _ in K.TS],[Q() for _ in K.TS]
 rows=[];rhs=[]
 for s in K.TS:
  A=Q(3,2)*s-KAPPA
  if not 0<A<cap:raise ArithmeticError('quadratic tangent sign')
  rows.append(A*y*y+(A-cap)*(bl+bh)*d);rhs.append(s**3/2+(A-cap)*bl*bh)
 return rows,rhs

def split_base(cert):
 la=list(map(Q,cert['lam']))
 if len(la)!=83 or min(la)<0:raise ArithmeticError('quadratic source interface')
 base=cert.copy();base['lam']=base['lam'][:76];return base,la

def combined(cert,c):
 base,la=split_base(cert);pp,bd,weights=K.combined(base,c);rows,rhs=quadratic_rows(cert['B'],cert['V'],c)
 pp+=sum((x*z for x,z in zip(la[76:],rows)),P());bd+=sum((x*z for x,z in zip(la[76:],rhs)),Q())
 return pp,bd,weights

def anchor_expectation(cert):
 base,la=split_base(cert);z=K.anchor_expectation(base)
 if 'upper_gap' not in z:return z
 _,rhs=quadratic_rows(cert['B'],cert['V'],0);gap=Q(z['upper_gap'])+sum((x*z for x,z in zip(la[76:],rhs)),Q())
 return {'pass':gap<0,'upper_gap':str(gap),'method':'source upper anchor plus explicit quadratic Khintchine envelopes'}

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

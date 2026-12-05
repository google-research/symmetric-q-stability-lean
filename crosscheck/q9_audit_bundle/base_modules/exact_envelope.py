# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""EXACT affine Khintchine envelopes appended to the source cone.
The same refinement 5W1 <= 4*sqrt(W1)+beta was already used for exclusions.
Here its rational tangents retain the correlation of beta and v inside a box.
"""
if not __debug__:raise SystemExit('REFUSED: optimized Python')
import exact_enhanced as E
import exact_advanced as A
import exact_coupled as C
from exact_coupled import P,Q,variable,F
import json,time
TS=(Q(5,8),Q(7,10),Q(3,4),Q(4,5),Q(17,20),Q(9,10),Q(19,20))

def envelope_rows(BB,c):
 bl,bh=map(Q,BB);bm=(bl+bh)/2;y=variable(2);d=1-c*c;rows=[];rhs=[]
 for t in TS:
  k=5-2/t
  if k<=0:raise ArithmeticError('Khintchine tangent sign')
  rows.append(k*y*y+(2*k*bm-1)*d);rhs.append(2*t+k*bm*bm)
 return rows,rhs

def split_base(cert):
 la=list(map(Q,cert['lam']))
 if len(la)!=76 or min(la)<0:raise ArithmeticError('Khintchine-envelope interface')
 base=cert.copy();base['lam']=base['lam'][:69]
 return base,la

def combined(cert,c):
 base,la=split_base(cert);pp,bd,weights=E.combined(base,c);rows,rhs=envelope_rows(cert['B'],c)
 pp+=sum((x*z for x,z in zip(la[69:],rows)),P());bd+=sum((x*z for x,z in zip(la[69:],rhs)),Q())
 return pp,bd,weights

def anchor_expectation(cert):
 base,la=split_base(cert);z=E.anchor_expectation(base)
 if 'upper_gap' not in z:return z
 _,rhs=envelope_rows(cert['B'],0);gap=Q(z['upper_gap'])+sum((x*z for x,z in zip(la[69:],rhs)),Q())
 return {'pass':gap<0,'upper_gap':str(gap),'method':'source upper anchor with affine Khintchine envelopes'}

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

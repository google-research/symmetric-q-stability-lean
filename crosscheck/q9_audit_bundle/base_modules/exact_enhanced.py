# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Exact source relaxation with balanced full-Hellinger and banked Q7 rows.
The two new rows apply to mixed noise (r0,r,...,r), with r<=r0.
Q7 is a dependency already proved by the frozen source cover, never circular.
"""
if not __debug__:raise SystemExit('REFUSED: optimized Python')
import exact_advanced as A
import exact_biased as B
import exact_coupled as C
from exact_biased import bern_pad,sqrtlo
from exact_coupled import P,Q,variable,F,comb,lcm,prod,product
import json,time
def positive_radical(pp,weights,bounds,maxnodes=30000,maxdepth=40,args=None):
 if not any(weights):return C.positive(pp,bounds,maxnodes=maxnodes,maxdepth=maxdepth)
 # Freeze the anchor before constructing the common tensor degrees.
 pp=C.substitute_ranges(pp,[(0,1),(0,1),(0,1),bounds[3]])
 ns=(max(k[0] for k in pp.p),max(k[1] for k in pp.p),max(k[2] for k in pp.p),0)
 ns=(max(ns[0],2),max(ns[1],2),ns[2],0)
 t,b,y,r=[variable(i) for i in range(4)];a=(2*t-1)*(1-b)
 args=[a-b,a+b,2*b-1] if args is None else args
 if len(args)!=len(weights):raise ArithmeticError("radical argument/weight mismatch")
 if any(k[0]>1 or k[1]>1 or k[2] or k[3] for arg in args for k in arg.p):raise ArithmeticError("radical arguments must be output-only bilinear polynomials")
 if any(w<0 for w in weights):raise ArithmeticError("negative radical weight")
 pairs=[(arg,w) for arg,w in zip(args,weights) if w]
 args=[p[0] for p in pairs];weights=tuple(p[1] for p in pairs)
 data=[bern_pad(pp,[(0,1),(0,1),bounds[2],(0,0)],ns)]
 for arg in args:data.append(bern_pad(arg*arg,[(0,1),(0,1),(0,0),(0,0)],(ns[0],ns[1],0,0)))
 common=lcm(*(dd for _,_,dd in data));AA=[v*(common//data[0][2]) for v in data[0][0]]
 BB=[[v*(common//dd) for v in arr] for arr,sh,dd in data[1:]]
 shape=data[0][1];ashape=data[1][1];nt,nb,ny,_=shape
 box=((Q(0),Q(1)),(Q(0),Q(1)),tuple(map(Q,bounds[2])),tuple(map(Q,bounds[3])))
 stack=[(AA,BB,common,box,0)];nodes=deep=0
 while stack:
  aa,bb,D,box,dep=stack.pop();nodes+=1
  # Actual ranges of the three bilinear/affine Hellinger arguments.
  vals=[[] for _ in args]
  for tt in box[0]:
   for bv in box[1]:
    av=(2*tt-1)*(1-bv)
    for j,arg in enumerate(args):vals[j].append(arg.at([tt,bv,Q(),box[3][0]]))
  ks=[];const=Q()
  for weight,vv in zip(weights,vals):
   if not weight:ks.append(Q());continue
   lo,hi=min(vv),max(vv);low=Q() if lo<=0<=hi else min(lo*lo,hi*hi);high=max(lo*lo,hi*hi)
   mid=(low+high)/2;s=C.sqrtup(1-mid,bits=30)
   # 2s sqrt(1-x²) <= 1+s²-x², valid for every positive rational s.
   ks.append(weight/(2*s));const+=weight*(1+s*s)/(2*s)
  L=lcm(const.denominator,*(k.denominator for k in ks));consti=int(const*L);ki=[int(k*L) for k in ks]
  hh=[sum(k*row[j] for k,row in zip(ki,bb))-D*consti for j in range(nt*nb)]
  if min(aa[j]*L+hh[j//ny] for j in range(len(aa)))>=0:
   deep=max(deep,dep);continue
  # A negative *upper* enclosure at a corner is a genuine violated column.
  for it in [0,nt-1]:
   for ib in [0,nb-1]:
    jj=it*nb+ib
    hs=[sqrtlo(1-Q(row[jj],D),bits=60) for row in bb]
    for iy in [0,ny-1]:
     index=jj*ny+iy;upper=Q(aa[index],D)-sum((w*h for w,h in zip(weights,hs)),Q())
     if upper<0:
      pt=[box[0][int(it>0)],box[1][int(ib>0)],box[2][int(iy>0)],box[3][0]]
      return {'pass':False,'reason':'negative vertex','point':list(map(str,pt)),'nodes':nodes,'depth':dep}
  if dep>=maxdepth or nodes>=maxnodes:
   candidate=[sum(box[j])/2 for j in range(3)]+[box[3][0]]
   return {'pass':False,'reason':'subdivision limit','nodes':nodes,'depth':dep,'candidate_point':list(map(str,candidate))}
  axes=[ax for ax in [2,0,1] if shape[ax]>1];ax=axes[dep%len(axes)];power=shape[ax]-1
  al,ar=C.split(aa,shape,ax);bsides=[[],[]]
  if ax==2:
   for row in bb:
    zz=[v<<power for v in row];bsides[0].append(zz);bsides[1].append(zz)
  else:
   for row in bb:
    ll,rr=C.split(row,ashape,ax);bsides[0].append(ll);bsides[1].append(rr)
  mid=sum(box[ax])/2
  for side,avec in enumerate([al,ar]):
   bx=list(box);bx[ax]=(box[ax][0],mid) if side==0 else (mid,box[ax][1])
   stack.append((avec,bsides[side],D<<power,tuple(bx),dep+1))
 return {'pass':True,'depth':deep,'nodes':nodes,'shape':shape,'radical_tangents':True}

def split_base(cert):
 la=list(map(Q,cert['lam']))
 if len(la)!=69 or min(la)<0:raise ArithmeticError('enhanced dual interface')
 base=cert.copy();base['lam']=base['lam'][:67]
 return base,la

def combined(cert,c):
 base,la=split_base(cert);pp,bd,weights=A.combined(base,c)
 r0=Q(cert['r0']);t,b,y,r=[variable(i) for i in range(4)];a=(2*t-1)*(1-b)
 pp+=la[68]*(F(a+r0*b,7)+F(a-r0*b,7))/126
 bd+=-la[67]*sqrtlo(1-r0*r0)+la[68]*F(r0,7)/63
 return pp,bd,tuple(weights)+(la[67]/2,la[67]/2)

def anchor_expectation(cert):
 base,la=split_base(cert);z=A.anchor_expectation(base)
 if 'upper_gap' not in z:return z
 r0=Q(cert['r0']);gap=Q(z['upper_gap'])-la[67]*sqrtlo(1-r0*r0)+la[68]*F(r0,7)/63
 return {'pass':gap<0,'upper_gap':str(gap),'method':'source upper-anchor plus mixed-noise Hellinger/Q7'}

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
  zz=positive_radical(pp,weights,bounds,maxnodes=maxnodes,args=args)
  if not zz['pass']:return dict(zz,source=c,part='compact',seconds=time.time()-start)
  tail=[]
  for j in range(1,max(k[2] for k in pp.p)+1):
   z=C.positive(C.tail_coeff(pp,K,j),[(0,1),(0,1),(0,0),(r0,r0)],axes=(0,1),maxnodes=maxnodes)
   if not z['pass']:return dict(z,source=c,part='tail'+str(j),seconds=time.time()-start)
   tail.append(z)
  proofs.append({'compact':zz,'tail':tail})
 return {'pass':True,'proofs':proofs,'expectation':expectation,'seconds':time.time()-start}
if __name__=='__main__':
 import argparse
 ap=argparse.ArgumentParser();ap.add_argument('path');ap.add_argument('--falsify',action='store_true');a=ap.parse_args()
 def _reject_json_float(s):raise ArithmeticError(f'Raw JSON float rejected: {s!r}')
 with open(a.path) as fh:c=json.load(fh,parse_float=_reject_json_float)
 if a.falsify:c['h'][0]=str(Q(c['h'][0])-1000)
 z=verify(c);print(json.dumps(z,indent=2))
 if not z['pass']:raise SystemExit('FAIL: enhanced source certificate')

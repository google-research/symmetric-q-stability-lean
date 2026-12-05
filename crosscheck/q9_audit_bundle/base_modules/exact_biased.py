# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""EXACT source-biased Hellinger/indicator-HC certificate engine.
Source states, disjointness, and all polynomial couplings are retained.
Radicals are bounded by rational supporting quadratics on adaptively subdivided
output rectangles. The entire Y tail is checked algebraically.
"""
if not __debug__:raise SystemExit('REFUSED: optimized Python')
import exact_coupled as C
from exact_coupled import P,Q,variable,F,comb,lcm,prod,product
from math import isqrt
from functools import lru_cache
import json,time

def sqrtlo(z,bits=60):
 z=Q(z)
 if z<0:raise ArithmeticError('negative radicand')
 D=1<<bits;h=isqrt(z.numerator*D*D//z.denominator)
 if not Q(h*h,D*D)<=z<Q((h+1)**2,D*D):raise ArithmeticError('sqrt enclosure')
 return Q(h,D)

@lru_cache(None)
def rootpower(mu,j,res=256,bits=48):
 mu=Q(mu)
 if not 0<=mu<=1 or not 0<=j<res:raise ArithmeticError('root parameters')
 if j==0:return Q(1)
 if mu==0:return Q()
 if mu==1:return Q(1)
 N=mu.numerator**j;D=mu.denominator**j;target=N<<(bits*res)
 lo=0;hi=1<<bits
 while hi-lo>1:
  mid=(lo+hi)//2
  if mid**res*D>=target:hi=mid
  else:lo=mid
 z=Q(hi,1<<bits)
 if z**res<mu**j:raise ArithmeticError('rational power enclosure')
 return z

def powupper(mu,e,res=256):
 mu=Q(mu);e=Q(e);p=(e*res).numerator//(e*res).denominator
 if e<1 or p<res:raise ArithmeticError('convex power exponent')
 return mu**(p//res)*rootpower(mu,p%res,res)

@lru_cache(None)
def bias_parameters(B,V,r0):
 bl,bh=map(Q,B);r0=Q(r0)
 def sec(g):
  if bl==bh:return Q(),g(bl)
  m=(g(bh)-g(bl))/(bh-bl);return m,g(bl)-m*bl
 hp=sec(lambda be:-sqrtlo(1-be*be))
 hb=sec(lambda be:-2*sqrtlo(be*(1-be)))
 hc=[]
 for k in [2,3,4,6,8]:
  e=Q(k)/(1+(k-1)*r0*r0)
  hc.append((k,*sec(lambda be:powupper((1-be)/2,e)),*sec(lambda be:powupper(be,e))))
 return hp,hb,tuple(hc),1-sqrtlo(1-r0*r0)

def section_rows(B,V,c,q=8,anchor=None):
 if anchor is None:raise ValueError('source HC/Hellinger rows need a fixed upper correlation anchor')
 E,er,A,ar,obj=C.section_rows(B,V,c,q)
 hp,hb,hc,hconst=bias_parameters(tuple(map(str,B)),tuple(map(str,V)),str(anchor))
 t,b,y,r=[variable(i) for i in range(4)];a=(2*t-1)*(1-b);d=1-c*c;p=(1-b+a)/2;qq=(1-b-a)/2
 # The omitted radical terms are handled separately in positive_radical.
 for m,z in [hp,hb]:A.append(P(-m*d));ar.append(P(hconst+z))
 for k,mp,zp,mb,zb in hc:
  A.append((p**k+qq**k)/2-mp*d);ar.append(P(zp))
  A.append(b**k-mb*d);ar.append(P(zb))
 return E,er,A,ar,obj

def combined(cert,c):
 h=list(map(Q,cert['h']));la=list(map(Q,cert['lam']))
 if len(h)!=5 or len(la)!=50 or min(la)<0:raise ArithmeticError('biased source dual interface')
 E,er,A,ar,obj=section_rows(cert['B'],cert['V'],c,int(cert['q']),cert['r0'])
 pp=sum((x*z for x,z in zip(h,E)),P())+sum((x*z for x,z in zip(la,A)),P())-obj
 bound=sum((x*z for x,z in zip(h,er)),P())+sum((x*z for x,z in zip(la,ar)),P())-F(variable(3),int(cert['q']))
 weights=(la[38]/2,la[38]/2,la[39])
 return pp,bound,weights

def anchor_expectation(cert):
 base=cert.copy();base['lam']=base['lam'][:38]
 info=C.anchor_expectation(base,True)
 if 'terms' not in info:return {'pass':False,'reason':'inconsistent source moment intervals'}
 R=list(map(Q,cert['R']));r0=Q(cert['r0'])
 if not R[1]<=r0<=Q(99,100):raise ArithmeticError('upper anchor')
 _,bound,_=combined(cert,0);degree=int(cert['q'])//2*2;degree=max(degree,6)
 vals=C.unib(bound,R,degree)
 for key,poly in info['terms'].items():
  L,U=info['moments'][key]
  vals=[v+max(z*L,z*U) for v,z in zip(vals,C.unib(poly,R,degree))]
 return {'pass':max(vals)<0,'upper_gap':str(max(vals)),'method':'source-biased upper anchor with exact radical and power enclosures'}

def bern_pad(p,bounds,ns):
 raw=C.substitute_ranges(p,bounds).p;shape=tuple(n+1 for n in ns);N=prod(shape);strides=tuple(prod(shape[i+1:]) for i in range(4))
 den=lcm(*(v.denominator for v in raw.values())) if raw else 1;a=[0]*N
 for k,v in raw.items():
  if any(k[i]>ns[i] for i in range(4)):raise ArithmeticError('Bernstein degree cap')
  a[sum(j*s for j,s in zip(k,strides))]=int(v*den)
 D=den
 for ax,n in enumerate(ns):
  if not n:continue
  L=lcm(*(comb(n,k) for k in range(n+1)));D*=L;s=strides[ax];chunk=s*(n+1)
  matrix=[[comb(i,k)*(L//comb(n,k)) for k in range(i+1)] for i in range(n+1)]
  for start in range(0,N,chunk):
   for off in range(s):
    ids=[start+off+k*s for k in range(n+1)];old=[a[j] for j in ids]
    for i,j in enumerate(ids):a[j]=sum(v*z for v,z in zip(old,matrix[i]))
 return a,shape,D

def positive_radical(pp,weights,bounds,maxnodes=30000,maxdepth=40):
 if not any(weights):return C.positive(pp,bounds,maxnodes=maxnodes,maxdepth=maxdepth)
 # Freeze the anchor before constructing the common tensor degrees.
 pp=C.substitute_ranges(pp,[(0,1),(0,1),(0,1),bounds[3]])
 ns=(max(k[0] for k in pp.p),max(k[1] for k in pp.p),max(k[2] for k in pp.p),0)
 ns=(max(ns[0],2),max(ns[1],2),ns[2],0)
 t,b,y,r=[variable(i) for i in range(4)];a=(2*t-1)*(1-b)
 args=[a-b,a+b,2*b-1]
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
  vals=[[],[],[]]
  for tt in box[0]:
   for bv in box[1]:
    av=(2*tt-1)*(1-bv)
    for j,z in enumerate([av-bv,av+bv,2*bv-1]):vals[j].append(z)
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

def verify(cert,maxnodes=30000):
 R=list(map(Q,cert['R']));B=list(map(Q,cert['B']));V=list(map(Q,cert['V']));r0=Q(cert['r0']);K=Q(cert.get('Y',6))
 if not Q(3,20)<=R[0]<=R[1]<=r0<=Q(15,16):raise ArithmeticError('rho box')
 if not(0<=B[0]<=B[1]<=Q(15,16) and 0<=V[0]<=V[1]<=Q(29,32) and K>0):raise ArithmeticError('source box')
 expectation=anchor_expectation(cert)
 if not expectation['pass']:return dict(expectation,reason='anchored expectation gap')
 start=time.time();proofs=[]
 for c in [-1,0,1]:
  pp,bd,weights=combined(cert,c);bounds=[(0,1),(0,1),(0,K),(r0,r0)]
  zz=positive_radical(pp,weights,bounds,maxnodes=maxnodes)
  if not zz['pass']:return dict(zz,source=c,part='compact',seconds=time.time()-start)
  tail=[]
  # The coefficient of s^0 is the already-certified full radical expression at Y=K.
  # Every higher coefficient is polynomial, so the radicals cause no tail truncation.
  for j in range(1,max(k[2] for k in pp.p)+1):
   z=C.positive(C.tail_coeff(pp,K,j),[(0,1),(0,1),(0,0),(r0,r0)],axes=(0,1),maxnodes=maxnodes)
   if not z['pass']:return dict(z,source=c,part='tail'+str(j),seconds=time.time()-start)
   tail.append(z)
  proofs.append({'compact':zz,'tail':tail})
 return {'pass':True,'proofs':proofs,'expectation':expectation,'seconds':time.time()-start}

if __name__=='__main__':
 import argparse
 ap=argparse.ArgumentParser();ap.add_argument('path');ap.add_argument('--falsify',action='store_true');args=ap.parse_args()
 def _reject_json_float(s):raise ArithmeticError(f'Raw JSON float rejected: {s!r}')
 with open(args.path) as fh:cert=json.load(fh,parse_float=_reject_json_float)
 if args.falsify:cert['h'][0]=str(Q(cert['h'][0])-1000)
 z=verify(cert);print(json.dumps(z,indent=2))
 if not z['pass']:raise SystemExit('FAIL: biased section certificate')
 print('PASS: supplied continuous source box and entire Y tail (not global coverage).')

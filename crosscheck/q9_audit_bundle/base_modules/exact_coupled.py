# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""EXACT rational polynomial verification of section-source duals.
No optimizer is used in this module. A certificate covers full continuous r,B,V
boxes, all source states, the triangular output region, and all real Y.
Reflected half-domain is Y>=0; it is NOT an antipodality assumption.
"""
if not __debug__: raise SystemExit('REFUSED: exact checking requires nonoptimized Python')
from fractions import Fraction as Q
from math import comb,lcm,prod
from itertools import product
import json,time

ND=4;ZERO=(0,)*ND
class P:
 def __init__(self,z=0):
  if isinstance(z,P):self.p=z.p.copy()
  elif isinstance(z,dict):self.p={k:Q(v) for k,v in z.items() if v}
  else:self.p={ZERO:Q(z)} if z else {}
 def __add__(self,z):
  z=P(z);p=self.p.copy()
  for k,v in z.p.items():p[k]=p.get(k,Q(0))+v
  return P(p)
 __radd__=__add__
 def __neg__(self):return P({k:-v for k,v in self.p.items()})
 def __sub__(self,z):return self+-P(z)
 def __rsub__(self,z):return P(z)+-self
 def __mul__(self,z):
  z=P(z);p={}
  for k,v in self.p.items():
   for l,w in z.p.items():
    h=tuple(a+b for a,b in zip(k,l));p[h]=p.get(h,Q(0))+v*w
  return P(p)
 __rmul__=__mul__
 def __truediv__(self,z):return self* (1/Q(z))
 def __pow__(self,n):
  out=P(1);a=self
  while n:
   if n%2:out=out*a
   a=a*a;n//=2
  return out
 def at(self,x):return sum((v*prod(t**j for t,j in zip(x,k)) for k,v in self.p.items()),Q(0))
 def coeff(self,axis,k):
  return P({tuple(0 if i==axis else j for i,j in enumerate(h)):v for h,v in self.p.items() if h[axis]==k})

def variable(i):return P({tuple(int(i==j) for j in range(ND)):1})
def F(x,q=7):
 if q==7:return 21*x**2+35*x**4+7*x**6
 if q==8:return 28*x**2+70*x**4+28*x**6+x**8
 if q==9:return 36*x**2+126*x**4+84*x**6+9*x**8
 raise ValueError('polynomial target not implemented')
def dfact(k):return prod(range(k,0,-2))

def section_rows(B,V,c,q=8):
 bl,bh=map(Q,B);vl,vh=map(Q,V);bm=(bl+bh)/2;vm=(vl+vh)/2
 t,b,y,r=[variable(i) for i in range(ND)];d=1-c*c;a=(2*t-1)*(1-b)
 u1=a+r*b;u2=a-r*b;quad=a*a+r*r*b*b
 eq=[];er=[];ub=[];ur=[]
 def e(row,rhs,scale=1):eq.append(P(row)/scale);er.append(P(rhs)/scale)
 def u(row,rhs,scale=1):ub.append(P(row)/scale);ur.append(P(rhs)/scale)
 e(1,1);e(b-d,0);e(c*y-y*y,0);e(a*y-r*y*y,0)
 e((a-r**3*c)*y**3-r*(1-r*r)*y**4,0,3)
 u(d,bh);u(-d,-bl);u(y*y,vh);u(-y*y,-vl)
 u(y*y+d,1);u(y*y+2*bm*d,Q(29,32)+bm*bm)
 u(-y*y-(bl+bh)*d,-Q(2,5)-bl*bh)
 for BB,VV in [(bl,vl),(bh,vh)]:
  u(-(b-r*r*d)*y*y+(1-r*r)*(BB*y*y+VV*d),(1-r*r)*BB*VV)
 for BB,VV in [(bl,vh),(bh,vl)]:
  u((b-r*r*d)*y*y-(1-r*r)*(BB*y*y+VV*d),-(1-r*r)*BB*VV)
 ch=(bl+bh)*d-bl*bh
 u(a*a-r*r*(1-r*r)*y*y+r**4*d,r**4)
 u(a*a-r*r*c*a-r*r*(1-r)*y*y,0)
 u(b*b-r*d*b-(1-r)*ch,0)
 u(((1-b)**2+a*a-r*((1-d)*(1-b)+c*a)-(1-r)*(1-2*d+ch))/4,0)
 u(quad-r*r*(c*a+r*d*b)-r*r*(1-r)*(ch+y*y),0)
 u(quad-r*r*(1-r*r)*(ch+y*y),r**4)
 def secpow(k):
  if vl==vh:return k*vl**(k-1),(1-k)*vl**k
  s=(vh**k-vl**k)/(vh-vl);return s,vl**k-s*vl
 for k in [4,6,8,10,12]:
  df=dfact(k-1);j=k//2;s,z=secpow(j)
  u(y**k/df-s*y*y,z)
 u(-y**4+(6*vm-2*bh*bh)*y*y,3*vm*vm)
 u(-y**4+2*vm*y*y,vm*vm)
 s,z=secpow(3)
 u(-y**6+15*vl*y**4-30*s*y*y,30*z,15)
 s2,z2=secpow(2)
 u(y**6+(8*bl*bl-15*vh)*y**4+(90*vm*vm-24*bh*bh*s2)*y*y,60*vm**3+24*bh*bh*z2,15)
 
 # Spectral couplings with the pure degree-two and degree-three sources.
 k=r**3*(1-r)
 for z in [Q(1,2),Q(1),Q(2),Q(-1)]:
  corners=[(bl,vl),(bh,vh)] if z>=0 else [(bl,vh),(bh,vl)]
  for BB,VV in corners:
   reg=b*b-r*d*b-(1-r)*ch-k*(2*z*d*y*y+z*z*y**4)
   reg+=2*z*k*(BB*y*y+VV*d-BB*VV)+z*z*k*(2*vm*y*y-vm*vm)
   u(reg,0)
 k=r**5*(1-r);ss,ii=secpow(3)
 V3up=Q(3,4)*(y**6-3*vl*y**4+2*ss*y*y+2*ii)
 for z in [Q(1,8),Q(1,4),Q(1,2),Q(1)]:
  u(a*a-r*r*c*a-r*r*(1-r)*y*y-k*(2*z*(c*y**3-y**4)+z*z*V3up),0)
 return eq,er,ub,ur,(F(u1,q)+F(u2,q))/2

def combined(cert,c):
 h=list(map(Q,cert['h']));la=list(map(Q,cert['lam']))
 if any(x<0 for x in la):raise ValueError('negative inequality multiplier')
 E,er,A,ar,obj=section_rows(cert['B'],cert['V'],c,int(cert['q']))
 if len(E)!=len(h) or len(A)!=len(la): raise ValueError('dual length mismatch')
 if cert.get('scaling',False):
  rr=variable(3)/Q(cert['r0'])
  he=[2,2,2,1,1];le=[2]*11+[0,0,2,2,0,0]+[2]*21
  if len(la)!=len(le):raise ValueError('scaling interface mismatch')
  h=[x*rr**j for x,j in zip(h,he)];la=[x*rr**j for x,j in zip(la,le)]
 pp=sum((x*y for x,y in zip(h,E)),P())+sum((x*y for x,y in zip(la,A)),P())-obj
 bd=sum((x*y for x,y in zip(h,er)),P())+sum((x*y for x,y in zip(la,ar)),P())-F(variable(3),int(cert['q']))
 if cert.get('centered',False):
  r0=Q(cert['r0']);base=bd.at([0,0,0,r0]);center=P(base)*(variable(3)/r0)**2 if cert.get('scaling',False) else P(base)
  pp=pp+(center-bd);bd=center
 return pp,bd

def substitute_ranges(p,bounds):
 # Finite affine substitutions in any of four coordinates.
 out={}
 for k,v in p.p.items():
  terms={ZERO:v}
  for ax,(lo,hi) in enumerate(bounds):
   lo,hi=Q(lo),Q(hi);n=k[ax];fac={j:Q(comb(n,j))*lo**(n-j)*(hi-lo)**j for j in range(n+1)}
   terms2={}
   for h,w in terms.items():
    for j,z in fac.items():
     if z:
      key=list(h);key[ax]=j;key=tuple(key);terms2[key]=terms2.get(key,Q())+w*z
   terms=terms2
  for h,w in terms.items():out[h]=out.get(h,Q())+w
 return P(out)

def bernstein(p,bounds):
 p=substitute_ranges(p,bounds).p
 ns=tuple(max((k[i] for k in p),default=0) for i in range(ND));shape=tuple(n+1 for n in ns)
 strides=tuple(prod(shape[i+1:]) for i in range(ND));N=prod(shape)
 den=lcm(*(v.denominator for v in p.values())) if p else 1
 a=[0]*N
 for k,v in p.items():a[sum(j*s for j,s in zip(k,strides))]=int(v*den)
 for ax,n in enumerate(ns):
  if not n:continue
  L=lcm(*(comb(n,k) for k in range(n+1)));s=strides[ax];chunk=s*(n+1)
  m=[[comb(i,k)*(L//comb(n,k)) for k in range(i+1)] for i in range(n+1)]
  for start in range(0,N,chunk):
   for off in range(s):
    ids=[start+off+k*s for k in range(n+1)];old=[a[j] for j in ids]
    for i,j in enumerate(ids):a[j]=sum(v*t for v,t in zip(old,m[i]))
 return a,shape

def split(a,shape,axis):
 n=shape[axis]-1;s=prod(shape[axis+1:]);chunk=s*(n+1);N=len(a)
 left=[0]*N;right=[0]*N
 for start in range(0,N,chunk):
  for off in range(s):
   ids=[start+off+k*s for k in range(n+1)];v=[a[j] for j in ids]
   left[ids[0]]=v[0]<<n;right[ids[-1]]=v[-1]<<n
   for k in range(1,n+1):
    v=[x+y for x,y in zip(v,v[1:])]
    left[ids[k]]=v[0]<<(n-k);right[ids[n-k]]=v[-1]<<(n-k)
 return left,right

def positive(p,bounds,maxdepth=36,maxnodes=20000,axes=(2,0,1)):
 a,shape=bernstein(p,bounds);strides=tuple(prod(shape[i+1:]) for i in range(ND))
 corners=[sum(j*s for j,s in zip(inds,strides)) for inds in product(*[(0,n-1) if n>1 else (0,) for n in shape])]
 axes=tuple(ax for ax in axes if shape[ax]>1)
 stack=[(a,0,tuple((Q(lo),Q(hi)) for lo,hi in bounds))];nodes=0;deep=0
 while stack:
  z,dep,box=stack.pop();nodes+=1
  if min(z)>=0:deep=max(deep,dep);continue
  if min(z[i] for i in corners)<0:
   idx=min(corners,key=lambda i:z[i]);inds=[];tmp=idx
   for stride,n in zip(strides,shape):inds.append(tmp//stride);tmp%=stride
   point=[box[j][0] if inds[j]==0 else box[j][1] for j in range(ND)]
   return {'pass':False,'reason':'negative vertex','depth':dep,'nodes':nodes,'point':list(map(str,point))}
  if dep>=maxdepth or nodes>=maxnodes or not axes:return {'pass':False,'reason':'subdivision limit','depth':dep,'nodes':nodes}
  axis=axes[dep%len(axes)]
  l,r=split(z,shape,axis);mid=sum(box[axis])/2
  left=list(box);right=list(box);left[axis]=(box[axis][0],mid);right[axis]=(mid,box[axis][1])
  stack.append((l,dep+1,tuple(left)));stack.append((r,dep+1,tuple(right)))
 return {'pass':True,'depth':deep,'nodes':nodes,'shape':shape}

def tail_coeff(p,Y,k):
 out={};Y=Q(Y)
 for h,v in p.p.items():
  j=h[2]
  if j>=k:
   hh=tuple(0 if i==2 else t for i,t in enumerate(h));out[hh]=out.get(hh,Q())+v*comb(j,k)*Y**(j-k)
 return P(out)


def sqrtup(z,bits=40):
 from math import isqrt
 z=Q(z);D=1<<bits;h=isqrt(z.numerator*D*D//z.denominator)
 return Q(h+1,D)

def unib(p,R,degree=6):
 pp=substitute_ranges(p,[(0,0),(0,0),(0,0),R]).p
 co=[pp.get((0,0,0,i),Q()) for i in range(degree+1)]
 if any(k[3]>degree for k in pp):raise ValueError('univariate degree cap')
 return [sum((co[k]*Q(comb(i,k),comb(degree,k)) for k in range(i+1)),Q()) for i in range(degree+1)]

def anchor_expectation(cert,return_terms=False):
 """Rigorous E[U_r0] - F(r) bound for every r in R, r0>=max R.
 U_r0 majorizes the target with r0; even polynomial coefficients imply
 F_q(a+rb)/2+F_q(a-rb)/2 <= the same expression with r0.
 The expectation correction uses source moments, not pointwise Y cutoffs.
 """
 R=list(map(Q,cert['R']));lo,hi=R;r0=Q(cert['r0'])
 if not hi<=r0<=Q(99,100):raise ValueError('upper anchor must dominate the whole r interval')
 bl,bh=map(Q,cert['B']);vl,vh=map(Q,cert['V']);bs=bl+bh;bp=bl*bh
 h=list(map(Q,cert['h']));la=list(map(Q,cert['lam']))
 r=variable(3);C={k:P() for k in ['one','beta','b2','ca','db','y2','cy3','y4','dy2','y6']}
 def add(key,p):C[key]=C[key]+p
 dr=r-r0;d2=r*r-r0*r0;d3=r**3-r0**3;d4=r**4-r0**4
 d21=r*r*(1-r)-r0*r0*(1-r0);d22=r*r*(1-r*r)-r0*r0*(1-r0*r0)
 add('y2',h[3]*dr)
 add('cy3',h[4]*d3/3);add('y4',h[4]*(r*(1-r*r)-r0*(1-r0*r0))/3)
 for jj,(B,V,sgn) in enumerate([(bl,vl,1),(bh,vh,1),(bl,vh,-1),(bh,vl,-1)],7):
  # Lower row: U0-U_r= -d2*dY2+d2*(B*Y2+V*d).
  L=la[jj]*sgn;add('dy2',-L*d2);add('y2',L*B*d2);add('beta',L*V*d2)
 # a M2
 L=la[11];add('y2',L*d22);add('beta',-L*d4)
 # a refined energy
 L=la[12];add('ca',L*d2);add('y2',L*d21)
 # b energy, with the secant for beta^2
 L=la[13];add('db',L*dr);add('beta',-L*bs*dr);add('one',L*bp*dr)
 # p/q energy. E b=E d=beta combines the linear terms.
 L=la[14]/4;add('beta',-L*bs*dr);add('db',L*dr);add('ca',L*dr);add('one',L*bp*dr)
 # Full refined energy
 L=la[15];add('b2',-L*d2);add('ca',L*d2);add('db',L*d3)
 add('y2',L*d21);add('beta',L*bs*d21);add('one',-L*bp*d21)
 # Full variance
 L=la[16];add('b2',-L*d2);add('y2',L*d22);add('beta',L*bs*d22);add('one',-L*bp*d22)

 # Extra d/Y^2 source couplings: the parameters below match section_rows.
 delta2=r**3*(1-r)-r0**3*(1-r0);idx=26
 for z in [Q(1,2),Q(1),Q(2),Q(-1)]:
  corners=[(bl,vl),(bh,vh)] if z>=0 else [(bl,vh),(bh,vl)]
  for BB,VV in corners:
   L=la[idx];idx+=1
   add('db',L*dr);add('beta',-L*bs*dr);add('one',L*bp*dr)
   add('dy2',L*2*z*delta2);add('y4',L*z*z*delta2)
   add('y2',-L*(2*z*BB+2*z*z*((vl+vh)/2))*delta2)
   add('beta',-L*2*z*VV*delta2)
   add('one',L*(2*z*BB*VV+z*z*((vl+vh)/2)**2)*delta2)
 delta3=r**5*(1-r)-r0**5*(1-r0)
 ss=(vh**3-vl**3)/(vh-vl) if vl!=vh else 3*vl*vl;ii=vl**3-ss*vl
 for z in [Q(1,8),Q(1,4),Q(1,2),Q(1)]:
  L=la[idx];idx+=1
  add('ca',L*d2);add('y2',L*d21)
  add('cy3',L*2*z*delta3);add('y4',-L*(2*z+Q(9,4)*z*z*vl)*delta3)
  add('y6',L*Q(3,4)*z*z*delta3);add('y2',L*Q(3,2)*z*z*ss*delta3);add('one',L*Q(3,2)*z*z*ii*delta3)
 E,er,A,ar,obj=section_rows(cert['B'],cert['V'],0,int(cert['q']))
 bound=sum((x*y for x,y in zip(h,er)),P())+sum((x*y for x,y in zip(la,ar)),P())-F(r,int(cert['q']))
 # All of the following are dimension-uniform source moment intervals.
 vtop=min(vh,1-bl);res=max(Q(),1-bl-vl)
 m4lo=max(vl*vl,3*vl*vl-2*bh*bh*vh);m4hi=3*vh*vh
 cap3=sqrtup(3*vh**3);err3=sqrtup(6*res*vh**3)
 moments={'one':(Q(1),Q(1)),'beta':(bl,bh),
  'b2':(bl*bl,bh*bh+hi*hi*bh*(1-bh)),
  'ca':(lo*vl,hi*vtop+hi*hi*(1-bl-vtop)),
  'db':(bl*bl,bh*bh+hi*bh*(1-bh)),
  'y2':(vl,vh),'cy3':(max(-cap3,m4lo-err3),min(cap3,m4hi+err3)),
  'y6':(max(vl**3,15*vl**3-30*bh*bh*vh*vh),15*vh**3),'y4':(m4lo,m4hi),'dy2':(Q(),min(vh,vh*sqrtup(3*bh)))}
 if any(x>y for x,y in moments.values()):
  # An impossible parameter region can still be handled by the box cone,
  # but do not use reversed auxiliary intervals as a certificate.
  return {'pass':False,'reason':'inconsistent auxiliary moment interval'}
 degree=max(6,int(cert['q'])//2*2)
 vals=unib(bound,R,degree)
 for k,poly in C.items():
  L,U=moments[k]
  vals=[v+max(t*L,t*U) for v,t in zip(vals,unib(poly,R,degree))]
 out={'pass':max(vals)<0,'upper_gap':str(max(vals)), 'method':'upper-anchor expectation correction'}
 if return_terms:out.update(terms=C,moments=moments)
 return out

def verify(cert,maxnodes=20000):
 R=list(map(Q,cert['R']));B=list(map(Q,cert['B']));V=list(map(Q,cert['V']));Y=Q(cert.get('Y',6))
 if not(Q(3,20)<=R[0]<=R[1]<=Q(15,16)):raise ValueError('r box')
 if not(0<=B[0]<=B[1]<=Q(15,16) and 0<=V[0]<=V[1]<=Q(29,32)):raise ValueError('source parameter box')
 allres=[];start=time.time()
 anchored=cert.get('mode')=='anchored_upper'
 expectation=anchor_expectation(cert) if anchored else None
 if anchored and not expectation['pass']:return dict(expectation,reason='anchored expectation gap')
 original=cert
 if anchored:
  cert=cert.copy();cert['R']=[cert['r0'],cert['r0']];cert['scaling']=False;cert['centered']=False
  R=[Q(cert['r0'])]*2
 for c in [-1,0,1]:
  pp,bd=combined(cert,c)
  bounds=[(0,1),(0,1),(0,Y),R]
  if c==-1 and not anchored:
   bdbern,_=bernstein(-bd,[(0,0),(0,0),(0,0),R])
   if min(bdbern)<=0:return {'pass':False,'reason':'expected bound nonnegative'}
  res=positive(pp,bounds,maxnodes=maxnodes)
  if not res['pass']:return dict(res,source=c,part='compact',seconds=time.time()-start)
  tail=[]
  for k in range(max(h[2] for h in pp.p)+1):
   z=positive(tail_coeff(pp,Y,k),[(0,1),(0,1),(0,0),R],maxnodes=maxnodes,axes=(0,1))
   if not z['pass']:return dict(z,source=c,part='tail'+str(k),seconds=time.time()-start)
   tail.append(z)
  allres.append({'compact':res,'tail':tail})
 return {'pass':True,'proofs':allres,'expectation':expectation,'seconds':time.time()-start}

if __name__=='__main__':
 import argparse
 ap=argparse.ArgumentParser();ap.add_argument('path');ap.add_argument('--falsify',action='store_true');args=ap.parse_args()
 def _reject_json_float(s):raise ArithmeticError(f'Raw JSON float rejected: {s!r}')
 with open(args.path) as fh:data=json.load(fh,parse_float=_reject_json_float)
 certs=data if isinstance(data,list) else [data]
 results=[]
 for i,cert in enumerate(certs):
  if args.falsify:cert['h'][0]=str(Q(cert['h'][0])-1000)
  z=verify(cert);print(i,z if not z['pass'] else {'pass':True,'seconds':z['seconds'],'nodes':sum(t['compact']['nodes']+sum(s['nodes'] for s in t['tail']) for t in z['proofs'])},flush=True)
  if not z['pass']:raise SystemExit('FAIL: '+str(i))
  results.append(z)
 print('PASS: all supplied boxes (coverage must be checked separately).')

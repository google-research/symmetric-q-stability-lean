# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""EXACT full polynomial regressions + source-biased Hellinger/HC interface.
58 inequalities: original 26, 12 coupled spectral rows, 2 biased Hellinger,
10 indicator-HC, 4 conditional degree-5/4 regressions, 4 lower Rademacher moments.
"""
if not __debug__:raise SystemExit('REFUSED: optimized Python')
import exact_biased as B
import exact_coupled as C
from exact_coupled import P,Q,variable,F
from functools import lru_cache
import json,time

@lru_cache(None)
def regression_constants(BB,VV):
 bl,bh=map(Q,BB);vl,vh=map(Q,VV);vm=(vl+vh)/2;bm=(bl+bh)/2
 dv=(vh-vl)/2;db=(bh-bl)/2
 cap3=C.sqrtup(3*vh**3);d2cap=vh*min(Q(1),C.sqrtup(3*bh))
 ea=20*bh*bh*cap3+dv*(10*cap3+Q(15,2)*vh*vh)
 eb=8*bh*bh*d2cap+6*dv*d2cap;ebeta=3*db*vh*vh
 return ea,eb,ebeta

def extra_rows(BB,VV,c):
 bl,bh=map(Q,BB);vl,vh=map(Q,VV);vm=(vl+vh)/2;bm=(bl+bh)/2
 t,b,y,r=[variable(i) for i in range(4)];a=(2*t-1)*(1-b);d=1-c*c
 def sec(j):
  if vl==vh:return j*vl**(j-1),(1-j)*vl**j
  s=(vh**j-vl**j)/(vh-vl);return s,vl**j-s*vl
 ea,eb,ebeta=regression_constants(tuple(map(str,BB)),tuple(map(str,VV)))
 k=r**3*(1-r*r);k2=r*r*(1-r*r);hs=(1-r*r)*(1-3*r*r);ha=(1-r*r)*(1+3*r*r)
 qa=(a-r**5*c)*y**5-10*k*vm*c*y**3+Q(5,2)*k*vm*y**4-Q(1,2)*r*(1-r*r)*(2-3*r*r)*y**6
 s3,i3=sec(3);s2,i2=sec(2)
 rows=[(qa-15*k*s3*y*y)/15,(-qa+45*k*vm*vm*y*y)/15]
 rhs=[(15*k*i3+k*ea)/15,(30*k*vm**3+k*ea)/15]
 qb=(b-r**4*d)*y**4-6*k2*vm*d*y*y-bm*hs*y**4
 rows +=[(qb-6*k2*bh*s2*y*y)/3,(-qb+12*k2*bl*vm*y*y)/3]
 rhs +=[(6*k2*bh*i2+k2*eb+ha*ebeta)/3,(6*k2*bl*vm*vm+k2*eb+ha*ebeta)/3]
 for j in [3,4,5,6]:
  coef=Q(2) if j==3 else Q(j*(j-1),2)
  s,i=sec(j-1);slo=j*vm**(j-1)-coef*bh*bh*s
  intercept=-(j-1)*vm**j-coef*bh*bh*i
  rows.append(-y**(2*j)/C.dfact(2*j-1)+slo*y*y);rhs.append(P(-intercept))
 return rows,rhs

def section_rows(BB,VV,c,q=8,anchor=None):
 E,er,A,ar,obj=B.section_rows(BB,VV,c,q,anchor)
 extra,rhs=extra_rows(BB,VV,c);return E,er,A+extra,ar+rhs,obj

def combined(cert,c):
 h=list(map(Q,cert['h']));la=list(map(Q,cert['lam']))
 if len(h)!=5 or len(la)!=58 or min(la)<0:raise ArithmeticError('full source interface')
 if any(la[38:50]):E,er,A,ar,obj=section_rows(cert['B'],cert['V'],c,int(cert['q']),cert['r0'])
 else:
  E,er,A,ar,obj=C.section_rows(cert['B'],cert['V'],c,int(cert['q']))
  xx,yy=extra_rows(cert['B'],cert['V'],c);A=A+[P() for _ in range(12)]+xx;ar=ar+[P() for _ in range(12)]+yy
 pp=sum((x*z for x,z in zip(h,E)),P())+sum((x*z for x,z in zip(la,A)),P())-obj
 bd=sum((x*z for x,z in zip(h,er)),P())+sum((x*z for x,z in zip(la,ar)),P())-F(variable(3),int(cert['q']))
 return pp,bd,(la[38]/2,la[38]/2,la[39])

def anchor_expectation(cert,return_terms=False):
 base=cert.copy();base['lam']=base['lam'][:38]
 info=C.anchor_expectation(base,True)
 if 'terms' not in info:return {'pass':False,'reason':'inconsistent source moment intervals'}
 R=list(map(Q,cert['R']));r0=Q(cert['r0']);la=list(map(Q,cert['lam']))
 if not R[1]<=r0<=Q(99,100):raise ArithmeticError('upper anchor')
 # Derive all higher-regression correction coefficients symbolically, not by rounding.
 diff={}
 for c in [-1,0,1]:
  rr,_=extra_rows(cert['B'],cert['V'],c)
  U=sum((L*row for L,row in zip(la[50:],rr)),P())
  U0=C.substitute_ranges(U,[(0,1),(0,1),(0,1),(r0,r0)])
  diff[c]=U0-U
  if any(k[0] or k[1] for k in diff[c].p):raise ArithmeticError('unexpected output dependence in anchored regression')
 even=(diff[1]+diff[-1])/2;odd=(diff[1]-diff[-1])/2;central=diff[0]-even
 feature={('',2):'y2',('',4):'y4',('',6):'y6',('c',3):'cy3',('c',5):'cy5',('d',2):'dy2',('d',4):'dy4'}
 for prefix,poly in [('',even),('c',odd),('d',central)]:
  for key,value in poly.p.items():
   j=key[2]
   if (prefix,j) not in feature:raise ArithmeticError(('unhandled regression moment',prefix,j))
   name=feature[prefix,j];term=P({(0,0,0,key[3]):value})
   info['terms'][name]=info['terms'].get(name,P())+term
 bl,bh=map(Q,cert['B']);vl,vh=map(Q,cert['V'])
 cap5=C.sqrtup(45*vh**5)
 info['moments']['cy5']=(-cap5,cap5)
 info['moments']['dy4']=(Q(),min(3*vh*vh,vh*vh*C.sqrtup(105*bh)))
 _,bd,_=combined(cert,0);degree=max(6,int(cert['q'])//2*2);vals=C.unib(bd,R,degree)
 for name,poly in info['terms'].items():
  L,U=info['moments'][name]
  vals=[x+max(z*L,z*U) for x,z in zip(vals,C.unib(poly,R,degree))]
 out={'pass':max(vals)<0,'upper_gap':str(max(vals)),'method':'full conditional-source upper-anchor bound'}
 if return_terms:out.update(terms=info['terms'],moments=info['moments'])
 return out

def verify(cert,maxnodes=30000):
 R=list(map(Q,cert['R']));BB=list(map(Q,cert['B']));VV=list(map(Q,cert['V']));r0=Q(cert['r0']);K=Q(cert.get('Y',6))
 if not Q(3,20)<=R[0]<=R[1]<=r0<=Q(15,16):raise ArithmeticError('rho box')
 if not(0<=BB[0]<=BB[1]<=Q(15,16) and 0<=VV[0]<=VV[1]<=Q(29,32) and K>0):raise ArithmeticError('source box')
 expectation=anchor_expectation(cert)
 if not expectation['pass']:return dict(expectation,reason='anchored expectation gap')
 start=time.time();proofs=[]
 for c in [-1,0,1]:
  pp,bd,weights=combined(cert,c);bounds=[(0,1),(0,1),(0,K),(r0,r0)]
  zz=B.positive_radical(pp,weights,bounds,maxnodes=maxnodes)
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
 ap=argparse.ArgumentParser();ap.add_argument('path');ap.add_argument('--falsify',action='store_true');args=ap.parse_args()
 def _reject_json_float(s):raise ArithmeticError(f'Raw JSON float rejected: {s!r}')
 with open(args.path) as fh:cert=json.load(fh,parse_float=_reject_json_float)
 if args.falsify:cert['h'][0]=str(Q(cert['h'][0])-1000)
 out=verify(cert);print(json.dumps(out,indent=2))
 if not out['pass']:raise SystemExit('FAIL: full conditional-source box')
 print('PASS: supplied full conditional-source box, not by itself a global cover.')

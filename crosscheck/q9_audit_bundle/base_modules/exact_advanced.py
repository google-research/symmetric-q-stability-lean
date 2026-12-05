# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""EXACT combined degree-three/five source-energy calibration, 67 inequalities.
All core source, disjointness, HC, biased Hellinger, and regressions are retained.
"""
if not __debug__:raise SystemExit('REFUSED: optimized Python')
import exact_full as E
import exact_biased as B
import exact_coupled as C
from exact_coupled import P,Q,variable,F
import json,time

Z3=(Q(1,8),Q(1,4),Q(1,2));Z5=(Q(-1,32),Q(-1,16),Q(-1,8))
def fifth_calibrations(BB,VV,c):
 bl,bh=map(Q,BB);vl,vh=map(Q,VV);vm=(vl+vh)/2
 t,b,y,r=[variable(i) for i in range(4)];a=(2*t-1)*(1-b)
 def sec(j):
  if vl==vh:return j*vl**(j-1),(1-j)*vl**j
  ss=(vh**j-vl**j)/(vh-vl);return ss,vl**j-ss*vl
 s3,i3=sec(3);s5,i5=sec(5)
 ea,_,_=E.regression_constants(tuple(map(str,BB)),tuple(map(str,VV)))
 V3up=Q(3,4)*(y**6-3*vl*y**4+2*s3*y*y+2*i3)
 C3=c*y**3-y**4
 C5lo=c*y**5-10*vm*c*y**3+Q(5,2)*vm*y**4+Q(3,2)*y**6-15*(s3*y*y+i3)-ea
 V5up=120*(s5*y*y+i5)
 k3=r**5*(1-r);k5=r**7*(1-r**3)
 abase=a*a-r*r*c*a-r*r*(1-r)*y*y
 rows=[];pure=[]
 for z3 in Z3:
  for z5 in Z5:
   rest=-k3*(2*z3*C3+z3*z3*V3up)-k5*(2*z5*C5lo+z5*z5*V5up)
   rows.append(abase+rest);pure.append(rest)
 return rows,pure

def section_rows(BB,VV,c,q=8,anchor=None,polynomial_only=False):
 if polynomial_only:
  eq,er,ub,ur,obj=C.section_rows(BB,VV,c,q)
  xx,yy=E.extra_rows(BB,VV,c);ub=ub+[P() for _ in range(12)]+xx;ur=ur+[P() for _ in range(12)]+yy
 else:eq,er,ub,ur,obj=E.section_rows(BB,VV,c,q,anchor)
 rows,pure=fifth_calibrations(BB,VV,c)
 return eq,er,ub+rows,ur+[P() for _ in rows],obj

def combined(cert,c):
 h=list(map(Q,cert['h']));la=list(map(Q,cert['lam']))
 if len(h)!=5 or len(la)!=67 or min(la)<0:raise ArithmeticError('advanced source interface')
 eq,er,ub,ur,obj=section_rows(cert['B'],cert['V'],c,int(cert['q']),cert['r0'],not any(la[38:50]))
 pp=sum((x*z for x,z in zip(h,eq)),P())+sum((x*z for x,z in zip(la,ub)),P())-obj
 bd=sum((x*z for x,z in zip(h,er)),P())+sum((x*z for x,z in zip(la,ur)),P())-F(variable(3),int(cert['q']))
 return pp,bd,(la[38]/2,la[38]/2,la[39])

def anchor_expectation(cert):
 base=cert.copy();base['lam']=base['lam'][:58]
 info=E.anchor_expectation(base,True)
 if 'terms' not in info:return {'pass':False,'reason':'inconsistent source moment intervals'}
 R=list(map(Q,cert['R']));r0=Q(cert['r0']);la=list(map(Q,cert['lam']))
 if not R[1]<=r0<=Q(99,100):raise ArithmeticError('upper anchor')
 r=variable(3);L=sum(la[58:],Q())
 info['terms']['ca']+=L*(r*r-r0*r0)
 info['terms']['y2']+=L*(r*r*(1-r)-r0*r0*(1-r0))
 diffs={}
 for c in [-1,0,1]:
  _,pure=fifth_calibrations(cert['B'],cert['V'],c);U=sum((x*z for x,z in zip(la[58:],pure)),P())
  diffs[c]=C.substitute_ranges(U,[(0,1),(0,1),(0,1),(r0,r0)])-U
 even=(diffs[1]+diffs[-1])/2;odd=(diffs[1]-diffs[-1])/2;central=diffs[0]-even
 names={('',0):'one',('',2):'y2',('',4):'y4',('',6):'y6',('c',3):'cy3',('c',5):'cy5'}
 if central.p:raise ArithmeticError('unexpected d component in chaos calibration')
 for prefix,pol in [('',even),('c',odd)]:
  for key,value in pol.p.items():
   if key[0] or key[1] or (prefix,key[2]) not in names:raise ArithmeticError('unexpected calibration moment')
   name=names[prefix,key[2]];info['terms'][name]=info['terms'].get(name,P())+P({(0,0,0,key[3]):value})
 _,bd,_=combined(cert,0);degree=10;vals=C.unib(bd,R,degree)
 for name,pol in info['terms'].items():
  lo,hi=info['moments'][name];vals=[x+max(z*lo,z*hi) for x,z in zip(vals,C.unib(pol,R,degree))]
 return {'pass':max(vals)<0,'upper_gap':str(max(vals)),'method':'combined cubic/quintic source-energy upper anchor'}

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
 z=verify(cert);print(json.dumps(z,indent=2))
 if not z['pass']:raise SystemExit('FAIL: advanced section certificate')
 print('PASS: supplied advanced source box, not global coverage.')

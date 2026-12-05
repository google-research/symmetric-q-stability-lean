# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""sharpened-khintchine-v1: exact parameter exclusions, not Q8 certificates.
Standard library only. All acceptance decisions use integer/rational arithmetic.
"""
if not __debug__: raise SystemExit('REFUSED: optimized Python')
from fractions import Fraction as Q
from math import isqrt, comb
from pathlib import Path
import argparse,json,hashlib,time
VERSION='sharpened-khintchine-v1'
KAPPA=Q(399,500)
def need(ok,message):
    if not ok: raise ArithmeticError(message)
def rational(x):
    if not isinstance(x,(str,int,Q)): raise ValueError('exact rational input required')
    return Q(x)
def interval(x):
    need(len(x)==2,'interval length')
    a,b=map(rational,x); need(0<=a<=b,'invalid nonnegative interval')
    return a,b
def constants(kappa=KAPPA):
    # Machin: tan(4 atan(1/5))=120/119; the difference has tangent 1.
    t=Q(1,5);t2=2*t/(1-t*t);t4=2*t2/(1-t2*t2)
    need(t4==Q(120,119) and (t4-Q(1,239))/(1+t4/Q(239))==1,'Machin identity')
    pi_lo=16*(t-t**3/3+t**5/5-t**7/7)-Q(4,239)
    need(kappa>0 and kappa*kappa*pi_lo>2,'false normal constant')
    need(Q(22,7)**2<48,'sinc comparison')
    return {'pi_lower':str(pi_lo),'kappa':str(kappa)}
def sqrtlo(x,scale=10**12):
    x=rational(x);need(x>=0 and scale>0,'square root inputs')
    y=Q(isqrt(x.numerator*scale*scale//x.denominator),scale)
    need(y*y<=x<(y+Q(1,scale))**2,'square root enclosure')
    return y
def exclusion(B,V,kappa=KAPPA):
    bl,bh=interval(B);vl,vh=interval(V);w=bl*bl+vl
    if w<=bh*bh:return None
    s=sqrtlo(w);den=sqrtlo(w*(w-bh*bh))
    if den==0:return None
    gap=s-kappa*(1+bh*bh/den)
    return gap if gap>0 else None

def leaves(obj):
    if isinstance(obj,list):
        for i,b in enumerate(obj):
            for ax in ['R','B','V']: interval(b[ax])
            yield str(i),b
        return
    need(isinstance(obj,dict) and 'tree' in obj,'expected box list or tree')
    def walk(n,path,expected=None):
        box={ax:interval(n[ax]) for ax in ['R','B','V']}
        if expected is not None:need(box==expected,'node mismatch')
        if n.get('status')!='split':yield path,n;return
        ax=n['axis'];need(ax in box and len(n['children'])==2,'binary split')
        ch=n['children'];cb=[{a:interval(c[a]) for a in box} for c in ch]
        need(all(cb[0][a]==box[a]==cb[1][a] for a in box if a!=ax),'nonsplit axis changed')
        need(cb[0][ax][0]==box[ax][0] and cb[0][ax][1]==cb[1][ax][0] and cb[1][ax][1]==box[ax][1] and cb[0][ax][0]<cb[0][ax][1]<cb[1][ax][1],'split gap')
        yield from walk(ch[0],path+'0',cb[0]);yield from walk(ch[1],path+'1',cb[1])
    yield from walk(obj['tree'],'root')

def _reject_json_float(s):
    raise ArithmeticError(f'Raw JSON float rejected in island_exclusion: {s!r}')

def classify(src,kappa=KAPPA):
    c=constants(kappa);raw=Path(src).read_bytes();boxes=list(leaves(json.loads(raw,parse_float=_reject_json_float)))
    excluded=[];remaining=[]
    for i,b in boxes:
        g=exclusion(b['B'],b['V'],kappa)
        if g is None:remaining.append(i)
        else:excluded.append({'id':i,'gap_lower':str(g)})
    return {'version':VERSION,'scope':'parameter emptiness only; no global stability claim',
        'sha256':hashlib.sha256(raw).hexdigest(),'constants':c,'total':len(boxes),
        'excluded':excluded,'remaining':remaining,
        'minimum_gap_lower':str(min(Q(x['gap_lower']) for x in excluded)) if excluded else None}
def controls():
    constants()
    need(exclusion(['1','1'],['0','0']) is None,'dictator falsely excluded')
    need(exclusion(['0','0'],['0','0']) is None,'parity falsely excluded')
    for n in [3,5,7,9,11,13,15,31,101,501,1001]:
        b=Q(comb(n-1,(n-1)//2),2**(n-1));v=(n-1)*b*b
        need(exclusion([b,b],[v,v]) is None,'majority falsely excluded')
    try: constants(Q(79,100))
    except ArithmeticError: pass
    else: raise ArithmeticError('falsified constant accepted')
    need(exclusion(['3/20','3/20'],['2/3','2/3']) is not None,'empty positive control')
    for x in [Q(0),Q(1,7),Q(1),Q(200,3)]:sqrtlo(x)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('source');ap.add_argument('--out');ap.add_argument('--verify-receipt');ap.add_argument('--require-all',action='store_true')
    ap.add_argument('--kappa',default=str(KAPPA),help='negative-control hook; every value is checked')
    args=ap.parse_args();controls();start=time.perf_counter();result=classify(args.source,Q(args.kappa))
    if args.verify_receipt:need(json.loads(Path(args.verify_receipt).read_text(),parse_float=_reject_json_float)==result,'receipt changed or false')
    if args.require_all:need(not result['remaining'],'some boxes remain')
    if args.out:Path(args.out).write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'version':VERSION,'total':result['total'],'excluded':len(result['excluded']),
        'remaining':len(result['remaining']),'minimum_gap_lower':result['minimum_gap_lower'],
        'seconds_timing_only':time.perf_counter()-start},indent=2))
if __name__=='__main__':main()

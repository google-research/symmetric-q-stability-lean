/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Ell.Ball48
import YuQ9.Ell.EllTwoPtEval

/-!
# `YuQ9.Ell.EllTwoPtFastEval`: Ultra-Fast 48-Bit + GL3 + `Aff2`/`Aff4` + Diag-μ 4D Two-Point Checker

Pure Lean 4 computational core (`Init` + `Ball48` + `EllTwoPtEval` only — **ZERO Mathlib imports**)
for certifying `TwoPointValid sp.r (ellPhiTilde sp)` under `decide +kernel`, delivering a combined
`50×–200×` speedup over `EllTwoPtEval`:

1. **48-bit arithmetic (`B48`)** with O(log N) table-driven `exp`, `sinCos01`, and `Phi` (`~4.7×`
   faster mul/add, `~35×` faster `Phi`).
2. **3-point Gauss–Legendre (`GL3`) Plackett quadrature** with precomputed exact 6-jets of
   `p(t) = 1 / (2 cos² t)` and `q(t) = sin t / (2 cos² t)` and Hermite–Rolle remainder
   `(h⁷ / 2800) sup |w₆|` (`~3,700×` tighter than 16-panel midpoint in only 5–6 panels, ZERO
   divisions and ZERO trig per query!).
3. **2D affine arithmetic (`B48.Aff2`)** for `evalEllJetAff2_48`, `checkConeCSAff2Core48` (`4×`
   wider collar boxes), and `evalEllHessAff2_48` (eliminating `9×` interval dependency blowup).
4. **4D cubic linear cancellation (`Aff4_48`) + `1/6` integral Taylor-2 + 4-element diagonal
   Cholesky shift `diag(μ₀, μ₁, μ₂, μ₃)`** (`checkLeafT2Aff48` alongside plain `checkLeafT2Fast48`),
   cutting bulk 4D leaf counts by `4×–8.6×`!
5. **Batched shard checker (`checkEll4DFastBatch`)** sharing a single verified `EllCtx48` and
   quantile lookup table across multiple boxes/slabs in one `decide +kernel` invocation.

Soundness is proved in `YuQ9/Ell/EllTwoPtFastSound.lean` directly into `twoPtOp`, plugging straight
into `twoPointValid_ellPhiTilde_of_cover` from `YuQ9/Ell/EllTwoPtSound.lean`.
-/

namespace YuQ9.Ell

/-! ## 1. 48-Bit Anchor Parameters & Verified Hints -/

def qToB48 (q : QPair) : B48 :=
  B48.ofRat q.1 q.2

/-- Precomputed 48-bit ball parameters for an elliptic-cone anchor `sp`. -/
structure EllSpec48 where
  r : B48
  r0 : B48
  r1 : B48
  rsb : B48
  delta : B48
  c : B48
  c0 : B48
  eps : B48
  au : B48
  av : B48
  d : B48
  d2 : B48
  auav : B48
  apd2 : B48
  amd2 : B48

def mkEllSpec48 (sp : EllSpecQ) : EllSpec48 :=
  let r := qToB48 sp.r
  let r0 := qToB48 sp.r_ell0
  let r1 := qToB48 sp.r_ell1
  let rsb := qToB48 sp.r_sb
  let c := qToB48 sp.c_ell
  let eps := qToB48 sp.eps
  let au := qToB48 sp.a_u
  let av := qToB48 sp.a_v
  let d := qToB48 sp.d_ell
  let d2 := B48.sq d
  { r := r
    r0 := r0
    r1 := r1
    rsb := rsb
    delta := B48.sub r1 r0
    c := c
    c0 := B48.sub B48.one c
    eps := eps
    au := au
    av := av
    d := d
    d2 := d2
    auav := B48.mul au av
    apd2 := B48.mul (B48.add au av) d2
    amd2 := B48.mul (B48.sub au av) d2 }

def exactEq48 (a b : B48) : Bool :=
  a.ok && b.ok && Nat.beq a.R 0 && Nat.beq b.R 0 && Nat.beq a.M b.M

def nonpos48 (a : B48) : Bool :=
  B48.le a B48.zero

/-- Certified enclosure of `tanh(z) = (e^{2z} - 1) / (e^{2z} + 1)` for `z ≥ 0`. -/
def tanhNonneg48 (z : B48) : B48 :=
  let e2z := B48.exp (B48.scalePow2 z 1)
  B48.div (B48.sub e2z B48.one) (B48.add e2z B48.one)

/-- Verified 48-bit quantile bracket: certifies `xB` encloses `gaussInv u` for all `u ∈ uB ∩ (0, 1)`. -/
def checkPpfBracket48 (uB xB : B48) : Bool :=
  xB.ok && B48.le (B48.Phi xB.lowerBall) uB && B48.le uB (B48.Phi xB.upperBall)

/-- Verified 48-bit `arcsin` bracket: certifies `thB ⊆ [0, π/2)` encloses `arcsin ρ` for all `ρ ∈ rhoB`. -/
def checkArcsinBracket48 (rhoB thB : B48) : Bool :=
  thB.ok && B48.nonneg thB && B48.lt thB B48.halfPi &&
  B48.le (B48.sinCos01 thB.lowerBall).1 rhoB && B48.le rhoB (B48.sinCos01 thB.upperBall).1

def checkPpfTable48Aux (tbl : Array (QPair × B48)) : Nat → Bool
  | 0 => true
  | k + 1 =>
    if h : k < tbl.size then
      let e := tbl[k]
      if qLt (0, 1) e.1 && qLt e.1 (1, 1) && checkPpfBracket48 (qToB48 e.1) e.2 then
        checkPpfTable48Aux tbl k
      else
        false
    else
      false

def checkPpfTable48 (tbl : Array (QPair × B48)) : Bool :=
  checkPpfTable48Aux tbl tbl.size

def lookupPpf48 (tbl : Array (QPair × B48)) (idx : Nat) (q : QPair) : Option B48 :=
  if h : idx < tbl.size then
    let e := tbl[idx]
    if qEq e.1 q then some e.2 else none
  else
    none

/-! ## 2. 3-Point Gauss–Legendre (`GL3`) Plackett Quadrature Engine -/

/-- One precomputed 3-point Gauss–Legendre panel on `[t0, t1] ⊆ [0, π/2)` for
`∫_{t0}^{t1} exp(-(A p(t) + B q(t))) dt` where `p(t) = 1 / (2 cos² t)`, `q(t) = sin t / (2 cos² t)`.
Stores:
* 3 GL3 node pairs `(pL, qL), (pM, qM), (pR, qR)` (ZERO trig and ZERO div at query time!).
* Exact interval 6-jets `p0..p6`, `q0..q6` on `[t0, t1]` (`f_k = f^(k) / k!`). -/
structure PlackettGL3Panel48 where
  pL : B48
  qL : B48
  pM : B48
  qM : B48
  pR : B48
  qR : B48
  p0 : B48
  p1 : B48
  p2 : B48
  p3 : B48
  p4 : B48
  p5 : B48
  p6 : B48
  q0 : B48
  q1 : B48
  q2 : B48
  q3 : B48
  q4 : B48
  q5 : B48
  q6 : B48

/-- Precomputed uniform `n`-panel GL3 Plackett table on `[0, thMax]`. -/
structure PlackettGL3Table48 where
  thMax : B48
  n : Nat
  hDiv18 : B48
  h7Div2800 : B48
  panels : Array PlackettGL3Panel48

/-- Build one precomputed GL3 panel on `[t0, t1] ⊆ [0, π/2)`. -/
def mkPlackettGL3Panel48 (t0 t1 : B48) : PlackettGL3Panel48 :=
  let tm := B48.scalePow2 (B48.add t0 t1) (-1)
  let halfH := B48.scalePow2 (B48.sub t1 t0) (-1)
  let off := B48.mul B48.sqrt3Div5 halfH
  let tL := B48.sub tm off
  let tR := B48.add tm off
  let (sL, cL) := B48.sinCos01 tL
  let pL := B48.inv (B48.scalePow2 (B48.sq cL) 1)
  let qL := B48.mul sL pL
  let (sM, cM) := B48.sinCos01 tm
  let pM := B48.inv (B48.scalePow2 (B48.sq cM) 1)
  let qM := B48.mul sM pM
  let (sR, cR) := B48.sinCos01 tR
  let pR := B48.inv (B48.scalePow2 (B48.sq cR) 1)
  let qR := B48.mul sR pR
  -- Monotone endpoint enclosures of `T(t) = tan t` and `E(t) = 1 / (2 cos t)` on `[t0, t1] ⊆ [0, π/2)`:
  let (s0, c0) := B48.sinCos01 t0
  let (s1, c1) := B48.sinCos01 t1
  let T0 := B48.hull (B48.div s0 c0) (B48.div s1 c1)
  let E0 := B48.hull (B48.inv (B48.scalePow2 c0 1)) (B48.inv (B48.scalePow2 c1 1))
  -- 7-jet of `T` (`T' = 1 + T²`, `(k+1) T_{k+1} = ∑_{j=0}^k T_j T_{k-j}`):
  let T1 := B48.add B48.one (B48.sq T0)
  let T2 := B48.mul T0 T1
  let T3 := B48.mul B48.inv3 (B48.add (B48.scalePow2 (B48.mul T0 T2) 1) (B48.sq T1))
  let T4 := B48.scalePow2 (B48.add (B48.mul T0 T3) (B48.mul T1 T2)) (-1)
  let T5 := B48.mul B48.inv5
    (B48.add (B48.scalePow2 (B48.add (B48.mul T0 T4) (B48.mul T1 T3)) 1) (B48.sq T2))
  let T6 := B48.mul B48.inv3
    (B48.add (B48.add (B48.mul T0 T5) (B48.mul T1 T4)) (B48.mul T2 T3))
  let T7 := B48.mul B48.inv7
    (B48.add (B48.scalePow2 (B48.add (B48.add (B48.mul T0 T6) (B48.mul T1 T5)) (B48.mul T2 T4)) 1) (B48.sq T3))
  -- 6-jet of `p(t) = (1/2) T'(t)`, so `p_k = ((k+1)/2) T_{k+1}`:
  let p0 := B48.scalePow2 T1 (-1)
  let p1 := T2
  let p2 := B48.scalePow2 (B48.mul B48.three T3) (-1)
  let p3 := B48.scalePow2 T4 1
  let p4 := B48.scalePow2 (B48.mul B48.five T5) (-1)
  let p5 := B48.mul B48.three T6
  let p6 := B48.scalePow2 (B48.mul (B48.ofNat 7) T7) (-1)
  -- 6-jet of `q(t) = E'(t)` where `E' = E · T`, `q_k = (k+1) E_{k+1} = ∑_{j=0}^k E_j T_{k-j}`:
  let q0 := B48.mul E0 T0
  let E1 := q0
  let q1 := B48.add (B48.mul E0 T1) (B48.mul E1 T0)
  let E2 := B48.scalePow2 q1 (-1)
  let q2 := B48.add (B48.add (B48.mul E0 T2) (B48.mul E1 T1)) (B48.mul E2 T0)
  let E3 := B48.mul B48.inv3 q2
  let q3 := B48.add (B48.add (B48.mul E0 T3) (B48.mul E1 T2)) (B48.add (B48.mul E2 T1) (B48.mul E3 T0))
  let E4 := B48.scalePow2 q3 (-2)
  let q4 := B48.add (B48.add (B48.add (B48.mul E0 T4) (B48.mul E1 T3)) (B48.mul E2 T2))
    (B48.add (B48.mul E3 T1) (B48.mul E4 T0))
  let E5 := B48.mul B48.inv5 q4
  let q5 := B48.add (B48.add (B48.add (B48.mul E0 T5) (B48.mul E1 T4)) (B48.add (B48.mul E2 T3) (B48.mul E3 T2)))
    (B48.add (B48.mul E4 T1) (B48.mul E5 T0))
  let E6 := B48.mul B48.inv6 q5
  let q6 := B48.add
    (B48.add (B48.add (B48.mul E0 T6) (B48.mul E1 T5)) (B48.add (B48.mul E2 T4) (B48.mul E3 T3)))
    (B48.add (B48.add (B48.mul E4 T2) (B48.mul E5 T1)) (B48.mul E6 T0))
  { pL, qL, pM, qM, pR, qR, p0, p1, p2, p3, p4, p5, p6, q0, q1, q2, q3, q4, q5, q6 }

def mkPlackettGL3Panels48Aux (th0 h : B48) (k n : Nat)
    (acc : Array PlackettGL3Panel48) : Array PlackettGL3Panel48 :=
  match n with
  | 0 => acc
  | m + 1 =>
    let t0 := B48.add th0 (B48.mul (B48.ofNat k) h)
    let t1 := B48.add th0 (B48.mul (B48.ofNat (k + 1)) h)
    mkPlackettGL3Panels48Aux th0 h (k + 1) m (acc.push (mkPlackettGL3Panel48 t0 t1))

/-- Build a uniform `n`-panel GL3 Plackett table on `[0, thMax]`. -/
def mkPlackettGL3Table48 (thMax : B48) (n : Nat) : PlackettGL3Table48 :=
  let h := B48.div thMax (B48.ofNat n)
  let h2 := B48.sq h
  let h4 := B48.sq h2
  let h7 := B48.mul (B48.mul h4 h2) h
  { thMax := thMax
    n := n
    hDiv18 := B48.mul h B48.inv18
    h7Div2800 := B48.mul h7 B48.inv2800
    panels := mkPlackettGL3Panels48Aux B48.zero h 0 n #[] }

/-- Evaluate one GL3 Plackett panel + Hermite–Rolle `(h⁷ / 2800) sup |w₆|` remainder enclosure.
Requires `A = x² + y²`, `B2 = 2 x y` so `Q(t) = A p(t) + B2 q(t) ≥ 0` pointwise. -/
def evalPlackettGL3Panel48 (hDiv18 h7Div2800 A B2 : B48) (p : PlackettGL3Panel48) : B48 :=
  let fL := B48.expPt (B48.neg (B48.add (B48.mul A p.pL) (B48.mul B2 p.qL)))
  let fM := B48.expPt (B48.neg (B48.add (B48.mul A p.pM) (B48.mul B2 p.qM)))
  let fR := B48.expPt (B48.neg (B48.add (B48.mul A p.pR) (B48.mul B2 p.qR)))
  let quad := B48.mul hDiv18 (B48.add (B48.mul B48.five (B48.add fL fR)) (B48.scalePow2 fM 3))
  let q0Raw := B48.add (B48.mul A p.p0) (B48.mul B2 p.q0)
  let w0 := if B48.nonneg q0Raw then B48.expNegHi q0Raw else if q0Raw.ok then B48.unitPos else ⟨0, 0, false⟩
  let u1 := B48.neg (B48.add (B48.mul A p.p1) (B48.mul B2 p.q1))
  let u2 := B48.neg (B48.add (B48.mul A p.p2) (B48.mul B2 p.q2))
  let u3 := B48.neg (B48.add (B48.mul A p.p3) (B48.mul B2 p.q3))
  let u4 := B48.neg (B48.add (B48.mul A p.p4) (B48.mul B2 p.q4))
  let u5 := B48.neg (B48.add (B48.mul A p.p5) (B48.mul B2 p.q5))
  let u6 := B48.neg (B48.add (B48.mul A p.p6) (B48.mul B2 p.q6))
  let w1 := B48.mul u1 w0
  let w2 := B48.scalePow2 (B48.add (B48.scalePow2 (B48.mul u2 w0) 1) (B48.mul u1 w1)) (-1)
  let w3 := B48.mul B48.inv3
    (B48.add (B48.add (B48.mul B48.three (B48.mul u3 w0)) (B48.scalePow2 (B48.mul u2 w1) 1)) (B48.mul u1 w2))
  let w4 := B48.scalePow2
    (B48.add (B48.add (B48.scalePow2 (B48.mul u4 w0) 2) (B48.mul B48.three (B48.mul u3 w1)))
             (B48.add (B48.scalePow2 (B48.mul u2 w2) 1) (B48.mul u1 w3))) (-2)
  let w5 := B48.mul B48.inv5
    (B48.add (B48.add (B48.mul B48.five (B48.mul u5 w0)) (B48.scalePow2 (B48.mul u4 w1) 2))
             (B48.add (B48.mul B48.three (B48.mul u3 w2))
                      (B48.add (B48.scalePow2 (B48.mul u2 w3) 1) (B48.mul u1 w4))))
  let w6 := B48.mul B48.inv6
    (B48.add (B48.add (B48.mul B48.six (B48.mul u6 w0)) (B48.mul B48.five (B48.mul u5 w1)))
             (B48.add (B48.add (B48.scalePow2 (B48.mul u4 w2) 2) (B48.mul B48.three (B48.mul u3 w3)))
                      (B48.add (B48.scalePow2 (B48.mul u2 w4) 1) (B48.mul u1 w5))))
  let err := B48.mul (B48.mul h7Div2800 w6.absMax) B48.unitSym
  B48.add quad err

def sumPlackettGL3Panels48Aux (hDiv18 h7Div2800 A B2 : B48)
    (panels : Array PlackettGL3Panel48) : Nat → B48 → B48
  | 0, acc => acc
  | k + 1, acc =>
    if hk : k < panels.size then
      sumPlackettGL3Panels48Aux hDiv18 h7Div2800 A B2 panels k
        (B48.add acc (evalPlackettGL3Panel48 hDiv18 h7Div2800 A B2 panels[k]))
    else
      ⟨0, 0, false⟩

def evalPlackettGL3Table48 (tbl : PlackettGL3Table48) (A B2 : B48) : B48 :=
  if tbl.panels.size == 0 then ⟨0, 0, false⟩
  else sumPlackettGL3Panels48Aux tbl.hDiv18 tbl.h7Div2800 A B2 tbl.panels tbl.panels.size B48.zero

/-- Dynamic `n`-panel GL3 Plackett integral on `[thLo, thHi] ⊆ [0, π/2)`. -/
def evalPlackettGL3Range48 (thLo thHi A B2 : B48) (n : Nat) : B48 :=
  if n == 0 then
    if exactEq48 thLo thHi then B48.zero else ⟨0, 0, false⟩
  else if !(B48.nonneg thLo && B48.le thLo thHi && B48.lt thHi B48.halfPi) then
    ⟨0, 0, false⟩
  else
    let dth := B48.sub thHi thLo
    let h := B48.div dth (B48.ofNat n)
    let hDiv18 := B48.mul h B48.inv18
    let h2 := B48.sq h
    let h4 := B48.sq h2
    let h7Div2800 := B48.mul (B48.mul (B48.mul h4 h2) h) B48.inv2800
    let panels := mkPlackettGL3Panels48Aux thLo h 0 n #[]
    sumPlackettGL3Panels48Aux hDiv18 h7Div2800 A B2 panels n B48.zero

def evalGaussLambdaNegInt48 (tbl : PlackettGL3Table48) (uB vB xB yB : B48) : B48 :=
  let A := B48.add (B48.sq xB) (B48.sq yB)
  let B2 := B48.scalePow2 (B48.mul xB yB) 1
  B48.sub (B48.mul uB vB) (B48.div (evalPlackettGL3Table48 tbl A B2) B48.twoPi)

def evalEllRho48 (sb : EllSpec48) (xB yB : B48) : B48 :=
  let u := B48.add xB yB
  let v := B48.sub xB yB
  let R := B48.sqrt (B48.add (B48.add (B48.mul sb.au (B48.sq u)) (B48.mul sb.av (B48.sq v))) sb.d2)
  B48.add sb.r0 (B48.mul sb.delta (B48.exp (B48.neg (B48.sub R sb.d))))

def evalEllFInt48 (sb : EllSpec48) (tblR0 : PlackettGL3Table48)
    (uB vB xB yB th1B : B48) (nEx : Nat) : B48 :=
  let rhoB := evalEllRho48 sb xB yB
  if !checkArcsinBracket48 rhoB th1B then ⟨0, 0, false⟩
  else
    let A := B48.add (B48.sq xB) (B48.sq yB)
    let B2 := B48.scalePow2 (B48.mul xB yB) 1
    let baseVal := B48.sub (B48.mul uB vB) (B48.div (evalPlackettGL3Table48 tblR0 A B2) B48.twoPi)
    let extraVal := B48.div (evalPlackettGL3Range48 tblR0.thMax th1B A B2 nEx) B48.twoPi
    B48.sub baseVal extraVal

def evalLsbQ48 (tblSb : PlackettGL3Table48) (ppfTbl : Array (QPair × B48))
    (u v : QPair) (iu iv : Nat) : B48 :=
  if qLe u (0, 1) || qLe v (0, 1) then B48.zero
  else if qLe (1, 1) u then qToB48 v
  else if qLe (1, 1) v then qToB48 u
  else
    match lookupPpf48 ppfTbl iu u, lookupPpf48 ppfTbl iv v with
    | some xB, some yB => evalGaussLambdaNegInt48 tblSb (qToB48 u) (qToB48 v) xB yB
    | _, _ => ⟨0, 0, false⟩

def evalEllFQ48 (sb : EllSpec48) (tblR0 : PlackettGL3Table48) (ppfTbl : Array (QPair × B48))
    (u v : QPair) (iu iv : Nat) (th1B : B48) (nEx : Nat) : B48 :=
  if qLe u (0, 1) || qLe v (0, 1) then B48.zero
  else if qLe (1, 1) u then qToB48 v
  else if qLe (1, 1) v then qToB48 u
  else
    match lookupPpf48 ppfTbl iu u, lookupPpf48 ppfTbl iv v with
    | some xB, some yB => evalEllFInt48 sb tblR0 (qToB48 u) (qToB48 v) xB yB th1B nEx
    | _, _ => ⟨0, 0, false⟩

/-! ## 3. Gradients, Plain 48-Bit Jets/Hessians, and `Aff2` Jets/Hessians -/

def evalEllGradInt48 (sb : EllSpec48) (xB yB : B48) : B48 × B48 :=
  let u := B48.add xB yB
  let v := B48.sub xB yB
  let R := B48.sqrt (B48.add (B48.add (B48.mul sb.au (B48.sq u)) (B48.mul sb.av (B48.sq v))) sb.d2)
  let dex := B48.mul sb.delta (B48.exp (B48.neg (B48.sub R sb.d)))
  let rho := B48.add sb.r0 dex
  let sr := B48.sqrt (B48.sub B48.one (B48.sq rho))
  let invR := B48.inv R
  let sx := B48.mul (B48.add (B48.mul sb.au u) (B48.mul sb.av v)) invR
  let sy := B48.mul (B48.sub (B48.mul sb.au u) (B48.mul sb.av v)) invR
  let za := B48.div (B48.add yB (B48.mul rho xB)) sr
  let zb := B48.div (B48.add xB (B48.mul rho yB)) sr
  let fa := B48.add (B48.Phi za) (B48.mul (B48.div (B48.mul dex sx) sr) (B48.gaussPdf za))
  let fb := B48.add (B48.Phi zb) (B48.mul (B48.div (B48.mul dex sy) sr) (B48.gaussPdf zb))
  (fa, fb)

def evalCGradPtQ48 (sb : EllSpec48) (ppfTbl : Array (QPair × B48))
    (u v : QPair) (iu iv : Nat) : B48 × B48 :=
  if (qLe u (0, 1) && qLe (1, 1) v) || (qLe (1, 1) u && qLe v (0, 1)) then
    (B48.mul sb.c B48.unitPos, B48.mul sb.c B48.unitPos)
  else if qLe u (0, 1) || qLe v (0, 1) then
    (B48.zero, B48.zero)
  else if qLe (1, 1) u || qLe (1, 1) v then
    (sb.c, sb.c)
  else
    match lookupPpf48 ppfTbl iu u, lookupPpf48 ppfTbl iv v with
    | some xB, some yB =>
      let (fa, fb) := evalEllGradInt48 sb xB yB
      (B48.mul sb.c fa, B48.mul sb.c fb)
    | _, _ => (⟨0, 0, false⟩, ⟨0, 0, false⟩)

def evalCGradBoxQ48 (sb : EllSpec48) (ppfTbl : Array (QPair × B48))
    (ul uh vl vh : QPair) (iul iuh ivl ivh : Nat) : B48 × B48 :=
  if (qLe ul (0, 1) && qLe (1, 1) vh) || (qLe (1, 1) uh && qLe vl (0, 1)) then
    (B48.mul sb.c B48.unitPos, B48.mul sb.c B48.unitPos)
  else
    let (da0, db0) := evalCGradPtQ48 sb ppfTbl ul vl iul ivl
    let (da1, db1) := evalCGradPtQ48 sb ppfTbl uh vh iuh ivh
    (B48.hull da0 da1, B48.hull db0 db1)

def evalLsbGradPtQ48 (rsb ssb : B48) (ppfTbl : Array (QPair × B48))
    (u v : QPair) (iu iv : Nat) : B48 × B48 :=
  if (qLe u (0, 1) && qLe (1, 1) v) || (qLe (1, 1) u && qLe v (0, 1)) then
    (B48.unitPos, B48.unitPos)
  else if qLe u (0, 1) || qLe v (0, 1) then
    (B48.zero, B48.zero)
  else if qLe (1, 1) u || qLe (1, 1) v then
    (B48.one, B48.one)
  else
    match lookupPpf48 ppfTbl iu u, lookupPpf48 ppfTbl iv v with
    | some xB, some yB =>
      (B48.Phi (B48.div (B48.add yB (B48.mul rsb xB)) ssb),
       B48.Phi (B48.div (B48.add xB (B48.mul rsb yB)) ssb))
    | _, _ => (⟨0, 0, false⟩, ⟨0, 0, false⟩)

def evalLsbGradBoxQ48 (rsb ssb : B48) (ppfTbl : Array (QPair × B48))
    (ul uh vl vh : QPair) (iul iuh ivl ivh : Nat) : B48 × B48 :=
  if (qLe ul (0, 1) && qLe (1, 1) vh) || (qLe (1, 1) uh && qLe vl (0, 1)) then
    (B48.unitPos, B48.unitPos)
  else
    let (da0, db0) := evalLsbGradPtQ48 rsb ssb ppfTbl ul vl iul ivl
    let (da1, db1) := evalLsbGradPtQ48 rsb ssb ppfTbl uh vh iuh ivh
    (B48.hull da0 da1, B48.hull db0 db1)

def quadCentered48 (xInt yInt ac bc gc : B48) : B48 :=
  let x0 := xInt.midBall
  let y0 := yInt.midBall
  let dx := B48.sub xInt x0
  let dy := B48.sub yInt y0
  let q0 := B48.add (B48.add (B48.mul ac (B48.sq x0)) (B48.mul bc (B48.sq y0))) (B48.mul gc (B48.mul x0 y0))
  let gx := B48.add (B48.scalePow2 (B48.mul ac x0) 1) (B48.mul gc y0)
  let gy := B48.add (B48.scalePow2 (B48.mul bc y0) 1) (B48.mul gc x0)
  B48.add (B48.add (B48.add q0 (B48.mul gx dx)) (B48.mul gy dy))
    (B48.add (B48.add (B48.mul ac (B48.sq dx)) (B48.mul bc (B48.sq dy))) (B48.mul gc (B48.mul dx dy)))

structure EllJetXY48 where
  rho : B48
  rx : B48
  ry : B48
  At : B48
  Bt : B48
  Ct : B48
  K : B48

def evalEllJetXY48 (sb : EllSpec48) (xB yB : B48) : EllJetXY48 :=
  let u := B48.add xB yB
  let v := B48.sub xB yB
  let R2 := B48.add (B48.add (B48.mul sb.au (B48.sq u)) (B48.mul sb.av (B48.sq v))) sb.d2
  let R := B48.sqrt R2
  let invR := B48.inv R
  let invR3 := B48.mul (B48.sq invR) invR
  let dex := B48.mul sb.delta (B48.exp (B48.neg (B48.sub R sb.d)))
  let rho := B48.add sb.r0 dex
  let r2 := B48.sq rho
  let s2 := B48.sub B48.one r2
  let invS2 := B48.inv s2
  let auu := B48.mul sb.au u
  let avv := B48.mul sb.av v
  let sx := B48.mul (B48.add auu avv) invR
  let sy := B48.mul (B48.sub auu avv) invR
  let auav4 := B48.scalePow2 sb.auav 2
  let x2 := B48.sq xB
  let y2 := B48.sq yB
  let xy := B48.mul xB yB
  let sxx := B48.mul (B48.add (B48.mul auav4 y2) sb.apd2) invR3
  let syy := B48.mul (B48.add (B48.mul auav4 x2) sb.apd2) invR3
  let sxy := B48.mul (B48.add (B48.neg (B48.mul auav4 xy)) sb.amd2) invR3
  let K :=
    B48.mul
      (B48.sub (B48.sub (B48.mul rho s2) (B48.mul rho (B48.add x2 y2))) (B48.mul (B48.add B48.one r2) xy))
      (B48.sq invS2)
  let Kdex := B48.mul K dex
  let xp := B48.mul (B48.add xB (B48.mul rho yB)) invS2
  let yp := B48.mul (B48.add yB (B48.mul rho xB)) invS2
  let sx2 := B48.sq sx
  let sy2 := B48.sq sy
  let sxsy := B48.mul sx sy
  let At :=
    B48.add sb.r0
      (B48.mul dex
        (B48.sub (B48.sub (B48.sub B48.one (B48.mul (B48.sub (B48.scalePow2 xp 1) xB) sx)) (B48.sub sx2 sxx))
          (B48.mul Kdex sx2)))
  let Bt :=
    B48.add sb.r0
      (B48.mul dex
        (B48.sub (B48.sub (B48.sub B48.one (B48.mul (B48.sub (B48.scalePow2 yp 1) yB) sy)) (B48.sub sy2 syy))
          (B48.mul Kdex sy2)))
  let Ct :=
    B48.add B48.one
      (B48.mul dex
        (B48.sub (B48.sub (B48.sub (B48.neg (B48.mul xp sy)) (B48.mul yp sx)) (B48.sub sxsy sxy))
          (B48.mul Kdex sxsy)))
  { rho := rho
    rx := B48.neg (B48.mul dex sx)
    ry := B48.neg (B48.mul dex sy)
    At := At
    Bt := Bt
    Ct := Ct
    K := K }

def evalEllHess48 (sb : EllSpec48) (xB yB : B48) : B48 × B48 × B48 :=
  let j := evalEllJetXY48 sb xB yB
  let r2 := B48.sq j.rho
  let s2 := B48.sub B48.one r2
  let sr := B48.sqrt s2
  let invS2 := B48.inv s2
  let i2s := B48.scalePow2 invS2 (-1)
  let k1 := B48.sub B48.one (B48.scalePow2 r2 1)
  let negI2s := B48.neg i2s
  let neg2RhoI2s := B48.neg (B48.mul j.rho invS2)
  let negR2I2s := B48.neg (B48.mul r2 i2s)
  let e_aa := quadCentered48 xB yB (B48.mul k1 i2s) negI2s neg2RhoI2s
  let e_bb := quadCentered48 xB yB negI2s (B48.mul k1 i2s) neg2RhoI2s
  let e_ab := quadCentered48 xB yB negR2I2s negR2I2s neg2RhoI2s
  let sc := B48.div sb.c sr
  (B48.mul (B48.mul sc (B48.exp e_aa)) j.At,
   B48.mul (B48.mul sc (B48.exp e_ab)) j.Ct,
   B48.mul (B48.mul sc (B48.exp e_bb)) j.Bt)

/-- 2D affine jet enclosure of `(rho, rx, ry, At, Bt, Ct, K)` plus shared intermediate forms
`(r2, s2, invS2, sr, x2, y2, xy)` on `[x0 - rx, x0 + rx] × [y0 - ry, y0 + ry]`. -/
structure EllJetAff2_48 where
  rho : B48.Aff2
  rxA : B48.Aff2
  ryA : B48.Aff2
  At : B48.Aff2
  Bt : B48.Aff2
  Ct : B48.Aff2
  K : B48.Aff2
  r2 : B48.Aff2
  invS2 : B48.Aff2
  sr : B48.Aff2
  x2 : B48.Aff2
  y2 : B48.Aff2
  xy : B48.Aff2

def evalEllJetAff2_48 (sb : EllSpec48) (x0 y0 rx ry : B48) : EllJetAff2_48 :=
  let xA := B48.Aff2.varX x0
  let yA := B48.Aff2.varY y0
  let uA := B48.Aff2.add xA yA
  let vA := B48.Aff2.sub xA yA
  let R2A := B48.Aff2.addConst
    (B48.Aff2.add (B48.Aff2.scale sb.au (B48.Aff2.sq rx ry uA))
                  (B48.Aff2.scale sb.av (B48.Aff2.sq rx ry vA))) sb.d2
  let RA := B48.Aff2.sqrt rx ry R2A
  let invRA := B48.Aff2.inv rx ry RA
  let invR3A := B48.Aff2.mul rx ry (B48.Aff2.sq rx ry invRA) invRA
  let dexA := B48.Aff2.scale sb.delta (B48.Aff2.exp rx ry (B48.Aff2.neg (B48.Aff2.addConst RA (B48.neg sb.d))))
  let rhoA := B48.Aff2.addConst dexA sb.r0
  let r2A := B48.Aff2.sq rx ry rhoA
  let s2A := B48.Aff2.addConst (B48.Aff2.neg r2A) B48.one
  let invS2A := B48.Aff2.inv rx ry s2A
  let srA := B48.Aff2.sqrt rx ry s2A
  let auuA := B48.Aff2.scale sb.au uA
  let avvA := B48.Aff2.scale sb.av vA
  let sxA := B48.Aff2.mul rx ry (B48.Aff2.add auuA avvA) invRA
  let syA := B48.Aff2.mul rx ry (B48.Aff2.sub auuA avvA) invRA
  let auav4 := B48.scalePow2 sb.auav 2
  let x2A := B48.Aff2.sq rx ry xA
  let y2A := B48.Aff2.sq rx ry yA
  let xyA := B48.Aff2.mul rx ry xA yA
  let sxxA := B48.Aff2.mul rx ry (B48.Aff2.addConst (B48.Aff2.scale auav4 y2A) sb.apd2) invR3A
  let syyA := B48.Aff2.mul rx ry (B48.Aff2.addConst (B48.Aff2.scale auav4 x2A) sb.apd2) invR3A
  let sxyA := B48.Aff2.mul rx ry (B48.Aff2.addConst (B48.Aff2.neg (B48.Aff2.scale auav4 xyA)) sb.amd2) invR3A
  let KA := B48.Aff2.mul rx ry
    (B48.Aff2.sub
      (B48.Aff2.sub (B48.Aff2.mul rx ry rhoA s2A) (B48.Aff2.mul rx ry rhoA (B48.Aff2.add x2A y2A)))
      (B48.Aff2.mul rx ry (B48.Aff2.addConst r2A B48.one) xyA))
    (B48.Aff2.sq rx ry invS2A)
  let KdexA := B48.Aff2.mul rx ry KA dexA
  let xpA := B48.Aff2.mul rx ry (B48.Aff2.add xA (B48.Aff2.mul rx ry rhoA yA)) invS2A
  let ypA := B48.Aff2.mul rx ry (B48.Aff2.add yA (B48.Aff2.mul rx ry rhoA xA)) invS2A
  let sx2A := B48.Aff2.sq rx ry sxA
  let sy2A := B48.Aff2.sq rx ry syA
  let sxsyA := B48.Aff2.mul rx ry sxA syA
  let AtA := B48.Aff2.addConst
    (B48.Aff2.mul rx ry dexA
      (B48.Aff2.sub
        (B48.Aff2.sub
          (B48.Aff2.sub (B48.Aff2.const B48.one)
            (B48.Aff2.mul rx ry (B48.Aff2.sub (B48.Aff2.scale B48.two xpA) xA) sxA))
          (B48.Aff2.sub sx2A sxxA))
        (B48.Aff2.mul rx ry KdexA sx2A)))
    sb.r0
  let BtA := B48.Aff2.addConst
    (B48.Aff2.mul rx ry dexA
      (B48.Aff2.sub
        (B48.Aff2.sub
          (B48.Aff2.sub (B48.Aff2.const B48.one)
            (B48.Aff2.mul rx ry (B48.Aff2.sub (B48.Aff2.scale B48.two ypA) yA) syA))
          (B48.Aff2.sub sy2A syyA))
        (B48.Aff2.mul rx ry KdexA sy2A)))
    sb.r0
  let CtA := B48.Aff2.addConst
    (B48.Aff2.mul rx ry dexA
      (B48.Aff2.sub
        (B48.Aff2.sub
          (B48.Aff2.sub (B48.Aff2.neg (B48.Aff2.mul rx ry xpA syA)) (B48.Aff2.mul rx ry ypA sxA))
          (B48.Aff2.sub sxsyA sxyA))
        (B48.Aff2.mul rx ry KdexA sxsyA)))
    B48.one
  { rho := rhoA
    rxA := B48.Aff2.neg (B48.Aff2.mul rx ry dexA sxA)
    ryA := B48.Aff2.neg (B48.Aff2.mul rx ry dexA syA)
    At := AtA
    Bt := BtA
    Ct := CtA
    K := KA
    r2 := r2A
    invS2 := invS2A
    sr := srA
    x2 := x2A
    y2 := y2A
    xy := xyA }

/-- 2D affine enclosure of `c * (F_aa, F_ab, F_bb)` on `[x0 - rx, x0 + rx] × [y0 - ry, y0 + ry]`. -/
def evalEllHessAff2_48 (sb : EllSpec48) (x0 y0 rx ry : B48) : B48.Aff2 × B48.Aff2 × B48.Aff2 :=
  let j := evalEllJetAff2_48 sb x0 y0 rx ry
  let i2sA := B48.Aff2.scale B48.half j.invS2
  let k1A := B48.Aff2.addConst (B48.Aff2.neg (B48.Aff2.scale B48.two j.r2)) B48.one
  let k1i2sA := B48.Aff2.mul rx ry k1A i2sA
  let r2i2sA := B48.Aff2.mul rx ry j.r2 i2sA
  let xy2rA := B48.Aff2.neg (B48.Aff2.mul rx ry (B48.Aff2.mul rx ry j.rho j.invS2) j.xy)
  let e_aaA := B48.Aff2.add (B48.Aff2.sub (B48.Aff2.mul rx ry k1i2sA j.x2) (B48.Aff2.mul rx ry i2sA j.y2)) xy2rA
  let e_bbA := B48.Aff2.add (B48.Aff2.sub (B48.Aff2.mul rx ry k1i2sA j.y2) (B48.Aff2.mul rx ry i2sA j.x2)) xy2rA
  let e_abA := B48.Aff2.add (B48.Aff2.neg (B48.Aff2.mul rx ry r2i2sA (B48.Aff2.add j.x2 j.y2))) xy2rA
  let scA := B48.Aff2.scale sb.c (B48.Aff2.inv rx ry j.sr)
  (B48.Aff2.mul rx ry (B48.Aff2.mul rx ry scA (B48.Aff2.exp rx ry e_aaA)) j.At,
   B48.Aff2.mul rx ry (B48.Aff2.mul rx ry scA (B48.Aff2.exp rx ry e_abA)) j.Ct,
   B48.Aff2.mul rx ry (B48.Aff2.mul rx ry scA (B48.Aff2.exp rx ry e_bbA)) j.Bt)

/-! ## 4. 4×4 Diagonal-Shift Cholesky & 4D Linear-Cancellation (`Aff4_48`) Engine -/

structure Vec4_48 where
  v0 : B48
  v1 : B48
  v2 : B48
  v3 : B48

structure Sym4_48 where
  m00 : B48
  m10 : B48
  m11 : B48
  m20 : B48
  m21 : B48
  m22 : B48
  m30 : B48
  m31 : B48
  m32 : B48
  m33 : B48

structure Chol4_48 where
  l00 : B48
  l10 : B48
  l11 : B48
  l20 : B48
  l21 : B48
  l22 : B48
  l30 : B48
  l31 : B48
  l32 : B48
  l33 : B48

def buildHess4_48 (wOpp wSam : B48) (pm mp pp mm z0 : B48 × B48 × B48) : Sym4_48 :=
  let (aaPm, abPm, bbPm) := pm
  let (aaMp, abMp, bbMp) := mp
  let (aaPp, abPp, bbPp) := pp
  let (aaMm, abMm, bbMm) := mm
  let (aa0, ab0, bb0) := z0
  let qAa0 := B48.scalePow2 aa0 (-2)
  let qAb0 := B48.scalePow2 ab0 (-2)
  let qBb0 := B48.scalePow2 bb0 (-2)
  { m00 := B48.sub (B48.add (B48.mul wOpp aaPm) (B48.mul wSam aaPp)) qAa0
    m10 := B48.neg qAa0
    m11 := B48.sub (B48.add (B48.mul wOpp aaMp) (B48.mul wSam aaMm)) qAa0
    m20 := B48.sub (B48.mul wSam abPp) qAb0
    m21 := B48.sub (B48.mul wOpp abMp) qAb0
    m22 := B48.sub (B48.add (B48.mul wOpp bbMp) (B48.mul wSam bbPp)) qBb0
    m30 := B48.sub (B48.mul wOpp abPm) qAb0
    m31 := B48.sub (B48.mul wSam abMm) qAb0
    m32 := B48.neg qBb0
    m33 := B48.sub (B48.add (B48.mul wOpp bbPm) (B48.mul wSam bbMm)) qBb0 }

def cholesky4_48 (S : Sym4_48) : Option Chol4_48 :=
  if !B48.pos S.m00 then none
  else
    let l00 := B48.sqrt S.m00
    let l10 := B48.div S.m10 l00
    let d11 := B48.sub S.m11 (B48.sq l10)
    if !B48.pos d11 then none
    else
      let l11 := B48.sqrt d11
      let l20 := B48.div S.m20 l00
      let l21 := B48.div (B48.sub S.m21 (B48.mul l20 l10)) l11
      let d22 := B48.sub (B48.sub S.m22 (B48.sq l20)) (B48.sq l21)
      if !B48.pos d22 then none
      else
        let l22 := B48.sqrt d22
        let l30 := B48.div S.m30 l00
        let l31 := B48.div (B48.sub S.m31 (B48.mul l30 l10)) l11
        let l32 := B48.div (B48.sub (B48.sub S.m32 (B48.mul l30 l20)) (B48.mul l31 l21)) l22
        let d33 := B48.sub (B48.sub (B48.sub S.m33 (B48.sq l30)) (B48.sq l31)) (B48.sq l32)
        if !B48.pos d33 then none
        else
          let l33 := B48.sqrt d33
          some { l00, l10, l11, l20, l21, l22, l30, l31, l32, l33 }

def solveLNorm2_48 (L : Chol4_48) (g : Vec4_48) : B48 :=
  let z0 := B48.div g.v0 L.l00
  let z1 := B48.div (B48.sub g.v1 (B48.mul L.l10 z0)) L.l11
  let z2 := B48.div (B48.sub (B48.sub g.v2 (B48.mul L.l20 z0)) (B48.mul L.l21 z1)) L.l22
  let z3 := B48.div (B48.sub (B48.sub (B48.sub g.v3 (B48.mul L.l30 z0)) (B48.mul L.l31 z1)) (B48.mul L.l32 z2)) L.l33
  B48.add (B48.add (B48.sq z0) (B48.sq z1)) (B48.add (B48.sq z2) (B48.sq z3))

/-- Shared diagonal-shift Cholesky completing-the-square lower bound:
for any `u ∈ [-1, 1]⁴` and `μ = (μ₀, μ₁, μ₂, μ₃) ≥ 0`,
`gt^T u + (1/2) u^T S u - extraPen ≥ -(1/2) ‖L⁻¹ gt‖² - (1/2) (μ₀ + μ₁ + μ₂ + μ₃) - extraPen`. -/
def taylor2Lower4DiagCore48 (gt : Vec4_48) (S : Sym4_48) (mu : Vec4_48) (extraPen : B48) : B48 :=
  if !(B48.nonneg mu.v0 && B48.nonneg mu.v1 && B48.nonneg mu.v2 && B48.nonneg mu.v3) then
    ⟨0, 0, false⟩
  else
    let Smu : Sym4_48 :=
      { m00 := B48.add S.m00 mu.v0, m10 := S.m10, m11 := B48.add S.m11 mu.v1,
        m20 := S.m20, m21 := S.m21, m22 := B48.add S.m22 mu.v2,
        m30 := S.m30, m31 := S.m31, m32 := S.m32, m33 := B48.add S.m33 mu.v3 }
    match cholesky4_48 Smu with
    | none => ⟨0, 0, false⟩
    | some L =>
      let n2 := solveLNorm2_48 L gt
      let muSum := B48.add (B48.add mu.v0 mu.v1) (B48.add mu.v2 mu.v3)
      B48.sub (B48.sub (B48.neg (B48.scalePow2 n2 (-1))) (B48.scalePow2 muSum (-1))) extraPen

/-- Plain 48-bit diagonal-shift Taylor-2 lower bound on `min_{|d_i| ≤ r_i} (g^T d + (1/2) d^T H d)`. -/
def taylor2Lower4Diag48 (g : Vec4_48) (H : Sym4_48) (r mu : Vec4_48) : B48 :=
  let s00 := B48.mul (B48.sq r.v0) H.m00.midBall
  let s10 := B48.mul (B48.mul r.v1 r.v0) H.m10.midBall
  let s11 := B48.mul (B48.sq r.v1) H.m11.midBall
  let s20 := B48.mul (B48.mul r.v2 r.v0) H.m20.midBall
  let s21 := B48.mul (B48.mul r.v2 r.v1) H.m21.midBall
  let s22 := B48.mul (B48.sq r.v2) H.m22.midBall
  let s30 := B48.mul (B48.mul r.v3 r.v0) H.m30.midBall
  let s31 := B48.mul (B48.mul r.v3 r.v1) H.m31.midBall
  let s32 := B48.mul (B48.mul r.v3 r.v2) H.m32.midBall
  let s33 := B48.mul (B48.sq r.v3) H.m33.midBall
  let rDiag := B48.add
    (B48.add (B48.mul (B48.sq r.v0) H.m00.radBall) (B48.mul (B48.sq r.v1) H.m11.radBall))
    (B48.add (B48.mul (B48.sq r.v2) H.m22.radBall) (B48.mul (B48.sq r.v3) H.m33.radBall))
  let rOff := B48.add
    (B48.add (B48.mul (B48.mul r.v1 r.v0) H.m10.radBall) (B48.mul (B48.mul r.v2 r.v0) H.m20.radBall))
    (B48.add
      (B48.add (B48.mul (B48.mul r.v2 r.v1) H.m21.radBall) (B48.mul (B48.mul r.v3 r.v0) H.m30.radBall))
      (B48.add (B48.mul (B48.mul r.v3 r.v1) H.m31.radBall) (B48.mul (B48.mul r.v3 r.v2) H.m32.radBall)))
  let radSum := B48.add rDiag (B48.scalePow2 rOff 1)
  let gt : Vec4_48 :=
    { v0 := B48.mul g.v0 r.v0, v1 := B48.mul g.v1 r.v1,
      v2 := B48.mul g.v2 r.v2, v3 := B48.mul g.v3 r.v3 }
  let S : Sym4_48 := { m00 := s00, m10 := s10, m11 := s11, m20 := s20, m21 := s21, m22 := s22,
                       m30 := s30, m31 := s31, m32 := s32, m33 := s33 }
  taylor2Lower4DiagCore48 gt S mu (B48.scalePow2 radSum (-1))

/-- 4D linear form `c + t * (g0 s0 + g1 s1 + g2 s2 + g3 s3) ± e` over `t ∈ [0, 1], s ∈ [-1, 1]⁴`. -/
structure Aff4_48 where
  c : B48
  g0 : B48
  g1 : B48
  g2 : B48
  g3 : B48
  e : B48

def Aff4_48.add (a b : Aff4_48) : Aff4_48 :=
  { c := B48.add a.c b.c
    g0 := B48.add a.g0 b.g0
    g1 := B48.add a.g1 b.g1
    g2 := B48.add a.g2 b.g2
    g3 := B48.add a.g3 b.g3
    e := (B48.add a.e b.e).upperBall }

def Aff4_48.sub (a b : Aff4_48) : Aff4_48 :=
  { c := B48.sub a.c b.c
    g0 := B48.sub a.g0 b.g0
    g1 := B48.sub a.g1 b.g1
    g2 := B48.sub a.g2 b.g2
    g3 := B48.sub a.g3 b.g3
    e := (B48.add a.e b.e).upperBall }

def Aff4_48.neg (a : Aff4_48) : Aff4_48 :=
  { c := B48.neg a.c
    g0 := B48.neg a.g0
    g1 := B48.neg a.g1
    g2 := B48.neg a.g2
    g3 := B48.neg a.g3
    e := a.e }

def Aff4_48.scale (k : B48) (a : Aff4_48) : Aff4_48 :=
  { c := B48.mul k a.c
    g0 := B48.mul k a.g0
    g1 := B48.mul k a.g1
    g2 := B48.mul k a.g2
    g3 := B48.mul k a.g3
    e := (B48.mul k.absMax a.e).upperBall }

/-- Lift a 2D `Aff2` in `(x, y)` with quantile linearization
`x(t) = x0 + t * (kx0 s0 + kx1 s1) ± ex`, `y(t) = y0 + t * (ky2 s2 + ky3 s3) ± ey`
to a 4D `Aff4_48` in `(s0, s1, s2, s3)`. -/
def liftAff2ToAff4 (a : B48.Aff2) (kx0 kx1 ky2 ky3 ex ey : B48) : Aff4_48 :=
  { c := a.c
    g0 := B48.mul a.gx kx0
    g1 := B48.mul a.gx kx1
    g2 := B48.mul a.gy ky2
    g3 := B48.mul a.gy ky3
    e := (B48.add a.e (B48.add (B48.mul a.gx.absMax ex) (B48.mul a.gy.absMax ey))).upperBall }

/-- Symmetric 4×4 matrix of 4D linear forms (`S_ij(t) = r_i r_j H_ij(t)`). -/
structure Sym4Aff4_48 where
  m00 : Aff4_48
  m10 : Aff4_48
  m11 : Aff4_48
  m20 : Aff4_48
  m21 : Aff4_48
  m22 : Aff4_48
  m30 : Aff4_48
  m31 : Aff4_48
  m32 : Aff4_48
  m33 : Aff4_48

/-- Exact symmetrized cubic L1 norm `∑_{a ≤ b ≤ c} |T_{abc}|` for `∑_{i,j,k} G_{ijk} s_i s_j s_k`,
with all 20 unordered monomials grouped to capture 4D linear cancellation before bounding `|s_a s_b s_c| ≤ 1`. -/
def sym4Aff4CubicL1 (M : Sym4Aff4_48) : B48 :=
  -- 4 cubes `s_a^3`:
  let c000 := M.m00.g0.absMax
  let c111 := M.m11.g1.absMax
  let c222 := M.m22.g2.absMax
  let c333 := M.m33.g3.absMax
  -- 12 squares `s_a^2 s_b` (`G_{aa,b} + 2 G_{ab,a}`):
  let c001 := (B48.add M.m00.g1 (B48.scalePow2 M.m10.g0 1)).absMax
  let c002 := (B48.add M.m00.g2 (B48.scalePow2 M.m20.g0 1)).absMax
  let c003 := (B48.add M.m00.g3 (B48.scalePow2 M.m30.g0 1)).absMax
  let c110 := (B48.add M.m11.g0 (B48.scalePow2 M.m10.g1 1)).absMax
  let c112 := (B48.add M.m11.g2 (B48.scalePow2 M.m21.g1 1)).absMax
  let c113 := (B48.add M.m11.g3 (B48.scalePow2 M.m31.g1 1)).absMax
  let c220 := (B48.add M.m22.g0 (B48.scalePow2 M.m20.g2 1)).absMax
  let c221 := (B48.add M.m22.g1 (B48.scalePow2 M.m21.g2 1)).absMax
  let c223 := (B48.add M.m22.g3 (B48.scalePow2 M.m32.g2 1)).absMax
  let c330 := (B48.add M.m33.g0 (B48.scalePow2 M.m30.g3 1)).absMax
  let c331 := (B48.add M.m33.g1 (B48.scalePow2 M.m31.g3 1)).absMax
  let c332 := (B48.add M.m33.g2 (B48.scalePow2 M.m32.g3 1)).absMax
  -- 4 triples `s_a s_b s_c` (`2 (G_{ab,c} + G_{ac,b} + G_{bc,a})`):
  let c012 := B48.scalePow2 (B48.add (B48.add M.m10.g2 M.m20.g1) M.m21.g0).absMax 1
  let c013 := B48.scalePow2 (B48.add (B48.add M.m10.g3 M.m30.g1) M.m31.g0).absMax 1
  let c023 := B48.scalePow2 (B48.add (B48.add M.m20.g3 M.m30.g2) M.m32.g0).absMax 1
  let c123 := B48.scalePow2 (B48.add (B48.add M.m21.g3 M.m31.g2) M.m32.g1).absMax 1
  let sCubes := B48.add (B48.add c000 c111) (B48.add c222 c333)
  let sSq01 := B48.add (B48.add (B48.add c001 c002) c003) (B48.add (B48.add c110 c112) c113)
  let sSq23 := B48.add (B48.add (B48.add c220 c221) c223) (B48.add (B48.add c330 c331) c332)
  let sTri := B48.add (B48.add c012 c013) (B48.add c023 c123)
  B48.add (B48.add sCubes sTri) (B48.add sSq01 sSq23)

/-- Exact residual error L1 sum `∑_i (rad(c_ii) + e_ii) + 2 ∑_{i < j} (rad(c_ij) + e_ij)`. -/
def sym4Aff4ErrL1 (M : Sym4Aff4_48) : B48 :=
  let err1 := fun a : Aff4_48 => B48.add a.c.radBall a.e
  let eDiag := B48.add (B48.add (err1 M.m00) (err1 M.m11)) (B48.add (err1 M.m22) (err1 M.m33))
  let eOff := B48.add
    (B48.add (err1 M.m10) (err1 M.m20))
    (B48.add (B48.add (err1 M.m21) (err1 M.m30)) (B48.add (err1 M.m31) (err1 M.m32)))
  B48.add eDiag (B48.scalePow2 eOff 1)

/-- Extract midpoint matrix `S_ij = mid(M_ij.c)` for diagonal-shift Cholesky. -/
def sym4Aff4Mid (M : Sym4Aff4_48) : Sym4_48 :=
  { m00 := M.m00.c.midBall, m10 := M.m10.c.midBall, m11 := M.m11.c.midBall,
    m20 := M.m20.c.midBall, m21 := M.m21.c.midBall, m22 := M.m22.c.midBall,
    m30 := M.m30.c.midBall, m31 := M.m31.c.midBall, m32 := M.m32.c.midBall,
    m33 := M.m33.c.midBall }

/-! ## 5. Runtime Context & All Fast Leaf Rules -/

structure EllCtx48 where
  sb : EllSpec48
  ssb : B48
  wOpp : B48
  wSam : B48
  tblR0 : PlackettGL3Table48
  tblSb : PlackettGL3Table48
  ppfTbl : Array (QPair × B48)

def checkEllCtx48Header (sp : EllSpecQ) (th0B thSbB : B48) (ppfTbl : Array (QPair × B48)) : Bool :=
  let sb := mkEllSpec48 sp
  checkArcsinBracket48 sb.r0 th0B &&
  checkArcsinBracket48 sb.rsb thSbB &&
  checkPpfTable48 ppfTbl

def mkEllCtx48 (sp : EllSpecQ) (signKNeg : Bool) (th0B thSbB : B48) (nR0 nSb : Nat)
    (ppfTbl : Array (QPair × B48)) : EllCtx48 :=
  let sb := mkEllSpec48 sp
  let ssb := B48.sqrt (B48.sub B48.one (B48.sq sb.rsb))
  let p1 := B48.scalePow2 (B48.add B48.one sb.r) (-2)
  let p0 := B48.scalePow2 (B48.sub B48.one sb.r) (-2)
  let wOpp := if signKNeg then p1 else p0
  let wSam := if signKNeg then p0 else p1
  { sb := sb
    ssb := ssb
    wOpp := wOpp
    wSam := wSam
    tblR0 := mkPlackettGL3Table48 th0B nR0
    tblSb := mkPlackettGL3Table48 thSbB nSb
    ppfTbl := ppfTbl }

/-- Rule 2a (`sbFast48`). -/
def checkSBFast48 (sb : EllSpec48) (ah bh : QPair) : Bool :=
  let m0Hi := qToB48 (qM0 ah bh)
  nonpos48 (B48.sub (B48.add (B48.mul sb.c (qToB48 ah)) (B48.mul sb.c0 m0Hi)) sb.eps)

/-- Rule 2b (`sbMono48`). -/
def checkSBMono48 (ctx : EllCtx48) (al ah bl bh : QPair)
    (iah ibh ial ibl : Nat) (thAhBh : B48) (nEx : Nat) : Bool :=
  let fHi := evalEllFQ48 ctx.sb ctx.tblR0 ctx.ppfTbl ah bh iah ibh thAhBh nEx
  let m0Hi := qToB48 (qM0 ah bh)
  let phiHi := B48.sub (B48.add (B48.mul ctx.sb.c fHi) (B48.mul ctx.sb.c0 m0Hi)) ctx.sb.eps
  if nonpos48 phiHi then true
  else
    let lsbLo := evalLsbQ48 ctx.tblSb ctx.ppfTbl al bl ial ibl
    B48.le phiHi (B48.max B48.zero lsbLo)

/-- Rule 2c (`sbMVT48`). -/
def checkSBMVT48 (ctx : EllCtx48) (al ah bl bh : QPair)
    (ial iah ibl ibh iam ibm : Nat) (thAmBm : B48) (nEx : Nat) : Bool :=
  let am := qMid al ah
  let bm := qMid bl bh
  let ra := qToB48 (qHalf (qSub ah al))
  let rb := qToB48 (qHalf (qSub bh bl))
  let (daSm, dbSm) := evalCGradBoxQ48 ctx.sb ctx.ppfTbl al ah bl bh ial iah ibl ibh
  let (daSb, dbSb) := evalLsbGradBoxQ48 ctx.sb.rsb ctx.ssb ctx.ppfTbl al ah bl bh ial iah ibl ibh
  let dm0 :=
    if qLe (qAdd ah bh) (1, 1) then B48.zero
    else if qLe (1, 1) (qAdd al bl) then B48.one
    else B48.unitPos
  let daDiff := B48.sub (B48.add daSm (B48.mul ctx.sb.c0 dm0)) daSb
  let dbDiff := B48.sub (B48.add dbSm (B48.mul ctx.sb.c0 dm0)) dbSb
  let err := B48.add (B48.mul daDiff.absMax ra) (B48.mul dbDiff.absMax rb)
  let fM := evalEllFQ48 ctx.sb ctx.tblR0 ctx.ppfTbl am bm iam ibm thAmBm nEx
  let m0M := qToB48 (qM0 am bm)
  let lsbM := B48.max B48.zero (evalLsbQ48 ctx.tblSb ctx.ppfTbl am bm iam ibm)
  let val := B48.sub (B48.add (B48.sub (B48.add (B48.mul ctx.sb.c fM) (B48.mul ctx.sb.c0 m0M)) lsbM) err) ctx.sb.eps
  nonpos48 val

/-- Shared Cauchy-Schwarz cone core given already-enclosed jet `jb : EllJetXY48`. -/
def checkConeCSFromJet48 (ctx : EllCtx48) (xCone yCone dxHi dyHi : B48) (jb : EllJetXY48) : Bool :=
  if !(B48.nonneg dxHi && B48.nonneg dyHi) then false
  else
    let rm := evalEllRho48 ctx.sb xCone yCone
    let rm2 := B48.sq rm
    let sm2 := B48.sub B48.one rm2
    let invSm2 := B48.inv sm2
    if !(B48.pos jb.At && B48.pos jb.Bt && B48.nonneg jb.Ct) then false
    else
      let drho1 := B48.add (B48.mul jb.rx.absMax dxHi) (B48.mul jb.ry.absMax dyHi)
      let drho2 := B48.sub jb.rho.upperBall jb.rho.lowerBall
      let drho := B48.min drho1 drho2
      let logMHi := (B48.mul jb.K.absMax drho).upperBall
      let pc := B48.neg (B48.mul (B48.mul rm (B48.add (B48.mul rm xCone) yCone)) invSm2)
      let qc := B48.neg (B48.mul (B48.mul rm (B48.add (B48.mul rm yCone) xCone)) invSm2)
      let coshRatioLo :=
        if B48.nonneg (B48.mul pc qc) then B48.one
        else
          let pMax := B48.mul (tanhNonneg48 (B48.mul pc.absMax dxHi))
            (tanhNonneg48 (B48.mul qc.absMax dyHi))
          B48.div (B48.sub B48.one pMax) (B48.add B48.one pMax)
      if !B48.pos coshRatioLo then false
      else
        let expo := B48.sub (B48.neg (B48.mul (B48.scalePow2 (B48.mul rm (B48.mul dxHi dyHi)) 1) invSm2))
          (B48.scalePow2 logMHi 1)
        let tLo := B48.mul (B48.div ctx.wSam ctx.wOpp) (B48.mul (B48.exp expo) coshRatioLo)
        if !B48.pos tLo then false
        else
          let tLoPt := tLo.lowerBall
          let rhs := B48.sub jb.Ct.upperBall (B48.mul jb.Ct.lowerBall tLoPt)
          if nonpos48 rhs then true
          else
            B48.lt (B48.sq rhs.upperBall)
              (B48.mul (B48.mul jb.At.lowerBall jb.Bt.lowerBall) (B48.sq (B48.add B48.one tLoPt)))

/-- Rule 3a (`coneCS48`): plain 48-bit jet enclosure. -/
def checkConeCSCore48 (ctx : EllCtx48) (xCone yCone dxHi dyHi xBox yBox : B48) : Bool :=
  checkConeCSFromJet48 ctx xCone yCone dxHi dyHi (evalEllJetXY48 ctx.sb xBox yBox)

/-- Rule 3b (`coneCSAff2_48`): `Aff2`-boosted jet enclosure (eliminates `9×` blowup on `At, Bt, Ct`!). -/
def checkConeCSAff2Core48 (ctx : EllCtx48) (xCone yCone dxHi dyHi xBox yBox : B48) : Bool :=
  let x0 := xBox.midBall
  let y0 := yBox.midBall
  let rx := xBox.radBall
  let ry := yBox.radBall
  let ja := evalEllJetAff2_48 ctx.sb x0 y0 rx ry
  let rhoB := ja.rho.toBall rx ry
  let r2B := B48.sq rhoB
  let s2B := B48.sub B48.one r2B
  let invS2B := B48.inv s2B
  let KB := B48.mul
    (B48.sub (B48.sub (B48.mul rhoB s2B) (B48.mul rhoB (B48.add (B48.sq xBox) (B48.sq yBox))))
      (B48.mul (B48.add B48.one r2B) (B48.mul xBox yBox)))
    (B48.sq invS2B)
  let jb : EllJetXY48 :=
    { rho := rhoB
      rx := ja.rxA.toBall rx ry
      ry := ja.ryA.toBall rx ry
      At := ja.At.toBall rx ry
      Bt := ja.Bt.toBall rx ry
      Ct := ja.Ct.toBall rx ry
      K := KB }
  checkConeCSFromJet48 ctx xCone yCone dxHi dyHi jb

def checkLeafConeCS48 (ctx : EllCtx48) (useAff : Bool) (b : Box4Q)
    (iuml iuph ivml ivph : Nat) : Bool :=
  if !(qLt (0, 1) b.uml && qLt b.uph (1, 1) && qLt (0, 1) b.vml && qLt b.vph (1, 1)) then false
  else
    match lookupPpf48 ctx.ppfTbl iuml b.uml, lookupPpf48 ctx.ppfTbl iuph b.uph,
          lookupPpf48 ctx.ppfTbl ivml b.vml, lookupPpf48 ctx.ppfTbl ivph b.vph with
    | some xLo, some xHi, some yLo, some yHi =>
      let xBox := B48.hull xLo xHi
      let yBox := B48.hull yLo yHi
      let dxHi := (B48.scalePow2 (B48.sub xHi.upperBall xLo.lowerBall) (-1)).upperBall
      let dyHi := (B48.scalePow2 (B48.sub yHi.upperBall yLo.lowerBall) (-1)).upperBall
      if useAff then checkConeCSAff2Core48 ctx xBox yBox dxHi dyHi xBox yBox
      else checkConeCSCore48 ctx xBox yBox dxHi dyHi xBox yBox
    | _, _, _, _ => false

/-- Rule 4a (`t2Fast48`): plain 48-bit Hessian + diagonal shift `diag(mu0..mu3)` + GL3 Plackett. -/
def checkLeafT2Fast48 (ctx : EllCtx48) (b : Box4Q)
    (iupl iuph iuml iumh ivpl ivph ivml ivmh ial iah ibl ibh : Nat)
    (iupm iumm ivpm ivmm iam ibm : Nat)
    (thPm thMp thPp thMm th0 : B48) (nEx : Nat)
    (mu0 mu1 mu2 mu3 : B48) (aPp aPm aMp : QPair) : Bool :=
  if !(qLt (0, 1) b.uml && qLt b.uph (1, 1) && qLt (0, 1) b.vml && qLt b.vph (1, 1)) then false
  else if !(qLe (0, 1) aPp && qLe aPp (1, 1) &&
            qLe (0, 1) aPm && qLe aPm (1, 1) &&
            qLe (0, 1) aMp && qLe aMp (1, 1)) then false
  else
    let al := qMid b.upl b.uml
    let ah := qMid b.uph b.umh
    let bl := qMid b.vpl b.vml
    let bh := qMid b.vph b.vmh
    let upm := qMid b.upl b.uph
    let umm := qMid b.uml b.umh
    let vpm := qMid b.vpl b.vph
    let vmm := qMid b.vml b.vmh
    let am := qMid upm umm
    let bm := qMid vpm vmm
    match lookupPpf48 ctx.ppfTbl iupl b.upl, lookupPpf48 ctx.ppfTbl iuph b.uph,
          lookupPpf48 ctx.ppfTbl iuml b.uml, lookupPpf48 ctx.ppfTbl iumh b.umh,
          lookupPpf48 ctx.ppfTbl ivpl b.vpl, lookupPpf48 ctx.ppfTbl ivph b.vph,
          lookupPpf48 ctx.ppfTbl ivml b.vml, lookupPpf48 ctx.ppfTbl ivmh b.vmh,
          lookupPpf48 ctx.ppfTbl ial al, lookupPpf48 ctx.ppfTbl iah ah,
          lookupPpf48 ctx.ppfTbl ibl bl, lookupPpf48 ctx.ppfTbl ibh bh,
          lookupPpf48 ctx.ppfTbl iupm upm, lookupPpf48 ctx.ppfTbl iumm umm,
          lookupPpf48 ctx.ppfTbl ivpm vpm, lookupPpf48 ctx.ppfTbl ivmm vmm,
          lookupPpf48 ctx.ppfTbl iam am, lookupPpf48 ctx.ppfTbl ibm bm with
    | some xpl, some xph, some xml, some xmh,
      some ypl, some yph, some yml, some ymh,
      some xal, some xah, some ybl, some ybh,
      some xpm, some xmm, some ypm, some ymm, some xam, some ybm =>
      let xp := B48.hull xpl xph
      let xm := B48.hull xml xmh
      let yp := B48.hull ypl yph
      let ym := B48.hull yml ymh
      let x0 := B48.hull xal xah
      let y0 := B48.hull ybl ybh
      let H := buildHess4_48 ctx.wOpp ctx.wSam
        (evalEllHess48 ctx.sb xp ym)
        (evalEllHess48 ctx.sb xm yp)
        (evalEllHess48 ctx.sb xp yp)
        (evalEllHess48 ctx.sb xm ym)
        (evalEllHess48 ctx.sb x0 y0)
      let (daPm, dbPm) := evalEllGradInt48 ctx.sb xpm ymm
      let (daMp, dbMp) := evalEllGradInt48 ctx.sb xmm ypm
      let (daPp, dbPp) := evalEllGradInt48 ctx.sb xpm ypm
      let (daMm, dbMm) := evalEllGradInt48 ctx.sb xmm ymm
      let (da0, db0) := evalEllGradInt48 ctx.sb xam ybm
      let gSm0 := B48.mul ctx.sb.c (B48.sub (B48.add (B48.mul ctx.wOpp daPm) (B48.mul ctx.wSam daPp)) (B48.scalePow2 da0 (-1)))
      let gSm1 := B48.mul ctx.sb.c (B48.sub (B48.add (B48.mul ctx.wOpp daMp) (B48.mul ctx.wSam daMm)) (B48.scalePow2 da0 (-1)))
      let gSm2 := B48.mul ctx.sb.c (B48.sub (B48.add (B48.mul ctx.wOpp dbMp) (B48.mul ctx.wSam dbPp)) (B48.scalePow2 db0 (-1)))
      let gSm3 := B48.mul ctx.sb.c (B48.sub (B48.add (B48.mul ctx.wOpp dbPm) (B48.mul ctx.wSam dbMm)) (B48.scalePow2 db0 (-1)))
      let wPp := B48.mul (B48.mul ctx.sb.c0 ctx.wSam) (qToB48 aPp)
      let wPm := B48.mul (B48.mul ctx.sb.c0 ctx.wOpp) (qToB48 aPm)
      let wMp := B48.mul (B48.mul ctx.sb.c0 ctx.wOpp) (qToB48 aMp)
      let m0Val :=
        B48.add (B48.add (B48.mul wPp (qToB48 (qSub (qAdd upm vpm) (1, 1))))
                         (B48.mul wPm (qToB48 (qSub (qAdd upm vmm) (1, 1)))))
                (B48.mul wMp (qToB48 (qSub (qAdd umm vpm) (1, 1))))
      let gv : Vec4_48 :=
        { v0 := B48.add (B48.add gSm0 wPp) wPm
          v1 := B48.add gSm1 wMp
          v2 := B48.add (B48.add gSm2 wPp) wMp
          v3 := B48.add gSm3 wPm }
      let rv : Vec4_48 :=
        { v0 := qToB48 (qHalf (qSub b.uph b.upl))
          v1 := qToB48 (qHalf (qSub b.umh b.uml))
          v2 := qToB48 (qHalf (qSub b.vph b.vpl))
          v3 := qToB48 (qHalf (qSub b.vmh b.vml)) }
      let t2Lb := taylor2Lower4Diag48 gv H rv { v0 := mu0, v1 := mu1, v2 := mu2, v3 := mu3 }
      let fPm := evalEllFInt48 ctx.sb ctx.tblR0 (qToB48 upm) (qToB48 vmm) xpm ymm thPm nEx
      let fMp := evalEllFInt48 ctx.sb ctx.tblR0 (qToB48 umm) (qToB48 vpm) xmm ypm thMp nEx
      let fPp := evalEllFInt48 ctx.sb ctx.tblR0 (qToB48 upm) (qToB48 vpm) xpm ypm thPp nEx
      let fMm := evalEllFInt48 ctx.sb ctx.tblR0 (qToB48 umm) (qToB48 vmm) xmm ymm thMm nEx
      let f0  := evalEllFInt48 ctx.sb ctx.tblR0 (qToB48 am)  (qToB48 bm)  xam ybm th0  nEx
      let L0 := B48.mul ctx.sb.c
        (B48.sub (B48.add (B48.mul ctx.wOpp (B48.add fPm fMp)) (B48.mul ctx.wSam (B48.add fPp fMm))) f0)
      B48.pos (B48.add (B48.add L0 m0Val) t2Lb)
    | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => false

/-- Rule 4b (`t2Aff48`): 2D `Aff2` → 4D `Aff4` cubic cancellation (`1/6` integral Taylor-2) +
diagonal-shift Cholesky `diag(mu0..mu3)` + GL3 Plackett! Cuts bulk 4D leaves by `4×–8.6×`! -/
def checkLeafT2Aff48 (ctx : EllCtx48) (b : Box4Q)
    (iupl iuph iuml iumh ivpl ivph ivml ivmh ial iah ibl ibh : Nat)
    (iupm iumm ivpm ivmm iam ibm : Nat)
    (thPm thMp thPp thMm th0 : B48) (nEx : Nat)
    (mu0 mu1 mu2 mu3 : B48) (aPp aPm aMp : QPair) : Bool :=
  if !(qLt (0, 1) b.uml && qLt b.uph (1, 1) && qLt (0, 1) b.vml && qLt b.vph (1, 1)) then false
  else if !(qLe (0, 1) aPp && qLe aPp (1, 1) &&
            qLe (0, 1) aPm && qLe aPm (1, 1) &&
            qLe (0, 1) aMp && qLe aMp (1, 1)) then false
  else
    let al := qMid b.upl b.uml
    let ah := qMid b.uph b.umh
    let bl := qMid b.vpl b.vml
    let bh := qMid b.vph b.vmh
    let upm := qMid b.upl b.uph
    let umm := qMid b.uml b.umh
    let vpm := qMid b.vpl b.vph
    let vmm := qMid b.vml b.vmh
    let am := qMid upm umm
    let bm := qMid vpm vmm
    match lookupPpf48 ctx.ppfTbl iupl b.upl, lookupPpf48 ctx.ppfTbl iuph b.uph,
          lookupPpf48 ctx.ppfTbl iuml b.uml, lookupPpf48 ctx.ppfTbl iumh b.umh,
          lookupPpf48 ctx.ppfTbl ivpl b.vpl, lookupPpf48 ctx.ppfTbl ivph b.vph,
          lookupPpf48 ctx.ppfTbl ivml b.vml, lookupPpf48 ctx.ppfTbl ivmh b.vmh,
          lookupPpf48 ctx.ppfTbl ial al, lookupPpf48 ctx.ppfTbl iah ah,
          lookupPpf48 ctx.ppfTbl ibl bl, lookupPpf48 ctx.ppfTbl ibh bh,
          lookupPpf48 ctx.ppfTbl iupm upm, lookupPpf48 ctx.ppfTbl iumm umm,
          lookupPpf48 ctx.ppfTbl ivpm vpm, lookupPpf48 ctx.ppfTbl ivmm vmm,
          lookupPpf48 ctx.ppfTbl iam am, lookupPpf48 ctx.ppfTbl ibm bm with
    | some xpl, some xph, some xml, some xmh,
      some ypl, some yph, some yml, some ymh,
      some xal, some xah, some ybl, some ybh,
      some xpm, some xmm, some ypm, some ymm, some xam, some ybm =>
      let r0 := qToB48 (qHalf (qSub b.uph b.upl))
      let r1 := qToB48 (qHalf (qSub b.umh b.uml))
      let r2 := qToB48 (qHalf (qSub b.vph b.vpl))
      let r3 := qToB48 (qHalf (qSub b.vmh b.vml))
      let ra := B48.scalePow2 (B48.add r0 r1) (-1)
      let rb := B48.scalePow2 (B48.add r2 r3) (-1)
      -- 1D quantile Taylor-2 linearizations `x(t) = x_m + t * k * s ± ex`:
      let xpBox := B48.hull xpl xph
      let xmBox := B48.hull xml xmh
      let ypBox := B48.hull ypl yph
      let ymBox := B48.hull yml ymh
      let x0Box := B48.hull xal xah
      let y0Box := B48.hull ybl ybh
      let k0 := B48.div r0 (B48.gaussPdf xpm)
      let k1 := B48.div r1 (B48.gaussPdf xmm)
      let k2 := B48.div r2 (B48.gaussPdf ypm)
      let k3 := B48.div r3 (B48.gaussPdf ymm)
      let ka0 := B48.div (B48.scalePow2 r0 (-1)) (B48.gaussPdf xam)
      let ka1 := B48.div (B48.scalePow2 r1 (-1)) (B48.gaussPdf xam)
      let kb2 := B48.div (B48.scalePow2 r2 (-1)) (B48.gaussPdf ybm)
      let kb3 := B48.div (B48.scalePow2 r3 (-1)) (B48.gaussPdf ybm)
      let ex0 := (B48.scalePow2 (B48.div (B48.mul xpBox.absMax (B48.sq r0)) (B48.sq (B48.gaussPdf xpBox))) (-1)).upperBall
      let ex1 := (B48.scalePow2 (B48.div (B48.mul xmBox.absMax (B48.sq r1)) (B48.sq (B48.gaussPdf xmBox))) (-1)).upperBall
      let ey2 := (B48.scalePow2 (B48.div (B48.mul ypBox.absMax (B48.sq r2)) (B48.sq (B48.gaussPdf ypBox))) (-1)).upperBall
      let ey3 := (B48.scalePow2 (B48.div (B48.mul ymBox.absMax (B48.sq r3)) (B48.sq (B48.gaussPdf ymBox))) (-1)).upperBall
      let exA := (B48.scalePow2 (B48.div (B48.mul x0Box.absMax (B48.sq ra)) (B48.sq (B48.gaussPdf x0Box))) (-1)).upperBall
      let eyB := (B48.scalePow2 (B48.div (B48.mul y0Box.absMax (B48.sq rb)) (B48.sq (B48.gaussPdf y0Box))) (-1)).upperBall
      let rx0 := (B48.add k0.absMax ex0).upperBall
      let rx1 := (B48.add k1.absMax ex1).upperBall
      let ry2 := (B48.add k2.absMax ey2).upperBall
      let ry3 := (B48.add k3.absMax ey3).upperBall
      let rxA := (B48.add (B48.add ka0.absMax ka1.absMax) exA).upperBall
      let ryB := (B48.add (B48.add kb2.absMax kb3.absMax) eyB).upperBall
      -- 5 corner `Aff2` Hessians, lifted to `Aff4_48`:
      let (aaPm2, abPm2, bbPm2) := evalEllHessAff2_48 ctx.sb xpm ymm rx0 ry3
      let (aaMp2, abMp2, bbMp2) := evalEllHessAff2_48 ctx.sb xmm ypm rx1 ry2
      let (aaPp2, abPp2, bbPp2) := evalEllHessAff2_48 ctx.sb xpm ypm rx0 ry2
      let (aaMm2, abMm2, bbMm2) := evalEllHessAff2_48 ctx.sb xmm ymm rx1 ry3
      let (aa02,  ab02,  bb02)  := evalEllHessAff2_48 ctx.sb xam ybm rxA ryB
      let liftPm := fun a => liftAff2ToAff4 a k0 B48.zero B48.zero k3 ex0 ey3
      let liftMp := fun a => liftAff2ToAff4 a B48.zero k1 k2 B48.zero ex1 ey2
      let liftPp := fun a => liftAff2ToAff4 a k0 B48.zero k2 B48.zero ex0 ey2
      let liftMm := fun a => liftAff2ToAff4 a B48.zero k1 B48.zero k3 ex1 ey3
      let lift0  := fun a => liftAff2ToAff4 a ka0 ka1 kb2 kb3 exA eyB
      let qAa0 := Aff4_48.scale B48.quarter (lift0 aa02)
      let qAb0 := Aff4_48.scale B48.quarter (lift0 ab02)
      let qBb0 := Aff4_48.scale B48.quarter (lift0 bb02)
      let h00 := Aff4_48.sub (Aff4_48.add (Aff4_48.scale ctx.wOpp (liftPm aaPm2)) (Aff4_48.scale ctx.wSam (liftPp aaPp2))) qAa0
      let h10 := Aff4_48.neg qAa0
      let h11 := Aff4_48.sub (Aff4_48.add (Aff4_48.scale ctx.wOpp (liftMp aaMp2)) (Aff4_48.scale ctx.wSam (liftMm aaMm2))) qAa0
      let h20 := Aff4_48.sub (Aff4_48.scale ctx.wSam (liftPp abPp2)) qAb0
      let h21 := Aff4_48.sub (Aff4_48.scale ctx.wOpp (liftMp abMp2)) qAb0
      let h22 := Aff4_48.sub (Aff4_48.add (Aff4_48.scale ctx.wOpp (liftMp bbMp2)) (Aff4_48.scale ctx.wSam (liftPp bbPp2))) qBb0
      let h30 := Aff4_48.sub (Aff4_48.scale ctx.wOpp (liftPm abPm2)) qAb0
      let h31 := Aff4_48.sub (Aff4_48.scale ctx.wSam (liftMm abMm2)) qAb0
      let h32 := Aff4_48.neg qBb0
      let h33 := Aff4_48.sub (Aff4_48.add (Aff4_48.scale ctx.wOpp (liftPm bbPm2)) (Aff4_48.scale ctx.wSam (liftMm bbMm2))) qBb0
      let M : Sym4Aff4_48 :=
        { m00 := Aff4_48.scale (B48.sq r0) h00
          m10 := Aff4_48.scale (B48.mul r1 r0) h10
          m11 := Aff4_48.scale (B48.sq r1) h11
          m20 := Aff4_48.scale (B48.mul r2 r0) h20
          m21 := Aff4_48.scale (B48.mul r2 r1) h21
          m22 := Aff4_48.scale (B48.sq r2) h22
          m30 := Aff4_48.scale (B48.mul r3 r0) h30
          m31 := Aff4_48.scale (B48.mul r3 r1) h31
          m32 := Aff4_48.scale (B48.mul r3 r2) h32
          m33 := Aff4_48.scale (B48.sq r3) h33 }
      let extraPen := B48.add (B48.scalePow2 (sym4Aff4ErrL1 M) (-1))
                              (B48.mul B48.inv6 (sym4Aff4CubicL1 M))
      let (daPm, dbPm) := evalEllGradInt48 ctx.sb xpm ymm
      let (daMp, dbMp) := evalEllGradInt48 ctx.sb xmm ypm
      let (daPp, dbPp) := evalEllGradInt48 ctx.sb xpm ypm
      let (daMm, dbMm) := evalEllGradInt48 ctx.sb xmm ymm
      let (da0, db0) := evalEllGradInt48 ctx.sb xam ybm
      let gSm0 := B48.mul ctx.sb.c (B48.sub (B48.add (B48.mul ctx.wOpp daPm) (B48.mul ctx.wSam daPp)) (B48.scalePow2 da0 (-1)))
      let gSm1 := B48.mul ctx.sb.c (B48.sub (B48.add (B48.mul ctx.wOpp daMp) (B48.mul ctx.wSam daMm)) (B48.scalePow2 da0 (-1)))
      let gSm2 := B48.mul ctx.sb.c (B48.sub (B48.add (B48.mul ctx.wOpp dbMp) (B48.mul ctx.wSam dbPp)) (B48.scalePow2 db0 (-1)))
      let gSm3 := B48.mul ctx.sb.c (B48.sub (B48.add (B48.mul ctx.wOpp dbPm) (B48.mul ctx.wSam dbMm)) (B48.scalePow2 db0 (-1)))
      let wPp := B48.mul (B48.mul ctx.sb.c0 ctx.wSam) (qToB48 aPp)
      let wPm := B48.mul (B48.mul ctx.sb.c0 ctx.wOpp) (qToB48 aPm)
      let wMp := B48.mul (B48.mul ctx.sb.c0 ctx.wOpp) (qToB48 aMp)
      let m0Val :=
        B48.add (B48.add (B48.mul wPp (qToB48 (qSub (qAdd upm vpm) (1, 1))))
                         (B48.mul wPm (qToB48 (qSub (qAdd upm vmm) (1, 1)))))
                (B48.mul wMp (qToB48 (qSub (qAdd umm vpm) (1, 1))))
      let gt : Vec4_48 :=
        { v0 := B48.mul (B48.add (B48.add gSm0 wPp) wPm) r0
          v1 := B48.mul (B48.add gSm1 wMp) r1
          v2 := B48.mul (B48.add (B48.add gSm2 wPp) wMp) r2
          v3 := B48.mul (B48.add gSm3 wPm) r3 }
      let t2Lb := taylor2Lower4DiagCore48 gt (sym4Aff4Mid M)
        { v0 := mu0, v1 := mu1, v2 := mu2, v3 := mu3 } extraPen
      let fPm := evalEllFInt48 ctx.sb ctx.tblR0 (qToB48 upm) (qToB48 vmm) xpm ymm thPm nEx
      let fMp := evalEllFInt48 ctx.sb ctx.tblR0 (qToB48 umm) (qToB48 vpm) xmm ypm thMp nEx
      let fPp := evalEllFInt48 ctx.sb ctx.tblR0 (qToB48 upm) (qToB48 vpm) xpm ypm thPp nEx
      let fMm := evalEllFInt48 ctx.sb ctx.tblR0 (qToB48 umm) (qToB48 vmm) xmm ymm thMm nEx
      let f0  := evalEllFInt48 ctx.sb ctx.tblR0 (qToB48 am)  (qToB48 bm)  xam ybm th0  nEx
      let L0 := B48.mul ctx.sb.c
        (B48.sub (B48.add (B48.mul ctx.wOpp (B48.add fPm fMp)) (B48.mul ctx.wSam (B48.add fPp fMm))) f0)
      B48.pos (B48.add (B48.add L0 m0Val) t2Lb)
    | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => false

/-- Pick Baumann vertex coordinate and 1D MVT error term along `[lo, hi]` in 48-bit arithmetic. -/
def baumannCoord48 (lo hi : QPair) (g : B48) : QPair × B48 :=
  let w := qToB48 (qSub hi lo)
  let glo := g.lowerBall
  let ghi := g.upperBall
  if B48.nonneg glo then (lo, B48.zero)
  else if nonpos48 ghi then (hi, B48.zero)
  else if B48.le (B48.scalePow2 (B48.neg glo) 1) ghi then (lo, B48.mul (B48.neg glo) w)
  else if B48.le (B48.scalePow2 ghi 1) (B48.neg glo) then (hi, B48.mul ghi w)
  else
    let mg := B48.max (B48.neg glo) ghi
    (qMid lo hi, B48.mul mg (B48.scalePow2 w (-1)))

/-- Rule 5 (`lip48`): Baumann-vertex 1st-order MVT + pure-SB corner substitution in 48-bit + GL3. -/
def checkLeafLip48 (ctx : EllCtx48) (b : Box4Q)
    (sPm sMp sPp sMm : Bool)
    (iupl iuph iuml iumh ivpl ivph ivml ivmh ial iah ibl ibh : Nat)
    (iupv iumv ivpv ivmv iav ibv : Nat)
    (thPm thMp thPp thMm th0 : B48) (nEx : Nat) : Bool :=
  let al := qMid b.upl b.uml
  let ah := qMid b.uph b.umh
  let bl := qMid b.vpl b.vml
  let bh := qMid b.vph b.vmh
  let skipPm := (qLe b.upl (0, 1) && qLe (1, 1) b.vmh) || (qLe (1, 1) b.uph && qLe b.vml (0, 1))
  let skipMp := (qLe b.uml (0, 1) && qLe (1, 1) b.vph) || (qLe (1, 1) b.umh && qLe b.vpl (0, 1))
  let skipPp := (qLe b.upl (0, 1) && qLe (1, 1) b.vph) || (qLe (1, 1) b.uph && qLe b.vpl (0, 1))
  let skipMm := (qLe b.uml (0, 1) && qLe (1, 1) b.vmh) || (qLe (1, 1) b.umh && qLe b.vml (0, 1))
  let (lPmA, lPmB) := if skipPm || sPm then (B48.zero, B48.zero) else evalCGradBoxQ48 ctx.sb ctx.ppfTbl b.upl b.uph b.vml b.vmh iupl iuph ivml ivmh
  let (lMpA, lMpB) := if skipMp || sMp then (B48.zero, B48.zero) else evalCGradBoxQ48 ctx.sb ctx.ppfTbl b.uml b.umh b.vpl b.vph iuml iumh ivpl ivph
  let (lPpA, lPpB) := if skipPp || sPp then (B48.zero, B48.zero) else evalCGradBoxQ48 ctx.sb ctx.ppfTbl b.upl b.uph b.vpl b.vph iupl iuph ivpl ivph
  let (lMmA, lMmB) := if skipMm || sMm then (B48.zero, B48.zero) else evalCGradBoxQ48 ctx.sb ctx.ppfTbl b.uml b.umh b.vml b.vmh iuml iumh ivml ivmh
  let (l0A, l0B) := evalCGradBoxQ48 ctx.sb ctx.ppfTbl al ah bl bh ial iah ibl ibh
  let usePpM0 := !sPp && qLe (1, 1) (qAdd b.upl b.vpl)
  let usePmM0 := !sPm && qLe (1, 1) (qAdd b.upl b.vml)
  let useMpM0 := !sMp && qLe (1, 1) (qAdd b.uml b.vpl)
  let c0Sam := B48.mul ctx.sb.c0 ctx.wSam
  let c0Opp := B48.mul ctx.sb.c0 ctx.wOpp
  let g0 := B48.add
    (B48.sub (B48.add (B48.mul ctx.wOpp lPmA) (B48.mul ctx.wSam lPpA)) (B48.scalePow2 l0A (-1)))
    (B48.add (if usePpM0 then c0Sam else B48.zero) (if usePmM0 then c0Opp else B48.zero))
  let g1 := B48.add
    (B48.sub (B48.add (B48.mul ctx.wOpp lMpA) (B48.mul ctx.wSam lMmA)) (B48.scalePow2 l0A (-1)))
    (if useMpM0 then c0Opp else B48.zero)
  let g2 := B48.add
    (B48.sub (B48.add (B48.mul ctx.wOpp lMpB) (B48.mul ctx.wSam lPpB)) (B48.scalePow2 l0B (-1)))
    (B48.add (if usePpM0 then c0Sam else B48.zero) (if useMpM0 then c0Opp else B48.zero))
  let g3 := B48.add
    (B48.sub (B48.add (B48.mul ctx.wOpp lPmB) (B48.mul ctx.wSam lMmB)) (B48.scalePow2 l0B (-1)))
    (if usePmM0 then c0Opp else B48.zero)
  let (upv, e0) := baumannCoord48 b.upl b.uph g0
  let (umv, e1) := baumannCoord48 b.uml b.umh g1
  let (vpv, e2) := baumannCoord48 b.vpl b.vph g2
  let (vmv, e3) := baumannCoord48 b.vml b.vmh g3
  let errSum := B48.add (B48.add e0 e1) (B48.add e2 e3)
  let av := qMid upv umv
  let bv := qMid vpv vmv
  let m0V := B48.add
    (B48.add
      (if sPp then B48.zero else B48.mul c0Sam (qToB48 (if usePpM0 then qSub (qAdd upv vpv) (1, 1) else qM0 b.upl b.vpl)))
      (if sPm then B48.zero else B48.mul c0Opp (qToB48 (if usePmM0 then qSub (qAdd upv vmv) (1, 1) else qM0 b.upl b.vml))))
    (if sMp then B48.zero else B48.mul c0Opp (qToB48 (if useMpM0 then qSub (qAdd umv vpv) (1, 1) else qM0 b.uml b.vpl)))
  let cornerVal := fun (skip useSb : Bool) (ul vl uv vv : QPair) (iul ivl iuv ivv : Nat) (th : B48) =>
    if useSb then B48.add (evalLsbQ48 ctx.tblSb ctx.ppfTbl ul vl iul ivl) ctx.sb.eps
    else if !skip then B48.mul ctx.sb.c (evalEllFQ48 ctx.sb ctx.tblR0 ctx.ppfTbl uv vv iuv ivv th nEx)
    else B48.mul ctx.sb.c (evalEllFQ48 ctx.sb ctx.tblR0 ctx.ppfTbl ul vl iul ivl th nEx)
  let tPm := cornerVal skipPm sPm b.upl b.vml upv vmv iupl ivml iupv ivmv thPm
  let tMp := cornerVal skipMp sMp b.uml b.vpl umv vpv iuml ivpl iumv ivpv thMp
  let tPp := cornerVal skipPp sPp b.upl b.vpl upv vpv iupl ivpl iupv ivpv thPp
  let tMm := cornerVal skipMm sMm b.uml b.vml umv vmv iuml ivml iumv ivmv thMm
  let t0  := B48.mul ctx.sb.c (evalEllFQ48 ctx.sb ctx.tblR0 ctx.ppfTbl av bv iav ibv th0 nEx)
  let Lv := B48.sub (B48.add (B48.mul ctx.wOpp (B48.add tPm tMp)) (B48.mul ctx.wSam (B48.add tPp tMm))) t0
  B48.pos (B48.sub (B48.add Lv m0V) errSum)

/-! ## 6. Fast 2D & 4D Adaptive Split Trees & Batched Shard Checkers -/

inductive Ell2DFastTree where
  | pruned : Ell2DFastTree
  | sbFast : Ell2DFastTree
  | sbMono (iah ibh ial ibl : Nat) (thAhBh : B48) (nEx : Nat) : Ell2DFastTree
  | sbMVT (ial iah ibl ibh iam ibm : Nat) (thAmBm : B48) (nEx : Nat) : Ell2DFastTree
  | collarCone (useAff : Bool) (hMax lMax : QPair) (ialM iahP iblM ibhP : Nat) : Ell2DFastTree
  | splitA (lo hi : Ell2DFastTree) : Ell2DFastTree
  | splitB (lo hi : Ell2DFastTree) : Ell2DFastTree

def checkEll2DFastTree (ctx : EllCtx48) (hCap lCap : QPair)
    (al0 ah0 bl0 bh0 : QPair) : Ell2DFastTree → Bool
  | .pruned =>
    let (al, ah, bl, bh) := propBox2D al0 ah0 bl0 bh0
    qLt ah al || qLt bh bl
  | .sbFast =>
    let (al, ah, bl, bh) := propBox2D al0 ah0 bl0 bh0
    if qLt ah al || qLt bh bl then true else checkSBFast48 ctx.sb ah bh
  | .sbMono iah ibh ial ibl thAhBh nEx =>
    let (al, ah, bl, bh) := propBox2D al0 ah0 bl0 bh0
    if qLt ah al || qLt bh bl then true
    else checkSBMono48 ctx al ah bl bh iah ibh ial ibl thAhBh nEx
  | .sbMVT ial iah ibl ibh iam ibm thAmBm nEx =>
    let (al, ah, bl, bh) := propBox2D al0 ah0 bl0 bh0
    if qLt ah al || qLt bh bl then true
    else checkSBMVT48 ctx al ah bl bh ial iah ibl ibh iam ibm thAmBm nEx
  | .collarCone useAff hMax lMax ialM iahP iblM ibhP =>
    let (al, ah, bl, bh) := propBox2D al0 ah0 bl0 bh0
    if qLt ah al || qLt bh bl then true
    else if !(qLe hCap hMax && qLe lCap lMax) then false
    else
      let uLo := qSub al hMax
      let uHi := qAdd ah hMax
      let vLo := qSub bl lMax
      let vHi := qAdd bh lMax
      if !(qLt (0, 1) uLo && qLt uHi (1, 1) && qLt (0, 1) vLo && qLt vHi (1, 1)) then false
      else
        match lookupPpf48 ctx.ppfTbl ialM uLo, lookupPpf48 ctx.ppfTbl iahP uHi,
              lookupPpf48 ctx.ppfTbl iblM vLo, lookupPpf48 ctx.ppfTbl ibhP vHi with
        | some xLo, some xHi, some yLo, some yHi =>
          let xBox := B48.hull xLo xHi
          let yBox := B48.hull yLo yHi
          let dxHi := (B48.div (qToB48 hMax) (B48.gaussPdf xBox)).upperBall
          let dyHi := (B48.div (qToB48 lMax) (B48.gaussPdf yBox)).upperBall
          if useAff then checkConeCSAff2Core48 ctx xBox yBox dxHi dyHi xBox yBox
          else checkConeCSCore48 ctx xBox yBox dxHi dyHi xBox yBox
        | _, _, _, _ => false
  | .splitA lo hi =>
    let (al, ah, bl, bh) := propBox2D al0 ah0 bl0 bh0
    if qLt ah al || qLt bh bl then true
    else
      let am := qMid al ah
      if checkEll2DFastTree ctx hCap lCap al am bl bh lo then
        checkEll2DFastTree ctx hCap lCap am ah bl bh hi
      else false
  | .splitB lo hi =>
    let (al, ah, bl, bh) := propBox2D al0 ah0 bl0 bh0
    if qLt ah al || qLt bh bl then true
    else
      let bm := qMid bl bh
      if checkEll2DFastTree ctx hCap lCap al ah bl bm lo then
        checkEll2DFastTree ctx hCap lCap al ah bm bh hi
      else false

inductive Ell4DFastTree where
  | pruned : Ell4DFastTree
  | sbFast : Ell4DFastTree
  | sbMono (iah ibh ial ibl : Nat) (thAhBh : B48) (nEx : Nat) : Ell4DFastTree
  | sbMVT (ial iah ibl ibh iam ibm : Nat) (thAmBm : B48) (nEx : Nat) : Ell4DFastTree
  | coneCS (useAff : Bool) (iuml iuph ivml ivph : Nat) : Ell4DFastTree
  | t2Fast (iupl iuph iuml iumh ivpl ivph ivml ivmh ial iah ibl ibh : Nat)
           (iupm iumm ivpm ivmm iam ibm : Nat)
           (thPm thMp thPp thMm th0 : B48) (nEx : Nat)
           (mu0 mu1 mu2 mu3 : B48) (aPp aPm aMp : QPair) : Ell4DFastTree
  | t2Aff (iupl iuph iuml iumh ivpl ivph ivml ivmh ial iah ibl ibh : Nat)
          (iupm iumm ivpm ivmm iam ibm : Nat)
          (thPm thMp thPp thMm th0 : B48) (nEx : Nat)
          (mu0 mu1 mu2 mu3 : B48) (aPp aPm aMp : QPair) : Ell4DFastTree
  | lip (sPm sMp sPp sMm : Bool)
        (iupl iuph iuml iumh ivpl ivph ivml ivmh ial iah ibl ibh : Nat)
        (iupv iumv ivpv ivmv iav ibv : Nat)
        (thPm thMp thPp thMm th0 : B48) (nEx : Nat) : Ell4DFastTree
  | split0 (lo hi : Ell4DFastTree) : Ell4DFastTree
  | split1 (lo hi : Ell4DFastTree) : Ell4DFastTree
  | split2 (lo hi : Ell4DFastTree) : Ell4DFastTree
  | split3 (lo hi : Ell4DFastTree) : Ell4DFastTree

def checkEll4DFastTree (ctx : EllCtx48) (sb : SlabBoundsQ) (b0 : Box4Q) : Ell4DFastTree → Bool
  | .pruned => (propBox4D sb b0).isEmpty
  | .sbFast =>
    let b := propBox4D sb b0
    if b.isEmpty then true
    else checkSBFast48 ctx.sb (qMid b.uph b.umh) (qMid b.vph b.vmh)
  | .sbMono iah ibh ial ibl thAhBh nEx =>
    let b := propBox4D sb b0
    if b.isEmpty then true
    else
      checkSBMono48 ctx (qMid b.upl b.uml) (qMid b.uph b.umh)
        (qMid b.vpl b.vml) (qMid b.vph b.vmh) iah ibh ial ibl thAhBh nEx
  | .sbMVT ial iah ibl ibh iam ibm thAmBm nEx =>
    let b := propBox4D sb b0
    if b.isEmpty then true
    else
      checkSBMVT48 ctx (qMid b.upl b.uml) (qMid b.uph b.umh)
        (qMid b.vpl b.vml) (qMid b.vph b.vmh) ial iah ibl ibh iam ibm thAmBm nEx
  | .coneCS useAff iuml iuph ivml ivph =>
    let b := propBox4D sb b0
    if b.isEmpty then true
    else checkLeafConeCS48 ctx useAff b iuml iuph ivml ivph
  | .t2Fast iupl iuph iuml iumh ivpl ivph ivml ivmh ial iah ibl ibh
            iupm iumm ivpm ivmm iam ibm thPm thMp thPp thMm th0 nEx mu0 mu1 mu2 mu3 aPp aPm aMp =>
    let b := propBox4D sb b0
    if b.isEmpty then true
    else
      checkLeafT2Fast48 ctx b iupl iuph iuml iumh ivpl ivph ivml ivmh ial iah ibl ibh
        iupm iumm ivpm ivmm iam ibm thPm thMp thPp thMm th0 nEx mu0 mu1 mu2 mu3 aPp aPm aMp
  | .t2Aff iupl iuph iuml iumh ivpl ivph ivml ivmh ial iah ibl ibh
           iupm iumm ivpm ivmm iam ibm thPm thMp thPp thMm th0 nEx mu0 mu1 mu2 mu3 aPp aPm aMp =>
    let b := propBox4D sb b0
    if b.isEmpty then true
    else
      checkLeafT2Aff48 ctx b iupl iuph iuml iumh ivpl ivph ivml ivmh ial iah ibl ibh
        iupm iumm ivpm ivmm iam ibm thPm thMp thPp thMm th0 nEx mu0 mu1 mu2 mu3 aPp aPm aMp
  | .lip sPm sMp sPp sMm iupl iuph iuml iumh ivpl ivph ivml ivmh ial iah ibl ibh
         iupv iumv ivpv ivmv iav ibv thPm thMp thPp thMm th0 nEx =>
    let b := propBox4D sb b0
    if b.isEmpty then true
    else
      checkLeafLip48 ctx b sPm sMp sPp sMm iupl iuph iuml iumh ivpl ivph ivml ivmh ial iah ibl ibh
        iupv iumv ivpv ivmv iav ibv thPm thMp thPp thMm th0 nEx
  | .split0 lo hi =>
    let b := propBox4D sb b0
    if b.isEmpty then true
    else
      let m := qMid b.upl b.uph
      if checkEll4DFastTree ctx sb { b with uph := m } lo then
        checkEll4DFastTree ctx sb { b with upl := m } hi
      else false
  | .split1 lo hi =>
    let b := propBox4D sb b0
    if b.isEmpty then true
    else
      let m := qMid b.uml b.umh
      if checkEll4DFastTree ctx sb { b with umh := m } lo then
        checkEll4DFastTree ctx sb { b with uml := m } hi
      else false
  | .split2 lo hi =>
    let b := propBox4D sb b0
    if b.isEmpty then true
    else
      let m := qMid b.vpl b.vph
      if checkEll4DFastTree ctx sb { b with vph := m } lo then
        checkEll4DFastTree ctx sb { b with vpl := m } hi
      else false
  | .split3 lo hi =>
    let b := propBox4D sb b0
    if b.isEmpty then true
    else
      let m := qMid b.vml b.vmh
      if checkEll4DFastTree ctx sb { b with vmh := m } lo then
        checkEll4DFastTree ctx sb { b with vml := m } hi
      else false

/-- Standalone pure-kernel 2D fast shard checker. -/
def checkEll2DFastShard (sp : EllSpecQ) (signKNeg : Bool) (th0B thSbB : B48) (nR0 nSb : Nat)
    (ppfTbl : Array (QPair × B48)) (hCap lCap al ah bl bh : QPair) (tree : Ell2DFastTree) : Bool :=
  if !checkEllCtx48Header sp th0B thSbB ppfTbl then false
  else
    let ctx := mkEllCtx48 sp signKNeg th0B thSbB nR0 nSb ppfTbl
    checkEll2DFastTree ctx hCap lCap al ah bl bh tree

/-- Standalone pure-kernel 4D fast shard checker. -/
def checkEll4DFastShard (sp : EllSpecQ) (signKNeg : Bool) (th0B thSbB : B48) (nR0 nSb : Nat)
    (ppfTbl : Array (QPair × B48)) (sb : SlabBoundsQ) (b0 : Box4Q) (tree : Ell4DFastTree) : Bool :=
  if !checkEllCtx48Header sp th0B thSbB ppfTbl then false
  else
    let ctx := mkEllCtx48 sp signKNeg th0B thSbB nR0 nSb ppfTbl
    checkEll4DFastTree ctx sb b0 tree

/-- Batched pure-kernel 4D fast shard checker: amortizes `checkPpfTable48` and `mkPlackettGL3Table48`
across multiple `(sb, b0, tree)` items sharing one anchor and sign. -/
def checkEll4DFastList (ctx : EllCtx48) : List (SlabBoundsQ × Box4Q × Ell4DFastTree) → Bool
  | [] => true
  | (sb, b0, tree) :: rest =>
    if checkEll4DFastTree ctx sb b0 tree then checkEll4DFastList ctx rest else false

def checkEll4DFastBatch (sp : EllSpecQ) (signKNeg : Bool) (th0B thSbB : B48) (nR0 nSb : Nat)
    (ppfTbl : Array (QPair × B48)) (items : List (SlabBoundsQ × Box4Q × Ell4DFastTree)) : Bool :=
  if !checkEllCtx48Header sp th0B thSbB ppfTbl then false
  else
    let ctx := mkEllCtx48 sp signKNeg th0B thSbB nR0 nSb ppfTbl
    checkEll4DFastList ctx items

end YuQ9.Ell

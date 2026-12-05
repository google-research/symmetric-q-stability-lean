/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Ell.EllTwoPtFastEval
import YuQ9.Interior.LorenzAdapterEval

/-!
# `YuQ9.Interior.EllAnchorEval`: Pure-`Init` Exact 48-Bit + GL3 Elliptic-Cone Lorenz Checker

Pure Lean 4 computational core (`Init` + `EllTwoPtFastEval` + `LorenzAdapterEval` ONLY — **ZERO
Mathlib imports**) for zero-slack (`0.0` slack) Lorenz cut verification against the exact 50
`phi_ell_cert_*.json` elliptic-cone anchors (`ellPhiTilde sp`) under `decide +kernel`:

1. **Shared 48-Bit + GL3 Context (`EllLorCtx48`)**: builds `EllSpec48`, `ssb = √(1 - r_sb²)`,
   `wP = (1+r)/4`, `wM = (1-r)/4`, and precomputed GL3 Plackett tables `tblR0`, `tblSb` ONCE per
   anchor shard, with a single verified `ppfTbl : Array (QPair × B48)`.
2. **Ultra-Compact 2-Point 1D `U_Phi` Verifier (`EllU1DCert` / `checkEllU1DCert`)**:
   certifies `U_Phi (ellPhiTilde sp) τ μ ≤ uBound` using exact supporting tangents from two
   interior points `0 < αL ≤ αH < 1` (`lorenzObj_le_one_tangent_right` on `[0, αL]`,
   `lorenzObj_le_one_tangent_left` on `[αH, 1]`, and `lorenzObj_le_one_tangent_{left,right}` /
   `lorenzObj_le_two_tangent_kink` on `[αL, αH]`), plus trivial boundary cases (`μ = 0`, `μ = 1`,
   `1 ≤ τ`).
3. **Exact 2D `U_{b,1}` Verifier (`EllUb1Cert` / `checkEllUb1Cert`)**:
   certifies `∀ β ∈ [bLo, bHi], U_b1 sp.r (ellPhiTilde sp) τ β ≤ uBound` via exact corner
   supporting planes `planeL`, `planeH`, and convex combinations `(1 - λ) planeL + λ planeH`
   matching `YuQ9.Ell.LorenzSolver` line-for-line across finite `β`-strips and `α`-partitions.
4. **O(log N) Unified Pointwise Cut Checker (`checkLeafLorenzFull` / `checkShardLorenzFull` /
   `checkSmoothShardsLorenzFull`)**: uses fuel-bounded binary search over sorted `Array U1DSummary`
   and `Array Ub1Summary` (zero sorting precondition needed for soundness!) to discharge BOTH
   `StdLorenzHyp` and `SmoothLorenzHyp` with zero slack and zero `Poly3D`/`LowBeta` rebuilds.

Soundness is proved in `YuQ9/Interior/EllAnchorSound.lean`.
-/

set_option autoImplicit false

namespace YuQ9.Interior.EllAnchor

open YuQ9.Ell
open YuQ9.Ell.SOSChannelEval (QVal qValid qNonneg qLe qEq)
open YuQ9.Cert (QInt)
open YuQ9.Cert.LeafPolyBridge (LorenzChan LorenzCutUse CertLeafData)
open YuQ9.Interior.SmoothBridge (SmoothLeafData)
open YuQ9.Interior.LorenzAdapter (U1DSummary qIntToQVal rpToQVal boxDomOk summaryCoversCut)

/-! ## 1. Rational Conversion & Shared 48-Bit + GL3 Context -/

/-- Convert `QPair` (`EllHessEval`) to `QVal` (`SOSChannelEval`). -/
def qPairToQVal (q : QPair) : QVal := ⟨q.1, q.2⟩

/-- Check `0 < q < 1` for an exact `QPair`. -/
def qPairInOpen01 (q : QPair) : Bool :=
  qLt (0, 1) q && qLt q (1, 1)

/-- Check `0 ≤ q ≤ 1` for an exact `QPair`. -/
def qPairInClosed01 (q : QPair) : Bool :=
  qLe (0, 1) q && qLe q (1, 1)

/-- Shared 48-bit + GL3 runtime context for an elliptic-cone anchor `spQ`. -/
structure EllLorCtx48 where
  spQ    : EllSpecQ
  sb     : EllSpec48
  ssb    : B48
  wP     : B48
  wM     : B48
  tblR0  : PlackettGL3Table48
  tblSb  : PlackettGL3Table48
  ppfTbl : Array (QPair × B48)

/-- Pure-kernel header check validating `th0B = arcsin r_ell0`, `thSbB = arcsin r_sb`, and `ppfTbl`. -/
def checkEllLorCtx48Header (spQ : EllSpecQ) (th0B thSbB : B48)
    (ppfTbl : Array (QPair × B48)) : Bool :=
  checkArcsinBracket48 (qToB48 spQ.r_ell0) th0B &&
  checkArcsinBracket48 (qToB48 spQ.r_sb) thSbB &&
  checkPpfTable48 ppfTbl

/-- Build `EllLorCtx48` from validated header components and GL3 panel counts `(nR0, nSb)`. -/
def mkEllLorCtx48 (spQ : EllSpecQ) (th0B thSbB : B48) (nR0 nSb : Nat)
    (ppfTbl : Array (QPair × B48)) : EllLorCtx48 :=
  let sb := mkEllSpec48 spQ
  { spQ := spQ
    sb := sb
    ssb := B48.sqrt (B48.sub B48.one (B48.sq sb.rsb))
    wP := B48.scalePow2 (B48.add B48.one sb.r) (-2)
    wM := B48.scalePow2 (B48.sub B48.one sb.r) (-2)
    tblR0 := mkPlackettGL3Table48 th0B nR0
    tblSb := mkPlackettGL3Table48 thSbB nSb
    ppfTbl := ppfTbl }

/-! ## 2. Certified Interior Point Evaluators (1D `b`-Partial & 2D `(a, b)`-Partials) -/

/-- Certified 1D lower-value and one-sided `α`-slope bounds at an interior point `(a, α) ∈ (0, 1)²`:
`pLo ≤ Ψ(a, α)`, `sR ≤ partialRightB Ψ a α`, `partialLeftB Ψ a α ≤ sL`. -/
structure EllPt1DVal where
  pLo : B48
  sR  : B48
  sL  : B48

/-- Branch witness at an interior point `α ∈ (0, 1)`. -/
structure EllPt1DWit where
  alpha : QPair
  iAl   : Nat
  useSb : Bool
  th1B  : B48
  nEx   : Nat
  deriving Repr

/-- Evaluate `ellFb` only (faster than full 2D gradient for 1D `U_Phi` cuts). -/
def evalEllFbInt48 (sb : EllSpec48) (xB yB : B48) : B48 :=
  let u := B48.add xB yB
  let v := B48.sub xB yB
  let R := B48.sqrt (B48.add (B48.add (B48.mul sb.au (B48.sq u)) (B48.mul sb.av (B48.sq v))) sb.d2)
  let dex := B48.mul sb.delta (B48.exp (B48.neg (B48.sub R sb.d)))
  let rho := B48.add sb.r0 dex
  let sr := B48.sqrt (B48.sub B48.one (B48.sq rho))
  let sy := B48.mul (B48.sub (B48.mul sb.au u) (B48.mul sb.av v)) (B48.inv R)
  let zb := B48.div (B48.add xB (B48.mul rho yB)) sr
  B48.add (B48.Phi zb) (B48.mul (B48.div (B48.mul dex sy) sr) (B48.gaussPdf zb))

/-- Evaluate certified 1D point `(pLo, sR, sL)` at interior `(a, w.alpha) ∈ (0, 1)²` for either
`Ψ_hat = ellPhiHat sp - sp.eps` (`w.useSb = false`) or `Ψ_sb = gaussLambda (-sp.r_sb)` (`w.useSb = true`). -/
def evalEllPt1D48 (ctx : EllLorCtx48) (a : QPair) (ia : Nat) (w : EllPt1DWit) : Option EllPt1DVal :=
  match lookupPpf48 ctx.ppfTbl ia a, lookupPpf48 ctx.ppfTbl w.iAl w.alpha with
  | some xB, some yB =>
    if w.useSb then
      let pB := evalGaussLambdaNegInt48 ctx.tblSb (qToB48 a) (qToB48 w.alpha) xB yB
      let gB := B48.Phi (B48.div (B48.add xB (B48.mul ctx.sb.rsb yB)) ctx.ssb)
      if pB.ok && gB.ok then
        some ⟨pB.lowerBall, gB.lowerBall, gB.upperBall⟩
      else
        none
    else
      let fB := evalEllFInt48 ctx.sb ctx.tblR0 (qToB48 a) (qToB48 w.alpha) xB yB w.th1B w.nEx
      let pB := B48.sub (B48.add (B48.mul ctx.sb.c fB) (B48.mul ctx.sb.c0 (qToB48 (qM0 a w.alpha)))) ctx.sb.eps
      let fbB := evalEllFbInt48 ctx.sb xB yB
      let cFbB := B48.mul ctx.sb.c fbB
      let s := qAdd a w.alpha
      let gRB := if qLe (1, 1) s then B48.add cFbB ctx.sb.c0 else cFbB
      let gLB := if qLt (1, 1) s then B48.add cFbB ctx.sb.c0 else cFbB
      if pB.ok && gRB.ok && gLB.ok then
        some ⟨pB.lowerBall, gRB.lowerBall, gLB.upperBall⟩
      else
        none
  | _, _ => none

/-- Certified 2D corner value and one-sided partials at `(a, α) ∈ (0, 1)²`:
`pLo ≤ Ψ(a, α)`, `gaR ≤ partialRightA`, `gbR ≤ partialRightB`,
`partialLeftA ≤ gaL`, `partialLeftB ≤ gbL`. -/
structure EllCorner48Val where
  pLo : B48
  gaR : B48
  gbR : B48
  gaL : B48
  gbL : B48

/-- Branch witness for evaluating one 2D corner `(a, α)` of `U_{b,1}`. -/
structure Ub1CornerWit where
  useSb : Bool
  th1B  : B48
  nEx   : Nat
  deriving Repr

/-- Evaluate certified 2D corner `(pLo, gaR, gbR, gaL, gbL)` at interior `(a, α) ∈ (0, 1)²`. -/
def evalEllCorner48 (ctx : EllLorCtx48) (a al : QPair) (ia iAl : Nat) (w : Ub1CornerWit) :
    Option EllCorner48Val :=
  match lookupPpf48 ctx.ppfTbl ia a, lookupPpf48 ctx.ppfTbl iAl al with
  | some xB, some yB =>
    if w.useSb then
      let pB := evalGaussLambdaNegInt48 ctx.tblSb (qToB48 a) (qToB48 al) xB yB
      let gaB := B48.Phi (B48.div (B48.add yB (B48.mul ctx.sb.rsb xB)) ctx.ssb)
      let gbB := B48.Phi (B48.div (B48.add xB (B48.mul ctx.sb.rsb yB)) ctx.ssb)
      if pB.ok && gaB.ok && gbB.ok then
        some ⟨pB.lowerBall, gaB.lowerBall, gbB.lowerBall, gaB.upperBall, gbB.upperBall⟩
      else
        none
    else
      let fB := evalEllFInt48 ctx.sb ctx.tblR0 (qToB48 a) (qToB48 al) xB yB w.th1B w.nEx
      let pB := B48.sub (B48.add (B48.mul ctx.sb.c fB) (B48.mul ctx.sb.c0 (qToB48 (qM0 a al)))) ctx.sb.eps
      let (faB, fbB) := evalEllGradInt48 ctx.sb xB yB
      let cFaB := B48.mul ctx.sb.c faB
      let cFbB := B48.mul ctx.sb.c fbB
      let s := qAdd a al
      let gaRB := if qLe (1, 1) s then B48.add cFaB ctx.sb.c0 else cFaB
      let gbRB := if qLe (1, 1) s then B48.add cFbB ctx.sb.c0 else cFbB
      let gaLB := if qLt (1, 1) s then B48.add cFaB ctx.sb.c0 else cFaB
      let gbLB := if qLt (1, 1) s then B48.add cFbB ctx.sb.c0 else cFbB
      if pB.ok && gaRB.ok && gbRB.ok && gaLB.ok && gbLB.ok then
        some ⟨pB.lowerBall, gaRB.lowerBall, gbRB.lowerBall, gaLB.upperBall, gbLB.upperBall⟩
      else
        none
  | _, _ => none

/-! ## 3. Ultra-Compact 2-Point 1D `U_Phi` Certificate (`EllU1DCert`) -/

/-- Exact 1D `U_Phi` certificate payload for `(mu, tau, uBound)` at anchor `spQ`. -/
inductive EllU1DKind where
  | trivZero
  | trivOne
  | twoPt (ia : Nat) (wL wH : EllPt1DWit)
  deriving Repr

structure EllU1DCert where
  mu     : QPair
  tau    : QPair
  uBound : QPair
  kind   : EllU1DKind
  deriving Repr

/-- Extract `U1DSummary` from an `EllU1DCert` at anchor correlation `rAnc`. -/
def ellU1DCertToSummary (rAnc : QPair) (c : EllU1DCert) : U1DSummary :=
  ⟨qPairToQVal rAnc, qPairToQVal c.mu, qPairToQVal c.tau, qPairToQVal c.uBound⟩

/-- Check 1-tangent left bound on `[αL, αH]`:
`(1 - τ) αL - pL + max (1 - τ - sRL) 0 * (αH - αL) ≤ uBound`. -/
def check1DTangLeft (omt aLB aHB pLB sRLB uB : B48) : Bool :=
  let w := B48.sub aHB aLB
  let rem := B48.max (B48.sub omt sRLB) B48.zero
  B48.le (B48.add (B48.sub (B48.mul omt aLB) pLB) (B48.mul rem w)) uB

/-- Check 1-tangent right bound on `[αL, αH]`:
`(1 - τ) αH - pH + max (sLH - (1 - τ)) 0 * (αH - αL) ≤ uBound`. -/
def check1DTangRight (omt aLB aHB pHB sLHB uB : B48) : Bool :=
  let w := B48.sub aHB aLB
  let rem := B48.max (B48.sub sLHB omt) B48.zero
  B48.le (B48.add (B48.sub (B48.mul omt aHB) pHB) (B48.mul rem w)) uB

/-- Check 2-tangent kink bound on `[αL, αH]` matching `lorenzObj_le_two_tangent_kink`. -/
def check1DTangKink (omt aLB aHB pLB sRLB pHB sLHB uB : B48) : Bool :=
  if !(B48.lt sRLB omt && B48.lt omt sLHB) then false
  else
    let w := B48.sub aHB aLB
    let den := B48.sub sLHB sRLB
    let dInt := B48.div (B48.add (B48.sub pLB pHB) (B48.mul sLHB w)) den
    let val0 := B48.sub (B48.mul omt aLB) pLB
    let val1 := B48.sub (B48.mul omt aHB) pHB
    let valMid := B48.add val0 (B48.mul (B48.sub omt sRLB) dInt)
    if B48.le dInt B48.zero then B48.le val0 uB
    else if B48.le w dInt then B48.le val1 uB
    else if B48.le B48.zero dInt && B48.le dInt w then B48.le valMid uB
    else B48.le val0 uB && B48.le val1 uB && B48.le valMid uB

/-- Pure-kernel 1D `U_Phi` checker for one `EllU1DCert`. -/
def checkEllU1DCert (ctx : EllLorCtx48) (c : EllU1DCert) : Bool :=
  if !(qPairInClosed01 c.mu && decide (0 < c.tau.2) && decide (0 < c.uBound.2)) then false
  else
    match c.kind with
    | .trivZero =>
      ((qEq c.mu (0, 1) && qLe (0, 1) c.tau) || qLe (1, 1) c.tau) && qLe (0, 1) c.uBound
    | .trivOne =>
      qEq c.mu (1, 1) && qLe (0, 1) c.uBound && qLe (qSub (1, 1) c.tau) c.uBound
    | .twoPt ia wL wH =>
      let a := qSub (1, 1) c.mu
      if !(qPairInOpen01 a && qPairInOpen01 wL.alpha && qPairInOpen01 wH.alpha &&
           qLe wL.alpha wH.alpha) then false
      else
        match evalEllPt1D48 ctx a ia wL, evalEllPt1D48 ctx a ia wH with
        | some ptL, some ptH =>
          let omt := B48.sub B48.one (qToB48 c.tau)
          let uB := qToB48 c.uBound
          let aLB := qToB48 wL.alpha
          let aHB := qToB48 wH.alpha
          let okLeft  := check1DTangRight omt B48.zero aLB ptL.pLo ptL.sL uB
          let okRight := check1DTangLeft  omt aHB B48.one ptH.pLo ptH.sR uB
          let okMid   :=
            if qEq wL.alpha wH.alpha then true
            else
              check1DTangLeft omt aLB aHB ptL.pLo ptL.sR uB ||
              check1DTangRight omt aLB aHB ptH.pLo ptH.sL uB ||
              check1DTangKink omt aLB aHB ptL.pLo ptL.sR ptH.pLo ptH.sL uB
          okLeft && okRight && okMid
        | _, _ => false

/-- Pure-kernel batched checker for a shard of `EllU1DCert`s sharing one anchor context. -/
def checkEllU1DShard (spQ : EllSpecQ) (th0B thSbB : B48) (nR0 nSb : Nat)
    (ppfTbl : Array (QPair × B48)) (certs : List EllU1DCert) : Bool :=
  if !checkEllLorCtx48Header spQ th0B thSbB ppfTbl then false
  else
    let ctx := mkEllLorCtx48 spQ th0B thSbB nR0 nSb ppfTbl
    certs.all (checkEllU1DCert ctx)

/-! ## 4. Exact 2D `U_{b,1}` Certificate (`EllUb1Cert`) -/

/-- Compact verified summary of a single `EllUb1Cert` at anchor correlation `rAnc`:
certifies `∀ β ∈ [bLo, bHi], U_b1 rAnc Φ tau β ≤ uBound` for the `f`-channel. -/
structure Ub1Summary where
  rAnc   : QVal
  bLo    : QVal
  bHi    : QVal
  tau    : QVal
  uBound : QVal
  deriving Repr

/-- Rule for certifying `lorenzBranchG wa wb (ellPhiTilde sp) τ β α ≤ M` on `[b0, b1] × [aLo, aHi]`. -/
inductive Ub1RectRule where
  /-- Pure upper-right plane `planeH` (evaluates ONLY at `α = aHi`, ideal for `[0, α1]`!). -/
  | onlyH (w1H w2H : Ub1CornerWit)
  /-- Pure lower-left plane `planeL` (evaluates ONLY at `α = aLo`, ideal for `[α2, 1]`!). -/
  | onlyL (w1L w2L : Ub1CornerWit)
  /-- Convex combination `(1 - lam) * planeL + lam * planeH` (`lam ∈ [0, 1]`, ideal for `[α1, α2]`!). -/
  | comb (lam : QPair) (w1L w2L w1H w2H : Ub1CornerWit)
  deriving Repr

/-- One `α`-subrectangle `[aLo, aHi]` inside a `β`-strip `[b0, b1]`. -/
structure Ub1Rect where
  aLo  : QPair
  aHi  : QPair
  iLo  : Nat
  iHi  : Nat
  rule : Ub1RectRule
  deriving Repr

/-- One `β`-strip `[b0, b1] ⊆ [0, 1)` with its contiguous `α`-cover of `[0, 1]`. -/
structure Ub1Strip where
  b0    : QPair
  b1    : QPair
  iMp0  : Nat  -- ppfTbl index of (1 + b0) / 2
  iMp1  : Nat  -- ppfTbl index of (1 + b1) / 2
  iMm0  : Nat  -- ppfTbl index of (1 - b1) / 2
  iMm1  : Nat  -- ppfTbl index of (1 - b0) / 2
  rects : List Ub1Rect
  deriving Repr

/-- Complete 2-branch `U_{b,1}` certificate for `(bLo, bHi, tau, uBound)` at anchor `spQ`. -/
structure EllUb1Cert where
  bLo      : QPair
  bHi      : QPair
  tau      : QPair
  uBound   : QPair
  m1       : QPair
  m2       : QPair
  branch1  : List Ub1Strip  -- wa = (1 - r)/4, wb = (1 + r)/4
  branch2  : List Ub1Strip  -- wa = (1 + r)/4, wb = (1 - r)/4
  deriving Repr

/-- Extract `Ub1Summary` from an `EllUb1Cert` at anchor correlation `rAnc`. -/
def ellUb1CertToSummary (rAnc : QPair) (c : EllUb1Cert) : Ub1Summary :=
  ⟨qPairToQVal rAnc, qPairToQVal c.bLo, qPairToQVal c.bHi, qPairToQVal c.tau, qPairToQVal c.uBound⟩

/-- Evaluate the 4 corner values `(v00, v10, v01, v11)` of `planeL` matching `planeL_corners`. -/
def evalPlaneLCorners48 (omtHalf wa wb hdb daw aLB aHB : B48)
    (c1 c2 : EllCorner48Val) : B48 × B48 × B48 × B48 :=
  let tL := B48.mul omtHalf aLB
  let tH := B48.mul omtHalf aHB
  let g1a := B48.mul c1.gaR hdb
  let g1b := B48.mul c1.gbR daw
  let g2a := B48.mul c2.gaR hdb
  let g2b := B48.mul c2.gbR daw
  let v00 := B48.sub tL (B48.add (B48.mul wa c1.pLo) (B48.mul wb (B48.add c2.pLo g2a)))
  let v10 := B48.sub tL (B48.add (B48.mul wa (B48.add c1.pLo g1a)) (B48.mul wb c2.pLo))
  let v01 := B48.sub tH (B48.add (B48.mul wa (B48.add c1.pLo g1b)) (B48.mul wb (B48.add (B48.add c2.pLo g2a) g2b)))
  let v11 := B48.sub tH (B48.add (B48.mul wa (B48.add (B48.add c1.pLo g1a) g1b)) (B48.mul wb (B48.add c2.pLo g2b)))
  (v00, v10, v01, v11)

/-- Evaluate the 4 corner values `(u00, u10, u01, u11)` of `planeH` matching `planeH_corners`. -/
def evalPlaneHCorners48 (omtHalf wa wb hdb daw aLB aHB : B48)
    (c1 c2 : EllCorner48Val) : B48 × B48 × B48 × B48 :=
  let tL := B48.mul omtHalf aLB
  let tH := B48.mul omtHalf aHB
  let g1a := B48.mul c1.gaL hdb
  let g1b := B48.mul c1.gbL daw
  let g2a := B48.mul c2.gaL hdb
  let g2b := B48.mul c2.gbL daw
  let u00 := B48.sub tL (B48.add (B48.mul wa (B48.sub (B48.sub c1.pLo g1a) g1b)) (B48.mul wb (B48.sub c2.pLo g2b)))
  let u10 := B48.sub tL (B48.add (B48.mul wa (B48.sub c1.pLo g1b)) (B48.mul wb (B48.sub (B48.sub c2.pLo g2a) g2b)))
  let u01 := B48.sub tH (B48.add (B48.mul wa (B48.sub c1.pLo g1a)) (B48.mul wb c2.pLo))
  let u11 := B48.sub tH (B48.add (B48.mul wa c1.pLo) (B48.mul wb (B48.sub c2.pLo g2a)))
  (u00, u10, u01, u11)

/-- Check one `Ub1Rect` inside strip `st` (`mp0, mp1, mm0, mm1 ∈ (0, 1)`). -/
def checkUb1Rect (ctx : EllLorCtx48) (omtHalf wa wb mB hdb : B48)
    (mp0 mp1 mm0 mm1 : QPair) (st : Ub1Strip) (rc : Ub1Rect) : Bool :=
  if !(qPairInClosed01 rc.aLo && qPairInClosed01 rc.aHi && qLe rc.aLo rc.aHi) then false
  else
    let aLB := qToB48 rc.aLo
    let aHB := qToB48 rc.aHi
    let daw := B48.sub aHB aLB
    match rc.rule with
    | .onlyH w1H w2H =>
      if !qPairInOpen01 rc.aHi then false
      else
        match evalEllCorner48 ctx mp1 rc.aHi st.iMp1 rc.iHi w1H,
              evalEllCorner48 ctx mm1 rc.aHi st.iMm1 rc.iHi w2H with
        | some c1H, some c2H =>
          let (u00, u10, u01, u11) := evalPlaneHCorners48 omtHalf wa wb hdb daw aLB aHB c1H c2H
          B48.le u00 mB && B48.le u10 mB && B48.le u01 mB && B48.le u11 mB
        | _, _ => false
    | .onlyL w1L w2L =>
      if !qPairInOpen01 rc.aLo then false
      else
        match evalEllCorner48 ctx mp0 rc.aLo st.iMp0 rc.iLo w1L,
              evalEllCorner48 ctx mm0 rc.aLo st.iMm0 rc.iLo w2L with
        | some c1L, some c2L =>
          let (v00, v10, v01, v11) := evalPlaneLCorners48 omtHalf wa wb hdb daw aLB aHB c1L c2L
          B48.le v00 mB && B48.le v10 mB && B48.le v01 mB && B48.le v11 mB
        | _, _ => false
    | .comb lamQ w1L w2L w1H w2H =>
      if !(qPairInClosed01 lamQ && qPairInOpen01 rc.aLo && qPairInOpen01 rc.aHi) then false
      else
        match evalEllCorner48 ctx mp0 rc.aLo st.iMp0 rc.iLo w1L,
              evalEllCorner48 ctx mm0 rc.aLo st.iMm0 rc.iLo w2L,
              evalEllCorner48 ctx mp1 rc.aHi st.iMp1 rc.iHi w1H,
              evalEllCorner48 ctx mm1 rc.aHi st.iMm1 rc.iHi w2H with
        | some c1L, some c2L, some c1H, some c2H =>
          let (v00, v10, v01, v11) := evalPlaneLCorners48 omtHalf wa wb hdb daw aLB aHB c1L c2L
          let (u00, u10, u01, u11) := evalPlaneHCorners48 omtHalf wa wb hdb daw aLB aHB c1H c2H
          let lam := qToB48 lamQ
          let oml := B48.sub B48.one lam
          let c00 := B48.add (B48.mul oml v00) (B48.mul lam u00)
          let c10 := B48.add (B48.mul oml v10) (B48.mul lam u10)
          let c01 := B48.add (B48.mul oml v01) (B48.mul lam u01)
          let c11 := B48.add (B48.mul oml v11) (B48.mul lam u11)
          B48.le c00 mB && B48.le c10 mB && B48.le c01 mB && B48.le c11 mB
        | _, _, _, _ => false

/-- Verify a contiguous `α`-cover of `[cur, 1]` inside strip `st`. -/
def checkUb1RectsCover (ctx : EllLorCtx48) (omtHalf wa wb mB hdb : B48)
    (mp0 mp1 mm0 mm1 : QPair) (st : Ub1Strip) : QPair → List Ub1Rect → Bool
  | cur, [] => qLe (1, 1) cur
  | cur, rc :: rest =>
    qLe rc.aLo cur &&
    checkUb1Rect ctx omtHalf wa wb mB hdb mp0 mp1 mm0 mm1 st rc &&
    checkUb1RectsCover ctx omtHalf wa wb mB hdb mp0 mp1 mm0 mm1 st rc.aHi rest

/-- Verify one `β`-strip `[st.b0, st.b1] ⊆ [0, 1)`. -/
def checkUb1Strip (ctx : EllLorCtx48) (omtHalf wa wb mB : B48) (st : Ub1Strip) : Bool :=
  if !(qLe (0, 1) st.b0 && qLe st.b0 st.b1 && qLt st.b1 (1, 1)) then false
  else
    let mp0 := qHalf (qAdd (1, 1) st.b0)
    let mp1 := qHalf (qAdd (1, 1) st.b1)
    let mm0 := qHalf (qSub (1, 1) st.b1)
    let mm1 := qHalf (qSub (1, 1) st.b0)
    let hdb := B48.scalePow2 (B48.sub (qToB48 st.b1) (qToB48 st.b0)) (-1)
    checkUb1RectsCover ctx omtHalf wa wb mB hdb mp0 mp1 mm0 mm1 st (0, 1) st.rects

/-- Verify a contiguous `β`-strip cover of `[cur, bHi]`. -/
def checkUb1Branch (ctx : EllLorCtx48) (omtHalf wa wb mB : B48) (bHi : QPair) :
    QPair → List Ub1Strip → Bool
  | cur, [] => qLe bHi cur
  | cur, st :: rest =>
    qLe st.b0 cur &&
    checkUb1Strip ctx omtHalf wa wb mB st &&
    checkUb1Branch ctx omtHalf wa wb mB bHi st.b1 rest

/-- Pure-kernel 2-branch `U_{b,1}` checker for one `EllUb1Cert`. -/
def checkEllUb1Cert (ctx : EllLorCtx48) (c : EllUb1Cert) : Bool :=
  if !(qLe (0, 1) c.bLo && qLe c.bLo c.bHi && qLt c.bHi (1, 1) &&
       decide (0 < c.tau.2) && decide (0 < c.uBound.2) &&
       decide (0 < c.m1.2) && decide (0 < c.m2.2) &&
       qLe (qAdd c.m1 c.m2) c.uBound &&
       !c.branch1.isEmpty && !c.branch2.isEmpty) then false
  else
    let omtHalf := B48.scalePow2 (B48.sub B48.one (qToB48 c.tau)) (-1)
    checkUb1Branch ctx omtHalf ctx.wM ctx.wP (qToB48 c.m1) c.bHi c.bLo c.branch1 &&
    checkUb1Branch ctx omtHalf ctx.wP ctx.wM (qToB48 c.m2) c.bHi c.bLo c.branch2

/-- Pure-kernel batched checker for a shard of `EllUb1Cert`s sharing one anchor context. -/
def checkEllUb1Shard (spQ : EllSpecQ) (th0B thSbB : B48) (nR0 nSb : Nat)
    (ppfTbl : Array (QPair × B48)) (certs : List EllUb1Cert) : Bool :=
  if !checkEllLorCtx48Header spQ th0B thSbB ppfTbl then false
  else
    let ctx := mkEllLorCtx48 spQ th0B thSbB nR0 nSb ppfTbl
    certs.all (checkEllUb1Cert ctx)

/-! ## 5. O(log N) Unified Pointwise Cut Checker (`U1DSummary` + `Ub1Summary`) -/

/-- Check whether `Ub1Summary` `s` validly bounds `.f`-channel cut `u` on `[0, rHi] × [bLo, bHi]`:
`u.ch = .f`, `rHi ≤ s.rAnc`, `s.bLo ≤ bLo`, `bHi ≤ s.bHi`, `u.tau = s.tau`, `0 ≤ u.w`, `u.rhs` valid. -/
def summaryCoversUb1 (rHi bLo bHi : QInt) (u : LorenzCutUse) (s : Ub1Summary) : Bool :=
  match u.ch with
  | .f =>
    YuQ9.Cert.band (qLe (qIntToQVal rHi) s.rAnc)
      (YuQ9.Cert.band (qLe s.bLo (qIntToQVal bLo))
        (YuQ9.Cert.band (qLe (qIntToQVal bHi) s.bHi)
          (YuQ9.Cert.band (qEq (rpToQVal u.tau) s.tau)
            (YuQ9.Cert.band (qNonneg (rpToQVal u.w))
              (qValid (rpToQVal u.rhs))))))
  | _ => false

/-- Lexicographic comparison of two valid `QVal`s (`a < b` ⇒ `-1`, `a = b` ⇒ `0`, `a > b` ⇒ `1`). -/
def qValCmp (a b : QVal) : Int :=
  let lhs := a.num * Int.ofNat b.den
  let rhs := b.num * Int.ofNat a.den
  if lhs < rhs then -1 else if lhs == rhs then 0 else 1

/-- Compare target `(tau, mu)` against `U1DSummary` `s` (for sorted binary search; soundness does NOT depend on sort!). -/
def cmpU1DKey (tau mu : QVal) (s : U1DSummary) : Int :=
  let c1 := qValCmp tau s.tau
  if c1 != 0 then c1 else qValCmp mu s.mu

/-- Compare target `(tau, bLo, bHi)` against `Ub1Summary` `s`. -/
def cmpUb1Key (tau bLo bHi : QVal) (s : Ub1Summary) : Int :=
  let c1 := qValCmp tau s.tau
  if c1 != 0 then c1
  else
    let c2 := qValCmp bLo s.bLo
    if c2 != 0 then c2 else qValCmp bHi s.bHi

/-- Fuel-bounded O(log N) binary search over `Array α` returning ONLY an element satisfying `pred`.
Soundness holds for ANY `arr` (sorted or not): `some x → x ∈ arr.toList ∧ pred x = true`! -/
def bsearchMatchAux {α : Type} (arr : Array α) (cmp : α → Int) (pred : α → Bool) :
    Nat → Nat → Nat → Option α
  | 0, _, _ => none
  | fuel + 1, lo, hi =>
    if hi ≤ lo then none
    else
      let mid := lo + (hi - lo) / 2
      if h : mid < arr.size then
        let x := arr[mid]
        if pred x then some x
        else
          let c := cmp x
          if c < 0 then
            bsearchMatchAux arr cmp pred fuel lo mid
          else if c > 0 then
            bsearchMatchAux arr cmp pred fuel (mid + 1) hi
          else
            -- Same primary key (e.g. multiple anchors for same `(tau, mu)`): scan tiny local window!
            match bsearchMatchAux arr cmp pred fuel lo mid with
            | some y => some y
            | none => bsearchMatchAux arr cmp pred fuel (mid + 1) hi
      else
        none

def bsearchMatch {α : Type} (arr : Array α) (cmp : α → Int) (pred : α → Bool) : Option α :=
  bsearchMatchAux arr cmp pred 32 0 arr.size

/-- Check one Lorenz cut `u` against sorted `Array U1DSummary` and `Array Ub1Summary` (with `0.0` slack: `s.uBound ≤ u.rhs`). -/
def checkCutLorenzFull (u1ds : Array U1DSummary) (ub1s : Array Ub1Summary)
    (rHi bLo bHi : QInt) (u : LorenzCutUse) : Bool :=
  let muQ := YuQ9.Interior.LorenzAdapter.channelMuQ u.ch bLo bHi
  let tauQ := rpToQVal u.tau
  let rhsQ := rpToQVal u.rhs
  let pred1 := fun s => YuQ9.Cert.band (summaryCoversCut rHi bLo bHi u s) (qLe s.uBound rhsQ)
  match bsearchMatch u1ds (cmpU1DKey tauQ muQ) pred1 with
  | some _ => true
  | none =>
    match u.ch with
    | .f =>
      let predB := fun s => YuQ9.Cert.band (summaryCoversUb1 rHi bLo bHi u s) (qLe s.uBound rhsQ)
      match bsearchMatch ub1s (cmpUb1Key tauQ (qIntToQVal bLo) (qIntToQVal bHi)) predB with
      | some _ => true
      | none => false
    | _ => false

/-- Check all Lorenz cuts of one `CertLeafData` pointwise with `0.0` slack. -/
def checkLeafLorenzFull (u1ds : Array U1DSummary) (ub1s : Array Ub1Summary)
    (lf : CertLeafData) : Bool :=
  if lf.lorenz.isEmpty then true
  else
    YuQ9.Cert.band (boxDomOk lf.box.rHi lf.box.bLo lf.box.bHi)
      (lf.lorenz.all (checkCutLorenzFull u1ds ub1s lf.box.rHi lf.box.bLo lf.box.bHi))

/-- Check all leaves of a standard shard pointwise with `0.0` slack. -/
def checkShardLorenzFull (u1ds : Array U1DSummary) (ub1s : Array Ub1Summary)
    (lfs : List CertLeafData) : Bool :=
  lfs.all (checkLeafLorenzFull u1ds ub1s)

/-- Check all standard shards of a slab pointwise with `0.0` slack. -/
def checkShardsLorenzFull (u1ds : Array U1DSummary) (ub1s : Array Ub1Summary)
    (shs : List (List CertLeafData)) : Bool :=
  shs.all (checkShardLorenzFull u1ds ub1s)

/-- Check all leaves of a smooth shard pointwise with `0.0` slack. -/
def checkSmoothShardLorenzFull (u1ds : Array U1DSummary) (ub1s : Array Ub1Summary)
    (lfs : List SmoothLeafData) : Bool :=
  lfs.all fun lf => checkLeafLorenzFull u1ds ub1s lf.base

/-- Check all smooth shards of a slab pointwise with `0.0` slack. -/
def checkSmoothShardsLorenzFull (u1ds : Array U1DSummary) (ub1s : Array Ub1Summary)
    (shs : List (List SmoothLeafData)) : Bool :=
  shs.all (checkSmoothShardLorenzFull u1ds ub1s)

end YuQ9.Interior.EllAnchor

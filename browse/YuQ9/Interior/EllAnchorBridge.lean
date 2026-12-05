/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Interior.EllAnchorSound
import YuQ9.Ell.Hess.EllR0465Hess
import YuQ9.Ell.Hess.EllR0495Hess
import YuQ9.Ell.Hess.EllR0514Hess
import YuQ9.Ell.Hess.EllR0530Hess
import YuQ9.Ell.Hess.EllR0542Hess
import YuQ9.Ell.Hess.EllR0548Hess
import YuQ9.Ell.Hess.EllR0556Hess
import YuQ9.Ell.Hess.EllR0564Hess
import YuQ9.Ell.Hess.EllR0572Hess
import YuQ9.Ell.Hess.EllR05760Hess
import YuQ9.Ell.Hess.EllR0580Hess
import YuQ9.Ell.Hess.EllR05840Hess
import YuQ9.Ell.Hess.EllR0588Hess
import YuQ9.Ell.Hess.EllR05920Hess
import YuQ9.Ell.Hess.EllR0596Hess
import YuQ9.Ell.Hess.EllR06000Hess
import YuQ9.Ell.Hess.EllR0604Hess
import YuQ9.Ell.Hess.EllR06080Hess
import YuQ9.Ell.Hess.EllR0612Hess
import YuQ9.Ell.Hess.EllR06160Hess
import YuQ9.Ell.Hess.EllR0620Hess
import YuQ9.Ell.Hess.EllR06245Hess
import YuQ9.Ell.Hess.EllR0629Hess
import YuQ9.Ell.Hess.EllR06330Hess
import YuQ9.Ell.EllR0637Hess
import YuQ9.Ell.Hess.EllR06410Hess
import YuQ9.Ell.Hess.EllR0645Hess
import YuQ9.Ell.Hess.EllR06490Hess
import YuQ9.Ell.Hess.EllR0653Hess
import YuQ9.Ell.Hess.EllR06570Hess
import YuQ9.Ell.Hess.EllR0661Hess
import YuQ9.Ell.Hess.EllR06650Hess
import YuQ9.Ell.Hess.EllR0669Hess
import YuQ9.Ell.Hess.EllR06725Hess
import YuQ9.Ell.Hess.EllR0676Hess
import YuQ9.Ell.Hess.EllR06815Hess
import YuQ9.Ell.Hess.EllR0687Hess
import YuQ9.Ell.Hess.EllR06925Hess
import YuQ9.Ell.Hess.EllR0698Hess
import YuQ9.Ell.Hess.EllR07040Hess
import YuQ9.Ell.Hess.EllR0710Hess
import YuQ9.Ell.Hess.EllR07165Hess
import YuQ9.Ell.Hess.EllR0723Hess
import YuQ9.Ell.Hess.EllR07305Hess
import YuQ9.Ell.Hess.EllR0738Hess
import YuQ9.Ell.Hess.EllR07470Hess
import YuQ9.Ell.Hess.EllR0756Hess
import YuQ9.Ell.Hess.EllR0778Hess
import YuQ9.Ell.Hess.EllR0800Hess
import YuQ9.Ell.Hess.EllR0820Hess

/-!
# `YuQ9.Interior.EllAnchorBridge`: Unified Parametric Dispatch Over All 50 Certified Elliptic-Cone Anchors

Unifies ALL `50 / 50` already-compiled global 2D Hessian positivity certificates
(`YuQ9.Ell.Hess.EllR*Hess` + `YuQ9.Ell.EllR0637Hess`) into a single exact parametric interface
strictly parameterized on Track F2 Stage 2's `TwoPointValid` predicate:

- `EllAnchorId`: all `50` `phi_ell_cert_r*.json` anchors in ascending `r` order (`r0465 .. r0820`).
- `ellAnchorSpecQ` / `ellAnchorSpecReal`: exact rational & real `EllSpec` matching `phi_ell_cert_*.json` bit-for-bit.
- `ellAnchor_globalHessPos`: **100% UNCONDITIONAL** across all `50 / 50` anchors (`EllSpecValid`, `sin(πr/2) ≤ r_sb`, `EllGlobalHessPos`).
- `EllAnchorTwoPtHyp id`: `TwoPointValid (ellAnchorSpecReal id).r (ellPhiTilde (ellAnchorSpecReal id))`,
  definitionally identical to `YuQ9.Ell.twoPointValid_ellPhiTilde_of_cover`.
- `u1dSummariesValid_of_ellAnchor` & `ub1SummariesValid_of_ellAnchor`: lift any pure-kernel `B48` + `GL3`
  `checkEllU1DShard` / `checkEllUb1Shard` shard directly into `U1DSummaryValid` / `Ub1SummaryValid` with **`0.0` slack**!

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior.EllAnchor

open YuQ9.Ell
open YuQ9.Interior.LorenzAdapter (U1DSummary U1DSummaryValid)

/-- Identifier for all `50` `phi_ell_cert_r*.json` elliptic-cone anchors (ascending `r`). -/
inductive EllAnchorId where
  | r0465
  | r0495
  | r0514
  | r0530
  | r0542
  | r0548
  | r0556
  | r0564
  | r0572
  | r05760
  | r0580
  | r05840
  | r0588
  | r05920
  | r0596
  | r06000
  | r0604
  | r06080
  | r0612
  | r06160
  | r0620
  | r06245
  | r0629
  | r06330
  | r0637
  | r06410
  | r0645
  | r06490
  | r0653
  | r06570
  | r0661
  | r06650
  | r0669
  | r06725
  | r0676
  | r06815
  | r0687
  | r06925
  | r0698
  | r07040
  | r0710
  | r07165
  | r0723
  | r07305
  | r0738
  | r07470
  | r0756
  | r0778
  | r0800
  | r0820
  deriving DecidableEq, Repr

/-- Exact rational `EllSpecQ` matching `YuQ9/Ell/Hess/EllR*HessSpec.lean` & `phi_ell_cert_*.json`. -/
def ellAnchorSpecQ : EllAnchorId → EllSpecQ
  | .r0465 => EllR0465Hess_spec
  | .r0495 => EllR0495Hess_spec
  | .r0514 => EllR0514Hess_spec
  | .r0530 => EllR0530Hess_spec
  | .r0542 => EllR0542Hess_spec
  | .r0548 => EllR0548Hess_spec
  | .r0556 => EllR0556Hess_spec
  | .r0564 => EllR0564Hess_spec
  | .r0572 => EllR0572Hess_spec
  | .r05760 => EllR05760Hess_spec
  | .r0580 => EllR0580Hess_spec
  | .r05840 => EllR05840Hess_spec
  | .r0588 => EllR0588Hess_spec
  | .r05920 => EllR05920Hess_spec
  | .r0596 => EllR0596Hess_spec
  | .r06000 => EllR06000Hess_spec
  | .r0604 => EllR0604Hess_spec
  | .r06080 => EllR06080Hess_spec
  | .r0612 => EllR0612Hess_spec
  | .r06160 => EllR06160Hess_spec
  | .r0620 => EllR0620Hess_spec
  | .r06245 => EllR06245Hess_spec
  | .r0629 => EllR0629Hess_spec
  | .r06330 => EllR06330Hess_spec
  | .r0637 => EllR0637Hess_spec
  | .r06410 => EllR06410Hess_spec
  | .r0645 => EllR0645Hess_spec
  | .r06490 => EllR06490Hess_spec
  | .r0653 => EllR0653Hess_spec
  | .r06570 => EllR06570Hess_spec
  | .r0661 => EllR0661Hess_spec
  | .r06650 => EllR06650Hess_spec
  | .r0669 => EllR0669Hess_spec
  | .r06725 => EllR06725Hess_spec
  | .r0676 => EllR0676Hess_spec
  | .r06815 => EllR06815Hess_spec
  | .r0687 => EllR0687Hess_spec
  | .r06925 => EllR06925Hess_spec
  | .r0698 => EllR0698Hess_spec
  | .r07040 => EllR07040Hess_spec
  | .r0710 => EllR0710Hess_spec
  | .r07165 => EllR07165Hess_spec
  | .r0723 => EllR0723Hess_spec
  | .r07305 => EllR07305Hess_spec
  | .r0738 => EllR0738Hess_spec
  | .r07470 => EllR07470Hess_spec
  | .r0756 => EllR0756Hess_spec
  | .r0778 => EllR0778Hess_spec
  | .r0800 => EllR0800Hess_spec
  | .r0820 => EllR0820Hess_spec

/-- Real `EllSpec` for each of the `50` elliptic-cone anchors. -/
noncomputable def ellAnchorSpecReal (id : EllAnchorId) : EllSpec :=
  ellSpecQToReal (ellAnchorSpecQ id)

/-- **100% Unconditional** global 2D Hessian positivity & spec validity for ALL `50 / 50` anchors! -/
theorem ellAnchor_globalHessPos (id : EllAnchorId) :
    EllSpecValid (ellAnchorSpecReal id) ∧
    Real.sin (Real.pi * (ellAnchorSpecReal id).r / 2) ≤ (ellAnchorSpecReal id).r_sb ∧
    EllGlobalHessPos (ellAnchorSpecReal id) := by
  cases id
  · exact EllR0465Hess_globalHessPos
  · exact EllR0495Hess_globalHessPos
  · exact EllR0514Hess_globalHessPos
  · exact EllR0530Hess_globalHessPos
  · exact EllR0542Hess_globalHessPos
  · exact EllR0548Hess_globalHessPos
  · exact EllR0556Hess_globalHessPos
  · exact EllR0564Hess_globalHessPos
  · exact EllR0572Hess_globalHessPos
  · exact EllR05760Hess_globalHessPos
  · exact EllR0580Hess_globalHessPos
  · exact EllR05840Hess_globalHessPos
  · exact EllR0588Hess_globalHessPos
  · exact EllR05920Hess_globalHessPos
  · exact EllR0596Hess_globalHessPos
  · exact EllR06000Hess_globalHessPos
  · exact EllR0604Hess_globalHessPos
  · exact EllR06080Hess_globalHessPos
  · exact EllR0612Hess_globalHessPos
  · exact EllR06160Hess_globalHessPos
  · exact EllR0620Hess_globalHessPos
  · exact EllR06245Hess_globalHessPos
  · exact EllR0629Hess_globalHessPos
  · exact EllR06330Hess_globalHessPos
  · exact EllR0637Hess_globalHessPos
  · exact EllR06410Hess_globalHessPos
  · exact EllR0645Hess_globalHessPos
  · exact EllR06490Hess_globalHessPos
  · exact EllR0653Hess_globalHessPos
  · exact EllR06570Hess_globalHessPos
  · exact EllR0661Hess_globalHessPos
  · exact EllR06650Hess_globalHessPos
  · exact EllR0669Hess_globalHessPos
  · exact EllR06725Hess_globalHessPos
  · exact EllR0676Hess_globalHessPos
  · exact EllR06815Hess_globalHessPos
  · exact EllR0687Hess_globalHessPos
  · exact EllR06925Hess_globalHessPos
  · exact EllR0698Hess_globalHessPos
  · exact EllR07040Hess_globalHessPos
  · exact EllR0710Hess_globalHessPos
  · exact EllR07165Hess_globalHessPos
  · exact EllR0723Hess_globalHessPos
  · exact EllR07305Hess_globalHessPos
  · exact EllR0738Hess_globalHessPos
  · exact EllR07470Hess_globalHessPos
  · exact EllR0756Hess_globalHessPos
  · exact EllR0778Hess_globalHessPos
  · exact EllR0800Hess_globalHessPos
  · exact EllR0820Hess_globalHessPos

/-- Exact Stage-2 `TwoPointValid` seam for anchor `id` (definitionally identical to
`YuQ9.Ell.twoPointValid_ellPhiTilde_of_cover`). -/
def EllAnchorTwoPtHyp (id : EllAnchorId) : Prop :=
  TwoPointValid (ellAnchorSpecReal id).r (ellPhiTilde (ellAnchorSpecReal id))

/-- Global Stage-2 hypothesis across all `50` elliptic-cone anchors. -/
def AllEllAnchorsTwoPtHyp : Prop :=
  ∀ id : EllAnchorId, EllAnchorTwoPtHyp id

/-- Lift any pure-kernel `checkEllU1DShard` shard at anchor `id` directly into `U1DSummaryValid` (`0.0` slack). -/
theorem u1dSummariesValid_of_ellAnchor (id : EllAnchorId) (hTwoPt : EllAnchorTwoPtHyp id)
    {th0B thSbB : B48} {nR0 nSb : Nat} {ppfTbl : Array (QPair × B48)} {certs : List EllU1DCert}
    (hchk : checkEllU1DShard (ellAnchorSpecQ id) th0B thSbB nR0 nSb ppfTbl certs = true) :
    ∀ s ∈ certs.map (ellU1DCertToSummary (ellAnchorSpecQ id).r), U1DSummaryValid s := by
  obtain ⟨hsp, _, hhess⟩ := ellAnchor_globalHessPos id
  exact u1dSummariesValid_of_checkEllU1DShard hsp hhess hTwoPt hchk

/-- Lift any pure-kernel `checkEllUb1Shard` shard at anchor `id` directly into `Ub1SummaryValid` (`0.0` slack). -/
theorem ub1SummariesValid_of_ellAnchor (id : EllAnchorId) (hTwoPt : EllAnchorTwoPtHyp id)
    {th0B thSbB : B48} {nR0 nSb : Nat} {ppfTbl : Array (QPair × B48)} {certs : List EllUb1Cert}
    (hchk : checkEllUb1Shard (ellAnchorSpecQ id) th0B thSbB nR0 nSb ppfTbl certs = true) :
    ∀ s ∈ certs.map (ellUb1CertToSummary (ellAnchorSpecQ id).r), Ub1SummaryValid s := by
  obtain ⟨hsp, _, hhess⟩ := ellAnchor_globalHessPos id
  exact ub1SummariesValid_of_checkEllUb1Shard hsp hhess hTwoPt hchk

end YuQ9.Interior.EllAnchor

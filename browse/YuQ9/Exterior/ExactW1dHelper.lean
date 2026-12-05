/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Cert.FourierSound
import YuQ9.Cert.LeafPolyBridge

/-!
# `YuQ9.Exterior.ExactW1dHelper`: Zero-Rounding Exact-`ℚ` `W₁(d)` Cell Retilt Soundness

Provides exact real `ratReal` wrappers around `checkXtildeVExclLoop`, `checkXtildeExclLoop`,
`triv`, and `checkCellExcl`, eliminating the `2⁻⁹⁶` outward `Ball96` rounding loss in
`checkRetiltCell` when a cell bound equals `uGlob` identically (e.g. `1/20 = 1/20` in `C23`,
`17/250 = 17/250` in `C24`, `13/200 = 13/200` in `C33`, `20387/81920` in `C41`,
`975/4096` in `C43`).
-/

set_option autoImplicit false

namespace YuQ9.Exterior.ExactW1d

open YuHalf.Cert YuQ9.Cert.FourierEval YuQ9.Cert.FourierSound YuQ9.Fourier

/-- Exact real `x̃_V` bound from `checkXtildeVExclLoop` (zero `Ball96` retilt loss!). -/
theorem xtildeVCap_exact {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bLoQ bHiQ vLoQ vHiQ uTV : QPair}
    {tail : List XtildeVExclPanel}
    (hbLo_ok : qOk bLoQ = true) (hbHi_ok : qOk bHiQ = true)
    (hvLo_ok : qOk vLoQ = true) (hvHi_ok : qOk vHiQ = true)
    (hbLo_nn : 0 ≤ ratReal bLoQ) (hvLo_nn : 0 ≤ ratReal vLoQ)
    (hBlo : ratReal bLoQ ≤ S.β) (hBhi : S.β ≤ ratReal bHiQ)
    (hVlo : ratReal vLoQ ≤ S.v) (hVhi : S.v ≤ ratReal vHiQ)
    (hchk : (if qLe (trivXtildeVMaxQ bLoQ bHiQ vLoQ vHiQ) uTV then true
      else checkXtildeVExclLoop bLoQ bHiQ vLoQ vHiQ uTV
        (trivXtildeVMaxQ bLoQ bHiQ vLoQ vHiQ) tail) = true) :
    S.W1d + (S.v - ratReal vLoQ) ≤ ratReal uTV := by
  have htri := (trivXtildeVMaxQ_sound S hbLo_ok hbHi_ok hvLo_ok hvHi_ok hbLo_nn
    hBlo hBhi hVlo hVhi).2
  cases hq : qLe (trivXtildeVMaxQ bLoQ bHiQ vLoQ vHiQ) uTV
  · rw [hq] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    by_contra hgt
    push Not at hgt
    exact checkXtildeVExclLoop_sound S hbLo_ok hbHi_ok hvLo_ok hvHi_ok
      hbLo_nn hvLo_nn hBlo hBhi hVlo hVhi htri tail uTV hgt.le (Or.inr hgt) hchk
  · exact htri.trans (qLe_sound hq).2.2

/-- Exact real `x̃` bound from `checkXtildeExclLoop` (zero `Ball96` retilt loss!). -/
theorem xtildeCap_exact {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bLoQ bHiQ vLoQ vHiQ uT : QPair}
    {tail : List XtildeExclPanel}
    (hbLo_ok : qOk bLoQ = true) (hbHi_ok : qOk bHiQ = true)
    (hvLo_ok : qOk vLoQ = true) (hvHi_ok : qOk vHiQ = true)
    (hbLo_nn : 0 ≤ ratReal bLoQ) (hvLo_nn : 0 ≤ ratReal vLoQ)
    (hBlo : ratReal bLoQ ≤ S.β) (hBhi : S.β ≤ ratReal bHiQ)
    (hVlo : ratReal vLoQ ≤ S.v) (hVhi : S.v ≤ ratReal vHiQ)
    (hchk : (if qLe (trivXtildeMaxQ bLoQ bHiQ vLoQ vHiQ) uT then true
      else checkXtildeExclLoop bLoQ bHiQ vLoQ vHiQ uT
        (trivXtildeMaxQ bLoQ bHiQ vLoQ vHiQ) tail) = true) :
    S.W1d + 2 * ratReal bLoQ * (S.β - ratReal bLoQ) + (S.v - ratReal vLoQ) ≤ ratReal uT := by
  have htri := (trivXtildeMaxQ_sound S hbLo_ok hbHi_ok hvLo_ok hvHi_ok hBlo hBhi hVlo hVhi).2
  have hx_le : S.W1d + ((S.β ^ 2 + S.v) - (ratReal bLoQ ^ 2 + ratReal vLoQ)) ≤ ratReal uT := by
    cases hq : qLe (trivXtildeMaxQ bLoQ bHiQ vLoQ vHiQ) uT
    · rw [hq] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      by_contra hgt
      push Not at hgt
      exact checkXtildeExclLoop_sound S hbLo_ok hbHi_ok hvLo_ok hvHi_ok
        hbLo_nn hvLo_nn hBlo hBhi hVlo hVhi htri tail (xPrevQ := uT) hgt.le (Or.inr hgt) hchk
    · exact htri.trans (qLe_sound hq).2.2
  have hsq : 2 * ratReal bLoQ * (S.β - ratReal bLoQ) ≤ S.β ^ 2 - ratReal bLoQ ^ 2 := by
    nlinarith [sq_nonneg (S.β - ratReal bLoQ)]
  linarith

/-- Exact real trivial Parseval bound `W₁(d) ≤ 1 - β² - v`. -/
theorem w1d_triv_parseval {ι : Type*} [Fintype ι] [DecidableEq ι] (S : FourierSection ι) :
    S.W1d ≤ 1 - S.β ^ 2 - S.v := by
  have hbud := S.abs_Delta_le_budget
  linarith [abs_nonneg S.Delta]

/-- Exact real `W₁(d) ≤ β (1 - β)`. -/
theorem w1d_triv_b1mb {ι : Type*} [Fintype ι] [DecidableEq ι] (S : FourierSection ι) :
    S.W1d ≤ S.β * (1 - S.β) :=
  w1d_le_beta_mul_one_sub S

/-- Pure-`ℝ` retilt for `xtildeVCap` (local slope `0` in `β`, `1` in `v`). -/
theorem xtildeV_retilt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) (bLoG vLoG gBG gVG uGlob b0 b1 v0 v1 uTV : ℝ)
    (hB0 : b0 ≤ S.β) (hB1 : S.β ≤ b1) (hV0 : v0 ≤ S.v) (hV1 : S.v ≤ v1)
    (hBound : S.W1d + (S.v - v0) ≤ uTV)
    (hCorners : uTV + gBG * (b0 - bLoG) + gVG * (v0 - vLoG) +
      max gBG 0 * (b1 - b0) + max (gVG - 1) 0 * (v1 - v0) ≤ uGlob) :
    S.W1d + gBG * (S.β - bLoG) + gVG * (S.v - vLoG) ≤ uGlob := by
  have hdb : 0 ≤ S.β - b0 := by linarith
  have hdb1 : S.β - b0 ≤ b1 - b0 := by linarith
  have hdv : 0 ≤ S.v - v0 := by linarith
  have hdv1 : S.v - v0 ≤ v1 - v0 := by linarith
  have h1 : gBG * (S.β - b0) ≤ max gBG 0 * (b1 - b0) :=
    (mul_le_mul_of_nonneg_right (le_max_left gBG 0) hdb).trans
      (mul_le_mul_of_nonneg_left hdb1 (le_max_right gBG 0))
  have h2 : (gVG - 1) * (S.v - v0) ≤ max (gVG - 1) 0 * (v1 - v0) :=
    (mul_le_mul_of_nonneg_right (le_max_left (gVG - 1) 0) hdv).trans
      (mul_le_mul_of_nonneg_left hdv1 (le_max_right (gVG - 1) 0))
  linarith

/-- Pure-`ℝ` retilt for `xtildeCap` (local slope `2 * b0` in `β`, `1` in `v`). -/
theorem xtilde_retilt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) (bLoG vLoG gBG gVG uGlob b0 b1 v0 v1 uT : ℝ)
    (hB0 : b0 ≤ S.β) (hB1 : S.β ≤ b1) (hV0 : v0 ≤ S.v) (hV1 : S.v ≤ v1)
    (hBound : S.W1d + 2 * b0 * (S.β - b0) + (S.v - v0) ≤ uT)
    (hCorners : uT + gBG * (b0 - bLoG) + gVG * (v0 - vLoG) +
      max (gBG - 2 * b0) 0 * (b1 - b0) + max (gVG - 1) 0 * (v1 - v0) ≤ uGlob) :
    S.W1d + gBG * (S.β - bLoG) + gVG * (S.v - vLoG) ≤ uGlob := by
  have hdb : 0 ≤ S.β - b0 := by linarith
  have hdb1 : S.β - b0 ≤ b1 - b0 := by linarith
  have hdv : 0 ≤ S.v - v0 := by linarith
  have hdv1 : S.v - v0 ≤ v1 - v0 := by linarith
  have h1 : (gBG - 2 * b0) * (S.β - b0) ≤ max (gBG - 2 * b0) 0 * (b1 - b0) :=
    (mul_le_mul_of_nonneg_right (le_max_left (gBG - 2 * b0) 0) hdb).trans
      (mul_le_mul_of_nonneg_left hdb1 (le_max_right (gBG - 2 * b0) 0))
  have h2 : (gVG - 1) * (S.v - v0) ≤ max (gVG - 1) 0 * (v1 - v0) :=
    (mul_le_mul_of_nonneg_right (le_max_left (gVG - 1) 0) hdv).trans
      (mul_le_mul_of_nonneg_left hdv1 (le_max_right (gVG - 1) 0))
  linarith

/-- One `exact` sub-cell split: `[a, m]` and `[m, b]`. -/
theorem split_interval {x a m b : ℝ} {P : Prop}
    (hx0 : a ≤ x) (hx1 : x ≤ b)
    (hL : a ≤ x → x ≤ m → P) (hR : m ≤ x → x ≤ b → P) : P := by
  rcases le_total x m with h | h
  · exact hL hx0 h
  · exact hR h hx1

/-- `ratReal` agrees definitionally between `Base97Sound` and `FourierSound`. -/
theorem ratReal_eq (q : ℤ × ℕ) :
    YuQ9.Cert.Base97Sound.ratReal q = YuQ9.Cert.FourierSound.ratReal q := rfl

end YuQ9.Exterior.ExactW1d

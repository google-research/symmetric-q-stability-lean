/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Ell.EllTwoPtEval
import YuQ9.Ell.EllHessSound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# `YuQ9.Ell.EllTwoPtPlackett`: Soundness of Plackett Quadrature, Hints, Gradients, and Hessian

Part 1 of the soundness proof for `YuQ9/Ell/EllTwoPtEval.lean`:
1. Exact rational normalization (`qNorm`, `qAdd`, `qSub`, `qMid`, `qHalf`, `qDouble`, `qM0`,
   `qMax`, `qMin`, `qEq`).
2. Propositional equality of `sinFast`/`cosFast`/`PhiFast` with `B.sin`/`B.cos`/`B.Phi`, plus
   `Bmem_gaussPdfB` and `Bmem_tanhNonnegB`.
3. Soundness of verified quantile (`checkPpfBracket`, `checkPpfTable`, `lookupPpf`) and
   `arcsin` (`checkArcsinBracket`) brackets.
4. Exact 1D Midpoint Rule (`midpoint_rule_Icc`) and Plackett integral representation
   (`gaussOrthant_neg_sin`), proving `Bmem` for `evalPlackettPanel`, `evalPlackettTable`,
   `evalPlackettRange`, `evalGaussLambdaNegInt`, `evalEllFInt`, `evalLsbQ`, and `evalEllFQ`.
5. Soundness of `evalEllGradInt`, `evalCGradBoxQ`, `evalLsbGradBoxQ`, `evalEllJetXY`, and
   `evalEllHess` (`c * (F_aa, F_ab, F_bb)`).
-/

namespace YuQ9.Ell

open Set Filter MeasureTheory YuHalf.Cert
open scoped Topology

/-! ## 1. Normalized Exact Rational Arithmetic Semantics -/

lemma qNorm_den_pos (n : Int) {d : Nat} (hd : 0 < d) : 0 < (qNorm n d).2 := by
  unfold qNorm
  have hd0 : (d == 0) = false := beq_false_of_ne (Nat.ne_of_gt hd)
  rw [hd0]; simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs with hg
  · exact hd
  · have hgpos : 0 < Nat.gcd n.natAbs d := Nat.gcd_pos_of_pos_right n.natAbs hd
    exact Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)) hgpos

theorem qNorm_toReal (n : Int) {d : Nat} (hd : 0 < d) :
    qToReal (qNorm n d) = (n : ℝ) / (d : ℝ) := by
  unfold qNorm
  have hd0 : (d == 0) = false := beq_false_of_ne (Nat.ne_of_gt hd)
  rw [hd0]; simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs with hg
  · rfl
  · unfold qToReal
    dsimp only
    set g := Nat.gcd n.natAbs d
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_right n.natAbs hd
    have hgr : (g : ℝ) ≠ 0 := by exact_mod_cast hgpos.ne'
    have hdg : d / g * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_right n.natAbs d)
    have hng_dvd : (g : ℤ) ∣ n := Int.natCast_dvd.mpr (Nat.gcd_dvd_left n.natAbs d)
    have hng : n / (g : ℤ) * (g : ℤ) = n := Int.ediv_mul_cancel hng_dvd
    have hdg_r : ((d / g : ℕ) : ℝ) * (g : ℝ) = (d : ℝ) := by exact_mod_cast hdg
    have hng_r : ((n / (g : ℤ) : ℤ) : ℝ) * (g : ℝ) = (n : ℝ) := by exact_mod_cast hng
    have hdg_pos : (0 : ℝ) < ((d / g : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)) hgpos
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    rw [div_eq_div_iff hdg_pos.ne' hd_pos.ne']
    calc ((n / (g : ℤ) : ℤ) : ℝ) * (d : ℝ)
        = ((n / (g : ℤ) : ℤ) : ℝ) * (((d / g : ℕ) : ℝ) * (g : ℝ)) := by rw [hdg_r]
      _ = (((n / (g : ℤ) : ℤ) : ℝ) * (g : ℝ)) * ((d / g : ℕ) : ℝ) := by ring
      _ = (n : ℝ) * ((d / g : ℕ) : ℝ) := by rw [hng_r]

lemma qAdd_den_pos {a b : QPair} (ha : 0 < a.2) (hb : 0 < b.2) : 0 < (qAdd a b).2 :=
  qNorm_den_pos _ (Nat.mul_pos ha hb)

lemma qSub_den_pos {a b : QPair} (ha : 0 < a.2) (hb : 0 < b.2) : 0 < (qSub a b).2 :=
  qNorm_den_pos _ (Nat.mul_pos ha hb)

lemma qMid_den_pos {a b : QPair} (ha : 0 < a.2) (hb : 0 < b.2) : 0 < (qMid a b).2 :=
  qNorm_den_pos _ (Nat.mul_pos (Nat.mul_pos (by omega) ha) hb)

lemma qHalf_den_pos {a : QPair} (ha : 0 < a.2) : 0 < (qHalf a).2 :=
  qNorm_den_pos _ (Nat.mul_pos (by omega) ha)

lemma qDouble_den_pos {a : QPair} (ha : 0 < a.2) : 0 < (qDouble a).2 :=
  qNorm_den_pos _ ha

lemma qMax_den_pos {a b : QPair} (ha : 0 < a.2) (hb : 0 < b.2) : 0 < (qMax a b).2 := by
  unfold qMax; split_ifs <;> assumption

lemma qMin_den_pos {a b : QPair} (ha : 0 < a.2) (hb : 0 < b.2) : 0 < (qMin a b).2 := by
  unfold qMin; split_ifs <;> assumption

lemma qM0_den_pos (a b : QPair) : 0 < (qM0 a b).2 := by
  unfold qM0; dsimp only
  split_ifs with h
  · unfold qLe at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2
  · omega

theorem qAdd_toReal {a b : QPair} (ha : 0 < a.2) (hb : 0 < b.2) :
    qToReal (qAdd a b) = qToReal a + qToReal b := by
  unfold qAdd
  rw [qNorm_toReal _ (Nat.mul_pos ha hb)]
  unfold qToReal
  have ha' : (a.2 : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b.2 : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  simp only [Int.ofNat_eq_natCast]; push_cast; field_simp [ha', hb']

theorem qSub_toReal {a b : QPair} (ha : 0 < a.2) (hb : 0 < b.2) :
    qToReal (qSub a b) = qToReal a - qToReal b := by
  unfold qSub
  rw [qNorm_toReal _ (Nat.mul_pos ha hb)]
  unfold qToReal
  have ha' : (a.2 : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b.2 : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  simp only [Int.ofNat_eq_natCast]; push_cast; field_simp [ha', hb']

theorem qMid_toReal {a b : QPair} (ha : 0 < a.2) (hb : 0 < b.2) :
    qToReal (qMid a b) = (qToReal a + qToReal b) / 2 := by
  unfold qMid
  rw [qNorm_toReal _ (Nat.mul_pos (Nat.mul_pos (by omega) ha) hb)]
  unfold qToReal
  have ha' : (a.2 : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b.2 : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  simp only [Int.ofNat_eq_natCast]; push_cast; field_simp [ha', hb']

theorem qHalf_toReal {a : QPair} (ha : 0 < a.2) :
    qToReal (qHalf a) = qToReal a / 2 := by
  unfold qHalf
  rw [qNorm_toReal _ (Nat.mul_pos (by omega) ha)]
  unfold qToReal
  have ha' : (a.2 : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  push_cast; field_simp [ha']

theorem qDouble_toReal {a : QPair} (ha : 0 < a.2) :
    qToReal (qDouble a) = 2 * qToReal a := by
  unfold qDouble
  rw [qNorm_toReal _ ha]
  unfold qToReal
  push_cast; ring

theorem qMax_toReal {a b : QPair} (ha : 0 < a.2) (hb : 0 < b.2) :
    qToReal (qMax a b) = max (qToReal a) (qToReal b) := by
  rcases a with ⟨n1, d1⟩; rcases b with ⟨n2, d2⟩
  unfold qMax
  cases h : qLe (n1, d1) (n2, d2)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold qLe at h; dsimp only at h
    have hd1 : decide (0 < d1) = true := decide_eq_true ha
    have hd2 : decide (0 < d2) = true := decide_eq_true hb
    rw [hd1, hd2] at h
    simp only [Bool.true_and, decide_eq_false_iff_not, not_le] at h
    have hgt : qToReal (n2, d2) < qToReal (n1, d1) := by
      unfold qToReal
      have hd1r : (0 : ℝ) < d1 := by exact_mod_cast ha
      have hd2r : (0 : ℝ) < d2 := by exact_mod_cast hb
      rw [div_lt_div_iff₀ hd2r hd1r]
      exact_mod_cast h
    exact (max_eq_left hgt.le).symm
  · simp only [↓reduceIte]
    exact (max_eq_right (qPairLe_sound h)).symm

theorem qMin_toReal {a b : QPair} (ha : 0 < a.2) (hb : 0 < b.2) :
    qToReal (qMin a b) = min (qToReal a) (qToReal b) := by
  rcases a with ⟨n1, d1⟩; rcases b with ⟨n2, d2⟩
  unfold qMin
  cases h : qLe (n1, d1) (n2, d2)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold qLe at h; dsimp only at h
    have hd1 : decide (0 < d1) = true := decide_eq_true ha
    have hd2 : decide (0 < d2) = true := decide_eq_true hb
    rw [hd1, hd2] at h
    simp only [Bool.true_and, decide_eq_false_iff_not, not_le] at h
    have hgt : qToReal (n2, d2) < qToReal (n1, d1) := by
      unfold qToReal
      have hd1r : (0 : ℝ) < d1 := by exact_mod_cast ha
      have hd2r : (0 : ℝ) < d2 := by exact_mod_cast hb
      rw [div_lt_div_iff₀ hd2r hd1r]
      exact_mod_cast h
    exact (min_eq_right hgt.le).symm
  · simp only [↓reduceIte]
    exact (min_eq_left (qPairLe_sound h)).symm

theorem qPairEq_sound {a b : QPair} (h : qEq a b = true) : qToReal a = qToReal b := by
  unfold qEq at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ha, hb⟩, heq⟩ := h
  unfold qToReal
  have ha' : (a.2 : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b.2 : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [div_eq_div_iff ha' hb']
  exact_mod_cast heq

theorem qM0_toReal {a b : QPair} (ha : 0 < a.2) (hb : 0 < b.2) :
    qToReal (qM0 a b) = max 0 (qToReal a + qToReal b - 1) := by
  unfold qM0; dsimp only
  set s := qSub (qAdd a b) (1, 1)
  have hs_den : 0 < s.2 := qSub_den_pos (qAdd_den_pos ha hb) (by omega)
  have hs_r : qToReal s = qToReal a + qToReal b - 1 := by
    dsimp [s]; rw [qSub_toReal (qAdd_den_pos ha hb) (by omega), qAdd_toReal ha hb]
    unfold qToReal; norm_num
  cases h : qLe (0, 1) s
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rcases s with ⟨sn, sd⟩
    unfold qLe at h; dsimp only at h
    have hsd : decide (0 < sd) = true := decide_eq_true hs_den
    rw [hsd] at h
    simp only [Nat.lt_one_iff, decide_true, Bool.true_and, Int.ofNat_eq_natCast, Nat.cast_one,
      mul_one, zero_mul, decide_eq_false_iff_not, not_le] at h
    have hneg : qToReal (sn, sd) < 0 := by
      unfold qToReal
      exact div_neg_of_neg_of_pos (by exact_mod_cast h) (by exact_mod_cast hs_den)
    rw [← hs_r]
    unfold qToReal; norm_num; exact hneg.le
  · simp only [↓reduceIte]
    have hnn : 0 ≤ qToReal s := by
      have h1 := qPairLe_sound h
      unfold qToReal at h1; norm_num at h1; exact h1
    rw [hs_r] at hnn ⊢
    exact (max_eq_right hnn).symm

/-! ## 2. Soundness of `sinFast`, `cosFast`, `PhiFast`, `gaussPdfB`, `tanhNonnegB` -/

theorem cosHornerPlain_eq (w : B) : ∀ (k : Nat) (acc : B),
    cosHornerPlain w k acc = B.cosHorner w k acc
  | 0, _ => rfl
  | k + 1, acc => by
    unfold cosHornerPlain B.cosHorner; rw [B.withStrict_eq]; exact cosHornerPlain_eq w k _

theorem sinHornerPlain_eq (w : B) : ∀ (k : Nat) (acc : B),
    sinHornerPlain w k acc = B.sinHorner w k acc
  | 0, _ => rfl
  | k + 1, acc => by
    unfold sinHornerPlain B.sinHorner; rw [B.withStrict_eq]; exact sinHornerPlain_eq w k _

theorem cosSmallFast_eq (r : B) : cosSmallFast r = B.cosSmall r := by
  unfold cosSmallFast B.cosSmall; dsimp only; rw [cosHornerPlain_eq]

theorem sinSmallFast_eq (r : B) : sinSmallFast r = B.sinSmall r := by
  unfold sinSmallFast B.sinSmall; dsimp only; rw [sinHornerPlain_eq]

theorem sinFast_eq (a : B) : sinFast a = B.sin a := by
  unfold sinFast B.sin
  dsimp only
  cases band (B.negTwo.le (a.sub ((B.ofInt a.quadHintK).mul B.halfPiBall)))
      ((a.sub ((B.ofInt a.quadHintK).mul B.halfPiBall)).le B.two)
  · rfl
  · simp only [↓reduceIte, bsel_true, sinSmallFast_eq, cosSmallFast_eq]; rfl

theorem cosFast_eq (a : B) : cosFast a = B.cos a := by
  unfold cosFast B.cos
  dsimp only
  cases band (B.negTwo.le (a.sub ((B.ofInt a.quadHintK).mul B.halfPiBall)))
      ((a.sub ((B.ofInt a.quadHintK).mul B.halfPiBall)).le B.two)
  · rfl
  · simp only [↓reduceIte, bsel_true, sinSmallFast_eq, cosSmallFast_eq]; rfl

theorem Bmem_sinFast {a : B} {x : ℝ} (ha : Bmem a x) : Bmem (sinFast a) (Real.sin x) := by
  rw [sinFast_eq]; exact Bmem_sin ha

theorem Bmem_cosFast {a : B} {x : ℝ} (ha : Bmem a x) : Bmem (cosFast a) (Real.cos x) := by
  rw [cosFast_eq]; exact Bmem_cos ha

theorem erfIntHornerPlain_eq (w : B) : ∀ (k : Nat) (acc : B),
    erfIntHornerPlain w k acc = B.erfIntExtHorner w k acc
  | 0, _ => rfl
  | k + 1, acc => by
    unfold erfIntHornerPlain B.erfIntExtHorner; rw [B.withStrict_eq]; exact erfIntHornerPlain_eq w k _

theorem erfIntSeriesFast_eq (p : B) (n pad : Nat) :
    erfIntSeriesFast p n pad = B.erfIntSeries p n pad := by
  unfold erfIntSeriesFast B.erfIntSeries; dsimp only; rw [erfIntHornerPlain_eq]

theorem erfcAsympHornerPlain_eq (z : B) : ∀ (k : Nat) (acc : B),
    erfcAsympHornerPlain z k acc = B.erfcAsympHorner z k acc
  | 0, _ => rfl
  | k + 1, acc => by
    unfold erfcAsympHornerPlain B.erfcAsympHorner; rw [B.withStrict_eq]
    exact erfcAsympHornerPlain_eq z k _

theorem erfcNonnegPtFast_eq (p : B) : erfcNonnegPtFast p = B.erfcNonnegPt p := by
  unfold erfcNonnegPtFast B.erfcNonnegPt
  cases hnn : B.nonneg p
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bsel_true]
    cases hz : B.exactEq p B.zero
    · simp only [Bool.false_eq_true, ↓reduceIte, bsel_false]
      cases h2 : B.le p B.two
      · simp only [Bool.false_eq_true, ↓reduceIte, bsel_false]
        cases h3 : B.le p B.three
        · simp only [Bool.false_eq_true, ↓reduceIte, bsel_false]
          cases h92 : B.le p B.nineHalves
          · simp only [Bool.false_eq_true, ↓reduceIte, bsel_false]
            cases h9 : B.le B.nine p
            · simp only [Bool.false_eq_true, ↓reduceIte, bsel_false]
              cases hpos : B.pos p
              · rfl
              · simp only [↓reduceIte, bsel_true, erfcAsympHornerPlain_eq]
            · rfl
          · simp only [↓reduceIte, bsel_true, erfIntSeriesFast_eq]
        · simp only [↓reduceIte, bsel_true, erfIntSeriesFast_eq]
      · simp only [↓reduceIte, bsel_true, erfIntSeriesFast_eq]
    · rfl

theorem erfcPtFast_eq (p : B) : erfcPtFast p = B.erfcPt p := by
  unfold erfcPtFast B.erfcPt
  cases B.nonneg p
  · cases B.nonpos p <;> simp [bsel, erfcNonnegPtFast_eq]
  · simp [bsel, erfcNonnegPtFast_eq]

theorem erfcFast_eq (a : B) : erfcFast a = B.erfc a := by
  unfold erfcFast B.erfc
  cases Nat.beq a.R 0 <;> simp [bsel, erfcPtFast_eq]

theorem PhiFast_eq (a : B) : PhiFast a = B.Phi a := by
  unfold PhiFast B.Phi; rw [erfcFast_eq]

theorem Bmem_PhiFast {a : B} {x : ℝ} (ha : Bmem a x) : Bmem (PhiFast a) (gaussCdf x) := by
  rw [PhiFast_eq]; exact Bmem_Phi ha

theorem Bmem_invSqrt2PiLit : Bmem invSqrt2PiLit (1 / Real.sqrt (2 * Real.pi)) := by
  rw [invSqrt2PiLit_eq]
  have h := Bmem_div Bmem_invSqrtPiBall Bmem_sqrt2Ball
  have heq : (Real.sqrt Real.pi)⁻¹ / Real.sqrt 2 = 1 / Real.sqrt (2 * Real.pi) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Real.pi]
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [h2, hpi]
  rwa [heq] at h

theorem Bmem_gaussPdfB {a : B} {x : ℝ} (ha : Bmem a x) : Bmem (gaussPdfB a) (gaussPdf x) := by
  unfold gaussPdfB gaussPdf
  have h1 : Bmem (B.scalePow2 (B.sq a) (-1)) (x ^ 2 / 2) := by
    have h := Bmem_scalePow2 (Bmem_sq ha) (-1)
    rwa [show x ^ 2 * (2 : ℝ) ^ (-1 : Int) = x ^ 2 / 2 by norm_num; ring] at h
  have h2 : Bmem (B.neg (B.scalePow2 (B.sq a) (-1))) (-(x ^ 2) / 2) := by
    have h := Bmem_neg h1
    rwa [show -(x ^ 2 / 2) = -(x ^ 2) / 2 by ring] at h
  exact Bmem_mul Bmem_invSqrt2PiLit (Bmem_exp16 h2)

theorem Bmem_tanhNonnegB {a : B} {z : ℝ} (ha : Bmem a z) :
    Bmem (tanhNonnegB a) (Real.tanh z) := by
  unfold tanhNonnegB
  have h2z : Bmem (B.scalePow2 a 1) (2 * z) := by
    have h := Bmem_scalePow2 ha 1
    rwa [show z * (2 : ℝ) ^ (1 : Int) = 2 * z by norm_num; ring] at h
  have he := Bmem_exp16 h2z
  have hdiv := Bmem_div (Bmem_sub he Bmem_one) (Bmem_add he Bmem_one)
  have htanh : (Real.exp (2 * z) - 1) / (Real.exp (2 * z) + 1) = Real.tanh z := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hpos : Real.exp z ≠ 0 := (Real.exp_pos z).ne'
    have h2 : Real.exp (2 * z) = Real.exp z * Real.exp z := by
      rw [← Real.exp_add]; congr 1; ring
    have hneg : Real.exp (-z) = (Real.exp z)⁻¹ := Real.exp_neg z
    rw [h2, hneg]
    field_simp [hpos]
  rwa [htanh] at hdiv

/-! ## 3. Verified Quantile (`ppf`) and `arcsin` Bracket Soundness -/

theorem checkPpfBracket_sound {uB xB : B} {u : ℝ} (hu : Bmem uB u)
    (hu0 : 0 < u) (hu1 : u < 1) (h : checkPpfBracket uB xB = true) :
    Bmem xB (gaussInv u) := by
  unfold checkPpfBracket at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hxok, hlo⟩, hhi⟩ := h
  have h1 : gaussCdf xB.lbOf ≤ u := B.le_sound hlo (Bmem_PhiFast (Bmem_lowerBall_lbOf xB)) hu
  have h2 : u ≤ gaussCdf xB.ubOf := B.le_sound hhi hu (Bmem_PhiFast (Bmem_upperBall_ubOf xB))
  rw [← gaussCdf_gaussInv hu0 hu1] at h1 h2
  have hx1 : xB.lbOf ≤ gaussInv u := strictMono_gaussCdf.le_iff_le.mp h1
  have hx2 : gaussInv u ≤ xB.ubOf := strictMono_gaussCdf.le_iff_le.mp h2
  exact Bmem_of_Bin ((Bin_iff_Icc xB (gaussInv u)).mpr ⟨hx1, hx2⟩)

theorem checkPpfTableAux_sound (tbl : Array (QPair × B)) :
    ∀ k : Nat, checkPpfTableAux tbl k = true →
      ∀ i : Nat, (hi : i < k) → (hsz : i < tbl.size) →
        0 < qToReal tbl[i].1 ∧ qToReal tbl[i].1 < 1 ∧
        Bmem tbl[i].2 (gaussInv (qToReal tbl[i].1))
  | 0, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | k + 1, h, i, hi, hsz => by
    unfold checkPpfTableAux at h
    dsimp only at h
    split_ifs at h with hk hok
    · simp only [Bool.and_eq_true] at hok
      obtain ⟨⟨h0, h1⟩, hbr⟩ := hok
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · exact checkPpfTableAux_sound tbl k h i hlt hsz
      · have hu0 : 0 < qToReal tbl[i].1 := by
          have := qLt_sound h0; unfold qToReal at this; norm_num at this; exact this
        have hu1 : qToReal tbl[i].1 < 1 := by
          have := qLt_sound h1; unfold qToReal at this; norm_num at this; exact this
        exact ⟨hu0, hu1, checkPpfBracket_sound (Bmem_qToB tbl[i].1) hu0 hu1 hbr⟩

theorem lookupPpf_sound {tbl : Array (QPair × B)} (htbl : checkPpfTable tbl = true)
    {idx : Nat} {q : QPair} {xB : B} (hlook : lookupPpf tbl idx q = some xB) :
    0 < qToReal q ∧ qToReal q < 1 ∧ Bmem xB (gaussInv (qToReal q)) := by
  unfold lookupPpf at hlook
  dsimp only at hlook
  split_ifs at hlook with hi heq
  · injection hlook with hxb
    subst hxb
    have hq := qPairEq_sound heq
    have hent := checkPpfTableAux_sound tbl tbl.size htbl idx hi hi
    rwa [hq] at hent

theorem checkArcsinBracket_sound {rhoB thB : B} {ρ : ℝ} (hρ : Bmem rhoB ρ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (h : checkArcsinBracket rhoB thB = true) :
    0 ≤ thB.lbOf ∧ thB.ubOf < Real.pi / 2 ∧ Bmem thB (Real.arcsin ρ) := by
  unfold checkArcsinBracket at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hthok, hnn⟩, hlt⟩, hlo⟩, hhi⟩ := h
  have hlb_nn : 0 ≤ thB.lbOf :=
    B.nonneg_sound hnn (Bmem_of_Bin ((Bin_iff_Icc thB thB.lbOf).mpr
      ⟨le_rfl, by unfold B.lbOf B.ubOf B.rad; linarith [show (0 : ℝ) ≤ (thB.R : ℝ) / 2 ^ 96 by positivity]⟩))
  have hub_lt : thB.ubOf < Real.pi / 2 :=
    B.lt_sound hlt (Bmem_of_Bin ((Bin_iff_Icc thB thB.ubOf).mpr
      ⟨by unfold B.lbOf B.ubOf B.rad; linarith [show (0 : ℝ) ≤ (thB.R : ℝ) / 2 ^ 96 by positivity], le_rfl⟩))
      Bmem_halfPiBall
  have hrad_nn : 0 ≤ thB.rad := by unfold B.rad; positivity
  have hlb_le_ub : thB.lbOf ≤ thB.ubOf := by unfold B.lbOf B.ubOf; linarith
  have hsin1 : Real.sin thB.lbOf ≤ ρ := B.le_sound hlo (Bmem_sinFast (Bmem_lowerBall_lbOf thB)) hρ
  have hsin2 : ρ ≤ Real.sin thB.ubOf := B.le_sound hhi hρ (Bmem_sinFast (Bmem_upperBall_ubOf thB))
  have hasin_mem : Real.arcsin ρ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.arcsin_nonneg.mpr hρ0, Real.pi_pos], Real.arcsin_le_pi_div_two ρ⟩
  have hlb_mem : thB.lbOf ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith⟩
  have hub_mem : thB.ubOf ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], hub_lt.le⟩
  have hsin_eq : Real.sin (Real.arcsin ρ) = ρ := Real.sin_arcsin (by linarith) hρ1.le
  rw [← hsin_eq] at hsin1 hsin2
  have h1 : thB.lbOf ≤ Real.arcsin ρ := (Real.strictMonoOn_sin.le_iff_le hlb_mem hasin_mem).mp hsin1
  have h2 : Real.arcsin ρ ≤ thB.ubOf := (Real.strictMonoOn_sin.le_iff_le hasin_mem hub_mem).mp hsin2
  exact ⟨hlb_nn, hub_lt, Bmem_of_Bin ((Bin_iff_Icc thB (Real.arcsin ρ)).mpr ⟨h1, h2⟩)⟩

/-! ## 4. Exact 1D Midpoint Rule and Plackett Integral Representation -/

/-- **Exact 1D Midpoint Rule**: for any `C²` function `g` on `[t₀, t₁]` (`t₀ ≤ t₁`) with
`L ≤ g''(t) ≤ U` on `[t₀, t₁]`,
`h * g(t_m) + (h³ / 24) * L ≤ ∫ t in t₀..t₁, g t ≤ h * g(t_m) + (h³ / 24) * U`. -/
theorem midpoint_rule_Icc {g g' g'' : ℝ → ℝ} {t₀ t₁ L U : ℝ} (hle : t₀ ≤ t₁)
    (hg : ∀ t ∈ Icc t₀ t₁, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Icc t₀ t₁, HasDerivAt g' (g'' t) t)
    (hL : ∀ t ∈ Icc t₀ t₁, L ≤ g'' t)
    (hU : ∀ t ∈ Icc t₀ t₁, g'' t ≤ U) :
    let h := t₁ - t₀
    let tm := (t₀ + t₁) / 2
    h * g tm + h ^ 3 / 24 * L ≤ ∫ t in t₀..t₁, g t ∧
    ∫ t in t₀..t₁, g t ≤ h * g tm + h ^ 3 / 24 * U := by
  dsimp only
  set h := t₁ - t₀
  set tm := (t₀ + t₁) / 2
  have htm : tm ∈ Icc t₀ t₁ := ⟨by dsimp [tm]; linarith, by dsimp [tm]; linarith⟩
  have hcont_g : ContinuousOn g (Icc t₀ t₁) :=
    fun t ht => (hg t ht).continuousAt.continuousWithinAt
  -- Compare `g` against quadratic polynomials `P_C(t) = g(tm) + g'(tm)*(t - tm) + (C/2)*(t - tm)^2`.
  have hquad_lo : ∀ t ∈ Icc t₀ t₁,
      g tm + g' tm * (t - tm) + L / 2 * (t - tm) ^ 2 ≤ g t := by
    let D : ℝ → ℝ := fun t => g t - (g tm + g' tm * (t - tm) + L / 2 * (t - tm) ^ 2)
    let D' : ℝ → ℝ := fun t => g' t - g' tm - L * (t - tm)
    have hD : ∀ t ∈ Icc t₀ t₁, HasDerivAt D (D' t) t := fun t ht => by
      have hp : HasDerivAt (fun s => g tm + g' tm * (s - tm) + L / 2 * (s - tm) ^ 2)
          (g' tm + L * (t - tm)) t := by
        have h1 : HasDerivAt (fun s => s - tm) 1 t := (hasDerivAt_id t).sub_const tm
        have h2 : HasDerivAt (fun s => g' tm * (s - tm)) (g' tm * 1) t := h1.const_mul (g' tm)
        have h3 : HasDerivAt (fun s => (s - tm) ^ 2) (2 * (t - tm)) t := by
          have h := (hasDerivAt_pow 2 (t - tm)).comp t h1
          exact h.congr_deriv (by norm_num)
        have h4 : HasDerivAt (fun s => L / 2 * (s - tm) ^ 2) (L / 2 * (2 * (t - tm))) t :=
          h3.const_mul (L / 2)
        exact (((hasDerivAt_const t (g tm)).add h2).add h4).congr_deriv (by ring)
      exact ((hg t ht).sub hp).congr_deriv (by dsimp [D']; ring)
    have hD' : ∀ t ∈ Icc t₀ t₁, HasDerivAt D' (g'' t - L) t := fun t ht => by
      have h1 : HasDerivAt (fun s => L * (s - tm)) (L * 1) t :=
        ((hasDerivAt_id t).sub_const tm).const_mul L
      exact (((hg' t ht).sub_const (g' tm)).sub h1).congr_deriv (by ring)
    have hD'_mono : MonotoneOn D' (Icc t₀ t₁) :=
      monotoneOn_of_deriv_nonneg (convex_Icc t₀ t₁)
        (fun t ht => (hD' t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hD' t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht' := interior_subset ht
          rw [(hD' t ht').deriv]; linarith [hL t ht'])
    have hD'tm : D' tm = 0 := by dsimp [D']; ring
    have hDtm : D tm = 0 := by dsimp [D]; ring
    intro t ht
    rcases le_total tm t with hmt | htm_le
    · have hmono : MonotoneOn D (Icc tm t₁) :=
        monotoneOn_of_deriv_nonneg (convex_Icc tm t₁)
          (fun s hs => (hD s ⟨le_trans htm.1 hs.1, hs.2⟩).continuousAt.continuousWithinAt)
          (fun s hs => (hD s ⟨le_trans htm.1 (interior_subset hs).1, (interior_subset hs).2⟩).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            have hs' := interior_subset hs
            have hmem : s ∈ Icc t₀ t₁ := ⟨le_trans htm.1 hs'.1, hs'.2⟩
            rw [(hD s hmem).deriv]; linarith [hD'_mono htm hmem hs'.1])
      have := hmono ⟨le_rfl, htm.2⟩ ⟨hmt, ht.2⟩ hmt
      dsimp [D] at this; linarith [hDtm]
    · have hanti : AntitoneOn D (Icc t₀ tm) :=
        antitoneOn_of_deriv_nonpos (convex_Icc t₀ tm)
          (fun s hs => (hD s ⟨hs.1, le_trans hs.2 htm.2⟩).continuousAt.continuousWithinAt)
          (fun s hs => (hD s ⟨(interior_subset hs).1, le_trans (interior_subset hs).2 htm.2⟩).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            have hs' := interior_subset hs
            have hmem : s ∈ Icc t₀ t₁ := ⟨hs'.1, le_trans hs'.2 htm.2⟩
            rw [(hD s hmem).deriv]; linarith [hD'_mono hmem htm hs'.2])
      have := hanti ⟨ht.1, htm_le⟩ ⟨htm.1, le_rfl⟩ htm_le
      dsimp [D] at this; linarith [hDtm]
  have hquad_hi : ∀ t ∈ Icc t₀ t₁,
      g t ≤ g tm + g' tm * (t - tm) + U / 2 * (t - tm) ^ 2 := by
    let D : ℝ → ℝ := fun t => (g tm + g' tm * (t - tm) + U / 2 * (t - tm) ^ 2) - g t
    let D' : ℝ → ℝ := fun t => g' tm + U * (t - tm) - g' t
    have hD : ∀ t ∈ Icc t₀ t₁, HasDerivAt D (D' t) t := fun t ht => by
      have hp : HasDerivAt (fun s => g tm + g' tm * (s - tm) + U / 2 * (s - tm) ^ 2)
          (g' tm + U * (t - tm)) t := by
        have h1 : HasDerivAt (fun s => s - tm) 1 t := (hasDerivAt_id t).sub_const tm
        have h2 : HasDerivAt (fun s => g' tm * (s - tm)) (g' tm * 1) t := h1.const_mul (g' tm)
        have h3 : HasDerivAt (fun s => (s - tm) ^ 2) (2 * (t - tm)) t := by
          have h := (hasDerivAt_pow 2 (t - tm)).comp t h1
          exact h.congr_deriv (by norm_num)
        have h4 : HasDerivAt (fun s => U / 2 * (s - tm) ^ 2) (U / 2 * (2 * (t - tm))) t :=
          h3.const_mul (U / 2)
        exact (((hasDerivAt_const t (g tm)).add h2).add h4).congr_deriv (by ring)
      exact (hp.sub (hg t ht))
    have hD' : ∀ t ∈ Icc t₀ t₁, HasDerivAt D' (U - g'' t) t := fun t ht => by
      have h1 : HasDerivAt (fun s => U * (s - tm)) (U * 1) t :=
        ((hasDerivAt_id t).sub_const tm).const_mul U
      exact (((hasDerivAt_const t (g' tm)).add h1).sub (hg' t ht)).congr_deriv (by ring)
    have hD'_mono : MonotoneOn D' (Icc t₀ t₁) :=
      monotoneOn_of_deriv_nonneg (convex_Icc t₀ t₁)
        (fun t ht => (hD' t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hD' t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht' := interior_subset ht
          rw [(hD' t ht').deriv]; linarith [hU t ht'])
    have hD'tm : D' tm = 0 := by dsimp [D']; ring
    have hDtm : D tm = 0 := by dsimp [D]; ring
    intro t ht
    rcases le_total tm t with hmt | htm_le
    · have hmono : MonotoneOn D (Icc tm t₁) :=
        monotoneOn_of_deriv_nonneg (convex_Icc tm t₁)
          (fun s hs => (hD s ⟨le_trans htm.1 hs.1, hs.2⟩).continuousAt.continuousWithinAt)
          (fun s hs => (hD s ⟨le_trans htm.1 (interior_subset hs).1, (interior_subset hs).2⟩).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            have hs' := interior_subset hs
            have hmem : s ∈ Icc t₀ t₁ := ⟨le_trans htm.1 hs'.1, hs'.2⟩
            rw [(hD s hmem).deriv]; linarith [hD'_mono htm hmem hs'.1])
      have := hmono ⟨le_rfl, htm.2⟩ ⟨hmt, ht.2⟩ hmt
      dsimp [D] at this; linarith [hDtm]
    · have hanti : AntitoneOn D (Icc t₀ tm) :=
        antitoneOn_of_deriv_nonpos (convex_Icc t₀ tm)
          (fun s hs => (hD s ⟨hs.1, le_trans hs.2 htm.2⟩).continuousAt.continuousWithinAt)
          (fun s hs => (hD s ⟨(interior_subset hs).1, le_trans (interior_subset hs).2 htm.2⟩).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            have hs' := interior_subset hs
            have hmem : s ∈ Icc t₀ t₁ := ⟨hs'.1, le_trans hs'.2 htm.2⟩
            rw [(hD s hmem).deriv]; linarith [hD'_mono hmem htm hs'.2])
      have := hanti ⟨ht.1, htm_le⟩ ⟨htm.1, le_rfl⟩ htm_le
      dsimp [D] at this; linarith [hDtm]
  -- Exact integral of any quadratic `P_C(t)` on `[t₀, t₁]`.
  have hquad_int : ∀ C : ℝ,
      ∫ t in t₀..t₁, (g tm + g' tm * (t - tm) + C / 2 * (t - tm) ^ 2) =
        h * g tm + h ^ 3 / 24 * C := fun C => by
    let F : ℝ → ℝ := fun t => g tm * (t - tm) + g' tm / 2 * (t - tm) ^ 2 + C / 6 * (t - tm) ^ 3
    have hF : ∀ t ∈ uIcc t₀ t₁, HasDerivAt F (g tm + g' tm * (t - tm) + C / 2 * (t - tm) ^ 2) t := fun t _ => by
      have h1 : HasDerivAt (fun s => s - tm) 1 t := (hasDerivAt_id t).sub_const tm
      have ha := h1.const_mul (g tm)
      have hb : HasDerivAt (fun s => g' tm / 2 * (s - tm) ^ 2) (g' tm / 2 * (2 * (t - tm))) t :=
        (((hasDerivAt_pow 2 (t - tm)).comp t h1).congr_deriv (by ring)).const_mul (g' tm / 2)
      have hc : HasDerivAt (fun s => C / 6 * (s - tm) ^ 3) (C / 6 * (3 * (t - tm) ^ 2)) t :=
        (((hasDerivAt_pow 3 (t - tm)).comp t h1).congr_deriv (by ring)).const_mul (C / 6)
      exact ((ha.add hb).add hc).congr_deriv (by ring)
    have hcontP : Continuous (fun t => g tm + g' tm * (t - tm) + C / 2 * (t - tm) ^ 2) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcontP.intervalIntegrable _ _)]
    dsimp [F, h, tm]; ring
  have hint_g : IntervalIntegrable g volume t₀ t₁ := hcont_g.intervalIntegrable_of_Icc hle
  constructor
  · rw [← hquad_int L]
    exact intervalIntegral.integral_mono_on hle ((by fun_prop : Continuous _).intervalIntegrable _ _)
      hint_g hquad_lo
  · rw [← hquad_int U]
    exact intervalIntegral.integral_mono_on hle hint_g
      ((by fun_prop : Continuous _).intervalIntegrable _ _) hquad_hi

/-- Plackett exponent `Q(t) = (A + B₂ sin t) / (2 cos² t)` and derivatives. -/
noncomputable def plackettQ (A B2 t : ℝ) : ℝ :=
  (A + B2 * Real.sin t) / (2 * Real.cos t ^ 2)

noncomputable def plackettQ' (A B2 t : ℝ) : ℝ :=
  (B2 * (1 + Real.sin t ^ 2) + 2 * A * Real.sin t) / (2 * Real.cos t ^ 3)

noncomputable def plackettQ'' (A B2 t : ℝ) : ℝ :=
  (2 * A * (1 + 2 * Real.sin t ^ 2) + B2 * Real.sin t * (5 + Real.sin t ^ 2)) / (2 * Real.cos t ^ 4)

noncomputable def plackettG (A B2 t : ℝ) : ℝ :=
  Real.exp (-plackettQ A B2 t)

lemma hasDerivAt_plackettQ (A B2 : ℝ) {t : ℝ} (hcos : Real.cos t ≠ 0) :
    HasDerivAt (plackettQ A B2) (plackettQ' A B2 t) t := by
  unfold plackettQ plackettQ'
  have hnum : HasDerivAt (fun s => A + B2 * Real.sin s) (B2 * Real.cos t) t := by
    exact ((Real.hasDerivAt_sin t).const_mul B2).const_add A
  have hden : HasDerivAt (fun s => 2 * Real.cos s ^ 2) (-4 * Real.cos t * Real.sin t) t := by
    have hc2 : HasDerivAt (fun s => Real.cos s ^ 2) (-2 * Real.cos t * Real.sin t) t :=
      ((hasDerivAt_pow 2 (Real.cos t)).comp t (Real.hasDerivAt_cos t)).congr_deriv (by ring)
    exact (hc2.const_mul 2).congr_deriv (by ring)
  have hd0 : 2 * Real.cos t ^ 2 ≠ 0 := by positivity
  refine (hnum.div hden hd0).congr_deriv ?_
  have hcs : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
  field_simp [hcos]
  rw [hcs]; ring

lemma hasDerivAt_plackettQ' (A B2 : ℝ) {t : ℝ} (hcos : Real.cos t ≠ 0) :
    HasDerivAt (plackettQ' A B2) (plackettQ'' A B2 t) t := by
  unfold plackettQ' plackettQ''
  have hnum : HasDerivAt (fun s => B2 * (1 + Real.sin s ^ 2) + 2 * A * Real.sin s)
      (2 * B2 * Real.sin t * Real.cos t + 2 * A * Real.cos t) t := by
    have hs2 : HasDerivAt (fun s => Real.sin s ^ 2) (2 * Real.sin t * Real.cos t) t :=
      ((hasDerivAt_pow 2 (Real.sin t)).comp t (Real.hasDerivAt_sin t)).congr_deriv (by ring)
    have h1 := (hs2.const_add 1).const_mul B2
    have h2 := (Real.hasDerivAt_sin t).const_mul (2 * A)
    exact (h1.add h2).congr_deriv (by ring)
  have hden : HasDerivAt (fun s => 2 * Real.cos s ^ 3) (-6 * Real.cos t ^ 2 * Real.sin t) t := by
    have hc3 : HasDerivAt (fun s => Real.cos s ^ 3) (-3 * Real.cos t ^ 2 * Real.sin t) t :=
      ((hasDerivAt_pow 3 (Real.cos t)).comp t (Real.hasDerivAt_cos t)).congr_deriv (by ring)
    exact (hc3.const_mul 2).congr_deriv (by ring)
  have hd0 : 2 * Real.cos t ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hcos)
  refine (hnum.div hden hd0).congr_deriv ?_
  have hcs : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
  field_simp [hcos]
  rw [hcs]; ring

lemma hasDerivAt_plackettG (A B2 : ℝ) {t : ℝ} (hcos : Real.cos t ≠ 0) :
    HasDerivAt (plackettG A B2) (-plackettQ' A B2 t * plackettG A B2 t) t := by
  unfold plackettG
  exact ((hasDerivAt_plackettQ A B2 hcos).neg.exp).congr_deriv (by dsimp; ring)

lemma hasDerivAt_plackettG' (A B2 : ℝ) {t : ℝ} (hcos : Real.cos t ≠ 0) :
    HasDerivAt (fun s => -plackettQ' A B2 s * plackettG A B2 s)
      ((plackettQ' A B2 t ^ 2 - plackettQ'' A B2 t) * plackettG A B2 t) t := by
  have h1 := (hasDerivAt_plackettQ' A B2 hcos).neg
  have h2 := hasDerivAt_plackettG A B2 hcos
  exact (h1.mul h2).congr_deriv (by dsimp; ring)

lemma gaussOrthant_zero_gamma (x y : ℝ) : gaussOrthant 0 x y = gaussCdf x * gaussCdf y := by
  unfold gaussOrthant
  have hrew : (fun u : ℝ => gaussPdf u * gaussCdf ((y - 0 * u) / Real.sqrt (1 - 0 ^ 2))) =
      fun u => gaussPdf u * gaussCdf y := by
    ext u; simp
  rw [hrew, integral_mul_const]
  have hcdf : gaussCdf x = ∫ u in Iic x, gaussPdf u :=
    eq_integral_Iic_of_hasDerivAt_of_tendsto_atBot continuous_gaussPdf integrable_gaussPdf
      hasDerivAt_gaussCdf tendsto_gaussCdf_atBot x
  rw [← hcdf]

/-- **Plackett Integral Formula**: for `θ ∈ [0, π / 2)` and any `x, y : ℝ`,
`gaussOrthant (-sin θ) x y = gaussCdf x * gaussCdf y - (1 / (2π)) ∫_0^θ plackettG (x²+y²) (2xy) t dt`. -/
theorem gaussOrthant_neg_sin {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < Real.pi / 2) (x y : ℝ) :
    gaussOrthant (-Real.sin θ) x y =
      gaussCdf x * gaussCdf y -
        (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..θ, plackettG (x ^ 2 + y ^ 2) (2 * x * y) t := by
  let ψ : ℝ → ℝ := fun t => gaussOrthant (-Real.sin t) x y
  have hcos_pos : ∀ t ∈ Icc (0 : ℝ) θ, 0 < Real.cos t := fun t ht =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], lt_of_le_of_lt ht.2 hθ1⟩
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) θ,
      HasDerivAt ψ (-(1 / (2 * Real.pi)) * plackettG (x ^ 2 + y ^ 2) (2 * x * y) t) t := by
    intro t ht
    rw [uIcc_of_le hθ0] at ht
    have hcpos : 0 < Real.cos t := hcos_pos t ht
    have hsin_lt : |-Real.sin t| < 1 := by
      rw [abs_neg]
      have hsq : Real.sin t ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq t, sq_pos_of_pos hcpos]
      nlinarith [sq_abs (Real.sin t), abs_nonneg (Real.sin t)]
    have hcomp := (hasDerivAt_gaussOrthant_gamma hsin_lt x y).comp t (Real.hasDerivAt_sin t).neg
    refine hcomp.congr_deriv ?_
    unfold gaussPdf2 plackettG plackettQ
    have h1ms : 1 - (-Real.sin t) ^ 2 = Real.cos t ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq t]
    rw [h1ms, Real.sqrt_sq hcpos.le]
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have hnum : -(x ^ 2 - 2 * -Real.sin t * x * y + y ^ 2) / (2 * Real.cos t ^ 2) =
        -((x ^ 2 + y ^ 2 + 2 * x * y * Real.sin t) / (2 * Real.cos t ^ 2)) := by ring
    rw [hnum]
    field_simp [hcpos.ne', hpi]
  have hcont : ContinuousOn (fun t => -(1 / (2 * Real.pi)) * plackettG (x ^ 2 + y ^ 2) (2 * x * y) t)
      (Icc 0 θ) := by
    refine ContinuousOn.mul continuousOn_const ?_
    unfold plackettG plackettQ
    refine Real.continuous_exp.comp_continuousOn ?_
    refine ContinuousOn.neg ?_
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
    have := hcos_pos t ht; positivity
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable_of_Icc hθ0)
  rw [intervalIntegral.integral_const_mul] at hftc
  have hψ0 : ψ 0 = gaussCdf x * gaussCdf y := by
    dsimp [ψ]; rw [Real.sin_zero, neg_zero, gaussOrthant_zero_gamma]
  dsimp [ψ] at hftc
  linarith

/-! ## 5. Soundness of `evalPlackettPanel`, `evalPlackettTable`, `evalPlackettRange`, `evalEllF` -/

/-- Soundness of a single `PlackettPanel` on `[t₀, t₁] ⊂ [0, π/2)`. -/
theorem Bmem_evalPlackettPanel {t0B t1B hB h3_24B AB B2B : B} {t₀ t₁ A B2 : ℝ}
    (ht0 : Bmem t0B t₀) (ht1 : Bmem t1B t₁) (hle : t₀ ≤ t₁)
    (h0 : 0 ≤ t₀) (h1 : t₁ < Real.pi / 2)
    (hh : Bmem hB (t₁ - t₀)) (hh3 : Bmem h3_24B ((t₁ - t₀) ^ 3 / 24))
    (hA : Bmem AB A) (hB2 : Bmem B2B B2) :
    Bmem (evalPlackettPanel hB h3_24B AB B2B (mkPlackettPanel t0B t1B))
      (∫ t in t₀..t₁, plackettG A B2 t) := by
  set p := mkPlackettPanel t0B t1B
  set tm := (t₀ + t₁) / 2
  set tmB := B.scalePow2 (B.add t0B t1B) (-1)
  set tiB := B.hull t0B t1B
  have htm : Bmem tmB tm := by
    have h := Bmem_scalePow2 (Bmem_add ht0 ht1) (-1)
    rwa [show (t₀ + t₁) * (2 : ℝ) ^ (-1 : Int) = tm by dsimp [tm]; norm_num; ring] at h
  have hsm : Bmem p.sm (Real.sin tm) := Bmem_sinFast htm
  have hcm2 : Bmem p.cm2 (Real.cos tm ^ 2) := Bmem_sq (Bmem_cosFast htm)
  have hgm : Bmem (exp16 (B.neg (B.div (B.add AB (B.mul B2B p.sm))
      (B.scalePow2 p.cm2 1)))) (plackettG A B2 tm) := by
    unfold plackettG plackettQ
    have h2cm2 : Bmem (B.scalePow2 p.cm2 1) (2 * Real.cos tm ^ 2) := by
      have h := Bmem_scalePow2 hcm2 1
      rwa [show Real.cos tm ^ 2 * (2 : ℝ) ^ (1 : Int) = 2 * Real.cos tm ^ 2 by norm_num; ring] at h
    exact Bmem_exp16 (Bmem_neg (Bmem_div (Bmem_add hA (Bmem_mul hB2 hsm)) h2cm2))
  have hrem_pt : ∀ ξ ∈ Icc t₀ t₁,
      let si2 := B.sq p.si
      let Qi := B.div (B.add AB (B.mul B2B p.si)) (B.scalePow2 p.ci2 1)
      let Qpi := B.div (B.add (B.mul B2B (B.add B.one si2)) (B.scalePow2 (B.mul AB p.si) 1))
        (B.scalePow2 p.ci3 1)
      let Qppi := B.div
        (B.add (B.scalePow2 (B.mul AB (B.add B.one (B.scalePow2 si2 1))) 1)
          (B.mul (B.mul B2B p.si) (B.add B.five si2)))
        (B.scalePow2 p.ci4 1)
      Bmem (B.mul (B.mul h3_24B (B.sub (B.sq Qpi) Qppi)) (exp16 (B.neg Qi)))
        (((t₁ - t₀) ^ 3 / 24 * (plackettQ' A B2 ξ ^ 2 - plackettQ'' A B2 ξ)) * plackettG A B2 ξ) := by
    intro ξ hξ
    dsimp only
    have hti : Bmem tiB ξ := Bmem_hull ht0 ht1 ⟨by rw [min_eq_left hle]; exact hξ.1,
      by rw [max_eq_right hle]; exact hξ.2⟩
    have hsi : Bmem p.si (Real.sin ξ) := Bmem_sinFast hti
    have hci : Bmem (cosFast tiB) (Real.cos ξ) := Bmem_cosFast hti
    have hci2 : Bmem p.ci2 (Real.cos ξ ^ 2) := Bmem_sq hci
    have hci3 : Bmem p.ci3 (Real.cos ξ ^ 3) := by
      have h := Bmem_mul hci2 hci; rwa [show Real.cos ξ ^ 2 * Real.cos ξ = Real.cos ξ ^ 3 by ring] at h
    have hci4 : Bmem p.ci4 (Real.cos ξ ^ 4) := by
      have h := Bmem_sq hci2; rwa [show (Real.cos ξ ^ 2) ^ 2 = Real.cos ξ ^ 4 by ring] at h
    have h2ci2 : Bmem (B.scalePow2 p.ci2 1) (2 * Real.cos ξ ^ 2) := by
      have h := Bmem_scalePow2 hci2 1
      rwa [show Real.cos ξ ^ 2 * (2 : ℝ) ^ (1 : Int) = 2 * Real.cos ξ ^ 2 by norm_num; ring] at h
    have h2ci3 : Bmem (B.scalePow2 p.ci3 1) (2 * Real.cos ξ ^ 3) := by
      have h := Bmem_scalePow2 hci3 1
      rwa [show Real.cos ξ ^ 3 * (2 : ℝ) ^ (1 : Int) = 2 * Real.cos ξ ^ 3 by norm_num; ring] at h
    have h2ci4 : Bmem (B.scalePow2 p.ci4 1) (2 * Real.cos ξ ^ 4) := by
      have h := Bmem_scalePow2 hci4 1
      rwa [show Real.cos ξ ^ 4 * (2 : ℝ) ^ (1 : Int) = 2 * Real.cos ξ ^ 4 by norm_num; ring] at h
    have hQi : Bmem (B.div (B.add AB (B.mul B2B p.si)) (B.scalePow2 p.ci2 1)) (plackettQ A B2 ξ) :=
      Bmem_div (Bmem_add hA (Bmem_mul hB2 hsi)) h2ci2
    have hQpi : Bmem (B.div (B.add (B.mul B2B (B.add B.one (B.sq p.si))) (B.scalePow2 (B.mul AB p.si) 1))
        (B.scalePow2 p.ci3 1)) (plackettQ' A B2 ξ) := by
      unfold plackettQ'
      have h2As : Bmem (B.scalePow2 (B.mul AB p.si) 1) (2 * A * Real.sin ξ) := by
        have h := Bmem_scalePow2 (Bmem_mul hA hsi) 1
        rwa [show A * Real.sin ξ * (2 : ℝ) ^ (1 : Int) = 2 * A * Real.sin ξ by norm_num; ring] at h
      exact Bmem_div (Bmem_add (Bmem_mul hB2 (Bmem_add Bmem_one (Bmem_sq hsi))) h2As) h2ci3
    have hQppi : Bmem (B.div
        (B.add (B.scalePow2 (B.mul AB (B.add B.one (B.scalePow2 (B.sq p.si) 1))) 1)
          (B.mul (B.mul B2B p.si) (B.add B.five (B.sq p.si))))
        (B.scalePow2 p.ci4 1)) (plackettQ'' A B2 ξ) := by
      unfold plackettQ''
      have h2s2 : Bmem (B.scalePow2 (B.sq p.si) 1) (2 * Real.sin ξ ^ 2) := by
        have h := Bmem_scalePow2 (Bmem_sq hsi) 1
        rwa [show Real.sin ξ ^ 2 * (2 : ℝ) ^ (1 : Int) = 2 * Real.sin ξ ^ 2 by norm_num; ring] at h
      have h2A : Bmem (B.scalePow2 (B.mul AB (B.add B.one (B.scalePow2 (B.sq p.si) 1))) 1)
          (2 * A * (1 + 2 * Real.sin ξ ^ 2)) := by
        have h := Bmem_scalePow2 (Bmem_mul hA (Bmem_add Bmem_one h2s2)) 1
        rwa [show A * (1 + 2 * Real.sin ξ ^ 2) * (2 : ℝ) ^ (1 : Int) =
          2 * A * (1 + 2 * Real.sin ξ ^ 2) by norm_num; ring] at h
      exact Bmem_div (Bmem_add h2A (Bmem_mul (Bmem_mul hB2 hsi) (Bmem_add Bmem_five (Bmem_sq hsi)))) h2ci4
    exact Bmem_mul (Bmem_mul hh3 (Bmem_sub (Bmem_sq hQpi) hQppi)) (Bmem_exp16 (Bmem_neg hQi))
  have hcos_ne : ∀ t ∈ Icc t₀ t₁, Real.cos t ≠ 0 := fun t ht =>
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [h0, ht.1, Real.pi_pos], lt_of_le_of_lt ht.2 h1⟩).ne'
  by_cases hh0 : t₁ - t₀ = 0
  · have heq : t₀ = t₁ := by linarith
    subst heq
    have hres := Bmem_add (Bmem_mul hh hgm) (hrem_pt t₀ ⟨le_rfl, le_rfl⟩)
    simp only [sub_self, zero_pow (by norm_num : 3 ≠ 0), zero_div, zero_mul, add_zero,
      intervalIntegral.integral_same] at hres ⊢
    exact hres
  · have hhpos : 0 < t₁ - t₀ := lt_of_le_of_ne (sub_nonneg.mpr hle) (Ne.symm hh0)
    have hh3pos : 0 < (t₁ - t₀) ^ 3 / 24 := by positivity
    let g2 : ℝ → ℝ := fun t => (plackettQ' A B2 t ^ 2 - plackettQ'' A B2 t) * plackettG A B2 t
    have hg2_cont : ContinuousOn g2 (Icc t₀ t₁) := by
      unfold g2 plackettQ' plackettQ'' plackettG plackettQ
      refine ContinuousOn.mul (ContinuousOn.sub (ContinuousOn.pow ?_ 2) ?_)
        (Real.continuous_exp.comp_continuousOn (ContinuousOn.neg ?_))
      · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
        have := hcos_ne t ht; positivity
      · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
        have := hcos_ne t ht; positivity
      · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
        have := hcos_ne t ht; positivity
    obtain ⟨tMin, htMin, hMin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hle) hg2_cont
    obtain ⟨tMax, htMax, hMax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hle) hg2_cont
    obtain ⟨hlo_ex, hhi_ex⟩ := midpoint_rule_Icc hle
      (fun t ht => hasDerivAt_plackettG A B2 (hcos_ne t ht))
      (fun t ht => hasDerivAt_plackettG' A B2 (hcos_ne t ht))
      (fun t ht => hMin ht) (fun t ht => hMax ht)
    set target : ℝ := ((∫ t in t₀..t₁, plackettG A B2 t) - (t₁ - t₀) * plackettG A B2 tm) / ((t₁ - t₀) ^ 3 / 24)
    have htarg_lo : g2 tMin ≤ target := by
      rw [le_div_iff₀ hh3pos]; dsimp [tm] at hlo_ex ⊢; linarith
    have htarg_hi : target ≤ g2 tMax := by
      rw [div_le_iff₀ hh3pos]; dsimp [tm] at hhi_ex ⊢; linarith
    have hex : ∃ ξ ∈ Icc t₀ t₁, g2 ξ = target := by
      rcases le_total tMin tMax with hord | hord
      · obtain ⟨ξ, hξ, hξeq⟩ := intermediate_value_Icc hord
          (hg2_cont.mono (Icc_subset_Icc htMin.1 htMax.2)) ⟨htarg_lo, htarg_hi⟩
        exact ⟨ξ, ⟨le_trans htMin.1 hξ.1, le_trans hξ.2 htMax.2⟩, hξeq⟩
      · obtain ⟨ξ, hξ, hξeq⟩ := intermediate_value_Icc' hord
          (hg2_cont.mono (Icc_subset_Icc htMax.1 htMin.2)) ⟨htarg_lo, htarg_hi⟩
        exact ⟨ξ, ⟨le_trans htMax.1 hξ.1, le_trans hξ.2 htMin.2⟩, hξeq⟩
    obtain ⟨ξ, hξ, hξeq⟩ := hex
    have hint_eq : ∫ t in t₀..t₁, plackettG A B2 t =
        (t₁ - t₀) * plackettG A B2 tm +
          ((t₁ - t₀) ^ 3 / 24 * (plackettQ' A B2 ξ ^ 2 - plackettQ'' A B2 ξ)) * plackettG A B2 ξ := by
      have h1 : target * ((t₁ - t₀) ^ 3 / 24) = (∫ t in t₀..t₁, plackettG A B2 t) - (t₁ - t₀) * plackettG A B2 tm :=
        div_mul_cancel₀ _ hh3pos.ne'
      rw [← hξeq] at h1
      dsimp [g2] at h1
      linarith
    rw [hint_eq]
    exact Bmem_add (Bmem_mul hh hgm) (hrem_pt ξ hξ)

lemma continuousOn_plackettG (A B2 : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : b < Real.pi / 2) :
    ContinuousOn (plackettG A B2) (Icc a b) := by
  unfold plackettG plackettQ
  refine Real.continuous_exp.comp_continuousOn (ContinuousOn.neg ?_)
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [ha, ht.1, Real.pi_pos], lt_of_le_of_lt ht.2 hb⟩
  positivity

private lemma mkPlackettPanelsAux_size (th0 h : B) (k n : Nat) (acc : Array PlackettPanel) :
    (mkPlackettPanelsAux th0 h k n acc).size = acc.size + n := by
  induction n generalizing k acc with
  | zero => simp [mkPlackettPanelsAux]
  | succ m ih =>
    simp only [mkPlackettPanelsAux, ih, Array.size_push]; omega

private lemma mkPlackettPanelsAux_get (th0 h : B) :
    ∀ (k n : Nat) (acc : Array PlackettPanel) (i : Nat) (hi : i < acc.size + n),
      (mkPlackettPanelsAux th0 h k n acc)[i]'(by rw [mkPlackettPanelsAux_size]; exact hi) =
        if hlt : i < acc.size then acc[i]
        else
          let j := k + (i - acc.size)
          mkPlackettPanel
            (B.add th0 (B.mul (B.ofInt (Int.ofNat j)) h))
            (B.add th0 (B.mul (B.ofInt (Int.ofNat (j + 1))) h))
  | k, 0, acc, i, hi => by
    simp only [mkPlackettPanelsAux, Nat.add_zero] at hi ⊢
    rw [dif_pos hi]
  | k, m + 1, acc, i, hi => by
    let pNew := mkPlackettPanel
      (B.add th0 (B.mul (B.ofInt (Int.ofNat k)) h))
      (B.add th0 (B.mul (B.ofInt (Int.ofNat (k + 1))) h))
    have hi' : i < (acc.push pNew).size + m := by rw [Array.size_push]; omega
    have hrec := mkPlackettPanelsAux_get th0 h (k + 1) m (acc.push pNew) i hi'
    have hstep : (mkPlackettPanelsAux th0 h k (m + 1) acc)[i]'(by rw [mkPlackettPanelsAux_size]; exact hi) =
        (mkPlackettPanelsAux th0 h (k + 1) m (acc.push pNew))[i]'(by rw [mkPlackettPanelsAux_size]; exact hi') := rfl
    rw [hstep, hrec]
    by_cases h1 : i < acc.size
    · have h2 : i < (acc.push pNew).size := by rw [Array.size_push]; omega
      rw [dif_pos h2, dif_pos h1, Array.getElem_push_lt]
    · by_cases h2 : i = acc.size
      · subst h2
        have hlt2 : acc.size < (acc.push pNew).size := by rw [Array.size_push]; omega
        rw [dif_pos hlt2, dif_neg h1, Array.getElem_push_eq]
        dsimp only [pNew]
        simp only [Nat.sub_self, Nat.add_zero]
      · have hlt2 : ¬ i < (acc.push pNew).size := by rw [Array.size_push]; omega
        rw [dif_neg hlt2, dif_neg h1]
        dsimp only
        rw [Array.size_push]
        have hj : k + 1 + (i - (acc.size + 1)) = k + (i - acc.size) := by omega
        rw [hj]

private lemma Bmem_ofNat (k : Nat) : Bmem (B.ofInt (Int.ofNat k)) (k : ℝ) := by
  have h := Bmem_ofInt (Int.ofNat k)
  simpa only [Int.ofNat_eq_natCast, Int.cast_natCast] using h

theorem Bmem_inv24B : Bmem inv24B ((1 : ℝ) / 24) := by
  unfold inv24B
  have h := Bmem_ofRat 1 24
  simpa only [Int.cast_one, Nat.cast_ofNat] using h

private lemma Bmem_sumPlackettPanelsAux {thLoB hB h3_24B AB B2B : B} {t₀ t₁ A B2 : ℝ}
    {n : Nat} (hn : 0 < n) (ht0 : Bmem thLoB t₀) (h0 : 0 ≤ t₀) (hle : t₀ ≤ t₁)
    (h1 : t₁ < Real.pi / 2)
    (hh : Bmem hB ((t₁ - t₀) / n)) (hh3 : Bmem h3_24B (((t₁ - t₀) / n) ^ 3 / 24))
    (hA : Bmem AB A) (hB2 : Bmem B2B B2)
    (panels : Array PlackettPanel) (hsize : panels.size = n)
    (hget : ∀ (k : Nat) (_hk : k < panels.size),
      panels[k] = mkPlackettPanel
        (B.add thLoB (B.mul (B.ofInt (Int.ofNat k)) hB))
        (B.add thLoB (B.mul (B.ofInt (Int.ofNat (k + 1))) hB))) :
    ∀ (k : Nat) (_hk : k ≤ n) (acc : B) (s : ℝ), Bmem acc s →
      Bmem (sumPlackettPanelsAux hB h3_24B AB B2B panels k acc)
        (s + ∫ t in t₀..(t₀ + (k : ℝ) * ((t₁ - t₀) / n)), plackettG A B2 t)
  | 0, _, acc, s, hacc => by
    simp [sumPlackettPanelsAux, hacc]
  | k + 1, hk, acc, s, hacc => by
    unfold sumPlackettPanelsAux
    have hlt : k < panels.size := by omega
    rw [dif_pos hlt]
    set h := (t₁ - t₀) / n
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hh_nn : 0 ≤ h := div_nonneg (sub_nonneg.mpr hle) hn_pos.le
    set p0 := t₀ + (k : ℝ) * h
    set p1 := t₀ + ((k + 1 : Nat) : ℝ) * h
    have hp0_ge : t₀ ≤ p0 := by dsimp [p0]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hp0_nn : 0 ≤ p0 := le_trans h0 hp0_ge
    have hp01 : p0 ≤ p1 := by dsimp [p0, p1]; push_cast; nlinarith
    have hp1_le : p1 ≤ t₁ := by
      dsimp [p1]
      have hk1 : ((k + 1 : Nat) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
      calc t₀ + ((k + 1 : Nat) : ℝ) * ((t₁ - t₀) / n)
          ≤ t₀ + (n : ℝ) * ((t₁ - t₀) / n) := by nlinarith
        _ = t₁ := by rw [mul_div_cancel₀ _ hn_pos.ne']; ring
    have hp1_lt : p1 < Real.pi / 2 := lt_of_le_of_lt hp1_le h1
    have hsub_eq : p1 - p0 = h := by dsimp [p0, p1]; push_cast; ring
    have ht0B : Bmem (B.add thLoB (B.mul (B.ofInt (Int.ofNat k)) hB)) p0 :=
      Bmem_add ht0 (Bmem_mul (Bmem_ofNat k) hh)
    have ht1B : Bmem (B.add thLoB (B.mul (B.ofInt (Int.ofNat (k + 1))) hB)) p1 :=
      Bmem_add ht0 (Bmem_mul (Bmem_ofNat (k + 1)) hh)
    have hh' : Bmem hB (p1 - p0) := by rw [hsub_eq]; exact hh
    have hh3' : Bmem h3_24B ((p1 - p0) ^ 3 / 24) := by rw [hsub_eq]; exact hh3
    have hpan : Bmem (evalPlackettPanel hB h3_24B AB B2B panels[k])
        (∫ t in p0..p1, plackettG A B2 t) := by
      rw [hget k hlt]
      exact Bmem_evalPlackettPanel ht0B ht1B hp01 hp0_nn hp1_lt hh' hh3' hA hB2
    have hih := Bmem_sumPlackettPanelsAux hn ht0 h0 hle h1 hh hh3 hA hB2 panels hsize hget k (by omega)
      (B.add acc (evalPlackettPanel hB h3_24B AB B2B panels[k]))
      (s + ∫ t in p0..p1, plackettG A B2 t) (Bmem_add hacc hpan)
    have hcont : ContinuousOn (plackettG A B2) (Icc t₀ t₁) := continuousOn_plackettG A B2 h0 h1
    have hint1 : IntervalIntegrable (plackettG A B2) volume t₀ p0 :=
      (hcont.mono (Icc_subset_Icc le_rfl (le_trans hp01 hp1_le))).intervalIntegrable_of_Icc hp0_ge
    have hint2 : IntervalIntegrable (plackettG A B2) volume p0 p1 :=
      (hcont.mono (Icc_subset_Icc hp0_ge hp1_le)).intervalIntegrable_of_Icc hp01
    have hadd_int := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have heq_sum : (s + ∫ t in p0..p1, plackettG A B2 t) + ∫ t in t₀..p0, plackettG A B2 t =
        s + ∫ t in t₀..p1, plackettG A B2 t := by linarith
    rwa [heq_sum] at hih

theorem Bmem_evalPlackettTable {thMaxB AB B2B : B} {θ A B2 : ℝ} (n : Nat)
    (hth : Bmem thMaxB θ) (hθ0 : 0 ≤ θ) (hθ1 : θ < Real.pi / 2)
    (hA : Bmem AB A) (hB2 : Bmem B2B B2) :
    Bmem (evalPlackettTable (mkPlackettTable thMaxB n) AB B2B)
      (∫ t in (0 : ℝ)..θ, plackettG A B2 t) := by
  unfold evalPlackettTable mkPlackettTable
  dsimp only
  set hB := B.div thMaxB (B.ofInt (Int.ofNat n))
  set panels := mkPlackettPanelsAux B.zero hB 0 n #[]
  have hsize : panels.size = n := by dsimp [panels]; rw [mkPlackettPanelsAux_size]; simp
  rw [hsize]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [beq_self_eq_true, ↓reduceIte]; intro hok; cases hok
  · have hne : (n == 0) = false := beq_false_of_ne hn.ne'
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hh : Bmem hB ((θ - 0) / n) := by rw [sub_zero]; exact Bmem_div hth (Bmem_ofNat n)
    have hh3 : Bmem (B.mul (B.mul (B.sq hB) hB) inv24B) (((θ - 0) / n) ^ 3 / 24) := by
      have h1 := Bmem_mul (Bmem_mul (Bmem_sq hh) hh) Bmem_inv24B
      rwa [show (((θ - 0) / n) ^ 2 * ((θ - 0) / n)) * (1 / 24) = ((θ - 0) / n) ^ 3 / 24 by ring] at h1
    have hget : ∀ (k : Nat) (hk : k < panels.size),
        panels[k] = mkPlackettPanel
          (B.add B.zero (B.mul (B.ofInt (Int.ofNat k)) hB))
          (B.add B.zero (B.mul (B.ofInt (Int.ofNat (k + 1))) hB)) := fun k hk => by
      dsimp only [panels]
      have h := mkPlackettPanelsAux_get B.zero hB 0 n #[] k (by simp only [Array.size_empty, Nat.zero_add]; omega)
      rw [dif_neg (by simp only [Array.size_empty]; omega)] at h
      simpa only [Array.size_empty, Nat.sub_zero, Nat.zero_add] using h
    have hsum := Bmem_sumPlackettPanelsAux hn Bmem_zero le_rfl hθ0 hθ1 hh hh3 hA hB2 panels hsize hget
      n le_rfl B.zero 0 Bmem_zero
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hmul : (0 : ℝ) + (n : ℝ) * ((θ - 0) / n) = θ := by rw [zero_add, sub_zero, mul_div_cancel₀ θ hn_ne]
    rwa [zero_add, hmul] at hsum

theorem Bmem_evalPlackettRange {thLoB thHiB AB B2B : B} {t₀ t₁ A B2 : ℝ} (n : Nat)
    (ht0 : Bmem thLoB t₀) (ht1 : Bmem thHiB t₁) (hA : Bmem AB A) (hB2 : Bmem B2B B2) :
    Bmem (evalPlackettRange thLoB thHiB AB B2B n)
      (∫ t in t₀..t₁, plackettG A B2 t) := by
  unfold evalPlackettRange
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [beq_self_eq_true, ↓reduceIte]
    split_ifs with heq
    · have ht := B.exactEq_sound heq ht0 ht1
      subst ht; simp [Bmem_zero]
    · intro hok; cases hok
  · have hne : (n == 0) = false := beq_false_of_ne hn.ne'
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with hbad
    · intro hok; cases hok
    · have hbad' : (B.nonneg thLoB && B.le thLoB thHiB && B.lt thHiB B.halfPiBall) = true := by
        cases h : (B.nonneg thLoB && B.le thLoB thHiB && B.lt thHiB B.halfPiBall)
        · exfalso; exact hbad (by simp [h])
        · rfl
      simp only [Bool.and_eq_true] at hbad'
      obtain ⟨⟨hnn, hleB⟩, hltB⟩ := hbad'
      have h0 : 0 ≤ t₀ := B.nonneg_sound hnn ht0
      have hle : t₀ ≤ t₁ := B.le_sound hleB ht0 ht1
      have h1 : t₁ < Real.pi / 2 := B.lt_sound hltB ht1 Bmem_halfPiBall
      set hB := B.div (B.sub thHiB thLoB) (B.ofInt (Int.ofNat n))
      set panels := mkPlackettPanelsAux thLoB hB 0 n #[]
      have hsize : panels.size = n := by dsimp [panels]; rw [mkPlackettPanelsAux_size]; simp
      have hh : Bmem hB ((t₁ - t₀) / n) := Bmem_div (Bmem_sub ht1 ht0) (Bmem_ofNat n)
      have hh3 : Bmem (B.mul (B.mul (B.sq hB) hB) inv24B) (((t₁ - t₀) / n) ^ 3 / 24) := by
        have h := Bmem_mul (Bmem_mul (Bmem_sq hh) hh) Bmem_inv24B
        rwa [show (((t₁ - t₀) / n) ^ 2 * ((t₁ - t₀) / n)) * (1 / 24) =
          ((t₁ - t₀) / n) ^ 3 / 24 by ring] at h
      have hget : ∀ (k : Nat) (hk : k < panels.size),
          panels[k] = mkPlackettPanel
            (B.add thLoB (B.mul (B.ofInt (Int.ofNat k)) hB))
            (B.add thLoB (B.mul (B.ofInt (Int.ofNat (k + 1))) hB)) := fun k hk => by
        dsimp only [panels]
        have h := mkPlackettPanelsAux_get thLoB hB 0 n #[] k (by simp only [Array.size_empty, Nat.zero_add]; omega)
        rw [dif_neg (by simp only [Array.size_empty]; omega)] at h
        simpa only [Array.size_empty, Nat.sub_zero, Nat.zero_add] using h
      have hsum := Bmem_sumPlackettPanelsAux hn ht0 h0 hle h1 hh hh3 hA hB2 panels hsize hget
        n le_rfl B.zero 0 Bmem_zero
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have heq2 : t₀ + (n : ℝ) * ((t₁ - t₀) / n) = t₁ := by
        rw [mul_div_cancel₀ _ hn_ne]; ring
      rwa [zero_add, heq2] at hsum

theorem Bmem_evalGaussLambdaNegInt {thMaxB uB vB xB yB : B} {γ u v : ℝ} (n : Nat)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hth : Bmem thMaxB (Real.arcsin γ))
    (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1)
    (hu : Bmem uB u) (hv : Bmem vB v)
    (hx : Bmem xB (gaussInv u)) (hy : Bmem yB (gaussInv v)) :
    Bmem (evalGaussLambdaNegInt (mkPlackettTable thMaxB n) uB vB xB yB)
      (gaussLambda (-γ) u v) := by
  have hθ0 : 0 ≤ Real.arcsin γ := Real.arcsin_nonneg.mpr hγ0
  have hθ1 : Real.arcsin γ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hγ1
  have hlam : gaussLambda (-γ) u v = gaussOrthant (-Real.sin (Real.arcsin γ)) (gaussInv u) (gaussInv v) := by
    rw [gaussLambda_eq_orthant hu0 hu1 hv0 hv1, Real.sin_arcsin (by linarith) hγ1.le]
  rw [hlam, gaussOrthant_neg_sin hθ0 hθ1, gaussCdf_gaussInv hu0 hu1, gaussCdf_gaussInv hv0 hv1]
  unfold evalGaussLambdaNegInt
  have hA : Bmem (B.add (B.sq xB) (B.sq yB)) (gaussInv u ^ 2 + gaussInv v ^ 2) :=
    Bmem_add (Bmem_sq hx) (Bmem_sq hy)
  have hB2 : Bmem (B.scalePow2 (B.mul xB yB) 1) (2 * gaussInv u * gaussInv v) := by
    have h := Bmem_scalePow2 (Bmem_mul hx hy) 1
    rwa [show gaussInv u * gaussInv v * (2 : ℝ) ^ (1 : Int) = 2 * gaussInv u * gaussInv v by
      norm_num; ring] at h
  have hint := Bmem_evalPlackettTable n hth hθ0 hθ1 hA hB2
  have hdiv := Bmem_div hint Bmem_twoPiBall
  have hres := Bmem_sub (Bmem_mul hu hv) hdiv
  rwa [show u * v - (∫ t in (0 : ℝ)..Real.arcsin γ,
      plackettG (gaussInv u ^ 2 + gaussInv v ^ 2) (2 * gaussInv u * gaussInv v) t) / (2 * Real.pi) =
    u * v - 1 / (2 * Real.pi) * ∫ t in (0 : ℝ)..Real.arcsin γ,
      plackettG (gaussInv u ^ 2 + gaussInv v ^ 2) (2 * gaussInv u * gaussInv v) t by ring] at hres

theorem Bmem_evalEllRho {sb : EllSpecB} {sp : EllSpec} (hsb : EllSpecBMem sb sp)
    {xB yB : B} {x y : ℝ} (hx : Bmem xB x) (hy : Bmem yB y) :
    Bmem (evalEllRho sb xB yB) (ellRho sp x y) := by
  unfold evalEllRho ellRho
  have hu : Bmem (B.add xB yB) (x + y) := Bmem_add hx hy
  have hv : Bmem (B.sub xB yB) (x - y) := Bmem_sub hx hy
  have hR2 : Bmem (B.add (B.add (B.mul sb.au (B.sq (B.add xB yB)))
      (B.mul sb.av (B.sq (B.sub xB yB)))) sb.d2)
      (sp.a_u * (x + y) ^ 2 + sp.a_v * (x - y) ^ 2 + sp.d_ell ^ 2) :=
    Bmem_add (Bmem_add (Bmem_mul hsb.au (Bmem_sq hu)) (Bmem_mul hsb.av (Bmem_sq hv))) hsb.d2
  have hR := Bmem_sqrt hR2
  exact Bmem_add hsb.r0 (Bmem_mul hsb.delta (Bmem_exp16 (Bmem_neg (Bmem_sub hR hsb.d))))

theorem Bmem_evalEllFInt {sb : EllSpecB} {sp : EllSpec} (hsp : EllSpecValid sp)
    (hsb : EllSpecBMem sb sp) {th0B uB vB xB yB th1B : B} {u v : ℝ} (n0 nEx : Nat)
    (hth0 : Bmem th0B (Real.arcsin sp.r_ell0))
    (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1)
    (hu : Bmem uB u) (hv : Bmem vB v)
    (hx : Bmem xB (gaussInv u)) (hy : Bmem yB (gaussInv v)) :
    Bmem (evalEllFInt sb (mkPlackettTable th0B n0) uB vB xB yB th1B nEx) (ellF sp u v) := by
  unfold evalEllFInt
  dsimp only
  split_ifs with hbr
  · intro hok; cases hok
  · have hbr' : checkArcsinBracket (evalEllRho sb xB yB) th1B = true := by
      cases h : checkArcsinBracket (evalEllRho sb xB yB) th1B <;> simp_all
    set x := gaussInv u
    set y := gaussInv v
    set ρ := ellRho sp x y
    have hρ_mem := ellRho_mem_Icc hsp.r0_lt_r1.le hsp.au_pos.le hsp.av_pos.le hsp.d_pos.le x y
    have hρ0 : 0 ≤ ρ := le_trans hsp.r0_pos.le hρ_mem.1
    have hρ1 : ρ < 1 := lt_of_le_of_lt hρ_mem.2 hsp.r1_lt_one
    have hρB : Bmem (evalEllRho sb xB yB) ρ := Bmem_evalEllRho hsb hx hy
    obtain ⟨_, _, hth1⟩ := checkArcsinBracket_sound hρB hρ0 hρ1 hbr'
    set θ₀ := Real.arcsin sp.r_ell0
    set θ₁ := Real.arcsin ρ
    have hθ0_nn : 0 ≤ θ₀ := Real.arcsin_nonneg.mpr hsp.r0_pos.le
    have hθ0_le : θ₀ ≤ θ₁ := Real.arcsin_le_arcsin hρ_mem.1
    have hθ1_lt : θ₁ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hρ1
    have hθ0_lt : θ₀ < Real.pi / 2 := lt_of_le_of_lt hθ0_le hθ1_lt
    have hellF : ellF sp u v = gaussOrthant (-Real.sin θ₁) x y := by
      unfold ellF
      rw [if_neg (by push Not; exact ⟨hu0, hv0⟩), if_neg (by linarith), if_neg (by linarith),
        Real.sin_arcsin (by linarith) hρ1.le]
    have hcont := continuousOn_plackettG (x ^ 2 + y ^ 2) (2 * x * y) le_rfl hθ1_lt
    have hint0 : IntervalIntegrable (plackettG (x ^ 2 + y ^ 2) (2 * x * y)) volume 0 θ₀ :=
      (hcont.mono (Icc_subset_Icc le_rfl hθ0_le)).intervalIntegrable_of_Icc hθ0_nn
    have hint1 : IntervalIntegrable (plackettG (x ^ 2 + y ^ 2) (2 * x * y)) volume θ₀ θ₁ :=
      (hcont.mono (Icc_subset_Icc hθ0_nn le_rfl)).intervalIntegrable_of_Icc hθ0_le
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint0 hint1
    rw [hellF, gaussOrthant_neg_sin (le_trans hθ0_nn hθ0_le) hθ1_lt,
      gaussCdf_gaussInv hu0 hu1, gaussCdf_gaussInv hv0 hv1, ← hsplit]
    have hA : Bmem (B.add (B.sq xB) (B.sq yB)) (x ^ 2 + y ^ 2) :=
      Bmem_add (Bmem_sq hx) (Bmem_sq hy)
    have hB2 : Bmem (B.scalePow2 (B.mul xB yB) 1) (2 * x * y) := by
      have h := Bmem_scalePow2 (Bmem_mul hx hy) 1
      rwa [show x * y * (2 : ℝ) ^ (1 : Int) = 2 * x * y by norm_num; ring] at h
    have hbase := Bmem_sub (Bmem_mul hu hv)
      (Bmem_div (Bmem_evalPlackettTable n0 hth0 hθ0_nn hθ0_lt hA hB2) Bmem_twoPiBall)
    have hextra := Bmem_div (Bmem_evalPlackettRange nEx hth0 hth1 hA hB2) Bmem_twoPiBall
    have hres := Bmem_sub hbase hextra
    rwa [show u * v - (∫ t in (0 : ℝ)..θ₀, plackettG (x ^ 2 + y ^ 2) (2 * x * y) t) / (2 * Real.pi) -
        (∫ t in θ₀..θ₁, plackettG (x ^ 2 + y ^ 2) (2 * x * y) t) / (2 * Real.pi) =
        u * v - 1 / (2 * Real.pi) *
          ((∫ t in (0 : ℝ)..θ₀, plackettG (x ^ 2 + y ^ 2) (2 * x * y) t) +
           ∫ t in θ₀..θ₁, plackettG (x ^ 2 + y ^ 2) (2 * x * y) t) by ring] at hres

theorem Bmem_evalLsbQ {thSbB : B} {γ : ℝ} (nSb : Nat)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hth : Bmem thSbB (Real.arcsin γ))
    {ppfTbl : Array (QPair × B)} (htbl : checkPpfTable ppfTbl = true)
    {u v : QPair} (hu : qToReal u ∈ Icc (0 : ℝ) 1) (hv : qToReal v ∈ Icc (0 : ℝ) 1)
    (iu iv : Nat) :
    Bmem (evalLsbQ (mkPlackettTable thSbB nSb) ppfTbl u v iu iv)
      (gaussLambda (-γ) (qToReal u) (qToReal v)) := by
  unfold evalLsbQ
  split_ifs with h0 hu1 hv1
  · rcases Bool.or_eq_true_iff.mp h0 with h | h
    · have hu0 : qToReal u = 0 := le_antisymm (by simpa [qToReal] using qPairLe_sound h) hu.1
      rw [hu0, gaussLambda_zero_left]; exact Bmem_zero
    · have hv0 : qToReal v = 0 := le_antisymm (by simpa [qToReal] using qPairLe_sound h) hv.1
      rw [hv0, gaussLambda_zero_right]; exact Bmem_zero
  · have hu_eq : qToReal u = 1 := le_antisymm hu.2 (by simpa [qToReal] using qPairLe_sound hu1)
    rw [hu_eq, gaussLambda_one_left _ hv.1]; exact Bmem_qToB v
  · have hv_eq : qToReal v = 1 := le_antisymm hv.2 (by simpa [qToReal] using qPairLe_sound hv1)
    rw [hv_eq, gaussLambda_one_right _ hu.1 hu.2]; exact Bmem_qToB u
  · cases hlu : lookupPpf ppfTbl iu u with
    | none => intro hok; cases hok
    | some xB =>
      cases hlv : lookupPpf ppfTbl iv v with
      | none => intro hok; cases hok
      | some yB =>
        obtain ⟨hu0, hu1', hx⟩ := lookupPpf_sound htbl hlu
        obtain ⟨hv0, hv1', hy⟩ := lookupPpf_sound htbl hlv
        exact Bmem_evalGaussLambdaNegInt nSb hγ0 hγ1 hth hu0 hu1' hv0 hv1'
          (Bmem_qToB u) (Bmem_qToB v) hx hy

theorem Bmem_evalEllFQ {sb : EllSpecB} {sp : EllSpec} (hsp : EllSpecValid sp)
    (hsb : EllSpecBMem sb sp) {th0B : B} (n0 : Nat)
    (hth0 : Bmem th0B (Real.arcsin sp.r_ell0))
    {ppfTbl : Array (QPair × B)} (htbl : checkPpfTable ppfTbl = true)
    {u v : QPair} (hu : qToReal u ∈ Icc (0 : ℝ) 1) (hv : qToReal v ∈ Icc (0 : ℝ) 1)
    (iu iv : Nat) (th1B : B) (nEx : Nat) :
    Bmem (evalEllFQ sb (mkPlackettTable th0B n0) ppfTbl u v iu iv th1B nEx)
      (ellF sp (qToReal u) (qToReal v)) := by
  unfold evalEllFQ
  split_ifs with h0 hu1 hv1
  · rcases Bool.or_eq_true_iff.mp h0 with h | h
    · have hu0 : qToReal u = 0 := le_antisymm (by simpa [qToReal] using qPairLe_sound h) hu.1
      rw [hu0, ellF_zero_left]; exact Bmem_zero
    · have hv0 : qToReal v = 0 := le_antisymm (by simpa [qToReal] using qPairLe_sound h) hv.1
      rw [hv0, ellF_zero_right]; exact Bmem_zero
  · have hu_eq : qToReal u = 1 := le_antisymm hu.2 (by simpa [qToReal] using qPairLe_sound hu1)
    rw [hu_eq, ellF_one_left sp hv.1]; exact Bmem_qToB v
  · have hv_eq : qToReal v = 1 := le_antisymm hv.2 (by simpa [qToReal] using qPairLe_sound hv1)
    rw [hv_eq, ellF_one_right sp hu.1 hu.2]; exact Bmem_qToB u
  · cases hlu : lookupPpf ppfTbl iu u with
    | none => intro hok; cases hok
    | some xB =>
      cases hlv : lookupPpf ppfTbl iv v with
      | none => intro hok; cases hok
      | some yB =>
        obtain ⟨hu0, hu1', hx⟩ := lookupPpf_sound htbl hlu
        obtain ⟨hv0, hv1', hy⟩ := lookupPpf_sound htbl hlv
        exact Bmem_evalEllFInt hsp hsb n0 nEx hth0 hu0 hu1' hv0 hv1'
          (Bmem_qToB u) (Bmem_qToB v) hx hy

/-! ## 6. Soundness of Gradients, Centered Quadratics, `evalEllJetXY`, and `evalEllHess` -/

theorem Bmem_evalEllGradInt {sb : EllSpecB} {sp : EllSpec} (hsp : EllSpecValid sp)
    (hsb : EllSpecBMem sb sp) {a b : ℝ} (_ha0 : 0 < a) (_ha1 : a < 1) (_hb0 : 0 < b) (_hb1 : b < 1)
    {xB yB : B} (hx : Bmem xB (gaussInv a)) (hy : Bmem yB (gaussInv b)) :
    Bmem (evalEllGradInt sb xB yB).1 (ellFa sp a b) ∧
    Bmem (evalEllGradInt sb xB yB).2 (ellFb sp a b) := by
  set x := gaussInv a
  set y := gaussInv b
  set ρ := ellRho sp x y
  set sr := Real.sqrt (1 - ρ ^ 2)
  have hρ_lt : |ρ| < 1 := hsp.abs_ellRho_lt_one x y
  have hs_pos : 0 < 1 - ρ ^ 2 := one_sub_sq_pos hρ_lt
  have hsr_pos : 0 < sr := Real.sqrt_pos.mpr hs_pos
  have hpx_pos : 0 < gaussPdf x := gaussPdf_pos x
  have hpy_pos : 0 < gaussPdf y := gaussPdf_pos y
  have hR_pos : 0 < ellR sp x y := ellR_pos hsp.d_pos hsp.au_pos.le hsp.av_pos.le x y
  set uB := B.add xB yB
  set vB := B.sub xB yB
  set RB := B.sqrt (B.add (B.add (B.mul sb.au (B.sq uB)) (B.mul sb.av (B.sq vB))) sb.d2)
  set dexB := B.mul sb.delta (exp16 (B.neg (B.sub RB sb.d)))
  set rhoB := B.add sb.r0 dexB
  set srB := B.sqrt (B.sub B.one (B.sq rhoB))
  set invRB := B.inv RB
  set sxB := B.mul (B.add (B.mul sb.au uB) (B.mul sb.av vB)) invRB
  set syB := B.mul (B.sub (B.mul sb.au uB) (B.mul sb.av vB)) invRB
  set zaB := B.div (B.add yB (B.mul rhoB xB)) srB
  set zbB := B.div (B.add xB (B.mul rhoB yB)) srB
  have huB : Bmem uB (x + y) := Bmem_add hx hy
  have hvB : Bmem vB (x - y) := Bmem_sub hx hy
  have hRB : Bmem RB (ellR sp x y) := by
    unfold ellR
    exact Bmem_sqrt (Bmem_add (Bmem_add (Bmem_mul hsb.au (Bmem_sq huB))
      (Bmem_mul hsb.av (Bmem_sq hvB))) hsb.d2)
  have hdexB : Bmem dexB (ellDex sp x y) :=
    Bmem_mul hsb.delta (Bmem_exp16 (Bmem_neg (Bmem_sub hRB hsb.d)))
  have hrhoB : Bmem rhoB ρ := Bmem_add hsb.r0 hdexB
  have hsrB : Bmem srB sr := Bmem_sqrt (Bmem_sub Bmem_one (Bmem_sq hrhoB))
  have hinvRB : Bmem invRB (ellR sp x y)⁻¹ := Bmem_inv hRB
  have hsxB : Bmem sxB (ellSx sp x y) := by
    have h := Bmem_mul (Bmem_add (Bmem_mul hsb.au huB) (Bmem_mul hsb.av hvB)) hinvRB
    rwa [← div_eq_mul_inv] at h
  have hsyB : Bmem syB (ellSy sp x y) := by
    have h := Bmem_mul (Bmem_sub (Bmem_mul hsb.au huB) (Bmem_mul hsb.av hvB)) hinvRB
    rwa [← div_eq_mul_inv] at h
  have hzaB : Bmem zaB ((y + ρ * x) / sr) := Bmem_div (Bmem_add hy (Bmem_mul hrhoB hx)) hsrB
  have hzbB : Bmem zbB ((x + ρ * y) / sr) := Bmem_div (Bmem_add hx (Bmem_mul hrhoB hy)) hsrB
  have hfa_eq : ellFa sp a b = gaussCdf ((y + ρ * x) / sr) +
      (ellDex sp x y * ellSx sp x y / sr) * gaussPdf ((y + ρ * x) / sr) := by
    unfold ellFa
    have hcond := gaussPdf2_eq_cond_x (hsp.abs_neg_ellRho_lt_one x y) x y
    rw [neg_sq, show y - -ellRho sp x y * x = y + ρ * x by ring] at hcond
    change gaussCdf ((y + ρ * x) / sr) +
      (ellDex sp x y * ellSx sp x y / gaussPdf x) * gaussPdf2 (-ρ) x y = _
    rw [hcond]
    dsimp only [ρ, sr]
    field_simp [hpx_pos.ne', hsr_pos.ne']
  have hfb_eq : ellFb sp a b = gaussCdf ((x + ρ * y) / sr) +
      (ellDex sp x y * ellSy sp x y / sr) * gaussPdf ((x + ρ * y) / sr) := by
    unfold ellFb
    have hcond := gaussPdf2_eq_cond_y (hsp.abs_neg_ellRho_lt_one x y) x y
    rw [neg_sq, show x - -ellRho sp x y * y = x + ρ * y by ring] at hcond
    change gaussCdf ((x + ρ * y) / sr) +
      (ellDex sp x y * ellSy sp x y / gaussPdf y) * gaussPdf2 (-ρ) x y = _
    rw [hcond]
    dsimp only [ρ, sr]
    field_simp [hpy_pos.ne', hsr_pos.ne']
  unfold evalEllGradInt
  dsimp only
  rw [hfa_eq, hfb_eq]
  exact ⟨Bmem_add (Bmem_PhiFast hzaB) (Bmem_mul (Bmem_div (Bmem_mul hdexB hsxB) hsrB) (Bmem_gaussPdfB hzaB)),
    Bmem_add (Bmem_PhiFast hzbB) (Bmem_mul (Bmem_div (Bmem_mul hdexB hsyB) hsrB) (Bmem_gaussPdfB hzbB))⟩

lemma ellFa_mono_left {sp : EllSpec} (hsp : EllSpecValid sp) (hh : EllGlobalHessPos sp)
    {a₁ a₂ b : ℝ} (ha₁ : 0 < a₁) (ha₂ : a₂ < 1) (hle : a₁ ≤ a₂) (hb0 : 0 < b) (hb1 : b < 1) :
    ellFa sp a₁ b ≤ ellFa sp a₂ b := by
  have hm : MonotoneOn (fun t => ellFa sp t b) (Icc a₁ a₂) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a₁ a₂)
      (fun t ht => (hasDerivAt_ellFa_a hsp (lt_of_lt_of_le ha₁ ht.1) (lt_of_le_of_lt ht.2 ha₂)
        hb0 hb1).continuousAt.continuousWithinAt)
      (fun t ht => (hasDerivAt_ellFa_a hsp (lt_of_lt_of_le ha₁ (interior_subset ht).1)
        (lt_of_le_of_lt (interior_subset ht).2 ha₂) hb0 hb1).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht' := interior_subset ht
        rw [(hasDerivAt_ellFa_a hsp (lt_of_lt_of_le ha₁ ht'.1) (lt_of_le_of_lt ht'.2 ha₂) hb0 hb1).deriv]
        exact (ellF_hess_pos hsp hh (lt_of_lt_of_le ha₁ ht'.1) (lt_of_le_of_lt ht'.2 ha₂) hb0 hb1).1.le)
  exact hm ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle

lemma ellFa_mono_right {sp : EllSpec} (hsp : EllSpecValid sp) (hh : EllGlobalHessPos sp)
    {a b₁ b₂ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb₁ : 0 < b₁) (hb₂ : b₂ < 1) (hle : b₁ ≤ b₂) :
    ellFa sp a b₁ ≤ ellFa sp a b₂ := by
  have hm : MonotoneOn (fun s => ellFa sp a s) (Icc b₁ b₂) :=
    monotoneOn_of_deriv_nonneg (convex_Icc b₁ b₂)
      (fun s hs => (hasDerivAt_ellFa_b hsp ha0 ha1 (lt_of_lt_of_le hb₁ hs.1)
        (lt_of_le_of_lt hs.2 hb₂)).continuousAt.continuousWithinAt)
      (fun s hs => (hasDerivAt_ellFa_b hsp ha0 ha1 (lt_of_lt_of_le hb₁ (interior_subset hs).1)
        (lt_of_le_of_lt (interior_subset hs).2 hb₂)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        have hs' := interior_subset hs
        rw [(hasDerivAt_ellFa_b hsp ha0 ha1 (lt_of_lt_of_le hb₁ hs'.1) (lt_of_le_of_lt hs'.2 hb₂)).deriv]
        exact (ellF_hess_pos hsp hh ha0 ha1 (lt_of_lt_of_le hb₁ hs'.1) (lt_of_le_of_lt hs'.2 hb₂)).2.2.1.le)
  exact hm ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle

lemma ellFa_mono_2d {sp : EllSpec} (hsp : EllSpecValid sp) (hh : EllGlobalHessPos sp)
    {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : a₂ < 1) (ha : a₁ ≤ a₂)
    (hb₁ : 0 < b₁) (hb₂ : b₂ < 1) (hb : b₁ ≤ b₂) :
    ellFa sp a₁ b₁ ≤ ellFa sp a₂ b₂ :=
  le_trans (ellFa_mono_left hsp hh ha₁ ha₂ ha hb₁ (lt_of_le_of_lt hb hb₂))
    (ellFa_mono_right hsp hh (lt_of_lt_of_le ha₁ ha) ha₂ hb₁ hb₂ hb)

lemma ellFb_mono_2d {sp : EllSpec} (hsp : EllSpecValid sp) (hh : EllGlobalHessPos sp)
    {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : a₂ < 1) (ha : a₁ ≤ a₂)
    (hb₁ : 0 < b₁) (hb₂ : b₂ < 1) (hb : b₁ ≤ b₂) :
    ellFb sp a₁ b₁ ≤ ellFb sp a₂ b₂ := by
  rw [ellFb_eq_ellFa_swap, ellFb_eq_ellFa_swap]
  exact ellFa_mono_2d hsp hh hb₁ hb₂ hb ha₁ ha₂ ha

/-- Soundness of `evalCGradBoxQ`: for any interior point `(a, b) ∈ ([ul, uh] × [vl, vh]) ∩ (0, 1)²`,
`c * (ellFa sp a b, ellFb sp a b)` lies in `evalCGradBoxQ ...`. -/
theorem Bmem_evalCGradBoxQ {sb : EllSpecB} {sp : EllSpec} (hsp : EllSpecValid sp)
    (hh : EllGlobalHessPos sp) (hsb : EllSpecBMem sb sp)
    {ppfTbl : Array (QPair × B)} (htbl : checkPpfTable ppfTbl = true)
    {ul uh vl vh : QPair} (iul iuh ivl ivh : Nat)
    {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (haul : qToReal ul ≤ a) (hauh : a ≤ qToReal uh)
    (havl : qToReal vl ≤ b) (havh : b ≤ qToReal vh) :
    Bmem (evalCGradBoxQ sb ppfTbl ul uh vl vh iul iuh ivl ivh).1 (sp.c_ell * ellFa sp a b) ∧
    Bmem (evalCGradBoxQ sb ppfTbl ul uh vl vh iul iuh ivl ivh).2 (sp.c_ell * ellFb sp a b) := by
  have hfa := ellFa_mem_Ioo hsp hh ha0 ha1 hb0 hb1
  have hfb := ellFb_mem_Ioo hsp hh ha0 ha1 hb0 hb1
  unfold evalCGradBoxQ
  split_ifs with hbad
  · exact ⟨Bmem_mul hsb.c (Bmem_unitPos hfa.1.le hfa.2.le),
      Bmem_mul hsb.c (Bmem_unitPos hfb.1.le hfb.2.le)⟩
  · -- Lower corner `(ul, vl)` gives `L_a ≤ c * ellFa`, `L_b ≤ c * ellFb`.
    have hlo : ∃ la lb, la ≤ sp.c_ell * ellFa sp a b ∧ lb ≤ sp.c_ell * ellFb sp a b ∧
        Bmem (evalCGradPtQ sb ppfTbl ul vl iul ivl).1 la ∧
        Bmem (evalCGradPtQ sb ppfTbl ul vl iul ivl).2 lb := by
      unfold evalCGradPtQ
      split_ifs with h1 h2 h3
      · exact ⟨0, 0, mul_nonneg hsp.c_pos.le hfa.1.le, mul_nonneg hsp.c_pos.le hfb.1.le,
          by simpa using Bmem_mul hsb.c (Bmem_unitPos le_rfl zero_le_one),
          by simpa using Bmem_mul hsb.c (Bmem_unitPos le_rfl zero_le_one)⟩
      · exact ⟨0, 0, mul_nonneg hsp.c_pos.le hfa.1.le, mul_nonneg hsp.c_pos.le hfb.1.le,
          Bmem_zero, Bmem_zero⟩
      · exfalso
        rcases Bool.or_eq_true_iff.mp h3 with h | h
        · have := qPairLe_sound h; rw [show qToReal (1, 1) = 1 by unfold qToReal; norm_num] at this; linarith
        · have := qPairLe_sound h; rw [show qToReal (1, 1) = 1 by unfold qToReal; norm_num] at this; linarith
      · cases hlu : lookupPpf ppfTbl iul ul with
        | none => exact ⟨0, 0, mul_nonneg hsp.c_pos.le hfa.1.le, mul_nonneg hsp.c_pos.le hfb.1.le,
            (fun hok => by cases hok), (fun hok => by cases hok)⟩
        | some xB =>
          cases hlv : lookupPpf ppfTbl ivl vl with
          | none => exact ⟨0, 0, mul_nonneg hsp.c_pos.le hfa.1.le, mul_nonneg hsp.c_pos.le hfb.1.le,
              (fun hok => by cases hok), (fun hok => by cases hok)⟩
          | some yB =>
            obtain ⟨hul0, hul1, hx⟩ := lookupPpf_sound htbl hlu
            obtain ⟨hvl0, hvl1, hy⟩ := lookupPpf_sound htbl hlv
            have hgrad := Bmem_evalEllGradInt hsp hsb hul0 hul1 hvl0 hvl1 hx hy
            exact ⟨sp.c_ell * ellFa sp (qToReal ul) (qToReal vl),
              sp.c_ell * ellFb sp (qToReal ul) (qToReal vl),
              mul_le_mul_of_nonneg_left (ellFa_mono_2d hsp hh hul0 ha1 haul hvl0 hb1 havl) hsp.c_pos.le,
              mul_le_mul_of_nonneg_left (ellFb_mono_2d hsp hh hul0 ha1 haul hvl0 hb1 havl) hsp.c_pos.le,
              Bmem_mul hsb.c hgrad.1, Bmem_mul hsb.c hgrad.2⟩
    -- Upper corner `(uh, vh)` gives `c * ellFa ≤ U_a`, `c * ellFb ≤ U_b`.
    have hhi : ∃ ua ub, sp.c_ell * ellFa sp a b ≤ ua ∧ sp.c_ell * ellFb sp a b ≤ ub ∧
        Bmem (evalCGradPtQ sb ppfTbl uh vh iuh ivh).1 ua ∧
        Bmem (evalCGradPtQ sb ppfTbl uh vh iuh ivh).2 ub := by
      unfold evalCGradPtQ
      split_ifs with h1 h2 h3
      · exact ⟨sp.c_ell, sp.c_ell, by nlinarith [hsp.c_pos, hfa.2], by nlinarith [hsp.c_pos, hfb.2],
          by simpa using Bmem_mul hsb.c (Bmem_unitPos zero_le_one le_rfl),
          by simpa using Bmem_mul hsb.c (Bmem_unitPos zero_le_one le_rfl)⟩
      · exfalso
        rcases Bool.or_eq_true_iff.mp h2 with h | h
        · have := qPairLe_sound h; rw [show qToReal (0, 1) = 0 by unfold qToReal; norm_num] at this; linarith
        · have := qPairLe_sound h; rw [show qToReal (0, 1) = 0 by unfold qToReal; norm_num] at this; linarith
      · exact ⟨sp.c_ell, sp.c_ell, by nlinarith [hsp.c_pos, hfa.2], by nlinarith [hsp.c_pos, hfb.2],
          hsb.c, hsb.c⟩
      · cases hlu : lookupPpf ppfTbl iuh uh with
        | none => exact ⟨sp.c_ell, sp.c_ell, by nlinarith [hsp.c_pos, hfa.2], by nlinarith [hsp.c_pos, hfb.2],
            (fun hok => by cases hok), (fun hok => by cases hok)⟩
        | some xB =>
          cases hlv : lookupPpf ppfTbl ivh vh with
          | none => exact ⟨sp.c_ell, sp.c_ell, by nlinarith [hsp.c_pos, hfa.2], by nlinarith [hsp.c_pos, hfb.2],
              (fun hok => by cases hok), (fun hok => by cases hok)⟩
          | some yB =>
            obtain ⟨huh0, huh1, hx⟩ := lookupPpf_sound htbl hlu
            obtain ⟨hvh0, hvh1, hy⟩ := lookupPpf_sound htbl hlv
            have hgrad := Bmem_evalEllGradInt hsp hsb huh0 huh1 hvh0 hvh1 hx hy
            exact ⟨sp.c_ell * ellFa sp (qToReal uh) (qToReal vh),
              sp.c_ell * ellFb sp (qToReal uh) (qToReal vh),
              mul_le_mul_of_nonneg_left (ellFa_mono_2d hsp hh ha0 huh1 hauh hb0 hvh1 havh) hsp.c_pos.le,
              mul_le_mul_of_nonneg_left (ellFb_mono_2d hsp hh ha0 huh1 hauh hb0 hvh1 havh) hsp.c_pos.le,
              Bmem_mul hsb.c hgrad.1, Bmem_mul hsb.c hgrad.2⟩
    obtain ⟨la, lb, hla, hlb, hma0, hmb0⟩ := hlo
    obtain ⟨ua, ub, hua, hub, hma1, hmb1⟩ := hhi
    exact ⟨Bmem_hull hma0 hma1 ⟨le_trans (min_le_left _ _) hla, le_trans hua (le_max_right _ _)⟩,
      Bmem_hull hmb0 hmb1 ⟨le_trans (min_le_left _ _) hlb, le_trans hub (le_max_right _ _)⟩⟩

/-- Soundness of `evalLsbGradBoxQ`: for any interior point `(a, b) ∈ ([ul, uh] × [vl, vh]) ∩ (0, 1)²`,
the partial derivatives `Φ((y + r_sb x)/√(1 - r_sb²))` and `Φ((x + r_sb y)/√(1 - r_sb²))` of
`gaussLambda (-r_sb)` lie in `evalLsbGradBoxQ ...`. -/
theorem Bmem_evalLsbGradBoxQ {rsbB ssbB : B} {rsb : ℝ}
    (hr0 : 0 < rsb) (hr1 : rsb < 1) (hrB : Bmem rsbB rsb)
    (hsB : Bmem ssbB (Real.sqrt (1 - rsb ^ 2)))
    {ppfTbl : Array (QPair × B)} (htbl : checkPpfTable ppfTbl = true)
    {ul uh vl vh : QPair} (iul iuh ivl ivh : Nat)
    {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (haul : qToReal ul ≤ a) (hauh : a ≤ qToReal uh)
    (havl : qToReal vl ≤ b) (havh : b ≤ qToReal vh) :
    let sr := Real.sqrt (1 - rsb ^ 2)
    Bmem (evalLsbGradBoxQ rsbB ssbB ppfTbl ul uh vl vh iul iuh ivl ivh).1
      (gaussCdf ((gaussInv b + rsb * gaussInv a) / sr)) ∧
    Bmem (evalLsbGradBoxQ rsbB ssbB ppfTbl ul uh vl vh iul iuh ivl ivh).2
      (gaussCdf ((gaussInv a + rsb * gaussInv b) / sr)) := by
  dsimp only
  set sr := Real.sqrt (1 - rsb ^ 2)
  have hsr : 0 < sr := Real.sqrt_pos.mpr (by nlinarith)
  have hga := gaussCdf_mem_Ioo ((gaussInv b + rsb * gaussInv a) / sr)
  have hgb := gaussCdf_mem_Ioo ((gaussInv a + rsb * gaussInv b) / sr)
  have hinv_mono : ∀ {u₁ u₂ : ℝ}, 0 < u₁ → u₂ < 1 → u₁ ≤ u₂ → gaussInv u₁ ≤ gaussInv u₂ := by
    intro u₁ u₂ hu₁ hu₂ hle
    exact strictMonoOn_gaussInv.monotoneOn ⟨hu₁, lt_of_le_of_lt hle hu₂⟩ ⟨lt_of_lt_of_le hu₁ hle, hu₂⟩ hle
  have hcdf_mono : ∀ {z₁ z₂ : ℝ}, z₁ ≤ z₂ → gaussCdf z₁ ≤ gaussCdf z₂ := fun h =>
    strictMono_gaussCdf.monotone h
  unfold evalLsbGradBoxQ
  split_ifs with hbad
  · exact ⟨Bmem_unitPos hga.1.le hga.2.le, Bmem_unitPos hgb.1.le hgb.2.le⟩
  · have hlo : ∃ la lb, la ≤ gaussCdf ((gaussInv b + rsb * gaussInv a) / sr) ∧
        lb ≤ gaussCdf ((gaussInv a + rsb * gaussInv b) / sr) ∧
        Bmem (evalLsbGradPtQ rsbB ssbB ppfTbl ul vl iul ivl).1 la ∧
        Bmem (evalLsbGradPtQ rsbB ssbB ppfTbl ul vl iul ivl).2 lb := by
      unfold evalLsbGradPtQ
      split_ifs with h1 h2 h3
      · exact ⟨0, 0, hga.1.le, hgb.1.le, Bmem_unitPos le_rfl zero_le_one, Bmem_unitPos le_rfl zero_le_one⟩
      · exact ⟨0, 0, hga.1.le, hgb.1.le, Bmem_zero, Bmem_zero⟩
      · exfalso
        rcases Bool.or_eq_true_iff.mp h3 with h | h
        · have := qPairLe_sound h; rw [show qToReal (1, 1) = 1 by unfold qToReal; norm_num] at this; linarith
        · have := qPairLe_sound h; rw [show qToReal (1, 1) = 1 by unfold qToReal; norm_num] at this; linarith
      · cases hlu : lookupPpf ppfTbl iul ul with
        | none => exact ⟨0, 0, hga.1.le, hgb.1.le, (fun hok => by cases hok), (fun hok => by cases hok)⟩
        | some xB =>
          cases hlv : lookupPpf ppfTbl ivl vl with
          | none => exact ⟨0, 0, hga.1.le, hgb.1.le, (fun hok => by cases hok), (fun hok => by cases hok)⟩
          | some yB =>
            obtain ⟨hul0, hul1, hx⟩ := lookupPpf_sound htbl hlu
            obtain ⟨hvl0, hvl1, hy⟩ := lookupPpf_sound htbl hlv
            have hxa := hinv_mono hul0 ha1 haul
            have hyb := hinv_mono hvl0 hb1 havl
            exact ⟨gaussCdf ((gaussInv (qToReal vl) + rsb * gaussInv (qToReal ul)) / sr),
              gaussCdf ((gaussInv (qToReal ul) + rsb * gaussInv (qToReal vl)) / sr),
              hcdf_mono (div_le_div_of_nonneg_right (by nlinarith) hsr.le),
              hcdf_mono (div_le_div_of_nonneg_right (by nlinarith) hsr.le),
              Bmem_PhiFast (Bmem_div (Bmem_add hy (Bmem_mul hrB hx)) hsB),
              Bmem_PhiFast (Bmem_div (Bmem_add hx (Bmem_mul hrB hy)) hsB)⟩
    have hhi : ∃ ua ub, gaussCdf ((gaussInv b + rsb * gaussInv a) / sr) ≤ ua ∧
        gaussCdf ((gaussInv a + rsb * gaussInv b) / sr) ≤ ub ∧
        Bmem (evalLsbGradPtQ rsbB ssbB ppfTbl uh vh iuh ivh).1 ua ∧
        Bmem (evalLsbGradPtQ rsbB ssbB ppfTbl uh vh iuh ivh).2 ub := by
      unfold evalLsbGradPtQ
      split_ifs with h1 h2 h3
      · exact ⟨1, 1, hga.2.le, hgb.2.le, Bmem_unitPos zero_le_one le_rfl, Bmem_unitPos zero_le_one le_rfl⟩
      · exfalso
        rcases Bool.or_eq_true_iff.mp h2 with h | h
        · have := qPairLe_sound h; rw [show qToReal (0, 1) = 0 by unfold qToReal; norm_num] at this; linarith
        · have := qPairLe_sound h; rw [show qToReal (0, 1) = 0 by unfold qToReal; norm_num] at this; linarith
      · exact ⟨1, 1, hga.2.le, hgb.2.le, Bmem_one, Bmem_one⟩
      · cases hlu : lookupPpf ppfTbl iuh uh with
        | none => exact ⟨1, 1, hga.2.le, hgb.2.le, (fun hok => by cases hok), (fun hok => by cases hok)⟩
        | some xB =>
          cases hlv : lookupPpf ppfTbl ivh vh with
          | none => exact ⟨1, 1, hga.2.le, hgb.2.le, (fun hok => by cases hok), (fun hok => by cases hok)⟩
          | some yB =>
            obtain ⟨huh0, huh1, hx⟩ := lookupPpf_sound htbl hlu
            obtain ⟨hvh0, hvh1, hy⟩ := lookupPpf_sound htbl hlv
            have hxa := hinv_mono ha0 huh1 hauh
            have hyb := hinv_mono hb0 hvh1 havh
            exact ⟨gaussCdf ((gaussInv (qToReal vh) + rsb * gaussInv (qToReal uh)) / sr),
              gaussCdf ((gaussInv (qToReal uh) + rsb * gaussInv (qToReal vh)) / sr),
              hcdf_mono (div_le_div_of_nonneg_right (by nlinarith) hsr.le),
              hcdf_mono (div_le_div_of_nonneg_right (by nlinarith) hsr.le),
              Bmem_PhiFast (Bmem_div (Bmem_add hy (Bmem_mul hrB hx)) hsB),
              Bmem_PhiFast (Bmem_div (Bmem_add hx (Bmem_mul hrB hy)) hsB)⟩
    obtain ⟨la, lb, hla, hlb, hma0, hmb0⟩ := hlo
    obtain ⟨ua, ub, hua, hub, hma1, hmb1⟩ := hhi
    exact ⟨Bmem_hull hma0 hma1 ⟨le_trans (min_le_left _ _) hla, le_trans hua (le_max_right _ _)⟩,
      Bmem_hull hmb0 hmb1 ⟨le_trans (min_le_left _ _) hlb, le_trans hub (le_max_right _ _)⟩⟩

theorem Bmem_quadCenteredB {xInt yInt ac bc gc : B} {x y a b g : ℝ}
    (hx : Bmem xInt x) (hy : Bmem yInt y) (ha : Bmem ac a) (hb : Bmem bc b) (hg : Bmem gc g) :
    Bmem (quadCenteredB xInt yInt ac bc gc) (a * x ^ 2 + b * y ^ 2 + g * (x * y)) := by
  unfold quadCenteredB
  set x0 : ℝ := xInt.mid
  set y0 : ℝ := yInt.mid
  have hx0 : Bmem ⟨xInt.M, 0, xInt.ok⟩ x0 := fun _ => by
    dsimp only [x0]; unfold Bin B.mid B.rad; simp
  have hy0 : Bmem ⟨yInt.M, 0, yInt.ok⟩ y0 := fun _ => by
    dsimp only [y0]; unfold Bin B.mid B.rad; simp
  have hdx : Bmem (B.sub xInt ⟨xInt.M, 0, xInt.ok⟩) (x - x0) := Bmem_sub hx hx0
  have hdy : Bmem (B.sub yInt ⟨yInt.M, 0, yInt.ok⟩) (y - y0) := Bmem_sub hy hy0
  have hq0 : Bmem (B.add (B.add (B.mul ac (B.sq ⟨xInt.M, 0, xInt.ok⟩))
      (B.mul bc (B.sq ⟨yInt.M, 0, yInt.ok⟩))) (B.mul gc (B.mul ⟨xInt.M, 0, xInt.ok⟩ ⟨yInt.M, 0, yInt.ok⟩)))
      (a * x0 ^ 2 + b * y0 ^ 2 + g * (x0 * y0)) :=
    Bmem_add (Bmem_add (Bmem_mul ha (Bmem_sq hx0)) (Bmem_mul hb (Bmem_sq hy0)))
      (Bmem_mul hg (Bmem_mul hx0 hy0))
  have hgx : Bmem (B.add (B.scalePow2 (B.mul ac ⟨xInt.M, 0, xInt.ok⟩) 1) (B.mul gc ⟨yInt.M, 0, yInt.ok⟩))
      (2 * (a * x0) + g * y0) := by
    have h1 := Bmem_scalePow2 (Bmem_mul ha hx0) 1
    rw [show a * x0 * (2 : ℝ) ^ (1 : Int) = 2 * (a * x0) by norm_num; ring] at h1
    exact Bmem_add h1 (Bmem_mul hg hy0)
  have hgy : Bmem (B.add (B.scalePow2 (B.mul bc ⟨yInt.M, 0, yInt.ok⟩) 1) (B.mul gc ⟨xInt.M, 0, xInt.ok⟩))
      (2 * (b * y0) + g * x0) := by
    have h1 := Bmem_scalePow2 (Bmem_mul hb hy0) 1
    rw [show b * y0 * (2 : ℝ) ^ (1 : Int) = 2 * (b * y0) by norm_num; ring] at h1
    exact Bmem_add h1 (Bmem_mul hg hx0)
  have hres := Bmem_add (Bmem_add (Bmem_add hq0 (Bmem_mul hgx hdx)) (Bmem_mul hgy hdy))
    (Bmem_add (Bmem_add (Bmem_mul ha (Bmem_sq hdx)) (Bmem_mul hb (Bmem_sq hdy)))
      (Bmem_mul hg (Bmem_mul hdx hdy)))
  rwa [show a * x0 ^ 2 + b * y0 ^ 2 + g * (x0 * y0) + (2 * (a * x0) + g * y0) * (x - x0) +
      (2 * (b * y0) + g * x0) * (y - y0) +
      (a * (x - x0) ^ 2 + b * (y - y0) ^ 2 + g * ((x - x0) * (y - y0))) =
      a * x ^ 2 + b * y ^ 2 + g * (x * y) by ring] at hres

/-- Soundness of `evalEllJetXY` in `(x, y)` coordinates. -/
theorem Bmem_evalEllJetXY {sb : EllSpecB} {sp : EllSpec} (hsp : EllSpecValid sp)
    (hsb : EllSpecBMem sb sp) {xB yB : B} {x y : ℝ} (hx : Bmem xB x) (hy : Bmem yB y) :
    let j := evalEllJetXY sb xB yB
    Bmem j.rho (ellRho sp x y) ∧
    Bmem j.rx (-(ellDex sp x y * ellSx sp x y)) ∧
    Bmem j.ry (-(ellDex sp x y * ellSy sp x y)) ∧
    Bmem j.At (ellAtilde sp x y) ∧
    Bmem j.Bt (ellBtilde sp x y) ∧
    Bmem j.Ct (ellCtilde sp x y) ∧
    Bmem j.K (ellK sp x y) := by
  dsimp only [evalEllJetXY]
  have hR_pos : 0 < ellR sp x y := ellR_pos hsp.d_pos hsp.au_pos.le hsp.av_pos.le x y
  set uB := B.add xB yB
  set vB := B.sub xB yB
  set R2B := B.add (B.add (B.mul sb.au (B.sq uB)) (B.mul sb.av (B.sq vB))) sb.d2
  set RB := B.sqrt R2B
  set invRB := B.inv RB
  set invR3B := B.mul (B.sq invRB) invRB
  set dexB := B.mul sb.delta (exp16 (B.neg (B.sub RB sb.d)))
  set rhoB := B.add sb.r0 dexB
  set r2B := B.sq rhoB
  set s2B := B.sub B.one r2B
  set invS2B := B.inv s2B
  set sxB := B.mul (B.add (B.mul sb.au uB) (B.mul sb.av vB)) invRB
  set syB := B.mul (B.sub (B.mul sb.au uB) (B.mul sb.av vB)) invRB
  set auav4B := B.scalePow2 sb.auav 2
  set x2B := B.sq xB
  set y2B := B.sq yB
  set xyB := B.mul xB yB
  set sxxB := B.mul (B.add (B.mul auav4B y2B) sb.apd2) invR3B
  set syyB := B.mul (B.add (B.mul auav4B x2B) sb.apd2) invR3B
  set sxyB := B.mul (B.add (B.neg (B.mul auav4B xyB)) sb.amd2) invR3B
  set KB := B.mul (B.sub (B.sub (B.mul rhoB s2B) (B.mul rhoB (B.add x2B y2B)))
    (B.mul (B.add B.one r2B) xyB)) (B.sq invS2B)
  set KdexB := B.mul KB dexB
  set xpB := B.mul (B.add xB (B.mul rhoB yB)) invS2B
  set ypB := B.mul (B.add yB (B.mul rhoB xB)) invS2B
  have huB : Bmem uB (x + y) := Bmem_add hx hy
  have hvB : Bmem vB (x - y) := Bmem_sub hx hy
  have hR2B : Bmem R2B (sp.a_u * (x + y) ^ 2 + sp.a_v * (x - y) ^ 2 + sp.d_ell ^ 2) :=
    Bmem_add (Bmem_add (Bmem_mul hsb.au (Bmem_sq huB)) (Bmem_mul hsb.av (Bmem_sq hvB))) hsb.d2
  have hRB : Bmem RB (ellR sp x y) := Bmem_sqrt hR2B
  have hinvRB : Bmem invRB (ellR sp x y)⁻¹ := Bmem_inv hRB
  have hinvR3B : Bmem invR3B ((ellR sp x y) ^ 3)⁻¹ := by
    have h := Bmem_mul (Bmem_sq hinvRB) hinvRB
    rwa [show ((ellR sp x y)⁻¹) ^ 2 * (ellR sp x y)⁻¹ = ((ellR sp x y) ^ 3)⁻¹ by field_simp] at h
  have hdexB : Bmem dexB (ellDex sp x y) :=
    Bmem_mul hsb.delta (Bmem_exp16 (Bmem_neg (Bmem_sub hRB hsb.d)))
  have hrhoB : Bmem rhoB (ellRho sp x y) := Bmem_add hsb.r0 hdexB
  have hr2B : Bmem r2B (ellRho sp x y ^ 2) := Bmem_sq hrhoB
  have hs2B : Bmem s2B (1 - ellRho sp x y ^ 2) := Bmem_sub Bmem_one hr2B
  have hinvS2B : Bmem invS2B (1 - ellRho sp x y ^ 2)⁻¹ := Bmem_inv hs2B
  have hsxB : Bmem sxB (ellSx sp x y) := by
    have h := Bmem_mul (Bmem_add (Bmem_mul hsb.au huB) (Bmem_mul hsb.av hvB)) hinvRB
    rwa [← div_eq_mul_inv] at h
  have hsyB : Bmem syB (ellSy sp x y) := by
    have h := Bmem_mul (Bmem_sub (Bmem_mul hsb.au huB) (Bmem_mul hsb.av hvB)) hinvRB
    rwa [← div_eq_mul_inv] at h
  have hauav4B : Bmem auav4B (4 * sp.a_u * sp.a_v) := by
    have h := Bmem_scalePow2 hsb.auav 2
    rwa [show sp.a_u * sp.a_v * (2 : ℝ) ^ (2 : Int) = 4 * sp.a_u * sp.a_v by norm_num; ring] at h
  have hx2B : Bmem x2B (x ^ 2) := Bmem_sq hx
  have hy2B : Bmem y2B (y ^ 2) := Bmem_sq hy
  have hxyB : Bmem xyB (x * y) := Bmem_mul hx hy
  have hsxxB : Bmem sxxB (ellSxx sp x y) := by
    unfold ellSxx
    have h := Bmem_mul (Bmem_add (Bmem_mul hauav4B hy2B) hsb.apd2) hinvR3B
    rwa [← div_eq_mul_inv] at h
  have hsyyB : Bmem syyB (ellSyy sp x y) := by
    unfold ellSyy
    have h := Bmem_mul (Bmem_add (Bmem_mul hauav4B hx2B) hsb.apd2) hinvR3B
    rwa [← div_eq_mul_inv] at h
  have hsxyB : Bmem sxyB (ellSxy sp x y) := by
    unfold ellSxy
    have h := Bmem_mul (Bmem_add (Bmem_neg (Bmem_mul hauav4B hxyB)) hsb.amd2) hinvR3B
    rwa [show (-(4 * sp.a_u * sp.a_v * (x * y)) + (sp.a_u - sp.a_v) * sp.d_ell ^ 2) *
        ((ellR sp x y) ^ 3)⁻¹ =
      (-4 * sp.a_u * sp.a_v * x * y + (sp.a_u - sp.a_v) * sp.d_ell ^ 2) / ellR sp x y ^ 3 by
      rw [← div_eq_mul_inv]; ring] at h
  have hKB : Bmem KB (ellK sp x y) := by
    unfold ellK
    have h := Bmem_mul
      (Bmem_sub (Bmem_sub (Bmem_mul hrhoB hs2B) (Bmem_mul hrhoB (Bmem_add hx2B hy2B)))
        (Bmem_mul (Bmem_add Bmem_one hr2B) hxyB))
      (Bmem_sq hinvS2B)
    rwa [show (ellRho sp x y * (1 - ellRho sp x y ^ 2) - ellRho sp x y * (x ^ 2 + y ^ 2) -
        (1 + ellRho sp x y ^ 2) * (x * y)) * ((1 - ellRho sp x y ^ 2)⁻¹) ^ 2 =
      (ellRho sp x y * (1 - ellRho sp x y ^ 2) - ellRho sp x y * (x ^ 2 + y ^ 2) -
        (1 + ellRho sp x y ^ 2) * x * y) / (1 - ellRho sp x y ^ 2) ^ 2 by
      rw [inv_pow, ← div_eq_mul_inv]; ring] at h
  have hKdexB : Bmem KdexB (ellK sp x y * ellDex sp x y) := Bmem_mul hKB hdexB
  have hxpB : Bmem xpB (ellXp sp x y) := by
    unfold ellXp
    have h := Bmem_mul (Bmem_add hx (Bmem_mul hrhoB hy)) hinvS2B
    rwa [← div_eq_mul_inv] at h
  have hypB : Bmem ypB (ellYp sp x y) := by
    unfold ellYp
    have h := Bmem_mul (Bmem_add hy (Bmem_mul hrhoB hx)) hinvS2B
    rwa [← div_eq_mul_inv] at h
  have h2xpB : Bmem (B.scalePow2 xpB 1) (2 * ellXp sp x y) := by
    have h := Bmem_scalePow2 hxpB 1
    rwa [show ellXp sp x y * (2 : ℝ) ^ (1 : Int) = 2 * ellXp sp x y by norm_num; ring] at h
  have h2ypB : Bmem (B.scalePow2 ypB 1) (2 * ellYp sp x y) := by
    have h := Bmem_scalePow2 hypB 1
    rwa [show ellYp sp x y * (2 : ℝ) ^ (1 : Int) = 2 * ellYp sp x y by norm_num; ring] at h
  have hAtB : Bmem (B.add sb.r0 (B.mul dexB
      (B.sub (B.sub (B.sub B.one (B.mul (B.sub (B.scalePow2 xpB 1) xB) sxB))
        (B.sub (B.sq sxB) sxxB)) (B.mul KdexB (B.sq sxB))))) (ellAtilde sp x y) := by
    unfold ellAtilde
    exact Bmem_add hsb.r0 (Bmem_mul hdexB
      (Bmem_sub (Bmem_sub (Bmem_sub Bmem_one (Bmem_mul (Bmem_sub h2xpB hx) hsxB))
        (Bmem_sub (Bmem_sq hsxB) hsxxB)) (Bmem_mul hKdexB (Bmem_sq hsxB))))
  have hBtB : Bmem (B.add sb.r0 (B.mul dexB
      (B.sub (B.sub (B.sub B.one (B.mul (B.sub (B.scalePow2 ypB 1) yB) syB))
        (B.sub (B.sq syB) syyB)) (B.mul KdexB (B.sq syB))))) (ellBtilde sp x y) := by
    unfold ellBtilde
    exact Bmem_add hsb.r0 (Bmem_mul hdexB
      (Bmem_sub (Bmem_sub (Bmem_sub Bmem_one (Bmem_mul (Bmem_sub h2ypB hy) hsyB))
        (Bmem_sub (Bmem_sq hsyB) hsyyB)) (Bmem_mul hKdexB (Bmem_sq hsyB))))
  have hCtB : Bmem (B.add B.one (B.mul dexB
      (B.sub (B.sub (B.sub (B.neg (B.mul xpB syB)) (B.mul ypB sxB))
        (B.sub (B.mul sxB syB) sxyB)) (B.mul KdexB (B.mul sxB syB))))) (ellCtilde sp x y) := by
    unfold ellCtilde
    have h := Bmem_add Bmem_one (Bmem_mul hdexB
      (Bmem_sub (Bmem_sub (Bmem_sub (Bmem_neg (Bmem_mul hxpB hsyB)) (Bmem_mul hypB hsxB))
        (Bmem_sub (Bmem_mul hsxB hsyB) hsxyB)) (Bmem_mul hKdexB (Bmem_mul hsxB hsyB))))
    rwa [show 1 + ellDex sp x y *
        (-(ellXp sp x y * ellSy sp x y) - ellYp sp x y * ellSx sp x y -
          (ellSx sp x y * ellSy sp x y - ellSxy sp x y) -
          ellK sp x y * ellDex sp x y * (ellSx sp x y * ellSy sp x y)) =
      1 + ellDex sp x y *
        (-ellXp sp x y * ellSy sp x y - ellYp sp x y * ellSx sp x y -
          (ellSx sp x y * ellSy sp x y - ellSxy sp x y) -
          ellK sp x y * ellDex sp x y * ellSx sp x y * ellSy sp x y) by ring] at h
  exact ⟨hrhoB, Bmem_neg (Bmem_mul hdexB hsxB), Bmem_neg (Bmem_mul hdexB hsyB),
    hAtB, hBtB, hCtB, hKB⟩

/-- Soundness of `evalEllHess`: encloses `c * (F_{aa}, F_{ab}, F_{bb})` at any interior `(a, b)`
whose quantiles `(gaussInv a, gaussInv b)` lie in `(xB, yB)`. -/
theorem Bmem_evalEllHess {sb : EllSpecB} {sp : EllSpec} (hsp : EllSpecValid sp)
    (hsb : EllSpecBMem sb sp) {a b : ℝ} (_ha0 : 0 < a) (_ha1 : a < 1) (_hb0 : 0 < b) (_hb1 : b < 1)
    {xB yB : B} (hx : Bmem xB (gaussInv a)) (hy : Bmem yB (gaussInv b)) :
    let x := gaussInv a
    let y := gaussInv b
    let ρ := ellRho sp x y
    let H := evalEllHess sb xB yB
    Bmem H.1 (sp.c_ell * ((gaussPdf2 (-ρ) x y / gaussPdf x ^ 2) * ellAtilde sp x y)) ∧
    Bmem H.2.1 (sp.c_ell * ((gaussPdf2 (-ρ) x y / (gaussPdf x * gaussPdf y)) * ellCtilde sp x y)) ∧
    Bmem H.2.2 (sp.c_ell * ((gaussPdf2 (-ρ) x y / gaussPdf y ^ 2) * ellBtilde sp x y)) := by
  dsimp only [evalEllHess]
  set x := gaussInv a
  set y := gaussInv b
  set ρ := ellRho sp x y
  have hρ_lt : |ρ| < 1 := hsp.abs_ellRho_lt_one x y
  have hs_pos : 0 < 1 - ρ ^ 2 := one_sub_sq_pos hρ_lt
  have hsr_pos : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr hs_pos
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsq2pi : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  set j := evalEllJetXY sb xB yB
  obtain ⟨hrhoB, _, _, hAtB, hBtB, hCtB, _⟩ := Bmem_evalEllJetXY hsp hsb hx hy
  set r2B := B.sq j.rho
  set s2B := B.sub B.one r2B
  set srB := B.sqrt s2B
  set invS2B := B.inv s2B
  have hr2B : Bmem r2B (ρ ^ 2) := Bmem_sq hrhoB
  have hs2B : Bmem s2B (1 - ρ ^ 2) := Bmem_sub Bmem_one hr2B
  have hsrB : Bmem srB (Real.sqrt (1 - ρ ^ 2)) := Bmem_sqrt hs2B
  have hinvS2B : Bmem invS2B (1 - ρ ^ 2)⁻¹ := Bmem_inv hs2B
  have hi2sB : Bmem (B.scalePow2 invS2B (-1)) (1 / (2 * (1 - ρ ^ 2))) := by
    have h := Bmem_scalePow2 hinvS2B (-1)
    rwa [show (1 - ρ ^ 2)⁻¹ * (2 : ℝ) ^ (-1 : Int) = 1 / (2 * (1 - ρ ^ 2)) by
      rw [zpow_neg_one]; field_simp [hs_pos.ne']] at h
  have hk1B : Bmem (B.sub B.one (B.scalePow2 r2B 1)) (1 - 2 * ρ ^ 2) := by
    have h := Bmem_scalePow2 hr2B 1
    rw [show ρ ^ 2 * (2 : ℝ) ^ (1 : Int) = 2 * ρ ^ 2 by norm_num; ring] at h
    exact Bmem_sub Bmem_one h
  have hnegI2sB := Bmem_neg hi2sB
  have hneg2RhoI2sB : Bmem (B.neg (B.mul j.rho invS2B)) (-(ρ / (1 - ρ ^ 2))) := by
    have h := Bmem_neg (Bmem_mul hrhoB hinvS2B)
    rwa [← div_eq_mul_inv] at h
  have hnegR2I2sB := Bmem_neg (Bmem_mul hr2B hi2sB)
  have heaaB := Bmem_quadCenteredB hx hy (Bmem_mul hk1B hi2sB) hnegI2sB hneg2RhoI2sB
  have hebbB := Bmem_quadCenteredB hx hy hnegI2sB (Bmem_mul hk1B hi2sB) hneg2RhoI2sB
  have heabB := Bmem_quadCenteredB hx hy hnegR2I2sB hnegR2I2sB hneg2RhoI2sB
  have hscB := Bmem_div hsb.c hsrB
  -- Exact Gaussian density ratio identities!
  have hpref_sq : (1 / (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))) / (1 / Real.sqrt (2 * Real.pi)) ^ 2 =
      1 / Real.sqrt (1 - ρ ^ 2) := by
    rw [div_pow, one_pow, hsq2pi]
    field_simp [hpi_pos.ne', hsr_pos.ne']
  have hrat_aa : gaussPdf2 (-ρ) x y / gaussPdf x ^ 2 =
      (1 / Real.sqrt (1 - ρ ^ 2)) *
        Real.exp ((1 - 2 * ρ ^ 2) * (1 / (2 * (1 - ρ ^ 2))) * x ^ 2 +
          -(1 / (2 * (1 - ρ ^ 2))) * y ^ 2 + -(ρ / (1 - ρ ^ 2)) * (x * y)) := by
    unfold gaussPdf2 gaussPdf
    rw [mul_pow, ← Real.exp_nat_mul, neg_sq]
    rw [mul_div_mul_comm, hpref_sq, ← Real.exp_sub]
    congr 2; field_simp [hs_pos.ne']; ring
  have hrat_bb : gaussPdf2 (-ρ) x y / gaussPdf y ^ 2 =
      (1 / Real.sqrt (1 - ρ ^ 2)) *
        Real.exp (-(1 / (2 * (1 - ρ ^ 2))) * x ^ 2 +
          (1 - 2 * ρ ^ 2) * (1 / (2 * (1 - ρ ^ 2))) * y ^ 2 + -(ρ / (1 - ρ ^ 2)) * (x * y)) := by
    unfold gaussPdf2 gaussPdf
    rw [mul_pow, ← Real.exp_nat_mul, neg_sq]
    rw [mul_div_mul_comm, hpref_sq, ← Real.exp_sub]
    congr 2; field_simp [hs_pos.ne']; ring
  have hrat_ab : gaussPdf2 (-ρ) x y / (gaussPdf x * gaussPdf y) =
      (1 / Real.sqrt (1 - ρ ^ 2)) *
        Real.exp (-(ρ ^ 2 * (1 / (2 * (1 - ρ ^ 2)))) * x ^ 2 +
          -(ρ ^ 2 * (1 / (2 * (1 - ρ ^ 2)))) * y ^ 2 + -(ρ / (1 - ρ ^ 2)) * (x * y)) := by
    unfold gaussPdf2 gaussPdf
    have hmul : (1 / Real.sqrt (2 * Real.pi) * Real.exp (-(x ^ 2) / 2)) *
        (1 / Real.sqrt (2 * Real.pi) * Real.exp (-(y ^ 2) / 2)) =
        (1 / Real.sqrt (2 * Real.pi)) ^ 2 * Real.exp (-(x ^ 2) / 2 + -(y ^ 2) / 2) := by
      rw [Real.exp_add]; ring
    rw [hmul, neg_sq, mul_div_mul_comm, hpref_sq, ← Real.exp_sub]
    congr 2; field_simp [hs_pos.ne']; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hrat_aa]
    have h := Bmem_mul (Bmem_mul hscB (Bmem_exp16 heaaB)) hAtB
    rwa [show sp.c_ell / Real.sqrt (1 - ρ ^ 2) *
        Real.exp ((1 - 2 * ρ ^ 2) * (1 / (2 * (1 - ρ ^ 2))) * x ^ 2 +
          -(1 / (2 * (1 - ρ ^ 2))) * y ^ 2 + -(ρ / (1 - ρ ^ 2)) * (x * y)) * ellAtilde sp x y =
      sp.c_ell * (1 / Real.sqrt (1 - ρ ^ 2) *
        Real.exp ((1 - 2 * ρ ^ 2) * (1 / (2 * (1 - ρ ^ 2))) * x ^ 2 +
          -(1 / (2 * (1 - ρ ^ 2))) * y ^ 2 + -(ρ / (1 - ρ ^ 2)) * (x * y)) * ellAtilde sp x y) by
      ring] at h
  · rw [hrat_ab]
    have h := Bmem_mul (Bmem_mul hscB (Bmem_exp16 heabB)) hCtB
    rwa [show sp.c_ell / Real.sqrt (1 - ρ ^ 2) *
        Real.exp (-(ρ ^ 2 * (1 / (2 * (1 - ρ ^ 2)))) * x ^ 2 +
          -(ρ ^ 2 * (1 / (2 * (1 - ρ ^ 2)))) * y ^ 2 + -(ρ / (1 - ρ ^ 2)) * (x * y)) * ellCtilde sp x y =
      sp.c_ell * (1 / Real.sqrt (1 - ρ ^ 2) *
        Real.exp (-(ρ ^ 2 * (1 / (2 * (1 - ρ ^ 2)))) * x ^ 2 +
          -(ρ ^ 2 * (1 / (2 * (1 - ρ ^ 2)))) * y ^ 2 + -(ρ / (1 - ρ ^ 2)) * (x * y)) * ellCtilde sp x y) by
      ring] at h
  · rw [hrat_bb]
    have h := Bmem_mul (Bmem_mul hscB (Bmem_exp16 hebbB)) hBtB
    rwa [show sp.c_ell / Real.sqrt (1 - ρ ^ 2) *
        Real.exp (-(1 / (2 * (1 - ρ ^ 2))) * x ^ 2 +
          (1 - 2 * ρ ^ 2) * (1 / (2 * (1 - ρ ^ 2))) * y ^ 2 + -(ρ / (1 - ρ ^ 2)) * (x * y)) * ellBtilde sp x y =
      sp.c_ell * (1 / Real.sqrt (1 - ρ ^ 2) *
        Real.exp (-(1 / (2 * (1 - ρ ^ 2))) * x ^ 2 +
          (1 - 2 * ρ ^ 2) * (1 / (2 * (1 - ρ ^ 2))) * y ^ 2 + -(ρ / (1 - ρ ^ 2)) * (x * y)) * ellBtilde sp x y) by
      ring] at h

end YuQ9.Ell

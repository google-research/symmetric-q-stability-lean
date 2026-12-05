/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Ell.EllHessEval
import YuQ9.Ell.Hessian
import YuQ9.Cert.Ball96ExtSound

/-!
# `YuQ9.Ell.EllHessSound`: Soundness of the Pure-Kernel 2D Global Hessian Verifier

Connects the pure-`Init` computational checker in `YuQ9/Ell/EllHessEval.lean` to
`YuQ9.Ell.EllSpecValid`, `Real.sin (Real.pi * sp.r / 2) ≤ sp.r_sb`, and
`YuQ9.Ell.EllGlobalHessPos` (Lemma 6.2 of `refs/yu_q9_end_to_end_proof.tex`).

Main theorems:
* `ellSpecValid_of_check`
* `ellHessHeader_sound`
* `checkHess2DTreeAux_sound`
* `checkHess2DRect_sound`
* `ellGlobalHessPos_of_check` (single-tree certificate)
* `ellGlobalHessPos_of_rectCover` (arbitrary sharded-rectangle cover)
-/

namespace YuQ9.Ell

open Set YuHalf.Cert

/-! ## 0. Soundness of `exp16` (16-Entry Table + Degree-8 Taylor Exponential) -/

theorem Bmem_ln2Div16Lit : Bmem ln2Div16Lit (Real.log 2 / 16) := by
  rw [ln2Div16Lit_eq]
  have h := Bmem_scalePow2 Bmem_ln2Ball (-4)
  rwa [show Real.log 2 * (2 : ℝ) ^ (-4 : Int) = Real.log 2 / 16 by norm_num; ring] at h

theorem Bmem_pow2Frac16 {j : Nat} (hj : j < 16) :
    Bmem (pow2Frac16 j) (Real.exp ((j : ℝ) * (Real.log 2 / 16))) := by
  have heq := pow2Frac16_eq_fin ⟨j, hj⟩
  dsimp only at heq
  rw [heq]
  exact Bmem_exp (Bmem_mul (by simpa using Bmem_ofInt (Int.ofNat j)) Bmem_ln2Div16Lit)

theorem Bmem_inv32B : Bmem inv32B (1 / 32) := by
  intro _
  rw [Bin_iff_Icc]
  have hM : inv32B.M = 2 ^ 192 + 2 ^ 91 := rfl
  have hR : inv32B.R = 0 := rfl
  unfold B.lbOf B.ubOf B.mid B.rad
  rw [hM, hR]; push_cast
  constructor <;> norm_num

theorem Bmem_negInv32B : Bmem negInv32B (-1 / 32) := by
  intro _
  rw [Bin_iff_Icc]
  have hM : negInv32B.M = 2 ^ 192 - 2 ^ 91 := rfl
  have hR : negInv32B.R = 0 := rfl
  unfold B.lbOf B.ubOf B.mid B.rad
  rw [hM, hR]; norm_num

theorem expHornerPlain_eq (r : B) : ∀ (k : Nat) (acc : B),
    expHornerPlain r k acc = B.expHorner r k acc
  | 0, _ => rfl
  | k + 1, acc => by
    unfold expHornerPlain B.expHorner
    rw [B.withStrict_eq]
    exact expHornerPlain_eq r k _

theorem Bmem_expPt16 {p : B} {x : ℝ} (hp : Bmem p x) :
    Bmem (expPt16 p) (Real.exp x) := by
  unfold expPt16
  cases hle : B.le p B.neg67
  · simp only [Bool.false_eq_true, ↓reduceIte]
    set m : ℤ := expHint16 p
    set q : ℤ := Int.ediv m 16
    set rem : ℕ := Int.toNat (Int.emod m 16)
    have hrem_nn : (0 : ℤ) ≤ Int.emod m 16 := Int.emod_nonneg m (by norm_num)
    have hrem_lt_int : Int.emod m 16 < 16 := Int.emod_lt_of_pos m (by norm_num)
    have hrem_lt : rem < 16 := by dsimp [rem]; omega
    have hrem_cast : (rem : ℤ) = Int.emod m 16 := Int.toNat_of_nonneg hrem_nn
    have hm_split : 16 * q + (rem : ℤ) = m := by
      rw [hrem_cast]
      change 16 * (m / 16) + m % 16 = m
      omega
    set rReal : ℝ := x - (m : ℝ) * (Real.log 2 / 16)
    have hr : Bmem (B.sub p (B.mul (B.ofInt m) ln2Div16Lit)) rReal :=
      Bmem_sub hp (Bmem_mul (Bmem_ofInt m) Bmem_ln2Div16Lit)
    have hpoly : Bmem (expHornerPlain (B.sub p (B.mul (B.ofInt m) ln2Div16Lit)) 8 B.one)
        (∑ j ∈ Finset.range 9, rReal ^ j / (j.factorial : ℝ)) := by
      rw [expHornerPlain_eq, ← expPosTail_zero_left rReal 8]
      exact Bmem_expHorner hr 8 0 (by rw [expPosTail_zero_right]; exact Bmem_one)
    have hexpR : Bmem
        ⟨(expHornerPlain (B.sub p (B.mul (B.ofInt m) ln2Div16Lit)) 8 B.one).M,
         Nat.add (expHornerPlain (B.sub p (B.mul (B.ofInt m) ln2Div16Lit)) 8 B.one).R
           (Nat.shiftLeft 1 34),
         band
           (band (B.le negInv32B (B.sub p (B.mul (B.ofInt m) ln2Div16Lit)))
             (B.le (B.sub p (B.mul (B.ofInt m) ln2Div16Lit)) inv32B))
           (expHornerPlain (B.sub p (B.mul (B.ofInt m) ln2Div16Lit)) 8 B.one).ok⟩
        (Real.exp rReal) := by
      refine Bmem_padRadius hpoly fun hdom _ => ?_
      obtain ⟨hlo, hhi⟩ := band_eq_true_iff.mp hdom
      have hr_lo : -1 / 32 ≤ rReal := B.le_sound hlo Bmem_negInv32B hr
      have hr_hi : rReal ≤ 1 / 32 := B.le_sound hhi hr Bmem_inv32B
      have habs : |rReal| ≤ 1 / 32 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hbd := Real.exp_bound (n := 9) (by linarith : |rReal| ≤ 1) (by omega)
      have hpow : |rReal| ^ 9 ≤ (1 / 32 : ℝ) ^ 9 := pow_le_pow_left₀ (abs_nonneg rReal) habs 9
      have hsh : ((Nat.shiftLeft 1 34 : ℕ) : ℝ) = 2 ^ 34 := by
        rw [show Nat.shiftLeft 1 34 = 2 ^ 34 from rfl]; norm_num
      rw [hsh]
      refine hbd.trans ?_
      calc |rReal| ^ 9 * ((Nat.succ 9 : ℕ) / ((Nat.factorial 9 : ℕ) * (9 : ℕ)))
          ≤ (1 / 32 : ℝ) ^ 9 * ((Nat.succ 9 : ℕ) / ((Nat.factorial 9 : ℕ) * (9 : ℕ))) :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
        _ ≤ (2 : ℝ) ^ 34 / 2 ^ 96 := by norm_num [Nat.factorial]
    have hprod := Bmem_scalePow2 (Bmem_mul (Bmem_pow2Frac16 hrem_lt) hexpR) q
    have hexp_eq :
        Real.exp ((rem : ℝ) * (Real.log 2 / 16)) * Real.exp rReal * (2 : ℝ) ^ q = Real.exp x := by
      have h2q : (2 : ℝ) ^ q = Real.exp ((q : ℝ) * Real.log 2) := by
        rw [mul_comm (q : ℝ) (Real.log 2), Real.exp_mul,
          Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_intCast]
      rw [h2q, ← Real.exp_add, ← Real.exp_add]
      congr 1
      have hm_r : (16 : ℝ) * (q : ℝ) + (rem : ℝ) = (m : ℝ) := by exact_mod_cast hm_split
      dsimp [rReal]
      linear_combination (Real.log 2 / 16) * hm_r
    rwa [hexp_eq] at hprod
  · simp only [↓reduceIte]
    intro hok
    have hx : x ≤ -67 := B.le_sound hle hp Bmem_neg67
    apply Bin_fromNonnegBounds
    · simp; exact (Real.exp_pos x).le
    · simp only [Nat.cast_one]
      exact (Real.exp_le_exp.mpr hx).trans exp_neg67_le

private theorem mul_ok_right {a b : B} (h : (B.mul a b).ok = true) : b.ok = true := by
  unfold B.mul at h
  dsimp only at h
  cases hnn : band (B.isNonnegRaw a) (B.isNonnegRaw b)
  · rw [hnn, bsel_false] at h
    exact (band_eq_true_iff.mp h).2
  · rw [hnn, bsel_true] at h
    unfold B.mulNonnegR at h
    dsimp only at h
    cases hz : bor (Nat.beq (B.hiNat a) 0) (Nat.beq (B.hiNat b) 0)
    · rw [hz, bsel_false] at h
      exact (band_eq_true_iff.mp h).2
    · rw [hz, bsel_true] at h
      exact (band_eq_true_iff.mp h).2

private theorem scalePow2_ok (a : B) (k : Int) : (B.scalePow2 a k).ok = a.ok := by
  cases k <;> rfl

private theorem expPt16_ok_imp {p : B} (hok : (expPt16 p).ok = true) : p.ok = true := by
  unfold expPt16 at hok
  dsimp only at hok
  cases hle : B.le p B.neg67
  · rw [hle] at hok
    simp only [Bool.false_eq_true, ↓reduceIte] at hok
    set rB := B.sub p (B.mul (B.ofInt (expHint16 p)) ln2Div16Lit)
    set polyB := expHornerPlain rB 8 B.one
    set padB : B := ⟨polyB.M, Nat.add polyB.R (Nat.shiftLeft 1 34),
      band (band (B.le negInv32B rB) (B.le rB inv32B)) polyB.ok⟩
    have h1 : (B.mul (pow2Frac16 (Int.toNat (Int.emod (expHint16 p) 16))) padB).ok = true := by
      rwa [scalePow2_ok] at hok
    have h2 : padB.ok = true := mul_ok_right h1
    have hle1 := (band_eq_true_iff.mp (band_eq_true_iff.mp h2).1).1
    have hsub_ok := (band_eq_true_iff.mp (band_eq_true_iff.mp hle1).1).2
    exact (band_eq_true_iff.mp hsub_ok).1
  · rw [hle] at hok
    exact (band_eq_true_iff.mp (band_eq_true_iff.mp hle).1).1

theorem Bmem_exp16 {a : B} {x : ℝ} (ha : Bmem a x) :
    Bmem (exp16 a) (Real.exp x) := by
  unfold exp16
  cases hr0 : Nat.beq a.R 0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    intro hok
    have ha_ok : a.ok = true := by
      have hlo := (band_eq_true_iff.mp hok).1
      have hlb := expPt16_ok_imp hlo
      rwa [(B.lowerBall_spec a).1] at hlb
    have hxa := (Bin_iff_Icc a x).mp (ha ha_ok)
    have h1 : Real.exp a.lbOf ≤ Real.exp x := Real.exp_le_exp.mpr hxa.1
    have h2 : Real.exp x ≤ Real.exp a.ubOf := Real.exp_le_exp.mpr hxa.2
    exact Bmem_hull (Bmem_expPt16 (Bmem_lowerBall_lbOf a)) (Bmem_expPt16 (Bmem_upperBall_ubOf a))
      ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_max_right _ _)⟩ hok
  · simp only [↓reduceIte]
    exact Bmem_expPt16 ha

/-! ## 1. Rational Pair Semantics & Parameter Validity Soundness -/

/-- Real value `n / d` of an exact rational pair `(n, d)`. -/
noncomputable def qToReal (q : QPair) : ℝ :=
  (q.1 : ℝ) / (q.2 : ℝ)

theorem Bmem_qToB (q : QPair) : Bmem (qToB q) (qToReal q) :=
  Bmem_ofRat q.1 q.2

theorem qPos_sound {q : QPair} (h : qPos q = true) : 0 < qToReal q := by
  rcases q with ⟨n, d⟩
  unfold qPos at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  unfold qToReal
  exact div_pos (by exact_mod_cast h.2) (by exact_mod_cast h.1)

theorem qLt_sound {a b : QPair} (h : qLt a b = true) : qToReal a < qToReal b := by
  rcases a with ⟨n1, d1⟩
  rcases b with ⟨n2, d2⟩
  unfold qLt at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hd1, hd2⟩, hmul⟩ := h
  unfold qToReal
  have hd1r : (0 : ℝ) < d1 := by exact_mod_cast hd1
  have hd2r : (0 : ℝ) < d2 := by exact_mod_cast hd2
  rw [div_lt_div_iff₀ hd1r hd2r]
  exact_mod_cast hmul

theorem qPairLe_sound {a b : QPair} (h : qLe a b = true) : qToReal a ≤ qToReal b := by
  rcases a with ⟨n1, d1⟩
  rcases b with ⟨n2, d2⟩
  unfold qLe at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hd1, hd2⟩, hmul⟩ := h
  unfold qToReal
  have hd1r : (0 : ℝ) < d1 := by exact_mod_cast hd1
  have hd2r : (0 : ℝ) < d2 := by exact_mod_cast hd2
  rw [div_le_div_iff₀ hd1r hd2r]
  exact_mod_cast hmul

/-- Real `EllSpec` corresponding to an exact rational `EllSpecQ`. -/
noncomputable def ellSpecQToReal (sp : EllSpecQ) : EllSpec where
  r := qToReal sp.r
  r_ell0 := qToReal sp.r_ell0
  r_ell1 := qToReal sp.r_ell1
  r_sb := qToReal sp.r_sb
  c_ell := qToReal sp.c_ell
  a_u := qToReal sp.a_u
  a_v := qToReal sp.a_v
  d_ell := qToReal sp.d_ell
  eps := qToReal sp.eps

theorem ellSpecValid_of_check {sp : EllSpecQ} (h : checkEllSpecValidQ sp = true) :
    EllSpecValid (ellSpecQToReal sp) := by
  unfold checkEllSpecValidQ at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  have hz : qToReal (0, 1) = 0 := by unfold qToReal; norm_num
  have ho : qToReal (1, 1) = 1 := by unfold qToReal; norm_num
  refine
    { r_pos := by simpa [ellSpecQToReal, hz] using qLt_sound h1
      r_lt_r0 := qLt_sound h2
      r0_lt_r1 := qLt_sound h3
      r1_lt_rsb := qLt_sound h4
      rsb_lt_one := by simpa [ellSpecQToReal, ho] using qLt_sound h5
      c_pos := by simpa [ellSpecQToReal, hz] using qLt_sound h6
      c_lt_one := by simpa [ellSpecQToReal, ho] using qLt_sound h7
      au_pos := qPos_sound h8
      av_pos := qPos_sound h9
      d_pos := qPos_sound h10
      eps_pos := qPos_sound h11 }

/-! ## 2. Field Membership Lemmas for `mkEllSpecB` -/

/-- Bundles `Bmem` enclosures for every pre-evaluated field of `EllSpecB`. -/
structure EllSpecBMem (sb : EllSpecB) (sp : EllSpec) : Prop where
  r : Bmem sb.r sp.r
  r2 : Bmem sb.r2 (sp.r ^ 2)
  r0 : Bmem sb.r0 sp.r_ell0
  r1 : Bmem sb.r1 sp.r_ell1
  rsb : Bmem sb.rsb sp.r_sb
  c : Bmem sb.c sp.c_ell
  c0 : Bmem sb.c0 (1 - sp.c_ell)
  au : Bmem sb.au sp.a_u
  av : Bmem sb.av sp.a_v
  d : Bmem sb.d sp.d_ell
  d2 : Bmem sb.d2 (sp.d_ell ^ 2)
  eps : Bmem sb.eps sp.eps
  delta : Bmem sb.delta (ellDelta sp)
  ap : Bmem sb.ap (sp.a_u + sp.a_v)
  am : Bmem sb.am (sp.a_u - sp.a_v)
  auav : Bmem sb.auav (sp.a_u * sp.a_v)
  apd2 : Bmem sb.apd2 ((sp.a_u + sp.a_v) * sp.d_ell ^ 2)
  amd2 : Bmem sb.amd2 ((sp.a_u - sp.a_v) * sp.d_ell ^ 2)
  amin : Bmem sb.amin (min sp.a_u sp.a_v)

theorem ellSpecBMem_mk (sp : EllSpecQ) :
    EllSpecBMem (mkEllSpecB sp) (ellSpecQToReal sp) := by
  unfold mkEllSpecB ellSpecQToReal
  refine
    { r := Bmem_qToB sp.r
      r2 := Bmem_sq (Bmem_qToB sp.r)
      r0 := Bmem_qToB sp.r_ell0
      r1 := Bmem_qToB sp.r_ell1
      rsb := Bmem_qToB sp.r_sb
      c := Bmem_qToB sp.c_ell
      c0 := Bmem_sub Bmem_one (Bmem_qToB sp.c_ell)
      au := Bmem_qToB sp.a_u
      av := Bmem_qToB sp.a_v
      d := Bmem_qToB sp.d_ell
      d2 := Bmem_sq (Bmem_qToB sp.d_ell)
      eps := Bmem_qToB sp.eps
      delta := Bmem_sub (Bmem_qToB sp.r_ell1) (Bmem_qToB sp.r_ell0)
      ap := Bmem_add (Bmem_qToB sp.a_u) (Bmem_qToB sp.a_v)
      am := Bmem_sub (Bmem_qToB sp.a_u) (Bmem_qToB sp.a_v)
      auav := Bmem_mul (Bmem_qToB sp.a_u) (Bmem_qToB sp.a_v)
      apd2 := Bmem_mul (Bmem_add (Bmem_qToB sp.a_u) (Bmem_qToB sp.a_v)) (Bmem_sq (Bmem_qToB sp.d_ell))
      amd2 := Bmem_mul (Bmem_sub (Bmem_qToB sp.a_u) (Bmem_qToB sp.a_v)) (Bmem_sq (Bmem_qToB sp.d_ell))
      amin := Bmem_min (Bmem_qToB sp.a_u) (Bmem_qToB sp.a_v) }

/-! ## 3. Soundness of `checkSinPiHalfLe`, `checkEllTail`, `checkUVBounds`, `checkEllHessHeader` -/

theorem sin_pi_r_div_two_le_of_check {sb : EllSpecB} {sp : EllSpec} (hm : EllSpecBMem sb sp)
    (h : checkSinPiHalfLe sb = true) :
    Real.sin (Real.pi * sp.r / 2) ≤ sp.r_sb := by
  unfold checkSinPiHalfLe at h
  have harg : Bmem (B.mul B.halfPiBall sb.r) (Real.pi * sp.r / 2) := by
    have h1 := Bmem_mul Bmem_halfPiBall hm.r
    rwa [show Real.pi / 2 * sp.r = Real.pi * sp.r / 2 by ring] at h1
  exact B.le_sound h (Bmem_sin harg) hm.rsb

theorem ellTail_of_check {sb : EllSpecB} {sp : EllSpec} (hm : EllSpecBMem sb sp)
    {R0B : B} {R₀ : ℝ} (hR0 : Bmem R0B R₀)
    (h : checkEllTail sb R0B = true) :
    1 ≤ R₀ ∧
    0 < ellAtildeTail sp R₀ ∧
    0 < ellCtildeLo sp R₀ ∧
    sp.r ^ 2 * ellCtildeHi sp R₀ ^ 2 < ellAtildeTail sp R₀ ^ 2 := by
  unfold checkEllTail at h
  cases hle1 : B.le B.one R0B
  · rw [hle1] at h; simp at h
  · rw [hle1] at h
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    obtain ⟨⟨hAtPos, hCtPos⟩, hDetLt⟩ := h
    have h1le : 1 ≤ R₀ := B.le_sound hle1 Bmem_one hR0
    have he0 : Bmem (B.exp (B.neg (B.sub R0B sb.d))) (ellTailE0 sp R₀) :=
      Bmem_exp (Bmem_neg (Bmem_sub hR0 hm.d))
    have he02 : Bmem (B.sq (B.exp (B.neg (B.sub R0B sb.d)))) (ellTailE0 sp R₀ ^ 2) :=
      Bmem_sq he0
    have hsqrtAp : Bmem (B.sqrt sb.ap) (Real.sqrt (sp.a_u + sp.a_v)) :=
      Bmem_sqrt hm.ap
    have h2amin : Bmem (B.scalePow2 sb.amin 1) (2 * min sp.a_u sp.a_v) := by
      have h1 := Bmem_scalePow2 hm.amin 1
      rwa [show min sp.a_u sp.a_v * (2 : ℝ) ^ (1 : Int) = 2 * min sp.a_u sp.a_v by norm_num; ring] at h1
    have h4amin : Bmem (B.scalePow2 sb.amin 2) (4 * min sp.a_u sp.a_v) := by
      have h1 := Bmem_scalePow2 hm.amin 2
      rwa [show min sp.a_u sp.a_v * (2 : ℝ) ^ (2 : Int) = 4 * min sp.a_u sp.a_v by norm_num; ring] at h1
    have h2r1 : Bmem (B.scalePow2 sb.r1 1) (2 * sp.r_ell1) := by
      have h1 := Bmem_scalePow2 hm.r1 1
      rwa [show sp.r_ell1 * (2 : ℝ) ^ (1 : Int) = 2 * sp.r_ell1 by norm_num; ring] at h1
    have hsqrt2Amin : Bmem (B.sqrt (B.scalePow2 sb.amin 1)) (Real.sqrt (2 * min sp.a_u sp.a_v)) :=
      Bmem_sqrt h2amin
    have hsmin2 : Bmem (B.sub B.one (B.sq sb.r1)) (1 - sp.r_ell1 ^ 2) :=
      Bmem_sub Bmem_one (Bmem_sq hm.r1)
    have habsAm : Bmem (B.max sb.am (B.neg sb.am)) |sp.a_u - sp.a_v| := by
      rw [abs_eq_max_neg]
      exact Bmem_max hm.am (Bmem_neg hm.am)
    have hs2Tail : Bmem (B.div (B.add (B.max sb.am (B.neg sb.am)) sb.ap) R0B) (ellTailS2 sp R₀) :=
      Bmem_div (Bmem_add habsAm hm.ap) hR0
    have ht1 : Bmem
        (B.mul
          (B.mul
            (B.div
              (B.mul (B.mul (B.mul B.two (B.add B.one sb.r1)) sb.delta) sb.ap.sqrt)
              (B.mul (sb.amin.scalePow2 1).sqrt (B.sub B.one sb.r1.sq)))
            R0B)
          (B.exp (B.neg (B.sub R0B sb.d))))
        (ellTailT1 sp R₀) := by
      unfold ellTailT1
      exact Bmem_mul
        (Bmem_mul
          (Bmem_div
            (Bmem_mul (Bmem_mul (Bmem_mul Bmem_two (Bmem_add Bmem_one hm.r1)) hm.delta) hsqrtAp)
            (Bmem_mul hsqrt2Amin hsmin2))
          hR0)
        he0
    have ht2 : Bmem
        (B.mul
          (B.mul
            (B.div (B.mul sb.delta.sq sb.ap) (B.sub B.one sb.r1.sq).sq)
            (B.add sb.r1
              (B.mul
                (B.div
                  (B.add (B.add (sb.r1.scalePow2 1) B.one) sb.r1.sq)
                  (sb.amin.scalePow2 2))
                R0B.sq)))
          (B.exp (B.neg (B.sub R0B sb.d))).sq)
        (ellTailT2 sp R₀) := by
      unfold ellTailT2
      exact Bmem_mul
        (Bmem_mul
          (Bmem_div (Bmem_mul (Bmem_sq hm.delta) hm.ap) (Bmem_sq hsmin2))
          (Bmem_add hm.r1
            (Bmem_mul
              (Bmem_div
                (Bmem_add (Bmem_add h2r1 Bmem_one) (Bmem_sq hm.r1))
                h4amin)
              (Bmem_sq hR0))))
        he02
    have ht3 : Bmem
        (B.mul (B.mul (B.mul sb.delta sb.ap) (B.add B.one (B.div B.one R0B)))
          (B.exp (B.neg (B.sub R0B sb.d))))
        (ellTailT3 sp R₀) := by
      unfold ellTailT3
      exact Bmem_mul (Bmem_mul (Bmem_mul hm.delta hm.ap) (Bmem_add Bmem_one (Bmem_div Bmem_one hR0))) he0
    have ht3c : Bmem
        (B.mul (B.mul sb.delta (B.add sb.ap (((sb.am.max sb.am.neg).add sb.ap).div R0B)))
          (B.exp (B.neg (B.sub R0B sb.d))))
        (ellTailT3c sp R₀) := by
      unfold ellTailT3c
      exact Bmem_mul (Bmem_mul hm.delta (Bmem_add hm.ap hs2Tail)) he0
    have ht4 : Bmem
        (B.mul (B.mul (B.div (B.mul sb.delta sb.ap.sqrt) (sb.amin.scalePow2 1).sqrt) R0B)
          (B.exp (B.neg (B.sub R0B sb.d))))
        (ellTailT4 sp R₀) := by
      unfold ellTailT4
      exact Bmem_mul (Bmem_mul (Bmem_div (Bmem_mul hm.delta hsqrtAp) hsqrt2Amin) hR0) he0
    have hAtTail := Bmem_sub hm.r0 (Bmem_add (Bmem_add (Bmem_add ht1 ht2) ht3) ht4)
    have hcErr := Bmem_add (Bmem_add ht1 ht2) ht3c
    have hCtLo := Bmem_sub Bmem_one hcErr
    have hCtHi := Bmem_add Bmem_one hcErr
    exact ⟨h1le, B.pos_sound hAtPos hAtTail, B.pos_sound hCtPos hCtLo,
      B.lt_sound hDetLt (Bmem_mul hm.r2 (Bmem_sq hCtHi)) (Bmem_sq hAtTail)⟩

theorem qMul_toReal (a b : QPair) : qToReal (qMul a b) = qToReal a * qToReal b := by
  unfold qToReal qMul; push_cast; ring

theorem qSq_toReal (a : QPair) : qToReal (qSq a) = qToReal a ^ 2 := by
  unfold qToReal qSq; push_cast; ring

theorem checkUVBoundsQ_sound {sp : EllSpecQ} {R0 U0 V0 : QPair}
    (hsp : EllSpecValid (ellSpecQToReal sp)) (hR0_nn : 0 ≤ qToReal R0)
    (h : checkUVBoundsQ sp R0 U0 V0 = true) :
    0 < qToReal U0 ∧ 0 < qToReal V0 ∧
    (∀ x y : ℝ, x + y ≤ -qToReal U0 ∨ x - y ≤ -qToReal V0 →
      qToReal R0 ≤ ellR (ellSpecQToReal sp) x y) := by
  unfold checkUVBoundsQ at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hUp, hVp⟩, hRu⟩, hRv⟩ := h
  have hUpos : 0 < qToReal U0 := qPos_sound hUp
  have hVpos : 0 < qToReal V0 := qPos_sound hVp
  have hRu' : qToReal R0 ^ 2 ≤ (ellSpecQToReal sp).a_u * qToReal U0 ^ 2 := by
    have h1 := qPairLe_sound hRu
    rwa [qSq_toReal, qMul_toReal, qSq_toReal] at h1
  have hRv' : qToReal R0 ^ 2 ≤ (ellSpecQToReal sp).a_v * qToReal V0 ^ 2 := by
    have h1 := qPairLe_sound hRv
    rwa [qSq_toReal, qMul_toReal, qSq_toReal] at h1
  refine ⟨hUpos, hVpos, fun x y hxy => ?_⟩
  rw [← Real.sqrt_sq hR0_nn]
  unfold ellR
  apply Real.sqrt_le_sqrt
  rcases hxy with hu | hv
  · have hu2 : qToReal U0 ^ 2 ≤ (x + y) ^ 2 := by nlinarith
    nlinarith [hsp.au_pos, hsp.av_pos, sq_nonneg (x - y), sq_nonneg (ellSpecQToReal sp).d_ell]
  · have hv2 : qToReal V0 ^ 2 ≤ (x - y) ^ 2 := by nlinarith
    nlinarith [hsp.au_pos, hsp.av_pos, sq_nonneg (x + y), sq_nonneg (ellSpecQToReal sp).d_ell]

/-- Soundness of `checkEllHessHeader`: certifies `EllSpecValid`, `sin(π r / 2) ≤ r_sb`,
tail positivity on `R ≥ R₀`, and `[-U₀, 0] × [-V₀, 0]` reduction for the quarter domain. -/
theorem ellHessHeader_sound {sp : EllSpecQ} {R0 U0 V0 : QPair}
    (h : checkEllHessHeader sp R0 U0 V0 = true) :
    let spR := ellSpecQToReal sp
    EllSpecValid spR ∧
    Real.sin (Real.pi * spR.r / 2) ≤ spR.r_sb ∧
    0 ≤ qToReal R0 ∧
    (∀ x y : ℝ, qToReal R0 ≤ ellR spR x y →
      0 < ellAtilde spR x y ∧ 0 < ellBtilde spR x y ∧ 0 < ellCtilde spR x y ∧
      spR.r ^ 2 * ellCtilde spR x y ^ 2 < ellAtilde spR x y * ellBtilde spR x y) ∧
    (∀ x y : ℝ, x + y ≤ -qToReal U0 ∨ x - y ≤ -qToReal V0 → qToReal R0 ≤ ellR spR x y) := by
  unfold checkEllHessHeader at h
  cases hval : checkEllSpecValidQ sp
  · rw [hval] at h; simp at h
  · rw [hval] at h
    cases huv : checkUVBoundsQ sp R0 U0 V0
    · rw [huv] at h; simp at h
    · rw [huv] at h
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      obtain ⟨hsin, htail⟩ := h
      set spR := ellSpecQToReal sp
      have hsp : EllSpecValid spR := ellSpecValid_of_check hval
      have hm := ellSpecBMem_mk sp
      have hsb := sin_pi_r_div_two_le_of_check hm hsin
      obtain ⟨h1le, hAt, hClo, hDet⟩ := ellTail_of_check hm (Bmem_qToB R0) htail
      have hR0nn : 0 ≤ qToReal R0 := by linarith
      obtain ⟨_, _, houter⟩ := checkUVBoundsQ_sound hsp hR0nn huv
      exact ⟨hsp, hsb, hR0nn, fun x y hR => ellTail_hess_pos hsp h1le hAt hClo hDet hR, houter⟩

/-! ## 4. Soundness of Cancellation-Free Leaf Evaluator & 2D Quadtree -/

private theorem scalePow2_neg1 {a : B} {x : ℝ} (ha : Bmem a x) :
    Bmem (B.scalePow2 a (-1)) (x / 2) := by
  have h := Bmem_scalePow2 ha (-1)
  rwa [show x * (2 : ℝ) ^ (-1 : Int) = x / 2 by norm_num; ring] at h

private theorem scalePow2_neg2 {a : B} {x : ℝ} (ha : Bmem a x) :
    Bmem (B.scalePow2 a (-2)) (x / 4) := by
  have h := Bmem_scalePow2 ha (-2)
  rwa [show x * (2 : ℝ) ^ (-2 : Int) = x / 4 by norm_num; ring] at h

private theorem scalePow2_pos1 {a : B} {x : ℝ} (ha : Bmem a x) :
    Bmem (B.scalePow2 a 1) (2 * x) := by
  have h := Bmem_scalePow2 ha 1
  rwa [show x * (2 : ℝ) ^ (1 : Int) = 2 * x by norm_num; ring] at h

theorem checkHess2DTail_sound {sb : EllSpecB} {sp : EllSpec} (hm : EllSpecBMem sb sp)
    {R0Sq ui vi : B} {R₀ x y : ℝ}
    (hR0nn : 0 ≤ R₀) (hR0Sq : Bmem R0Sq (R₀ ^ 2))
    (hu : Bmem ui (x + y)) (hv : Bmem vi (x - y))
    (h : checkHess2DTail sb R0Sq ui vi = true) :
    R₀ ≤ ellR sp x y := by
  unfold checkHess2DTail at h
  have hR2 : Bmem (B.add (B.add (B.mul sb.au (B.sq ui)) (B.mul sb.av (B.sq vi))) sb.d2)
      (sp.a_u * (x + y) ^ 2 + sp.a_v * (x - y) ^ 2 + sp.d_ell ^ 2) :=
    Bmem_add (Bmem_add (Bmem_mul hm.au (Bmem_sq hu)) (Bmem_mul hm.av (Bmem_sq hv))) hm.d2
  have hle : R₀ ^ 2 ≤ sp.a_u * (x + y) ^ 2 + sp.a_v * (x - y) ^ 2 + sp.d_ell ^ 2 :=
    B.le_sound h hR0Sq hR2
  rw [← Real.sqrt_sq hR0nn]
  exact Real.sqrt_le_sqrt hle

theorem checkHess2DLeaf_sound {sb : EllSpecB} {sp : EllSpec} (hm : EllSpecBMem sb sp)
    (hsp : EllSpecValid sp) {ui vi : B} {x y : ℝ}
    (hu : Bmem ui (x + y)) (hv : Bmem vi (x - y))
    (h : checkHess2DLeaf sb ui vi = true) :
    0 < ellAtilde sp x y ∧ 0 < ellBtilde sp x y ∧ 0 < ellCtilde sp x y ∧
    sp.r ^ 2 * ellCtilde sp x y ^ 2 < ellAtilde sp x y * ellBtilde sp x y := by
  set u := x + y
  set v := x - y
  have hu2 : Bmem (B.sq ui) (u ^ 2) := Bmem_sq hu
  have hv2 : Bmem (B.sq vi) (v ^ 2) := Bmem_sq hv
  have hR2_raw : Bmem (B.add (B.add (B.mul sb.au (B.sq ui)) (B.mul sb.av (B.sq vi))) sb.d2)
      (ellR sp x y ^ 2) := by
    rw [ellR_sq hsp.au_pos.le hsp.av_pos.le]
    exact Bmem_add (Bmem_add (Bmem_mul hm.au hu2) (Bmem_mul hm.av hv2)) hm.d2
  have hR : Bmem (B.sqrt (B.add (B.add (B.mul sb.au (B.sq ui)) (B.mul sb.av (B.sq vi))) sb.d2))
      (ellR sp x y) := by
    have h1 := Bmem_sqrt hR2_raw
    rwa [Real.sqrt_sq (ellR_pos hsp.d_pos hsp.au_pos.le hsp.av_pos.le x y).le] at h1
  set R2B := B.add (B.add (B.mul sb.au (B.sq ui)) (B.mul sb.av (B.sq vi))) sb.d2
  set RB := B.sqrt R2B
  have hinvR : Bmem (B.inv RB) (ellR sp x y)⁻¹ := Bmem_inv hR
  set invRB := B.inv RB
  have hinvR3 : Bmem (B.mul (B.sq invRB) invRB) (ellR sp x y ^ 3)⁻¹ := by
    have h1 := Bmem_mul (Bmem_sq hinvR) hinvR
    rwa [show ((ellR sp x y)⁻¹) ^ 2 * (ellR sp x y)⁻¹ = (ellR sp x y ^ 3)⁻¹ by
      rw [inv_pow, ← mul_inv, show ellR sp x y ^ 2 * ellR sp x y = ellR sp x y ^ 3 by ring]] at h1
  set invR3B := B.mul (B.sq invRB) invRB
  have hex : Bmem (exp16 (B.neg (B.sub RB sb.d))) (Real.exp (-(ellS sp x y))) :=
    Bmem_exp16 (Bmem_neg (Bmem_sub hR hm.d))
  have hdex : Bmem (B.mul sb.delta (exp16 (B.neg (B.sub RB sb.d)))) (ellDex sp x y) :=
    Bmem_mul hm.delta hex
  set dexB := B.mul sb.delta (exp16 (B.neg (B.sub RB sb.d)))
  have hrho : Bmem (B.add sb.r0 dexB) (ellRho sp x y) := by
    rw [ellRho_eq_add_dex]; exact Bmem_add hm.r0 hdex
  set rhoB := B.add sb.r0 dexB
  have hrho2 : Bmem (B.sq rhoB) (ellRho sp x y ^ 2) := Bmem_sq hrho
  have hs2 : Bmem (B.sub B.one (B.sq rhoB)) (1 - ellRho sp x y ^ 2) := Bmem_sub Bmem_one hrho2
  set s2B := B.sub B.one (B.sq rhoB)
  have hinvS2 : Bmem (B.inv s2B) (1 - ellRho sp x y ^ 2)⁻¹ := Bmem_inv hs2
  set invS2B := B.inv s2B
  have hsx : Bmem (B.mul (B.add (B.mul sb.au ui) (B.mul sb.av vi)) (B.inv RB)) (ellSx sp x y) := by
    unfold ellSx; rw [div_eq_mul_inv]
    exact Bmem_mul (Bmem_add (Bmem_mul hm.au hu) (Bmem_mul hm.av hv)) hinvR
  have hsy : Bmem (B.mul (B.sub (B.mul sb.au ui) (B.mul sb.av vi)) (B.inv RB)) (ellSy sp x y) := by
    unfold ellSy; rw [div_eq_mul_inv]
    exact Bmem_mul (Bmem_sub (Bmem_mul hm.au hu) (Bmem_mul hm.av hv)) hinvR
  set sxB := B.mul (B.add (B.mul sb.au ui) (B.mul sb.av vi)) (B.inv RB)
  set syB := B.mul (B.sub (B.mul sb.au ui) (B.mul sb.av vi)) (B.inv RB)
  have hupv : Bmem (B.add ui vi) (u + v) := Bmem_add hu hv
  have humv : Bmem (B.sub ui vi) (u - v) := Bmem_sub hu hv
  have hx : Bmem (B.scalePow2 (B.add ui vi) (-1)) x := by
    have h1 := scalePow2_neg1 hupv
    rwa [show (u + v) / 2 = x by dsimp [u, v]; ring] at h1
  have hy : Bmem (B.scalePow2 (B.sub ui vi) (-1)) y := by
    have h1 := scalePow2_neg1 humv
    rwa [show (u - v) / 2 = y by dsimp [u, v]; ring] at h1
  set xB := B.scalePow2 (B.add ui vi) (-1)
  set yB := B.scalePow2 (B.sub ui vi) (-1)
  have hsxx : Bmem (B.mul (B.add (B.mul sb.auav (B.sq (B.sub ui vi))) sb.apd2) invR3B)
      (ellSxx sp x y) := by
    unfold ellSxx; rw [div_eq_mul_inv]
    have h1 := Bmem_mul (Bmem_add (Bmem_mul hm.auav (Bmem_sq humv)) hm.apd2) hinvR3
    rwa [show sp.a_u * sp.a_v * (u - v) ^ 2 + (sp.a_u + sp.a_v) * sp.d_ell ^ 2 =
      4 * sp.a_u * sp.a_v * y ^ 2 + (sp.a_u + sp.a_v) * sp.d_ell ^ 2 by dsimp [u, v]; ring] at h1
  have hsyy : Bmem (B.mul (B.add (B.mul sb.auav (B.sq (B.add ui vi))) sb.apd2) invR3B)
      (ellSyy sp x y) := by
    unfold ellSyy; rw [div_eq_mul_inv]
    have h1 := Bmem_mul (Bmem_add (Bmem_mul hm.auav (Bmem_sq hupv)) hm.apd2) hinvR3
    rwa [show sp.a_u * sp.a_v * (u + v) ^ 2 + (sp.a_u + sp.a_v) * sp.d_ell ^ 2 =
      4 * sp.a_u * sp.a_v * x ^ 2 + (sp.a_u + sp.a_v) * sp.d_ell ^ 2 by dsimp [u, v]; ring] at h1
  have hsxy : Bmem (B.mul (B.add (B.mul sb.auav (B.sub (B.sq vi) (B.sq ui))) sb.amd2) invR3B)
      (ellSxy sp x y) := by
    unfold ellSxy; rw [div_eq_mul_inv]
    have h1 := Bmem_mul (Bmem_add (Bmem_mul hm.auav (Bmem_sub hv2 hu2)) hm.amd2) hinvR3
    rwa [show sp.a_u * sp.a_v * (v ^ 2 - u ^ 2) + (sp.a_u - sp.a_v) * sp.d_ell ^ 2 =
      -4 * sp.a_u * sp.a_v * x * y + (sp.a_u - sp.a_v) * sp.d_ell ^ 2 by dsimp [u, v]; ring] at h1
  have hx2py2 : Bmem (B.scalePow2 (B.add (B.sq ui) (B.sq vi)) (-1)) (x ^ 2 + y ^ 2) := by
    have h1 := scalePow2_neg1 (Bmem_add hu2 hv2)
    rwa [show (u ^ 2 + v ^ 2) / 2 = x ^ 2 + y ^ 2 by dsimp [u, v]; ring] at h1
  have hxy : Bmem (B.scalePow2 (B.sub (B.sq ui) (B.sq vi)) (-2)) (x * y) := by
    have h1 := scalePow2_neg2 (Bmem_sub hu2 hv2)
    rwa [show (u ^ 2 - v ^ 2) / 4 = x * y by dsimp [u, v]; ring] at h1
  have hK : Bmem
      (B.mul
        (B.sub (B.sub (B.mul rhoB s2B) (B.mul rhoB (B.scalePow2 (B.add (B.sq ui) (B.sq vi)) (-1))))
          (B.mul (B.add B.one (B.sq rhoB)) (B.scalePow2 (B.sub (B.sq ui) (B.sq vi)) (-2))))
        (B.sq invS2B))
      (ellK sp x y) := by
    unfold ellK; rw [div_eq_mul_inv, ← inv_pow]
    have h1 := Bmem_mul
      (Bmem_sub (Bmem_sub (Bmem_mul hrho hs2) (Bmem_mul hrho hx2py2))
        (Bmem_mul (Bmem_add Bmem_one hrho2) hxy))
      (Bmem_sq hinvS2)
    rwa [show (1 + ellRho sp x y ^ 2) * (x * y) = (1 + ellRho sp x y ^ 2) * x * y by ring] at h1
  have hxp : Bmem (B.mul (B.add xB (B.mul rhoB yB)) invS2B) (ellXp sp x y) := by
    unfold ellXp; rw [div_eq_mul_inv]
    exact Bmem_mul (Bmem_add hx (Bmem_mul hrho hy)) hinvS2
  have hyp : Bmem (B.mul (B.add yB (B.mul rhoB xB)) invS2B) (ellYp sp x y) := by
    unfold ellYp; rw [div_eq_mul_inv]
    exact Bmem_mul (Bmem_add hy (Bmem_mul hrho hx)) hinvS2
  set KB := B.mul
    (B.sub (B.sub (B.mul rhoB s2B) (B.mul rhoB (B.scalePow2 (B.add (B.sq ui) (B.sq vi)) (-1))))
      (B.mul (B.add B.one (B.sq rhoB)) (B.scalePow2 (B.sub (B.sq ui) (B.sq vi)) (-2))))
    (B.sq invS2B)
  set xpB := B.mul (B.add xB (B.mul rhoB yB)) invS2B
  set ypB := B.mul (B.add yB (B.mul rhoB xB)) invS2B
  set sx2B := B.sq sxB
  set sy2B := B.sq syB
  set sxsyB := B.mul sxB syB
  set KdexB := B.mul KB dexB
  set sxxB := B.mul (B.add (B.mul sb.auav (B.sq (B.sub ui vi))) sb.apd2) invR3B
  set syyB := B.mul (B.add (B.mul sb.auav (B.sq (B.add ui vi))) sb.apd2) invR3B
  set sxyB := B.mul (B.add (B.mul sb.auav (B.sub (B.sq vi) (B.sq ui))) sb.amd2) invR3B
  set AtB := B.add sb.r0
      (B.mul dexB
        (B.sub (B.sub (B.sub B.one (B.mul (B.sub (B.scalePow2 xpB 1) xB) sxB))
          (B.sub sx2B sxxB))
          (B.mul KdexB sx2B)))
  set BtB := B.add sb.r0
      (B.mul dexB
        (B.sub (B.sub (B.sub B.one (B.mul (B.sub (B.scalePow2 ypB 1) yB) syB))
          (B.sub sy2B syyB))
          (B.mul KdexB sy2B)))
  set CtB := B.add B.one
      (B.mul dexB
        (B.sub (B.sub (B.sub (B.neg (B.mul xpB syB)) (B.mul ypB sxB))
          (B.sub sxsyB sxyB))
          (B.mul KdexB sxsyB)))
  have hAt : Bmem AtB (ellAtilde sp x y) := by
    unfold ellAtilde
    exact Bmem_add hm.r0 (Bmem_mul hdex
      (Bmem_sub (Bmem_sub (Bmem_sub Bmem_one (Bmem_mul (Bmem_sub (scalePow2_pos1 hxp) hx) hsx))
        (Bmem_sub (Bmem_sq hsx) hsxx))
        (Bmem_mul (Bmem_mul hK hdex) (Bmem_sq hsx))))
  have hBt : Bmem BtB (ellBtilde sp x y) := by
    unfold ellBtilde
    exact Bmem_add hm.r0 (Bmem_mul hdex
      (Bmem_sub (Bmem_sub (Bmem_sub Bmem_one (Bmem_mul (Bmem_sub (scalePow2_pos1 hyp) hy) hsy))
        (Bmem_sub (Bmem_sq hsy) hsyy))
        (Bmem_mul (Bmem_mul hK hdex) (Bmem_sq hsy))))
  have hCt : Bmem CtB (ellCtilde sp x y) := by
    unfold ellCtilde
    have h1 := Bmem_add Bmem_one (Bmem_mul hdex
      (Bmem_sub (Bmem_sub (Bmem_sub (Bmem_neg (Bmem_mul hxp hsy)) (Bmem_mul hyp hsx))
        (Bmem_sub (Bmem_mul hsx hsy) hsxy))
        (Bmem_mul (Bmem_mul hK hdex) (Bmem_mul hsx hsy))))
    rwa [show -(ellXp sp x y * ellSy sp x y) = -ellXp sp x y * ellSy sp x y by ring,
      show ellK sp x y * ellDex sp x y * (ellSx sp x y * ellSy sp x y) =
        ellK sp x y * ellDex sp x y * ellSx sp x y * ellSy sp x y by ring] at h1
  unfold checkHess2DLeaf at h
  change (if !B.pos AtB then false else if !B.pos BtB then false else
    (B.pos CtB && B.lt (B.mul sb.r2 (B.sq CtB)) (B.mul AtB BtB))) = true at h
  cases hAp : B.pos AtB
  · rw [hAp] at h; simp at h
  · rw [hAp] at h
    cases hBp : B.pos BtB
    · rw [hBp] at h; simp at h
    · rw [hBp] at h
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      exact ⟨B.pos_sound hAp hAt, B.pos_sound hBp hBt, B.pos_sound h.1 hCt,
        B.lt_sound h.2 (Bmem_mul hm.r2 (Bmem_sq hCt)) (Bmem_mul hAt hBt)⟩

/-- Soundness of the recursive 2D dyadic quadtree `checkHess2DTreeAux` on any sub-rectangle
`[uLo.lbOf, uHi.ubOf] × [vLo.lbOf, vHi.ubOf]`. -/
theorem checkHess2DTreeAux_sound {sb : EllSpecB} {sp : EllSpec} (hm : EllSpecBMem sb sp)
    (hsp : EllSpecValid sp) {R0Sq : B} {R₀ : ℝ}
    (hR0nn : 0 ≤ R₀) (hR0Sq : Bmem R0Sq (R₀ ^ 2))
    (htail : ∀ x y : ℝ, R₀ ≤ ellR sp x y →
      0 < ellAtilde sp x y ∧ 0 < ellBtilde sp x y ∧ 0 < ellCtilde sp x y ∧
      sp.r ^ 2 * ellCtilde sp x y ^ 2 < ellAtilde sp x y * ellBtilde sp x y)
    (tree : Hess2DTree) :
    ∀ (uLo uHi vLo vHi : B),
      checkHess2DTreeAux sb R0Sq uLo uHi vLo vHi tree = true →
      ∀ x y : ℝ, uLo.lbOf ≤ x + y → x + y ≤ uHi.ubOf → vLo.lbOf ≤ x - y → x - y ≤ vHi.ubOf →
        0 < ellAtilde sp x y ∧ 0 < ellBtilde sp x y ∧ 0 < ellCtilde sp x y ∧
        sp.r ^ 2 * ellCtilde sp x y ^ 2 < ellAtilde sp x y * ellBtilde sp x y := by
  induction tree with
  | tail =>
    intro uLo uHi vLo vHi h x y hu1 hu2 hv1 hv2
    unfold checkHess2DTreeAux at h
    exact htail x y (checkHess2DTail_sound hm hR0nn hR0Sq
      (Bmem_hull_Icc hu1 hu2) (Bmem_hull_Icc hv1 hv2) h)
  | leaf =>
    intro uLo uHi vLo vHi h x y hu1 hu2 hv1 hv2
    unfold checkHess2DTreeAux at h
    exact checkHess2DLeaf_sound hm hsp (Bmem_hull_Icc hu1 hu2) (Bmem_hull_Icc hv1 hv2) h
  | splitU lo hi ihLo ihHi =>
    intro uLo uHi vLo vHi h x y hu1 hu2 hv1 hv2
    unfold checkHess2DTreeAux at h
    dsimp only at h
    cases hlo : checkHess2DTreeAux sb R0Sq uLo (B.midPt uLo uHi) vLo vHi lo
    · rw [hlo] at h; simp at h
    · rw [hlo] at h; simp only [↓reduceIte] at h
      rcases B.midPt_split hu1 hu2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ihLo uLo (B.midPt uLo uHi) vLo vHi hlo x y h1 h2 hv1 hv2
      · exact ihHi (B.midPt uLo uHi) uHi vLo vHi h x y h1 h2 hv1 hv2
  | splitV lo hi ihLo ihHi =>
    intro uLo uHi vLo vHi h x y hu1 hu2 hv1 hv2
    unfold checkHess2DTreeAux at h
    dsimp only at h
    cases hlo : checkHess2DTreeAux sb R0Sq uLo uHi vLo (B.midPt vLo vHi) lo
    · rw [hlo] at h; simp at h
    · rw [hlo] at h; simp only [↓reduceIte] at h
      rcases B.midPt_split hv1 hv2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ihLo uLo uHi vLo (B.midPt vLo vHi) hlo x y hu1 hu2 h1 h2
      · exact ihHi uLo uHi (B.midPt vLo vHi) vHi h x y hu1 hu2 h1 h2

/-- Soundness of a single sharded sub-rectangle check `checkHess2DRect` on
`[qToReal uLo, qToReal uHi] × [qToReal vLo, qToReal vHi]`. -/
theorem checkHess2DRect_sound {sp : EllSpecQ} {R0 uLo uHi vLo vHi : QPair} {tree : Hess2DTree}
    (hsp : EllSpecValid (ellSpecQToReal sp))
    (hR0nn : 0 ≤ qToReal R0)
    (htail : ∀ x y : ℝ, qToReal R0 ≤ ellR (ellSpecQToReal sp) x y →
      0 < ellAtilde (ellSpecQToReal sp) x y ∧ 0 < ellBtilde (ellSpecQToReal sp) x y ∧
      0 < ellCtilde (ellSpecQToReal sp) x y ∧
      (ellSpecQToReal sp).r ^ 2 * ellCtilde (ellSpecQToReal sp) x y ^ 2 <
        ellAtilde (ellSpecQToReal sp) x y * ellBtilde (ellSpecQToReal sp) x y)
    (h : checkHess2DRect sp R0 uLo uHi vLo vHi tree = true) :
    ∀ x y : ℝ, qToReal uLo ≤ x + y → x + y ≤ qToReal uHi →
      qToReal vLo ≤ x - y → x - y ≤ qToReal vHi →
      0 < ellAtilde (ellSpecQToReal sp) x y ∧ 0 < ellBtilde (ellSpecQToReal sp) x y ∧
      0 < ellCtilde (ellSpecQToReal sp) x y ∧
      (ellSpecQToReal sp).r ^ 2 * ellCtilde (ellSpecQToReal sp) x y ^ 2 <
        ellAtilde (ellSpecQToReal sp) x y * ellBtilde (ellSpecQToReal sp) x y := by
  unfold checkHess2DRect at h
  intro x y hu1 hu2 hv1 hv2
  have huLo := (Bin_iff_Icc (qToB uLo) (qToReal uLo)).mp (Bmem_qToB uLo (B.ofRat_ok _ _))
  have huHi := (Bin_iff_Icc (qToB uHi) (qToReal uHi)).mp (Bmem_qToB uHi (B.ofRat_ok _ _))
  have hvLo := (Bin_iff_Icc (qToB vLo) (qToReal vLo)).mp (Bmem_qToB vLo (B.ofRat_ok _ _))
  have hvHi := (Bin_iff_Icc (qToB vHi) (qToReal vHi)).mp (Bmem_qToB vHi (B.ofRat_ok _ _))
  exact checkHess2DTreeAux_sound (ellSpecBMem_mk sp) hsp hR0nn (Bmem_sq (Bmem_qToB R0)) htail tree
    (qToB uLo) (qToB uHi) (qToB vLo) (qToB vHi) h x y
    (le_trans huLo.1 hu1) (le_trans hu2 huHi.2) (le_trans hvLo.1 hv1) (le_trans hv2 hvHi.2)

/-! ## 5. Headline Theorems: Single-Tree and Sharded-Cover `EllGlobalHessPos` -/

/-- **Headline Theorem (Single-Tree 2D Global Hessian)**:
a single `decide +kernel` check `checkEllGlobalHess cert = true` certifies
`EllSpecValid`, `sin(π r / 2) ≤ r_sb`, and `EllGlobalHessPos` on all of `ℝ²`! -/
theorem ellGlobalHessPos_of_check {cert : EllGlobalHessCert}
    (h : checkEllGlobalHess cert = true) :
    let spR := ellSpecQToReal cert.sp
    EllSpecValid spR ∧
    Real.sin (Real.pi * spR.r / 2) ≤ spR.r_sb ∧
    EllGlobalHessPos spR := by
  unfold checkEllGlobalHess at h
  cases hhdr : checkEllHessHeader cert.sp cert.R0 cert.U0 cert.V0
  · rw [hhdr] at h; simp at h
  · rw [hhdr] at h
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨hsp, hsb, hR0nn, htail, houter⟩ := ellHessHeader_sound hhdr
    refine ⟨hsp, hsb, ellGlobalHessPos_of_quarter fun x y hxy hsum => ?_⟩
    by_cases hout : x + y ≤ -qToReal cert.U0 ∨ x - y ≤ -qToReal cert.V0
    · exact htail x y (houter x y hout)
    · push Not at hout
      have huLo : (B.neg (qToB cert.U0)).lbOf ≤ -qToReal cert.U0 :=
        ((Bin_iff_Icc _ _).mp (Bmem_neg (Bmem_qToB cert.U0) (B.ofRat_ok _ _))).1
      have hvLo : (B.neg (qToB cert.V0)).lbOf ≤ -qToReal cert.V0 :=
        ((Bin_iff_Icc _ _).mp (Bmem_neg (Bmem_qToB cert.V0) (B.ofRat_ok _ _))).1
      exact checkHess2DTreeAux_sound (ellSpecBMem_mk cert.sp) hsp hR0nn
        (Bmem_sq (Bmem_qToB cert.R0)) htail cert.tree
        (B.neg (qToB cert.U0)) B.zero (B.neg (qToB cert.V0)) B.zero h x y
        (le_trans huLo hout.1.le) (by rw [B.zero_exact.2.2]; exact hsum)
        (le_trans hvLo hout.2.le) (by rw [B.zero_exact.2.2]; linarith)

/-- **Headline Theorem (Sharded-Cover 2D Global Hessian)**:
if the header passes and the rectangle `[-U₀, 0] × [-V₀, 0]` is covered by any collection of
independently kernel-verified sub-rectangle shards, then `EllGlobalHessPos` holds on all of `ℝ²`! -/
theorem ellGlobalHessPos_of_rectCover {sp : EllSpecQ} {R0 U0 V0 : QPair}
    (hhdr : checkEllHessHeader sp R0 U0 V0 = true)
    (hcover : ∀ x y : ℝ, -qToReal U0 ≤ x + y → x + y ≤ 0 → -qToReal V0 ≤ x - y → x - y ≤ 0 →
      ∃ uLo uHi vLo vHi : QPair, ∃ tree : Hess2DTree,
        qToReal uLo ≤ x + y ∧ x + y ≤ qToReal uHi ∧
        qToReal vLo ≤ x - y ∧ x - y ≤ qToReal vHi ∧
        checkHess2DRect sp R0 uLo uHi vLo vHi tree = true) :
    let spR := ellSpecQToReal sp
    EllSpecValid spR ∧
    Real.sin (Real.pi * spR.r / 2) ≤ spR.r_sb ∧
    EllGlobalHessPos spR := by
  obtain ⟨hsp, hsb, hR0nn, htail, houter⟩ := ellHessHeader_sound hhdr
  refine ⟨hsp, hsb, ellGlobalHessPos_of_quarter fun x y hxy hsum => ?_⟩
  by_cases hout : x + y ≤ -qToReal U0 ∨ x - y ≤ -qToReal V0
  · exact htail x y (houter x y hout)
  · push Not at hout
    obtain ⟨uLo, uHi, vLo, vHi, tree, hu1, hu2, hv1, hv2, hchk⟩ :=
      hcover x y hout.1.le hsum hout.2.le (by linarith)
    exact checkHess2DRect_sound hsp hR0nn htail hchk x y hu1 hu2 hv1 hv2

end YuQ9.Ell

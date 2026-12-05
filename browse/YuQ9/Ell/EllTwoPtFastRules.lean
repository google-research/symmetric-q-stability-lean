/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Ell.EllTwoPtFastGL3
import YuQ9.Ell.EllTwoPtRules

/-!
# `YuQ9.Ell.EllTwoPtFastRules`: Soundness of 48-Bit Gradients, Jets/Hessians (`B48` & `Aff2`), Rules 2–3

Part 2 of the soundness proof for `YuQ9.Ell.EllTwoPtFastEval`:
1. `B48` `.ok` extraction & endpoint helpers (`B48_pos_ok`, `B48_nonneg_lowerBall_iff`,
   `nonpos48_upperBall_iff`, etc.) — all via equational rewrites (`rw [B48.*, B48_mk_ok]`) with
   zero kernel recursion.
2. `EllCtx48Valid` & `mkEllCtx48_valid`.
3. Soundness of 48-bit gradients (`evalEllGradInt48`, `evalCGradBoxQ48`, `evalLsbGradBoxQ48`),
   edge-aware MVT helpers (`mvt_cEllF_box48`, `mvt_gaussLambda_box48`), centered quadratics
   (`quadCentered48`), plain 48-bit jets & Hessians (`evalEllJetXY48`, `evalEllHess48`), and
   `Aff2` jets & Hessians (`evalEllJetAff2_48`, `evalEllHessAff2_48`).
4. **Rule 2 (`sbFast48`, `sbMono48`, `sbMVT48`)**: `checkSBFast48_sound`, `checkSBMono48_sound`,
   `checkSBMVT48_sound`.
5. **Rule 3 (`coneCS48`, `coneCSAff2_48`)**: unified `checkConeCSFromJet48_sound` +
   `checkConeCSCore48_sound` + `checkConeCSAff2Core48_sound` + `checkLeafConeCS48_sound`.
-/

namespace YuQ9.Ell

open Set Filter YuHalf.Cert
open scoped Topology

/-! ## 0. `B48` `.ok` Extraction & Endpoint Helpers -/

lemma B48_mk_ok (m r : ℕ) (k : Bool) : (B48.mk m r k).ok = k := rfl

lemma B48_fromNonnegBounds_ok (lo hi : ℕ) (k : Bool) : (B48.fromNonnegBounds lo hi k).ok = k := by
  rw [B48.fromNonnegBounds, B48_mk_ok]

lemma B48_fromShifted_ok (lo hi sh : ℕ) (k : Bool) : (B48.fromShifted lo hi sh k).ok = k := by
  rw [B48.fromShifted, B48_mk_ok]

lemma B48_upperBall_ok (a : B48) : a.upperBall.ok = a.ok := by rw [B48.upperBall, B48_mk_ok]
lemma B48_lowerBall_ok (a : B48) : a.lowerBall.ok = a.ok := by rw [B48.lowerBall, B48_mk_ok]
lemma B48_midBall_ok (a : B48) : a.midBall.ok = a.ok := by rw [B48.midBall, B48_mk_ok]
lemma B48_radBall_ok (a : B48) : a.radBall.ok = a.ok := by rw [B48.radBall, B48_mk_ok]
lemma B48_absMax_ok (a : B48) : a.absMax.ok = a.ok := by rw [B48.absMax, B48_mk_ok]
lemma B48_neg_ok (a : B48) : (B48.neg a).ok = a.ok := by rw [B48.neg, B48_mk_ok]

lemma B48_add_ok (a b : B48) : (B48.add a b).ok = (a.ok && b.ok) := by rw [B48.add, B48_mk_ok]
lemma B48_sub_ok (a b : B48) : (B48.sub a b).ok = (a.ok && b.ok) := by
  unfold B48.sub; rw [B48_add_ok, B48_neg_ok]
lemma B48_mul_ok (a b : B48) : (B48.mul a b).ok = (a.ok && b.ok) := by rw [B48.mul, B48_mk_ok]
lemma B48_min_ok (a b : B48) : (B48.min a b).ok = (a.ok && b.ok) := by
  rw [B48.min, B48_fromShifted_ok]
lemma B48_max_ok (a b : B48) : (B48.max a b).ok = (a.ok && b.ok) := by
  rw [B48.max, B48_fromShifted_ok]

lemma B48_scalePow2_ok (a : B48) (k : ℤ) : (B48.scalePow2 a k).ok = a.ok := by
  cases k <;> simp only [B48.scalePow2, B48_mk_ok]

lemma B48_sq_ok (a : B48) : (B48.sq a).ok = a.ok := by
  rw [B48.sq]
  by_cases h : Nat.beq (Nat.add a.am a.R) 0 = true
  · rw [if_pos h, B48_mk_ok]
  · rw [if_neg h, B48_fromNonnegBounds_ok]

lemma B48_inv_ok {a : B48} (h : (B48.inv a).ok = true) : a.ok = true := by
  rw [B48.inv, B48_mk_ok] at h; exact (Bool.and_eq_true_iff.mp h).1

lemma B48_div_ok {a b : B48} (h : (B48.div a b).ok = true) : a.ok = true ∧ b.ok = true := by
  unfold B48.div at h; rw [B48_mul_ok, Bool.and_eq_true] at h
  exact ⟨h.1, B48_inv_ok h.2⟩

lemma B48_pos_ok {a : B48} (h : B48.pos a = true) : a.ok = true := by
  unfold B48.pos at h; exact (Bool.and_eq_true_iff.mp h).1

lemma B48_nonneg_ok {a : B48} (h : B48.nonneg a = true) : a.ok = true := by
  unfold B48.nonneg at h; exact (Bool.and_eq_true_iff.mp h).1

lemma B48_le_ok {a b : B48} (h : B48.le a b = true) : a.ok = true ∧ b.ok = true := by
  unfold B48.le at h
  exact Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1

lemma B48_lt_ok {a b : B48} (h : B48.lt a b = true) : a.ok = true ∧ b.ok = true := by
  unfold B48.lt at h
  exact Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1

lemma nonpos48_ok {a : B48} (h : nonpos48 a = true) : a.ok = true :=
  (B48_le_ok h).1

lemma B48_exp_ok {a : B48} (h : (B48.exp a).ok = true) : a.ok = true := by
  cases ha : a.ok
  · rw [B48.exp, ha] at h; simp at h
  · rfl

lemma B48_tanhNonneg48_ok {z : B48} (h : (tanhNonneg48 z).ok = true) : z.ok = true := by
  unfold tanhNonneg48 at h
  have h1 := (B48_div_ok h).1
  rw [B48_sub_ok, Bool.and_eq_true] at h1
  have h2 := B48_exp_ok h1.1
  rwa [B48_scalePow2_ok] at h2

lemma B48_lbOf_le_ubOf (a : B48) : a.lbOf ≤ a.ubOf := by
  unfold B48.lbOf B48.ubOf B48.rad; linarith [show (0 : ℝ) ≤ (a.R : ℝ) / 2 ^ 48 by positivity]

lemma B48_lbOf_le_of_Bmem48 {a : B48} {x : ℝ} (ha : Bmem48 a x) (hok : a.ok = true) : a.lbOf ≤ x :=
  ((Bin48_iff_Icc a x).mp (ha hok)).1

lemma B48_le_ubOf_of_Bmem48 {a : B48} {x : ℝ} (ha : Bmem48 a x) (hok : a.ok = true) : x ≤ a.ubOf :=
  ((Bin48_iff_Icc a x).mp (ha hok)).2

lemma B48_abs_le_absMax_mid {a : B48} {x : ℝ} (ha : Bmem48 a x) (hok : a.ok = true) :
    |x| ≤ a.absMax.mid :=
  (B48.absMax_ge (ha hok)).1

lemma B48_absMax_mid_nonneg (a : B48) : 0 ≤ a.absMax.mid :=
  le_trans (abs_nonneg a.mid)
    (B48.absMax_ge (a := a) (x := a.mid) (by unfold Bin48 B48.rad; simp; positivity)).1

lemma B48_ubOf_upperBall (a : B48) : a.upperBall.ubOf = a.ubOf := by
  change a.upperBall.mid + a.upperBall.rad = a.ubOf
  rw [a.upperBall_exact.2.1, a.upperBall_exact.2.2, add_zero]

lemma B48_nonneg_lowerBall_iff {a : B48} (hok : a.ok = true) :
    B48.nonneg a.lowerBall = true ↔ 0 ≤ a.lbOf := by
  constructor
  · intro h; exact B48.nonneg_sound h (Bmem48_lowerBall a)
  · intro h0
    unfold B48.nonneg B48.lowerBall; dsimp only; rw [hok]
    have hO : ((B48.cO : ℕ) : ℝ) = 2 ^ 96 := by unfold B48.cO; norm_num
    have hlb : a.lbOf = ((a.M : ℝ) - 2 ^ 96 - (a.R : ℝ)) / 2 ^ 48 := by
      unfold B48.lbOf B48.mid B48.rad; ring
    rw [hlb] at h0
    have hS : (0 : ℝ) < 2 ^ 48 := by positivity
    have h1 : (0 : ℝ) ≤ (a.M : ℝ) - 2 ^ 96 - (a.R : ℝ) := by
      have := mul_nonneg h0 hS.le; rwa [div_mul_cancel₀ _ hS.ne'] at this
    have h2 : (B48.cO : ℝ) + (a.R : ℝ) ≤ (a.M : ℝ) := by linarith
    have h3 : B48.cO + a.R ≤ a.M := by exact_mod_cast h2
    have hlt : Nat.blt (Nat.sub a.M a.R) (Nat.add B48.cO (Nat.sub a.R a.M)) = false := by
      unfold Nat.blt
      exact Bool.eq_false_iff.mpr (fun h' => by
        have hle : a.M - a.R + 1 ≤ B48.cO + (a.R - a.M) := Nat.le_of_ble_eq_true h'; omega)
    rw [hlt]; rfl

lemma nonpos48_upperBall_iff {a : B48} (hok : a.ok = true) :
    nonpos48 a.upperBall = true ↔ a.ubOf ≤ 0 := by
  constructor
  · intro h; exact nonpos48_sound h (Bmem48_upperBall a)
  · intro h0
    unfold nonpos48 B48.le B48.upperBall B48.zero; dsimp only; rw [hok]
    have hO : ((B48.cO : ℕ) : ℝ) = 2 ^ 96 := by unfold B48.cO; norm_num
    have hub : a.ubOf = ((a.M : ℝ) - 2 ^ 96 + (a.R : ℝ)) / 2 ^ 48 := by
      unfold B48.ubOf B48.mid B48.rad; ring
    rw [hub] at h0
    have hS : (0 : ℝ) < 2 ^ 48 := by positivity
    have h1 : (a.M : ℝ) - 2 ^ 96 + (a.R : ℝ) ≤ 0 := by
      have := mul_nonpos_of_nonpos_of_nonneg h0 hS.le; rwa [div_mul_cancel₀ _ hS.ne'] at this
    have h2 : (a.M : ℝ) + (a.R : ℝ) ≤ (B48.cO : ℝ) := by linarith
    have h3 : a.M + a.R ≤ B48.cO := by exact_mod_cast h2
    have hlt : Nat.blt B48.cO (Nat.add (Nat.add a.M a.R) (Nat.add 0 0)) = false := by
      unfold Nat.blt
      exact Bool.eq_false_iff.mpr (fun h' => by
        have hle : B48.cO + 1 ≤ a.M + a.R + (0 + 0) := Nat.le_of_ble_eq_true h'; omega)
    rw [hlt]; rfl

/-! ## 1. `EllCtx48Valid` & `mkEllCtx48_valid` -/

/-- Validated 48-bit runtime context bundling all spec, Plackett-GL3 table, and `ppfTbl` invariants. -/
structure EllCtx48Valid (ctx : EllCtx48) (sp : EllSpec) (signKNeg : Bool) : Prop where
  hsp : EllSpecValid sp
  hsb_sin : Real.sin (Real.pi * sp.r / 2) ≤ sp.r_sb
  hhess : EllGlobalHessPos sp
  hsb : EllSpec48Mem ctx.sb sp
  hssb : Bmem48 ctx.ssb (Real.sqrt (1 - sp.r_sb ^ 2))
  hwOpp : Bmem48 ctx.wOpp (wOppVal sp.r signKNeg)
  hwSam : Bmem48 ctx.wSam (wSamVal sp.r signKNeg)
  htblR0 : ∃ th0B nR0, ctx.tblR0 = mkPlackettGL3Table48 th0B nR0 ∧ Bmem48 th0B (Real.arcsin sp.r_ell0)
  htblSb : ∃ thSbB nSb, ctx.tblSb = mkPlackettGL3Table48 thSbB nSb ∧ Bmem48 thSbB (Real.arcsin sp.r_sb)
  hppf : checkPpfTable48 ctx.ppfTbl = true

theorem mkEllCtx48_valid {spQ : EllSpecQ} {signKNeg : Bool} {th0B thSbB : B48} {nR0 nSb : Nat}
    {ppfTbl : Array (QPair × B48)}
    (hsp : EllSpecValid (ellSpecQToReal spQ))
    (hsb_sin : Real.sin (Real.pi * (ellSpecQToReal spQ).r / 2) ≤ (ellSpecQToReal spQ).r_sb)
    (hhess : EllGlobalHessPos (ellSpecQToReal spQ))
    (hhdr : checkEllCtx48Header spQ th0B thSbB ppfTbl = true) :
    EllCtx48Valid (mkEllCtx48 spQ signKNeg th0B thSbB nR0 nSb ppfTbl) (ellSpecQToReal spQ) signKNeg := by
  unfold checkEllCtx48Header at hhdr; simp only [Bool.and_eq_true] at hhdr
  have hsb := mkEllSpec48_sound spQ
  have hth0 := (checkArcsinBracket48_sound hsb.r0 hhdr.1.1).1
  have hthSb := (checkArcsinBracket48_sound hsb.rsb hhdr.1.2).1
  have hp1 : Bmem48 (B48.scalePow2 (B48.add B48.one (mkEllSpec48 spQ).r) (-2))
      ((1 + (ellSpecQToReal spQ).r) / 4) := by
    have h := Bmem48_scalePow2 (Bmem48_add Bmem48_one hsb.r) (-2)
    rwa [show (1 + (ellSpecQToReal spQ).r) * (2 : ℝ) ^ (-2 : ℤ) = (1 + (ellSpecQToReal spQ).r) / 4 by
      norm_num; ring] at h
  have hp0 : Bmem48 (B48.scalePow2 (B48.sub B48.one (mkEllSpec48 spQ).r) (-2))
      ((1 - (ellSpecQToReal spQ).r) / 4) := by
    have h := Bmem48_scalePow2 (Bmem48_sub Bmem48_one hsb.r) (-2)
    rwa [show (1 - (ellSpecQToReal spQ).r) * (2 : ℝ) ^ (-2 : ℤ) = (1 - (ellSpecQToReal spQ).r) / 4 by
      norm_num; ring] at h
  exact
    { hsp := hsp
      hsb_sin := hsb_sin
      hhess := hhess
      hsb := hsb
      hssb := Bmem48_sqrt (Bmem48_sub Bmem48_one (Bmem48_sq hsb.rsb))
      hwOpp := by
        unfold mkEllCtx48 wOppVal
        cases signKNeg
        · simpa using hp0
        · simpa using hp1
      hwSam := by
        unfold mkEllCtx48 wSamVal
        cases signKNeg
        · simpa using hp1
        · simpa using hp0
      htblR0 := ⟨th0B, nR0, rfl, hth0⟩
      htblSb := ⟨thSbB, nSb, rfl, hthSb⟩
      hppf := hhdr.2 }

/-! ## 2. Soundness of 48-Bit Gradients, Plain Jets/Hessians, and `Aff2` Jets/Hessians -/

theorem Bmem48_evalEllGradInt48 {sb : EllSpec48} {sp : EllSpec} (hsp : EllSpecValid sp)
    (hsb : EllSpec48Mem sb sp) {a b : ℝ} (_ha0 : 0 < a) (_ha1 : a < 1) (_hb0 : 0 < b) (_hb1 : b < 1)
    {xB yB : B48} (hx : Bmem48 xB (gaussInv a)) (hy : Bmem48 yB (gaussInv b)) :
    Bmem48 (evalEllGradInt48 sb xB yB).1 (ellFa sp a b) ∧
    Bmem48 (evalEllGradInt48 sb xB yB).2 (ellFb sp a b) := by
  set x := gaussInv a; set y := gaussInv b
  set ρ := ellRho sp x y; set sr := Real.sqrt (1 - ρ ^ 2)
  have hρ_lt : |ρ| < 1 := hsp.abs_ellRho_lt_one x y
  have hs_pos : 0 < 1 - ρ ^ 2 := one_sub_sq_pos hρ_lt
  have hsr_pos : 0 < sr := Real.sqrt_pos.mpr hs_pos
  have hpx_pos : 0 < gaussPdf x := gaussPdf_pos x
  have hpy_pos : 0 < gaussPdf y := gaussPdf_pos y
  have huB := Bmem48_add hx hy
  have hvB := Bmem48_sub hx hy
  have hRB : Bmem48 (B48.sqrt (B48.add (B48.add (B48.mul sb.au (B48.sq (B48.add xB yB)))
      (B48.mul sb.av (B48.sq (B48.sub xB yB)))) sb.d2)) (ellR sp x y) := by
    unfold ellR
    exact Bmem48_sqrt (Bmem48_add (Bmem48_add (Bmem48_mul hsb.au (Bmem48_sq huB))
      (Bmem48_mul hsb.av (Bmem48_sq hvB))) hsb.d2)
  have hdexB := Bmem48_mul hsb.delta (Bmem48_exp (Bmem48_neg (Bmem48_sub hRB hsb.d)))
  have hrhoB : Bmem48 _ ρ := Bmem48_add hsb.r0 hdexB
  have hsrB : Bmem48 _ sr := Bmem48_sqrt (Bmem48_sub Bmem48_one (Bmem48_sq hrhoB))
  have hinvRB := Bmem48_inv hRB
  have hsxB := Bmem48_mul (Bmem48_add (Bmem48_mul hsb.au huB) (Bmem48_mul hsb.av hvB)) hinvRB
  rw [← div_eq_mul_inv] at hsxB
  change Bmem48 _ (ellSx sp x y) at hsxB
  have hsyB := Bmem48_mul (Bmem48_sub (Bmem48_mul hsb.au huB) (Bmem48_mul hsb.av hvB)) hinvRB
  rw [← div_eq_mul_inv] at hsyB
  change Bmem48 _ (ellSy sp x y) at hsyB
  have hzaB := Bmem48_div (Bmem48_add hy (Bmem48_mul hrhoB hx)) hsrB
  have hzbB := Bmem48_div (Bmem48_add hx (Bmem48_mul hrhoB hy)) hsrB
  have hfa_eq : ellFa sp a b = gaussCdf ((y + ρ * x) / sr) +
      (ellDex sp x y * ellSx sp x y / sr) * gaussPdf ((y + ρ * x) / sr) := by
    unfold ellFa
    have hcond := gaussPdf2_eq_cond_x (hsp.abs_neg_ellRho_lt_one x y) x y
    rw [neg_sq, show y - -ellRho sp x y * x = y + ρ * x by ring] at hcond
    change gaussCdf ((y + ρ * x) / sr) +
      (ellDex sp x y * ellSx sp x y / gaussPdf x) * gaussPdf2 (-ρ) x y = _
    rw [hcond]; dsimp only [ρ, sr]; field_simp [hpx_pos.ne', hsr_pos.ne']
  have hfb_eq : ellFb sp a b = gaussCdf ((x + ρ * y) / sr) +
      (ellDex sp x y * ellSy sp x y / sr) * gaussPdf ((x + ρ * y) / sr) := by
    unfold ellFb
    have hcond := gaussPdf2_eq_cond_y (hsp.abs_neg_ellRho_lt_one x y) x y
    rw [neg_sq, show x - -ellRho sp x y * y = x + ρ * y by ring] at hcond
    change gaussCdf ((x + ρ * y) / sr) +
      (ellDex sp x y * ellSy sp x y / gaussPdf y) * gaussPdf2 (-ρ) x y = _
    rw [hcond]; dsimp only [ρ, sr]; field_simp [hpy_pos.ne', hsr_pos.ne']
  unfold evalEllGradInt48; dsimp only
  exact ⟨by rw [hfa_eq]; exact Bmem48_add (Bmem48_Phi hzaB) (Bmem48_mul (Bmem48_div (Bmem48_mul hdexB hsxB) hsrB) (Bmem48_gaussPdf hzaB)),
         by rw [hfb_eq]; exact Bmem48_add (Bmem48_Phi hzbB) (Bmem48_mul (Bmem48_div (Bmem48_mul hdexB hsyB) hsrB) (Bmem48_gaussPdf hzbB))⟩

lemma Bmem48_evalCGradBoxQ48 {sb : EllSpec48} {sp : EllSpec} (hsp : EllSpecValid sp)
    (hh : EllGlobalHessPos sp) (hsb : EllSpec48Mem sb sp)
    {ppfTbl : Array (QPair × B48)} (htbl : checkPpfTable48 ppfTbl = true)
    {ul uh vl vh : QPair} (iul iuh ivl ivh : Nat)
    {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hal : qToReal ul ≤ a) (hah : a ≤ qToReal uh) (hbl : qToReal vl ≤ b) (hbh : b ≤ qToReal vh) :
    Bmem48 (evalCGradBoxQ48 sb ppfTbl ul uh vl vh iul iuh ivl ivh).1 (sp.c_ell * ellFa sp a b) ∧
    Bmem48 (evalCGradBoxQ48 sb ppfTbl ul uh vl vh iul iuh ivl ivh).2 (sp.c_ell * ellFb sp a b) := by
  have hfa := ellFa_mem_Ioo hsp hh ha0 ha1 hb0 hb1
  have hfb := ellFb_mem_Ioo hsp hh ha0 ha1 hb0 hb1
  unfold evalCGradBoxQ48
  split_ifs with hbad
  · exact ⟨Bmem48_mul hsb.c (Bmem48_unitPos hfa.1.le hfa.2.le),
      Bmem48_mul hsb.c (Bmem48_unitPos hfb.1.le hfb.2.le)⟩
  · have hlo : ∃ x0 y0, x0 ≤ sp.c_ell * ellFa sp a b ∧ y0 ≤ sp.c_ell * ellFb sp a b ∧
        Bmem48 (evalCGradPtQ48 sb ppfTbl ul vl iul ivl).1 x0 ∧
        Bmem48 (evalCGradPtQ48 sb ppfTbl ul vl iul ivl).2 y0 := by
      unfold evalCGradPtQ48
      split_ifs with h1 h2 h3
      · exact ⟨0, 0, mul_nonneg hsp.c_pos.le hfa.1.le, mul_nonneg hsp.c_pos.le hfb.1.le,
          by simpa using Bmem48_mul hsb.c (Bmem48_unitPos le_rfl zero_le_one),
          by simpa using Bmem48_mul hsb.c (Bmem48_unitPos le_rfl zero_le_one)⟩
      · exact ⟨0, 0, mul_nonneg hsp.c_pos.le hfa.1.le, mul_nonneg hsp.c_pos.le hfb.1.le, Bmem48_zero, Bmem48_zero⟩
      · exfalso
        rcases Bool.or_eq_true_iff.mp h3 with h | h
        · have := qPairLe_sound h; rw [show qToReal (1, 1) = 1 by unfold qToReal; norm_num] at this; linarith
        · have := qPairLe_sound h; rw [show qToReal (1, 1) = 1 by unfold qToReal; norm_num] at this; linarith
      · cases hlu : lookupPpf48 ppfTbl iul ul with
        | none => exact ⟨0, 0, mul_nonneg hsp.c_pos.le hfa.1.le, mul_nonneg hsp.c_pos.le hfb.1.le, (fun h => by cases h), (fun h => by cases h)⟩
        | some xB =>
          cases hlv : lookupPpf48 ppfTbl ivl vl with
          | none => exact ⟨0, 0, mul_nonneg hsp.c_pos.le hfa.1.le, mul_nonneg hsp.c_pos.le hfb.1.le, (fun h => by cases h), (fun h => by cases h)⟩
          | some yB =>
            obtain ⟨hu0, hu1, hx⟩ := lookupPpf48_sound htbl hlu
            obtain ⟨hv0, hv1, hy⟩ := lookupPpf48_sound htbl hlv
            have hg := Bmem48_evalEllGradInt48 hsp hsb hu0 hu1 hv0 hv1 hx hy
            have hma := ellFa_mono_2d hsp hh hu0 ha1 hal hv0 hb1 hbl
            have hmb := ellFb_mono_2d hsp hh hu0 ha1 hal hv0 hb1 hbl
            exact ⟨sp.c_ell * ellFa sp (qToReal ul) (qToReal vl), sp.c_ell * ellFb sp (qToReal ul) (qToReal vl),
              mul_le_mul_of_nonneg_left hma hsp.c_pos.le, mul_le_mul_of_nonneg_left hmb hsp.c_pos.le,
              Bmem48_mul hsb.c hg.1, Bmem48_mul hsb.c hg.2⟩
    have hhi : ∃ x1 y1, sp.c_ell * ellFa sp a b ≤ x1 ∧ sp.c_ell * ellFb sp a b ≤ y1 ∧
        Bmem48 (evalCGradPtQ48 sb ppfTbl uh vh iuh ivh).1 x1 ∧
        Bmem48 (evalCGradPtQ48 sb ppfTbl uh vh iuh ivh).2 y1 := by
      unfold evalCGradPtQ48
      split_ifs with h1 h2 h3
      · exact ⟨sp.c_ell, sp.c_ell, by nlinarith [hsp.c_pos, hfa.2], by nlinarith [hsp.c_pos, hfb.2],
          by simpa using Bmem48_mul hsb.c (Bmem48_unitPos zero_le_one le_rfl),
          by simpa using Bmem48_mul hsb.c (Bmem48_unitPos zero_le_one le_rfl)⟩
      · exfalso
        rcases Bool.or_eq_true_iff.mp h2 with h | h
        · have := qPairLe_sound h; rw [show qToReal (0, 1) = 0 by unfold qToReal; norm_num] at this; linarith
        · have := qPairLe_sound h; rw [show qToReal (0, 1) = 0 by unfold qToReal; norm_num] at this; linarith
      · exact ⟨sp.c_ell, sp.c_ell, by nlinarith [hsp.c_pos, hfa.2], by nlinarith [hsp.c_pos, hfb.2], hsb.c, hsb.c⟩
      · cases hlu : lookupPpf48 ppfTbl iuh uh with
        | none => exact ⟨sp.c_ell, sp.c_ell, by nlinarith [hsp.c_pos, hfa.2], by nlinarith [hsp.c_pos, hfb.2], (fun h => by cases h), (fun h => by cases h)⟩
        | some xB =>
          cases hlv : lookupPpf48 ppfTbl ivh vh with
          | none => exact ⟨sp.c_ell, sp.c_ell, by nlinarith [hsp.c_pos, hfa.2], by nlinarith [hsp.c_pos, hfb.2], (fun h => by cases h), (fun h => by cases h)⟩
          | some yB =>
            obtain ⟨hu0, hu1, hx⟩ := lookupPpf48_sound htbl hlu
            obtain ⟨hv0, hv1, hy⟩ := lookupPpf48_sound htbl hlv
            have hg := Bmem48_evalEllGradInt48 hsp hsb hu0 hu1 hv0 hv1 hx hy
            have hma := ellFa_mono_2d hsp hh ha0 hu1 hah hb0 hv1 hbh
            have hmb := ellFb_mono_2d hsp hh ha0 hu1 hah hb0 hv1 hbh
            exact ⟨sp.c_ell * ellFa sp (qToReal uh) (qToReal vh), sp.c_ell * ellFb sp (qToReal uh) (qToReal vh),
              mul_le_mul_of_nonneg_left hma hsp.c_pos.le, mul_le_mul_of_nonneg_left hmb hsp.c_pos.le,
              Bmem48_mul hsb.c hg.1, Bmem48_mul hsb.c hg.2⟩
    obtain ⟨x0, y0, hx0, hy0, hmx0, hmy0⟩ := hlo
    obtain ⟨x1, y1, hx1, hy1, hmx1, hmy1⟩ := hhi
    exact ⟨Bmem48_hull_between hmx0 hmx1 hx0 hx1, Bmem48_hull_between hmy0 hmy1 hy0 hy1⟩

lemma Bmem48_evalCGradBoxQ48_zero {sb : EllSpec48} {sp : EllSpec} (hsp : EllSpecValid sp)
    (hh : EllGlobalHessPos sp) (hsb : EllSpec48Mem sb sp)
    {ppfTbl : Array (QPair × B48)} (htbl : checkPpfTable48 ppfTbl = true)
    {ul uh vl vh : QPair} (iul iuh ivl ivh : Nat)
    (hdul : 0 < ul.2) (hdvl : 0 < vl.2)
    (hzero : qToReal ul ≤ 0 ∨ qToReal vl ≤ 0) :
    Bmem48 (evalCGradBoxQ48 sb ppfTbl ul uh vl vh iul iuh ivl ivh).1 0 ∧
    Bmem48 (evalCGradBoxQ48 sb ppfTbl ul uh vl vh iul iuh ivl ivh).2 0 := by
  have hpt_nn : ∀ (u v : QPair) (iu iv : Nat), ∃ x y, 0 ≤ x ∧ 0 ≤ y ∧
      Bmem48 (evalCGradPtQ48 sb ppfTbl u v iu iv).1 x ∧ Bmem48 (evalCGradPtQ48 sb ppfTbl u v iu iv).2 y := by
    intro u v iu iv; unfold evalCGradPtQ48
    split_ifs with h1 h2 h3
    · exact ⟨0, 0, le_rfl, le_rfl, by simpa using Bmem48_mul hsb.c (Bmem48_unitPos le_rfl zero_le_one),
        by simpa using Bmem48_mul hsb.c (Bmem48_unitPos le_rfl zero_le_one)⟩
    · exact ⟨0, 0, le_rfl, le_rfl, Bmem48_zero, Bmem48_zero⟩
    · exact ⟨sp.c_ell, sp.c_ell, hsp.c_pos.le, hsp.c_pos.le, hsb.c, hsb.c⟩
    · cases hlu : lookupPpf48 ppfTbl iu u with
      | none => exact ⟨0, 0, le_rfl, le_rfl, (fun h => by cases h), (fun h => by cases h)⟩
      | some xB =>
        cases hlv : lookupPpf48 ppfTbl iv v with
        | none => exact ⟨0, 0, le_rfl, le_rfl, (fun h => by cases h), (fun h => by cases h)⟩
        | some yB =>
          obtain ⟨hu0, hu1, hx⟩ := lookupPpf48_sound htbl hlu
          obtain ⟨hv0, hv1, hy⟩ := lookupPpf48_sound htbl hlv
          have hg := Bmem48_evalEllGradInt48 hsp hsb hu0 hu1 hv0 hv1 hx hy
          exact ⟨sp.c_ell * ellFa sp (qToReal u) (qToReal v), sp.c_ell * ellFb sp (qToReal u) (qToReal v),
            mul_nonneg hsp.c_pos.le (ellFa_mem_Ioo hsp hh hu0 hu1 hv0 hv1).1.le,
            mul_nonneg hsp.c_pos.le (ellFb_mem_Ioo hsp hh hu0 hu1 hv0 hv1).1.le,
            Bmem48_mul hsb.c hg.1, Bmem48_mul hsb.c hg.2⟩
  unfold evalCGradBoxQ48
  split_ifs with hbad
  · exact ⟨by simpa using Bmem48_mul hsb.c (Bmem48_unitPos le_rfl zero_le_one),
      by simpa using Bmem48_mul hsb.c (Bmem48_unitPos le_rfl zero_le_one)⟩
  · have hq0 : (qLe ul (0, 1) || qLe vl (0, 1)) = true := by
      rw [Bool.or_eq_true, qLe_iff_le hdul (by omega), qLe_iff_le hdvl (by omega)]
      simpa [qToReal] using hzero
    have hlo0 : Bmem48 (evalCGradPtQ48 sb ppfTbl ul vl iul ivl).1 0 ∧
        Bmem48 (evalCGradPtQ48 sb ppfTbl ul vl iul ivl).2 0 := by
      unfold evalCGradPtQ48
      split_ifs with h1
      · exact ⟨by simpa using Bmem48_mul hsb.c (Bmem48_unitPos le_rfl zero_le_one),
          by simpa using Bmem48_mul hsb.c (Bmem48_unitPos le_rfl zero_le_one)⟩
      · exact ⟨Bmem48_zero, Bmem48_zero⟩
    obtain ⟨x1, y1, hx1, hy1, hmx1, hmy1⟩ := hpt_nn uh vh iuh ivh
    exact ⟨Bmem48_hull_between hlo0.1 hmx1 le_rfl hx1, Bmem48_hull_between hlo0.2 hmy1 le_rfl hy1⟩

lemma Bmem48_evalCGradBoxQ48_one {sb : EllSpec48} {sp : EllSpec} (hsp : EllSpecValid sp)
    (hh : EllGlobalHessPos sp) (hsb : EllSpec48Mem sb sp)
    {ppfTbl : Array (QPair × B48)} (htbl : checkPpfTable48 ppfTbl = true)
    {ul uh vl vh : QPair} (iul iuh ivl ivh : Nat)
    (hdul : 0 < ul.2) (hduh : 0 < uh.2) (hdvl : 0 < vl.2) (hdvh : 0 < vh.2)
    (hleu : qToReal ul ≤ qToReal uh) (hlev : qToReal vl ≤ qToReal vh)
    (hone : 1 ≤ qToReal uh ∨ 1 ≤ qToReal vh) :
    Bmem48 (evalCGradBoxQ48 sb ppfTbl ul uh vl vh iul iuh ivl ivh).1 sp.c_ell ∧
    Bmem48 (evalCGradBoxQ48 sb ppfTbl ul uh vl vh iul iuh ivl ivh).2 sp.c_ell := by
  have hpt_le : ∀ (u v : QPair) (iu iv : Nat), ∃ x y, x ≤ sp.c_ell ∧ y ≤ sp.c_ell ∧
      Bmem48 (evalCGradPtQ48 sb ppfTbl u v iu iv).1 x ∧ Bmem48 (evalCGradPtQ48 sb ppfTbl u v iu iv).2 y := by
    intro u v iu iv; unfold evalCGradPtQ48
    split_ifs with h1 h2 h3
    · exact ⟨sp.c_ell, sp.c_ell, le_rfl, le_rfl, by simpa using Bmem48_mul hsb.c (Bmem48_unitPos zero_le_one le_rfl),
        by simpa using Bmem48_mul hsb.c (Bmem48_unitPos zero_le_one le_rfl)⟩
    · exact ⟨0, 0, hsp.c_pos.le, hsp.c_pos.le, Bmem48_zero, Bmem48_zero⟩
    · exact ⟨sp.c_ell, sp.c_ell, le_rfl, le_rfl, hsb.c, hsb.c⟩
    · cases hlu : lookupPpf48 ppfTbl iu u with
      | none => exact ⟨0, 0, hsp.c_pos.le, hsp.c_pos.le, (fun h => by cases h), (fun h => by cases h)⟩
      | some xB =>
        cases hlv : lookupPpf48 ppfTbl iv v with
        | none => exact ⟨0, 0, hsp.c_pos.le, hsp.c_pos.le, (fun h => by cases h), (fun h => by cases h)⟩
        | some yB =>
          obtain ⟨hu0, hu1, hx⟩ := lookupPpf48_sound htbl hlu
          obtain ⟨hv0, hv1, hy⟩ := lookupPpf48_sound htbl hlv
          have hg := Bmem48_evalEllGradInt48 hsp hsb hu0 hu1 hv0 hv1 hx hy
          exact ⟨sp.c_ell * ellFa sp (qToReal u) (qToReal v), sp.c_ell * ellFb sp (qToReal u) (qToReal v),
            by nlinarith [hsp.c_pos, (ellFa_mem_Ioo hsp hh hu0 hu1 hv0 hv1).2],
            by nlinarith [hsp.c_pos, (ellFb_mem_Ioo hsp hh hu0 hu1 hv0 hv1).2],
            Bmem48_mul hsb.c hg.1, Bmem48_mul hsb.c hg.2⟩
  unfold evalCGradBoxQ48
  split_ifs with hbad
  · exact ⟨by simpa using Bmem48_mul hsb.c (Bmem48_unitPos zero_le_one le_rfl),
      by simpa using Bmem48_mul hsb.c (Bmem48_unitPos zero_le_one le_rfl)⟩
  · have hq1 : (qLe (1, 1) uh || qLe (1, 1) vh) = true := by
      rw [Bool.or_eq_true, qLe_iff_le (by omega) hduh, qLe_iff_le (by omega) hdvh]
      simpa [qToReal] using hone
    have hhi1 : Bmem48 (evalCGradPtQ48 sb ppfTbl uh vh iuh ivh).1 sp.c_ell ∧
        Bmem48 (evalCGradPtQ48 sb ppfTbl uh vh iuh ivh).2 sp.c_ell := by
      unfold evalCGradPtQ48
      split_ifs with h1 h2
      · exact ⟨by simpa using Bmem48_mul hsb.c (Bmem48_unitPos zero_le_one le_rfl),
          by simpa using Bmem48_mul hsb.c (Bmem48_unitPos zero_le_one le_rfl)⟩
      · exfalso
        rw [Bool.or_eq_true, qLe_iff_le hduh (by omega), qLe_iff_le hdvh (by omega)] at h2
        rw [show qToReal (0, 1) = 0 by unfold qToReal; norm_num] at h2
        rcases hone with huh1 | hvh1
        · rcases h2 with huh0 | hvh0
          · linarith
          · exact hbad (Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr
              ⟨(qLe_iff_le (by omega) hduh).mpr (by simpa [qToReal] using huh1),
               (qLe_iff_le hdvl (by omega)).mpr (by simpa [qToReal] using le_trans hlev hvh0)⟩)))
        · rcases h2 with huh0 | hvh0
          · exact hbad (Bool.or_eq_true_iff.mpr (Or.inl (Bool.and_eq_true_iff.mpr
              ⟨(qLe_iff_le hdul (by omega)).mpr (by simpa [qToReal] using le_trans hleu huh0),
               (qLe_iff_le (by omega) hdvh).mpr (by simpa [qToReal] using hvh1)⟩)))
          · linarith
      · exact ⟨hsb.c, hsb.c⟩
    obtain ⟨x0, y0, hx0, hy0, hmx0, hmy0⟩ := hpt_le ul vl iul ivl
    exact ⟨Bmem48_hull_between hmx0 hhi1.1 hx0 le_rfl, Bmem48_hull_between hmy0 hhi1.2 hy0 le_rfl⟩

lemma Bmem48_evalLsbGradBoxQ48 {rsbB ssbB : B48} {rsb : ℝ}
    (hr0 : 0 < rsb) (hr1 : rsb < 1) (hrB : Bmem48 rsbB rsb)
    (hsB : Bmem48 ssbB (Real.sqrt (1 - rsb ^ 2)))
    {ppfTbl : Array (QPair × B48)} (htbl : checkPpfTable48 ppfTbl = true)
    {ul uh vl vh : QPair} (iul iuh ivl ivh : Nat)
    {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hal : qToReal ul ≤ a) (hah : a ≤ qToReal uh) (hbl : qToReal vl ≤ b) (hbh : b ≤ qToReal vh) :
    Bmem48 (evalLsbGradBoxQ48 rsbB ssbB ppfTbl ul uh vl vh iul iuh ivl ivh).1
      (gaussCdf ((gaussInv b + rsb * gaussInv a) / Real.sqrt (1 - rsb ^ 2))) ∧
    Bmem48 (evalLsbGradBoxQ48 rsbB ssbB ppfTbl ul uh vl vh iul iuh ivl ivh).2
      (gaussCdf ((gaussInv a + rsb * gaussInv b) / Real.sqrt (1 - rsb ^ 2))) := by
  have hs_pos : 0 < Real.sqrt (1 - rsb ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  set ga := gaussCdf ((gaussInv b + rsb * gaussInv a) / Real.sqrt (1 - rsb ^ 2))
  set gb := gaussCdf ((gaussInv a + rsb * gaussInv b) / Real.sqrt (1 - rsb ^ 2))
  have hga01 : 0 < ga ∧ ga < 1 := ⟨gaussCdf_pos _, gaussCdf_lt_one _⟩
  have hgb01 : 0 < gb ∧ gb < 1 := ⟨gaussCdf_pos _, gaussCdf_lt_one _⟩
  have hinv_mono : ∀ {u₁ u₂ : ℝ}, 0 < u₁ → u₂ < 1 → u₁ ≤ u₂ → gaussInv u₁ ≤ gaussInv u₂ :=
    fun hu₁ hu₂ hle => strictMonoOn_gaussInv.monotoneOn ⟨hu₁, lt_of_le_of_lt hle hu₂⟩
      ⟨lt_of_lt_of_le hu₁ hle, hu₂⟩ hle
  unfold evalLsbGradBoxQ48
  split_ifs with hbad
  · exact ⟨Bmem48_unitPos hga01.1.le hga01.2.le, Bmem48_unitPos hgb01.1.le hgb01.2.le⟩
  · have hlo : ∃ x0 y0, x0 ≤ ga ∧ y0 ≤ gb ∧
        Bmem48 (evalLsbGradPtQ48 rsbB ssbB ppfTbl ul vl iul ivl).1 x0 ∧
        Bmem48 (evalLsbGradPtQ48 rsbB ssbB ppfTbl ul vl iul ivl).2 y0 := by
      unfold evalLsbGradPtQ48
      split_ifs with h1 h2 h3
      · exact ⟨0, 0, hga01.1.le, hgb01.1.le, Bmem48_unitPos le_rfl zero_le_one, Bmem48_unitPos le_rfl zero_le_one⟩
      · exact ⟨0, 0, hga01.1.le, hgb01.1.le, Bmem48_zero, Bmem48_zero⟩
      · exfalso
        rcases Bool.or_eq_true_iff.mp h3 with h | h
        · have := qPairLe_sound h; rw [show qToReal (1, 1) = 1 by unfold qToReal; norm_num] at this; linarith
        · have := qPairLe_sound h; rw [show qToReal (1, 1) = 1 by unfold qToReal; norm_num] at this; linarith
      · cases hlu : lookupPpf48 ppfTbl iul ul with
        | none => exact ⟨0, 0, hga01.1.le, hgb01.1.le, (fun h => by cases h), (fun h => by cases h)⟩
        | some xB =>
          cases hlv : lookupPpf48 ppfTbl ivl vl with
          | none => exact ⟨0, 0, hga01.1.le, hgb01.1.le, (fun h => by cases h), (fun h => by cases h)⟩
          | some yB =>
            obtain ⟨hu0, hu1, hx⟩ := lookupPpf48_sound htbl hlu
            obtain ⟨hv0, hv1, hy⟩ := lookupPpf48_sound htbl hlv
            have hxu := hinv_mono hu0 ha1 hal; have hyv := hinv_mono hv0 hb1 hbl
            exact ⟨gaussCdf ((gaussInv (qToReal vl) + rsb * gaussInv (qToReal ul)) / Real.sqrt (1 - rsb ^ 2)),
              gaussCdf ((gaussInv (qToReal ul) + rsb * gaussInv (qToReal vl)) / Real.sqrt (1 - rsb ^ 2)),
              strictMono_gaussCdf.monotone (div_le_div_of_nonneg_right (by nlinarith) hs_pos.le),
              strictMono_gaussCdf.monotone (div_le_div_of_nonneg_right (by nlinarith) hs_pos.le),
              Bmem48_Phi (Bmem48_div (Bmem48_add hy (Bmem48_mul hrB hx)) hsB),
              Bmem48_Phi (Bmem48_div (Bmem48_add hx (Bmem48_mul hrB hy)) hsB)⟩
    have hhi : ∃ x1 y1, ga ≤ x1 ∧ gb ≤ y1 ∧
        Bmem48 (evalLsbGradPtQ48 rsbB ssbB ppfTbl uh vh iuh ivh).1 x1 ∧
        Bmem48 (evalLsbGradPtQ48 rsbB ssbB ppfTbl uh vh iuh ivh).2 y1 := by
      unfold evalLsbGradPtQ48
      split_ifs with h1 h2 h3
      · exact ⟨1, 1, hga01.2.le, hgb01.2.le, Bmem48_unitPos zero_le_one le_rfl, Bmem48_unitPos zero_le_one le_rfl⟩
      · exfalso
        rcases Bool.or_eq_true_iff.mp h2 with h | h
        · have := qPairLe_sound h; rw [show qToReal (0, 1) = 0 by unfold qToReal; norm_num] at this; linarith
        · have := qPairLe_sound h; rw [show qToReal (0, 1) = 0 by unfold qToReal; norm_num] at this; linarith
      · exact ⟨1, 1, hga01.2.le, hgb01.2.le, Bmem48_one, Bmem48_one⟩
      · cases hlu : lookupPpf48 ppfTbl iuh uh with
        | none => exact ⟨1, 1, hga01.2.le, hgb01.2.le, (fun h => by cases h), (fun h => by cases h)⟩
        | some xB =>
          cases hlv : lookupPpf48 ppfTbl ivh vh with
          | none => exact ⟨1, 1, hga01.2.le, hgb01.2.le, (fun h => by cases h), (fun h => by cases h)⟩
          | some yB =>
            obtain ⟨hu0, hu1, hx⟩ := lookupPpf48_sound htbl hlu
            obtain ⟨hv0, hv1, hy⟩ := lookupPpf48_sound htbl hlv
            have hxu := hinv_mono ha0 hu1 hah; have hyv := hinv_mono hb0 hv1 hbh
            exact ⟨gaussCdf ((gaussInv (qToReal vh) + rsb * gaussInv (qToReal uh)) / Real.sqrt (1 - rsb ^ 2)),
              gaussCdf ((gaussInv (qToReal uh) + rsb * gaussInv (qToReal vh)) / Real.sqrt (1 - rsb ^ 2)),
              strictMono_gaussCdf.monotone (div_le_div_of_nonneg_right (by nlinarith) hs_pos.le),
              strictMono_gaussCdf.monotone (div_le_div_of_nonneg_right (by nlinarith) hs_pos.le),
              Bmem48_Phi (Bmem48_div (Bmem48_add hy (Bmem48_mul hrB hx)) hsB),
              Bmem48_Phi (Bmem48_div (Bmem48_add hx (Bmem48_mul hrB hy)) hsB)⟩
    obtain ⟨x0, y0, hx0, hy0, hmx0, hmy0⟩ := hlo
    obtain ⟨x1, y1, hx1, hy1, hmx1, hmy1⟩ := hhi
    exact ⟨Bmem48_hull_between hmx0 hmx1 hx0 hx1, Bmem48_hull_between hmy0 hmy1 hy0 hy1⟩

lemma Bmem48_evalLsbGradBoxQ48_zero {rsbB ssbB : B48} {rsb : ℝ}
    (hrB : Bmem48 rsbB rsb) (hsB : Bmem48 ssbB (Real.sqrt (1 - rsb ^ 2)))
    {ppfTbl : Array (QPair × B48)} (htbl : checkPpfTable48 ppfTbl = true)
    {ul uh vl vh : QPair} (iul iuh ivl ivh : Nat)
    (hdul : 0 < ul.2) (hdvl : 0 < vl.2)
    (hzero : qToReal ul ≤ 0 ∨ qToReal vl ≤ 0) :
    Bmem48 (evalLsbGradBoxQ48 rsbB ssbB ppfTbl ul uh vl vh iul iuh ivl ivh).1 0 ∧
    Bmem48 (evalLsbGradBoxQ48 rsbB ssbB ppfTbl ul uh vl vh iul iuh ivl ivh).2 0 := by
  have hpt_nn : ∀ (u v : QPair) (iu iv : Nat), ∃ x y, 0 ≤ x ∧ 0 ≤ y ∧
      Bmem48 (evalLsbGradPtQ48 rsbB ssbB ppfTbl u v iu iv).1 x ∧
      Bmem48 (evalLsbGradPtQ48 rsbB ssbB ppfTbl u v iu iv).2 y := by
    intro u v iu iv; unfold evalLsbGradPtQ48
    split_ifs with h1 h2 h3
    · exact ⟨0, 0, le_rfl, le_rfl, Bmem48_unitPos le_rfl zero_le_one, Bmem48_unitPos le_rfl zero_le_one⟩
    · exact ⟨0, 0, le_rfl, le_rfl, Bmem48_zero, Bmem48_zero⟩
    · exact ⟨1, 1, zero_le_one, zero_le_one, Bmem48_one, Bmem48_one⟩
    · cases hlu : lookupPpf48 ppfTbl iu u with
      | none => exact ⟨0, 0, le_rfl, le_rfl, (fun h => by cases h), (fun h => by cases h)⟩
      | some xB =>
        cases hlv : lookupPpf48 ppfTbl iv v with
        | none => exact ⟨0, 0, le_rfl, le_rfl, (fun h => by cases h), (fun h => by cases h)⟩
        | some yB =>
          obtain ⟨_, _, hx⟩ := lookupPpf48_sound htbl hlu
          obtain ⟨_, _, hy⟩ := lookupPpf48_sound htbl hlv
          exact ⟨gaussCdf ((gaussInv (qToReal v) + rsb * gaussInv (qToReal u)) / Real.sqrt (1 - rsb ^ 2)),
            gaussCdf ((gaussInv (qToReal u) + rsb * gaussInv (qToReal v)) / Real.sqrt (1 - rsb ^ 2)),
            (gaussCdf_pos _).le, (gaussCdf_pos _).le,
            Bmem48_Phi (Bmem48_div (Bmem48_add hy (Bmem48_mul hrB hx)) hsB),
            Bmem48_Phi (Bmem48_div (Bmem48_add hx (Bmem48_mul hrB hy)) hsB)⟩
  unfold evalLsbGradBoxQ48
  split_ifs with hbad
  · exact ⟨Bmem48_unitPos le_rfl zero_le_one, Bmem48_unitPos le_rfl zero_le_one⟩
  · have hq0 : (qLe ul (0, 1) || qLe vl (0, 1)) = true := by
      rw [Bool.or_eq_true, qLe_iff_le hdul (by omega), qLe_iff_le hdvl (by omega)]
      simpa [qToReal] using hzero
    have hlo0 : Bmem48 (evalLsbGradPtQ48 rsbB ssbB ppfTbl ul vl iul ivl).1 0 ∧
        Bmem48 (evalLsbGradPtQ48 rsbB ssbB ppfTbl ul vl iul ivl).2 0 := by
      unfold evalLsbGradPtQ48
      split_ifs with h1
      · exact ⟨Bmem48_unitPos le_rfl zero_le_one, Bmem48_unitPos le_rfl zero_le_one⟩
      · exact ⟨Bmem48_zero, Bmem48_zero⟩
    obtain ⟨x1, y1, hx1, hy1, hmx1, hmy1⟩ := hpt_nn uh vh iuh ivh
    exact ⟨Bmem48_hull_between hlo0.1 hmx1 le_rfl hx1, Bmem48_hull_between hlo0.2 hmy1 le_rfl hy1⟩

lemma Bmem48_evalLsbGradBoxQ48_one {rsbB ssbB : B48} {rsb : ℝ}
    (hrB : Bmem48 rsbB rsb) (hsB : Bmem48 ssbB (Real.sqrt (1 - rsb ^ 2)))
    {ppfTbl : Array (QPair × B48)} (htbl : checkPpfTable48 ppfTbl = true)
    {ul uh vl vh : QPair} (iul iuh ivl ivh : Nat)
    (hdul : 0 < ul.2) (hduh : 0 < uh.2) (hdvl : 0 < vl.2) (hdvh : 0 < vh.2)
    (hleu : qToReal ul ≤ qToReal uh) (hlev : qToReal vl ≤ qToReal vh)
    (hone : 1 ≤ qToReal uh ∨ 1 ≤ qToReal vh) :
    Bmem48 (evalLsbGradBoxQ48 rsbB ssbB ppfTbl ul uh vl vh iul iuh ivl ivh).1 1 ∧
    Bmem48 (evalLsbGradBoxQ48 rsbB ssbB ppfTbl ul uh vl vh iul iuh ivl ivh).2 1 := by
  have hpt_le : ∀ (u v : QPair) (iu iv : Nat), ∃ x y, x ≤ 1 ∧ y ≤ 1 ∧
      Bmem48 (evalLsbGradPtQ48 rsbB ssbB ppfTbl u v iu iv).1 x ∧
      Bmem48 (evalLsbGradPtQ48 rsbB ssbB ppfTbl u v iu iv).2 y := by
    intro u v iu iv; unfold evalLsbGradPtQ48
    split_ifs with h1 h2 h3
    · exact ⟨1, 1, le_rfl, le_rfl, Bmem48_unitPos zero_le_one le_rfl, Bmem48_unitPos zero_le_one le_rfl⟩
    · exact ⟨0, 0, zero_le_one, zero_le_one, Bmem48_zero, Bmem48_zero⟩
    · exact ⟨1, 1, le_rfl, le_rfl, Bmem48_one, Bmem48_one⟩
    · cases hlu : lookupPpf48 ppfTbl iu u with
      | none => exact ⟨0, 0, zero_le_one, zero_le_one, (fun h => by cases h), (fun h => by cases h)⟩
      | some xB =>
        cases hlv : lookupPpf48 ppfTbl iv v with
        | none => exact ⟨0, 0, zero_le_one, zero_le_one, (fun h => by cases h), (fun h => by cases h)⟩
        | some yB =>
          obtain ⟨_, _, hx⟩ := lookupPpf48_sound htbl hlu
          obtain ⟨_, _, hy⟩ := lookupPpf48_sound htbl hlv
          exact ⟨gaussCdf ((gaussInv (qToReal v) + rsb * gaussInv (qToReal u)) / Real.sqrt (1 - rsb ^ 2)),
            gaussCdf ((gaussInv (qToReal u) + rsb * gaussInv (qToReal v)) / Real.sqrt (1 - rsb ^ 2)),
            (gaussCdf_lt_one _).le, (gaussCdf_lt_one _).le,
            Bmem48_Phi (Bmem48_div (Bmem48_add hy (Bmem48_mul hrB hx)) hsB),
            Bmem48_Phi (Bmem48_div (Bmem48_add hx (Bmem48_mul hrB hy)) hsB)⟩
  unfold evalLsbGradBoxQ48
  split_ifs with hbad
  · exact ⟨Bmem48_unitPos zero_le_one le_rfl, Bmem48_unitPos zero_le_one le_rfl⟩
  · have hq1 : (qLe (1, 1) uh || qLe (1, 1) vh) = true := by
      rw [Bool.or_eq_true, qLe_iff_le (by omega) hduh, qLe_iff_le (by omega) hdvh]
      simpa [qToReal] using hone
    have hhi1 : Bmem48 (evalLsbGradPtQ48 rsbB ssbB ppfTbl uh vh iuh ivh).1 1 ∧
        Bmem48 (evalLsbGradPtQ48 rsbB ssbB ppfTbl uh vh iuh ivh).2 1 := by
      unfold evalLsbGradPtQ48
      split_ifs with h1 h2
      · exact ⟨Bmem48_unitPos zero_le_one le_rfl, Bmem48_unitPos zero_le_one le_rfl⟩
      · exfalso
        rw [Bool.or_eq_true, qLe_iff_le hduh (by omega), qLe_iff_le hdvh (by omega)] at h2
        rw [show qToReal (0, 1) = 0 by unfold qToReal; norm_num] at h2
        rcases hone with huh1 | hvh1
        · rcases h2 with huh0 | hvh0
          · linarith
          · exact hbad (Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr
              ⟨(qLe_iff_le (by omega) hduh).mpr (by simpa [qToReal] using huh1),
               (qLe_iff_le hdvl (by omega)).mpr (by simpa [qToReal] using le_trans hlev hvh0)⟩)))
        · rcases h2 with huh0 | hvh0
          · exact hbad (Bool.or_eq_true_iff.mpr (Or.inl (Bool.and_eq_true_iff.mpr
              ⟨(qLe_iff_le hdul (by omega)).mpr (by simpa [qToReal] using le_trans hleu huh0),
               (qLe_iff_le (by omega) hdvh).mpr (by simpa [qToReal] using hvh1)⟩)))
          · linarith
      · exact ⟨Bmem48_one, Bmem48_one⟩
    obtain ⟨x0, y0, hx0, hy0, hmx0, hmy0⟩ := hpt_le ul vl iul ivl
    exact ⟨Bmem48_hull_between hmx0 hhi1.1 hx0 le_rfl, Bmem48_hull_between hmy0 hhi1.2 hy0 le_rfl⟩

/-- Edge-aware 1D MVT along a segment inside `([ul, uh] × [vl, vh]) ∩ [0, 1]²` for `c * ellF` (48-bit). -/
lemma mvt_cEllF_box48 {sb : EllSpec48} {sp : EllSpec} (hsp : EllSpecValid sp)
    (hh : EllGlobalHessPos sp) (hsb : EllSpec48Mem sb sp)
    {ppfTbl : Array (QPair × B48)} (htbl : checkPpfTable48 ppfTbl = true)
    {ul uh vl vh : QPair} (iul iuh ivl ivh : Nat)
    (hdul : 0 < ul.2) (hduh : 0 < uh.2) (hdvl : 0 < vl.2) (hdvh : 0 < vh.2)
    {u₀ u₁ v₀ v₁ : ℝ}
    (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) (hu₁ : u₁ ∈ Icc (0 : ℝ) 1)
    (hv₀ : v₀ ∈ Icc (0 : ℝ) 1) (hv₁ : v₁ ∈ Icc (0 : ℝ) 1)
    (hu₀b : u₀ ∈ Icc (qToReal ul) (qToReal uh)) (hu₁b : u₁ ∈ Icc (qToReal ul) (qToReal uh))
    (hv₀b : v₀ ∈ Icc (qToReal vl) (qToReal vh)) (hv₁b : v₁ ∈ Icc (qToReal vl) (qToReal vh)) :
    let u := fun t : ℝ => u₀ + t * (u₁ - u₀)
    let v := fun t : ℝ => v₀ + t * (v₁ - v₀)
    ContinuousOn (fun t => sp.c_ell * ellF sp (u t) (v t)) (Icc 0 1) ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, ∃ ga gb,
      Bmem48 (evalCGradBoxQ48 sb ppfTbl ul uh vl vh iul iuh ivl ivh).1 ga ∧
      Bmem48 (evalCGradBoxQ48 sb ppfTbl ul uh vl vh iul iuh ivl ivh).2 gb ∧
      HasDerivAt (fun τ => sp.c_ell * ellF sp (u τ) (v τ)) (ga * (u₁ - u₀) + gb * (v₁ - v₀)) t := by
  dsimp only
  set u := fun t : ℝ => u₀ + t * (u₁ - u₀); set v := fun t : ℝ => v₀ + t * (v₁ - v₀)
  have hu_mem : ∀ t ∈ Icc (0 : ℝ) 1, u t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by dsimp [u]; nlinarith [hu₀.1, hu₁.1, ht.1, ht.2], by dsimp [u]; nlinarith [hu₀.2, hu₁.2, ht.1, ht.2]⟩
  have hv_mem : ∀ t ∈ Icc (0 : ℝ) 1, v t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by dsimp [v]; nlinarith [hv₀.1, hv₁.1, ht.1, ht.2], by dsimp [v]; nlinarith [hv₀.2, hv₁.2, ht.1, ht.2]⟩
  have hcont : ContinuousOn (fun t => sp.c_ell * ellF sp (u t) (v t)) (Icc 0 1) :=
    continuousOn_const.mul ((continuousOn_ellF hsp hh).comp
      (Continuous.continuousOn (by fun_prop : Continuous fun t => (u t, v t))) fun t ht =>
      ⟨hu_mem t ht, hv_mem t ht⟩)
  refine ⟨hcont, fun t ht => ?_⟩
  have hub : u t ∈ Icc (qToReal ul) (qToReal uh) :=
    ⟨by dsimp [u]; nlinarith [hu₀b.1, hu₁b.1, ht.1, ht.2], by dsimp [u]; nlinarith [hu₀b.2, hu₁b.2, ht.1, ht.2]⟩
  have hvb : v t ∈ Icc (qToReal vl) (qToReal vh) :=
    ⟨by dsimp [v]; nlinarith [hv₀b.1, hv₁b.1, ht.1, ht.2], by dsimp [v]; nlinarith [hv₀b.2, hv₁b.2, ht.1, ht.2]⟩
  have hdu : HasDerivAt u (u₁ - u₀) t := by simpa [u] using ((hasDerivAt_id t).mul_const (u₁ - u₀)).const_add u₀
  have hdv : HasDerivAt v (v₁ - v₀) t := by simpa [v] using ((hasDerivAt_id t).mul_const (v₁ - v₀)).const_add v₀
  have hu01 := hu_mem t ⟨ht.1.le, ht.2.le⟩; have hv01 := hv_mem t ⟨ht.1.le, ht.2.le⟩
  rcases eq_or_lt_of_le hu01.1 with hu_eq0 | hu_pos
  · have h0 : u₀ = 0 ∧ u₁ = 0 := by dsimp [u] at hu_eq0; constructor <;> nlinarith [hu₀.1, hu₁.1, ht.1, ht.2]
    have hfn : (fun τ => sp.c_ell * ellF sp (u τ) (v τ)) = fun _ => 0 := funext fun τ => by
      simp [u, h0.1, h0.2, ellF_zero_left]
    have hgz := Bmem48_evalCGradBoxQ48_zero (uh := uh) (vh := vh) hsp hh hsb htbl iul iuh ivl ivh hdul hdvl (Or.inl (by linarith [hub.1]))
    refine ⟨0, 0, hgz.1, hgz.2, ?_⟩; rw [hfn]; simpa [h0.1, h0.2] using hasDerivAt_const t (0 : ℝ)
  rcases eq_or_lt_of_le hv01.1 with hv_eq0 | hv_pos
  · have h0 : v₀ = 0 ∧ v₁ = 0 := by dsimp [v] at hv_eq0; constructor <;> nlinarith [hv₀.1, hv₁.1, ht.1, ht.2]
    have hfn : (fun τ => sp.c_ell * ellF sp (u τ) (v τ)) = fun _ => 0 := funext fun τ => by
      simp [v, h0.1, h0.2, ellF_zero_right]
    have hgz := Bmem48_evalCGradBoxQ48_zero (uh := uh) (vh := vh) hsp hh hsb htbl iul iuh ivl ivh hdul hdvl (Or.inr (by linarith [hvb.1]))
    refine ⟨0, 0, hgz.1, hgz.2, ?_⟩; rw [hfn]; simpa [h0.1, h0.2] using hasDerivAt_const t (0 : ℝ)
  rcases eq_or_lt_of_le hu01.2 with hu_eq1 | hu_lt1
  · have h1 : u₀ = 1 ∧ u₁ = 1 := by dsimp [u] at hu_eq1; constructor <;> nlinarith [hu₀.2, hu₁.2, ht.1, ht.2]
    have hgo := Bmem48_evalCGradBoxQ48_one hsp hh hsb htbl iul iuh ivl ivh hdul hduh hdvl hdvh
      (le_trans hub.1 hub.2) (le_trans hvb.1 hvb.2) (Or.inl (by linarith [hub.2]))
    refine ⟨sp.c_ell, sp.c_ell, hgo.1, hgo.2, ?_⟩
    have hloc : (fun τ => sp.c_ell * ellF sp (u τ) (v τ)) =ᶠ[𝓝 t] fun τ => sp.c_ell * v τ := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
      have huτ : u τ = 1 := by dsimp [u]; rw [h1.1, h1.2]; ring
      rw [huτ, ellF_one_left sp (hv_mem τ ⟨hτ.1.le, hτ.2.le⟩).1]
    exact ((hdv.const_mul sp.c_ell).congr_of_eventuallyEq hloc).congr_deriv (by rw [h1.1, h1.2]; ring)
  rcases eq_or_lt_of_le hv01.2 with hv_eq1 | hv_lt1
  · have h1 : v₀ = 1 ∧ v₁ = 1 := by dsimp [v] at hv_eq1; constructor <;> nlinarith [hv₀.2, hv₁.2, ht.1, ht.2]
    have hgo := Bmem48_evalCGradBoxQ48_one hsp hh hsb htbl iul iuh ivl ivh hdul hduh hdvl hdvh
      (le_trans hub.1 hub.2) (le_trans hvb.1 hvb.2) (Or.inr (by linarith [hvb.2]))
    refine ⟨sp.c_ell, sp.c_ell, hgo.1, hgo.2, ?_⟩
    have hloc : (fun τ => sp.c_ell * ellF sp (u τ) (v τ)) =ᶠ[𝓝 t] fun τ => sp.c_ell * u τ := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
      have hvτ : v τ = 1 := by dsimp [v]; rw [h1.1, h1.2]; ring
      rw [hvτ, ellF_one_right sp (hu_mem τ ⟨hτ.1.le, hτ.2.le⟩).1 (hu_mem τ ⟨hτ.1.le, hτ.2.le⟩).2]
    exact ((hdu.const_mul sp.c_ell).congr_of_eventuallyEq hloc).congr_deriv (by rw [h1.1, h1.2]; ring)
  · have hg := Bmem48_evalCGradBoxQ48 hsp hh hsb htbl iul iuh ivl ivh hu_pos hu_lt1 hv_pos hv_lt1
      hub.1 hub.2 hvb.1 hvb.2
    refine ⟨sp.c_ell * ellFa sp (u t) (v t), sp.c_ell * ellFb sp (u t) (v t), hg.1, hg.2, ?_⟩
    exact ((hasDerivAt_ellF_comp hsp ⟨hu_pos, hu_lt1⟩ ⟨hv_pos, hv_lt1⟩ hdu hdv).const_mul sp.c_ell).congr_deriv (by ring)

lemma mvt_gaussLambda_box48 {rsbB ssbB : B48} {rsb : ℝ}
    (hr0 : 0 < rsb) (hr1 : rsb < 1) (hrB : Bmem48 rsbB rsb)
    (hsB : Bmem48 ssbB (Real.sqrt (1 - rsb ^ 2)))
    {ppfTbl : Array (QPair × B48)} (htbl : checkPpfTable48 ppfTbl = true)
    {ul uh vl vh : QPair} (iul iuh ivl ivh : Nat)
    (hdul : 0 < ul.2) (hduh : 0 < uh.2) (hdvl : 0 < vl.2) (hdvh : 0 < vh.2)
    {u₀ u₁ v₀ v₁ : ℝ}
    (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) (hu₁ : u₁ ∈ Icc (0 : ℝ) 1)
    (hv₀ : v₀ ∈ Icc (0 : ℝ) 1) (hv₁ : v₁ ∈ Icc (0 : ℝ) 1)
    (hu₀b : u₀ ∈ Icc (qToReal ul) (qToReal uh)) (hu₁b : u₁ ∈ Icc (qToReal ul) (qToReal uh))
    (hv₀b : v₀ ∈ Icc (qToReal vl) (qToReal vh)) (hv₁b : v₁ ∈ Icc (qToReal vl) (qToReal vh)) :
    let u := fun t : ℝ => u₀ + t * (u₁ - u₀)
    let v := fun t : ℝ => v₀ + t * (v₁ - v₀)
    ContinuousOn (fun t => gaussLambda (-rsb) (u t) (v t)) (Icc 0 1) ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, ∃ ga gb,
      Bmem48 (evalLsbGradBoxQ48 rsbB ssbB ppfTbl ul uh vl vh iul iuh ivl ivh).1 ga ∧
      Bmem48 (evalLsbGradBoxQ48 rsbB ssbB ppfTbl ul uh vl vh iul iuh ivl ivh).2 gb ∧
      HasDerivAt (fun τ => gaussLambda (-rsb) (u τ) (v τ)) (ga * (u₁ - u₀) + gb * (v₁ - v₀)) t := by
  dsimp only
  set u := fun t : ℝ => u₀ + t * (u₁ - u₀); set v := fun t : ℝ => v₀ + t * (v₁ - v₀)
  have hrsb : |-rsb| < 1 := by rw [abs_neg, abs_of_pos hr0]; exact hr1
  have hu_mem : ∀ t ∈ Icc (0 : ℝ) 1, u t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by dsimp [u]; nlinarith [hu₀.1, hu₁.1, ht.1, ht.2], by dsimp [u]; nlinarith [hu₀.2, hu₁.2, ht.1, ht.2]⟩
  have hv_mem : ∀ t ∈ Icc (0 : ℝ) 1, v t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by dsimp [v]; nlinarith [hv₀.1, hv₁.1, ht.1, ht.2], by dsimp [v]; nlinarith [hv₀.2, hv₁.2, ht.1, ht.2]⟩
  have hcont : ContinuousOn (fun t => gaussLambda (-rsb) (u t) (v t)) (Icc 0 1) :=
    (continuousOn_gaussLambda hrsb).comp
      (Continuous.continuousOn (by fun_prop : Continuous fun t => (u t, v t))) fun t ht =>
      ⟨hu_mem t ht, hv_mem t ht⟩
  refine ⟨hcont, fun t ht => ?_⟩
  have hub : u t ∈ Icc (qToReal ul) (qToReal uh) :=
    ⟨by dsimp [u]; nlinarith [hu₀b.1, hu₁b.1, ht.1, ht.2], by dsimp [u]; nlinarith [hu₀b.2, hu₁b.2, ht.1, ht.2]⟩
  have hvb : v t ∈ Icc (qToReal vl) (qToReal vh) :=
    ⟨by dsimp [v]; nlinarith [hv₀b.1, hv₁b.1, ht.1, ht.2], by dsimp [v]; nlinarith [hv₀b.2, hv₁b.2, ht.1, ht.2]⟩
  have hdu : HasDerivAt u (u₁ - u₀) t := by simpa [u] using ((hasDerivAt_id t).mul_const (u₁ - u₀)).const_add u₀
  have hdv : HasDerivAt v (v₁ - v₀) t := by simpa [v] using ((hasDerivAt_id t).mul_const (v₁ - v₀)).const_add v₀
  have hu01 := hu_mem t ⟨ht.1.le, ht.2.le⟩; have hv01 := hv_mem t ⟨ht.1.le, ht.2.le⟩
  rcases eq_or_lt_of_le hu01.1 with hu_eq0 | hu_pos
  · have h0 : u₀ = 0 ∧ u₁ = 0 := by dsimp [u] at hu_eq0; constructor <;> nlinarith [hu₀.1, hu₁.1, ht.1, ht.2]
    have hfn : (fun τ => gaussLambda (-rsb) (u τ) (v τ)) = fun _ => 0 := funext fun τ => by
      simp [u, h0.1, h0.2, gaussLambda_zero_left]
    have hgz := Bmem48_evalLsbGradBoxQ48_zero (uh := uh) (vh := vh) hrB hsB htbl iul iuh ivl ivh hdul hdvl (Or.inl (by linarith [hub.1]))
    refine ⟨0, 0, hgz.1, hgz.2, ?_⟩; rw [hfn]; simpa [h0.1, h0.2] using hasDerivAt_const t (0 : ℝ)
  rcases eq_or_lt_of_le hv01.1 with hv_eq0 | hv_pos
  · have h0 : v₀ = 0 ∧ v₁ = 0 := by dsimp [v] at hv_eq0; constructor <;> nlinarith [hv₀.1, hv₁.1, ht.1, ht.2]
    have hfn : (fun τ => gaussLambda (-rsb) (u τ) (v τ)) = fun _ => 0 := funext fun τ => by
      simp [v, h0.1, h0.2, gaussLambda_zero_right]
    have hgz := Bmem48_evalLsbGradBoxQ48_zero (uh := uh) (vh := vh) hrB hsB htbl iul iuh ivl ivh hdul hdvl (Or.inr (by linarith [hvb.1]))
    refine ⟨0, 0, hgz.1, hgz.2, ?_⟩; rw [hfn]; simpa [h0.1, h0.2] using hasDerivAt_const t (0 : ℝ)
  rcases eq_or_lt_of_le hu01.2 with hu_eq1 | hu_lt1
  · have h1 : u₀ = 1 ∧ u₁ = 1 := by dsimp [u] at hu_eq1; constructor <;> nlinarith [hu₀.2, hu₁.2, ht.1, ht.2]
    have hgo := Bmem48_evalLsbGradBoxQ48_one hrB hsB htbl iul iuh ivl ivh hdul hduh hdvl hdvh
      (le_trans hub.1 hub.2) (le_trans hvb.1 hvb.2) (Or.inl (by linarith [hub.2]))
    refine ⟨1, 1, hgo.1, hgo.2, ?_⟩
    have hloc : (fun τ => gaussLambda (-rsb) (u τ) (v τ)) =ᶠ[𝓝 t] v := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
      have huτ : u τ = 1 := by dsimp [u]; rw [h1.1, h1.2]; ring
      rw [huτ, gaussLambda_one_left _ (hv_mem τ ⟨hτ.1.le, hτ.2.le⟩).1]
    exact (hdv.congr_of_eventuallyEq hloc).congr_deriv (by rw [h1.1, h1.2]; ring)
  rcases eq_or_lt_of_le hv01.2 with hv_eq1 | hv_lt1
  · have h1 : v₀ = 1 ∧ v₁ = 1 := by dsimp [v] at hv_eq1; constructor <;> nlinarith [hv₀.2, hv₁.2, ht.1, ht.2]
    have hgo := Bmem48_evalLsbGradBoxQ48_one hrB hsB htbl iul iuh ivl ivh hdul hduh hdvl hdvh
      (le_trans hub.1 hub.2) (le_trans hvb.1 hvb.2) (Or.inr (by linarith [hvb.2]))
    refine ⟨1, 1, hgo.1, hgo.2, ?_⟩
    have hloc : (fun τ => gaussLambda (-rsb) (u τ) (v τ)) =ᶠ[𝓝 t] u := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
      have hvτ : v τ = 1 := by dsimp [v]; rw [h1.1, h1.2]; ring
      rw [hvτ, gaussLambda_one_right _ (hu_mem τ ⟨hτ.1.le, hτ.2.le⟩).1 (hu_mem τ ⟨hτ.1.le, hτ.2.le⟩).2]
    exact (hdu.congr_of_eventuallyEq hloc).congr_deriv (by rw [h1.1, h1.2]; ring)
  · have hg := Bmem48_evalLsbGradBoxQ48 hr0 hr1 hrB hsB htbl iul iuh ivl ivh hu_pos hu_lt1 hv_pos hv_lt1
      hub.1 hub.2 hvb.1 hvb.2
    refine ⟨_, _, hg.1, hg.2, hasDerivAt_gaussLambda_neg_comp' (by rwa [abs_of_pos hr0])
      ⟨hu_pos, hu_lt1⟩ ⟨hv_pos, hv_lt1⟩ hdu hdv⟩

/-- Soundness of centered 2D quadratic enclosure `quadCentered48`. -/
theorem Bmem48_quadCentered48 {xInt yInt acB bcB gcB : B48} {x y ac bc gc : ℝ}
    (hx : Bmem48 xInt x) (hy : Bmem48 yInt y)
    (ha : Bmem48 acB ac) (hb : Bmem48 bcB bc) (hg : Bmem48 gcB gc) :
    Bmem48 (quadCentered48 xInt yInt acB bcB gcB) (ac * x ^ 2 + bc * y ^ 2 + gc * (x * y)) := by
  unfold quadCentered48
  set x0 := xInt.mid; set y0 := yInt.mid
  have hx0 : Bmem48 xInt.midBall x0 := Bmem48_midBall xInt
  have hy0 : Bmem48 yInt.midBall y0 := Bmem48_midBall yInt
  have hdx := Bmem48_sub hx hx0; have hdy := Bmem48_sub hy hy0
  have hq0 := Bmem48_add (Bmem48_add (Bmem48_mul ha (Bmem48_sq hx0)) (Bmem48_mul hb (Bmem48_sq hy0)))
    (Bmem48_mul hg (Bmem48_mul hx0 hy0))
  have hgx : Bmem48 (B48.add (B48.scalePow2 (B48.mul acB xInt.midBall) 1) (B48.mul gcB yInt.midBall))
      (2 * ac * x0 + gc * y0) := by
    have h1 := Bmem48_scalePow2 (Bmem48_mul ha hx0) 1
    rw [show ac * x0 * (2 : ℝ) ^ (1 : ℤ) = 2 * ac * x0 by norm_num; ring] at h1
    exact Bmem48_add h1 (Bmem48_mul hg hy0)
  have hgy : Bmem48 (B48.add (B48.scalePow2 (B48.mul bcB yInt.midBall) 1) (B48.mul gcB xInt.midBall))
      (2 * bc * y0 + gc * x0) := by
    have h1 := Bmem48_scalePow2 (Bmem48_mul hb hy0) 1
    rw [show bc * y0 * (2 : ℝ) ^ (1 : ℤ) = 2 * bc * y0 by norm_num; ring] at h1
    exact Bmem48_add h1 (Bmem48_mul hg hx0)
  have htot := Bmem48_add
    (Bmem48_add (Bmem48_add hq0 (Bmem48_mul hgx hdx)) (Bmem48_mul hgy hdy))
    (Bmem48_add (Bmem48_add (Bmem48_mul ha (Bmem48_sq hdx)) (Bmem48_mul hb (Bmem48_sq hdy)))
      (Bmem48_mul hg (Bmem48_mul hdx hdy)))
  have hid : (ac * x0 ^ 2 + bc * y0 ^ 2 + gc * (x0 * y0) + (2 * ac * x0 + gc * y0) * (x - x0) +
      (2 * bc * y0 + gc * x0) * (y - y0)) +
      (ac * (x - x0) ^ 2 + bc * (y - y0) ^ 2 + gc * ((x - x0) * (y - y0))) =
      ac * x ^ 2 + bc * y ^ 2 + gc * (x * y) := by ring
  rwa [hid] at htot

/-- Abstract validity predicate for any 48-bit jet enclosure (`EllJetXY48`), satisfied by BOTH
plain `evalEllJetXY48` AND the `Aff2`-boosted jet in `checkConeCSAff2Core48`! -/
structure EllJetXY48Mem (sp : EllSpec) (xBox yBox : B48) (jb : EllJetXY48) : Prop where
  jet : ∀ {x y : ℝ}, Bmem48 xBox x → Bmem48 yBox y →
    Bmem48 jb.rho (ellRho sp x y) ∧
    Bmem48 jb.rx (-(ellDex sp x y * ellSx sp x y)) ∧
    Bmem48 jb.ry (-(ellDex sp x y * ellSy sp x y)) ∧
    Bmem48 jb.At (ellAtilde sp x y) ∧
    Bmem48 jb.Bt (ellBtilde sp x y) ∧
    Bmem48 jb.Ct (ellCtilde sp x y)
  K_of_rho : ∀ {x y ρ : ℝ}, Bmem48 xBox x → Bmem48 yBox y → Bmem48 jb.rho ρ →
    Bmem48 jb.K (ellKOfRho x y ρ)

theorem Bmem48_evalEllJetXY48 {sb : EllSpec48} {sp : EllSpec} (_hsp : EllSpecValid sp)
    (hsb : EllSpec48Mem sb sp) (xB yB : B48) :
    EllJetXY48Mem sp xB yB (evalEllJetXY48 sb xB yB) := by
  refine ⟨fun {x y} hx hy => ?_, fun {x y ρ} hx hy hρ => ?_⟩
  · unfold evalEllJetXY48; dsimp only
    have huB := Bmem48_add hx hy; have hvB := Bmem48_sub hx hy
    have hRB := Bmem48_sqrt (Bmem48_add (Bmem48_add (Bmem48_mul hsb.au (Bmem48_sq huB))
      (Bmem48_mul hsb.av (Bmem48_sq hvB))) hsb.d2)
    change Bmem48 _ (ellR sp x y) at hRB
    have hinvRB := Bmem48_inv hRB
    have hinvR3B := Bmem48_mul (Bmem48_sq hinvRB) hinvRB
    rw [show ((ellR sp x y)⁻¹) ^ 2 * (ellR sp x y)⁻¹ = ((ellR sp x y) ^ 3)⁻¹ by rw [inv_pow]; ring] at hinvR3B
    have hdexB := Bmem48_mul hsb.delta (Bmem48_exp (Bmem48_neg (Bmem48_sub hRB hsb.d)))
    change Bmem48 _ (ellDex sp x y) at hdexB
    have hrhoB := Bmem48_add hsb.r0 hdexB
    change Bmem48 _ (ellRho sp x y) at hrhoB
    have hr2B := Bmem48_sq hrhoB; have hs2B := Bmem48_sub Bmem48_one hr2B; have hinvS2B := Bmem48_inv hs2B
    have hsxB := Bmem48_mul (Bmem48_add (Bmem48_mul hsb.au huB) (Bmem48_mul hsb.av hvB)) hinvRB
    rw [← div_eq_mul_inv] at hsxB; change Bmem48 _ (ellSx sp x y) at hsxB
    have hsyB := Bmem48_mul (Bmem48_sub (Bmem48_mul hsb.au huB) (Bmem48_mul hsb.av hvB)) hinvRB
    rw [← div_eq_mul_inv] at hsyB; change Bmem48 _ (ellSy sp x y) at hsyB
    have hauav4B : Bmem48 (B48.scalePow2 sb.auav 2) (4 * sp.a_u * sp.a_v) := by
      have h := Bmem48_scalePow2 hsb.auav 2
      rwa [show sp.a_u * sp.a_v * (2 : ℝ) ^ (2 : ℤ) = 4 * sp.a_u * sp.a_v by norm_num; ring] at h
    have hx2B := Bmem48_sq hx; have hy2B := Bmem48_sq hy; have hxyB := Bmem48_mul hx hy
    have hsxxB := Bmem48_mul (Bmem48_add (Bmem48_mul hauav4B hy2B) hsb.apd2) hinvR3B
    rw [← div_eq_mul_inv] at hsxxB; change Bmem48 _ (ellSxx sp x y) at hsxxB
    have hsyyB := Bmem48_mul (Bmem48_add (Bmem48_mul hauav4B hx2B) hsb.apd2) hinvR3B
    rw [← div_eq_mul_inv] at hsyyB; change Bmem48 _ (ellSyy sp x y) at hsyyB
    have hsxyB := Bmem48_mul (Bmem48_add (Bmem48_neg (Bmem48_mul hauav4B hxyB)) hsb.amd2) hinvR3B
    rw [← div_eq_mul_inv, show -(4 * sp.a_u * sp.a_v * (x * y)) + (sp.a_u - sp.a_v) * sp.d_ell ^ 2 =
      -4 * sp.a_u * sp.a_v * x * y + (sp.a_u - sp.a_v) * sp.d_ell ^ 2 by ring] at hsxyB
    change Bmem48 _ (ellSxy sp x y) at hsxyB
    have hKB := Bmem48_mul (Bmem48_sub (Bmem48_sub (Bmem48_mul hrhoB hs2B) (Bmem48_mul hrhoB (Bmem48_add hx2B hy2B)))
      (Bmem48_mul (Bmem48_add Bmem48_one hr2B) hxyB)) (Bmem48_sq hinvS2B)
    rw [inv_pow, ← div_eq_mul_inv, show (1 + ellRho sp x y ^ 2) * (x * y) = (1 + ellRho sp x y ^ 2) * x * y by ring] at hKB
    change Bmem48 _ (ellK sp x y) at hKB
    have hKdexB := Bmem48_mul hKB hdexB
    have hxpB := Bmem48_mul (Bmem48_add hx (Bmem48_mul hrhoB hy)) hinvS2B
    rw [← div_eq_mul_inv] at hxpB; change Bmem48 _ (ellXp sp x y) at hxpB
    have hypB := Bmem48_mul (Bmem48_add hy (Bmem48_mul hrhoB hx)) hinvS2B
    rw [← div_eq_mul_inv] at hypB; change Bmem48 _ (ellYp sp x y) at hypB
    have h2xpB := Bmem48_scalePow2 hxpB 1
    rw [show ellXp sp x y * (2 : ℝ) ^ (1 : ℤ) = 2 * ellXp sp x y by norm_num; ring] at h2xpB
    have h2ypB := Bmem48_scalePow2 hypB 1
    rw [show ellYp sp x y * (2 : ℝ) ^ (1 : ℤ) = 2 * ellYp sp x y by norm_num; ring] at h2ypB
    refine ⟨hrhoB, Bmem48_neg (Bmem48_mul hdexB hsxB), Bmem48_neg (Bmem48_mul hdexB hsyB), ?_, ?_, ?_⟩
    · unfold ellAtilde
      exact Bmem48_add hsb.r0 (Bmem48_mul hdexB (Bmem48_sub (Bmem48_sub (Bmem48_sub Bmem48_one
        (Bmem48_mul (Bmem48_sub h2xpB hx) hsxB)) (Bmem48_sub (Bmem48_sq hsxB) hsxxB)) (Bmem48_mul hKdexB (Bmem48_sq hsxB))))
    · unfold ellBtilde
      exact Bmem48_add hsb.r0 (Bmem48_mul hdexB (Bmem48_sub (Bmem48_sub (Bmem48_sub Bmem48_one
        (Bmem48_mul (Bmem48_sub h2ypB hy) hsyB)) (Bmem48_sub (Bmem48_sq hsyB) hsyyB)) (Bmem48_mul hKdexB (Bmem48_sq hsyB))))
    · unfold ellCtilde
      have h := Bmem48_add Bmem48_one (Bmem48_mul hdexB (Bmem48_sub (Bmem48_sub (Bmem48_sub
        (Bmem48_neg (Bmem48_mul hxpB hsyB)) (Bmem48_mul hypB hsxB)) (Bmem48_sub (Bmem48_mul hsxB hsyB) hsxyB))
        (Bmem48_mul hKdexB (Bmem48_mul hsxB hsyB))))
      rwa [show 1 + ellDex sp x y * (-(ellXp sp x y * ellSy sp x y) - ellYp sp x y * ellSx sp x y -
          (ellSx sp x y * ellSy sp x y - ellSxy sp x y) - ellK sp x y * ellDex sp x y * (ellSx sp x y * ellSy sp x y)) =
        1 + ellDex sp x y * (-ellXp sp x y * ellSy sp x y - ellYp sp x y * ellSx sp x y -
          (ellSx sp x y * ellSy sp x y - ellSxy sp x y) - ellK sp x y * ellDex sp x y * ellSx sp x y * ellSy sp x y) by ring] at h
  · unfold evalEllJetXY48 at hρ ⊢; dsimp only at hρ ⊢
    unfold ellKOfRho
    have hr2B := Bmem48_sq hρ; have hs2B := Bmem48_sub Bmem48_one hr2B; have hinvS2B := Bmem48_inv hs2B
    have h := Bmem48_mul (Bmem48_sub (Bmem48_sub (Bmem48_mul hρ hs2B) (Bmem48_mul hρ (Bmem48_add (Bmem48_sq hx) (Bmem48_sq hy))))
      (Bmem48_mul (Bmem48_add Bmem48_one hr2B) (Bmem48_mul hx hy))) (Bmem48_sq hinvS2B)
    rwa [inv_pow, ← div_eq_mul_inv, show (1 + ρ ^ 2) * (x * y) = (1 + ρ ^ 2) * x * y by ring] at h

/-- Exact Gaussian density ratio identities used by BOTH plain and `Aff2` Hessian proofs. -/
lemma ellHess_ratio_identities {ρ x y : ℝ} (hρ : |ρ| < 1) :
    gaussPdf2 (-ρ) x y / gaussPdf x ^ 2 =
      (1 / Real.sqrt (1 - ρ ^ 2)) *
        Real.exp ((1 - 2 * ρ ^ 2) * (1 / (2 * (1 - ρ ^ 2))) * x ^ 2 +
          -(1 / (2 * (1 - ρ ^ 2))) * y ^ 2 + -(ρ / (1 - ρ ^ 2)) * (x * y)) ∧
    gaussPdf2 (-ρ) x y / (gaussPdf x * gaussPdf y) =
      (1 / Real.sqrt (1 - ρ ^ 2)) *
        Real.exp (-(ρ ^ 2 * (1 / (2 * (1 - ρ ^ 2)))) * x ^ 2 +
          -(ρ ^ 2 * (1 / (2 * (1 - ρ ^ 2)))) * y ^ 2 + -(ρ / (1 - ρ ^ 2)) * (x * y)) ∧
    gaussPdf2 (-ρ) x y / gaussPdf y ^ 2 =
      (1 / Real.sqrt (1 - ρ ^ 2)) *
        Real.exp (-(1 / (2 * (1 - ρ ^ 2))) * x ^ 2 +
          (1 - 2 * ρ ^ 2) * (1 / (2 * (1 - ρ ^ 2))) * y ^ 2 + -(ρ / (1 - ρ ^ 2)) * (x * y)) := by
  have hs_pos : 0 < 1 - ρ ^ 2 := one_sub_sq_pos hρ
  have hsr_pos : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr hs_pos
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsq2pi : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have hpref_sq : (1 / (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))) / (1 / Real.sqrt (2 * Real.pi)) ^ 2 =
      1 / Real.sqrt (1 - ρ ^ 2) := by rw [div_pow, one_pow, hsq2pi]; field_simp [hpi_pos.ne', hsr_pos.ne']
  have hpref_mul : (1 / (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))) /
      ((1 / Real.sqrt (2 * Real.pi)) * (1 / Real.sqrt (2 * Real.pi))) = 1 / Real.sqrt (1 - ρ ^ 2) := by
    rw [← sq]; exact hpref_sq
  refine ⟨?_, ?_, ?_⟩
  · unfold gaussPdf2 gaussPdf; rw [mul_pow, ← Real.exp_nat_mul, neg_sq, mul_div_mul_comm, hpref_sq, ← Real.exp_sub]
    congr 2; field_simp [hs_pos.ne']; ring
  · unfold gaussPdf2 gaussPdf
    rw [show (1 / Real.sqrt (2 * Real.pi) * Real.exp (-x ^ 2 / 2)) * (1 / Real.sqrt (2 * Real.pi) * Real.exp (-y ^ 2 / 2)) =
        ((1 / Real.sqrt (2 * Real.pi)) * (1 / Real.sqrt (2 * Real.pi))) * Real.exp (-x ^ 2 / 2 + -y ^ 2 / 2) by
      rw [Real.exp_add]; ring]
    rw [neg_sq, mul_div_mul_comm, hpref_mul, ← Real.exp_sub]
    congr 2; field_simp [hs_pos.ne']; ring
  · unfold gaussPdf2 gaussPdf; rw [mul_pow, ← Real.exp_nat_mul, neg_sq, mul_div_mul_comm, hpref_sq, ← Real.exp_sub]
    congr 2; field_simp [hs_pos.ne']; ring

theorem Bmem48_evalEllHess48 {sb : EllSpec48} {sp : EllSpec} (hsp : EllSpecValid sp)
    (hsb : EllSpec48Mem sb sp) {a b : ℝ} (_ha0 : 0 < a) (_ha1 : a < 1) (_hb0 : 0 < b) (_hb1 : b < 1)
    {xB yB : B48} (hx : Bmem48 xB (gaussInv a)) (hy : Bmem48 yB (gaussInv b)) :
    let x := gaussInv a
    let y := gaussInv b
    let ρ := ellRho sp x y
    let H := evalEllHess48 sb xB yB
    Bmem48 H.1 (sp.c_ell * ((gaussPdf2 (-ρ) x y / gaussPdf x ^ 2) * ellAtilde sp x y)) ∧
    Bmem48 H.2.1 (sp.c_ell * ((gaussPdf2 (-ρ) x y / (gaussPdf x * gaussPdf y)) * ellCtilde sp x y)) ∧
    Bmem48 H.2.2 (sp.c_ell * ((gaussPdf2 (-ρ) x y / gaussPdf y ^ 2) * ellBtilde sp x y)) := by
  dsimp only [evalEllHess48]
  set x := gaussInv a; set y := gaussInv b; set ρ := ellRho sp x y
  have hρ_lt : |ρ| < 1 := hsp.abs_ellRho_lt_one x y
  have hs_pos : 0 < 1 - ρ ^ 2 := one_sub_sq_pos hρ_lt
  obtain ⟨hrhoB, _, _, hAtB, hBtB, hCtB⟩ := (Bmem48_evalEllJetXY48 hsp hsb xB yB).jet hx hy
  change Bmem48 _ ρ at hrhoB
  have hr2B := Bmem48_sq hrhoB; have hs2B := Bmem48_sub Bmem48_one hr2B
  have hsrB := Bmem48_sqrt hs2B; have hinvS2B := Bmem48_inv hs2B
  have hi2sB := Bmem48_scalePow2 hinvS2B (-1)
  rw [show (1 - ρ ^ 2)⁻¹ * (2 : ℝ) ^ (-1 : ℤ) = 1 / (2 * (1 - ρ ^ 2)) by rw [zpow_neg_one]; field_simp [hs_pos.ne']] at hi2sB
  have h2r2 := Bmem48_scalePow2 hr2B 1
  rw [show ρ ^ 2 * (2 : ℝ) ^ (1 : ℤ) = 2 * ρ ^ 2 by norm_num; ring] at h2r2
  have hk1B := Bmem48_sub Bmem48_one h2r2
  have hneg2RhoI2sB := Bmem48_neg (Bmem48_mul hrhoB hinvS2B)
  rw [← div_eq_mul_inv] at hneg2RhoI2sB
  have hscB := Bmem48_div hsb.c hsrB
  obtain ⟨hrat_aa, hrat_ab, hrat_bb⟩ := ellHess_ratio_identities (x := x) (y := y) hρ_lt
  refine ⟨?_, ?_, ?_⟩
  · rw [hrat_aa]
    have h := Bmem48_mul (Bmem48_mul hscB (Bmem48_exp (Bmem48_quadCentered48 hx hy (Bmem48_mul hk1B hi2sB) (Bmem48_neg hi2sB) hneg2RhoI2sB))) hAtB
    rwa [show sp.c_ell / Real.sqrt (1 - ρ ^ 2) *
        Real.exp ((1 - 2 * ρ ^ 2) * (1 / (2 * (1 - ρ ^ 2))) * x ^ 2 + -(1 / (2 * (1 - ρ ^ 2))) * y ^ 2 + -(ρ / (1 - ρ ^ 2)) * (x * y)) * ellAtilde sp x y =
      sp.c_ell * (1 / Real.sqrt (1 - ρ ^ 2) *
        Real.exp ((1 - 2 * ρ ^ 2) * (1 / (2 * (1 - ρ ^ 2))) * x ^ 2 + -(1 / (2 * (1 - ρ ^ 2))) * y ^ 2 + -(ρ / (1 - ρ ^ 2)) * (x * y)) * ellAtilde sp x y) by ring] at h
  · rw [hrat_ab]
    have h := Bmem48_mul (Bmem48_mul hscB (Bmem48_exp (Bmem48_quadCentered48 hx hy (Bmem48_neg (Bmem48_mul hr2B hi2sB)) (Bmem48_neg (Bmem48_mul hr2B hi2sB)) hneg2RhoI2sB))) hCtB
    rwa [show sp.c_ell / Real.sqrt (1 - ρ ^ 2) *
        Real.exp (-(ρ ^ 2 * (1 / (2 * (1 - ρ ^ 2)))) * x ^ 2 + -(ρ ^ 2 * (1 / (2 * (1 - ρ ^ 2)))) * y ^ 2 + -(ρ / (1 - ρ ^ 2)) * (x * y)) * ellCtilde sp x y =
      sp.c_ell * (1 / Real.sqrt (1 - ρ ^ 2) *
        Real.exp (-(ρ ^ 2 * (1 / (2 * (1 - ρ ^ 2)))) * x ^ 2 + -(ρ ^ 2 * (1 / (2 * (1 - ρ ^ 2)))) * y ^ 2 + -(ρ / (1 - ρ ^ 2)) * (x * y)) * ellCtilde sp x y) by ring] at h
  · rw [hrat_bb]
    have h := Bmem48_mul (Bmem48_mul hscB (Bmem48_exp (Bmem48_quadCentered48 hx hy (Bmem48_neg hi2sB) (Bmem48_mul hk1B hi2sB) hneg2RhoI2sB))) hBtB
    rwa [show sp.c_ell / Real.sqrt (1 - ρ ^ 2) *
        Real.exp (-(1 / (2 * (1 - ρ ^ 2))) * x ^ 2 + (1 - 2 * ρ ^ 2) * (1 / (2 * (1 - ρ ^ 2))) * y ^ 2 + -(ρ / (1 - ρ ^ 2)) * (x * y)) * ellBtilde sp x y =
      sp.c_ell * (1 / Real.sqrt (1 - ρ ^ 2) *
        Real.exp (-(1 / (2 * (1 - ρ ^ 2))) * x ^ 2 + (1 - 2 * ρ ^ 2) * (1 / (2 * (1 - ρ ^ 2))) * y ^ 2 + -(ρ / (1 - ρ ^ 2)) * (x * y)) * ellBtilde sp x y) by ring] at h

/-- Complete 2D affine soundness of `evalEllJetAff2_48` across all 13 output fields! -/
theorem Aff2_evalEllJetAff2_48 {sb : EllSpec48} {sp : EllSpec} (hsb : EllSpec48Mem sb sp)
    {x0B y0B rxB ryB : B48} {x0 y0 rx ry : ℝ}
    (hx0 : Bmem48 x0B x0) (hy0 : Bmem48 y0B y0)
    (hrx : Bmem48 rxB rx) (hry : Bmem48 ryB ry) (hrx0 : 0 ≤ rx) (hry0 : 0 ≤ ry) :
    let j := evalEllJetAff2_48 sb x0B y0B rxB ryB
    Aff2Mem rx ry x0 y0 j.rho (ellRho sp) ∧
    Aff2Mem rx ry x0 y0 j.rxA (fun x y => -(ellDex sp x y * ellSx sp x y)) ∧
    Aff2Mem rx ry x0 y0 j.ryA (fun x y => -(ellDex sp x y * ellSy sp x y)) ∧
    Aff2Mem rx ry x0 y0 j.At (ellAtilde sp) ∧
    Aff2Mem rx ry x0 y0 j.Bt (ellBtilde sp) ∧
    Aff2Mem rx ry x0 y0 j.Ct (ellCtilde sp) ∧
    Aff2Mem rx ry x0 y0 j.K (ellK sp) ∧
    Aff2Mem rx ry x0 y0 j.r2 (fun x y => (ellRho sp x y) ^ 2) ∧
    Aff2Mem rx ry x0 y0 j.invS2 (fun x y => (1 - (ellRho sp x y) ^ 2)⁻¹) ∧
    Aff2Mem rx ry x0 y0 j.sr (fun x y => Real.sqrt (1 - (ellRho sp x y) ^ 2)) ∧
    Aff2Mem rx ry x0 y0 j.x2 (fun x _ => x ^ 2) ∧
    Aff2Mem rx ry x0 y0 j.y2 (fun _ y => y ^ 2) ∧
    Aff2Mem rx ry x0 y0 j.xy (fun x y => x * y) := by
  dsimp only [evalEllJetAff2_48]
  have hxA := Aff2_varX_sound (rx := rx) (ry := ry) hx0 y0
  have hyA := Aff2_varY_sound (rx := rx) (ry := ry) hy0 x0
  have huA := Aff2_add_sound hxA hyA
  have hvA := Aff2_sub_sound hxA hyA
  have hR2A := Aff2_addConst_sound (Aff2_add_sound
    (Aff2_scale_sound hsb.au (Aff2_sq_sound hrx hry hrx0 hry0 huA))
    (Aff2_scale_sound hsb.av (Aff2_sq_sound hrx hry hrx0 hry0 hvA))) hsb.d2
  have hRA := Aff2_sqrt_sound hrx hry hrx0 hry0 hR2A
  change Aff2Mem rx ry x0 y0 _ (ellR sp) at hRA
  have hinvRA := Aff2_inv_sound hrx hry hrx0 hry0 hRA
  have hinvR3A := Aff2_mul_sound hrx hry hrx0 hry0 (Aff2_sq_sound hrx hry hrx0 hry0 hinvRA) hinvRA
  rw [show (fun x y => ((ellR sp x y)⁻¹) ^ 2 * (ellR sp x y)⁻¹) = fun x y => ((ellR sp x y) ^ 3)⁻¹ by
    funext x y; rw [inv_pow]; ring] at hinvR3A
  have hdexA := Aff2_scale_sound hsb.delta (Aff2_exp_sound hrx hry hrx0 hry0
    (Aff2_neg_sound (Aff2_addConst_sound hRA (Bmem48_neg hsb.d))))
  rw [show (fun x y => (sp.r_ell1 - sp.r_ell0) * Real.exp (-(ellR sp x y + -sp.d_ell))) = ellDex sp by
    funext x y; unfold ellDex ellDelta ellS; rw [show -(ellR sp x y + -sp.d_ell) = -(ellR sp x y - sp.d_ell) by ring]] at hdexA
  have hrhoA := Aff2_addConst_sound hdexA hsb.r0
  rw [show (fun x y => ellDex sp x y + sp.r_ell0) = ellRho sp by
    funext x y; unfold ellRho ellDex ellDelta ellS ellR; ring] at hrhoA
  have hr2A := Aff2_sq_sound hrx hry hrx0 hry0 hrhoA
  have hs2A := Aff2_addConst_sound (Aff2_neg_sound hr2A) Bmem48_one
  rw [show (fun x y => -(ellRho sp x y) ^ 2 + 1) = fun x y => 1 - (ellRho sp x y) ^ 2 by
    funext x y; ring] at hs2A
  have hinvS2A := Aff2_inv_sound hrx hry hrx0 hry0 hs2A
  have hsrA := Aff2_sqrt_sound hrx hry hrx0 hry0 hs2A
  have hsxA := Aff2_mul_sound hrx hry hrx0 hry0 (Aff2_add_sound (Aff2_scale_sound hsb.au huA) (Aff2_scale_sound hsb.av hvA)) hinvRA
  rw [show (fun x y => (sp.a_u * (x + y) + sp.a_v * (x - y)) * (ellR sp x y)⁻¹) = ellSx sp by
    funext x y; unfold ellSx; rw [← div_eq_mul_inv]] at hsxA
  have hsyA := Aff2_mul_sound hrx hry hrx0 hry0 (Aff2_sub_sound (Aff2_scale_sound hsb.au huA) (Aff2_scale_sound hsb.av hvA)) hinvRA
  rw [show (fun x y => (sp.a_u * (x + y) - sp.a_v * (x - y)) * (ellR sp x y)⁻¹) = ellSy sp by
    funext x y; unfold ellSy; rw [← div_eq_mul_inv]] at hsyA
  have hauav4B : Bmem48 (B48.scalePow2 sb.auav 2) (4 * sp.a_u * sp.a_v) := by
    have h := Bmem48_scalePow2 hsb.auav 2
    rwa [show sp.a_u * sp.a_v * (2 : ℝ) ^ (2 : ℤ) = 4 * sp.a_u * sp.a_v by norm_num; ring] at h
  have hx2A := Aff2_sq_sound hrx hry hrx0 hry0 hxA
  have hy2A := Aff2_sq_sound hrx hry hrx0 hry0 hyA
  have hxyA := Aff2_mul_sound hrx hry hrx0 hry0 hxA hyA
  have hsxxA := Aff2_mul_sound hrx hry hrx0 hry0 (Aff2_addConst_sound (Aff2_scale_sound hauav4B hy2A) hsb.apd2) hinvR3A
  rw [show (fun x y => (4 * sp.a_u * sp.a_v * y ^ 2 + (sp.a_u + sp.a_v) * sp.d_ell ^ 2) * ((ellR sp x y) ^ 3)⁻¹) = ellSxx sp by
    funext x y; unfold ellSxx; rw [← div_eq_mul_inv]] at hsxxA
  have hsyyA := Aff2_mul_sound hrx hry hrx0 hry0 (Aff2_addConst_sound (Aff2_scale_sound hauav4B hx2A) hsb.apd2) hinvR3A
  rw [show (fun x y => (4 * sp.a_u * sp.a_v * x ^ 2 + (sp.a_u + sp.a_v) * sp.d_ell ^ 2) * ((ellR sp x y) ^ 3)⁻¹) = ellSyy sp by
    funext x y; unfold ellSyy; rw [← div_eq_mul_inv]] at hsyyA
  have hsxyA := Aff2_mul_sound hrx hry hrx0 hry0 (Aff2_addConst_sound (Aff2_neg_sound (Aff2_scale_sound hauav4B hxyA)) hsb.amd2) hinvR3A
  rw [show (fun x y => (-(4 * sp.a_u * sp.a_v * (x * y)) + (sp.a_u - sp.a_v) * sp.d_ell ^ 2) * ((ellR sp x y) ^ 3)⁻¹) = ellSxy sp by
    funext x y; unfold ellSxy; rw [← div_eq_mul_inv]; congr 1; ring] at hsxyA
  have hKA := Aff2_mul_sound hrx hry hrx0 hry0
    (Aff2_sub_sound (Aff2_sub_sound (Aff2_mul_sound hrx hry hrx0 hry0 hrhoA hs2A)
      (Aff2_mul_sound hrx hry hrx0 hry0 hrhoA (Aff2_add_sound hx2A hy2A)))
      (Aff2_mul_sound hrx hry hrx0 hry0 (Aff2_addConst_sound hr2A Bmem48_one) hxyA))
    (Aff2_sq_sound hrx hry hrx0 hry0 hinvS2A)
  rw [show (fun x y => (ellRho sp x y * (1 - ellRho sp x y ^ 2) - ellRho sp x y * (x ^ 2 + y ^ 2) -
      (ellRho sp x y ^ 2 + 1) * (x * y)) * ((1 - ellRho sp x y ^ 2)⁻¹) ^ 2) = ellK sp by
    funext x y; unfold ellK; rw [inv_pow, ← div_eq_mul_inv]; congr 1; ring] at hKA
  have hKdexA := Aff2_mul_sound hrx hry hrx0 hry0 hKA hdexA
  have hxpA := Aff2_mul_sound hrx hry hrx0 hry0 (Aff2_add_sound hxA (Aff2_mul_sound hrx hry hrx0 hry0 hrhoA hyA)) hinvS2A
  rw [show (fun x y => (x + ellRho sp x y * y) * (1 - ellRho sp x y ^ 2)⁻¹) = ellXp sp by
    funext x y; unfold ellXp; rw [← div_eq_mul_inv]] at hxpA
  have hypA := Aff2_mul_sound hrx hry hrx0 hry0 (Aff2_add_sound hyA (Aff2_mul_sound hrx hry hrx0 hry0 hrhoA hxA)) hinvS2A
  rw [show (fun x y => (y + ellRho sp x y * x) * (1 - ellRho sp x y ^ 2)⁻¹) = ellYp sp by
    funext x y; unfold ellYp; rw [← div_eq_mul_inv]] at hypA
  have hsx2A := Aff2_sq_sound hrx hry hrx0 hry0 hsxA
  have hsy2A := Aff2_sq_sound hrx hry hrx0 hry0 hsyA
  have hsxsyA := Aff2_mul_sound hrx hry hrx0 hry0 hsxA hsyA
  have hAtA := Aff2_addConst_sound (Aff2_mul_sound hrx hry hrx0 hry0 hdexA
    (Aff2_sub_sound (Aff2_sub_sound (Aff2_sub_sound (Aff2_const_sound Bmem48_one)
      (Aff2_mul_sound hrx hry hrx0 hry0 (Aff2_sub_sound (Aff2_scale_sound Bmem48_two hxpA) hxA) hsxA))
      (Aff2_sub_sound hsx2A hsxxA)) (Aff2_mul_sound hrx hry hrx0 hry0 hKdexA hsx2A))) hsb.r0
  rw [show (fun x y => ellDex sp x y * (1 - (2 * ellXp sp x y - x) * ellSx sp x y -
      (ellSx sp x y ^ 2 - ellSxx sp x y) - ellK sp x y * ellDex sp x y * ellSx sp x y ^ 2) + sp.r_ell0) = ellAtilde sp by
    funext x y; unfold ellAtilde; ring] at hAtA
  have hBtA := Aff2_addConst_sound (Aff2_mul_sound hrx hry hrx0 hry0 hdexA
    (Aff2_sub_sound (Aff2_sub_sound (Aff2_sub_sound (Aff2_const_sound Bmem48_one)
      (Aff2_mul_sound hrx hry hrx0 hry0 (Aff2_sub_sound (Aff2_scale_sound Bmem48_two hypA) hyA) hsyA))
      (Aff2_sub_sound hsy2A hsyyA)) (Aff2_mul_sound hrx hry hrx0 hry0 hKdexA hsy2A))) hsb.r0
  rw [show (fun x y => ellDex sp x y * (1 - (2 * ellYp sp x y - y) * ellSy sp x y -
      (ellSy sp x y ^ 2 - ellSyy sp x y) - ellK sp x y * ellDex sp x y * ellSy sp x y ^ 2) + sp.r_ell0) = ellBtilde sp by
    funext x y; unfold ellBtilde; ring] at hBtA
  have hCtA := Aff2_addConst_sound (Aff2_mul_sound hrx hry hrx0 hry0 hdexA
    (Aff2_sub_sound (Aff2_sub_sound (Aff2_sub_sound
      (Aff2_neg_sound (Aff2_mul_sound hrx hry hrx0 hry0 hxpA hsyA))
      (Aff2_mul_sound hrx hry hrx0 hry0 hypA hsxA))
      (Aff2_sub_sound hsxsyA hsxyA)) (Aff2_mul_sound hrx hry hrx0 hry0 hKdexA hsxsyA))) Bmem48_one
  rw [show (fun x y => ellDex sp x y * (-(ellXp sp x y * ellSy sp x y) - ellYp sp x y * ellSx sp x y -
      (ellSx sp x y * ellSy sp x y - ellSxy sp x y) - ellK sp x y * ellDex sp x y * (ellSx sp x y * ellSy sp x y)) + 1) = ellCtilde sp by
    funext x y; unfold ellCtilde; ring] at hCtA
  exact ⟨hrhoA, Aff2_neg_sound (Aff2_mul_sound hrx hry hrx0 hry0 hdexA hsxA),
    Aff2_neg_sound (Aff2_mul_sound hrx hry hrx0 hry0 hdexA hsyA),
    hAtA, hBtA, hCtA, hKA, hr2A, hinvS2A, hsrA, hx2A, hy2A, hxyA⟩

/-- Complete 2D affine soundness of `evalEllHessAff2_48` for `c * (F_aa, F_ab, F_bb)`! -/
theorem Aff2_evalEllHessAff2_48 {sb : EllSpec48} {sp : EllSpec} (hsp : EllSpecValid sp)
    (hsb : EllSpec48Mem sb sp) {x0B y0B rxB ryB : B48} {x0 y0 rx ry : ℝ}
    (hx0 : Bmem48 x0B x0) (hy0 : Bmem48 y0B y0)
    (hrx : Bmem48 rxB rx) (hry : Bmem48 ryB ry) (hrx0 : 0 ≤ rx) (hry0 : 0 ≤ ry) :
    let H := evalEllHessAff2_48 sb x0B y0B rxB ryB
    Aff2Mem rx ry x0 y0 H.1 (fun x y => sp.c_ell * ((gaussPdf2 (-ellRho sp x y) x y / gaussPdf x ^ 2) * ellAtilde sp x y)) ∧
    Aff2Mem rx ry x0 y0 H.2.1 (fun x y => sp.c_ell * ((gaussPdf2 (-ellRho sp x y) x y / (gaussPdf x * gaussPdf y)) * ellCtilde sp x y)) ∧
    Aff2Mem rx ry x0 y0 H.2.2 (fun x y => sp.c_ell * ((gaussPdf2 (-ellRho sp x y) x y / gaussPdf y ^ 2) * ellBtilde sp x y)) := by
  dsimp only [evalEllHessAff2_48]
  obtain ⟨hrhoA, _, _, hAtA, hBtA, hCtA, _, hr2A, hinvS2A, hsrA, hx2A, hy2A, hxyA⟩ :=
    Aff2_evalEllJetAff2_48 hsb hx0 hy0 hrx hry hrx0 hry0
  generalize evalEllJetAff2_48 sb x0B y0B rxB ryB = j at hrhoA hAtA hBtA hCtA hr2A hinvS2A hsrA hx2A hy2A hxyA ⊢
  have hi2sA := Aff2_scale_sound Bmem48_half hinvS2A
  have hk1A := Aff2_addConst_sound (Aff2_neg_sound (Aff2_scale_sound Bmem48_two hr2A)) Bmem48_one
  have hk1i2sA := Aff2_mul_sound hrx hry hrx0 hry0 hk1A hi2sA
  have hr2i2sA := Aff2_mul_sound hrx hry hrx0 hry0 hr2A hi2sA
  have hxy2rA := Aff2_neg_sound (Aff2_mul_sound hrx hry hrx0 hry0 (Aff2_mul_sound hrx hry hrx0 hry0 hrhoA hinvS2A) hxyA)
  have he_aaA := Aff2_add_sound (Aff2_sub_sound (Aff2_mul_sound hrx hry hrx0 hry0 hk1i2sA hx2A)
    (Aff2_mul_sound hrx hry hrx0 hry0 hi2sA hy2A)) hxy2rA
  have he_bbA := Aff2_add_sound (Aff2_sub_sound (Aff2_mul_sound hrx hry hrx0 hry0 hk1i2sA hy2A)
    (Aff2_mul_sound hrx hry hrx0 hry0 hi2sA hx2A)) hxy2rA
  have he_abA := Aff2_add_sound (Aff2_neg_sound (Aff2_mul_sound hrx hry hrx0 hry0 hr2i2sA (Aff2_add_sound hx2A hy2A))) hxy2rA
  have hscA := Aff2_scale_sound hsb.c (Aff2_inv_sound hrx hry hrx0 hry0 hsrA)
  have h1 := Aff2_mul_sound hrx hry hrx0 hry0 (Aff2_mul_sound hrx hry hrx0 hry0 hscA (Aff2_exp_sound hrx hry hrx0 hry0 he_aaA)) hAtA
  have h2 := Aff2_mul_sound hrx hry hrx0 hry0 (Aff2_mul_sound hrx hry hrx0 hry0 hscA (Aff2_exp_sound hrx hry hrx0 hry0 he_abA)) hCtA
  have h3 := Aff2_mul_sound hrx hry hrx0 hry0 (Aff2_mul_sound hrx hry hrx0 hry0 hscA (Aff2_exp_sound hrx hry hrx0 hry0 he_bbA)) hBtA
  have heq1 : (fun x y => sp.c_ell * (Real.sqrt (1 - ellRho sp x y ^ 2))⁻¹ *
      Real.exp (((-(2 * ellRho sp x y ^ 2) + 1) * (1 / 2 * (1 - ellRho sp x y ^ 2)⁻¹) * x ^ 2 -
        1 / 2 * (1 - ellRho sp x y ^ 2)⁻¹ * y ^ 2) + -(ellRho sp x y * (1 - ellRho sp x y ^ 2)⁻¹ * (x * y))) * ellAtilde sp x y) =
      fun x y => sp.c_ell * ((gaussPdf2 (-ellRho sp x y) x y / gaussPdf x ^ 2) * ellAtilde sp x y) := by
    funext x y
    have hrat := (ellHess_ratio_identities (x := x) (y := y) (hsp.abs_ellRho_lt_one x y)).1
    have hs : 1 - ellRho sp x y ^ 2 ≠ 0 := (one_sub_sq_pos (hsp.abs_ellRho_lt_one x y)).ne'
    have hsr : Real.sqrt (1 - ellRho sp x y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (one_sub_sq_pos (hsp.abs_ellRho_lt_one x y))).ne'
    have hexp : ((-(2 * ellRho sp x y ^ 2) + 1) * (1 / 2 * (1 - ellRho sp x y ^ 2)⁻¹) * x ^ 2 -
        1 / 2 * (1 - ellRho sp x y ^ 2)⁻¹ * y ^ 2) + -(ellRho sp x y * (1 - ellRho sp x y ^ 2)⁻¹ * (x * y)) =
        (1 - 2 * ellRho sp x y ^ 2) * (1 / (2 * (1 - ellRho sp x y ^ 2))) * x ^ 2 +
        -(1 / (2 * (1 - ellRho sp x y ^ 2))) * y ^ 2 + -(ellRho sp x y / (1 - ellRho sp x y ^ 2)) * (x * y) := by
      field_simp [hs]; ring
    rw [hrat, hexp]; field_simp [hsr]
  have heq2 : (fun x y => sp.c_ell * (Real.sqrt (1 - ellRho sp x y ^ 2))⁻¹ *
      Real.exp (-(ellRho sp x y ^ 2 * (1 / 2 * (1 - ellRho sp x y ^ 2)⁻¹) * (x ^ 2 + y ^ 2)) +
        -(ellRho sp x y * (1 - ellRho sp x y ^ 2)⁻¹ * (x * y))) * ellCtilde sp x y) =
      fun x y => sp.c_ell * ((gaussPdf2 (-ellRho sp x y) x y / (gaussPdf x * gaussPdf y)) * ellCtilde sp x y) := by
    funext x y
    have hrat := (ellHess_ratio_identities (x := x) (y := y) (hsp.abs_ellRho_lt_one x y)).2.1
    have hs : 1 - ellRho sp x y ^ 2 ≠ 0 := (one_sub_sq_pos (hsp.abs_ellRho_lt_one x y)).ne'
    have hsr : Real.sqrt (1 - ellRho sp x y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (one_sub_sq_pos (hsp.abs_ellRho_lt_one x y))).ne'
    have hexp : -(ellRho sp x y ^ 2 * (1 / 2 * (1 - ellRho sp x y ^ 2)⁻¹) * (x ^ 2 + y ^ 2)) +
        -(ellRho sp x y * (1 - ellRho sp x y ^ 2)⁻¹ * (x * y)) =
        -(ellRho sp x y ^ 2 * (1 / (2 * (1 - ellRho sp x y ^ 2)))) * x ^ 2 +
        -(ellRho sp x y ^ 2 * (1 / (2 * (1 - ellRho sp x y ^ 2)))) * y ^ 2 +
        -(ellRho sp x y / (1 - ellRho sp x y ^ 2)) * (x * y) := by
      field_simp [hs]; ring
    rw [hrat, hexp]; field_simp [hsr]
  have heq3 : (fun x y => sp.c_ell * (Real.sqrt (1 - ellRho sp x y ^ 2))⁻¹ *
      Real.exp (((-(2 * ellRho sp x y ^ 2) + 1) * (1 / 2 * (1 - ellRho sp x y ^ 2)⁻¹) * y ^ 2 -
        1 / 2 * (1 - ellRho sp x y ^ 2)⁻¹ * x ^ 2) + -(ellRho sp x y * (1 - ellRho sp x y ^ 2)⁻¹ * (x * y))) * ellBtilde sp x y) =
      fun x y => sp.c_ell * ((gaussPdf2 (-ellRho sp x y) x y / gaussPdf y ^ 2) * ellBtilde sp x y) := by
    funext x y
    have hrat := (ellHess_ratio_identities (x := x) (y := y) (hsp.abs_ellRho_lt_one x y)).2.2
    have hs : 1 - ellRho sp x y ^ 2 ≠ 0 := (one_sub_sq_pos (hsp.abs_ellRho_lt_one x y)).ne'
    have hsr : Real.sqrt (1 - ellRho sp x y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (one_sub_sq_pos (hsp.abs_ellRho_lt_one x y))).ne'
    have hexp : ((-(2 * ellRho sp x y ^ 2) + 1) * (1 / 2 * (1 - ellRho sp x y ^ 2)⁻¹) * y ^ 2 -
        1 / 2 * (1 - ellRho sp x y ^ 2)⁻¹ * x ^ 2) + -(ellRho sp x y * (1 - ellRho sp x y ^ 2)⁻¹ * (x * y)) =
        -(1 / (2 * (1 - ellRho sp x y ^ 2))) * x ^ 2 +
        (1 - 2 * ellRho sp x y ^ 2) * (1 / (2 * (1 - ellRho sp x y ^ 2))) * y ^ 2 +
        -(ellRho sp x y / (1 - ellRho sp x y ^ 2)) * (x * y) := by
      field_simp [hs]; ring
    rw [hrat, hexp]; field_simp [hsr]
  have hcast : ∀ {a : B48.Aff2} {f g : ℝ → ℝ → ℝ}, f = g → Aff2Mem rx ry x0 y0 a f → Aff2Mem rx ry x0 y0 a g :=
    fun hfg h => hfg ▸ h
  exact ⟨hcast heq1 h1, hcast heq2 h2, hcast heq3 h3⟩

/-! ## 3. Soundness of Rule 2 (`checkSBFast48`, `checkSBMono48`, `checkSBMVT48`) -/

theorem checkSBFast48_sound {sb : EllSpec48} {sp : EllSpec} (hsp : EllSpecValid sp)
    (hsb : EllSpec48Mem sb sp) {ah bh : QPair} (hah_d : 0 < ah.2) (hbh_d : 0 < bh.2)
    (hchk : checkSBFast48 sb ah bh = true)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hah : a ≤ qToReal ah) (hbh : b ≤ qToReal bh) :
    ellPhiHat sp a b - sp.eps ≤ gaussLambda (-sp.r_sb) a b := by
  unfold checkSBFast48 at hchk
  have hm0 : Bmem48 (qToB48 (qM0 ah bh)) (max 0 (qToReal ah + qToReal bh - 1)) := by
    rw [← qM0_toReal hah_d hbh_d]; exact Bmem48_qToB48 (qM0 ah bh)
  have hval := nonpos48_sound hchk (Bmem48_sub (Bmem48_add (Bmem48_mul hsb.c (Bmem48_qToB48 ah))
    (Bmem48_mul hsb.c0 hm0)) hsb.eps)
  have hF : ellF sp a b ≤ a := (ellF_bounds hsp ha hb).2.2.1
  have hM : max (0 : ℝ) (a + b - 1) ≤ max 0 (qToReal ah + qToReal bh - 1) := max_le_max_left 0 (by linarith)
  have hrsb : |-sp.r_sb| < 1 := by
    rw [abs_neg, abs_of_pos (lt_trans (lt_trans hsp.r0_pos hsp.r0_lt_r1) hsp.r1_lt_rsb)]; exact hsp.rsb_lt_one
  have hL : 0 ≤ gaussLambda (-sp.r_sb) a b := (gaussLambda_mem_Icc hrsb ha hb).1
  unfold ellPhiHat; nlinarith [hsp.c_pos, hsp.c_lt_one]

theorem checkSBMono48_sound {ctx : EllCtx48} {sp : EllSpec} {signKNeg : Bool}
    (hc : EllCtx48Valid ctx sp signKNeg)
    {al ah bl bh : QPair} (_hdal : 0 < al.2) (hdah : 0 < ah.2) (_hdbl : 0 < bl.2) (hdbh : 0 < bh.2)
    (hal0 : 0 ≤ qToReal al) (hah1 : qToReal ah ≤ 1)
    (hbl0 : 0 ≤ qToReal bl) (hbh1 : qToReal bh ≤ 1)
    {iah ibh ial ibl : Nat} {thAhBh : B48} {nEx : Nat}
    (hchk : checkSBMono48 ctx al ah bl bh iah ibh ial ibl thAhBh nEx = true)
    {a b : ℝ} (ha : a ∈ Icc (qToReal al) (qToReal ah)) (hb : b ∈ Icc (qToReal bl) (qToReal bh)) :
    ellPhiHat sp a b - sp.eps ≤ gaussLambda (-sp.r_sb) a b := by
  have hal_mem : qToReal al ∈ Icc (0 : ℝ) 1 := ⟨hal0, le_trans (le_trans ha.1 ha.2) hah1⟩
  have hah_mem : qToReal ah ∈ Icc (0 : ℝ) 1 := ⟨le_trans hal0 (le_trans ha.1 ha.2), hah1⟩
  have hbl_mem : qToReal bl ∈ Icc (0 : ℝ) 1 := ⟨hbl0, le_trans (le_trans hb.1 hb.2) hbh1⟩
  have hbh_mem : qToReal bh ∈ Icc (0 : ℝ) 1 := ⟨le_trans hbl0 (le_trans hb.1 hb.2), hbh1⟩
  have ha01 : a ∈ Icc (0 : ℝ) 1 := ⟨le_trans hal0 ha.1, le_trans ha.2 hah1⟩
  have hb01 : b ∈ Icc (0 : ℝ) 1 := ⟨le_trans hbl0 hb.1, le_trans hb.2 hbh1⟩
  have hF_mono : ellF sp a b ≤ ellF sp (qToReal ah) (qToReal bh) := by
    have hlip := coordOneLipschitzOn01_ellF hc.hsp hc.hhess
    linarith [(hlip.1 a (qToReal ah) b ha01 hah_mem ha.2 hb01).1,
      (hlip.2 (qToReal ah) b (qToReal bh) hah_mem hb01 hbh_mem hb.2).1]
  have hM_mono : max (0 : ℝ) (a + b - 1) ≤ max 0 (qToReal ah + qToReal bh - 1) := max_le_max_left 0 (by linarith [ha.2, hb.2])
  have hrsb_0 : 0 < sp.r_sb := lt_trans (lt_trans hc.hsp.r0_pos hc.hsp.r0_lt_r1) hc.hsp.r1_lt_rsb
  have hrsb : |-sp.r_sb| < 1 := by rw [abs_neg, abs_of_pos hrsb_0]; exact hc.hsp.rsb_lt_one
  have hL_nn : 0 ≤ gaussLambda (-sp.r_sb) a b := (gaussLambda_mem_Icc hrsb ha01 hb01).1
  have hL_mono : gaussLambda (-sp.r_sb) (qToReal al) (qToReal bl) ≤ gaussLambda (-sp.r_sb) a b := by
    have hlip := coordOneLipschitzOn01_gaussLambda hrsb
    linarith [(hlip.1 (qToReal al) a (qToReal bl) hal_mem ha01 ha.1 hbl_mem).1,
      (hlip.2 a (qToReal bl) b ha01 hbl_mem hb01 hb.1).1]
  have hphi_mono : ellPhiHat sp a b - sp.eps ≤ ellPhiHat sp (qToReal ah) (qToReal bh) - sp.eps := by
    unfold ellPhiHat; nlinarith [hc.hsp.c_pos, hc.hsp.c_lt_one]
  have hfHi : Bmem48 (evalEllFQ48 ctx.sb ctx.tblR0 ctx.ppfTbl ah bh iah ibh thAhBh nEx)
      (ellF sp (qToReal ah) (qToReal bh)) := by
    obtain ⟨th0B, nR0, htblR0, hth0⟩ := hc.htblR0; rw [htblR0]
    exact Bmem48_evalEllFQ48 hc.hsp hc.hsb nR0 hth0 hc.hppf hah_mem hbh_mem iah ibh thAhBh nEx
  have hm0Hi : Bmem48 (qToB48 (qM0 ah bh)) (max 0 (qToReal ah + qToReal bh - 1)) := by
    rw [← qM0_toReal hdah hdbh]; exact Bmem48_qToB48 (qM0 ah bh)
  have hphiHi : Bmem48 (B48.sub (B48.add (B48.mul ctx.sb.c (evalEllFQ48 ctx.sb ctx.tblR0 ctx.ppfTbl ah bh iah ibh thAhBh nEx))
      (B48.mul ctx.sb.c0 (qToB48 (qM0 ah bh)))) ctx.sb.eps)
      (ellPhiHat sp (qToReal ah) (qToReal bh) - sp.eps) :=
    Bmem48_sub (Bmem48_add (Bmem48_mul hc.hsb.c hfHi) (Bmem48_mul hc.hsb.c0 hm0Hi)) hc.hsb.eps
  unfold checkSBMono48 at hchk; dsimp only at hchk
  split_ifs at hchk with hnp
  · linarith [nonpos48_sound hnp hphiHi]
  · have hlsbLo : Bmem48 (evalLsbQ48 ctx.tblSb ctx.ppfTbl al bl ial ibl)
        (gaussLambda (-sp.r_sb) (qToReal al) (qToReal bl)) := by
      obtain ⟨thSbB, nSb, htblSb, hthSb⟩ := hc.htblSb; rw [htblSb]
      exact Bmem48_evalLsbQ48 nSb hrsb_0.le hc.hsp.rsb_lt_one hthSb hc.hppf hal_mem hbl_mem ial ibl
    have hle := B48.le_sound hchk hphiHi (Bmem48_max Bmem48_zero hlsbLo)
    linarith [max_le hL_nn hL_mono]

theorem checkSBMVT48_sound {ctx : EllCtx48} {sp : EllSpec} {signKNeg : Bool}
    (hc : EllCtx48Valid ctx sp signKNeg)
    {al ah bl bh : QPair} (hdal : 0 < al.2) (hdah : 0 < ah.2) (hdbl : 0 < bl.2) (hdbh : 0 < bh.2)
    (hal0 : 0 ≤ qToReal al) (hah1 : qToReal ah ≤ 1)
    (hbl0 : 0 ≤ qToReal bl) (hbh1 : qToReal bh ≤ 1)
    {ial iah ibl ibh iam ibm : Nat} {thAmBm : B48} {nEx : Nat}
    (hchk : checkSBMVT48 ctx al ah bl bh ial iah ibl ibh iam ibm thAmBm nEx = true)
    {a b : ℝ} (ha : a ∈ Icc (qToReal al) (qToReal ah)) (hb : b ∈ Icc (qToReal bl) (qToReal bh)) :
    ellPhiHat sp a b - sp.eps ≤ gaussLambda (-sp.r_sb) a b := by
  have hrsb_0 : 0 < sp.r_sb := lt_trans (lt_trans hc.hsp.r0_pos hc.hsp.r0_lt_r1) hc.hsp.r1_lt_rsb
  have hrsb : |-sp.r_sb| < 1 := by rw [abs_neg, abs_of_pos hrsb_0]; exact hc.hsp.rsb_lt_one
  have ha01 : a ∈ Icc (0 : ℝ) 1 := ⟨le_trans hal0 ha.1, le_trans ha.2 hah1⟩
  have hb01 : b ∈ Icc (0 : ℝ) 1 := ⟨le_trans hbl0 hb.1, le_trans hb.2 hbh1⟩
  set am := qMid al ah; set bm := qMid bl bh
  have hdam := qMid_den_pos hdal hdah; have hdbm := qMid_den_pos hdbl hdbh
  have ham_r := qMid_toReal hdal hdah; have hbm_r := qMid_toReal hdbl hdbh
  have ham_box : qToReal am ∈ Icc (qToReal al) (qToReal ah) := ⟨by linarith [ha.1, ha.2], by linarith [ha.1, ha.2]⟩
  have hbm_box : qToReal bm ∈ Icc (qToReal bl) (qToReal bh) := ⟨by linarith [hb.1, hb.2], by linarith [hb.1, hb.2]⟩
  have ham01 : qToReal am ∈ Icc (0 : ℝ) 1 := ⟨le_trans hal0 ham_box.1, le_trans ham_box.2 hah1⟩
  have hbm01 : qToReal bm ∈ Icc (0 : ℝ) 1 := ⟨le_trans hbl0 hbm_box.1, le_trans hbm_box.2 hbh1⟩
  obtain ⟨hcontF, hderivF⟩ := mvt_cEllF_box48 hc.hsp hc.hhess hc.hsb hc.hppf ial iah ibl ibh
    hdal hdah hdbl hdbh ham01 ha01 hbm01 hb01 ham_box ha hbm_box hb
  obtain ⟨hcontL, hderivL⟩ := mvt_gaussLambda_box48 hrsb_0 hc.hsp.rsb_lt_one hc.hsb.rsb hc.hssb
    hc.hppf ial iah ibl ibh hdal hdah hdbl hdbh ham01 ha01 hbm01 hb01 ham_box ha hbm_box hb
  set u := fun t : ℝ => qToReal am + t * (a - qToReal am)
  set v := fun t : ℝ => qToReal bm + t * (b - qToReal bm)
  let S : ℝ → ℝ := fun t => sp.c_ell * ellF sp (u t) (v t) - gaussLambda (-sp.r_sb) (u t) (v t)
  have hS_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ d : ℝ, HasDerivAt S d t ∧
      ∃ gaF gbF gaL gbL,
        Bmem48 (evalCGradBoxQ48 ctx.sb ctx.ppfTbl al ah bl bh ial iah ibl ibh).1 gaF ∧
        Bmem48 (evalCGradBoxQ48 ctx.sb ctx.ppfTbl al ah bl bh ial iah ibl ibh).2 gbF ∧
        Bmem48 (evalLsbGradBoxQ48 ctx.sb.rsb ctx.ssb ctx.ppfTbl al ah bl bh ial iah ibl ibh).1 gaL ∧
        Bmem48 (evalLsbGradBoxQ48 ctx.sb.rsb ctx.ssb ctx.ppfTbl al ah bl bh ial iah ibl ibh).2 gbL ∧
        d = (gaF - gaL) * (a - qToReal am) + (gbF - gbL) * (b - qToReal bm) := fun t ht => by
    obtain ⟨gaF, gbF, hgaF, hgbF, hdF⟩ := hderivF t ht
    obtain ⟨gaL, gbL, hgaL, hgbL, hdL⟩ := hderivL t ht
    exact ⟨_, (hdF.sub hdL).congr_deriv (by ring), gaF, gbF, gaL, gbL, hgaF, hgbF, hgaL, hgbL, rfl⟩
  obtain ⟨t₀, ht₀, hmv⟩ := exists_deriv_eq_slope S zero_lt_one (hcontF.sub hcontL)
    (fun t ht => by obtain ⟨d, hd, _⟩ := hS_deriv t ht; exact hd.differentiableAt.differentiableWithinAt)
  obtain ⟨d, hd, gaF, gbF, gaL, gbL, hgaF, hgbF, hgaL, hgbL, hdeq⟩ := hS_deriv t₀ ht₀
  rw [hd.deriv, sub_zero, div_one] at hmv
  have hSmvt : S 1 - S 0 = (gaF - gaL) * (a - qToReal am) + (gbF - gbL) * (b - qToReal bm) := by linarith
  unfold checkSBMVT48 at hchk; dsimp only at hchk
  set dm0 :=
    if qLe (qAdd ah bh) (1, 1) then B48.zero
    else if qLe (1, 1) (qAdd al bl) then B48.one
    else B48.unitPos
  have hθ_ex : ∃ θ : ℝ, Bmem48 dm0 θ ∧
      max (0 : ℝ) (a + b - 1) - max 0 (qToReal am + qToReal bm - 1) =
        θ * ((a - qToReal am) + (b - qToReal bm)) := by
    dsimp [dm0]
    split_ifs with hle1 hge1
    · have h1 : qToReal ah + qToReal bh ≤ 1 := by
        have := qPairLe_sound hle1; rw [qAdd_toReal hdah hdbh] at this; unfold qToReal at this; norm_num at this; exact this
      refine ⟨0, Bmem48_zero, ?_⟩
      rw [max_eq_left (by linarith [ha.2, hb.2]), max_eq_left (by linarith [ham_box.2, hbm_box.2])]; ring
    · have h1 : 1 ≤ qToReal al + qToReal bl := by
        have := qPairLe_sound hge1; rw [qAdd_toReal hdal hdbl] at this; unfold qToReal at this; norm_num at this; exact this
      refine ⟨1, Bmem48_one, ?_⟩
      rw [max_eq_right (by linarith [ha.1, hb.1]), max_eq_right (by linarith [ham_box.1, hbm_box.1])]; ring
    · obtain ⟨θ, hθ, heq⟩ := exists_slope_max_zero (qToReal am + qToReal bm - 1) (a + b - 1)
      exact ⟨θ, Bmem48_unitPos hθ.1 hθ.2, by linarith [show (a + b - 1) - (qToReal am + qToReal bm - 1) =
        (a - qToReal am) + (b - qToReal bm) by ring]⟩
  obtain ⟨θ, hθ_mem, hθ_eq⟩ := hθ_ex
  set daSm := (evalCGradBoxQ48 ctx.sb ctx.ppfTbl al ah bl bh ial iah ibl ibh).1
  set dbSm := (evalCGradBoxQ48 ctx.sb ctx.ppfTbl al ah bl bh ial iah ibl ibh).2
  set daSb := (evalLsbGradBoxQ48 ctx.sb.rsb ctx.ssb ctx.ppfTbl al ah bl bh ial iah ibl ibh).1
  set dbSb := (evalLsbGradBoxQ48 ctx.sb.rsb ctx.ssb ctx.ppfTbl al ah bl bh ial iah ibl ibh).2
  set daDiff := B48.sub (B48.add daSm (B48.mul ctx.sb.c0 dm0)) daSb
  set dbDiff := B48.sub (B48.add dbSm (B48.mul ctx.sb.c0 dm0)) dbSb
  set raB := qToB48 (qHalf (qSub ah al))
  set rbB := qToB48 (qHalf (qSub bh bl))
  set errB := B48.add (B48.mul daDiff.absMax raB) (B48.mul dbDiff.absMax rbB)
  have hval_ok := nonpos48_ok hchk
  rw [B48_sub_ok, Bool.and_eq_true, B48_add_ok, Bool.and_eq_true] at hval_ok
  have herr_ok : errB.ok = true := hval_ok.1.2
  rw [B48_add_ok, Bool.and_eq_true, B48_mul_ok, Bool.and_eq_true, B48_mul_ok, Bool.and_eq_true,
    B48_absMax_ok, B48_absMax_ok] at herr_ok
  have hda_le := B48_abs_le_absMax_mid (Bmem48_sub (Bmem48_add hgaF (Bmem48_mul hc.hsb.c0 hθ_mem)) hgaL) herr_ok.1.1
  have hdb_le := B48_abs_le_absMax_mid (Bmem48_sub (Bmem48_add hgbF (Bmem48_mul hc.hsb.c0 hθ_mem)) hgbL) herr_ok.2.1
  have hra_r : qToReal (qHalf (qSub ah al)) = (qToReal ah - qToReal al) / 2 := by
    rw [qHalf_toReal (qSub_den_pos hdah hdal), qSub_toReal hdah hdal]
  have hrb_r : qToReal (qHalf (qSub bh bl)) = (qToReal bh - qToReal bl) / 2 := by
    rw [qHalf_toReal (qSub_den_pos hdbh hdbl), qSub_toReal hdbh hdbl]
  have herr_mem : Bmem48 errB
      (daDiff.absMax.mid * ((qToReal ah - qToReal al) / 2) +
       dbDiff.absMax.mid * ((qToReal bh - qToReal bl) / 2)) :=
    Bmem48_add (Bmem48_mul (Bmem48_absMax daDiff) (by rw [← hra_r]; exact Bmem48_qToB48 _))
      (Bmem48_mul (Bmem48_absMax dbDiff) (by rw [← hrb_r]; exact Bmem48_qToB48 _))
  have hfM : Bmem48 (evalEllFQ48 ctx.sb ctx.tblR0 ctx.ppfTbl am bm iam ibm thAmBm nEx)
      (ellF sp (qToReal am) (qToReal bm)) := by
    obtain ⟨th0B, nR0, htblR0, hth0⟩ := hc.htblR0; rw [htblR0]
    exact Bmem48_evalEllFQ48 hc.hsp hc.hsb nR0 hth0 hc.hppf ham01 hbm01 iam ibm thAmBm nEx
  have hm0M : Bmem48 (qToB48 (qM0 am bm)) (max 0 (qToReal am + qToReal bm - 1)) := by
    rw [← qM0_toReal hdam hdbm]; exact Bmem48_qToB48 _
  have hlsbM : Bmem48 (B48.max B48.zero (evalLsbQ48 ctx.tblSb ctx.ppfTbl am bm iam ibm))
      (gaussLambda (-sp.r_sb) (qToReal am) (qToReal bm)) := by
    obtain ⟨thSbB, nSb, htblSb, hthSb⟩ := hc.htblSb; rw [htblSb]
    have hnn : 0 ≤ gaussLambda (-sp.r_sb) (qToReal am) (qToReal bm) := (gaussLambda_mem_Icc hrsb ham01 hbm01).1
    have h := Bmem48_max Bmem48_zero (Bmem48_evalLsbQ48 nSb hrsb_0.le hc.hsp.rsb_lt_one hthSb hc.hppf ham01 hbm01 iam ibm)
    rwa [max_eq_right hnn] at h
  have hval := nonpos48_sound hchk (Bmem48_sub (Bmem48_add (Bmem48_sub (Bmem48_add (Bmem48_mul hc.hsb.c hfM)
    (Bmem48_mul hc.hsb.c0 hm0M)) hlsbM) herr_mem) hc.hsb.eps)
  have hS1 : S 1 = sp.c_ell * ellF sp a b - gaussLambda (-sp.r_sb) a b := by dsimp [S, u, v]; ring_nf
  have hS0 : S 0 = sp.c_ell * ellF sp (qToReal am) (qToReal bm) - gaussLambda (-sp.r_sb) (qToReal am) (qToReal bm) := by
    dsimp [S, u, v]; simp
  have hda_abs : |a - qToReal am| ≤ (qToReal ah - qToReal al) / 2 := by
    rw [abs_le]; constructor <;> linarith [ha.1, ha.2, ham_r]
  have hdb_abs : |b - qToReal bm| ≤ (qToReal bh - qToReal bl) / 2 := by
    rw [abs_le]; constructor <;> linarith [hb.1, hb.2, hbm_r]
  have hprodA : (gaF + (1 - sp.c_ell) * θ - gaL) * (a - qToReal am) ≤
      daDiff.absMax.mid * ((qToReal ah - qToReal al) / 2) :=
    le_trans (le_abs_self _) (by rw [abs_mul]; exact mul_le_mul hda_le hda_abs (abs_nonneg _) (B48_absMax_mid_nonneg _))
  have hprodB : (gbF + (1 - sp.c_ell) * θ - gbL) * (b - qToReal bm) ≤
      dbDiff.absMax.mid * ((qToReal bh - qToReal bl) / 2) :=
    le_trans (le_abs_self _) (by rw [abs_mul]; exact mul_le_mul hdb_le hdb_abs (abs_nonneg _) (B48_absMax_mid_nonneg _))
  have hθ_mul : (1 - sp.c_ell) * (max (0 : ℝ) (a + b - 1) - max 0 (qToReal am + qToReal bm - 1)) =
      ((1 - sp.c_ell) * θ) * (a - qToReal am) + ((1 - sp.c_ell) * θ) * (b - qToReal bm) := by
    rw [hθ_eq]; ring
  unfold ellPhiHat; linarith only [hval, hS1, hS0, hSmvt, hθ_mul, hprodA, hprodB]

/-! ## 4. Soundness of Rule 3 (`checkConeCSFromJet48`, `Core48`, `Aff2Core48`, `checkLeafConeCS48`) -/

private inductive ConeCS48Unpack (ctx : EllCtx48) (xCone yCone dxHi dyHi : B48) (jb : EllJetXY48) : Prop where
  | mk (rmB drhoB logMHiB pcB qcB pMaxB coshRatioLoB expoB tLoB rhsB : B48)
      (hrm : rmB = evalEllRho48 ctx.sb xCone yCone)
      (hdrho : drhoB = B48.min (B48.add (B48.mul jb.rx.absMax dxHi) (B48.mul jb.ry.absMax dyHi))
        (B48.sub jb.rho.upperBall jb.rho.lowerBall))
      (hlogM : logMHiB = (B48.mul jb.K.absMax drhoB).upperBall)
      (hpc : pcB = B48.neg (B48.mul (B48.mul rmB (B48.add (B48.mul rmB xCone) yCone)) (B48.inv (B48.sub B48.one (B48.sq rmB)))))
      (hqc : qcB = B48.neg (B48.mul (B48.mul rmB (B48.add (B48.mul rmB yCone) xCone)) (B48.inv (B48.sub B48.one (B48.sq rmB)))))
      (hpMax : pMaxB = B48.mul (tanhNonneg48 (B48.mul pcB.absMax dxHi)) (tanhNonneg48 (B48.mul qcB.absMax dyHi)))
      (hcosh : coshRatioLoB = (if B48.nonneg (B48.mul pcB qcB) then B48.one else B48.div (B48.sub B48.one pMaxB) (B48.add B48.one pMaxB)))
      (hexpo : expoB = B48.sub (B48.neg (B48.mul (B48.scalePow2 (B48.mul rmB (B48.mul dxHi dyHi)) 1)
        (B48.inv (B48.sub B48.one (B48.sq rmB))))) (B48.scalePow2 logMHiB 1))
      (htLo : tLoB = B48.mul (B48.div ctx.wSam ctx.wOpp) (B48.mul (B48.exp expoB) coshRatioLoB))
      (hrhs : rhsB = B48.sub jb.Ct.upperBall (B48.mul jb.Ct.lowerBall tLoB.lowerBall))
      (hnn : B48.nonneg dxHi = true ∧ B48.nonneg dyHi = true)
      (hpos1 : B48.pos jb.At = true ∧ B48.pos jb.Bt = true ∧ B48.nonneg jb.Ct = true)
      (hcoshPos : B48.pos coshRatioLoB = true)
      (htLoPos : B48.pos tLoB = true)
      (hfin : nonpos48 rhsB = true ∨
        B48.lt (B48.sq rhsB.upperBall)
          (B48.mul (B48.mul jb.At.lowerBall jb.Bt.lowerBall) (B48.sq (B48.add B48.one tLoB.lowerBall))) = true) :
      ConeCS48Unpack ctx xCone yCone dxHi dyHi jb

private lemma checkConeCSFromJet48_unpack (ctx : EllCtx48) (xCone yCone dxHi dyHi : B48) (jb : EllJetXY48)
    (h : checkConeCSFromJet48 ctx xCone yCone dxHi dyHi jb = true) :
    ConeCS48Unpack ctx xCone yCone dxHi dyHi jb := by
  unfold checkConeCSFromJet48 at h; dsimp only at h
  generalize hrm_eq : evalEllRho48 ctx.sb xCone yCone = rmB at h
  generalize hdrho_eq : B48.min (B48.add (B48.mul jb.rx.absMax dxHi) (B48.mul jb.ry.absMax dyHi))
    (B48.sub jb.rho.upperBall jb.rho.lowerBall) = drhoB at h
  generalize hlogM_eq : (B48.mul jb.K.absMax drhoB).upperBall = logMHiB at h
  generalize hpc_eq : B48.neg (B48.mul (B48.mul rmB (B48.add (B48.mul rmB xCone) yCone)) (B48.inv (B48.sub B48.one (B48.sq rmB)))) = pcB at h
  generalize hqc_eq : B48.neg (B48.mul (B48.mul rmB (B48.add (B48.mul rmB yCone) xCone)) (B48.inv (B48.sub B48.one (B48.sq rmB)))) = qcB at h
  generalize hpMax_eq : B48.mul (tanhNonneg48 (B48.mul pcB.absMax dxHi)) (tanhNonneg48 (B48.mul qcB.absMax dyHi)) = pMaxB at h
  generalize hcosh_eq : (if B48.nonneg (B48.mul pcB qcB) then B48.one else B48.div (B48.sub B48.one pMaxB) (B48.add B48.one pMaxB)) = coshB at h
  generalize hexpo_eq : B48.sub (B48.neg (B48.mul (B48.scalePow2 (B48.mul rmB (B48.mul dxHi dyHi)) 1)
    (B48.inv (B48.sub B48.one (B48.sq rmB))))) (B48.scalePow2 logMHiB 1) = expoB at h
  generalize htLo_eq : B48.mul (B48.div ctx.wSam ctx.wOpp) (B48.mul (B48.exp expoB) coshB) = tLoB at h
  generalize hrhs_eq : B48.sub jb.Ct.upperBall (B48.mul jb.Ct.lowerBall tLoB.lowerBall) = rhsB at h
  cases h1 : (B48.nonneg dxHi && B48.nonneg dyHi)
  · rw [h1] at h; cases h
  · rw [h1] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases h2 : (B48.pos jb.At && B48.pos jb.Bt && B48.nonneg jb.Ct)
    · rw [h2] at h; cases h
    · rw [h2] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases h3 : B48.pos coshB
      · rw [h3] at h; cases h
      · rw [h3] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases h4 : B48.pos tLoB
        · rw [h4] at h; cases h
        · rw [h4] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          simp only [Bool.and_eq_true] at h1 h2
          have hfin : nonpos48 rhsB = true ∨
              B48.lt (B48.sq rhsB.upperBall)
                (B48.mul (B48.mul jb.At.lowerBall jb.Bt.lowerBall) (B48.sq (B48.add B48.one tLoB.lowerBall))) = true := by
            cases h5 : nonpos48 rhsB
            · rw [h5] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; exact Or.inr h
            · exact Or.inl rfl
          exact .mk rmB drhoB logMHiB pcB qcB pMaxB coshB expoB tLoB rhsB
            hrm_eq.symm hdrho_eq.symm hlogM_eq.symm hpc_eq.symm hqc_eq.symm
            hpMax_eq.symm hcosh_eq.symm hexpo_eq.symm htLo_eq.symm hrhs_eq.symm
            h1 ⟨h2.1.1, h2.1.2, h2.2⟩ h3 h4 hfin

private lemma cone48_quad_nonneg
    {h l wO wS β1 β2 β3 β4 pxp pxm pyp pym
     At1 At2 At3 At4 Bt1 Bt2 Bt3 Bt4 Ct1 Ct2 Ct3 Ct4 AtLo BtLo CtLo CtHi tLo rhsUb : ℝ}
    (hh0 : 0 ≤ h) (hl0 : 0 ≤ l) (hwO : 0 < wO) (hwS : 0 < wS)
    (hβ1 : 0 < β1) (hβ2 : 0 < β2) (hβ3 : 0 < β3) (hβ4 : 0 < β4)
    (hpxp : 0 < pxp) (hpxm : 0 < pxm) (hpyp : 0 < pyp) (hpym : 0 < pym)
    (hAtLo : 0 < AtLo) (hBtLo : 0 < BtLo) (hCtLo : 0 ≤ CtLo) (htLo : 0 < tLo)
    (hAt1 : AtLo ≤ At1) (hAt2 : AtLo ≤ At2) (hAt3 : AtLo ≤ At3) (hAt4 : AtLo ≤ At4)
    (hBt1 : BtLo ≤ Bt1) (hBt2 : BtLo ≤ Bt2) (hBt3 : BtLo ≤ Bt3) (hBt4 : BtLo ≤ Bt4)
    (hCt1 : Ct1 ≤ CtHi) (hCt2 : Ct2 ≤ CtHi) (hCt3 : CtLo ≤ Ct3) (hCt4 : CtLo ≤ Ct4)
    (htLo_le : tLo ≤ (wS * (β3 + β4)) / (wO * (β1 + β2)))
    (hbranch : CtHi - CtLo * tLo ≤ 0 ∨
      (CtHi - CtLo * tLo ≤ rhsUb ∧ rhsUb ^ 2 < AtLo * BtLo * (1 + tLo) ^ 2)) :
    let A_t := wO * (β1 * (pym / pxp) * At1 + β2 * (pyp / pxm) * At2) +
               wS * (β3 * (pyp / pxp) * At3 + β4 * (pym / pxm) * At4)
    let C_t := wO * (β1 * (pxp / pym) * Bt1 + β2 * (pxm / pyp) * Bt2) +
               wS * (β3 * (pxp / pyp) * Bt3 + β4 * (pxm / pym) * Bt4)
    let B_t := wO * (β1 * Ct1 + β2 * Ct2) - wS * (β3 * Ct3 + β4 * Ct4)
    0 ≤ A_t * h ^ 2 - 2 * B_t * h * l + C_t * l ^ 2 := by
  dsimp only
  set Wopp := wO * (β1 + β2); set Wsam := wS * (β3 + β4)
  have hWopp_pos : 0 < Wopp := mul_pos hwO (add_pos hβ1 hβ2)
  have hWsam_pos : 0 < Wsam := mul_pos hwS (add_pos hβ3 hβ4)
  set A_t := wO * (β1 * (pym / pxp) * At1 + β2 * (pyp / pxm) * At2) +
             wS * (β3 * (pyp / pxp) * At3 + β4 * (pym / pxm) * At4)
  set C_t := wO * (β1 * (pxp / pym) * Bt1 + β2 * (pxm / pyp) * Bt2) +
             wS * (β3 * (pxp / pyp) * Bt3 + β4 * (pxm / pym) * Bt4)
  set B_t := wO * (β1 * Ct1 + β2 * Ct2) - wS * (β3 * Ct3 + β4 * Ct4)
  have hA_ge : AtLo * (wO * β1 * (pym / pxp) + wO * β2 * (pyp / pxm) +
      wS * β3 * (pyp / pxp) + wS * β4 * (pym / pxm)) ≤ A_t := by
    have p1 := mul_pos hwO (mul_pos hβ1 (div_pos hpym hpxp))
    have p2 := mul_pos hwO (mul_pos hβ2 (div_pos hpyp hpxm))
    have p3 := mul_pos hwS (mul_pos hβ3 (div_pos hpyp hpxp))
    have p4 := mul_pos hwS (mul_pos hβ4 (div_pos hpym hpxm))
    dsimp [A_t]; nlinarith only [p1, p2, p3, p4, hAt1, hAt2, hAt3, hAt4]
  have hC_ge : BtLo * (wO * β1 / (pym / pxp) + wO * β2 / (pyp / pxm) +
      wS * β3 / (pyp / pxp) + wS * β4 / (pym / pxm)) ≤ C_t := by
    have h1 : pxp / pym = 1 / (pym / pxp) := by field_simp [hpxp.ne', hpym.ne']
    have h2 : pxm / pyp = 1 / (pyp / pxm) := by field_simp [hpxm.ne', hpyp.ne']
    have h3 : pxp / pyp = 1 / (pyp / pxp) := by field_simp [hpxp.ne', hpyp.ne']
    have h4 : pxm / pym = 1 / (pym / pxm) := by field_simp [hpxm.ne', hpym.ne']
    dsimp [C_t]; rw [h1, h2, h3, h4]
    have hrew : ∀ (w β a x : ℝ), w * (β * (1 / a) * x) = (w * β / a) * x := fun w β a x => by ring
    simp_rw [mul_add, hrew]
    have p1 := div_pos (mul_pos hwO hβ1) (div_pos hpym hpxp)
    have p2 := div_pos (mul_pos hwO hβ2) (div_pos hpyp hpxm)
    have p3 := div_pos (mul_pos hwS hβ3) (div_pos hpyp hpxp)
    have p4 := div_pos (mul_pos hwS hβ4) (div_pos hpym hpxm)
    nlinarith only [p1, p2, p3, p4, hBt1, hBt2, hBt3, hBt4]
  have hCS := cauchy_schwarz_4 (mul_pos hwO hβ1).le (mul_pos hwO hβ2).le
    (mul_pos hwS hβ3).le (mul_pos hwS hβ4).le
    (div_pos hpym hpxp) (div_pos hpyp hpxm) (div_pos hpyp hpxp) (div_pos hpym hpxm)
  have hWsum : wO * β1 + wO * β2 + wS * β3 + wS * β4 = Wopp + Wsam := by dsimp [Wopp, Wsam]; ring
  rw [hWsum] at hCS
  have hA_pos : 0 < A_t := lt_of_lt_of_le (mul_pos hAtLo (by positivity)) hA_ge
  have hC_pos : 0 < C_t := lt_of_lt_of_le (mul_pos hBtLo (by positivity)) hC_ge
  have hAC_ge : AtLo * BtLo * (Wopp + Wsam) ^ 2 ≤ A_t * C_t := by
    have hmul := mul_le_mul hA_ge hC_ge (by positivity) hA_pos.le
    calc AtLo * BtLo * (Wopp + Wsam) ^ 2
        ≤ AtLo * BtLo * ((wO * β1 * (pym / pxp) + wO * β2 * (pyp / pxm) +
            wS * β3 * (pyp / pxp) + wS * β4 * (pym / pxm)) *
            (wO * β1 / (pym / pxp) + wO * β2 / (pyp / pxm) +
            wS * β3 / (pyp / pxp) + wS * β4 / (pym / pxm))) :=
          mul_le_mul_of_nonneg_left hCS (mul_pos hAtLo hBtLo).le
      _ = _ := by ring
      _ ≤ A_t * C_t := hmul
  have hW_t : Wopp * tLo ≤ Wsam := by rwa [le_div_iff₀ hWopp_pos, mul_comm] at htLo_le
  have hB_le : B_t ≤ Wopp * (CtHi - CtLo * tLo) := by
    have h1 : B_t ≤ CtHi * Wopp - CtLo * Wsam := by
      have p1 := mul_pos hwO hβ1; have p2 := mul_pos hwO hβ2
      have p3 := mul_pos hwS hβ3; have p4 := mul_pos hwS hβ4
      dsimp [B_t, Wopp, Wsam]; nlinarith only [p1, p2, p3, p4, hCt1, hCt2, hCt3, hCt4]
    nlinarith only [h1, hW_t, hCtLo]
  by_cases hB_neg : B_t ≤ 0
  · nlinarith only [hB_neg, hA_pos, hC_pos, sq_nonneg h, sq_nonneg l, mul_nonneg hh0 hl0]
  · push Not at hB_neg
    rcases hbranch with hle0 | ⟨hrhs_ub, hlt⟩
    · nlinarith only [hB_neg, hB_le, hle0, hWopp_pos]
    · have hpos_r : 0 < CtHi - CtLo * tLo := by nlinarith only [hB_neg, hB_le, hWopp_pos]
      have hB2_le : B_t ^ 2 ≤ Wopp ^ 2 * (CtHi - CtLo * tLo) ^ 2 := by nlinarith only [hB_neg, hB_le, hWopp_pos, hpos_r]
      have hsq_le : (CtHi - CtLo * tLo) ^ 2 ≤ rhsUb ^ 2 := by nlinarith only [hpos_r, hrhs_ub]
      have hW_ge : Wopp * (1 + tLo) ≤ Wopp + Wsam := by linarith
      have hB2_lt_AC : B_t ^ 2 < A_t * C_t := by
        have h1 : Wopp ^ 2 * (AtLo * BtLo * (1 + tLo) ^ 2) ≤ AtLo * BtLo * (Wopp + Wsam) ^ 2 := by
          have hsqW : (Wopp * (1 + tLo)) ^ 2 ≤ (Wopp + Wsam) ^ 2 :=
            sq_le_sq.mpr (by rw [abs_of_pos (mul_pos hWopp_pos (by linarith)), abs_of_pos (add_pos hWopp_pos hWsam_pos)]; exact hW_ge)
          have hmul := mul_le_mul_of_nonneg_left hsqW (mul_pos hAtLo hBtLo).le
          linarith [show Wopp ^ 2 * (AtLo * BtLo * (1 + tLo) ^ 2) = AtLo * BtLo * (Wopp * (1 + tLo)) ^ 2 by ring]
        have h2 : Wopp ^ 2 * (CtHi - CtLo * tLo) ^ 2 < Wopp ^ 2 * (AtLo * BtLo * (1 + tLo) ^ 2) :=
          mul_lt_mul_of_pos_left (lt_of_le_of_lt hsq_le hlt) (sq_pos_of_pos hWopp_pos)
        linarith
      have hB_le_sqrt : B_t ≤ Real.sqrt (A_t * C_t) := by
        rw [← Real.sqrt_sq hB_neg.le]; exact Real.sqrt_le_sqrt hB2_lt_AC.le
      have hsq_id : A_t * h ^ 2 - 2 * B_t * h * l + C_t * l ^ 2 =
          (Real.sqrt A_t * h - Real.sqrt C_t * l) ^ 2 + 2 * (Real.sqrt (A_t * C_t) - B_t) * h * l := by
        rw [Real.sqrt_mul hA_pos.le]
        have hA2 := Real.sq_sqrt hA_pos.le; have hC2 := Real.sq_sqrt hC_pos.le
        linear_combination h ^ 2 * (-hA2) + l ^ 2 * (-hC2)
      rw [hsq_id]; nlinarith only [hB_le_sqrt, sq_nonneg (Real.sqrt A_t * h - Real.sqrt C_t * l), mul_nonneg hh0 hl0]

private lemma cone48_deriv2_quad_eq
    {h l wO wS g1 g2 g3 g4 pxp pxm pyp pym
     A1 A2 A3 A4 B1 B2 B3 B4 C1 C2 C3 C4 : ℝ}
    (hpxp : pxp ≠ 0) (hpxm : pxm ≠ 0) (hpyp : pyp ≠ 0) (hpym : pym ≠ 0) :
    let β1 := g1 / (pxp * pym); let β2 := g2 / (pxm * pyp)
    let β3 := g3 / (pxp * pyp); let β4 := g4 / (pxm * pym)
    let A_t := wO * (β1 * (pym / pxp) * A1 + β2 * (pyp / pxm) * A2) +
               wS * (β3 * (pyp / pxp) * A3 + β4 * (pym / pxm) * A4)
    let C_t := wO * (β1 * (pxp / pym) * B1 + β2 * (pxm / pyp) * B2) +
               wS * (β3 * (pxp / pyp) * B3 + β4 * (pxm / pym) * B4)
    let B_t := wO * (β1 * C1 + β2 * C2) - wS * (β3 * C3 + β4 * C4)
    wO * (h * ((g1 / pxp ^ 2 * A1) * h + (g1 / (pxp * pym) * C1) * -l) -
          l * ((g1 / (pxp * pym) * C1) * h + (g1 / pym ^ 2 * B1) * -l) -
          h * ((g2 / pxm ^ 2 * A2) * -h + (g2 / (pxm * pyp) * C2) * l) +
          l * ((g2 / (pxm * pyp) * C2) * -h + (g2 / pyp ^ 2 * B2) * l)) +
    wS * (h * ((g3 / pxp ^ 2 * A3) * h + (g3 / (pxp * pyp) * C3) * l) +
          l * ((g3 / (pxp * pyp) * C3) * h + (g3 / pyp ^ 2 * B3) * l) -
          h * ((g4 / pxm ^ 2 * A4) * -h + (g4 / (pxm * pym) * C4) * -l) -
          l * ((g4 / (pxm * pym) * C4) * -h + (g4 / pym ^ 2 * B4) * -l)) =
    A_t * h ^ 2 - 2 * B_t * h * l + C_t * l ^ 2 := by
  dsimp only; field_simp [hpxp, hpxm, hpyp, hpym]; ring

private lemma cone48_logBeta_corner_bound {sp : EllSpec} (hsp : EllSpecValid sp)
    {xBox yBox dxHi dyHi drhoB logMHiB : B48} {jb : EllJetXY48}
    (hjb : EllJetXY48Mem sp xBox yBox jb)
    {dxHiR dyHiR xc yc dx dy x y : ℝ}
    (hdrho_eq : drhoB = B48.min (B48.add (B48.mul jb.rx.absMax dxHi) (B48.mul jb.ry.absMax dyHi))
      (B48.sub jb.rho.upperBall jb.rho.lowerBall))
    (hlogM_eq : logMHiB = (B48.mul jb.K.absMax drhoB).upperBall)
    (hlogM_raw_ok : (B48.mul jb.K.absMax drhoB).ok = true)
    (hK_ok : jb.K.ok = true) (hrx_ok : jb.rx.ok = true) (hry_ok : jb.ry.ok = true) (hrho_ok : jb.rho.ok = true)
    (hdxHi : Bmem48 dxHi dxHiR) (hdyHi : Bmem48 dyHi dyHiR)
    (hdx_bd : dx ≤ dxHiR) (hdy_bd : dy ≤ dyHiR)
    (hxc_box : Bmem48 xBox xc) (hyc_box : Bmem48 yBox yc)
    (hxb : Bmem48 xBox x) (hyb : Bmem48 yBox y)
    (hxd : |x - xc| ≤ dx) (hyd : |y - yc| ≤ dy) :
    |Real.log (ellBeta x y (ellRho sp x y)) - Real.log (ellBeta x y (ellRho sp xc yc))| ≤ logMHiB.ubOf := by
  set rm := ellRho sp xc yc
  have hrm_lt : |rm| < 1 := hsp.abs_ellRho_lt_one xc yc
  have hrm_jbox : Bmem48 jb.rho rm := (hjb.jet hxc_box hyc_box).1
  set rx_f := fun s : ℝ => xc + s * (x - xc)
  set ry_f := fun s : ℝ => yc + s * (y - yc)
  have hρ_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun τ => ellRho sp (rx_f τ) (ry_f τ))
      (-(ellDex sp (rx_f s) (ry_f s) * ellSx sp (rx_f s) (ry_f s)) * (x - xc) +
       -(ellDex sp (rx_f s) (ry_f s) * ellSy sp (rx_f s) (ry_f s)) * (y - yc)) s := fun s _ =>
    hasDerivAt_ellRho_comp hsp
      (by simpa [rx_f] using ((hasDerivAt_id s).mul_const (x - xc)).const_add xc)
      (by simpa [ry_f] using ((hasDerivAt_id s).mul_const (y - yc)).const_add yc)
  obtain ⟨s₀, hs₀, hmvρ⟩ := exists_hasDerivAt_eq_slope (fun τ => ellRho sp (rx_f τ) (ry_f τ)) _ zero_lt_one
    (fun s hs => (hρ_d s hs).continuousAt.continuousWithinAt) (fun s hs => hρ_d s ⟨hs.1.le, hs.2.le⟩)
  have hx_s0 : Bmem48 xBox (rx_f s₀) := fun hok =>
    (Bin48_iff_Icc xBox _).mpr
      ⟨by dsimp [rx_f]; nlinarith only [((Bin48_iff_Icc xBox _).mp (hxc_box hok)).1, ((Bin48_iff_Icc xBox _).mp (hxb hok)).1, hs₀.1, hs₀.2],
       by dsimp [rx_f]; nlinarith only [((Bin48_iff_Icc xBox _).mp (hxc_box hok)).2, ((Bin48_iff_Icc xBox _).mp (hxb hok)).2, hs₀.1, hs₀.2]⟩
  have hy_s0 : Bmem48 yBox (ry_f s₀) := fun hok =>
    (Bin48_iff_Icc yBox _).mpr
      ⟨by dsimp [ry_f]; nlinarith only [((Bin48_iff_Icc yBox _).mp (hyc_box hok)).1, ((Bin48_iff_Icc yBox _).mp (hyb hok)).1, hs₀.1, hs₀.2],
       by dsimp [ry_f]; nlinarith only [((Bin48_iff_Icc yBox _).mp (hyc_box hok)).2, ((Bin48_iff_Icc yBox _).mp (hyb hok)).2, hs₀.1, hs₀.2]⟩
  have hjet_s0 := hjb.jet hx_s0 hy_s0
  have hdrho_1 : |ellRho sp x y - rm| ≤ jb.rx.absMax.mid * dxHiR + jb.ry.absMax.mid * dyHiR := by
    have heq : ellRho sp x y - rm =
        -(ellDex sp (rx_f s₀) (ry_f s₀) * ellSx sp (rx_f s₀) (ry_f s₀)) * (x - xc) +
        -(ellDex sp (rx_f s₀) (ry_f s₀) * ellSy sp (rx_f s₀) (ry_f s₀)) * (y - yc) := by
      have h1 : rx_f 1 = x := by dsimp [rx_f]; ring
      have h0 : rx_f 0 = xc := by dsimp [rx_f]; ring
      have k1 : ry_f 1 = y := by dsimp [ry_f]; ring
      have k0 : ry_f 0 = yc := by dsimp [ry_f]; ring
      rw [h1, h0, k1, k0, sub_zero, div_one] at hmvρ; exact hmvρ.symm
    rw [heq]
    calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
      _ = |_| * |x - xc| + |_| * |y - yc| := by rw [abs_mul, abs_mul]
      _ ≤ jb.rx.absMax.mid * dxHiR + jb.ry.absMax.mid * dyHiR :=
          add_le_add (mul_le_mul (B48_abs_le_absMax_mid hjet_s0.2.1 hrx_ok) (le_trans hxd hdx_bd) (abs_nonneg _) (B48_absMax_mid_nonneg _))
            (mul_le_mul (B48_abs_le_absMax_mid hjet_s0.2.2.1 hry_ok) (le_trans hyd hdy_bd) (abs_nonneg _) (B48_absMax_mid_nonneg _))
  have hdrho_2 : |ellRho sp x y - rm| ≤ jb.rho.ubOf - jb.rho.lbOf := by
    have h1 := (Bin48_iff_Icc jb.rho _).mp ((hjb.jet hxb hyb).1 hrho_ok)
    have h2 := (Bin48_iff_Icc jb.rho _).mp (hrm_jbox hrho_ok)
    rw [abs_le]; constructor <;> linarith
  have hdrho_min := le_min hdrho_1 hdrho_2
  have hlog_mv : |Real.log (ellBeta x y (ellRho sp x y)) - Real.log (ellBeta x y rm)| ≤
      jb.K.absMax.mid * |ellRho sp x y - rm| := by
    rcases lt_trichotomy rm (ellRho sp x y) with hlt | heq | hgt
    · have hlt1 : ∀ r ∈ Icc rm (ellRho sp x y), |r| < 1 := fun r hr => by
        have h1 := abs_lt.mp hrm_lt; have h2 := abs_lt.mp (hsp.abs_ellRho_lt_one x y)
        exact abs_lt.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
      obtain ⟨r₀, hr₀, hmvr⟩ := exists_hasDerivAt_eq_slope (fun r => Real.log (ellBeta x y r))
        (fun r => ellKOfRho x y r) hlt
        (fun r hr => (hasDerivAt_log_ellBeta (hlt1 r hr) x y).continuousAt.continuousWithinAt)
        (fun r hr => hasDerivAt_log_ellBeta (hlt1 r ⟨hr.1.le, hr.2.le⟩) x y)
      have hr0_mem : Bmem48 jb.rho r₀ := fun hok =>
        (Bin48_iff_Icc jb.rho r₀).mpr
          ⟨le_trans ((Bin48_iff_Icc jb.rho _).mp (hrm_jbox hok)).1 hr₀.1.le,
           le_trans hr₀.2.le ((Bin48_iff_Icc jb.rho _).mp ((hjb.jet hxb hyb).1 hok)).2⟩
      have hK_bd := B48_abs_le_absMax_mid (hjb.K_of_rho hxb hyb hr0_mem) hK_ok
      have heq' : Real.log (ellBeta x y (ellRho sp x y)) - Real.log (ellBeta x y rm) =
          ellKOfRho x y r₀ * (ellRho sp x y - rm) := by
        rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hmvr; linarith
      rw [heq', abs_mul]; exact mul_le_mul_of_nonneg_right hK_bd (abs_nonneg _)
    · rw [← heq, sub_self, sub_self, abs_zero, mul_zero]
    · have hlt1 : ∀ r ∈ Icc (ellRho sp x y) rm, |r| < 1 := fun r hr => by
        have h1 := abs_lt.mp hrm_lt; have h2 := abs_lt.mp (hsp.abs_ellRho_lt_one x y)
        exact abs_lt.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
      obtain ⟨r₀, hr₀, hmvr⟩ := exists_hasDerivAt_eq_slope (fun r => Real.log (ellBeta x y r))
        (fun r => ellKOfRho x y r) hgt
        (fun r hr => (hasDerivAt_log_ellBeta (hlt1 r hr) x y).continuousAt.continuousWithinAt)
        (fun r hr => hasDerivAt_log_ellBeta (hlt1 r ⟨hr.1.le, hr.2.le⟩) x y)
      have hr0_mem : Bmem48 jb.rho r₀ := fun hok =>
        (Bin48_iff_Icc jb.rho r₀).mpr
          ⟨le_trans ((Bin48_iff_Icc jb.rho _).mp ((hjb.jet hxb hyb).1 hok)).1 hr₀.1.le,
           le_trans hr₀.2.le ((Bin48_iff_Icc jb.rho _).mp (hrm_jbox hok)).2⟩
      have hK_bd := B48_abs_le_absMax_mid (hjb.K_of_rho hxb hyb hr0_mem) hK_ok
      have heq' : Real.log (ellBeta x y (ellRho sp x y)) - Real.log (ellBeta x y rm) =
          -(ellKOfRho x y r₀ * (rm - ellRho sp x y)) := by
        rw [eq_div_iff (sub_ne_zero.mpr hgt.ne')] at hmvr; linarith
      rw [heq', abs_neg, abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right hK_bd (abs_nonneg _)
  have hdrho_mem : Bmem48 drhoB
      (min (jb.rx.absMax.mid * dxHiR + jb.ry.absMax.mid * dyHiR) (jb.rho.ubOf - jb.rho.lbOf)) := by
    rw [hdrho_eq]
    exact Bmem48_min (Bmem48_add (Bmem48_mul (Bmem48_absMax _) hdxHi) (Bmem48_mul (Bmem48_absMax _) hdyHi))
      (Bmem48_sub (Bmem48_upperBall _) (Bmem48_lowerBall _))
  have hlogM_le : jb.K.absMax.mid *
      min (jb.rx.absMax.mid * dxHiR + jb.ry.absMax.mid * dyHiR) (jb.rho.ubOf - jb.rho.lbOf) ≤ logMHiB.ubOf := by
    have h1 := B48_le_ubOf_of_Bmem48 (Bmem48_mul (Bmem48_absMax jb.K) hdrho_mem) hlogM_raw_ok
    have h2 : logMHiB.ubOf = (B48.mul jb.K.absMax drhoB).ubOf := by rw [hlogM_eq]; exact B48_ubOf_upperBall _
    linarith
  exact le_trans (le_trans hlog_mv (mul_le_mul_of_nonneg_left hdrho_min (B48_absMax_mid_nonneg _))) hlogM_le

private lemma cone48_tLo_ratio_bound {ctx : EllCtx48} {sp : EllSpec} {signKNeg : Bool}
    (hc : EllCtx48Valid ctx sp signKNeg)
    {xCone yCone dxHi dyHi xBox yBox rmB drhoB logMHiB pcB qcB pMaxB coshRatioLoB expoB tLoB : B48}
    {jb : EllJetXY48} {dxHiR dyHiR xp xm yp ym : ℝ}
    (hrm_eq : rmB = evalEllRho48 ctx.sb xCone yCone)
    (hlogM_eq : logMHiB = (B48.mul jb.K.absMax drhoB).upperBall)
    (hpc_eq : pcB = B48.neg (B48.mul (B48.mul rmB (B48.add (B48.mul rmB xCone) yCone)) (B48.inv (B48.sub B48.one (B48.sq rmB)))))
    (hqc_eq : qcB = B48.neg (B48.mul (B48.mul rmB (B48.add (B48.mul rmB yCone) xCone)) (B48.inv (B48.sub B48.one (B48.sq rmB)))))
    (hpMax_eq : pMaxB = B48.mul (tanhNonneg48 (B48.mul pcB.absMax dxHi)) (tanhNonneg48 (B48.mul qcB.absMax dyHi)))
    (hcosh_eq : coshRatioLoB = (if B48.nonneg (B48.mul pcB qcB) then B48.one else B48.div (B48.sub B48.one pMaxB) (B48.add B48.one pMaxB)))
    (hexpo_eq : expoB = B48.sub (B48.neg (B48.mul (B48.scalePow2 (B48.mul rmB (B48.mul dxHi dyHi)) 1)
      (B48.inv (B48.sub B48.one (B48.sq rmB))))) (B48.scalePow2 logMHiB 1))
    (htLo_eq : tLoB = B48.mul (B48.div ctx.wSam ctx.wOpp) (B48.mul (B48.exp expoB) coshRatioLoB))
    (hcosh_pos_b : B48.pos coshRatioLoB = true) (htLo_ok : tLoB.ok = true)
    (hdxHi : Bmem48 dxHi dxHiR) (hdyHi : Bmem48 dyHi dyHiR)
    (hxm_le_xp : xm ≤ xp) (hym_le_yp : ym ≤ yp)
    (hdx_bd : (xp - xm) / 2 ≤ dxHiR) (hdy_bd : (yp - ym) / 2 ≤ dyHiR)
    (hxc_cone : Bmem48 xCone ((xp + xm) / 2)) (hyc_cone : Bmem48 yCone ((yp + ym) / 2))
    (hxp_box : Bmem48 xBox xp) (hxm_box : Bmem48 xBox xm)
    (hyp_box : Bmem48 yBox yp) (hym_box : Bmem48 yBox ym)
    (hlogM_corner : ∀ x y : ℝ, Bmem48 xBox x → Bmem48 yBox y →
      |x - (xp + xm) / 2| ≤ (xp - xm) / 2 → |y - (yp + ym) / 2| ≤ (yp - ym) / 2 →
      |Real.log (ellBeta x y (ellRho sp x y)) - Real.log (ellBeta x y (ellRho sp ((xp + xm) / 2) ((yp + ym) / 2)))| ≤ logMHiB.ubOf) :
    tLoB.lbOf ≤ (wSamVal sp.r signKNeg * (ellBeta xp yp (ellRho sp xp yp) + ellBeta xm ym (ellRho sp xm ym))) /
      (wOppVal sp.r signKNeg * (ellBeta xp ym (ellRho sp xp ym) + ellBeta xm yp (ellRho sp xm yp))) := by
  set wO := wOppVal sp.r signKNeg; set wS := wSamVal sp.r signKNeg
  have hr1 : sp.r < 1 := lt_trans hc.hsp.r_lt_r0 (lt_trans hc.hsp.r0_lt_r1 hc.hsp.r1_lt_one)
  have hwOpp_pos : 0 < wO := wOppVal_pos hc.hsp.r_pos hr1 signKNeg
  have hwSam_pos : 0 < wS := wSamVal_pos hc.hsp.r_pos hr1 signKNeg
  set xc := (xp + xm) / 2; set yc := (yp + ym) / 2
  set dx := (xp - xm) / 2; set dy := (yp - ym) / 2
  have hdx_nn : 0 ≤ dx := by dsimp [dx]; linarith
  have hdy_nn : 0 ≤ dy := by dsimp [dy]; linarith
  set rm := ellRho sp xc yc
  have hrm_lt : |rm| < 1 := hc.hsp.abs_ellRho_lt_one xc yc
  have hrm_pos : 0 < rm := lt_of_lt_of_le hc.hsp.r0_pos
    (ellRho_mem_Icc hc.hsp.r0_lt_r1.le hc.hsp.au_pos.le hc.hsp.av_pos.le hc.hsp.d_pos.le xc yc).1
  have hsm2_pos : 0 < 1 - rm ^ 2 := one_sub_sq_pos hrm_lt
  have hrmB : Bmem48 rmB rm := by rw [hrm_eq]; exact Bmem48_evalEllRho48 hc.hsb hxc_cone hyc_cone
  set M := logMHiB.ubOf
  have hβ_lo : ∀ x y : ℝ, Bmem48 xBox x → Bmem48 yBox y → |x - xc| ≤ dx → |y - yc| ≤ dy →
      Real.exp (-M) * ellBeta x y rm ≤ ellBeta x y (ellRho sp x y) := fun x y hxb hyb hxd hyd => by
    have h1 := (abs_le.mp (hlogM_corner x y hxb hyb hxd hyd)).1
    have h2 := Real.exp_le_exp.mpr (show Real.log (ellBeta x y rm) - M ≤ Real.log (ellBeta x y (ellRho sp x y)) by linarith)
    rw [Real.exp_log (ellBeta_pos (hc.hsp.abs_ellRho_lt_one x y) x y), sub_eq_add_neg,
      Real.exp_add, Real.exp_log (ellBeta_pos hrm_lt x y)] at h2; linarith
  have hβ_hi : ∀ x y : ℝ, Bmem48 xBox x → Bmem48 yBox y → |x - xc| ≤ dx → |y - yc| ≤ dy →
      ellBeta x y (ellRho sp x y) ≤ Real.exp M * ellBeta x y rm := fun x y hxb hyb hxd hyd => by
    have h1 := (abs_le.mp (hlogM_corner x y hxb hyb hxd hyd)).2
    have h2 := Real.exp_le_exp.mpr (show Real.log (ellBeta x y (ellRho sp x y)) ≤ Real.log (ellBeta x y rm) + M by linarith)
    rw [Real.exp_log (ellBeta_pos (hc.hsp.abs_ellRho_lt_one x y) x y), Real.exp_add,
      Real.exp_log (ellBeta_pos hrm_lt x y)] at h2; linarith
  have hxp_d : |xp - xc| ≤ dx := by rw [show xp - xc = dx by dsimp [xc, dx]; ring, abs_of_nonneg hdx_nn]
  have hxm_d : |xm - xc| ≤ dx := by rw [show xm - xc = -dx by dsimp [xc, dx]; ring, abs_neg, abs_of_nonneg hdx_nn]
  have hyp_d : |yp - yc| ≤ dy := by rw [show yp - yc = dy by dsimp [yc, dy]; ring, abs_of_nonneg hdy_nn]
  have hym_d : |ym - yc| ≤ dy := by rw [show ym - yc = -dy by dsimp [yc, dy]; ring, abs_neg, abs_of_nonneg hdy_nn]
  set pc := -(rm * (rm * xc + yc)) / (1 - rm ^ 2)
  set qc := -(rm * (rm * yc + xc)) / (1 - rm ^ 2)
  have hpcB : Bmem48 pcB pc := by
    rw [hpc_eq]
    have h := Bmem48_neg (Bmem48_mul (Bmem48_mul hrmB (Bmem48_add (Bmem48_mul hrmB hxc_cone) hyc_cone))
      (Bmem48_inv (Bmem48_sub Bmem48_one (Bmem48_sq hrmB))))
    rwa [← div_eq_mul_inv, ← neg_div] at h
  have hqcB : Bmem48 qcB qc := by
    rw [hqc_eq]
    have h := Bmem48_neg (Bmem48_mul (Bmem48_mul hrmB (Bmem48_add (Bmem48_mul hrmB hyc_cone) hxc_cone))
      (Bmem48_inv (Bmem48_sub Bmem48_one (Bmem48_sq hrmB))))
    rwa [← div_eq_mul_inv, ← neg_div] at h
  have hcosh_ex : ∃ cRatR : ℝ, Bmem48 coshRatioLoB cRatR ∧
      cRatR ≤ Real.cosh (pc * dx + qc * dy) / Real.cosh (pc * dx - qc * dy) := by
    rw [hcosh_eq]
    split_ifs with hpcqc
    · refine ⟨1, Bmem48_one, ?_⟩
      rw [cosh_add_div_cosh_sub]
      have hprod : 0 ≤ pc * qc := B48.nonneg_sound hpcqc (Bmem48_mul hpcB hqcB)
      have hth_nn : 0 ≤ Real.tanh (pc * dx) * Real.tanh (qc * dy) := by
        have huv : 0 ≤ (pc * dx) * (qc * dy) := by
          rw [show (pc * dx) * (qc * dy) = (pc * qc) * (dx * dy) by ring]
          exact mul_nonneg hprod (mul_nonneg hdx_nn hdy_nn)
        rcases le_total 0 (pc * dx) with hu | hu
        · rcases eq_or_lt_of_le hu with hu0 | hu_pos
          · simp [← hu0]
          · have hv := nonneg_of_mul_nonneg_right huv hu_pos
            exact mul_nonneg (by have := tanh_mono hu; rwa [Real.tanh_zero] at this)
              (by have := tanh_mono hv; rwa [Real.tanh_zero] at this)
        · rcases eq_or_lt_of_le hu with hu0 | hu_neg
          · simp [hu0]
          · have hv := nonpos_of_mul_nonneg_right huv hu_neg
            exact mul_nonneg_of_nonpos_of_nonpos
              (by have := tanh_mono hu; rwa [Real.tanh_zero] at this)
              (by have := tanh_mono hv; rwa [Real.tanh_zero] at this)
      have hlt1 : Real.tanh (pc * dx) * Real.tanh (qc * dy) < 1 := by
        have h1 : |Real.tanh (pc * dx)| < 1 := by rw [abs_tanh_eq_tanh_abs]; exact tanh_lt_one _
        have h2 : |Real.tanh (qc * dy)| < 1 := by rw [abs_tanh_eq_tanh_abs]; exact tanh_lt_one _
        have h3 : |Real.tanh (pc * dx) * Real.tanh (qc * dy)| < 1 := by
          rw [abs_mul]; nlinarith only [h1, h2, abs_nonneg (Real.tanh (pc * dx)), abs_nonneg (Real.tanh (qc * dy))]
        exact (abs_lt.mp h3).2
      rw [le_div_iff₀ (by linarith)]; linarith
    · set pMaxR := Real.tanh (pcB.absMax.mid * dxHiR) * Real.tanh (qcB.absMax.mid * dyHiR)
      have hpMaxB : Bmem48 pMaxB pMaxR := by
        rw [hpMax_eq]
        exact Bmem48_mul (Bmem48_tanhNonneg48 (Bmem48_mul (Bmem48_absMax _) hdxHi))
          (Bmem48_tanhNonneg48 (Bmem48_mul (Bmem48_absMax _) hdyHi))
      refine ⟨(1 - pMaxR) / (1 + pMaxR), Bmem48_div (Bmem48_sub Bmem48_one hpMaxB) (Bmem48_add Bmem48_one hpMaxB), ?_⟩
      rw [cosh_add_div_cosh_sub]
      have hcosh_ok : (B48.div (B48.sub B48.one pMaxB) (B48.add B48.one pMaxB)).ok = true := by
        have := B48_pos_ok hcosh_pos_b; rw [hcosh_eq, if_neg hpcqc] at this; exact this
      have hpMax_ok : pMaxB.ok = true := by
        have h := (B48_div_ok hcosh_ok).1; rw [B48_sub_ok, Bool.and_eq_true] at h; exact h.2
      have hpc_ok : pcB.ok = true := by
        have h1 := hpMax_ok; rw [hpMax_eq, B48_mul_ok, Bool.and_eq_true] at h1
        have h2 := B48_tanhNonneg48_ok h1.1; rw [B48_mul_ok, Bool.and_eq_true, B48_absMax_ok] at h2; exact h2.1
      have hqc_ok : qcB.ok = true := by
        have h1 := hpMax_ok; rw [hpMax_eq, B48_mul_ok, Bool.and_eq_true] at h1
        have h2 := B48_tanhNonneg48_ok h1.2; rw [B48_mul_ok, Bool.and_eq_true, B48_absMax_ok] at h2; exact h2.1
      have hth_u : |Real.tanh (pc * dx)| ≤ Real.tanh (pcB.absMax.mid * dxHiR) := by
        rw [abs_tanh_eq_tanh_abs, abs_mul, abs_of_nonneg hdx_nn]
        exact tanh_mono (mul_le_mul (B48_abs_le_absMax_mid hpcB hpc_ok) hdx_bd hdx_nn (B48_absMax_mid_nonneg _))
      have hth_v : |Real.tanh (qc * dy)| ≤ Real.tanh (qcB.absMax.mid * dyHiR) := by
        rw [abs_tanh_eq_tanh_abs, abs_mul, abs_of_nonneg hdy_nn]
        exact tanh_mono (mul_le_mul (B48_abs_le_absMax_mid hqcB hqc_ok) hdy_bd hdy_nn (B48_absMax_mid_nonneg _))
      have hpMax_ge : |Real.tanh (pc * dx) * Real.tanh (qc * dy)| ≤ pMaxR := by
        rw [abs_mul]; exact mul_le_mul hth_u hth_v (abs_nonneg _) (le_trans (abs_nonneg _) hth_u)
      have hpMax_lt1 : pMaxR < 1 := by
        have h1 : 0 ≤ Real.tanh (pcB.absMax.mid * dxHiR) := le_trans (abs_nonneg _) hth_u
        have h2 : 0 ≤ Real.tanh (qcB.absMax.mid * dyHiR) := le_trans (abs_nonneg _) hth_v
        nlinarith only [h1, h2, tanh_lt_one (pcB.absMax.mid * dxHiR), tanh_lt_one (qcB.absMax.mid * dyHiR)]
      have htv_lo := (abs_le.mp hpMax_ge).1
      have htv_lt1 : Real.tanh (pc * dx) * Real.tanh (qc * dy) < 1 := lt_of_le_of_lt (abs_le.mp hpMax_ge).2 hpMax_lt1
      rw [div_le_div_iff₀ (by linarith [le_trans (abs_nonneg _) hpMax_ge]) (by linarith)]
      nlinarith only [htv_lo, htv_lt1, hpMax_lt1, le_trans (abs_nonneg _) hpMax_ge]
  obtain ⟨cRatR, hcRatB, hcRat_le⟩ := hcosh_ex
  have hexpoR_mem : Bmem48 expoB (-(2 * rm * (dxHiR * dyHiR)) / (1 - rm ^ 2) - 2 * M) := by
    rw [hexpo_eq]
    have h1 := Bmem48_scalePow2 (Bmem48_mul hrmB (Bmem48_mul hdxHi hdyHi)) 1
    rw [show rm * (dxHiR * dyHiR) * (2 : ℝ) ^ (1 : ℤ) = 2 * rm * (dxHiR * dyHiR) by norm_num; ring] at h1
    have h2 := Bmem48_neg (Bmem48_mul h1 (Bmem48_inv (Bmem48_sub Bmem48_one (Bmem48_sq hrmB))))
    rw [← div_eq_mul_inv, ← neg_div] at h2
    have h3 := Bmem48_scalePow2 (Bmem48_upperBall (B48.mul jb.K.absMax drhoB)) 1
    have hM_eq : (B48.mul jb.K.absMax drhoB).ubOf = M := by dsimp [M]; rw [hlogM_eq, B48_ubOf_upperBall]
    rw [← hlogM_eq, hM_eq, show (2 : ℝ) ^ (1 : ℤ) = 2 by norm_num, mul_comm M 2] at h3
    exact Bmem48_sub h2 h3
  have htLoR_mem : Bmem48 tLoB ((wS / wO) * (Real.exp (-(2 * rm * (dxHiR * dyHiR)) / (1 - rm ^ 2) - 2 * M) * cRatR)) := by
    rw [htLo_eq]; exact Bmem48_mul (Bmem48_div hc.hwSam hc.hwOpp) (Bmem48_mul (Bmem48_exp hexpoR_mem) hcRatB)
  have h1 := B48_lbOf_le_of_Bmem48 htLoR_mem htLo_ok
  have hcRat_pos : 0 < cRatR := B48.pos_sound hcosh_pos_b hcRatB
  have hxp_eq : xp = xc + dx := by dsimp [xc, dx]; ring
  have hxm_eq : xm = xc - dx := by dsimp [xc, dx]; ring
  have hyp_eq : yp = yc + dy := by dsimp [yc, dy]; ring
  have hym_eq : ym = yc - dy := by dsimp [yc, dy]; ring
  have hfixed := ellBeta_fixed_rho_ratio hrm_lt xc yc dx dy
  rw [← hxp_eq, ← hxm_eq, ← hyp_eq, ← hym_eq] at hfixed
  have hnum_ge : Real.exp (-M) * (ellBeta xp yp rm + ellBeta xm ym rm) ≤
      ellBeta xp yp (ellRho sp xp yp) + ellBeta xm ym (ellRho sp xm ym) := by
    linarith [hβ_lo xp yp hxp_box hyp_box hxp_d hyp_d, hβ_lo xm ym hxm_box hym_box hxm_d hym_d]
  have hden_le : ellBeta xp ym (ellRho sp xp ym) + ellBeta xm yp (ellRho sp xm yp) ≤
      Real.exp M * (ellBeta xp ym rm + ellBeta xm yp rm) := by
    linarith [hβ_hi xp ym hxp_box hym_box hxp_d hym_d, hβ_hi xm yp hxm_box hyp_box hxm_d hyp_d]
  have hden_r_pos : 0 < ellBeta xp ym (ellRho sp xp ym) + ellBeta xm yp (ellRho sp xm yp) :=
    add_pos (ellBeta_pos (hc.hsp.abs_ellRho_lt_one xp ym) xp ym) (ellBeta_pos (hc.hsp.abs_ellRho_lt_one xm yp) xm yp)
  have hrat_β : Real.exp (-2 * M) * ((ellBeta xp yp rm + ellBeta xm ym rm) / (ellBeta xp ym rm + ellBeta xm yp rm)) ≤
      (ellBeta xp yp (ellRho sp xp yp) + ellBeta xm ym (ellRho sp xm ym)) /
      (ellBeta xp ym (ellRho sp xp ym) + ellBeta xm yp (ellRho sp xm yp)) := by
    have hex : Real.exp (-M) / Real.exp M = Real.exp (-2 * M) := by rw [← Real.exp_sub]; congr 1; ring
    calc Real.exp (-2 * M) * ((ellBeta xp yp rm + ellBeta xm ym rm) / (ellBeta xp ym rm + ellBeta xm yp rm))
        = (Real.exp (-M) * (ellBeta xp yp rm + ellBeta xm ym rm)) / (Real.exp M * (ellBeta xp ym rm + ellBeta xm yp rm)) := by
            rw [← hex, mul_div_mul_comm]
      _ ≤ _ := div_le_div₀ (add_pos (ellBeta_pos (hc.hsp.abs_ellRho_lt_one xp yp) xp yp)
            (ellBeta_pos (hc.hsp.abs_ellRho_lt_one xm ym) xm ym)).le hnum_ge hden_r_pos hden_le
  have hexp_le : Real.exp (-(2 * rm * (dxHiR * dyHiR)) / (1 - rm ^ 2) - 2 * M) ≤
      Real.exp (-2 * M) * Real.exp (-(2 * rm * dx * dy) / (1 - rm ^ 2)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have hxy : dx * dy ≤ dxHiR * dyHiR := mul_le_mul hdx_bd hdy_bd hdy_nn (le_trans hdx_nn hdx_bd)
    have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxy (mul_nonneg two_pos.le hrm_pos.le)) hsm2_pos.le
    linarith [show -(2 * rm * dx * dy) / (1 - rm ^ 2) = -(2 * rm * (dx * dy) / (1 - rm ^ 2)) by ring,
      show -(2 * rm * (dxHiR * dyHiR)) / (1 - rm ^ 2) = -(2 * rm * (dxHiR * dyHiR) / (1 - rm ^ 2)) by ring]
  have hWrat : (wS * (ellBeta xp yp (ellRho sp xp yp) + ellBeta xm ym (ellRho sp xm ym))) /
      (wO * (ellBeta xp ym (ellRho sp xp ym) + ellBeta xm yp (ellRho sp xm yp))) =
      (wS / wO) * ((ellBeta xp yp (ellRho sp xp yp) + ellBeta xm ym (ellRho sp xm ym)) /
      (ellBeta xp ym (ellRho sp xp ym) + ellBeta xm yp (ellRho sp xm yp))) := by
    field_simp [hwOpp_pos.ne', hden_r_pos.ne']
  rw [hWrat]
  refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ (div_nonneg hwSam_pos.le hwOpp_pos.le))
  calc Real.exp (-(2 * rm * (dxHiR * dyHiR)) / (1 - rm ^ 2) - 2 * M) * cRatR
      ≤ (Real.exp (-2 * M) * Real.exp (-(2 * rm * dx * dy) / (1 - rm ^ 2))) *
          (Real.cosh (pc * dx + qc * dy) / Real.cosh (pc * dx - qc * dy)) :=
        mul_le_mul hexp_le hcRat_le hcRat_pos.le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    _ = Real.exp (-2 * M) * ((ellBeta xp yp rm + ellBeta xm ym rm) / (ellBeta xp ym rm + ellBeta xm yp rm)) := by
        rw [mul_assoc, hfixed]
    _ ≤ _ := hrat_β

set_option maxHeartbeats 800000 in
/-- Unified soundness of `checkConeCSFromJet48` for ANY valid `EllJetXY48Mem` enclosure! -/
theorem checkConeCSFromJet48_sound {ctx : EllCtx48} {sp : EllSpec} {signKNeg : Bool}
    (hc : EllCtx48Valid ctx sp signKNeg)
    {xCone yCone dxHi dyHi xBox yBox : B48} {jb : EllJetXY48}
    (hjb : EllJetXY48Mem sp xBox yBox jb)
    {dxHiR dyHiR : ℝ} (hdxHi : Bmem48 dxHi dxHiR) (hdyHi : Bmem48 dyHi dyHiR)
    (hchk : checkConeCSFromJet48 ctx xCone yCone dxHi dyHi jb = true)
    {a b h l : ℝ} (hh0 : 0 ≤ h) (hl0 : 0 ≤ l) (hsum : a + b ≤ 1)
    (hap : a + h ∈ Ioo (0 : ℝ) 1) (ham : a - h ∈ Ioo (0 : ℝ) 1)
    (hbp : b + l ∈ Ioo (0 : ℝ) 1) (hbm : b - l ∈ Ioo (0 : ℝ) 1)
    (hxBox_lo : Bmem48 xBox (gaussInv (a - h))) (hxBox_hi : Bmem48 xBox (gaussInv (a + h)))
    (hyBox_lo : Bmem48 yBox (gaussInv (b - l))) (hyBox_hi : Bmem48 yBox (gaussInv (b + l)))
    (hxCone_eq : ∀ x, Bmem48 xBox x → Bmem48 xCone x)
    (hyCone_eq : ∀ y, Bmem48 yBox y → Bmem48 yCone y)
    (hdx_le : (gaussInv (a + h) - gaussInv (a - h)) / 2 ≤ dxHiR)
    (hdy_le : (gaussInv (b + l) - gaussInv (b - l)) / 2 ≤ dyHiR) :
    0 ≤ twoPtOp sp.r (ellPhiTilde sp) a b h (if signKNeg then -l else l) := by
  have hk_bp : b + (if signKNeg then -l else l) ∈ Icc (0 : ℝ) 1 := by
    cases signKNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg] <;> exact ⟨by linarith [hbp.1, hbm.1], by linarith [hbp.2, hbm.2]⟩
  have hk_bm : b - (if signKNeg then -l else l) ∈ Icc (0 : ℝ) 1 := by
    cases signKNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add] <;> exact ⟨by linarith [hbp.1, hbm.1], by linarith [hbp.2, hbm.2]⟩
  apply twoPtOp_ellPhiTilde_nonneg_of_phiHat hc.hsp hc.hsb_sin ⟨hap.1.le, hap.2.le⟩ ⟨ham.1.le, ham.2.le⟩ hk_bp hk_bm
  have hr1 : sp.r < 1 := lt_trans hc.hsp.r_lt_r0 (lt_trans hc.hsp.r0_lt_r1 hc.hsp.r1_lt_one)
  have hwOpp_pos := wOppVal_pos hc.hsp.r_pos hr1 signKNeg
  have hwSam_pos := wSamVal_pos hc.hsp.r_pos hr1 signKNeg
  suffices hF_nn : 0 ≤ twoPtOp sp.r (ellF sp) a b h (if signKNeg then -l else l) by
    rw [twoPtOp_eq_wOpp_wSam] at hF_nn ⊢; unfold ellPhiHat
    have hm0_ab : max (0 : ℝ) (a + b - 1) = 0 := max_eq_left (by linarith)
    have hM_nn : 0 ≤ wOppVal sp.r signKNeg * (max 0 (a + h + (b - l) - 1) + max 0 (a - h + (b + l) - 1)) +
        wSamVal sp.r signKNeg * (max 0 (a + h + (b + l) - 1) + max 0 (a - h + (b - l) - 1)) - max 0 (a + b - 1) := by
      rw [hm0_ab, sub_zero]
      have h1 : 0 ≤ max (0 : ℝ) (a + h + (b - l) - 1) := le_max_left _ _
      have h2 : 0 ≤ max (0 : ℝ) (a - h + (b + l) - 1) := le_max_left _ _
      have h3 : 0 ≤ max (0 : ℝ) (a + h + (b + l) - 1) := le_max_left _ _
      have h4 : 0 ≤ max (0 : ℝ) (a - h + (b - l) - 1) := le_max_left _ _
      nlinarith
    have hid : wOppVal sp.r signKNeg * (sp.c_ell * ellF sp (a + h) (b - l) + (1 - sp.c_ell) * max 0 (a + h + (b - l) - 1) +
        (sp.c_ell * ellF sp (a - h) (b + l) + (1 - sp.c_ell) * max 0 (a - h + (b + l) - 1))) +
        wSamVal sp.r signKNeg * (sp.c_ell * ellF sp (a + h) (b + l) + (1 - sp.c_ell) * max 0 (a + h + (b + l) - 1) +
        (sp.c_ell * ellF sp (a - h) (b - l) + (1 - sp.c_ell) * max 0 (a - h + (b - l) - 1))) -
        (sp.c_ell * ellF sp a b + (1 - sp.c_ell) * max 0 (a + b - 1)) =
        sp.c_ell * (wOppVal sp.r signKNeg * (ellF sp (a + h) (b - l) + ellF sp (a - h) (b + l)) +
          wSamVal sp.r signKNeg * (ellF sp (a + h) (b + l) + ellF sp (a - h) (b - l)) - ellF sp a b) +
        (1 - sp.c_ell) * (wOppVal sp.r signKNeg * (max 0 (a + h + (b - l) - 1) + max 0 (a - h + (b + l) - 1)) +
          wSamVal sp.r signKNeg * (max 0 (a + h + (b + l) - 1) + max 0 (a - h + (b - l) - 1)) - max 0 (a + b - 1)) := by ring
    rw [hid]; nlinarith [hc.hsp.c_pos, hc.hsp.c_lt_one]
  rw [twoPtOp_eq_wOpp_wSam]
  set wO := wOppVal sp.r signKNeg; set wS := wSamVal sp.r signKNeg
  let gF : ℝ → ℝ := fun t =>
    wO * (ellF sp (a + t * h) (b - t * l) + ellF sp (a - t * h) (b + t * l)) +
    wS * (ellF sp (a + t * h) (b + t * l) + ellF sp (a - t * h) (b - t * l)) - ellF sp a b
  let gF' : ℝ → ℝ := fun t =>
    wO * (h * ellFa sp (a + t * h) (b - t * l) - l * ellFb sp (a + t * h) (b - t * l) -
          h * ellFa sp (a - t * h) (b + t * l) + l * ellFb sp (a - t * h) (b + t * l)) +
    wS * (h * ellFa sp (a + t * h) (b + t * l) + l * ellFb sp (a + t * h) (b + t * l) -
          h * ellFa sp (a - t * h) (b - t * l) - l * ellFb sp (a - t * h) (b - t * l))
  have hmem_t : ∀ t ∈ Icc (0 : ℝ) 1,
      a + t * h ∈ Ioo (0 : ℝ) 1 ∧ a - t * h ∈ Ioo (0 : ℝ) 1 ∧
      b + t * l ∈ Ioo (0 : ℝ) 1 ∧ b - t * l ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨⟨by nlinarith [hap.1, ham.1, ht.1, ht.2], by nlinarith [hap.2, ham.2, ht.1, ht.2]⟩,
     ⟨by nlinarith [hap.1, ham.1, ht.1, ht.2], by nlinarith [hap.2, ham.2, ht.1, ht.2]⟩,
     ⟨by nlinarith [hbp.1, hbm.1, ht.1, ht.2], by nlinarith [hbp.2, hbm.2, ht.1, ht.2]⟩,
     ⟨by nlinarith [hbp.1, hbm.1, ht.1, ht.2], by nlinarith [hbp.2, hbm.2, ht.1, ht.2]⟩⟩
  have hgF0 : gF 0 = 0 := by
    dsimp [gF]; simp only [zero_mul, add_zero, sub_zero]
    linear_combination ellF sp a b * wOppVal_add_wSamVal sp.r signKNeg
  have hgF'0 : gF' 0 = 0 := by dsimp [gF']; simp only [zero_mul, add_zero, sub_zero]; ring
  have hgF_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt gF (gF' t) t := fun t ht => by
    obtain ⟨hap_t, ham_t, hbp_t, hbm_t⟩ := hmem_t t ht
    have hdp : HasDerivAt (fun τ => a + τ * h) h t := by simpa using ((hasDerivAt_id t).mul_const h).const_add a
    have hdm : HasDerivAt (fun τ => a - τ * h) (-h) t := by simpa using ((hasDerivAt_id t).mul_const h).const_sub a
    have hep : HasDerivAt (fun τ => b + τ * l) l t := by simpa using ((hasDerivAt_id t).mul_const l).const_add b
    have hem : HasDerivAt (fun τ => b - τ * l) (-l) t := by simpa using ((hasDerivAt_id t).mul_const l).const_sub b
    have h1 := hasDerivAt_ellF_comp hc.hsp (u := fun τ => a + τ * h) (v := fun τ => b - τ * l) hap_t hbm_t hdp hem
    have h2 := hasDerivAt_ellF_comp hc.hsp (u := fun τ => a - τ * h) (v := fun τ => b + τ * l) ham_t hbp_t hdm hep
    have h3 := hasDerivAt_ellF_comp hc.hsp (u := fun τ => a + τ * h) (v := fun τ => b + τ * l) hap_t hbp_t hdp hep
    have h4 := hasDerivAt_ellF_comp hc.hsp (u := fun τ => a - τ * h) (v := fun τ => b - τ * l) ham_t hbm_t hdm hem
    exact ((((h1.add h2).const_mul wO).add ((h3.add h4).const_mul wS)).sub_const (ellF sp a b)).congr_deriv (by dsimp [gF']; ring)
  obtain ⟨rmB, drhoB, logMHiB, pcB, qcB, pMaxB, coshRatioLoB, expoB, tLoB, rhsB,
    hrm_eq, hdrho_eq, hlogM_eq, hpc_eq, hqc_eq, hpMax_eq, hcosh_eq, hexpo_eq, htLo_eq, hrhs_eq,
    hnn', hpos1', hcosh_pos_b, htLo_pos_b, hfinal⟩ :=
    checkConeCSFromJet48_unpack ctx xCone yCone dxHi dyHi jb hchk
  have htLo_ok := B48_pos_ok htLo_pos_b
  have hexpo_ok : expoB.ok = true := by
    have h1 := htLo_ok; rw [htLo_eq, B48_mul_ok, Bool.and_eq_true, B48_mul_ok, Bool.and_eq_true] at h1
    exact B48_exp_ok h1.2.1
  have hlogM_ok : logMHiB.ok = true := by
    have h1 := hexpo_ok; rw [hexpo_eq, B48_sub_ok, Bool.and_eq_true, B48_scalePow2_ok] at h1; exact h1.2
  have hlogM_raw_ok : (B48.mul jb.K.absMax drhoB).ok = true := by
    have h1 := hlogM_ok; rw [hlogM_eq, B48_upperBall_ok] at h1; exact h1
  have hK_ok : jb.K.ok = true := by
    have h1 := hlogM_raw_ok; rw [B48_mul_ok, Bool.and_eq_true, B48_absMax_ok] at h1; exact h1.1
  have hdrho_ok : drhoB.ok = true := by
    have h1 := hlogM_raw_ok; rw [B48_mul_ok, Bool.and_eq_true] at h1; exact h1.2
  have hrx_ok : jb.rx.ok = true := by
    have h1 := hdrho_ok; rw [hdrho_eq] at h1
    simp only [B48_min_ok, B48_add_ok, B48_mul_ok, B48_absMax_ok, Bool.and_eq_true] at h1; exact h1.1.1.1
  have hry_ok : jb.ry.ok = true := by
    have h1 := hdrho_ok; rw [hdrho_eq] at h1
    simp only [B48_min_ok, B48_add_ok, B48_mul_ok, B48_absMax_ok, Bool.and_eq_true] at h1; exact h1.1.2.1
  have hrho_ok : jb.rho.ok = true := by
    have h1 := hdrho_ok; rw [hdrho_eq] at h1
    simp only [B48_min_ok, B48_sub_ok, B48_upperBall_ok, Bool.and_eq_true] at h1; exact h1.2.1
  have hAt_ok := B48_pos_ok hpos1'.1; have hBt_ok := B48_pos_ok hpos1'.2.1; have hCt_ok := B48_nonneg_ok hpos1'.2.2
  have hlb_mem : ∀ x : B48, Bmem48 x x.lbOf := fun x _ => (Bin48_iff_Icc x x.lbOf).mpr ⟨le_rfl, B48_lbOf_le_ubOf x⟩
  have hAt_lo_pos := B48.pos_sound hpos1'.1 (hlb_mem jb.At)
  have hBt_lo_pos := B48.pos_sound hpos1'.2.1 (hlb_mem jb.Bt)
  have hCt_lo_nn := B48.nonneg_sound hpos1'.2.2 (hlb_mem jb.Ct)
  have htLo_lb_pos := B48.pos_sound htLo_pos_b (hlb_mem tLoB)
  have hgF'_mono : MonotoneOn gF' (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · intro t ht; obtain ⟨hap_t, ham_t, hbp_t, hbm_t⟩ := hmem_t t ht
      have hdp : HasDerivAt (fun τ => a + τ * h) h t := by simpa using ((hasDerivAt_id t).mul_const h).const_add a
      have hdm : HasDerivAt (fun τ => a - τ * h) (-h) t := by simpa using ((hasDerivAt_id t).mul_const h).const_sub a
      have hep : HasDerivAt (fun τ => b + τ * l) l t := by simpa using ((hasDerivAt_id t).mul_const l).const_add b
      have hem : HasDerivAt (fun τ => b - τ * l) (-l) t := by simpa using ((hasDerivAt_id t).mul_const l).const_sub b
      have h1 := (hasDerivAt_ellFa_comp (u := fun τ => a + τ * h) (v := fun τ => b - τ * l) hc.hsp hap_t hbm_t hdp hem).continuousAt
      have h2 := (hasDerivAt_ellFb_comp (u := fun τ => a + τ * h) (v := fun τ => b - τ * l) hc.hsp hap_t hbm_t hdp hem).continuousAt
      have h3 := (hasDerivAt_ellFa_comp (u := fun τ => a - τ * h) (v := fun τ => b + τ * l) hc.hsp ham_t hbp_t hdm hep).continuousAt
      have h4 := (hasDerivAt_ellFb_comp (u := fun τ => a - τ * h) (v := fun τ => b + τ * l) hc.hsp ham_t hbp_t hdm hep).continuousAt
      have h5 := (hasDerivAt_ellFa_comp (u := fun τ => a + τ * h) (v := fun τ => b + τ * l) hc.hsp hap_t hbp_t hdp hep).continuousAt
      have h6 := (hasDerivAt_ellFb_comp (u := fun τ => a + τ * h) (v := fun τ => b + τ * l) hc.hsp hap_t hbp_t hdp hep).continuousAt
      have h7 := (hasDerivAt_ellFa_comp (u := fun τ => a - τ * h) (v := fun τ => b - τ * l) hc.hsp ham_t hbm_t hdm hem).continuousAt
      have h8 := (hasDerivAt_ellFb_comp (u := fun τ => a - τ * h) (v := fun τ => b - τ * l) hc.hsp ham_t hbm_t hdm hem).continuousAt
      dsimp [gF']; fun_prop
    · intro t ht; obtain ⟨hap_t, ham_t, hbp_t, hbm_t⟩ := hmem_t t (interior_subset ht)
      have hdp : HasDerivAt (fun τ => a + τ * h) h t := by simpa using ((hasDerivAt_id t).mul_const h).const_add a
      have hdm : HasDerivAt (fun τ => a - τ * h) (-h) t := by simpa using ((hasDerivAt_id t).mul_const h).const_sub a
      have hep : HasDerivAt (fun τ => b + τ * l) l t := by simpa using ((hasDerivAt_id t).mul_const l).const_add b
      have hem : HasDerivAt (fun τ => b - τ * l) (-l) t := by simpa using ((hasDerivAt_id t).mul_const l).const_sub b
      have h1 := (hasDerivAt_ellFa_comp (u := fun τ => a + τ * h) (v := fun τ => b - τ * l) hc.hsp hap_t hbm_t hdp hem).const_mul h
      have h2 := (hasDerivAt_ellFb_comp (u := fun τ => a + τ * h) (v := fun τ => b - τ * l) hc.hsp hap_t hbm_t hdp hem).const_mul l
      have h3 := (hasDerivAt_ellFa_comp (u := fun τ => a - τ * h) (v := fun τ => b + τ * l) hc.hsp ham_t hbp_t hdm hep).const_mul h
      have h4 := (hasDerivAt_ellFb_comp (u := fun τ => a - τ * h) (v := fun τ => b + τ * l) hc.hsp ham_t hbp_t hdm hep).const_mul l
      have h5 := (hasDerivAt_ellFa_comp (u := fun τ => a + τ * h) (v := fun τ => b + τ * l) hc.hsp hap_t hbp_t hdp hep).const_mul h
      have h6 := (hasDerivAt_ellFb_comp (u := fun τ => a + τ * h) (v := fun τ => b + τ * l) hc.hsp hap_t hbp_t hdp hep).const_mul l
      have h7 := (hasDerivAt_ellFa_comp (u := fun τ => a - τ * h) (v := fun τ => b - τ * l) hc.hsp ham_t hbm_t hdm hem).const_mul h
      have h8 := (hasDerivAt_ellFb_comp (u := fun τ => a - τ * h) (v := fun τ => b - τ * l) hc.hsp ham_t hbm_t hdm hem).const_mul l
      exact (((((h1.sub h2).sub h3).add h4).const_mul wO).add ((((h5.add h6).sub h7).sub h8).const_mul wS)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htI := interior_subset ht; obtain ⟨hap_t, ham_t, hbp_t, hbm_t⟩ := hmem_t t htI
      have hdp : HasDerivAt (fun τ => a + τ * h) h t := by simpa using ((hasDerivAt_id t).mul_const h).const_add a
      have hdm : HasDerivAt (fun τ => a - τ * h) (-h) t := by simpa using ((hasDerivAt_id t).mul_const h).const_sub a
      have hep : HasDerivAt (fun τ => b + τ * l) l t := by simpa using ((hasDerivAt_id t).mul_const l).const_add b
      have hem : HasDerivAt (fun τ => b - τ * l) (-l) t := by simpa using ((hasDerivAt_id t).mul_const l).const_sub b
      set xp := gaussInv (a + t * h); set xm := gaussInv (a - t * h)
      set yp := gaussInv (b + t * l); set ym := gaussInv (b - t * l)
      have h1 := (hasDerivAt_ellFa_comp (u := fun τ => a + τ * h) (v := fun τ => b - τ * l) hc.hsp hap_t hbm_t hdp hem).const_mul h
      have h2 := (hasDerivAt_ellFb_comp (u := fun τ => a + τ * h) (v := fun τ => b - τ * l) hc.hsp hap_t hbm_t hdp hem).const_mul l
      have h3 := (hasDerivAt_ellFa_comp (u := fun τ => a - τ * h) (v := fun τ => b + τ * l) hc.hsp ham_t hbp_t hdm hep).const_mul h
      have h4 := (hasDerivAt_ellFb_comp (u := fun τ => a - τ * h) (v := fun τ => b + τ * l) hc.hsp ham_t hbp_t hdm hep).const_mul l
      have h5 := (hasDerivAt_ellFa_comp (u := fun τ => a + τ * h) (v := fun τ => b + τ * l) hc.hsp hap_t hbp_t hdp hep).const_mul h
      have h6 := (hasDerivAt_ellFb_comp (u := fun τ => a + τ * h) (v := fun τ => b + τ * l) hc.hsp hap_t hbp_t hdp hep).const_mul l
      have h7 := (hasDerivAt_ellFa_comp (u := fun τ => a - τ * h) (v := fun τ => b - τ * l) hc.hsp ham_t hbm_t hdm hem).const_mul h
      have h8 := (hasDerivAt_ellFb_comp (u := fun τ => a - τ * h) (v := fun τ => b - τ * l) hc.hsp ham_t hbm_t hdm hem).const_mul l
      have hgF'' : HasDerivAt gF' _ t := ((((h1.sub h2).sub h3).add h4).const_mul wO).add ((((h5.add h6).sub h7).sub h8).const_mul wS)
      rw [hgF''.deriv]; clear h1 h2 h3 h4 h5 h6 h7 h8 hgF'' hdp hdm hep hem
      have hth_nn := mul_nonneg htI.1 hh0; have hth_le := mul_le_of_le_one_left hh0 htI.2
      have htl_nn := mul_nonneg htI.1 hl0; have htl_le := mul_le_of_le_one_left hl0 htI.2
      have hinv_mono : ∀ {u₁ u₂ : ℝ}, 0 < u₁ → u₂ < 1 → u₁ ≤ u₂ → gaussInv u₁ ≤ gaussInv u₂ :=
        fun hu₁ hu₂ hle => strictMonoOn_gaussInv.monotoneOn ⟨hu₁, lt_of_le_of_lt hle hu₂⟩ ⟨lt_of_lt_of_le hu₁ hle, hu₂⟩ hle
      have hxm_le_xp := hinv_mono ham_t.1 hap_t.2 (by linarith)
      have hym_le_yp := hinv_mono hbm_t.1 hbp_t.2 (by linarith)
      have hmem_xBox : ∀ x : ℝ, gaussInv (a - h) ≤ x → x ≤ gaussInv (a + h) → Bmem48 xBox x := fun x h1 h2 hok =>
        (Bin48_iff_Icc xBox x).mpr ⟨le_trans ((Bin48_iff_Icc xBox _).mp (hxBox_lo hok)).1 h1,
          le_trans h2 ((Bin48_iff_Icc xBox _).mp (hxBox_hi hok)).2⟩
      have hmem_yBox : ∀ y : ℝ, gaussInv (b - l) ≤ y → y ≤ gaussInv (b + l) → Bmem48 yBox y := fun y h1 h2 hok =>
        (Bin48_iff_Icc yBox y).mpr ⟨le_trans ((Bin48_iff_Icc yBox _).mp (hyBox_lo hok)).1 h1,
          le_trans h2 ((Bin48_iff_Icc yBox _).mp (hyBox_hi hok)).2⟩
      have hxp_box := hmem_xBox xp (hinv_mono ham.1 hap_t.2 (by linarith)) (hinv_mono hap_t.1 hap.2 (by linarith))
      have hxm_box := hmem_xBox xm (hinv_mono ham.1 ham_t.2 (by linarith)) (hinv_mono ham_t.1 hap.2 (by linarith))
      have hyp_box := hmem_yBox yp (hinv_mono hbm.1 hbp_t.2 (by linarith)) (hinv_mono hbp_t.1 hbp.2 (by linarith))
      have hym_box := hmem_yBox ym (hinv_mono hbm.1 hbm_t.2 (by linarith)) (hinv_mono hbm_t.1 hbp.2 (by linarith))
      set xc := (xp + xm) / 2; set yc := (yp + ym) / 2
      set dx := (xp - xm) / 2; set dy := (yp - ym) / 2
      have hdx_bd : dx ≤ dxHiR := by
        have h1 := hinv_mono ham.1 ham_t.2 (by linarith); have h2 := hinv_mono hap_t.1 hap.2 (by linarith); dsimp [dx]; linarith
      have hdy_bd : dy ≤ dyHiR := by
        have h1 := hinv_mono hbm.1 hbm_t.2 (by linarith); have h2 := hinv_mono hbp_t.1 hbp.2 (by linarith); dsimp [dy]; linarith
      have hxc_box := hmem_xBox xc (by have := hinv_mono ham.1 ham_t.2 (by linarith); dsimp [xc]; linarith)
        (by have := hinv_mono hap_t.1 hap.2 (by linarith); dsimp [xc]; linarith)
      have hyc_box := hmem_yBox yc (by have := hinv_mono hbm.1 hbm_t.2 (by linarith); dsimp [yc]; linarith)
        (by have := hinv_mono hbp_t.1 hbp.2 (by linarith); dsimp [yc]; linarith)
      have htLo_le_τ := cone48_tLo_ratio_bound hc hrm_eq hlogM_eq hpc_eq hqc_eq hpMax_eq hcosh_eq hexpo_eq htLo_eq
        hcosh_pos_b htLo_ok hdxHi hdyHi hxm_le_xp hym_le_yp hdx_bd hdy_bd (hxCone_eq xc hxc_box) (hyCone_eq yc hyc_box)
        hxp_box hxm_box hyp_box hym_box (fun x y hxb hyb hxd hyd =>
          cone48_logBeta_corner_bound hc.hsp hjb hdrho_eq hlogM_eq hlogM_raw_ok hK_ok hrx_ok hry_ok hrho_ok
            hdxHi hdyHi hdx_bd hdy_bd hxc_box hyc_box hxb hyb hxd hyd)
      have hpxp := gaussPdf_pos xp; have hpxm := gaussPdf_pos xm
      have hpyp := gaussPdf_pos yp; have hpym := gaussPdf_pos ym
      rw [cone48_deriv2_quad_eq hpxp.ne' hpxm.ne' hpyp.ne' hpym.ne']
      have hrhs_mem : Bmem48 rhsB (jb.Ct.ubOf - jb.Ct.lbOf * tLoB.lbOf) := by
        rw [hrhs_eq]; exact Bmem48_sub (Bmem48_upperBall _) (Bmem48_mul (Bmem48_lowerBall _) (Bmem48_lowerBall _))
      have hbranch : jb.Ct.ubOf - jb.Ct.lbOf * tLoB.lbOf ≤ 0 ∨
          (jb.Ct.ubOf - jb.Ct.lbOf * tLoB.lbOf ≤ rhsB.ubOf ∧ rhsB.ubOf ^ 2 < jb.At.lbOf * jb.Bt.lbOf * (1 + tLoB.lbOf) ^ 2) := by
        rcases hfinal with hnp | hlt_chk
        · exact Or.inl (nonpos48_sound hnp hrhs_mem)
        · refine Or.inr ⟨B48_le_ubOf_of_Bmem48 hrhs_mem (by
              have h := (B48_lt_ok hlt_chk).1; rwa [B48_sq_ok, B48_upperBall_ok] at h), ?_⟩
          exact B48.lt_sound hlt_chk (Bmem48_sq (Bmem48_upperBall _))
            (Bmem48_mul (Bmem48_mul (Bmem48_lowerBall _) (Bmem48_lowerBall _)) (Bmem48_sq (Bmem48_add Bmem48_one (Bmem48_lowerBall _))))
      exact cone48_quad_nonneg hh0 hl0 hwOpp_pos hwSam_pos
        (ellBeta_pos (hc.hsp.abs_ellRho_lt_one xp ym) xp ym) (ellBeta_pos (hc.hsp.abs_ellRho_lt_one xm yp) xm yp)
        (ellBeta_pos (hc.hsp.abs_ellRho_lt_one xp yp) xp yp) (ellBeta_pos (hc.hsp.abs_ellRho_lt_one xm ym) xm ym)
        hpxp hpxm hpyp hpym hAt_lo_pos hBt_lo_pos hCt_lo_nn htLo_lb_pos
        (B48_lbOf_le_of_Bmem48 (hjb.jet hxp_box hym_box).2.2.2.1 hAt_ok)
        (B48_lbOf_le_of_Bmem48 (hjb.jet hxm_box hyp_box).2.2.2.1 hAt_ok)
        (B48_lbOf_le_of_Bmem48 (hjb.jet hxp_box hyp_box).2.2.2.1 hAt_ok)
        (B48_lbOf_le_of_Bmem48 (hjb.jet hxm_box hym_box).2.2.2.1 hAt_ok)
        (B48_lbOf_le_of_Bmem48 (hjb.jet hxp_box hym_box).2.2.2.2.1 hBt_ok)
        (B48_lbOf_le_of_Bmem48 (hjb.jet hxm_box hyp_box).2.2.2.2.1 hBt_ok)
        (B48_lbOf_le_of_Bmem48 (hjb.jet hxp_box hyp_box).2.2.2.2.1 hBt_ok)
        (B48_lbOf_le_of_Bmem48 (hjb.jet hxm_box hym_box).2.2.2.2.1 hBt_ok)
        (B48_le_ubOf_of_Bmem48 (hjb.jet hxp_box hym_box).2.2.2.2.2 hCt_ok)
        (B48_le_ubOf_of_Bmem48 (hjb.jet hxm_box hyp_box).2.2.2.2.2 hCt_ok)
        (B48_lbOf_le_of_Bmem48 (hjb.jet hxp_box hyp_box).2.2.2.2.2 hCt_ok)
        (B48_lbOf_le_of_Bmem48 (hjb.jet hxm_box hym_box).2.2.2.2.2 hCt_ok)
        htLo_le_τ hbranch
  have hgF_mono : MonotoneOn gF (Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht => (hgF_d t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hgF_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have htI := interior_subset ht
        rw [(hgF_d t htI).deriv, ← hgF'0]; exact hgF'_mono ⟨le_rfl, zero_le_one⟩ htI htI.1)
  have hge := hgF_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  rw [hgF0] at hge; simpa [gF] using hge

theorem checkConeCSCore48_sound {ctx : EllCtx48} {sp : EllSpec} {signKNeg : Bool}
    (hc : EllCtx48Valid ctx sp signKNeg)
    {xCone yCone dxHi dyHi xBox yBox : B48} {dxHiR dyHiR : ℝ}
    (hdxHi : Bmem48 dxHi dxHiR) (hdyHi : Bmem48 dyHi dyHiR)
    (hchk : checkConeCSCore48 ctx xCone yCone dxHi dyHi xBox yBox = true)
    {a b h l : ℝ} (hh0 : 0 ≤ h) (hl0 : 0 ≤ l) (hsum : a + b ≤ 1)
    (hap : a + h ∈ Ioo (0 : ℝ) 1) (ham : a - h ∈ Ioo (0 : ℝ) 1)
    (hbp : b + l ∈ Ioo (0 : ℝ) 1) (hbm : b - l ∈ Ioo (0 : ℝ) 1)
    (hxBox_lo : Bmem48 xBox (gaussInv (a - h))) (hxBox_hi : Bmem48 xBox (gaussInv (a + h)))
    (hyBox_lo : Bmem48 yBox (gaussInv (b - l))) (hyBox_hi : Bmem48 yBox (gaussInv (b + l)))
    (hxCone_eq : ∀ x, Bmem48 xBox x → Bmem48 xCone x)
    (hyCone_eq : ∀ y, Bmem48 yBox y → Bmem48 yCone y)
    (hdx_le : (gaussInv (a + h) - gaussInv (a - h)) / 2 ≤ dxHiR)
    (hdy_le : (gaussInv (b + l) - gaussInv (b - l)) / 2 ≤ dyHiR) :
    0 ≤ twoPtOp sp.r (ellPhiTilde sp) a b h (if signKNeg then -l else l) :=
  checkConeCSFromJet48_sound hc (Bmem48_evalEllJetXY48 hc.hsp hc.hsb xBox yBox)
    hdxHi hdyHi hchk hh0 hl0 hsum hap ham hbp hbm hxBox_lo hxBox_hi hyBox_lo hyBox_hi
    hxCone_eq hyCone_eq hdx_le hdy_le

theorem checkConeCSAff2Core48_sound {ctx : EllCtx48} {sp : EllSpec} {signKNeg : Bool}
    (hc : EllCtx48Valid ctx sp signKNeg)
    {xCone yCone dxHi dyHi xBox yBox : B48} {dxHiR dyHiR : ℝ}
    (hdxHi : Bmem48 dxHi dxHiR) (hdyHi : Bmem48 dyHi dyHiR)
    (hchk : checkConeCSAff2Core48 ctx xCone yCone dxHi dyHi xBox yBox = true)
    {a b h l : ℝ} (hh0 : 0 ≤ h) (hl0 : 0 ≤ l) (hsum : a + b ≤ 1)
    (hap : a + h ∈ Ioo (0 : ℝ) 1) (ham : a - h ∈ Ioo (0 : ℝ) 1)
    (hbp : b + l ∈ Ioo (0 : ℝ) 1) (hbm : b - l ∈ Ioo (0 : ℝ) 1)
    (hxBox_lo : Bmem48 xBox (gaussInv (a - h))) (hxBox_hi : Bmem48 xBox (gaussInv (a + h)))
    (hyBox_lo : Bmem48 yBox (gaussInv (b - l))) (hyBox_hi : Bmem48 yBox (gaussInv (b + l)))
    (hxCone_eq : ∀ x, Bmem48 xBox x → Bmem48 xCone x)
    (hyCone_eq : ∀ y, Bmem48 yBox y → Bmem48 yCone y)
    (hdx_le : (gaussInv (a + h) - gaussInv (a - h)) / 2 ≤ dxHiR)
    (hdy_le : (gaussInv (b + l) - gaussInv (b - l)) / 2 ≤ dyHiR) :
    0 ≤ twoPtOp sp.r (ellPhiTilde sp) a b h (if signKNeg then -l else l) := by
  unfold checkConeCSAff2Core48 at hchk; dsimp only at hchk
  set ja := evalEllJetAff2_48 ctx.sb xBox.midBall yBox.midBall xBox.radBall yBox.radBall
  set rhoB := ja.rho.toBall xBox.radBall yBox.radBall
  set KB := B48.mul
    (B48.sub (B48.sub (B48.mul rhoB (B48.sub B48.one (B48.sq rhoB)))
      (B48.mul rhoB (B48.add (B48.sq xBox) (B48.sq yBox))))
      (B48.mul (B48.add B48.one (B48.sq rhoB)) (B48.mul xBox yBox)))
    (B48.sq (B48.inv (B48.sub B48.one (B48.sq rhoB))))
  set jb : EllJetXY48 :=
    { rho := rhoB, rx := ja.rxA.toBall xBox.radBall yBox.radBall, ry := ja.ryA.toBall xBox.radBall yBox.radBall,
      At := ja.At.toBall xBox.radBall yBox.radBall, Bt := ja.Bt.toBall xBox.radBall yBox.radBall,
      Ct := ja.Ct.toBall xBox.radBall yBox.radBall, K := KB }
  have hrx0 : 0 ≤ xBox.rad := by unfold B48.rad; positivity
  have hry0 : 0 ≤ yBox.rad := by unfold B48.rad; positivity
  obtain ⟨hrhoA, hrxA, hryA, hAtA, hBtA, hCtA, _⟩ :=
    Aff2_evalEllJetAff2_48 hc.hsb (Bmem48_midBall xBox) (Bmem48_midBall yBox)
      (Bmem48_radBall xBox) (Bmem48_radBall yBox) hrx0 hry0
  have hmem_toBall : ∀ {aF : B48.Aff2} {f : ℝ → ℝ → ℝ},
      Aff2Mem xBox.rad yBox.rad xBox.mid yBox.mid aF f →
      ∀ {x y : ℝ}, Bmem48 xBox x → Bmem48 yBox y →
        Bmem48 (aF.toBall xBox.radBall yBox.radBall) (f x y) := by
    intro aF f haF x y hx hy hok
    have hok' := hok; rw [B48.Aff2.toBall, B48_mk_ok, Bool.and_eq_true] at hok'
    have htr_ok := hok'.2; rw [B48.Aff2.totRad, B48.Aff2.linRad] at htr_ok
    simp only [B48_upperBall_ok, B48_add_ok, B48_mul_ok, B48_radBall_ok, B48_absMax_ok, Bool.and_eq_true] at htr_ok
    have hdx : |x - xBox.mid| ≤ xBox.rad := hx htr_ok.1.1.2
    have hdy : |y - yBox.mid| ≤ yBox.rad := hy htr_ok.1.2.2
    have h := Aff2_toBall_sound (Bmem48_radBall xBox) (Bmem48_radBall yBox) hrx0 hry0 haF hdx hdy hok
    rwa [add_sub_cancel, add_sub_cancel] at h
  have hjb : EllJetXY48Mem sp xBox yBox jb :=
    { jet := fun hx hy => ⟨hmem_toBall hrhoA hx hy, hmem_toBall hrxA hx hy, hmem_toBall hryA hx hy,
        hmem_toBall hAtA hx hy, hmem_toBall hBtA hx hy, hmem_toBall hCtA hx hy⟩
      K_of_rho := fun {x y ρ} hx hy hρ => by
        unfold ellKOfRho
        have hr2 := Bmem48_sq hρ; have hs2 := Bmem48_sub Bmem48_one hr2; have hinvS2 := Bmem48_inv hs2
        have h := Bmem48_mul (Bmem48_sub (Bmem48_sub (Bmem48_mul hρ hs2) (Bmem48_mul hρ (Bmem48_add (Bmem48_sq hx) (Bmem48_sq hy))))
          (Bmem48_mul (Bmem48_add Bmem48_one hr2) (Bmem48_mul hx hy))) (Bmem48_sq hinvS2)
        rwa [inv_pow, ← div_eq_mul_inv, show (1 + ρ ^ 2) * (x * y) = (1 + ρ ^ 2) * x * y by ring] at h }
  exact checkConeCSFromJet48_sound hc hjb hdxHi hdyHi hchk hh0 hl0 hsum hap ham hbp hbm
    hxBox_lo hxBox_hi hyBox_lo hyBox_hi hxCone_eq hyCone_eq hdx_le hdy_le

theorem checkLeafConeCS48_sound {ctx : EllCtx48} {sp : EllSpec} {signKNeg : Bool}
    (hc : EllCtx48Valid ctx sp signKNeg) {useAff : Bool}
    {b : Box4Q} {iuml iuph ivml ivph : Nat}
    (hchk : checkLeafConeCS48 ctx useAff b iuml iuph ivml ivph = true)
    {a b_ h l : ℝ} (hh0 : 0 ≤ h) (hl0 : 0 ≤ l) (hsum : a + b_ ≤ 1)
    (hmem : InBox4Q b (a + h) (a - h) (b_ + l) (b_ - l)) :
    0 ≤ twoPtOp sp.r (ellPhiTilde sp) a b_ h (if signKNeg then -l else l) := by
  unfold checkLeafConeCS48 at hchk
  cases hbd : (qLt (0, 1) b.uml && qLt b.uph (1, 1) && qLt (0, 1) b.vml && qLt b.vph (1, 1))
  · simp [hbd] at hchk
  · rw [hbd] at hchk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    cases h1 : lookupPpf48 ctx.ppfTbl iuml b.uml with | none => simp [h1] at hchk | some xLo =>
    cases h2 : lookupPpf48 ctx.ppfTbl iuph b.uph with | none => simp [h1, h2] at hchk | some xHi =>
    cases h3 : lookupPpf48 ctx.ppfTbl ivml b.vml with | none => simp [h1, h2, h3] at hchk | some yLo =>
    cases h4 : lookupPpf48 ctx.ppfTbl ivph b.vph with | none => simp [h1, h2, h3, h4] at hchk | some yHi =>
    simp only [h1, h2, h3, h4] at hchk
    obtain ⟨huml0, huml1, hxLo⟩ := lookupPpf48_sound hc.hppf h1
    obtain ⟨huph0, huph1, hxHi⟩ := lookupPpf48_sound hc.hppf h2
    obtain ⟨hvml0, hvml1, hyLo⟩ := lookupPpf48_sound hc.hppf h3
    obtain ⟨hvph0, hvph1, hyHi⟩ := lookupPpf48_sound hc.hppf h4
    obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := hmem
    have hap : a + h ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le huml0 (by linarith), lt_of_le_of_lt m2 huph1⟩
    have ham : a - h ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le huml0 m3, lt_of_le_of_lt (by linarith) huph1⟩
    have hbp : b_ + l ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hvml0 (by linarith), lt_of_le_of_lt m6 hvph1⟩
    have hbm : b_ - l ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hvml0 m7, lt_of_le_of_lt (by linarith) hvph1⟩
    have hinv_mono : ∀ {u₁ u₂ : ℝ}, 0 < u₁ → u₂ < 1 → u₁ ≤ u₂ → gaussInv u₁ ≤ gaussInv u₂ :=
      fun hu₁ hu₂ hle => strictMonoOn_gaussInv.monotoneOn ⟨hu₁, lt_of_le_of_lt hle hu₂⟩ ⟨lt_of_lt_of_le hu₁ hle, hu₂⟩ hle
    have hx_lo_le := hinv_mono huml0 ham.2 m3; have hx_hi_le := hinv_mono hap.1 huph1 m2
    have hx_mid := hinv_mono ham.1 hap.2 (by linarith)
    have hy_lo_le := hinv_mono hvml0 hbm.2 m7; have hy_hi_le := hinv_mono hbp.1 hvph1 m6
    have hy_mid := hinv_mono hbm.1 hbp.2 (by linarith)
    have hxBox_lo := Bmem48_hull_between hxLo hxHi hx_lo_le (le_trans hx_mid hx_hi_le)
    have hxBox_hi := Bmem48_hull_between hxLo hxHi (le_trans hx_lo_le hx_mid) hx_hi_le
    have hyBox_lo := Bmem48_hull_between hyLo hyHi hy_lo_le (le_trans hy_mid hy_hi_le)
    have hyBox_hi := Bmem48_hull_between hyLo hyHi (le_trans hy_lo_le hy_mid) hy_hi_le
    set dxB := B48.scalePow2 (B48.sub xHi.upperBall xLo.lowerBall) (-1)
    set dyB := B48.scalePow2 (B48.sub yHi.upperBall yLo.lowerBall) (-1)
    have hnn_xy : B48.nonneg dxB.upperBall = true ∧ B48.nonneg dyB.upperBall = true := by
      cases useAff <;> simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      · unfold checkConeCSCore48 checkConeCSFromJet48 at hchk; dsimp only at hchk
        cases h : (B48.nonneg dxB.upperBall && B48.nonneg dyB.upperBall)
        · rw [h] at hchk; simp at hchk
        · exact Bool.and_eq_true_iff.mp h
      · unfold checkConeCSAff2Core48 checkConeCSFromJet48 at hchk; dsimp only at hchk
        cases h : (B48.nonneg dxB.upperBall && B48.nonneg dyB.upperBall)
        · rw [h] at hchk; simp at hchk
        · exact Bool.and_eq_true_iff.mp h
    have hdx_ok : dxB.ok = true := by have h := B48_nonneg_ok hnn_xy.1; rwa [B48_upperBall_ok] at h
    have hdy_ok : dyB.ok = true := by have h := B48_nonneg_ok hnn_xy.2; rwa [B48_upperBall_ok] at h
    have hdx_sub := hdx_ok; rw [B48_scalePow2_ok, B48_sub_ok, Bool.and_eq_true, B48_upperBall_ok, B48_lowerBall_ok] at hdx_sub
    have hdy_sub := hdy_ok; rw [B48_scalePow2_ok, B48_sub_ok, Bool.and_eq_true, B48_upperBall_ok, B48_lowerBall_ok] at hdy_sub
    have hdx_mem : Bmem48 dxB ((xHi.ubOf - xLo.lbOf) / 2) := by
      have h := Bmem48_scalePow2 (Bmem48_sub (Bmem48_upperBall xHi) (Bmem48_lowerBall xLo)) (-1)
      rwa [show (xHi.ubOf - xLo.lbOf) * (2 : ℝ) ^ (-1 : ℤ) = (xHi.ubOf - xLo.lbOf) / 2 by norm_num; ring] at h
    have hdy_mem : Bmem48 dyB ((yHi.ubOf - yLo.lbOf) / 2) := by
      have h := Bmem48_scalePow2 (Bmem48_sub (Bmem48_upperBall yHi) (Bmem48_lowerBall yLo)) (-1)
      rwa [show (yHi.ubOf - yLo.lbOf) * (2 : ℝ) ^ (-1 : ℤ) = (yHi.ubOf - yLo.lbOf) / 2 by norm_num; ring] at h
    have hdx_ub : (gaussInv (a + h) - gaussInv (a - h)) / 2 ≤ dxB.ubOf := by
      linarith [B48_le_ubOf_of_Bmem48 hdx_mem hdx_ok, B48_le_ubOf_of_Bmem48 hxHi hdx_sub.1, B48_lbOf_le_of_Bmem48 hxLo hdx_sub.2]
    have hdy_ub : (gaussInv (b_ + l) - gaussInv (b_ - l)) / 2 ≤ dyB.ubOf := by
      linarith [B48_le_ubOf_of_Bmem48 hdy_mem hdy_ok, B48_le_ubOf_of_Bmem48 hyHi hdy_sub.1, B48_lbOf_le_of_Bmem48 hyLo hdy_sub.2]
    cases useAff <;> simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    · exact checkConeCSCore48_sound hc (Bmem48_upperBall dxB) (Bmem48_upperBall dyB) hchk
        hh0 hl0 hsum hap ham hbp hbm hxBox_lo hxBox_hi hyBox_lo hyBox_hi
        (fun _ hx => hx) (fun _ hy => hy) hdx_ub hdy_ub
    · exact checkConeCSAff2Core48_sound hc (Bmem48_upperBall dxB) (Bmem48_upperBall dyB) hchk
        hh0 hl0 hsum hap ham hbp hbm hxBox_lo hxBox_hi hyBox_lo hyBox_hi
        (fun _ hx => hx) (fun _ hy => hy) hdx_ub hdy_ub

end YuQ9.Ell

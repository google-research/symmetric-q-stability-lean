/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Ell.EllTwoPtRules

/-!
# `YuQ9.Ell.EllTwoPtSound`: Soundness of Rules 4–5 (`t2`, `lip`), Trees, Shards, and `TwoPointValid`

Part 2 of the formal soundness proof for `YuQ9.Ell.EllTwoPtEval`:
1. **Rule 4 (`t2`)**: 1D Taylor-2 remainder (`taylor2_Icc`), 4×4 exact Cholesky (`cholesky4_sound`),
   forward-substitution norm² (`solveLNorm2_sound`), completing-the-square lower bound
   (`taylor2Lower4_sound`), `buildHess4_sound`, and `checkLeafT2_sound`.
2. **Rule 5 (`lip`)**: Baumann coordinate selector (`baumannCoord_sound`) and `checkLeafLip_sound`.
3. **2D & 4D Tree and Shard Soundness**: `checkEll2DTree_sound`, `checkEll2DShard_sound`,
   `checkEll4DTree_sound`, `checkEll4DShard_sound`.
4. **Exact 8-Fold Symmetry Reduction & Headline Theorem**:
   `twoPtOp_ellPhiTilde_of_canonical` and `twoPointValid_ellPhiTilde_of_cover`.
-/

namespace YuQ9.Ell

open Set Filter YuHalf.Cert
open scoped Topology

/-! ## 1. Rule 4 (`t2`): 1D Taylor-2 Remainder & 4×4 Cholesky Completing-the-Square -/

/-- Exact 1D Taylor-2 Lagrange remainder on `[0, 1]`:
if `φ` is `C²` on `[0, 1]`, then `∃ ξ ∈ (0, 1)` with `φ 1 = φ 0 + φ' 0 + (1 / 2) * φ'' ξ`. -/
theorem taylor2_Icc {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t) :
    ∃ ξ ∈ Ioo (0 : ℝ) 1, φ 1 = φ 0 + φ' 0 + (1 / 2) * φ'' ξ := by
  set C := φ 1 - φ 0 - φ' 0
  let ψ : ℝ → ℝ := fun t => φ 1 - φ t - (1 - t) * φ' t - (1 - t) ^ 2 * C
  have hψ0 : ψ 0 = 0 := by dsimp [ψ, C]; ring
  have hψ1 : ψ 1 = 0 := by dsimp [ψ]; ring
  have hψ_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ ((1 - t) * (2 * C - φ'' t)) t := fun t ht => by
    have h1mt : HasDerivAt (fun s => 1 - s) (-1) t := by simpa using (hasDerivAt_id t).const_sub 1
    have hprod : HasDerivAt (fun s => (1 - s) * φ' s) ((-1) * φ' t + (1 - t) * φ'' t) t :=
      h1mt.mul (hφ' t ht)
    have hsq : HasDerivAt (fun s => (1 - s) ^ 2) (-2 * (1 - t)) t := by
      have h := (hasDerivAt_pow 2 (1 - t)).comp t h1mt
      exact h.congr_deriv (by norm_num)
    have hlast : HasDerivAt (fun s => (1 - s) ^ 2 * C) ((-2 * (1 - t)) * C) t := hsq.mul_const C
    exact ((((hasDerivAt_const t (φ 1)).sub (hφ t ht)).sub hprod).sub hlast).congr_deriv (by ring)
  obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope ψ (fun t => (1 - t) * (2 * C - φ'' t))
    (by norm_num : (0 : ℝ) < 1)
    (fun t ht => (hψ_d t ht).continuousAt.continuousWithinAt)
    (fun t ht => hψ_d t ⟨ht.1.le, ht.2.le⟩)
  rw [hψ1, hψ0, sub_self, zero_div] at hmv
  have h1mξ : 1 - ξ ≠ 0 := by linarith [hξ.2]
  have h2C : 2 * C - φ'' ξ = 0 := (mul_eq_zero.mp hmv).resolve_left h1mξ
  exact ⟨ξ, hξ, by dsimp [C] at h2C; linarith⟩

/-- Membership of a real symmetric 4×4 matrix in `S : Sym4`. -/
def Sym4Mem (S : Sym4) (s00 s10 s11 s20 s21 s22 s30 s31 s32 s33 : ℝ) : Prop :=
  Bmem S.m00 s00 ∧ Bmem S.m10 s10 ∧ Bmem S.m11 s11 ∧
  Bmem S.m20 s20 ∧ Bmem S.m21 s21 ∧ Bmem S.m22 s22 ∧
  Bmem S.m30 s30 ∧ Bmem S.m31 s31 ∧ Bmem S.m32 s32 ∧ Bmem S.m33 s33

/-- Exact 4×4 quadratic form `u^T S u`. -/
def quad4 (s00 s10 s11 s20 s21 s22 s30 s31 s32 s33 u0 u1 u2 u3 : ℝ) : ℝ :=
  s00 * u0 ^ 2 + 2 * s10 * u1 * u0 + s11 * u1 ^ 2 +
  2 * s20 * u2 * u0 + 2 * s21 * u2 * u1 + s22 * u2 ^ 2 +
  2 * s30 * u3 * u0 + 2 * s31 * u3 * u1 + 2 * s32 * u3 * u2 + s33 * u3 ^ 2

/-- Membership of a real lower-triangular 4×4 Cholesky factor in `L : Chol4`. -/
def Chol4Mem (L : Chol4) (l00 l10 l11 l20 l21 l22 l30 l31 l32 l33 : ℝ) : Prop :=
  Bmem L.l00 l00 ∧ Bmem L.l10 l10 ∧ Bmem L.l11 l11 ∧
  Bmem L.l20 l20 ∧ Bmem L.l21 l21 ∧ Bmem L.l22 l22 ∧
  Bmem L.l30 l30 ∧ Bmem L.l31 l31 ∧ Bmem L.l32 l32 ∧ Bmem L.l33 l33

private def cholK3 (l00 l10 l11 l20 l21 l22 l30 l31 l32 d33 : B) : Option Chol4 :=
  if !B.pos d33 then none
  else
    let l33 := B.sqrt d33
    some { l00, l10, l11, l20, l21, l22, l30, l31, l32, l33 }

private def cholK2 (S : Sym4) (l00 l10 l11 l20 l21 d22 : B) : Option Chol4 :=
  if !B.pos d22 then none
  else
    let l22 := B.sqrt d22
    let l30 := B.div S.m30 l00
    let l31 := B.div (B.sub S.m31 (B.mul l30 l10)) l11
    let l32 := B.div (B.sub (B.sub S.m32 (B.mul l30 l20)) (B.mul l31 l21)) l22
    let d33 := B.sub (B.sub (B.sub S.m33 (B.sq l30)) (B.sq l31)) (B.sq l32)
    cholK3 l00 l10 l11 l20 l21 l22 l30 l31 l32 d33

private def cholK1 (S : Sym4) (l00 l10 d11 : B) : Option Chol4 :=
  if !B.pos d11 then none
  else
    let l11 := B.sqrt d11
    let l20 := B.div S.m20 l00
    let l21 := B.div (B.sub S.m21 (B.mul l20 l10)) l11
    let d22 := B.sub (B.sub S.m22 (B.sq l20)) (B.sq l21)
    cholK2 S l00 l10 l11 l20 l21 d22

private lemma cholesky4_eq_K1 (S : Sym4) :
    cholesky4 S =
      if !B.pos S.m00 then none
      else
        let l00 := B.sqrt S.m00
        let l10 := B.div S.m10 l00
        let d11 := B.sub S.m11 (B.sq l10)
        cholK1 S l00 l10 d11 := rfl

private lemma cholK3_sound {L : Chol4} {l00B l10B l11B l20B l21B l22B l30B l31B l32B d33B : B}
    {l00 l10 l11 l20 l21 l22 l30 l31 l32 d33 : ℝ}
    (h00 : Bmem l00B l00) (h10 : Bmem l10B l10) (h11 : Bmem l11B l11)
    (h20 : Bmem l20B l20) (h21 : Bmem l21B l21) (h22 : Bmem l22B l22)
    (h30 : Bmem l30B l30) (h31 : Bmem l31B l31) (h32 : Bmem l32B l32) (hd33 : Bmem d33B d33)
    (hchk : cholK3 l00B l10B l11B l20B l21B l22B l30B l31B l32B d33B = some L) :
    ∃ l33 : ℝ, 0 < l33 ∧ l33 ^ 2 = d33 ∧
      Chol4Mem L l00 l10 l11 l20 l21 l22 l30 l31 l32 l33 := by
  unfold cholK3 at hchk
  cases hp : B.pos d33B with
  | false => simp [hp] at hchk
  | true =>
    simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    injection hchk with hL; subst hL
    have hd_pos : 0 < d33 := B.pos_sound hp hd33
    exact ⟨Real.sqrt d33, Real.sqrt_pos.mpr hd_pos, Real.sq_sqrt hd_pos.le,
      ⟨h00, h10, h11, h20, h21, h22, h30, h31, h32, Bmem_sqrt hd33⟩⟩

private lemma cholK2_sound {S : Sym4} {L : Chol4} {l00B l10B l11B l20B l21B d22B : B}
    {l00 l10 l11 l20 l21 d22 s30 s31 s32 s33 : ℝ}
    (h00 : Bmem l00B l00) (h10 : Bmem l10B l10) (h11 : Bmem l11B l11)
    (h20 : Bmem l20B l20) (h21 : Bmem l21B l21) (hd22 : Bmem d22B d22)
    (hs30 : Bmem S.m30 s30) (hs31 : Bmem S.m31 s31) (hs32 : Bmem S.m32 s32) (hs33 : Bmem S.m33 s33)
    (hchk : cholK2 S l00B l10B l11B l20B l21B d22B = some L) :
    ∃ l22 l30 l31 l32 l33 : ℝ,
      0 < l22 ∧ 0 < l33 ∧
      l22 ^ 2 = d22 ∧ l30 = s30 / l00 ∧ l31 = (s31 - l30 * l10) / l11 ∧
      l32 = (s32 - l30 * l20 - l31 * l21) / l22 ∧
      l33 ^ 2 = s33 - l30 ^ 2 - l31 ^ 2 - l32 ^ 2 ∧
      Chol4Mem L l00 l10 l11 l20 l21 l22 l30 l31 l32 l33 := by
  unfold cholK2 at hchk
  cases hp : B.pos d22B with
  | false => simp [hp] at hchk
  | true =>
    simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    have hd_pos : 0 < d22 := B.pos_sound hp hd22
    set l22 := Real.sqrt d22
    have hl22_pos : 0 < l22 := Real.sqrt_pos.mpr hd_pos
    have hl22B := Bmem_sqrt hd22
    set l30 := s30 / l00
    have hl30B := Bmem_div hs30 h00
    set l31 := (s31 - l30 * l10) / l11
    have hl31B := Bmem_div (Bmem_sub hs31 (Bmem_mul hl30B h10)) h11
    set l32 := (s32 - l30 * l20 - l31 * l21) / l22
    have hl32B := Bmem_div (Bmem_sub (Bmem_sub hs32 (Bmem_mul hl30B h20)) (Bmem_mul hl31B h21)) hl22B
    set d33 := s33 - l30 ^ 2 - l31 ^ 2 - l32 ^ 2
    have hd33B := Bmem_sub (Bmem_sub (Bmem_sub hs33 (Bmem_sq hl30B)) (Bmem_sq hl31B)) (Bmem_sq hl32B)
    obtain ⟨l33, hl33_pos, hl33_sq, hL⟩ :=
      cholK3_sound h00 h10 h11 h20 h21 hl22B hl30B hl31B hl32B hd33B hchk
    exact ⟨l22, l30, l31, l32, l33, hl22_pos, hl33_pos, Real.sq_sqrt hd_pos.le,
      rfl, rfl, rfl, hl33_sq, hL⟩

private lemma cholK1_sound {S : Sym4} {L : Chol4} {l00B l10B d11B : B}
    {l00 l10 d11 s20 s21 s22 s30 s31 s32 s33 : ℝ}
    (h00 : Bmem l00B l00) (h10 : Bmem l10B l10) (hd11 : Bmem d11B d11)
    (hs20 : Bmem S.m20 s20) (hs21 : Bmem S.m21 s21) (hs22 : Bmem S.m22 s22)
    (hs30 : Bmem S.m30 s30) (hs31 : Bmem S.m31 s31) (hs32 : Bmem S.m32 s32) (hs33 : Bmem S.m33 s33)
    (hchk : cholK1 S l00B l10B d11B = some L) :
    ∃ l11 l20 l21 l22 l30 l31 l32 l33 : ℝ,
      0 < l11 ∧ 0 < l22 ∧ 0 < l33 ∧
      l11 ^ 2 = d11 ∧ l20 = s20 / l00 ∧ l21 = (s21 - l20 * l10) / l11 ∧
      l22 ^ 2 = s22 - l20 ^ 2 - l21 ^ 2 ∧
      l30 = s30 / l00 ∧ l31 = (s31 - l30 * l10) / l11 ∧
      l32 = (s32 - l30 * l20 - l31 * l21) / l22 ∧
      l33 ^ 2 = s33 - l30 ^ 2 - l31 ^ 2 - l32 ^ 2 ∧
      Chol4Mem L l00 l10 l11 l20 l21 l22 l30 l31 l32 l33 := by
  unfold cholK1 at hchk
  cases hp : B.pos d11B with
  | false => simp [hp] at hchk
  | true =>
    simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    have hd_pos : 0 < d11 := B.pos_sound hp hd11
    set l11 := Real.sqrt d11
    have hl11_pos : 0 < l11 := Real.sqrt_pos.mpr hd_pos
    have hl11B := Bmem_sqrt hd11
    set l20 := s20 / l00
    have hl20B := Bmem_div hs20 h00
    set l21 := (s21 - l20 * l10) / l11
    have hl21B := Bmem_div (Bmem_sub hs21 (Bmem_mul hl20B h10)) hl11B
    set d22 := s22 - l20 ^ 2 - l21 ^ 2
    have hd22B := Bmem_sub (Bmem_sub hs22 (Bmem_sq hl20B)) (Bmem_sq hl21B)
    obtain ⟨l22, l30, l31, l32, l33, hl22_pos, hl33_pos, hl22_sq, e30, e31, e32, hl33_sq, hL⟩ :=
      cholK2_sound h00 h10 hl11B hl20B hl21B hd22B hs30 hs31 hs32 hs33 hchk
    exact ⟨l11, l20, l21, l22, l30, l31, l32, l33, hl11_pos, hl22_pos, hl33_pos,
      Real.sq_sqrt hd_pos.le, rfl, rfl, hl22_sq, e30, e31, e32, hl33_sq, hL⟩

/-- Soundness of exact 4×4 ball Cholesky `cholesky4`. -/
theorem cholesky4_sound {S : Sym4} {L : Chol4} {s00 s10 s11 s20 s21 s22 s30 s31 s32 s33 : ℝ}
    (hS : Sym4Mem S s00 s10 s11 s20 s21 s22 s30 s31 s32 s33)
    (hchk : cholesky4 S = some L) :
    ∃ l00 l10 l11 l20 l21 l22 l30 l31 l32 l33 : ℝ,
      0 < l00 ∧ 0 < l11 ∧ 0 < l22 ∧ 0 < l33 ∧
      Chol4Mem L l00 l10 l11 l20 l21 l22 l30 l31 l32 l33 ∧
      ∀ u0 u1 u2 u3 : ℝ,
        quad4 s00 s10 s11 s20 s21 s22 s30 s31 s32 s33 u0 u1 u2 u3 =
          (l00 * u0 + l10 * u1 + l20 * u2 + l30 * u3) ^ 2 +
          (l11 * u1 + l21 * u2 + l31 * u3) ^ 2 +
          (l22 * u2 + l32 * u3) ^ 2 +
          (l33 * u3) ^ 2 := by
  obtain ⟨hs00, hs10, hs11, hs20, hs21, hs22, hs30, hs31, hs32, hs33⟩ := hS
  rw [cholesky4_eq_K1] at hchk
  cases hp0 : B.pos S.m00 with
  | false => simp [hp0] at hchk
  | true =>
    simp only [hp0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    have hs00_pos : 0 < s00 := B.pos_sound hp0 hs00
    set l00 := Real.sqrt s00
    have hl00_pos : 0 < l00 := Real.sqrt_pos.mpr hs00_pos
    have hl00_sq : l00 ^ 2 = s00 := Real.sq_sqrt hs00_pos.le
    have hl00B := Bmem_sqrt hs00
    set l10 := s10 / l00
    have hl10B := Bmem_div hs10 hl00B
    set d11 := s11 - l10 ^ 2
    have hd11B := Bmem_sub hs11 (Bmem_sq hl10B)
    obtain ⟨l11, l20, l21, l22, l30, l31, l32, l33, hl11_pos, hl22_pos, hl33_pos,
      hl11_sq, hl20, hl21, hl22_sq, hl30, hl31, hl32, hl33_sq, hL⟩ :=
      cholK1_sound hl00B hl10B hd11B hs20 hs21 hs22 hs30 hs31 hs32 hs33 hchk
    refine ⟨l00, l10, l11, l20, l21, l22, l30, l31, l32, l33,
      hl00_pos, hl11_pos, hl22_pos, hl33_pos, hL, fun u0 u1 u2 u3 => ?_⟩
    unfold quad4
    have e10 : l10 * l00 = s10 := div_mul_cancel₀ s10 hl00_pos.ne'
    have e20 : l20 * l00 = s20 := by rw [hl20]; exact div_mul_cancel₀ s20 hl00_pos.ne'
    have e21 : l21 * l11 = s21 - l20 * l10 := by rw [hl21]; exact div_mul_cancel₀ _ hl11_pos.ne'
    have e30 : l30 * l00 = s30 := by rw [hl30]; exact div_mul_cancel₀ s30 hl00_pos.ne'
    have e31 : l31 * l11 = s31 - l30 * l10 := by rw [hl31]; exact div_mul_cancel₀ _ hl11_pos.ne'
    have e32 : l32 * l22 = s32 - l30 * l20 - l31 * l21 := by rw [hl32]; exact div_mul_cancel₀ _ hl22_pos.ne'
    linear_combination -(u0 ^ 2) * hl00_sq - (2 * u1 * u0) * e10 - (u1 ^ 2) * hl11_sq -
      (2 * u2 * u0) * e20 - (2 * u2 * u1) * e21 - (u2 ^ 2) * hl22_sq -
      (2 * u3 * u0) * e30 - (2 * u3 * u1) * e31 - (2 * u3 * u2) * e32 - (u3 ^ 2) * hl33_sq

private def taylor2Lower4K (muB radSumB : B) (gtB : Vec4) (Smu : Sym4) : B :=
  match cholesky4 Smu with
  | none => ⟨0, 0, false⟩
  | some L =>
    let n2 := solveLNorm2 L gtB
    B.sub (B.sub (B.neg (B.scalePow2 n2 (-1))) (B.scalePow2 muB 1)) (B.scalePow2 radSumB (-1))

private lemma taylor2Lower4K_def (muB radSumB : B) (gtB : Vec4) (Smu : Sym4) :
    taylor2Lower4K muB radSumB gtB Smu =
      match cholesky4 Smu with
      | none => ⟨0, 0, false⟩
      | some L =>
        let n2 := solveLNorm2 L gtB
        B.sub (B.sub (B.neg (B.scalePow2 n2 (-1))) (B.scalePow2 muB 1)) (B.scalePow2 radSumB (-1)) := rfl

private lemma taylor2Lower4_eq_K (g : Vec4) (H : Sym4) (r : Vec4) (mu : B) :
    taylor2Lower4 g H r mu =
      if !B.nonneg mu then ⟨0, 0, false⟩
      else
        let midB := fun a : B => (⟨a.M, 0, a.ok⟩ : B)
        let radB := fun a : B => (⟨Nat.add B.cO a.R, 0, a.ok⟩ : B)
        let s00 := B.mul (B.sq r.v0) (midB H.m00)
        let s10 := B.mul (B.mul r.v1 r.v0) (midB H.m10)
        let s11 := B.mul (B.sq r.v1) (midB H.m11)
        let s20 := B.mul (B.mul r.v2 r.v0) (midB H.m20)
        let s21 := B.mul (B.mul r.v2 r.v1) (midB H.m21)
        let s22 := B.mul (B.sq r.v2) (midB H.m22)
        let s30 := B.mul (B.mul r.v3 r.v0) (midB H.m30)
        let s31 := B.mul (B.mul r.v3 r.v1) (midB H.m31)
        let s32 := B.mul (B.mul r.v3 r.v2) (midB H.m32)
        let s33 := B.mul (B.sq r.v3) (midB H.m33)
        let rDiag := B.add (B.add (B.mul (B.sq r.v0) (radB H.m00)) (B.mul (B.sq r.v1) (radB H.m11)))
          (B.add (B.mul (B.sq r.v2) (radB H.m22)) (B.mul (B.sq r.v3) (radB H.m33)))
        let rOff := B.add
          (B.add (B.mul (B.mul r.v1 r.v0) (radB H.m10)) (B.mul (B.mul r.v2 r.v0) (radB H.m20)))
          (B.add
            (B.add (B.mul (B.mul r.v2 r.v1) (radB H.m21)) (B.mul (B.mul r.v3 r.v0) (radB H.m30)))
            (B.add (B.mul (B.mul r.v3 r.v1) (radB H.m31)) (B.mul (B.mul r.v3 r.v2) (radB H.m32))))
        let radSum := B.add rDiag (B.scalePow2 rOff 1)
        let gt : Vec4 :=
          { v0 := B.mul g.v0 r.v0, v1 := B.mul g.v1 r.v1,
            v2 := B.mul g.v2 r.v2, v3 := B.mul g.v3 r.v3 }
        let Smu : Sym4 :=
          { m00 := B.add s00 mu, m10 := s10, m11 := B.add s11 mu,
            m20 := s20, m21 := s21, m22 := B.add s22 mu,
            m30 := s30, m31 := s31, m32 := s32, m33 := B.add s33 mu }
        taylor2Lower4K mu radSum gt Smu := by
  unfold taylor2Lower4
  split_ifs
  · rfl
  · exact (taylor2Lower4K_def _ _ _ _).symm

private lemma solveLNorm2_sound {L : Chol4} {gtB : Vec4}
    {l00 l10 l11 l20 l21 l22 l30 l31 l32 l33 gt0 gt1 gt2 gt3 : ℝ}
    (hL : Chol4Mem L l00 l10 l11 l20 l21 l22 l30 l31 l32 l33)
    (hgt0 : Bmem gtB.v0 gt0) (hgt1 : Bmem gtB.v1 gt1) (hgt2 : Bmem gtB.v2 gt2) (hgt3 : Bmem gtB.v3 gt3) :
    let z0 := gt0 / l00
    let z1 := (gt1 - l10 * z0) / l11
    let z2 := (gt2 - l20 * z0 - l21 * z1) / l22
    let z3 := (gt3 - l30 * z0 - l31 * z1 - l32 * z2) / l33
    Bmem (solveLNorm2 L gtB) (z0 ^ 2 + z1 ^ 2 + (z2 ^ 2 + z3 ^ 2)) := by
  dsimp only
  unfold solveLNorm2
  have hz0 := Bmem_div hgt0 hL.1
  have hz1 := Bmem_div (Bmem_sub hgt1 (Bmem_mul hL.2.1 hz0)) hL.2.2.1
  have hz2 := Bmem_div (Bmem_sub (Bmem_sub hgt2 (Bmem_mul hL.2.2.2.1 hz0))
    (Bmem_mul hL.2.2.2.2.1 hz1)) hL.2.2.2.2.2.1
  have hz3 := Bmem_div (Bmem_sub (Bmem_sub (Bmem_sub hgt3 (Bmem_mul hL.2.2.2.2.2.2.1 hz0))
    (Bmem_mul hL.2.2.2.2.2.2.2.1 hz1)) (Bmem_mul hL.2.2.2.2.2.2.2.2.1 hz2)) hL.2.2.2.2.2.2.2.2.2
  exact Bmem_add (Bmem_add (Bmem_sq hz0) (Bmem_sq hz1)) (Bmem_add (Bmem_sq hz2) (Bmem_sq hz3))

private lemma taylor2Lower4K_sound {H : Sym4} {muB radSumB : B} {gtB : Vec4} {Smu : Sym4}
    {g0 g1 g2 g3 r0 r1 r2 r3 μ radSumR : ℝ}
    (hμ0 : 0 ≤ μ)
    (hr0 : 0 ≤ r0) (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2) (hr3 : 0 ≤ r3)
    (hμ : Bmem muB μ)
    (hradSumB : Bmem radSumB radSumR)
    (hradSum_ok : radSumB.ok = true →
      H.m00.ok = true ∧ H.m10.ok = true ∧ H.m11.ok = true ∧
      H.m20.ok = true ∧ H.m21.ok = true ∧ H.m22.ok = true ∧
      H.m30.ok = true ∧ H.m31.ok = true ∧ H.m32.ok = true ∧ H.m33.ok = true)
    (hradSum_eq : radSumR =
      r0 * r0 * H.m00.rad + 2 * (r1 * r0 * H.m10.rad) + r1 * r1 * H.m11.rad +
      2 * (r2 * r0 * H.m20.rad) + 2 * (r2 * r1 * H.m21.rad) + r2 * r2 * H.m22.rad +
      2 * (r3 * r0 * H.m30.rad) + 2 * (r3 * r1 * H.m31.rad) + 2 * (r3 * r2 * H.m32.rad) +
      r3 * r3 * H.m33.rad)
    (hgt0 : Bmem gtB.v0 (g0 * r0)) (hgt1 : Bmem gtB.v1 (g1 * r1))
    (hgt2 : Bmem gtB.v2 (g2 * r2)) (hgt3 : Bmem gtB.v3 (g3 * r3))
    (hSmu_mem : Sym4Mem Smu
      (r0 ^ 2 * H.m00.mid + μ) (r1 * r0 * H.m10.mid) (r1 ^ 2 * H.m11.mid + μ)
      (r2 * r0 * H.m20.mid) (r2 * r1 * H.m21.mid) (r2 ^ 2 * H.m22.mid + μ)
      (r3 * r0 * H.m30.mid) (r3 * r1 * H.m31.mid) (r3 * r2 * H.m32.mid) (r3 ^ 2 * H.m33.mid + μ))
    {h00 h10 h11 h20 h21 h22 h30 h31 h32 h33 : ℝ}
    (hH : Sym4Mem H h00 h10 h11 h20 h21 h22 h30 h31 h32 h33)
    {d0 d1 d2 d3 : ℝ} (hd0 : |d0| ≤ r0) (hd1 : |d1| ≤ r1) (hd2 : |d2| ≤ r2) (hd3 : |d3| ≤ r3) :
    ∃ lb : ℝ, Bmem (taylor2Lower4K muB radSumB gtB Smu) lb ∧
      lb ≤ (g0 * d0 + g1 * d1 + g2 * d2 + g3 * d3) +
        (1 / 2) * quad4 h00 h10 h11 h20 h21 h22 h30 h31 h32 h33 d0 d1 d2 d3 := by
  set target := (g0 * d0 + g1 * d1 + g2 * d2 + g3 * d3) +
    (1 / 2) * quad4 h00 h10 h11 h20 h21 h22 h30 h31 h32 h33 d0 d1 d2 d3
  unfold taylor2Lower4K
  cases hchol : cholesky4 Smu with
  | none => exact ⟨target, (fun h => by cases h), le_rfl⟩
  | some L =>
    obtain ⟨l00, l10, l11, l20, l21, l22, l30, l31, l32, l33,
      hl00, hl11, hl22, hl33, hL, hquadL⟩ := cholesky4_sound hSmu_mem hchol
    set gt0 := g0 * r0; set gt1 := g1 * r1; set gt2 := g2 * r2; set gt3 := g3 * r3
    set z0 := gt0 / l00
    set z1 := (gt1 - l10 * z0) / l11
    set z2 := (gt2 - l20 * z0 - l21 * z1) / l22
    set z3 := (gt3 - l30 * z0 - l31 * z1 - l32 * z2) / l33
    set n2R := z0 ^ 2 + z1 ^ 2 + (z2 ^ 2 + z3 ^ 2)
    set lbR := -(n2R / 2) - 2 * μ - radSumR / 2
    have hn2B : Bmem (solveLNorm2 L gtB) n2R := solveLNorm2_sound hL hgt0 hgt1 hgt2 hgt3
    have hlbB : Bmem (B.sub (B.sub (B.neg (B.scalePow2 (solveLNorm2 L gtB) (-1)))
        (B.scalePow2 muB 1)) (B.scalePow2 radSumB (-1))) lbR := by
      have h1 := Bmem_scalePow2 hn2B (-1)
      rw [show n2R * (2 : ℝ) ^ (-1 : Int) = n2R / 2 by norm_num; ring] at h1
      have h2 := Bmem_scalePow2 hμ 1
      rw [show μ * (2 : ℝ) ^ (1 : Int) = 2 * μ by norm_num; ring] at h2
      have h3 := Bmem_scalePow2 hradSumB (-1)
      rw [show radSumR * (2 : ℝ) ^ (-1 : Int) = radSumR / 2 by norm_num; ring] at h3
      exact Bmem_sub (Bmem_sub (Bmem_neg h1) h2) h3
    by_cases hok_rad : radSumB.ok = true
    · refine ⟨lbR, hlbB, ?_⟩
      obtain ⟨k00, k10, k11, k20, k21, k22, k30, k31, k32, k33⟩ := hradSum_ok hok_rad
      obtain ⟨mh00, mh10, mh11, mh20, mh21, mh22, mh30, mh31, mh32, mh33⟩ := hH
      have hex_u : ∀ d r : ℝ, 0 ≤ r → |d| ≤ r → ∃ u : ℝ, |u| ≤ 1 ∧ d = r * u := fun d r hr hd => by
        rcases eq_or_lt_of_le hr with rfl | hrp
        · exact ⟨0, by norm_num, by rw [abs_nonpos_iff.mp hd]; ring⟩
        · exact ⟨d / r, by rw [abs_div, abs_of_pos hrp, div_le_one hrp]; exact hd, (mul_div_cancel₀ d hrp.ne').symm⟩
      obtain ⟨u0, hu0, rfl⟩ := hex_u d0 r0 hr0 hd0
      obtain ⟨u1, hu1, rfl⟩ := hex_u d1 r1 hr1 hd1
      obtain ⟨u2, hu2, rfl⟩ := hex_u d2 r2 hr2 hd2
      obtain ⟨u3, hu3, rfl⟩ := hex_u d3 r3 hr3 hd3
      have hu0sq : u0 ^ 2 ≤ 1 := by nlinarith only [hu0, sq_abs u0, abs_nonneg u0]
      have hu1sq : u1 ^ 2 ≤ 1 := by nlinarith only [hu1, sq_abs u1, abs_nonneg u1]
      have hu2sq : u2 ^ 2 ≤ 1 := by nlinarith only [hu2, sq_abs u2, abs_nonneg u2]
      have hu3sq : u3 ^ 2 ≤ 1 := by nlinarith only [hu3, sq_abs u3, abs_nonneg u3]
      have hgt_eq : gt0 * u0 + gt1 * u1 + gt2 * u2 + gt3 * u3 =
          z0 * (l00 * u0 + l10 * u1 + l20 * u2 + l30 * u3) +
          z1 * (l11 * u1 + l21 * u2 + l31 * u3) +
          z2 * (l22 * u2 + l32 * u3) + z3 * (l33 * u3) := by
        have e0 : z0 * l00 = gt0 := div_mul_cancel₀ _ hl00.ne'
        have e1 : z1 * l11 = gt1 - l10 * z0 := div_mul_cancel₀ _ hl11.ne'
        have e2 : z2 * l22 = gt2 - l20 * z0 - l21 * z1 := div_mul_cancel₀ _ hl22.ne'
        have e3 : z3 * l33 = gt3 - l30 * z0 - l31 * z1 - l32 * z2 := div_mul_cancel₀ _ hl33.ne'
        linear_combination -(u0) * e0 - (u1) * e1 - (u2) * e2 - (u3) * e3
      have hcsq : (gt0 * u0 + gt1 * u1 + gt2 * u2 + gt3 * u3) +
          (1 / 2) * quad4 (r0 ^ 2 * H.m00.mid + μ) (r1 * r0 * H.m10.mid) (r1 ^ 2 * H.m11.mid + μ)
            (r2 * r0 * H.m20.mid) (r2 * r1 * H.m21.mid) (r2 ^ 2 * H.m22.mid + μ)
            (r3 * r0 * H.m30.mid) (r3 * r1 * H.m31.mid) (r3 * r2 * H.m32.mid) (r3 ^ 2 * H.m33.mid + μ)
            u0 u1 u2 u3 ≥ -(n2R / 2) := by
        rw [hgt_eq, hquadL u0 u1 u2 u3]
        have hid : (z0 * (l00 * u0 + l10 * u1 + l20 * u2 + l30 * u3) +
            z1 * (l11 * u1 + l21 * u2 + l31 * u3) +
            z2 * (l22 * u2 + l32 * u3) + z3 * (l33 * u3)) +
            (1 / 2) * ((l00 * u0 + l10 * u1 + l20 * u2 + l30 * u3) ^ 2 +
            (l11 * u1 + l21 * u2 + l31 * u3) ^ 2 +
            (l22 * u2 + l32 * u3) ^ 2 + (l33 * u3) ^ 2) + n2R / 2 =
            (1 / 2) * ((l00 * u0 + l10 * u1 + l20 * u2 + l30 * u3 + z0) ^ 2 +
            (l11 * u1 + l21 * u2 + l31 * u3 + z1) ^ 2 +
            (l22 * u2 + l32 * u3 + z2) ^ 2 + (l33 * u3 + z3) ^ 2) := by dsimp [n2R]; ring
        linarith only [hid, sq_nonneg (l00 * u0 + l10 * u1 + l20 * u2 + l30 * u3 + z0),
          sq_nonneg (l11 * u1 + l21 * u2 + l31 * u3 + z1),
          sq_nonneg (l22 * u2 + l32 * u3 + z2), sq_nonneg (l33 * u3 + z3)]
      have hrad_term : ∀ {a : B} {h ri rj ui uj : ℝ}, Bin a h → 0 ≤ ri → 0 ≤ rj → |ui| ≤ 1 → |uj| ≤ 1 →
          -(ri * rj * a.rad) ≤ (h - a.mid) * (ri * ui) * (rj * uj) := fun {a h ri rj ui uj} ha hri hrj hui huj => by
        have h1 : |(h - a.mid) * (ri * ui) * (rj * uj)| ≤ ri * rj * a.rad := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hri, abs_of_nonneg hrj]
          have h2 : |h - a.mid| ≤ a.rad := ha
          have h3 : |ui| * |uj| ≤ 1 := by nlinarith only [hui, huj, abs_nonneg ui, abs_nonneg uj]
          have h4 : |h - a.mid| * (ri * |ui|) * (rj * |uj|) = |h - a.mid| * (ri * rj) * (|ui| * |uj|) := by ring
          rw [h4]
          calc |h - a.mid| * (ri * rj) * (|ui| * |uj|)
              ≤ |h - a.mid| * (ri * rj) * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
            _ = |h - a.mid| * (ri * rj) := mul_one _
            _ ≤ a.rad * (ri * rj) := mul_le_mul_of_nonneg_right h2 (mul_nonneg hri hrj)
            _ = ri * rj * a.rad := by ring
        linarith only [(abs_le.mp h1).1]
      have t00 := hrad_term (mh00 k00) hr0 hr0 hu0 hu0
      have t10 := hrad_term (mh10 k10) hr1 hr0 hu1 hu0
      have t11 := hrad_term (mh11 k11) hr1 hr1 hu1 hu1
      have t20 := hrad_term (mh20 k20) hr2 hr0 hu2 hu0
      have t21 := hrad_term (mh21 k21) hr2 hr1 hu2 hu1
      have t22 := hrad_term (mh22 k22) hr2 hr2 hu2 hu2
      have t30 := hrad_term (mh30 k30) hr3 hr0 hu3 hu0
      have t31 := hrad_term (mh31 k31) hr3 hr1 hu3 hu1
      have t32 := hrad_term (mh32 k32) hr3 hr2 hu3 hu2
      have t33 := hrad_term (mh33 k33) hr3 hr3 hu3 hu3
      have hdiff : target - ((gt0 * u0 + gt1 * u1 + gt2 * u2 + gt3 * u3) +
          (1 / 2) * quad4 (r0 ^ 2 * H.m00.mid + μ) (r1 * r0 * H.m10.mid) (r1 ^ 2 * H.m11.mid + μ)
            (r2 * r0 * H.m20.mid) (r2 * r1 * H.m21.mid) (r2 ^ 2 * H.m22.mid + μ)
            (r3 * r0 * H.m30.mid) (r3 * r1 * H.m31.mid) (r3 * r2 * H.m32.mid) (r3 ^ 2 * H.m33.mid + μ)
            u0 u1 u2 u3) =
          -(1 / 2) * μ * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2) +
          (1 / 2) * ((h00 - H.m00.mid) * (r0 * u0) * (r0 * u0) +
            2 * ((h10 - H.m10.mid) * (r1 * u1) * (r0 * u0)) +
            (h11 - H.m11.mid) * (r1 * u1) * (r1 * u1) +
            2 * ((h20 - H.m20.mid) * (r2 * u2) * (r0 * u0)) +
            2 * ((h21 - H.m21.mid) * (r2 * u2) * (r1 * u1)) +
            (h22 - H.m22.mid) * (r2 * u2) * (r2 * u2) +
            2 * ((h30 - H.m30.mid) * (r3 * u3) * (r0 * u0)) +
            2 * ((h31 - H.m31.mid) * (r3 * u3) * (r1 * u1)) +
            2 * ((h32 - H.m32.mid) * (r3 * u3) * (r2 * u2)) +
            (h33 - H.m33.mid) * (r3 * u3) * (r3 * u3)) := by
        dsimp [target, gt0, gt1, gt2, gt3, quad4]; ring
      dsimp [lbR]; rw [hradSum_eq]
      nlinarith only [hcsq, hdiff, t00, t10, t11, t20, t21, t22, t30, t31, t32, t33, hμ0, hu0sq, hu1sq, hu2sq, hu3sq]
    · exact ⟨target, fun hok => absurd (B.scalePow2_ok' (B.sub_ok hok).2) hok_rad, le_rfl⟩

/-- Soundness of `taylor2Lower4`: for any `|d_i| ≤ r_i` and `H_ij ∈ H.mij`, there is a real
`lb ∈ taylor2Lower4 gv H rv muB` with `lb ≤ g^T d + (1/2) d^T H d`. -/
theorem taylor2Lower4_sound {gv rv : Vec4} {H : Sym4} {muB : B}
    {g0 g1 g2 g3 r0 r1 r2 r3 μ : ℝ}
    (hr0 : 0 ≤ r0) (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2) (hr3 : 0 ≤ r3)
    (hg0 : Bmem gv.v0 g0) (hg1 : Bmem gv.v1 g1) (hg2 : Bmem gv.v2 g2) (hg3 : Bmem gv.v3 g3)
    (hrr0 : Bmem rv.v0 r0) (hrr1 : Bmem rv.v1 r1) (hrr2 : Bmem rv.v2 r2) (hrr3 : Bmem rv.v3 r3)
    (hμ : Bmem muB μ)
    {h00 h10 h11 h20 h21 h22 h30 h31 h32 h33 : ℝ}
    (hH : Sym4Mem H h00 h10 h11 h20 h21 h22 h30 h31 h32 h33)
    {d0 d1 d2 d3 : ℝ} (hd0 : |d0| ≤ r0) (hd1 : |d1| ≤ r1) (hd2 : |d2| ≤ r2) (hd3 : |d3| ≤ r3) :
    ∃ lb : ℝ, Bmem (taylor2Lower4 gv H rv muB) lb ∧
      lb ≤ (g0 * d0 + g1 * d1 + g2 * d2 + g3 * d3) +
        (1 / 2) * quad4 h00 h10 h11 h20 h21 h22 h30 h31 h32 h33 d0 d1 d2 d3 := by
  rw [taylor2Lower4_eq_K]
  cases hnn : B.nonneg muB with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    exact ⟨_, (fun h => by cases h), le_rfl⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hμ0 : 0 ≤ μ := B.nonneg_sound hnn hμ
    have hmidB : ∀ a : B, Bmem ⟨a.M, 0, a.ok⟩ a.mid := fun a _ => by
      unfold Bin B.mid B.rad; simp
    have hradB : ∀ a : B, Bmem ⟨Nat.add B.cO a.R, 0, a.ok⟩ a.rad := fun a _ => by
      unfold Bin B.mid B.rad; dsimp only
      have hadd : B.cO.add a.R = B.cO + a.R := rfl
      have hO : ((B.cO : ℕ) : ℝ) = 2 ^ 192 := by unfold B.cO; norm_num
      have h1 : (((B.cO + a.R : ℕ) : ℝ) - 2 ^ 192) / 2 ^ 96 = (a.R : ℝ) / 2 ^ 96 := by
        push_cast; rw [hO]; ring
      rw [hadd, h1]; simp
    set rDiagR := (r0 ^ 2 * H.m00.rad + r1 ^ 2 * H.m11.rad) + (r2 ^ 2 * H.m22.rad + r3 ^ 2 * H.m33.rad)
    set rOffR := (r1 * r0 * H.m10.rad + r2 * r0 * H.m20.rad) +
      ((r2 * r1 * H.m21.rad + r3 * r0 * H.m30.rad) + (r3 * r1 * H.m31.rad + r3 * r2 * H.m32.rad))
    set radSumR := rDiagR + 2 * rOffR
    have hrDiagB := Bmem_add (Bmem_add (Bmem_mul (Bmem_sq hrr0) (hradB H.m00)) (Bmem_mul (Bmem_sq hrr1) (hradB H.m11)))
      (Bmem_add (Bmem_mul (Bmem_sq hrr2) (hradB H.m22)) (Bmem_mul (Bmem_sq hrr3) (hradB H.m33)))
    have hrOffB := Bmem_add (Bmem_add (Bmem_mul (Bmem_mul hrr1 hrr0) (hradB H.m10)) (Bmem_mul (Bmem_mul hrr2 hrr0) (hradB H.m20)))
      (Bmem_add (Bmem_add (Bmem_mul (Bmem_mul hrr2 hrr1) (hradB H.m21)) (Bmem_mul (Bmem_mul hrr3 hrr0) (hradB H.m30)))
        (Bmem_add (Bmem_mul (Bmem_mul hrr3 hrr1) (hradB H.m31)) (Bmem_mul (Bmem_mul hrr3 hrr2) (hradB H.m32))))
    have hradSumB := Bmem_add hrDiagB (by
      have h := Bmem_scalePow2 hrOffB 1
      rwa [show rOffR * (2 : ℝ) ^ (1 : Int) = 2 * rOffR by norm_num; ring] at h)
    set gtB : Vec4 :=
      { v0 := B.mul gv.v0 rv.v0, v1 := B.mul gv.v1 rv.v1,
        v2 := B.mul gv.v2 rv.v2, v3 := B.mul gv.v3 rv.v3 }
    set Smu : Sym4 :=
      { m00 := B.add (B.mul (B.sq rv.v0) ⟨H.m00.M, 0, H.m00.ok⟩) muB
        m10 := B.mul (B.mul rv.v1 rv.v0) ⟨H.m10.M, 0, H.m10.ok⟩
        m11 := B.add (B.mul (B.sq rv.v1) ⟨H.m11.M, 0, H.m11.ok⟩) muB
        m20 := B.mul (B.mul rv.v2 rv.v0) ⟨H.m20.M, 0, H.m20.ok⟩
        m21 := B.mul (B.mul rv.v2 rv.v1) ⟨H.m21.M, 0, H.m21.ok⟩
        m22 := B.add (B.mul (B.sq rv.v2) ⟨H.m22.M, 0, H.m22.ok⟩) muB
        m30 := B.mul (B.mul rv.v3 rv.v0) ⟨H.m30.M, 0, H.m30.ok⟩
        m31 := B.mul (B.mul rv.v3 rv.v1) ⟨H.m31.M, 0, H.m31.ok⟩
        m32 := B.mul (B.mul rv.v3 rv.v2) ⟨H.m32.M, 0, H.m32.ok⟩
        m33 := B.add (B.mul (B.sq rv.v3) ⟨H.m33.M, 0, H.m33.ok⟩) muB }
    refine taylor2Lower4K_sound (H := H) (gtB := gtB) (Smu := Smu)
      hμ0 hr0 hr1 hr2 hr3 hμ hradSumB (fun hrad_ok => ?_)
      (by dsimp [radSumR, rDiagR, rOffR]; ring)
      (Bmem_mul hg0 hrr0) (Bmem_mul hg1 hrr1) (Bmem_mul hg2 hrr2) (Bmem_mul hg3 hrr3)
      ⟨Bmem_add (Bmem_mul (Bmem_sq hrr0) (hmidB H.m00)) hμ,
       Bmem_mul (Bmem_mul hrr1 hrr0) (hmidB H.m10),
       Bmem_add (Bmem_mul (Bmem_sq hrr1) (hmidB H.m11)) hμ,
       Bmem_mul (Bmem_mul hrr2 hrr0) (hmidB H.m20),
       Bmem_mul (Bmem_mul hrr2 hrr1) (hmidB H.m21),
       Bmem_add (Bmem_mul (Bmem_sq hrr2) (hmidB H.m22)) hμ,
       Bmem_mul (Bmem_mul hrr3 hrr0) (hmidB H.m30),
       Bmem_mul (Bmem_mul hrr3 hrr1) (hmidB H.m31),
       Bmem_mul (Bmem_mul hrr3 hrr2) (hmidB H.m32),
       Bmem_add (Bmem_mul (Bmem_sq hrr3) (hmidB H.m33)) hμ⟩
      hH hd0 hd1 hd2 hd3
    have hdiag_ok := (B.add_ok hrad_ok).1
    have hoff_ok := B.scalePow2_ok' (B.add_ok hrad_ok).2
    exact ⟨(B.mul_ok (B.add_ok (B.add_ok hdiag_ok).1).1).2,
      (B.mul_ok (B.add_ok (B.add_ok hoff_ok).1).1).2,
      (B.mul_ok (B.add_ok (B.add_ok hdiag_ok).1).2).2,
      (B.mul_ok (B.add_ok (B.add_ok hoff_ok).1).2).2,
      (B.mul_ok (B.add_ok (B.add_ok (B.add_ok hoff_ok).2).1).1).2,
      (B.mul_ok (B.add_ok (B.add_ok hdiag_ok).2).1).2,
      (B.mul_ok (B.add_ok (B.add_ok (B.add_ok hoff_ok).2).1).2).2,
      (B.mul_ok (B.add_ok (B.add_ok (B.add_ok hoff_ok).2).2).1).2,
      (B.mul_ok (B.add_ok (B.add_ok (B.add_ok hoff_ok).2).2).2).2,
      (B.mul_ok (B.add_ok (B.add_ok hdiag_ok).2).2).2⟩

set_option maxHeartbeats 600000 in
/-- Soundness of Rule 4 (`checkLeafT2`) on an interior 4D box `b ⊂ (0, 1)⁴`. -/
theorem checkLeafT2_sound {ctx : EllCtx} {sp : EllSpec} {signKNeg : Bool}
    (hc : EllCtxValid ctx sp signKNeg)
    {b : Box4Q} (hb_d : b.denPos)
    {iupl iuph iuml iumh ivpl ivph ivml ivmh ial iah ibl ibh : Nat}
    {iupm iumm ivpm ivmm iam ibm : Nat}
    {thPm thMp thPp thMm th0 : B} {nEx : Nat}
    {muB : B} {aPp aPm aMp : QPair}
    (hchk : checkLeafT2 ctx b iupl iuph iuml iumh ivpl ivph ivml ivmh ial iah ibl ibh
      iupm iumm ivpm ivmm iam ibm thPm thMp thPp thMm th0 nEx muB aPp aPm aMp = true)
    {a b_ h l : ℝ} (hsum : a + b_ ≤ 1)
    (hmem : InBox4Q b (a + h) (a - h) (b_ + l) (b_ - l)) :
    0 ≤ twoPtOp sp.r (ellPhiTilde sp) a b_ h (if signKNeg then -l else l) := by
  obtain ⟨dupl, duph, duml, dumh, dvpl, dvph, dvml, dvmh⟩ := hb_d
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := hmem
  unfold checkLeafT2 at hchk; dsimp only at hchk
  split_ifs at hchk with hbd ha_bd
  have hbd' : qLt (0, 1) b.uml = true ∧ qLt b.uph (1, 1) = true ∧
      qLt (0, 1) b.vml = true ∧ qLt b.vph (1, 1) = true := by
    cases h1 : qLt (0, 1) b.uml <;> cases h2 : qLt b.uph (1, 1) <;>
    cases h3 : qLt (0, 1) b.vml <;> cases h4 : qLt b.vph (1, 1) <;> simp_all
  have ha_bd' : (qLe (0, 1) aPp = true ∧ qLe aPp (1, 1) = true) ∧
      (qLe (0, 1) aPm = true ∧ qLe aPm (1, 1) = true) ∧
      (qLe (0, 1) aMp = true ∧ qLe aMp (1, 1) = true) := by
    cases h1 : qLe (0, 1) aPp <;> cases h2 : qLe aPp (1, 1) <;>
    cases h3 : qLe (0, 1) aPm <;> cases h4 : qLe aPm (1, 1) <;>
    cases h5 : qLe (0, 1) aMp <;> cases h6 : qLe aMp (1, 1) <;> simp_all
  · set al := qMid b.upl b.uml; set ah := qMid b.uph b.umh
    set bl := qMid b.vpl b.vml; set bh := qMid b.vph b.vmh
    set upm := qMid b.upl b.uph; set umm := qMid b.uml b.umh
    set vpm := qMid b.vpl b.vph; set vmm := qMid b.vml b.vmh
    set am := qMid upm umm; set bm := qMid vpm vmm
    cases l1 : lookupPpf ctx.ppfTbl iupl b.upl with | none => simp [l1] at hchk | some xpl =>
    cases l2 : lookupPpf ctx.ppfTbl iuph b.uph with | none => simp [l1, l2] at hchk | some xph =>
    cases l3 : lookupPpf ctx.ppfTbl iuml b.uml with | none => simp [l1, l2, l3] at hchk | some xml =>
    cases l4 : lookupPpf ctx.ppfTbl iumh b.umh with | none => simp [l1, l2, l3, l4] at hchk | some xmh =>
    cases l5 : lookupPpf ctx.ppfTbl ivpl b.vpl with | none => simp [l1, l2, l3, l4, l5] at hchk | some ypl =>
    cases l6 : lookupPpf ctx.ppfTbl ivph b.vph with | none => simp [l1, l2, l3, l4, l5, l6] at hchk | some yph =>
    cases l7 : lookupPpf ctx.ppfTbl ivml b.vml with | none => simp [l1, l2, l3, l4, l5, l6, l7] at hchk | some yml =>
    cases l8 : lookupPpf ctx.ppfTbl ivmh b.vmh with | none => simp [l1, l2, l3, l4, l5, l6, l7, l8] at hchk | some ymh =>
    cases l9 : lookupPpf ctx.ppfTbl ial al with | none => simp [l1, l2, l3, l4, l5, l6, l7, l8, l9] at hchk | some xal =>
    cases l10 : lookupPpf ctx.ppfTbl iah ah with | none => simp [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10] at hchk | some xah =>
    cases l11 : lookupPpf ctx.ppfTbl ibl bl with | none => simp [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11] at hchk | some ybl =>
    cases l12 : lookupPpf ctx.ppfTbl ibh bh with | none => simp [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12] at hchk | some ybh =>
    cases l13 : lookupPpf ctx.ppfTbl iupm upm with | none => simp [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13] at hchk | some xpm =>
    cases l14 : lookupPpf ctx.ppfTbl iumm umm with | none => simp [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14] at hchk | some xmm =>
    cases l15 : lookupPpf ctx.ppfTbl ivpm vpm with | none => simp [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15] at hchk | some ypm =>
    cases l16 : lookupPpf ctx.ppfTbl ivmm vmm with | none => simp [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16] at hchk | some ymm =>
    cases l17 : lookupPpf ctx.ppfTbl iam am with | none => simp [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17] at hchk | some xam =>
    cases l18 : lookupPpf ctx.ppfTbl ibm bm with | none => simp [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18] at hchk | some ybm =>
    simp only [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18] at hchk
    obtain ⟨pupl0, pupl1, hxpl⟩ := lookupPpf_sound hc.hppf l1
    obtain ⟨puph0, puph1, hxph⟩ := lookupPpf_sound hc.hppf l2
    obtain ⟨puml0, puml1, hxml⟩ := lookupPpf_sound hc.hppf l3
    obtain ⟨pumh0, pumh1, hxmh⟩ := lookupPpf_sound hc.hppf l4
    obtain ⟨pvpl0, pvpl1, hypl⟩ := lookupPpf_sound hc.hppf l5
    obtain ⟨pvph0, pvph1, hyph⟩ := lookupPpf_sound hc.hppf l6
    obtain ⟨pvml0, pvml1, hyml⟩ := lookupPpf_sound hc.hppf l7
    obtain ⟨pvmh0, pvmh1, hymh⟩ := lookupPpf_sound hc.hppf l8
    obtain ⟨pal0, pal1, hxal⟩ := lookupPpf_sound hc.hppf l9
    obtain ⟨pah0, pah1, hxah⟩ := lookupPpf_sound hc.hppf l10
    obtain ⟨pbl0, pbl1, hybl⟩ := lookupPpf_sound hc.hppf l11
    obtain ⟨pbh0, pbh1, hybh⟩ := lookupPpf_sound hc.hppf l12
    obtain ⟨pupm0, pupm1, hxpm⟩ := lookupPpf_sound hc.hppf l13
    obtain ⟨pumm0, pumm1, hxmm⟩ := lookupPpf_sound hc.hppf l14
    obtain ⟨pvpm0, pvpm1, hypm⟩ := lookupPpf_sound hc.hppf l15
    obtain ⟨pvmm0, pvmm1, hymm⟩ := lookupPpf_sound hc.hppf l16
    obtain ⟨pam0, pam1, hxam⟩ := lookupPpf_sound hc.hppf l17
    obtain ⟨pbm0, pbm1, hybm⟩ := lookupPpf_sound hc.hppf l18
    -- All corners are strictly in `(0, 1)`!
    have hap : a + h ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le pupl0 m1, lt_of_le_of_lt m2 puph1⟩
    have ham : a - h ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le puml0 m3, lt_of_le_of_lt m4 pumh1⟩
    have hbp : b_ + l ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le pvpl0 m5, lt_of_le_of_lt m6 pvph1⟩
    have hbm : b_ - l ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le pvml0 m7, lt_of_le_of_lt m8 pvmh1⟩
    have hk_bp : b_ + (if signKNeg then -l else l) ∈ Icc (0 : ℝ) 1 := by
      cases signKNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg] <;> exact ⟨by linarith [hbp.1, hbm.1], by linarith [hbp.2, hbm.2]⟩
    have hk_bm : b_ - (if signKNeg then -l else l) ∈ Icc (0 : ℝ) 1 := by
      cases signKNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add] <;> exact ⟨by linarith [hbp.1, hbm.1], by linarith [hbp.2, hbm.2]⟩
    apply twoPtOp_ellPhiTilde_nonneg_of_phiHat hc.hsp hc.hsb_sin ⟨hap.1.le, hap.2.le⟩ ⟨ham.1.le, ham.2.le⟩ hk_bp hk_bm
    rw [twoPtOp_eq_wOpp_wSam]
    set wO := wOppVal sp.r signKNeg
    set wS := wSamVal sp.r signKNeg
    have hr1 : sp.r < 1 := lt_trans hc.hsp.r_lt_r0 (lt_trans hc.hsp.r0_lt_r1 hc.hsp.r1_lt_one)
    have hwO : 0 < wO := wOppVal_pos hc.hsp.r_pos hr1 signKNeg
    have hwS : 0 < wS := wSamVal_pos hc.hsp.r_pos hr1 signKNeg
    have haPp : qToReal aPp ∈ Icc (0 : ℝ) 1 :=
      ⟨by have := qPairLe_sound ha_bd'.1.1; rwa [show qToReal (0, 1) = 0 by unfold qToReal; norm_num] at this,
       by have := qPairLe_sound ha_bd'.1.2; rwa [show qToReal (1, 1) = 1 by unfold qToReal; norm_num] at this⟩
    have haPm : qToReal aPm ∈ Icc (0 : ℝ) 1 :=
      ⟨by have := qPairLe_sound ha_bd'.2.1.1; rwa [show qToReal (0, 1) = 0 by unfold qToReal; norm_num] at this,
       by have := qPairLe_sound ha_bd'.2.1.2; rwa [show qToReal (1, 1) = 1 by unfold qToReal; norm_num] at this⟩
    have haMp : qToReal aMp ∈ Icc (0 : ℝ) 1 :=
      ⟨by have := qPairLe_sound ha_bd'.2.2.1; rwa [show qToReal (0, 1) = 0 by unfold qToReal; norm_num] at this,
       by have := qPairLe_sound ha_bd'.2.2.2; rwa [show qToReal (1, 1) = 1 by unfold qToReal; norm_num] at this⟩
    -- Define the smooth surrogate `φ(t)` along the straight line from midpoint `z_m` to `z`!
    set d0 := (a + h) - qToReal upm
    set d1 := (a - h) - qToReal umm
    set d2 := (b_ + l) - qToReal vpm
    set d3 := (b_ - l) - qToReal vmm
    set upf := fun t : ℝ => qToReal upm + t * d0
    set umf := fun t : ℝ => qToReal umm + t * d1
    set vpf := fun t : ℝ => qToReal vpm + t * d2
    set vmf := fun t : ℝ => qToReal vmm + t * d3
    set af := fun t : ℝ => (upf t + umf t) / 2
    set bf := fun t : ℝ => (vpf t + vmf t) / 2
    have hupm_r : qToReal upm = (qToReal b.upl + qToReal b.uph) / 2 := qMid_toReal dupl duph
    have humm_r : qToReal umm = (qToReal b.uml + qToReal b.umh) / 2 := qMid_toReal duml dumh
    have hvpm_r : qToReal vpm = (qToReal b.vpl + qToReal b.vph) / 2 := qMid_toReal dvpl dvph
    have hvmm_r : qToReal vmm = (qToReal b.vml + qToReal b.vmh) / 2 := qMid_toReal dvml dvmh
    have ham_r : qToReal am = (qToReal upm + qToReal umm) / 2 := qMid_toReal (qMid_den_pos dupl duph) (qMid_den_pos duml dumh)
    have hbm_r : qToReal bm = (qToReal vpm + qToReal vmm) / 2 := qMid_toReal (qMid_den_pos dvpl dvph) (qMid_den_pos dvml dvmh)
    have hal_r : qToReal al = (qToReal b.upl + qToReal b.uml) / 2 := qMid_toReal dupl duml
    have hah_r : qToReal ah = (qToReal b.uph + qToReal b.umh) / 2 := qMid_toReal duph dumh
    have hbl_r : qToReal bl = (qToReal b.vpl + qToReal b.vml) / 2 := qMid_toReal dvpl dvml
    have hbh_r : qToReal bh = (qToReal b.vph + qToReal b.vmh) / 2 := qMid_toReal dvph dvmh
    set wPpR := (1 - sp.c_ell) * wS * qToReal aPp
    set wPmR := (1 - sp.c_ell) * wO * qToReal aPm
    set wMpR := (1 - sp.c_ell) * wO * qToReal aMp
    let φ : ℝ → ℝ := fun t =>
      sp.c_ell * (wO * (ellF sp (upf t) (vmf t) + ellF sp (umf t) (vpf t)) +
                  wS * (ellF sp (upf t) (vpf t) + ellF sp (umf t) (vmf t)) - ellF sp (af t) (bf t)) +
      (wPpR * (upf t + vpf t - 1) + wPmR * (upf t + vmf t - 1) + wMpR * (umf t + vpf t - 1))
    -- Note `φ(1) ≤ twoPtOp (ellPhiHat)` because `max 0 s ≥ α s` for `α ∈ [0, 1]` and `a + b_ ≤ 1`!
    have hφ1_le : φ 1 ≤ wO * (ellPhiHat sp (a + h) (b_ - l) + ellPhiHat sp (a - h) (b_ + l)) +
        wS * (ellPhiHat sp (a + h) (b_ + l) + ellPhiHat sp (a - h) (b_ - l)) - ellPhiHat sp a b_ := by
      have hu1 : upf 1 = a + h := by dsimp [upf, d0]; ring
      have hu2 : umf 1 = a - h := by dsimp [umf, d1]; ring
      have hv1 : vpf 1 = b_ + l := by dsimp [vpf, d2]; ring
      have hv2 : vmf 1 = b_ - l := by dsimp [vmf, d3]; ring
      have ha1 : af 1 = a := by dsimp [af]; rw [hu1, hu2]; ring
      have hb1 : bf 1 = b_ := by dsimp [bf]; rw [hv1, hv2]; ring
      dsimp [φ]; rw [hu1, hu2, hv1, hv2, ha1, hb1]
      unfold ellPhiHat
      have hm_ab : max (0 : ℝ) (a + b_ - 1) = 0 := max_eq_left (by linarith only [hsum])
      have hm_mm : 0 ≤ max (0 : ℝ) (a - h + (b_ - l) - 1) := le_max_left _ _
      have hlin_le : ∀ α s : ℝ, α ∈ Icc (0 : ℝ) 1 → α * s ≤ max 0 s := fun α s hα => by
        rcases le_total 0 s with hs | hs
        · rw [max_eq_right hs]; nlinarith only [hα.2, hs]
        · rw [max_eq_left hs]; nlinarith only [hα.1, hs]
      have h1 := hlin_le (qToReal aPp) (a + h + (b_ + l) - 1) haPp
      have h2 := hlin_le (qToReal aPm) (a + h + (b_ - l) - 1) haPm
      have h3 := hlin_le (qToReal aMp) (a - h + (b_ + l) - 1) haMp
      have hc0_nn : 0 ≤ 1 - sp.c_ell := by linarith only [hc.hsp.c_lt_one]
      have h1' := mul_le_mul_of_nonneg_left h1 (mul_nonneg hc0_nn hwS.le)
      have h2' := mul_le_mul_of_nonneg_left h2 (mul_nonneg hc0_nn hwO.le)
      have h3' := mul_le_mul_of_nonneg_left h3 (mul_nonneg hc0_nn hwO.le)
      have h4' := mul_nonneg (mul_nonneg hc0_nn hwS.le) hm_mm
      rw [hm_ab]; dsimp [wPpR, wPmR, wMpR]
      linarith only [h1', h2', h3', h4']
    -- Apply `taylor2_Icc` to `φ`!
    have ht_in : ∀ t ∈ Icc (0 : ℝ) 1,
        upf t ∈ Icc (qToReal b.upl) (qToReal b.uph) ∧ umf t ∈ Icc (qToReal b.uml) (qToReal b.umh) ∧
        vpf t ∈ Icc (qToReal b.vpl) (qToReal b.vph) ∧ vmf t ∈ Icc (qToReal b.vml) (qToReal b.vmh) ∧
        af t ∈ Icc (qToReal al) (qToReal ah) ∧ bf t ∈ Icc (qToReal bl) (qToReal bh) := fun t ht => by
      have h1 : upf t ∈ Icc (qToReal b.upl) (qToReal b.uph) :=
        ⟨by dsimp [upf, d0]; nlinarith only [m1, m2, hupm_r, ht.1, ht.2], by dsimp [upf, d0]; nlinarith only [m1, m2, hupm_r, ht.1, ht.2]⟩
      have h2 : umf t ∈ Icc (qToReal b.uml) (qToReal b.umh) :=
        ⟨by dsimp [umf, d1]; nlinarith only [m3, m4, humm_r, ht.1, ht.2], by dsimp [umf, d1]; nlinarith only [m3, m4, humm_r, ht.1, ht.2]⟩
      have h3 : vpf t ∈ Icc (qToReal b.vpl) (qToReal b.vph) :=
        ⟨by dsimp [vpf, d2]; nlinarith only [m5, m6, hvpm_r, ht.1, ht.2], by dsimp [vpf, d2]; nlinarith only [m5, m6, hvpm_r, ht.1, ht.2]⟩
      have h4 : vmf t ∈ Icc (qToReal b.vml) (qToReal b.vmh) :=
        ⟨by dsimp [vmf, d3]; nlinarith only [m7, m8, hvmm_r, ht.1, ht.2], by dsimp [vmf, d3]; nlinarith only [m7, m8, hvmm_r, ht.1, ht.2]⟩
      exact ⟨h1, h2, h3, h4,
        ⟨by dsimp [af]; linarith only [h1.1, h2.1, hal_r], by dsimp [af]; linarith only [h1.2, h2.2, hah_r]⟩,
        ⟨by dsimp [bf]; linarith only [h3.1, h4.1, hbl_r], by dsimp [bf]; linarith only [h3.2, h4.2, hbh_r]⟩⟩
    have ht_open : ∀ t ∈ Icc (0 : ℝ) 1,
        upf t ∈ Ioo (0 : ℝ) 1 ∧ umf t ∈ Ioo (0 : ℝ) 1 ∧ vpf t ∈ Ioo (0 : ℝ) 1 ∧
        vmf t ∈ Ioo (0 : ℝ) 1 ∧ af t ∈ Ioo (0 : ℝ) 1 ∧ bf t ∈ Ioo (0 : ℝ) 1 := fun t ht => by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ht_in t ht
      exact ⟨⟨lt_of_lt_of_le pupl0 h1.1, lt_of_le_of_lt h1.2 puph1⟩,
        ⟨lt_of_lt_of_le puml0 h2.1, lt_of_le_of_lt h2.2 pumh1⟩,
        ⟨lt_of_lt_of_le pvpl0 h3.1, lt_of_le_of_lt h3.2 pvph1⟩,
        ⟨lt_of_lt_of_le pvml0 h4.1, lt_of_le_of_lt h4.2 pvmh1⟩,
        ⟨lt_of_lt_of_le pal0 h5.1, lt_of_le_of_lt h5.2 pah1⟩,
        ⟨lt_of_lt_of_le pbl0 h6.1, lt_of_le_of_lt h6.2 pbh1⟩⟩
    let φ' : ℝ → ℝ := fun t =>
      (sp.c_ell * (wO * ellFa sp (upf t) (vmf t) + wS * ellFa sp (upf t) (vpf t) - ellFa sp (af t) (bf t) / 2) + wPpR + wPmR) * d0 +
      (sp.c_ell * (wO * ellFa sp (umf t) (vpf t) + wS * ellFa sp (umf t) (vmf t) - ellFa sp (af t) (bf t) / 2) + wMpR) * d1 +
      (sp.c_ell * (wO * ellFb sp (umf t) (vpf t) + wS * ellFb sp (upf t) (vpf t) - ellFb sp (af t) (bf t) / 2) + wPpR + wMpR) * d2 +
      (sp.c_ell * (wO * ellFb sp (upf t) (vmf t) + wS * ellFb sp (umf t) (vmf t) - ellFb sp (af t) (bf t) / 2) + wPmR) * d3
    have hdu0 : ∀ t, HasDerivAt upf d0 t := fun t => by simpa [upf, one_mul] using ((hasDerivAt_id t).mul_const d0).const_add (qToReal upm)
    have hdu1 : ∀ t, HasDerivAt umf d1 t := fun t => by simpa [umf, one_mul] using ((hasDerivAt_id t).mul_const d1).const_add (qToReal umm)
    have hdu2 : ∀ t, HasDerivAt vpf d2 t := fun t => by simpa [vpf, one_mul] using ((hasDerivAt_id t).mul_const d2).const_add (qToReal vpm)
    have hdu3 : ∀ t, HasDerivAt vmf d3 t := fun t => by simpa [vmf, one_mul] using ((hasDerivAt_id t).mul_const d3).const_add (qToReal vmm)
    have hda : ∀ t, HasDerivAt af ((d0 + d1) / 2) t := fun t => ((hdu0 t).add (hdu1 t)).div_const 2
    have hdb : ∀ t, HasDerivAt bf ((d2 + d3) / 2) t := fun t => ((hdu2 t).add (hdu3 t)).div_const 2
    have hφ_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht => by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ht_open t ht
      have dPm := hasDerivAt_ellF_comp hc.hsp h1 h4 (hdu0 t) (hdu3 t)
      have dMp := hasDerivAt_ellF_comp hc.hsp h2 h3 (hdu1 t) (hdu2 t)
      have dPp := hasDerivAt_ellF_comp hc.hsp h1 h3 (hdu0 t) (hdu2 t)
      have dMm := hasDerivAt_ellF_comp hc.hsp h2 h4 (hdu1 t) (hdu3 t)
      have d0f := hasDerivAt_ellF_comp hc.hsp h5 h6 (hda t) (hdb t)
      have dlin1 := (((hdu0 t).add (hdu2 t)).sub_const 1).const_mul wPpR
      have dlin2 := (((hdu0 t).add (hdu3 t)).sub_const 1).const_mul wPmR
      have dlin3 := (((hdu1 t).add (hdu2 t)).sub_const 1).const_mul wMpR
      exact ((((((dPm.add dMp).const_mul wO).add ((dPp.add dMm).const_mul wS)).sub d0f).const_mul sp.c_ell).add
        ((dlin1.add dlin2).add dlin3)).congr_deriv (by dsimp [φ']; ring)
    -- Second derivative `φ''(t) = quad4 (H_real(t)) d0 d1 d2 d3`!
    let cFaa := fun u v : ℝ => sp.c_ell * ((gaussPdf2 (-ellRho sp (gaussInv u) (gaussInv v)) (gaussInv u) (gaussInv v) / gaussPdf (gaussInv u) ^ 2) * ellAtilde sp (gaussInv u) (gaussInv v))
    let cFab := fun u v : ℝ => sp.c_ell * ((gaussPdf2 (-ellRho sp (gaussInv u) (gaussInv v)) (gaussInv u) (gaussInv v) / (gaussPdf (gaussInv u) * gaussPdf (gaussInv v))) * ellCtilde sp (gaussInv u) (gaussInv v))
    let cFbb := fun u v : ℝ => sp.c_ell * ((gaussPdf2 (-ellRho sp (gaussInv u) (gaussInv v)) (gaussInv u) (gaussInv v) / gaussPdf (gaussInv v) ^ 2) * ellBtilde sp (gaussInv u) (gaussInv v))
    let φ'' : ℝ → ℝ := fun t =>
      quad4
        (wO * cFaa (upf t) (vmf t) + wS * cFaa (upf t) (vpf t) - cFaa (af t) (bf t) / 4)
        (-(cFaa (af t) (bf t) / 4))
        (wO * cFaa (umf t) (vpf t) + wS * cFaa (umf t) (vmf t) - cFaa (af t) (bf t) / 4)
        (wS * cFab (upf t) (vpf t) - cFab (af t) (bf t) / 4)
        (wO * cFab (umf t) (vpf t) - cFab (af t) (bf t) / 4)
        (wO * cFbb (umf t) (vpf t) + wS * cFbb (upf t) (vpf t) - cFbb (af t) (bf t) / 4)
        (wO * cFab (upf t) (vmf t) - cFab (af t) (bf t) / 4)
        (wS * cFab (umf t) (vmf t) - cFab (af t) (bf t) / 4)
        (-(cFbb (af t) (bf t) / 4))
        (wO * cFbb (upf t) (vmf t) + wS * cFbb (umf t) (vmf t) - cFbb (af t) (bf t) / 4)
        d0 d1 d2 d3
    have hφ'_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t := fun t ht => by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ht_open t ht
      have aPm := hasDerivAt_ellFa_comp (u := upf) (v := vmf) hc.hsp h1 h4 (hdu0 t) (hdu3 t)
      have bPm := hasDerivAt_ellFb_comp (u := upf) (v := vmf) hc.hsp h1 h4 (hdu0 t) (hdu3 t)
      have aMp := hasDerivAt_ellFa_comp (u := umf) (v := vpf) hc.hsp h2 h3 (hdu1 t) (hdu2 t)
      have bMp := hasDerivAt_ellFb_comp (u := umf) (v := vpf) hc.hsp h2 h3 (hdu1 t) (hdu2 t)
      have aPp := hasDerivAt_ellFa_comp (u := upf) (v := vpf) hc.hsp h1 h3 (hdu0 t) (hdu2 t)
      have bPp := hasDerivAt_ellFb_comp (u := upf) (v := vpf) hc.hsp h1 h3 (hdu0 t) (hdu2 t)
      have aMm := hasDerivAt_ellFa_comp (u := umf) (v := vmf) hc.hsp h2 h4 (hdu1 t) (hdu3 t)
      have bMm := hasDerivAt_ellFb_comp (u := umf) (v := vmf) hc.hsp h2 h4 (hdu1 t) (hdu3 t)
      have a0 := hasDerivAt_ellFa_comp (u := af) (v := bf) hc.hsp h5 h6 (hda t) (hdb t)
      have b0 := hasDerivAt_ellFb_comp (u := af) (v := bf) hc.hsp h5 h6 (hda t) (hdb t)
      have e0 := (((((((aPm.const_mul wO).add (aPp.const_mul wS)).sub (a0.div_const 2)).const_mul sp.c_ell).add_const wPpR).add_const wPmR)).mul_const d0
      have e1 := (((((aMp.const_mul wO).add (aMm.const_mul wS)).sub (a0.div_const 2)).const_mul sp.c_ell).add_const wMpR).mul_const d1
      have e2 := (((((((bMp.const_mul wO).add (bPp.const_mul wS)).sub (b0.div_const 2)).const_mul sp.c_ell).add_const wPpR).add_const wMpR)).mul_const d2
      have e3 := (((((bPm.const_mul wO).add (bMm.const_mul wS)).sub (b0.div_const 2)).const_mul sp.c_ell).add_const wPmR).mul_const d3
      exact (((e0.add e1).add e2).add e3).congr_deriv (by dsimp [φ'', quad4, cFaa, cFab, cFbb]; ring)
    obtain ⟨ξ, hξ, htaylor⟩ := taylor2_Icc hφ_d hφ'_d
    -- Check `H(ξ) ∈ buildHess4`!
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ht_in ξ ⟨hξ.1.le, hξ.2.le⟩
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := ht_open ξ ⟨hξ.1.le, hξ.2.le⟩
    have hinv_hull : ∀ {xlo xhi : B} {ul uh u : ℝ}, 0 < ul → uh < 1 →
        Bmem xlo (gaussInv ul) → Bmem xhi (gaussInv uh) → u ∈ Icc ul uh →
        Bmem (B.hull xlo xhi) (gaussInv u) := fun hul huh hlo hhi hu => by
      have h1 := strictMonoOn_gaussInv.monotoneOn ⟨hul, lt_of_le_of_lt (le_trans hu.1 hu.2) huh⟩
        ⟨lt_of_lt_of_le hul hu.1, lt_of_le_of_lt hu.2 huh⟩ hu.1
      have h2 := strictMonoOn_gaussInv.monotoneOn ⟨lt_of_lt_of_le hul hu.1, lt_of_le_of_lt hu.2 huh⟩
        ⟨lt_of_lt_of_le hul (le_trans hu.1 hu.2), huh⟩ hu.2
      exact Bmem_hull hlo hhi ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_max_right _ _)⟩
    have hxpξ := hinv_hull pupl0 puph1 hxpl hxph i1
    have hxmξ := hinv_hull puml0 pumh1 hxml hxmh i2
    have hypξ := hinv_hull pvpl0 pvph1 hypl hyph i3
    have hymξ := hinv_hull pvml0 pvmh1 hyml hymh i4
    have hx0ξ := hinv_hull pal0 pah1 hxal hxah i5
    have hy0ξ := hinv_hull pbl0 pbh1 hybl hybh i6
    have hHpm := Bmem_evalEllHess hc.hsp hc.hsb o1.1 o1.2 o4.1 o4.2 hxpξ hymξ
    have hHmp := Bmem_evalEllHess hc.hsp hc.hsb o2.1 o2.2 o3.1 o3.2 hxmξ hypξ
    have hHpp := Bmem_evalEllHess hc.hsp hc.hsb o1.1 o1.2 o3.1 o3.2 hxpξ hypξ
    have hHmm := Bmem_evalEllHess hc.hsp hc.hsb o2.1 o2.2 o4.1 o4.2 hxmξ hymξ
    have hHz0 := Bmem_evalEllHess hc.hsp hc.hsb o5.1 o5.2 o6.1 o6.2 hx0ξ hy0ξ
    have hdiv4 : ∀ {a : B} {x : ℝ}, Bmem a x → Bmem (B.scalePow2 a (-2)) (x / 4) := fun {a x} ha => by
      have h := Bmem_scalePow2 ha (-2)
      rwa [show x * (2 : ℝ) ^ (-2 : Int) = x / 4 by norm_num; ring] at h
    have hH4 : Sym4Mem (buildHess4 ctx.wOpp ctx.wSam
        (evalEllHess ctx.sb (B.hull xpl xph) (B.hull yml ymh))
        (evalEllHess ctx.sb (B.hull xml xmh) (B.hull ypl yph))
        (evalEllHess ctx.sb (B.hull xpl xph) (B.hull ypl yph))
        (evalEllHess ctx.sb (B.hull xml xmh) (B.hull yml ymh))
        (evalEllHess ctx.sb (B.hull xal xah) (B.hull ybl ybh)))
        (wO * cFaa (upf ξ) (vmf ξ) + wS * cFaa (upf ξ) (vpf ξ) - cFaa (af ξ) (bf ξ) / 4)
        (-(cFaa (af ξ) (bf ξ) / 4))
        (wO * cFaa (umf ξ) (vpf ξ) + wS * cFaa (umf ξ) (vmf ξ) - cFaa (af ξ) (bf ξ) / 4)
        (wS * cFab (upf ξ) (vpf ξ) - cFab (af ξ) (bf ξ) / 4)
        (wO * cFab (umf ξ) (vpf ξ) - cFab (af ξ) (bf ξ) / 4)
        (wO * cFbb (umf ξ) (vpf ξ) + wS * cFbb (upf ξ) (vpf ξ) - cFbb (af ξ) (bf ξ) / 4)
        (wO * cFab (upf ξ) (vmf ξ) - cFab (af ξ) (bf ξ) / 4)
        (wS * cFab (umf ξ) (vmf ξ) - cFab (af ξ) (bf ξ) / 4)
        (-(cFbb (af ξ) (bf ξ) / 4))
        (wO * cFbb (upf ξ) (vmf ξ) + wS * cFbb (umf ξ) (vmf ξ) - cFbb (af ξ) (bf ξ) / 4) :=
      ⟨Bmem_sub (Bmem_add (Bmem_mul hc.hwOpp hHpm.1) (Bmem_mul hc.hwSam hHpp.1)) (hdiv4 hHz0.1),
       Bmem_neg (hdiv4 hHz0.1),
       Bmem_sub (Bmem_add (Bmem_mul hc.hwOpp hHmp.1) (Bmem_mul hc.hwSam hHmm.1)) (hdiv4 hHz0.1),
       Bmem_sub (Bmem_mul hc.hwSam hHpp.2.1) (hdiv4 hHz0.2.1),
       Bmem_sub (Bmem_mul hc.hwOpp hHmp.2.1) (hdiv4 hHz0.2.1),
       Bmem_sub (Bmem_add (Bmem_mul hc.hwOpp hHmp.2.2) (Bmem_mul hc.hwSam hHpp.2.2)) (hdiv4 hHz0.2.2),
       Bmem_sub (Bmem_mul hc.hwOpp hHpm.2.1) (hdiv4 hHz0.2.1),
       Bmem_sub (Bmem_mul hc.hwSam hHmm.2.1) (hdiv4 hHz0.2.1),
       Bmem_neg (hdiv4 hHz0.2.2),
       Bmem_sub (Bmem_add (Bmem_mul hc.hwOpp hHpm.2.2) (Bmem_mul hc.hwSam hHmm.2.2)) (hdiv4 hHz0.2.2)⟩
    -- Check midpoint gradient, radii, and value enclosures!
    have hgPm := Bmem_evalEllGradInt hc.hsp hc.hsb pupm0 pupm1 pvmm0 pvmm1 hxpm hymm
    have hgMp := Bmem_evalEllGradInt hc.hsp hc.hsb pumm0 pumm1 pvpm0 pvpm1 hxmm hypm
    have hgPp := Bmem_evalEllGradInt hc.hsp hc.hsb pupm0 pupm1 pvpm0 pvpm1 hxpm hypm
    have hgMm := Bmem_evalEllGradInt hc.hsp hc.hsb pumm0 pumm1 pvmm0 pvmm1 hxmm hymm
    have hg0  := Bmem_evalEllGradInt hc.hsp hc.hsb pam0 pam1 pbm0 pbm1 hxam hybm
    have hdiv2 : ∀ {a : B} {x : ℝ}, Bmem a x → Bmem (B.scalePow2 a (-1)) (x / 2) := fun {a x} ha => by
      have h := Bmem_scalePow2 ha (-1)
      rwa [show x * (2 : ℝ) ^ (-1 : Int) = x / 2 by norm_num; ring] at h
    have hwPpB : Bmem (B.mul (B.mul ctx.sb.c0 ctx.wSam) (qToB aPp)) wPpR :=
      Bmem_mul (Bmem_mul hc.hsb.c0 hc.hwSam) (Bmem_qToB aPp)
    have hwPmB : Bmem (B.mul (B.mul ctx.sb.c0 ctx.wOpp) (qToB aPm)) wPmR :=
      Bmem_mul (Bmem_mul hc.hsb.c0 hc.hwOpp) (Bmem_qToB aPm)
    have hwMpB : Bmem (B.mul (B.mul ctx.sb.c0 ctx.wOpp) (qToB aMp)) wMpR :=
      Bmem_mul (Bmem_mul hc.hsb.c0 hc.hwOpp) (Bmem_qToB aMp)
    have hr0_r : qToReal (qHalf (qSub b.uph b.upl)) = (qToReal b.uph - qToReal b.upl) / 2 := by
      rw [qHalf_toReal (qSub_den_pos duph dupl), qSub_toReal duph dupl]
    have hr1_r : qToReal (qHalf (qSub b.umh b.uml)) = (qToReal b.umh - qToReal b.uml) / 2 := by
      rw [qHalf_toReal (qSub_den_pos dumh duml), qSub_toReal dumh duml]
    have hr2_r : qToReal (qHalf (qSub b.vph b.vpl)) = (qToReal b.vph - qToReal b.vpl) / 2 := by
      rw [qHalf_toReal (qSub_den_pos dvph dvpl), qSub_toReal dvph dvpl]
    have hr3_r : qToReal (qHalf (qSub b.vmh b.vml)) = (qToReal b.vmh - qToReal b.vml) / 2 := by
      rw [qHalf_toReal (qSub_den_pos dvmh dvml), qSub_toReal dvmh dvml]
    have hμ_mem : Bmem muB muB.mid := fun _ => by unfold Bin B.rad; simp; positivity
    set gv : Vec4 :=
      { v0 := B.add (B.add (B.mul ctx.sb.c (B.sub (B.add (B.mul ctx.wOpp (evalEllGradInt ctx.sb xpm ymm).1)
          (B.mul ctx.wSam (evalEllGradInt ctx.sb xpm ypm).1)) (B.scalePow2 (evalEllGradInt ctx.sb xam ybm).1 (-1))))
          (B.mul (B.mul ctx.sb.c0 ctx.wSam) (qToB aPp))) (B.mul (B.mul ctx.sb.c0 ctx.wOpp) (qToB aPm))
        v1 := B.add (B.mul ctx.sb.c (B.sub (B.add (B.mul ctx.wOpp (evalEllGradInt ctx.sb xmm ypm).1)
          (B.mul ctx.wSam (evalEllGradInt ctx.sb xmm ymm).1)) (B.scalePow2 (evalEllGradInt ctx.sb xam ybm).1 (-1))))
          (B.mul (B.mul ctx.sb.c0 ctx.wOpp) (qToB aMp))
        v2 := B.add (B.add (B.mul ctx.sb.c (B.sub (B.add (B.mul ctx.wOpp (evalEllGradInt ctx.sb xmm ypm).2)
          (B.mul ctx.wSam (evalEllGradInt ctx.sb xpm ypm).2)) (B.scalePow2 (evalEllGradInt ctx.sb xam ybm).2 (-1))))
          (B.mul (B.mul ctx.sb.c0 ctx.wSam) (qToB aPp))) (B.mul (B.mul ctx.sb.c0 ctx.wOpp) (qToB aMp))
        v3 := B.add (B.mul ctx.sb.c (B.sub (B.add (B.mul ctx.wOpp (evalEllGradInt ctx.sb xpm ymm).2)
          (B.mul ctx.wSam (evalEllGradInt ctx.sb xmm ymm).2)) (B.scalePow2 (evalEllGradInt ctx.sb xam ybm).2 (-1))))
          (B.mul (B.mul ctx.sb.c0 ctx.wOpp) (qToB aPm)) }
    set rv : Vec4 :=
      { v0 := qToB (qHalf (qSub b.uph b.upl))
        v1 := qToB (qHalf (qSub b.umh b.uml))
        v2 := qToB (qHalf (qSub b.vph b.vpl))
        v3 := qToB (qHalf (qSub b.vmh b.vml)) }
    obtain ⟨lbR, hlbB, hlb_le⟩ := taylor2Lower4_sound (gv := gv) (rv := rv)
      (r0 := (qToReal b.uph - qToReal b.upl) / 2) (r1 := (qToReal b.umh - qToReal b.uml) / 2)
      (r2 := (qToReal b.vph - qToReal b.vpl) / 2) (r3 := (qToReal b.vmh - qToReal b.vml) / 2)
      (d0 := d0) (d1 := d1) (d2 := d2) (d3 := d3)
      (by linarith only [m1, m2]) (by linarith only [m3, m4]) (by linarith only [m5, m6]) (by linarith only [m7, m8])
      (Bmem_add (Bmem_add (Bmem_mul hc.hsb.c (Bmem_sub (Bmem_add (Bmem_mul hc.hwOpp hgPm.1)
        (Bmem_mul hc.hwSam hgPp.1)) (hdiv2 hg0.1))) hwPpB) hwPmB)
      (Bmem_add (Bmem_mul hc.hsb.c (Bmem_sub (Bmem_add (Bmem_mul hc.hwOpp hgMp.1)
        (Bmem_mul hc.hwSam hgMm.1)) (hdiv2 hg0.1))) hwMpB)
      (Bmem_add (Bmem_add (Bmem_mul hc.hsb.c (Bmem_sub (Bmem_add (Bmem_mul hc.hwOpp hgMp.2)
        (Bmem_mul hc.hwSam hgPp.2)) (hdiv2 hg0.2))) hwPpB) hwMpB)
      (Bmem_add (Bmem_mul hc.hsb.c (Bmem_sub (Bmem_add (Bmem_mul hc.hwOpp hgPm.2)
        (Bmem_mul hc.hwSam hgMm.2)) (hdiv2 hg0.2))) hwPmB)
      (by rw [← hr0_r]; exact Bmem_qToB _) (by rw [← hr1_r]; exact Bmem_qToB _)
      (by rw [← hr2_r]; exact Bmem_qToB _) (by rw [← hr3_r]; exact Bmem_qToB _)
      hμ_mem hH4
      (by rw [abs_le]; dsimp [d0]; constructor <;> linarith only [m1, m2, hupm_r])
      (by rw [abs_le]; dsimp [d1]; constructor <;> linarith only [m3, m4, humm_r])
      (by rw [abs_le]; dsimp [d2]; constructor <;> linarith only [m5, m6, hvpm_r])
      (by rw [abs_le]; dsimp [d3]; constructor <;> linarith only [m7, m8, hvmm_r])
    obtain ⟨th0B, nR0, htblR0, hth0⟩ := hc.htblR0
    have hfPm : Bmem (evalEllFInt ctx.sb ctx.tblR0 (qToB upm) (qToB vmm) xpm ymm thPm nEx)
        (ellF sp (qToReal upm) (qToReal vmm)) := by
      rw [htblR0]; exact Bmem_evalEllFInt hc.hsp hc.hsb nR0 nEx hth0 pupm0 pupm1 pvmm0 pvmm1
        (Bmem_qToB _) (Bmem_qToB _) hxpm hymm
    have hfMp : Bmem (evalEllFInt ctx.sb ctx.tblR0 (qToB umm) (qToB vpm) xmm ypm thMp nEx)
        (ellF sp (qToReal umm) (qToReal vpm)) := by
      rw [htblR0]; exact Bmem_evalEllFInt hc.hsp hc.hsb nR0 nEx hth0 pumm0 pumm1 pvpm0 pvpm1
        (Bmem_qToB _) (Bmem_qToB _) hxmm hypm
    have hfPp : Bmem (evalEllFInt ctx.sb ctx.tblR0 (qToB upm) (qToB vpm) xpm ypm thPp nEx)
        (ellF sp (qToReal upm) (qToReal vpm)) := by
      rw [htblR0]; exact Bmem_evalEllFInt hc.hsp hc.hsb nR0 nEx hth0 pupm0 pupm1 pvpm0 pvpm1
        (Bmem_qToB _) (Bmem_qToB _) hxpm hypm
    have hfMm : Bmem (evalEllFInt ctx.sb ctx.tblR0 (qToB umm) (qToB vmm) xmm ymm thMm nEx)
        (ellF sp (qToReal umm) (qToReal vmm)) := by
      rw [htblR0]; exact Bmem_evalEllFInt hc.hsp hc.hsb nR0 nEx hth0 pumm0 pumm1 pvmm0 pvmm1
        (Bmem_qToB _) (Bmem_qToB _) hxmm hymm
    have hf0 : Bmem (evalEllFInt ctx.sb ctx.tblR0 (qToB am) (qToB bm) xam ybm th0 nEx)
        (ellF sp (qToReal am) (qToReal bm)) := by
      rw [htblR0]; exact Bmem_evalEllFInt hc.hsp hc.hsb nR0 nEx hth0 pam0 pam1 pbm0 pbm1
        (Bmem_qToB _) (Bmem_qToB _) hxam hybm
    have hm0_1 : Bmem (qToB (qSub (qAdd upm vpm) (1, 1))) (qToReal upm + qToReal vpm - 1) := by
      have := qSub_toReal (qAdd_den_pos (qMid_den_pos dupl duph) (qMid_den_pos dvpl dvph)) (by omega : 0 < ((1, 1) : QPair).2)
      rw [qAdd_toReal (qMid_den_pos dupl duph) (qMid_den_pos dvpl dvph), show qToReal (1, 1) = 1 by unfold qToReal; norm_num] at this
      rw [← this]; exact Bmem_qToB _
    have hm0_2 : Bmem (qToB (qSub (qAdd upm vmm) (1, 1))) (qToReal upm + qToReal vmm - 1) := by
      have := qSub_toReal (qAdd_den_pos (qMid_den_pos dupl duph) (qMid_den_pos dvml dvmh)) (by omega : 0 < ((1, 1) : QPair).2)
      rw [qAdd_toReal (qMid_den_pos dupl duph) (qMid_den_pos dvml dvmh), show qToReal (1, 1) = 1 by unfold qToReal; norm_num] at this
      rw [← this]; exact Bmem_qToB _
    have hm0_3 : Bmem (qToB (qSub (qAdd umm vpm) (1, 1))) (qToReal umm + qToReal vpm - 1) := by
      have := qSub_toReal (qAdd_den_pos (qMid_den_pos duml dumh) (qMid_den_pos dvpl dvph)) (by omega : 0 < ((1, 1) : QPair).2)
      rw [qAdd_toReal (qMid_den_pos duml dumh) (qMid_den_pos dvpl dvph), show qToReal (1, 1) = 1 by unfold qToReal; norm_num] at this
      rw [← this]; exact Bmem_qToB _
    have hm0ValB := Bmem_add (Bmem_add (Bmem_mul hwPpB hm0_1) (Bmem_mul hwPmB hm0_2)) (Bmem_mul hwMpB hm0_3)
    have hL0B := Bmem_mul hc.hsb.c (Bmem_sub (Bmem_add (Bmem_mul hc.hwOpp (Bmem_add hfPm hfMp))
      (Bmem_mul hc.hwSam (Bmem_add hfPp hfMm))) hf0)
    have hpos := B.pos_sound hchk (Bmem_add (Bmem_add hL0B hm0ValB) hlbB)
    have hφ0_eq : φ 0 = sp.c_ell * (wO * (ellF sp (qToReal upm) (qToReal vmm) + ellF sp (qToReal umm) (qToReal vpm)) +
        wS * (ellF sp (qToReal upm) (qToReal vpm) + ellF sp (qToReal umm) (qToReal vmm)) -
        ellF sp (qToReal am) (qToReal bm)) +
        (wPpR * (qToReal upm + qToReal vpm - 1) + wPmR * (qToReal upm + qToReal vmm - 1) +
        wMpR * (qToReal umm + qToReal vpm - 1)) := by
      dsimp [φ, upf, umf, vpf, vmf, af, bf]; simp only [zero_mul, add_zero, ← ham_r, ← hbm_r]
    have hφ'0_eq : φ' 0 =
        (sp.c_ell * (wO * ellFa sp (qToReal upm) (qToReal vmm) + wS * ellFa sp (qToReal upm) (qToReal vpm) -
          ellFa sp (qToReal am) (qToReal bm) / 2) + wPpR + wPmR) * d0 +
        (sp.c_ell * (wO * ellFa sp (qToReal umm) (qToReal vpm) + wS * ellFa sp (qToReal umm) (qToReal vmm) -
          ellFa sp (qToReal am) (qToReal bm) / 2) + wMpR) * d1 +
        (sp.c_ell * (wO * ellFb sp (qToReal umm) (qToReal vpm) + wS * ellFb sp (qToReal upm) (qToReal vpm) -
          ellFb sp (qToReal am) (qToReal bm) / 2) + wPpR + wMpR) * d2 +
        (sp.c_ell * (wO * ellFb sp (qToReal upm) (qToReal vmm) + wS * ellFb sp (qToReal umm) (qToReal vmm) -
          ellFb sp (qToReal am) (qToReal bm) / 2) + wPmR) * d3 := by
      dsimp [φ', upf, umf, vpf, vmf, af, bf]; simp only [zero_mul, add_zero, ← ham_r, ← hbm_r]
    dsimp only [φ''] at htaylor
    dsimp only [wO, wS] at hφ0_eq hφ'0_eq hφ1_le hlb_le htaylor ⊢
    linarith only [hpos, htaylor, hlb_le, hφ0_eq, hφ'0_eq, hφ1_le]

/-! ## 2. Rule 5 (`lip`): Baumann-Vertex 1st-Order MVT + Pure-SB Corner Substitution -/

/-- Vertex coordinate chosen by `baumannCoord` has positive denominator and lies in `[lo, hi]`. -/
theorem baumannCoord_mem {lo hi : QPair} (hlo : 0 < lo.2) (hhi : 0 < hi.2)
    (hle : qToReal lo ≤ qToReal hi) (gB : B) :
    let res := baumannCoord lo hi gB
    0 < res.1.2 ∧ qToReal res.1 ∈ Icc (qToReal lo) (qToReal hi) := by
  unfold baumannCoord; dsimp only
  have hmid_mem : qToReal (qMid lo hi) ∈ Icc (qToReal lo) (qToReal hi) := by
    rw [qMid_toReal hlo hhi]; exact ⟨by linarith, by linarith⟩
  split_ifs <;> first
    | exact ⟨hlo, le_rfl, hle⟩
    | exact ⟨hhi, hle, le_rfl⟩
    | exact ⟨qMid_den_pos hlo hhi, hmid_mem⟩

/-- MVT error bound of `baumannCoord`: whenever the returned error ball has `ok = true`,
for any `x ∈ [lo, hi]` and `g ∈ gB`, there exists `e ∈ res.2` with `-e ≤ g * (x - xv)`. -/
theorem baumannCoord_err {lo hi : QPair} (hlo : 0 < lo.2) (hhi : 0 < hi.2)
    {gB : B} {x g : ℝ} (hx : x ∈ Icc (qToReal lo) (qToReal hi))
    (hg : Bmem gB g) (hok : (baumannCoord lo hi gB).2.ok = true) :
    ∃ e : ℝ, Bmem (baumannCoord lo hi gB).2 e ∧ -e ≤ g * (x - qToReal (baumannCoord lo hi gB).1) := by
  unfold baumannCoord at hok ⊢; dsimp only at hok ⊢
  have hw_r : qToReal (qSub hi lo) = qToReal hi - qToReal lo := qSub_toReal hhi hlo
  have hwB : Bmem (qToB (qSub hi lo)) (qToReal hi - qToReal lo) := by rw [← hw_r]; exact Bmem_qToB _
  generalize hw_eq : qToB (qSub hi lo) = wB at hok hwB ⊢
  generalize hlo_eq : gB.lowerBall = gloB at hok ⊢
  generalize hhi_eq : gB.upperBall = ghiB at hok ⊢
  have hglo_mem : Bmem gloB gB.lbOf := by rw [← hlo_eq]; exact Bmem_lowerBall_lbOf gB
  have hghi_mem : Bmem ghiB gB.ubOf := by rw [← hhi_eq]; exact Bmem_upperBall_ubOf gB
  split_ifs at hok ⊢ with h1 h2 h3 h4
  · dsimp only at hok ⊢
    refine ⟨0, Bmem_zero, ?_⟩
    have hgok : gB.ok = true := by have := B.nonneg_ok h1; rw [← hlo_eq, B.lowerBall_ok] at this; exact this
    have hlb : 0 ≤ gB.lbOf := B.nonneg_sound h1 hglo_mem
    have hg0 : 0 ≤ g := le_trans hlb (lbOf_le_of_Bmem hg hgok)
    nlinarith only [hg0, hx.1]
  · dsimp only at hok ⊢
    refine ⟨0, Bmem_zero, ?_⟩
    have hgok : gB.ok = true := by have := B.nonpos_ok h2; rw [← hhi_eq, B.upperBall_ok] at this; exact this
    have hub : gB.ubOf ≤ 0 := B.nonpos_sound h2 hghi_mem
    have hg0 : g ≤ 0 := le_trans (le_ubOf_of_Bmem hg hgok) hub
    nlinarith only [hg0, hx.2]
  · dsimp only at hok ⊢
    refine ⟨(-gB.lbOf) * (qToReal hi - qToReal lo), Bmem_mul (Bmem_neg hglo_mem) hwB, ?_⟩
    have hgok : gB.ok = true := by have := (B.le_ok h3).2; rw [← hhi_eq, B.upperBall_ok] at this; exact this
    have hlb_lt : gB.lbOf < 0 := by
      by_contra hge; push Not at hge
      exact h1 (by rw [← hlo_eq]; exact (B.nonneg_lowerBall_iff hgok).mpr hge)
    have hgle : gB.lbOf ≤ g := lbOf_le_of_Bmem hg hgok
    have hdx : 0 ≤ x - qToReal lo := by linarith [hx.1]
    have hdx_le : x - qToReal lo ≤ qToReal hi - qToReal lo := by linarith [hx.2]
    nlinarith only [hlb_lt, hgle, hdx, hdx_le]
  · dsimp only at hok ⊢
    refine ⟨gB.ubOf * (qToReal hi - qToReal lo), Bmem_mul hghi_mem hwB, ?_⟩
    have hgok : gB.ok = true := by have := B.neg_ok (B.le_ok h4).2; rw [← hlo_eq, B.lowerBall_ok] at this; exact this
    have hub_gt : 0 < gB.ubOf := by
      by_contra hle; push Not at hle
      exact h2 (by rw [← hhi_eq]; exact (B.nonpos_upperBall_iff hgok).mpr hle)
    have hgle : g ≤ gB.ubOf := le_ubOf_of_Bmem hg hgok
    have hdx : x - qToReal hi ≤ 0 := by linarith [hx.2]
    have hdx_ge : -(qToReal hi - qToReal lo) ≤ x - qToReal hi := by linarith [hx.1]
    nlinarith only [hub_gt, hgle, hdx, hdx_ge]
  · dsimp only at hok ⊢
    refine ⟨max (-gB.lbOf) gB.ubOf * ((qToReal hi - qToReal lo) / 2), ?_, ?_⟩
    · have hw2 := Bmem_scalePow2 hwB (-1)
      rw [show (qToReal hi - qToReal lo) * (2 : ℝ) ^ (-1 : Int) = (qToReal hi - qToReal lo) / 2 by
        norm_num; ring] at hw2
      exact Bmem_mul (Bmem_max (Bmem_neg hglo_mem) hghi_mem) hw2
    · have hgok : gB.ok = true := by have := (B.max_ok (B.mul_ok hok).1).2; rw [← hhi_eq, B.upperBall_ok] at this; exact this
      have hg_abs : |g| ≤ max (-gB.lbOf) gB.ubOf := by
        rw [abs_le]; exact ⟨by linarith [lbOf_le_of_Bmem hg hgok, le_max_left (-gB.lbOf) gB.ubOf],
          le_trans (le_ubOf_of_Bmem hg hgok) (le_max_right _ _)⟩
      have hx_abs : |x - qToReal (qMid lo hi)| ≤ (qToReal hi - qToReal lo) / 2 := by
        rw [qMid_toReal hlo hhi, abs_le]; constructor <;> linarith [hx.1, hx.2]
      have hprod : |g * (x - qToReal (qMid lo hi))| ≤ max (-gB.lbOf) gB.ubOf * ((qToReal hi - qToReal lo) / 2) := by
        rw [abs_mul]; exact mul_le_mul hg_abs hx_abs (abs_nonneg _) (le_trans (abs_nonneg g) hg_abs)
      linarith [(abs_le.mp hprod).1]

/-- Helper for one corner in `checkLeafLip`: builds a smooth lower-bound function `f(t)` along the
segment `(u(t), v(t))` matching `cornerVal`, optional `M_0` contribution (`includeM0`), and MVT gradient box! -/
private lemma lip_corner_bound {ctx : EllCtx} {sp : EllSpec} {signKNeg : Bool}
    (hc : EllCtxValid ctx sp signKNeg) (skip useSb includeM0 : Bool)
    {ul uh vl vh : QPair} (hdul : 0 < ul.2) (hduh : 0 < uh.2) (hdvl : 0 < vl.2) (hdvh : 0 < vh.2)
    (iul iuh ivl ivh iuv ivv : Nat) (th : B) (nEx : Nat)
    {uv vv : QPair} (_hduv : 0 < uv.2) (_hdvv : 0 < vv.2)
    (huv_b : qToReal uv ∈ Icc (qToReal ul) (qToReal uh))
    (hvv_b : qToReal vv ∈ Icc (qToReal vl) (qToReal vh))
    (hul0 : 0 ≤ qToReal ul) (huh1 : qToReal uh ≤ 1)
    (hvl0 : 0 ≤ qToReal vl) (hvh1 : qToReal vh ≤ 1)
    {u v : ℝ} (hub : u ∈ Icc (qToReal ul) (qToReal uh)) (hvb : v ∈ Icc (qToReal vl) (qToReal vh)) :
    let gradB := if skip || useSb then (B.zero, B.zero) else evalCGradBoxQ ctx.sb ctx.ppfTbl ul uh vl vh iul iuh ivl ivh
    let valB :=
      if useSb then B.add (evalLsbQ ctx.tblSb ctx.ppfTbl ul vl iul ivl) ctx.sb.eps
      else if !skip then B.mul ctx.sb.c (evalEllFQ ctx.sb ctx.tblR0 ctx.ppfTbl uv vv iuv ivv th nEx)
      else B.mul ctx.sb.c (evalEllFQ ctx.sb ctx.tblR0 ctx.ppfTbl ul vl iul ivl th nEx)
    let useM0 := includeM0 && !useSb && qLe (1, 1) (qAdd ul vl)
    let m0R : ℝ := if !includeM0 || useSb then 0
      else (1 - sp.c_ell) * (if useM0 then qToReal uv + qToReal vv - 1 else max 0 (qToReal ul + qToReal vl - 1))
    let m0Slope : ℝ := if useM0 then (1 - sp.c_ell) else 0
    ∃ f : ℝ → ℝ,
      f 1 ≤ ellPhiTilde sp u v + sp.eps ∧
      Bmem valB (f 0 - m0R) ∧
      ContinuousOn f (Icc 0 1) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ∃ ga gb,
        Bmem gradB.1 ga ∧ Bmem gradB.2 gb ∧
        HasDerivAt f ((ga + m0Slope) * (u - qToReal uv) + (gb + m0Slope) * (v - qToReal vv)) t := by
  dsimp only
  have hrsb_0 : 0 < sp.r_sb := lt_trans (lt_trans hc.hsp.r0_pos hc.hsp.r0_lt_r1) hc.hsp.r1_lt_rsb
  have hrsb : |-sp.r_sb| < 1 := by rw [abs_neg, abs_of_pos hrsb_0]; exact hc.hsp.rsb_lt_one
  have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨le_trans hul0 hub.1, le_trans hub.2 huh1⟩
  have hv01 : v ∈ Icc (0 : ℝ) 1 := ⟨le_trans hvl0 hvb.1, le_trans hvb.2 hvh1⟩
  have hul01 : qToReal ul ∈ Icc (0 : ℝ) 1 := ⟨hul0, le_trans (le_trans hub.1 hub.2) huh1⟩
  have hvl01 : qToReal vl ∈ Icc (0 : ℝ) 1 := ⟨hvl0, le_trans (le_trans hvb.1 hvb.2) hvh1⟩
  have huv01 : qToReal uv ∈ Icc (0 : ℝ) 1 := ⟨le_trans hul0 huv_b.1, le_trans huv_b.2 huh1⟩
  have hvv01 : qToReal vv ∈ Icc (0 : ℝ) 1 := ⟨le_trans hvl0 hvv_b.1, le_trans hvv_b.2 hvh1⟩
  cases useSb
  · -- `useSb = false`: use `ellPhiHat sp u v = c * ellF + (1 - c) * M_0`!
    simp only [Bool.false_eq_true, Bool.not_false, Bool.and_true, Bool.or_false, ↓reduceIte]
    set useM0 := includeM0 && qLe (1, 1) (qAdd ul vl)
    let m0f : ℝ → ℝ := fun t =>
      if !includeM0 then 0
      else if useM0 then (1 - sp.c_ell) * ((qToReal uv + t * (u - qToReal uv)) + (qToReal vv + t * (v - qToReal vv)) - 1)
      else (1 - sp.c_ell) * max 0 (qToReal ul + qToReal vl - 1)
    have hm0f_le : m0f 1 ≤ (1 - sp.c_ell) * max 0 (u + v - 1) := by
      dsimp [m0f]
      cases includeM0
      · simp only [Bool.not_false, ↓reduceIte]
        exact mul_nonneg (by linarith [hc.hsp.c_lt_one]) (le_max_left _ _)
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        split_ifs with hm
        · have hm' : qLe (1, 1) (qAdd ul vl) = true := by simpa [useM0] using hm
          have h1 : 1 ≤ qToReal ul + qToReal vl := by
            have := qPairLe_sound hm'; rw [qAdd_toReal hdul hdvl] at this
            rw [show qToReal (1, 1) = 1 by unfold qToReal; norm_num] at this; exact this
          have hlin : qToReal uv + 1 * (u - qToReal uv) + (qToReal vv + 1 * (v - qToReal vv)) - 1 = u + v - 1 := by ring
          rw [hlin, max_eq_right (by linarith [hub.1, hvb.1])]
        · exact mul_le_mul_of_nonneg_left (max_le_max_left 0 (by linarith [hub.1, hvb.1])) (by linarith [hc.hsp.c_lt_one])
    have hm0f0 : m0f 0 = if !includeM0 then 0
        else (1 - sp.c_ell) * (if useM0 then qToReal uv + qToReal vv - 1 else max 0 (qToReal ul + qToReal vl - 1)) := by
      dsimp [m0f]
      cases includeM0
      · simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> ring
    have hm0f_cont : ContinuousOn m0f (Icc 0 1) := by
      dsimp [m0f]; split_ifs <;> fun_prop
    have hm0f_d : ∀ t : ℝ, HasDerivAt m0f
        ((if useM0 then (1 - sp.c_ell) else 0) * (u - qToReal uv) +
         (if useM0 then (1 - sp.c_ell) else 0) * (v - qToReal vv)) t := fun t => by
      dsimp [m0f]
      cases includeM0
      · simp only [useM0, Bool.false_and, Bool.false_eq_true, Bool.not_false, ↓reduceIte, zero_mul, add_zero]
        exact hasDerivAt_const t (0 : ℝ)
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · have h1 : HasDerivAt (fun τ => qToReal uv + τ * (u - qToReal uv)) (u - qToReal uv) t := by
            simpa [one_mul] using ((hasDerivAt_id t).mul_const (u - qToReal uv)).const_add (qToReal uv)
          have h2 : HasDerivAt (fun τ => qToReal vv + τ * (v - qToReal vv)) (v - qToReal vv) t := by
            simpa [one_mul] using ((hasDerivAt_id t).mul_const (v - qToReal vv)).const_add (qToReal vv)
          exact (((h1.add h2).sub_const 1).const_mul (1 - sp.c_ell)).congr_deriv (by ring)
        · simp only [zero_mul, add_zero]
          exact hasDerivAt_const t ((1 - sp.c_ell) * max 0 (qToReal ul + qToReal vl - 1))
    cases skip
    · -- `skip = false`: smooth `c * ellF` + `m0f`!
      simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte]
      obtain ⟨hcontF, hderivF⟩ := mvt_cEllF_box hc.hsp hc.hhess hc.hsb hc.hppf iul iuh ivl ivh
        hdul hduh hdvl hdvh huv01 hu01 hvv01 hv01 huv_b hub hvv_b hvb
      refine ⟨fun t => sp.c_ell * ellF sp (qToReal uv + t * (u - qToReal uv)) (qToReal vv + t * (v - qToReal vv)) + m0f t,
        ?_, ?_, hcontF.add hm0f_cont, fun t ht => ?_⟩
      · dsimp only
        have h1 : qToReal uv + 1 * (u - qToReal uv) = u := by ring
        have h2 : qToReal vv + 1 * (v - qToReal vv) = v := by ring
        rw [h1, h2]
        have hphi : ellPhiHat sp u v ≤ ellPhiTilde sp u v + sp.eps := by
          unfold ellPhiTilde; linarith [le_max_left (ellPhiHat sp u v - sp.eps) (gaussLambda (-sp.r_sb) u v)]
        unfold ellPhiHat at hphi; linarith
      · simp only [zero_mul, add_zero, hm0f0, add_sub_cancel_right]
        obtain ⟨th0B, nR0, htblR0, hth0⟩ := hc.htblR0
        rw [htblR0]
        exact Bmem_mul hc.hsb.c (Bmem_evalEllFQ hc.hsp hc.hsb nR0 hth0 hc.hppf huv01 hvv01 iuv ivv th nEx)
      · obtain ⟨ga, gb, hga, hgb, hdF⟩ := hderivF t ht
        exact ⟨ga, gb, hga, hgb, (hdF.add (hm0f_d t)).congr_deriv (by ring)⟩
    · -- `skip = true`: constant `c * ellF ul vl` + `m0f`!
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun t => sp.c_ell * ellF sp (qToReal ul) (qToReal vl) + m0f t,
        ?_, ?_, continuousOn_const.add hm0f_cont, fun t _ => ?_⟩
      · have hF_mono : ellF sp (qToReal ul) (qToReal vl) ≤ ellF sp u v := by
          have hlip := coordOneLipschitzOn01_ellF hc.hsp hc.hhess
          have h1 := (hlip.1 (qToReal ul) u (qToReal vl) hul01 hu01 hub.1 hvl01).1
          have h2 := (hlip.2 u (qToReal vl) v hu01 hvl01 hv01 hvb.1).1
          linarith
        have hphi : ellPhiHat sp u v ≤ ellPhiTilde sp u v + sp.eps := by
          unfold ellPhiTilde; linarith [le_max_left (ellPhiHat sp u v - sp.eps) (gaussLambda (-sp.r_sb) u v)]
        unfold ellPhiHat at hphi; nlinarith [hc.hsp.c_pos]
      · simp only [hm0f0, add_sub_cancel_right]
        obtain ⟨th0B, nR0, htblR0, hth0⟩ := hc.htblR0
        rw [htblR0]
        exact Bmem_mul hc.hsb.c (Bmem_evalEllFQ hc.hsp hc.hsb nR0 hth0 hc.hppf hul01 hvl01 iul ivl th nEx)
      · exact ⟨0, 0, Bmem_zero, Bmem_zero, ((hasDerivAt_const t _).add (hm0f_d t)).congr_deriv (by ring)⟩
  · -- `useSb = true`: constant `gaussLambda (-r_sb) ul vl + eps`!
    simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun _ => gaussLambda (-sp.r_sb) (qToReal ul) (qToReal vl) + sp.eps,
      ?_, ?_, continuousOn_const, fun t _ => ⟨0, 0, Bmem_zero, Bmem_zero, by
        simpa using hasDerivAt_const t _⟩⟩
    · have hL_mono : gaussLambda (-sp.r_sb) (qToReal ul) (qToReal vl) ≤ gaussLambda (-sp.r_sb) u v := by
        have hlip := coordOneLipschitzOn01_gaussLambda hrsb
        have h1 := (hlip.1 (qToReal ul) u (qToReal vl) hul01 hu01 hub.1 hvl01).1
        have h2 := (hlip.2 u (qToReal vl) v hu01 hvl01 hv01 hvb.1).1
        linarith
      unfold ellPhiTilde; linarith [le_max_right (ellPhiHat sp u v - sp.eps) (gaussLambda (-sp.r_sb) u v)]
    · obtain ⟨thSbB, nSb, htblSb, hthSb⟩ := hc.htblSb
      rw [sub_zero, htblSb]
      exact Bmem_add (Bmem_evalLsbQ nSb hrsb_0.le hc.hsp.rsb_lt_one hthSb hc.hppf hul01 hvl01 iul ivl) hc.hsb.eps

/-- Soundness of Rule 5 (`checkLeafLip`) on any 4D box `b ⊆ [0, 1]⁴`. -/
theorem checkLeafLip_sound {ctx : EllCtx} {sp : EllSpec} {signKNeg : Bool}
    (hc : EllCtxValid ctx sp signKNeg)
    {b : Box4Q} (hb_d : b.denPos)
    (hb_01 : 0 ≤ qToReal b.upl ∧ qToReal b.uph ≤ 1 ∧ 0 ≤ qToReal b.uml ∧ qToReal b.umh ≤ 1 ∧
             0 ≤ qToReal b.vpl ∧ qToReal b.vph ≤ 1 ∧ 0 ≤ qToReal b.vml ∧ qToReal b.vmh ≤ 1)
    {sPm sMp sPp sMm : Bool}
    {iupl iuph iuml iumh ivpl ivph ivml ivmh ial iah ibl ibh : Nat}
    {iupv iumv ivpv ivmv iav ibv : Nat}
    {thPm thMp thPp thMm th0 : B} {nEx : Nat}
    (hchk : checkLeafLip ctx b sPm sMp sPp sMm iupl iuph iuml iumh ivpl ivph ivml ivmh ial iah ibl ibh
      iupv iumv ivpv ivmv iav ibv thPm thMp thPp thMm th0 nEx = true)
    {a b_ h l : ℝ} (hsum : a + b_ ≤ 1)
    (hmem : InBox4Q b (a + h) (a - h) (b_ + l) (b_ - l)) :
    0 ≤ twoPtOp sp.r (ellPhiTilde sp) a b_ h (if signKNeg then -l else l) := by
  obtain ⟨dupl, duph, duml, dumh, dvpl, dvph, dvml, dvmh⟩ := hb_d
  obtain ⟨bu1, bu2, bu3, bu4, bv1, bv2, bv3, bv4⟩ := hb_01
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := hmem
  have hapI : a + h ∈ Icc (0 : ℝ) 1 := ⟨le_trans bu1 m1, le_trans m2 bu2⟩
  have hamI : a - h ∈ Icc (0 : ℝ) 1 := ⟨le_trans bu3 m3, le_trans m4 bu4⟩
  have hbpI : b_ + l ∈ Icc (0 : ℝ) 1 := ⟨le_trans bv1 m5, le_trans m6 bv2⟩
  have hbmI : b_ - l ∈ Icc (0 : ℝ) 1 := ⟨le_trans bv3 m7, le_trans m8 bv4⟩
  have hk_bp : b_ + (if signKNeg then -l else l) ∈ Icc (0 : ℝ) 1 := by
    cases signKNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg] <;> assumption
  have hk_bm : b_ - (if signKNeg then -l else l) ∈ Icc (0 : ℝ) 1 := by
    cases signKNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add] <;> assumption
  by_cases hdom : ellPhiHat sp a b_ - sp.eps ≤ gaussLambda (-sp.r_sb) a b_
  · exact twoPtOp_ellPhiTilde_nonneg_of_sb_dom hc.hsp hc.hsb_sin hapI hamI hk_bp hk_bm hdom
  push Not at hdom
  have hcenter : ellPhiTilde sp a b_ = sp.c_ell * ellF sp a b_ - sp.eps := by
    unfold ellPhiTilde; rw [max_eq_left hdom.le]
    unfold ellPhiHat; rw [max_eq_left (by linarith)]; ring
  rw [twoPtOp_eq_wOpp_wSam, hcenter]
  set wO := wOppVal sp.r signKNeg; set wS := wSamVal sp.r signKNeg
  have hr1 : sp.r < 1 := lt_trans hc.hsp.r_lt_r0 (lt_trans hc.hsp.r0_lt_r1 hc.hsp.r1_lt_one)
  have hwO : 0 < wO := wOppVal_pos hc.hsp.r_pos hr1 signKNeg
  have hwS : 0 < wS := wSamVal_pos hc.hsp.r_pos hr1 signKNeg
  have hwSum : 2 * wO + 2 * wS = 1 := wOppVal_add_wSamVal sp.r signKNeg
  -- Unpack `checkLeafLip` locals!
  unfold checkLeafLip at hchk; dsimp only at hchk
  set al := qMid b.upl b.uml; set ah := qMid b.uph b.umh
  set bl := qMid b.vpl b.vml; set bh := qMid b.vph b.vmh
  have dal := qMid_den_pos dupl duml; have dah := qMid_den_pos duph dumh
  have dbl := qMid_den_pos dvpl dvml; have dbh := qMid_den_pos dvph dvmh
  have hal_r := qMid_toReal dupl duml; have hah_r := qMid_toReal duph dumh
  have hbl_r := qMid_toReal dvpl dvml; have hbh_r := qMid_toReal dvph dvmh
  set skipPm := (qLe b.upl (0, 1) && qLe (1, 1) b.vmh) || (qLe (1, 1) b.uph && qLe b.vml (0, 1))
  set skipMp := (qLe b.uml (0, 1) && qLe (1, 1) b.vph) || (qLe (1, 1) b.umh && qLe b.vpl (0, 1))
  set skipPp := (qLe b.upl (0, 1) && qLe (1, 1) b.vph) || (qLe (1, 1) b.uph && qLe b.vpl (0, 1))
  set skipMm := (qLe b.uml (0, 1) && qLe (1, 1) b.vmh) || (qLe (1, 1) b.umh && qLe b.vml (0, 1))
  set lPm := if skipPm || sPm then (B.zero, B.zero) else evalCGradBoxQ ctx.sb ctx.ppfTbl b.upl b.uph b.vml b.vmh iupl iuph ivml ivmh
  set lMp := if skipMp || sMp then (B.zero, B.zero) else evalCGradBoxQ ctx.sb ctx.ppfTbl b.uml b.umh b.vpl b.vph iuml iumh ivpl ivph
  set lPp := if skipPp || sPp then (B.zero, B.zero) else evalCGradBoxQ ctx.sb ctx.ppfTbl b.upl b.uph b.vpl b.vph iupl iuph ivpl ivph
  set lMm := if skipMm || sMm then (B.zero, B.zero) else evalCGradBoxQ ctx.sb ctx.ppfTbl b.uml b.umh b.vml b.vmh iuml iumh ivml ivmh
  set l0 := evalCGradBoxQ ctx.sb ctx.ppfTbl al ah bl bh ial iah ibl ibh
  set usePpM0 := !sPp && qLe (1, 1) (qAdd b.upl b.vpl)
  set usePmM0 := !sPm && qLe (1, 1) (qAdd b.upl b.vml)
  set useMpM0 := !sMp && qLe (1, 1) (qAdd b.uml b.vpl)
  set c0Sam := B.mul ctx.sb.c0 ctx.wSam
  set c0Opp := B.mul ctx.sb.c0 ctx.wOpp
  set g0B := B.add (B.sub (B.add (B.mul ctx.wOpp lPm.1) (B.mul ctx.wSam lPp.1)) (B.scalePow2 l0.1 (-1)))
    (B.add (if usePpM0 then c0Sam else B.zero) (if usePmM0 then c0Opp else B.zero))
  set g1B := B.add (B.sub (B.add (B.mul ctx.wOpp lMp.1) (B.mul ctx.wSam lMm.1)) (B.scalePow2 l0.1 (-1)))
    (if useMpM0 then c0Opp else B.zero)
  set g2B := B.add (B.sub (B.add (B.mul ctx.wOpp lMp.2) (B.mul ctx.wSam lPp.2)) (B.scalePow2 l0.2 (-1)))
    (B.add (if usePpM0 then c0Sam else B.zero) (if useMpM0 then c0Opp else B.zero))
  set g3B := B.add (B.sub (B.add (B.mul ctx.wOpp lPm.2) (B.mul ctx.wSam lMm.2)) (B.scalePow2 l0.2 (-1)))
    (if usePmM0 then c0Opp else B.zero)
  set upv := (baumannCoord b.upl b.uph g0B).1; set e0B := (baumannCoord b.upl b.uph g0B).2
  set umv := (baumannCoord b.uml b.umh g1B).1; set e1B := (baumannCoord b.uml b.umh g1B).2
  set vpv := (baumannCoord b.vpl b.vph g2B).1; set e2B := (baumannCoord b.vpl b.vph g2B).2
  set vmv := (baumannCoord b.vml b.vmh g3B).1; set e3B := (baumannCoord b.vml b.vmh g3B).2
  -- Extract vertex denominators and box membership!
  obtain ⟨dupv, hupv_b⟩ := baumannCoord_mem dupl duph (le_trans m1 m2) g0B
  obtain ⟨dumv, humv_b⟩ := baumannCoord_mem duml dumh (le_trans m3 m4) g1B
  obtain ⟨dvpv, hvpv_b⟩ := baumannCoord_mem dvpl dvph (le_trans m5 m6) g2B
  obtain ⟨dvmv, hvmv_b⟩ := baumannCoord_mem dvml dvmh (le_trans m7 m8) g3B
  set av := qMid upv umv; set bv := qMid vpv vmv
  have hav_r : qToReal av = (qToReal upv + qToReal umv) / 2 := qMid_toReal dupv dumv
  have hbv_r : qToReal bv = (qToReal vpv + qToReal vmv) / 2 := qMid_toReal dvpv dvmv
  have hav_b : qToReal av ∈ Icc (qToReal al) (qToReal ah) :=
    ⟨by linarith [hupv_b.1, humv_b.1, hal_r, hav_r], by linarith [hupv_b.2, humv_b.2, hah_r, hav_r]⟩
  have hbv_b : qToReal bv ∈ Icc (qToReal bl) (qToReal bh) :=
    ⟨by linarith [hvpv_b.1, hvmv_b.1, hbl_r, hbv_r], by linarith [hvpv_b.2, hvmv_b.2, hbh_r, hbv_r]⟩
  have ha_b : a ∈ Icc (qToReal al) (qToReal ah) :=
    ⟨by linarith [m1, m3, hal_r], by linarith [m2, m4, hah_r]⟩
  have hb_b : b_ ∈ Icc (qToReal bl) (qToReal bh) :=
    ⟨by linarith [m5, m7, hbl_r], by linarith [m6, m8, hbh_r]⟩
  have ha01 : a ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hapI.1, hamI.1], by linarith [hapI.2, hamI.2]⟩
  have hb01 : b_ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hbpI.1, hbmI.1], by linarith [hbpI.2, hbmI.2]⟩
  have hav01 : qToReal av ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [bu1, bu3, hupv_b.1, humv_b.1, hav_r], by linarith [bu2, bu4, hupv_b.2, humv_b.2, hav_r]⟩
  have hbv01 : qToReal bv ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [bv1, bv3, hvpv_b.1, hvmv_b.1, hbv_r], by linarith [bv2, bv4, hvpv_b.2, hvmv_b.2, hbv_r]⟩
  -- Build smooth surrogate functions for the 4 corners and the center!
  obtain ⟨fPm, hfPm1, hfPm0, hfPmC, hfPmD⟩ := lip_corner_bound hc skipPm sPm true
    dupl duph dvml dvmh iupl iuph ivml ivmh iupv ivmv thPm nEx dupv dvmv hupv_b hvmv_b
    bu1 bu2 bv3 bv4 ⟨m1, m2⟩ ⟨m7, m8⟩
  obtain ⟨fMp, hfMp1, hfMp0, hfMpC, hfMpD⟩ := lip_corner_bound hc skipMp sMp true
    duml dumh dvpl dvph iuml iumh ivpl ivph iumv ivpv thMp nEx dumv dvpv humv_b hvpv_b
    bu3 bu4 bv1 bv2 ⟨m3, m4⟩ ⟨m5, m6⟩
  obtain ⟨fPp, hfPp1, hfPp0, hfPpC, hfPpD⟩ := lip_corner_bound hc skipPp sPp true
    dupl duph dvpl dvph iupl iuph ivpl ivph iupv ivpv thPp nEx dupv dvpv hupv_b hvpv_b
    bu1 bu2 bv1 bv2 ⟨m1, m2⟩ ⟨m5, m6⟩
  obtain ⟨fMm, hfMm1, hfMm0, hfMmC, hfMmD⟩ := lip_corner_bound hc skipMm sMm false
    duml dumh dvml dvmh iuml iumh ivml ivmh iumv ivmv thMm nEx dumv dvmv humv_b hvmv_b
    bu3 bu4 bv3 bv4 ⟨m3, m4⟩ ⟨m7, m8⟩
  obtain ⟨hf0C, hf0D⟩ := mvt_cEllF_box hc.hsp hc.hhess hc.hsb hc.hppf ial iah ibl ibh
    dal dah dbl dbh hav01 ha01 hbv01 hb01 hav_b ha_b hbv_b hb_b
  -- Combine into `Φ(t)` along the straight segment from Baumann vertex to `(a+h, a-h, b+l, b-l)`!
  let Φ : ℝ → ℝ := fun t =>
    wO * (fPm t + fMp t) + wS * (fPp t + fMm t) -
      sp.c_ell * ellF sp (qToReal av + t * (a - qToReal av)) (qToReal bv + t * (b_ - qToReal bv))
  have hΦ_cont : ContinuousOn Φ (Icc 0 1) :=
    (((hfPmC.add hfMpC).const_mul wO).add ((hfPpC.add hfMmC).const_mul wS)).sub hf0C
  have hΦ_diff : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ g0 g1 g2 g3 : ℝ,
      Bmem g0B g0 ∧ Bmem g1B g1 ∧ Bmem g2B g2 ∧ Bmem g3B g3 ∧
      HasDerivAt Φ (g0 * (a + h - qToReal upv) + g1 * (a - h - qToReal umv) +
                    g2 * (b_ + l - qToReal vpv) + g3 * (b_ - l - qToReal vmv)) t := fun t ht => by
    obtain ⟨gaPm, gbPm, hgaPm, hgbPm, hdPm⟩ := hfPmD t ht
    obtain ⟨gaMp, gbMp, hgaMp, hgbMp, hdMp⟩ := hfMpD t ht
    obtain ⟨gaPp, gbPp, hgaPp, hgbPp, hdPp⟩ := hfPpD t ht
    obtain ⟨gaMm, gbMm, hgaMm, hgbMm, hdMm⟩ := hfMmD t ht
    obtain ⟨ga0, gb0, hga0, hgb0, hd0⟩ := hf0D t ht
    have hdiv2 : ∀ {xB : B} {x : ℝ}, Bmem xB x → Bmem (B.scalePow2 xB (-1)) (x / 2) := fun {xB x} hx => by
      have h := Bmem_scalePow2 hx (-1)
      rwa [show x * (2 : ℝ) ^ (-1 : Int) = x / 2 by norm_num; ring] at h
    have hc0Sam : Bmem (if usePpM0 then c0Sam else B.zero)
        (wS * (if usePpM0 then (1 - sp.c_ell) else 0)) := by
      cases usePpM0
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]; exact Bmem_zero
      · simp only [↓reduceIte, mul_comm wS]; exact Bmem_mul hc.hsb.c0 hc.hwSam
    have hc0OppPm : Bmem (if usePmM0 then c0Opp else B.zero)
        (wO * (if usePmM0 then (1 - sp.c_ell) else 0)) := by
      cases usePmM0
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]; exact Bmem_zero
      · simp only [↓reduceIte, mul_comm wO]; exact Bmem_mul hc.hsb.c0 hc.hwOpp
    have hc0OppMp : Bmem (if useMpM0 then c0Opp else B.zero)
        (wO * (if useMpM0 then (1 - sp.c_ell) else 0)) := by
      cases useMpM0
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]; exact Bmem_zero
      · simp only [↓reduceIte, mul_comm wO]; exact Bmem_mul hc.hsb.c0 hc.hwOpp
    refine ⟨wO * gaPm + wS * gaPp - ga0 / 2 + (wS * (if usePpM0 then 1 - sp.c_ell else 0) + wO * (if usePmM0 then 1 - sp.c_ell else 0)),
      wO * gaMp + wS * gaMm - ga0 / 2 + wO * (if useMpM0 then 1 - sp.c_ell else 0),
      wO * gbMp + wS * gbPp - gb0 / 2 + (wS * (if usePpM0 then 1 - sp.c_ell else 0) + wO * (if useMpM0 then 1 - sp.c_ell else 0)),
      wO * gbPm + wS * gbMm - gb0 / 2 + wO * (if usePmM0 then 1 - sp.c_ell else 0),
      Bmem_add (Bmem_sub (Bmem_add (Bmem_mul hc.hwOpp hgaPm) (Bmem_mul hc.hwSam hgaPp)) (hdiv2 hga0)) (Bmem_add hc0Sam hc0OppPm),
      Bmem_add (Bmem_sub (Bmem_add (Bmem_mul hc.hwOpp hgaMp) (Bmem_mul hc.hwSam hgaMm)) (hdiv2 hga0)) hc0OppMp,
      Bmem_add (Bmem_sub (Bmem_add (Bmem_mul hc.hwOpp hgbMp) (Bmem_mul hc.hwSam hgbPp)) (hdiv2 hgb0)) (Bmem_add hc0Sam hc0OppMp),
      Bmem_add (Bmem_sub (Bmem_add (Bmem_mul hc.hwOpp hgbPm) (Bmem_mul hc.hwSam hgbMm)) (hdiv2 hgb0)) hc0OppPm, ?_⟩
    have hdΦ := (((hdPm.add hdMp).const_mul wO).add ((hdPp.add hdMm).const_mul wS)).sub hd0
    refine hdΦ.congr_deriv ?_
    have hda : a - qToReal av = ((a + h - qToReal upv) + (a - h - qToReal umv)) / 2 := by rw [hav_r]; ring
    have hdb : b_ - qToReal bv = ((b_ + l - qToReal vpv) + (b_ - l - qToReal vmv)) / 2 := by rw [hbv_r]; ring
    simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, add_zero]
    rw [hda, hdb]; ring
  obtain ⟨ξ, hξ, hmvt⟩ := exists_deriv_eq_slope Φ zero_lt_one hΦ_cont
    (fun t ht => let ⟨_, _, _, _, _, _, _, _, hd⟩ := hΦ_diff t ht; hd.differentiableAt.differentiableWithinAt)
  obtain ⟨g0, g1, g2, g3, hg0, hg1, hg2, hg3, hdξ⟩ := hΦ_diff ξ hξ
  rw [hdξ.deriv, sub_zero, div_one] at hmvt
  -- Extract `e0B..e3B.ok = true` from `B.pos_ok hchk` and apply `baumannCoord_err`!
  have herr_ok : (B.add (B.add e0B e1B) (B.add e2B e3B)).ok = true := (B.sub_ok (B.pos_ok hchk)).2
  have he0_ok : e0B.ok = true := (B.add_ok (B.add_ok herr_ok).1).1
  have he1_ok : e1B.ok = true := (B.add_ok (B.add_ok herr_ok).1).2
  have he2_ok : e2B.ok = true := (B.add_ok (B.add_ok herr_ok).2).1
  have he3_ok : e3B.ok = true := (B.add_ok (B.add_ok herr_ok).2).2
  obtain ⟨e0, he0B, he0_le⟩ := baumannCoord_err dupl duph ⟨m1, m2⟩ hg0 he0_ok
  obtain ⟨e1, he1B, he1_le⟩ := baumannCoord_err duml dumh ⟨m3, m4⟩ hg1 he1_ok
  obtain ⟨e2, he2B, he2_le⟩ := baumannCoord_err dvpl dvph ⟨m5, m6⟩ hg2 he2_ok
  obtain ⟨e3, he3B, he3_le⟩ := baumannCoord_err dvml dvmh ⟨m7, m8⟩ hg3 he3_ok
  -- Enclose `Φ(0)` via `Lv + m0V`!
  have hf0B : Bmem (B.mul ctx.sb.c (evalEllFQ ctx.sb ctx.tblR0 ctx.ppfTbl av bv iav ibv th0 nEx))
      (sp.c_ell * ellF sp (qToReal av) (qToReal bv)) := by
    obtain ⟨th0B, nR0, htblR0, hth0⟩ := hc.htblR0
    rw [htblR0]
    exact Bmem_mul hc.hsb.c (Bmem_evalEllFQ hc.hsp hc.hsb nR0 hth0 hc.hppf hav01 hbv01 iav ibv th0 nEx)
  set mPpR : ℝ := if sPp then 0 else (1 - sp.c_ell) * (if usePpM0 then qToReal upv + qToReal vpv - 1 else max 0 (qToReal b.upl + qToReal b.vpl - 1))
  set mPmR : ℝ := if sPm then 0 else (1 - sp.c_ell) * (if usePmM0 then qToReal upv + qToReal vmv - 1 else max 0 (qToReal b.upl + qToReal b.vml - 1))
  set mMpR : ℝ := if sMp then 0 else (1 - sp.c_ell) * (if useMpM0 then qToReal umv + qToReal vpv - 1 else max 0 (qToReal b.uml + qToReal b.vpl - 1))
  simp only [Bool.not_true, Bool.false_or, Bool.true_and] at hfPm0 hfMp0 hfPp0
  simp only [Bool.not_false, Bool.true_or, ↓reduceIte, sub_zero] at hfMm0
  have hm0V_B : Bmem (B.add (B.add
        (if sPp then B.zero else B.mul c0Sam (qToB (if usePpM0 then qSub (qAdd upv vpv) (1, 1) else qM0 b.upl b.vpl)))
        (if sPm then B.zero else B.mul c0Opp (qToB (if usePmM0 then qSub (qAdd upv vmv) (1, 1) else qM0 b.upl b.vml))))
      (if sMp then B.zero else B.mul c0Opp (qToB (if useMpM0 then qSub (qAdd umv vpv) (1, 1) else qM0 b.uml b.vpl))))
      (wS * mPpR + wO * mPmR + wO * mMpR) := by
    have hPpM : Bmem (if sPp then B.zero else B.mul c0Sam (qToB (if usePpM0 then qSub (qAdd upv vpv) (1, 1) else qM0 b.upl b.vpl))) (wS * mPpR) := by
      dsimp only [mPpR]; cases sPp
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hq : Bmem (qToB (if usePpM0 then qSub (qAdd upv vpv) (1, 1) else qM0 b.upl b.vpl))
            (if usePpM0 then qToReal upv + qToReal vpv - 1 else max 0 (qToReal b.upl + qToReal b.vpl - 1)) := by
          split_ifs
          · have hsub : qToReal (qSub (qAdd upv vpv) (1, 1)) = qToReal upv + qToReal vpv - 1 := by
              rw [qSub_toReal (qAdd_den_pos dupv dvpv) (show 0 < ((1, 1) : QPair).2 by decide), qAdd_toReal dupv dvpv,
                show qToReal (1, 1) = 1 by unfold qToReal; norm_num]
            rw [← hsub]; exact Bmem_qToB _
          · rw [← qM0_toReal dupl dvpl]; exact Bmem_qToB _
        have hm := Bmem_mul (Bmem_mul hc.hsb.c0 hc.hwSam) hq
        rwa [show (1 - sp.c_ell) * wS * (if usePpM0 then qToReal upv + qToReal vpv - 1 else max 0 (qToReal b.upl + qToReal b.vpl - 1)) =
            wS * ((1 - sp.c_ell) * (if usePpM0 then qToReal upv + qToReal vpv - 1 else max 0 (qToReal b.upl + qToReal b.vpl - 1))) by ring] at hm
      · simp only [↓reduceIte, mul_zero]; exact Bmem_zero
    have hPmM : Bmem (if sPm then B.zero else B.mul c0Opp (qToB (if usePmM0 then qSub (qAdd upv vmv) (1, 1) else qM0 b.upl b.vml))) (wO * mPmR) := by
      dsimp only [mPmR]; cases sPm
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hq : Bmem (qToB (if usePmM0 then qSub (qAdd upv vmv) (1, 1) else qM0 b.upl b.vml))
            (if usePmM0 then qToReal upv + qToReal vmv - 1 else max 0 (qToReal b.upl + qToReal b.vml - 1)) := by
          split_ifs
          · have hsub : qToReal (qSub (qAdd upv vmv) (1, 1)) = qToReal upv + qToReal vmv - 1 := by
              rw [qSub_toReal (qAdd_den_pos dupv dvmv) (show 0 < ((1, 1) : QPair).2 by decide), qAdd_toReal dupv dvmv,
                show qToReal (1, 1) = 1 by unfold qToReal; norm_num]
            rw [← hsub]; exact Bmem_qToB _
          · rw [← qM0_toReal dupl dvml]; exact Bmem_qToB _
        have hm := Bmem_mul (Bmem_mul hc.hsb.c0 hc.hwOpp) hq
        rwa [show (1 - sp.c_ell) * wO * (if usePmM0 then qToReal upv + qToReal vmv - 1 else max 0 (qToReal b.upl + qToReal b.vml - 1)) =
            wO * ((1 - sp.c_ell) * (if usePmM0 then qToReal upv + qToReal vmv - 1 else max 0 (qToReal b.upl + qToReal b.vml - 1))) by ring] at hm
      · simp only [↓reduceIte, mul_zero]; exact Bmem_zero
    have hMpM : Bmem (if sMp then B.zero else B.mul c0Opp (qToB (if useMpM0 then qSub (qAdd umv vpv) (1, 1) else qM0 b.uml b.vpl))) (wO * mMpR) := by
      dsimp only [mMpR]; cases sMp
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hq : Bmem (qToB (if useMpM0 then qSub (qAdd umv vpv) (1, 1) else qM0 b.uml b.vpl))
            (if useMpM0 then qToReal umv + qToReal vpv - 1 else max 0 (qToReal b.uml + qToReal b.vpl - 1)) := by
          split_ifs
          · have hsub : qToReal (qSub (qAdd umv vpv) (1, 1)) = qToReal umv + qToReal vpv - 1 := by
              rw [qSub_toReal (qAdd_den_pos dumv dvpv) (show 0 < ((1, 1) : QPair).2 by decide), qAdd_toReal dumv dvpv,
                show qToReal (1, 1) = 1 by unfold qToReal; norm_num]
            rw [← hsub]; exact Bmem_qToB _
          · rw [← qM0_toReal duml dvpl]; exact Bmem_qToB _
        have hm := Bmem_mul (Bmem_mul hc.hsb.c0 hc.hwOpp) hq
        rwa [show (1 - sp.c_ell) * wO * (if useMpM0 then qToReal umv + qToReal vpv - 1 else max 0 (qToReal b.uml + qToReal b.vpl - 1)) =
            wO * ((1 - sp.c_ell) * (if useMpM0 then qToReal umv + qToReal vpv - 1 else max 0 (qToReal b.uml + qToReal b.vpl - 1))) by ring] at hm
      · simp only [↓reduceIte, mul_zero]; exact Bmem_zero
    exact Bmem_add (Bmem_add hPpM hPmM) hMpM
  have hLvB := Bmem_sub (Bmem_add (Bmem_mul hc.hwOpp (Bmem_add hfPm0 hfMp0))
    (Bmem_mul hc.hwSam (Bmem_add hfPp0 hfMm0))) hf0B
  have herrB := Bmem_add (Bmem_add he0B he1B) (Bmem_add he2B he3B)
  have hpos := B.pos_sound hchk (Bmem_sub (Bmem_add hLvB hm0V_B) herrB)
  have hΦ0_eq : Φ 0 = wO * (fPm 0 + fMp 0) + wS * (fPp 0 + fMm 0) - sp.c_ell * ellF sp (qToReal av) (qToReal bv) := by
    dsimp [Φ]; simp only [zero_mul, add_zero]
  have hΦ1_eq : Φ 1 = wO * (fPm 1 + fMp 1) + wS * (fPp 1 + fMm 1) - sp.c_ell * ellF sp a b_ := by
    dsimp [Φ]; simp only [one_mul, add_sub_cancel]
  have hΦ1_le : Φ 1 ≤ wO * (ellPhiTilde sp (a + h) (b_ - l) + ellPhiTilde sp (a - h) (b_ + l)) +
      wS * (ellPhiTilde sp (a + h) (b_ + l) + ellPhiTilde sp (a - h) (b_ - l)) - (sp.c_ell * ellF sp a b_ - sp.eps) := by
    rw [hΦ1_eq]
    linarith [mul_le_mul_of_nonneg_left hfPm1 hwO.le, mul_le_mul_of_nonneg_left hfMp1 hwO.le,
      mul_le_mul_of_nonneg_left hfPp1 hwS.le, mul_le_mul_of_nonneg_left hfMm1 hwS.le,
      show (2 * wO + 2 * wS) * sp.eps = sp.eps by rw [hwSum, one_mul]]
  linarith

/-! ## 3. Soundness of Adaptive 2D (`checkEll2DTree`) and 4D (`checkEll4DTree`) Shards -/

private lemma propBox2D_subset_01 {al ah bl bh : QPair}
    (h1 : 0 < al.2) (h2 : 0 < ah.2) (h3 : 0 < bl.2) (h4 : 0 < bh.2)
    (h01 : 0 ≤ qToReal al ∧ qToReal ah ≤ 1 ∧ 0 ≤ qToReal bl ∧ qToReal bh ≤ 1) :
    let p := propBox2D al ah bl bh
    0 ≤ qToReal p.1 ∧ qToReal p.2.1 ≤ 1 ∧ 0 ≤ qToReal p.2.2.1 ∧ qToReal p.2.2.2 ≤ 1 := by
  dsimp only [propBox2D]
  have hbl1_d := qMax_den_pos h3 h1
  have hah1_d := qMin_den_pos h2 h4
  refine ⟨h01.1, ?_, ?_, ?_⟩
  · rw [qMin_toReal hah1_d (qSub_den_pos (show 0 < ((1, 1) : QPair).2 by decide) hbl1_d), qMin_toReal h2 h4]
    exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) h01.2.1)
  · rw [qMax_toReal h3 h1]; exact le_trans h01.2.2.1 (le_max_left _ _)
  · rw [qMin_toReal h4 (qSub_den_pos (show 0 < ((1, 1) : QPair).2 by decide) h1)]; exact le_trans (min_le_left _ _) h01.2.2.2

/-- Soundness of the recursive 2D checker `checkEll2DTree` (SB dominance + 2D ray-cone collar). -/
theorem checkEll2DTree_sound {ctx : EllCtx} {sp : EllSpec} {signKNeg : Bool}
    (hc : EllCtxValid ctx sp signKNeg)
    {hCap lCap : QPair} (_hdH : 0 < hCap.2) (_hdL : 0 < lCap.2) :
    ∀ (tree : Ell2DTree) (al ah bl bh : QPair),
      0 < al.2 → 0 < ah.2 → 0 < bl.2 → 0 < bh.2 →
      0 ≤ qToReal al → qToReal ah ≤ 1 → 0 ≤ qToReal bl → qToReal bh ≤ 1 →
      checkEll2DTree ctx hCap lCap al ah bl bh tree = true →
      ∀ {a b h l : ℝ},
        qToReal al ≤ a → a ≤ qToReal ah → qToReal bl ≤ b → b ≤ qToReal bh →
        a ≤ b → a + b ≤ 1 → 0 ≤ h → h ≤ qToReal hCap → 0 ≤ l → l ≤ qToReal lCap →
        a + h ∈ Icc (0 : ℝ) 1 → a - h ∈ Icc (0 : ℝ) 1 →
        b + l ∈ Icc (0 : ℝ) 1 → b - l ∈ Icc (0 : ℝ) 1 →
        0 ≤ twoPtOp sp.r (ellPhiTilde sp) a b h (if signKNeg then -l else l) := by
  intro tree
  induction tree with
  | pruned =>
    intro al0 ah0 bl0 bh0 d1 d2 d3 d4 _ _ _ _ hchk a b h l ha1 ha2 hb1 hb2 hab hsum _ _ _ _ _ _ _ _
    unfold checkEll2DTree at hchk; dsimp only at hchk
    obtain ⟨pd1, pd2, pd3, pd4⟩ := propBox2D_denPos d1 d2 d3 d4
    obtain ⟨pa1, pa2, pb1, pb2⟩ := propBox2D_sound d1 d2 d3 d4 ha1 ha2 hb1 hb2 hab hsum
    rcases Bool.or_eq_true_iff.mp hchk with hlt | hlt
    · linarith [(qLt_iff_lt pd2 pd1).mp hlt]
    · linarith [(qLt_iff_lt pd4 pd3).mp hlt]
  | sbFast =>
    intro al0 ah0 bl0 bh0 d1 d2 d3 d4 b1 b2 b3 b4 hchk a b h l ha1 ha2 hb1 hb2 hab hsum _ _ _ _ hap ham hbp hbm
    unfold checkEll2DTree at hchk; dsimp only at hchk
    obtain ⟨pd1, pd2, pd3, pd4⟩ := propBox2D_denPos d1 d2 d3 d4
    obtain ⟨pa1, pa2, pb1, pb2⟩ := propBox2D_sound d1 d2 d3 d4 ha1 ha2 hb1 hb2 hab hsum
    split_ifs at hchk with hemp
    · rcases Bool.or_eq_true_iff.mp hemp with hlt | hlt
      · linarith [(qLt_iff_lt pd2 pd1).mp hlt]
      · linarith [(qLt_iff_lt pd4 pd3).mp hlt]
    · have hk_bp : b + (if signKNeg then -l else l) ∈ Icc (0 : ℝ) 1 := by
        cases signKNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg] <;> assumption
      have hk_bm : b - (if signKNeg then -l else l) ∈ Icc (0 : ℝ) 1 := by
        cases signKNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add] <;> assumption
      exact twoPtOp_ellPhiTilde_nonneg_of_sb_dom hc.hsp hc.hsb_sin hap ham hk_bp hk_bm
        (checkSBFast_sound hc.hsp hc.hsb pd2 pd4 hchk ⟨le_trans b1 ha1, le_trans ha2 b2⟩
          ⟨le_trans b3 hb1, le_trans hb2 b4⟩ pa2 pb2)
  | sbMono iah ibh ial ibl thAhBh nEx =>
    intro al0 ah0 bl0 bh0 d1 d2 d3 d4 b1 b2 b3 b4 hchk a b h l ha1 ha2 hb1 hb2 hab hsum _ _ _ _ hap ham hbp hbm
    unfold checkEll2DTree at hchk; dsimp only at hchk
    obtain ⟨pd1, pd2, pd3, pd4⟩ := propBox2D_denPos d1 d2 d3 d4
    obtain ⟨pa1, pa2, pb1, pb2⟩ := propBox2D_sound d1 d2 d3 d4 ha1 ha2 hb1 hb2 hab hsum
    obtain ⟨p01, p02, p03, p04⟩ := propBox2D_subset_01 d1 d2 d3 d4 ⟨b1, b2, b3, b4⟩
    split_ifs at hchk with hemp
    · rcases Bool.or_eq_true_iff.mp hemp with hlt | hlt
      · linarith [(qLt_iff_lt pd2 pd1).mp hlt]
      · linarith [(qLt_iff_lt pd4 pd3).mp hlt]
    · have hk_bp : b + (if signKNeg then -l else l) ∈ Icc (0 : ℝ) 1 := by
        cases signKNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg] <;> assumption
      have hk_bm : b - (if signKNeg then -l else l) ∈ Icc (0 : ℝ) 1 := by
        cases signKNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add] <;> assumption
      exact twoPtOp_ellPhiTilde_nonneg_of_sb_dom hc.hsp hc.hsb_sin hap ham hk_bp hk_bm
        (checkSBMono_sound hc pd1 pd2 pd3 pd4 p01 p02 p03 p04 hchk ⟨pa1, pa2⟩ ⟨pb1, pb2⟩)
  | sbMVT ial iah ibl ibh iam ibm thAmBm nEx =>
    intro al0 ah0 bl0 bh0 d1 d2 d3 d4 b1 b2 b3 b4 hchk a b h l ha1 ha2 hb1 hb2 hab hsum _ _ _ _ hap ham hbp hbm
    unfold checkEll2DTree at hchk; dsimp only at hchk
    obtain ⟨pd1, pd2, pd3, pd4⟩ := propBox2D_denPos d1 d2 d3 d4
    obtain ⟨pa1, pa2, pb1, pb2⟩ := propBox2D_sound d1 d2 d3 d4 ha1 ha2 hb1 hb2 hab hsum
    obtain ⟨p01, p02, p03, p04⟩ := propBox2D_subset_01 d1 d2 d3 d4 ⟨b1, b2, b3, b4⟩
    split_ifs at hchk with hemp
    · rcases Bool.or_eq_true_iff.mp hemp with hlt | hlt
      · linarith [(qLt_iff_lt pd2 pd1).mp hlt]
      · linarith [(qLt_iff_lt pd4 pd3).mp hlt]
    · have hk_bp : b + (if signKNeg then -l else l) ∈ Icc (0 : ℝ) 1 := by
        cases signKNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg] <;> assumption
      have hk_bm : b - (if signKNeg then -l else l) ∈ Icc (0 : ℝ) 1 := by
        cases signKNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add] <;> assumption
      exact twoPtOp_ellPhiTilde_nonneg_of_sb_dom hc.hsp hc.hsb_sin hap ham hk_bp hk_bm
        (checkSBMVT_sound hc pd1 pd2 pd3 pd4 p01 p02 p03 p04 hchk ⟨pa1, pa2⟩ ⟨pb1, pb2⟩)
  | collarCone hMax lMax ialM iahP iblM ibhP =>
    intro al0 ah0 bl0 bh0 d1 d2 d3 d4 _ _ _ _ hchk a b h l ha1 ha2 hb1 hb2 hab hsum hh0 hhCap hl0 hlCap _ _ _ _
    unfold checkEll2DTree at hchk; dsimp only at hchk
    obtain ⟨pd1, pd2, pd3, pd4⟩ := propBox2D_denPos d1 d2 d3 d4
    obtain ⟨pa1, pa2, pb1, pb2⟩ := propBox2D_sound d1 d2 d3 d4 ha1 ha2 hb1 hb2 hab hsum
    set al := (propBox2D al0 ah0 bl0 bh0).1
    set ah := (propBox2D al0 ah0 bl0 bh0).2.1
    set bl := (propBox2D al0 ah0 bl0 bh0).2.2.1
    set bh := (propBox2D al0 ah0 bl0 bh0).2.2.2
    split_ifs at hchk with hemp hcaps hdom
    · rcases Bool.or_eq_true_iff.mp hemp with hlt | hlt
      · linarith [(qLt_iff_lt pd2 pd1).mp hlt]
      · linarith [(qLt_iff_lt pd4 pd3).mp hlt]
    · simp only [Bool.not_eq_true'] at hcaps hdom
      have hcaps' : qLe hCap hMax = true ∧ qLe lCap lMax = true := by
        cases c1 : qLe hCap hMax <;> cases c2 : qLe lCap lMax <;> simp_all
      have hhMax : h ≤ qToReal hMax := le_trans hhCap (qPairLe_sound hcaps'.1)
      have hlMax : l ≤ qToReal lMax := le_trans hlCap (qPairLe_sound hcaps'.2)
      set uLo := qSub al hMax; set uHi := qAdd ah hMax
      set vLo := qSub bl lMax; set vHi := qAdd bh lMax
      cases l1 : lookupPpf ctx.ppfTbl ialM uLo with | none => simp [l1] at hchk | some xLo =>
      cases l2 : lookupPpf ctx.ppfTbl iahP uHi with | none => simp [l1, l2] at hchk | some xHi =>
      cases l3 : lookupPpf ctx.ppfTbl iblM vLo with | none => simp [l1, l2, l3] at hchk | some yLo =>
      cases l4 : lookupPpf ctx.ppfTbl ibhP vHi with | none => simp [l1, l2, l3, l4] at hchk | some yHi =>
      simp only [l1, l2, l3, l4] at hchk
      obtain ⟨puLo0, puLo1, hxLo⟩ := lookupPpf_sound hc.hppf l1
      obtain ⟨puHi0, puHi1, hxHi⟩ := lookupPpf_sound hc.hppf l2
      obtain ⟨pvLo0, pvLo1, hyLo⟩ := lookupPpf_sound hc.hppf l3
      obtain ⟨pvHi0, pvHi1, hyHi⟩ := lookupPpf_sound hc.hppf l4
      have hdHMax : 0 < hMax.2 := by
        by_contra h0; push Not at h0
        have h0' : hMax.2 = 0 := Nat.eq_zero_of_le_zero h0
        have hu0 : qToReal uLo = 0 := by
          change qToReal (qNorm (al.1 * Int.ofNat hMax.2 - hMax.1 * Int.ofNat al.2) (al.2 * hMax.2)) = 0
          rw [h0', mul_zero]; unfold qNorm qToReal; simp
        linarith only [puLo0, hu0]
      have hdLMax : 0 < lMax.2 := by
        by_contra h0; push Not at h0
        have h0' : lMax.2 = 0 := Nat.eq_zero_of_le_zero h0
        have hv0 : qToReal vLo = 0 := by
          change qToReal (qNorm (bl.1 * Int.ofNat lMax.2 - lMax.1 * Int.ofNat bl.2) (bl.2 * lMax.2)) = 0
          rw [h0', mul_zero]; unfold qNorm qToReal; simp
        linarith only [pvLo0, hv0]
      have ruLo : qToReal uLo = qToReal al - qToReal hMax := qSub_toReal pd1 hdHMax
      have ruHi : qToReal uHi = qToReal ah + qToReal hMax := qAdd_toReal pd2 hdHMax
      have rvLo : qToReal vLo = qToReal bl - qToReal lMax := qSub_toReal pd3 hdLMax
      have rvHi : qToReal vHi = qToReal bh + qToReal lMax := qAdd_toReal pd4 hdLMax
      have hap : a + h ∈ Ioo (0 : ℝ) 1 := ⟨by linarith only [puLo0, ruLo, pa1, hh0, hhMax], by linarith only [puHi1, ruHi, pa2, hhMax]⟩
      have ham : a - h ∈ Ioo (0 : ℝ) 1 := ⟨by linarith only [puLo0, ruLo, pa1, hhMax], by linarith only [puHi1, ruHi, pa2, hh0, hhMax]⟩
      have hbp : b + l ∈ Ioo (0 : ℝ) 1 := ⟨by linarith only [pvLo0, rvLo, pb1, hl0, hlMax], by linarith only [pvHi1, rvHi, pb2, hlMax]⟩
      have hbm : b - l ∈ Ioo (0 : ℝ) 1 := ⟨by linarith only [pvLo0, rvLo, pb1, hlMax], by linarith only [pvHi1, rvHi, pb2, hl0, hlMax]⟩
      have hinv_mono : ∀ {u₁ u₂ : ℝ}, 0 < u₁ → u₂ < 1 → u₁ ≤ u₂ → gaussInv u₁ ≤ gaussInv u₂ :=
        fun hu₁ hu₂ hle => strictMonoOn_gaussInv.monotoneOn ⟨hu₁, lt_of_le_of_lt hle hu₂⟩
          ⟨lt_of_lt_of_le hu₁ hle, hu₂⟩ hle
      have hxBox_in : ∀ u ∈ Icc (a - h) (a + h), Bmem (B.hull xLo xHi) (gaussInv u) := fun u hu => by
        have hu_lo : qToReal uLo ≤ u := by linarith only [hu.1, pa1, hhMax, ruLo]
        have hu_hi : u ≤ qToReal uHi := by linarith only [hu.2, pa2, hhMax, ruHi]
        have hlo := hinv_mono puLo0 (lt_of_le_of_lt hu_hi puHi1) hu_lo
        have hhi := hinv_mono (lt_of_lt_of_le puLo0 hu_lo) puHi1 hu_hi
        exact Bmem_hull hxLo hxHi ⟨le_trans (min_le_left _ _) hlo, le_trans hhi (le_max_right _ _)⟩
      have hyBox_in : ∀ v ∈ Icc (b - l) (b + l), Bmem (B.hull yLo yHi) (gaussInv v) := fun v hv => by
        have hv_lo : qToReal vLo ≤ v := by linarith only [hv.1, pb1, hlMax, rvLo]
        have hv_hi : v ≤ qToReal vHi := by linarith only [hv.2, pb2, hlMax, rvHi]
        have hlo := hinv_mono pvLo0 (lt_of_le_of_lt hv_hi pvHi1) hv_lo
        have hhi := hinv_mono (lt_of_lt_of_le pvLo0 hv_lo) pvHi1 hv_hi
        exact Bmem_hull hyLo hyHi ⟨le_trans (min_le_left _ _) hlo, le_trans hhi (le_max_right _ _)⟩
      set dxB := B.div (qToB hMax) (gaussPdfB (B.hull xLo xHi))
      set dyB := B.div (qToB lMax) (gaussPdfB (B.hull yLo yHi))
      have hdx_nn : B.nonneg dxB.upperBall = true := by
        cases h1 : B.nonneg dxB.upperBall
        · unfold checkConeCSCore at hchk; rw [h1] at hchk; simp at hchk
        · rfl
      have hdy_nn : B.nonneg dyB.upperBall = true := by
        cases h1 : B.nonneg dyB.upperBall
        · unfold checkConeCSCore at hchk; rw [h1] at hchk; simp at hchk
        · rfl
      have hdx_ok : dxB.ok = true := by have := B.nonneg_ok hdx_nn; rwa [B.upperBall_ok] at this
      have hdy_ok : dyB.ok = true := by have := B.nonneg_ok hdy_nn; rwa [B.upperBall_ok] at this
      have hdx_ub : (gaussInv (a + h) - gaussInv (a - h)) / 2 ≤ dxB.ubOf := by
        rcases eq_or_lt_of_le hh0 with rfl | hh_pos
        · simp only [add_zero, sub_zero, sub_self, zero_div]
          exact B.nonneg_sound hdx_nn (Bmem_upperBall_ubOf dxB)
        · have hcont : ContinuousOn gaussInv (Icc (a - h) (a + h)) := fun u hu =>
            (hasDerivAt_gaussInv (lt_of_lt_of_le ham.1 hu.1) (lt_of_le_of_lt hu.2 hap.2)).continuousAt.continuousWithinAt
          have hdiff : DifferentiableOn ℝ gaussInv (Ioo (a - h) (a + h)) := fun u hu =>
            (hasDerivAt_gaussInv (lt_trans ham.1 hu.1) (lt_trans hu.2 hap.2)).differentiableAt.differentiableWithinAt
          obtain ⟨ξ, hξ, hmvt⟩ := exists_deriv_eq_slope gaussInv (by linarith) hcont hdiff
          rw [(hasDerivAt_gaussInv (lt_trans ham.1 hξ.1) (lt_trans hξ.2 hap.2)).deriv] at hmvt
          have hden : (a + h) - (a - h) = 2 * h := by ring
          rw [hden] at hmvt
          have hdiff_eq : (gaussInv (a + h) - gaussInv (a - h)) / 2 = h / gaussPdf (gaussInv ξ) := by
            have h2h : 2 * h ≠ 0 := by linarith
            have hp : gaussPdf (gaussInv ξ) ≠ 0 := (gaussPdf_pos _).ne'
            have hmul := (div_eq_iff h2h).mp hmvt.symm
            field_simp [hp] at hmul ⊢; linarith
          rw [hdiff_eq]
          have hle1 : h / gaussPdf (gaussInv ξ) ≤ qToReal hMax / gaussPdf (gaussInv ξ) :=
            div_le_div_of_nonneg_right hhMax (gaussPdf_pos _).le
          have hmem_div : Bmem dxB (qToReal hMax / gaussPdf (gaussInv ξ)) :=
            Bmem_div (Bmem_qToB hMax) (Bmem_gaussPdfB (hxBox_in ξ ⟨hξ.1.le, hξ.2.le⟩))
          exact le_trans hle1 (le_ubOf_of_Bmem hmem_div hdx_ok)
      have hdy_ub : (gaussInv (b + l) - gaussInv (b - l)) / 2 ≤ dyB.ubOf := by
        rcases eq_or_lt_of_le hl0 with rfl | hl_pos
        · simp only [add_zero, sub_zero, sub_self, zero_div]
          exact B.nonneg_sound hdy_nn (Bmem_upperBall_ubOf dyB)
        · have hcont : ContinuousOn gaussInv (Icc (b - l) (b + l)) := fun v hv =>
            (hasDerivAt_gaussInv (lt_of_lt_of_le hbm.1 hv.1) (lt_of_le_of_lt hv.2 hbp.2)).continuousAt.continuousWithinAt
          have hdiff : DifferentiableOn ℝ gaussInv (Ioo (b - l) (b + l)) := fun v hv =>
            (hasDerivAt_gaussInv (lt_trans hbm.1 hv.1) (lt_trans hv.2 hbp.2)).differentiableAt.differentiableWithinAt
          obtain ⟨η, hη, hmvt⟩ := exists_deriv_eq_slope gaussInv (by linarith) hcont hdiff
          rw [(hasDerivAt_gaussInv (lt_trans hbm.1 hη.1) (lt_trans hη.2 hbp.2)).deriv] at hmvt
          have hden : (b + l) - (b - l) = 2 * l := by ring
          rw [hden] at hmvt
          have hdiff_eq : (gaussInv (b + l) - gaussInv (b - l)) / 2 = l / gaussPdf (gaussInv η) := by
            have h2l : 2 * l ≠ 0 := by linarith
            have hp : gaussPdf (gaussInv η) ≠ 0 := (gaussPdf_pos _).ne'
            have hmul := (div_eq_iff h2l).mp hmvt.symm
            field_simp [hp] at hmul ⊢; linarith
          rw [hdiff_eq]
          have hle1 : l / gaussPdf (gaussInv η) ≤ qToReal lMax / gaussPdf (gaussInv η) :=
            div_le_div_of_nonneg_right hlMax (gaussPdf_pos _).le
          have hmem_div : Bmem dyB (qToReal lMax / gaussPdf (gaussInv η)) :=
            Bmem_div (Bmem_qToB lMax) (Bmem_gaussPdfB (hyBox_in η ⟨hη.1.le, hη.2.le⟩))
          exact le_trans hle1 (le_ubOf_of_Bmem hmem_div hdy_ok)
      exact checkConeCSCore_sound hc (Bmem_upperBall_ubOf dxB) (Bmem_upperBall_ubOf dyB) hchk
        hh0 hl0 hsum hap ham hbp hbm
        (hxBox_in (a - h) ⟨le_rfl, by linarith⟩) (hxBox_in (a + h) ⟨by linarith, le_rfl⟩)
        (hyBox_in (b - l) ⟨le_rfl, by linarith⟩) (hyBox_in (b + l) ⟨by linarith, le_rfl⟩)
        (fun _ hx => hx) (fun _ hy => hy) hdx_ub hdy_ub
  | splitA lo hi ihLo ihHi =>
    intro al0 ah0 bl0 bh0 d1 d2 d3 d4 b1 b2 b3 b4 hchk a b h l ha1 ha2 hb1 hb2 hab hsum hh0 hhCap hl0 hlCap hap ham hbp hbm
    unfold checkEll2DTree at hchk; dsimp only at hchk
    obtain ⟨pd1, pd2, pd3, pd4⟩ := propBox2D_denPos d1 d2 d3 d4
    obtain ⟨pa1, pa2, pb1, pb2⟩ := propBox2D_sound d1 d2 d3 d4 ha1 ha2 hb1 hb2 hab hsum
    obtain ⟨p01, p02, p03, p04⟩ := propBox2D_subset_01 d1 d2 d3 d4 ⟨b1, b2, b3, b4⟩
    split_ifs at hchk with hemp hlo
    · rcases Bool.or_eq_true_iff.mp hemp with hlt | hlt
      · linarith [(qLt_iff_lt pd2 pd1).mp hlt]
      · linarith [(qLt_iff_lt pd4 pd3).mp hlt]
    · set al := (propBox2D al0 ah0 bl0 bh0).1; set ah := (propBox2D al0 ah0 bl0 bh0).2.1
      set bl := (propBox2D al0 ah0 bl0 bh0).2.2.1; set bh := (propBox2D al0 ah0 bl0 bh0).2.2.2
      set am := qMid al ah
      have dam := qMid_den_pos pd1 pd2
      have ham_r := qMid_toReal pd1 pd2
      have ham_0 : 0 ≤ qToReal am := by linarith [p01, pa1, pa2]
      have ham_1 : qToReal am ≤ 1 := by linarith [p02, pa1, pa2]
      rcases le_total a (qToReal am) with hle | hge
      · exact ihLo al am bl bh pd1 dam pd3 pd4 p01 ham_1 p03 p04 hlo pa1 hle pb1 pb2 hab hsum hh0 hhCap hl0 hlCap hap ham hbp hbm
      · exact ihHi am ah bl bh dam pd2 pd3 pd4 ham_0 p02 p03 p04 hchk hge pa2 pb1 pb2 hab hsum hh0 hhCap hl0 hlCap hap ham hbp hbm
  | splitB lo hi ihLo ihHi =>
    intro al0 ah0 bl0 bh0 d1 d2 d3 d4 b1 b2 b3 b4 hchk a b h l ha1 ha2 hb1 hb2 hab hsum hh0 hhCap hl0 hlCap hap ham hbp hbm
    unfold checkEll2DTree at hchk; dsimp only at hchk
    obtain ⟨pd1, pd2, pd3, pd4⟩ := propBox2D_denPos d1 d2 d3 d4
    obtain ⟨pa1, pa2, pb1, pb2⟩ := propBox2D_sound d1 d2 d3 d4 ha1 ha2 hb1 hb2 hab hsum
    obtain ⟨p01, p02, p03, p04⟩ := propBox2D_subset_01 d1 d2 d3 d4 ⟨b1, b2, b3, b4⟩
    split_ifs at hchk with hemp hlo
    · rcases Bool.or_eq_true_iff.mp hemp with hlt | hlt
      · linarith [(qLt_iff_lt pd2 pd1).mp hlt]
      · linarith [(qLt_iff_lt pd4 pd3).mp hlt]
    · set al := (propBox2D al0 ah0 bl0 bh0).1; set ah := (propBox2D al0 ah0 bl0 bh0).2.1
      set bl := (propBox2D al0 ah0 bl0 bh0).2.2.1; set bh := (propBox2D al0 ah0 bl0 bh0).2.2.2
      set bm := qMid bl bh
      have dbm := qMid_den_pos pd3 pd4
      have hbm_r := qMid_toReal pd3 pd4
      have hbm_0 : 0 ≤ qToReal bm := by linarith [p03, pb1, pb2]
      have hbm_1 : qToReal bm ≤ 1 := by linarith [p04, pb1, pb2]
      rcases le_total b (qToReal bm) with hle | hge
      · exact ihLo al ah bl bm pd1 pd2 pd3 dbm p01 p02 p03 hbm_1 hlo pa1 pa2 pb1 hle hab hsum hh0 hhCap hl0 hlCap hap ham hbp hbm
      · exact ihHi al ah bm bh pd1 pd2 dbm pd4 p01 p02 hbm_0 p04 hchk pa1 pa2 hge pb2 hab hsum hh0 hhCap hl0 hlCap hap ham hbp hbm

/-- Standalone soundness theorem for a pure-kernel 2D shard (`checkEll2DShard`). -/
theorem checkEll2DShard_sound {spQ : EllSpecQ} {signKNeg : Bool} {th0B thSbB : B} {nR0 nSb : Nat}
    {ppfTbl : Array (QPair × B)} {hCap lCap al ah bl bh : QPair} {tree : Ell2DTree}
    (hsp : EllSpecValid (ellSpecQToReal spQ))
    (hsb_sin : Real.sin (Real.pi * (ellSpecQToReal spQ).r / 2) ≤ (ellSpecQToReal spQ).r_sb)
    (hhess : EllGlobalHessPos (ellSpecQToReal spQ))
    (hdH : 0 < hCap.2) (hdL : 0 < lCap.2)
    (d1 : 0 < al.2) (d2 : 0 < ah.2) (d3 : 0 < bl.2) (d4 : 0 < bh.2)
    (b1 : 0 ≤ qToReal al) (b2 : qToReal ah ≤ 1) (b3 : 0 ≤ qToReal bl) (b4 : qToReal bh ≤ 1)
    (hchk : checkEll2DShard spQ signKNeg th0B thSbB nR0 nSb ppfTbl hCap lCap al ah bl bh tree = true)
    {a b h l : ℝ}
    (ha1 : qToReal al ≤ a) (ha2 : a ≤ qToReal ah) (hb1 : qToReal bl ≤ b) (hb2 : b ≤ qToReal bh)
    (hab : a ≤ b) (hsum : a + b ≤ 1) (hh0 : 0 ≤ h) (hhCap : h ≤ qToReal hCap)
    (hl0 : 0 ≤ l) (hlCap : l ≤ qToReal lCap)
    (hap : a + h ∈ Icc (0 : ℝ) 1) (ham : a - h ∈ Icc (0 : ℝ) 1)
    (hbp : b + l ∈ Icc (0 : ℝ) 1) (hbm : b - l ∈ Icc (0 : ℝ) 1) :
    0 ≤ twoPtOp (ellSpecQToReal spQ).r (ellPhiTilde (ellSpecQToReal spQ)) a b h (if signKNeg then -l else l) := by
  unfold checkEll2DShard at hchk
  split_ifs at hchk with hhdr
  simp only [Bool.not_eq_true'] at hhdr
  have hhdr' : checkEllCtxHeader spQ th0B thSbB ppfTbl = true := by
    cases h : checkEllCtxHeader spQ th0B thSbB ppfTbl <;> simp_all
  exact checkEll2DTree_sound (mkEllCtx_valid hsp hsb_sin hhess hhdr') hdH hdL tree al ah bl bh
    d1 d2 d3 d4 b1 b2 b3 b4 hchk ha1 ha2 hb1 hb2 hab hsum hh0 hhCap hl0 hlCap hap ham hbp hbm

private lemma propBox4DStep_subset_01 {sb : SlabBoundsQ} {b : Box4Q}
    (hsb : sb.denPos) (hb : b.denPos)
    (h01 : 0 ≤ qToReal b.upl ∧ qToReal b.uph ≤ 1 ∧ 0 ≤ qToReal b.uml ∧ qToReal b.umh ≤ 1 ∧
           0 ≤ qToReal b.vpl ∧ qToReal b.vph ≤ 1 ∧ 0 ≤ qToReal b.vml ∧ qToReal b.vmh ≤ 1) :
    let p := propBox4DStep sb b
    0 ≤ qToReal p.upl ∧ qToReal p.uph ≤ 1 ∧ 0 ≤ qToReal p.uml ∧ qToReal p.umh ≤ 1 ∧
    0 ≤ qToReal p.vpl ∧ qToReal p.vph ≤ 1 ∧ 0 ≤ qToReal p.vml ∧ qToReal p.vmh ≤ 1 := by
  obtain ⟨haL, haH, hbL, hbH, hhL, hhH, hlL, hlH⟩ := hsb
  obtain ⟨hupl, huph, huml, humh, hvpl, hvph, hvml, hvmh⟩ := hb
  obtain ⟨u1, u2, u3, u4, v1, v2, v3, v4⟩ := h01
  unfold propBox4DStep; dsimp only
  have d2aL := qDouble_den_pos haL; have d2aH := qDouble_den_pos haH
  have d2bL := qDouble_den_pos hbL; have d2bH := qDouble_den_pos hbH
  have d1 := qMax_den_pos hupl (qAdd_den_pos huml hhL)
  have d2 := qMin_den_pos humh (qSub_den_pos huph hhL)
  have d3 := qMin_den_pos huph (qAdd_den_pos d2 hhH)
  have d4 := qMax_den_pos huml (qSub_den_pos d1 hhH)
  have d5 := qMax_den_pos hvpl (qAdd_den_pos hvml hlL)
  have d6 := qMin_den_pos hvmh (qSub_den_pos hvph hlL)
  have d7 := qMin_den_pos hvph (qAdd_den_pos d6 hlH)
  have d8 := qMax_den_pos hvml (qSub_den_pos d5 hlH)
  have d9 := qMax_den_pos d1 (qSub_den_pos d2aL d2)
  have d10 := qMax_den_pos d4 (qSub_den_pos d2aL d3)
  have d11 := qMin_den_pos d3 (qSub_den_pos d2aH d10)
  have d12 := qMin_den_pos d2 (qSub_den_pos d2aH d9)
  have d13 := qMax_den_pos d5 (qSub_den_pos d2bL d6)
  have d14 := qMax_den_pos d8 (qSub_den_pos d2bL d7)
  have d15 := qMin_den_pos d7 (qSub_den_pos d2bH d14)
  have d16 := qMin_den_pos d6 (qSub_den_pos d2bH d13)
  have dv := qAdd_den_pos d15 d16
  have d17 := qMin_den_pos d11 (qSub_den_pos dv d10)
  have d18 := qMin_den_pos d12 (qSub_den_pos dv d9)
  have du := qAdd_den_pos d9 d10
  have d19 := qMax_den_pos d13 (qSub_den_pos du d16)
  have d20 := qMax_den_pos d14 (qSub_den_pos du d15)
  have d2q : 0 < ((2, 1) : QPair).2 := by decide
  have d20a := qSub_den_pos (qSub_den_pos (qSub_den_pos d2q d10) d19) d20
  have d20b := qSub_den_pos (qSub_den_pos (qSub_den_pos d2q d9) d19) d20
  have d20c := qSub_den_pos (qSub_den_pos d2q du) d20
  have d20d := qSub_den_pos (qSub_den_pos d2q du) d19
  have hle_max : ∀ {x y : QPair} (dx : 0 < x.2) (dy : 0 < y.2), qToReal x ≤ qToReal (qMax x y) := fun dx dy => by
    rw [qMax_toReal dx dy]; exact le_max_left _ _
  have hmin_le : ∀ {x y : QPair} (dx : 0 < x.2) (dy : 0 < y.2), qToReal (qMin x y) ≤ qToReal x := fun dx dy => by
    rw [qMin_toReal dx dy]; exact min_le_left _ _
  exact
    ⟨le_trans u1 (le_trans (hle_max hupl (qAdd_den_pos huml hhL)) (hle_max d1 (qSub_den_pos d2aL d2))),
     le_trans (hmin_le d17 d20a) (le_trans (hmin_le d11 (qSub_den_pos dv d10))
       (le_trans (hmin_le d3 (qSub_den_pos d2aH d10)) (le_trans (hmin_le huph (qAdd_den_pos d2 hhH)) u2))),
     le_trans u3 (le_trans (hle_max huml (qSub_den_pos d1 hhH)) (hle_max d4 (qSub_den_pos d2aL d3))),
     le_trans (hmin_le d18 d20b) (le_trans (hmin_le d12 (qSub_den_pos dv d9))
       (le_trans (hmin_le d2 (qSub_den_pos d2aH d9)) (le_trans (hmin_le humh (qSub_den_pos huph hhL)) u4))),
     le_trans v1 (le_trans (hle_max hvpl (qAdd_den_pos hvml hlL))
       (le_trans (hle_max d5 (qSub_den_pos d2bL d6)) (hle_max d13 (qSub_den_pos du d16)))),
     le_trans (hmin_le d15 d20c) (le_trans (hmin_le d7 (qSub_den_pos d2bH d14))
       (le_trans (hmin_le hvph (qAdd_den_pos d6 hlH)) v2)),
     le_trans v3 (le_trans (hle_max hvml (qSub_den_pos d5 hlH))
       (le_trans (hle_max d8 (qSub_den_pos d2bL d7)) (hle_max d14 (qSub_den_pos du d15)))),
     le_trans (hmin_le d16 d20d) (le_trans (hmin_le d6 (qSub_den_pos d2bH d13))
       (le_trans (hmin_le hvmh (qSub_den_pos hvph hlL)) v4))⟩

private lemma propBox4D_subset_01 {sb : SlabBoundsQ} {b : Box4Q}
    (hsb : sb.denPos) (hb : b.denPos)
    (h01 : 0 ≤ qToReal b.upl ∧ qToReal b.uph ≤ 1 ∧ 0 ≤ qToReal b.uml ∧ qToReal b.umh ≤ 1 ∧
           0 ≤ qToReal b.vpl ∧ qToReal b.vph ≤ 1 ∧ 0 ≤ qToReal b.vml ∧ qToReal b.vmh ≤ 1) :
    let p := propBox4D sb b
    0 ≤ qToReal p.upl ∧ qToReal p.uph ≤ 1 ∧ 0 ≤ qToReal p.uml ∧ qToReal p.umh ≤ 1 ∧
    0 ≤ qToReal p.vpl ∧ qToReal p.vph ≤ 1 ∧ 0 ≤ qToReal p.vml ∧ qToReal p.vmh ≤ 1 :=
  propBox4DStep_subset_01 hsb (propBox4DStep_denPos hsb (propBox4DStep_denPos hsb hb))
    (propBox4DStep_subset_01 hsb (propBox4DStep_denPos hsb hb) (propBox4DStep_subset_01 hsb hb h01))

set_option maxHeartbeats 800000 in
/-- Soundness of the recursive 4D adaptive checker `checkEll4DTree` across all 11 constructors! -/
theorem checkEll4DTree_sound {ctx : EllCtx} {sp : EllSpec} {signKNeg : Bool}
    (hc : EllCtxValid ctx sp signKNeg) {sb : SlabBoundsQ} (hsb_d : sb.denPos) :
    ∀ (tree : Ell4DTree) (b0 : Box4Q),
      b0.denPos →
      (0 ≤ qToReal b0.upl ∧ qToReal b0.uph ≤ 1 ∧ 0 ≤ qToReal b0.uml ∧ qToReal b0.umh ≤ 1 ∧
       0 ≤ qToReal b0.vpl ∧ qToReal b0.vph ≤ 1 ∧ 0 ≤ qToReal b0.vml ∧ qToReal b0.vmh ≤ 1) →
      checkEll4DTree ctx sb b0 tree = true →
      ∀ {a b h l : ℝ}, InSlab sb a b h l → InBox4Q b0 (a + h) (a - h) (b + l) (b - l) →
        0 ≤ twoPtOp sp.r (ellPhiTilde sp) a b h (if signKNeg then -l else l) := by
  intro tree
  induction tree with
  | pruned =>
    intro b0 hb_d _ hchk a b h l hslab hmem
    unfold checkEll4DTree at hchk
    exact False.elim (Box4Q.isEmpty_sound hchk (propBox4D_sound hsb_d hb_d hslab hmem))
  | sbFast =>
    intro b0 hb_d hb01 hchk a b h l hslab hmem
    unfold checkEll4DTree at hchk; dsimp only at hchk
    obtain ⟨bp, hbp_eq⟩ : ∃ bp, propBox4D sb b0 = bp := ⟨_, rfl⟩
    have hpd : bp.denPos := hbp_eq ▸ propBox4D_denPos hsb_d hb_d
    have hpm : InBox4Q bp (a + h) (a - h) (b + l) (b - l) := hbp_eq ▸ propBox4D_sound hsb_d hb_d hslab hmem
    rw [hbp_eq] at hchk
    split_ifs at hchk with hemp
    · exact False.elim (Box4Q.isEmpty_sound hemp hpm)
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hap, ham, hbp, hbm⟩ := hslab
      have hk_bp : b + (if signKNeg then -l else l) ∈ Icc (0 : ℝ) 1 := by
        cases signKNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg] <;> assumption
      have hk_bm : b - (if signKNeg then -l else l) ∈ Icc (0 : ℝ) 1 := by
        cases signKNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add] <;> assumption
      have hah_r := qMid_toReal hpd.2.1 hpd.2.2.2.1
      have hbh_r := qMid_toReal hpd.2.2.2.2.2.1 hpd.2.2.2.2.2.2.2
      exact twoPtOp_ellPhiTilde_nonneg_of_sb_dom hc.hsp hc.hsb_sin hap ham hk_bp hk_bm
        (checkSBFast_sound hc.hsp hc.hsb (qMid_den_pos hpd.2.1 hpd.2.2.2.1)
          (qMid_den_pos hpd.2.2.2.2.2.1 hpd.2.2.2.2.2.2.2) hchk
          ⟨by linarith only [hap.1, ham.1], by linarith only [hap.2, ham.2]⟩
          ⟨by linarith only [hbp.1, hbm.1], by linarith only [hbp.2, hbm.2]⟩
          (by linarith only [hah_r, hpm.2.1, hpm.2.2.2.1]) (by linarith only [hbh_r, hpm.2.2.2.2.2.1, hpm.2.2.2.2.2.2.2]))
  | sbMono iah ibh ial ibl thAhBh nEx =>
    intro b0 hb_d hb01 hchk a b h l hslab hmem
    unfold checkEll4DTree at hchk; dsimp only at hchk
    obtain ⟨bp, hbp_eq⟩ : ∃ bp, propBox4D sb b0 = bp := ⟨_, rfl⟩
    have hpd : bp.denPos := hbp_eq ▸ propBox4D_denPos hsb_d hb_d
    have hpm : InBox4Q bp (a + h) (a - h) (b + l) (b - l) := hbp_eq ▸ propBox4D_sound hsb_d hb_d hslab hmem
    have hp01 := hbp_eq ▸ propBox4D_subset_01 hsb_d hb_d hb01
    rw [hbp_eq] at hchk
    split_ifs at hchk with hemp
    · exact False.elim (Box4Q.isEmpty_sound hemp hpm)
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hap, ham, hbp, hbm⟩ := hslab
      have hk_bp : b + (if signKNeg then -l else l) ∈ Icc (0 : ℝ) 1 := by
        cases signKNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg] <;> assumption
      have hk_bm : b - (if signKNeg then -l else l) ∈ Icc (0 : ℝ) 1 := by
        cases signKNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add] <;> assumption
      have hal_r := qMid_toReal hpd.1 hpd.2.2.1
      have hah_r := qMid_toReal hpd.2.1 hpd.2.2.2.1
      have hbl_r := qMid_toReal hpd.2.2.2.2.1 hpd.2.2.2.2.2.2.1
      have hbh_r := qMid_toReal hpd.2.2.2.2.2.1 hpd.2.2.2.2.2.2.2
      exact twoPtOp_ellPhiTilde_nonneg_of_sb_dom hc.hsp hc.hsb_sin hap ham hk_bp hk_bm
        (checkSBMono_sound hc (qMid_den_pos hpd.1 hpd.2.2.1) (qMid_den_pos hpd.2.1 hpd.2.2.2.1)
          (qMid_den_pos hpd.2.2.2.2.1 hpd.2.2.2.2.2.2.1) (qMid_den_pos hpd.2.2.2.2.2.1 hpd.2.2.2.2.2.2.2)
          (by linarith only [hal_r, hp01.1, hp01.2.2.1]) (by linarith only [hah_r, hp01.2.1, hp01.2.2.2.1])
          (by linarith only [hbl_r, hp01.2.2.2.2.1, hp01.2.2.2.2.2.2.1]) (by linarith only [hbh_r, hp01.2.2.2.2.2.1, hp01.2.2.2.2.2.2.2])
          hchk ⟨by linarith only [hal_r, hpm.1, hpm.2.2.1], by linarith only [hah_r, hpm.2.1, hpm.2.2.2.1]⟩
          ⟨by linarith only [hbl_r, hpm.2.2.2.2.1, hpm.2.2.2.2.2.2.1], by linarith only [hbh_r, hpm.2.2.2.2.2.1, hpm.2.2.2.2.2.2.2]⟩)
  | sbMVT ial iah ibl ibh iam ibm thAmBm nEx =>
    intro b0 hb_d hb01 hchk a b h l hslab hmem
    unfold checkEll4DTree at hchk; dsimp only at hchk
    obtain ⟨bp, hbp_eq⟩ : ∃ bp, propBox4D sb b0 = bp := ⟨_, rfl⟩
    have hpd : bp.denPos := hbp_eq ▸ propBox4D_denPos hsb_d hb_d
    have hpm : InBox4Q bp (a + h) (a - h) (b + l) (b - l) := hbp_eq ▸ propBox4D_sound hsb_d hb_d hslab hmem
    have hp01 := hbp_eq ▸ propBox4D_subset_01 hsb_d hb_d hb01
    rw [hbp_eq] at hchk
    split_ifs at hchk with hemp
    · exact False.elim (Box4Q.isEmpty_sound hemp hpm)
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hap, ham, hbp, hbm⟩ := hslab
      have hk_bp : b + (if signKNeg then -l else l) ∈ Icc (0 : ℝ) 1 := by
        cases signKNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg] <;> assumption
      have hk_bm : b - (if signKNeg then -l else l) ∈ Icc (0 : ℝ) 1 := by
        cases signKNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add] <;> assumption
      have hal_r := qMid_toReal hpd.1 hpd.2.2.1
      have hah_r := qMid_toReal hpd.2.1 hpd.2.2.2.1
      have hbl_r := qMid_toReal hpd.2.2.2.2.1 hpd.2.2.2.2.2.2.1
      have hbh_r := qMid_toReal hpd.2.2.2.2.2.1 hpd.2.2.2.2.2.2.2
      exact twoPtOp_ellPhiTilde_nonneg_of_sb_dom hc.hsp hc.hsb_sin hap ham hk_bp hk_bm
        (checkSBMVT_sound hc (qMid_den_pos hpd.1 hpd.2.2.1) (qMid_den_pos hpd.2.1 hpd.2.2.2.1)
          (qMid_den_pos hpd.2.2.2.2.1 hpd.2.2.2.2.2.2.1) (qMid_den_pos hpd.2.2.2.2.2.1 hpd.2.2.2.2.2.2.2)
          (by linarith only [hal_r, hp01.1, hp01.2.2.1]) (by linarith only [hah_r, hp01.2.1, hp01.2.2.2.1])
          (by linarith only [hbl_r, hp01.2.2.2.2.1, hp01.2.2.2.2.2.2.1]) (by linarith only [hbh_r, hp01.2.2.2.2.2.1, hp01.2.2.2.2.2.2.2])
          hchk ⟨by linarith only [hal_r, hpm.1, hpm.2.2.1], by linarith only [hah_r, hpm.2.1, hpm.2.2.2.1]⟩
          ⟨by linarith only [hbl_r, hpm.2.2.2.2.1, hpm.2.2.2.2.2.2.1], by linarith only [hbh_r, hpm.2.2.2.2.2.1, hpm.2.2.2.2.2.2.2]⟩)
  | coneCS iuml iuph ivml ivph =>
    intro b0 hb_d _ hchk a b h l hslab hmem
    unfold checkEll4DTree at hchk; dsimp only at hchk
    obtain ⟨bp, hbp_eq⟩ : ∃ bp, propBox4D sb b0 = bp := ⟨_, rfl⟩
    have hpm : InBox4Q bp (a + h) (a - h) (b + l) (b - l) := hbp_eq ▸ propBox4D_sound hsb_d hb_d hslab hmem
    rw [hbp_eq] at hchk
    split_ifs at hchk with hemp
    · exact False.elim (Box4Q.isEmpty_sound hemp hpm)
    · exact checkLeafConeCS_sound hc hchk hslab.2.2.2.2.2.2.2.2.1 hslab.2.2.2.2.2.2.2.2.2.1
        hslab.2.2.2.2.2.2.2.2.2.2.2.1 hpm
  | t2 iupl iuph iuml iumh ivpl ivph ivml ivmh ial iah ibl ibh
       iupm iumm ivpm ivmm iam ibm thPm thMp thPp thMm th0 nEx muB aPp aPm aMp =>
    intro b0 hb_d _ hchk a b h l hslab hmem
    unfold checkEll4DTree at hchk; dsimp only at hchk
    obtain ⟨bp, hbp_eq⟩ : ∃ bp, propBox4D sb b0 = bp := ⟨_, rfl⟩
    have hpd : bp.denPos := hbp_eq ▸ propBox4D_denPos hsb_d hb_d
    have hpm : InBox4Q bp (a + h) (a - h) (b + l) (b - l) := hbp_eq ▸ propBox4D_sound hsb_d hb_d hslab hmem
    rw [hbp_eq] at hchk
    split_ifs at hchk with hemp
    · exact False.elim (Box4Q.isEmpty_sound hemp hpm)
    · exact checkLeafT2_sound hc hpd hchk hslab.2.2.2.2.2.2.2.2.2.2.2.1 hpm
  | lip sPm sMp sPp sMm iupl iuph iuml iumh ivpl ivph ivml ivmh ial iah ibl ibh
        iupv iumv ivpv ivmv iav ibv thPm thMp thPp thMm th0 nEx =>
    intro b0 hb_d hb01 hchk a b h l hslab hmem
    unfold checkEll4DTree at hchk; dsimp only at hchk
    obtain ⟨bp, hbp_eq⟩ : ∃ bp, propBox4D sb b0 = bp := ⟨_, rfl⟩
    have hpd : bp.denPos := hbp_eq ▸ propBox4D_denPos hsb_d hb_d
    have hpm : InBox4Q bp (a + h) (a - h) (b + l) (b - l) := hbp_eq ▸ propBox4D_sound hsb_d hb_d hslab hmem
    have hp01 := hbp_eq ▸ propBox4D_subset_01 hsb_d hb_d hb01
    rw [hbp_eq] at hchk
    split_ifs at hchk with hemp
    · exact False.elim (Box4Q.isEmpty_sound hemp hpm)
    · exact checkLeafLip_sound hc hpd hp01 hchk hslab.2.2.2.2.2.2.2.2.2.2.2.1 hpm
  | split0 lo hi ihLo ihHi =>
    intro b0 hb_d hb01 hchk a b h l hslab hmem
    unfold checkEll4DTree at hchk; dsimp only at hchk
    obtain ⟨bp, hbp_eq⟩ : ∃ bp, propBox4D sb b0 = bp := ⟨_, rfl⟩
    have hpd : bp.denPos := hbp_eq ▸ propBox4D_denPos hsb_d hb_d
    have hpm : InBox4Q bp (a + h) (a - h) (b + l) (b - l) := hbp_eq ▸ propBox4D_sound hsb_d hb_d hslab hmem
    have hp01 := hbp_eq ▸ propBox4D_subset_01 hsb_d hb_d hb01
    rw [hbp_eq] at hchk
    split_ifs at hchk with hemp hlo
    · exact False.elim (Box4Q.isEmpty_sound hemp hpm)
    · set m := qMid bp.upl bp.uph
      have dm := qMid_den_pos hpd.1 hpd.2.1
      have hm_r := qMid_toReal hpd.1 hpd.2.1
      rcases le_total (a + h) (qToReal m) with hle | hge
      · exact ihLo { bp with uph := m } ⟨hpd.1, dm, hpd.2.2⟩
          ⟨hp01.1, by linarith only [hm_r, hp01.2.1, hpm.1, hpm.2.1], hp01.2.2⟩ hlo hslab ⟨hpm.1, hle, hpm.2.2⟩
      · exact ihHi { bp with upl := m } ⟨dm, hpd.2⟩
          ⟨by linarith only [hm_r, hp01.1, hpm.1, hpm.2.1], hp01.2⟩ hchk hslab ⟨hge, hpm.2⟩
  | split1 lo hi ihLo ihHi =>
    intro b0 hb_d hb01 hchk a b h l hslab hmem
    unfold checkEll4DTree at hchk; dsimp only at hchk
    obtain ⟨bp, hbp_eq⟩ : ∃ bp, propBox4D sb b0 = bp := ⟨_, rfl⟩
    have hpd : bp.denPos := hbp_eq ▸ propBox4D_denPos hsb_d hb_d
    have hpm : InBox4Q bp (a + h) (a - h) (b + l) (b - l) := hbp_eq ▸ propBox4D_sound hsb_d hb_d hslab hmem
    have hp01 := hbp_eq ▸ propBox4D_subset_01 hsb_d hb_d hb01
    rw [hbp_eq] at hchk
    split_ifs at hchk with hemp hlo
    · exact False.elim (Box4Q.isEmpty_sound hemp hpm)
    · set m := qMid bp.uml bp.umh
      have dm := qMid_den_pos hpd.2.2.1 hpd.2.2.2.1
      have hm_r := qMid_toReal hpd.2.2.1 hpd.2.2.2.1
      rcases le_total (a - h) (qToReal m) with hle | hge
      · exact ihLo { bp with umh := m } ⟨hpd.1, hpd.2.1, hpd.2.2.1, dm, hpd.2.2.2.2⟩
          ⟨hp01.1, hp01.2.1, hp01.2.2.1, by linarith only [hm_r, hp01.2.2.2.1, hpm.2.2.1, hpm.2.2.2.1], hp01.2.2.2.2⟩
          hlo hslab ⟨hpm.1, hpm.2.1, hpm.2.2.1, hle, hpm.2.2.2.2⟩
      · exact ihHi { bp with uml := m } ⟨hpd.1, hpd.2.1, dm, hpd.2.2.2⟩
          ⟨hp01.1, hp01.2.1, by linarith only [hm_r, hp01.2.2.1, hpm.2.2.1, hpm.2.2.2.1], hp01.2.2.2⟩
          hchk hslab ⟨hpm.1, hpm.2.1, hge, hpm.2.2.2⟩
  | split2 lo hi ihLo ihHi =>
    intro b0 hb_d hb01 hchk a b h l hslab hmem
    unfold checkEll4DTree at hchk; dsimp only at hchk
    obtain ⟨bp, hbp_eq⟩ : ∃ bp, propBox4D sb b0 = bp := ⟨_, rfl⟩
    have hpd : bp.denPos := hbp_eq ▸ propBox4D_denPos hsb_d hb_d
    have hpm : InBox4Q bp (a + h) (a - h) (b + l) (b - l) := hbp_eq ▸ propBox4D_sound hsb_d hb_d hslab hmem
    have hp01 := hbp_eq ▸ propBox4D_subset_01 hsb_d hb_d hb01
    rw [hbp_eq] at hchk
    split_ifs at hchk with hemp hlo
    · exact False.elim (Box4Q.isEmpty_sound hemp hpm)
    · set m := qMid bp.vpl bp.vph
      have dm := qMid_den_pos hpd.2.2.2.2.1 hpd.2.2.2.2.2.1
      have hm_r := qMid_toReal hpd.2.2.2.2.1 hpd.2.2.2.2.2.1
      rcases le_total (b + l) (qToReal m) with hle | hge
      · exact ihLo { bp with vph := m } ⟨hpd.1, hpd.2.1, hpd.2.2.1, hpd.2.2.2.1, hpd.2.2.2.2.1, dm, hpd.2.2.2.2.2.2⟩
          ⟨hp01.1, hp01.2.1, hp01.2.2.1, hp01.2.2.2.1, hp01.2.2.2.2.1,
            by linarith only [hm_r, hp01.2.2.2.2.2.1, hpm.2.2.2.2.1, hpm.2.2.2.2.2.1], hp01.2.2.2.2.2.2⟩
          hlo hslab ⟨hpm.1, hpm.2.1, hpm.2.2.1, hpm.2.2.2.1, hpm.2.2.2.2.1, hle, hpm.2.2.2.2.2.2⟩
      · exact ihHi { bp with vpl := m } ⟨hpd.1, hpd.2.1, hpd.2.2.1, hpd.2.2.2.1, dm, hpd.2.2.2.2.2⟩
          ⟨hp01.1, hp01.2.1, hp01.2.2.1, hp01.2.2.2.1,
            by linarith only [hm_r, hp01.2.2.2.2.1, hpm.2.2.2.2.1, hpm.2.2.2.2.2.1], hp01.2.2.2.2.2⟩
          hchk hslab ⟨hpm.1, hpm.2.1, hpm.2.2.1, hpm.2.2.2.1, hge, hpm.2.2.2.2.2⟩
  | split3 lo hi ihLo ihHi =>
    intro b0 hb_d hb01 hchk a b h l hslab hmem
    unfold checkEll4DTree at hchk; dsimp only at hchk
    obtain ⟨bp, hbp_eq⟩ : ∃ bp, propBox4D sb b0 = bp := ⟨_, rfl⟩
    have hpd : bp.denPos := hbp_eq ▸ propBox4D_denPos hsb_d hb_d
    have hpm : InBox4Q bp (a + h) (a - h) (b + l) (b - l) := hbp_eq ▸ propBox4D_sound hsb_d hb_d hslab hmem
    have hp01 := hbp_eq ▸ propBox4D_subset_01 hsb_d hb_d hb01
    rw [hbp_eq] at hchk
    split_ifs at hchk with hemp hlo
    · exact False.elim (Box4Q.isEmpty_sound hemp hpm)
    · set m := qMid bp.vml bp.vmh
      have dm := qMid_den_pos hpd.2.2.2.2.2.2.1 hpd.2.2.2.2.2.2.2
      have hm_r := qMid_toReal hpd.2.2.2.2.2.2.1 hpd.2.2.2.2.2.2.2
      rcases le_total (b - l) (qToReal m) with hle | hge
      · exact ihLo { bp with vmh := m } ⟨hpd.1, hpd.2.1, hpd.2.2.1, hpd.2.2.2.1, hpd.2.2.2.2.1, hpd.2.2.2.2.2.1, hpd.2.2.2.2.2.2.1, dm⟩
          ⟨hp01.1, hp01.2.1, hp01.2.2.1, hp01.2.2.2.1, hp01.2.2.2.2.1, hp01.2.2.2.2.2.1, hp01.2.2.2.2.2.2.1,
            by linarith only [hm_r, hp01.2.2.2.2.2.2.2, hpm.2.2.2.2.2.2.1, hpm.2.2.2.2.2.2.2]⟩
          hlo hslab ⟨hpm.1, hpm.2.1, hpm.2.2.1, hpm.2.2.2.1, hpm.2.2.2.2.1, hpm.2.2.2.2.2.1, hpm.2.2.2.2.2.2.1, hle⟩
      · exact ihHi { bp with vml := m } ⟨hpd.1, hpd.2.1, hpd.2.2.1, hpd.2.2.2.1, hpd.2.2.2.2.1, hpd.2.2.2.2.2.1, dm, hpd.2.2.2.2.2.2.2⟩
          ⟨hp01.1, hp01.2.1, hp01.2.2.1, hp01.2.2.2.1, hp01.2.2.2.2.1, hp01.2.2.2.2.2.1,
            by linarith only [hm_r, hp01.2.2.2.2.2.2.1, hpm.2.2.2.2.2.2.1, hpm.2.2.2.2.2.2.2], hp01.2.2.2.2.2.2.2⟩
          hchk hslab ⟨hpm.1, hpm.2.1, hpm.2.2.1, hpm.2.2.2.1, hpm.2.2.2.2.1, hpm.2.2.2.2.2.1, hge, hpm.2.2.2.2.2.2.2⟩

/-- Standalone soundness theorem for a pure-kernel 4D shard (`checkEll4DShard`). -/
theorem checkEll4DShard_sound {spQ : EllSpecQ} {signKNeg : Bool} {th0B thSbB : B} {nR0 nSb : Nat}
    {ppfTbl : Array (QPair × B)} {sb : SlabBoundsQ} {b0 : Box4Q} {tree : Ell4DTree}
    (hsp : EllSpecValid (ellSpecQToReal spQ))
    (hsb_sin : Real.sin (Real.pi * (ellSpecQToReal spQ).r / 2) ≤ (ellSpecQToReal spQ).r_sb)
    (hhess : EllGlobalHessPos (ellSpecQToReal spQ))
    (hsb_d : sb.denPos) (hb_d : b0.denPos)
    (hb01 : 0 ≤ qToReal b0.upl ∧ qToReal b0.uph ≤ 1 ∧ 0 ≤ qToReal b0.uml ∧ qToReal b0.umh ≤ 1 ∧
            0 ≤ qToReal b0.vpl ∧ qToReal b0.vph ≤ 1 ∧ 0 ≤ qToReal b0.vml ∧ qToReal b0.vmh ≤ 1)
    (hchk : checkEll4DShard spQ signKNeg th0B thSbB nR0 nSb ppfTbl sb b0 tree = true)
    {a b h l : ℝ} (hslab : InSlab sb a b h l) (hmem : InBox4Q b0 (a + h) (a - h) (b + l) (b - l)) :
    0 ≤ twoPtOp (ellSpecQToReal spQ).r (ellPhiTilde (ellSpecQToReal spQ)) a b h (if signKNeg then -l else l) := by
  unfold checkEll4DShard at hchk
  split_ifs at hchk with hhdr
  simp only [Bool.not_eq_true'] at hhdr
  have hhdr' : checkEllCtxHeader spQ th0B thSbB ppfTbl = true := by
    cases h : checkEllCtxHeader spQ th0B thSbB ppfTbl <;> simp_all
  exact checkEll4DTree_sound (mkEllCtx_valid hsp hsb_sin hhess hhdr') hsb_d tree b0 hb_d hb01 hchk hslab hmem

/-! ## 4. 8-Fold Symmetry Reduction and Headline `TwoPointValid` Assembly -/

private lemma twoPtOp_ellPhiTilde_complement {sp : EllSpec} (hsp : EllSpecValid sp)
    {a b h k : ℝ} (hap : a + h ∈ Icc (0 : ℝ) 1) (ham : a - h ∈ Icc (0 : ℝ) 1)
    (hbp : b + k ∈ Icc (0 : ℝ) 1) (hbm : b - k ∈ Icc (0 : ℝ) 1) :
    twoPtOp sp.r (ellPhiTilde sp) (1 - a) (1 - b) h k =
      twoPtOp sp.r (ellPhiTilde sp) a b h k := by
  have ha : a ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hap.1, ham.1], by linarith [hap.2, ham.2]⟩
  have hb : b ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hbp.1, hbm.1], by linarith [hbp.2, hbm.2]⟩
  unfold twoPtOp
  have h1 : (1 - a) + h = 1 - (a - h) := by ring
  have h2 : (1 - a) - h = 1 - (a + h) := by ring
  have h3 : (1 - b) + k = 1 - (b - k) := by ring
  have h4 : (1 - b) - k = 1 - (b + k) := by ring
  rw [h1, h2, h3, h4,
    ellPhiTilde_complement_symm hsp ham hbm,
    ellPhiTilde_complement_symm hsp hap hbp,
    ellPhiTilde_complement_symm hsp ham hbp,
    ellPhiTilde_complement_symm hsp hap hbm,
    ellPhiTilde_complement_symm hsp ha hb]
  ring

private lemma twoPtOp_ellPhiTilde_swap {sp : EllSpec} (hsp : EllSpecValid sp)
    {a b h k : ℝ} (hap : a + h ∈ Icc (0 : ℝ) 1) (ham : a - h ∈ Icc (0 : ℝ) 1)
    (hbp : b + k ∈ Icc (0 : ℝ) 1) (hbm : b - k ∈ Icc (0 : ℝ) 1) :
    twoPtOp sp.r (ellPhiTilde sp) b a k h = twoPtOp sp.r (ellPhiTilde sp) a b h k := by
  have ha : a ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hap.1, ham.1], by linarith [hap.2, ham.2]⟩
  have hb : b ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hbp.1, hbm.1], by linarith [hbp.2, hbm.2]⟩
  unfold twoPtOp
  rw [ellPhiTilde_symm hsp hap hbp, ellPhiTilde_symm hsp ham hbm,
    ellPhiTilde_symm hsp hap hbm, ellPhiTilde_symm hsp ham hbp,
    ellPhiTilde_symm hsp ha hb]
  ring

/-- **8-Fold Symmetry Reduction**: to prove `0 ≤ twoPtOp sp.r (ellPhiTilde sp) a b h k`
globally on `[0, 1]⁴`, it suffices to prove it on the canonical octant
`sp.eps / sp.c_ell < a ∧ a ≤ b ∧ a + b ≤ 1 ∧ 0 ≤ h ∧ 0 ≤ l` for both signs `k = +l` and `k = -l`. -/
theorem twoPtOp_ellPhiTilde_of_canonical {sp : EllSpec} (hsp : EllSpecValid sp)
    (hsb_sin : Real.sin (Real.pi * sp.r / 2) ≤ sp.r_sb)
    (hcan : ∀ (signKNeg : Bool) (a b h l : ℝ),
      sp.eps / sp.c_ell < a → a ≤ b → a + b ≤ 1 → 0 ≤ h → 0 ≤ l →
      a + h ∈ Icc (0 : ℝ) 1 → a - h ∈ Icc (0 : ℝ) 1 →
      b + l ∈ Icc (0 : ℝ) 1 → b - l ∈ Icc (0 : ℝ) 1 →
      0 ≤ twoPtOp sp.r (ellPhiTilde sp) a b h (if signKNeg then -l else l)) :
    ∀ a b h k : ℝ,
      a + h ∈ Icc (0 : ℝ) 1 → a - h ∈ Icc (0 : ℝ) 1 →
      b + k ∈ Icc (0 : ℝ) 1 → b - k ∈ Icc (0 : ℝ) 1 →
      0 ≤ twoPtOp sp.r (ellPhiTilde sp) a b h k := by
  -- Step 1: reduce to `a + b ≤ 1` via complement symmetry!
  have hsum_red : ∀ a b h k : ℝ, a + b ≤ 1 →
      a + h ∈ Icc (0 : ℝ) 1 → a - h ∈ Icc (0 : ℝ) 1 →
      b + k ∈ Icc (0 : ℝ) 1 → b - k ∈ Icc (0 : ℝ) 1 →
      0 ≤ twoPtOp sp.r (ellPhiTilde sp) a b h k := by
    -- Step 2: reduce to `a ≤ b ∧ a + b ≤ 1` via `(a, b) ↔ (b, a)` swap!
    have hord_red : ∀ a b h k : ℝ, a ≤ b → a + b ≤ 1 →
        a + h ∈ Icc (0 : ℝ) 1 → a - h ∈ Icc (0 : ℝ) 1 →
        b + k ∈ Icc (0 : ℝ) 1 → b - k ∈ Icc (0 : ℝ) 1 →
        0 ≤ twoPtOp sp.r (ellPhiTilde sp) a b h k := by
      -- Step 3: reduce to `0 ≤ h` via `(h, k) ↦ (-h, -k)`!
      have hh_red : ∀ a b h k : ℝ, a ≤ b → a + b ≤ 1 → 0 ≤ h →
          a + h ∈ Icc (0 : ℝ) 1 → a - h ∈ Icc (0 : ℝ) 1 →
          b + k ∈ Icc (0 : ℝ) 1 → b - k ∈ Icc (0 : ℝ) 1 →
          0 ≤ twoPtOp sp.r (ellPhiTilde sp) a b h k := by
        intro a b h k hab hsum hh0 hap ham hbp hbm
        by_cases hstrip : a ≤ sp.eps / sp.c_ell
        · exact ellPhiTilde_twoPt_nonneg_boundary_strip hsp hsb_sin hap ham hbp hbm hstrip
        · push Not at hstrip
          rcases le_total 0 k with hk0 | hk0
          · simpa using hcan false a b h k hstrip hab hsum hh0 hk0 hap ham hbp hbm
          · have hbp' : b + (-k) ∈ Icc (0 : ℝ) 1 := by simpa [sub_eq_add_neg] using hbm
            have hbm' : b - (-k) ∈ Icc (0 : ℝ) 1 := by simpa [sub_neg_eq_add] using hbp
            simpa using hcan true a b h (-k) hstrip hab hsum hh0 (by linarith) hap ham hbp' hbm'
      intro a b h k hab hsum hap ham hbp hbm
      rcases le_total 0 h with hh0 | hh0
      · exact hh_red a b h k hab hsum hh0 hap ham hbp hbm
      · rw [← twoPtOp_neg_steps]
        have hap' : a + (-h) ∈ Icc (0 : ℝ) 1 := by simpa [sub_eq_add_neg] using ham
        have ham' : a - (-h) ∈ Icc (0 : ℝ) 1 := by simpa [sub_neg_eq_add] using hap
        have hbp' : b + (-k) ∈ Icc (0 : ℝ) 1 := by simpa [sub_eq_add_neg] using hbm
        have hbm' : b - (-k) ∈ Icc (0 : ℝ) 1 := by simpa [sub_neg_eq_add] using hbp
        exact hh_red a b (-h) (-k) hab hsum (by linarith) hap' ham' hbp' hbm'
    intro a b h k hsum hap ham hbp hbm
    rcases le_total a b with hab | hba
    · exact hord_red a b h k hab hsum hap ham hbp hbm
    · rw [← twoPtOp_ellPhiTilde_swap hsp hap ham hbp hbm]
      exact hord_red b a k h hba (by linarith) hbp hbm hap ham
  intro a b h k hap ham hbp hbm
  rcases le_total (a + b) 1 with hsum | hgt
  · exact hsum_red a b h k hsum hap ham hbp hbm
  · rw [← twoPtOp_ellPhiTilde_complement hsp hap ham hbp hbm]
    exact hsum_red (1 - a) (1 - b) h k (by linarith)
      ⟨by linarith [ham.2], by linarith [ham.1]⟩ ⟨by linarith [hap.2], by linarith [hap.1]⟩
      ⟨by linarith [hbm.2], by linarith [hbm.1]⟩ ⟨by linarith [hbp.2], by linarith [hbp.1]⟩

/-- **Headline Theorem (`TwoPointValid` of `ellPhiTilde` from Canonical Cover)**:
combining the boundary identities from `YuQ9.Ell.Hessian`, boundary-strip Sheppard–Borell
discharge (`a ≤ sp.eps / sp.c_ell`), 8-fold symmetry, and any canonical octant cover
(from `checkEll2DShard_sound` + `checkEll4DShard_sound`) yields `TwoPointValid sp.r (ellPhiTilde sp)`. -/
theorem twoPointValid_ellPhiTilde_of_cover {sp : EllSpec} (hsp : EllSpecValid sp)
    (hsb_sin : Real.sin (Real.pi * sp.r / 2) ≤ sp.r_sb)
    (hcan : ∀ (signKNeg : Bool) (a b h l : ℝ),
      sp.eps / sp.c_ell < a → a ≤ b → a + b ≤ 1 → 0 ≤ h → 0 ≤ l →
      a + h ∈ Icc (0 : ℝ) 1 → a - h ∈ Icc (0 : ℝ) 1 →
      b + l ∈ Icc (0 : ℝ) 1 → b - l ∈ Icc (0 : ℝ) 1 →
      0 ≤ twoPtOp sp.r (ellPhiTilde sp) a b h (if signKNeg then -l else l)) :
    TwoPointValid sp.r (ellPhiTilde sp) :=
  { mem_Icc := fun _ ha _ hb => ellPhiTilde_mem_Icc hsp ha hb
    zero_left := fun _ hb => ellPhiTilde_zero_left hsp hb
    zero_right := fun _ ha => ellPhiTilde_zero_right hsp ha
    one_left := fun _ hb => ellPhiTilde_one_left hsp hb
    one_right := fun _ ha => ellPhiTilde_one_right hsp ha
    twoPt_nonneg := twoPtOp_ellPhiTilde_of_canonical hsp hsb_sin hcan }

end YuQ9.Ell


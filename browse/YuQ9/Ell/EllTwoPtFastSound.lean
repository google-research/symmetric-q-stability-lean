/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Ell.EllTwoPtFastRules
import YuQ9.Ell.EllTwoPtSound

/-!
# `YuQ9.Ell.EllTwoPtFastSound`: Soundness of 48-Bit Rules 4a, 4b, 5 (`t2Fast`, `t2Aff`, `lip`), Trees & Batched Shards

Part 3 (final soundness file) for `YuQ9.Ell.EllTwoPtFastEval`:
1. **4×4 Diagonal-Shift Cholesky (`cholesky4_48_sound`, `taylor2Lower4DiagCore48_sound`,
   `taylor2Lower4Diag48_sound`)**: shared completing-the-square lower bound with per-coordinate shift
   `diag(μ₀, μ₁, μ₂, μ₃)` and arbitrary penalty `extraPen`.
2. **Rule 4a (`checkLeafT2Fast48_sound`)**: plain 48-bit Taylor-2 with diagonal shift and GL3 Plackett.
3. **Rule 4b (`checkLeafT2Aff48_sound`)**: integral Taylor-2 remainder (`taylor2_integral_Icc`),
   1D quantile Taylor-2 error (`gaussInv_taylor2_bound`), 4D affine form algebra (`Aff4Mem`,
   `liftAff2ToAff4_sound`), exact 20-monomial cubic cancellation (`sym4Aff4_integral_bound`), and
   complete soundness of `checkLeafT2Aff48`.
4. **Rule 5 (`checkLeafLip48_sound`)**: 48-bit Baumann vertex MVT + pure-SB corner substitution.
5. **Fast 2D/4D Trees, Shards, and Batched Shards**: `checkEll2DFastTree_sound`,
   `checkEll2DFastShard_sound`, `checkEll4DFastTree_sound`, `checkEll4DFastShard_sound`,
   `checkEll4DFastList_sound`, `checkEll4DFastBatch_sound` — plugging directly into
   `twoPointValid_ellPhiTilde_of_cover`.
-/

namespace YuQ9.Ell

open Set Filter YuHalf.Cert
open scoped Topology

/-! ## 1. 4×4 Diagonal-Shift Cholesky & Completing-the-Square Lower Bound -/

/-- Membership of a real symmetric 4×4 matrix in `S : Sym4_48`. -/
def Sym4_48Mem (S : Sym4_48) (s00 s10 s11 s20 s21 s22 s30 s31 s32 s33 : ℝ) : Prop :=
  Bmem48 S.m00 s00 ∧ Bmem48 S.m10 s10 ∧ Bmem48 S.m11 s11 ∧
  Bmem48 S.m20 s20 ∧ Bmem48 S.m21 s21 ∧ Bmem48 S.m22 s22 ∧
  Bmem48 S.m30 s30 ∧ Bmem48 S.m31 s31 ∧ Bmem48 S.m32 s32 ∧ Bmem48 S.m33 s33

/-- Membership of a real lower-triangular 4×4 Cholesky factor in `L : Chol4_48`. -/
def Chol4_48Mem (L : Chol4_48) (l00 l10 l11 l20 l21 l22 l30 l31 l32 l33 : ℝ) : Prop :=
  Bmem48 L.l00 l00 ∧ Bmem48 L.l10 l10 ∧ Bmem48 L.l11 l11 ∧
  Bmem48 L.l20 l20 ∧ Bmem48 L.l21 l21 ∧ Bmem48 L.l22 l22 ∧
  Bmem48 L.l30 l30 ∧ Bmem48 L.l31 l31 ∧ Bmem48 L.l32 l32 ∧ Bmem48 L.l33 l33

private def cholK3_48 (l00 l10 l11 l20 l21 l22 l30 l31 l32 d33 : B48) : Option Chol4_48 :=
  if !B48.pos d33 then none
  else
    let l33 := B48.sqrt d33
    some { l00, l10, l11, l20, l21, l22, l30, l31, l32, l33 }

private def cholK2_48 (S : Sym4_48) (l00 l10 l11 l20 l21 d22 : B48) : Option Chol4_48 :=
  if !B48.pos d22 then none
  else
    let l22 := B48.sqrt d22
    let l30 := B48.div S.m30 l00
    let l31 := B48.div (B48.sub S.m31 (B48.mul l30 l10)) l11
    let l32 := B48.div (B48.sub (B48.sub S.m32 (B48.mul l30 l20)) (B48.mul l31 l21)) l22
    let d33 := B48.sub (B48.sub (B48.sub S.m33 (B48.sq l30)) (B48.sq l31)) (B48.sq l32)
    cholK3_48 l00 l10 l11 l20 l21 l22 l30 l31 l32 d33

private def cholK1_48 (S : Sym4_48) (l00 l10 d11 : B48) : Option Chol4_48 :=
  if !B48.pos d11 then none
  else
    let l11 := B48.sqrt d11
    let l20 := B48.div S.m20 l00
    let l21 := B48.div (B48.sub S.m21 (B48.mul l20 l10)) l11
    let d22 := B48.sub (B48.sub S.m22 (B48.sq l20)) (B48.sq l21)
    cholK2_48 S l00 l10 l11 l20 l21 d22

private lemma cholesky4_48_eq_K1 (S : Sym4_48) :
    cholesky4_48 S =
      if !B48.pos S.m00 then none
      else
        let l00 := B48.sqrt S.m00
        let l10 := B48.div S.m10 l00
        let d11 := B48.sub S.m11 (B48.sq l10)
        cholK1_48 S l00 l10 d11 := rfl

private lemma cholK3_48_sound {L : Chol4_48} {l00B l10B l11B l20B l21B l22B l30B l31B l32B d33B : B48}
    {l00 l10 l11 l20 l21 l22 l30 l31 l32 d33 : ℝ}
    (h00 : Bmem48 l00B l00) (h10 : Bmem48 l10B l10) (h11 : Bmem48 l11B l11)
    (h20 : Bmem48 l20B l20) (h21 : Bmem48 l21B l21) (h22 : Bmem48 l22B l22)
    (h30 : Bmem48 l30B l30) (h31 : Bmem48 l31B l31) (h32 : Bmem48 l32B l32) (hd33 : Bmem48 d33B d33)
    (hchk : cholK3_48 l00B l10B l11B l20B l21B l22B l30B l31B l32B d33B = some L) :
    ∃ l33 : ℝ, 0 < l33 ∧ l33 ^ 2 = d33 ∧
      Chol4_48Mem L l00 l10 l11 l20 l21 l22 l30 l31 l32 l33 := by
  unfold cholK3_48 at hchk
  cases hp : B48.pos d33B with
  | false => simp [hp] at hchk
  | true =>
    simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    injection hchk with hL; subst hL
    have hd_pos : 0 < d33 := B48.pos_sound hp hd33
    exact ⟨Real.sqrt d33, Real.sqrt_pos.mpr hd_pos, Real.sq_sqrt hd_pos.le,
      ⟨h00, h10, h11, h20, h21, h22, h30, h31, h32, Bmem48_sqrt hd33⟩⟩

private lemma cholK2_48_sound {S : Sym4_48} {L : Chol4_48} {l00B l10B l11B l20B l21B d22B : B48}
    {l00 l10 l11 l20 l21 d22 s30 s31 s32 s33 : ℝ}
    (h00 : Bmem48 l00B l00) (h10 : Bmem48 l10B l10) (h11 : Bmem48 l11B l11)
    (h20 : Bmem48 l20B l20) (h21 : Bmem48 l21B l21) (hd22 : Bmem48 d22B d22)
    (hs30 : Bmem48 S.m30 s30) (hs31 : Bmem48 S.m31 s31) (hs32 : Bmem48 S.m32 s32) (hs33 : Bmem48 S.m33 s33)
    (hchk : cholK2_48 S l00B l10B l11B l20B l21B d22B = some L) :
    ∃ l22 l30 l31 l32 l33 : ℝ,
      0 < l22 ∧ 0 < l33 ∧
      l22 ^ 2 = d22 ∧ l30 = s30 / l00 ∧ l31 = (s31 - l30 * l10) / l11 ∧
      l32 = (s32 - l30 * l20 - l31 * l21) / l22 ∧
      l33 ^ 2 = s33 - l30 ^ 2 - l31 ^ 2 - l32 ^ 2 ∧
      Chol4_48Mem L l00 l10 l11 l20 l21 l22 l30 l31 l32 l33 := by
  unfold cholK2_48 at hchk
  cases hp : B48.pos d22B with
  | false => simp [hp] at hchk
  | true =>
    simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    have hd_pos : 0 < d22 := B48.pos_sound hp hd22
    set l22 := Real.sqrt d22
    have hl22_pos : 0 < l22 := Real.sqrt_pos.mpr hd_pos
    have hl22B := Bmem48_sqrt hd22
    set l30 := s30 / l00
    have hl30B := Bmem48_div hs30 h00
    set l31 := (s31 - l30 * l10) / l11
    have hl31B := Bmem48_div (Bmem48_sub hs31 (Bmem48_mul hl30B h10)) h11
    set l32 := (s32 - l30 * l20 - l31 * l21) / l22
    have hl32B := Bmem48_div (Bmem48_sub (Bmem48_sub hs32 (Bmem48_mul hl30B h20)) (Bmem48_mul hl31B h21)) hl22B
    set d33 := s33 - l30 ^ 2 - l31 ^ 2 - l32 ^ 2
    have hd33B := Bmem48_sub (Bmem48_sub (Bmem48_sub hs33 (Bmem48_sq hl30B)) (Bmem48_sq hl31B)) (Bmem48_sq hl32B)
    obtain ⟨l33, hl33_pos, hl33_sq, hL⟩ :=
      cholK3_48_sound h00 h10 h11 h20 h21 hl22B hl30B hl31B hl32B hd33B hchk
    exact ⟨l22, l30, l31, l32, l33, hl22_pos, hl33_pos, Real.sq_sqrt hd_pos.le,
      rfl, rfl, rfl, hl33_sq, hL⟩

private lemma cholK1_48_sound {S : Sym4_48} {L : Chol4_48} {l00B l10B d11B : B48}
    {l00 l10 d11 s20 s21 s22 s30 s31 s32 s33 : ℝ}
    (h00 : Bmem48 l00B l00) (h10 : Bmem48 l10B l10) (hd11 : Bmem48 d11B d11)
    (hs20 : Bmem48 S.m20 s20) (hs21 : Bmem48 S.m21 s21) (hs22 : Bmem48 S.m22 s22)
    (hs30 : Bmem48 S.m30 s30) (hs31 : Bmem48 S.m31 s31) (hs32 : Bmem48 S.m32 s32) (hs33 : Bmem48 S.m33 s33)
    (hchk : cholK1_48 S l00B l10B d11B = some L) :
    ∃ l11 l20 l21 l22 l30 l31 l32 l33 : ℝ,
      0 < l11 ∧ 0 < l22 ∧ 0 < l33 ∧
      l11 ^ 2 = d11 ∧ l20 = s20 / l00 ∧ l21 = (s21 - l20 * l10) / l11 ∧
      l22 ^ 2 = s22 - l20 ^ 2 - l21 ^ 2 ∧
      l30 = s30 / l00 ∧ l31 = (s31 - l30 * l10) / l11 ∧
      l32 = (s32 - l30 * l20 - l31 * l21) / l22 ∧
      l33 ^ 2 = s33 - l30 ^ 2 - l31 ^ 2 - l32 ^ 2 ∧
      Chol4_48Mem L l00 l10 l11 l20 l21 l22 l30 l31 l32 l33 := by
  unfold cholK1_48 at hchk
  cases hp : B48.pos d11B with
  | false => simp [hp] at hchk
  | true =>
    simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    have hd_pos : 0 < d11 := B48.pos_sound hp hd11
    set l11 := Real.sqrt d11
    have hl11_pos : 0 < l11 := Real.sqrt_pos.mpr hd_pos
    have hl11B := Bmem48_sqrt hd11
    set l20 := s20 / l00
    have hl20B := Bmem48_div hs20 h00
    set l21 := (s21 - l20 * l10) / l11
    have hl21B := Bmem48_div (Bmem48_sub hs21 (Bmem48_mul hl20B h10)) hl11B
    set d22 := s22 - l20 ^ 2 - l21 ^ 2
    have hd22B := Bmem48_sub (Bmem48_sub hs22 (Bmem48_sq hl20B)) (Bmem48_sq hl21B)
    obtain ⟨l22, l30, l31, l32, l33, hl22_pos, hl33_pos, hl22_sq, e30, e31, e32, hl33_sq, hL⟩ :=
      cholK2_48_sound h00 h10 hl11B hl20B hl21B hd22B hs30 hs31 hs32 hs33 hchk
    exact ⟨l11, l20, l21, l22, l30, l31, l32, l33, hl11_pos, hl22_pos, hl33_pos,
      Real.sq_sqrt hd_pos.le, rfl, rfl, hl22_sq, e30, e31, e32, hl33_sq, hL⟩

/-- Soundness of 48-bit 4×4 ball Cholesky `cholesky4_48`. -/
theorem cholesky4_48_sound {S : Sym4_48} {L : Chol4_48} {s00 s10 s11 s20 s21 s22 s30 s31 s32 s33 : ℝ}
    (hS : Sym4_48Mem S s00 s10 s11 s20 s21 s22 s30 s31 s32 s33)
    (hchk : cholesky4_48 S = some L) :
    ∃ l00 l10 l11 l20 l21 l22 l30 l31 l32 l33 : ℝ,
      0 < l00 ∧ 0 < l11 ∧ 0 < l22 ∧ 0 < l33 ∧
      Chol4_48Mem L l00 l10 l11 l20 l21 l22 l30 l31 l32 l33 ∧
      ∀ u0 u1 u2 u3 : ℝ,
        quad4 s00 s10 s11 s20 s21 s22 s30 s31 s32 s33 u0 u1 u2 u3 =
          (l00 * u0 + l10 * u1 + l20 * u2 + l30 * u3) ^ 2 +
          (l11 * u1 + l21 * u2 + l31 * u3) ^ 2 +
          (l22 * u2 + l32 * u3) ^ 2 +
          (l33 * u3) ^ 2 := by
  obtain ⟨hs00, hs10, hs11, hs20, hs21, hs22, hs30, hs31, hs32, hs33⟩ := hS
  rw [cholesky4_48_eq_K1] at hchk
  cases hp0 : B48.pos S.m00 with
  | false => simp [hp0] at hchk
  | true =>
    simp only [hp0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    have hs00_pos : 0 < s00 := B48.pos_sound hp0 hs00
    set l00 := Real.sqrt s00
    have hl00_pos : 0 < l00 := Real.sqrt_pos.mpr hs00_pos
    have hl00_sq : l00 ^ 2 = s00 := Real.sq_sqrt hs00_pos.le
    have hl00B := Bmem48_sqrt hs00
    set l10 := s10 / l00
    have hl10B := Bmem48_div hs10 hl00B
    set d11 := s11 - l10 ^ 2
    have hd11B := Bmem48_sub hs11 (Bmem48_sq hl10B)
    obtain ⟨l11, l20, l21, l22, l30, l31, l32, l33, hl11_pos, hl22_pos, hl33_pos,
      hl11_sq, hl20, hl21, hl22_sq, hl30, hl31, hl32, hl33_sq, hL⟩ :=
      cholK1_48_sound hl00B hl10B hd11B hs20 hs21 hs22 hs30 hs31 hs32 hs33 hchk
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

private lemma solveLNorm2_48_sound {L : Chol4_48} {gtB : Vec4_48}
    {l00 l10 l11 l20 l21 l22 l30 l31 l32 l33 gt0 gt1 gt2 gt3 : ℝ}
    (hL : Chol4_48Mem L l00 l10 l11 l20 l21 l22 l30 l31 l32 l33)
    (hgt0 : Bmem48 gtB.v0 gt0) (hgt1 : Bmem48 gtB.v1 gt1)
    (hgt2 : Bmem48 gtB.v2 gt2) (hgt3 : Bmem48 gtB.v3 gt3) :
    let z0 := gt0 / l00
    let z1 := (gt1 - l10 * z0) / l11
    let z2 := (gt2 - l20 * z0 - l21 * z1) / l22
    let z3 := (gt3 - l30 * z0 - l31 * z1 - l32 * z2) / l33
    Bmem48 (solveLNorm2_48 L gtB) (z0 ^ 2 + z1 ^ 2 + (z2 ^ 2 + z3 ^ 2)) := by
  dsimp only; unfold solveLNorm2_48
  have hz0 := Bmem48_div hgt0 hL.1
  have hz1 := Bmem48_div (Bmem48_sub hgt1 (Bmem48_mul hL.2.1 hz0)) hL.2.2.1
  have hz2 := Bmem48_div (Bmem48_sub (Bmem48_sub hgt2 (Bmem48_mul hL.2.2.2.1 hz0))
    (Bmem48_mul hL.2.2.2.2.1 hz1)) hL.2.2.2.2.2.1
  have hz3 := Bmem48_div (Bmem48_sub (Bmem48_sub (Bmem48_sub hgt3 (Bmem48_mul hL.2.2.2.2.2.2.1 hz0))
    (Bmem48_mul hL.2.2.2.2.2.2.2.1 hz1)) (Bmem48_mul hL.2.2.2.2.2.2.2.2.1 hz2)) hL.2.2.2.2.2.2.2.2.2
  exact Bmem48_add (Bmem48_add (Bmem48_sq hz0) (Bmem48_sq hz1)) (Bmem48_add (Bmem48_sq hz2) (Bmem48_sq hz3))

lemma taylor2Lower4DiagCore48_extraPen_ok {gt mu : Vec4_48} {S : Sym4_48} {ex : B48}
    (hok : (taylor2Lower4DiagCore48 gt S mu ex).ok = true) : ex.ok = true := by
  unfold taylor2Lower4DiagCore48 at hok
  cases hnn : (B48.nonneg mu.v0 && B48.nonneg mu.v1 && B48.nonneg mu.v2 && B48.nonneg mu.v3)
  · simp only [hnn, Bool.not_false, ↓reduceIte] at hok; cases hok
  · simp only [hnn, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    cases hc : cholesky4_48
        { m00 := B48.add S.m00 mu.v0, m10 := S.m10, m11 := B48.add S.m11 mu.v1,
          m20 := S.m20, m21 := S.m21, m22 := B48.add S.m22 mu.v2,
          m30 := S.m30, m31 := S.m31, m32 := S.m32, m33 := B48.add S.m33 mu.v3 } with
    | none => rw [hc] at hok; cases hok
    | some L =>
      rw [hc] at hok; dsimp only at hok
      rw [B48_sub_ok, Bool.and_eq_true] at hok
      exact hok.2

/-- Soundness of the shared diagonal-shift Cholesky completing-the-square lower bound
`taylor2Lower4DiagCore48`: for any `|u_i| ≤ 1`,
`∃ lb ∈ taylor2Lower4DiagCore48 gt S mu ex`, `lb ≤ gt · u + (1/2) u^T S u - ex`. -/
theorem taylor2Lower4DiagCore48_sound {gtB muB : Vec4_48} {S : Sym4_48} {exB : B48}
    {gt0 gt1 gt2 gt3 μ0 μ1 μ2 μ3 s00 s10 s11 s20 s21 s22 s30 s31 s32 s33 exR : ℝ}
    (hgt0 : Bmem48 gtB.v0 gt0) (hgt1 : Bmem48 gtB.v1 gt1)
    (hgt2 : Bmem48 gtB.v2 gt2) (hgt3 : Bmem48 gtB.v3 gt3)
    (hS : Sym4_48Mem S s00 s10 s11 s20 s21 s22 s30 s31 s32 s33)
    (hμ0 : Bmem48 muB.v0 μ0) (hμ1 : Bmem48 muB.v1 μ1)
    (hμ2 : Bmem48 muB.v2 μ2) (hμ3 : Bmem48 muB.v3 μ3)
    (hex : Bmem48 exB exR)
    {u0 u1 u2 u3 : ℝ} (hu0 : |u0| ≤ 1) (hu1 : |u1| ≤ 1) (hu2 : |u2| ≤ 1) (hu3 : |u3| ≤ 1) :
    ∃ lb : ℝ, Bmem48 (taylor2Lower4DiagCore48 gtB S muB exB) lb ∧
      lb ≤ (gt0 * u0 + gt1 * u1 + gt2 * u2 + gt3 * u3) +
        (1 / 2) * quad4 s00 s10 s11 s20 s21 s22 s30 s31 s32 s33 u0 u1 u2 u3 - exR := by
  set target := (gt0 * u0 + gt1 * u1 + gt2 * u2 + gt3 * u3) +
    (1 / 2) * quad4 s00 s10 s11 s20 s21 s22 s30 s31 s32 s33 u0 u1 u2 u3 - exR
  unfold taylor2Lower4DiagCore48
  cases hnn : (B48.nonneg muB.v0 && B48.nonneg muB.v1 && B48.nonneg muB.v2 && B48.nonneg muB.v3) with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    exact ⟨target, (fun h => by cases h), le_refl target⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.and_eq_true] at hnn
    have hμ0_nn : 0 ≤ μ0 := B48.nonneg_sound hnn.1.1.1 hμ0
    have hμ1_nn : 0 ≤ μ1 := B48.nonneg_sound hnn.1.1.2 hμ1
    have hμ2_nn : 0 ≤ μ2 := B48.nonneg_sound hnn.1.2 hμ2
    have hμ3_nn : 0 ≤ μ3 := B48.nonneg_sound hnn.2 hμ3
    have hSmu_mem : Sym4_48Mem
        { m00 := B48.add S.m00 muB.v0, m10 := S.m10, m11 := B48.add S.m11 muB.v1,
          m20 := S.m20, m21 := S.m21, m22 := B48.add S.m22 muB.v2,
          m30 := S.m30, m31 := S.m31, m32 := S.m32, m33 := B48.add S.m33 muB.v3 }
        (s00 + μ0) s10 (s11 + μ1) s20 s21 (s22 + μ2) s30 s31 s32 (s33 + μ3) :=
      ⟨Bmem48_add hS.1 hμ0, hS.2.1, Bmem48_add hS.2.2.1 hμ1,
       hS.2.2.2.1, hS.2.2.2.2.1, Bmem48_add hS.2.2.2.2.2.1 hμ2,
       hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.1,
       Bmem48_add hS.2.2.2.2.2.2.2.2.2 hμ3⟩
    cases hchol : cholesky4_48
        { m00 := B48.add S.m00 muB.v0, m10 := S.m10, m11 := B48.add S.m11 muB.v1,
          m20 := S.m20, m21 := S.m21, m22 := B48.add S.m22 muB.v2,
          m30 := S.m30, m31 := S.m31, m32 := S.m32, m33 := B48.add S.m33 muB.v3 } with
    | none => dsimp only; exact ⟨target, (fun h => by cases h), le_refl target⟩
    | some L =>
      obtain ⟨l00, l10, l11, l20, l21, l22, l30, l31, l32, l33,
        hl00, hl11, hl22, hl33, hL, hquadL⟩ := cholesky4_48_sound hSmu_mem hchol
      set z0 := gt0 / l00
      set z1 := (gt1 - l10 * z0) / l11
      set z2 := (gt2 - l20 * z0 - l21 * z1) / l22
      set z3 := (gt3 - l30 * z0 - l31 * z1 - l32 * z2) / l33
      set n2R := z0 ^ 2 + z1 ^ 2 + (z2 ^ 2 + z3 ^ 2)
      set muSumR := (μ0 + μ1) + (μ2 + μ3)
      set lbR := -(n2R / 2) - muSumR / 2 - exR
      have hn2B : Bmem48 (solveLNorm2_48 L gtB) n2R := solveLNorm2_48_sound hL hgt0 hgt1 hgt2 hgt3
      have hmuSumB : Bmem48 (B48.add (B48.add muB.v0 muB.v1) (B48.add muB.v2 muB.v3)) muSumR :=
        Bmem48_add (Bmem48_add hμ0 hμ1) (Bmem48_add hμ2 hμ3)
      have hlbB : Bmem48
          (B48.sub (B48.sub (B48.neg (B48.scalePow2 (solveLNorm2_48 L gtB) (-1)))
            (B48.scalePow2 (B48.add (B48.add muB.v0 muB.v1) (B48.add muB.v2 muB.v3)) (-1))) exB) lbR := by
        have h1 := Bmem48_scalePow2 hn2B (-1)
        rw [show n2R * (2 : ℝ) ^ (-1 : Int) = n2R / 2 by norm_num; ring] at h1
        have h2 := Bmem48_scalePow2 hmuSumB (-1)
        rw [show muSumR * (2 : ℝ) ^ (-1 : Int) = muSumR / 2 by norm_num; ring] at h2
        exact Bmem48_sub (Bmem48_sub (Bmem48_neg h1) h2) hex
      refine ⟨lbR, hlbB, ?_⟩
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
          (1 / 2) * quad4 (s00 + μ0) s10 (s11 + μ1) s20 s21 (s22 + μ2) s30 s31 s32 (s33 + μ3)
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
      have hshift : quad4 (s00 + μ0) s10 (s11 + μ1) s20 s21 (s22 + μ2) s30 s31 s32 (s33 + μ3) u0 u1 u2 u3 -
          quad4 s00 s10 s11 s20 s21 s22 s30 s31 s32 s33 u0 u1 u2 u3 =
          μ0 * u0 ^ 2 + μ1 * u1 ^ 2 + μ2 * u2 ^ 2 + μ3 * u3 ^ 2 := by unfold quad4; ring
      dsimp only [lbR, muSumR, target]
      nlinarith only [hcsq, hshift, hμ0_nn, hμ1_nn, hμ2_nn, hμ3_nn, hu0sq, hu1sq, hu2sq, hu3sq]

/-- Soundness of plain 48-bit diagonal-shift Taylor-2 lower bound `taylor2Lower4Diag48`. -/
theorem taylor2Lower4Diag48_sound {gv rv muB : Vec4_48} {H : Sym4_48}
    {g0 g1 g2 g3 r0 r1 r2 r3 μ0 μ1 μ2 μ3 : ℝ}
    (hr0 : 0 ≤ r0) (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2) (hr3 : 0 ≤ r3)
    (hg0 : Bmem48 gv.v0 g0) (hg1 : Bmem48 gv.v1 g1) (hg2 : Bmem48 gv.v2 g2) (hg3 : Bmem48 gv.v3 g3)
    (hrr0 : Bmem48 rv.v0 r0) (hrr1 : Bmem48 rv.v1 r1) (hrr2 : Bmem48 rv.v2 r2) (hrr3 : Bmem48 rv.v3 r3)
    (hμ0 : Bmem48 muB.v0 μ0) (hμ1 : Bmem48 muB.v1 μ1) (hμ2 : Bmem48 muB.v2 μ2) (hμ3 : Bmem48 muB.v3 μ3)
    {h00 h10 h11 h20 h21 h22 h30 h31 h32 h33 : ℝ}
    (hH : Sym4_48Mem H h00 h10 h11 h20 h21 h22 h30 h31 h32 h33)
    {d0 d1 d2 d3 : ℝ} (hd0 : |d0| ≤ r0) (hd1 : |d1| ≤ r1) (hd2 : |d2| ≤ r2) (hd3 : |d3| ≤ r3) :
    ∃ lb : ℝ, Bmem48 (taylor2Lower4Diag48 gv H rv muB) lb ∧
      lb ≤ (g0 * d0 + g1 * d1 + g2 * d2 + g3 * d3) +
        (1 / 2) * quad4 h00 h10 h11 h20 h21 h22 h30 h31 h32 h33 d0 d1 d2 d3 := by
  set target := (g0 * d0 + g1 * d1 + g2 * d2 + g3 * d3) +
    (1 / 2) * quad4 h00 h10 h11 h20 h21 h22 h30 h31 h32 h33 d0 d1 d2 d3
  unfold taylor2Lower4Diag48; dsimp only
  set rDiagB := B48.add
    (B48.add (B48.mul (B48.sq rv.v0) H.m00.radBall) (B48.mul (B48.sq rv.v1) H.m11.radBall))
    (B48.add (B48.mul (B48.sq rv.v2) H.m22.radBall) (B48.mul (B48.sq rv.v3) H.m33.radBall))
  set rOffB := B48.add
    (B48.add (B48.mul (B48.mul rv.v1 rv.v0) H.m10.radBall) (B48.mul (B48.mul rv.v2 rv.v0) H.m20.radBall))
    (B48.add
      (B48.add (B48.mul (B48.mul rv.v2 rv.v1) H.m21.radBall) (B48.mul (B48.mul rv.v3 rv.v0) H.m30.radBall))
      (B48.add (B48.mul (B48.mul rv.v3 rv.v1) H.m31.radBall) (B48.mul (B48.mul rv.v3 rv.v2) H.m32.radBall)))
  set radSumB := B48.add rDiagB (B48.scalePow2 rOffB 1)
  by_cases hok_rad : radSumB.ok = true
  · have hok_d : rDiagB.ok = true ∧ rOffB.ok = true := by
      have h := hok_rad; dsimp only [radSumB] at h
      rw [B48_add_ok, Bool.and_eq_true, B48_scalePow2_ok] at h; exact h
    have hHok : H.m00.ok = true ∧ H.m10.ok = true ∧ H.m11.ok = true ∧
        H.m20.ok = true ∧ H.m21.ok = true ∧ H.m22.ok = true ∧
        H.m30.ok = true ∧ H.m31.ok = true ∧ H.m32.ok = true ∧ H.m33.ok = true := by
      have h1 := hok_d.1; dsimp only [rDiagB] at h1
      simp only [B48_add_ok, B48_mul_ok, B48_radBall_ok, Bool.and_eq_true] at h1
      have h2 := hok_d.2; dsimp only [rOffB] at h2
      simp only [B48_add_ok, B48_mul_ok, B48_radBall_ok, Bool.and_eq_true] at h2
      exact ⟨h1.1.1.2, h2.1.1.2, h1.1.2.2, h2.1.2.2, h2.2.1.1.2, h1.2.1.2,
        h2.2.1.2.2, h2.2.2.1.2, h2.2.2.2.2, h1.2.2.2⟩
    have hex_u : ∀ d r : ℝ, 0 ≤ r → |d| ≤ r → ∃ u : ℝ, |u| ≤ 1 ∧ d = r * u := fun d r hr hd => by
      rcases eq_or_lt_of_le hr with rfl | hrp
      · exact ⟨0, by norm_num, by rw [abs_nonpos_iff.mp hd]; ring⟩
      · exact ⟨d / r, by rw [abs_div, abs_of_pos hrp, div_le_one hrp]; exact hd, (mul_div_cancel₀ d hrp.ne').symm⟩
    obtain ⟨u0, hu0, rfl⟩ := hex_u d0 r0 hr0 hd0
    obtain ⟨u1, hu1, rfl⟩ := hex_u d1 r1 hr1 hd1
    obtain ⟨u2, hu2, rfl⟩ := hex_u d2 r2 hr2 hd2
    obtain ⟨u3, hu3, rfl⟩ := hex_u d3 r3 hr3 hd3
    set rDiagR := (r0 ^ 2 * H.m00.rad + r1 ^ 2 * H.m11.rad) + (r2 ^ 2 * H.m22.rad + r3 ^ 2 * H.m33.rad)
    set rOffR := (r1 * r0 * H.m10.rad + r2 * r0 * H.m20.rad) +
      ((r2 * r1 * H.m21.rad + r3 * r0 * H.m30.rad) + (r3 * r1 * H.m31.rad + r3 * r2 * H.m32.rad))
    set radSumR := rDiagR + 2 * rOffR
    have hrDiagB : Bmem48 rDiagB rDiagR :=
      Bmem48_add (Bmem48_add (Bmem48_mul (Bmem48_sq hrr0) (Bmem48_radBall H.m00))
        (Bmem48_mul (Bmem48_sq hrr1) (Bmem48_radBall H.m11)))
      (Bmem48_add (Bmem48_mul (Bmem48_sq hrr2) (Bmem48_radBall H.m22))
        (Bmem48_mul (Bmem48_sq hrr3) (Bmem48_radBall H.m33)))
    have hrOffB : Bmem48 rOffB rOffR :=
      Bmem48_add (Bmem48_add (Bmem48_mul (Bmem48_mul hrr1 hrr0) (Bmem48_radBall H.m10))
        (Bmem48_mul (Bmem48_mul hrr2 hrr0) (Bmem48_radBall H.m20)))
      (Bmem48_add (Bmem48_add (Bmem48_mul (Bmem48_mul hrr2 hrr1) (Bmem48_radBall H.m21))
        (Bmem48_mul (Bmem48_mul hrr3 hrr0) (Bmem48_radBall H.m30)))
        (Bmem48_add (Bmem48_mul (Bmem48_mul hrr3 hrr1) (Bmem48_radBall H.m31))
          (Bmem48_mul (Bmem48_mul hrr3 hrr2) (Bmem48_radBall H.m32))))
    have hradSumB : Bmem48 radSumB radSumR := Bmem48_add hrDiagB (by
      have h := Bmem48_scalePow2 hrOffB 1
      rwa [show rOffR * (2 : ℝ) ^ (1 : Int) = 2 * rOffR by norm_num; ring] at h)
    have hexB : Bmem48 (B48.scalePow2 radSumB (-1)) (radSumR / 2) := by
      have h := Bmem48_scalePow2 hradSumB (-1)
      rwa [show radSumR * (2 : ℝ) ^ (-1 : Int) = radSumR / 2 by norm_num; ring] at h
    have hS : Sym4_48Mem
        { m00 := B48.mul (B48.sq rv.v0) H.m00.midBall, m10 := B48.mul (B48.mul rv.v1 rv.v0) H.m10.midBall,
          m11 := B48.mul (B48.sq rv.v1) H.m11.midBall, m20 := B48.mul (B48.mul rv.v2 rv.v0) H.m20.midBall,
          m21 := B48.mul (B48.mul rv.v2 rv.v1) H.m21.midBall, m22 := B48.mul (B48.sq rv.v2) H.m22.midBall,
          m30 := B48.mul (B48.mul rv.v3 rv.v0) H.m30.midBall, m31 := B48.mul (B48.mul rv.v3 rv.v1) H.m31.midBall,
          m32 := B48.mul (B48.mul rv.v3 rv.v2) H.m32.midBall, m33 := B48.mul (B48.sq rv.v3) H.m33.midBall }
        (r0 ^ 2 * H.m00.mid) (r1 * r0 * H.m10.mid) (r1 ^ 2 * H.m11.mid)
        (r2 * r0 * H.m20.mid) (r2 * r1 * H.m21.mid) (r2 ^ 2 * H.m22.mid)
        (r3 * r0 * H.m30.mid) (r3 * r1 * H.m31.mid) (r3 * r2 * H.m32.mid) (r3 ^ 2 * H.m33.mid) :=
      ⟨Bmem48_mul (Bmem48_sq hrr0) (Bmem48_midBall H.m00),
       Bmem48_mul (Bmem48_mul hrr1 hrr0) (Bmem48_midBall H.m10),
       Bmem48_mul (Bmem48_sq hrr1) (Bmem48_midBall H.m11),
       Bmem48_mul (Bmem48_mul hrr2 hrr0) (Bmem48_midBall H.m20),
       Bmem48_mul (Bmem48_mul hrr2 hrr1) (Bmem48_midBall H.m21),
       Bmem48_mul (Bmem48_sq hrr2) (Bmem48_midBall H.m22),
       Bmem48_mul (Bmem48_mul hrr3 hrr0) (Bmem48_midBall H.m30),
       Bmem48_mul (Bmem48_mul hrr3 hrr1) (Bmem48_midBall H.m31),
       Bmem48_mul (Bmem48_mul hrr3 hrr2) (Bmem48_midBall H.m32),
       Bmem48_mul (Bmem48_sq hrr3) (Bmem48_midBall H.m33)⟩
    obtain ⟨lb, hlbB, hlb_le⟩ := taylor2Lower4DiagCore48_sound
      (gtB := { v0 := B48.mul gv.v0 rv.v0, v1 := B48.mul gv.v1 rv.v1, v2 := B48.mul gv.v2 rv.v2, v3 := B48.mul gv.v3 rv.v3 })
      (Bmem48_mul hg0 hrr0) (Bmem48_mul hg1 hrr1) (Bmem48_mul hg2 hrr2) (Bmem48_mul hg3 hrr3)
      hS hμ0 hμ1 hμ2 hμ3 hexB hu0 hu1 hu2 hu3
    refine ⟨lb, hlbB, le_trans hlb_le ?_⟩
    obtain ⟨k00, k10, k11, k20, k21, k22, k30, k31, k32, k33⟩ := hHok
    obtain ⟨mh00, mh10, mh11, mh20, mh21, mh22, mh30, mh31, mh32, mh33⟩ := hH
    have hrad_term : ∀ {a : B48} {h ri rj ui uj : ℝ}, Bin48 a h → 0 ≤ ri → 0 ≤ rj → |ui| ≤ 1 → |uj| ≤ 1 →
        -(ri * rj * a.rad) ≤ (h - a.mid) * (ri * ui) * (rj * uj) := fun {a h ri rj ui uj} ha hri hrj hui huj => by
      have h1 : |(h - a.mid) * (ri * ui) * (rj * uj)| ≤ ri * rj * a.rad := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hri, abs_of_nonneg hrj]
        have h3 : |ui| * |uj| ≤ 1 := by nlinarith only [hui, huj, abs_nonneg ui, abs_nonneg uj]
        have h4 : |h - a.mid| * (ri * |ui|) * (rj * |uj|) = |h - a.mid| * (ri * rj) * (|ui| * |uj|) := by ring
        rw [h4]
        calc |h - a.mid| * (ri * rj) * (|ui| * |uj|)
            ≤ |h - a.mid| * (ri * rj) * 1 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (abs_nonneg _) (mul_nonneg hri hrj))
          _ = |h - a.mid| * (ri * rj) := mul_one _
          _ ≤ a.rad * (ri * rj) := mul_le_mul_of_nonneg_right ha (mul_nonneg hri hrj)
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
    have hdiff : ((g0 * (r0 * u0) + g1 * (r1 * u1) + g2 * (r2 * u2) + g3 * (r3 * u3)) +
        (1 / 2) * quad4 h00 h10 h11 h20 h21 h22 h30 h31 h32 h33 (r0 * u0) (r1 * u1) (r2 * u2) (r3 * u3)) -
        ((g0 * r0 * u0 + g1 * r1 * u1 + g2 * r2 * u2 + g3 * r3 * u3) +
        (1 / 2) * quad4 (r0 ^ 2 * H.m00.mid) (r1 * r0 * H.m10.mid) (r1 ^ 2 * H.m11.mid)
          (r2 * r0 * H.m20.mid) (r2 * r1 * H.m21.mid) (r2 ^ 2 * H.m22.mid)
          (r3 * r0 * H.m30.mid) (r3 * r1 * H.m31.mid) (r3 * r2 * H.m32.mid) (r3 ^ 2 * H.m33.mid)
          u0 u1 u2 u3) =
        (1 / 2) * ((h00 - H.m00.mid) * (r0 * u0) * (r0 * u0) +
          2 * ((h10 - H.m10.mid) * (r1 * u1) * (r0 * u0)) +
          (h11 - H.m11.mid) * (r1 * u1) * (r1 * u1) +
          2 * ((h20 - H.m20.mid) * (r2 * u2) * (r0 * u0)) +
          2 * ((h21 - H.m21.mid) * (r2 * u2) * (r1 * u1)) +
          (h22 - H.m22.mid) * (r2 * u2) * (r2 * u2) +
          2 * ((h30 - H.m30.mid) * (r3 * u3) * (r0 * u0)) +
          2 * ((h31 - H.m31.mid) * (r3 * u3) * (r1 * u1)) +
          2 * ((h32 - H.m32.mid) * (r3 * u3) * (r2 * u2)) +
          (h33 - H.m33.mid) * (r3 * u3) * (r3 * u3)) := by unfold quad4; ring
    have hrad_id : radSumR =
        r0 * r0 * H.m00.rad + 2 * (r1 * r0 * H.m10.rad) + r1 * r1 * H.m11.rad +
        2 * (r2 * r0 * H.m20.rad) + 2 * (r2 * r1 * H.m21.rad) + r2 * r2 * H.m22.rad +
        2 * (r3 * r0 * H.m30.rad) + 2 * (r3 * r1 * H.m31.rad) + 2 * (r3 * r2 * H.m32.rad) +
        r3 * r3 * H.m33.rad := by dsimp [radSumR, rDiagR, rOffR]; ring
    dsimp only [target]
    linarith only [hdiff, hrad_id, t00, t10, t11, t20, t21, t22, t30, t31, t32, t33]
  · refine ⟨target, fun hok => ?_, le_rfl⟩
    have hex := taylor2Lower4DiagCore48_extraPen_ok hok
    rw [B48_scalePow2_ok] at hex
    exact absurd hex hok_rad

/-! ## 2. Rule 4a (`checkLeafT2Fast48_sound`) -/

private lemma Bmem48_self_mid (a : B48) : Bmem48 a a.mid := fun _ => by
  unfold Bin48 B48.rad; simp; positivity

private lemma Bmem48_self_ubOf (a : B48) : Bmem48 a a.ubOf := fun _ => by
  unfold Bin48 B48.ubOf B48.rad
  have h0 : (0 : ℝ) ≤ (a.R : ℝ) / 2 ^ 48 := by positivity
  rw [add_sub_cancel_left, abs_of_nonneg h0]

set_option maxHeartbeats 600000 in
/-- Soundness of Rule 4a (`checkLeafT2Fast48`) on an interior 4D box `b ⊂ (0, 1)⁴`. -/
theorem checkLeafT2Fast48_sound {ctx : EllCtx48} {sp : EllSpec} {signKNeg : Bool}
    (hc : EllCtx48Valid ctx sp signKNeg)
    {b : Box4Q} (hb_d : b.denPos)
    {iupl iuph iuml iumh ivpl ivph ivml ivmh ial iah ibl ibh : Nat}
    {iupm iumm ivpm ivmm iam ibm : Nat}
    {thPm thMp thPp thMm th0 : B48} {nEx : Nat}
    {mu0 mu1 mu2 mu3 : B48} {aPp aPm aMp : QPair}
    (hchk : checkLeafT2Fast48 ctx b iupl iuph iuml iumh ivpl ivph ivml ivmh ial iah ibl ibh
      iupm iumm ivpm ivmm iam ibm thPm thMp thPp thMm th0 nEx mu0 mu1 mu2 mu3 aPp aPm aMp = true)
    {a b_ h l : ℝ} (hsum : a + b_ ≤ 1)
    (hmem : InBox4Q b (a + h) (a - h) (b_ + l) (b_ - l)) :
    0 ≤ twoPtOp sp.r (ellPhiTilde sp) a b_ h (if signKNeg then -l else l) := by
  obtain ⟨dupl, duph, duml, dumh, dvpl, dvph, dvml, dvmh⟩ := hb_d
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := hmem
  unfold checkLeafT2Fast48 at hchk; dsimp only at hchk
  split_ifs at hchk with hbd ha_bd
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
    cases l1 : lookupPpf48 ctx.ppfTbl iupl b.upl with | none => simp [l1] at hchk | some xpl =>
    cases l2 : lookupPpf48 ctx.ppfTbl iuph b.uph with | none => simp [l1, l2] at hchk | some xph =>
    cases l3 : lookupPpf48 ctx.ppfTbl iuml b.uml with | none => simp [l1, l2, l3] at hchk | some xml =>
    cases l4 : lookupPpf48 ctx.ppfTbl iumh b.umh with | none => simp [l1, l2, l3, l4] at hchk | some xmh =>
    cases l5 : lookupPpf48 ctx.ppfTbl ivpl b.vpl with | none => simp [l1, l2, l3, l4, l5] at hchk | some ypl =>
    cases l6 : lookupPpf48 ctx.ppfTbl ivph b.vph with | none => simp [l1, l2, l3, l4, l5, l6] at hchk | some yph =>
    cases l7 : lookupPpf48 ctx.ppfTbl ivml b.vml with | none => simp [l1, l2, l3, l4, l5, l6, l7] at hchk | some yml =>
    cases l8 : lookupPpf48 ctx.ppfTbl ivmh b.vmh with | none => simp [l1, l2, l3, l4, l5, l6, l7, l8] at hchk | some ymh =>
    cases l9 : lookupPpf48 ctx.ppfTbl ial al with | none => simp [l1, l2, l3, l4, l5, l6, l7, l8, l9] at hchk | some xal =>
    cases l10 : lookupPpf48 ctx.ppfTbl iah ah with | none => simp [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10] at hchk | some xah =>
    cases l11 : lookupPpf48 ctx.ppfTbl ibl bl with | none => simp [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11] at hchk | some ybl =>
    cases l12 : lookupPpf48 ctx.ppfTbl ibh bh with | none => simp [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12] at hchk | some ybh =>
    cases l13 : lookupPpf48 ctx.ppfTbl iupm upm with | none => simp [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13] at hchk | some xpm =>
    cases l14 : lookupPpf48 ctx.ppfTbl iumm umm with | none => simp [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14] at hchk | some xmm =>
    cases l15 : lookupPpf48 ctx.ppfTbl ivpm vpm with | none => simp [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15] at hchk | some ypm =>
    cases l16 : lookupPpf48 ctx.ppfTbl ivmm vmm with | none => simp [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16] at hchk | some ymm =>
    cases l17 : lookupPpf48 ctx.ppfTbl iam am with | none => simp [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17] at hchk | some xam =>
    cases l18 : lookupPpf48 ctx.ppfTbl ibm bm with | none => simp [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18] at hchk | some ybm =>
    simp only [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18] at hchk
    obtain ⟨pupl0, pupl1, hxpl⟩ := lookupPpf48_sound hc.hppf l1
    obtain ⟨puph0, puph1, hxph⟩ := lookupPpf48_sound hc.hppf l2
    obtain ⟨puml0, puml1, hxml⟩ := lookupPpf48_sound hc.hppf l3
    obtain ⟨pumh0, pumh1, hxmh⟩ := lookupPpf48_sound hc.hppf l4
    obtain ⟨pvpl0, pvpl1, hypl⟩ := lookupPpf48_sound hc.hppf l5
    obtain ⟨pvph0, pvph1, hyph⟩ := lookupPpf48_sound hc.hppf l6
    obtain ⟨pvml0, pvml1, hyml⟩ := lookupPpf48_sound hc.hppf l7
    obtain ⟨pvmh0, pvmh1, hymh⟩ := lookupPpf48_sound hc.hppf l8
    obtain ⟨pal0, pal1, hxal⟩ := lookupPpf48_sound hc.hppf l9
    obtain ⟨pah0, pah1, hxah⟩ := lookupPpf48_sound hc.hppf l10
    obtain ⟨pbl0, pbl1, hybl⟩ := lookupPpf48_sound hc.hppf l11
    obtain ⟨pbh0, pbh1, hybh⟩ := lookupPpf48_sound hc.hppf l12
    obtain ⟨pupm0, pupm1, hxpm⟩ := lookupPpf48_sound hc.hppf l13
    obtain ⟨pumm0, pumm1, hxmm⟩ := lookupPpf48_sound hc.hppf l14
    obtain ⟨pvpm0, pvpm1, hypm⟩ := lookupPpf48_sound hc.hppf l15
    obtain ⟨pvmm0, pvmm1, hymm⟩ := lookupPpf48_sound hc.hppf l16
    obtain ⟨pam0, pam1, hxam⟩ := lookupPpf48_sound hc.hppf l17
    obtain ⟨pbm0, pbm1, hybm⟩ := lookupPpf48_sound hc.hppf l18
    have hap : a + h ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le pupl0 m1, lt_of_le_of_lt m2 puph1⟩
    have ham : a - h ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le puml0 m3, lt_of_le_of_lt m4 pumh1⟩
    have hbp : b_ + l ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le pvpl0 m5, lt_of_le_of_lt m6 pvph1⟩
    have hbm : b_ - l ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le pvml0 m7, lt_of_le_of_lt m8 pvmh1⟩
    have hk_bp : b_ + (if signKNeg then -l else l) ∈ Icc (0 : ℝ) 1 := by
      cases signKNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg] <;>
        exact ⟨by linarith [hbp.1, hbm.1], by linarith [hbp.2, hbm.2]⟩
    have hk_bm : b_ - (if signKNeg then -l else l) ∈ Icc (0 : ℝ) 1 := by
      cases signKNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add] <;>
        exact ⟨by linarith [hbp.1, hbm.1], by linarith [hbp.2, hbm.2]⟩
    apply twoPtOp_ellPhiTilde_nonneg_of_phiHat hc.hsp hc.hsb_sin ⟨hap.1.le, hap.2.le⟩ ⟨ham.1.le, ham.2.le⟩ hk_bp hk_bm
    rw [twoPtOp_eq_wOpp_wSam]
    set wO := wOppVal sp.r signKNeg; set wS := wSamVal sp.r signKNeg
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
    set d0 := (a + h) - qToReal upm; set d1 := (a - h) - qToReal umm
    set d2 := (b_ + l) - qToReal vpm; set d3 := (b_ - l) - qToReal vmm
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
    have hφ1_le : φ 1 ≤ wO * (ellPhiHat sp (a + h) (b_ - l) + ellPhiHat sp (a - h) (b_ + l)) +
        wS * (ellPhiHat sp (a + h) (b_ + l) + ellPhiHat sp (a - h) (b_ - l)) - ellPhiHat sp a b_ := by
      have hu1 : upf 1 = a + h := by dsimp [upf, d0]; ring
      have hu2 : umf 1 = a - h := by dsimp [umf, d1]; ring
      have hv1 : vpf 1 = b_ + l := by dsimp [vpf, d2]; ring
      have hv2 : vmf 1 = b_ - l := by dsimp [vmf, d3]; ring
      have ha1 : af 1 = a := by dsimp [af]; rw [hu1, hu2]; ring
      have hb1 : bf 1 = b_ := by dsimp [bf]; rw [hv1, hv2]; ring
      dsimp [φ]; rw [hu1, hu2, hv1, hv2, ha1, hb1]; unfold ellPhiHat
      have hm_ab : max (0 : ℝ) (a + b_ - 1) = 0 := max_eq_left (by linarith only [hsum])
      have hm_mm : 0 ≤ max (0 : ℝ) (a - h + (b_ - l) - 1) := le_max_left _ _
      have hlin_le : ∀ α s : ℝ, α ∈ Icc (0 : ℝ) 1 → α * s ≤ max 0 s := fun α s hα => by
        rcases le_total 0 s with hs | hs
        · rw [max_eq_right hs]; nlinarith only [hα.2, hs]
        · rw [max_eq_left hs]; nlinarith only [hα.1, hs]
      have hc0_nn : 0 ≤ 1 - sp.c_ell := by linarith only [hc.hsp.c_lt_one]
      have h1' := mul_le_mul_of_nonneg_left (hlin_le (qToReal aPp) (a + h + (b_ + l) - 1) haPp) (mul_nonneg hc0_nn hwS.le)
      have h2' := mul_le_mul_of_nonneg_left (hlin_le (qToReal aPm) (a + h + (b_ - l) - 1) haPm) (mul_nonneg hc0_nn hwO.le)
      have h3' := mul_le_mul_of_nonneg_left (hlin_le (qToReal aMp) (a - h + (b_ + l) - 1) haMp) (mul_nonneg hc0_nn hwO.le)
      have h4' := mul_nonneg (mul_nonneg hc0_nn hwS.le) hm_mm
      rw [hm_ab]; dsimp [wPpR, wPmR, wMpR]; linarith only [h1', h2', h3', h4']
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
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ht_in ξ ⟨hξ.1.le, hξ.2.le⟩
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := ht_open ξ ⟨hξ.1.le, hξ.2.le⟩
    have hinv_hull : ∀ {xlo xhi : B48} {ul uh u : ℝ}, 0 < ul → uh < 1 →
        Bmem48 xlo (gaussInv ul) → Bmem48 xhi (gaussInv uh) → u ∈ Icc ul uh →
        Bmem48 (B48.hull xlo xhi) (gaussInv u) := fun hul huh hlo hhi hu => by
      have h1 := strictMonoOn_gaussInv.monotoneOn ⟨hul, lt_of_le_of_lt (le_trans hu.1 hu.2) huh⟩
        ⟨lt_of_lt_of_le hul hu.1, lt_of_le_of_lt hu.2 huh⟩ hu.1
      have h2 := strictMonoOn_gaussInv.monotoneOn ⟨lt_of_lt_of_le hul hu.1, lt_of_le_of_lt hu.2 huh⟩
        ⟨lt_of_lt_of_le hul (le_trans hu.1 hu.2), huh⟩ hu.2
      exact Bmem48_hull_between hlo hhi h1 h2
    have hHpm := Bmem48_evalEllHess48 hc.hsp hc.hsb o1.1 o1.2 o4.1 o4.2 (hinv_hull pupl0 puph1 hxpl hxph i1) (hinv_hull pvml0 pvmh1 hyml hymh i4)
    have hHmp := Bmem48_evalEllHess48 hc.hsp hc.hsb o2.1 o2.2 o3.1 o3.2 (hinv_hull puml0 pumh1 hxml hxmh i2) (hinv_hull pvpl0 pvph1 hypl hyph i3)
    have hHpp := Bmem48_evalEllHess48 hc.hsp hc.hsb o1.1 o1.2 o3.1 o3.2 (hinv_hull pupl0 puph1 hxpl hxph i1) (hinv_hull pvpl0 pvph1 hypl hyph i3)
    have hHmm := Bmem48_evalEllHess48 hc.hsp hc.hsb o2.1 o2.2 o4.1 o4.2 (hinv_hull puml0 pumh1 hxml hxmh i2) (hinv_hull pvml0 pvmh1 hyml hymh i4)
    have hHz0 := Bmem48_evalEllHess48 hc.hsp hc.hsb o5.1 o5.2 o6.1 o6.2 (hinv_hull pal0 pah1 hxal hxah i5) (hinv_hull pbl0 pbh1 hybl hybh i6)
    have hdiv4 : ∀ {a : B48} {x : ℝ}, Bmem48 a x → Bmem48 (B48.scalePow2 a (-2)) (x / 4) := fun {a x} ha => by
      have h := Bmem48_scalePow2 ha (-2)
      rwa [show x * (2 : ℝ) ^ (-2 : Int) = x / 4 by norm_num; ring] at h
    have hH4 : Sym4_48Mem (buildHess4_48 ctx.wOpp ctx.wSam
        (evalEllHess48 ctx.sb (B48.hull xpl xph) (B48.hull yml ymh))
        (evalEllHess48 ctx.sb (B48.hull xml xmh) (B48.hull ypl yph))
        (evalEllHess48 ctx.sb (B48.hull xpl xph) (B48.hull ypl yph))
        (evalEllHess48 ctx.sb (B48.hull xml xmh) (B48.hull yml ymh))
        (evalEllHess48 ctx.sb (B48.hull xal xah) (B48.hull ybl ybh)))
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
      ⟨Bmem48_sub (Bmem48_add (Bmem48_mul hc.hwOpp hHpm.1) (Bmem48_mul hc.hwSam hHpp.1)) (hdiv4 hHz0.1),
       Bmem48_neg (hdiv4 hHz0.1),
       Bmem48_sub (Bmem48_add (Bmem48_mul hc.hwOpp hHmp.1) (Bmem48_mul hc.hwSam hHmm.1)) (hdiv4 hHz0.1),
       Bmem48_sub (Bmem48_mul hc.hwSam hHpp.2.1) (hdiv4 hHz0.2.1),
       Bmem48_sub (Bmem48_mul hc.hwOpp hHmp.2.1) (hdiv4 hHz0.2.1),
       Bmem48_sub (Bmem48_add (Bmem48_mul hc.hwOpp hHmp.2.2) (Bmem48_mul hc.hwSam hHpp.2.2)) (hdiv4 hHz0.2.2),
       Bmem48_sub (Bmem48_mul hc.hwOpp hHpm.2.1) (hdiv4 hHz0.2.1),
       Bmem48_sub (Bmem48_mul hc.hwSam hHmm.2.1) (hdiv4 hHz0.2.1),
       Bmem48_neg (hdiv4 hHz0.2.2),
       Bmem48_sub (Bmem48_add (Bmem48_mul hc.hwOpp hHpm.2.2) (Bmem48_mul hc.hwSam hHmm.2.2)) (hdiv4 hHz0.2.2)⟩
    have hgPm := Bmem48_evalEllGradInt48 hc.hsp hc.hsb pupm0 pupm1 pvmm0 pvmm1 hxpm hymm
    have hgMp := Bmem48_evalEllGradInt48 hc.hsp hc.hsb pumm0 pumm1 pvpm0 pvpm1 hxmm hypm
    have hgPp := Bmem48_evalEllGradInt48 hc.hsp hc.hsb pupm0 pupm1 pvpm0 pvpm1 hxpm hypm
    have hgMm := Bmem48_evalEllGradInt48 hc.hsp hc.hsb pumm0 pumm1 pvmm0 pvmm1 hxmm hymm
    have hg0  := Bmem48_evalEllGradInt48 hc.hsp hc.hsb pam0 pam1 pbm0 pbm1 hxam hybm
    have hdiv2 : ∀ {a : B48} {x : ℝ}, Bmem48 a x → Bmem48 (B48.scalePow2 a (-1)) (x / 2) := fun {a x} ha => by
      have h := Bmem48_scalePow2 ha (-1)
      rwa [show x * (2 : ℝ) ^ (-1 : Int) = x / 2 by norm_num; ring] at h
    have hwPpB : Bmem48 (B48.mul (B48.mul ctx.sb.c0 ctx.wSam) (qToB48 aPp)) wPpR :=
      Bmem48_mul (Bmem48_mul hc.hsb.c0 hc.hwSam) (Bmem48_qToB48 aPp)
    have hwPmB : Bmem48 (B48.mul (B48.mul ctx.sb.c0 ctx.wOpp) (qToB48 aPm)) wPmR :=
      Bmem48_mul (Bmem48_mul hc.hsb.c0 hc.hwOpp) (Bmem48_qToB48 aPm)
    have hwMpB : Bmem48 (B48.mul (B48.mul ctx.sb.c0 ctx.wOpp) (qToB48 aMp)) wMpR :=
      Bmem48_mul (Bmem48_mul hc.hsb.c0 hc.hwOpp) (Bmem48_qToB48 aMp)
    have hr0_r : qToReal (qHalf (qSub b.uph b.upl)) = (qToReal b.uph - qToReal b.upl) / 2 := by
      rw [qHalf_toReal (qSub_den_pos duph dupl), qSub_toReal duph dupl]
    have hr1_r : qToReal (qHalf (qSub b.umh b.uml)) = (qToReal b.umh - qToReal b.uml) / 2 := by
      rw [qHalf_toReal (qSub_den_pos dumh duml), qSub_toReal dumh duml]
    have hr2_r : qToReal (qHalf (qSub b.vph b.vpl)) = (qToReal b.vph - qToReal b.vpl) / 2 := by
      rw [qHalf_toReal (qSub_den_pos dvph dvpl), qSub_toReal dvph dvpl]
    have hr3_r : qToReal (qHalf (qSub b.vmh b.vml)) = (qToReal b.vmh - qToReal b.vml) / 2 := by
      rw [qHalf_toReal (qSub_den_pos dvmh dvml), qSub_toReal dvmh dvml]
    set gv : Vec4_48 :=
      { v0 := B48.add (B48.add (B48.mul ctx.sb.c (B48.sub (B48.add (B48.mul ctx.wOpp (evalEllGradInt48 ctx.sb xpm ymm).1)
          (B48.mul ctx.wSam (evalEllGradInt48 ctx.sb xpm ypm).1)) (B48.scalePow2 (evalEllGradInt48 ctx.sb xam ybm).1 (-1))))
          (B48.mul (B48.mul ctx.sb.c0 ctx.wSam) (qToB48 aPp))) (B48.mul (B48.mul ctx.sb.c0 ctx.wOpp) (qToB48 aPm))
        v1 := B48.add (B48.mul ctx.sb.c (B48.sub (B48.add (B48.mul ctx.wOpp (evalEllGradInt48 ctx.sb xmm ypm).1)
          (B48.mul ctx.wSam (evalEllGradInt48 ctx.sb xmm ymm).1)) (B48.scalePow2 (evalEllGradInt48 ctx.sb xam ybm).1 (-1))))
          (B48.mul (B48.mul ctx.sb.c0 ctx.wOpp) (qToB48 aMp))
        v2 := B48.add (B48.add (B48.mul ctx.sb.c (B48.sub (B48.add (B48.mul ctx.wOpp (evalEllGradInt48 ctx.sb xmm ypm).2)
          (B48.mul ctx.wSam (evalEllGradInt48 ctx.sb xpm ypm).2)) (B48.scalePow2 (evalEllGradInt48 ctx.sb xam ybm).2 (-1))))
          (B48.mul (B48.mul ctx.sb.c0 ctx.wSam) (qToB48 aPp))) (B48.mul (B48.mul ctx.sb.c0 ctx.wOpp) (qToB48 aMp))
        v3 := B48.add (B48.mul ctx.sb.c (B48.sub (B48.add (B48.mul ctx.wOpp (evalEllGradInt48 ctx.sb xpm ymm).2)
          (B48.mul ctx.wSam (evalEllGradInt48 ctx.sb xmm ymm).2)) (B48.scalePow2 (evalEllGradInt48 ctx.sb xam ybm).2 (-1))))
          (B48.mul (B48.mul ctx.sb.c0 ctx.wOpp) (qToB48 aPm)) }
    set rv : Vec4_48 :=
      { v0 := qToB48 (qHalf (qSub b.uph b.upl)), v1 := qToB48 (qHalf (qSub b.umh b.uml)),
        v2 := qToB48 (qHalf (qSub b.vph b.vpl)), v3 := qToB48 (qHalf (qSub b.vmh b.vml)) }
    obtain ⟨lbR, hlbB, hlb_le⟩ := taylor2Lower4Diag48_sound (gv := gv) (rv := rv)
      (muB := { v0 := mu0, v1 := mu1, v2 := mu2, v3 := mu3 })
      (r0 := (qToReal b.uph - qToReal b.upl) / 2) (r1 := (qToReal b.umh - qToReal b.uml) / 2)
      (r2 := (qToReal b.vph - qToReal b.vpl) / 2) (r3 := (qToReal b.vmh - qToReal b.vml) / 2)
      (d0 := d0) (d1 := d1) (d2 := d2) (d3 := d3)
      (by linarith only [m1, m2]) (by linarith only [m3, m4]) (by linarith only [m5, m6]) (by linarith only [m7, m8])
      (Bmem48_add (Bmem48_add (Bmem48_mul hc.hsb.c (Bmem48_sub (Bmem48_add (Bmem48_mul hc.hwOpp hgPm.1)
        (Bmem48_mul hc.hwSam hgPp.1)) (hdiv2 hg0.1))) hwPpB) hwPmB)
      (Bmem48_add (Bmem48_mul hc.hsb.c (Bmem48_sub (Bmem48_add (Bmem48_mul hc.hwOpp hgMp.1)
        (Bmem48_mul hc.hwSam hgMm.1)) (hdiv2 hg0.1))) hwMpB)
      (Bmem48_add (Bmem48_add (Bmem48_mul hc.hsb.c (Bmem48_sub (Bmem48_add (Bmem48_mul hc.hwOpp hgMp.2)
        (Bmem48_mul hc.hwSam hgPp.2)) (hdiv2 hg0.2))) hwPpB) hwMpB)
      (Bmem48_add (Bmem48_mul hc.hsb.c (Bmem48_sub (Bmem48_add (Bmem48_mul hc.hwOpp hgPm.2)
        (Bmem48_mul hc.hwSam hgMm.2)) (hdiv2 hg0.2))) hwPmB)
      (by rw [← hr0_r]; exact Bmem48_qToB48 _) (by rw [← hr1_r]; exact Bmem48_qToB48 _)
      (by rw [← hr2_r]; exact Bmem48_qToB48 _) (by rw [← hr3_r]; exact Bmem48_qToB48 _)
      (Bmem48_self_mid mu0) (Bmem48_self_mid mu1) (Bmem48_self_mid mu2) (Bmem48_self_mid mu3)
      hH4
      (by rw [abs_le]; dsimp [d0]; constructor <;> linarith only [m1, m2, hupm_r])
      (by rw [abs_le]; dsimp [d1]; constructor <;> linarith only [m3, m4, humm_r])
      (by rw [abs_le]; dsimp [d2]; constructor <;> linarith only [m5, m6, hvpm_r])
      (by rw [abs_le]; dsimp [d3]; constructor <;> linarith only [m7, m8, hvmm_r])
    obtain ⟨th0B, nR0, htblR0, hth0⟩ := hc.htblR0
    have hfPm : Bmem48 (evalEllFInt48 ctx.sb ctx.tblR0 (qToB48 upm) (qToB48 vmm) xpm ymm thPm nEx)
        (ellF sp (qToReal upm) (qToReal vmm)) := by
      rw [htblR0]; exact Bmem48_evalEllFInt48 hc.hsp hc.hsb nR0 nEx hth0
        (Bmem48_qToB48 _) (Bmem48_qToB48 _) pupm0 pupm1 pvmm0 pvmm1 hxpm hymm
    have hfMp : Bmem48 (evalEllFInt48 ctx.sb ctx.tblR0 (qToB48 umm) (qToB48 vpm) xmm ypm thMp nEx)
        (ellF sp (qToReal umm) (qToReal vpm)) := by
      rw [htblR0]; exact Bmem48_evalEllFInt48 hc.hsp hc.hsb nR0 nEx hth0
        (Bmem48_qToB48 _) (Bmem48_qToB48 _) pumm0 pumm1 pvpm0 pvpm1 hxmm hypm
    have hfPp : Bmem48 (evalEllFInt48 ctx.sb ctx.tblR0 (qToB48 upm) (qToB48 vpm) xpm ypm thPp nEx)
        (ellF sp (qToReal upm) (qToReal vpm)) := by
      rw [htblR0]; exact Bmem48_evalEllFInt48 hc.hsp hc.hsb nR0 nEx hth0
        (Bmem48_qToB48 _) (Bmem48_qToB48 _) pupm0 pupm1 pvpm0 pvpm1 hxpm hypm
    have hfMm : Bmem48 (evalEllFInt48 ctx.sb ctx.tblR0 (qToB48 umm) (qToB48 vmm) xmm ymm thMm nEx)
        (ellF sp (qToReal umm) (qToReal vmm)) := by
      rw [htblR0]; exact Bmem48_evalEllFInt48 hc.hsp hc.hsb nR0 nEx hth0
        (Bmem48_qToB48 _) (Bmem48_qToB48 _) pumm0 pumm1 pvmm0 pvmm1 hxmm hymm
    have hf0 : Bmem48 (evalEllFInt48 ctx.sb ctx.tblR0 (qToB48 am) (qToB48 bm) xam ybm th0 nEx)
        (ellF sp (qToReal am) (qToReal bm)) := by
      rw [htblR0]; exact Bmem48_evalEllFInt48 hc.hsp hc.hsb nR0 nEx hth0
        (Bmem48_qToB48 _) (Bmem48_qToB48 _) pam0 pam1 pbm0 pbm1 hxam hybm
    have hm0_1 : Bmem48 (qToB48 (qSub (qAdd upm vpm) (1, 1))) (qToReal upm + qToReal vpm - 1) := by
      have := qSub_toReal (qAdd_den_pos (qMid_den_pos dupl duph) (qMid_den_pos dvpl dvph)) (by omega : 0 < ((1, 1) : QPair).2)
      rw [qAdd_toReal (qMid_den_pos dupl duph) (qMid_den_pos dvpl dvph), show qToReal (1, 1) = 1 by unfold qToReal; norm_num] at this
      rw [← this]; exact Bmem48_qToB48 _
    have hm0_2 : Bmem48 (qToB48 (qSub (qAdd upm vmm) (1, 1))) (qToReal upm + qToReal vmm - 1) := by
      have := qSub_toReal (qAdd_den_pos (qMid_den_pos dupl duph) (qMid_den_pos dvml dvmh)) (by omega : 0 < ((1, 1) : QPair).2)
      rw [qAdd_toReal (qMid_den_pos dupl duph) (qMid_den_pos dvml dvmh), show qToReal (1, 1) = 1 by unfold qToReal; norm_num] at this
      rw [← this]; exact Bmem48_qToB48 _
    have hm0_3 : Bmem48 (qToB48 (qSub (qAdd umm vpm) (1, 1))) (qToReal umm + qToReal vpm - 1) := by
      have := qSub_toReal (qAdd_den_pos (qMid_den_pos duml dumh) (qMid_den_pos dvpl dvph)) (by omega : 0 < ((1, 1) : QPair).2)
      rw [qAdd_toReal (qMid_den_pos duml dumh) (qMid_den_pos dvpl dvph), show qToReal (1, 1) = 1 by unfold qToReal; norm_num] at this
      rw [← this]; exact Bmem48_qToB48 _
    have hm0ValB := Bmem48_add (Bmem48_add (Bmem48_mul hwPpB hm0_1) (Bmem48_mul hwPmB hm0_2)) (Bmem48_mul hwMpB hm0_3)
    have hL0B := Bmem48_mul hc.hsb.c (Bmem48_sub (Bmem48_add (Bmem48_mul hc.hwOpp (Bmem48_add hfPm hfMp))
      (Bmem48_mul hc.hwSam (Bmem48_add hfPp hfMm))) hf0)
    have hpos := B48.pos_sound hchk (Bmem48_add (Bmem48_add hL0B hm0ValB) hlbB)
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

/-! ## 3. Rule 4b (`checkLeafT2Aff48_sound`): Integral Taylor-2 & 4D Affine Cubic Cancellation -/

/-- Exact integral Taylor-2 remainder on `[0, 1]`:
`φ 1 = φ 0 + φ' 0 + ∫ t in 0..1, (1 - t) * φ'' t`. -/
theorem taylor2_integral_Icc {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t)
    (hcont : ContinuousOn φ'' (Icc 0 1)) :
    φ 1 = φ 0 + φ' 0 + ∫ t in (0 : ℝ)..1, (1 - t) * φ'' t := by
  let F : ℝ → ℝ := fun t => φ t + (1 - t) * φ' t
  have hF_d : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F ((1 - t) * φ'' t) t := fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    have h1 : HasDerivAt (fun s => 1 - s) (-1) t := by simpa using (hasDerivAt_id t).const_sub 1
    exact ((hφ t ht).add (h1.mul (hφ' t ht))).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun t => (1 - t) * φ'' t) MeasureTheory.volume 0 1 :=
    ((continuousOn_const.sub continuousOn_id).mul hcont).intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_d hint
  have hF1 : F 1 = φ 1 := by dsimp [F]; ring
  have hF0 : F 0 = φ 0 + φ' 0 := by dsimp [F]; ring
  linarith

/-- Continuity of the three 2nd-order Hessian entries `cFaa, cFab, cFbb` composed with `u, v`. -/
private lemma continuousAt_cFhess_comp {sp : EllSpec} (hsp : EllSpecValid sp)
    {u v : ℝ → ℝ} {t : ℝ} (hu : ContinuousAt u t) (hv : ContinuousAt v t)
    (hu0 : u t ∈ Ioo (0 : ℝ) 1) (hv0 : v t ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (fun τ => sp.c_ell * ((gaussPdf2 (-ellRho sp (gaussInv (u τ)) (gaussInv (v τ)))
        (gaussInv (u τ)) (gaussInv (v τ)) / gaussPdf (gaussInv (u τ)) ^ 2) *
        ellAtilde sp (gaussInv (u τ)) (gaussInv (v τ)))) t ∧
    ContinuousAt (fun τ => sp.c_ell * ((gaussPdf2 (-ellRho sp (gaussInv (u τ)) (gaussInv (v τ)))
        (gaussInv (u τ)) (gaussInv (v τ)) / (gaussPdf (gaussInv (u τ)) * gaussPdf (gaussInv (v τ)))) *
        ellCtilde sp (gaussInv (u τ)) (gaussInv (v τ)))) t ∧
    ContinuousAt (fun τ => sp.c_ell * ((gaussPdf2 (-ellRho sp (gaussInv (u τ)) (gaussInv (v τ)))
        (gaussInv (u τ)) (gaussInv (v τ)) / gaussPdf (gaussInv (v τ)) ^ 2) *
        ellBtilde sp (gaussInv (u τ)) (gaussInv (v τ)))) t := by
  have hx : ContinuousAt (fun τ => gaussInv (u τ)) t := (hasDerivAt_gaussInv hu0.1 hu0.2).continuousAt.comp hu
  have hy : ContinuousAt (fun τ => gaussInv (v τ)) t := (hasDerivAt_gaussInv hv0.1 hv0.2).continuousAt.comp hv
  have hR_pos : 0 < ellR sp (gaussInv (u t)) (gaussInv (v t)) := ellR_pos hsp.d_pos hsp.au_pos.le hsp.av_pos.le _ _
  have hρ_lt : |ellRho sp (gaussInv (u t)) (gaussInv (v t))| < 1 := hsp.abs_ellRho_lt_one _ _
  have hs2_pos : 0 < 1 - ellRho sp (gaussInv (u t)) (gaussInv (v t)) ^ 2 := one_sub_sq_pos hρ_lt
  have hpx_pos : 0 < gaussPdf (gaussInv (u t)) := gaussPdf_pos _
  have hpy_pos : 0 < gaussPdf (gaussInv (v t)) := gaussPdf_pos _
  have hR : ContinuousAt (fun τ => ellR sp (gaussInv (u τ)) (gaussInv (v τ))) t := by
    unfold ellR; fun_prop
  have hdex : ContinuousAt (fun τ => ellDex sp (gaussInv (u τ)) (gaussInv (v τ))) t := by
    unfold ellDex ellDelta ellS
    exact continuousAt_const.mul (Real.continuous_exp.continuousAt.comp (hR.sub continuousAt_const).neg)
  have hρ : ContinuousAt (fun τ => ellRho sp (gaussInv (u τ)) (gaussInv (v τ))) t := by
    unfold ellRho
    exact continuousAt_const.add (continuousAt_const.mul (Real.continuous_exp.continuousAt.comp (hR.sub continuousAt_const).neg))
  have hsx : ContinuousAt (fun τ => ellSx sp (gaussInv (u τ)) (gaussInv (v τ))) t := by
    unfold ellSx; exact (ContinuousAt.add (continuousAt_const.mul (hx.add hy)) (continuousAt_const.mul (hx.sub hy))).div hR hR_pos.ne'
  have hsy : ContinuousAt (fun τ => ellSy sp (gaussInv (u τ)) (gaussInv (v τ))) t := by
    unfold ellSy; exact (ContinuousAt.sub (continuousAt_const.mul (hx.add hy)) (continuousAt_const.mul (hx.sub hy))).div hR hR_pos.ne'
  have hsxx : ContinuousAt (fun τ => ellSxx sp (gaussInv (u τ)) (gaussInv (v τ))) t := by
    unfold ellSxx; exact ((continuousAt_const.mul (hy.pow 2)).add continuousAt_const).div (hR.pow 3) (pow_pos hR_pos 3).ne'
  have hsyy : ContinuousAt (fun τ => ellSyy sp (gaussInv (u τ)) (gaussInv (v τ))) t := by
    unfold ellSyy; exact ((continuousAt_const.mul (hx.pow 2)).add continuousAt_const).div (hR.pow 3) (pow_pos hR_pos 3).ne'
  have hsxy : ContinuousAt (fun τ => ellSxy sp (gaussInv (u τ)) (gaussInv (v τ))) t := by
    unfold ellSxy; exact (((continuousAt_const.mul hx).mul hy).add continuousAt_const).div (hR.pow 3) (pow_pos hR_pos 3).ne'
  have hs2 : ContinuousAt (fun τ => 1 - ellRho sp (gaussInv (u τ)) (gaussInv (v τ)) ^ 2) t :=
    continuousAt_const.sub (hρ.pow 2)
  have hxp : ContinuousAt (fun τ => ellXp sp (gaussInv (u τ)) (gaussInv (v τ))) t := by
    unfold ellXp; exact (hx.add (hρ.mul hy)).div hs2 hs2_pos.ne'
  have hyp : ContinuousAt (fun τ => ellYp sp (gaussInv (u τ)) (gaussInv (v τ))) t := by
    unfold ellYp; exact (hy.add (hρ.mul hx)).div hs2 hs2_pos.ne'
  have hK : ContinuousAt (fun τ => ellK sp (gaussInv (u τ)) (gaussInv (v τ))) t := by
    unfold ellK
    exact (((hρ.mul hs2).sub (hρ.mul ((hx.pow 2).add (hy.pow 2)))).sub (((continuousAt_const.add (hρ.pow 2)).mul hx).mul hy)).div
      (hs2.pow 2) (pow_pos hs2_pos 2).ne'
  have hAt : ContinuousAt (fun τ => ellAtilde sp (gaussInv (u τ)) (gaussInv (v τ))) t := by
    unfold ellAtilde
    exact continuousAt_const.add (hdex.mul ((((continuousAt_const.sub (((continuousAt_const.mul hxp).sub hx).mul hsx)).sub
      ((hsx.pow 2).sub hsxx)).sub ((hK.mul hdex).mul (hsx.pow 2)))))
  have hBt : ContinuousAt (fun τ => ellBtilde sp (gaussInv (u τ)) (gaussInv (v τ))) t := by
    unfold ellBtilde
    exact continuousAt_const.add (hdex.mul ((((continuousAt_const.sub (((continuousAt_const.mul hyp).sub hy).mul hsy)).sub
      ((hsy.pow 2).sub hsyy)).sub ((hK.mul hdex).mul (hsy.pow 2)))))
  have hCt : ContinuousAt (fun τ => ellCtilde sp (gaussInv (u τ)) (gaussInv (v τ))) t := by
    unfold ellCtilde
    exact continuousAt_const.add (hdex.mul (((((hxp.neg.mul hsy).sub (hyp.mul hsx)).sub
      ((hsx.mul hsy).sub hsxy)).sub (((hK.mul hdex).mul hsx).mul hsy))))
  have hpx : ContinuousAt (fun τ => gaussPdf (gaussInv (u τ))) t := by
    unfold gaussPdf; exact continuousAt_const.mul (Real.continuous_exp.continuousAt.comp (((hx.pow 2).neg).div_const 2))
  have hpy : ContinuousAt (fun τ => gaussPdf (gaussInv (v τ))) t := by
    unfold gaussPdf; exact continuousAt_const.mul (Real.continuous_exp.continuousAt.comp (((hy.pow 2).neg).div_const 2))
  have hg2 : ContinuousAt (fun τ => gaussPdf2 (-ellRho sp (gaussInv (u τ)) (gaussInv (v τ)))
      (gaussInv (u τ)) (gaussInv (v τ))) t := by
    unfold gaussPdf2
    have hnum : ContinuousAt (fun τ => -(gaussInv (u τ) ^ 2 - 2 * -ellRho sp (gaussInv (u τ)) (gaussInv (v τ)) *
        gaussInv (u τ) * gaussInv (v τ) + gaussInv (v τ) ^ 2) /
        (2 * (1 - (-ellRho sp (gaussInv (u τ)) (gaussInv (v τ))) ^ 2))) t := by
      have hsq : ContinuousAt (fun τ => 2 * (1 - (-ellRho sp (gaussInv (u τ)) (gaussInv (v τ))) ^ 2)) t :=
        continuousAt_const.mul (continuousAt_const.sub (hρ.neg.pow 2))
      have hsq_ne : 2 * (1 - (-ellRho sp (gaussInv (u t)) (gaussInv (v t))) ^ 2) ≠ 0 := by
        rw [neg_sq]; linarith
      exact ((((hx.pow 2).sub (((continuousAt_const.mul hρ.neg).mul hx).mul hy)).add (hy.pow 2)).neg).div hsq hsq_ne
    have hden : ContinuousAt (fun τ => 2 * Real.pi * Real.sqrt (1 - (-ellRho sp (gaussInv (u τ)) (gaussInv (v τ))) ^ 2)) t :=
      continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (hρ.neg.pow 2)))
    have hden_ne : 2 * Real.pi * Real.sqrt (1 - (-ellRho sp (gaussInv (u t)) (gaussInv (v t))) ^ 2) ≠ 0 := by
      rw [neg_sq]; exact (mul_pos (mul_pos two_pos Real.pi_pos) (Real.sqrt_pos.mpr hs2_pos)).ne'
    exact (continuousAt_const.div hden hden_ne).mul (Real.continuous_exp.continuousAt.comp hnum)
  exact ⟨continuousAt_const.mul ((hg2.div (hpx.pow 2) (pow_pos hpx_pos 2).ne').mul hAt),
    continuousAt_const.mul ((hg2.div (hpx.mul hpy) (mul_pos hpx_pos hpy_pos).ne').mul hCt),
    continuousAt_const.mul ((hg2.div (hpy.pow 2) (pow_pos hpy_pos 2).ne').mul hBt)⟩

/-- 1D quantile Taylor-2 error bound: for any `t ∈ [0, 1]`,
`|Φ⁻¹(u0 + t * du) - (Φ⁻¹(u0) + t * (du / φ(Φ⁻¹(u0))))| ≤ exB.ubOf`. -/
private lemma gaussInv_taylor2_bound {ul uh u0 du r : ℝ} (hul0 : 0 < ul) (huh1 : uh < 1)
    (hu0_lo : ul ≤ u0) (hu0_hi : u0 ≤ uh) (hu1_lo : ul ≤ u0 + du) (hu1_hi : u0 + du ≤ uh)
    (hr0 : 0 ≤ r) (hdu : |du| ≤ r)
    {xBox rB : B48} (hrB : Bmem48 rB r)
    (hxBox : ∀ w ∈ Icc ul uh, Bmem48 xBox (gaussInv w))
    (hok : (B48.scalePow2 (B48.div (B48.mul xBox.absMax (B48.sq rB))
      (B48.sq (B48.gaussPdf xBox))) (-1)).upperBall.ok = true)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |gaussInv (u0 + t * du) - (gaussInv u0 + t * (du / gaussPdf (gaussInv u0)))| ≤
      (B48.scalePow2 (B48.div (B48.mul xBox.absMax (B48.sq rB))
        (B48.sq (B48.gaussPdf xBox))) (-1)).upperBall.ubOf := by
  set exRaw := B48.scalePow2 (B48.div (B48.mul xBox.absMax (B48.sq rB)) (B48.sq (B48.gaussPdf xBox))) (-1)
  have hexRaw_ok : exRaw.ok = true := by rwa [B48_upperBall_ok] at hok
  have hxBox_ok : xBox.ok = true := by
    have h := hexRaw_ok; dsimp only [exRaw] at h
    rw [B48_scalePow2_ok] at h
    have h1 := (B48_div_ok h).1
    rw [B48_mul_ok, Bool.and_eq_true, B48_absMax_ok] at h1
    exact h1.1
  let w : ℝ → ℝ := fun τ => u0 + τ * (t * du)
  have hw_mem : ∀ τ ∈ Icc (0 : ℝ) 1, w τ ∈ Icc ul uh := fun τ hτ => by
    have hτt0 : 0 ≤ τ * t := mul_nonneg hτ.1 ht.1
    have hτt1 : τ * t ≤ 1 := by nlinarith only [hτ.1, hτ.2, ht.1, ht.2]
    have heq : w τ = (1 - τ * t) * u0 + (τ * t) * (u0 + du) := by dsimp [w]; ring
    rw [heq]; constructor <;> nlinarith only [hτt0, hτt1, hu0_lo, hu0_hi, hu1_lo, hu1_hi]
  have hw_d : ∀ τ, HasDerivAt w (t * du) τ := fun τ => by
    simpa [w, one_mul] using ((hasDerivAt_id τ).mul_const (t * du)).const_add u0
  let ψ : ℝ → ℝ := fun τ => gaussInv (w τ)
  let ψ' : ℝ → ℝ := fun τ => (t * du) / gaussPdf (gaussInv (w τ))
  let ψ'' : ℝ → ℝ := fun τ => (t * du) ^ 2 * gaussInv (w τ) / gaussPdf (gaussInv (w τ)) ^ 2
  have hψ_d : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' τ) τ := fun τ hτ => by
    have hm := hw_mem τ hτ
    exact ((hasDerivAt_gaussInv (lt_of_lt_of_le hul0 hm.1) (lt_of_le_of_lt hm.2 huh1)).comp τ (hw_d τ)).congr_deriv
      (by dsimp [ψ']; ring)
  have hψ'_d : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt ψ' (ψ'' τ) τ := fun τ hτ => by
    have hp := gaussPdf_pos (gaussInv (w τ))
    have hcomp : HasDerivAt (fun s => gaussPdf (gaussInv (w s))) (-gaussInv (w τ) * (t * du)) τ := by
      have h1 := (hasDerivAt_gaussPdf (gaussInv (w τ))).comp τ (hψ_d τ hτ)
      exact h1.congr_deriv (by dsimp [ψ']; field_simp [hp.ne'])
    exact ((hasDerivAt_const τ (t * du)).div hcomp hp.ne').congr_deriv (by dsimp [ψ'']; ring)
  obtain ⟨ξ, hξ, htay⟩ := taylor2_Icc hψ_d hψ'_d
  have hξI : ξ ∈ Icc (0 : ℝ) 1 := ⟨hξ.1.le, hξ.2.le⟩
  have hdiff : gaussInv (u0 + t * du) - (gaussInv u0 + t * (du / gaussPdf (gaussInv u0))) =
      (1 / 2) * ((t * du) ^ 2 * gaussInv (w ξ) / gaussPdf (gaussInv (w ξ)) ^ 2) := by
    have h1 : ψ 1 = gaussInv (u0 + t * du) := by dsimp [ψ, w]; rw [one_mul]
    have h0 : ψ 0 = gaussInv u0 := by dsimp [ψ, w]; rw [zero_mul, add_zero]
    have h0' : ψ' 0 = t * (du / gaussPdf (gaussInv u0)) := by dsimp [ψ', w]; rw [zero_mul, add_zero]; ring
    rw [h1, h0, h0'] at htay; dsimp [ψ''] at htay; linarith
  rw [hdiff]
  have hp_pos : 0 < gaussPdf (gaussInv (w ξ)) ^ 2 := sq_pos_of_pos (gaussPdf_pos _)
  have hxξ_mem : Bmem48 xBox (gaussInv (w ξ)) := hxBox (w ξ) (hw_mem ξ hξI)
  have hxξ_abs : |gaussInv (w ξ)| ≤ xBox.absMax.mid := B48_abs_le_absMax_mid hxξ_mem hxBox_ok
  have htd_sq : (t * du) ^ 2 ≤ r ^ 2 := by
    have h1 : |t * du| ≤ r := by
      rw [abs_mul, abs_of_nonneg ht.1]; nlinarith only [ht.1, ht.2, hdu, abs_nonneg du]
    nlinarith only [h1, hr0, sq_abs (t * du), abs_nonneg (t * du)]
  have h1 : |(1 / 2) * ((t * du) ^ 2 * gaussInv (w ξ) / gaussPdf (gaussInv (w ξ)) ^ 2)| ≤
      (xBox.absMax.mid * r ^ 2 / gaussPdf (gaussInv (w ξ)) ^ 2) * (2 : ℝ) ^ (-1 : ℤ) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_div, abs_mul,
      abs_of_nonneg (sq_nonneg (t * du)), abs_of_pos hp_pos]
    rw [show (xBox.absMax.mid * r ^ 2 / gaussPdf (gaussInv (w ξ)) ^ 2) * (2 : ℝ) ^ (-1 : ℤ) =
        (1 / 2) * (r ^ 2 * xBox.absMax.mid / gaussPdf (gaussInv (w ξ)) ^ 2) by norm_num; ring]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact div_le_div_of_nonneg_right
      (mul_le_mul htd_sq hxξ_abs (abs_nonneg _) (sq_nonneg r)) hp_pos.le
  have hexRaw_mem : Bmem48 exRaw ((xBox.absMax.mid * r ^ 2 / gaussPdf (gaussInv (w ξ)) ^ 2) * (2 : ℝ) ^ (-1 : ℤ)) :=
    Bmem48_scalePow2 (Bmem48_div (Bmem48_mul (Bmem48_absMax xBox) (Bmem48_sq hrB))
      (Bmem48_sq (Bmem48_gaussPdf hxξ_mem))) (-1)
  have h2 := B48_le_ubOf_of_Bmem48 hexRaw_mem hexRaw_ok
  rw [B48_ubOf_upperBall]; exact le_trans h1 h2

/-- Semantic invariant for a 4D linear form `a : Aff4_48` along `t ∈ [0, 1]` at fixed `s = (s0, s1, s2, s3)`. -/
def Aff4Mem (s0 s1 s2 s3 : ℝ) (a : Aff4_48) (f : ℝ → ℝ) : Prop :=
  a.c.ok = true → a.g0.ok = true → a.g1.ok = true → a.g2.ok = true → a.g3.ok = true → a.e.ok = true →
  ∃ c g0 g1 g2 g3 : ℝ,
    Bin48 a.c c ∧ Bin48 a.g0 g0 ∧ Bin48 a.g1 g1 ∧ Bin48 a.g2 g2 ∧ Bin48 a.g3 g3 ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      |f t - (c + t * (g0 * s0 + g1 * s1 + g2 * s2 + g3 * s3))| ≤ a.e.ubOf

private lemma Aff4_add_sound {s0 s1 s2 s3 : ℝ} {a b : Aff4_48} {f g : ℝ → ℝ}
    (ha : Aff4Mem s0 s1 s2 s3 a f) (hb : Aff4Mem s0 s1 s2 s3 b g) :
    Aff4Mem s0 s1 s2 s3 (Aff4_48.add a b) (fun t => f t + g t) := by
  intro hc hg0 hg1 hg2 hg3 he
  dsimp only [Aff4_48.add] at hc hg0 hg1 hg2 hg3 he ⊢
  rw [B48_add_ok, Bool.and_eq_true] at hc hg0 hg1 hg2 hg3
  rw [B48_upperBall_ok, B48_add_ok, Bool.and_eq_true] at he
  obtain ⟨ca, ga0, ga1, ga2, ga3, hca, hga0, hga1, hga2, hga3, hfa⟩ := ha hc.1 hg0.1 hg1.1 hg2.1 hg3.1 he.1
  obtain ⟨cb, gb0, gb1, gb2, gb3, hcb, hgb0, hgb1, hgb2, hgb3, hfb⟩ := hb hc.2 hg0.2 hg1.2 hg2.2 hg3.2 he.2
  refine ⟨ca + cb, ga0 + gb0, ga1 + gb1, ga2 + gb2, ga3 + gb3,
    Bmem48_add (fun _ => hca) (fun _ => hcb) (by rw [B48_add_ok]; simp [hc]),
    Bmem48_add (fun _ => hga0) (fun _ => hgb0) (by rw [B48_add_ok]; simp [hg0]),
    Bmem48_add (fun _ => hga1) (fun _ => hgb1) (by rw [B48_add_ok]; simp [hg1]),
    Bmem48_add (fun _ => hga2) (fun _ => hgb2) (by rw [B48_add_ok]; simp [hg2]),
    Bmem48_add (fun _ => hga3) (fun _ => hgb3) (by rw [B48_add_ok]; simp [hg3]), fun t ht => ?_⟩
  have htri : |(f t + g t) - ((ca + cb) + t * ((ga0 + gb0) * s0 + (ga1 + gb1) * s1 + (ga2 + gb2) * s2 + (ga3 + gb3) * s3))| ≤
      a.e.ubOf + b.e.ubOf := by
    rw [show (f t + g t) - ((ca + cb) + t * ((ga0 + gb0) * s0 + (ga1 + gb1) * s1 + (ga2 + gb2) * s2 + (ga3 + gb3) * s3)) =
        (f t - (ca + t * (ga0 * s0 + ga1 * s1 + ga2 * s2 + ga3 * s3))) +
        (g t - (cb + t * (gb0 * s0 + gb1 * s1 + gb2 * s2 + gb3 * s3))) by ring]
    exact le_trans (abs_add_le _ _) (add_le_add (hfa t ht) (hfb t ht))
  have hub := B48_le_ubOf_of_Bmem48 (Bmem48_add (Bmem48_self_ubOf a.e) (Bmem48_self_ubOf b.e))
    (by rw [B48_add_ok]; simp [he])
  rw [B48_ubOf_upperBall]; exact le_trans htri hub

private lemma Aff4_sub_sound {s0 s1 s2 s3 : ℝ} {a b : Aff4_48} {f g : ℝ → ℝ}
    (ha : Aff4Mem s0 s1 s2 s3 a f) (hb : Aff4Mem s0 s1 s2 s3 b g) :
    Aff4Mem s0 s1 s2 s3 (Aff4_48.sub a b) (fun t => f t - g t) := by
  intro hc hg0 hg1 hg2 hg3 he
  dsimp only [Aff4_48.sub] at hc hg0 hg1 hg2 hg3 he ⊢
  rw [B48_sub_ok, Bool.and_eq_true] at hc hg0 hg1 hg2 hg3
  rw [B48_upperBall_ok, B48_add_ok, Bool.and_eq_true] at he
  obtain ⟨ca, ga0, ga1, ga2, ga3, hca, hga0, hga1, hga2, hga3, hfa⟩ := ha hc.1 hg0.1 hg1.1 hg2.1 hg3.1 he.1
  obtain ⟨cb, gb0, gb1, gb2, gb3, hcb, hgb0, hgb1, hgb2, hgb3, hfb⟩ := hb hc.2 hg0.2 hg1.2 hg2.2 hg3.2 he.2
  refine ⟨ca - cb, ga0 - gb0, ga1 - gb1, ga2 - gb2, ga3 - gb3,
    Bmem48_sub (fun _ => hca) (fun _ => hcb) (by rw [B48_sub_ok]; simp [hc]),
    Bmem48_sub (fun _ => hga0) (fun _ => hgb0) (by rw [B48_sub_ok]; simp [hg0]),
    Bmem48_sub (fun _ => hga1) (fun _ => hgb1) (by rw [B48_sub_ok]; simp [hg1]),
    Bmem48_sub (fun _ => hga2) (fun _ => hgb2) (by rw [B48_sub_ok]; simp [hg2]),
    Bmem48_sub (fun _ => hga3) (fun _ => hgb3) (by rw [B48_sub_ok]; simp [hg3]), fun t ht => ?_⟩
  have htri : |(f t - g t) - ((ca - cb) + t * ((ga0 - gb0) * s0 + (ga1 - gb1) * s1 + (ga2 - gb2) * s2 + (ga3 - gb3) * s3))| ≤
      a.e.ubOf + b.e.ubOf := by
    rw [show (f t - g t) - ((ca - cb) + t * ((ga0 - gb0) * s0 + (ga1 - gb1) * s1 + (ga2 - gb2) * s2 + (ga3 - gb3) * s3)) =
        (f t - (ca + t * (ga0 * s0 + ga1 * s1 + ga2 * s2 + ga3 * s3))) +
        -(g t - (cb + t * (gb0 * s0 + gb1 * s1 + gb2 * s2 + gb3 * s3))) by ring]
    exact le_trans (abs_add_le _ _) (by rw [abs_neg]; exact add_le_add (hfa t ht) (hfb t ht))
  have hub := B48_le_ubOf_of_Bmem48 (Bmem48_add (Bmem48_self_ubOf a.e) (Bmem48_self_ubOf b.e))
    (by rw [B48_add_ok]; simp [he])
  rw [B48_ubOf_upperBall]; exact le_trans htri hub

private lemma Aff4_neg_sound {s0 s1 s2 s3 : ℝ} {a : Aff4_48} {f : ℝ → ℝ}
    (ha : Aff4Mem s0 s1 s2 s3 a f) :
    Aff4Mem s0 s1 s2 s3 (Aff4_48.neg a) (fun t => -f t) := by
  intro hc hg0 hg1 hg2 hg3 he
  dsimp only [Aff4_48.neg] at hc hg0 hg1 hg2 hg3 he ⊢
  rw [B48_neg_ok] at hc hg0 hg1 hg2 hg3
  obtain ⟨ca, ga0, ga1, ga2, ga3, hca, hga0, hga1, hga2, hga3, hfa⟩ := ha hc hg0 hg1 hg2 hg3 he
  refine ⟨-ca, -ga0, -ga1, -ga2, -ga3,
    Bmem48_neg (fun _ => hca) (by rw [B48_neg_ok]; exact hc),
    Bmem48_neg (fun _ => hga0) (by rw [B48_neg_ok]; exact hg0),
    Bmem48_neg (fun _ => hga1) (by rw [B48_neg_ok]; exact hg1),
    Bmem48_neg (fun _ => hga2) (by rw [B48_neg_ok]; exact hg2),
    Bmem48_neg (fun _ => hga3) (by rw [B48_neg_ok]; exact hg3), fun t ht => ?_⟩
  rw [show -f t - (-ca + t * (-ga0 * s0 + -ga1 * s1 + -ga2 * s2 + -ga3 * s3)) =
      -(f t - (ca + t * (ga0 * s0 + ga1 * s1 + ga2 * s2 + ga3 * s3))) by ring, abs_neg]
  exact hfa t ht

private lemma Aff4_scale_sound {s0 s1 s2 s3 kR : ℝ} {k : B48} {a : Aff4_48} {f : ℝ → ℝ}
    (hk : Bmem48 k kR) (ha : Aff4Mem s0 s1 s2 s3 a f) :
    Aff4Mem s0 s1 s2 s3 (Aff4_48.scale k a) (fun t => kR * f t) := by
  intro hc hg0 hg1 hg2 hg3 he
  dsimp only [Aff4_48.scale] at hc hg0 hg1 hg2 hg3 he ⊢
  rw [B48_mul_ok, Bool.and_eq_true] at hc hg0 hg1 hg2 hg3
  rw [B48_upperBall_ok, B48_mul_ok, Bool.and_eq_true, B48_absMax_ok] at he
  obtain ⟨ca, ga0, ga1, ga2, ga3, hca, hga0, hga1, hga2, hga3, hfa⟩ := ha hc.2 hg0.2 hg1.2 hg2.2 hg3.2 he.2
  refine ⟨kR * ca, kR * ga0, kR * ga1, kR * ga2, kR * ga3,
    Bmem48_mul hk (fun _ => hca) (by rw [B48_mul_ok]; simp [hc]),
    Bmem48_mul hk (fun _ => hga0) (by rw [B48_mul_ok]; simp [hg0]),
    Bmem48_mul hk (fun _ => hga1) (by rw [B48_mul_ok]; simp [hg1]),
    Bmem48_mul hk (fun _ => hga2) (by rw [B48_mul_ok]; simp [hg2]),
    Bmem48_mul hk (fun _ => hga3) (by rw [B48_mul_ok]; simp [hg3]), fun t ht => ?_⟩
  have h1 : |kR * f t - (kR * ca + t * ((kR * ga0) * s0 + (kR * ga1) * s1 + (kR * ga2) * s2 + (kR * ga3) * s3))| ≤
      k.absMax.mid * a.e.ubOf := by
    rw [show kR * f t - (kR * ca + t * ((kR * ga0) * s0 + (kR * ga1) * s1 + (kR * ga2) * s2 + (kR * ga3) * s3)) =
        kR * (f t - (ca + t * (ga0 * s0 + ga1 * s1 + ga2 * s2 + ga3 * s3))) by ring, abs_mul]
    exact mul_le_mul (B48_abs_le_absMax_mid hk he.1) (hfa t ht) (abs_nonneg _) (B48_absMax_mid_nonneg k)
  have hub := B48_le_ubOf_of_Bmem48 (Bmem48_mul (Bmem48_absMax k) (Bmem48_self_ubOf a.e))
    (by rw [B48_mul_ok, B48_absMax_ok]; simp [he])
  rw [B48_ubOf_upperBall]; exact le_trans h1 hub

/-- Soundness of lifting a 2D `B48.Aff2` form in `(x, y)` to a 4D `Aff4_48` form in `(s0, s1, s2, s3)`. -/
private lemma liftAff2ToAff4_sound {rx ry x0 y0 s0 s1 s2 s3 kx0R kx1R ky2R ky3R : ℝ}
    {a : B48.Aff2} {kx0 kx1 ky2 ky3 ex ey : B48}
    {f : ℝ → ℝ → ℝ} {xf yf : ℝ → ℝ}
    (ha : Aff2Mem rx ry x0 y0 a f)
    (hkx0 : Bmem48 kx0 kx0R) (hkx1 : Bmem48 kx1 kx1R)
    (hky2 : Bmem48 ky2 ky2R) (hky3 : Bmem48 ky3 ky3R)
    (hx_lin : ∀ t ∈ Icc (0 : ℝ) 1, |xf t - (x0 + t * (kx0R * s0 + kx1R * s1))| ≤ ex.ubOf)
    (hy_lin : ∀ t ∈ Icc (0 : ℝ) 1, |yf t - (y0 + t * (ky2R * s2 + ky3R * s3))| ≤ ey.ubOf)
    (hx_rad : ∀ t ∈ Icc (0 : ℝ) 1, |xf t - x0| ≤ rx)
    (hy_rad : ∀ t ∈ Icc (0 : ℝ) 1, |yf t - y0| ≤ ry) :
    Aff4Mem s0 s1 s2 s3 (liftAff2ToAff4 a kx0 kx1 ky2 ky3 ex ey) (fun t => f (xf t) (yf t)) := by
  intro hc hg0 hg1 hg2 hg3 he
  dsimp only [liftAff2ToAff4] at hc hg0 hg1 hg2 hg3 he ⊢
  rw [B48_mul_ok, Bool.and_eq_true] at hg0 hg1 hg2 hg3
  rw [B48_upperBall_ok, B48_add_ok, Bool.and_eq_true, B48_add_ok, Bool.and_eq_true,
    B48_mul_ok, Bool.and_eq_true, B48_mul_ok, Bool.and_eq_true, B48_absMax_ok, B48_absMax_ok] at he
  have ha_ok : a.ok = true := by unfold B48.Aff2.ok; simp [hc, hg0.1, hg2.1, he.1]
  obtain ⟨c, gx, gy, e, hcB, hgxB, hgyB, _, he_ub, haff⟩ := ha ha_ok
  refine ⟨c, gx * kx0R, gx * kx1R, gy * ky2R, gy * ky3R, hcB,
    Bmem48_mul (fun _ => hgxB) hkx0 (by rw [B48_mul_ok]; simp [hg0]),
    Bmem48_mul (fun _ => hgxB) hkx1 (by rw [B48_mul_ok]; simp [hg1]),
    Bmem48_mul (fun _ => hgyB) hky2 (by rw [B48_mul_ok]; simp [hg2]),
    Bmem48_mul (fun _ => hgyB) hky3 (by rw [B48_mul_ok]; simp [hg3]), fun t ht => ?_⟩
  have h1 := haff 1 ⟨zero_le_one, le_rfl⟩ (xf t - x0) (yf t - y0) (hx_rad t ht) (hy_rad t ht)
  rw [one_mul, one_mul, one_mul, add_sub_cancel, add_sub_cancel] at h1
  set δx := xf t - (x0 + t * (kx0R * s0 + kx1R * s1))
  set δy := yf t - (y0 + t * (ky2R * s2 + ky3R * s3))
  have hsplit : f (xf t) (yf t) - (c + t * ((gx * kx0R) * s0 + (gx * kx1R) * s1 + (gy * ky2R) * s2 + (gy * ky3R) * s3)) =
      (f (xf t) (yf t) - (c + (gx * (xf t - x0) + gy * (yf t - y0)))) + (gx * δx + gy * δy) := by
    dsimp [δx, δy]; ring
  have htri : |f (xf t) (yf t) - (c + t * ((gx * kx0R) * s0 + (gx * kx1R) * s1 + (gy * ky2R) * s2 + (gy * ky3R) * s3))| ≤
      a.e.ubOf + (a.gx.absMax.mid * ex.ubOf + a.gy.absMax.mid * ey.ubOf) := by
    rw [hsplit]
    have hgx_abs : |gx| ≤ a.gx.absMax.mid := B48_abs_le_absMax_mid (fun _ => hgxB) hg0.1
    have hgy_abs : |gy| ≤ a.gy.absMax.mid := B48_abs_le_absMax_mid (fun _ => hgyB) hg2.1
    have hdx_b : |gx * δx| ≤ a.gx.absMax.mid * ex.ubOf := by
      rw [abs_mul]; exact mul_le_mul hgx_abs (hx_lin t ht) (abs_nonneg _) (B48_absMax_mid_nonneg _)
    have hdy_b : |gy * δy| ≤ a.gy.absMax.mid * ey.ubOf := by
      rw [abs_mul]; exact mul_le_mul hgy_abs (hy_lin t ht) (abs_nonneg _) (B48_absMax_mid_nonneg _)
    exact le_trans (abs_add_le _ _) (add_le_add (le_trans h1 he_ub) (le_trans (abs_add_le _ _) (add_le_add hdx_b hdy_b)))
  have hub := B48_le_ubOf_of_Bmem48
    (Bmem48_add (Bmem48_self_ubOf a.e)
      (Bmem48_add (Bmem48_mul (Bmem48_absMax a.gx) (Bmem48_self_ubOf ex))
        (Bmem48_mul (Bmem48_absMax a.gy) (Bmem48_self_ubOf ey))))
    (by simp only [B48_add_ok, B48_mul_ok, B48_absMax_ok, Bool.and_eq_true]; exact ⟨he.1, ⟨⟨he.2.1.1, he.2.1.2⟩, ⟨he.2.2.1, he.2.2.2⟩⟩⟩)
  rw [B48_ubOf_upperBall]; exact le_trans htri hub

/-- Helper: extract all 10 `m_ij.{c,e}.ok = true` from `(sym4Aff4ErrL1 M).ok = true`. -/
private lemma sym4Aff4ErrL1_ok {M : Sym4Aff4_48} (h : (sym4Aff4ErrL1 M).ok = true) :
    (M.m00.c.ok = true ∧ M.m00.e.ok = true) ∧ (M.m10.c.ok = true ∧ M.m10.e.ok = true) ∧
    (M.m11.c.ok = true ∧ M.m11.e.ok = true) ∧ (M.m20.c.ok = true ∧ M.m20.e.ok = true) ∧
    (M.m21.c.ok = true ∧ M.m21.e.ok = true) ∧ (M.m22.c.ok = true ∧ M.m22.e.ok = true) ∧
    (M.m30.c.ok = true ∧ M.m30.e.ok = true) ∧ (M.m31.c.ok = true ∧ M.m31.e.ok = true) ∧
    (M.m32.c.ok = true ∧ M.m32.e.ok = true) ∧ (M.m33.c.ok = true ∧ M.m33.e.ok = true) := by
  unfold sym4Aff4ErrL1 at h; dsimp only at h
  simp only [B48_add_ok, B48_scalePow2_ok, B48_radBall_ok, Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.2.1.1, h.1.1.2, h.2.1.2, h.2.2.1.1, h.1.2.1,
    h.2.2.1.2, h.2.2.2.1, h.2.2.2.2, h.1.2.2⟩

/-- Helper: extract all 40 `m_ij.{g0,g1,g2,g3}.ok = true` from `(sym4Aff4CubicL1 M).ok = true`. -/
private lemma sym4Aff4CubicL1_ok {M : Sym4Aff4_48} (h : (sym4Aff4CubicL1 M).ok = true) :
    (M.m00.g0.ok = true ∧ M.m00.g1.ok = true ∧ M.m00.g2.ok = true ∧ M.m00.g3.ok = true) ∧
    (M.m10.g0.ok = true ∧ M.m10.g1.ok = true ∧ M.m10.g2.ok = true ∧ M.m10.g3.ok = true) ∧
    (M.m11.g0.ok = true ∧ M.m11.g1.ok = true ∧ M.m11.g2.ok = true ∧ M.m11.g3.ok = true) ∧
    (M.m20.g0.ok = true ∧ M.m20.g1.ok = true ∧ M.m20.g2.ok = true ∧ M.m20.g3.ok = true) ∧
    (M.m21.g0.ok = true ∧ M.m21.g1.ok = true ∧ M.m21.g2.ok = true ∧ M.m21.g3.ok = true) ∧
    (M.m22.g0.ok = true ∧ M.m22.g1.ok = true ∧ M.m22.g2.ok = true ∧ M.m22.g3.ok = true) ∧
    (M.m30.g0.ok = true ∧ M.m30.g1.ok = true ∧ M.m30.g2.ok = true ∧ M.m30.g3.ok = true) ∧
    (M.m31.g0.ok = true ∧ M.m31.g1.ok = true ∧ M.m31.g2.ok = true ∧ M.m31.g3.ok = true) ∧
    (M.m32.g0.ok = true ∧ M.m32.g1.ok = true ∧ M.m32.g2.ok = true ∧ M.m32.g3.ok = true) ∧
    (M.m33.g0.ok = true ∧ M.m33.g1.ok = true ∧ M.m33.g2.ok = true ∧ M.m33.g3.ok = true) := by
  unfold sym4Aff4CubicL1 at h; dsimp only at h
  simp only [B48_add_ok, B48_scalePow2_ok, B48_absMax_ok, Bool.and_eq_true] at h
  exact
    ⟨⟨h.1.1.1.1, h.2.1.1.1.1.1, h.2.1.1.1.2.1, h.2.1.1.2.1⟩,
     ⟨h.2.1.1.1.1.2, h.2.1.2.1.1.2, h.1.2.1.1.1.1, h.1.2.1.2.1.1⟩,
     ⟨h.2.1.2.1.1.1, h.1.1.1.2, h.2.1.2.1.2.1, h.2.1.2.2.1⟩,
     ⟨h.2.1.1.1.2.2, h.1.2.1.1.1.2, h.2.2.1.1.1.2, h.1.2.2.1.1.1⟩,
     ⟨h.1.2.1.1.2, h.2.1.2.1.2.2, h.2.2.1.1.2.2, h.1.2.2.2.1.1⟩,
     ⟨h.2.2.1.1.1.1, h.2.2.1.1.2.1, h.1.1.2.1, h.2.2.1.2.1⟩,
     ⟨h.2.1.1.2.2, h.1.2.1.2.1.2, h.1.2.2.1.1.2, h.2.2.2.1.1.2⟩,
     ⟨h.1.2.1.2.2, h.2.1.2.2.2, h.1.2.2.2.1.2, h.2.2.2.1.2.2⟩,
     ⟨h.1.2.2.1.2, h.1.2.2.2.2, h.2.2.1.2.2, h.2.2.2.2.2⟩,
     ⟨h.2.2.2.1.1.1, h.2.2.2.1.2.1, h.2.2.2.2.1, h.1.1.2.2⟩⟩

/-- **Exact 4D Integral Cubic-Cancellation Lower Bound**:
given 10 `Aff4Mem` enclosures for `S_ij(t)`, produces `errR ∈ sym4Aff4ErrL1 M` and
`cubicR ∈ sym4Aff4CubicL1 M` such that
`∫ t in 0..1, (1 - t) * quad4 (S_ij t) s ≥ (1/2) * quad4 (mid M_ij.c) s - ((1/2) errR + (1/6) cubicR)`. -/
private lemma sym4Aff4_integral_bound {M : Sym4Aff4_48} {s0 s1 s2 s3 : ℝ}
    (hs0 : |s0| ≤ 1) (hs1 : |s1| ≤ 1) (hs2 : |s2| ≤ 1) (hs3 : |s3| ≤ 1)
    {S00 S10 S11 S20 S21 S22 S30 S31 S32 S33 : ℝ → ℝ}
    (h00 : Aff4Mem s0 s1 s2 s3 M.m00 S00) (h10 : Aff4Mem s0 s1 s2 s3 M.m10 S10)
    (h11 : Aff4Mem s0 s1 s2 s3 M.m11 S11) (h20 : Aff4Mem s0 s1 s2 s3 M.m20 S20)
    (h21 : Aff4Mem s0 s1 s2 s3 M.m21 S21) (h22 : Aff4Mem s0 s1 s2 s3 M.m22 S22)
    (h30 : Aff4Mem s0 s1 s2 s3 M.m30 S30) (h31 : Aff4Mem s0 s1 s2 s3 M.m31 S31)
    (h32 : Aff4Mem s0 s1 s2 s3 M.m32 S32) (h33 : Aff4Mem s0 s1 s2 s3 M.m33 S33)
    (hcont : ContinuousOn (fun t => quad4 (S00 t) (S10 t) (S11 t) (S20 t) (S21 t) (S22 t)
      (S30 t) (S31 t) (S32 t) (S33 t) s0 s1 s2 s3) (Icc 0 1))
    (hok_err : (sym4Aff4ErrL1 M).ok = true) (hok_cub : (sym4Aff4CubicL1 M).ok = true) :
    ∃ errR cubicR : ℝ,
      Bmem48 (sym4Aff4ErrL1 M) errR ∧ Bmem48 (sym4Aff4CubicL1 M) cubicR ∧
      (1 / 2) * quad4 M.m00.c.mid M.m10.c.mid M.m11.c.mid M.m20.c.mid M.m21.c.mid M.m22.c.mid
        M.m30.c.mid M.m31.c.mid M.m32.c.mid M.m33.c.mid s0 s1 s2 s3 -
        ((1 / 2) * errR + (1 / 6) * cubicR) ≤
      ∫ t in (0 : ℝ)..1, (1 - t) * quad4 (S00 t) (S10 t) (S11 t) (S20 t) (S21 t) (S22 t)
        (S30 t) (S31 t) (S32 t) (S33 t) s0 s1 s2 s3 := by
  obtain ⟨e00, e10, e11, e20, e21, e22, e30, e31, e32, e33⟩ := sym4Aff4ErrL1_ok hok_err
  obtain ⟨k00, k10, k11, k20, k21, k22, k30, k31, k32, k33⟩ := sym4Aff4CubicL1_ok hok_cub
  obtain ⟨c00, g00_0, g00_1, g00_2, g00_3, bc00, bg00_0, bg00_1, bg00_2, bg00_3, hf00⟩ := h00 e00.1 k00.1 k00.2.1 k00.2.2.1 k00.2.2.2 e00.2
  obtain ⟨c10, g10_0, g10_1, g10_2, g10_3, bc10, bg10_0, bg10_1, bg10_2, bg10_3, hf10⟩ := h10 e10.1 k10.1 k10.2.1 k10.2.2.1 k10.2.2.2 e10.2
  obtain ⟨c11, g11_0, g11_1, g11_2, g11_3, bc11, bg11_0, bg11_1, bg11_2, bg11_3, hf11⟩ := h11 e11.1 k11.1 k11.2.1 k11.2.2.1 k11.2.2.2 e11.2
  obtain ⟨c20, g20_0, g20_1, g20_2, g20_3, bc20, bg20_0, bg20_1, bg20_2, bg20_3, hf20⟩ := h20 e20.1 k20.1 k20.2.1 k20.2.2.1 k20.2.2.2 e20.2
  obtain ⟨c21, g21_0, g21_1, g21_2, g21_3, bc21, bg21_0, bg21_1, bg21_2, bg21_3, hf21⟩ := h21 e21.1 k21.1 k21.2.1 k21.2.2.1 k21.2.2.2 e21.2
  obtain ⟨c22, g22_0, g22_1, g22_2, g22_3, bc22, bg22_0, bg22_1, bg22_2, bg22_3, hf22⟩ := h22 e22.1 k22.1 k22.2.1 k22.2.2.1 k22.2.2.2 e22.2
  obtain ⟨c30, g30_0, g30_1, g30_2, g30_3, bc30, bg30_0, bg30_1, bg30_2, bg30_3, hf30⟩ := h30 e30.1 k30.1 k30.2.1 k30.2.2.1 k30.2.2.2 e30.2
  obtain ⟨c31, g31_0, g31_1, g31_2, g31_3, bc31, bg31_0, bg31_1, bg31_2, bg31_3, hf31⟩ := h31 e31.1 k31.1 k31.2.1 k31.2.2.1 k31.2.2.2 e31.2
  obtain ⟨c32, g32_0, g32_1, g32_2, g32_3, bc32, bg32_0, bg32_1, bg32_2, bg32_3, hf32⟩ := h32 e32.1 k32.1 k32.2.1 k32.2.2.1 k32.2.2.2 e32.2
  obtain ⟨c33, g33_0, g33_1, g33_2, g33_3, bc33, bg33_0, bg33_1, bg33_2, bg33_3, hf33⟩ := h33 e33.1 k33.1 k33.2.1 k33.2.2.1 k33.2.2.2 e33.2
  -- Residual error sum `errR`:
  set er := fun a : Aff4_48 => a.c.rad + a.e.ubOf
  set eDiagR := (er M.m00 + er M.m11) + (er M.m22 + er M.m33)
  set eOffR := (er M.m10 + er M.m20) + ((er M.m21 + er M.m30) + (er M.m31 + er M.m32))
  set errR := eDiagR + 2 * eOffR
  have herr1B : ∀ a : Aff4_48, Bmem48 (B48.add a.c.radBall a.e) (er a) := fun a =>
    Bmem48_add (Bmem48_radBall a.c) (Bmem48_self_ubOf a.e)
  have herrB : Bmem48 (sym4Aff4ErrL1 M) errR := by
    unfold sym4Aff4ErrL1; dsimp only
    have hd := Bmem48_add (Bmem48_add (herr1B M.m00) (herr1B M.m11)) (Bmem48_add (herr1B M.m22) (herr1B M.m33))
    have ho := Bmem48_add (Bmem48_add (herr1B M.m10) (herr1B M.m20))
      (Bmem48_add (Bmem48_add (herr1B M.m21) (herr1B M.m30)) (Bmem48_add (herr1B M.m31) (herr1B M.m32)))
    have ho2 := Bmem48_scalePow2 ho 1
    rw [show eOffR * (2 : ℝ) ^ (1 : Int) = 2 * eOffR by norm_num; ring] at ho2
    exact Bmem48_add hd ho2
  -- 20-monomial cubic L1 bound `cubicR`:
  have hsc1_mem : ∀ {b : B48} {x : ℝ}, Bmem48 b x → Bmem48 (B48.scalePow2 b 1) (2 * x) := fun {b x} hb => by
    have h := Bmem48_scalePow2 hb 1
    rwa [show x * (2 : ℝ) ^ (1 : Int) = 2 * x by norm_num; ring] at h
  have hsc1_ok : ∀ {b : B48}, b.ok = true → (B48.scalePow2 b 1).ok = true := fun {b} hb => by
    rw [B48_scalePow2_ok]; exact hb
  have hadd_ok2 : ∀ {a b : B48}, a.ok = true → b.ok = true → (B48.add a b).ok = true := fun {a b} ha hb => by
    rw [B48_add_ok]; simp [ha, hb]
  -- Helper for `|t * s_a * s_b * s_c| ≤ T.absMax.mid`:
  have hterm3 : ∀ {b : B48} {v sa sb sc : ℝ}, Bmem48 b v → b.ok = true →
      |sa| ≤ 1 → |sb| ≤ 1 → |sc| ≤ 1 → |v * (sa * sb * sc)| ≤ b.absMax.mid := fun {b v sa sb sc} hb hok ha hsb hsc => by
    have hprod : |sa * sb * sc| ≤ 1 := by
      rw [abs_mul, abs_mul]
      have h1 : |sa| * |sb| ≤ 1 := by nlinarith only [ha, hsb, abs_nonneg sa, abs_nonneg sb]
      nlinarith only [h1, hsc, abs_nonneg sa, abs_nonneg sb, abs_nonneg sc]
    rw [abs_mul]
    calc |v| * |sa * sb * sc| ≤ b.absMax.mid * 1 := mul_le_mul (B48_abs_le_absMax_mid hb hok) hprod (abs_nonneg _) (B48_absMax_mid_nonneg _)
      _ = b.absMax.mid := mul_one _
  have hterm3_2 : ∀ {b : B48} {v sa sb sc : ℝ}, Bmem48 b v → b.ok = true →
      |sa| ≤ 1 → |sb| ≤ 1 → |sc| ≤ 1 → |2 * v * (sa * sb * sc)| ≤ 2 * b.absMax.mid := fun {b v sa sb sc} hb hok ha hsb hsc => by
    rw [show 2 * v * (sa * sb * sc) = 2 * (v * (sa * sb * sc)) by ring, abs_mul, abs_of_pos two_pos]
    exact mul_le_mul_of_nonneg_left (hterm3 hb hok ha hsb hsc) two_pos.le
  set b001 := B48.add M.m00.g1 (B48.scalePow2 M.m10.g0 1)
  set b002 := B48.add M.m00.g2 (B48.scalePow2 M.m20.g0 1)
  set b003 := B48.add M.m00.g3 (B48.scalePow2 M.m30.g0 1)
  set b110 := B48.add M.m11.g0 (B48.scalePow2 M.m10.g1 1)
  set b112 := B48.add M.m11.g2 (B48.scalePow2 M.m21.g1 1)
  set b113 := B48.add M.m11.g3 (B48.scalePow2 M.m31.g1 1)
  set b220 := B48.add M.m22.g0 (B48.scalePow2 M.m20.g2 1)
  set b221 := B48.add M.m22.g1 (B48.scalePow2 M.m21.g2 1)
  set b223 := B48.add M.m22.g3 (B48.scalePow2 M.m32.g2 1)
  set b330 := B48.add M.m33.g0 (B48.scalePow2 M.m30.g3 1)
  set b331 := B48.add M.m33.g1 (B48.scalePow2 M.m31.g3 1)
  set b332 := B48.add M.m33.g2 (B48.scalePow2 M.m32.g3 1)
  set b012 := B48.add (B48.add M.m10.g2 M.m20.g1) M.m21.g0
  set b013 := B48.add (B48.add M.m10.g3 M.m30.g1) M.m31.g0
  set b023 := B48.add (B48.add M.m20.g3 M.m30.g2) M.m32.g0
  set b123 := B48.add (B48.add M.m21.g3 M.m31.g2) M.m32.g1
  set sCubesR := (M.m00.g0.absMax.mid + M.m11.g1.absMax.mid) + (M.m22.g2.absMax.mid + M.m33.g3.absMax.mid)
  set sSq01R := ((b001.absMax.mid + b002.absMax.mid) + b003.absMax.mid) + ((b110.absMax.mid + b112.absMax.mid) + b113.absMax.mid)
  set sSq23R := ((b220.absMax.mid + b221.absMax.mid) + b223.absMax.mid) + ((b330.absMax.mid + b331.absMax.mid) + b332.absMax.mid)
  set sTriR := (2 * b012.absMax.mid + 2 * b013.absMax.mid) + (2 * b023.absMax.mid + 2 * b123.absMax.mid)
  set cubicR := (sCubesR + sTriR) + (sSq01R + sSq23R)
  have hcubicB : Bmem48 (sym4Aff4CubicL1 M) cubicR := by
    unfold sym4Aff4CubicL1; dsimp only
    exact Bmem48_add
      (Bmem48_add
        (Bmem48_add (Bmem48_add (Bmem48_absMax _) (Bmem48_absMax _)) (Bmem48_add (Bmem48_absMax _) (Bmem48_absMax _)))
        (Bmem48_add (Bmem48_add (hsc1_mem (Bmem48_absMax b012)) (hsc1_mem (Bmem48_absMax b013)))
          (Bmem48_add (hsc1_mem (Bmem48_absMax b023)) (hsc1_mem (Bmem48_absMax b123)))))
      (Bmem48_add
        (Bmem48_add (Bmem48_add (Bmem48_add (Bmem48_absMax b001) (Bmem48_absMax b002)) (Bmem48_absMax b003))
          (Bmem48_add (Bmem48_add (Bmem48_absMax b110) (Bmem48_absMax b112)) (Bmem48_absMax b113)))
        (Bmem48_add (Bmem48_add (Bmem48_add (Bmem48_absMax b220) (Bmem48_absMax b221)) (Bmem48_absMax b223))
          (Bmem48_add (Bmem48_add (Bmem48_absMax b330) (Bmem48_absMax b331)) (Bmem48_absMax b332))))
  -- Bound the cubic polynomial `C(s) = quad4 L_ij s`:
  set L00 := g00_0 * s0 + g00_1 * s1 + g00_2 * s2 + g00_3 * s3
  set L10 := g10_0 * s0 + g10_1 * s1 + g10_2 * s2 + g10_3 * s3
  set L11 := g11_0 * s0 + g11_1 * s1 + g11_2 * s2 + g11_3 * s3
  set L20 := g20_0 * s0 + g20_1 * s1 + g20_2 * s2 + g20_3 * s3
  set L21 := g21_0 * s0 + g21_1 * s1 + g21_2 * s2 + g21_3 * s3
  set L22 := g22_0 * s0 + g22_1 * s1 + g22_2 * s2 + g22_3 * s3
  set L30 := g30_0 * s0 + g30_1 * s1 + g30_2 * s2 + g30_3 * s3
  set L31 := g31_0 * s0 + g31_1 * s1 + g31_2 * s2 + g31_3 * s3
  set L32 := g32_0 * s0 + g32_1 * s1 + g32_2 * s2 + g32_3 * s3
  set L33 := g33_0 * s0 + g33_1 * s1 + g33_2 * s2 + g33_3 * s3
  set Cval := quad4 L00 L10 L11 L20 L21 L22 L30 L31 L32 L33 s0 s1 s2 s3
  have hCval_abs : |Cval| ≤ cubicR := by
    have hid : Cval =
        ((g00_0 * (s0 * s0 * s0) + g11_1 * (s1 * s1 * s1)) + (g22_2 * (s2 * s2 * s2) + g33_3 * (s3 * s3 * s3))) +
        ((2 * (g10_2 + g20_1 + g21_0) * (s0 * s1 * s2) + 2 * (g10_3 + g30_1 + g31_0) * (s0 * s1 * s3)) +
         (2 * (g20_3 + g30_2 + g32_0) * (s0 * s2 * s3) + 2 * (g21_3 + g31_2 + g32_1) * (s1 * s2 * s3))) +
        ((((g00_1 + 2 * g10_0) * (s0 * s0 * s1) + (g00_2 + 2 * g20_0) * (s0 * s0 * s2)) + (g00_3 + 2 * g30_0) * (s0 * s0 * s3)) +
         (((g11_0 + 2 * g10_1) * (s1 * s1 * s0) + (g11_2 + 2 * g21_1) * (s1 * s1 * s2)) + (g11_3 + 2 * g31_1) * (s1 * s1 * s3))) +
        ((((g22_0 + 2 * g20_2) * (s2 * s2 * s0) + (g22_1 + 2 * g21_2) * (s2 * s2 * s1)) + (g22_3 + 2 * g32_2) * (s2 * s2 * s3)) +
         (((g33_0 + 2 * g30_3) * (s3 * s3 * s0) + (g33_1 + 2 * g31_3) * (s3 * s3 * s1)) + (g33_2 + 2 * g32_3) * (s3 * s3 * s2))) := by
      dsimp [Cval, quad4, L00, L10, L11, L20, L21, L22, L30, L31, L32, L33]; ring
    have t000 := hterm3 (fun _ => bg00_0) k00.1 hs0 hs0 hs0
    have t111 := hterm3 (fun _ => bg11_1) k11.2.1 hs1 hs1 hs1
    have t222 := hterm3 (fun _ => bg22_2) k22.2.2.1 hs2 hs2 hs2
    have t333 := hterm3 (fun _ => bg33_3) k33.2.2.2 hs3 hs3 hs3
    have t001 := hterm3 (Bmem48_add (fun _ => bg00_1) (hsc1_mem (fun _ => bg10_0))) (hadd_ok2 k00.2.1 (hsc1_ok k10.1)) hs0 hs0 hs1
    have t002 := hterm3 (Bmem48_add (fun _ => bg00_2) (hsc1_mem (fun _ => bg20_0))) (hadd_ok2 k00.2.2.1 (hsc1_ok k20.1)) hs0 hs0 hs2
    have t003 := hterm3 (Bmem48_add (fun _ => bg00_3) (hsc1_mem (fun _ => bg30_0))) (hadd_ok2 k00.2.2.2 (hsc1_ok k30.1)) hs0 hs0 hs3
    have t110 := hterm3 (Bmem48_add (fun _ => bg11_0) (hsc1_mem (fun _ => bg10_1))) (hadd_ok2 k11.1 (hsc1_ok k10.2.1)) hs1 hs1 hs0
    have t112 := hterm3 (Bmem48_add (fun _ => bg11_2) (hsc1_mem (fun _ => bg21_1))) (hadd_ok2 k11.2.2.1 (hsc1_ok k21.2.1)) hs1 hs1 hs2
    have t113 := hterm3 (Bmem48_add (fun _ => bg11_3) (hsc1_mem (fun _ => bg31_1))) (hadd_ok2 k11.2.2.2 (hsc1_ok k31.2.1)) hs1 hs1 hs3
    have t220 := hterm3 (Bmem48_add (fun _ => bg22_0) (hsc1_mem (fun _ => bg20_2))) (hadd_ok2 k22.1 (hsc1_ok k20.2.2.1)) hs2 hs2 hs0
    have t221 := hterm3 (Bmem48_add (fun _ => bg22_1) (hsc1_mem (fun _ => bg21_2))) (hadd_ok2 k22.2.1 (hsc1_ok k21.2.2.1)) hs2 hs2 hs1
    have t223 := hterm3 (Bmem48_add (fun _ => bg22_3) (hsc1_mem (fun _ => bg32_2))) (hadd_ok2 k22.2.2.2 (hsc1_ok k32.2.2.1)) hs2 hs2 hs3
    have t330 := hterm3 (Bmem48_add (fun _ => bg33_0) (hsc1_mem (fun _ => bg30_3))) (hadd_ok2 k33.1 (hsc1_ok k30.2.2.2)) hs3 hs3 hs0
    have t331 := hterm3 (Bmem48_add (fun _ => bg33_1) (hsc1_mem (fun _ => bg31_3))) (hadd_ok2 k33.2.1 (hsc1_ok k31.2.2.2)) hs3 hs3 hs1
    have t332 := hterm3 (Bmem48_add (fun _ => bg33_2) (hsc1_mem (fun _ => bg32_3))) (hadd_ok2 k33.2.2.1 (hsc1_ok k32.2.2.2)) hs3 hs3 hs2
    have t012 := hterm3_2 (Bmem48_add (Bmem48_add (fun _ => bg10_2) (fun _ => bg20_1)) (fun _ => bg21_0))
      (hadd_ok2 (hadd_ok2 k10.2.2.1 k20.2.1) k21.1) hs0 hs1 hs2
    have t013 := hterm3_2 (Bmem48_add (Bmem48_add (fun _ => bg10_3) (fun _ => bg30_1)) (fun _ => bg31_0))
      (hadd_ok2 (hadd_ok2 k10.2.2.2 k30.2.1) k31.1) hs0 hs1 hs3
    have t023 := hterm3_2 (Bmem48_add (Bmem48_add (fun _ => bg20_3) (fun _ => bg30_2)) (fun _ => bg32_0))
      (hadd_ok2 (hadd_ok2 k20.2.2.2 k30.2.2.1) k32.1) hs0 hs2 hs3
    have t123 := hterm3_2 (Bmem48_add (Bmem48_add (fun _ => bg21_3) (fun _ => bg31_2)) (fun _ => bg32_1))
      (hadd_ok2 (hadd_ok2 k21.2.2.2 k31.2.2.1) k32.2.1) hs1 hs2 hs3
    rw [hid]; dsimp [cubicR, sCubesR, sTriR, sSq01R, sSq23R]
    linarith only [
      t000, t111, t222, t333, t001, t002, t003, t110, t112, t113, t220, t221, t223, t330, t331, t332,
      t012, t013, t023, t123,
      abs_add_le ((g00_0 * (s0 * s0 * s0) + g11_1 * (s1 * s1 * s1)) + (g22_2 * (s2 * s2 * s2) + g33_3 * (s3 * s3 * s3)))
        ((2 * (g10_2 + g20_1 + g21_0) * (s0 * s1 * s2) + 2 * (g10_3 + g30_1 + g31_0) * (s0 * s1 * s3)) +
         (2 * (g20_3 + g30_2 + g32_0) * (s0 * s2 * s3) + 2 * (g21_3 + g31_2 + g32_1) * (s1 * s2 * s3))),
      abs_add_le (g00_0 * (s0 * s0 * s0) + g11_1 * (s1 * s1 * s1)) (g22_2 * (s2 * s2 * s2) + g33_3 * (s3 * s3 * s3)),
      abs_add_le (g00_0 * (s0 * s0 * s0)) (g11_1 * (s1 * s1 * s1)),
      abs_add_le (g22_2 * (s2 * s2 * s2)) (g33_3 * (s3 * s3 * s3)),
      abs_add_le (2 * (g10_2 + g20_1 + g21_0) * (s0 * s1 * s2) + 2 * (g10_3 + g30_1 + g31_0) * (s0 * s1 * s3))
        (2 * (g20_3 + g30_2 + g32_0) * (s0 * s2 * s3) + 2 * (g21_3 + g31_2 + g32_1) * (s1 * s2 * s3)),
      abs_add_le (2 * (g10_2 + g20_1 + g21_0) * (s0 * s1 * s2)) (2 * (g10_3 + g30_1 + g31_0) * (s0 * s1 * s3)),
      abs_add_le (2 * (g20_3 + g30_2 + g32_0) * (s0 * s2 * s3)) (2 * (g21_3 + g31_2 + g32_1) * (s1 * s2 * s3)),
      abs_add_le (((g00_1 + 2 * g10_0) * (s0 * s0 * s1) + (g00_2 + 2 * g20_0) * (s0 * s0 * s2)) + (g00_3 + 2 * g30_0) * (s0 * s0 * s3))
        (((g11_0 + 2 * g10_1) * (s1 * s1 * s0) + (g11_2 + 2 * g21_1) * (s1 * s1 * s2)) + (g11_3 + 2 * g31_1) * (s1 * s1 * s3)),
      abs_add_le ((g00_1 + 2 * g10_0) * (s0 * s0 * s1) + (g00_2 + 2 * g20_0) * (s0 * s0 * s2)) ((g00_3 + 2 * g30_0) * (s0 * s0 * s3)),
      abs_add_le ((g00_1 + 2 * g10_0) * (s0 * s0 * s1)) ((g00_2 + 2 * g20_0) * (s0 * s0 * s2)),
      abs_add_le ((g11_0 + 2 * g10_1) * (s1 * s1 * s0) + (g11_2 + 2 * g21_1) * (s1 * s1 * s2)) ((g11_3 + 2 * g31_1) * (s1 * s1 * s3)),
      abs_add_le ((g11_0 + 2 * g10_1) * (s1 * s1 * s0)) ((g11_2 + 2 * g21_1) * (s1 * s1 * s2)),
      abs_add_le (((g22_0 + 2 * g20_2) * (s2 * s2 * s0) + (g22_1 + 2 * g21_2) * (s2 * s2 * s1)) + (g22_3 + 2 * g32_2) * (s2 * s2 * s3))
        (((g33_0 + 2 * g30_3) * (s3 * s3 * s0) + (g33_1 + 2 * g31_3) * (s3 * s3 * s1)) + (g33_2 + 2 * g32_3) * (s3 * s3 * s2)),
      abs_add_le ((g22_0 + 2 * g20_2) * (s2 * s2 * s0) + (g22_1 + 2 * g21_2) * (s2 * s2 * s1)) ((g22_3 + 2 * g32_2) * (s2 * s2 * s3)),
      abs_add_le ((g22_0 + 2 * g20_2) * (s2 * s2 * s0)) ((g22_1 + 2 * g21_2) * (s2 * s2 * s1)),
      abs_add_le ((g33_0 + 2 * g30_3) * (s3 * s3 * s0) + (g33_1 + 2 * g31_3) * (s3 * s3 * s1)) ((g33_2 + 2 * g32_3) * (s3 * s3 * s2)),
      abs_add_le ((g33_0 + 2 * g30_3) * (s3 * s3 * s0)) ((g33_1 + 2 * g31_3) * (s3 * s3 * s1)),
      abs_add_le (((g00_0 * (s0 * s0 * s0) + g11_1 * (s1 * s1 * s1)) + (g22_2 * (s2 * s2 * s2) + g33_3 * (s3 * s3 * s3))) +
        ((2 * (g10_2 + g20_1 + g21_0) * (s0 * s1 * s2) + 2 * (g10_3 + g30_1 + g31_0) * (s0 * s1 * s3)) +
         (2 * (g20_3 + g30_2 + g32_0) * (s0 * s2 * s3) + 2 * (g21_3 + g31_2 + g32_1) * (s1 * s2 * s3))))
        ((((g00_1 + 2 * g10_0) * (s0 * s0 * s1) + (g00_2 + 2 * g20_0) * (s0 * s0 * s2)) + (g00_3 + 2 * g30_0) * (s0 * s0 * s3)) +
         (((g11_0 + 2 * g10_1) * (s1 * s1 * s0) + (g11_2 + 2 * g21_1) * (s1 * s1 * s2)) + (g11_3 + 2 * g31_1) * (s1 * s1 * s3))),
      abs_add_le ((((g00_0 * (s0 * s0 * s0) + g11_1 * (s1 * s1 * s1)) + (g22_2 * (s2 * s2 * s2) + g33_3 * (s3 * s3 * s3))) +
        ((2 * (g10_2 + g20_1 + g21_0) * (s0 * s1 * s2) + 2 * (g10_3 + g30_1 + g31_0) * (s0 * s1 * s3)) +
         (2 * (g20_3 + g30_2 + g32_0) * (s0 * s2 * s3) + 2 * (g21_3 + g31_2 + g32_1) * (s1 * s2 * s3)))) +
        ((((g00_1 + 2 * g10_0) * (s0 * s0 * s1) + (g00_2 + 2 * g20_0) * (s0 * s0 * s2)) + (g00_3 + 2 * g30_0) * (s0 * s0 * s3)) +
         (((g11_0 + 2 * g10_1) * (s1 * s1 * s0) + (g11_2 + 2 * g21_1) * (s1 * s1 * s2)) + (g11_3 + 2 * g31_1) * (s1 * s1 * s3))))
        ((((g22_0 + 2 * g20_2) * (s2 * s2 * s0) + (g22_1 + 2 * g21_2) * (s2 * s2 * s1)) + (g22_3 + 2 * g32_2) * (s2 * s2 * s3)) +
         (((g33_0 + 2 * g30_3) * (s3 * s3 * s0) + (g33_1 + 2 * g31_3) * (s3 * s3 * s1)) + (g33_2 + 2 * g32_3) * (s3 * s3 * s2)))]
  -- Pointwise lower bound on `(1 - t) * quad4 (S_ij t) s`:
  set Qmid := quad4 M.m00.c.mid M.m10.c.mid M.m11.c.mid M.m20.c.mid M.m21.c.mid M.m22.c.mid
    M.m30.c.mid M.m31.c.mid M.m32.c.mid M.m33.c.mid s0 s1 s2 s3
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) * (Qmid - errR) - (1 - t) * t * cubicR ≤
        (1 - t) * quad4 (S00 t) (S10 t) (S11 t) (S20 t) (S21 t) (S22 t) (S30 t) (S31 t) (S32 t) (S33 t) s0 s1 s2 s3 := by
    intro t ht
    have hrem : ∀ {a : Aff4_48} {sv c L si sj : ℝ},
        Bin48 a.c c → |sv - (c + t * L)| ≤ a.e.ubOf → |si| ≤ 1 → |sj| ≤ 1 →
        -(a.c.rad + a.e.ubOf) ≤ (sv - (a.c.mid + t * L)) * (si * sj) := fun {a sv c L si sj} hc hsv hsi hsj => by
      have h1 : |sv - (a.c.mid + t * L)| ≤ a.c.rad + a.e.ubOf := by
        rw [show sv - (a.c.mid + t * L) = (c - a.c.mid) + (sv - (c + t * L)) by ring]
        exact le_trans (abs_add_le _ _) (add_le_add hc hsv)
      have h2 : |si * sj| ≤ 1 := by rw [abs_mul]; nlinarith only [hsi, hsj, abs_nonneg si, abs_nonneg sj]
      have h3 : |(sv - (a.c.mid + t * L)) * (si * sj)| ≤ a.c.rad + a.e.ubOf := by
        rw [abs_mul]
        calc _ ≤ (a.c.rad + a.e.ubOf) * 1 := mul_le_mul h1 h2 (abs_nonneg _) (le_trans (abs_nonneg _) h1)
          _ = _ := mul_one _
      linarith only [(abs_le.mp h3).1]
    have r00 := hrem bc00 (hf00 t ht) hs0 hs0
    have r10 := hrem bc10 (hf10 t ht) hs1 hs0
    have r11 := hrem bc11 (hf11 t ht) hs1 hs1
    have r20 := hrem bc20 (hf20 t ht) hs2 hs0
    have r21 := hrem bc21 (hf21 t ht) hs2 hs1
    have r22 := hrem bc22 (hf22 t ht) hs2 hs2
    have r30 := hrem bc30 (hf30 t ht) hs3 hs0
    have r31 := hrem bc31 (hf31 t ht) hs3 hs1
    have r32 := hrem bc32 (hf32 t ht) hs3 hs2
    have r33 := hrem bc33 (hf33 t ht) hs3 hs3
    have hq_diff : quad4 (S00 t) (S10 t) (S11 t) (S20 t) (S21 t) (S22 t) (S30 t) (S31 t) (S32 t) (S33 t) s0 s1 s2 s3 -
        (Qmid + t * Cval) =
        (S00 t - (M.m00.c.mid + t * L00)) * (s0 * s0) +
        2 * ((S10 t - (M.m10.c.mid + t * L10)) * (s1 * s0)) +
        (S11 t - (M.m11.c.mid + t * L11)) * (s1 * s1) +
        2 * ((S20 t - (M.m20.c.mid + t * L20)) * (s2 * s0)) +
        2 * ((S21 t - (M.m21.c.mid + t * L21)) * (s2 * s1)) +
        (S22 t - (M.m22.c.mid + t * L22)) * (s2 * s2) +
        2 * ((S30 t - (M.m30.c.mid + t * L30)) * (s3 * s0)) +
        2 * ((S31 t - (M.m31.c.mid + t * L31)) * (s3 * s1)) +
        2 * ((S32 t - (M.m32.c.mid + t * L32)) * (s3 * s2)) +
        (S33 t - (M.m33.c.mid + t * L33)) * (s3 * s3) := by
      dsimp [Qmid, Cval, quad4]; ring
    have herr_id : errR = (M.m00.c.rad + M.m00.e.ubOf) + 2 * (M.m10.c.rad + M.m10.e.ubOf) +
        (M.m11.c.rad + M.m11.e.ubOf) + 2 * (M.m20.c.rad + M.m20.e.ubOf) + 2 * (M.m21.c.rad + M.m21.e.ubOf) +
        (M.m22.c.rad + M.m22.e.ubOf) + 2 * (M.m30.c.rad + M.m30.e.ubOf) + 2 * (M.m31.c.rad + M.m31.e.ubOf) +
        2 * (M.m32.c.rad + M.m32.e.ubOf) + (M.m33.c.rad + M.m33.e.ubOf) := by
      dsimp [errR, eDiagR, eOffR, er]; ring
    have hge1 : Qmid + t * Cval - errR ≤
        quad4 (S00 t) (S10 t) (S11 t) (S20 t) (S21 t) (S22 t) (S30 t) (S31 t) (S32 t) (S33 t) s0 s1 s2 s3 := by
      linarith only [hq_diff, herr_id, r00, r10, r11, r20, r21, r22, r30, r31, r32, r33]
    have hC_lo : -cubicR ≤ Cval := (abs_le.mp hCval_abs).1
    have hge2 : (Qmid - errR) - t * cubicR ≤
        quad4 (S00 t) (S10 t) (S11 t) (S20 t) (S21 t) (S22 t) (S30 t) (S31 t) (S32 t) (S33 t) s0 s1 s2 s3 := by
      nlinarith only [hge1, hC_lo, ht.1]
    nlinarith only [hge2, ht.2]
  refine ⟨errR, cubicR, herrB, hcubicB, ?_⟩
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    ((by fun_prop : Continuous fun t : ℝ => (1 - t) * (Qmid - errR) - (1 - t) * t * cubicR).intervalIntegrable _ _)
    (((continuousOn_const.sub continuousOn_id).mul hcont).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) zero_le_one)
    hpt
  have hint_lb : ∫ t in (0 : ℝ)..1, ((1 - t) * (Qmid - errR) - (1 - t) * t * cubicR) =
      (1 / 2) * Qmid - ((1 / 2) * errR + (1 / 6) * cubicR) := by
    have hlin : (fun t : ℝ => (1 - t) * (Qmid - errR) - (1 - t) * t * cubicR) =
        fun t => (Qmid - errR) + (-(Qmid - errR) - cubicR) * t + cubicR * t ^ 2 := funext fun t => by ring
    rw [hlin]
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun t : ℝ => (Qmid - errR) + (-(Qmid - errR) - cubicR) * t).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t : ℝ => cubicR * t ^ 2).intervalIntegrable _ _)]
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t : ℝ => (-(Qmid - errR) - cubicR) * t).intervalIntegrable _ _)]
    rw [intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul (f := fun t : ℝ => t),
      intervalIntegral.integral_const_mul (f := fun t : ℝ => t ^ 2),
      integral_id, integral_pow]
    norm_num; ring
  rw [hint_lb] at hmono; exact hmono

private lemma Aff2_evalEllHessAff2_48_eq {sb : EllSpec48} {sp : EllSpec} (hsp : EllSpecValid sp)
    (hsb : EllSpec48Mem sb sp) {x0B y0B rxB ryB : B48} {x0 y0 rx ry : ℝ}
    (hx0 : Bmem48 x0B x0) (hy0 : Bmem48 y0B y0)
    (hrx : Bmem48 rxB rx) (hry : Bmem48 ryB ry) (hrx0 : 0 ≤ rx) (hry0 : 0 ≤ ry)
    {H : B48.Aff2 × B48.Aff2 × B48.Aff2} (hH : H = evalEllHessAff2_48 sb x0B y0B rxB ryB) :
    Aff2Mem rx ry x0 y0 H.1 (fun x y => sp.c_ell * ((gaussPdf2 (-ellRho sp x y) x y / gaussPdf x ^ 2) * ellAtilde sp x y)) ∧
    Aff2Mem rx ry x0 y0 H.2.1 (fun x y => sp.c_ell * ((gaussPdf2 (-ellRho sp x y) x y / (gaussPdf x * gaussPdf y)) * ellCtilde sp x y)) ∧
    Aff2Mem rx ry x0 y0 H.2.2 (fun x y => sp.c_ell * ((gaussPdf2 (-ellRho sp x y) x y / gaussPdf y ^ 2) * ellBtilde sp x y)) := by
  subst hH; exact Aff2_evalEllHessAff2_48 hsp hsb hx0 hy0 hrx hry hrx0 hry0

set_option maxHeartbeats 800000 in
/-- Soundness of Rule 4b (`checkLeafT2Aff48`) on an interior 4D box `b ⊂ (0, 1)⁴`. -/
theorem checkLeafT2Aff48_sound {ctx : EllCtx48} {sp : EllSpec} {signKNeg : Bool}
    (hc : EllCtx48Valid ctx sp signKNeg)
    {b : Box4Q} (hb_d : b.denPos)
    {iupl iuph iuml iumh ivpl ivph ivml ivmh ial iah ibl ibh : Nat}
    {iupm iumm ivpm ivmm iam ibm : Nat}
    {thPm thMp thPp thMm th0 : B48} {nEx : Nat}
    {mu0 mu1 mu2 mu3 : B48} {aPp aPm aMp : QPair}
    (hchk : checkLeafT2Aff48 ctx b iupl iuph iuml iumh ivpl ivph ivml ivmh ial iah ibl ibh
      iupm iumm ivpm ivmm iam ibm thPm thMp thPp thMm th0 nEx mu0 mu1 mu2 mu3 aPp aPm aMp = true)
    {a b_ h l : ℝ} (hsum : a + b_ ≤ 1)
    (hmem : InBox4Q b (a + h) (a - h) (b_ + l) (b_ - l)) :
    0 ≤ twoPtOp sp.r (ellPhiTilde sp) a b_ h (if signKNeg then -l else l) := by
  obtain ⟨dupl, duph, duml, dumh, dvpl, dvph, dvml, dvmh⟩ := hb_d
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := hmem
  unfold checkLeafT2Aff48 at hchk; dsimp only at hchk
  split_ifs at hchk with hbd ha_bd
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
    cases l1 : lookupPpf48 ctx.ppfTbl iupl b.upl with | none => simp [l1] at hchk | some xpl =>
    cases l2 : lookupPpf48 ctx.ppfTbl iuph b.uph with | none => simp [l1, l2] at hchk | some xph =>
    cases l3 : lookupPpf48 ctx.ppfTbl iuml b.uml with | none => simp [l1, l2, l3] at hchk | some xml =>
    cases l4 : lookupPpf48 ctx.ppfTbl iumh b.umh with | none => simp [l1, l2, l3, l4] at hchk | some xmh =>
    cases l5 : lookupPpf48 ctx.ppfTbl ivpl b.vpl with | none => simp [l1, l2, l3, l4, l5] at hchk | some ypl =>
    cases l6 : lookupPpf48 ctx.ppfTbl ivph b.vph with | none => simp [l1, l2, l3, l4, l5, l6] at hchk | some yph =>
    cases l7 : lookupPpf48 ctx.ppfTbl ivml b.vml with | none => simp [l1, l2, l3, l4, l5, l6, l7] at hchk | some yml =>
    cases l8 : lookupPpf48 ctx.ppfTbl ivmh b.vmh with | none => simp [l1, l2, l3, l4, l5, l6, l7, l8] at hchk | some ymh =>
    cases l9 : lookupPpf48 ctx.ppfTbl ial al with | none => simp [l1, l2, l3, l4, l5, l6, l7, l8, l9] at hchk | some xal =>
    cases l10 : lookupPpf48 ctx.ppfTbl iah ah with | none => simp [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10] at hchk | some xah =>
    cases l11 : lookupPpf48 ctx.ppfTbl ibl bl with | none => simp [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11] at hchk | some ybl =>
    cases l12 : lookupPpf48 ctx.ppfTbl ibh bh with | none => simp [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12] at hchk | some ybh =>
    cases l13 : lookupPpf48 ctx.ppfTbl iupm upm with | none => simp [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13] at hchk | some xpm =>
    cases l14 : lookupPpf48 ctx.ppfTbl iumm umm with | none => simp [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14] at hchk | some xmm =>
    cases l15 : lookupPpf48 ctx.ppfTbl ivpm vpm with | none => simp [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15] at hchk | some ypm =>
    cases l16 : lookupPpf48 ctx.ppfTbl ivmm vmm with | none => simp [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16] at hchk | some ymm =>
    cases l17 : lookupPpf48 ctx.ppfTbl iam am with | none => simp [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17] at hchk | some xam =>
    cases l18 : lookupPpf48 ctx.ppfTbl ibm bm with | none => simp [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18] at hchk | some ybm =>
    simp only [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18] at hchk
    obtain ⟨pupl0, pupl1, hxpl⟩ := lookupPpf48_sound hc.hppf l1
    obtain ⟨puph0, puph1, hxph⟩ := lookupPpf48_sound hc.hppf l2
    obtain ⟨puml0, puml1, hxml⟩ := lookupPpf48_sound hc.hppf l3
    obtain ⟨pumh0, pumh1, hxmh⟩ := lookupPpf48_sound hc.hppf l4
    obtain ⟨pvpl0, pvpl1, hypl⟩ := lookupPpf48_sound hc.hppf l5
    obtain ⟨pvph0, pvph1, hyph⟩ := lookupPpf48_sound hc.hppf l6
    obtain ⟨pvml0, pvml1, hyml⟩ := lookupPpf48_sound hc.hppf l7
    obtain ⟨pvmh0, pvmh1, hymh⟩ := lookupPpf48_sound hc.hppf l8
    obtain ⟨pal0, pal1, hxal⟩ := lookupPpf48_sound hc.hppf l9
    obtain ⟨pah0, pah1, hxah⟩ := lookupPpf48_sound hc.hppf l10
    obtain ⟨pbl0, pbl1, hybl⟩ := lookupPpf48_sound hc.hppf l11
    obtain ⟨pbh0, pbh1, hybh⟩ := lookupPpf48_sound hc.hppf l12
    obtain ⟨pupm0, pupm1, hxpm⟩ := lookupPpf48_sound hc.hppf l13
    obtain ⟨pumm0, pumm1, hxmm⟩ := lookupPpf48_sound hc.hppf l14
    obtain ⟨pvpm0, pvpm1, hypm⟩ := lookupPpf48_sound hc.hppf l15
    obtain ⟨pvmm0, pvmm1, hymm⟩ := lookupPpf48_sound hc.hppf l16
    obtain ⟨pam0, pam1, hxam⟩ := lookupPpf48_sound hc.hppf l17
    obtain ⟨pbm0, pbm1, hybm⟩ := lookupPpf48_sound hc.hppf l18
    have hap : a + h ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le pupl0 m1, lt_of_le_of_lt m2 puph1⟩
    have ham : a - h ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le puml0 m3, lt_of_le_of_lt m4 pumh1⟩
    have hbp : b_ + l ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le pvpl0 m5, lt_of_le_of_lt m6 pvph1⟩
    have hbm : b_ - l ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le pvml0 m7, lt_of_le_of_lt m8 pvmh1⟩
    have hk_bp : b_ + (if signKNeg then -l else l) ∈ Icc (0 : ℝ) 1 := by
      cases signKNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg] <;>
        exact ⟨by linarith [hbp.1, hbm.1], by linarith [hbp.2, hbm.2]⟩
    have hk_bm : b_ - (if signKNeg then -l else l) ∈ Icc (0 : ℝ) 1 := by
      cases signKNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add] <;>
        exact ⟨by linarith [hbp.1, hbm.1], by linarith [hbp.2, hbm.2]⟩
    apply twoPtOp_ellPhiTilde_nonneg_of_phiHat hc.hsp hc.hsb_sin ⟨hap.1.le, hap.2.le⟩ ⟨ham.1.le, ham.2.le⟩ hk_bp hk_bm
    rw [twoPtOp_eq_wOpp_wSam]
    set wO := wOppVal sp.r signKNeg; set wS := wSamVal sp.r signKNeg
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
    -- Name all ball intermediates matching `checkLeafT2Aff48` so we can extract `.ok` cleanly:
    set r0B := qToB48 (qHalf (qSub b.uph b.upl))
    set r1B := qToB48 (qHalf (qSub b.umh b.uml))
    set r2B := qToB48 (qHalf (qSub b.vph b.vpl))
    set r3B := qToB48 (qHalf (qSub b.vmh b.vml))
    set raB := B48.scalePow2 (B48.add r0B r1B) (-1)
    set rbB := B48.scalePow2 (B48.add r2B r3B) (-1)
    set xpBox := B48.hull xpl xph; set xmBox := B48.hull xml xmh
    set ypBox := B48.hull ypl yph; set ymBox := B48.hull yml ymh
    set x0Box := B48.hull xal xah; set y0Box := B48.hull ybl ybh
    set k0B := B48.div r0B (B48.gaussPdf xpm); set k1B := B48.div r1B (B48.gaussPdf xmm)
    set k2B := B48.div r2B (B48.gaussPdf ypm); set k3B := B48.div r3B (B48.gaussPdf ymm)
    set ka0B := B48.div (B48.scalePow2 r0B (-1)) (B48.gaussPdf xam)
    set ka1B := B48.div (B48.scalePow2 r1B (-1)) (B48.gaussPdf xam)
    set kb2B := B48.div (B48.scalePow2 r2B (-1)) (B48.gaussPdf ybm)
    set kb3B := B48.div (B48.scalePow2 r3B (-1)) (B48.gaussPdf ybm)
    set ex0B := (B48.scalePow2 (B48.div (B48.mul xpBox.absMax (B48.sq r0B)) (B48.sq (B48.gaussPdf xpBox))) (-1)).upperBall
    set ex1B := (B48.scalePow2 (B48.div (B48.mul xmBox.absMax (B48.sq r1B)) (B48.sq (B48.gaussPdf xmBox))) (-1)).upperBall
    set ey2B := (B48.scalePow2 (B48.div (B48.mul ypBox.absMax (B48.sq r2B)) (B48.sq (B48.gaussPdf ypBox))) (-1)).upperBall
    set ey3B := (B48.scalePow2 (B48.div (B48.mul ymBox.absMax (B48.sq r3B)) (B48.sq (B48.gaussPdf ymBox))) (-1)).upperBall
    set exAB := (B48.scalePow2 (B48.div (B48.mul x0Box.absMax (B48.sq raB)) (B48.sq (B48.gaussPdf x0Box))) (-1)).upperBall
    set eyBB := (B48.scalePow2 (B48.div (B48.mul y0Box.absMax (B48.sq rbB)) (B48.sq (B48.gaussPdf y0Box))) (-1)).upperBall
    set rx0B := (B48.add k0B.absMax ex0B).upperBall
    set rx1B := (B48.add k1B.absMax ex1B).upperBall
    set ry2B := (B48.add k2B.absMax ey2B).upperBall
    set ry3B := (B48.add k3B.absMax ey3B).upperBall
    set rxAB := (B48.add (B48.add ka0B.absMax ka1B.absMax) exAB).upperBall
    set ryBB := (B48.add (B48.add kb2B.absMax kb3B.absMax) eyBB).upperBall
    set Hpm2 := evalEllHessAff2_48 ctx.sb xpm ymm rx0B ry3B with hHpm2_def
    set Hmp2 := evalEllHessAff2_48 ctx.sb xmm ypm rx1B ry2B with hHmp2_def
    set Hpp2 := evalEllHessAff2_48 ctx.sb xpm ypm rx0B ry2B with hHpp2_def
    set Hmm2 := evalEllHessAff2_48 ctx.sb xmm ymm rx1B ry3B with hHmm2_def
    set H02  := evalEllHessAff2_48 ctx.sb xam ybm rxAB ryBB with hH02_def
    let liftPm := fun a => liftAff2ToAff4 a k0B B48.zero B48.zero k3B ex0B ey3B
    let liftMp := fun a => liftAff2ToAff4 a B48.zero k1B k2B B48.zero ex1B ey2B
    let liftPp := fun a => liftAff2ToAff4 a k0B B48.zero k2B B48.zero ex0B ey2B
    let liftMm := fun a => liftAff2ToAff4 a B48.zero k1B B48.zero k3B ex1B ey3B
    let lift0  := fun a => liftAff2ToAff4 a ka0B ka1B kb2B kb3B exAB eyBB
    set qAa0 := Aff4_48.scale B48.quarter (lift0 H02.1)
    set qAb0 := Aff4_48.scale B48.quarter (lift0 H02.2.1)
    set qBb0 := Aff4_48.scale B48.quarter (lift0 H02.2.2)
    set h00A := Aff4_48.sub (Aff4_48.add (Aff4_48.scale ctx.wOpp (liftPm Hpm2.1)) (Aff4_48.scale ctx.wSam (liftPp Hpp2.1))) qAa0
    set h10A := Aff4_48.neg qAa0
    set h11A := Aff4_48.sub (Aff4_48.add (Aff4_48.scale ctx.wOpp (liftMp Hmp2.1)) (Aff4_48.scale ctx.wSam (liftMm Hmm2.1))) qAa0
    set h20A := Aff4_48.sub (Aff4_48.scale ctx.wSam (liftPp Hpp2.2.1)) qAb0
    set h21A := Aff4_48.sub (Aff4_48.scale ctx.wOpp (liftMp Hmp2.2.1)) qAb0
    set h22A := Aff4_48.sub (Aff4_48.add (Aff4_48.scale ctx.wOpp (liftMp Hmp2.2.2)) (Aff4_48.scale ctx.wSam (liftPp Hpp2.2.2))) qBb0
    set h30A := Aff4_48.sub (Aff4_48.scale ctx.wOpp (liftPm Hpm2.2.1)) qAb0
    set h31A := Aff4_48.sub (Aff4_48.scale ctx.wSam (liftMm Hmm2.2.1)) qAb0
    set h32A := Aff4_48.neg qBb0
    set h33A := Aff4_48.sub (Aff4_48.add (Aff4_48.scale ctx.wOpp (liftPm Hpm2.2.2)) (Aff4_48.scale ctx.wSam (liftMm Hmm2.2.2))) qBb0
    set M : Sym4Aff4_48 :=
      { m00 := Aff4_48.scale (B48.sq r0B) h00A, m10 := Aff4_48.scale (B48.mul r1B r0B) h10A,
        m11 := Aff4_48.scale (B48.sq r1B) h11A, m20 := Aff4_48.scale (B48.mul r2B r0B) h20A,
        m21 := Aff4_48.scale (B48.mul r2B r1B) h21A, m22 := Aff4_48.scale (B48.sq r2B) h22A,
        m30 := Aff4_48.scale (B48.mul r3B r0B) h30A, m31 := Aff4_48.scale (B48.mul r3B r1B) h31A,
        m32 := Aff4_48.scale (B48.mul r3B r2B) h32A, m33 := Aff4_48.scale (B48.sq r3B) h33A }
    set extraPen := B48.add (B48.scalePow2 (sym4Aff4ErrL1 M) (-1)) (B48.mul B48.inv6 (sym4Aff4CubicL1 M))
    -- Extract `.ok = true` for `sym4Aff4ErrL1 M`, `sym4Aff4CubicL1 M`, `k0B..kb3B`, `ex0B..eyBB` from `hchk`!
    have hex_ok : extraPen.ok = true := by
      have h1 := B48_pos_ok hchk
      rw [B48_add_ok, Bool.and_eq_true] at h1
      exact taylor2Lower4DiagCore48_extraPen_ok h1.2
    have hok_ec : (sym4Aff4ErrL1 M).ok = true ∧ (sym4Aff4CubicL1 M).ok = true := by
      have h := hex_ok; dsimp only [extraPen] at h
      rw [B48_add_ok, Bool.and_eq_true, B48_scalePow2_ok, B48_mul_ok, Bool.and_eq_true] at h
      exact ⟨h.1, h.2.2⟩
    obtain ⟨me00, me10, me11, _, _, me22, _, _, _, _⟩ := sym4Aff4ErrL1_ok hok_ec.1
    obtain ⟨mk00, mk10, mk11, _, _, mk22, _, _, mk32, mk33⟩ := sym4Aff4CubicL1_ok hok_ec.2
    -- Extract `k0B..kb3B.ok` and `ex0B..eyBB.ok`:
    have hk0_ok : k0B.ok = true := by
      have h := mk00.1; dsimp only [M, h00A, liftPm, Aff4_48.scale, Aff4_48.sub, Aff4_48.add, liftAff2ToAff4] at h
      simp only [B48_mul_ok, B48_sub_ok, B48_add_ok, Bool.and_eq_true] at h; exact h.2.1.1.2.2
    have hk1_ok : k1B.ok = true := by
      have h := mk11.2.1; dsimp only [M, h11A, liftMp, Aff4_48.scale, Aff4_48.sub, Aff4_48.add, liftAff2ToAff4] at h
      simp only [B48_mul_ok, B48_sub_ok, B48_add_ok, Bool.and_eq_true] at h; exact h.2.1.1.2.2
    have hk2_ok : k2B.ok = true := by
      have h := mk22.2.2.1; dsimp only [M, h22A, liftMp, Aff4_48.scale, Aff4_48.sub, Aff4_48.add, liftAff2ToAff4] at h
      simp only [B48_mul_ok, B48_sub_ok, B48_add_ok, Bool.and_eq_true] at h; exact h.2.1.1.2.2
    have hk3_ok : k3B.ok = true := by
      have h := mk33.2.2.2; dsimp only [M, h33A, liftPm, Aff4_48.scale, Aff4_48.sub, Aff4_48.add, liftAff2ToAff4] at h
      simp only [B48_mul_ok, B48_sub_ok, B48_add_ok, Bool.and_eq_true] at h; exact h.2.1.1.2.2
    have hka0_ok : ka0B.ok = true := by
      have h := mk10.1; dsimp only [M, h10A, qAa0, lift0, Aff4_48.scale, Aff4_48.neg, liftAff2ToAff4] at h
      simp only [B48_mul_ok, B48_neg_ok, Bool.and_eq_true] at h; exact h.2.2.2
    have hka1_ok : ka1B.ok = true := by
      have h := mk10.2.1; dsimp only [M, h10A, qAa0, lift0, Aff4_48.scale, Aff4_48.neg, liftAff2ToAff4] at h
      simp only [B48_mul_ok, B48_neg_ok, Bool.and_eq_true] at h; exact h.2.2.2
    have hkb2_ok : kb2B.ok = true := by
      have h := mk32.2.2.1; dsimp only [M, h32A, qBb0, lift0, Aff4_48.scale, Aff4_48.neg, liftAff2ToAff4] at h
      simp only [B48_mul_ok, B48_neg_ok, Bool.and_eq_true] at h; exact h.2.2.2
    have hkb3_ok : kb3B.ok = true := by
      have h := mk32.2.2.2; dsimp only [M, h32A, qBb0, lift0, Aff4_48.scale, Aff4_48.neg, liftAff2ToAff4] at h
      simp only [B48_mul_ok, B48_neg_ok, Bool.and_eq_true] at h; exact h.2.2.2
    have hex0_ey3_ok : ex0B.ok = true ∧ ey3B.ok = true := by
      have h := me00.2; dsimp only [M, h00A, liftPm, Aff4_48.scale, Aff4_48.sub, Aff4_48.add, liftAff2ToAff4] at h
      simp only [B48_upperBall_ok, B48_mul_ok, B48_add_ok, B48_absMax_ok, Bool.and_eq_true] at h
      exact ⟨h.2.1.1.2.2.1.2, h.2.1.1.2.2.2.2⟩
    have hex1_ey2_ok : ex1B.ok = true ∧ ey2B.ok = true := by
      have h := me11.2; dsimp only [M, h11A, liftMp, Aff4_48.scale, Aff4_48.sub, Aff4_48.add, liftAff2ToAff4] at h
      simp only [B48_upperBall_ok, B48_mul_ok, B48_add_ok, B48_absMax_ok, Bool.and_eq_true] at h
      exact ⟨h.2.1.1.2.2.1.2, h.2.1.1.2.2.2.2⟩
    have hexA_eyB_ok : exAB.ok = true ∧ eyBB.ok = true := by
      have h := me10.2; dsimp only [M, h10A, qAa0, lift0, Aff4_48.scale, Aff4_48.neg, liftAff2ToAff4] at h
      simp only [B48_upperBall_ok, B48_mul_ok, B48_add_ok, B48_absMax_ok, Bool.and_eq_true] at h
      exact ⟨h.2.2.2.1.2, h.2.2.2.2.2⟩
    -- Exact midpoint/radius coordinates and normalized displacement `s ∈ [-1, 1]⁴`:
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
    set r0R := (qToReal b.uph - qToReal b.upl) / 2
    set r1R := (qToReal b.umh - qToReal b.uml) / 2
    set r2R := (qToReal b.vph - qToReal b.vpl) / 2
    set r3R := (qToReal b.vmh - qToReal b.vml) / 2
    have hr0_nn : 0 ≤ r0R := by dsimp [r0R]; linarith only [m1, m2]
    have hr1_nn : 0 ≤ r1R := by dsimp [r1R]; linarith only [m3, m4]
    have hr2_nn : 0 ≤ r2R := by dsimp [r2R]; linarith only [m5, m6]
    have hr3_nn : 0 ≤ r3R := by dsimp [r3R]; linarith only [m7, m8]
    have hr0B : Bmem48 r0B r0R := by
      have h : qToReal (qHalf (qSub b.uph b.upl)) = r0R := by rw [qHalf_toReal (qSub_den_pos duph dupl), qSub_toReal duph dupl]
      rw [← h]; exact Bmem48_qToB48 _
    have hr1B : Bmem48 r1B r1R := by
      have h : qToReal (qHalf (qSub b.umh b.uml)) = r1R := by rw [qHalf_toReal (qSub_den_pos dumh duml), qSub_toReal dumh duml]
      rw [← h]; exact Bmem48_qToB48 _
    have hr2B : Bmem48 r2B r2R := by
      have h : qToReal (qHalf (qSub b.vph b.vpl)) = r2R := by rw [qHalf_toReal (qSub_den_pos dvph dvpl), qSub_toReal dvph dvpl]
      rw [← h]; exact Bmem48_qToB48 _
    have hr3B : Bmem48 r3B r3R := by
      have h : qToReal (qHalf (qSub b.vmh b.vml)) = r3R := by rw [qHalf_toReal (qSub_den_pos dvmh dvml), qSub_toReal dvmh dvml]
      rw [← h]; exact Bmem48_qToB48 _
    have hdiv2 : ∀ {xB : B48} {x : ℝ}, Bmem48 xB x → Bmem48 (B48.scalePow2 xB (-1)) (x / 2) := fun {xB x} hx => by
      have h := Bmem48_scalePow2 hx (-1)
      rwa [show x * (2 : ℝ) ^ (-1 : Int) = x / 2 by norm_num; ring] at h
    have hraB : Bmem48 raB ((r0R + r1R) / 2) := hdiv2 (Bmem48_add hr0B hr1B)
    have hrbB : Bmem48 rbB ((r2R + r3R) / 2) := hdiv2 (Bmem48_add hr2B hr3B)
    set d0 := (a + h) - qToReal upm; set d1 := (a - h) - qToReal umm
    set d2 := (b_ + l) - qToReal vpm; set d3 := (b_ - l) - qToReal vmm
    have hd0 : |d0| ≤ r0R := by rw [abs_le]; dsimp [d0, r0R]; constructor <;> linarith only [m1, m2, hupm_r]
    have hd1 : |d1| ≤ r1R := by rw [abs_le]; dsimp [d1, r1R]; constructor <;> linarith only [m3, m4, humm_r]
    have hd2 : |d2| ≤ r2R := by rw [abs_le]; dsimp [d2, r2R]; constructor <;> linarith only [m5, m6, hvpm_r]
    have hd3 : |d3| ≤ r3R := by rw [abs_le]; dsimp [d3, r3R]; constructor <;> linarith only [m7, m8, hvmm_r]
    have hex_s : ∀ d r : ℝ, 0 ≤ r → |d| ≤ r → ∃ s : ℝ, |s| ≤ 1 ∧ d = r * s := fun d r hr hd => by
      rcases eq_or_lt_of_le hr with rfl | hrp
      · exact ⟨0, by norm_num, by rw [abs_nonpos_iff.mp hd]; ring⟩
      · exact ⟨d / r, by rw [abs_div, abs_of_pos hrp, div_le_one hrp]; exact hd, (mul_div_cancel₀ d hrp.ne').symm⟩
    obtain ⟨s0, hs0, hd0_eq⟩ := hex_s d0 r0R hr0_nn hd0
    obtain ⟨s1, hs1, hd1_eq⟩ := hex_s d1 r1R hr1_nn hd1
    obtain ⟨s2, hs2, hd2_eq⟩ := hex_s d2 r2R hr2_nn hd2
    obtain ⟨s3, hs3, hd3_eq⟩ := hex_s d3 r3R hr3_nn hd3
    set upf := fun t : ℝ => qToReal upm + t * d0
    set umf := fun t : ℝ => qToReal umm + t * d1
    set vpf := fun t : ℝ => qToReal vpm + t * d2
    set vmf := fun t : ℝ => qToReal vmm + t * d3
    set af := fun t : ℝ => (upf t + umf t) / 2
    set bf := fun t : ℝ => (vpf t + vmf t) / 2
    have hinv_hull : ∀ {xlo xhi : B48} {ul uh u : ℝ}, 0 < ul → uh < 1 →
        Bmem48 xlo (gaussInv ul) → Bmem48 xhi (gaussInv uh) → u ∈ Icc ul uh →
        Bmem48 (B48.hull xlo xhi) (gaussInv u) := fun hul huh hlo hhi hu => by
      have h1 := strictMonoOn_gaussInv.monotoneOn ⟨hul, lt_of_le_of_lt (le_trans hu.1 hu.2) huh⟩
        ⟨lt_of_lt_of_le hul hu.1, lt_of_le_of_lt hu.2 huh⟩ hu.1
      have h2 := strictMonoOn_gaussInv.monotoneOn ⟨lt_of_lt_of_le hul hu.1, lt_of_le_of_lt hu.2 huh⟩
        ⟨lt_of_lt_of_le hul (le_trans hu.1 hu.2), huh⟩ hu.2
      exact Bmem48_hull_between hlo hhi h1 h2
    -- Quantile Taylor-2 linearizations + radius bounds for all 6 coordinates!
    set k0R := r0R / gaussPdf (gaussInv (qToReal upm))
    set k1R := r1R / gaussPdf (gaussInv (qToReal umm))
    set k2R := r2R / gaussPdf (gaussInv (qToReal vpm))
    set k3R := r3R / gaussPdf (gaussInv (qToReal vmm))
    set ka0R := (r0R / 2) / gaussPdf (gaussInv (qToReal am))
    set ka1R := (r1R / 2) / gaussPdf (gaussInv (qToReal am))
    set kb2R := (r2R / 2) / gaussPdf (gaussInv (qToReal bm))
    set kb3R := (r3R / 2) / gaussPdf (gaussInv (qToReal bm))
    have hk0B : Bmem48 k0B k0R := Bmem48_div hr0B (Bmem48_gaussPdf hxpm)
    have hk1B : Bmem48 k1B k1R := Bmem48_div hr1B (Bmem48_gaussPdf hxmm)
    have hk2B : Bmem48 k2B k2R := Bmem48_div hr2B (Bmem48_gaussPdf hypm)
    have hk3B : Bmem48 k3B k3R := Bmem48_div hr3B (Bmem48_gaussPdf hymm)
    have hka0B : Bmem48 ka0B ka0R := Bmem48_div (hdiv2 hr0B) (Bmem48_gaussPdf hxam)
    have hka1B : Bmem48 ka1B ka1R := Bmem48_div (hdiv2 hr1B) (Bmem48_gaussPdf hxam)
    have hkb2B : Bmem48 kb2B kb2R := Bmem48_div (hdiv2 hr2B) (Bmem48_gaussPdf hybm)
    have hkb3B : Bmem48 kb3B kb3R := Bmem48_div (hdiv2 hr3B) (Bmem48_gaussPdf hybm)
    have hlin_xp : ∀ t ∈ Icc (0 : ℝ) 1, |gaussInv (upf t) - (gaussInv (qToReal upm) + t * (k0R * s0 + 0 * s1))| ≤ ex0B.ubOf := fun t ht => by
      have h := gaussInv_taylor2_bound (u0 := qToReal upm) (du := d0) pupl0 puph1
        (by linarith only [m1, m2, hupm_r]) (by linarith only [m1, m2, hupm_r])
        (by dsimp [d0]; linarith only [m1]) (by dsimp [d0]; linarith only [m2]) hr0_nn hd0 hr0B
        (fun w hw => hinv_hull pupl0 puph1 hxpl hxph hw) hex0_ey3_ok.1 ht
      rwa [show t * (k0R * s0 + 0 * s1) = t * (d0 / gaussPdf (gaussInv (qToReal upm))) by dsimp [k0R]; rw [hd0_eq]; ring]
    have hlin_xm : ∀ t ∈ Icc (0 : ℝ) 1, |gaussInv (umf t) - (gaussInv (qToReal umm) + t * (0 * s0 + k1R * s1))| ≤ ex1B.ubOf := fun t ht => by
      have h := gaussInv_taylor2_bound (u0 := qToReal umm) (du := d1) puml0 pumh1
        (by linarith only [m3, m4, humm_r]) (by linarith only [m3, m4, humm_r])
        (by dsimp [d1]; linarith only [m3]) (by dsimp [d1]; linarith only [m4]) hr1_nn hd1 hr1B
        (fun w hw => hinv_hull puml0 pumh1 hxml hxmh hw) hex1_ey2_ok.1 ht
      rwa [show t * (0 * s0 + k1R * s1) = t * (d1 / gaussPdf (gaussInv (qToReal umm))) by dsimp [k1R]; rw [hd1_eq]; ring]
    have hlin_yp : ∀ t ∈ Icc (0 : ℝ) 1, |gaussInv (vpf t) - (gaussInv (qToReal vpm) + t * (k2R * s2 + 0 * s3))| ≤ ey2B.ubOf := fun t ht => by
      have h := gaussInv_taylor2_bound (u0 := qToReal vpm) (du := d2) pvpl0 pvph1
        (by linarith only [m5, m6, hvpm_r]) (by linarith only [m5, m6, hvpm_r])
        (by dsimp [d2]; linarith only [m5]) (by dsimp [d2]; linarith only [m6]) hr2_nn hd2 hr2B
        (fun w hw => hinv_hull pvpl0 pvph1 hypl hyph hw) hex1_ey2_ok.2 ht
      rwa [show t * (k2R * s2 + 0 * s3) = t * (d2 / gaussPdf (gaussInv (qToReal vpm))) by dsimp [k2R]; rw [hd2_eq]; ring]
    have hlin_ym : ∀ t ∈ Icc (0 : ℝ) 1, |gaussInv (vmf t) - (gaussInv (qToReal vmm) + t * (0 * s2 + k3R * s3))| ≤ ey3B.ubOf := fun t ht => by
      have h := gaussInv_taylor2_bound (u0 := qToReal vmm) (du := d3) pvml0 pvmh1
        (by linarith only [m7, m8, hvmm_r]) (by linarith only [m7, m8, hvmm_r])
        (by dsimp [d3]; linarith only [m7]) (by dsimp [d3]; linarith only [m8]) hr3_nn hd3 hr3B
        (fun w hw => hinv_hull pvml0 pvmh1 hyml hymh hw) hex0_ey3_ok.2 ht
      rwa [show t * (0 * s2 + k3R * s3) = t * (d3 / gaussPdf (gaussInv (qToReal vmm))) by dsimp [k3R]; rw [hd3_eq]; ring]
    have haf_eq : ∀ t, af t = qToReal am + t * ((d0 + d1) / 2) := fun t => by dsimp [af, upf, umf]; rw [ham_r]; ring
    have hbf_eq : ∀ t, bf t = qToReal bm + t * ((d2 + d3) / 2) := fun t => by dsimp [bf, vpf, vmf]; rw [hbm_r]; ring
    have hlin_a : ∀ t ∈ Icc (0 : ℝ) 1, |gaussInv (af t) - (gaussInv (qToReal am) + t * (ka0R * s0 + ka1R * s1))| ≤ exAB.ubOf := fun t ht => by
      rw [haf_eq t]
      have hda_abs : |(d0 + d1) / 2| ≤ (r0R + r1R) / 2 := by
        rw [abs_div, abs_two]
        exact div_le_div_of_nonneg_right (le_trans (abs_add_le d0 d1) (add_le_add hd0 hd1)) two_pos.le
      have h := gaussInv_taylor2_bound (u0 := qToReal am) (du := (d0 + d1) / 2) pal0 pah1
        (by linarith only [m1, m2, m3, m4, hupm_r, humm_r, ham_r, hal_r])
        (by linarith only [m1, m2, m3, m4, hupm_r, humm_r, ham_r, hah_r])
        (by dsimp [d0, d1]; linarith only [m1, m3, ham_r, hal_r])
        (by dsimp [d0, d1]; linarith only [m2, m4, ham_r, hah_r])
        (by linarith only [hr0_nn, hr1_nn]) hda_abs hraB
        (fun w hw => hinv_hull pal0 pah1 hxal hxah hw) hexA_eyB_ok.1 ht
      rwa [show t * (ka0R * s0 + ka1R * s1) = t * (((d0 + d1) / 2) / gaussPdf (gaussInv (qToReal am))) by
        dsimp [ka0R, ka1R]; rw [hd0_eq, hd1_eq]; ring]
    have hlin_b : ∀ t ∈ Icc (0 : ℝ) 1, |gaussInv (bf t) - (gaussInv (qToReal bm) + t * (kb2R * s2 + kb3R * s3))| ≤ eyBB.ubOf := fun t ht => by
      rw [hbf_eq t]
      have hdb_abs : |(d2 + d3) / 2| ≤ (r2R + r3R) / 2 := by
        rw [abs_div, abs_two]
        exact div_le_div_of_nonneg_right (le_trans (abs_add_le d2 d3) (add_le_add hd2 hd3)) two_pos.le
      have h := gaussInv_taylor2_bound (u0 := qToReal bm) (du := (d2 + d3) / 2) pbl0 pbh1
        (by linarith only [m5, m6, m7, m8, hvpm_r, hvmm_r, hbm_r, hbl_r])
        (by linarith only [m5, m6, m7, m8, hvpm_r, hvmm_r, hbm_r, hbh_r])
        (by dsimp [d2, d3]; linarith only [m5, m7, hbm_r, hbl_r])
        (by dsimp [d2, d3]; linarith only [m6, m8, hbm_r, hbh_r])
        (by linarith only [hr2_nn, hr3_nn]) hdb_abs hrbB
        (fun w hw => hinv_hull pbl0 pbh1 hybl hybh hw) hexA_eyB_ok.2 ht
      rwa [show t * (kb2R * s2 + kb3R * s3) = t * (((d2 + d3) / 2) / gaussPdf (gaussInv (qToReal bm))) by
        dsimp [kb2R, kb3R]; rw [hd2_eq, hd3_eq]; ring]
    -- Radius bounds `|x(t) - x_m| ≤ rxB.ubOf` and `0 ≤ rxB.ubOf`:
    have hrad1 : ∀ {kB exB : B48} {kR x0 s : ℝ} {xf : ℝ → ℝ},
        Bmem48 kB kR → kB.ok = true → exB.ok = true → |s| ≤ 1 →
        (∀ t ∈ Icc (0 : ℝ) 1, |xf t - (x0 + t * (kR * s))| ≤ exB.ubOf) →
        ∀ t ∈ Icc (0 : ℝ) 1, |xf t - x0| ≤ (B48.add kB.absMax exB).upperBall.ubOf := fun {kB exB kR x0 s xf} hkB hk_ok hex_ok hs hlin t ht => by
      have h1 : |xf t - x0| ≤ kB.absMax.mid + exB.ubOf := by
        rw [show xf t - x0 = t * (kR * s) + (xf t - (x0 + t * (kR * s))) by ring]
        have htk : |t * (kR * s)| ≤ kB.absMax.mid := by
          rw [abs_mul, abs_mul, abs_of_nonneg ht.1]
          have hks : |kR| * |s| ≤ kB.absMax.mid := by
            calc |kR| * |s| ≤ kB.absMax.mid * 1 := mul_le_mul (B48_abs_le_absMax_mid hkB hk_ok) hs (abs_nonneg _) (B48_absMax_mid_nonneg _)
              _ = kB.absMax.mid := mul_one _
          nlinarith only [ht.1, ht.2, hks, B48_absMax_mid_nonneg kB, abs_nonneg kR, abs_nonneg s]
        exact le_trans (abs_add_le _ _) (add_le_add htk (hlin t ht))
      have hub := B48_le_ubOf_of_Bmem48 (Bmem48_add (Bmem48_absMax kB) (Bmem48_self_ubOf exB))
        (by rw [B48_add_ok, B48_absMax_ok]; simp [hk_ok, hex_ok])
      rw [B48_ubOf_upperBall]; exact le_trans h1 hub
    have hrad2 : ∀ {kaB kbB exB : B48} {kaR kbR x0 sa sb : ℝ} {xf : ℝ → ℝ},
        Bmem48 kaB kaR → Bmem48 kbB kbR → kaB.ok = true → kbB.ok = true → exB.ok = true → |sa| ≤ 1 → |sb| ≤ 1 →
        (∀ t ∈ Icc (0 : ℝ) 1, |xf t - (x0 + t * (kaR * sa + kbR * sb))| ≤ exB.ubOf) →
        ∀ t ∈ Icc (0 : ℝ) 1, |xf t - x0| ≤ (B48.add (B48.add kaB.absMax kbB.absMax) exB).upperBall.ubOf :=
        fun {kaB kbB exB kaR kbR x0 sa sb xf} hka hkb hka_ok hkb_ok hex_ok hsa hsb hlin t ht => by
      have h1 : |xf t - x0| ≤ (kaB.absMax.mid + kbB.absMax.mid) + exB.ubOf := by
        rw [show xf t - x0 = t * (kaR * sa + kbR * sb) + (xf t - (x0 + t * (kaR * sa + kbR * sb))) by ring]
        have htk : |t * (kaR * sa + kbR * sb)| ≤ kaB.absMax.mid + kbB.absMax.mid := by
          rw [abs_mul, abs_of_nonneg ht.1]
          have hsum_k : |kaR * sa + kbR * sb| ≤ kaB.absMax.mid + kbB.absMax.mid := by
            have ha := mul_le_mul (B48_abs_le_absMax_mid hka hka_ok) hsa (abs_nonneg _) (B48_absMax_mid_nonneg _)
            have hb := mul_le_mul (B48_abs_le_absMax_mid hkb hkb_ok) hsb (abs_nonneg _) (B48_absMax_mid_nonneg _)
            rw [mul_one] at ha hb
            exact le_trans (abs_add_le _ _) (by rw [abs_mul, abs_mul]; exact add_le_add ha hb)
          nlinarith only [ht.1, ht.2, hsum_k, abs_nonneg (kaR * sa + kbR * sb)]
        exact le_trans (abs_add_le _ _) (add_le_add htk (hlin t ht))
      have hub := B48_le_ubOf_of_Bmem48
        (Bmem48_add (Bmem48_add (Bmem48_absMax kaB) (Bmem48_absMax kbB)) (Bmem48_self_ubOf exB))
        (by simp only [B48_add_ok, B48_absMax_ok, Bool.and_eq_true]; exact ⟨⟨hka_ok, hkb_ok⟩, hex_ok⟩)
      rw [B48_ubOf_upperBall]; exact le_trans h1 hub
    have hrad_xp : ∀ t ∈ Icc (0 : ℝ) 1, |gaussInv (upf t) - gaussInv (qToReal upm)| ≤ rx0B.ubOf :=
      hrad1 hk0B hk0_ok hex0_ey3_ok.1 hs0 (fun t ht => by simpa [zero_mul, add_zero] using hlin_xp t ht)
    have hrad_xm : ∀ t ∈ Icc (0 : ℝ) 1, |gaussInv (umf t) - gaussInv (qToReal umm)| ≤ rx1B.ubOf :=
      hrad1 hk1B hk1_ok hex1_ey2_ok.1 hs1 (fun t ht => by simpa [zero_mul, zero_add] using hlin_xm t ht)
    have hrad_yp : ∀ t ∈ Icc (0 : ℝ) 1, |gaussInv (vpf t) - gaussInv (qToReal vpm)| ≤ ry2B.ubOf :=
      hrad1 hk2B hk2_ok hex1_ey2_ok.2 hs2 (fun t ht => by simpa [zero_mul, add_zero] using hlin_yp t ht)
    have hrad_ym : ∀ t ∈ Icc (0 : ℝ) 1, |gaussInv (vmf t) - gaussInv (qToReal vmm)| ≤ ry3B.ubOf :=
      hrad1 hk3B hk3_ok hex0_ey3_ok.2 hs3 (fun t ht => by simpa [zero_mul, zero_add] using hlin_ym t ht)
    have hrad_a : ∀ t ∈ Icc (0 : ℝ) 1, |gaussInv (af t) - gaussInv (qToReal am)| ≤ rxAB.ubOf :=
      hrad2 hka0B hka1B hka0_ok hka1_ok hexA_eyB_ok.1 hs0 hs1 hlin_a
    have hrad_b : ∀ t ∈ Icc (0 : ℝ) 1, |gaussInv (bf t) - gaussInv (qToReal bm)| ≤ ryBB.ubOf :=
      hrad2 hkb2B hkb3B hkb2_ok hkb3_ok hexA_eyB_ok.2 hs2 hs3 hlin_b
    have hrx0_nn : 0 ≤ rx0B.ubOf := le_trans (abs_nonneg _) (hrad_xp 0 ⟨le_rfl, zero_le_one⟩)
    have hrx1_nn : 0 ≤ rx1B.ubOf := le_trans (abs_nonneg _) (hrad_xm 0 ⟨le_rfl, zero_le_one⟩)
    have hry2_nn : 0 ≤ ry2B.ubOf := le_trans (abs_nonneg _) (hrad_yp 0 ⟨le_rfl, zero_le_one⟩)
    have hry3_nn : 0 ≤ ry3B.ubOf := le_trans (abs_nonneg _) (hrad_ym 0 ⟨le_rfl, zero_le_one⟩)
    have hrxA_nn : 0 ≤ rxAB.ubOf := le_trans (abs_nonneg _) (hrad_a 0 ⟨le_rfl, zero_le_one⟩)
    have hryB_nn : 0 ≤ ryBB.ubOf := le_trans (abs_nonneg _) (hrad_b 0 ⟨le_rfl, zero_le_one⟩)
    -- Apply `Aff2_evalEllHessAff2_48_eq` to all 5 corners, clear `Hpm2..H02` bodies to prevent `whnf` unfolding, and lift to `Aff4Mem`!
    obtain ⟨hPm_aa2, hPm_ab2, hPm_bb2⟩ := Aff2_evalEllHessAff2_48_eq hc.hsp hc.hsb hxpm hymm (Bmem48_self_ubOf rx0B) (Bmem48_self_ubOf ry3B) hrx0_nn hry3_nn hHpm2_def
    obtain ⟨hMp_aa2, hMp_ab2, hMp_bb2⟩ := Aff2_evalEllHessAff2_48_eq hc.hsp hc.hsb hxmm hypm (Bmem48_self_ubOf rx1B) (Bmem48_self_ubOf ry2B) hrx1_nn hry2_nn hHmp2_def
    obtain ⟨hPp_aa2, hPp_ab2, hPp_bb2⟩ := Aff2_evalEllHessAff2_48_eq hc.hsp hc.hsb hxpm hypm (Bmem48_self_ubOf rx0B) (Bmem48_self_ubOf ry2B) hrx0_nn hry2_nn hHpp2_def
    obtain ⟨hMm_aa2, hMm_ab2, hMm_bb2⟩ := Aff2_evalEllHessAff2_48_eq hc.hsp hc.hsb hxmm hymm (Bmem48_self_ubOf rx1B) (Bmem48_self_ubOf ry3B) hrx1_nn hry3_nn hHmm2_def
    obtain ⟨h0_aa2,  h0_ab2,  h0_bb2⟩  := Aff2_evalEllHessAff2_48_eq hc.hsp hc.hsb hxam hybm (Bmem48_self_ubOf rxAB) (Bmem48_self_ubOf ryBB) hrxA_nn hryB_nn hH02_def
    clear hHpm2_def hHmp2_def hHpp2_def hHmm2_def hH02_def
    clear_value Hpm2 Hmp2 Hpp2 Hmm2 H02
    let cFaa := fun u v : ℝ => sp.c_ell * ((gaussPdf2 (-ellRho sp (gaussInv u) (gaussInv v)) (gaussInv u) (gaussInv v) / gaussPdf (gaussInv u) ^ 2) * ellAtilde sp (gaussInv u) (gaussInv v))
    let cFab := fun u v : ℝ => sp.c_ell * ((gaussPdf2 (-ellRho sp (gaussInv u) (gaussInv v)) (gaussInv u) (gaussInv v) / (gaussPdf (gaussInv u) * gaussPdf (gaussInv v))) * ellCtilde sp (gaussInv u) (gaussInv v))
    let cFbb := fun u v : ℝ => sp.c_ell * ((gaussPdf2 (-ellRho sp (gaussInv u) (gaussInv v)) (gaussInv u) (gaussInv v) / gaussPdf (gaussInv v) ^ 2) * ellBtilde sp (gaussInv u) (gaussInv v))
    have hPm_aa4 : Aff4Mem s0 s1 s2 s3 (liftPm Hpm2.1) (fun t => cFaa (upf t) (vmf t)) :=
      liftAff2ToAff4_sound (xf := fun t => gaussInv (upf t)) (yf := fun t => gaussInv (vmf t)) hPm_aa2 hk0B Bmem48_zero Bmem48_zero hk3B hlin_xp hlin_ym hrad_xp hrad_ym
    have hPm_ab4 : Aff4Mem s0 s1 s2 s3 (liftPm Hpm2.2.1) (fun t => cFab (upf t) (vmf t)) :=
      liftAff2ToAff4_sound (xf := fun t => gaussInv (upf t)) (yf := fun t => gaussInv (vmf t)) hPm_ab2 hk0B Bmem48_zero Bmem48_zero hk3B hlin_xp hlin_ym hrad_xp hrad_ym
    have hPm_bb4 : Aff4Mem s0 s1 s2 s3 (liftPm Hpm2.2.2) (fun t => cFbb (upf t) (vmf t)) :=
      liftAff2ToAff4_sound (xf := fun t => gaussInv (upf t)) (yf := fun t => gaussInv (vmf t)) hPm_bb2 hk0B Bmem48_zero Bmem48_zero hk3B hlin_xp hlin_ym hrad_xp hrad_ym
    have hMp_aa4 : Aff4Mem s0 s1 s2 s3 (liftMp Hmp2.1) (fun t => cFaa (umf t) (vpf t)) :=
      liftAff2ToAff4_sound (xf := fun t => gaussInv (umf t)) (yf := fun t => gaussInv (vpf t)) hMp_aa2 Bmem48_zero hk1B hk2B Bmem48_zero hlin_xm hlin_yp hrad_xm hrad_yp
    have hMp_ab4 : Aff4Mem s0 s1 s2 s3 (liftMp Hmp2.2.1) (fun t => cFab (umf t) (vpf t)) :=
      liftAff2ToAff4_sound (xf := fun t => gaussInv (umf t)) (yf := fun t => gaussInv (vpf t)) hMp_ab2 Bmem48_zero hk1B hk2B Bmem48_zero hlin_xm hlin_yp hrad_xm hrad_yp
    have hMp_bb4 : Aff4Mem s0 s1 s2 s3 (liftMp Hmp2.2.2) (fun t => cFbb (umf t) (vpf t)) :=
      liftAff2ToAff4_sound (xf := fun t => gaussInv (umf t)) (yf := fun t => gaussInv (vpf t)) hMp_bb2 Bmem48_zero hk1B hk2B Bmem48_zero hlin_xm hlin_yp hrad_xm hrad_yp
    have hPp_aa4 : Aff4Mem s0 s1 s2 s3 (liftPp Hpp2.1) (fun t => cFaa (upf t) (vpf t)) :=
      liftAff2ToAff4_sound (xf := fun t => gaussInv (upf t)) (yf := fun t => gaussInv (vpf t)) hPp_aa2 hk0B Bmem48_zero hk2B Bmem48_zero hlin_xp hlin_yp hrad_xp hrad_yp
    have hPp_ab4 : Aff4Mem s0 s1 s2 s3 (liftPp Hpp2.2.1) (fun t => cFab (upf t) (vpf t)) :=
      liftAff2ToAff4_sound (xf := fun t => gaussInv (upf t)) (yf := fun t => gaussInv (vpf t)) hPp_ab2 hk0B Bmem48_zero hk2B Bmem48_zero hlin_xp hlin_yp hrad_xp hrad_yp
    have hPp_bb4 : Aff4Mem s0 s1 s2 s3 (liftPp Hpp2.2.2) (fun t => cFbb (upf t) (vpf t)) :=
      liftAff2ToAff4_sound (xf := fun t => gaussInv (upf t)) (yf := fun t => gaussInv (vpf t)) hPp_bb2 hk0B Bmem48_zero hk2B Bmem48_zero hlin_xp hlin_yp hrad_xp hrad_yp
    have hMm_aa4 : Aff4Mem s0 s1 s2 s3 (liftMm Hmm2.1) (fun t => cFaa (umf t) (vmf t)) :=
      liftAff2ToAff4_sound (xf := fun t => gaussInv (umf t)) (yf := fun t => gaussInv (vmf t)) hMm_aa2 Bmem48_zero hk1B Bmem48_zero hk3B hlin_xm hlin_ym hrad_xm hrad_ym
    have hMm_ab4 : Aff4Mem s0 s1 s2 s3 (liftMm Hmm2.2.1) (fun t => cFab (umf t) (vmf t)) :=
      liftAff2ToAff4_sound (xf := fun t => gaussInv (umf t)) (yf := fun t => gaussInv (vmf t)) hMm_ab2 Bmem48_zero hk1B Bmem48_zero hk3B hlin_xm hlin_ym hrad_xm hrad_ym
    have hMm_bb4 : Aff4Mem s0 s1 s2 s3 (liftMm Hmm2.2.2) (fun t => cFbb (umf t) (vmf t)) :=
      liftAff2ToAff4_sound (xf := fun t => gaussInv (umf t)) (yf := fun t => gaussInv (vmf t)) hMm_bb2 Bmem48_zero hk1B Bmem48_zero hk3B hlin_xm hlin_ym hrad_xm hrad_ym
    have h0_aa4 : Aff4Mem s0 s1 s2 s3 qAa0 (fun t => (1 / 4) * cFaa (af t) (bf t)) :=
      Aff4_scale_sound Bmem48_quarter (liftAff2ToAff4_sound (xf := fun t => gaussInv (af t)) (yf := fun t => gaussInv (bf t)) h0_aa2 hka0B hka1B hkb2B hkb3B hlin_a hlin_b hrad_a hrad_b)
    have h0_ab4 : Aff4Mem s0 s1 s2 s3 qAb0 (fun t => (1 / 4) * cFab (af t) (bf t)) :=
      Aff4_scale_sound Bmem48_quarter (liftAff2ToAff4_sound (xf := fun t => gaussInv (af t)) (yf := fun t => gaussInv (bf t)) h0_ab2 hka0B hka1B hkb2B hkb3B hlin_a hlin_b hrad_a hrad_b)
    have h0_bb4 : Aff4Mem s0 s1 s2 s3 qBb0 (fun t => (1 / 4) * cFbb (af t) (bf t)) :=
      Aff4_scale_sound Bmem48_quarter (liftAff2ToAff4_sound (xf := fun t => gaussInv (af t)) (yf := fun t => gaussInv (bf t)) h0_bb2 hka0B hka1B hkb2B hkb3B hlin_a hlin_b hrad_a hrad_b)
    -- Assemble all 10 `Aff4Mem` enclosures for `S_ij(t) = r_i r_j H_ij(t)`!
    have hM00 := Aff4_scale_sound (Bmem48_sq hr0B) (Aff4_sub_sound (Aff4_add_sound (Aff4_scale_sound hc.hwOpp hPm_aa4) (Aff4_scale_sound hc.hwSam hPp_aa4)) h0_aa4)
    have hM10 := Aff4_scale_sound (Bmem48_mul hr1B hr0B) (Aff4_neg_sound h0_aa4)
    have hM11 := Aff4_scale_sound (Bmem48_sq hr1B) (Aff4_sub_sound (Aff4_add_sound (Aff4_scale_sound hc.hwOpp hMp_aa4) (Aff4_scale_sound hc.hwSam hMm_aa4)) h0_aa4)
    have hM20 := Aff4_scale_sound (Bmem48_mul hr2B hr0B) (Aff4_sub_sound (Aff4_scale_sound hc.hwSam hPp_ab4) h0_ab4)
    have hM21 := Aff4_scale_sound (Bmem48_mul hr2B hr1B) (Aff4_sub_sound (Aff4_scale_sound hc.hwOpp hMp_ab4) h0_ab4)
    have hM22 := Aff4_scale_sound (Bmem48_sq hr2B) (Aff4_sub_sound (Aff4_add_sound (Aff4_scale_sound hc.hwOpp hMp_bb4) (Aff4_scale_sound hc.hwSam hPp_bb4)) h0_bb4)
    have hM30 := Aff4_scale_sound (Bmem48_mul hr3B hr0B) (Aff4_sub_sound (Aff4_scale_sound hc.hwOpp hPm_ab4) h0_ab4)
    have hM31 := Aff4_scale_sound (Bmem48_mul hr3B hr1B) (Aff4_sub_sound (Aff4_scale_sound hc.hwSam hMm_ab4) h0_ab4)
    have hM32 := Aff4_scale_sound (Bmem48_mul hr3B hr2B) (Aff4_neg_sound h0_bb4)
    have hM33 := Aff4_scale_sound (Bmem48_sq hr3B) (Aff4_sub_sound (Aff4_add_sound (Aff4_scale_sound hc.hwOpp hPm_bb4) (Aff4_scale_sound hc.hwSam hMm_bb4)) h0_bb4)
    -- Build smooth surrogate `φ(t)` and apply `taylor2_integral_Icc`!
    set wPpR := (1 - sp.c_ell) * wS * qToReal aPp
    set wPmR := (1 - sp.c_ell) * wO * qToReal aPm
    set wMpR := (1 - sp.c_ell) * wO * qToReal aMp
    let φ : ℝ → ℝ := fun t =>
      sp.c_ell * (wO * (ellF sp (upf t) (vmf t) + ellF sp (umf t) (vpf t)) +
                  wS * (ellF sp (upf t) (vpf t) + ellF sp (umf t) (vmf t)) - ellF sp (af t) (bf t)) +
      (wPpR * (upf t + vpf t - 1) + wPmR * (upf t + vmf t - 1) + wMpR * (umf t + vpf t - 1))
    have hφ1_le : φ 1 ≤ wO * (ellPhiHat sp (a + h) (b_ - l) + ellPhiHat sp (a - h) (b_ + l)) +
        wS * (ellPhiHat sp (a + h) (b_ + l) + ellPhiHat sp (a - h) (b_ - l)) - ellPhiHat sp a b_ := by
      have hu1 : upf 1 = a + h := by dsimp [upf, d0]; ring
      have hu2 : umf 1 = a - h := by dsimp [umf, d1]; ring
      have hv1 : vpf 1 = b_ + l := by dsimp [vpf, d2]; ring
      have hv2 : vmf 1 = b_ - l := by dsimp [vmf, d3]; ring
      have ha1 : af 1 = a := by dsimp [af]; rw [hu1, hu2]; ring
      have hb1 : bf 1 = b_ := by dsimp [bf]; rw [hv1, hv2]; ring
      dsimp [φ]; rw [hu1, hu2, hv1, hv2, ha1, hb1]; unfold ellPhiHat
      have hm_ab : max (0 : ℝ) (a + b_ - 1) = 0 := max_eq_left (by linarith only [hsum])
      have hm_mm : 0 ≤ max (0 : ℝ) (a - h + (b_ - l) - 1) := le_max_left _ _
      have hlin_le : ∀ α s : ℝ, α ∈ Icc (0 : ℝ) 1 → α * s ≤ max 0 s := fun α s hα => by
        rcases le_total 0 s with hs | hs
        · rw [max_eq_right hs]; nlinarith only [hα.2, hs]
        · rw [max_eq_left hs]; nlinarith only [hα.1, hs]
      have hc0_nn : 0 ≤ 1 - sp.c_ell := by linarith only [hc.hsp.c_lt_one]
      have h1' := mul_le_mul_of_nonneg_left (hlin_le (qToReal aPp) (a + h + (b_ + l) - 1) haPp) (mul_nonneg hc0_nn hwS.le)
      have h2' := mul_le_mul_of_nonneg_left (hlin_le (qToReal aPm) (a + h + (b_ - l) - 1) haPm) (mul_nonneg hc0_nn hwO.le)
      have h3' := mul_le_mul_of_nonneg_left (hlin_le (qToReal aMp) (a - h + (b_ + l) - 1) haMp) (mul_nonneg hc0_nn hwO.le)
      have h4' := mul_nonneg (mul_nonneg hc0_nn hwS.le) hm_mm
      rw [hm_ab]; dsimp [wPpR, wPmR, wMpR]; linarith only [h1', h2', h3', h4']
    have ht_open : ∀ t ∈ Icc (0 : ℝ) 1,
        upf t ∈ Ioo (0 : ℝ) 1 ∧ umf t ∈ Ioo (0 : ℝ) 1 ∧ vpf t ∈ Ioo (0 : ℝ) 1 ∧
        vmf t ∈ Ioo (0 : ℝ) 1 ∧ af t ∈ Ioo (0 : ℝ) 1 ∧ bf t ∈ Ioo (0 : ℝ) 1 := fun t ht => by
      have h1 : upf t ∈ Icc (qToReal b.upl) (qToReal b.uph) :=
        ⟨by dsimp [upf, d0]; nlinarith only [m1, m2, hupm_r, ht.1, ht.2], by dsimp [upf, d0]; nlinarith only [m1, m2, hupm_r, ht.1, ht.2]⟩
      have h2 : umf t ∈ Icc (qToReal b.uml) (qToReal b.umh) :=
        ⟨by dsimp [umf, d1]; nlinarith only [m3, m4, humm_r, ht.1, ht.2], by dsimp [umf, d1]; nlinarith only [m3, m4, humm_r, ht.1, ht.2]⟩
      have h3 : vpf t ∈ Icc (qToReal b.vpl) (qToReal b.vph) :=
        ⟨by dsimp [vpf, d2]; nlinarith only [m5, m6, hvpm_r, ht.1, ht.2], by dsimp [vpf, d2]; nlinarith only [m5, m6, hvpm_r, ht.1, ht.2]⟩
      have h4 : vmf t ∈ Icc (qToReal b.vml) (qToReal b.vmh) :=
        ⟨by dsimp [vmf, d3]; nlinarith only [m7, m8, hvmm_r, ht.1, ht.2], by dsimp [vmf, d3]; nlinarith only [m7, m8, hvmm_r, ht.1, ht.2]⟩
      exact ⟨⟨lt_of_lt_of_le pupl0 h1.1, lt_of_le_of_lt h1.2 puph1⟩,
        ⟨lt_of_lt_of_le puml0 h2.1, lt_of_le_of_lt h2.2 pumh1⟩,
        ⟨lt_of_lt_of_le pvpl0 h3.1, lt_of_le_of_lt h3.2 pvph1⟩,
        ⟨lt_of_lt_of_le pvml0 h4.1, lt_of_le_of_lt h4.2 pvmh1⟩,
        ⟨lt_of_lt_of_le pal0 (by dsimp [af]; linarith only [h1.1, h2.1, hal_r]),
         lt_of_le_of_lt (by dsimp [af]; linarith only [h1.2, h2.2, hah_r]) pah1⟩,
        ⟨lt_of_lt_of_le pbl0 (by dsimp [bf]; linarith only [h3.1, h4.1, hbl_r]),
         lt_of_le_of_lt (by dsimp [bf]; linarith only [h3.2, h4.2, hbh_r]) pbh1⟩⟩
    let φ' : ℝ → ℝ := fun t =>
      (sp.c_ell * (wO * ellFa sp (upf t) (vmf t) + wS * ellFa sp (upf t) (vpf t) - ellFa sp (af t) (bf t) / 2) + wPpR + wPmR) * d0 +
      (sp.c_ell * (wO * ellFa sp (umf t) (vpf t) + wS * ellFa sp (umf t) (vmf t) - ellFa sp (af t) (bf t) / 2) + wMpR) * d1 +
      (sp.c_ell * (wO * ellFb sp (umf t) (vpf t) + wS * ellFb sp (upf t) (vpf t) - ellFb sp (af t) (bf t) / 2) + wPpR + wMpR) * d2 +
      (sp.c_ell * (wO * ellFb sp (upf t) (vmf t) + wS * ellFb sp (umf t) (vmf t) - ellFb sp (af t) (bf t) / 2) + wPmR) * d3
    let φ'' : ℝ → ℝ := fun t =>
      quad4
        (r0R ^ 2 * (wO * cFaa (upf t) (vmf t) + wS * cFaa (upf t) (vpf t) - (1 / 4) * cFaa (af t) (bf t)))
        (r1R * r0R * -((1 / 4) * cFaa (af t) (bf t)))
        (r1R ^ 2 * (wO * cFaa (umf t) (vpf t) + wS * cFaa (umf t) (vmf t) - (1 / 4) * cFaa (af t) (bf t)))
        (r2R * r0R * (wS * cFab (upf t) (vpf t) - (1 / 4) * cFab (af t) (bf t)))
        (r2R * r1R * (wO * cFab (umf t) (vpf t) - (1 / 4) * cFab (af t) (bf t)))
        (r2R ^ 2 * (wO * cFbb (umf t) (vpf t) + wS * cFbb (upf t) (vpf t) - (1 / 4) * cFbb (af t) (bf t)))
        (r3R * r0R * (wO * cFab (upf t) (vmf t) - (1 / 4) * cFab (af t) (bf t)))
        (r3R * r1R * (wS * cFab (umf t) (vmf t) - (1 / 4) * cFab (af t) (bf t)))
        (r3R * r2R * -((1 / 4) * cFbb (af t) (bf t)))
        (r3R ^ 2 * (wO * cFbb (upf t) (vmf t) + wS * cFbb (umf t) (vmf t) - (1 / 4) * cFbb (af t) (bf t)))
        s0 s1 s2 s3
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
      exact (((e0.add e1).add e2).add e3).congr_deriv (by dsimp [φ'', quad4, cFaa, cFab, cFbb]; rw [hd0_eq, hd1_eq, hd2_eq, hd3_eq]; ring)
    have hφ''_cont : ContinuousOn φ'' (Icc 0 1) := fun t ht => by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ht_open t ht
      have cPm := continuousAt_cFhess_comp hc.hsp (hdu0 t).continuousAt (hdu3 t).continuousAt h1 h4
      have cMp := continuousAt_cFhess_comp hc.hsp (hdu1 t).continuousAt (hdu2 t).continuousAt h2 h3
      have cPp := continuousAt_cFhess_comp hc.hsp (hdu0 t).continuousAt (hdu2 t).continuousAt h1 h3
      have cMm := continuousAt_cFhess_comp hc.hsp (hdu1 t).continuousAt (hdu3 t).continuousAt h2 h4
      have c0  := continuousAt_cFhess_comp hc.hsp (hda t).continuousAt (hdb t).continuousAt h5 h6
      have hc00 : ContinuousAt (fun τ => r0R ^ 2 * (wO * cFaa (upf τ) (vmf τ) + wS * cFaa (upf τ) (vpf τ) - (1 / 4) * cFaa (af τ) (bf τ))) t :=
        continuousAt_const.mul (((continuousAt_const.mul cPm.1).add (continuousAt_const.mul cPp.1)).sub (continuousAt_const.mul c0.1))
      have hc10 : ContinuousAt (fun τ => r1R * r0R * -((1 / 4) * cFaa (af τ) (bf τ))) t :=
        continuousAt_const.mul (continuousAt_const.mul c0.1).neg
      have hc11 : ContinuousAt (fun τ => r1R ^ 2 * (wO * cFaa (umf τ) (vpf τ) + wS * cFaa (umf τ) (vmf τ) - (1 / 4) * cFaa (af τ) (bf τ))) t :=
        continuousAt_const.mul (((continuousAt_const.mul cMp.1).add (continuousAt_const.mul cMm.1)).sub (continuousAt_const.mul c0.1))
      have hc20 : ContinuousAt (fun τ => r2R * r0R * (wS * cFab (upf τ) (vpf τ) - (1 / 4) * cFab (af τ) (bf τ))) t :=
        continuousAt_const.mul ((continuousAt_const.mul cPp.2.1).sub (continuousAt_const.mul c0.2.1))
      have hc21 : ContinuousAt (fun τ => r2R * r1R * (wO * cFab (umf τ) (vpf τ) - (1 / 4) * cFab (af τ) (bf τ))) t :=
        continuousAt_const.mul ((continuousAt_const.mul cMp.2.1).sub (continuousAt_const.mul c0.2.1))
      have hc22 : ContinuousAt (fun τ => r2R ^ 2 * (wO * cFbb (umf τ) (vpf τ) + wS * cFbb (upf τ) (vpf τ) - (1 / 4) * cFbb (af τ) (bf τ))) t :=
        continuousAt_const.mul (((continuousAt_const.mul cMp.2.2).add (continuousAt_const.mul cPp.2.2)).sub (continuousAt_const.mul c0.2.2))
      have hc30 : ContinuousAt (fun τ => r3R * r0R * (wO * cFab (upf τ) (vmf τ) - (1 / 4) * cFab (af τ) (bf τ))) t :=
        continuousAt_const.mul ((continuousAt_const.mul cPm.2.1).sub (continuousAt_const.mul c0.2.1))
      have hc31 : ContinuousAt (fun τ => r3R * r1R * (wS * cFab (umf τ) (vmf τ) - (1 / 4) * cFab (af τ) (bf τ))) t :=
        continuousAt_const.mul ((continuousAt_const.mul cMm.2.1).sub (continuousAt_const.mul c0.2.1))
      have hc32 : ContinuousAt (fun τ => r3R * r2R * -((1 / 4) * cFbb (af τ) (bf τ))) t :=
        continuousAt_const.mul (continuousAt_const.mul c0.2.2).neg
      have hc33 : ContinuousAt (fun τ => r3R ^ 2 * (wO * cFbb (upf τ) (vmf τ) + wS * cFbb (umf τ) (vmf τ) - (1 / 4) * cFbb (af τ) (bf τ))) t :=
        continuousAt_const.mul (((continuousAt_const.mul cPm.2.2).add (continuousAt_const.mul cMm.2.2)).sub (continuousAt_const.mul c0.2.2))
      dsimp only [φ'', quad4]
      exact (((((((((hc00.mul continuousAt_const).add (((continuousAt_const.mul hc10).mul continuousAt_const).mul continuousAt_const)).add
        (hc11.mul continuousAt_const)).add (((continuousAt_const.mul hc20).mul continuousAt_const).mul continuousAt_const)).add
        (((continuousAt_const.mul hc21).mul continuousAt_const).mul continuousAt_const)).add (hc22.mul continuousAt_const)).add
        (((continuousAt_const.mul hc30).mul continuousAt_const).mul continuousAt_const)).add
        (((continuousAt_const.mul hc31).mul continuousAt_const).mul continuousAt_const)).add
        (((continuousAt_const.mul hc32).mul continuousAt_const).mul continuousAt_const)).add (hc33.mul continuousAt_const)
        |>.continuousWithinAt
    have htaylor := taylor2_integral_Icc hφ_d hφ'_d hφ''_cont
    obtain ⟨errR, cubicR, herrB, hcubicB, hint_lb⟩ :=
      sym4Aff4_integral_bound hs0 hs1 hs2 hs3 hM00 hM10 hM11 hM20 hM21 hM22 hM30 hM31 hM32 hM33
        hφ''_cont hok_ec.1 hok_ec.2
    -- Apply `taylor2Lower4DiagCore48_sound` with `gt`, `sym4Aff4Mid M`, `mu`, `extraPen`!
    have hexPenB : Bmem48 extraPen ((1 / 2) * errR + (1 / 6) * cubicR) := by
      have h1 := hdiv2 herrB
      rw [show errR / 2 = (1 / 2) * errR by ring] at h1
      exact Bmem48_add h1 (Bmem48_mul Bmem48_inv6 hcubicB)
    have hgPm := Bmem48_evalEllGradInt48 hc.hsp hc.hsb pupm0 pupm1 pvmm0 pvmm1 hxpm hymm
    have hgMp := Bmem48_evalEllGradInt48 hc.hsp hc.hsb pumm0 pumm1 pvpm0 pvpm1 hxmm hypm
    have hgPp := Bmem48_evalEllGradInt48 hc.hsp hc.hsb pupm0 pupm1 pvpm0 pvpm1 hxpm hypm
    have hgMm := Bmem48_evalEllGradInt48 hc.hsp hc.hsb pumm0 pumm1 pvmm0 pvmm1 hxmm hymm
    have hg0  := Bmem48_evalEllGradInt48 hc.hsp hc.hsb pam0 pam1 pbm0 pbm1 hxam hybm
    have hwPpB : Bmem48 (B48.mul (B48.mul ctx.sb.c0 ctx.wSam) (qToB48 aPp)) wPpR :=
      Bmem48_mul (Bmem48_mul hc.hsb.c0 hc.hwSam) (Bmem48_qToB48 aPp)
    have hwPmB : Bmem48 (B48.mul (B48.mul ctx.sb.c0 ctx.wOpp) (qToB48 aPm)) wPmR :=
      Bmem48_mul (Bmem48_mul hc.hsb.c0 hc.hwOpp) (Bmem48_qToB48 aPm)
    have hwMpB : Bmem48 (B48.mul (B48.mul ctx.sb.c0 ctx.wOpp) (qToB48 aMp)) wMpR :=
      Bmem48_mul (Bmem48_mul hc.hsb.c0 hc.hwOpp) (Bmem48_qToB48 aMp)
    set gtB : Vec4_48 :=
      { v0 := B48.mul (B48.add (B48.add (B48.mul ctx.sb.c (B48.sub (B48.add (B48.mul ctx.wOpp (evalEllGradInt48 ctx.sb xpm ymm).1)
          (B48.mul ctx.wSam (evalEllGradInt48 ctx.sb xpm ypm).1)) (B48.scalePow2 (evalEllGradInt48 ctx.sb xam ybm).1 (-1))))
          (B48.mul (B48.mul ctx.sb.c0 ctx.wSam) (qToB48 aPp))) (B48.mul (B48.mul ctx.sb.c0 ctx.wOpp) (qToB48 aPm))) r0B
        v1 := B48.mul (B48.add (B48.mul ctx.sb.c (B48.sub (B48.add (B48.mul ctx.wOpp (evalEllGradInt48 ctx.sb xmm ypm).1)
          (B48.mul ctx.wSam (evalEllGradInt48 ctx.sb xmm ymm).1)) (B48.scalePow2 (evalEllGradInt48 ctx.sb xam ybm).1 (-1))))
          (B48.mul (B48.mul ctx.sb.c0 ctx.wOpp) (qToB48 aMp))) r1B
        v2 := B48.mul (B48.add (B48.add (B48.mul ctx.sb.c (B48.sub (B48.add (B48.mul ctx.wOpp (evalEllGradInt48 ctx.sb xmm ypm).2)
          (B48.mul ctx.wSam (evalEllGradInt48 ctx.sb xpm ypm).2)) (B48.scalePow2 (evalEllGradInt48 ctx.sb xam ybm).2 (-1))))
          (B48.mul (B48.mul ctx.sb.c0 ctx.wSam) (qToB48 aPp))) (B48.mul (B48.mul ctx.sb.c0 ctx.wOpp) (qToB48 aMp))) r2B
        v3 := B48.mul (B48.add (B48.mul ctx.sb.c (B48.sub (B48.add (B48.mul ctx.wOpp (evalEllGradInt48 ctx.sb xpm ymm).2)
          (B48.mul ctx.wSam (evalEllGradInt48 ctx.sb xmm ymm).2)) (B48.scalePow2 (evalEllGradInt48 ctx.sb xam ybm).2 (-1))))
          (B48.mul (B48.mul ctx.sb.c0 ctx.wOpp) (qToB48 aPm))) r3B }
    have hSmid : Sym4_48Mem (sym4Aff4Mid M)
        M.m00.c.mid M.m10.c.mid M.m11.c.mid M.m20.c.mid M.m21.c.mid M.m22.c.mid
        M.m30.c.mid M.m31.c.mid M.m32.c.mid M.m33.c.mid :=
      ⟨Bmem48_midBall _, Bmem48_midBall _, Bmem48_midBall _, Bmem48_midBall _, Bmem48_midBall _,
       Bmem48_midBall _, Bmem48_midBall _, Bmem48_midBall _, Bmem48_midBall _, Bmem48_midBall _⟩
    obtain ⟨lbR, hlbB, hlb_le⟩ := taylor2Lower4DiagCore48_sound
      (gtB := gtB) (muB := { v0 := mu0, v1 := mu1, v2 := mu2, v3 := mu3 }) (S := sym4Aff4Mid M) (exB := extraPen)
      (Bmem48_mul (Bmem48_add (Bmem48_add (Bmem48_mul hc.hsb.c (Bmem48_sub (Bmem48_add (Bmem48_mul hc.hwOpp hgPm.1)
        (Bmem48_mul hc.hwSam hgPp.1)) (hdiv2 hg0.1))) hwPpB) hwPmB) hr0B)
      (Bmem48_mul (Bmem48_add (Bmem48_mul hc.hsb.c (Bmem48_sub (Bmem48_add (Bmem48_mul hc.hwOpp hgMp.1)
        (Bmem48_mul hc.hwSam hgMm.1)) (hdiv2 hg0.1))) hwMpB) hr1B)
      (Bmem48_mul (Bmem48_add (Bmem48_add (Bmem48_mul hc.hsb.c (Bmem48_sub (Bmem48_add (Bmem48_mul hc.hwOpp hgMp.2)
        (Bmem48_mul hc.hwSam hgPp.2)) (hdiv2 hg0.2))) hwPpB) hwMpB) hr2B)
      (Bmem48_mul (Bmem48_add (Bmem48_mul hc.hsb.c (Bmem48_sub (Bmem48_add (Bmem48_mul hc.hwOpp hgPm.2)
        (Bmem48_mul hc.hwSam hgMm.2)) (hdiv2 hg0.2))) hwPmB) hr3B)
      hSmid (Bmem48_self_mid mu0) (Bmem48_self_mid mu1) (Bmem48_self_mid mu2) (Bmem48_self_mid mu3)
      hexPenB hs0 hs1 hs2 hs3
    -- Enclose `L0 + m0Val` and conclude!
    obtain ⟨th0B, nR0, htblR0, hth0⟩ := hc.htblR0
    have hfPm : Bmem48 (evalEllFInt48 ctx.sb ctx.tblR0 (qToB48 upm) (qToB48 vmm) xpm ymm thPm nEx)
        (ellF sp (qToReal upm) (qToReal vmm)) := by
      rw [htblR0]; exact Bmem48_evalEllFInt48 hc.hsp hc.hsb nR0 nEx hth0 (Bmem48_qToB48 _) (Bmem48_qToB48 _) pupm0 pupm1 pvmm0 pvmm1 hxpm hymm
    have hfMp : Bmem48 (evalEllFInt48 ctx.sb ctx.tblR0 (qToB48 umm) (qToB48 vpm) xmm ypm thMp nEx)
        (ellF sp (qToReal umm) (qToReal vpm)) := by
      rw [htblR0]; exact Bmem48_evalEllFInt48 hc.hsp hc.hsb nR0 nEx hth0 (Bmem48_qToB48 _) (Bmem48_qToB48 _) pumm0 pumm1 pvpm0 pvpm1 hxmm hypm
    have hfPp : Bmem48 (evalEllFInt48 ctx.sb ctx.tblR0 (qToB48 upm) (qToB48 vpm) xpm ypm thPp nEx)
        (ellF sp (qToReal upm) (qToReal vpm)) := by
      rw [htblR0]; exact Bmem48_evalEllFInt48 hc.hsp hc.hsb nR0 nEx hth0 (Bmem48_qToB48 _) (Bmem48_qToB48 _) pupm0 pupm1 pvpm0 pvpm1 hxpm hypm
    have hfMm : Bmem48 (evalEllFInt48 ctx.sb ctx.tblR0 (qToB48 umm) (qToB48 vmm) xmm ymm thMm nEx)
        (ellF sp (qToReal umm) (qToReal vmm)) := by
      rw [htblR0]; exact Bmem48_evalEllFInt48 hc.hsp hc.hsb nR0 nEx hth0 (Bmem48_qToB48 _) (Bmem48_qToB48 _) pumm0 pumm1 pvmm0 pvmm1 hxmm hymm
    have hf0 : Bmem48 (evalEllFInt48 ctx.sb ctx.tblR0 (qToB48 am) (qToB48 bm) xam ybm th0 nEx)
        (ellF sp (qToReal am) (qToReal bm)) := by
      rw [htblR0]; exact Bmem48_evalEllFInt48 hc.hsp hc.hsb nR0 nEx hth0 (Bmem48_qToB48 _) (Bmem48_qToB48 _) pam0 pam1 pbm0 pbm1 hxam hybm
    have hm0_1 : Bmem48 (qToB48 (qSub (qAdd upm vpm) (1, 1))) (qToReal upm + qToReal vpm - 1) := by
      have := qSub_toReal (qAdd_den_pos (qMid_den_pos dupl duph) (qMid_den_pos dvpl dvph)) (by omega : 0 < ((1, 1) : QPair).2)
      rw [qAdd_toReal (qMid_den_pos dupl duph) (qMid_den_pos dvpl dvph), show qToReal (1, 1) = 1 by unfold qToReal; norm_num] at this
      rw [← this]; exact Bmem48_qToB48 _
    have hm0_2 : Bmem48 (qToB48 (qSub (qAdd upm vmm) (1, 1))) (qToReal upm + qToReal vmm - 1) := by
      have := qSub_toReal (qAdd_den_pos (qMid_den_pos dupl duph) (qMid_den_pos dvml dvmh)) (by omega : 0 < ((1, 1) : QPair).2)
      rw [qAdd_toReal (qMid_den_pos dupl duph) (qMid_den_pos dvml dvmh), show qToReal (1, 1) = 1 by unfold qToReal; norm_num] at this
      rw [← this]; exact Bmem48_qToB48 _
    have hm0_3 : Bmem48 (qToB48 (qSub (qAdd umm vpm) (1, 1))) (qToReal umm + qToReal vpm - 1) := by
      have := qSub_toReal (qAdd_den_pos (qMid_den_pos duml dumh) (qMid_den_pos dvpl dvph)) (by omega : 0 < ((1, 1) : QPair).2)
      rw [qAdd_toReal (qMid_den_pos duml dumh) (qMid_den_pos dvpl dvph), show qToReal (1, 1) = 1 by unfold qToReal; norm_num] at this
      rw [← this]; exact Bmem48_qToB48 _
    have hm0ValB := Bmem48_add (Bmem48_add (Bmem48_mul hwPpB hm0_1) (Bmem48_mul hwPmB hm0_2)) (Bmem48_mul hwMpB hm0_3)
    have hL0B := Bmem48_mul hc.hsb.c (Bmem48_sub (Bmem48_add (Bmem48_mul hc.hwOpp (Bmem48_add hfPm hfMp))
      (Bmem48_mul hc.hwSam (Bmem48_add hfPp hfMm))) hf0)
    have hpos := B48.pos_sound hchk (Bmem48_add (Bmem48_add hL0B hm0ValB) hlbB)
    have hφ0_eq : φ 0 = sp.c_ell * (wO * (ellF sp (qToReal upm) (qToReal vmm) + ellF sp (qToReal umm) (qToReal vpm)) +
        wS * (ellF sp (qToReal upm) (qToReal vpm) + ellF sp (qToReal umm) (qToReal vmm)) -
        ellF sp (qToReal am) (qToReal bm)) +
        (wPpR * (qToReal upm + qToReal vpm - 1) + wPmR * (qToReal upm + qToReal vmm - 1) +
        wMpR * (qToReal umm + qToReal vpm - 1)) := by
      dsimp [φ, upf, umf, vpf, vmf, af, bf]; simp only [zero_mul, add_zero, ← ham_r, ← hbm_r]
    have hφ'0_eq : φ' 0 =
        (sp.c_ell * (wO * ellFa sp (qToReal upm) (qToReal vmm) + wS * ellFa sp (qToReal upm) (qToReal vpm) -
          ellFa sp (qToReal am) (qToReal bm) / 2) + wPpR + wPmR) * r0R * s0 +
        (sp.c_ell * (wO * ellFa sp (qToReal umm) (qToReal vpm) + wS * ellFa sp (qToReal umm) (qToReal vmm) -
          ellFa sp (qToReal am) (qToReal bm) / 2) + wMpR) * r1R * s1 +
        (sp.c_ell * (wO * ellFb sp (qToReal umm) (qToReal vpm) + wS * ellFb sp (qToReal upm) (qToReal vpm) -
          ellFb sp (qToReal am) (qToReal bm) / 2) + wPpR + wMpR) * r2R * s2 +
        (sp.c_ell * (wO * ellFb sp (qToReal upm) (qToReal vmm) + wS * ellFb sp (qToReal umm) (qToReal vmm) -
          ellFb sp (qToReal am) (qToReal bm) / 2) + wPmR) * r3R * s3 := by
      dsimp [φ', upf, umf, vpf, vmf, af, bf]
      simp only [zero_mul, add_zero, ← ham_r, ← hbm_r, hd0_eq, hd1_eq, hd2_eq, hd3_eq]; ring
    dsimp only [wO, wS] at hφ0_eq hφ'0_eq hφ1_le hlb_le htaylor hint_lb ⊢
    linarith only [hpos, htaylor, hint_lb, hlb_le, hφ0_eq, hφ'0_eq, hφ1_le]

/-! ## 4. Rule 5 (`checkLeafLip48_sound`): 48-Bit Baumann-Vertex MVT -/

theorem baumannCoord48_mem {lo hi : QPair} (hlo : 0 < lo.2) (hhi : 0 < hi.2)
    (hle : qToReal lo ≤ qToReal hi) (gB : B48) :
    let res := baumannCoord48 lo hi gB
    0 < res.1.2 ∧ qToReal res.1 ∈ Icc (qToReal lo) (qToReal hi) := by
  unfold baumannCoord48; dsimp only
  have hmid_mem : qToReal (qMid lo hi) ∈ Icc (qToReal lo) (qToReal hi) := by
    rw [qMid_toReal hlo hhi]; exact ⟨by linarith, by linarith⟩
  split_ifs <;> first
    | exact ⟨hlo, le_rfl, hle⟩
    | exact ⟨hhi, hle, le_rfl⟩
    | exact ⟨qMid_den_pos hlo hhi, hmid_mem⟩

theorem baumannCoord48_err {lo hi : QPair} (hlo : 0 < lo.2) (hhi : 0 < hi.2)
    {gB : B48} {x g : ℝ} (hx : x ∈ Icc (qToReal lo) (qToReal hi))
    (hg : Bmem48 gB g) (hok : (baumannCoord48 lo hi gB).2.ok = true) :
    ∃ e : ℝ, Bmem48 (baumannCoord48 lo hi gB).2 e ∧
      -e ≤ g * (x - qToReal (baumannCoord48 lo hi gB).1) := by
  unfold baumannCoord48 at hok ⊢; dsimp only at hok ⊢
  have hw_r : qToReal (qSub hi lo) = qToReal hi - qToReal lo := qSub_toReal hhi hlo
  have hwB : Bmem48 (qToB48 (qSub hi lo)) (qToReal hi - qToReal lo) := by rw [← hw_r]; exact Bmem48_qToB48 _
  generalize hw_eq : qToB48 (qSub hi lo) = wB at hok hwB ⊢
  generalize hlo_eq : gB.lowerBall = gloB at hok ⊢
  generalize hhi_eq : gB.upperBall = ghiB at hok ⊢
  have hglo_mem : Bmem48 gloB gB.lbOf := by rw [← hlo_eq]; exact Bmem48_lowerBall gB
  have hghi_mem : Bmem48 ghiB gB.ubOf := by rw [← hhi_eq]; exact Bmem48_upperBall gB
  split_ifs at hok ⊢ with h1 h2 h3 h4
  · dsimp only at hok ⊢
    refine ⟨0, Bmem48_zero, ?_⟩
    have hgok : gB.ok = true := by have := B48_nonneg_ok h1; rw [← hlo_eq, B48_lowerBall_ok] at this; exact this
    have hlb : 0 ≤ gB.lbOf := B48.nonneg_sound h1 hglo_mem
    have hg0 : 0 ≤ g := le_trans hlb (B48_lbOf_le_of_Bmem48 hg hgok)
    nlinarith only [hg0, hx.1]
  · dsimp only at hok ⊢
    refine ⟨0, Bmem48_zero, ?_⟩
    have hgok : gB.ok = true := by have := nonpos48_ok h2; rw [← hhi_eq, B48_upperBall_ok] at this; exact this
    have hub : gB.ubOf ≤ 0 := nonpos48_sound h2 hghi_mem
    have hg0 : g ≤ 0 := le_trans (B48_le_ubOf_of_Bmem48 hg hgok) hub
    nlinarith only [hg0, hx.2]
  · dsimp only at hok ⊢
    refine ⟨(-gB.lbOf) * (qToReal hi - qToReal lo), Bmem48_mul (Bmem48_neg hglo_mem) hwB, ?_⟩
    have hgok : gB.ok = true := by have := (B48_le_ok h3).2; rw [← hhi_eq, B48_upperBall_ok] at this; exact this
    have hlb_lt : gB.lbOf < 0 := by
      by_contra hge; push Not at hge
      exact h1 (by rw [← hlo_eq]; exact (B48_nonneg_lowerBall_iff hgok).mpr hge)
    have hgle : gB.lbOf ≤ g := B48_lbOf_le_of_Bmem48 hg hgok
    have hdx : 0 ≤ x - qToReal lo := by linarith [hx.1]
    have hdx_le : x - qToReal lo ≤ qToReal hi - qToReal lo := by linarith [hx.2]
    nlinarith only [hlb_lt, hgle, hdx, hdx_le]
  · dsimp only at hok ⊢
    refine ⟨gB.ubOf * (qToReal hi - qToReal lo), Bmem48_mul hghi_mem hwB, ?_⟩
    have hgok : gB.ok = true := by
      have := (B48_le_ok h4).2; rw [B48_neg_ok, ← hlo_eq, B48_lowerBall_ok] at this; exact this
    have hub_gt : 0 < gB.ubOf := by
      by_contra hle; push Not at hle
      exact h2 (by rw [← hhi_eq]; exact (nonpos48_upperBall_iff hgok).mpr hle)
    have hgle : g ≤ gB.ubOf := B48_le_ubOf_of_Bmem48 hg hgok
    have hdx : x - qToReal hi ≤ 0 := by linarith [hx.2]
    have hdx_ge : -(qToReal hi - qToReal lo) ≤ x - qToReal hi := by linarith [hx.1]
    nlinarith only [hub_gt, hgle, hdx, hdx_ge]
  · dsimp only at hok ⊢
    refine ⟨max (-gB.lbOf) gB.ubOf * ((qToReal hi - qToReal lo) / 2), ?_, ?_⟩
    · have hw2 := Bmem48_scalePow2 hwB (-1)
      rw [show (qToReal hi - qToReal lo) * (2 : ℝ) ^ (-1 : Int) = (qToReal hi - qToReal lo) / 2 by norm_num; ring] at hw2
      exact Bmem48_mul (Bmem48_max (Bmem48_neg hglo_mem) hghi_mem) hw2
    · have hgok : gB.ok = true := by
        rw [B48_mul_ok, Bool.and_eq_true, B48_max_ok, Bool.and_eq_true, ← hhi_eq, B48_upperBall_ok] at hok
        exact hok.1.2
      have hg_abs : |g| ≤ max (-gB.lbOf) gB.ubOf := by
        rw [abs_le]; exact ⟨by linarith [B48_lbOf_le_of_Bmem48 hg hgok, le_max_left (-gB.lbOf) gB.ubOf],
          le_trans (B48_le_ubOf_of_Bmem48 hg hgok) (le_max_right _ _)⟩
      have hx_abs : |x - qToReal (qMid lo hi)| ≤ (qToReal hi - qToReal lo) / 2 := by
        rw [qMid_toReal hlo hhi, abs_le]; constructor <;> linarith [hx.1, hx.2]
      have hprod : |g * (x - qToReal (qMid lo hi))| ≤ max (-gB.lbOf) gB.ubOf * ((qToReal hi - qToReal lo) / 2) := by
        rw [abs_mul]; exact mul_le_mul hg_abs hx_abs (abs_nonneg _) (le_trans (abs_nonneg g) hg_abs)
      linarith [(abs_le.mp hprod).1]

private lemma lip_corner_bound48 {ctx : EllCtx48} {sp : EllSpec} {signKNeg : Bool}
    (hc : EllCtx48Valid ctx sp signKNeg) (skip useSb includeM0 : Bool)
    {ul uh vl vh : QPair} (hdul : 0 < ul.2) (hduh : 0 < uh.2) (hdvl : 0 < vl.2) (hdvh : 0 < vh.2)
    (iul iuh ivl ivh iuv ivv : Nat) (th : B48) (nEx : Nat)
    {uv vv : QPair} (_hduv : 0 < uv.2) (_hdvv : 0 < vv.2)
    (huv_b : qToReal uv ∈ Icc (qToReal ul) (qToReal uh))
    (hvv_b : qToReal vv ∈ Icc (qToReal vl) (qToReal vh))
    (hul0 : 0 ≤ qToReal ul) (huh1 : qToReal uh ≤ 1)
    (hvl0 : 0 ≤ qToReal vl) (hvh1 : qToReal vh ≤ 1)
    {u v : ℝ} (hub : u ∈ Icc (qToReal ul) (qToReal uh)) (hvb : v ∈ Icc (qToReal vl) (qToReal vh)) :
    let gradB := if skip || useSb then (B48.zero, B48.zero) else evalCGradBoxQ48 ctx.sb ctx.ppfTbl ul uh vl vh iul iuh ivl ivh
    let valB :=
      if useSb then B48.add (evalLsbQ48 ctx.tblSb ctx.ppfTbl ul vl iul ivl) ctx.sb.eps
      else if !skip then B48.mul ctx.sb.c (evalEllFQ48 ctx.sb ctx.tblR0 ctx.ppfTbl uv vv iuv ivv th nEx)
      else B48.mul ctx.sb.c (evalEllFQ48 ctx.sb ctx.tblR0 ctx.ppfTbl ul vl iul ivl th nEx)
    let useM0 := includeM0 && !useSb && qLe (1, 1) (qAdd ul vl)
    let m0R : ℝ := if !includeM0 || useSb then 0
      else (1 - sp.c_ell) * (if useM0 then qToReal uv + qToReal vv - 1 else max 0 (qToReal ul + qToReal vl - 1))
    let m0Slope : ℝ := if useM0 then (1 - sp.c_ell) else 0
    ∃ f : ℝ → ℝ,
      f 1 ≤ ellPhiTilde sp u v + sp.eps ∧
      Bmem48 valB (f 0 - m0R) ∧
      ContinuousOn f (Icc 0 1) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ∃ ga gb,
        Bmem48 gradB.1 ga ∧ Bmem48 gradB.2 gb ∧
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
  · simp only [Bool.false_eq_true, Bool.not_false, Bool.and_true, Bool.or_false, ↓reduceIte]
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
      dsimp [m0f]; cases includeM0
      · simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> ring
    have hm0f_cont : ContinuousOn m0f (Icc 0 1) := by dsimp [m0f]; split_ifs <;> fun_prop
    have hm0f_d : ∀ t : ℝ, HasDerivAt m0f
        ((if useM0 then (1 - sp.c_ell) else 0) * (u - qToReal uv) +
         (if useM0 then (1 - sp.c_ell) else 0) * (v - qToReal vv)) t := fun t => by
      dsimp [m0f]; cases includeM0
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
    · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte]
      obtain ⟨hcontF, hderivF⟩ := mvt_cEllF_box48 hc.hsp hc.hhess hc.hsb hc.hppf iul iuh ivl ivh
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
        exact Bmem48_mul hc.hsb.c (Bmem48_evalEllFQ48 hc.hsp hc.hsb nR0 hth0 hc.hppf huv01 hvv01 iuv ivv th nEx)
      · obtain ⟨ga, gb, hga, hgb, hdF⟩ := hderivF t ht
        exact ⟨ga, gb, hga, hgb, (hdF.add (hm0f_d t)).congr_deriv (by ring)⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun t => sp.c_ell * ellF sp (qToReal ul) (qToReal vl) + m0f t,
        ?_, ?_, continuousOn_const.add hm0f_cont, fun t _ => ?_⟩
      · have hF_mono : ellF sp (qToReal ul) (qToReal vl) ≤ ellF sp u v := by
          have hlip := coordOneLipschitzOn01_ellF hc.hsp hc.hhess
          linarith [(hlip.1 (qToReal ul) u (qToReal vl) hul01 hu01 hub.1 hvl01).1,
            (hlip.2 u (qToReal vl) v hu01 hvl01 hv01 hvb.1).1]
        have hphi : ellPhiHat sp u v ≤ ellPhiTilde sp u v + sp.eps := by
          unfold ellPhiTilde; linarith [le_max_left (ellPhiHat sp u v - sp.eps) (gaussLambda (-sp.r_sb) u v)]
        unfold ellPhiHat at hphi; nlinarith [hc.hsp.c_pos]
      · simp only [hm0f0, add_sub_cancel_right]
        obtain ⟨th0B, nR0, htblR0, hth0⟩ := hc.htblR0
        rw [htblR0]
        exact Bmem48_mul hc.hsb.c (Bmem48_evalEllFQ48 hc.hsp hc.hsb nR0 hth0 hc.hppf hul01 hvl01 iul ivl th nEx)
      · exact ⟨0, 0, Bmem48_zero, Bmem48_zero, ((hasDerivAt_const t _).add (hm0f_d t)).congr_deriv (by ring)⟩
  · simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun _ => gaussLambda (-sp.r_sb) (qToReal ul) (qToReal vl) + sp.eps,
      ?_, ?_, continuousOn_const, fun t _ => ⟨0, 0, Bmem48_zero, Bmem48_zero, by simpa using hasDerivAt_const t _⟩⟩
    · have hL_mono : gaussLambda (-sp.r_sb) (qToReal ul) (qToReal vl) ≤ gaussLambda (-sp.r_sb) u v := by
        have hlip := coordOneLipschitzOn01_gaussLambda hrsb
        linarith [(hlip.1 (qToReal ul) u (qToReal vl) hul01 hu01 hub.1 hvl01).1,
          (hlip.2 u (qToReal vl) v hu01 hvl01 hv01 hvb.1).1]
      unfold ellPhiTilde; linarith [le_max_right (ellPhiHat sp u v - sp.eps) (gaussLambda (-sp.r_sb) u v)]
    · obtain ⟨thSbB, nSb, htblSb, hthSb⟩ := hc.htblSb
      rw [sub_zero, htblSb]
      exact Bmem48_add (Bmem48_evalLsbQ48 nSb hrsb_0.le hc.hsp.rsb_lt_one hthSb hc.hppf hul01 hvl01 iul ivl) hc.hsb.eps

/-- Soundness of Rule 5 (`checkLeafLip48`) on any 4D box `b ⊆ [0, 1]⁴`. -/
theorem checkLeafLip48_sound {ctx : EllCtx48} {sp : EllSpec} {signKNeg : Bool}
    (hc : EllCtx48Valid ctx sp signKNeg)
    {b : Box4Q} (hb_d : b.denPos)
    (hb_01 : 0 ≤ qToReal b.upl ∧ qToReal b.uph ≤ 1 ∧ 0 ≤ qToReal b.uml ∧ qToReal b.umh ≤ 1 ∧
             0 ≤ qToReal b.vpl ∧ qToReal b.vph ≤ 1 ∧ 0 ≤ qToReal b.vml ∧ qToReal b.vmh ≤ 1)
    {sPm sMp sPp sMm : Bool}
    {iupl iuph iuml iumh ivpl ivph ivml ivmh ial iah ibl ibh : Nat}
    {iupv iumv ivpv ivmv iav ibv : Nat}
    {thPm thMp thPp thMm th0 : B48} {nEx : Nat}
    (hchk : checkLeafLip48 ctx b sPm sMp sPp sMm iupl iuph iuml iumh ivpl ivph ivml ivmh ial iah ibl ibh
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
  unfold checkLeafLip48 at hchk; dsimp only at hchk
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
  set lPm := if skipPm || sPm then (B48.zero, B48.zero) else evalCGradBoxQ48 ctx.sb ctx.ppfTbl b.upl b.uph b.vml b.vmh iupl iuph ivml ivmh
  set lMp := if skipMp || sMp then (B48.zero, B48.zero) else evalCGradBoxQ48 ctx.sb ctx.ppfTbl b.uml b.umh b.vpl b.vph iuml iumh ivpl ivph
  set lPp := if skipPp || sPp then (B48.zero, B48.zero) else evalCGradBoxQ48 ctx.sb ctx.ppfTbl b.upl b.uph b.vpl b.vph iupl iuph ivpl ivph
  set lMm := if skipMm || sMm then (B48.zero, B48.zero) else evalCGradBoxQ48 ctx.sb ctx.ppfTbl b.uml b.umh b.vml b.vmh iuml iumh ivml ivmh
  set l0 := evalCGradBoxQ48 ctx.sb ctx.ppfTbl al ah bl bh ial iah ibl ibh
  set usePpM0 := !sPp && qLe (1, 1) (qAdd b.upl b.vpl)
  set usePmM0 := !sPm && qLe (1, 1) (qAdd b.upl b.vml)
  set useMpM0 := !sMp && qLe (1, 1) (qAdd b.uml b.vpl)
  set c0Sam := B48.mul ctx.sb.c0 ctx.wSam; set c0Opp := B48.mul ctx.sb.c0 ctx.wOpp
  set g0B := B48.add (B48.sub (B48.add (B48.mul ctx.wOpp lPm.1) (B48.mul ctx.wSam lPp.1)) (B48.scalePow2 l0.1 (-1)))
    (B48.add (if usePpM0 then c0Sam else B48.zero) (if usePmM0 then c0Opp else B48.zero))
  set g1B := B48.add (B48.sub (B48.add (B48.mul ctx.wOpp lMp.1) (B48.mul ctx.wSam lMm.1)) (B48.scalePow2 l0.1 (-1)))
    (if useMpM0 then c0Opp else B48.zero)
  set g2B := B48.add (B48.sub (B48.add (B48.mul ctx.wOpp lMp.2) (B48.mul ctx.wSam lPp.2)) (B48.scalePow2 l0.2 (-1)))
    (B48.add (if usePpM0 then c0Sam else B48.zero) (if useMpM0 then c0Opp else B48.zero))
  set g3B := B48.add (B48.sub (B48.add (B48.mul ctx.wOpp lPm.2) (B48.mul ctx.wSam lMm.2)) (B48.scalePow2 l0.2 (-1)))
    (if usePmM0 then c0Opp else B48.zero)
  set upv := (baumannCoord48 b.upl b.uph g0B).1; set e0B := (baumannCoord48 b.upl b.uph g0B).2
  set umv := (baumannCoord48 b.uml b.umh g1B).1; set e1B := (baumannCoord48 b.uml b.umh g1B).2
  set vpv := (baumannCoord48 b.vpl b.vph g2B).1; set e2B := (baumannCoord48 b.vpl b.vph g2B).2
  set vmv := (baumannCoord48 b.vml b.vmh g3B).1; set e3B := (baumannCoord48 b.vml b.vmh g3B).2
  obtain ⟨dupv, hupv_b⟩ := baumannCoord48_mem dupl duph (le_trans m1 m2) g0B
  obtain ⟨dumv, humv_b⟩ := baumannCoord48_mem duml dumh (le_trans m3 m4) g1B
  obtain ⟨dvpv, hvpv_b⟩ := baumannCoord48_mem dvpl dvph (le_trans m5 m6) g2B
  obtain ⟨dvmv, hvmv_b⟩ := baumannCoord48_mem dvml dvmh (le_trans m7 m8) g3B
  set av := qMid upv umv; set bv := qMid vpv vmv
  have hav_r : qToReal av = (qToReal upv + qToReal umv) / 2 := qMid_toReal dupv dumv
  have hbv_r : qToReal bv = (qToReal vpv + qToReal vmv) / 2 := qMid_toReal dvpv dvmv
  have hav_b : qToReal av ∈ Icc (qToReal al) (qToReal ah) :=
    ⟨by linarith [hupv_b.1, humv_b.1, hal_r, hav_r], by linarith [hupv_b.2, humv_b.2, hah_r, hav_r]⟩
  have hbv_b : qToReal bv ∈ Icc (qToReal bl) (qToReal bh) :=
    ⟨by linarith [hvpv_b.1, hvmv_b.1, hbl_r, hbv_r], by linarith [hvpv_b.2, hvmv_b.2, hbh_r, hbv_r]⟩
  have ha_b : a ∈ Icc (qToReal al) (qToReal ah) := ⟨by linarith [m1, m3, hal_r], by linarith [m2, m4, hah_r]⟩
  have hb_b : b_ ∈ Icc (qToReal bl) (qToReal bh) := ⟨by linarith [m5, m7, hbl_r], by linarith [m6, m8, hbh_r]⟩
  have ha01 : a ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hapI.1, hamI.1], by linarith [hapI.2, hamI.2]⟩
  have hb01 : b_ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hbpI.1, hbmI.1], by linarith [hbpI.2, hbmI.2]⟩
  have hav01 : qToReal av ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [bu1, bu3, hupv_b.1, humv_b.1, hav_r], by linarith [bu2, bu4, hupv_b.2, humv_b.2, hav_r]⟩
  have hbv01 : qToReal bv ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [bv1, bv3, hvpv_b.1, hvmv_b.1, hbv_r], by linarith [bv2, bv4, hvpv_b.2, hvmv_b.2, hbv_r]⟩
  obtain ⟨fPm, hfPm1, hfPm0, hfPmC, hfPmD⟩ := lip_corner_bound48 hc skipPm sPm true
    dupl duph dvml dvmh iupl iuph ivml ivmh iupv ivmv thPm nEx dupv dvmv hupv_b hvmv_b bu1 bu2 bv3 bv4 ⟨m1, m2⟩ ⟨m7, m8⟩
  obtain ⟨fMp, hfMp1, hfMp0, hfMpC, hfMpD⟩ := lip_corner_bound48 hc skipMp sMp true
    duml dumh dvpl dvph iuml iumh ivpl ivph iumv ivpv thMp nEx dumv dvpv humv_b hvpv_b bu3 bu4 bv1 bv2 ⟨m3, m4⟩ ⟨m5, m6⟩
  obtain ⟨fPp, hfPp1, hfPp0, hfPpC, hfPpD⟩ := lip_corner_bound48 hc skipPp sPp true
    dupl duph dvpl dvph iupl iuph ivpl ivph iupv ivpv thPp nEx dupv dvpv hupv_b hvpv_b bu1 bu2 bv1 bv2 ⟨m1, m2⟩ ⟨m5, m6⟩
  obtain ⟨fMm, hfMm1, hfMm0, hfMmC, hfMmD⟩ := lip_corner_bound48 hc skipMm sMm false
    duml dumh dvml dvmh iuml iumh ivml ivmh iumv ivmv thMm nEx dumv dvmv humv_b hvmv_b bu3 bu4 bv3 bv4 ⟨m3, m4⟩ ⟨m7, m8⟩
  obtain ⟨hf0C, hf0D⟩ := mvt_cEllF_box48 hc.hsp hc.hhess hc.hsb hc.hppf ial iah ibl ibh
    dal dah dbl dbh hav01 ha01 hbv01 hb01 hav_b ha_b hbv_b hb_b
  let Φ : ℝ → ℝ := fun t =>
    wO * (fPm t + fMp t) + wS * (fPp t + fMm t) -
      sp.c_ell * ellF sp (qToReal av + t * (a - qToReal av)) (qToReal bv + t * (b_ - qToReal bv))
  have hΦ_cont : ContinuousOn Φ (Icc 0 1) :=
    (((hfPmC.add hfMpC).const_mul wO).add ((hfPpC.add hfMmC).const_mul wS)).sub hf0C
  have hΦ_diff : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ g0 g1 g2 g3 : ℝ,
      Bmem48 g0B g0 ∧ Bmem48 g1B g1 ∧ Bmem48 g2B g2 ∧ Bmem48 g3B g3 ∧
      HasDerivAt Φ (g0 * (a + h - qToReal upv) + g1 * (a - h - qToReal umv) +
                    g2 * (b_ + l - qToReal vpv) + g3 * (b_ - l - qToReal vmv)) t := fun t ht => by
    obtain ⟨gaPm, gbPm, hgaPm, hgbPm, hdPm⟩ := hfPmD t ht
    obtain ⟨gaMp, gbMp, hgaMp, hgbMp, hdMp⟩ := hfMpD t ht
    obtain ⟨gaPp, gbPp, hgaPp, hgbPp, hdPp⟩ := hfPpD t ht
    obtain ⟨gaMm, gbMm, hgaMm, hgbMm, hdMm⟩ := hfMmD t ht
    obtain ⟨ga0, gb0, hga0, hgb0, hd0⟩ := hf0D t ht
    have hdiv2 : ∀ {xB : B48} {x : ℝ}, Bmem48 xB x → Bmem48 (B48.scalePow2 xB (-1)) (x / 2) := fun {xB x} hx => by
      have h := Bmem48_scalePow2 hx (-1)
      rwa [show x * (2 : ℝ) ^ (-1 : Int) = x / 2 by norm_num; ring] at h
    have hc0Sam : Bmem48 (if usePpM0 then c0Sam else B48.zero)
        (wS * (if usePpM0 then (1 - sp.c_ell) else 0)) := by
      cases usePpM0
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]; exact Bmem48_zero
      · simp only [↓reduceIte, mul_comm wS]; exact Bmem48_mul hc.hsb.c0 hc.hwSam
    have hc0OppPm : Bmem48 (if usePmM0 then c0Opp else B48.zero)
        (wO * (if usePmM0 then (1 - sp.c_ell) else 0)) := by
      cases usePmM0
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]; exact Bmem48_zero
      · simp only [↓reduceIte, mul_comm wO]; exact Bmem48_mul hc.hsb.c0 hc.hwOpp
    have hc0OppMp : Bmem48 (if useMpM0 then c0Opp else B48.zero)
        (wO * (if useMpM0 then (1 - sp.c_ell) else 0)) := by
      cases useMpM0
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]; exact Bmem48_zero
      · simp only [↓reduceIte, mul_comm wO]; exact Bmem48_mul hc.hsb.c0 hc.hwOpp
    refine ⟨wO * gaPm + wS * gaPp - ga0 / 2 + (wS * (if usePpM0 then 1 - sp.c_ell else 0) + wO * (if usePmM0 then 1 - sp.c_ell else 0)),
      wO * gaMp + wS * gaMm - ga0 / 2 + wO * (if useMpM0 then 1 - sp.c_ell else 0),
      wO * gbMp + wS * gbPp - gb0 / 2 + (wS * (if usePpM0 then 1 - sp.c_ell else 0) + wO * (if useMpM0 then 1 - sp.c_ell else 0)),
      wO * gbPm + wS * gbMm - gb0 / 2 + wO * (if usePmM0 then 1 - sp.c_ell else 0),
      Bmem48_add (Bmem48_sub (Bmem48_add (Bmem48_mul hc.hwOpp hgaPm) (Bmem48_mul hc.hwSam hgaPp)) (hdiv2 hga0)) (Bmem48_add hc0Sam hc0OppPm),
      Bmem48_add (Bmem48_sub (Bmem48_add (Bmem48_mul hc.hwOpp hgaMp) (Bmem48_mul hc.hwSam hgaMm)) (hdiv2 hga0)) hc0OppMp,
      Bmem48_add (Bmem48_sub (Bmem48_add (Bmem48_mul hc.hwOpp hgbMp) (Bmem48_mul hc.hwSam hgbPp)) (hdiv2 hgb0)) (Bmem48_add hc0Sam hc0OppMp),
      Bmem48_add (Bmem48_sub (Bmem48_add (Bmem48_mul hc.hwOpp hgbPm) (Bmem48_mul hc.hwSam hgbMm)) (hdiv2 hgb0)) hc0OppPm, ?_⟩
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
  have herr_ok : (B48.add (B48.add e0B e1B) (B48.add e2B e3B)).ok = true := by
    have h := B48_pos_ok hchk; rw [B48_sub_ok, Bool.and_eq_true] at h; exact h.2
  simp only [B48_add_ok, Bool.and_eq_true] at herr_ok
  obtain ⟨e0, he0B, he0_le⟩ := baumannCoord48_err dupl duph ⟨m1, m2⟩ hg0 herr_ok.1.1
  obtain ⟨e1, he1B, he1_le⟩ := baumannCoord48_err duml dumh ⟨m3, m4⟩ hg1 herr_ok.1.2
  obtain ⟨e2, he2B, he2_le⟩ := baumannCoord48_err dvpl dvph ⟨m5, m6⟩ hg2 herr_ok.2.1
  obtain ⟨e3, he3B, he3_le⟩ := baumannCoord48_err dvml dvmh ⟨m7, m8⟩ hg3 herr_ok.2.2
  have hf0B : Bmem48 (B48.mul ctx.sb.c (evalEllFQ48 ctx.sb ctx.tblR0 ctx.ppfTbl av bv iav ibv th0 nEx))
      (sp.c_ell * ellF sp (qToReal av) (qToReal bv)) := by
    obtain ⟨th0B, nR0, htblR0, hth0⟩ := hc.htblR0
    rw [htblR0]
    exact Bmem48_mul hc.hsb.c (Bmem48_evalEllFQ48 hc.hsp hc.hsb nR0 hth0 hc.hppf hav01 hbv01 iav ibv th0 nEx)
  set mPpR : ℝ := if sPp then 0 else (1 - sp.c_ell) * (if usePpM0 then qToReal upv + qToReal vpv - 1 else max 0 (qToReal b.upl + qToReal b.vpl - 1))
  set mPmR : ℝ := if sPm then 0 else (1 - sp.c_ell) * (if usePmM0 then qToReal upv + qToReal vmv - 1 else max 0 (qToReal b.upl + qToReal b.vml - 1))
  set mMpR : ℝ := if sMp then 0 else (1 - sp.c_ell) * (if useMpM0 then qToReal umv + qToReal vpv - 1 else max 0 (qToReal b.uml + qToReal b.vpl - 1))
  simp only [Bool.not_true, Bool.false_or, Bool.true_and] at hfPm0 hfMp0 hfPp0
  simp only [Bool.not_false, Bool.true_or, ↓reduceIte, sub_zero] at hfMm0
  have hm0V_B : Bmem48 (B48.add (B48.add
        (if sPp then B48.zero else B48.mul c0Sam (qToB48 (if usePpM0 then qSub (qAdd upv vpv) (1, 1) else qM0 b.upl b.vpl)))
        (if sPm then B48.zero else B48.mul c0Opp (qToB48 (if usePmM0 then qSub (qAdd upv vmv) (1, 1) else qM0 b.upl b.vml))))
      (if sMp then B48.zero else B48.mul c0Opp (qToB48 (if useMpM0 then qSub (qAdd umv vpv) (1, 1) else qM0 b.uml b.vpl))))
      (wS * mPpR + wO * mPmR + wO * mMpR) := by
    have hPpM : Bmem48 (if sPp then B48.zero else B48.mul c0Sam (qToB48 (if usePpM0 then qSub (qAdd upv vpv) (1, 1) else qM0 b.upl b.vpl))) (wS * mPpR) := by
      dsimp only [mPpR]; cases sPp
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hq : Bmem48 (qToB48 (if usePpM0 then qSub (qAdd upv vpv) (1, 1) else qM0 b.upl b.vpl))
            (if usePpM0 then qToReal upv + qToReal vpv - 1 else max 0 (qToReal b.upl + qToReal b.vpl - 1)) := by
          split_ifs
          · have hsub : qToReal (qSub (qAdd upv vpv) (1, 1)) = qToReal upv + qToReal vpv - 1 := by
              rw [qSub_toReal (qAdd_den_pos dupv dvpv) (show 0 < ((1, 1) : QPair).2 by decide), qAdd_toReal dupv dvpv,
                show qToReal (1, 1) = 1 by unfold qToReal; norm_num]
            rw [← hsub]; exact Bmem48_qToB48 _
          · rw [← qM0_toReal dupl dvpl]; exact Bmem48_qToB48 _
        have hm := Bmem48_mul (Bmem48_mul hc.hsb.c0 hc.hwSam) hq
        rwa [show (1 - sp.c_ell) * wS * (if usePpM0 then qToReal upv + qToReal vpv - 1 else max 0 (qToReal b.upl + qToReal b.vpl - 1)) =
            wS * ((1 - sp.c_ell) * (if usePpM0 then qToReal upv + qToReal vpv - 1 else max 0 (qToReal b.upl + qToReal b.vpl - 1))) by ring] at hm
      · simp only [↓reduceIte, mul_zero]; exact Bmem48_zero
    have hPmM : Bmem48 (if sPm then B48.zero else B48.mul c0Opp (qToB48 (if usePmM0 then qSub (qAdd upv vmv) (1, 1) else qM0 b.upl b.vml))) (wO * mPmR) := by
      dsimp only [mPmR]; cases sPm
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hq : Bmem48 (qToB48 (if usePmM0 then qSub (qAdd upv vmv) (1, 1) else qM0 b.upl b.vml))
            (if usePmM0 then qToReal upv + qToReal vmv - 1 else max 0 (qToReal b.upl + qToReal b.vml - 1)) := by
          split_ifs
          · have hsub : qToReal (qSub (qAdd upv vmv) (1, 1)) = qToReal upv + qToReal vmv - 1 := by
              rw [qSub_toReal (qAdd_den_pos dupv dvmv) (show 0 < ((1, 1) : QPair).2 by decide), qAdd_toReal dupv dvmv,
                show qToReal (1, 1) = 1 by unfold qToReal; norm_num]
            rw [← hsub]; exact Bmem48_qToB48 _
          · rw [← qM0_toReal dupl dvml]; exact Bmem48_qToB48 _
        have hm := Bmem48_mul (Bmem48_mul hc.hsb.c0 hc.hwOpp) hq
        rwa [show (1 - sp.c_ell) * wO * (if usePmM0 then qToReal upv + qToReal vmv - 1 else max 0 (qToReal b.upl + qToReal b.vml - 1)) =
            wO * ((1 - sp.c_ell) * (if usePmM0 then qToReal upv + qToReal vmv - 1 else max 0 (qToReal b.upl + qToReal b.vml - 1))) by ring] at hm
      · simp only [↓reduceIte, mul_zero]; exact Bmem48_zero
    have hMpM : Bmem48 (if sMp then B48.zero else B48.mul c0Opp (qToB48 (if useMpM0 then qSub (qAdd umv vpv) (1, 1) else qM0 b.uml b.vpl))) (wO * mMpR) := by
      dsimp only [mMpR]; cases sMp
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hq : Bmem48 (qToB48 (if useMpM0 then qSub (qAdd umv vpv) (1, 1) else qM0 b.uml b.vpl))
            (if useMpM0 then qToReal umv + qToReal vpv - 1 else max 0 (qToReal b.uml + qToReal b.vpl - 1)) := by
          split_ifs
          · have hsub : qToReal (qSub (qAdd umv vpv) (1, 1)) = qToReal umv + qToReal vpv - 1 := by
              rw [qSub_toReal (qAdd_den_pos dumv dvpv) (show 0 < ((1, 1) : QPair).2 by decide), qAdd_toReal dumv dvpv,
                show qToReal (1, 1) = 1 by unfold qToReal; norm_num]
            rw [← hsub]; exact Bmem48_qToB48 _
          · rw [← qM0_toReal duml dvpl]; exact Bmem48_qToB48 _
        have hm := Bmem48_mul (Bmem48_mul hc.hsb.c0 hc.hwOpp) hq
        rwa [show (1 - sp.c_ell) * wO * (if useMpM0 then qToReal umv + qToReal vpv - 1 else max 0 (qToReal b.uml + qToReal b.vpl - 1)) =
            wO * ((1 - sp.c_ell) * (if useMpM0 then qToReal umv + qToReal vpv - 1 else max 0 (qToReal b.uml + qToReal b.vpl - 1))) by ring] at hm
      · simp only [↓reduceIte, mul_zero]; exact Bmem48_zero
    exact Bmem48_add (Bmem48_add hPpM hPmM) hMpM
  have hLvB := Bmem48_sub (Bmem48_add (Bmem48_mul hc.hwOpp (Bmem48_add hfPm0 hfMp0))
    (Bmem48_mul hc.hwSam (Bmem48_add hfPp0 hfMm0))) hf0B
  have herrB := Bmem48_add (Bmem48_add he0B he1B) (Bmem48_add he2B he3B)
  have hpos := B48.pos_sound hchk (Bmem48_sub (Bmem48_add hLvB hm0V_B) herrB)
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

/-! ## 5. Soundness of Fast 2D & 4D Trees, Standalone Shards, and Batched Shards -/

private lemma propBox2D_subset_01' {al ah bl bh : QPair}
    (h1 : 0 < al.2) (h2 : 0 < ah.2) (h3 : 0 < bl.2) (h4 : 0 < bh.2)
    (h01 : 0 ≤ qToReal al ∧ qToReal ah ≤ 1 ∧ 0 ≤ qToReal bl ∧ qToReal bh ≤ 1) :
    let p := propBox2D al ah bl bh
    0 ≤ qToReal p.1 ∧ qToReal p.2.1 ≤ 1 ∧ 0 ≤ qToReal p.2.2.1 ∧ qToReal p.2.2.2 ≤ 1 := by
  dsimp only [propBox2D]
  have hbl1_d := qMax_den_pos h3 h1; have hah1_d := qMin_den_pos h2 h4
  refine ⟨h01.1, ?_, ?_, ?_⟩
  · rw [qMin_toReal hah1_d (qSub_den_pos (show 0 < ((1, 1) : QPair).2 by decide) hbl1_d), qMin_toReal h2 h4]
    exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) h01.2.1)
  · rw [qMax_toReal h3 h1]; exact le_trans h01.2.2.1 (le_max_left _ _)
  · rw [qMin_toReal h4 (qSub_den_pos (show 0 < ((1, 1) : QPair).2 by decide) h1)]; exact le_trans (min_le_left _ _) h01.2.2.2

private lemma propBox4DStep_subset_01' {sb : SlabBoundsQ} {b : Box4Q}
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

private lemma propBox4D_subset_01' {sb : SlabBoundsQ} {b : Box4Q}
    (hsb : sb.denPos) (hb : b.denPos)
    (h01 : 0 ≤ qToReal b.upl ∧ qToReal b.uph ≤ 1 ∧ 0 ≤ qToReal b.uml ∧ qToReal b.umh ≤ 1 ∧
           0 ≤ qToReal b.vpl ∧ qToReal b.vph ≤ 1 ∧ 0 ≤ qToReal b.vml ∧ qToReal b.vmh ≤ 1) :
    let p := propBox4D sb b
    0 ≤ qToReal p.upl ∧ qToReal p.uph ≤ 1 ∧ 0 ≤ qToReal p.uml ∧ qToReal p.umh ≤ 1 ∧
    0 ≤ qToReal p.vpl ∧ qToReal p.vph ≤ 1 ∧ 0 ≤ qToReal p.vml ∧ qToReal p.vmh ≤ 1 :=
  propBox4DStep_subset_01' hsb (propBox4DStep_denPos hsb (propBox4DStep_denPos hsb hb))
    (propBox4DStep_subset_01' hsb (propBox4DStep_denPos hsb hb) (propBox4DStep_subset_01' hsb hb h01))

/-- Soundness of the fast 2D tree checker `checkEll2DFastTree`. -/
theorem checkEll2DFastTree_sound {ctx : EllCtx48} {sp : EllSpec} {signKNeg : Bool}
    (hc : EllCtx48Valid ctx sp signKNeg)
    {hCap lCap : QPair} (_hdH : 0 < hCap.2) (_hdL : 0 < lCap.2) :
    ∀ (tree : Ell2DFastTree) (al ah bl bh : QPair),
      0 < al.2 → 0 < ah.2 → 0 < bl.2 → 0 < bh.2 →
      0 ≤ qToReal al → qToReal ah ≤ 1 → 0 ≤ qToReal bl → qToReal bh ≤ 1 →
      checkEll2DFastTree ctx hCap lCap al ah bl bh tree = true →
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
    unfold checkEll2DFastTree at hchk; dsimp only at hchk
    obtain ⟨pd1, pd2, pd3, pd4⟩ := propBox2D_denPos d1 d2 d3 d4
    obtain ⟨pa1, pa2, pb1, pb2⟩ := propBox2D_sound d1 d2 d3 d4 ha1 ha2 hb1 hb2 hab hsum
    rcases Bool.or_eq_true_iff.mp hchk with hlt | hlt
    · linarith [(qLt_iff_lt pd2 pd1).mp hlt]
    · linarith [(qLt_iff_lt pd4 pd3).mp hlt]
  | sbFast =>
    intro al0 ah0 bl0 bh0 d1 d2 d3 d4 b1 b2 b3 b4 hchk a b h l ha1 ha2 hb1 hb2 hab hsum _ _ _ _ hap ham hbp hbm
    unfold checkEll2DFastTree at hchk; dsimp only at hchk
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
        (checkSBFast48_sound hc.hsp hc.hsb pd2 pd4 hchk ⟨le_trans b1 ha1, le_trans ha2 b2⟩
          ⟨le_trans b3 hb1, le_trans hb2 b4⟩ pa2 pb2)
  | sbMono iah ibh ial ibl thAhBh nEx =>
    intro al0 ah0 bl0 bh0 d1 d2 d3 d4 b1 b2 b3 b4 hchk a b h l ha1 ha2 hb1 hb2 hab hsum _ _ _ _ hap ham hbp hbm
    unfold checkEll2DFastTree at hchk; dsimp only at hchk
    obtain ⟨pd1, pd2, pd3, pd4⟩ := propBox2D_denPos d1 d2 d3 d4
    obtain ⟨pa1, pa2, pb1, pb2⟩ := propBox2D_sound d1 d2 d3 d4 ha1 ha2 hb1 hb2 hab hsum
    obtain ⟨p01, p02, p03, p04⟩ := propBox2D_subset_01' d1 d2 d3 d4 ⟨b1, b2, b3, b4⟩
    split_ifs at hchk with hemp
    · rcases Bool.or_eq_true_iff.mp hemp with hlt | hlt
      · linarith [(qLt_iff_lt pd2 pd1).mp hlt]
      · linarith [(qLt_iff_lt pd4 pd3).mp hlt]
    · have hk_bp : b + (if signKNeg then -l else l) ∈ Icc (0 : ℝ) 1 := by
        cases signKNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg] <;> assumption
      have hk_bm : b - (if signKNeg then -l else l) ∈ Icc (0 : ℝ) 1 := by
        cases signKNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add] <;> assumption
      exact twoPtOp_ellPhiTilde_nonneg_of_sb_dom hc.hsp hc.hsb_sin hap ham hk_bp hk_bm
        (checkSBMono48_sound hc pd1 pd2 pd3 pd4 p01 p02 p03 p04 hchk ⟨pa1, pa2⟩ ⟨pb1, pb2⟩)
  | sbMVT ial iah ibl ibh iam ibm thAmBm nEx =>
    intro al0 ah0 bl0 bh0 d1 d2 d3 d4 b1 b2 b3 b4 hchk a b h l ha1 ha2 hb1 hb2 hab hsum _ _ _ _ hap ham hbp hbm
    unfold checkEll2DFastTree at hchk; dsimp only at hchk
    obtain ⟨pd1, pd2, pd3, pd4⟩ := propBox2D_denPos d1 d2 d3 d4
    obtain ⟨pa1, pa2, pb1, pb2⟩ := propBox2D_sound d1 d2 d3 d4 ha1 ha2 hb1 hb2 hab hsum
    obtain ⟨p01, p02, p03, p04⟩ := propBox2D_subset_01' d1 d2 d3 d4 ⟨b1, b2, b3, b4⟩
    split_ifs at hchk with hemp
    · rcases Bool.or_eq_true_iff.mp hemp with hlt | hlt
      · linarith [(qLt_iff_lt pd2 pd1).mp hlt]
      · linarith [(qLt_iff_lt pd4 pd3).mp hlt]
    · have hk_bp : b + (if signKNeg then -l else l) ∈ Icc (0 : ℝ) 1 := by
        cases signKNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg] <;> assumption
      have hk_bm : b - (if signKNeg then -l else l) ∈ Icc (0 : ℝ) 1 := by
        cases signKNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add] <;> assumption
      exact twoPtOp_ellPhiTilde_nonneg_of_sb_dom hc.hsp hc.hsb_sin hap ham hk_bp hk_bm
        (checkSBMVT48_sound hc pd1 pd2 pd3 pd4 p01 p02 p03 p04 hchk ⟨pa1, pa2⟩ ⟨pb1, pb2⟩)
  | collarCone useAff hMax lMax ialM iahP iblM ibhP =>
    intro al0 ah0 bl0 bh0 d1 d2 d3 d4 _ _ _ _ hchk a b h l ha1 ha2 hb1 hb2 hab hsum hh0 hhCap hl0 hlCap _ _ _ _
    unfold checkEll2DFastTree at hchk; dsimp only at hchk
    obtain ⟨pd1, pd2, pd3, pd4⟩ := propBox2D_denPos d1 d2 d3 d4
    obtain ⟨pa1, pa2, pb1, pb2⟩ := propBox2D_sound d1 d2 d3 d4 ha1 ha2 hb1 hb2 hab hsum
    set al := (propBox2D al0 ah0 bl0 bh0).1; set ah := (propBox2D al0 ah0 bl0 bh0).2.1
    set bl := (propBox2D al0 ah0 bl0 bh0).2.2.1; set bh := (propBox2D al0 ah0 bl0 bh0).2.2.2
    by_cases hemp : (qLt ah al || qLt bh bl) = true
    · rcases Bool.or_eq_true_iff.mp hemp with hlt | hlt
      · linarith [(qLt_iff_lt pd2 pd1).mp hlt]
      · linarith [(qLt_iff_lt pd4 pd3).mp hlt]
    · simp only [hemp] at hchk
      by_cases hcaps : (!(qLe hCap hMax && qLe lCap lMax)) = true
      · simp only [hcaps, ↓reduceIte] at hchk; cases hchk
      · simp only [hcaps] at hchk
        by_cases hdom : (!(qLt (0, 1) (qSub al hMax) && qLt (qAdd ah hMax) (1, 1) && qLt (0, 1) (qSub bl lMax) && qLt (qAdd bh lMax) (1, 1))) = true
        · simp only [hdom, ↓reduceIte] at hchk; cases hchk
        · simp only [hdom] at hchk
          simp only [Bool.not_eq_true'] at hcaps hdom
          have hcaps' : qLe hCap hMax = true ∧ qLe lCap lMax = true := by
            cases c1 : qLe hCap hMax <;> cases c2 : qLe lCap lMax <;> simp_all
          have hhMax : h ≤ qToReal hMax := le_trans hhCap (qPairLe_sound hcaps'.1)
          have hlMax : l ≤ qToReal lMax := le_trans hlCap (qPairLe_sound hcaps'.2)
          set uLo := qSub al hMax; set uHi := qAdd ah hMax
          set vLo := qSub bl lMax; set vHi := qAdd bh lMax
          cases l1 : lookupPpf48 ctx.ppfTbl ialM uLo with | none => simp [l1] at hchk | some xLo =>
          cases l2 : lookupPpf48 ctx.ppfTbl iahP uHi with | none => simp [l1, l2] at hchk | some xHi =>
          cases l3 : lookupPpf48 ctx.ppfTbl iblM vLo with | none => simp [l1, l2, l3] at hchk | some yLo =>
          cases l4 : lookupPpf48 ctx.ppfTbl ibhP vHi with | none => simp [l1, l2, l3, l4] at hchk | some yHi =>
          simp only [l1, l2, l3, l4] at hchk
          obtain ⟨puLo0, puLo1, hxLo⟩ := lookupPpf48_sound hc.hppf l1
          obtain ⟨puHi0, puHi1, hxHi⟩ := lookupPpf48_sound hc.hppf l2
          obtain ⟨pvLo0, pvLo1, hyLo⟩ := lookupPpf48_sound hc.hppf l3
          obtain ⟨pvHi0, pvHi1, hyHi⟩ := lookupPpf48_sound hc.hppf l4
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
          have hxBox_in : ∀ u ∈ Icc (a - h) (a + h), Bmem48 (B48.hull xLo xHi) (gaussInv u) := fun u hu => by
            have hu_lo : qToReal uLo ≤ u := by linarith only [hu.1, pa1, hhMax, ruLo]
            have hu_hi : u ≤ qToReal uHi := by linarith only [hu.2, pa2, hhMax, ruHi]
            exact Bmem48_hull_between hxLo hxHi (hinv_mono puLo0 (lt_of_le_of_lt hu_hi puHi1) hu_lo)
              (hinv_mono (lt_of_lt_of_le puLo0 hu_lo) puHi1 hu_hi)
          have hyBox_in : ∀ v ∈ Icc (b - l) (b + l), Bmem48 (B48.hull yLo yHi) (gaussInv v) := fun v hv => by
            have hv_lo : qToReal vLo ≤ v := by linarith only [hv.1, pb1, hlMax, rvLo]
            have hv_hi : v ≤ qToReal vHi := by linarith only [hv.2, pb2, hlMax, rvHi]
            exact Bmem48_hull_between hyLo hyHi (hinv_mono pvLo0 (lt_of_le_of_lt hv_hi pvHi1) hv_lo)
              (hinv_mono (lt_of_lt_of_le pvLo0 hv_lo) pvHi1 hv_hi)
          set dxB := B48.div (qToB48 hMax) (B48.gaussPdf (B48.hull xLo xHi))
          set dyB := B48.div (qToB48 lMax) (B48.gaussPdf (B48.hull yLo yHi))
          have hnn_xy : B48.nonneg dxB.upperBall = true ∧ B48.nonneg dyB.upperBall = true := by
            cases useAff <;> simp only [Bool.false_eq_true, ↓reduceIte] at hchk
            · unfold checkConeCSCore48 checkConeCSFromJet48 at hchk; dsimp only at hchk
              cases h1 : (B48.nonneg dxB.upperBall && B48.nonneg dyB.upperBall)
              · rw [h1] at hchk; simp at hchk
              · exact Bool.and_eq_true_iff.mp h1
            · unfold checkConeCSAff2Core48 checkConeCSFromJet48 at hchk; dsimp only at hchk
              cases h1 : (B48.nonneg dxB.upperBall && B48.nonneg dyB.upperBall)
              · rw [h1] at hchk; simp at hchk
              · exact Bool.and_eq_true_iff.mp h1
          have hdx_ok : dxB.ok = true := by have := B48_nonneg_ok hnn_xy.1; rwa [B48_upperBall_ok] at this
          have hdy_ok : dyB.ok = true := by have := B48_nonneg_ok hnn_xy.2; rwa [B48_upperBall_ok] at this
          have hdx_ub : (gaussInv (a + h) - gaussInv (a - h)) / 2 ≤ dxB.ubOf := by
            rcases eq_or_lt_of_le hh0 with rfl | hh_pos
            · simp only [add_zero, sub_zero, sub_self, zero_div]
              exact B48.nonneg_sound hnn_xy.1 (Bmem48_upperBall dxB)
            · have hcont : ContinuousOn gaussInv (Icc (a - h) (a + h)) := fun u hu =>
                (hasDerivAt_gaussInv (lt_of_lt_of_le ham.1 hu.1) (lt_of_le_of_lt hu.2 hap.2)).continuousAt.continuousWithinAt
              have hdiff : DifferentiableOn ℝ gaussInv (Ioo (a - h) (a + h)) := fun u hu =>
                (hasDerivAt_gaussInv (lt_trans ham.1 hu.1) (lt_trans hu.2 hap.2)).differentiableAt.differentiableWithinAt
              obtain ⟨ξ, hξ, hmvt⟩ := exists_deriv_eq_slope gaussInv (by linarith) hcont hdiff
              rw [(hasDerivAt_gaussInv (lt_trans ham.1 hξ.1) (lt_trans hξ.2 hap.2)).deriv,
                show (a + h) - (a - h) = 2 * h by ring] at hmvt
              have hdiff_eq : (gaussInv (a + h) - gaussInv (a - h)) / 2 = h / gaussPdf (gaussInv ξ) := by
                have h2h : 2 * h ≠ 0 := by linarith
                have hp : gaussPdf (gaussInv ξ) ≠ 0 := (gaussPdf_pos _).ne'
                have hmul := (div_eq_iff h2h).mp hmvt.symm; field_simp [hp] at hmul ⊢; linarith
              rw [hdiff_eq]
              exact le_trans (div_le_div_of_nonneg_right hhMax (gaussPdf_pos _).le)
                (B48_le_ubOf_of_Bmem48 (Bmem48_div (Bmem48_qToB48 hMax) (Bmem48_gaussPdf (hxBox_in ξ ⟨hξ.1.le, hξ.2.le⟩))) hdx_ok)
          have hdy_ub : (gaussInv (b + l) - gaussInv (b - l)) / 2 ≤ dyB.ubOf := by
            rcases eq_or_lt_of_le hl0 with rfl | hl_pos
            · simp only [add_zero, sub_zero, sub_self, zero_div]
              exact B48.nonneg_sound hnn_xy.2 (Bmem48_upperBall dyB)
            · have hcont : ContinuousOn gaussInv (Icc (b - l) (b + l)) := fun v hv =>
                (hasDerivAt_gaussInv (lt_of_lt_of_le hbm.1 hv.1) (lt_of_le_of_lt hv.2 hbp.2)).continuousAt.continuousWithinAt
              have hdiff : DifferentiableOn ℝ gaussInv (Ioo (b - l) (b + l)) := fun v hv =>
                (hasDerivAt_gaussInv (lt_trans hbm.1 hv.1) (lt_trans hv.2 hbp.2)).differentiableAt.differentiableWithinAt
              obtain ⟨η, hη, hmvt⟩ := exists_deriv_eq_slope gaussInv (by linarith) hcont hdiff
              rw [(hasDerivAt_gaussInv (lt_trans hbm.1 hη.1) (lt_trans hη.2 hbp.2)).deriv,
                show (b + l) - (b - l) = 2 * l by ring] at hmvt
              have hdiff_eq : (gaussInv (b + l) - gaussInv (b - l)) / 2 = l / gaussPdf (gaussInv η) := by
                have h2l : 2 * l ≠ 0 := by linarith
                have hp : gaussPdf (gaussInv η) ≠ 0 := (gaussPdf_pos _).ne'
                have hmul := (div_eq_iff h2l).mp hmvt.symm; field_simp [hp] at hmul ⊢; linarith
              rw [hdiff_eq]
              exact le_trans (div_le_div_of_nonneg_right hlMax (gaussPdf_pos _).le)
                (B48_le_ubOf_of_Bmem48 (Bmem48_div (Bmem48_qToB48 lMax) (Bmem48_gaussPdf (hyBox_in η ⟨hη.1.le, hη.2.le⟩))) hdy_ok)
          cases useAff <;> simp only [Bool.false_eq_true, ↓reduceIte] at hchk
          · exact checkConeCSCore48_sound hc (Bmem48_upperBall dxB) (Bmem48_upperBall dyB) hchk
              hh0 hl0 hsum hap ham hbp hbm
              (hxBox_in (a - h) ⟨le_rfl, by linarith⟩) (hxBox_in (a + h) ⟨by linarith, le_rfl⟩)
              (hyBox_in (b - l) ⟨le_rfl, by linarith⟩) (hyBox_in (b + l) ⟨by linarith, le_rfl⟩)
              (fun _ hx => hx) (fun _ hy => hy) hdx_ub hdy_ub
          · exact checkConeCSAff2Core48_sound hc (Bmem48_upperBall dxB) (Bmem48_upperBall dyB) hchk
              hh0 hl0 hsum hap ham hbp hbm
              (hxBox_in (a - h) ⟨le_rfl, by linarith⟩) (hxBox_in (a + h) ⟨by linarith, le_rfl⟩)
              (hyBox_in (b - l) ⟨le_rfl, by linarith⟩) (hyBox_in (b + l) ⟨by linarith, le_rfl⟩)
              (fun _ hx => hx) (fun _ hy => hy) hdx_ub hdy_ub
  | splitA lo hi ihLo ihHi =>
    intro al0 ah0 bl0 bh0 d1 d2 d3 d4 b1 b2 b3 b4 hchk a b h l ha1 ha2 hb1 hb2 hab hsum hh0 hhCap hl0 hlCap hap ham hbp hbm
    unfold checkEll2DFastTree at hchk; dsimp only at hchk
    obtain ⟨pd1, pd2, pd3, pd4⟩ := propBox2D_denPos d1 d2 d3 d4
    obtain ⟨pa1, pa2, pb1, pb2⟩ := propBox2D_sound d1 d2 d3 d4 ha1 ha2 hb1 hb2 hab hsum
    obtain ⟨p01, p02, p03, p04⟩ := propBox2D_subset_01' d1 d2 d3 d4 ⟨b1, b2, b3, b4⟩
    split_ifs at hchk with hemp hlo
    · rcases Bool.or_eq_true_iff.mp hemp with hlt | hlt
      · linarith [(qLt_iff_lt pd2 pd1).mp hlt]
      · linarith [(qLt_iff_lt pd4 pd3).mp hlt]
    · set al := (propBox2D al0 ah0 bl0 bh0).1; set ah := (propBox2D al0 ah0 bl0 bh0).2.1
      set bl := (propBox2D al0 ah0 bl0 bh0).2.2.1; set bh := (propBox2D al0 ah0 bl0 bh0).2.2.2
      set am := qMid al ah
      have dam := qMid_den_pos pd1 pd2; have ham_r := qMid_toReal pd1 pd2
      rcases le_total a (qToReal am) with hle | hge
      · exact ihLo al am bl bh pd1 dam pd3 pd4 p01 (by linarith [p02, pa1, pa2]) p03 p04 hlo pa1 hle pb1 pb2 hab hsum hh0 hhCap hl0 hlCap hap ham hbp hbm
      · exact ihHi am ah bl bh dam pd2 pd3 pd4 (by linarith [p01, pa1, pa2]) p02 p03 p04 hchk hge pa2 pb1 pb2 hab hsum hh0 hhCap hl0 hlCap hap ham hbp hbm
  | splitB lo hi ihLo ihHi =>
    intro al0 ah0 bl0 bh0 d1 d2 d3 d4 b1 b2 b3 b4 hchk a b h l ha1 ha2 hb1 hb2 hab hsum hh0 hhCap hl0 hlCap hap ham hbp hbm
    unfold checkEll2DFastTree at hchk; dsimp only at hchk
    obtain ⟨pd1, pd2, pd3, pd4⟩ := propBox2D_denPos d1 d2 d3 d4
    obtain ⟨pa1, pa2, pb1, pb2⟩ := propBox2D_sound d1 d2 d3 d4 ha1 ha2 hb1 hb2 hab hsum
    obtain ⟨p01, p02, p03, p04⟩ := propBox2D_subset_01' d1 d2 d3 d4 ⟨b1, b2, b3, b4⟩
    split_ifs at hchk with hemp hlo
    · rcases Bool.or_eq_true_iff.mp hemp with hlt | hlt
      · linarith [(qLt_iff_lt pd2 pd1).mp hlt]
      · linarith [(qLt_iff_lt pd4 pd3).mp hlt]
    · set al := (propBox2D al0 ah0 bl0 bh0).1; set ah := (propBox2D al0 ah0 bl0 bh0).2.1
      set bl := (propBox2D al0 ah0 bl0 bh0).2.2.1; set bh := (propBox2D al0 ah0 bl0 bh0).2.2.2
      set bm := qMid bl bh
      have dbm := qMid_den_pos pd3 pd4; have hbm_r := qMid_toReal pd3 pd4
      rcases le_total b (qToReal bm) with hle | hge
      · exact ihLo al ah bl bm pd1 pd2 pd3 dbm p01 p02 p03 (by linarith [p04, pb1, pb2]) hlo pa1 pa2 pb1 hle hab hsum hh0 hhCap hl0 hlCap hap ham hbp hbm
      · exact ihHi al ah bm bh pd1 pd2 dbm pd4 p01 p02 (by linarith [p03, pb1, pb2]) p04 hchk pa1 pa2 hge pb2 hab hsum hh0 hhCap hl0 hlCap hap ham hbp hbm

/-- Standalone soundness theorem for a fast 2D shard (`checkEll2DFastShard`). -/
theorem checkEll2DFastShard_sound {spQ : EllSpecQ} {signKNeg : Bool} {th0B thSbB : B48} {nR0 nSb : Nat}
    {ppfTbl : Array (QPair × B48)} {hCap lCap al ah bl bh : QPair} {tree : Ell2DFastTree}
    (hsp : EllSpecValid (ellSpecQToReal spQ))
    (hsb_sin : Real.sin (Real.pi * (ellSpecQToReal spQ).r / 2) ≤ (ellSpecQToReal spQ).r_sb)
    (hhess : EllGlobalHessPos (ellSpecQToReal spQ))
    (hdH : 0 < hCap.2) (hdL : 0 < lCap.2)
    (d1 : 0 < al.2) (d2 : 0 < ah.2) (d3 : 0 < bl.2) (d4 : 0 < bh.2)
    (b1 : 0 ≤ qToReal al) (b2 : qToReal ah ≤ 1) (b3 : 0 ≤ qToReal bl) (b4 : qToReal bh ≤ 1)
    (hchk : checkEll2DFastShard spQ signKNeg th0B thSbB nR0 nSb ppfTbl hCap lCap al ah bl bh tree = true)
    {a b h l : ℝ}
    (ha1 : qToReal al ≤ a) (ha2 : a ≤ qToReal ah) (hb1 : qToReal bl ≤ b) (hb2 : b ≤ qToReal bh)
    (hab : a ≤ b) (hsum : a + b ≤ 1) (hh0 : 0 ≤ h) (hhCap : h ≤ qToReal hCap)
    (hl0 : 0 ≤ l) (hlCap : l ≤ qToReal lCap)
    (hap : a + h ∈ Icc (0 : ℝ) 1) (ham : a - h ∈ Icc (0 : ℝ) 1)
    (hbp : b + l ∈ Icc (0 : ℝ) 1) (hbm : b - l ∈ Icc (0 : ℝ) 1) :
    0 ≤ twoPtOp (ellSpecQToReal spQ).r (ellPhiTilde (ellSpecQToReal spQ)) a b h (if signKNeg then -l else l) := by
  unfold checkEll2DFastShard at hchk
  split_ifs at hchk with hhdr
  have hhdr' : checkEllCtx48Header spQ th0B thSbB ppfTbl = true := by
    cases h : checkEllCtx48Header spQ th0B thSbB ppfTbl <;> simp_all
  exact checkEll2DFastTree_sound (mkEllCtx48_valid hsp hsb_sin hhess hhdr') hdH hdL tree al ah bl bh
    d1 d2 d3 d4 b1 b2 b3 b4 hchk ha1 ha2 hb1 hb2 hab hsum hh0 hhCap hl0 hlCap hap ham hbp hbm

set_option maxHeartbeats 800000 in
/-- Soundness of the fast 4D adaptive checker `checkEll4DFastTree` across all 12 constructors! -/
theorem checkEll4DFastTree_sound {ctx : EllCtx48} {sp : EllSpec} {signKNeg : Bool}
    (hc : EllCtx48Valid ctx sp signKNeg) {sb : SlabBoundsQ} (hsb_d : sb.denPos) :
    ∀ (tree : Ell4DFastTree) (b0 : Box4Q),
      b0.denPos →
      (0 ≤ qToReal b0.upl ∧ qToReal b0.uph ≤ 1 ∧ 0 ≤ qToReal b0.uml ∧ qToReal b0.umh ≤ 1 ∧
       0 ≤ qToReal b0.vpl ∧ qToReal b0.vph ≤ 1 ∧ 0 ≤ qToReal b0.vml ∧ qToReal b0.vmh ≤ 1) →
      checkEll4DFastTree ctx sb b0 tree = true →
      ∀ {a b h l : ℝ}, InSlab sb a b h l → InBox4Q b0 (a + h) (a - h) (b + l) (b - l) →
        0 ≤ twoPtOp sp.r (ellPhiTilde sp) a b h (if signKNeg then -l else l) := by
  intro tree
  induction tree with
  | pruned =>
    intro b0 hb_d _ hchk a b h l hslab hmem
    unfold checkEll4DFastTree at hchk
    exact False.elim (Box4Q.isEmpty_sound hchk (propBox4D_sound hsb_d hb_d hslab hmem))
  | sbFast =>
    intro b0 hb_d hb01 hchk a b h l hslab hmem
    unfold checkEll4DFastTree at hchk; dsimp only at hchk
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
        (checkSBFast48_sound hc.hsp hc.hsb (qMid_den_pos hpd.2.1 hpd.2.2.2.1)
          (qMid_den_pos hpd.2.2.2.2.2.1 hpd.2.2.2.2.2.2.2) hchk
          ⟨by linarith only [hap.1, ham.1], by linarith only [hap.2, ham.2]⟩
          ⟨by linarith only [hbp.1, hbm.1], by linarith only [hbp.2, hbm.2]⟩
          (by linarith only [hah_r, hpm.2.1, hpm.2.2.2.1]) (by linarith only [hbh_r, hpm.2.2.2.2.2.1, hpm.2.2.2.2.2.2.2]))
  | sbMono iah ibh ial ibl thAhBh nEx =>
    intro b0 hb_d hb01 hchk a b h l hslab hmem
    unfold checkEll4DFastTree at hchk; dsimp only at hchk
    obtain ⟨bp, hbp_eq⟩ : ∃ bp, propBox4D sb b0 = bp := ⟨_, rfl⟩
    have hpd : bp.denPos := hbp_eq ▸ propBox4D_denPos hsb_d hb_d
    have hpm : InBox4Q bp (a + h) (a - h) (b + l) (b - l) := hbp_eq ▸ propBox4D_sound hsb_d hb_d hslab hmem
    have hp01 := hbp_eq ▸ propBox4D_subset_01' hsb_d hb_d hb01
    rw [hbp_eq] at hchk
    split_ifs at hchk with hemp
    · exact False.elim (Box4Q.isEmpty_sound hemp hpm)
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hap, ham, hbp, hbm⟩ := hslab
      have hk_bp : b + (if signKNeg then -l else l) ∈ Icc (0 : ℝ) 1 := by
        cases signKNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg] <;> assumption
      have hk_bm : b - (if signKNeg then -l else l) ∈ Icc (0 : ℝ) 1 := by
        cases signKNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add] <;> assumption
      have hal_r := qMid_toReal hpd.1 hpd.2.2.1; have hah_r := qMid_toReal hpd.2.1 hpd.2.2.2.1
      have hbl_r := qMid_toReal hpd.2.2.2.2.1 hpd.2.2.2.2.2.2.1; have hbh_r := qMid_toReal hpd.2.2.2.2.2.1 hpd.2.2.2.2.2.2.2
      exact twoPtOp_ellPhiTilde_nonneg_of_sb_dom hc.hsp hc.hsb_sin hap ham hk_bp hk_bm
        (checkSBMono48_sound hc (qMid_den_pos hpd.1 hpd.2.2.1) (qMid_den_pos hpd.2.1 hpd.2.2.2.1)
          (qMid_den_pos hpd.2.2.2.2.1 hpd.2.2.2.2.2.2.1) (qMid_den_pos hpd.2.2.2.2.2.1 hpd.2.2.2.2.2.2.2)
          (by linarith only [hal_r, hp01.1, hp01.2.2.1]) (by linarith only [hah_r, hp01.2.1, hp01.2.2.2.1])
          (by linarith only [hbl_r, hp01.2.2.2.2.1, hp01.2.2.2.2.2.2.1]) (by linarith only [hbh_r, hp01.2.2.2.2.2.1, hp01.2.2.2.2.2.2.2])
          hchk ⟨by linarith only [hal_r, hpm.1, hpm.2.2.1], by linarith only [hah_r, hpm.2.1, hpm.2.2.2.1]⟩
          ⟨by linarith only [hbl_r, hpm.2.2.2.2.1, hpm.2.2.2.2.2.2.1], by linarith only [hbh_r, hpm.2.2.2.2.2.1, hpm.2.2.2.2.2.2.2]⟩)
  | sbMVT ial iah ibl ibh iam ibm thAmBm nEx =>
    intro b0 hb_d hb01 hchk a b h l hslab hmem
    unfold checkEll4DFastTree at hchk; dsimp only at hchk
    obtain ⟨bp, hbp_eq⟩ : ∃ bp, propBox4D sb b0 = bp := ⟨_, rfl⟩
    have hpd : bp.denPos := hbp_eq ▸ propBox4D_denPos hsb_d hb_d
    have hpm : InBox4Q bp (a + h) (a - h) (b + l) (b - l) := hbp_eq ▸ propBox4D_sound hsb_d hb_d hslab hmem
    have hp01 := hbp_eq ▸ propBox4D_subset_01' hsb_d hb_d hb01
    rw [hbp_eq] at hchk
    split_ifs at hchk with hemp
    · exact False.elim (Box4Q.isEmpty_sound hemp hpm)
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hap, ham, hbp, hbm⟩ := hslab
      have hk_bp : b + (if signKNeg then -l else l) ∈ Icc (0 : ℝ) 1 := by
        cases signKNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg] <;> assumption
      have hk_bm : b - (if signKNeg then -l else l) ∈ Icc (0 : ℝ) 1 := by
        cases signKNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add] <;> assumption
      have hal_r := qMid_toReal hpd.1 hpd.2.2.1; have hah_r := qMid_toReal hpd.2.1 hpd.2.2.2.1
      have hbl_r := qMid_toReal hpd.2.2.2.2.1 hpd.2.2.2.2.2.2.1; have hbh_r := qMid_toReal hpd.2.2.2.2.2.1 hpd.2.2.2.2.2.2.2
      exact twoPtOp_ellPhiTilde_nonneg_of_sb_dom hc.hsp hc.hsb_sin hap ham hk_bp hk_bm
        (checkSBMVT48_sound hc (qMid_den_pos hpd.1 hpd.2.2.1) (qMid_den_pos hpd.2.1 hpd.2.2.2.1)
          (qMid_den_pos hpd.2.2.2.2.1 hpd.2.2.2.2.2.2.1) (qMid_den_pos hpd.2.2.2.2.2.1 hpd.2.2.2.2.2.2.2)
          (by linarith only [hal_r, hp01.1, hp01.2.2.1]) (by linarith only [hah_r, hp01.2.1, hp01.2.2.2.1])
          (by linarith only [hbl_r, hp01.2.2.2.2.1, hp01.2.2.2.2.2.2.1]) (by linarith only [hbh_r, hp01.2.2.2.2.2.1, hp01.2.2.2.2.2.2.2])
          hchk ⟨by linarith only [hal_r, hpm.1, hpm.2.2.1], by linarith only [hah_r, hpm.2.1, hpm.2.2.2.1]⟩
          ⟨by linarith only [hbl_r, hpm.2.2.2.2.1, hpm.2.2.2.2.2.2.1], by linarith only [hbh_r, hpm.2.2.2.2.2.1, hpm.2.2.2.2.2.2.2]⟩)
  | coneCS useAff iuml iuph ivml ivph =>
    intro b0 hb_d _ hchk a b h l hslab hmem
    unfold checkEll4DFastTree at hchk; dsimp only at hchk
    obtain ⟨bp, hbp_eq⟩ : ∃ bp, propBox4D sb b0 = bp := ⟨_, rfl⟩
    have hpm : InBox4Q bp (a + h) (a - h) (b + l) (b - l) := hbp_eq ▸ propBox4D_sound hsb_d hb_d hslab hmem
    rw [hbp_eq] at hchk
    split_ifs at hchk with hemp
    · exact False.elim (Box4Q.isEmpty_sound hemp hpm)
    · exact checkLeafConeCS48_sound hc hchk hslab.2.2.2.2.2.2.2.2.1 hslab.2.2.2.2.2.2.2.2.2.1
        hslab.2.2.2.2.2.2.2.2.2.2.2.1 hpm
  | t2Fast iupl iuph iuml iumh ivpl ivph ivml ivmh ial iah ibl ibh
           iupm iumm ivpm ivmm iam ibm thPm thMp thPp thMm th0 nEx mu0 mu1 mu2 mu3 aPp aPm aMp =>
    intro b0 hb_d _ hchk a b h l hslab hmem
    unfold checkEll4DFastTree at hchk; dsimp only at hchk
    obtain ⟨bp, hbp_eq⟩ : ∃ bp, propBox4D sb b0 = bp := ⟨_, rfl⟩
    have hpd : bp.denPos := hbp_eq ▸ propBox4D_denPos hsb_d hb_d
    have hpm : InBox4Q bp (a + h) (a - h) (b + l) (b - l) := hbp_eq ▸ propBox4D_sound hsb_d hb_d hslab hmem
    rw [hbp_eq] at hchk
    split_ifs at hchk with hemp
    · exact False.elim (Box4Q.isEmpty_sound hemp hpm)
    · exact checkLeafT2Fast48_sound hc hpd hchk hslab.2.2.2.2.2.2.2.2.2.2.2.1 hpm
  | t2Aff iupl iuph iuml iumh ivpl ivph ivml ivmh ial iah ibl ibh
          iupm iumm ivpm ivmm iam ibm thPm thMp thPp thMm th0 nEx mu0 mu1 mu2 mu3 aPp aPm aMp =>
    intro b0 hb_d _ hchk a b h l hslab hmem
    unfold checkEll4DFastTree at hchk; dsimp only at hchk
    obtain ⟨bp, hbp_eq⟩ : ∃ bp, propBox4D sb b0 = bp := ⟨_, rfl⟩
    have hpd : bp.denPos := hbp_eq ▸ propBox4D_denPos hsb_d hb_d
    have hpm : InBox4Q bp (a + h) (a - h) (b + l) (b - l) := hbp_eq ▸ propBox4D_sound hsb_d hb_d hslab hmem
    rw [hbp_eq] at hchk
    split_ifs at hchk with hemp
    · exact False.elim (Box4Q.isEmpty_sound hemp hpm)
    · exact checkLeafT2Aff48_sound hc hpd hchk hslab.2.2.2.2.2.2.2.2.2.2.2.1 hpm
  | lip sPm sMp sPp sMm iupl iuph iuml iumh ivpl ivph ivml ivmh ial iah ibl ibh
        iupv iumv ivpv ivmv iav ibv thPm thMp thPp thMm th0 nEx =>
    intro b0 hb_d hb01 hchk a b h l hslab hmem
    unfold checkEll4DFastTree at hchk; dsimp only at hchk
    obtain ⟨bp, hbp_eq⟩ : ∃ bp, propBox4D sb b0 = bp := ⟨_, rfl⟩
    have hpd : bp.denPos := hbp_eq ▸ propBox4D_denPos hsb_d hb_d
    have hpm : InBox4Q bp (a + h) (a - h) (b + l) (b - l) := hbp_eq ▸ propBox4D_sound hsb_d hb_d hslab hmem
    have hp01 := hbp_eq ▸ propBox4D_subset_01' hsb_d hb_d hb01
    rw [hbp_eq] at hchk
    split_ifs at hchk with hemp
    · exact False.elim (Box4Q.isEmpty_sound hemp hpm)
    · exact checkLeafLip48_sound hc hpd hp01 hchk hslab.2.2.2.2.2.2.2.2.2.2.2.1 hpm
  | split0 lo hi ihLo ihHi =>
    intro b0 hb_d hb01 hchk a b h l hslab hmem
    unfold checkEll4DFastTree at hchk; dsimp only at hchk
    obtain ⟨bp, hbp_eq⟩ : ∃ bp, propBox4D sb b0 = bp := ⟨_, rfl⟩
    have hpd : bp.denPos := hbp_eq ▸ propBox4D_denPos hsb_d hb_d
    have hpm : InBox4Q bp (a + h) (a - h) (b + l) (b - l) := hbp_eq ▸ propBox4D_sound hsb_d hb_d hslab hmem
    have hp01 := hbp_eq ▸ propBox4D_subset_01' hsb_d hb_d hb01
    rw [hbp_eq] at hchk
    split_ifs at hchk with hemp hlo
    · exact False.elim (Box4Q.isEmpty_sound hemp hpm)
    · set m := qMid bp.upl bp.uph
      have dm := qMid_den_pos hpd.1 hpd.2.1; have hm_r := qMid_toReal hpd.1 hpd.2.1
      rcases le_total (a + h) (qToReal m) with hle | hge
      · exact ihLo { bp with uph := m } ⟨hpd.1, dm, hpd.2.2⟩
          ⟨hp01.1, by linarith only [hm_r, hp01.2.1, hpm.1, hpm.2.1], hp01.2.2⟩ hlo hslab ⟨hpm.1, hle, hpm.2.2⟩
      · exact ihHi { bp with upl := m } ⟨dm, hpd.2⟩
          ⟨by linarith only [hm_r, hp01.1, hpm.1, hpm.2.1], hp01.2⟩ hchk hslab ⟨hge, hpm.2⟩
  | split1 lo hi ihLo ihHi =>
    intro b0 hb_d hb01 hchk a b h l hslab hmem
    unfold checkEll4DFastTree at hchk; dsimp only at hchk
    obtain ⟨bp, hbp_eq⟩ : ∃ bp, propBox4D sb b0 = bp := ⟨_, rfl⟩
    have hpd : bp.denPos := hbp_eq ▸ propBox4D_denPos hsb_d hb_d
    have hpm : InBox4Q bp (a + h) (a - h) (b + l) (b - l) := hbp_eq ▸ propBox4D_sound hsb_d hb_d hslab hmem
    have hp01 := hbp_eq ▸ propBox4D_subset_01' hsb_d hb_d hb01
    rw [hbp_eq] at hchk
    split_ifs at hchk with hemp hlo
    · exact False.elim (Box4Q.isEmpty_sound hemp hpm)
    · set m := qMid bp.uml bp.umh
      have dm := qMid_den_pos hpd.2.2.1 hpd.2.2.2.1; have hm_r := qMid_toReal hpd.2.2.1 hpd.2.2.2.1
      rcases le_total (a - h) (qToReal m) with hle | hge
      · exact ihLo { bp with umh := m } ⟨hpd.1, hpd.2.1, hpd.2.2.1, dm, hpd.2.2.2.2⟩
          ⟨hp01.1, hp01.2.1, hp01.2.2.1, by linarith only [hm_r, hp01.2.2.2.1, hpm.2.2.1, hpm.2.2.2.1], hp01.2.2.2.2⟩
          hlo hslab ⟨hpm.1, hpm.2.1, hpm.2.2.1, hle, hpm.2.2.2.2⟩
      · exact ihHi { bp with uml := m } ⟨hpd.1, hpd.2.1, dm, hpd.2.2.2⟩
          ⟨hp01.1, hp01.2.1, by linarith only [hm_r, hp01.2.2.1, hpm.2.2.1, hpm.2.2.2.1], hp01.2.2.2⟩
          hchk hslab ⟨hpm.1, hpm.2.1, hge, hpm.2.2.2⟩
  | split2 lo hi ihLo ihHi =>
    intro b0 hb_d hb01 hchk a b h l hslab hmem
    unfold checkEll4DFastTree at hchk; dsimp only at hchk
    obtain ⟨bp, hbp_eq⟩ : ∃ bp, propBox4D sb b0 = bp := ⟨_, rfl⟩
    have hpd : bp.denPos := hbp_eq ▸ propBox4D_denPos hsb_d hb_d
    have hpm : InBox4Q bp (a + h) (a - h) (b + l) (b - l) := hbp_eq ▸ propBox4D_sound hsb_d hb_d hslab hmem
    have hp01 := hbp_eq ▸ propBox4D_subset_01' hsb_d hb_d hb01
    rw [hbp_eq] at hchk
    split_ifs at hchk with hemp hlo
    · exact False.elim (Box4Q.isEmpty_sound hemp hpm)
    · set m := qMid bp.vpl bp.vph
      have dm := qMid_den_pos hpd.2.2.2.2.1 hpd.2.2.2.2.2.1; have hm_r := qMid_toReal hpd.2.2.2.2.1 hpd.2.2.2.2.2.1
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
    unfold checkEll4DFastTree at hchk; dsimp only at hchk
    obtain ⟨bp, hbp_eq⟩ : ∃ bp, propBox4D sb b0 = bp := ⟨_, rfl⟩
    have hpd : bp.denPos := hbp_eq ▸ propBox4D_denPos hsb_d hb_d
    have hpm : InBox4Q bp (a + h) (a - h) (b + l) (b - l) := hbp_eq ▸ propBox4D_sound hsb_d hb_d hslab hmem
    have hp01 := hbp_eq ▸ propBox4D_subset_01' hsb_d hb_d hb01
    rw [hbp_eq] at hchk
    split_ifs at hchk with hemp hlo
    · exact False.elim (Box4Q.isEmpty_sound hemp hpm)
    · set m := qMid bp.vml bp.vmh
      have dm := qMid_den_pos hpd.2.2.2.2.2.2.1 hpd.2.2.2.2.2.2.2; have hm_r := qMid_toReal hpd.2.2.2.2.2.2.1 hpd.2.2.2.2.2.2.2
      rcases le_total (b - l) (qToReal m) with hle | hge
      · exact ihLo { bp with vmh := m } ⟨hpd.1, hpd.2.1, hpd.2.2.1, hpd.2.2.2.1, hpd.2.2.2.2.1, hpd.2.2.2.2.2.1, hpd.2.2.2.2.2.2.1, dm⟩
          ⟨hp01.1, hp01.2.1, hp01.2.2.1, hp01.2.2.2.1, hp01.2.2.2.2.1, hp01.2.2.2.2.2.1, hp01.2.2.2.2.2.2.1,
            by linarith only [hm_r, hp01.2.2.2.2.2.2.2, hpm.2.2.2.2.2.2.1, hpm.2.2.2.2.2.2.2]⟩
          hlo hslab ⟨hpm.1, hpm.2.1, hpm.2.2.1, hpm.2.2.2.1, hpm.2.2.2.2.1, hpm.2.2.2.2.2.1, hpm.2.2.2.2.2.2.1, hle⟩
      · exact ihHi { bp with vml := m } ⟨hpd.1, hpd.2.1, hpd.2.2.1, hpd.2.2.2.1, hpd.2.2.2.2.1, hpd.2.2.2.2.2.1, dm, hpd.2.2.2.2.2.2.2⟩
          ⟨hp01.1, hp01.2.1, hp01.2.2.1, hp01.2.2.2.1, hp01.2.2.2.2.1, hp01.2.2.2.2.2.1,
            by linarith only [hm_r, hp01.2.2.2.2.2.2.1, hpm.2.2.2.2.2.2.1, hpm.2.2.2.2.2.2.2], hp01.2.2.2.2.2.2.2⟩
          hchk hslab ⟨hpm.1, hpm.2.1, hpm.2.2.1, hpm.2.2.2.1, hpm.2.2.2.2.1, hpm.2.2.2.2.2.1, hge, hpm.2.2.2.2.2.2.2⟩

/-- Standalone soundness theorem for a fast 4D shard (`checkEll4DFastShard`). -/
theorem checkEll4DFastShard_sound {spQ : EllSpecQ} {signKNeg : Bool} {th0B thSbB : B48} {nR0 nSb : Nat}
    {ppfTbl : Array (QPair × B48)} {sb : SlabBoundsQ} {b0 : Box4Q} {tree : Ell4DFastTree}
    (hsp : EllSpecValid (ellSpecQToReal spQ))
    (hsb_sin : Real.sin (Real.pi * (ellSpecQToReal spQ).r / 2) ≤ (ellSpecQToReal spQ).r_sb)
    (hhess : EllGlobalHessPos (ellSpecQToReal spQ))
    (hsb_d : sb.denPos) (hb_d : b0.denPos)
    (hb01 : 0 ≤ qToReal b0.upl ∧ qToReal b0.uph ≤ 1 ∧ 0 ≤ qToReal b0.uml ∧ qToReal b0.umh ≤ 1 ∧
            0 ≤ qToReal b0.vpl ∧ qToReal b0.vph ≤ 1 ∧ 0 ≤ qToReal b0.vml ∧ qToReal b0.vmh ≤ 1)
    (hchk : checkEll4DFastShard spQ signKNeg th0B thSbB nR0 nSb ppfTbl sb b0 tree = true)
    {a b h l : ℝ} (hslab : InSlab sb a b h l) (hmem : InBox4Q b0 (a + h) (a - h) (b + l) (b - l)) :
    0 ≤ twoPtOp (ellSpecQToReal spQ).r (ellPhiTilde (ellSpecQToReal spQ)) a b h (if signKNeg then -l else l) := by
  unfold checkEll4DFastShard at hchk
  split_ifs at hchk with hhdr
  have hhdr' : checkEllCtx48Header spQ th0B thSbB ppfTbl = true := by
    cases h : checkEllCtx48Header spQ th0B thSbB ppfTbl <;> simp_all
  exact checkEll4DFastTree_sound (mkEllCtx48_valid hsp hsb_sin hhess hhdr') hsb_d tree b0 hb_d hb01 hchk hslab hmem

/-- Soundness of `checkEll4DFastList`: every item `(sb, b0, tree)` in the list checks `true`. -/
theorem checkEll4DFastList_sound {ctx : EllCtx48} {sp : EllSpec} {signKNeg : Bool}
    (hc : EllCtx48Valid ctx sp signKNeg) :
    ∀ {items : List (SlabBoundsQ × Box4Q × Ell4DFastTree)},
      checkEll4DFastList ctx items = true →
      ∀ {sb : SlabBoundsQ} {b0 : Box4Q} {tree : Ell4DFastTree},
        (sb, b0, tree) ∈ items →
        sb.denPos → b0.denPos →
        (0 ≤ qToReal b0.upl ∧ qToReal b0.uph ≤ 1 ∧ 0 ≤ qToReal b0.uml ∧ qToReal b0.umh ≤ 1 ∧
         0 ≤ qToReal b0.vpl ∧ qToReal b0.vph ≤ 1 ∧ 0 ≤ qToReal b0.vml ∧ qToReal b0.vmh ≤ 1) →
        ∀ {a b h l : ℝ}, InSlab sb a b h l → InBox4Q b0 (a + h) (a - h) (b + l) (b - l) →
          0 ≤ twoPtOp sp.r (ellPhiTilde sp) a b h (if signKNeg then -l else l) := by
  intro items
  induction items with
  | nil => intro _ _ _ _ hmem; cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨sb', b0', tree'⟩
    intro hchk sb b0 tree hmem hsb_d hb_d hb01 a b h l hslab hbox
    unfold checkEll4DFastList at hchk
    split_ifs at hchk with hhd
    rcases List.mem_cons.mp hmem with heq | htl
    · rcases Prod.mk.inj heq with ⟨rfl, hrest⟩
      rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
      exact checkEll4DFastTree_sound hc hsb_d tree b0 hb_d hb01 hhd hslab hbox
    · exact ih hchk htl hsb_d hb_d hb01 hslab hbox

/-- **Headline Batched 4D Soundness Theorem (`checkEll4DFastBatch_sound`)**:
a single `decide +kernel` call on `checkEll4DFastBatch` simultaneously proves `0 ≤ twoPtOp`
for every `(sb, b0, tree)` item in the batch, amortizing the PPF table & GL3 Plackett setup! -/
theorem checkEll4DFastBatch_sound {spQ : EllSpecQ} {signKNeg : Bool} {th0B thSbB : B48} {nR0 nSb : Nat}
    {ppfTbl : Array (QPair × B48)} {items : List (SlabBoundsQ × Box4Q × Ell4DFastTree)}
    (hsp : EllSpecValid (ellSpecQToReal spQ))
    (hsb_sin : Real.sin (Real.pi * (ellSpecQToReal spQ).r / 2) ≤ (ellSpecQToReal spQ).r_sb)
    (hhess : EllGlobalHessPos (ellSpecQToReal spQ))
    (hchk : checkEll4DFastBatch spQ signKNeg th0B thSbB nR0 nSb ppfTbl items = true)
    {sb : SlabBoundsQ} {b0 : Box4Q} {tree : Ell4DFastTree}
    (hmem : (sb, b0, tree) ∈ items)
    (hsb_d : sb.denPos) (hb_d : b0.denPos)
    (hb01 : 0 ≤ qToReal b0.upl ∧ qToReal b0.uph ≤ 1 ∧ 0 ≤ qToReal b0.uml ∧ qToReal b0.umh ≤ 1 ∧
            0 ≤ qToReal b0.vpl ∧ qToReal b0.vph ≤ 1 ∧ 0 ≤ qToReal b0.vml ∧ qToReal b0.vmh ≤ 1)
    {a b h l : ℝ} (hslab : InSlab sb a b h l) (hbox : InBox4Q b0 (a + h) (a - h) (b + l) (b - l)) :
    0 ≤ twoPtOp (ellSpecQToReal spQ).r (ellPhiTilde (ellSpecQToReal spQ)) a b h (if signKNeg then -l else l) := by
  unfold checkEll4DFastBatch at hchk
  split_ifs at hchk with hhdr
  have hhdr' : checkEllCtx48Header spQ th0B thSbB ppfTbl = true := by
    cases h : checkEllCtx48Header spQ th0B thSbB ppfTbl <;> simp_all
  exact checkEll4DFastList_sound (mkEllCtx48_valid hsp hsb_sin hhess hhdr') hchk hmem hsb_d hb_d hb01 hslab hbox

end YuQ9.Ell

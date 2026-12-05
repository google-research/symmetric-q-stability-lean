/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Ell.Ball48
import YuQ9.Ell.EllTwoPtPlackett

/-!
# `YuQ9.Ell.Ball48Sound`: Real Semantics & Soundness of 48-Bit Ball Arithmetic & Transcendentals

Connects the pure-`Init` `YuQ9.Ell.B48` computational core to `ℝ` and proves soundness of:
1. All `B48` field operations (`add`, `neg`, `sub`, `mul`, `sq`, `inv`, `div`, `scalePow2`),
   lattice operations (`hull`, `max`, `min`, `inter`), endpoint projections (`absMax`, `upperBall`,
   `lowerBall`, `midBall`, `radBall`), comparisons (`pos`, `nonneg`, `lt`, `le`), and 5-step
   Heron `sqrt` / `sqrtNonneg`.
2. Exact lossless embedding `B48.toB96 : B48 → YuHalf.Cert.B` (`Bin48 a x ↔ Bin a.toB96 x`),
   used to certify EVERY precomputed scalar constant and lookup table entry (`exp16Tab`, `sinTab`,
   `cosTab`, `erfTab`, `dErfTab`) in `decide +kernel` against `Ball96ExtSound` /
   `EllTwoPtPlackett`.
3. Table-driven transcendentals `B48.exp`, `B48.expNegHi`, `B48.sinCos01`, `B48.erfc`, `B48.Phi`,
   and `B48.gaussPdf`.
-/

namespace YuQ9.Ell

open Set YuHalf.Cert

/-! ## 1. Real Semantics & Exact `toB96` Embedding -/

noncomputable def B48.mid (a : B48) : ℝ := ((a.M : ℝ) - 2 ^ 96) / 2 ^ 48
noncomputable def B48.rad (a : B48) : ℝ := (a.R : ℝ) / 2 ^ 48
noncomputable def B48.lbOf (a : B48) : ℝ := a.mid - a.rad
noncomputable def B48.ubOf (a : B48) : ℝ := a.mid + a.rad

def Bin48 (a : B48) (x : ℝ) : Prop := |x - a.mid| ≤ a.rad
def Bmem48 (a : B48) (x : ℝ) : Prop := a.ok = true → Bin48 a x

/-- Exact lossless embedding `B48 → B` preserving midpoint and radius identically. -/
def B48.toB96 (a : B48) : B :=
  ⟨Nat.add (Nat.sub B.cO (Nat.shiftLeft B48.cO 48)) (Nat.shiftLeft a.M 48),
   Nat.shiftLeft a.R 48, a.ok⟩

/-- Kernel-decidable inclusion test: `inner ⊆ outer` with both `ok = true`. -/
def b96Sub (inner outer : B) : Bool :=
  and (and inner.ok outer.ok)
    (and (Nat.ble (Nat.add outer.M inner.R) (Nat.add inner.M outer.R))
         (Nat.ble (Nat.add inner.M inner.R) (Nat.add outer.M outer.R)))

private lemma cS48_cast : (B48.cS : ℝ) = 2 ^ 48 := by unfold B48.cS; norm_num
private lemma cO48_cast : (B48.cO : ℝ) = 2 ^ 96 := by unfold B48.cO; norm_num
private lemma cO2_48_cast : (B48.cO2 : ℝ) = 2 * 2 ^ 96 := by unfold B48.cO2; norm_num
private lemma cC48_cast : (B48.cC : ℝ) = (2 ^ 96 : ℝ) ^ 2 + 2 ^ 96 * 2 ^ 48 := by
  unfold B48.cC; push_cast; norm_num

private lemma natDiv_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private lemma natMod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

private lemma shl48_cast (x k : ℕ) : ((Nat.shiftLeft x k : ℕ) : ℝ) = (x : ℝ) * 2 ^ k := by
  change (((x <<< k : ℕ)) : ℝ) = (x : ℝ) * 2 ^ k
  rw [Nat.shiftLeft_eq]; push_cast; ring

private lemma shl48_cast' (x k : ℕ) : (((x <<< k : ℕ)) : ℝ) = (x : ℝ) * 2 ^ k := by
  rw [Nat.shiftLeft_eq]; push_cast; ring

private lemma shr48_le (x k : ℕ) : ((Nat.shiftRight x k : ℕ) : ℝ) ≤ (x : ℝ) / 2 ^ k := by
  change (((x >>> k : ℕ)) : ℝ) ≤ (x : ℝ) / 2 ^ k
  rw [Nat.shiftRight_eq_div_pow]
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  rw [le_div_iff₀ h2]
  have hnat : (x / 2 ^ k) * 2 ^ k ≤ x := Nat.div_mul_le_self x (2 ^ k)
  exact_mod_cast hnat

private lemma shr48_gt (x k : ℕ) : (x : ℝ) / 2 ^ k - 1 < ((Nat.shiftRight x k : ℕ) : ℝ) := by
  change (x : ℝ) / 2 ^ k - 1 < (((x >>> k : ℕ)) : ℝ)
  rw [Nat.shiftRight_eq_div_pow]
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have hdm : 2 ^ k * (x / 2 ^ k) + x % 2 ^ k = x := Nat.div_add_mod x (2 ^ k)
  have hmod : x % 2 ^ k < 2 ^ k := Nat.mod_lt x (by positivity)
  have hdm' : (2 : ℝ) ^ k * (x / 2 ^ k : ℕ) + (x % 2 ^ k : ℕ) = (x : ℝ) := by exact_mod_cast hdm
  have hmod' : ((x % 2 ^ k : ℕ) : ℝ) < 2 ^ k := by exact_mod_cast hmod
  have hsub : (x : ℝ) / 2 ^ k - ((x / 2 ^ k : ℕ) : ℝ) = ((x % 2 ^ k : ℕ) : ℝ) / 2 ^ k := by
    rw [← hdm']; field_simp; ring
  have hlt : ((x % 2 ^ k : ℕ) : ℝ) / 2 ^ k < 1 := (div_lt_one h2).mpr hmod'
  linarith

private lemma natsub48_cast (a b : ℕ) :
    ((a - b : ℕ) : ℝ) = (a : ℝ) - (b : ℝ) + ((b - a : ℕ) : ℝ) := by
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, Nat.cast_sub h]; ring
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, Nat.cast_sub h]; ring

private lemma am48_cast (a : B48) : (a.am : ℝ) = |(a.M : ℝ) - 2 ^ 96| := by
  unfold B48.am; simp only [Nat.add_eq, Nat.sub_eq]
  rcases le_total a.M B48.cO with h | h
  · have h' : (a.M : ℝ) ≤ 2 ^ 96 := by rw [← cO48_cast]; exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, Nat.cast_add, Nat.cast_sub h, abs_of_nonpos (by linarith), cO48_cast]
    push_cast; ring
  · have h' : (2 : ℝ) ^ 96 ≤ a.M := by rw [← cO48_cast]; exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, Nat.cast_add, Nat.cast_sub h, abs_of_nonneg (by linarith), cO48_cast]
    push_cast; ring

theorem Bin48_iff_Icc (a : B48) (x : ℝ) : Bin48 a x ↔ a.lbOf ≤ x ∧ x ≤ a.ubOf := by
  unfold Bin48 B48.lbOf B48.ubOf
  rw [abs_le]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem Bmem48_iff_Icc (a : B48) (x : ℝ) :
    Bmem48 a x ↔ (a.ok = true → a.lbOf ≤ x ∧ x ≤ a.ubOf) := by
  simp only [Bmem48, Bin48_iff_Icc]

theorem Bmem48_of_Bin48 {a : B48} {x : ℝ} (h : Bin48 a x) : Bmem48 a x := fun _ => h

theorem Bin48_iff_scaled (a : B48) (x : ℝ) :
    Bin48 a x ↔ |x * 2 ^ 48 - ((a.M : ℝ) - 2 ^ 96)| ≤ (a.R : ℝ) := by
  unfold Bin48 B48.mid B48.rad
  have hS : (0 : ℝ) < 2 ^ 48 := by positivity
  have e : x * 2 ^ 48 - ((a.M : ℝ) - 2 ^ 96) =
      (x - ((a.M : ℝ) - 2 ^ 96) / 2 ^ 48) * 2 ^ 48 := by field_simp
  rw [e, abs_mul, abs_of_pos hS, le_div_iff₀ hS]

private lemma toB96_offset_cast :
    ((Nat.sub B.cO (Nat.shiftLeft B48.cO 48) : ℕ) : ℝ) = 2 ^ 192 - 2 ^ 144 := by
  have hcO96 : (B.cO : ℝ) = 2 ^ 192 := by unfold B.cO; norm_num
  have hleR : ((Nat.shiftLeft B48.cO 48 : ℕ) : ℝ) ≤ (B.cO : ℝ) := by
    rw [shl48_cast, cO48_cast, hcO96]; norm_num
  have hle : Nat.shiftLeft B48.cO 48 ≤ B.cO := by exact_mod_cast hleR
  simp only [Nat.sub_eq]; rw [Nat.cast_sub hle, shl48_cast, cO48_cast, hcO96]; ring

theorem B48.toB96_mid (a : B48) : a.toB96.mid = a.mid := by
  unfold B.mid B48.mid B48.toB96
  simp only [Nat.add_eq]
  rw [Nat.cast_add, toB96_offset_cast, shl48_cast]
  ring

theorem B48.toB96_rad (a : B48) : a.toB96.rad = a.rad := by
  unfold B.rad B48.rad B48.toB96
  rw [shl48_cast]; ring

theorem Bin48_iff_toB96 (a : B48) (x : ℝ) : Bin48 a x ↔ Bin a.toB96 x := by
  unfold Bin48 Bin; rw [a.toB96_mid, a.toB96_rad]

private lemma B48_M_mk (m r : ℕ) (k : Bool) : (B48.mk m r k).M = m := rfl
private lemma B48_R_mk (m r : ℕ) (k : Bool) : (B48.mk m r k).R = r := rfl
private lemma B48_ok_mk (m r : ℕ) (k : Bool) : (B48.mk m r k).ok = k := rfl
private lemma B48_fromNonnegBounds_ok (lo hi : ℕ) (k : Bool) : (B48.fromNonnegBounds lo hi k).ok = k := rfl
private lemma Bin48_fromNonnegBounds_ok_irrel (lo hi : ℕ) (k1 k2 : Bool) (x : ℝ) :
    Bin48 (B48.fromNonnegBounds lo hi k1) x ↔ Bin48 (B48.fromNonnegBounds lo hi k2) x := Iff.rfl

theorem Bmem48_iff_toB96 (a : B48) (x : ℝ) : Bmem48 a x ↔ Bmem a.toB96 x := by
  have hok : a.toB96.ok = a.ok := rfl
  unfold Bmem48 Bmem; rw [hok, Bin48_iff_toB96]

theorem b96Sub_sound {inner outer : B} {x : ℝ} (hin : Bmem inner x)
    (hsub : b96Sub inner outer = true) : Bmem outer x := by
  unfold b96Sub at hsub
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at hsub
  rcases hsub with ⟨⟨hiok, _⟩, h1, h2⟩
  intro _
  have hx := (Bin_iff_Icc inner x).mp (hin hiok)
  rw [Bin_iff_Icc]
  have h1' : (outer.M : ℝ) + inner.R ≤ (inner.M : ℝ) + outer.R := by exact_mod_cast h1
  have h2' : (inner.M : ℝ) + inner.R ≤ (outer.M : ℝ) + outer.R := by exact_mod_cast h2
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  unfold B.lbOf B.ubOf B.mid B.rad at hx ⊢
  constructor
  · have : ((outer.M : ℝ) - 2 ^ 192) / 2 ^ 96 - (outer.R : ℝ) / 2 ^ 96 ≤
        ((inner.M : ℝ) - 2 ^ 192) / 2 ^ 96 - (inner.R : ℝ) / 2 ^ 96 := by
      rw [← sub_div, ← sub_div]; exact div_le_div_of_nonneg_right (by linarith) hS.le
    linarith [hx.1]
  · have : ((inner.M : ℝ) - 2 ^ 192) / 2 ^ 96 + (inner.R : ℝ) / 2 ^ 96 ≤
        ((outer.M : ℝ) - 2 ^ 192) / 2 ^ 96 + (outer.R : ℝ) / 2 ^ 96 := by
      rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right (by linarith) hS.le
    linarith [hx.2]

theorem Bmem48_of_b96Sub {inner : B} {outer : B48} {x : ℝ}
    (hin : Bmem inner x) (hsub : b96Sub inner outer.toB96 = true) : Bmem48 outer x :=
  (Bmem48_iff_toB96 outer x).mpr (b96Sub_sound hin hsub)

/-! ## 2. Basic Constants, `ofRat`, `ofNat`, `ofInt` -/

private lemma Bmem48_exact_pt {a : B48} {q : ℝ} (hR : a.R = 0)
    (hM : (a.M : ℝ) - 2 ^ 96 = q * 2 ^ 48) : Bmem48 a q := by
  intro _; rw [Bin48_iff_scaled, hM, hR]; simp

theorem Bmem48_zero : Bmem48 B48.zero 0 :=
  Bmem48_exact_pt rfl (by show (B48.cO : ℝ) - 2 ^ 96 = 0 * 2 ^ 48; rw [cO48_cast]; ring)

theorem Bmem48_one : Bmem48 B48.one 1 :=
  Bmem48_exact_pt rfl (by
    show ((Nat.add B48.cO B48.cS : ℕ) : ℝ) - 2 ^ 96 = 1 * 2 ^ 48
    simp only [Nat.add_eq]; rw [Nat.cast_add, cO48_cast, cS48_cast]; ring)

theorem Bmem48_negOne : Bmem48 B48.negOne (-1) :=
  Bmem48_exact_pt rfl (by
    have hle : B48.cS ≤ B48.cO := by decide
    show ((Nat.sub B48.cO B48.cS : ℕ) : ℝ) - 2 ^ 96 = (-1) * 2 ^ 48
    simp only [Nat.sub_eq]; rw [Nat.cast_sub hle, cO48_cast, cS48_cast]; ring)

theorem Bmem48_two : Bmem48 B48.two 2 :=
  Bmem48_exact_pt rfl (by
    show ((Nat.add B48.cO (Nat.shiftLeft B48.cS 1) : ℕ) : ℝ) - 2 ^ 96 = 2 * 2 ^ 48
    simp only [Nat.add_eq]; rw [Nat.cast_add, cO48_cast, shl48_cast, cS48_cast]; ring)

theorem Bmem48_three : Bmem48 B48.three 3 :=
  Bmem48_exact_pt rfl (by
    show ((Nat.add B48.cO (Nat.mul 3 B48.cS) : ℕ) : ℝ) - 2 ^ 96 = 3 * 2 ^ 48
    simp only [Nat.add_eq, Nat.mul_eq]; push_cast; rw [cO48_cast, cS48_cast]; ring)

theorem Bmem48_four : Bmem48 B48.four 4 :=
  Bmem48_exact_pt rfl (by
    show ((Nat.add B48.cO (Nat.shiftLeft B48.cS 2) : ℕ) : ℝ) - 2 ^ 96 = 4 * 2 ^ 48
    simp only [Nat.add_eq]; rw [Nat.cast_add, cO48_cast, shl48_cast, cS48_cast]; ring)

theorem Bmem48_five : Bmem48 B48.five 5 :=
  Bmem48_exact_pt rfl (by
    show ((Nat.add B48.cO (Nat.mul 5 B48.cS) : ℕ) : ℝ) - 2 ^ 96 = 5 * 2 ^ 48
    simp only [Nat.add_eq, Nat.mul_eq]; push_cast; rw [cO48_cast, cS48_cast]; ring)

theorem Bmem48_six : Bmem48 B48.six 6 :=
  Bmem48_exact_pt rfl (by
    show ((Nat.add B48.cO (Nat.mul 6 B48.cS) : ℕ) : ℝ) - 2 ^ 96 = 6 * 2 ^ 48
    simp only [Nat.add_eq, Nat.mul_eq]; push_cast; rw [cO48_cast, cS48_cast]; ring)

theorem Bmem48_eight : Bmem48 B48.eight 8 :=
  Bmem48_exact_pt rfl (by
    show ((Nat.add B48.cO (Nat.shiftLeft B48.cS 3) : ℕ) : ℝ) - 2 ^ 96 = 8 * 2 ^ 48
    simp only [Nat.add_eq]; rw [Nat.cast_add, cO48_cast, shl48_cast, cS48_cast]; ring)

theorem Bmem48_half : Bmem48 B48.half (1 / 2) :=
  Bmem48_exact_pt rfl (by
    have hM : B48.half.M = B48.cO + 140737488355328 := by decide
    rw [hM, Nat.cast_add, cO48_cast]; norm_num)

theorem Bmem48_quarter : Bmem48 B48.quarter (1 / 4) :=
  Bmem48_exact_pt rfl (by
    have hM : B48.quarter.M = B48.cO + 70368744177664 := by decide
    rw [hM, Nat.cast_add, cO48_cast]; norm_num)

theorem Bmem48_unitSym {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) : Bmem48 B48.unitSym x := by
  intro _; rw [Bin48_iff_scaled]; unfold B48.unitSym; rw [cO48_cast, cS48_cast, abs_le]
  constructor <;> nlinarith

theorem Bmem48_unitPos {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Bmem48 B48.unitPos x := by
  intro _; rw [Bin48_iff_scaled]
  have hM : B48.unitPos.M = B48.cO + 140737488355328 := by decide +kernel
  have hR : B48.unitPos.R = 140737488355328 := by decide +kernel
  rw [hM, hR, Nat.cast_add, cO48_cast, abs_le]
  have hS : ((140737488355328 : ℕ) : ℝ) = (1 / 2) * 2 ^ 48 := by norm_num
  rw [hS]; constructor <;> nlinarith

theorem Bmem48_ofNat (k : ℕ) : Bmem48 (B48.ofNat k) (k : ℝ) := by
  intro _; rw [Bin48_iff_scaled]; unfold B48.ofNat
  have hk : ((Nat.shiftLeft k 48 : ℕ) : ℝ) = (k : ℝ) * 2 ^ 48 := shl48_cast k 48
  generalize Nat.shiftLeft k 48 = x at hk ⊢
  rw [B48_M_mk, B48_R_mk, Nat.add_eq, Nat.cast_add, cO48_cast, hk, Nat.cast_zero]
  have e : (k : ℝ) * 2 ^ 48 - (2 ^ 96 + (k : ℝ) * 2 ^ 48 - 2 ^ 96) = 0 := by ring
  rw [e, abs_zero]

theorem Bmem48_ofInt (n : ℤ) : Bmem48 (B48.ofInt n) (n : ℝ) := by
  intro _; rw [Bin48_iff_scaled]
  cases n with
  | ofNat k =>
    unfold B48.ofInt; dsimp only
    have hk : ((Nat.shiftLeft k 48 : ℕ) : ℝ) = (k : ℝ) * 2 ^ 48 := shl48_cast k 48
    generalize Nat.shiftLeft k 48 = x at hk ⊢
    rw [Nat.add_eq, Nat.cast_add, cO48_cast, hk,
      Nat.cast_zero, Int.ofNat_eq_natCast, Int.cast_natCast]
    have e : (k : ℝ) * 2 ^ 48 - (2 ^ 96 + (k : ℝ) * 2 ^ 48 - 2 ^ 96) = 0 := by ring
    rw [e, abs_zero]
  | negSucc k =>
    unfold B48.ofInt; dsimp only
    have hk : ((Nat.shiftLeft (Nat.add k 1) 48 : ℕ) : ℝ) = ((k : ℝ) + 1) * 2 ^ 48 := by
      rw [shl48_cast, Nat.add_eq, Nat.cast_add, Nat.cast_one]
    generalize Nat.shiftLeft (Nat.add k 1) 48 = x at hk ⊢
    rw [Int.cast_negSucc, Nat.cast_add, Nat.cast_one, Nat.sub_eq, Nat.sub_eq, natsub48_cast, cO48_cast, hk]
    have hnn : (0 : ℝ) ≤ ((x - B48.cO : ℕ) : ℝ) := Nat.cast_nonneg _
    have e : -((k : ℝ) + 1) * 2 ^ 48 - (2 ^ 96 - ((k : ℝ) + 1) * 2 ^ 48 +
        ((x - B48.cO : ℕ) : ℝ) - 2 ^ 96) = -((x - B48.cO : ℕ) : ℝ) := by ring
    rw [e, abs_neg, abs_of_nonneg hnn]

theorem Bmem48_ofRat (n : ℤ) (d : ℕ) : Bmem48 (B48.ofRat n d) ((n : ℝ) / (d : ℝ)) := by
  intro _
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Nat.cast_zero, div_zero, Bin48_iff_scaled]
    cases n with
    | ofNat k =>
      unfold B48.ofRat; dsimp only
      generalize Nat.shiftLeft k 48 = x
      rw [natDiv_eq, Nat.div_zero, Nat.add_eq, Nat.add_zero, cO48_cast]
      have e : (0 : ℝ) * 2 ^ 48 - (2 ^ 96 - 2 ^ 96) = 0 := by ring
      rw [e, abs_zero]; exact Nat.cast_nonneg _
    | negSucc k =>
      unfold B48.ofRat; dsimp only
      generalize Nat.shiftLeft (Nat.add k 1) 48 = x
      rw [natDiv_eq, Nat.div_zero, Nat.sub_eq, Nat.sub_zero, cO48_cast]
      have e : (0 : ℝ) * 2 ^ 48 - (2 ^ 96 - 2 ^ 96) = 0 := by ring
      rw [e, abs_zero]; exact Nat.cast_nonneg _
  · have hdr : (0 : ℝ) < d := by exact_mod_cast hd
    rw [Bin48_iff_scaled]
    cases n with
    | ofNat k =>
      unfold B48.ofRat; dsimp only
      have hk : ((Nat.shiftLeft k 48 : ℕ) : ℝ) = (k : ℝ) * 2 ^ 48 := shl48_cast k 48
      generalize Nat.shiftLeft k 48 = x at hk ⊢
      rw [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.add_eq, natDiv_eq, natMod_eq]
      have hdm : d * (x / d) + x % d = x := Nat.div_add_mod x d
      have hmod : x % d < d := Nat.mod_lt x hd
      have hdm' : (d : ℝ) * (x / d : ℕ) + (x % d : ℕ) = (k : ℝ) * 2 ^ 48 := by rw [← hk]; exact_mod_cast hdm
      have hmod' : ((x % d : ℕ) : ℝ) < d := by exact_mod_cast hmod
      rw [Nat.cast_add, cO48_cast]
      have hdiff : (k : ℝ) / d * 2 ^ 48 - (2 ^ 96 + (x / d : ℕ) - 2 ^ 96) = ((x % d : ℕ) : ℝ) / d := by
        have : (k : ℝ) * 2 ^ 48 - (d : ℝ) * (x / d : ℕ) = (x % d : ℕ) := by linarith
        field_simp; linarith
      rw [hdiff, abs_of_nonneg (by positivity)]
      split_ifs with hbeq
      · have h0 : x % d = 0 := Nat.eq_of_beq_eq_true hbeq
        rw [h0, Nat.cast_zero, zero_div]
      · rw [Nat.cast_one, div_le_iff₀ hdr]; linarith
    | negSucc k =>
      unfold B48.ofRat; dsimp only
      have hk : ((Nat.shiftLeft (Nat.add k 1) 48 : ℕ) : ℝ) = ((k : ℝ) + 1) * 2 ^ 48 := by
        rw [shl48_cast, Nat.add_eq, Nat.cast_add, Nat.cast_one]
      generalize Nat.shiftLeft (Nat.add k 1) 48 = x at hk ⊢
      rw [Int.cast_negSucc, Nat.sub_eq, Nat.sub_eq, Nat.add_eq, natDiv_eq, natMod_eq]
      have hdm : d * (x / d) + x % d = x := Nat.div_add_mod x d
      have hmod : x % d < d := Nat.mod_lt x hd
      have hdm' : (d : ℝ) * (x / d : ℕ) + (x % d : ℕ) = ((k : ℝ) + 1) * 2 ^ 48 := by rw [← hk]; exact_mod_cast hdm
      have hmod' : ((x % d : ℕ) : ℝ) < d := by exact_mod_cast hmod
      rw [natsub48_cast, cO48_cast, Nat.cast_add, Nat.cast_one]
      set q := x / d
      set r := x % d
      have hres : (0 : ℝ) ≤ ((q - B48.cO : ℕ) : ℝ) := Nat.cast_nonneg _
      have hfrac : ((k : ℝ) + 1) * 2 ^ 48 / d - (q : ℝ) = (r : ℝ) / d := by
        field_simp; linarith
      have hdiff : -((k : ℝ) + 1) / d * 2 ^ 48 -
          (2 ^ 96 - (q : ℝ) + ((q - B48.cO : ℕ) : ℝ) - 2 ^ 96) =
          -((r : ℝ) / d) - ((q - B48.cO : ℕ) : ℝ) := by
        have : -((k : ℝ) + 1) / d * 2 ^ 48 = -(((k : ℝ) + 1) * 2 ^ 48 / d) := by ring
        linarith
      rw [hdiff, abs_le]
      have hr0 : 0 ≤ (r : ℝ) / d := div_nonneg (Nat.cast_nonneg _) hdr.le
      have hr1 : (r : ℝ) / d < 1 := (div_lt_one hdr).mpr hmod'
      split_ifs with hbeq
      · have h0 : r = 0 := Nat.eq_of_beq_eq_true hbeq
        rw [h0, Nat.cast_zero, zero_div, Nat.cast_add, Nat.cast_zero]; constructor <;> linarith
      · rw [Nat.cast_add, Nat.cast_one]; constructor <;> linarith

/-! ## 3. `fromShifted`, `fromNonnegBounds`, Field & Lattice Operations -/

private theorem Bin48_fromShifted {loS hiE sh : ℕ} {k : Bool} {x : ℝ}
    (hlo : (loS : ℝ) - (sh : ℝ) ≤ x * 2 ^ 48 + 2 ^ 96)
    (hhi : x * 2 ^ 48 + 2 ^ 96 ≤ (hiE : ℝ)) :
    Bin48 (B48.fromShifted loS hiE sh k) x := by
  rw [Bin48_iff_scaled]; unfold B48.fromShifted
  simp only [Nat.add_eq, Nat.sub_eq]
  have h1 := shr48_le (loS + hiE - sh) 1
  have h2 := shr48_gt (loS + hiE - sh) 1
  have h3 := shr48_gt (hiE + sh - loS) 1
  have hns1 := natsub48_cast (loS + hiE) sh
  have hns2 := natsub48_cast (hiE + sh) loS
  push_cast at h1 h2 h3 hns1 hns2 ⊢
  rw [abs_le]; constructor <;> linarith

theorem Bin48_fromNonnegBounds {lo hi : ℕ} {k : Bool} {x : ℝ}
    (hlo : (lo : ℝ) / 2 ^ 48 ≤ x) (hhi : x ≤ (hi : ℝ) / 2 ^ 48) :
    Bin48 (B48.fromNonnegBounds lo hi k) x := by
  rw [Bin48_iff_scaled]; unfold B48.fromNonnegBounds B48.natMax
  have hS : (0 : ℝ) < 2 ^ 48 := by positivity
  have hlo' : (lo : ℝ) ≤ x * 2 ^ 48 := (div_le_iff₀ hS).mp hlo
  have hhi' : x * 2 ^ 48 ≤ (hi : ℝ) := (le_div_iff₀ hS).mp hhi
  set mid := Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1
  have hle_lohi : lo ≤ hi := by exact_mod_cast (le_trans hlo' hhi')
  have hmid_eq : mid = (lo + hi + 1) / 2 := by
    dsimp [mid]; change (lo + hi + 1) >>> 1 = _; rw [Nat.shiftRight_eq_div_pow]
  have hmid_ge : lo ≤ mid := by omega
  have hmid_le : mid ≤ hi := by omega
  simp only [Nat.add_eq, Nat.sub_eq]
  rw [Nat.cast_add, cO48_cast]
  have hrad_lo : (mid : ℝ) - (lo : ℝ) ≤
      ((if Nat.blt (mid - lo) (hi - mid) then hi - mid else mid - lo : ℕ) : ℝ) := by
    split_ifs with hlt
    · have hlt' : mid - lo < hi - mid := Eq.mp Nat.blt_eq hlt
      have : mid - lo ≤ hi - mid := hlt'.le
      rw [← Nat.cast_sub hmid_ge]; exact_mod_cast this
    · rw [← Nat.cast_sub hmid_ge]
  have hrad_hi : (hi : ℝ) - (mid : ℝ) ≤
      ((if Nat.blt (mid - lo) (hi - mid) then hi - mid else mid - lo : ℕ) : ℝ) := by
    split_ifs with hlt
    · rw [← Nat.cast_sub hmid_le]
    · have hge : hi - mid ≤ mid - lo := Nat.le_of_not_lt fun h => hlt (Nat.blt_eq.mpr h)
      rw [← Nat.cast_sub hmid_le]; exact_mod_cast hge
  rw [abs_le]; constructor <;> linarith

theorem Bmem48_add {a b : B48} {x y : ℝ} (ha : Bmem48 a x) (hb : Bmem48 b y) :
    Bmem48 (B48.add a b) (x + y) := by
  intro hok; unfold B48.add at hok ⊢
  simp only [Bool.and_eq_true] at hok
  have hx := (Bin48_iff_scaled a x).mp (ha hok.1)
  have hy := (Bin48_iff_scaled b y).mp (hb hok.2)
  rw [Bin48_iff_scaled]; simp only [Nat.add_eq, Nat.sub_eq]
  rw [natsub48_cast, cO48_cast]; push_cast
  have hnn : (0 : ℝ) ≤ ((B48.cO - (a.M + b.M) : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [abs_le] at hx hy ⊢; constructor <;> linarith

theorem Bmem48_neg {a : B48} {x : ℝ} (ha : Bmem48 a x) : Bmem48 (B48.neg a) (-x) := by
  intro hok; unfold B48.neg at hok ⊢
  have hx := (Bin48_iff_scaled a x).mp (ha hok)
  rw [Bin48_iff_scaled]; simp only [Nat.add_eq, Nat.sub_eq]
  rw [natsub48_cast, cO2_48_cast]; push_cast
  have hnn : (0 : ℝ) ≤ ((a.M - B48.cO2 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [abs_le] at hx ⊢; constructor <;> linarith

theorem Bmem48_sub {a b : B48} {x y : ℝ} (ha : Bmem48 a x) (hb : Bmem48 b y) :
    Bmem48 (B48.sub a b) (x - y) := by
  rw [sub_eq_add_neg]; exact Bmem48_add ha (Bmem48_neg hb)

theorem Bmem48_mul {a b : B48} {x y : ℝ} (ha : Bmem48 a x) (hb : Bmem48 b y) :
    Bmem48 (B48.mul a b) (x * y) := by
  intro hok; unfold B48.mul at hok ⊢
  simp only [Bool.and_eq_true] at hok
  have hx := (Bin48_iff_scaled a x).mp (ha hok.1)
  have hy := (Bin48_iff_scaled b y).mp (hb hok.2)
  rw [Bin48_iff_scaled]; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
  set ma : ℝ := (a.M : ℝ) - 2 ^ 96
  set mb : ℝ := (b.M : ℝ) - 2 ^ 96
  set dx : ℝ := x * 2 ^ 48 - ma
  set dy : ℝ := y * 2 ^ 48 - mb
  have hprod : x * y * 2 ^ 48 - ma * mb / 2 ^ 48 =
      (ma * dy + (mb + dy) * dx) / 2 ^ 48 := by
    dsimp [dx, dy]; field_simp; ring
  have hmbdy : |mb + dy| ≤ |mb| + (b.R : ℝ) :=
    le_trans (abs_add_le _ _) (by linarith [hy])
  have herr_num : |ma * dy + (mb + dy) * dx| ≤
      |ma| * (b.R : ℝ) + (|mb| + (b.R : ℝ)) * (a.R : ℝ) := by
    have h1 : |ma * dy| ≤ |ma| * (b.R : ℝ) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
    have h2 : |(mb + dy) * dx| ≤ (|mb| + (b.R : ℝ)) * (a.R : ℝ) := by
      rw [abs_mul]; exact mul_le_mul hmbdy hx (abs_nonneg _) (by positivity)
    exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
  have hsh_cast : ((Nat.shiftLeft (a.M + b.M) 96 : ℕ) : ℝ) = ((a.M : ℝ) + (b.M : ℝ)) * 2 ^ 96 := by
    rw [shl48_cast, Nat.cast_add]
  generalize Nat.shiftLeft (a.M + b.M) 96 = sh at hsh_cast ⊢
  set ab := a.M * b.M + B48.cC
  have hab_sh : (ab : ℝ) - (sh : ℝ) = ma * mb + 2 ^ 96 * 2 ^ 48 := by
    dsimp [ab, ma, mb]
    rw [Nat.cast_add, Nat.cast_mul, cC48_cast, hsh_cast]; ring
  set mS : ℝ := ((Nat.shiftRight (ab - sh) 48 : ℕ) : ℝ)
  set rS : ℝ := ((Nat.shiftRight (sh - ab) 48 : ℕ) : ℝ)
  set radS : ℝ := ((Nat.shiftRight (a.am * b.R + (b.am + b.R) * a.R) 48 : ℕ) : ℝ)
  have hmid_le : mS ≤ ((ab - sh : ℕ) : ℝ) / 2 ^ 48 := shr48_le (ab - sh) 48
  have hmid_gt : ((ab - sh : ℕ) : ℝ) / 2 ^ 48 - 1 < mS := shr48_gt (ab - sh) 48
  have hres_le : rS ≤ ((sh - ab : ℕ) : ℝ) / 2 ^ 48 := shr48_le (sh - ab) 48
  have hres_gt : ((sh - ab : ℕ) : ℝ) / 2 ^ 48 - 1 < rS := shr48_gt (sh - ab) 48
  have hns := natsub48_cast ab sh
  have hrad_gt : (|ma| * (b.R : ℝ) + (|mb| + (b.R : ℝ)) * (a.R : ℝ)) / 2 ^ 48 - 1 < radS := by
    have h := shr48_gt (a.am * b.R + (b.am + b.R) * a.R) 48
    have hrad_cast : ((a.am * b.R + (b.am + b.R) * a.R : ℕ) : ℝ) =
        |ma| * (b.R : ℝ) + (|mb| + (b.R : ℝ)) * (a.R : ℝ) := by
      push_cast; rw [am48_cast a, am48_cast b]
    rwa [hrad_cast] at h
  have herr : |x * y * 2 ^ 48 - ma * mb / 2 ^ 48| ≤
      (|ma| * (b.R : ℝ) + (|mb| + (b.R : ℝ)) * (a.R : ℝ)) / 2 ^ 48 := by
    rw [hprod, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48)]
    exact div_le_div_of_nonneg_right herr_num (by positivity)
  have hsub_eq : ((ab - sh : ℕ) : ℝ) / 2 ^ 48 - 2 ^ 96 - ma * mb / 2 ^ 48 =
      ((sh - ab : ℕ) : ℝ) / 2 ^ 48 := by
    rw [hns, show ((ab : ℝ) - (sh : ℝ) + ((sh - ab : ℕ) : ℝ)) / 2 ^ 48 =
      ((ab : ℝ) - (sh : ℝ)) / 2 ^ 48 + ((sh - ab : ℕ) : ℝ) / 2 ^ 48 by ring, hab_sh]
    ring
  have hnn_res : (0 : ℝ) ≤ ((sh - ab : ℕ) : ℝ) / 2 ^ 48 :=
    div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hmid_diff : |(mS - 2 ^ 96) - ma * mb / 2 ^ 48| ≤ rS + 2 := by
    rw [abs_le]; constructor <;> linarith only [hmid_le, hmid_gt, hres_le, hres_gt, hsub_eq, hnn_res]
  change |x * y * 2 ^ 48 - (mS - 2 ^ 96)| ≤ (((Nat.shiftRight (a.am * b.R + (b.am + b.R) * a.R) 48) + 3 + (Nat.shiftRight (sh - ab) 48) : ℕ) : ℝ)
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
  change |x * y * 2 ^ 48 - (mS - 2 ^ 96)| ≤ radS + 3 + rS
  rw [abs_le] at herr hmid_diff ⊢
  constructor <;> linarith only [herr.1, herr.2, hmid_diff.1, hmid_diff.2, hrad_gt]

theorem Bmem48_sq {a : B48} {x : ℝ} (ha : Bmem48 a x) : Bmem48 (B48.sq a) (x ^ 2) := by
  intro hok; unfold B48.sq at hok ⊢
  have haok : a.ok = true := by
    dsimp only at hok; split_ifs at hok
    · rw [B48_ok_mk] at hok; exact hok
    · rw [B48_fromNonnegBounds_ok] at hok; exact hok
  have hx := (Bin48_iff_scaled a x).mp (ha haok)
  set ma : ℝ := (a.M : ℝ) - 2 ^ 96
  have ham : (a.am : ℝ) = |ma| := am48_cast a
  have hax_hi : |x| * 2 ^ 48 ≤ (a.am : ℝ) + (a.R : ℝ) := by
    have h1 : |x * 2 ^ 48| ≤ |ma| + (a.R : ℝ) := by
      have := abs_sub_abs_le_abs_sub (x * 2 ^ 48) ma; linarith
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48)] at h1; linarith
  have hax_lo : ((a.am - a.R : ℕ) : ℝ) ≤ |x| * 2 ^ 48 := by
    rcases le_total a.am a.R with hle | hle
    · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero]; positivity
    · rw [Nat.cast_sub hle, ham]
      have h1 : |ma| - |x * 2 ^ 48| ≤ (a.R : ℝ) := by
        have := abs_sub_abs_le_abs_sub ma (x * 2 ^ 48); rw [abs_sub_comm ma (x * 2 ^ 48)] at this; linarith
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48)] at h1; linarith
  dsimp only
  split_ifs with hzero
  · have hz : a.am + a.R = 0 := Nat.eq_of_beq_eq_true hzero
    have hx0 : x = 0 := by
      have hz' : (a.am : ℝ) + (a.R : ℝ) = 0 := by exact_mod_cast hz
      have h2 : (0 : ℝ) < 2 ^ 48 := by positivity
      have hax0 : |x| * 2 ^ 48 ≤ 0 := by linarith [hax_hi, hz']
      have : |x| ≤ 0 := by nlinarith
      exact abs_eq_zero.mp (le_antisymm this (abs_nonneg x))
    rw [hx0, zero_pow (by norm_num), Bin48_iff_scaled, cO48_cast]; norm_num
  · apply Bin48_fromNonnegBounds
    · simp only [Nat.sub_eq, Nat.mul_eq]
      have hsq_lo : (((a.am - a.R) * (a.am - a.R) : ℕ) : ℝ) ≤ x ^ 2 * 2 ^ 96 := by
        push_cast
        have h1 : (((a.am - a.R : ℕ) : ℝ)) ^ 2 ≤ (|x| * 2 ^ 48) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hax_lo 2
        have h2 : (|x| * 2 ^ 48) ^ 2 = x ^ 2 * 2 ^ 96 := by rw [mul_pow, sq_abs]; ring
        linarith
      have hshr := shr48_le ((a.am - a.R) * (a.am - a.R)) 48
      have hS : (0 : ℝ) < 2 ^ 48 := by positivity
      rw [div_le_iff₀ hS]
      have h1 := mul_le_mul_of_nonneg_right hshr hS.le
      rw [div_mul_cancel₀ _ hS.ne'] at h1
      have h2 := le_trans h1 hsq_lo
      nlinarith
    · simp only [Nat.add_eq, Nat.mul_eq]
      have hsq_hi : x ^ 2 * 2 ^ 96 ≤ (((a.am + a.R) * (a.am + a.R) : ℕ) : ℝ) := by
        push_cast
        have h1 : (|x| * 2 ^ 48) ^ 2 ≤ ((a.am : ℝ) + (a.R : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hax_hi 2
        have h2 : (|x| * 2 ^ 48) ^ 2 = x ^ 2 * 2 ^ 96 := by rw [mul_pow, sq_abs]; ring
        linarith
      have hshr := shr48_gt ((a.am + a.R) * (a.am + a.R)) 48
      have hS : (0 : ℝ) < 2 ^ 48 := by positivity
      rw [le_div_iff₀ hS, Nat.cast_add, Nat.cast_one]
      have hdiv : x ^ 2 * 2 ^ 48 ≤ (((a.am + a.R) * (a.am + a.R) : ℕ) : ℝ) / 2 ^ 48 := by
        rw [le_div_iff₀ hS]; linarith [hsq_hi]
      linarith [hshr, hdiv]

theorem Bmem48_inv {a : B48} {x : ℝ} (ha : Bmem48 a x) : Bmem48 (B48.inv a) x⁻¹ := by
  intro hok; unfold B48.inv B48.invV at hok ⊢
  simp only [Bool.and_eq_true] at hok
  have hlt : a.R < a.am := Eq.mp Nat.blt_eq hok.2
  have hx := (Bin48_iff_scaled a x).mp (ha hok.1)
  set ma : ℝ := (a.M : ℝ) - 2 ^ 96
  have ham : (a.am : ℝ) = |ma| := am48_cast a
  have hlt' : (a.R : ℝ) < |ma| := by rw [← ham]; exact_mod_cast hlt
  have hD_pos_nat : 0 < a.invD := by
    unfold B48.invD; simp only [Nat.sub_eq, Nat.mul_eq]
    exact Nat.sub_pos_of_lt (Nat.mul_lt_mul_of_lt_of_lt hlt hlt)
  have hD_cast : (a.invD : ℝ) = ma ^ 2 - (a.R : ℝ) ^ 2 := by
    unfold B48.invD; simp only [Nat.sub_eq, Nat.mul_eq]
    have hsq : a.R * a.R ≤ a.am * a.am := Nat.mul_le_mul hlt.le hlt.le
    rw [Nat.cast_sub hsq, Nat.cast_mul, Nat.cast_mul, ham, ← sq, sq_abs, ← sq]
  have hD_pos : 0 < ma ^ 2 - (a.R : ℝ) ^ 2 := by
    rw [← hD_cast]; exact_mod_cast hD_pos_nat
  have hx_ne : x ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_sub, abs_neg] at hx; linarith
  have hsym : |x⁻¹ * 2 ^ 48 - ma * 2 ^ 96 / (ma ^ 2 - (a.R : ℝ) ^ 2)| ≤
      (a.R : ℝ) * 2 ^ 96 / (ma ^ 2 - (a.R : ℝ) ^ 2) := by
    set u := x * 2 ^ 48
    have hu_sq : (u - ma) ^ 2 ≤ (a.R : ℝ) ^ 2 := by
      have hR_abs : |(a.R : ℝ)| = (a.R : ℝ) := abs_of_nonneg (Nat.cast_nonneg a.R)
      have h1 : |u - ma| ≤ |(a.R : ℝ)| := by rw [hR_abs]; exact hx
      exact sq_le_sq.mpr h1
    have hkey : ((ma ^ 2 - (a.R : ℝ) ^ 2) - u * ma) ^ 2 ≤ ((a.R : ℝ) * |u|) ^ 2 := by
      have e : ((ma ^ 2 - (a.R : ℝ) ^ 2) - u * ma) ^ 2 - ((a.R : ℝ) * |u|) ^ 2 =
          (ma ^ 2 - (a.R : ℝ) ^ 2) * ((u - ma) ^ 2 - (a.R : ℝ) ^ 2) := by
        rw [mul_pow, sq_abs]; ring
      have hle0 : (ma ^ 2 - (a.R : ℝ) ^ 2) * ((u - ma) ^ 2 - (a.R : ℝ) ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hD_pos.le (by linarith)
      linarith
    have habs : |(ma ^ 2 - (a.R : ℝ) ^ 2) - u * ma| ≤ (a.R : ℝ) * |u| := by
      have h := sq_le_sq.mp hkey
      rwa [abs_of_nonneg (by positivity : 0 ≤ (a.R : ℝ) * |u|)] at h
    have hu_ne : u ≠ 0 := mul_ne_zero hx_ne (by positivity)
    have heq : x⁻¹ * 2 ^ 48 - ma * 2 ^ 96 / (ma ^ 2 - (a.R : ℝ) ^ 2) =
        ((ma ^ 2 - (a.R : ℝ) ^ 2) - u * ma) * 2 ^ 96 / (u * (ma ^ 2 - (a.R : ℝ) ^ 2)) := by
      dsimp [u]; field_simp [hx_ne, hD_pos.ne']
    rw [heq, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 96),
        abs_mul, abs_of_pos hD_pos]
    have hau : 0 < |u| := abs_pos.mpr hu_ne
    rw [div_le_div_iff₀ (by positivity) hD_pos]
    have hmul := mul_le_mul_of_nonneg_right habs (by positivity : 0 ≤ (2 : ℝ) ^ 96 * (ma ^ 2 - (a.R : ℝ) ^ 2))
    linarith
  rw [Bin48_iff_scaled]; simp only [Nat.add_eq, Nat.sub_eq, natDiv_eq]
  set d := a.invD
  set posQ := Nat.shiftLeft (a.M - B48.cO) 96 / d
  set negQ := Nat.shiftLeft (B48.cO - a.M) 96 / d
  set radQ := Nat.shiftLeft a.R 96 / d
  have hdiv_le : ∀ n : ℕ, ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := fun n => by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hD_pos_nat
    rw [le_div_iff₀ hd']; exact_mod_cast Nat.div_mul_le_self n d
  have hdiv_gt : ∀ n : ℕ, (n : ℝ) / (d : ℝ) - 1 < ((n / d : ℕ) : ℝ) := fun n => by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hD_pos_nat
    have hdm : (d : ℝ) * (n / d : ℕ) + (n % d : ℕ) = (n : ℝ) := by exact_mod_cast Nat.div_add_mod n d
    have hmod : ((n % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt n hD_pos_nat
    have : (n : ℝ) / d - (n / d : ℕ) = (n % d : ℕ) / d := by rw [← hdm]; field_simp; ring
    have : ((n % d : ℕ) : ℝ) / d < 1 := (div_lt_one hd').mpr hmod
    linarith
  have hpos_le := hdiv_le (Nat.shiftLeft (a.M - B48.cO) 96)
  have hpos_gt := hdiv_gt (Nat.shiftLeft (a.M - B48.cO) 96)
  have hneg_le := hdiv_le (Nat.shiftLeft (B48.cO - a.M) 96)
  have hneg_gt := hdiv_gt (Nat.shiftLeft (B48.cO - a.M) 96)
  have hrad_gt := hdiv_gt (Nat.shiftLeft a.R 96)
  rw [shl48_cast, hD_cast] at hpos_le hpos_gt hneg_le hneg_gt hrad_gt
  have hma_split : (((a.M - B48.cO : ℕ) : ℝ) - ((B48.cO - a.M : ℕ) : ℝ)) = ma := by
    have := natsub48_cast a.M B48.cO; rw [cO48_cast] at this; dsimp [ma]; linarith
  have hfrac_diff : ((a.M - B48.cO : ℕ) : ℝ) * 2 ^ 96 / (ma ^ 2 - (a.R : ℝ) ^ 2) -
      ((B48.cO - a.M : ℕ) : ℝ) * 2 ^ 96 / (ma ^ 2 - (a.R : ℝ) ^ 2) =
      ma * 2 ^ 96 / (ma ^ 2 - (a.R : ℝ) ^ 2) := by
    rw [← sub_div, ← sub_mul, hma_split]
  rw [natsub48_cast (B48.cO + posQ) negQ, Nat.cast_add, cO48_cast, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
  have hres_nn : (0 : ℝ) ≤ ((negQ - (B48.cO + posQ) : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [abs_le] at hsym ⊢
  constructor <;> linarith only [hsym.1, hsym.2, hpos_le, hpos_gt, hneg_le, hneg_gt, hrad_gt, hfrac_diff, hres_nn]

theorem Bmem48_div {a b : B48} {x y : ℝ} (ha : Bmem48 a x) (hb : Bmem48 b y) :
    Bmem48 (B48.div a b) (x / y) := by
  rw [div_eq_mul_inv]; exact Bmem48_mul ha (Bmem48_inv hb)

theorem Bmem48_scalePow2 {a : B48} {x : ℝ} (ha : Bmem48 a x) (k : ℤ) :
    Bmem48 (B48.scalePow2 a k) (x * (2 : ℝ) ^ k) := by
  intro hok; unfold B48.scalePow2 at hok ⊢
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast] at hok ⊢
    have hx := (Bin48_iff_scaled a x).mp (ha hok)
    rw [Bin48_iff_scaled]; simp only [Nat.add_eq, Nat.sub_eq]
    rw [natsub48_cast (B48.cO + Nat.shiftLeft (a.M - B48.cO) n) (Nat.shiftLeft (B48.cO - a.M) n),
        Nat.cast_add, cO48_cast, Nat.cast_add, shl48_cast, shl48_cast, shl48_cast]
    have hma : (((a.M - B48.cO : ℕ) : ℝ) - ((B48.cO - a.M : ℕ) : ℝ)) = (a.M : ℝ) - 2 ^ 96 := by
      have := natsub48_cast a.M B48.cO; rw [cO48_cast] at this; linarith
    have hres : (0 : ℝ) ≤ ((Nat.shiftLeft (B48.cO - a.M) n - (B48.cO + Nat.shiftLeft (a.M - B48.cO) n) : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ 2 ^ n := by positivity
    rw [abs_le] at hx ⊢
    have h1 := mul_le_mul_of_nonneg_right hx.1 h2
    have h3 := mul_le_mul_of_nonneg_right hx.2 h2
    have e1 : (x * 2 ^ n) * 2 ^ 48 - (((a.M - B48.cO : ℕ) : ℝ) * 2 ^ n - ((B48.cO - a.M : ℕ) : ℝ) * 2 ^ n) =
        (x * 2 ^ 48 - ((a.M : ℝ) - 2 ^ 96)) * 2 ^ n := by
      rw [← sub_mul, hma]; ring
    constructor <;> linarith only [h1, h3, e1, hres]
  | negSucc n =>
    simp only [zpow_negSucc] at hok ⊢
    have hx := (Bin48_iff_scaled a x).mp (ha hok)
    rw [Bin48_iff_scaled]; simp only [Nat.add_eq, Nat.sub_eq]
    set s := n + 1
    have h2 : (0 : ℝ) < 2 ^ s := by positivity
    have hp_le := shr48_le (a.M - B48.cO) s
    have hp_gt := shr48_gt (a.M - B48.cO) s
    have hn_le := shr48_le (B48.cO - a.M) s
    have hn_gt := shr48_gt (B48.cO - a.M) s
    have hr_gt := shr48_gt a.R s
    have hma : (((a.M - B48.cO : ℕ) : ℝ) - ((B48.cO - a.M : ℕ) : ℝ)) = (a.M : ℝ) - 2 ^ 96 := by
      have := natsub48_cast a.M B48.cO; rw [cO48_cast] at this; linarith
    rw [natsub48_cast (B48.cO + Nat.shiftRight (a.M - B48.cO) s) (Nat.shiftRight (B48.cO - a.M) s),
        Nat.cast_add, cO48_cast, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
    have hres : (0 : ℝ) ≤ ((Nat.shiftRight (B48.cO - a.M) s - (B48.cO + Nat.shiftRight (a.M - B48.cO) s) : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    rw [abs_le] at hx ⊢
    have h1 := div_le_div_of_nonneg_right hx.1 h2.le
    have h3 := div_le_div_of_nonneg_right hx.2 h2.le
    have e1 : x * ((2 : ℝ) ^ s)⁻¹ * 2 ^ 48 - (((a.M - B48.cO : ℕ) : ℝ) / 2 ^ s - ((B48.cO - a.M : ℕ) : ℝ) / 2 ^ s) =
        (x * 2 ^ 48 - ((a.M : ℝ) - 2 ^ 96)) / 2 ^ s := by
      rw [← sub_div, hma]; field_simp [h2.ne']
    have hneg_div : -((a.R : ℝ) / 2 ^ s) = -(a.R : ℝ) / 2 ^ s := by ring
    constructor <;> linarith only [h1, h3, e1, hneg_div, hres, hp_le, hp_gt, hn_le, hn_gt, hr_gt]

theorem Bmem48_hull_left {a b : B48} {x : ℝ} (ha : Bmem48 a x) : Bmem48 (B48.hull a b) x := by
  intro hok; unfold B48.hull at hok ⊢
  change (a.ok && b.ok) = true at hok; simp only [Bool.and_eq_true] at hok
  have hx := (Bin48_iff_scaled a x).mp (ha hok.1)
  rw [abs_le] at hx
  apply Bin48_fromShifted
  · unfold B48.natMin; simp only [Nat.add_eq]; split_ifs with h
    · push_cast; linarith
    · have hle : b.M + a.R ≤ a.M + b.R := Nat.le_of_not_lt fun ht => h (Nat.blt_eq.mpr ht)
      have hle' : (b.M : ℝ) + a.R ≤ (a.M : ℝ) + b.R := by exact_mod_cast hle
      push_cast; linarith
  · unfold B48.natMax; simp only [Nat.add_eq]; split_ifs with h
    · have hlt : a.M + a.R < b.M + b.R := Eq.mp Nat.blt_eq h
      have hlt' : (a.M : ℝ) + a.R < (b.M : ℝ) + b.R := by exact_mod_cast hlt
      push_cast; linarith
    · push_cast; linarith

theorem Bmem48_hull_right {a b : B48} {x : ℝ} (hb : Bmem48 b x) : Bmem48 (B48.hull a b) x := by
  intro hok; unfold B48.hull at hok ⊢
  change (a.ok && b.ok) = true at hok; simp only [Bool.and_eq_true] at hok
  have hx := (Bin48_iff_scaled b x).mp (hb hok.2)
  rw [abs_le] at hx
  apply Bin48_fromShifted
  · unfold B48.natMin; simp only [Nat.add_eq]; split_ifs with h
    · have hlt : a.M + b.R < b.M + a.R := Eq.mp Nat.blt_eq h
      have hlt' : (a.M : ℝ) + b.R < (b.M : ℝ) + a.R := by exact_mod_cast hlt
      push_cast; linarith
    · push_cast; linarith
  · unfold B48.natMax; simp only [Nat.add_eq]; split_ifs with h
    · push_cast; linarith
    · have hle : b.M + b.R ≤ a.M + a.R := Nat.le_of_not_lt fun ht => h (Nat.blt_eq.mpr ht)
      have hle' : (b.M : ℝ) + b.R ≤ (a.M : ℝ) + a.R := by exact_mod_cast hle
      push_cast; linarith

theorem Bmem48_hull_between {a b : B48} {lo hi x : ℝ}
    (ha : Bmem48 a lo) (hb : Bmem48 b hi) (h1 : lo ≤ x) (h2 : x ≤ hi) :
    Bmem48 (B48.hull a b) x := by
  intro hok
  have hlo := (Bin48_iff_Icc _ lo).mp (Bmem48_hull_left ha hok)
  have hhi := (Bin48_iff_Icc _ hi).mp (Bmem48_hull_right hb hok)
  exact (Bin48_iff_Icc _ x).mpr ⟨le_trans hlo.1 h1, le_trans h2 hhi.2⟩

theorem Bmem48_inter {a b : B48} {x : ℝ} (ha : Bmem48 a x) (hb : Bmem48 b x) :
    Bmem48 (B48.inter a b) x := by
  intro hok; unfold B48.inter at hok ⊢
  change (a.ok && b.ok) = true at hok; simp only [Bool.and_eq_true] at hok
  have hxa := (Bin48_iff_scaled a x).mp (ha hok.1)
  have hxb := (Bin48_iff_scaled b x).mp (hb hok.2)
  rw [abs_le] at hxa hxb
  apply Bin48_fromShifted
  · unfold B48.natMax; simp only [Nat.add_eq]; split_ifs <;> (push_cast; linarith)
  · unfold B48.natMin; simp only [Nat.add_eq]; split_ifs <;> (push_cast; linarith)

theorem Bmem48_min {a b : B48} {x y : ℝ} (ha : Bmem48 a x) (hb : Bmem48 b y) :
    Bmem48 (B48.min a b) (min x y) := by
  intro hok; unfold B48.min at hok ⊢
  change (a.ok && b.ok) = true at hok; simp only [Bool.and_eq_true] at hok
  have hxa := (Bin48_iff_scaled a x).mp (ha hok.1)
  have hxb := (Bin48_iff_scaled b y).mp (hb hok.2)
  rw [abs_le] at hxa hxb
  apply Bin48_fromShifted
  · unfold B48.natMin; simp only [Nat.add_eq]; split_ifs with h
    · have hlt : (a.M : ℝ) + b.R < (b.M : ℝ) + a.R := by exact_mod_cast (Eq.mp Nat.blt_eq h)
      push_cast; rcases le_total x y with hxy | hxy
      · rw [min_eq_left hxy]; linarith
      · rw [min_eq_right hxy]; linarith
    · have hle : (b.M : ℝ) + a.R ≤ (a.M : ℝ) + b.R := by
        exact_mod_cast (Nat.le_of_not_lt fun ht => h (Nat.blt_eq.mpr ht))
      push_cast; rcases le_total x y with hxy | hxy
      · rw [min_eq_left hxy]; linarith
      · rw [min_eq_right hxy]; linarith
  · unfold B48.natMin; simp only [Nat.add_eq]; split_ifs
    · push_cast; have := min_le_left x y; nlinarith
    · push_cast; have := min_le_right x y; nlinarith

theorem Bmem48_max {a b : B48} {x y : ℝ} (ha : Bmem48 a x) (hb : Bmem48 b y) :
    Bmem48 (B48.max a b) (max x y) := by
  intro hok; unfold B48.max at hok ⊢
  change (a.ok && b.ok) = true at hok; simp only [Bool.and_eq_true] at hok
  have hxa := (Bin48_iff_scaled a x).mp (ha hok.1)
  have hxb := (Bin48_iff_scaled b y).mp (hb hok.2)
  rw [abs_le] at hxa hxb
  apply Bin48_fromShifted
  · unfold B48.natMax; simp only [Nat.add_eq]; split_ifs
    · push_cast; have := le_max_right x y; nlinarith
    · push_cast; have := le_max_left x y; nlinarith
  · unfold B48.natMax; simp only [Nat.add_eq]; split_ifs with h
    · have hlt : (a.M : ℝ) + a.R < (b.M : ℝ) + b.R := by exact_mod_cast (Eq.mp Nat.blt_eq h)
      push_cast; rcases le_total x y with hxy | hxy
      · rw [max_eq_right hxy]; linarith
      · rw [max_eq_left hxy]; linarith
    · have hle : (b.M : ℝ) + b.R ≤ (a.M : ℝ) + a.R := by
        exact_mod_cast (Nat.le_of_not_lt fun ht => h (Nat.blt_eq.mpr ht))
      push_cast; rcases le_total x y with hxy | hxy
      · rw [max_eq_right hxy]; linarith
      · rw [max_eq_left hxy]; linarith

/-! ## 4. Comparisons & Endpoint Projections -/

theorem B48.pos_sound {a : B48} {x : ℝ} (h : B48.pos a = true) (ha : Bmem48 a x) : 0 < x := by
  unfold B48.pos at h; simp only [Bool.and_eq_true] at h
  have hlt : (2 : ℝ) ^ 96 + (a.R : ℝ) < (a.M : ℝ) := by
    rw [← cO48_cast]; exact_mod_cast (Eq.mp Nat.blt_eq h.2)
  have hx := (Bin48_iff_scaled a x).mp (ha h.1)
  rw [abs_le] at hx; nlinarith

theorem B48.nonneg_sound {a : B48} {x : ℝ} (h : B48.nonneg a = true) (ha : Bmem48 a x) : 0 ≤ x := by
  unfold B48.nonneg at h; simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.add_eq] at h
  have hle : B48.cO + a.R ≤ a.M :=
    Nat.le_of_not_lt fun ht => by rw [Nat.blt_eq.mpr ht] at h; cases h.2
  have hle' : (2 : ℝ) ^ 96 + (a.R : ℝ) ≤ (a.M : ℝ) := by rw [← cO48_cast]; exact_mod_cast hle
  have hx := (Bin48_iff_scaled a x).mp (ha h.1)
  rw [abs_le] at hx; nlinarith

theorem B48.lt_sound {a b : B48} {x y : ℝ} (h : B48.lt a b = true)
    (ha : Bmem48 a x) (hb : Bmem48 b y) : x < y := by
  unfold B48.lt at h; simp only [Bool.and_eq_true] at h
  have hlt : (a.M : ℝ) + ((a.R : ℝ) + (b.R : ℝ)) < (b.M : ℝ) := by
    exact_mod_cast (Eq.mp Nat.blt_eq h.2)
  have hxa := (Bin48_iff_scaled a x).mp (ha h.1.1)
  have hxb := (Bin48_iff_scaled b y).mp (hb h.1.2)
  rw [abs_le] at hxa hxb; nlinarith

theorem B48.le_sound {a b : B48} {x y : ℝ} (h : B48.le a b = true)
    (ha : Bmem48 a x) (hb : Bmem48 b y) : x ≤ y := by
  unfold B48.le at h; simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.add_eq] at h
  have hle : a.M + (a.R + b.R) ≤ b.M :=
    Nat.le_of_not_lt fun ht => by rw [Nat.blt_eq.mpr ht] at h; cases h.2
  have hle' : (a.M : ℝ) + ((a.R : ℝ) + (b.R : ℝ)) ≤ (b.M : ℝ) := by exact_mod_cast hle
  have hxa := (Bin48_iff_scaled a x).mp (ha h.1.1)
  have hxb := (Bin48_iff_scaled b y).mp (hb h.1.2)
  rw [abs_le] at hxa hxb; nlinarith

theorem B48.upperBall_exact (a : B48) :
    (a.upperBall).ok = a.ok ∧ (a.upperBall).mid = a.ubOf ∧ (a.upperBall).rad = 0 := by
  unfold B48.upperBall B48.ubOf B48.mid B48.rad
  refine ⟨rfl, ?_, by simp⟩
  simp only [Nat.add_eq]; push_cast; ring

theorem Bmem48_upperBall (a : B48) : Bmem48 a.upperBall a.ubOf := by
  intro _; unfold Bin48; rw [a.upperBall_exact.2.1, a.upperBall_exact.2.2]; simp

theorem Bmem48_lowerBall (a : B48) : Bmem48 a.lowerBall a.lbOf := by
  intro _; rw [Bin48_iff_scaled]; unfold B48.lowerBall B48.lbOf B48.mid B48.rad
  simp only [Nat.sub_eq]; rw [natsub48_cast a.M a.R]
  have hnn : (0 : ℝ) ≤ ((a.R - a.M : ℕ) : ℝ) := Nat.cast_nonneg _
  have e : (((a.M : ℝ) - 2 ^ 96) / 2 ^ 48 - (a.R : ℝ) / 2 ^ 48) * 2 ^ 48 -
      ((a.M : ℝ) - (a.R : ℝ) + ((a.R - a.M : ℕ) : ℝ) - 2 ^ 96) =
      -((a.R - a.M : ℕ) : ℝ) := by ring
  rw [e, abs_neg, abs_of_nonneg hnn]

theorem Bmem48_midBall (a : B48) : Bmem48 a.midBall a.mid := by
  intro _; unfold Bin48 B48.midBall B48.mid B48.rad; simp

theorem Bmem48_radBall (a : B48) : Bmem48 a.radBall a.rad := by
  intro _; rw [Bin48_iff_scaled]; unfold B48.radBall B48.rad; simp only [Nat.add_eq]
  rw [Nat.cast_add, cO48_cast]
  have e : (a.R : ℝ) / 2 ^ 48 * 2 ^ 48 - (2 ^ 96 + (a.R : ℝ) - 2 ^ 96) = 0 := by ring
  rw [e]; simp

theorem B48.absMax_ge {a : B48} {x : ℝ} (ha : Bin48 a x) :
    |x| ≤ a.absMax.mid ∧ a.absMax.rad = 0 := by
  have hx := (Bin48_iff_scaled a x).mp ha
  unfold B48.absMax B48.mid B48.rad
  refine ⟨?_, by simp⟩
  simp only [Nat.add_eq]; rw [Nat.cast_add, Nat.cast_add, cO48_cast, am48_cast]
  have h1 : |x * 2 ^ 48| ≤ |(a.M : ℝ) - 2 ^ 96| + (a.R : ℝ) := by
    have := abs_sub_abs_le_abs_sub (x * 2 ^ 48) ((a.M : ℝ) - 2 ^ 96); linarith
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48)] at h1
  have hS : (0 : ℝ) < 2 ^ 48 := by positivity
  rw [le_div_iff₀ hS]; linarith

theorem Bmem48_absMax (a : B48) : Bmem48 a.absMax a.absMax.mid := by
  intro _; unfold Bin48; rw [show a.absMax.rad = 0 by unfold B48.absMax B48.rad; simp]; simp

/-! ## 5. Endpoint Square Root (`sqrt` & `sqrtNonneg`) -/

private lemma sqrtE48_bound {s N : ℕ} (hs : 0 < s) :
    |Real.sqrt (N : ℝ) - (s : ℝ)| ≤ ((B48.sqrtE s N : ℕ) : ℝ) := by
  unfold B48.sqrtE
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hsqrt_nn : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  have hmul : |Real.sqrt (N : ℝ) - (s : ℝ)| * (Real.sqrt (N : ℝ) + (s : ℝ)) =
      |(N : ℝ) - (s : ℝ) ^ 2| := by
    rw [← abs_of_pos (by linarith : 0 < Real.sqrt (N : ℝ) + (s : ℝ)), ← abs_mul]
    have e : (Real.sqrt (N : ℝ) - (s : ℝ)) * (Real.sqrt (N : ℝ) + (s : ℝ)) =
        (N : ℝ) - (s : ℝ) ^ 2 := by
      have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
      nlinarith
    rw [e]
  have h1 : |Real.sqrt (N : ℝ) - (s : ℝ)| ≤ |(N : ℝ) - (s : ℝ) ^ 2| / (s : ℝ) := by
    rw [le_div_iff₀ hs']
    have : |Real.sqrt (N : ℝ) - (s : ℝ)| * (s : ℝ) ≤
        |Real.sqrt (N : ℝ) - (s : ℝ)| * (Real.sqrt (N : ℝ) + (s : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    linarith
  have hdiff : (((s * s - N) + (N - s * s) : ℕ) : ℝ) = |(N : ℝ) - (s : ℝ) ^ 2| := by
    rcases le_total (s * s) N with h | h
    · have h' : (s : ℝ) ^ 2 ≤ (N : ℝ) := by
        have : ((s * s : ℕ) : ℝ) ≤ N := by exact_mod_cast h
        rw [Nat.cast_mul] at this; linarith
      rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, Nat.cast_mul, abs_of_nonneg (by linarith)]; ring
    · have h' : (N : ℝ) ≤ (s : ℝ) ^ 2 := by
        have : (N : ℝ) ≤ ((s * s : ℕ) : ℝ) := by exact_mod_cast h
        rw [Nat.cast_mul] at this; linarith
      rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, Nat.cast_mul, abs_of_nonpos (by linarith)]; ring
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, natDiv_eq]
  set D := (s * s - N) + (N - s * s)
  have hdm : (s : ℝ) * (D / s : ℕ) + (D % s : ℕ) = (D : ℝ) := by exact_mod_cast Nat.div_add_mod D s
  have hmod : ((D % s : ℕ) : ℝ) < s := by exact_mod_cast Nat.mod_lt D hs
  have hdiv : (D : ℝ) / (s : ℝ) < ((D / s : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hs']; linarith
  rw [← hdiff] at h1
  push_cast; linarith

private lemma sqrtLo_le_sqrt (X : ℕ) (hv : B48.sqrtPtV X = true) :
    ((B48.sqrtLoNat X : ℕ) : ℝ) / 2 ^ 48 ≤ Real.sqrt ((X : ℝ) / 2 ^ 48) := by
  unfold B48.sqrtLoNat; unfold B48.sqrtPtV at hv
  split_ifs with h0
  · simp; positivity
  · simp only [h0, ↓reduceIte] at hv
    have hs : 0 < B48.newton (Nat.shiftLeft X 48) := Eq.mp Nat.blt_eq hv
    have hb := sqrtE48_bound (N := Nat.shiftLeft X 48) hs
    rw [abs_le] at hb
    have hsqrt_eq : Real.sqrt ((Nat.shiftLeft X 48 : ℕ) : ℝ) = Real.sqrt ((X : ℝ) / 2 ^ 48) * 2 ^ 48 := by
      rw [shl48_cast, Real.sqrt_div (Nat.cast_nonneg X), Real.sqrt_mul (Nat.cast_nonneg X)]
      have h48 : Real.sqrt (2 ^ 48 : ℝ) = 2 ^ 24 := by
        rw [show (2 ^ 48 : ℝ) = (2 ^ 24) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
      rw [h48]; ring
    have hS : (0 : ℝ) < 2 ^ 48 := by positivity
    rw [div_le_iff₀ hS, ← hsqrt_eq]
    simp only [Nat.sub_eq]
    rcases le_total (B48.newton (Nat.shiftLeft X 48)) (B48.sqrtE (B48.newton (Nat.shiftLeft X 48)) (Nat.shiftLeft X 48)) with h | h
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]; exact Real.sqrt_nonneg _
    · rw [Nat.cast_sub h]; linarith

private lemma sqrt_le_sqrtHi (X : ℕ) (hv : B48.sqrtPtV X = true) :
    Real.sqrt ((X : ℝ) / 2 ^ 48) ≤ ((B48.sqrtHiNat X : ℕ) : ℝ) / 2 ^ 48 := by
  unfold B48.sqrtHiNat; unfold B48.sqrtPtV at hv
  split_ifs with h0
  · have hX : X = 0 := Nat.eq_of_beq_eq_true h0
    rw [hX]; simp
  · simp only [h0, ↓reduceIte] at hv
    have hs : 0 < B48.newton (Nat.shiftLeft X 48) := Eq.mp Nat.blt_eq hv
    have hb := sqrtE48_bound (N := Nat.shiftLeft X 48) hs
    rw [abs_le] at hb
    have hsqrt_eq : Real.sqrt ((Nat.shiftLeft X 48 : ℕ) : ℝ) = Real.sqrt ((X : ℝ) / 2 ^ 48) * 2 ^ 48 := by
      rw [shl48_cast, Real.sqrt_div (Nat.cast_nonneg X), Real.sqrt_mul (Nat.cast_nonneg X)]
      have h48 : Real.sqrt (2 ^ 48 : ℝ) = 2 ^ 24 := by
        rw [show (2 ^ 48 : ℝ) = (2 ^ 24) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
      rw [h48]; ring
    have hS : (0 : ℝ) < 2 ^ 48 := by positivity
    rw [le_div_iff₀ hS, ← hsqrt_eq]; simp only [Nat.add_eq]; push_cast; linarith

theorem Bmem48_sqrtNonneg {a : B48} {x : ℝ} (ha : Bmem48 a x) :
    Bmem48 (B48.sqrtNonneg a) (Real.sqrt x) := by
  intro hok; unfold B48.sqrtNonneg at hok ⊢
  change (a.ok && a.sqrtNonnegV) = true at hok
  unfold B48.sqrtNonnegV at hok; simp only [Bool.and_eq_true] at hok
  have hx := (Bin48_iff_scaled a x).mp (ha hok.1)
  rw [abs_le] at hx
  apply Bin48_fromNonnegBounds
  · rcases le_total a.M (B48.cO + a.R) with h | h
    · have hlo0 : a.loNat = 0 := by unfold B48.loNat; simp only [Nat.sub_eq, Nat.add_eq]; exact Nat.sub_eq_zero_of_le h
      rw [hlo0]; unfold B48.sqrtLoNat; simp [Real.sqrt_nonneg]
    · apply le_trans (sqrtLo_le_sqrt a.loNat hok.2.1)
      apply Real.sqrt_le_sqrt
      unfold B48.loNat; simp only [Nat.sub_eq, Nat.add_eq]
      have hS : (0 : ℝ) < 2 ^ 48 := by positivity
      rw [Nat.cast_sub h, Nat.cast_add, cO48_cast, div_le_iff₀ hS]; linarith
  · apply le_trans _ (sqrt_le_sqrtHi a.hiNat hok.2.2)
    apply Real.sqrt_le_sqrt
    unfold B48.hiNat; simp only [Nat.sub_eq, Nat.add_eq]
    have hS : (0 : ℝ) < 2 ^ 48 := by positivity
    rw [le_div_iff₀ hS]
    rcases le_total (a.M + a.R) B48.cO with h | h
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
      have h' : (a.M : ℝ) + (a.R : ℝ) ≤ 2 ^ 96 := by rw [← cO48_cast]; exact_mod_cast h
      linarith
    · rw [Nat.cast_sub h, Nat.cast_add, cO48_cast]; linarith

theorem Bmem48_sqrt {a : B48} {x : ℝ} (ha : Bmem48 a x) :
    Bmem48 (B48.sqrt a) (Real.sqrt x) := by
  intro hok; unfold B48.sqrt at hok ⊢
  rw [B48_fromNonnegBounds_ok] at hok
  unfold B48.sqrtV B48.sqrtNonnegV at hok; simp only [Bool.and_eq_true] at hok
  have h1 : (B48.sqrtNonneg a).ok = true := by
    unfold B48.sqrtNonneg; rw [B48_fromNonnegBounds_ok]; unfold B48.sqrtNonnegV
    simp [hok.1, hok.2.2.1, hok.2.2.2]
  have hbn := Bmem48_sqrtNonneg ha h1
  unfold B48.sqrtNonneg at hbn
  exact (Bin48_fromNonnegBounds_ok_irrel _ _ _ _ _).mp hbn

/-! ## 6. Verified Scalar Constants & Lookup Tables (via `b96Sub` + `decide +kernel`) -/

private def checkConsts48 : Bool :=
  b96Sub B.ln2Ball B48.ln2.toB96 &&
  b96Sub (B.scalePow2 B.ln2Ball (-4)) B48.ln2Div16.toB96 &&
  b96Sub B.piBall B48.pi.toB96 &&
  b96Sub B.halfPiBall B48.halfPi.toB96 &&
  b96Sub B.twoPiBall B48.twoPi.toB96 &&
  b96Sub (B.scalePow2 B.piBall (-6)) B48.piDiv64.toB96 &&
  b96Sub (B.inv B.sqrt2Ball) B48.invSqrt2.toB96 &&
  b96Sub B.sqrtPiBall B48.sqrtPi.toB96 &&
  b96Sub B.invSqrtPiBall B48.invSqrtPi.toB96 &&
  b96Sub (B.scalePow2 B.invSqrtPiBall 1) B48.twoDivSqrtPi.toB96 &&
  b96Sub (B.div B.invSqrtPiBall B.sqrt2Ball) B48.invSqrt2Pi.toB96 &&
  b96Sub (B.sqrt (B.ofRat 3 5)) B48.sqrt3Div5.toB96 &&
  b96Sub (B.ofRat 1 3) B48.inv3.toB96 &&
  b96Sub (B.ofRat 1 5) B48.inv5.toB96 &&
  b96Sub (B.ofRat 1 6) B48.inv6.toB96 &&
  b96Sub (B.ofRat 1 7) B48.inv7.toB96 &&
  b96Sub (B.ofRat 1 9) B48.inv9.toB96 &&
  b96Sub (B.ofRat 1 18) B48.inv18.toB96 &&
  b96Sub (B.ofRat 1 24) B48.inv24.toB96 &&
  b96Sub (B.ofRat 1 120) B48.inv120.toB96 &&
  b96Sub (B.ofRat 1 720) B48.inv720.toB96 &&
  b96Sub (B.ofRat 1 2800) B48.inv2800.toB96 &&
  b96Sub (B.ofRat 1 5040) B48.inv5040.toB96 &&
  b96Sub (B.ofRat 1 40320) B48.inv40320.toB96

private theorem checkConsts48_ok : checkConsts48 = true := by decide +kernel

private def checkExp16TabLoop : Nat → Bool
  | 0 => true
  | j + 1 =>
    let ref := B.exp (B.mul (B.ofInt (Int.ofNat j)) (B.scalePow2 B.ln2Ball (-4)))
    b96Sub ref (B48.exp16Tab j).toB96 && checkExp16TabLoop j

private theorem checkExp16Tab_ok : checkExp16TabLoop 16 = true := by decide +kernel

private def checkSinCosTabLoop : Nat → Bool
  | 0 => true
  | j + 1 =>
    let arg := B.mul (B.ofInt (Int.ofNat j)) (B.scalePow2 B.piBall (-6))
    b96Sub (sinFast arg) (B48.sinTab j).toB96 &&
    b96Sub (cosFast arg) (B48.cosTab j).toB96 &&
    checkSinCosTabLoop j

private theorem checkSinCosTab_ok : checkSinCosTabLoop 33 = true := by decide +kernel

private def checkErfTabLoop : Nat → Bool
  | 0 => true
  | j + 1 =>
    let p := B.ofRat (Int.ofNat j) 16
    let refErf := B.sub B.one (erfcNonnegPtFast p)
    let refDErf := B.mul (B.scalePow2 B.invSqrtPiBall 1) (B.exp (B.neg (B.sq p)))
    b96Sub refErf (B48.erfTab j).toB96 &&
    b96Sub refDErf (B48.dErfTab j).toB96 &&
    checkErfTabLoop j

set_option maxHeartbeats 2000000 in
private theorem checkErfTab_ok : checkErfTabLoop 65 = true := by decide +kernel

private theorem consts_extract :
    b96Sub B.ln2Ball B48.ln2.toB96 = true ∧
    b96Sub (B.scalePow2 B.ln2Ball (-4)) B48.ln2Div16.toB96 = true ∧
    b96Sub B.piBall B48.pi.toB96 = true ∧
    b96Sub B.halfPiBall B48.halfPi.toB96 = true ∧
    b96Sub B.twoPiBall B48.twoPi.toB96 = true ∧
    b96Sub (B.scalePow2 B.piBall (-6)) B48.piDiv64.toB96 = true ∧
    b96Sub (B.inv B.sqrt2Ball) B48.invSqrt2.toB96 = true ∧
    b96Sub B.sqrtPiBall B48.sqrtPi.toB96 = true ∧
    b96Sub B.invSqrtPiBall B48.invSqrtPi.toB96 = true ∧
    b96Sub (B.scalePow2 B.invSqrtPiBall 1) B48.twoDivSqrtPi.toB96 = true ∧
    b96Sub (B.div B.invSqrtPiBall B.sqrt2Ball) B48.invSqrt2Pi.toB96 = true ∧
    b96Sub (B.sqrt (B.ofRat 3 5)) B48.sqrt3Div5.toB96 = true ∧
    b96Sub (B.ofRat 1 3) B48.inv3.toB96 = true ∧
    b96Sub (B.ofRat 1 5) B48.inv5.toB96 = true ∧
    b96Sub (B.ofRat 1 6) B48.inv6.toB96 = true ∧
    b96Sub (B.ofRat 1 7) B48.inv7.toB96 = true ∧
    b96Sub (B.ofRat 1 9) B48.inv9.toB96 = true ∧
    b96Sub (B.ofRat 1 18) B48.inv18.toB96 = true ∧
    b96Sub (B.ofRat 1 24) B48.inv24.toB96 = true ∧
    b96Sub (B.ofRat 1 120) B48.inv120.toB96 = true ∧
    b96Sub (B.ofRat 1 720) B48.inv720.toB96 = true ∧
    b96Sub (B.ofRat 1 2800) B48.inv2800.toB96 = true ∧
    b96Sub (B.ofRat 1 5040) B48.inv5040.toB96 = true ∧
    b96Sub (B.ofRat 1 40320) B48.inv40320.toB96 = true := by
  have h := checkConsts48_ok
  unfold checkConsts48 at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24⟩

theorem Bmem48_ln2 : Bmem48 B48.ln2 (Real.log 2) :=
  Bmem48_of_b96Sub Bmem_ln2Ball consts_extract.1

theorem Bmem48_ln2Div16 : Bmem48 B48.ln2Div16 (Real.log 2 / 16) := by
  have h : Bmem (B.scalePow2 B.ln2Ball (-4)) (Real.log 2 / 16) := by
    have := Bmem_scalePow2 Bmem_ln2Ball (-4)
    rwa [show Real.log 2 * (2 : ℝ) ^ (-4 : ℤ) = Real.log 2 / 16 by norm_num; ring] at this
  exact Bmem48_of_b96Sub h consts_extract.2.1

theorem Bmem48_pi : Bmem48 B48.pi Real.pi :=
  Bmem48_of_b96Sub Bmem_piBall consts_extract.2.2.1

theorem Bmem48_halfPi : Bmem48 B48.halfPi (Real.pi / 2) :=
  Bmem48_of_b96Sub Bmem_halfPiBall consts_extract.2.2.2.1

theorem Bmem48_twoPi : Bmem48 B48.twoPi (2 * Real.pi) :=
  Bmem48_of_b96Sub Bmem_twoPiBall consts_extract.2.2.2.2.1

theorem Bmem48_piDiv64 : Bmem48 B48.piDiv64 (Real.pi / 64) := by
  have h : Bmem (B.scalePow2 B.piBall (-6)) (Real.pi / 64) := by
    have := Bmem_scalePow2 Bmem_piBall (-6)
    rwa [show Real.pi * (2 : ℝ) ^ (-6 : ℤ) = Real.pi / 64 by norm_num; ring] at this
  exact Bmem48_of_b96Sub h consts_extract.2.2.2.2.2.1

theorem Bmem48_invSqrt2 : Bmem48 B48.invSqrt2 (Real.sqrt 2)⁻¹ :=
  Bmem48_of_b96Sub (Bmem_inv Bmem_sqrt2Ball) consts_extract.2.2.2.2.2.2.1

theorem Bmem48_sqrtPi : Bmem48 B48.sqrtPi (Real.sqrt Real.pi) :=
  Bmem48_of_b96Sub Bmem_sqrtPiBall consts_extract.2.2.2.2.2.2.2.1

theorem Bmem48_invSqrtPi : Bmem48 B48.invSqrtPi (1 / Real.sqrt Real.pi) := by
  have h : Bmem B.invSqrtPiBall (1 / Real.sqrt Real.pi) := by
    rw [one_div]; exact Bmem_invSqrtPiBall
  exact Bmem48_of_b96Sub h consts_extract.2.2.2.2.2.2.2.2.1

theorem Bmem48_twoDivSqrtPi : Bmem48 B48.twoDivSqrtPi (2 / Real.sqrt Real.pi) := by
  have h : Bmem (B.scalePow2 B.invSqrtPiBall 1) (2 / Real.sqrt Real.pi) := by
    have := Bmem_scalePow2 Bmem_invSqrtPiBall 1
    rwa [show (Real.sqrt Real.pi)⁻¹ * (2 : ℝ) ^ (1 : ℤ) = 2 / Real.sqrt Real.pi by
      norm_num; rw [div_eq_mul_inv]; ring] at this
  exact Bmem48_of_b96Sub h consts_extract.2.2.2.2.2.2.2.2.2.1

theorem Bmem48_invSqrt2Pi : Bmem48 B48.invSqrt2Pi (1 / Real.sqrt (2 * Real.pi)) := by
  have h : Bmem (B.div B.invSqrtPiBall B.sqrt2Ball) (1 / Real.sqrt (2 * Real.pi)) := by
    have := Bmem_div Bmem_invSqrtPiBall Bmem_sqrt2Ball
    have e : (Real.sqrt Real.pi)⁻¹ / Real.sqrt 2 = 1 / Real.sqrt (2 * Real.pi) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv, one_div, mul_inv]; ring
    rwa [e] at this
  exact Bmem48_of_b96Sub h consts_extract.2.2.2.2.2.2.2.2.2.2.1

theorem Bmem48_sqrt3Div5 : Bmem48 B48.sqrt3Div5 (Real.sqrt (3 / 5)) := by
  have h : Bmem (B.sqrt (B.ofRat 3 5)) (Real.sqrt (3 / 5)) := by
    simpa using Bmem_sqrt (Bmem_ofRat 3 5)
  exact Bmem48_of_b96Sub h consts_extract.2.2.2.2.2.2.2.2.2.2.2.1

theorem Bmem48_inv3 : Bmem48 B48.inv3 (1 / 3) :=
  Bmem48_of_b96Sub (by simpa using Bmem_ofRat 1 3) consts_extract.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Bmem48_inv5 : Bmem48 B48.inv5 (1 / 5) :=
  Bmem48_of_b96Sub (by simpa using Bmem_ofRat 1 5) consts_extract.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Bmem48_inv6 : Bmem48 B48.inv6 (1 / 6) :=
  Bmem48_of_b96Sub (by simpa using Bmem_ofRat 1 6) consts_extract.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Bmem48_inv7 : Bmem48 B48.inv7 (1 / 7) :=
  Bmem48_of_b96Sub (by simpa using Bmem_ofRat 1 7) consts_extract.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Bmem48_inv9 : Bmem48 B48.inv9 (1 / 9) :=
  Bmem48_of_b96Sub (by simpa using Bmem_ofRat 1 9) consts_extract.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Bmem48_inv18 : Bmem48 B48.inv18 (1 / 18) :=
  Bmem48_of_b96Sub (by simpa using Bmem_ofRat 1 18) consts_extract.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Bmem48_inv24 : Bmem48 B48.inv24 (1 / 24) :=
  Bmem48_of_b96Sub (by simpa using Bmem_ofRat 1 24) consts_extract.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Bmem48_inv120 : Bmem48 B48.inv120 (1 / 120) :=
  Bmem48_of_b96Sub (by simpa using Bmem_ofRat 1 120) consts_extract.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Bmem48_inv720 : Bmem48 B48.inv720 (1 / 720) :=
  Bmem48_of_b96Sub (by simpa using Bmem_ofRat 1 720) consts_extract.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Bmem48_inv2800 : Bmem48 B48.inv2800 (1 / 2800) :=
  Bmem48_of_b96Sub (by simpa using Bmem_ofRat 1 2800) consts_extract.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Bmem48_inv5040 : Bmem48 B48.inv5040 (1 / 5040) :=
  Bmem48_of_b96Sub (by simpa using Bmem_ofRat 1 5040) consts_extract.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Bmem48_inv40320 : Bmem48 B48.inv40320 (1 / 40320) :=
  Bmem48_of_b96Sub (by simpa using Bmem_ofRat 1 40320) consts_extract.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private lemma exp16TabLoop_at {n j : ℕ} (h : checkExp16TabLoop n = true) (hj : j < n) :
    b96Sub (B.exp (B.mul (B.ofInt (Int.ofNat j)) (B.scalePow2 B.ln2Ball (-4))))
      (B48.exp16Tab j).toB96 = true := by
  induction n with
  | zero => omega
  | succ m ih =>
    unfold checkExp16TabLoop at h; simp only [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact ih h.2 hlt
    · exact h.1

theorem Bmem48_exp16Tab {j : ℕ} (hj : j < 16) :
    Bmem48 (B48.exp16Tab j) (Real.exp ((j : ℝ) * (Real.log 2 / 16))) := by
  have href : Bmem (B.exp (B.mul (B.ofInt (Int.ofNat j)) (B.scalePow2 B.ln2Ball (-4))))
      (Real.exp ((j : ℝ) * (Real.log 2 / 16))) := by
    apply Bmem_exp
    have h1 : Bmem (B.ofInt (Int.ofNat j)) (j : ℝ) := by simpa using Bmem_ofInt (Int.ofNat j)
    have h2 : Bmem (B.scalePow2 B.ln2Ball (-4)) (Real.log 2 / 16) := by
      have := Bmem_scalePow2 Bmem_ln2Ball (-4)
      rwa [show Real.log 2 * (2 : ℝ) ^ (-4 : ℤ) = Real.log 2 / 16 by norm_num; ring] at this
    exact Bmem_mul h1 h2
  exact Bmem48_of_b96Sub href (exp16TabLoop_at checkExp16Tab_ok hj)

private lemma sinCosTabLoop_at {n j : ℕ} (h : checkSinCosTabLoop n = true) (hj : j < n) :
    let arg := B.mul (B.ofInt (Int.ofNat j)) (B.scalePow2 B.piBall (-6))
    b96Sub (sinFast arg) (B48.sinTab j).toB96 = true ∧
    b96Sub (cosFast arg) (B48.cosTab j).toB96 = true := by
  induction n with
  | zero => omega
  | succ m ih =>
    unfold checkSinCosTabLoop at h; simp only [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact ih h.2 hlt
    · exact h.1

theorem Bmem48_sinTab {j : ℕ} (hj : j ≤ 32) :
    Bmem48 (B48.sinTab j) (Real.sin ((j : ℝ) * (Real.pi / 64))) := by
  have harg : Bmem (B.mul (B.ofInt (Int.ofNat j)) (B.scalePow2 B.piBall (-6)))
      ((j : ℝ) * (Real.pi / 64)) := by
    have h1 : Bmem (B.ofInt (Int.ofNat j)) (j : ℝ) := by simpa using Bmem_ofInt (Int.ofNat j)
    have h2 : Bmem (B.scalePow2 B.piBall (-6)) (Real.pi / 64) := by
      have := Bmem_scalePow2 Bmem_piBall (-6)
      rwa [show Real.pi * (2 : ℝ) ^ (-6 : ℤ) = Real.pi / 64 by norm_num; ring] at this
    exact Bmem_mul h1 h2
  exact Bmem48_of_b96Sub (Bmem_sinFast harg) (sinCosTabLoop_at checkSinCosTab_ok (by omega)).1

theorem Bmem48_cosTab {j : ℕ} (hj : j ≤ 32) :
    Bmem48 (B48.cosTab j) (Real.cos ((j : ℝ) * (Real.pi / 64))) := by
  have harg : Bmem (B.mul (B.ofInt (Int.ofNat j)) (B.scalePow2 B.piBall (-6)))
      ((j : ℝ) * (Real.pi / 64)) := by
    have h1 : Bmem (B.ofInt (Int.ofNat j)) (j : ℝ) := by simpa using Bmem_ofInt (Int.ofNat j)
    have h2 : Bmem (B.scalePow2 B.piBall (-6)) (Real.pi / 64) := by
      have := Bmem_scalePow2 Bmem_piBall (-6)
      rwa [show Real.pi * (2 : ℝ) ^ (-6 : ℤ) = Real.pi / 64 by norm_num; ring] at this
    exact Bmem_mul h1 h2
  exact Bmem48_of_b96Sub (Bmem_cosFast harg) (sinCosTabLoop_at checkSinCosTab_ok (by omega)).2

private lemma erfTabLoop_at {n j : ℕ} (h : checkErfTabLoop n = true) (hj : j < n) :
    let p := B.ofRat (Int.ofNat j) 16
    b96Sub (B.sub B.one (erfcNonnegPtFast p)) (B48.erfTab j).toB96 = true ∧
    b96Sub (B.mul (B.scalePow2 B.invSqrtPiBall 1) (B.exp (B.neg (B.sq p))))
      (B48.dErfTab j).toB96 = true := by
  induction n with
  | zero => omega
  | succ m ih =>
    unfold checkErfTabLoop at h; simp only [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact ih h.2 hlt
    · exact h.1

theorem Bmem48_erfTab {j : ℕ} (hj : j ≤ 64) :
    Bmem48 (B48.erfTab j) (erfReal ((j : ℝ) / 16)) := by
  have hp : Bmem (B.ofRat (Int.ofNat j) 16) ((j : ℝ) / 16) := by simpa using Bmem_ofRat (Int.ofNat j) 16
  have herfc : Bmem (erfcNonnegPtFast (B.ofRat (Int.ofNat j) 16)) (erfcReal ((j : ℝ) / 16)) := by
    rw [erfcNonnegPtFast_eq]; exact Bmem_erfcNonnegPt hp
  have href : Bmem (B.sub B.one (erfcNonnegPtFast (B.ofRat (Int.ofNat j) 16))) (erfReal ((j : ℝ) / 16)) := by
    rw [erfReal_eq_one_sub_erfcReal]; exact Bmem_sub Bmem_one herfc
  exact Bmem48_of_b96Sub href (erfTabLoop_at checkErfTab_ok (by omega)).1

theorem Bmem48_dErfTab {j : ℕ} (hj : j ≤ 64) :
    Bmem48 (B48.dErfTab j) ((2 / Real.sqrt Real.pi) * Real.exp (-(((j : ℝ) / 16) ^ 2))) := by
  have hp : Bmem (B.ofRat (Int.ofNat j) 16) ((j : ℝ) / 16) := by simpa using Bmem_ofRat (Int.ofNat j) 16
  have h2spi : Bmem (B.scalePow2 B.invSqrtPiBall 1) (2 / Real.sqrt Real.pi) := by
    have := Bmem_scalePow2 Bmem_invSqrtPiBall 1
    rwa [show (Real.sqrt Real.pi)⁻¹ * (2 : ℝ) ^ (1 : ℤ) = 2 / Real.sqrt Real.pi by
      norm_num; rw [div_eq_mul_inv]; ring] at this
  have href := Bmem_mul h2spi (Bmem_exp (Bmem_neg (Bmem_sq hp)))
  exact Bmem48_of_b96Sub href (erfTabLoop_at checkErfTab_ok (by omega)).2

/-! ## 7. Soundness of `B48.exp`, `B48.expNegHi`, `B48.sinCos01` -/

private lemma Bin48_pad {p : B48} {y x : ℝ} {pad : ℕ} {ok' : Bool}
    (hp : Bin48 p y) (hdiff : |x - y| ≤ (pad : ℝ) / 2 ^ 48) :
    Bin48 ⟨p.M, Nat.add p.R pad, ok'⟩ x := by
  unfold Bin48 B48.mid B48.rad at hp ⊢
  simp only [Nat.add_eq]; rw [Nat.cast_add, add_div]
  have htri := abs_add_le (x - y) (y - ((p.M : ℝ) - 2 ^ 96) / 2 ^ 48)
  have e : (x - y) + (y - ((p.M : ℝ) - 2 ^ 96) / 2 ^ 48) = x - ((p.M : ℝ) - 2 ^ 96) / 2 ^ 48 := by ring
  rw [e] at htri; linarith

private lemma Bmem48_thres0025 : Bmem48 B48.thres0025 ((Nat.div B48.cS 40 : ℕ) / 2 ^ 48) :=
  Bmem48_exact_pt rfl (by
    show ((Nat.add B48.cO (Nat.div B48.cS 40) : ℕ) : ℝ) - 2 ^ 96 = _
    simp only [Nat.add_eq]; rw [Nat.cast_add, cO48_cast]; ring)

private lemma Bmem48_negThres0025 : Bmem48 B48.negThres0025 (-((Nat.div B48.cS 40 : ℕ) / 2 ^ 48)) :=
  Bmem48_exact_pt rfl (by
    have hle : Nat.div B48.cS 40 ≤ B48.cO := by decide +kernel
    show ((Nat.sub B48.cO (Nat.div B48.cS 40) : ℕ) : ℝ) - 2 ^ 96 = _
    simp only [Nat.sub_eq]; rw [Nat.cast_sub hle, cO48_cast]; ring)

private lemma thres0025_le : ((Nat.div B48.cS 40 : ℕ) : ℝ) / 2 ^ 48 ≤ 1 / 40 := by
  have h : Nat.div B48.cS 40 = 7036874417766 := by decide +kernel
  rw [h]; norm_num

private lemma Bmem48_pos05 : Bmem48 B48.pos05 (1 / 2) :=
  Bmem48_exact_pt rfl (by
    have hM : B48.pos05.M = B48.cO + 140737488355328 := by decide +kernel
    rw [hM, Nat.cast_add, cO48_cast]; norm_num)

private lemma Bmem48_neg05 : Bmem48 B48.neg05 (-(1 / 2)) :=
  Bmem48_exact_pt rfl (by
    have hM : B48.neg05.M = B48.cO - 140737488355328 := by decide +kernel
    have hle : 140737488355328 ≤ B48.cO := by decide +kernel
    rw [hM, Nat.cast_sub hle, cO48_cast]; norm_num)

private lemma Bmem48_thres1_32 : Bmem48 B48.thres1_32 (1 / 32) :=
  Bmem48_exact_pt rfl (by
    have hM : B48.thres1_32.M = B48.cO + 8796093022208 := by decide +kernel
    rw [hM, Nat.cast_add, cO48_cast]; norm_num)

private lemma Bmem48_negThres1_32 : Bmem48 B48.negThres1_32 (-(1 / 32)) :=
  Bmem48_exact_pt rfl (by
    have hM : B48.negThres1_32.M = B48.cO - 8796093022208 := by decide +kernel
    have hle : 8796093022208 ≤ B48.cO := by decide +kernel
    rw [hM, Nat.cast_sub hle, cO48_cast]; norm_num)

private lemma Bmem48_neg36 : Bmem48 B48.neg36 (-36) :=
  Bmem48_exact_pt rfl (by
    have hle : 36 * B48.cS ≤ B48.cO := by decide +kernel
    show ((Nat.sub B48.cO (Nat.mul 36 B48.cS) : ℕ) : ℝ) - 2 ^ 96 = (-36) * 2 ^ 48
    simp only [Nat.sub_eq, Nat.mul_eq]; rw [Nat.cast_sub hle, Nat.cast_mul, cO48_cast, cS48_cast]; norm_num)

theorem Bmem48_expSmall6 {hB : B48} {h : ℝ} (hh : Bmem48 hB h) :
    Bmem48 (B48.expSmall6 hB) (Real.exp h) := by
  intro hok; unfold B48.expSmall6 at hok ⊢
  simp only [Bool.and_eq_true] at hok
  have hlo : -(1 / 40 : ℝ) ≤ h := by
    have := B48.le_sound hok.1.1 Bmem48_negThres0025 hh; linarith [thres0025_le]
  have hhi : h ≤ 1 / 40 := by
    have := B48.le_sound hok.1.2 hh Bmem48_thres0025; linarith [thres0025_le]
  have habs : |h| ≤ 1 / 40 := abs_le.mpr ⟨hlo, hhi⟩
  set poly : ℝ := 1 + h * (1 + h * (1 / 2 + h * (1 / 6 + h * (1 / 24 + h * (1 / 120 + h * (1 / 720))))))
  have hpolyB : Bmem48 (B48.add B48.one (B48.mul hB (B48.add B48.one (B48.mul hB (B48.add B48.half
      (B48.mul hB (B48.add B48.inv6 (B48.mul hB (B48.add B48.inv24
        (B48.mul hB (B48.add B48.inv120 (B48.mul hB B48.inv720)))))))))))) poly :=
    Bmem48_add Bmem48_one (Bmem48_mul hh (Bmem48_add Bmem48_one (Bmem48_mul hh (Bmem48_add Bmem48_half
      (Bmem48_mul hh (Bmem48_add Bmem48_inv6 (Bmem48_mul hh (Bmem48_add Bmem48_inv24
        (Bmem48_mul hh (Bmem48_add Bmem48_inv120 (Bmem48_mul hh Bmem48_inv720)))))))))))
  have hbd := Real.exp_bound (by linarith : |h| ≤ 1) (n := 7) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 7, h ^ m / (m.factorial : ℝ)) = poly := by
    simp [Finset.sum_range_succ, Nat.factorial, poly]; ring
  rw [hsum] at hbd
  have hpow : |h| ^ 7 ≤ (1 / 40 : ℝ) ^ 7 := pow_le_pow_left₀ (abs_nonneg h) habs 7
  have hrem : |Real.exp h - poly| ≤ ((1 : ℕ) : ℝ) / 2 ^ 48 := by
    have hnum : (1 / 40 : ℝ) ^ 7 * (((7 : ℕ).succ : ℝ) / ((7 : ℕ).factorial * 7)) ≤ ((1 : ℕ) : ℝ) / 2 ^ 48 := by
      norm_num [Nat.factorial]
    have hmul : |h| ^ 7 * (((7 : ℕ).succ : ℝ) / ((7 : ℕ).factorial * 7)) ≤
        (1 / 40 : ℝ) ^ 7 * (((7 : ℕ).succ : ℝ) / ((7 : ℕ).factorial * 7)) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    linarith
  exact Bin48_pad (hpolyB hok.2) hrem

theorem Bmem48_expSmall12 {hB : B48} {h : ℝ} (hh : Bmem48 hB h) :
    Bmem48 (B48.expSmall12 hB) (Real.exp h) := by
  intro hok; unfold B48.expSmall12 at hok ⊢
  simp only [Bool.and_eq_true] at hok
  have hlo : -(1 / 2 : ℝ) ≤ h := B48.le_sound hok.1.1 Bmem48_neg05 hh
  have hhi : h ≤ 1 / 2 := B48.le_sound hok.1.2 hh Bmem48_pos05
  have habs : |h| ≤ 1 / 2 := abs_le.mpr ⟨hlo, hhi⟩
  set poly : ℝ := 1 + h * (1 + h * (1 / 2 + h * (1 / 6 + h * (1 / 24 + h * (1 / 120 +
    h * (1 / 720 + h * (1 / 5040 + h * (1 / 40320 + h * (1 / 362880 +
      h * (1 / 3628800 + h * (1 / 39916800 + h * (1 / 479001600))))))))))))
  have hc8 : Bmem48 (B48.ofRat 1 40320) (1 / 40320) := by simpa using Bmem48_ofRat 1 40320
  have hc9 : Bmem48 (B48.ofRat 1 362880) (1 / 362880) := by simpa using Bmem48_ofRat 1 362880
  have hc10 : Bmem48 (B48.ofRat 1 3628800) (1 / 3628800) := by simpa using Bmem48_ofRat 1 3628800
  have hc11 : Bmem48 (B48.ofRat 1 39916800) (1 / 39916800) := by simpa using Bmem48_ofRat 1 39916800
  have hc12 : Bmem48 (B48.ofRat 1 479001600) (1 / 479001600) := by simpa using Bmem48_ofRat 1 479001600
  have hpolyB : Bmem48 _ poly := Bmem48_add Bmem48_one (Bmem48_mul hh (Bmem48_add Bmem48_one (Bmem48_mul hh
    (Bmem48_add Bmem48_half (Bmem48_mul hh (Bmem48_add Bmem48_inv6 (Bmem48_mul hh
      (Bmem48_add Bmem48_inv24 (Bmem48_mul hh (Bmem48_add Bmem48_inv120 (Bmem48_mul hh
        (Bmem48_add Bmem48_inv720 (Bmem48_mul hh (Bmem48_add Bmem48_inv5040 (Bmem48_mul hh
          (Bmem48_add hc8 (Bmem48_mul hh (Bmem48_add hc9 (Bmem48_mul hh
            (Bmem48_add hc10 (Bmem48_mul hh (Bmem48_add hc11 (Bmem48_mul hh hc12)))))))))))))))))))))))
  have hbd := Real.exp_bound (by linarith : |h| ≤ 1) (n := 13) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 13, h ^ m / (m.factorial : ℝ)) = poly := by
    simp [Finset.sum_range_succ, Nat.factorial, poly]; ring
  rw [hsum] at hbd
  have hpow : |h| ^ 13 ≤ (1 / 2 : ℝ) ^ 13 := pow_le_pow_left₀ (abs_nonneg h) habs 13
  have hrem : |Real.exp h - poly| ≤ ((16 : ℕ) : ℝ) / 2 ^ 48 := by
    have hnum : (1 / 2 : ℝ) ^ 13 * (((13 : ℕ).succ : ℝ) / ((13 : ℕ).factorial * 13)) ≤ ((16 : ℕ) : ℝ) / 2 ^ 48 := by
      norm_num [Nat.factorial]
    have hmul : |h| ^ 13 * (((13 : ℕ).succ : ℝ) / ((13 : ℕ).factorial * 13)) ≤
        (1 / 2 : ℝ) ^ 13 * (((13 : ℕ).succ : ℝ) / ((13 : ℕ).factorial * 13)) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    linarith
  exact Bin48_pad (hpolyB hok.2) hrem

theorem Bmem48_expPt {a : B48} {x : ℝ} (ha : Bmem48 a x) : Bmem48 (B48.expPt a) (Real.exp x) := by
  intro hok; unfold B48.expPt at hok ⊢
  cases haok : a.ok with
  | false => simp [haok] at hok
  | true =>
    simp only [haok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    by_cases hneg36 : B48.le a B48.neg36 = true
    · simp only [hneg36, ↓reduceIte] at hok ⊢
      have hxle : x ≤ -36 := B48.le_sound hneg36 ha Bmem48_neg36
      have hexp_le : Real.exp x ≤ ((1 : ℕ) : ℝ) / 2 ^ 48 := by
        have h1 : Real.exp x ≤ Real.exp (-36) := Real.exp_le_exp.mpr hxle
        have h2 : (2 : ℝ) ^ 48 ≤ Real.exp 36 := by
          have he3 : (16 : ℝ) ≤ Real.exp 3 := by
            have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 6
            simp [Finset.sum_range_succ, Nat.factorial] at this; norm_num at this; linarith
          have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16) he3 12
          rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
        rw [Real.exp_neg] at h1
        have : (Real.exp 36)⁻¹ ≤ (2 ^ 48 : ℝ)⁻¹ := inv_anti₀ (by positivity) h2
        rw [Nat.cast_one, one_div]; linarith
      exact Bin48_fromNonnegBounds (by simp [Real.exp_nonneg]) hexp_le
    · simp only [hneg36, ↓reduceIte] at hok ⊢
      by_cases hpos36 : B48.le a B48.pos36 = true
      · simp only [hpos36, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        set k := B48.exp16HintK a
        set q := Int.ediv k 16
        set r := Int.toNat (Int.emod k 16)
        have hrem_nn : 0 ≤ Int.emod k 16 := Int.emod_nonneg k (by decide)
        have hrem_lt : Int.emod k 16 < 16 := Int.emod_lt_of_pos k (by decide)
        have hr_lt : r < 16 := by dsimp [r]; omega
        have hk_eq : (k : ℝ) = 16 * (q : ℝ) + (r : ℝ) := by
          have h1 : 16 * q + Int.emod k 16 = k := by
            dsimp [q]; change 16 * (k / 16) + k % 16 = k
            have := Int.emod_add_mul_ediv k 16; omega
          have h2 : (r : ℤ) = Int.emod k 16 := Int.toNat_of_nonneg hrem_nn
          have h3 : (k : ℤ) = 16 * q + (r : ℤ) := by omega
          exact_mod_cast h3
        set h : ℝ := x - (k : ℝ) * (Real.log 2 / 16)
        have hhB : Bmem48 (B48.sub a (B48.mul (B48.ofInt k) B48.ln2Div16)) h :=
          Bmem48_sub ha (Bmem48_mul (Bmem48_ofInt k) Bmem48_ln2Div16)
        have hehB : Bmem48 (if B48.le B48.negThres0025 (B48.sub a (B48.mul (B48.ofInt k) B48.ln2Div16)) &&
            B48.le (B48.sub a (B48.mul (B48.ofInt k) B48.ln2Div16)) B48.thres0025
            then B48.expSmall6 (B48.sub a (B48.mul (B48.ofInt k) B48.ln2Div16))
            else B48.expSmall12 (B48.sub a (B48.mul (B48.ofInt k) B48.ln2Div16))) (Real.exp h) := by
          split_ifs
          · exact Bmem48_expSmall6 hhB
          · exact Bmem48_expSmall12 hhB
        have htab := Bmem48_exp16Tab hr_lt
        have hsc := Bmem48_scalePow2 (Bmem48_mul htab hehB) q
        have hexp_eq : Real.exp ((r : ℝ) * (Real.log 2 / 16)) * Real.exp h * (2 : ℝ) ^ q = Real.exp x := by
          have h2q : (2 : ℝ) ^ q = Real.exp ((q : ℝ) * Real.log 2) := by
            rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_intCast]
          rw [h2q, ← Real.exp_add, ← Real.exp_add]
          congr 1; dsimp [h]; rw [hk_eq]; ring
        rw [hexp_eq] at hsc
        exact hsc hok
      · simp [hpos36] at hok

theorem Bmem48_exp {a : B48} {x : ℝ} (ha : Bmem48 a x) : Bmem48 (B48.exp a) (Real.exp x) := by
  intro hok; unfold B48.exp at hok ⊢
  cases haok : a.ok with
  | false => simp [haok] at hok
  | true =>
    simp only [haok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    split_ifs at hok ⊢
    · exact Bmem48_expPt ha hok
    · have hx := (Bin48_iff_Icc a x).mp (ha haok)
      exact Bmem48_hull_between
        (Bmem48_expPt (Bmem48_lowerBall a))
        (Bmem48_expPt (Bmem48_upperBall a))
        (Real.exp_le_exp.mpr hx.1) (Real.exp_le_exp.mpr hx.2) hok

theorem Bmem48_expNegHi {q : B48} {x : ℝ} (hq : Bmem48 q x) :
    Bmem48 (B48.expNegHi q) (Real.exp (-x)) := by
  intro hok; unfold B48.expNegHi at hok ⊢
  cases hnn : B48.nonneg q with
  | false => simp [hnn] at hok
  | true =>
    simp only [hnn, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    have hqok : q.ok = true := by unfold B48.nonneg at hnn; simp only [Bool.and_eq_true] at hnn; exact hnn.1
    have hx := (Bin48_iff_Icc q x).mp (hq hqok)
    set ub := B48.expPt (B48.neg (B48.lowerBall q))
    have hub_ok : ub.ok = true := by rw [B48_fromNonnegBounds_ok] at hok; exact hok
    have hub_mem : Bin48 ub (Real.exp (-q.lbOf)) :=
      Bmem48_expPt (Bmem48_neg (Bmem48_lowerBall q)) hub_ok
    have hle1 : Real.exp (-x) ≤ Real.exp (-q.lbOf) := Real.exp_le_exp.mpr (by linarith [hx.1])
    have hub_sc := (Bin48_iff_scaled ub (Real.exp (-q.lbOf))).mp hub_mem
    rw [abs_le] at hub_sc
    apply Bin48_fromNonnegBounds (by simp [Real.exp_nonneg])
    have hS : (0 : ℝ) < 2 ^ 48 := by positivity
    rw [le_div_iff₀ hS]; unfold B48.hiNat; simp only [Nat.add_eq, Nat.sub_eq]
    rcases le_total (ub.M + ub.R) B48.cO with h | h
    · have h' : (ub.M : ℝ) + (ub.R : ℝ) ≤ 2 ^ 96 := by rw [← cO48_cast]; exact_mod_cast h
      have : Real.exp (-q.lbOf) * 2 ^ 48 ≤ 0 := by linarith
      have : 0 < Real.exp (-q.lbOf) * 2 ^ 48 := by positivity
      linarith
    · rw [Nat.cast_sub h, Nat.cast_add, cO48_cast]; nlinarith

/-- One-line helper: `f 0 = 0` and `f' ≥ 0` on `[0, t]` implies `0 ≤ f t`. -/
private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h0 : f 0 = 0)
    (hd : ∀ s ∈ Icc 0 t, HasDerivAt f (f' s) s)
    (hnn : ∀ s ∈ Icc 0 t, 0 ≤ f' s) : 0 ≤ f t := by
  have hm : MonotoneOn f (Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [(hd s (interior_subset hs)).deriv]; exact hnn s (interior_subset hs))
  have := hm ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht; linarith

private lemma sin_taylor5_upper {t : ℝ} (ht : 0 ≤ t) :
    Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
  have h2 : ∀ u : ℝ, 0 ≤ u → 1 - u ^ 2 / 2 ≤ Real.cos u := fun u hu => by
    have := nonneg_of_deriv_nonneg (f := fun s => Real.cos s - (1 - s ^ 2 / 2))
      (f' := fun s => s - Real.sin s) hu (by simp)
      (fun s _ => ((Real.hasDerivAt_cos s).sub ((hasDerivAt_const s 1).sub ((hasDerivAt_pow 2 s).div_const 2))).congr_deriv (by ring))
      (fun s hs => by linarith [Real.sin_le hs.1])
    linarith
  have h3 : ∀ u : ℝ, 0 ≤ u → u - u ^ 3 / 6 ≤ Real.sin u := fun u hu => by
    have := nonneg_of_deriv_nonneg (f := fun s => Real.sin s - (s - s ^ 3 / 6))
      (f' := fun s => Real.cos s - (1 - s ^ 2 / 2)) hu (by simp)
      (fun s _ => ((Real.hasDerivAt_sin s).sub ((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6))).congr_deriv (by ring))
      (fun s hs => by linarith [h2 s hs.1])
    linarith
  have h4 : ∀ u : ℝ, 0 ≤ u → Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := fun u hu => by
    have := nonneg_of_deriv_nonneg (f := fun s => 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s)
      (f' := fun s => Real.sin s - (s - s ^ 3 / 6)) hu (by simp)
      (fun s _ => ((((hasDerivAt_const s 1).sub ((hasDerivAt_pow 2 s).div_const 2)).add
        ((hasDerivAt_pow 4 s).div_const 24)).sub (Real.hasDerivAt_cos s)).congr_deriv (by ring))
      (fun s hs => by linarith [h3 s hs.1])
    linarith
  have := nonneg_of_deriv_nonneg (f := fun s => s - s ^ 3 / 6 + s ^ 5 / 120 - Real.sin s)
    (f' := fun s => 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s) ht (by simp)
    (fun s _ => ((((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
      ((hasDerivAt_pow 5 s).div_const 120)).sub (Real.hasDerivAt_sin s)).congr_deriv (by ring))
    (fun s hs => by linarith [h4 s hs.1])
  linarith

private lemma cos_taylor6_lower {t : ℝ} (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t := by
  have := nonneg_of_deriv_nonneg (f := fun s => Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720))
    (f' := fun s => s - s ^ 3 / 6 + s ^ 5 / 120 - Real.sin s) ht (by simp)
    (fun s _ => ((Real.hasDerivAt_cos s).sub ((((hasDerivAt_const s 1).sub
      ((hasDerivAt_pow 2 s).div_const 2)).add ((hasDerivAt_pow 4 s).div_const 24)).sub
        ((hasDerivAt_pow 6 s).div_const 720))).congr_deriv (by ring))
    (fun s hs => by linarith [sin_taylor5_upper hs.1])
  linarith

private lemma sin_taylor5_bound (h : ℝ) :
    |Real.sin h - (h - h ^ 3 / 6 + h ^ 5 / 120)| ≤ |h| ^ 7 / 5040 := by
  wlog hh : 0 ≤ h generalizing h
  · have := this (-h) (by linarith)
    rw [Real.sin_neg, abs_neg] at this
    have e : -Real.sin h - (-h - (-h) ^ 3 / 6 + (-h) ^ 5 / 120) =
        -(Real.sin h - (h - h ^ 3 / 6 + h ^ 5 / 120)) := by ring
    rw [e, abs_neg] at this; exact this
  rw [abs_of_nonneg hh]
  have h7 : h - h ^ 3 / 6 + h ^ 5 / 120 - h ^ 7 / 5040 ≤ Real.sin h := by
    have := nonneg_of_deriv_nonneg (f := fun s => Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040))
      (f' := fun s => Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)) hh (by simp)
      (fun s _ => ((Real.hasDerivAt_sin s).sub ((((hasDerivAt_id s).sub
        ((hasDerivAt_pow 3 s).div_const 6)).add ((hasDerivAt_pow 5 s).div_const 120)).sub
          ((hasDerivAt_pow 7 s).div_const 5040))).congr_deriv (by ring))
      (fun s hs => by linarith [cos_taylor6_lower hs.1])
    linarith
  rw [abs_le]; constructor <;> linarith [sin_taylor5_upper hh, h7, pow_nonneg hh 7]

private lemma cos_taylor6_bound (h : ℝ) :
    |Real.cos h - (1 - h ^ 2 / 2 + h ^ 4 / 24 - h ^ 6 / 720)| ≤ |h| ^ 8 / 40320 := by
  wlog hh : 0 ≤ h generalizing h
  · have := this (-h) (by linarith)
    rw [Real.cos_neg, abs_neg] at this
    simpa [show (-h) ^ 2 = h ^ 2 by ring, show (-h) ^ 4 = h ^ 4 by ring,
           show (-h) ^ 6 = h ^ 6 by ring] using this
  rw [abs_of_nonneg hh]
  have h8 : Real.cos h ≤ 1 - h ^ 2 / 2 + h ^ 4 / 24 - h ^ 6 / 720 + h ^ 8 / 40320 := by
    have := nonneg_of_deriv_nonneg (f := fun s => 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320 - Real.cos s)
      (f' := fun s => Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040)) hh (by simp)
      (fun s _ => ((((((hasDerivAt_const s 1).sub ((hasDerivAt_pow 2 s).div_const 2)).add
        ((hasDerivAt_pow 4 s).div_const 24)).sub ((hasDerivAt_pow 6 s).div_const 720)).add
          ((hasDerivAt_pow 8 s).div_const 40320)).sub (Real.hasDerivAt_cos s)).congr_deriv (by ring))
      (fun s hs => by
        have := (abs_le.mp (sin_taylor5_bound s)).1
        rw [abs_of_nonneg hs.1] at this; linarith)
    linarith
  rw [abs_le]; constructor <;> linarith [cos_taylor6_lower hh, h8, pow_nonneg hh 8]

private lemma Bmem48_sinCosSmall {hB : B48} {h : ℝ} (hhB : Bmem48 hB h) :
    let h2 := B48.sq hB
    let sh0 := B48.mul hB (B48.add B48.one (B48.mul h2 (B48.add (B48.neg B48.inv6) (B48.mul h2 B48.inv120))))
    let ch0 := B48.add B48.one (B48.mul h2 (B48.add (B48.neg B48.half) (B48.mul h2 (B48.add B48.inv24 (B48.mul h2 (B48.neg B48.inv720))))))
    let pair := if B48.le B48.negThres0025 hB && B48.le hB B48.thres0025 then
      (⟨sh0.M, Nat.add sh0.R 1, sh0.ok⟩, ⟨ch0.M, Nat.add ch0.R 1, ch0.ok⟩)
    else
      let okH := B48.le B48.neg05 hB && B48.le hB B48.pos05
      let ah := hB.absMax
      let ah2 := B48.sq ah
      let ah4 := B48.sq ah2
      let ah7 := B48.mul (B48.mul ah4 ah2) ah
      let ah8 := B48.sq ah4
      let rS := B48.mul ah7 B48.inv5040
      let rC := B48.mul ah8 B48.inv40320
      let padS := Nat.add (Nat.sub rS.M B48.cO) (Nat.add rS.R 1)
      let padC := Nat.add (Nat.sub rC.M B48.cO) (Nat.add rC.R 1)
      (⟨sh0.M, Nat.add sh0.R padS, okH && (sh0.ok && rS.ok)⟩,
       ⟨ch0.M, Nat.add ch0.R padC, okH && (ch0.ok && rC.ok)⟩)
    Bmem48 pair.1 (Real.sin h) ∧ Bmem48 pair.2 (Real.cos h) := by
  dsimp only
  set shPoly : ℝ := h * (1 + h ^ 2 * (-(1 / 6) + h ^ 2 * (1 / 120)))
  set chPoly : ℝ := 1 + h ^ 2 * (-(1 / 2) + h ^ 2 * (1 / 24 + h ^ 2 * (-(1 / 720))))
  have hshPoly : shPoly = h - h ^ 3 / 6 + h ^ 5 / 120 := by dsimp [shPoly]; ring
  have hchPoly : chPoly = 1 - h ^ 2 / 2 + h ^ 4 / 24 - h ^ 6 / 720 := by dsimp [chPoly]; ring
  have hsh0B : Bmem48 (B48.mul hB (B48.add B48.one (B48.mul (B48.sq hB)
      (B48.add (B48.neg B48.inv6) (B48.mul (B48.sq hB) B48.inv120))))) shPoly :=
    Bmem48_mul hhB (Bmem48_add Bmem48_one (Bmem48_mul (Bmem48_sq hhB)
      (Bmem48_add (Bmem48_neg Bmem48_inv6) (Bmem48_mul (Bmem48_sq hhB) Bmem48_inv120))))
  have hch0B : Bmem48 (B48.add B48.one (B48.mul (B48.sq hB) (B48.add (B48.neg B48.half)
      (B48.mul (B48.sq hB) (B48.add B48.inv24 (B48.mul (B48.sq hB) (B48.neg B48.inv720))))))) chPoly :=
    Bmem48_add Bmem48_one (Bmem48_mul (Bmem48_sq hhB) (Bmem48_add (Bmem48_neg Bmem48_half)
      (Bmem48_mul (Bmem48_sq hhB) (Bmem48_add Bmem48_inv24 (Bmem48_mul (Bmem48_sq hhB) (Bmem48_neg Bmem48_inv720))))))
  split_ifs with hsm
  · simp only [Bool.and_eq_true] at hsm
    have hlo : -(1 / 40 : ℝ) ≤ h := by
      have := B48.le_sound hsm.1 Bmem48_negThres0025 hhB; linarith [thres0025_le]
    have hhi : h ≤ 1 / 40 := by
      have := B48.le_sound hsm.2 hhB Bmem48_thres0025; linarith [thres0025_le]
    have habs : |h| ≤ 1 / 40 := abs_le.mpr ⟨hlo, hhi⟩
    constructor
    · intro hok
      have hs := sin_taylor5_bound h; rw [← hshPoly] at hs
      have hpow : |h| ^ 7 / 5040 ≤ ((1 : ℕ) : ℝ) / 2 ^ 48 := by
        have := pow_le_pow_left₀ (abs_nonneg h) habs 7; norm_num at this ⊢; linarith
      exact Bin48_pad (hsh0B hok) (le_trans hs hpow)
    · intro hok
      have hc := cos_taylor6_bound h; rw [← hchPoly] at hc
      have hpow : |h| ^ 8 / 40320 ≤ ((1 : ℕ) : ℝ) / 2 ^ 48 := by
        have := pow_le_pow_left₀ (abs_nonneg h) habs 8; norm_num at this ⊢; linarith
      exact Bin48_pad (hch0B hok) (le_trans hc hpow)
  · constructor
    · intro hok; simp only [Bool.and_eq_true] at hok
      have hB_ok : hB.ok = true := by
        have := hok.1.1; unfold B48.le at this; simp only [Bool.and_eq_true] at this; exact this.1.2
      have habs_ge := (B48.absMax_ge (hhB hB_ok)).1
      set ah := hB.absMax
      set rS := B48.mul (B48.mul (B48.mul (B48.sq (B48.sq ah)) (B48.sq ah)) ah) B48.inv5040
      have hrS_mem : Bmem48 rS (((ah.mid ^ 2) ^ 2 * ah.mid ^ 2 * ah.mid) * (1 / 5040)) :=
        Bmem48_mul (Bmem48_mul (Bmem48_mul (Bmem48_sq (Bmem48_sq (Bmem48_absMax hB)))
          (Bmem48_sq (Bmem48_absMax hB))) (Bmem48_absMax hB)) Bmem48_inv5040
      have hrS_sc := (Bin48_iff_scaled rS _).mp (hrS_mem hok.2.2)
      rw [abs_le] at hrS_sc
      have hpow : |h| ^ 7 / 5040 ≤ ((ah.mid ^ 2) ^ 2 * ah.mid ^ 2 * ah.mid) * (1 / 5040) := by
        have := pow_le_pow_left₀ (abs_nonneg h) habs_ge 7
        have e : (ah.mid ^ 2) ^ 2 * ah.mid ^ 2 * ah.mid = ah.mid ^ 7 := by ring
        rw [e]; linarith
      have hpad_ge : |h| ^ 7 / 5040 ≤ ((Nat.add (Nat.sub rS.M B48.cO) (Nat.add rS.R 1) : ℕ) : ℝ) / 2 ^ 48 := by
        have hS : (0 : ℝ) < 2 ^ 48 := by positivity
        rw [le_div_iff₀ hS]; simp only [Nat.add_eq, Nat.sub_eq]
        rw [Nat.cast_add, Nat.cast_add, natsub48_cast, cO48_cast]
        have hnn : (0 : ℝ) ≤ ((B48.cO - rS.M : ℕ) : ℝ) := Nat.cast_nonneg _
        push_cast; nlinarith
      have hs := sin_taylor5_bound h; rw [← hshPoly] at hs
      exact Bin48_pad (hsh0B hok.2.1) (le_trans hs hpad_ge)
    · intro hok; simp only [Bool.and_eq_true] at hok
      have hB_ok : hB.ok = true := by
        have := hok.1.1; unfold B48.le at this; simp only [Bool.and_eq_true] at this; exact this.1.2
      have habs_ge := (B48.absMax_ge (hhB hB_ok)).1
      set ah := hB.absMax
      set rC := B48.mul (B48.sq (B48.sq (B48.sq ah))) B48.inv40320
      have hrC_mem : Bmem48 rC ((((ah.mid ^ 2) ^ 2) ^ 2) * (1 / 40320)) :=
        Bmem48_mul (Bmem48_sq (Bmem48_sq (Bmem48_sq (Bmem48_absMax hB)))) Bmem48_inv40320
      have hrC_sc := (Bin48_iff_scaled rC _).mp (hrC_mem hok.2.2)
      rw [abs_le] at hrC_sc
      have hpow : |h| ^ 8 / 40320 ≤ (((ah.mid ^ 2) ^ 2) ^ 2) * (1 / 40320) := by
        have := pow_le_pow_left₀ (abs_nonneg h) habs_ge 8
        have e : ((ah.mid ^ 2) ^ 2) ^ 2 = ah.mid ^ 8 := by ring
        rw [e]; linarith
      have hpad_ge : |h| ^ 8 / 40320 ≤ ((Nat.add (Nat.sub rC.M B48.cO) (Nat.add rC.R 1) : ℕ) : ℝ) / 2 ^ 48 := by
        have hS : (0 : ℝ) < 2 ^ 48 := by positivity
        rw [le_div_iff₀ hS]; simp only [Nat.add_eq, Nat.sub_eq]
        rw [Nat.cast_add, Nat.cast_add, natsub48_cast, cO48_cast]
        have hnn : (0 : ℝ) ≤ ((B48.cO - rC.M : ℕ) : ℝ) := Nat.cast_nonneg _
        push_cast; nlinarith
      have hc := cos_taylor6_bound h; rw [← hchPoly] at hc
      exact Bin48_pad (hch0B hok.2.1) (le_trans hc hpad_ge)

theorem Bmem48_sinCos01 {a : B48} {x : ℝ} (ha : Bmem48 a x) :
    Bmem48 (B48.sinCos01 a).1 (Real.sin x) ∧ Bmem48 (B48.sinCos01 a).2 (Real.cos x) := by
  unfold B48.sinCos01
  cases haok : a.ok with
  | false => simp [haok, Bmem48]
  | true =>
    simp only [haok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    set j := B48.sinCosHintJ a
    have hj_le : j ≤ 32 := by
      dsimp [j, B48.sinCosHintJ, B48.natMin]; split_ifs with h
      · exact (Eq.mp Nat.blt_eq h).le
      · exact le_rfl
    set h : ℝ := x - (j : ℝ) * (Real.pi / 64)
    have hhB : Bmem48 (B48.sub a (B48.mul (B48.ofNat j) B48.piDiv64)) h :=
      Bmem48_sub ha (Bmem48_mul (Bmem48_ofNat j) Bmem48_piDiv64)
    have hsc_pair := Bmem48_sinCosSmall hhB
    have hx_eq : x = (j : ℝ) * (Real.pi / 64) + h := by dsimp [h]; ring
    constructor
    · rw [hx_eq, Real.sin_add]
      exact Bmem48_inter (Bmem48_add (Bmem48_mul (Bmem48_sinTab hj_le) hsc_pair.2)
        (Bmem48_mul (Bmem48_cosTab hj_le) hsc_pair.1))
        (Bmem48_unitSym (by rw [← Real.sin_add]; exact Real.neg_one_le_sin _)
          (by rw [← Real.sin_add]; exact Real.sin_le_one _))
    · rw [hx_eq, Real.cos_add]
      exact Bmem48_inter (Bmem48_sub (Bmem48_mul (Bmem48_cosTab hj_le) hsc_pair.2)
        (Bmem48_mul (Bmem48_sinTab hj_le) hsc_pair.1))
        (Bmem48_unitSym (by rw [← Real.cos_add]; exact Real.neg_one_le_cos _)
          (by rw [← Real.cos_add]; exact Real.cos_le_one _))

/-! ## 8. Soundness of `B48.erfc`, `B48.Phi`, and `B48.gaussPdf` -/

private lemma abs_hermiteW7_le_one (t : ℝ) :
    |((-128 * t ^ 7 + 1344 * t ^ 5 - 3360 * t ^ 3 + 1680 * t) / 5040) * Real.exp (-(t ^ 2))| ≤ 1 := by
  set s := t ^ 2
  have hs : 0 ≤ s := sq_nonneg t
  have hexp : 1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24 ≤ Real.exp s := by
    have := Real.sum_le_exp_of_nonneg hs 5
    simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
  have hts : |t| ≤ (1 + s) / 2 := by
    have : (|t| - 1) ^ 2 ≥ 0 := sq_nonneg _
    rw [sub_sq, sq_abs] at this; dsimp [s]; linarith
  have hpoly : |-128 * t ^ 7 + 1344 * t ^ 5 - 3360 * t ^ 3 + 1680 * t| ≤
      |t| * (128 * s ^ 3 + 1344 * s ^ 2 + 3360 * s + 1680) := by
    have e : -128 * t ^ 7 + 1344 * t ^ 5 - 3360 * t ^ 3 + 1680 * t =
        t * (-128 * s ^ 3 + 1344 * s ^ 2 - 3360 * s + 1680) := by dsimp [s]; ring
    rw [e, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg t)
    have h1 : |-128 * s ^ 3 + 1344 * s ^ 2 - 3360 * s + 1680| ≤
        |-128 * s ^ 3| + |1344 * s ^ 2| + |-(3360 * s)| + |1680| := by
      have t1 := abs_add_le (-128 * s ^ 3 + 1344 * s ^ 2 - 3360 * s) 1680
      have t2 := abs_add_le (-128 * s ^ 3 + 1344 * s ^ 2) (-(3360 * s))
      have t3 := abs_add_le (-128 * s ^ 3) (1344 * s ^ 2)
      have hsub : -128 * s ^ 3 + 1344 * s ^ 2 - 3360 * s = (-128 * s ^ 3 + 1344 * s ^ 2) + -(3360 * s) := by ring
      rw [hsub] at t1 ⊢; linarith
    have hp3 : 0 ≤ s ^ 3 := pow_nonneg hs 3
    have hp2 : 0 ≤ s ^ 2 := pow_nonneg hs 2
    rw [abs_of_nonpos (by linarith : -128 * s ^ 3 ≤ 0),
        abs_of_nonneg (by linarith : 0 ≤ 1344 * s ^ 2),
        abs_of_nonpos (by linarith : -(3360 * s) ≤ 0),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1680)] at h1
    linarith
  have hdom : |t| * (128 * s ^ 3 + 1344 * s ^ 2 + 3360 * s + 1680) ≤
      5040 * (1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24) := by
    have hmul : |t| * (128 * s ^ 3 + 1344 * s ^ 2 + 3360 * s + 1680) ≤
        ((1 + s) / 2) * (128 * s ^ 3 + 1344 * s ^ 2 + 3360 * s + 1680) :=
      mul_le_mul_of_nonneg_right hts (by positivity)
    have hdiff : 5040 * (1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24) -
        ((1 + s) / 2) * (128 * s ^ 3 + 1344 * s ^ 2 + 3360 * s + 1680) =
        4200 + 2520 * s + 168 * s ^ 2 + 104 * s ^ 3 + 146 * s ^ 4 := by ring
    have hpos : 0 ≤ 4200 + 2520 * s + 168 * s ^ 2 + 104 * s ^ 3 + 146 * s ^ 4 := by positivity
    linarith
  rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5040),
      abs_of_pos (Real.exp_pos _), Real.exp_neg]
  rw [show |-128 * t ^ 7 + 1344 * t ^ 5 - 3360 * t ^ 3 + 1680 * t| / 5040 * (Real.exp s)⁻¹ =
      |-128 * t ^ 7 + 1344 * t ^ 5 - 3360 * t ^ 3 + 1680 * t| / (5040 * Real.exp s) by ring]
  rw [div_le_one (by positivity)]
  nlinarith

private lemma erfReal_hermite7_bound (p0 h : ℝ) :
    let c0 : ℝ := 1
    let c1 : ℝ := -2 * p0
    let c2 : ℝ := -(p0 * c1 + c0)
    let c3 : ℝ := (1 / 3) * -(2 * p0 * c2 + 2 * c1)
    let c4 : ℝ := (1 / 4) * -(2 * p0 * c3 + 2 * c2)
    let c5 : ℝ := (1 / 5) * -(2 * p0 * c4 + 2 * c3)
    let c6 : ℝ := (1 / 6) * -(2 * p0 * c5 + 2 * c4)
    let poly : ℝ := h * (c0 + h * (c1 / 2 + h * (c2 / 3 + h * (c3 / 4 + h * (c4 / 5 + h * (c5 / 6 + h * (c6 / 7)))))))
    |erfReal (p0 + h) - (erfReal p0 + (2 / Real.sqrt Real.pi) * Real.exp (-(p0 ^ 2)) * poly)| ≤ |h| ^ 8 := by
  intro c0 c1 c2 c3 c4 c5 c6 poly
  let g : ℝ → ℝ := fun u => Real.exp (-(u ^ 2))
  let w0 : ℝ → ℝ := fun u => g u
  let w1 : ℝ → ℝ := fun u => (-2 * u) * g u
  let w2 : ℝ → ℝ := fun u => (2 * u ^ 2 - 1) * g u
  let w3 : ℝ → ℝ := fun u => ((-4 * u ^ 3 + 6 * u) / 3) * g u
  let w4 : ℝ → ℝ := fun u => ((4 * u ^ 4 - 12 * u ^ 2 + 3) / 6) * g u
  let w5 : ℝ → ℝ := fun u => ((-8 * u ^ 5 + 40 * u ^ 3 - 30 * u) / 30) * g u
  let w6 : ℝ → ℝ := fun u => ((16 * u ^ 6 - 120 * u ^ 4 + 180 * u ^ 2 - 30) / 180) * g u
  let w7 : ℝ → ℝ := fun u => ((-128 * u ^ 7 + 1344 * u ^ 5 - 3360 * u ^ 3 + 1680 * u) / 5040) * g u
  have hg_d : ∀ u, HasDerivAt g (-2 * u * g u) u := fun u =>
    ((hasDerivAt_pow 2 u).neg).exp.congr_deriv (by dsimp [g]; ring)
  have hc0 : w0 p0 = c0 * g p0 := by dsimp [w0, c0]; ring
  have hc1 : w1 p0 = c1 * g p0 := rfl
  have hc2 : w2 p0 = c2 * g p0 := by dsimp [w2, c2, c1, c0]; ring
  have hc3 : w3 p0 = c3 * g p0 := by dsimp [w3, c3, c2, c1, c0]; ring
  have hc4 : w4 p0 = c4 * g p0 := by dsimp [w4, c4, c3, c2, c1, c0]; ring
  have hc5 : w5 p0 = c5 * g p0 := by dsimp [w5, c5, c4, c3, c2, c1, c0]; ring
  have hc6 : w6 p0 = c6 * g p0 := by dsimp [w6, c6, c5, c4, c3, c2, c1, c0]; ring
  have hw0 : ∀ u, HasDerivAt w0 (1 * w1 u) u := fun u => (hg_d u).congr_deriv (by dsimp [w1]; ring)
  have hw1 : ∀ u, HasDerivAt w1 (2 * w2 u) u := fun u =>
    (((hasDerivAt_id u).const_mul (-2)).mul (hg_d u)).congr_deriv (by dsimp [w2]; ring)
  have hw2 : ∀ u, HasDerivAt w2 (3 * w3 u) u := fun u =>
    ((((hasDerivAt_pow 2 u).const_mul 2).sub_const 1).mul (hg_d u)).congr_deriv (by dsimp [w3]; ring)
  have hw3 : ∀ u, HasDerivAt w3 (4 * w4 u) u := fun u =>
    ((((((hasDerivAt_pow 3 u).const_mul (-4)).add ((hasDerivAt_id u).const_mul 6)).div_const 3)).mul (hg_d u)).congr_deriv (by dsimp [w4]; ring)
  have hw4 : ∀ u, HasDerivAt w4 (5 * w5 u) u := fun u =>
    (((((((hasDerivAt_pow 4 u).const_mul 4).sub ((hasDerivAt_pow 2 u).const_mul 12)).add_const 3).div_const 6)).mul (hg_d u)).congr_deriv (by dsimp [w5]; ring)
  have hw5 : ∀ u, HasDerivAt w5 (6 * w6 u) u := fun u =>
    (((((((hasDerivAt_pow 5 u).const_mul (-8)).add ((hasDerivAt_pow 3 u).const_mul 40)).sub ((hasDerivAt_id u).const_mul 30)).div_const 30)).mul (hg_d u)).congr_deriv (by dsimp [w6]; ring)
  have hw6 : ∀ u, HasDerivAt w6 (7 * w7 u) u := fun u =>
    ((((((((hasDerivAt_pow 6 u).const_mul 16).sub ((hasDerivAt_pow 4 u).const_mul 120)).add ((hasDerivAt_pow 2 u).const_mul 180)).sub_const 30).div_const 180)).mul (hg_d u)).congr_deriv (by dsimp [w7]; ring)
  set K : ℝ := 2 / Real.sqrt Real.pi
  have herf_d : ∀ u, HasDerivAt erfReal (K * w0 u) u := fun u => by
    have h1 := (hasDerivAt_const u 1).sub (hasDerivAt_erfcReal u)
    have h2 : erfReal = fun z => 1 - erfcReal z := funext erfReal_eq_one_sub_erfcReal
    rw [h2]; exact h1.congr_deriv (by dsimp [K, w0, g]; ring)
  rcases eq_or_ne h 0 with rfl | _
  · simp [poly]
  set E : ℝ := erfReal (p0 + h) - (erfReal p0 + K * g p0 * poly)
  let ψ : ℝ → ℝ := fun t =>
    erfReal (p0 + h) - erfReal (p0 + t * h) -
    K * (w0 (p0 + t * h) * ((1 - t) * h) +
         w1 (p0 + t * h) * ((1 - t) * h) ^ 2 / 2 +
         w2 (p0 + t * h) * ((1 - t) * h) ^ 3 / 3 +
         w3 (p0 + t * h) * ((1 - t) * h) ^ 4 / 4 +
         w4 (p0 + t * h) * ((1 - t) * h) ^ 5 / 5 +
         w5 (p0 + t * h) * ((1 - t) * h) ^ 6 / 6 +
         w6 (p0 + t * h) * ((1 - t) * h) ^ 7 / 7) -
    (1 - t) ^ 8 * E
  have hψ1 : ψ 1 = 0 := by dsimp [ψ]; ring
  have hψ0 : ψ 0 = 0 := by
    dsimp [ψ, E, poly]; simp only [zero_mul, add_zero, sub_zero, one_mul, one_pow]
    rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6]; ring
  have hψ_d : ∀ t : ℝ, HasDerivAt ψ ((1 - t) ^ 7 * (8 * E - K * h ^ 8 * w7 (p0 + t * h))) t := fun t => by
    have ha : HasDerivAt (fun s => p0 + s * h) h t :=
      (((hasDerivAt_id t).mul_const h).const_add p0).congr_deriv (by ring)
    have h1mt : HasDerivAt (fun s => 1 - s) (-1) t :=
      ((hasDerivAt_id t).const_sub 1).congr_deriv (by ring)
    have hb : HasDerivAt (fun s => (1 - s) * h) (-h) t :=
      (h1mt.mul_const h).congr_deriv (by ring)
    have d_erf := (herf_d (p0 + t * h)).comp t ha
    have d0 := ((hw0 (p0 + t * h)).comp t ha).mul hb
    have d1 := (((hw1 (p0 + t * h)).comp t ha).mul ((hasDerivAt_pow 2 ((1 - t) * h)).comp t hb)).div_const 2
    have d2 := (((hw2 (p0 + t * h)).comp t ha).mul ((hasDerivAt_pow 3 ((1 - t) * h)).comp t hb)).div_const 3
    have d3 := (((hw3 (p0 + t * h)).comp t ha).mul ((hasDerivAt_pow 4 ((1 - t) * h)).comp t hb)).div_const 4
    have d4 := (((hw4 (p0 + t * h)).comp t ha).mul ((hasDerivAt_pow 5 ((1 - t) * h)).comp t hb)).div_const 5
    have d5 := (((hw5 (p0 + t * h)).comp t ha).mul ((hasDerivAt_pow 6 ((1 - t) * h)).comp t hb)).div_const 6
    have d6 := (((hw6 (p0 + t * h)).comp t ha).mul ((hasDerivAt_pow 7 ((1 - t) * h)).comp t hb)).div_const 7
    have dsum := ((((((d0.add d1).add d2).add d3).add d4).add d5).add d6).const_mul K
    have dlast := ((hasDerivAt_pow 8 (1 - t)).comp t h1mt).mul_const E
    apply ((((hasDerivAt_const t (erfReal (p0 + h))).sub d_erf).sub dsum).sub dlast).congr_deriv
    simp only [Function.comp_apply]
    generalize w0 (p0 + t * h) = u0; generalize w1 (p0 + t * h) = u1; generalize w2 (p0 + t * h) = u2
    generalize w3 (p0 + t * h) = u3; generalize w4 (p0 + t * h) = u4; generalize w5 (p0 + t * h) = u5
    generalize w6 (p0 + t * h) = u6; generalize w7 (p0 + t * h) = u7
    ring
  obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope ψ
    (fun t => (1 - t) ^ 7 * (8 * E - K * h ^ 8 * w7 (p0 + t * h)))
    (by norm_num : (0 : ℝ) < 1)
    (fun t _ => (hψ_d t).continuousAt.continuousWithinAt)
    (fun t _ => hψ_d t)
  rw [hψ1, hψ0, sub_self, zero_div] at hmv
  have h1mξ : (1 - ξ) ^ 7 ≠ 0 := pow_ne_zero 7 (by linarith [hξ.2])
  have hE : 8 * E = K * h ^ 8 * w7 (p0 + ξ * h) := by
    have := (mul_eq_zero.mp hmv).resolve_left h1mξ; linarith
  have hw7_bd : |w7 (p0 + ξ * h)| ≤ 1 := abs_hermiteW7_le_one (p0 + ξ * h)
  have hK_bd : 0 ≤ K ∧ K ≤ 8 := by
    have hpi : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    have hspi : 1 < Real.sqrt Real.pi := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) hpi
    dsimp [K]; constructor
    · positivity
    · rw [div_le_iff₀ (by positivity)]; linarith
  have hE_eq : E = (K / 8) * h ^ 8 * w7 (p0 + ξ * h) := by linarith
  change |E| ≤ |h| ^ 8
  rw [hE_eq, abs_mul, abs_mul, abs_of_nonneg (by linarith [hK_bd.1] : 0 ≤ K / 8),
      show |h ^ 8| = |h| ^ 8 from abs_pow h 8]
  have h1 : K / 8 ≤ 1 := by linarith [hK_bd.2]
  have h2 : K / 8 * |h| ^ 8 ≤ 1 * |h| ^ 8 := mul_le_mul_of_nonneg_right h1 (by positivity)
  have h3 : K / 8 * |h| ^ 8 * |w7 (p0 + ξ * h)| ≤ K / 8 * |h| ^ 8 * 1 :=
    mul_le_mul_of_nonneg_left hw7_bd (by positivity)
  linarith

private lemma Bmem48_erfPad {erf0 hB : B48} {y h z : ℝ}
    (herf0 : Bmem48 erf0 y) (hhB : Bmem48 hB h) (hBok : hB.ok = true)
    (hrem : |z - y| ≤ |h| ^ 8) :
    Bmem48
      (if B48.le B48.negThres1_32 hB && B48.le hB B48.thres1_32 then
        ⟨erf0.M, Nat.add erf0.R 256, erf0.ok⟩
      else
        let ah := hB.absMax
        let ah8 := B48.sq (B48.sq (B48.sq ah))
        let pad := Nat.add (Nat.sub ah8.M B48.cO) (Nat.add ah8.R 1)
        ⟨erf0.M, Nat.add erf0.R pad, erf0.ok && ah8.ok⟩) z := by
  split_ifs with hsm
  · intro hok1; simp only [Bool.and_eq_true] at hsm
    have hlo : -(1 / 32 : ℝ) ≤ h := B48.le_sound hsm.1 Bmem48_negThres1_32 hhB
    have hhi : h ≤ 1 / 32 := B48.le_sound hsm.2 hhB Bmem48_thres1_32
    have habs : |h| ≤ 1 / 32 := abs_le.mpr ⟨hlo, hhi⟩
    have hpow : |h| ^ 8 ≤ ((256 : ℕ) : ℝ) / 2 ^ 48 := by
      have := pow_le_pow_left₀ (abs_nonneg h) habs 8; norm_num at this ⊢; linarith
    exact Bin48_pad (herf0 hok1) (le_trans hrem hpow)
  · intro hok1; dsimp only at hok1 ⊢; simp only [Bool.and_eq_true] at hok1
    have habs_ge := (B48.absMax_ge (hhB hBok)).1
    have hah8_mem : Bmem48 (B48.sq (B48.sq (B48.sq hB.absMax))) (((hB.absMax.mid ^ 2) ^ 2) ^ 2) :=
      Bmem48_sq (Bmem48_sq (Bmem48_sq (Bmem48_absMax hB)))
    generalize B48.sq (B48.sq (B48.sq hB.absMax)) = ah8 at hah8_mem hok1 ⊢
    have hah8_sc := (Bin48_iff_scaled ah8 _).mp (hah8_mem hok1.2)
    rw [abs_le] at hah8_sc
    have hpow : |h| ^ 8 ≤ ((hB.absMax.mid ^ 2) ^ 2) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg h) habs_ge 8
      rwa [show ((hB.absMax.mid ^ 2) ^ 2) ^ 2 = hB.absMax.mid ^ 8 by ring]
    have hpad_ge : |h| ^ 8 ≤ ((Nat.add (Nat.sub ah8.M B48.cO) (Nat.add ah8.R 1) : ℕ) : ℝ) / 2 ^ 48 := by
      have hS : (0 : ℝ) < 2 ^ 48 := by positivity
      rw [le_div_iff₀ hS]; simp only [Nat.add_eq, Nat.sub_eq]
      rw [Nat.cast_add, Nat.cast_add, natsub48_cast, cO48_cast]
      have hnn' : (0 : ℝ) ≤ ((B48.cO - ah8.M : ℕ) : ℝ) := Nat.cast_nonneg _
      push_cast; nlinarith
    exact Bin48_pad (herf0 hok1.1) (le_trans hrem hpad_ge)

theorem Bmem48_erfcNonnegPt {pB : B48} {p : ℝ} (hp : Bmem48 pB p) :
    Bmem48 (B48.erfcNonnegPt pB) (erfcReal p) := by
  intro hok; unfold B48.erfcNonnegPt at hok ⊢
  cases hnn : B48.nonneg pB with
  | false => simp [hnn] at hok
  | true =>
    simp only [hnn, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    have hp0 : 0 ≤ p := B48.nonneg_sound hnn hp
    by_cases h6 : B48.le B48.six pB = true
    · simp only [h6, ↓reduceIte] at hok ⊢
      have hp6 : 6 ≤ p := B48.le_sound h6 Bmem48_six hp
      have hmills := erfcReal_le_mills (by linarith : 0 < p)
      have hle : erfcReal p ≤ ((1 : ℕ) : ℝ) / 2 ^ 48 := by
        have hexp : (2 : ℝ) ^ 48 ≤ Real.exp (p ^ 2) := by
          have h36 : (36 : ℝ) ≤ p ^ 2 := by nlinarith
          have he3 : (16 : ℝ) ≤ Real.exp 3 := by
            have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 6
            simp [Finset.sum_range_succ, Nat.factorial] at this; norm_num at this; linarith
          have hp12 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16) he3 12
          rw [← Real.exp_nat_mul, show (16 : ℝ) ^ 12 = 2 ^ 48 by norm_num,
              show ((12 : ℕ) : ℝ) * 3 = 36 by norm_num] at hp12
          exact le_trans hp12 (Real.exp_le_exp.mpr h36)
        have hden : 1 ≤ Real.sqrt Real.pi * p := by
          have : 1 < Real.sqrt Real.pi := by
            rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_three])
          nlinarith
        have h1 : Real.exp (-(p ^ 2)) / (Real.sqrt Real.pi * p) ≤ Real.exp (-(p ^ 2)) :=
          div_le_self (Real.exp_nonneg _) hden
        rw [Real.exp_neg] at h1 hmills
        have h2 : (Real.exp (p ^ 2))⁻¹ ≤ (2 ^ 48 : ℝ)⁻¹ := inv_anti₀ (by positivity) hexp
        rw [Nat.cast_one, one_div]; linarith
      exact Bin48_fromNonnegBounds (by simp [erfcReal_nonneg]) hle
    · simp only [h6, ↓reduceIte] at hok ⊢
      by_cases h4 : B48.le pB B48.four = true
      · simp only [h4, ↓reduceIte] at hok ⊢
        set raw := Nat.shiftRight (Nat.add (Nat.shiftLeft (Nat.sub pB.M B48.cO) 4) (Nat.shiftRight B48.cS 1)) 48
        set j := B48.natMin raw 64
        have hj_le : j ≤ 64 := by
          dsimp [j, B48.natMin]; split_ifs with h
          · exact (Eq.mp Nat.blt_eq h).le
          · exact le_rfl
        set pjB : B48 := ⟨Nat.add B48.cO (Nat.shiftLeft j 44), 0, true⟩
        have hpjB : Bmem48 pjB ((j : ℝ) / 16) := by
          intro _; rw [Bin48_iff_scaled]; dsimp only [pjB]
          have hj : ((Nat.shiftLeft j 44 : ℕ) : ℝ) = (j : ℝ) * 2 ^ 44 := shl48_cast j 44
          generalize Nat.shiftLeft j 44 = x at hj ⊢
          rw [Nat.add_eq, Nat.cast_add, cO48_cast, hj, Nat.cast_zero]
          have e : (j : ℝ) / 16 * 2 ^ 48 - (2 ^ 96 + (j : ℝ) * 2 ^ 44 - 2 ^ 96) = 0 := by ring
          rw [e, abs_zero]
        set p0 : ℝ := (j : ℝ) / 16
        set h : ℝ := p - p0
        set hB := B48.sub pB pjB
        have hhB : Bmem48 hB h := Bmem48_sub hp hpjB
        have hsc2 : ∀ {b : B48} {v : ℝ}, Bmem48 b v → Bmem48 (B48.scalePow2 b 1) (2 * v) := fun hb => by
          have := Bmem48_scalePow2 hb 1; rwa [show _ * (2 : ℝ) ^ (1 : ℤ) = 2 * _ by norm_num; ring] at this
        have hsc_m1 : ∀ {b : B48} {v : ℝ}, Bmem48 b v → Bmem48 (B48.scalePow2 b (-1)) (v / 2) := fun hb => by
          have := Bmem48_scalePow2 hb (-1); rwa [show _ * (2 : ℝ) ^ (-1 : ℤ) = _ / 2 by norm_num; ring] at this
        have hsc_m2 : ∀ {b : B48} {v : ℝ}, Bmem48 b v → Bmem48 (B48.scalePow2 b (-2)) (v / 4) := fun hb => by
          have := Bmem48_scalePow2 hb (-2); rwa [show _ * (2 : ℝ) ^ (-2 : ℤ) = _ / 4 by norm_num; ring] at this
        have h2pjB := hsc2 hpjB
        set c0 : ℝ := 1
        set c1 : ℝ := -2 * p0
        set c2 : ℝ := -(p0 * c1 + c0)
        set c3 : ℝ := (1 / 3) * -(2 * p0 * c2 + 2 * c1)
        set c4 : ℝ := (1 / 4) * -(2 * p0 * c3 + 2 * c2)
        set c5 : ℝ := (1 / 5) * -(2 * p0 * c4 + 2 * c3)
        set c6 : ℝ := (1 / 6) * -(2 * p0 * c5 + 2 * c4)
        set poly : ℝ := h * (c0 + h * (c1 / 2 + h * (c2 / 3 + h * (c3 / 4 + h * (c4 / 5 + h * (c5 / 6 + h * (c6 / 7)))))))
        have hc1B : Bmem48 (B48.neg (B48.scalePow2 pjB 1)) c1 := by
          have := Bmem48_neg h2pjB; rwa [show -(2 * p0) = c1 by dsimp [c1]; ring] at this
        have hc2B : Bmem48 _ c2 := Bmem48_neg (Bmem48_add (Bmem48_mul hpjB hc1B) Bmem48_one)
        have hc3B : Bmem48 _ c3 := Bmem48_mul Bmem48_inv3 (Bmem48_neg (Bmem48_add (Bmem48_mul h2pjB hc2B) (hsc2 hc1B)))
        have hc4B := hsc_m2 (Bmem48_neg (Bmem48_add (Bmem48_mul h2pjB hc3B) (hsc2 hc2B)))
        rw [show -(2 * p0 * c3 + 2 * c2) / 4 = c4 by dsimp [c4]; ring] at hc4B
        have hc5B : Bmem48 _ c5 := Bmem48_mul Bmem48_inv5 (Bmem48_neg (Bmem48_add (Bmem48_mul h2pjB hc4B) (hsc2 hc3B)))
        have hc6B : Bmem48 _ c6 := Bmem48_mul Bmem48_inv6 (Bmem48_neg (Bmem48_add (Bmem48_mul h2pjB hc5B) (hsc2 hc4B)))
        have hpolyB : Bmem48 _ poly :=
          Bmem48_mul hhB (Bmem48_add Bmem48_one (Bmem48_mul hhB (Bmem48_add (hsc_m1 hc1B)
            (Bmem48_mul hhB (Bmem48_add (by simpa [div_eq_mul_inv] using Bmem48_mul hc2B Bmem48_inv3)
              (Bmem48_mul hhB (Bmem48_add (hsc_m2 hc3B)
                (Bmem48_mul hhB (Bmem48_add (by simpa [div_eq_mul_inv] using Bmem48_mul hc4B Bmem48_inv5)
                  (Bmem48_mul hhB (Bmem48_add (by simpa [div_eq_mul_inv] using Bmem48_mul hc5B Bmem48_inv6)
                    (Bmem48_mul hhB (by simpa [div_eq_mul_inv] using Bmem48_mul hc6B Bmem48_inv7)))))))))))))
        have herf0B := Bmem48_add (Bmem48_erfTab hj_le) (Bmem48_mul (Bmem48_dErfTab hj_le) hpolyB)
        have hrem := erfReal_hermite7_bound p0 h
        rw [show p0 + h = p by dsimp [h]; ring] at hrem
        have hp_ok : pB.ok = true := by unfold B48.nonneg at hnn; simp only [Bool.and_eq_true] at hnn; exact hnn.1
        have hB_ok : hB.ok = true := by dsimp [hB, pjB, B48.sub, B48.add, B48.neg]; simp [hp_ok]
        have herfValB := Bmem48_erfPad herf0B hhB hB_ok hrem
        have herfc_eq : erfcReal p = 1 - erfReal p := by rw [erfReal_eq_one_sub_erfcReal]; ring
        rw [herfc_eq]
        exact Bmem48_inter (Bmem48_sub Bmem48_one herfValB)
          (Bmem48_unitPos (by rw [← herfc_eq]; exact erfcReal_nonneg p)
            (by rw [← herfc_eq]; exact erfcReal_le_one hp0)) hok
      · simp only [h4, ↓reduceIte] at hok ⊢
        by_cases hpos : B48.pos pB = true
        · simp only [hpos, ↓reduceIte] at hok ⊢
          have hp_pos : 0 < p := B48.pos_sound hpos hp
          set z : ℝ := (2 * p ^ 2)⁻¹
          have hzB : Bmem48 (B48.inv (B48.scalePow2 (B48.sq pB) 1)) z := by
            apply Bmem48_inv
            have := Bmem48_scalePow2 (Bmem48_sq hp) 1
            rwa [show p ^ 2 * (2 : ℝ) ^ (1 : ℤ) = 2 * p ^ 2 by norm_num; ring] at this
          set s4 : ℝ := 1 - z * (1 - z * (3 - 15 * z))
          set s5 : ℝ := 1 - z * (1 - z * (3 - z * (15 - 105 * z)))
          have hs4B : Bmem48 _ s4 :=
            Bmem48_sub Bmem48_one (Bmem48_mul hzB (Bmem48_sub Bmem48_one (Bmem48_mul hzB
              (Bmem48_sub Bmem48_three (Bmem48_mul (by simpa using Bmem48_ofNat 15) hzB)))))
          have hs5B : Bmem48 _ s5 :=
            Bmem48_sub Bmem48_one (Bmem48_mul hzB (Bmem48_sub Bmem48_one (Bmem48_mul hzB
              (Bmem48_sub Bmem48_three (Bmem48_mul hzB (Bmem48_sub (by simpa using Bmem48_ofNat 15)
                (Bmem48_mul (by simpa using Bmem48_ofNat 105) hzB)))))))
          have heven := erfcAsymp_even_le 2 hp_pos
          have hodd := erfcReal_le_asymp_odd 2 hp_pos
          set pref : ℝ := Real.exp (-(p ^ 2)) * ((1 / Real.sqrt Real.pi) / p)
          have hpref_pos : 0 < pref := by positivity
          have heven' : pref * s4 ≤ erfcReal p := by
            have e : erfcAsymp 4 p = pref * s4 := by
              unfold erfcAsymp erfcAsympPoly
              simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, dfactOdd, pref, s4, z]
              field_simp [hp_pos.ne']; ring
            linarith
          have hodd' : erfcReal p ≤ pref * s5 := by
            have e : erfcAsymp 5 p = pref * s5 := by
              unfold erfcAsymp erfcAsympPoly
              simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, dfactOdd, pref, s5, z]
              field_simp [hp_pos.ne']; ring
            linarith
          have hprefB : Bmem48 (B48.mul (B48.expPt (B48.neg (B48.sq pB))) (B48.div B48.invSqrtPi pB)) pref :=
            Bmem48_mul (Bmem48_expPt (Bmem48_neg (Bmem48_sq hp))) (Bmem48_div Bmem48_invSqrtPi hp)
          have hratio : s4 ≤ erfcReal p / pref ∧ erfcReal p / pref ≤ s5 :=
            ⟨(le_div_iff₀ hpref_pos).mpr (by linarith), (div_le_iff₀ hpref_pos).mpr (by linarith)⟩
          have hprod := Bmem48_mul hprefB (Bmem48_hull_between hs4B hs5B hratio.1 hratio.2)
          rw [mul_div_cancel₀ _ hpref_pos.ne'] at hprod
          exact Bmem48_inter hprod (Bmem48_unitPos (erfcReal_nonneg p) (erfcReal_le_one hp0)) hok
        · simp only [hpos, ↓reduceIte] at hok ⊢
          have hu := Bmem48_unitPos (erfcReal_nonneg p) (erfcReal_le_one hp0) rfl
          exact hu

theorem Bmem48_erfcPt {a : B48} {x : ℝ} (ha : Bmem48 a x) : Bmem48 (B48.erfcPt a) (erfcReal x) := by
  intro hok; unfold B48.erfcPt at hok ⊢
  cases haok : a.ok with
  | false => simp [haok] at hok
  | true =>
    simp only [haok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    by_cases hnn : B48.nonneg a = true
    · simp only [hnn, ↓reduceIte] at hok ⊢; exact Bmem48_erfcNonnegPt ha hok
    · simp only [hnn, ↓reduceIte] at hok ⊢
      by_cases hnp : B48.le a B48.zero = true
      · simp only [hnp, ↓reduceIte] at hok ⊢
        have hsub := Bmem48_sub Bmem48_two (Bmem48_erfcNonnegPt (Bmem48_neg ha))
        have e : 2 - erfcReal (-x) = erfcReal x := by rw [erfcReal_neg]; ring
        rw [e] at hsub; exact hsub hok
      · simp only [hnp, ↓reduceIte] at hok ⊢
        have hx := (Bin48_iff_Icc a x).mp (ha haok)
        have hlo : Bmem48 (B48.erfcNonnegPt a.upperBall) (erfcReal a.ubOf) :=
          Bmem48_erfcNonnegPt (Bmem48_upperBall a)
        have hhi : Bmem48 (B48.sub B48.two (B48.erfcNonnegPt (B48.neg a.lowerBall))) (erfcReal a.lbOf) := by
          have := Bmem48_sub Bmem48_two (Bmem48_erfcNonnegPt (Bmem48_neg (Bmem48_lowerBall a)))
          rwa [show 2 - erfcReal (-a.lbOf) = erfcReal a.lbOf by rw [erfcReal_neg]; ring] at this
        exact Bmem48_hull_between hlo hhi (antitone_erfcReal hx.2) (antitone_erfcReal hx.1) hok

theorem Bmem48_erfc {a : B48} {x : ℝ} (ha : Bmem48 a x) : Bmem48 (B48.erfc a) (erfcReal x) := by
  intro hok; unfold B48.erfc at hok ⊢
  cases haok : a.ok with
  | false => simp [haok] at hok
  | true =>
    simp only [haok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    split_ifs at hok ⊢
    · exact Bmem48_erfcPt ha hok
    · have hx := (Bin48_iff_Icc a x).mp (ha haok)
      exact Bmem48_hull_between
        (Bmem48_erfcPt (Bmem48_upperBall a))
        (Bmem48_erfcPt (Bmem48_lowerBall a))
        (antitone_erfcReal hx.2) (antitone_erfcReal hx.1) hok

theorem Bmem48_Phi {a : B48} {x : ℝ} (ha : Bmem48 a x) : Bmem48 (B48.Phi a) (gaussCdf x) := by
  unfold B48.Phi gaussCdf PhiReal
  have h1 := Bmem48_scalePow2 (Bmem48_erfc (Bmem48_neg (Bmem48_mul ha Bmem48_invSqrt2))) (-1)
  have e : erfcReal (-(x * (Real.sqrt 2)⁻¹)) * (2 : ℝ) ^ (-1 : ℤ) = (1 / 2) * erfcReal (-x / Real.sqrt 2) := by
    rw [show -(x * (Real.sqrt 2)⁻¹) = -x / Real.sqrt 2 by rw [div_eq_mul_inv]; ring]
    norm_num; ring
  rwa [e] at h1

theorem Bmem48_gaussPdf {a : B48} {x : ℝ} (ha : Bmem48 a x) :
    Bmem48 (B48.gaussPdf a) (gaussPdf x) := by
  unfold B48.gaussPdf gaussPdf
  have h1 := Bmem48_mul Bmem48_invSqrt2Pi (Bmem48_exp (Bmem48_neg (Bmem48_scalePow2 (Bmem48_sq ha) (-1))))
  have e : 1 / Real.sqrt (2 * Real.pi) * Real.exp (-(x ^ 2 * (2 : ℝ) ^ (-1 : ℤ))) =
      1 / Real.sqrt (2 * Real.pi) * Real.exp (-x ^ 2 / 2) := by
    rw [show -(x ^ 2 * (2 : ℝ) ^ (-1 : ℤ)) = -x ^ 2 / 2 by norm_num; ring]
  rwa [e] at h1

end YuQ9.Ell

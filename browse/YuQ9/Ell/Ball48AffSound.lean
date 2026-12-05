/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Ell.Ball48Sound

/-!
# `YuQ9.Ell.Ball48AffSound`: Soundness of 2D First-Order Affine Arithmetic `B48.Aff2`

Proves soundness of every `B48.Aff2` operation (`const`, `varX`, `varY`, `linRad`, `totRad`,
`toBall`, `add`, `neg`, `sub`, `addConst`, `scale`, `mul`, `sq`, `inv`, `sqrt`, `exp`) with
respect to the affine-form invariant:

```
Aff2Mem rx ry x0 y0 a f :↔
  a.ok → ∃ c gx gy e,
    Bin48 a.c c ∧ Bin48 a.gx gx ∧ Bin48 a.gy gy ∧ 0 ≤ e ∧ e ≤ a.e.ubOf ∧
    ∀ t ∈ Icc 0 1, ∀ dx dy, |dx| ≤ rx → |dy| ≤ ry →
      |f (x0 + t * dx) (y0 + t * dy) - (c + t * (gx * dx + gy * dy))| ≤ e
```

Notice the `e ≤ a.e.ubOf` formulation: since every `Aff2` error field is wrapped in `upperBall`
(radius 0), `e` only needs to be bounded above by `a.e.ubOf`, making monotonicity/sub-bounds
trivial across all operations.
-/

namespace YuQ9.Ell

open Set

def B48.Aff2.ok (a : B48.Aff2) : Bool :=
  and (and a.c.ok a.gx.ok) (and a.gy.ok a.e.ok)

/-- Real semantics of 2D affine form `a` representing `f` centered at `(x0, y0)` on box radii `(rx, ry)`. -/
def Aff2Mem (rx ry x0 y0 : ℝ) (a : B48.Aff2) (f : ℝ → ℝ → ℝ) : Prop :=
  a.ok = true →
  ∃ c gx gy e : ℝ,
    Bin48 a.c c ∧ Bin48 a.gx gx ∧ Bin48 a.gy gy ∧ 0 ≤ e ∧ e ≤ a.e.ubOf ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ dx dy : ℝ, |dx| ≤ rx → |dy| ≤ ry →
      |f (x0 + t * dx) (y0 + t * dy) - (c + t * (gx * dx + gy * dy))| ≤ e

/-- Exact 1D Taylor-2 bound for unary `C²` function `φ` around `c` on `[c - R, c + R]`. -/
private lemma taylor2_unary_bound {φ φ' φ'' : ℝ → ℝ} {c y R M2 : ℝ}
    (hR : |y - c| ≤ R)
    (hφ : ∀ z ∈ Icc (c - R) (c + R), HasDerivAt φ (φ' z) z)
    (hφ' : ∀ z ∈ Icc (c - R) (c + R), HasDerivAt φ' (φ'' z) z)
    (hM2 : ∀ z ∈ Icc (c - R) (c + R), |φ'' z| ≤ M2) :
    |φ y - (φ c + φ' c * (y - c))| ≤ (1 / 2) * M2 * R ^ 2 := by
  have hR0 : 0 ≤ R := le_trans (abs_nonneg _) hR
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, c + t * (y - c) ∈ Icc (c - R) (c + R) := fun t ht => by
    have habs := abs_le.mp hR
    constructor <;> nlinarith [ht.1, ht.2, habs.1, habs.2]
  let g : ℝ → ℝ := fun t => φ (c + t * (y - c))
  let g' : ℝ → ℝ := fun t => φ' (c + t * (y - c)) * (y - c)
  let g'' : ℝ → ℝ := fun t => φ'' (c + t * (y - c)) * (y - c) ^ 2
  have hlin : ∀ t : ℝ, HasDerivAt (fun s => c + s * (y - c)) (y - c) t := fun t =>
    (((hasDerivAt_id t).mul_const (y - c)).const_add c).congr_deriv (by ring)
  have hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht =>
    (hφ _ (hseg t ht)).comp t (hlin t)
  have hg' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g' (g'' t) t := fun t ht =>
    (((hφ' _ (hseg t ht)).comp t (hlin t)).mul_const (y - c)).congr_deriv (by dsimp [g'']; ring)
  set C := g 1 - g 0 - g' 0
  let ψ : ℝ → ℝ := fun t => g 1 - g t - (1 - t) * g' t - (1 - t) ^ 2 * C
  have hψ0 : ψ 0 = 0 := by dsimp [ψ, C]; ring
  have hψ1 : ψ 1 = 0 := by dsimp [ψ]; ring
  have hψ_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ ((1 - t) * (2 * C - g'' t)) t := fun t ht => by
    have h1mt : HasDerivAt (fun s => 1 - s) (-1) t :=
      ((hasDerivAt_id t).const_sub 1).congr_deriv (by ring)
    have hprod := h1mt.mul (hg' t ht)
    have hsq : HasDerivAt (fun s => (1 - s) ^ 2) (-2 * (1 - t)) t :=
      ((hasDerivAt_pow 2 (1 - t)).comp t h1mt).congr_deriv (by ring)
    exact ((((hasDerivAt_const t (g 1)).sub (hg t ht)).sub hprod).sub (hsq.mul_const C)).congr_deriv (by ring)
  obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope ψ (fun t => (1 - t) * (2 * C - g'' t))
    (by norm_num : (0 : ℝ) < 1)
    (fun t ht => (hψ_d t ht).continuousAt.continuousWithinAt)
    (fun t ht => hψ_d t ⟨ht.1.le, ht.2.le⟩)
  rw [hψ1, hψ0, sub_self, zero_div] at hmv
  have h2C : 2 * C = g'' ξ := by
    have := (mul_eq_zero.mp hmv).resolve_left (by linarith [hξ.2] : 1 - ξ ≠ 0); linarith
  have hC_eq : φ y - (φ c + φ' c * (y - c)) = (1 / 2) * φ'' (c + ξ * (y - c)) * (y - c) ^ 2 := by
    have hg1 : g 1 = φ y := by dsimp [g]; ring_nf
    have hg0 : g 0 = φ c := by dsimp [g]; simp
    have hg'0 : g' 0 = φ' c * (y - c) := by dsimp [g']; simp
    dsimp [C, g''] at h2C; linarith
  rw [hC_eq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_sq]
  have hM2ξ := hM2 _ (hseg ξ ⟨hξ.1.le, hξ.2.le⟩)
  have hsq : (y - c) ^ 2 ≤ R ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hR 2; rwa [sq_abs] at this
  have hM2_nn : 0 ≤ M2 := le_trans (abs_nonneg _) hM2ξ
  nlinarith [sq_nonneg (y - c)]

private lemma B48_ok_of_add {a b : B48} (h : (B48.add a b).ok = true) : a.ok = true ∧ b.ok = true := by
  unfold B48.add at h; simpa [Bool.and_eq_true] using h

private lemma B48_ok_of_mul {a b : B48} (h : (B48.mul a b).ok = true) : a.ok = true ∧ b.ok = true := by
  unfold B48.mul at h; simpa [Bool.and_eq_true] using h

private lemma B48_mk_ok (m r : ℕ) (k : Bool) : (B48.mk m r k).ok = k := rfl
private lemma B48_upperBall_ok (a : B48) : a.upperBall.ok = a.ok := by rw [B48.upperBall, B48_mk_ok]
private lemma B48_lowerBall_ok (a : B48) : a.lowerBall.ok = a.ok := by rw [B48.lowerBall, B48_mk_ok]
private lemma B48_absMax_ok (a : B48) : a.absMax.ok = a.ok := by rw [B48.absMax, B48_mk_ok]
private lemma B48_neg_ok (a : B48) : (B48.neg a).ok = a.ok := by rw [B48.neg, B48_mk_ok]
private lemma B48_fromNonnegBounds_ok' (lo hi : ℕ) (k : Bool) : (B48.fromNonnegBounds lo hi k).ok = k := by
  rw [B48.fromNonnegBounds, B48_mk_ok]
private lemma B48_add_ok (a b : B48) : (B48.add a b).ok = (a.ok && b.ok) := by
  rw [B48.add, B48_mk_ok]
private lemma B48_sub_ok (a b : B48) : (B48.sub a b).ok = (a.ok && b.ok) := by
  unfold B48.sub; rw [B48_add_ok, B48_neg_ok]
private lemma B48_scalePow2_ok (a : B48) (k : ℤ) : (B48.scalePow2 a k).ok = a.ok := by
  cases k <;> simp only [B48.scalePow2, B48_mk_ok]
private lemma B48_sq_ok (a : B48) : (B48.sq a).ok = a.ok := by
  rw [B48.sq]
  by_cases h : Nat.beq (Nat.add a.am a.R) 0 = true
  · rw [if_pos h, B48_mk_ok]
  · rw [if_neg h, B48_fromNonnegBounds_ok']

private lemma natsub_cast_aff (a b : ℕ) : ((a - b : ℕ) : ℝ) = (a : ℝ) - (b : ℝ) + ((b - a : ℕ) : ℝ) := by
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, Nat.cast_sub h]; ring
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, Nat.cast_sub h]; ring

private lemma cO48_cast_aff : (B48.cO : ℝ) = 2 ^ 96 := by unfold B48.cO; norm_num

private lemma ubOf_mono_mem {a : B48} {x : ℝ} (ha : Bmem48 a x) (hok : a.ok = true) :
    x ≤ a.ubOf := ((Bin48_iff_Icc a x).mp (ha hok)).2

private lemma ubOf_upperBall (a : B48) : a.upperBall.ubOf = a.ubOf := by
  change a.upperBall.mid + a.upperBall.rad = a.ubOf
  rw [a.upperBall_exact.2.1, a.upperBall_exact.2.2, add_zero]

private lemma linRad_ge {a : B48.Aff2} {rxB ryB : B48} {rx ry gx gy : ℝ}
    (hrx : Bmem48 rxB rx) (hry : Bmem48 ryB ry) (hrx0 : 0 ≤ rx) (hry0 : 0 ≤ ry)
    (hgx : Bin48 a.gx gx) (hgy : Bin48 a.gy gy)
    (hok : (a.linRad rxB ryB).ok = true) :
    |gx| * rx + |gy| * ry ≤ (a.linRad rxB ryB).ubOf ∧
    (a.linRad rxB ryB).ok = true := by
  have hok_add : (B48.add (B48.mul a.gx.absMax rxB) (B48.mul a.gy.absMax ryB)).ok = true := hok
  have h1 := B48_ok_of_add hok_add
  have h1x := B48_ok_of_mul h1.1
  have h1y := B48_ok_of_mul h1.2
  have hmem : Bmem48 (B48.add (B48.mul a.gx.absMax rxB) (B48.mul a.gy.absMax ryB))
      (a.gx.absMax.mid * rx + a.gy.absMax.mid * ry) :=
    Bmem48_add (Bmem48_mul (Bmem48_absMax a.gx) hrx) (Bmem48_mul (Bmem48_absMax a.gy) hry)
  have hub := ubOf_mono_mem hmem hok_add
  have hax := (B48.absMax_ge hgx).1
  have hay := (B48.absMax_ge hgy).1
  refine ⟨?_, hok⟩
  rw [B48.Aff2.linRad, ubOf_upperBall]
  nlinarith [mul_le_mul_of_nonneg_right hax hrx0, mul_le_mul_of_nonneg_right hay hry0]

private lemma totRad_ge {a : B48.Aff2} {rxB ryB : B48} {rx ry gx gy e : ℝ}
    (hrx : Bmem48 rxB rx) (hry : Bmem48 ryB ry) (hrx0 : 0 ≤ rx) (hry0 : 0 ≤ ry)
    (hgx : Bin48 a.gx gx) (hgy : Bin48 a.gy gy) (he : e ≤ a.e.ubOf)
    (hok : (a.totRad rxB ryB).ok = true) :
    |gx| * rx + |gy| * ry + e ≤ (a.totRad rxB ryB).ubOf := by
  have hok_add : (B48.add (a.linRad rxB ryB) a.e).ok = true := hok
  have h1 := B48_ok_of_add hok_add
  have hL := (linRad_ge hrx hry hrx0 hry0 hgx hgy h1.1).1
  have hmem : Bmem48 (B48.add (a.linRad rxB ryB) a.e) ((a.linRad rxB ryB).ubOf + a.e.ubOf) :=
    Bmem48_add (by
      have := Bmem48_upperBall (a.linRad rxB ryB)
      intro _; unfold Bin48 B48.Aff2.linRad at *; rw [ubOf_upperBall] at *
      have heq := (B48.add (B48.mul a.gx.absMax rxB) (B48.mul a.gy.absMax ryB)).upperBall_exact
      rw [heq.2.1, heq.2.2]; simp) (Bmem48_upperBall a.e |> fun _ => by
        intro _; exact (Bin48_iff_Icc a.e a.e.ubOf).mpr ⟨by unfold B48.lbOf B48.ubOf B48.rad; linarith [show (0 : ℝ) ≤ (a.e.R : ℝ) / 2 ^ 48 by positivity], le_rfl⟩)
  have hub := ubOf_mono_mem hmem hok_add
  rw [B48.Aff2.totRad, ubOf_upperBall]; linarith

/-! ## Core `Aff2` Soundness Theorems -/

theorem Aff2_const_sound {rx ry x0 y0 v : ℝ} {vB : B48} (hv : Bmem48 vB v) :
    Aff2Mem rx ry x0 y0 (B48.Aff2.const vB) (fun _ _ => v) := by
  intro hok
  unfold B48.Aff2.ok B48.Aff2.const at hok; simp only [Bool.and_eq_true] at hok
  refine ⟨v, 0, 0, 0, hv hok.1.1, Bmem48_zero rfl, Bmem48_zero rfl, le_rfl, ?_, fun _ _ _ _ _ _ => by simp⟩
  have h0 := (Bin48_iff_Icc B48.zero 0).mp (Bmem48_zero rfl); exact h0.2

theorem Aff2_varX_sound {rx ry x0 : ℝ} {x0B : B48} (hx0 : Bmem48 x0B x0) (y0 : ℝ) :
    Aff2Mem rx ry x0 y0 (B48.Aff2.varX x0B) (fun x _ => x) := by
  intro hok
  unfold B48.Aff2.ok B48.Aff2.varX at hok; simp only [Bool.and_eq_true] at hok
  refine ⟨x0, 1, 0, 0, hx0 hok.1.1, Bmem48_one rfl, Bmem48_zero rfl, le_rfl, ?_, fun t _ dx dy _ _ => by
    have e : x0 + t * dx - (x0 + t * (1 * dx + 0 * dy)) = 0 := by ring
    rw [e, abs_zero]⟩
  exact ((Bin48_iff_Icc B48.zero 0).mp (Bmem48_zero rfl)).2

theorem Aff2_varY_sound {rx ry y0 : ℝ} {y0B : B48} (hy0 : Bmem48 y0B y0) (x0 : ℝ) :
    Aff2Mem rx ry x0 y0 (B48.Aff2.varY y0B) (fun _ y => y) := by
  intro hok
  unfold B48.Aff2.ok B48.Aff2.varY at hok; simp only [Bool.and_eq_true] at hok
  refine ⟨y0, 0, 1, 0, hy0 hok.1.1, Bmem48_zero rfl, Bmem48_one rfl, le_rfl, ?_, fun t _ dx dy _ _ => by
    have e : y0 + t * dy - (y0 + t * (0 * dx + 1 * dy)) = 0 := by ring
    rw [e, abs_zero]⟩
  exact ((Bin48_iff_Icc B48.zero 0).mp (Bmem48_zero rfl)).2

theorem Aff2_toBall_sound {rxB ryB : B48} {rx ry x0 y0 dx dy : ℝ}
    {a : B48.Aff2} {f : ℝ → ℝ → ℝ}
    (hrx : Bmem48 rxB rx) (hry : Bmem48 ryB ry) (hrx0 : 0 ≤ rx) (hry0 : 0 ≤ ry)
    (ha : Aff2Mem rx ry x0 y0 a f) (hdx : |dx| ≤ rx) (hdy : |dy| ≤ ry) :
    Bmem48 (a.toBall rxB ryB) (f (x0 + dx) (y0 + dy)) := by
  intro hok; unfold B48.Aff2.toBall at hok ⊢
  simp only [Bool.and_eq_true] at hok
  set tr := a.totRad rxB ryB
  have htr_ok : tr.ok = true := hok.2
  have ha_ok : a.ok = true := by
    have htr1 : (B48.add (a.linRad rxB ryB) a.e).ok = true := by
      have h := htr_ok; dsimp only [tr] at h; unfold B48.Aff2.totRad at h; rwa [B48_upperBall_ok] at h
    have h1 := B48_ok_of_add htr1
    have hlin1 : (B48.add (B48.mul a.gx.absMax rxB) (B48.mul a.gy.absMax ryB)).ok = true := by
      have h := h1.1; unfold B48.Aff2.linRad at h; rwa [B48_upperBall_ok] at h
    have h2 := B48_ok_of_add hlin1
    have h2x := B48_ok_of_mul h2.1
    have h2y := B48_ok_of_mul h2.2
    rw [B48_absMax_ok] at h2x h2y
    unfold B48.Aff2.ok; simp [hok.1, h2x.1, h2y.1, h1.2]
  obtain ⟨c, gx, gy, e, hc, hgx, hgy, he0, he_le, hbound⟩ := ha ha_ok
  have h1 := hbound 1 ⟨by norm_num, le_rfl⟩ dx dy hdx hdy
  simp only [one_mul] at h1
  have htr_ge := totRad_ge hrx hry hrx0 hry0 hgx hgy he_le htr_ok
  have hdiff : |f (x0 + dx) (y0 + dy) - c| ≤ tr.ubOf := by
    have htri := abs_add_le (f (x0 + dx) (y0 + dy) - (c + (gx * dx + gy * dy))) (gx * dx + gy * dy)
    have hlin : |gx * dx + gy * dy| ≤ |gx| * rx + |gy| * ry := by
      have t := abs_add_le (gx * dx) (gy * dy)
      rw [abs_mul, abs_mul] at t
      nlinarith [mul_le_mul_of_nonneg_left hdx (abs_nonneg gx), mul_le_mul_of_nonneg_left hdy (abs_nonneg gy)]
    have e1 : f (x0 + dx) (y0 + dy) - (c + (gx * dx + gy * dy)) + (gx * dx + gy * dy) =
        f (x0 + dx) (y0 + dy) - c := by ring
    rw [e1] at htri; linarith
  have htr_nn : 0 ≤ tr.ubOf := le_trans (abs_nonneg _) hdiff
  have htr_le : tr.ubOf ≤ ((Nat.sub tr.M B48.cO + tr.R : ℕ) : ℝ) / 2 ^ 48 := by
    have hS : (0 : ℝ) < 2 ^ 48 := by positivity
    rw [le_div_iff₀ hS]; unfold B48.ubOf B48.mid B48.rad
    simp only [Nat.sub_eq]
    rw [Nat.cast_add, natsub_cast_aff, cO48_cast_aff]
    have hnn : (0 : ℝ) ≤ ((B48.cO - tr.M : ℕ) : ℝ) := Nat.cast_nonneg _
    field_simp [hS.ne']; linarith
  have hc_in : |c - a.c.mid| ≤ a.c.rad := hc
  unfold Bin48 B48.mid B48.rad at hc_in ⊢
  simp only [Nat.add_eq]; rw [Nat.cast_add, add_div]
  have htri := abs_add_le (f (x0 + dx) (y0 + dy) - c) (c - ((a.c.M : ℝ) - 2 ^ 96) / 2 ^ 48)
  have e2 : (f (x0 + dx) (y0 + dy) - c) + (c - ((a.c.M : ℝ) - 2 ^ 96) / 2 ^ 48) =
      f (x0 + dx) (y0 + dy) - ((a.c.M : ℝ) - 2 ^ 96) / 2 ^ 48 := by ring
  rw [e2] at htri; linarith

theorem Aff2_add_sound {rx ry x0 y0 : ℝ} {a b : B48.Aff2} {f g : ℝ → ℝ → ℝ}
    (ha : Aff2Mem rx ry x0 y0 a f) (hb : Aff2Mem rx ry x0 y0 b g) :
    Aff2Mem rx ry x0 y0 (B48.Aff2.add a b) (fun x y => f x y + g x y) := by
  intro hok; unfold B48.Aff2.ok B48.Aff2.add at hok
  simp only [Bool.and_eq_true, B48_upperBall_ok] at hok
  have hc_ok := B48_ok_of_add hok.1.1; have hgx_ok := B48_ok_of_add hok.1.2
  have hgy_ok := B48_ok_of_add hok.2.1; have he_ok := B48_ok_of_add hok.2.2
  obtain ⟨ca, gxa, gya, ea, hca, hgxa, hgya, hea0, hea_le, hba⟩ := ha (by unfold B48.Aff2.ok; simp [hc_ok.1, hgx_ok.1, hgy_ok.1, he_ok.1])
  obtain ⟨cb, gxb, gyb, eb, hcb, hgxb, hgyb, heb0, heb_le, hbb⟩ := hb (by unfold B48.Aff2.ok; simp [hc_ok.2, hgx_ok.2, hgy_ok.2, he_ok.2])
  refine ⟨ca + cb, gxa + gxb, gya + gyb, ea + eb,
    Bmem48_add (Bmem48_of_Bin48 hca) (Bmem48_of_Bin48 hcb) hok.1.1,
    Bmem48_add (Bmem48_of_Bin48 hgxa) (Bmem48_of_Bin48 hgxb) hok.1.2,
    Bmem48_add (Bmem48_of_Bin48 hgya) (Bmem48_of_Bin48 hgyb) hok.2.1,
    by linarith, ?_, fun t ht dx dy hdx hdy => ?_⟩
  · rw [B48.Aff2.add, ubOf_upperBall]
    have hmem : Bmem48 (B48.add a.e b.e) (a.e.ubOf + b.e.ubOf) :=
      Bmem48_add (Bmem48_of_Bin48 ((Bin48_iff_Icc a.e a.e.ubOf).mpr ⟨by unfold B48.lbOf B48.ubOf B48.rad; linarith [show (0 : ℝ) ≤ (a.e.R : ℝ) / 2 ^ 48 by positivity], le_rfl⟩))
        (Bmem48_of_Bin48 ((Bin48_iff_Icc b.e b.e.ubOf).mpr ⟨by unfold B48.lbOf B48.ubOf B48.rad; linarith [show (0 : ℝ) ≤ (b.e.R : ℝ) / 2 ^ 48 by positivity], le_rfl⟩))
    linarith [ubOf_mono_mem hmem hok.2.2]
  · have h1 := hba t ht dx dy hdx hdy; have h2 := hbb t ht dx dy hdx hdy
    have htri := abs_add_le (f (x0 + t * dx) (y0 + t * dy) - (ca + t * (gxa * dx + gya * dy)))
      (g (x0 + t * dx) (y0 + t * dy) - (cb + t * (gxb * dx + gyb * dy)))
    have e1 : f (x0 + t * dx) (y0 + t * dy) + g (x0 + t * dx) (y0 + t * dy) -
        (ca + cb + t * ((gxa + gxb) * dx + (gya + gyb) * dy)) =
        (f (x0 + t * dx) (y0 + t * dy) - (ca + t * (gxa * dx + gya * dy))) +
        (g (x0 + t * dx) (y0 + t * dy) - (cb + t * (gxb * dx + gyb * dy))) := by ring
    rw [e1]; linarith

theorem Aff2_neg_sound {rx ry x0 y0 : ℝ} {a : B48.Aff2} {f : ℝ → ℝ → ℝ}
    (ha : Aff2Mem rx ry x0 y0 a f) :
    Aff2Mem rx ry x0 y0 (B48.Aff2.neg a) (fun x y => -(f x y)) := by
  intro hok; unfold B48.Aff2.ok B48.Aff2.neg at hok; simp only [Bool.and_eq_true] at hok
  obtain ⟨c, gx, gy, e, hc, hgx, hgy, he0, he_le, hba⟩ := ha (by unfold B48.Aff2.ok; simp [B48.neg] at hok ⊢; exact hok)
  refine ⟨-c, -gx, -gy, e,
    Bmem48_neg (Bmem48_of_Bin48 hc) hok.1.1,
    Bmem48_neg (Bmem48_of_Bin48 hgx) hok.1.2,
    Bmem48_neg (Bmem48_of_Bin48 hgy) hok.2.1,
    he0, he_le, fun t ht dx dy hdx hdy => ?_⟩
  have h1 := hba t ht dx dy hdx hdy
  have e1 : -f (x0 + t * dx) (y0 + t * dy) - (-c + t * (-gx * dx + -gy * dy)) =
      -(f (x0 + t * dx) (y0 + t * dy) - (c + t * (gx * dx + gy * dy))) := by ring
  rw [e1, abs_neg]; exact h1

theorem Aff2_sub_sound {rx ry x0 y0 : ℝ} {a b : B48.Aff2} {f g : ℝ → ℝ → ℝ}
    (ha : Aff2Mem rx ry x0 y0 a f) (hb : Aff2Mem rx ry x0 y0 b g) :
    Aff2Mem rx ry x0 y0 (B48.Aff2.sub a b) (fun x y => f x y - g x y) := by
  have h := Aff2_add_sound ha (Aff2_neg_sound hb)
  simpa [B48.Aff2.sub, sub_eq_add_neg] using h

theorem Aff2_addConst_sound {rx ry x0 y0 k : ℝ} {a : B48.Aff2} {kB : B48} {f : ℝ → ℝ → ℝ}
    (ha : Aff2Mem rx ry x0 y0 a f) (hk : Bmem48 kB k) :
    Aff2Mem rx ry x0 y0 (B48.Aff2.addConst a kB) (fun x y => f x y + k) := by
  intro hok; unfold B48.Aff2.ok at hok; unfold B48.Aff2.addConst at hok ⊢; simp only [Bool.and_eq_true] at hok
  have hc_ok := B48_ok_of_add hok.1.1
  obtain ⟨c, gx, gy, e, hc, hgx, hgy, he0, he_le, hba⟩ := ha (by unfold B48.Aff2.ok; simp [hc_ok.1, hok.1.2, hok.2.1, hok.2.2])
  refine ⟨c + k, gx, gy, e, Bmem48_add (Bmem48_of_Bin48 hc) hk hok.1.1, hgx, hgy, he0, he_le,
    fun t ht dx dy hdx hdy => ?_⟩
  have e1 : f (x0 + t * dx) (y0 + t * dy) + k - (c + k + t * (gx * dx + gy * dy)) =
      f (x0 + t * dx) (y0 + t * dy) - (c + t * (gx * dx + gy * dy)) := by ring
  rw [e1]; exact hba t ht dx dy hdx hdy

theorem Aff2_scale_sound {rx ry x0 y0 k : ℝ} {kB : B48} {a : B48.Aff2} {f : ℝ → ℝ → ℝ}
    (hk : Bmem48 kB k) (ha : Aff2Mem rx ry x0 y0 a f) :
    Aff2Mem rx ry x0 y0 (B48.Aff2.scale kB a) (fun x y => k * f x y) := by
  intro hok; unfold B48.Aff2.ok B48.Aff2.scale at hok; simp only [Bool.and_eq_true, B48_upperBall_ok] at hok
  have hc_ok := B48_ok_of_mul hok.1.1; have hgx_ok := B48_ok_of_mul hok.1.2
  have hgy_ok := B48_ok_of_mul hok.2.1; have he_ok := B48_ok_of_mul hok.2.2
  obtain ⟨c, gx, gy, e, hc, hgx, hgy, he0, he_le, hba⟩ := ha (by unfold B48.Aff2.ok; simp [hc_ok.2, hgx_ok.2, hgy_ok.2, he_ok.2])
  refine ⟨k * c, k * gx, k * gy, |k| * e,
    Bmem48_mul hk (Bmem48_of_Bin48 hc) hok.1.1,
    Bmem48_mul hk (Bmem48_of_Bin48 hgx) hok.1.2,
    Bmem48_mul hk (Bmem48_of_Bin48 hgy) hok.2.1,
    by positivity, ?_, fun t ht dx dy hdx hdy => ?_⟩
  · rw [B48.Aff2.scale, ubOf_upperBall]
    have hak := (B48.absMax_ge (hk hc_ok.1)).1
    have hmem : Bmem48 (B48.mul kB.absMax a.e) (kB.absMax.mid * a.e.ubOf) :=
      Bmem48_mul (Bmem48_absMax kB) (Bmem48_of_Bin48 ((Bin48_iff_Icc a.e a.e.ubOf).mpr ⟨by unfold B48.lbOf B48.ubOf B48.rad; linarith [show (0 : ℝ) ≤ (a.e.R : ℝ) / 2 ^ 48 by positivity], le_rfl⟩))
    have hub := ubOf_mono_mem hmem hok.2.2
    have hmul : |k| * e ≤ kB.absMax.mid * a.e.ubOf := mul_le_mul hak he_le he0 (le_trans (abs_nonneg k) hak)
    linarith
  · have h1 := hba t ht dx dy hdx hdy
    have e1 : k * f (x0 + t * dx) (y0 + t * dy) - (k * c + t * (k * gx * dx + k * gy * dy)) =
        k * (f (x0 + t * dx) (y0 + t * dy) - (c + t * (gx * dx + gy * dy))) := by ring
    rw [e1, abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg k)

theorem Aff2_mul_sound {rxB ryB : B48} {rx ry x0 y0 : ℝ} {a b : B48.Aff2} {f g : ℝ → ℝ → ℝ}
    (hrx : Bmem48 rxB rx) (hry : Bmem48 ryB ry) (hrx0 : 0 ≤ rx) (hry0 : 0 ≤ ry)
    (ha : Aff2Mem rx ry x0 y0 a f) (hb : Aff2Mem rx ry x0 y0 b g) :
    Aff2Mem rx ry x0 y0 (B48.Aff2.mul rxB ryB a b) (fun x y => f x y * g x y) := by
  intro hok; unfold B48.Aff2.ok B48.Aff2.mul at hok; simp only [Bool.and_eq_true, B48_upperBall_ok] at hok
  have hc_ok := B48_ok_of_mul hok.1.1
  have hgx_ok := B48_ok_of_add hok.1.2
  have hgy_ok := B48_ok_of_add hok.2.1
  have he_add := B48_ok_of_add hok.2.2
  have he_add1 := B48_ok_of_add he_add.1
  have ht1 := B48_ok_of_mul he_add1.1
  have ht2 := B48_ok_of_mul he_add1.2
  have ht3 := B48_ok_of_mul he_add.2
  have ha_ok : a.ok = true := by
    unfold B48.Aff2.ok; simp [hc_ok.1, (B48_ok_of_mul hgx_ok.2).2, (B48_ok_of_mul hgy_ok.2).2, ht1.1]
  have hb_ok : b.ok = true := by
    unfold B48.Aff2.ok; simp [hc_ok.2, (B48_ok_of_mul hgx_ok.1).2, (B48_ok_of_mul hgy_ok.1).2, ht2.1]
  obtain ⟨ca, gxa, gya, ea, hca, hgxa, hgya, hea0, hea_le, hba⟩ := ha ha_ok
  obtain ⟨cb, gxb, gyb, eb, hcb, hgxb, hgyb, heb0, heb_le, hbb⟩ := hb hb_ok
  set L1r := |gxa| * rx + |gya| * ry
  set L2r := |gxb| * rx + |gyb| * ry
  set enew := ea * (|cb| + L2r + eb) + eb * (|ca| + L1r) + L1r * L2r
  have hL1_nn : 0 ≤ L1r := by positivity
  have hL2_nn : 0 ≤ L2r := by positivity
  refine ⟨ca * cb, ca * gxb + cb * gxa, ca * gyb + cb * gya, enew,
    Bmem48_mul (Bmem48_of_Bin48 hca) (Bmem48_of_Bin48 hcb) hok.1.1,
    Bmem48_add (Bmem48_mul (Bmem48_of_Bin48 hca) (Bmem48_of_Bin48 hgxb))
      (Bmem48_mul (Bmem48_of_Bin48 hcb) (Bmem48_of_Bin48 hgxa)) hok.1.2,
    Bmem48_add (Bmem48_mul (Bmem48_of_Bin48 hca) (Bmem48_of_Bin48 hgyb))
      (Bmem48_mul (Bmem48_of_Bin48 hcb) (Bmem48_of_Bin48 hgya)) hok.2.1,
    by dsimp [enew]; positivity, ?_, fun t ht dx dy hdx hdy => ?_⟩
  · -- Bound `enew ≤ (Aff2.mul ...).e.ubOf`
    have hL1_ge := (linRad_ge hrx hry hrx0 hry0 hgxa hgya ht3.1).1
    have hL2_ge := (linRad_ge hrx hry hrx0 hry0 hgxb hgyb ht3.2).1
    have hca_ge := (B48.absMax_ge hca).1
    have hcb_ge := (B48.absMax_ge hcb).1
    have hL1_ub : Bmem48 (a.linRad rxB ryB) (a.linRad rxB ryB).ubOf :=
      Bmem48_of_Bin48 ((Bin48_iff_Icc _ _).mpr ⟨by unfold B48.lbOf B48.ubOf B48.rad; linarith [show (0 : ℝ) ≤ ((a.linRad rxB ryB).R : ℝ) / 2 ^ 48 by positivity], le_rfl⟩)
    have hL2_ub : Bmem48 (b.linRad rxB ryB) (b.linRad rxB ryB).ubOf :=
      Bmem48_of_Bin48 ((Bin48_iff_Icc _ _).mpr ⟨by unfold B48.lbOf B48.ubOf B48.rad; linarith [show (0 : ℝ) ≤ ((b.linRad rxB ryB).R : ℝ) / 2 ^ 48 by positivity], le_rfl⟩)
    have hae_ub : Bmem48 a.e a.e.ubOf :=
      Bmem48_of_Bin48 ((Bin48_iff_Icc _ _).mpr ⟨by unfold B48.lbOf B48.ubOf B48.rad; linarith [show (0 : ℝ) ≤ (a.e.R : ℝ) / 2 ^ 48 by positivity], le_rfl⟩)
    have hbe_ub : Bmem48 b.e b.e.ubOf :=
      Bmem48_of_Bin48 ((Bin48_iff_Icc _ _).mpr ⟨by unfold B48.lbOf B48.ubOf B48.rad; linarith [show (0 : ℝ) ≤ (b.e.R : ℝ) / 2 ^ 48 by positivity], le_rfl⟩)
    have hsum_mem := Bmem48_add (Bmem48_add
      (Bmem48_mul hae_ub (Bmem48_add (Bmem48_absMax b.c) (Bmem48_add hL2_ub hbe_ub)))
      (Bmem48_mul hbe_ub (Bmem48_add (Bmem48_absMax a.c) hL1_ub)))
      (Bmem48_mul hL1_ub hL2_ub)
    have hub := ubOf_mono_mem hsum_mem hok.2.2
    rw [B48.Aff2.mul, ubOf_upperBall]
    have hm1 : ea * (|cb| + L2r + eb) ≤ a.e.ubOf * (b.c.absMax.mid + (b.linRad rxB ryB).ubOf + b.e.ubOf) :=
      mul_le_mul hea_le (by linarith) (by positivity) (le_trans hea0 hea_le)
    have hm2 : eb * (|ca| + L1r) ≤ b.e.ubOf * (a.c.absMax.mid + (a.linRad rxB ryB).ubOf) :=
      mul_le_mul heb_le (by linarith) (by positivity) (le_trans heb0 heb_le)
    have hm3 : L1r * L2r ≤ (a.linRad rxB ryB).ubOf * (b.linRad rxB ryB).ubOf :=
      mul_le_mul hL1_ge hL2_ge hL2_nn (le_trans hL1_nn hL1_ge)
    dsimp [enew]; linarith
  · -- Pointwise affine product remainder bound:
    set l1 := gxa * dx + gya * dy
    set l2 := gxb * dx + gyb * dy
    set δ1 := f (x0 + t * dx) (y0 + t * dy) - (ca + t * l1)
    set δ2 := g (x0 + t * dx) (y0 + t * dy) - (cb + t * l2)
    have hδ1 : |δ1| ≤ ea := hba t ht dx dy hdx hdy
    have hδ2 : |δ2| ≤ eb := hbb t ht dx dy hdx hdy
    have hl1 : |l1| ≤ L1r := by
      have := abs_add_le (gxa * dx) (gya * dy); rw [abs_mul, abs_mul] at this
      nlinarith [mul_le_mul_of_nonneg_left hdx (abs_nonneg gxa), mul_le_mul_of_nonneg_left hdy (abs_nonneg gya)]
    have hl2 : |l2| ≤ L2r := by
      have := abs_add_le (gxb * dx) (gyb * dy); rw [abs_mul, abs_mul] at this
      nlinarith [mul_le_mul_of_nonneg_left hdx (abs_nonneg gxb), mul_le_mul_of_nonneg_left hdy (abs_nonneg gyb)]
    have htl1 : |t * l1| ≤ L1r := by
      rw [abs_mul, abs_of_nonneg ht.1]; nlinarith [ht.2, abs_nonneg l1]
    have htl2 : |t * l2| ≤ L2r := by
      rw [abs_mul, abs_of_nonneg ht.1]; nlinarith [ht.2, abs_nonneg l2]
    have hf_eq : f (x0 + t * dx) (y0 + t * dy) = ca + t * l1 + δ1 := by dsimp [δ1]; ring
    have hg_eq : g (x0 + t * dx) (y0 + t * dy) = cb + t * l2 + δ2 := by dsimp [δ2]; ring
    have hdecomp : f (x0 + t * dx) (y0 + t * dy) * g (x0 + t * dx) (y0 + t * dy) -
        (ca * cb + t * ((ca * gxb + cb * gxa) * dx + (ca * gyb + cb * gya) * dy)) =
        δ1 * (cb + t * l2 + δ2) + δ2 * (ca + t * l1) + (t * l1) * (t * l2) := by
      rw [hf_eq, hg_eq]; dsimp [l1, l2]; ring
    rw [hdecomp]
    have htri := le_trans (abs_add_le (δ1 * (cb + t * l2 + δ2) + δ2 * (ca + t * l1)) ((t * l1) * (t * l2)))
      (add_le_add (abs_add_le (δ1 * (cb + t * l2 + δ2)) (δ2 * (ca + t * l1))) le_rfl)
    have hA : |δ1 * (cb + t * l2 + δ2)| ≤ ea * (|cb| + L2r + eb) := by
      rw [abs_mul]
      have hB : |cb + t * l2 + δ2| ≤ |cb| + L2r + eb := by
        have := le_trans (abs_add_le (cb + t * l2) δ2) (add_le_add (abs_add_le cb (t * l2)) le_rfl); linarith
      exact mul_le_mul hδ1 hB (abs_nonneg _) hea0
    have hB : |δ2 * (ca + t * l1)| ≤ eb * (|ca| + L1r) := by
      rw [abs_mul]
      have hC : |ca + t * l1| ≤ |ca| + L1r := le_trans (abs_add_le ca (t * l1)) (by linarith)
      exact mul_le_mul hδ2 hC (abs_nonneg _) heb0
    have hC : |(t * l1) * (t * l2)| ≤ L1r * L2r := by
      rw [abs_mul]; exact mul_le_mul htl1 htl2 (abs_nonneg _) hL1_nn
    dsimp [enew]; linarith

theorem Aff2_sq_sound {rxB ryB : B48} {rx ry x0 y0 : ℝ} {a : B48.Aff2} {f : ℝ → ℝ → ℝ}
    (hrx : Bmem48 rxB rx) (hry : Bmem48 ryB ry) (hrx0 : 0 ≤ rx) (hry0 : 0 ≤ ry)
    (ha : Aff2Mem rx ry x0 y0 a f) :
    Aff2Mem rx ry x0 y0 (B48.Aff2.sq rxB ryB a) (fun x y => (f x y) ^ 2) := by
  intro hok; unfold B48.Aff2.ok B48.Aff2.sq at hok; simp only [Bool.and_eq_true, B48_upperBall_ok] at hok
  have hgx_ok := B48_ok_of_mul hok.1.2
  have hgy_ok := B48_ok_of_mul hok.2.1
  have he_add := B48_ok_of_add hok.2.2
  have ht1 := B48_ok_of_mul he_add.1
  have hR_ok : (a.totRad rxB ryB).ok = true := by
    have hsq := he_add.2; rwa [B48_sq_ok] at hsq
  have ha_ok : a.ok = true := by
    have hsc_ok : a.c.ok = true := by have h := hgx_ok.1; rwa [B48_scalePow2_ok] at h
    unfold B48.Aff2.ok; simp [hsc_ok, hgx_ok.2, hgy_ok.2, ht1.2]
  obtain ⟨c, gx, gy, e, hc, hgx, hgy, he0, he_le, hba⟩ := ha ha_ok
  set L := |gx| * rx + |gy| * ry
  set R := L + e
  set enew := |2 * c| * e + R ^ 2
  have hL0 : 0 ≤ L := by positivity
  have hR0 : 0 ≤ R := by linarith
  have h2c : Bmem48 (B48.scalePow2 a.c 1) (2 * c) := by
    have := Bmem48_scalePow2 (Bmem48_of_Bin48 hc) 1
    rwa [show c * (2 : ℝ) ^ (1 : ℤ) = 2 * c by norm_num; ring] at this
  refine ⟨c ^ 2, 2 * c * gx, 2 * c * gy, enew,
    Bmem48_sq (Bmem48_of_Bin48 hc) hok.1.1,
    Bmem48_mul h2c (Bmem48_of_Bin48 hgx) hok.1.2,
    Bmem48_mul h2c (Bmem48_of_Bin48 hgy) hok.2.1,
    by dsimp [enew]; positivity, ?_, fun t ht dx dy hdx hdy => ?_⟩
  · have hR_ge := totRad_ge hrx hry hrx0 hry0 hgx hgy he_le hR_ok
    have h2c_ge := (B48.absMax_ge (h2c hgx_ok.1)).1
    have hae_ub : Bmem48 a.e a.e.ubOf :=
      Bmem48_of_Bin48 ((Bin48_iff_Icc _ _).mpr ⟨by unfold B48.lbOf B48.ubOf B48.rad; linarith [show (0 : ℝ) ≤ (a.e.R : ℝ) / 2 ^ 48 by positivity], le_rfl⟩)
    set RB := B48.upperBall (B48.add (a.linRad rxB ryB) a.e)
    have hRB_mem : Bmem48 RB RB.ubOf :=
      Bmem48_of_Bin48 ((Bin48_iff_Icc _ _).mpr ⟨by unfold B48.lbOf B48.ubOf B48.rad; linarith [show (0 : ℝ) ≤ (RB.R : ℝ) / 2 ^ 48 by positivity], le_rfl⟩)
    have hsum := Bmem48_add (Bmem48_mul (Bmem48_absMax (B48.scalePow2 a.c 1)) hae_ub) (Bmem48_sq hRB_mem)
    have hub := ubOf_mono_mem hsum hok.2.2
    rw [B48.Aff2.sq, ubOf_upperBall]
    have hR_le_RB : R ≤ RB.ubOf := by dsimp [RB, R, L]; exact hR_ge
    have hm1 : |2 * c| * e ≤ (B48.scalePow2 a.c 1).absMax.mid * a.e.ubOf :=
      mul_le_mul h2c_ge he_le he0 (le_trans (abs_nonneg _) h2c_ge)
    have hm2 : R ^ 2 ≤ RB.ubOf ^ 2 := pow_le_pow_left₀ hR0 hR_le_RB 2
    dsimp [enew]; linarith
  · set l := gx * dx + gy * dy
    set δ := f (x0 + t * dx) (y0 + t * dy) - (c + t * l)
    have hδ : |δ| ≤ e := hba t ht dx dy hdx hdy
    have hl : |l| ≤ L := by
      have := abs_add_le (gx * dx) (gy * dy); rw [abs_mul, abs_mul] at this
      nlinarith [mul_le_mul_of_nonneg_left hdx (abs_nonneg gx), mul_le_mul_of_nonneg_left hdy (abs_nonneg gy)]
    have htl : |t * l| ≤ L := by rw [abs_mul, abs_of_nonneg ht.1]; nlinarith [ht.2, abs_nonneg l]
    have htlδ : |t * l + δ| ≤ R := le_trans (abs_add_le _ _) (by linarith)
    have hf_eq : f (x0 + t * dx) (y0 + t * dy) = c + t * l + δ := by dsimp [δ]; ring
    have hdecomp : (f (x0 + t * dx) (y0 + t * dy)) ^ 2 - (c ^ 2 + t * (2 * c * gx * dx + 2 * c * gy * dy)) =
        (2 * c) * δ + (t * l + δ) ^ 2 := by rw [hf_eq]; dsimp [l]; ring
    rw [hdecomp]
    have htri := abs_add_le ((2 * c) * δ) ((t * l + δ) ^ 2)
    rw [abs_mul, abs_sq] at htri
    have h1 : |2 * c| * |δ| ≤ |2 * c| * e := mul_le_mul_of_nonneg_left hδ (abs_nonneg _)
    have h2 : |t * l + δ| ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg _) htlδ 2
    rw [sq_abs] at h2
    dsimp [enew]; linarith

theorem Aff2_inv_sound {rxB ryB : B48} {rx ry x0 y0 : ℝ} {a : B48.Aff2} {f : ℝ → ℝ → ℝ}
    (hrx : Bmem48 rxB rx) (hry : Bmem48 ryB ry) (hrx0 : 0 ≤ rx) (hry0 : 0 ≤ ry)
    (ha : Aff2Mem rx ry x0 y0 a f) :
    Aff2Mem rx ry x0 y0 (B48.Aff2.inv rxB ryB a) (fun x y => (f x y)⁻¹) := by
  intro hok; unfold B48.Aff2.inv at hok ⊢; unfold B48.Aff2.ok at hok; dsimp only at hok ⊢
  set R := a.totRad rxB ryB
  set absCLo : B48 := ⟨Nat.add B48.cO (Nat.sub a.c.am a.c.R), 0, a.c.ok⟩
  set lo := B48.sub absCLo R
  cases hpos : B48.pos lo with
  | false => simp [hpos] at hok
  | true =>
    simp only [hpos, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    simp only [Bool.and_eq_true, B48_upperBall_ok] at hok
    have hlo_ok : lo.ok = true := by unfold B48.pos at hpos; simp only [Bool.and_eq_true] at hpos; exact hpos.1
    have hlo_sub : absCLo.ok = true ∧ R.ok = true := by
      have := hlo_ok; rw [B48_sub_ok, Bool.and_eq_true] at this; exact this
    have hR_ok : R.ok = true := hlo_sub.2
    have hgx_ok := B48_ok_of_mul hok.1.2
    have hgy_ok := B48_ok_of_mul hok.2.1
    have he_add := B48_ok_of_add hok.2.2
    have ha_ok : a.ok = true := by
      have hc_ok : a.c.ok = true := hlo_sub.1
      unfold B48.Aff2.ok; simp [hc_ok, hgx_ok.2, hgy_ok.2, (B48_ok_of_mul he_add.1).2]
    obtain ⟨c, gx, gy, e, hc, hgx, hgy, he0, he_le, hba⟩ := ha ha_ok
    have hR_ge := totRad_ge hrx hry hrx0 hry0 hgx hgy he_le hR_ok
    have habsCLo : absCLo.mid ≤ |c| ∧ Bmem48 absCLo absCLo.mid := by
      refine ⟨?_, fun _ => by unfold Bin48 B48.rad absCLo; simp⟩
      have hsc := (Bin48_iff_scaled a.c c).mp hc
      have hS : (0 : ℝ) < 2 ^ 48 := by positivity
      unfold B48.mid absCLo; simp only [Nat.add_eq, Nat.sub_eq]
      rw [Nat.cast_add, cO48_cast_aff, add_sub_cancel_left, div_le_iff₀ hS]
      rcases le_total a.c.am a.c.R with h | h
      · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]; positivity
      · rw [Nat.cast_sub h]
        have ham : (a.c.am : ℝ) = |(a.c.M : ℝ) - 2 ^ 96| := by
          unfold B48.am; simp only [Nat.add_eq, Nat.sub_eq]
          rcases le_total a.c.M B48.cO with hm | hm
          · have hm' : (a.c.M : ℝ) ≤ 2 ^ 96 := by rw [← cO48_cast_aff]; exact_mod_cast hm
            rw [Nat.sub_eq_zero_of_le hm, zero_add, Nat.cast_sub hm, cO48_cast_aff, abs_of_nonpos (by linarith)]; ring
          · have hm' : (2 : ℝ) ^ 96 ≤ (a.c.M : ℝ) := by rw [← cO48_cast_aff]; exact_mod_cast hm
            rw [Nat.sub_eq_zero_of_le hm, add_zero, Nat.cast_sub hm, cO48_cast_aff, abs_of_nonneg (by linarith)]
        have htri := abs_sub_abs_le_abs_sub ((a.c.M : ℝ) - 2 ^ 96) (c * 2 ^ 48)
        rw [abs_sub_comm ((a.c.M : ℝ) - 2 ^ 96) (c * 2 ^ 48), abs_mul, abs_of_pos hS] at htri; linarith
    have hR_mem : Bmem48 R R.ubOf :=
      Bmem48_of_Bin48 ((Bin48_iff_Icc _ _).mpr ⟨by unfold B48.lbOf B48.ubOf B48.rad; linarith [show (0 : ℝ) ≤ (R.R : ℝ) / 2 ^ 48 by positivity], le_rfl⟩)
    set lo_r := absCLo.mid - R.ubOf
    have hlo_mem : Bmem48 lo lo_r := Bmem48_sub habsCLo.2 hR_mem
    have hlo_pos : 0 < lo_r := B48.pos_sound hpos hlo_mem
    set d1 := -(c⁻¹ ^ 2)
    set enew := |d1| * e + R.ubOf ^ 2 / lo_r ^ 3
    have hR_nn : 0 ≤ R.ubOf := le_trans (by positivity : 0 ≤ |gx| * rx + |gy| * ry + e) hR_ge
    have hd1B : Bmem48 (B48.neg (B48.sq (B48.inv a.c))) d1 := Bmem48_neg (Bmem48_sq (Bmem48_inv (Bmem48_of_Bin48 hc)))
    refine ⟨c⁻¹, d1 * gx, d1 * gy, enew,
      Bmem48_inv (Bmem48_of_Bin48 hc) hok.1.1,
      Bmem48_mul hd1B (Bmem48_of_Bin48 hgx) hok.1.2,
      Bmem48_mul hd1B (Bmem48_of_Bin48 hgy) hok.2.1,
      add_nonneg (mul_nonneg (abs_nonneg _) he0) (div_nonneg (sq_nonneg _) (pow_nonneg hlo_pos.le 3)),
      ?_, fun t ht dx dy hdx hdy => ?_⟩
    · rw [ubOf_upperBall]
      have hd1_ge := (B48.absMax_ge (hd1B hgx_ok.1)).1
      have hae_ub : Bmem48 a.e a.e.ubOf :=
        Bmem48_of_Bin48 ((Bin48_iff_Icc _ _).mpr ⟨by unfold B48.lbOf B48.ubOf B48.rad; linarith [show (0 : ℝ) ≤ (a.e.R : ℝ) / 2 ^ 48 by positivity], le_rfl⟩)
      have hlo3_mem : Bmem48 (B48.mul (B48.sq lo) lo) (lo_r ^ 3) := by
        have := Bmem48_mul (Bmem48_sq hlo_mem) hlo_mem; rwa [show lo_r ^ 2 * lo_r = lo_r ^ 3 by ring] at this
      have hsum := Bmem48_add (Bmem48_mul (Bmem48_absMax (B48.neg (B48.sq (B48.inv a.c)))) hae_ub)
        (Bmem48_div (Bmem48_sq hR_mem) hlo3_mem)
      have hub := ubOf_mono_mem hsum hok.2.2
      have hm1 : |d1| * e ≤ (B48.neg (B48.sq (B48.inv a.c))).absMax.mid * a.e.ubOf :=
        mul_le_mul hd1_ge he_le he0 (le_trans (abs_nonneg _) hd1_ge)
      dsimp [enew]; linarith
    · -- Taylor-2 bound on `φ(z) = z⁻¹`, `φ'(z) = -z⁻²`, `φ''(z) = 2 z⁻³`:
      set l := gx * dx + gy * dy
      set y := f (x0 + t * dx) (y0 + t * dy)
      set δ := y - (c + t * l)
      have hδ : |δ| ≤ e := hba t ht dx dy hdx hdy
      have htl : |t * l| ≤ |gx| * rx + |gy| * ry := by
        rw [abs_mul, abs_of_nonneg ht.1]
        have hl : |l| ≤ |gx| * rx + |gy| * ry := by
          have := abs_add_le (gx * dx) (gy * dy); rw [abs_mul, abs_mul] at this
          nlinarith [mul_le_mul_of_nonneg_left hdx (abs_nonneg gx), mul_le_mul_of_nonneg_left hdy (abs_nonneg gy)]
        nlinarith [ht.2, abs_nonneg l]
      have hyc : |y - c| ≤ R.ubOf := by
        have e1 : y - c = t * l + δ := by dsimp [δ]; ring
        rw [e1]; exact le_trans (abs_add_le _ _) (by linarith)
      have hne0 : ∀ z ∈ Icc (c - R.ubOf) (c + R.ubOf), lo_r ≤ |z| ∧ z ≠ 0 := fun z hz => by
        have hzc : |z - c| ≤ R.ubOf := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
        have htri := abs_sub_abs_le_abs_sub c z
        rw [abs_sub_comm] at htri
        have hge : lo_r ≤ |z| := by linarith [habsCLo.1]
        exact ⟨hge, abs_pos.mp (lt_of_lt_of_le hlo_pos hge)⟩
      have ht2 := taylor2_unary_bound (φ := fun z => z⁻¹) (φ' := fun z => -(z ^ 2)⁻¹)
        (φ'' := fun z => 2 / z ^ 3) (M2 := 2 / lo_r ^ 3) hyc
        (fun z hz => hasDerivAt_inv (hne0 z hz).2)
        (fun z hz => by
          have hz0 := (hne0 z hz).2
          have h1 := ((hasDerivAt_pow 2 z).inv (pow_ne_zero 2 hz0)).neg
          exact h1.congr_deriv (by simp only [Nat.cast_ofNat]; field_simp [hz0]; ring))
        (fun z hz => by
          have hge := (hne0 z hz).1
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
          exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hlo_pos 3) (pow_le_pow_left₀ hlo_pos.le hge 3))
      have hd1_eq : -(c ^ 2)⁻¹ = d1 := by dsimp [d1]; rw [inv_pow]
      rw [hd1_eq] at ht2
      have hdecomp : y⁻¹ - (c⁻¹ + t * (d1 * gx * dx + d1 * gy * dy)) =
          (y⁻¹ - (c⁻¹ + d1 * (y - c))) + d1 * δ := by dsimp [δ, l]; ring
      rw [hdecomp]
      have htri := abs_add_le (y⁻¹ - (c⁻¹ + d1 * (y - c))) (d1 * δ)
      rw [abs_mul] at htri
      have h1 : |d1| * |δ| ≤ |d1| * e := mul_le_mul_of_nonneg_left hδ (abs_nonneg _)
      have h2 : (1 / 2) * (2 / lo_r ^ 3) * R.ubOf ^ 2 = R.ubOf ^ 2 / lo_r ^ 3 := by ring
      dsimp [enew]; linarith

theorem Aff2_sqrt_sound {rxB ryB : B48} {rx ry x0 y0 : ℝ} {a : B48.Aff2} {f : ℝ → ℝ → ℝ}
    (hrx : Bmem48 rxB rx) (hry : Bmem48 ryB ry) (hrx0 : 0 ≤ rx) (hry0 : 0 ≤ ry)
    (ha : Aff2Mem rx ry x0 y0 a f) :
    Aff2Mem rx ry x0 y0 (B48.Aff2.sqrt rxB ryB a) (fun x y => Real.sqrt (f x y)) := by
  intro hok; unfold B48.Aff2.ok B48.Aff2.sqrt at hok; dsimp only at hok
  set R := a.totRad rxB ryB
  set lo := B48.sub a.c.lowerBall R
  cases hpos : B48.pos lo with
  | false => simp [hpos] at hok
  | true =>
    simp only [hpos, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, B48_upperBall_ok] at hok
    have hlo_ok : lo.ok = true := by unfold B48.pos at hpos; simp only [Bool.and_eq_true] at hpos; exact hpos.1
    have hlo_sub : a.c.ok = true ∧ R.ok = true := by
      have := hlo_ok; rw [B48_sub_ok, B48_lowerBall_ok, Bool.and_eq_true] at this; exact this
    have hR_ok : R.ok = true := hlo_sub.2
    have hgx_ok := B48_ok_of_mul hok.1.2
    have hgy_ok := B48_ok_of_mul hok.2.1
    have he_add := B48_ok_of_add hok.2.2
    have ha_ok : a.ok = true := by
      unfold B48.Aff2.ok; simp [hlo_sub.1, hgx_ok.2, hgy_ok.2, (B48_ok_of_mul he_add.1).2]
    obtain ⟨c, gx, gy, e, hc, hgx, hgy, he0, he_le, hba⟩ := ha ha_ok
    have hR_ge := totRad_ge hrx hry hrx0 hry0 hgx hgy he_le hR_ok
    have hc_lb : a.c.lbOf ≤ c := ((Bin48_iff_Icc a.c c).mp hc).1
    have hR_mem : Bmem48 R R.ubOf :=
      Bmem48_of_Bin48 ((Bin48_iff_Icc _ _).mpr ⟨by unfold B48.lbOf B48.ubOf B48.rad; linarith [show (0 : ℝ) ≤ (R.R : ℝ) / 2 ^ 48 by positivity], le_rfl⟩)
    set lo_r := a.c.lbOf - R.ubOf
    have hlo_mem : Bmem48 lo lo_r := Bmem48_sub (Bmem48_lowerBall a.c) hR_mem
    have hlo_pos : 0 < lo_r := B48.pos_sound hpos hlo_mem
    have hR_nn : 0 ≤ R.ubOf := le_trans (by positivity : 0 ≤ |gx| * rx + |gy| * ry + e) hR_ge
    set d1 := (2 * Real.sqrt c)⁻¹
    set enew := |d1| * e + R.ubOf ^ 2 / (8 * (lo_r * Real.sqrt lo_r))
    have hd1B : Bmem48 (B48.inv (B48.scalePow2 (B48.sqrt a.c) 1)) d1 := by
      apply Bmem48_inv
      have := Bmem48_scalePow2 (Bmem48_sqrt (Bmem48_of_Bin48 hc)) 1
      rwa [show Real.sqrt c * (2 : ℝ) ^ (1 : ℤ) = 2 * Real.sqrt c by norm_num; ring] at this
    unfold B48.Aff2.sqrt; dsimp only; rw [show B48.pos (B48.sub a.c.lowerBall (a.totRad rxB ryB)) = true from hpos]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨Real.sqrt c, d1 * gx, d1 * gy, enew,
      Bmem48_sqrt (Bmem48_of_Bin48 hc) hok.1.1,
      Bmem48_mul hd1B (Bmem48_of_Bin48 hgx) hok.1.2,
      Bmem48_mul hd1B (Bmem48_of_Bin48 hgy) hok.2.1,
      by dsimp [enew]; positivity, ?_, fun t ht dx dy hdx hdy => ?_⟩
    · rw [ubOf_upperBall]
      have hd1_ge := (B48.absMax_ge (hd1B hgx_ok.1)).1
      have hae_ub : Bmem48 a.e a.e.ubOf :=
        Bmem48_of_Bin48 ((Bin48_iff_Icc _ _).mpr ⟨by unfold B48.lbOf B48.ubOf B48.rad; linarith [show (0 : ℝ) ≤ (a.e.R : ℝ) / 2 ^ 48 by positivity], le_rfl⟩)
      have hden_mem : Bmem48 (B48.scalePow2 (B48.mul lo (B48.sqrt lo)) 3) (8 * (lo_r * Real.sqrt lo_r)) := by
        have := Bmem48_scalePow2 (Bmem48_mul hlo_mem (Bmem48_sqrt hlo_mem)) 3
        rwa [show lo_r * Real.sqrt lo_r * (2 : ℝ) ^ (3 : ℤ) = 8 * (lo_r * Real.sqrt lo_r) by norm_num; ring] at this
      have hsum := Bmem48_add (Bmem48_mul (Bmem48_absMax (B48.inv (B48.scalePow2 (B48.sqrt a.c) 1))) hae_ub)
        (Bmem48_div (Bmem48_sq hR_mem) hden_mem)
      have hub := ubOf_mono_mem hsum hok.2.2
      have hm1 : |d1| * e ≤ (B48.inv (B48.scalePow2 (B48.sqrt a.c) 1)).absMax.mid * a.e.ubOf :=
        mul_le_mul hd1_ge he_le he0 (le_trans (abs_nonneg _) hd1_ge)
      dsimp [enew]; linarith
    · set l := gx * dx + gy * dy
      set y := f (x0 + t * dx) (y0 + t * dy)
      set δ := y - (c + t * l)
      have hδ : |δ| ≤ e := hba t ht dx dy hdx hdy
      have htl : |t * l| ≤ |gx| * rx + |gy| * ry := by
        rw [abs_mul, abs_of_nonneg ht.1]
        have hl : |l| ≤ |gx| * rx + |gy| * ry := by
          have := abs_add_le (gx * dx) (gy * dy); rw [abs_mul, abs_mul] at this
          nlinarith [mul_le_mul_of_nonneg_left hdx (abs_nonneg gx), mul_le_mul_of_nonneg_left hdy (abs_nonneg gy)]
        nlinarith [ht.2, abs_nonneg l]
      have hyc : |y - c| ≤ R.ubOf := by
        have e1 : y - c = t * l + δ := by dsimp [δ]; ring
        rw [e1]; exact le_trans (abs_add_le _ _) (by linarith)
      have hz_pos : ∀ z ∈ Icc (c - R.ubOf) (c + R.ubOf), lo_r ≤ z ∧ 0 < z := fun z hz =>
        ⟨by linarith [hz.1, hc_lb], by linarith [hz.1, hc_lb, hlo_pos]⟩
      have ht2 := taylor2_unary_bound (φ := Real.sqrt) (φ' := fun z => (2 * Real.sqrt z)⁻¹)
        (φ'' := fun z => -(1 / (4 * (z * Real.sqrt z)))) (M2 := 1 / (4 * (lo_r * Real.sqrt lo_r))) hyc
        (fun z hz => (Real.hasDerivAt_sqrt (hz_pos z hz).2.ne').congr_deriv (by rw [one_div]))
        (fun z hz => by
          have hzp := (hz_pos z hz).2
          have hsqp : 0 < Real.sqrt z := Real.sqrt_pos.mpr hzp
          have h1 := ((Real.hasDerivAt_sqrt hzp.ne').const_mul 2).inv (by positivity)
          have hsq : Real.sqrt z * Real.sqrt z = z := Real.mul_self_sqrt hzp.le
          exact h1.congr_deriv (by field_simp [hsqp.ne', hzp.ne']; nlinarith [hsq]))
        (fun z hz => by
          have hge := (hz_pos z hz).1
          have hzp := (hz_pos z hz).2
          rw [abs_neg, abs_of_pos (by positivity)]
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul_of_nonneg_left (mul_le_mul hge (Real.sqrt_le_sqrt hge) (Real.sqrt_nonneg _) hzp.le) (by norm_num)))
      have hdecomp : Real.sqrt y - (Real.sqrt c + t * (d1 * gx * dx + d1 * gy * dy)) =
          (Real.sqrt y - (Real.sqrt c + d1 * (y - c))) + d1 * δ := by dsimp [δ, l]; ring
      rw [hdecomp]
      have htri := abs_add_le (Real.sqrt y - (Real.sqrt c + d1 * (y - c))) (d1 * δ); rw [abs_mul] at htri
      have h1 : |d1| * |δ| ≤ |d1| * e := mul_le_mul_of_nonneg_left hδ (abs_nonneg _)
      have h2 : (1 / 2) * (1 / (4 * (lo_r * Real.sqrt lo_r))) * R.ubOf ^ 2 =
          R.ubOf ^ 2 / (8 * (lo_r * Real.sqrt lo_r)) := by ring
      dsimp [enew]; linarith

theorem Aff2_exp_sound {rxB ryB : B48} {rx ry x0 y0 : ℝ} {a : B48.Aff2} {f : ℝ → ℝ → ℝ}
    (hrx : Bmem48 rxB rx) (hry : Bmem48 ryB ry) (hrx0 : 0 ≤ rx) (hry0 : 0 ≤ ry)
    (ha : Aff2Mem rx ry x0 y0 a f) :
    Aff2Mem rx ry x0 y0 (B48.Aff2.exp rxB ryB a) (fun x y => Real.exp (f x y)) := by
  intro hok; unfold B48.Aff2.ok B48.Aff2.exp at hok; simp only [Bool.and_eq_true, B48_upperBall_ok] at hok
  set R := a.totRad rxB ryB
  have hgx_ok := B48_ok_of_mul hok.1.2
  have hgy_ok := B48_ok_of_mul hok.2.1
  have he_add := B48_ok_of_add hok.2.2
  have he_t1 := B48_ok_of_mul he_add.1
  have he_t2_sc : (B48.mul (B48.exp (B48.add a.c.upperBall R)) (B48.sq R)).ok = true := by
    have h := he_add.2; rwa [B48_scalePow2_ok] at h
  have he_t2 := B48_ok_of_mul he_t2_sc
  have hR_ok : R.ok = true := by have hsq := he_t2.2; rwa [B48_sq_ok] at hsq
  have ha_ok : a.ok = true := by
    have hc_ok : a.c.ok = true := by
      have h := hok.1.1; unfold B48.exp at h; cases hc' : a.c.ok <;> simp [hc'] at h; rfl
    unfold B48.Aff2.ok; simp [hc_ok, hgx_ok.2, hgy_ok.2, he_t1.2]
  obtain ⟨c, gx, gy, e, hc, hgx, hgy, he0, he_le, hba⟩ := ha ha_ok
  have hR_ge := totRad_ge hrx hry hrx0 hry0 hgx hgy he_le hR_ok
  have hR_nn : 0 ≤ R.ubOf := le_trans (by positivity : 0 ≤ |gx| * rx + |gy| * ry + e) hR_ge
  have hc_ub : c ≤ a.c.ubOf := ((Bin48_iff_Icc a.c c).mp hc).2
  set ec := Real.exp c
  set eHi := Real.exp (a.c.ubOf + R.ubOf)
  set enew := |ec| * e + (1 / 2) * eHi * R.ubOf ^ 2
  have hecB : Bmem48 (B48.exp a.c) ec := Bmem48_exp (Bmem48_of_Bin48 hc)
  refine ⟨ec, ec * gx, ec * gy, enew,
    hecB hok.1.1,
    Bmem48_mul hecB (Bmem48_of_Bin48 hgx) hok.1.2,
    Bmem48_mul hecB (Bmem48_of_Bin48 hgy) hok.2.1,
    by dsimp [enew, ec, eHi]; positivity, ?_, fun t ht dx dy hdx hdy => ?_⟩
  · rw [B48.Aff2.exp, ubOf_upperBall]
    have hec_ge := (B48.absMax_ge (hecB hgx_ok.1)).1
    have hae_ub : Bmem48 a.e a.e.ubOf :=
      Bmem48_of_Bin48 ((Bin48_iff_Icc _ _).mpr ⟨by unfold B48.lbOf B48.ubOf B48.rad; linarith [show (0 : ℝ) ≤ (a.e.R : ℝ) / 2 ^ 48 by positivity], le_rfl⟩)
    have hR_mem : Bmem48 R R.ubOf :=
      Bmem48_of_Bin48 ((Bin48_iff_Icc _ _).mpr ⟨by unfold B48.lbOf B48.ubOf B48.rad; linarith [show (0 : ℝ) ≤ (R.R : ℝ) / 2 ^ 48 by positivity], le_rfl⟩)
    have heHiB : Bmem48 (B48.exp (B48.add a.c.upperBall R)) eHi :=
      Bmem48_exp (Bmem48_add (Bmem48_upperBall a.c) hR_mem)
    have hremB : Bmem48 (B48.scalePow2 (B48.mul (B48.exp (B48.add a.c.upperBall R)) (B48.sq R)) (-1))
        ((1 / 2) * eHi * R.ubOf ^ 2) := by
      have := Bmem48_scalePow2 (Bmem48_mul heHiB (Bmem48_sq hR_mem)) (-1)
      rwa [show eHi * R.ubOf ^ 2 * (2 : ℝ) ^ (-1 : ℤ) = (1 / 2) * eHi * R.ubOf ^ 2 by norm_num; ring] at this
    have hsum := Bmem48_add (Bmem48_mul (Bmem48_absMax (B48.exp a.c)) hae_ub) hremB
    have hub := ubOf_mono_mem hsum hok.2.2
    have hm1 : |ec| * e ≤ (B48.exp a.c).absMax.mid * a.e.ubOf :=
      mul_le_mul hec_ge he_le he0 (le_trans (abs_nonneg _) hec_ge)
    dsimp [enew]; linarith
  · set l := gx * dx + gy * dy
    set y := f (x0 + t * dx) (y0 + t * dy)
    set δ := y - (c + t * l)
    have hδ : |δ| ≤ e := hba t ht dx dy hdx hdy
    have htl : |t * l| ≤ |gx| * rx + |gy| * ry := by
      rw [abs_mul, abs_of_nonneg ht.1]
      have hl : |l| ≤ |gx| * rx + |gy| * ry := by
        have := abs_add_le (gx * dx) (gy * dy); rw [abs_mul, abs_mul] at this
        nlinarith [mul_le_mul_of_nonneg_left hdx (abs_nonneg gx), mul_le_mul_of_nonneg_left hdy (abs_nonneg gy)]
      nlinarith [ht.2, abs_nonneg l]
    have hyc : |y - c| ≤ R.ubOf := by
      have e1 : y - c = t * l + δ := by dsimp [δ]; ring
      rw [e1]; exact le_trans (abs_add_le _ _) (by linarith)
    have ht2 := taylor2_unary_bound (φ := Real.exp) (φ' := Real.exp) (φ'' := Real.exp) (M2 := eHi) hyc
      (fun z _ => Real.hasDerivAt_exp z)
      (fun z _ => Real.hasDerivAt_exp z)
      (fun z hz => by
        rw [abs_of_pos (Real.exp_pos z)]
        exact Real.exp_le_exp.mpr (by linarith [hz.2, hc_ub]))
    have hdecomp : Real.exp y - (ec + t * (ec * gx * dx + ec * gy * dy)) =
        (Real.exp y - (ec + ec * (y - c))) + ec * δ := by dsimp [δ, l]; ring
    rw [hdecomp]
    have htri := abs_add_le (Real.exp y - (ec + ec * (y - c))) (ec * δ); rw [abs_mul] at htri
    have h1 : |ec| * |δ| ≤ |ec| * e := mul_le_mul_of_nonneg_left hδ (abs_nonneg _)
    dsimp [enew]; linarith

end YuQ9.Ell

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import QStab.Fourier.Basic
import YuQ9.Spec
import YuQ9.Bridge.Defs

/-!
# `YuQ9.Ell.Defs`: Abstract 2-Point Subsolution Predicate, Lorenz Functionals, and Elliptic-Cone Spec

Formalizes the core definitions and structural properties of Section 6.1 and Section 6.3 of
`refs/yu_q9_end_to_end_proof.tex`:

1. `twoPtOp r Φ a b h k`: the 2-point difference operator `Δ_r Φ(a, b; h, k)`.
2. `TwoPointValid r Φ`: boundary conditions on `∂([0, 1]²)` + global 2-point inequality
   `Δ_r Φ ≥ 0` on `[0, 1]⁴` (Proposition 6.1).
3. Direct structural consequences of `TwoPointValid` (via a self-contained Bernstein–Doetsch proof
   on `[0, 1]`): coordinatewise convexity, coordinatewise monotonicity, and `Φ(a, b) ≤ a * b`.
4. `SupermodularOn01`, `SeparatelyConvexOn01`, `CoordMonotoneOn01`, `CoordOneLipschitzOn01`,
   and anchor-correlation monotonicity (`TwoPointValid.of_supermodular_le`: `r' ∈ [0, r]` transfers
   `TwoPointValid r Φ → TwoPointValid r' Φ` for supermodular `Φ`).
5. Lorenz upper functionals `U_Phi`, `U_b1`, branch functional `lorenzBranchG` / `U_branch`,
   monotonicity of `μ ↦ U_Phi Φ τ μ`, and exact decoupling of `U_b1` into two 1D branches.
6. Closed-form elliptic-cone parameter structure `EllSpec` and correlation profile `ellRho`.
-/

namespace YuQ9.Ell

open Set Filter
open scoped Topology

/-! ## 1. 2-Point Difference Operator and `TwoPointValid` Predicate -/

/-- The 2-point difference operator `Δ_r Φ(a, b; h, k)` of Proposition 6.1 (Eq. `eq:2pt_ineq`):
`((1 + r) / 4) * (Φ(a + h, b + k) + Φ(a - h, b - k)) + ((1 - r) / 4) * (Φ(a + h, b - k) + Φ(a - h, b + k)) - Φ(a, b)`. -/
noncomputable def twoPtOp (r : ℝ) (Φ : ℝ → ℝ → ℝ) (a b h k : ℝ) : ℝ :=
  ((1 + r) / 4) * (Φ (a + h) (b + k) + Φ (a - h) (b - k)) +
  ((1 - r) / 4) * (Φ (a + h) (b - k) + Φ (a - h) (b + k)) -
  Φ a b

lemma twoPtOp_neg_steps (r : ℝ) (Φ : ℝ → ℝ → ℝ) (a b h k : ℝ) :
    twoPtOp r Φ a b (-h) (-k) = twoPtOp r Φ a b h k := by
  unfold twoPtOp
  have h1 : a + -h = a - h := by ring
  have h2 : a - -h = a + h := by ring
  have h3 : b + -k = b - k := by ring
  have h4 : b - -k = b + k := by ring
  rw [h1, h2, h3, h4]
  ring

lemma twoPtOp_zero_k (r : ℝ) (Φ : ℝ → ℝ → ℝ) (a b h : ℝ) :
    twoPtOp r Φ a b h 0 = (Φ (a + h) b + Φ (a - h) b) / 2 - Φ a b := by
  unfold twoPtOp
  simp only [add_zero, sub_zero]
  ring

lemma twoPtOp_zero_h (r : ℝ) (Φ : ℝ → ℝ → ℝ) (a b k : ℝ) :
    twoPtOp r Φ a b 0 k = (Φ a (b + k) + Φ a (b - k)) / 2 - Φ a b := by
  unfold twoPtOp
  simp only [add_zero, sub_zero]
  ring

/-- Abstract 2-point subsolution predicate (Proposition 6.1 of `yu_q9_end_to_end_proof.tex`):
`Φ : [0, 1]² → [0, 1]` satisfies the four edge boundary conditions and the global 2-point
inequality `Δ_r Φ(a, b; h, k) ≥ 0` whenever `a ± h, b ± k ∈ [0, 1]`. -/
structure TwoPointValid (r : ℝ) (Φ : ℝ → ℝ → ℝ) : Prop where
  mem_Icc : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, Φ a b ∈ Icc (0 : ℝ) 1
  zero_left : ∀ b ∈ Icc (0 : ℝ) 1, Φ 0 b = 0
  zero_right : ∀ a ∈ Icc (0 : ℝ) 1, Φ a 0 = 0
  one_left : ∀ b ∈ Icc (0 : ℝ) 1, Φ 1 b = b
  one_right : ∀ a ∈ Icc (0 : ℝ) 1, Φ a 1 = a
  twoPt_nonneg : ∀ a b h k : ℝ,
    a + h ∈ Icc (0 : ℝ) 1 → a - h ∈ Icc (0 : ℝ) 1 →
    b + k ∈ Icc (0 : ℝ) 1 → b - k ∈ Icc (0 : ℝ) 1 →
    0 ≤ twoPtOp r Φ a b h k

/-! ## 2. Self-Contained Bernstein–Doetsch Convexity on `[0, 1]` -/

section MidpointToConvex

private lemma dyadic_convex_of_midpoint {f : ℝ → ℝ}
    (hmid : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, f ((x + y) / 2) ≤ (f x + f y) / 2) :
    ∀ (n k : ℕ), k ≤ 2 ^ n →
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        f ((1 - (k : ℝ) / (2 : ℝ) ^ n) * x + ((k : ℝ) / (2 : ℝ) ^ n) * y) ≤
          (1 - (k : ℝ) / (2 : ℝ) ^ n) * f x + ((k : ℝ) / (2 : ℝ) ^ n) * f y := by
  intro n
  induction n with
  | zero =>
    intro k hk x _ y _
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl <;> simp
  | succ m ih =>
    intro k hk x hx y hy
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have h2succ : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
    by_cases heven : Even k
    · obtain ⟨j, rfl⟩ := heven
      have hj : j ≤ 2 ^ m := by
        have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        omega
      have hrat : ((j + j : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) = (j : ℝ) / (2 : ℝ) ^ m := by
        push_cast; rw [h2succ]; field_simp [h2pos.ne']; ring
      rw [hrat]
      exact ih j hj x hx y hy
    · obtain ⟨j, rfl⟩ := Nat.not_even_iff_odd.mp heven
      have hj1 : j ≤ 2 ^ m := by
        have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        omega
      have hj2 : j + 1 ≤ 2 ^ m := by
        have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        omega
      set t1 : ℝ := (j : ℝ) / (2 : ℝ) ^ m
      set t2 : ℝ := ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m
      set z1 : ℝ := (1 - t1) * x + t1 * y
      set z2 : ℝ := (1 - t2) * x + t2 * y
      have ht1_0 : 0 ≤ t1 := by positivity
      have ht1_1 : t1 ≤ 1 := by
        rw [div_le_one h2pos]; exact_mod_cast hj1
      have ht2_0 : 0 ≤ t2 := by positivity
      have ht2_1 : t2 ≤ 1 := by
        rw [div_le_one h2pos]; exact_mod_cast hj2
      have hz1 : z1 ∈ Icc (0 : ℝ) 1 := by
        constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
      have hz2 : z2 ∈ Icc (0 : ℝ) 1 := by
        constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
      have hrat : ((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) = (t1 + t2) / 2 := by
        dsimp [t1, t2]; push_cast; rw [h2succ]; field_simp [h2pos.ne']; ring
      have hmid_pt : (1 - (t1 + t2) / 2) * x + ((t1 + t2) / 2) * y = (z1 + z2) / 2 := by
        dsimp [z1, z2]; ring
      rw [hrat, hmid_pt]
      have h1 := hmid z1 hz1 z2 hz2
      have h2 := ih j hj1 x hx y hy
      have h3 := ih (j + 1) hj2 x hx y hy
      dsimp [z1, z2, t1, t2] at h1
      linarith

private lemma continuousAt_Ioo_of_midpoint_bounded {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ M)
    (hmid : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, f ((x + y) / 2) ≤ (f x + f y) / 2)
    {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) : ContinuousAt f z := by
  have _ := hM
  rw [Metric.continuousAt_iff]
  intro ε hε
  set δ : ℝ := min z (1 - z)
  have hδ : 0 < δ := lt_min hz0 (by linarith)
  have hδ_le_z : δ ≤ z := min_le_left _ _
  have hδ_le_1z : δ ≤ 1 - z := min_le_right _ _
  -- Pick `n` such that `(2 * M + 1) / 2 ^ n < ε`.
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (2 * M + 1) / (2 : ℝ) ^ n < ε := by
    have ht : Tendsto (fun n : ℕ => (2 * M + 1) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h1 := h0.const_mul (2 * M + 1)
      simp only [mul_zero] at h1
      refine h1.congr fun n => ?_
      rw [one_div, inv_pow, div_eq_mul_inv]
    exact (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨δ / (2 : ℝ) ^ n, by positivity, ?_⟩
  intro w hw
  rw [Real.dist_eq] at hw ⊢
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hz_mem : z ∈ Icc (0 : ℝ) 1 := ⟨hz0.le, hz1.le⟩
  have hw_mem : w ∈ Icc (0 : ℝ) 1 := by
    have hab : |w - z| ≤ δ := by
      calc |w - z| ≤ δ / (2 : ℝ) ^ n := hw.le
        _ ≤ δ / 1 := div_le_div_of_nonneg_left hδ.le zero_lt_one h2ge1
        _ = δ := div_one δ
    have h1 := abs_le.mp hab
    constructor <;> linarith
  have hdyad := dyadic_convex_of_midpoint hmid n 1 (Nat.one_le_two_pow)
  have h1mul : |w - z| * (2 : ℝ) ^ n < δ := (lt_div_iff₀ h2pos).mp hw
  -- Upper bound `f w - f z ≤ (2 M) / 2^n`: write `w = (1 - 2^{-n}) z + 2^{-n} u`.
  set u : ℝ := z + (2 : ℝ) ^ n * (w - z)
  have hu_mem : u ∈ Icc (0 : ℝ) 1 := by
    have hdiff : |u - z| < δ := by
      have : u - z = (2 : ℝ) ^ n * (w - z) := by dsimp [u]; ring
      rw [this, abs_mul, abs_of_pos h2pos, mul_comm]; exact h1mul
    have h1 := abs_lt.mp hdiff
    constructor <;> linarith
  have hup : f w - f z ≤ (2 * M) / (2 : ℝ) ^ n := by
    have hw_eq : w = (1 - (1 : ℕ) / (2 : ℝ) ^ n) * z + ((1 : ℕ) / (2 : ℝ) ^ n) * u := by
      dsimp [u]; push_cast; field_simp [h2pos.ne']; ring
    have hconv := hdyad z hz_mem u hu_mem
    rw [← hw_eq] at hconv
    have hfu : f u ≤ M := (abs_le.mp (hbd u hu_mem)).2
    have hfz : -M ≤ f z := (abs_le.mp (hbd z hz_mem)).1
    have hsub : f w - f z ≤ (1 / (2 : ℝ) ^ n) * (f u - f z) := by
      push_cast at hconv; linarith
    calc f w - f z ≤ (1 / (2 : ℝ) ^ n) * (f u - f z) := hsub
      _ ≤ (1 / (2 : ℝ) ^ n) * (2 * M) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (2 * M) / (2 : ℝ) ^ n := by ring
  -- Lower bound `f z - f w ≤ (2 M) / 2^n`: write `z = (1 - 2^{-n}) w + 2^{-n} v`.
  set v : ℝ := z - ((2 : ℝ) ^ n - 1) * (w - z)
  have hv_mem : v ∈ Icc (0 : ℝ) 1 := by
    have hdiff : |v - z| < δ := by
      have : v - z = -(((2 : ℝ) ^ n - 1) * (w - z)) := by dsimp [v]; ring
      rw [this, abs_neg, abs_mul, abs_of_nonneg (by linarith : 0 ≤ (2 : ℝ) ^ n - 1)]
      calc ((2 : ℝ) ^ n - 1) * |w - z| ≤ (2 : ℝ) ^ n * |w - z| := by
            nlinarith [abs_nonneg (w - z)]
        _ = |w - z| * (2 : ℝ) ^ n := mul_comm _ _
        _ < δ := h1mul
    have h1 := abs_lt.mp hdiff
    constructor <;> linarith
  have hlo : f z - f w ≤ (2 * M) / (2 : ℝ) ^ n := by
    have hz_eq : z = (1 - (1 : ℕ) / (2 : ℝ) ^ n) * w + ((1 : ℕ) / (2 : ℝ) ^ n) * v := by
      dsimp [v]; push_cast; field_simp [h2pos.ne']; ring
    have hconv := hdyad w hw_mem v hv_mem
    rw [← hz_eq] at hconv
    have hfv : f v ≤ M := (abs_le.mp (hbd v hv_mem)).2
    have hfw : -M ≤ f w := (abs_le.mp (hbd w hw_mem)).1
    have hsub : f z - f w ≤ (1 / (2 : ℝ) ^ n) * (f v - f w) := by
      push_cast at hconv; linarith
    calc f z - f w ≤ (1 / (2 : ℝ) ^ n) * (f v - f w) := hsub
      _ ≤ (1 / (2 : ℝ) ^ n) * (2 * M) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (2 * M) / (2 : ℝ) ^ n := by ring
  have hlt : (2 * M) / (2 : ℝ) ^ n < ε := by
    have : (2 * M) / (2 : ℝ) ^ n < (2 * M + 1) / (2 : ℝ) ^ n :=
      div_lt_div_of_pos_right (by linarith) h2pos
    linarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Any bounded midpoint-convex function on `[0, 1]` is convex on `[0, 1]`. -/
theorem convexOn_Icc_of_midpoint_bounded {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ M)
    (hmid : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, f ((x + y) / 2) ≤ (f x + f y) / 2) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) f := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  have ha_eq : a = 1 - b := by linarith
  subst ha_eq
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp
  rcases eq_or_lt_of_le ha with h1 | h1
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  have hb_lt1 : b < 1 := by linarith
  by_cases hxy : x = y
  · subst hxy; ring_nf; exact le_rfl
  -- Now `b ∈ (0, 1)` and `x ≠ y`, so `(1 - b) * x + b * y ∈ (0, 1)`.
  set z : ℝ := (1 - b) * x + b * y
  have hz0 : 0 < z := by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have : 0 < b * (y - x) := mul_pos hb_pos (by linarith)
      dsimp [z]; linarith [hx.1]
    · have : 0 < (1 - b) * (x - y) := mul_pos (by linarith) (by linarith)
      dsimp [z]; linarith [hy.1]
  have hz1 : z < 1 := by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have : 0 < (1 - b) * (y - x) := mul_pos (by linarith) (by linarith)
      dsimp [z]; linarith [hy.2]
    · have : 0 < b * (x - y) := mul_pos hb_pos (by linarith)
      dsimp [z]; linarith [hx.2]
  have hcont : ContinuousAt f z := continuousAt_Ioo_of_midpoint_bounded hM hbd hmid hz0 hz1
  -- Approximate `b` by dyadic rationals `t_n = ⌊2^n b⌋ / 2^n → b`.
  let k : ℕ → ℕ := fun n => Nat.floor ((2 : ℝ) ^ n * b)
  let t : ℕ → ℝ := fun n => (k n : ℝ) / (2 : ℝ) ^ n
  have hk_le : ∀ n, k n ≤ 2 ^ n := fun n => by
    apply Nat.floor_le_of_le
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    have : (2 : ℝ) ^ n * b ≤ (2 : ℝ) ^ n * 1 := mul_le_mul_of_nonneg_left hb_lt1.le h2
    simpa using this
  have ht_tendsto : Tendsto t atTop (𝓝 b) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n : ℕ => b - 1 / (2 : ℝ) ^ n) (h := fun _ => b) ?_ tendsto_const_nhds ?_ ?_
    · have h0 : Tendsto (fun n : ℕ => (1 / (2 : ℝ) ^ n)) atTop (𝓝 0) := by
        simpa only [one_div, inv_pow] using
          tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      simpa using tendsto_const_nhds.sub h0
    · intro n
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hfl : (2 : ℝ) ^ n * b - 1 < (k n : ℝ) := by
        have := Nat.lt_floor_add_one ((2 : ℝ) ^ n * b)
        dsimp [k]; linarith
      dsimp [t]
      rw [le_div_iff₀ h2pos]
      have : (b - 1 / (2 : ℝ) ^ n) * (2 : ℝ) ^ n = (2 : ℝ) ^ n * b - 1 := by
        field_simp [h2pos.ne']
      linarith
    · intro n
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hfl : (k n : ℝ) ≤ (2 : ℝ) ^ n * b := Nat.floor_le (by positivity)
      dsimp [t]
      rw [div_le_iff₀ h2pos]
      linarith
  have hz_tendsto : Tendsto (fun n => (1 - t n) * x + t n * y) atTop (𝓝 z) :=
    (((tendsto_const_nhds (x := (1 : ℝ))).sub ht_tendsto).mul_const x).add (ht_tendsto.mul_const y)
  have hlhs : Tendsto (fun n => f ((1 - t n) * x + t n * y)) atTop (𝓝 (f z)) :=
    hcont.tendsto.comp hz_tendsto
  have hrhs : Tendsto (fun n => (1 - t n) * f x + t n * f y) atTop (𝓝 ((1 - b) * f x + b * f y)) :=
    ((tendsto_const_nhds.sub ht_tendsto).mul_const (f x)).add (ht_tendsto.mul_const (f y))
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun n =>
    dyadic_convex_of_midpoint hmid n (k n) (hk_le n) x hx y hy)

end MidpointToConvex

/-! ## 3. Structural Consequences of `TwoPointValid` -/

namespace TwoPointValid

variable {r : ℝ} {Φ : ℝ → ℝ → ℝ}

lemma nonneg (hΦ : TwoPointValid r Φ) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    0 ≤ Φ a b := (hΦ.mem_Icc a ha b hb).1

lemma le_one (hΦ : TwoPointValid r Φ) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    Φ a b ≤ 1 := (hΦ.mem_Icc a ha b hb).2

/-- On `{0, 1}²`, `Φ(a, b) = a * b`. -/
lemma eq_mul_of_bool (hΦ : TwoPointValid r Φ) {a b : ℝ}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) : Φ a b = a * b := by
  have h01 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · simp [hΦ.zero_left 0 h01]
  · simp [hΦ.zero_left 1 h11]
  · simp [hΦ.one_left 0 h01]
  · simp [hΦ.one_left 1 h11]

/-- On `{0, 1}²`, `Φ(a, b) = max 0 (a + b - 1)`. -/
lemma eq_max_of_bool (hΦ : TwoPointValid r Φ) {a b : ℝ}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) : Φ a b = max 0 (a + b - 1) := by
  rw [hΦ.eq_mul_of_bool ha hb]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

lemma midpoint_convex_left (hΦ : TwoPointValid r Φ) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      Φ ((x + y) / 2) b ≤ (Φ x b + Φ y b) / 2 := by
  intro x hx y hy
  have h := hΦ.twoPt_nonneg ((x + y) / 2) b ((x - y) / 2) 0
    (by convert hx using 1; ring)
    (by convert hy using 1; ring)
    (by simpa using hb)
    (by simpa using hb)
  rw [twoPtOp_zero_k] at h
  have h1 : (x + y) / 2 + (x - y) / 2 = x := by ring
  have h2 : (x + y) / 2 - (x - y) / 2 = y := by ring
  rw [h1, h2] at h
  linarith

lemma midpoint_convex_right (hΦ : TwoPointValid r Φ) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      Φ a ((x + y) / 2) ≤ (Φ a x + Φ a y) / 2 := by
  intro x hx y hy
  have h := hΦ.twoPt_nonneg a ((x + y) / 2) 0 ((x - y) / 2)
    (by simpa using ha)
    (by simpa using ha)
    (by convert hx using 1; ring)
    (by convert hy using 1; ring)
  rw [twoPtOp_zero_h] at h
  have h1 : (x + y) / 2 + (x - y) / 2 = x := by ring
  have h2 : (x + y) / 2 - (x - y) / 2 = y := by ring
  rw [h1, h2] at h
  linarith

/-- For fixed `b ∈ [0, 1]`, `a ↦ Φ(a, b)` is convex on `[0, 1]`. -/
theorem convexOn_left (hΦ : TwoPointValid r Φ) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun a => Φ a b) :=
  convexOn_Icc_of_midpoint_bounded (M := 1) zero_le_one
    (fun a ha => abs_le.mpr ⟨by linarith [hΦ.nonneg ha hb], hΦ.le_one ha hb⟩)
    (hΦ.midpoint_convex_left hb)

/-- For fixed `a ∈ [0, 1]`, `b ↦ Φ(a, b)` is convex on `[0, 1]`. -/
theorem convexOn_right (hΦ : TwoPointValid r Φ) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun b => Φ a b) :=
  convexOn_Icc_of_midpoint_bounded (M := 1) zero_le_one
    (fun b hb => abs_le.mpr ⟨by linarith [hΦ.nonneg ha hb], hΦ.le_one ha hb⟩)
    (hΦ.midpoint_convex_right ha)

/-- For fixed `b ∈ [0, 1]`, `a ↦ Φ(a, b)` is nondecreasing on `[0, 1]`. -/
theorem monotoneOn_left (hΦ : TwoPointValid r Φ) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    MonotoneOn (fun a => Φ a b) (Icc (0 : ℝ) 1) := by
  intro a₁ ha₁ a₂ ha₂ hle
  rcases eq_or_lt_of_le ha₂.1 with h0 | ha₂_pos
  · have : a₁ = 0 := le_antisymm (by linarith) ha₁.1
    rw [this, ← h0]
  · set t : ℝ := a₁ / a₂
    have ht0 : 0 ≤ t := div_nonneg ha₁.1 ha₂_pos.le
    have ht1 : t ≤ 1 := (div_le_one ha₂_pos).mpr hle
    have ha1_eq : (1 - t) * 0 + t * a₂ = a₁ := by
      dsimp [t]; field_simp [ha₂_pos.ne']; ring
    have hc := (hΦ.convexOn_left hb).2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1) ha₂
      (by linarith : 0 ≤ 1 - t) ht0 (by ring)
    simp only [smul_eq_mul, hΦ.zero_left b hb, mul_zero, zero_add] at hc
    rw [show t * a₂ = a₁ by linarith] at hc
    calc Φ a₁ b ≤ t * Φ a₂ b := hc
      _ ≤ 1 * Φ a₂ b := mul_le_mul_of_nonneg_right ht1 (hΦ.nonneg ha₂ hb)
      _ = Φ a₂ b := one_mul _

/-- For fixed `a ∈ [0, 1]`, `b ↦ Φ(a, b)` is nondecreasing on `[0, 1]`. -/
theorem monotoneOn_right (hΦ : TwoPointValid r Φ) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    MonotoneOn (fun b => Φ a b) (Icc (0 : ℝ) 1) := by
  intro b₁ hb₁ b₂ hb₂ hle
  rcases eq_or_lt_of_le hb₂.1 with h0 | hb₂_pos
  · have : b₁ = 0 := le_antisymm (by linarith) hb₁.1
    rw [this, ← h0]
  · set t : ℝ := b₁ / b₂
    have ht0 : 0 ≤ t := div_nonneg hb₁.1 hb₂_pos.le
    have ht1 : t ≤ 1 := (div_le_one hb₂_pos).mpr hle
    have hb1_eq : (1 - t) * 0 + t * b₂ = b₁ := by
      dsimp [t]; field_simp [hb₂_pos.ne']; ring
    have hc := (hΦ.convexOn_right ha).2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1) hb₂
      (by linarith : 0 ≤ 1 - t) ht0 (by ring)
    simp only [smul_eq_mul, hΦ.zero_right a ha, mul_zero, zero_add] at hc
    rw [show t * b₂ = b₁ by linarith] at hc
    calc Φ a b₁ ≤ t * Φ a b₂ := hc
      _ ≤ 1 * Φ a b₂ := mul_le_mul_of_nonneg_right ht1 (hΦ.nonneg ha hb₂)
      _ = Φ a b₂ := one_mul _

/-- Upper bound `Φ(a, b) ≤ a * b` on `[0, 1]²` (immediate from convexity in `a` and boundary values). -/
theorem le_mul (hΦ : TwoPointValid r Φ) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) : Φ a b ≤ a * b := by
  have hc := (hΦ.convexOn_left hb).2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1) (by linarith [ha.2] : 0 ≤ 1 - a) ha.1 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, hΦ.zero_left b hb, hΦ.one_left b hb] at hc
  exact hc

end TwoPointValid

/-! ## 4. Separate Convexity, Supermodularity, and Anchor Monotonicity -/

/-- `Ψ` is separately (coordinatewise) convex on `[0, 1]²`. -/
def SeparatelyConvexOn01 (Ψ : ℝ → ℝ → ℝ) : Prop :=
  (∀ b ∈ Icc (0 : ℝ) 1, ConvexOn ℝ (Icc (0 : ℝ) 1) (fun a => Ψ a b)) ∧
  (∀ a ∈ Icc (0 : ℝ) 1, ConvexOn ℝ (Icc (0 : ℝ) 1) (fun b => Ψ a b))

/-- `Ψ` is supermodular on `[0, 1]²`:
`Ψ(a', b') - Ψ(a', b) - Ψ(a, b') + Ψ(a, b) ≥ 0` for `0 ≤ a ≤ a' ≤ 1` and `0 ≤ b ≤ b' ≤ 1`. -/
def SupermodularOn01 (Ψ : ℝ → ℝ → ℝ) : Prop :=
  ∀ a a' b b' : ℝ,
    a ∈ Icc (0 : ℝ) 1 → a' ∈ Icc (0 : ℝ) 1 → a ≤ a' →
    b ∈ Icc (0 : ℝ) 1 → b' ∈ Icc (0 : ℝ) 1 → b ≤ b' →
    0 ≤ Ψ a' b' - Ψ a' b - Ψ a b' + Ψ a b

/-- `Ψ` is coordinatewise nondecreasing on `[0, 1]²`. -/
def CoordMonotoneOn01 (Ψ : ℝ → ℝ → ℝ) : Prop :=
  (∀ b ∈ Icc (0 : ℝ) 1, MonotoneOn (fun a => Ψ a b) (Icc (0 : ℝ) 1)) ∧
  (∀ a ∈ Icc (0 : ℝ) 1, MonotoneOn (fun b => Ψ a b) (Icc (0 : ℝ) 1))

/-- `Ψ` is coordinatewise `1`-Lipschitz (and nondecreasing) on `[0, 1]²`:
`0 ≤ Ψ(a', b) - Ψ(a, b) ≤ a' - a` and `0 ≤ Ψ(a, b') - Ψ(a, b) ≤ b' - b`. -/
def CoordOneLipschitzOn01 (Ψ : ℝ → ℝ → ℝ) : Prop :=
  (∀ a a' b : ℝ, a ∈ Icc (0 : ℝ) 1 → a' ∈ Icc (0 : ℝ) 1 → a ≤ a' → b ∈ Icc (0 : ℝ) 1 →
    0 ≤ Ψ a' b - Ψ a b ∧ Ψ a' b - Ψ a b ≤ a' - a) ∧
  (∀ a b b' : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → b' ∈ Icc (0 : ℝ) 1 → b ≤ b' →
    0 ≤ Ψ a b' - Ψ a b ∧ Ψ a b' - Ψ a b ≤ b' - b)

lemma TwoPointValid.separatelyConvexOn01 {r : ℝ} {Φ : ℝ → ℝ → ℝ} (hΦ : TwoPointValid r Φ) :
    SeparatelyConvexOn01 Φ :=
  ⟨fun _ hb => hΦ.convexOn_left hb, fun _ ha => hΦ.convexOn_right ha⟩

lemma TwoPointValid.coordMonotoneOn01 {r : ℝ} {Φ : ℝ → ℝ → ℝ} (hΦ : TwoPointValid r Φ) :
    CoordMonotoneOn01 Φ :=
  ⟨fun _ hb => hΦ.monotoneOn_left hb, fun _ ha => hΦ.monotoneOn_right ha⟩

/-- **Anchor monotonicity (Section 6.1 & Lemma 6.3 Step 2):**
If `Φ` is supermodular on `[0, 1]²` and satisfies `TwoPointValid r_anc Φ`, then `Φ` also satisfies
`TwoPointValid r' Φ` for every `0 ≤ r' ≤ r_anc`. -/
theorem TwoPointValid.of_supermodular_le {r' r_anc : ℝ} {Φ : ℝ → ℝ → ℝ}
    (hr'0 : 0 ≤ r') (hr'le : r' ≤ r_anc)
    (hΦ : TwoPointValid r_anc Φ) (hsup : SupermodularOn01 Φ) :
    TwoPointValid r' Φ where
  mem_Icc := hΦ.mem_Icc
  zero_left := hΦ.zero_left
  zero_right := hΦ.zero_right
  one_left := hΦ.one_left
  one_right := hΦ.one_right
  twoPt_nonneg := by
    intro a b h k hahp hahm hbkp hbkm
    -- Reduce to `h ≥ 0` via `(h, k) ↦ (-h, -k)`.
    suffices hnonneg : ∀ (h' k' : ℝ), 0 ≤ h' →
        a + h' ∈ Icc (0 : ℝ) 1 → a - h' ∈ Icc (0 : ℝ) 1 →
        b + k' ∈ Icc (0 : ℝ) 1 → b - k' ∈ Icc (0 : ℝ) 1 →
        0 ≤ twoPtOp r' Φ a b h' k' by
      rcases le_total 0 h with hh | hh
      · exact hnonneg h k hh hahp hahm hbkp hbkm
      · rw [← twoPtOp_neg_steps]
        exact hnonneg (-h) (-k) (by linarith)
          (by simpa [sub_eq_add_neg] using hahm)
          (by simpa [sub_neg_eq_add] using hahp)
          (by simpa [sub_eq_add_neg] using hbkm)
          (by simpa [sub_neg_eq_add] using hbkp)
    intro h' k' hh' hahp' hahm' hbkp' hbkm'
    set l : ℝ := |k'|
    have hl : 0 ≤ l := abs_nonneg k'
    have hblp : b + l ∈ Icc (0 : ℝ) 1 := by
      rcases le_total 0 k' with hk | hk
      · simpa [l, abs_of_nonneg hk] using hbkp'
      · simpa [l, abs_of_nonpos hk, sub_eq_add_neg] using hbkm'
    have hblm : b - l ∈ Icc (0 : ℝ) 1 := by
      rcases le_total 0 k' with hk | hk
      · simpa [l, abs_of_nonneg hk] using hbkm'
      · simpa [l, abs_of_nonpos hk, sub_neg_eq_add] using hbkp'
    set D : ℝ := Φ (a + h') (b + l) + Φ (a - h') (b - l) - Φ (a + h') (b - l) - Φ (a - h') (b + l)
    have hD : 0 ≤ D := by
      have hs := hsup (a - h') (a + h') (b - l) (b + l)
        hahm' hahp' (by linarith) hblm hblp (by linarith)
      dsimp [D]; linarith
    have hneg_l : 0 ≤ twoPtOp r' Φ a b h' (-l) := by
      have hanc := hΦ.twoPt_nonneg a b h' (-l) hahp' hahm'
        (by simpa [sub_eq_add_neg] using hblm) (by simpa [sub_neg_eq_add] using hblp)
      have hdiff : twoPtOp r' Φ a b h' (-l) - twoPtOp r_anc Φ a b h' (-l) =
          ((r_anc - r') / 4) * D := by
        unfold twoPtOp
        have h1 : b + -l = b - l := by ring
        have h2 : b - -l = b + l := by ring
        rw [h1, h2]; dsimp [D]; ring
      nlinarith
    rcases le_total 0 k' with hk | hk
    · have hk_eq : k' = l := (abs_of_nonneg hk).symm
      rw [hk_eq]
      have hpos_l : twoPtOp r' Φ a b h' l = twoPtOp r' Φ a b h' (-l) + (r' / 2) * D := by
        unfold twoPtOp
        have h1 : b + -l = b - l := by ring
        have h2 : b - -l = b + l := by ring
        rw [h1, h2]; dsimp [D]; ring
      rw [hpos_l]
      nlinarith
    · have hk_eq : k' = -l := by
        have : l = -k' := abs_of_nonpos hk
        linarith
      rw [hk_eq]
      exact hneg_l

/-! ## 5. Lorenz Upper Functionals `U_Phi`, `U_b1`, and Branch Decomposition -/

/-- 1-function Lorenz objective `(1 - τ) α - Φ(1 - μ, α)` (Proposition 6.1(a)). -/
def lorenzObj (Φ : ℝ → ℝ → ℝ) (τ μ α : ℝ) : ℝ :=
  (1 - τ) * α - Φ (1 - μ) α

/-- 1-function Lorenz upper functional `U_Φ(τ; μ) = sup_{α ∈ [0, 1]} ((1 - τ) α - Φ(1 - μ, α))`. -/
noncomputable def U_Phi (Φ : ℝ → ℝ → ℝ) (τ μ : ℝ) : ℝ :=
  sSup (lorenzObj Φ τ μ '' Icc (0 : ℝ) 1)

/-- Separable 1-step objective (Proposition 6.1(b)) with `1 - μ_± = (1 ∓ β)/2`. -/
noncomputable def lorenzB1Obj (r : ℝ) (Φ : ℝ → ℝ → ℝ) (τ β α_p α_m : ℝ) : ℝ :=
  (1 - τ) * ((α_p + α_m) / 2) -
    ((1 + r) / 4) * (Φ ((1 - β) / 2) α_p + Φ ((1 + β) / 2) α_m) -
    ((1 - r) / 4) * (Φ ((1 - β) / 2) α_m + Φ ((1 + β) / 2) α_p)

/-- Separable 1-step Lorenz upper functional `U_{b,1}(τ; β)` (Proposition 6.1(b)). -/
noncomputable def U_b1 (r : ℝ) (Φ : ℝ → ℝ → ℝ) (τ β : ℝ) : ℝ :=
  sSup { z : ℝ | ∃ α_p ∈ Icc (0 : ℝ) 1, ∃ α_m ∈ Icc (0 : ℝ) 1, z = lorenzB1Obj r Φ τ β α_p α_m }

/-- Single branch objective `G(β, α) = ((1 - τ)/2) α - w_a Φ((1 + β)/2, α) - w_b Φ((1 - β)/2, α)`
of Section 6.3 (`certify_U_b1_ell_arb`). -/
noncomputable def lorenzBranchG (wa wb : ℝ) (Φ : ℝ → ℝ → ℝ) (τ β α : ℝ) : ℝ :=
  ((1 - τ) / 2) * α - wa * Φ ((1 + β) / 2) α - wb * Φ ((1 - β) / 2) α

/-- Single branch supremum `sup_{α ∈ [0, 1]} G(β, α)`. -/
noncomputable def U_branch (wa wb : ℝ) (Φ : ℝ → ℝ → ℝ) (τ β : ℝ) : ℝ :=
  sSup (lorenzBranchG wa wb Φ τ β '' Icc (0 : ℝ) 1)

/-- Algebraic decoupling of `lorenzB1Obj` into the two branches `lorenzBranchG` (Section 6.3). -/
lemma lorenzB1Obj_eq_add_branches (r : ℝ) (Φ : ℝ → ℝ → ℝ) (τ β α_p α_m : ℝ) :
    lorenzB1Obj r Φ τ β α_p α_m =
      lorenzBranchG ((1 - r) / 4) ((1 + r) / 4) Φ τ β α_p +
      lorenzBranchG ((1 + r) / 4) ((1 - r) / 4) Φ τ β α_m := by
  unfold lorenzB1Obj lorenzBranchG
  ring

lemma bddAbove_lorenzObj {r : ℝ} {Φ : ℝ → ℝ → ℝ} (hΦ : TwoPointValid r Φ)
    (τ : ℝ) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) :
    BddAbove (lorenzObj Φ τ μ '' Icc (0 : ℝ) 1) := by
  refine ⟨max (1 - τ) 0, ?_⟩
  rintro _ ⟨α, hα, rfl⟩
  unfold lorenzObj
  have h1m : 1 - μ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hμ.2], by linarith [hμ.1]⟩
  have hnn := hΦ.nonneg h1m hα
  have hmul : (1 - τ) * α ≤ max (1 - τ) 0 := by
    calc (1 - τ) * α ≤ max (1 - τ) 0 * α := mul_le_mul_of_nonneg_right (le_max_left _ _) hα.1
      _ ≤ max (1 - τ) 0 * 1 := mul_le_mul_of_nonneg_left hα.2 (le_max_right _ _)
      _ = max (1 - τ) 0 := mul_one _
  linarith

lemma lorenzObj_le_U_Phi {r : ℝ} {Φ : ℝ → ℝ → ℝ} (hΦ : TwoPointValid r Φ)
    (τ : ℝ) {μ α : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) (hα : α ∈ Icc (0 : ℝ) 1) :
    lorenzObj Φ τ μ α ≤ U_Phi Φ τ μ :=
  le_csSup (bddAbove_lorenzObj hΦ τ hμ) ⟨α, hα, rfl⟩

/-- `μ ↦ U_Φ(τ; μ)` is nondecreasing on `[0, 1]` (Proposition 6.1(a)). -/
theorem monotoneOn_U_Phi {r : ℝ} {Φ : ℝ → ℝ → ℝ} (hΦ : TwoPointValid r Φ) (τ : ℝ) :
    MonotoneOn (U_Phi Φ τ) (Icc (0 : ℝ) 1) := by
  intro μ₁ hμ₁ μ₂ hμ₂ hle
  change sSup (lorenzObj Φ τ μ₁ '' Icc (0 : ℝ) 1) ≤ U_Phi Φ τ μ₂
  refine csSup_le ⟨_, ⟨(0 : ℝ), ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
  rintro _ ⟨α, hα, rfl⟩
  have h1m1 : 1 - μ₁ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hμ₁.2], by linarith [hμ₁.1]⟩
  have h1m2 : 1 - μ₂ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hμ₂.2], by linarith [hμ₂.1]⟩
  have hΦle : Φ (1 - μ₂) α ≤ Φ (1 - μ₁) α := hΦ.monotoneOn_left hα h1m2 h1m1 (by linarith)
  have hobj : lorenzObj Φ τ μ₁ α ≤ lorenzObj Φ τ μ₂ α := by
    unfold lorenzObj; linarith
  exact hobj.trans (lorenzObj_le_U_Phi hΦ τ hμ₂ hα)

lemma bddAbove_lorenzBranchG {r : ℝ} {Φ : ℝ → ℝ → ℝ} (hΦ : TwoPointValid r Φ)
    {wa wb : ℝ} (hwa : 0 ≤ wa) (hwb : 0 ≤ wb) (τ : ℝ) {β : ℝ} (hβ : β ∈ Icc (-1 : ℝ) 1) :
    BddAbove (lorenzBranchG wa wb Φ τ β '' Icc (0 : ℝ) 1) := by
  refine ⟨max ((1 - τ) / 2) 0, ?_⟩
  rintro _ ⟨α, hα, rfl⟩
  unfold lorenzBranchG
  have hp : (1 + β) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
  have hm : (1 - β) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
  have h1 := mul_nonneg hwa (hΦ.nonneg hp hα)
  have h2 := mul_nonneg hwb (hΦ.nonneg hm hα)
  have h3 : ((1 - τ) / 2) * α ≤ max ((1 - τ) / 2) 0 := by
    calc ((1 - τ) / 2) * α ≤ max ((1 - τ) / 2) 0 * α :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hα.1
      _ ≤ max ((1 - τ) / 2) 0 * 1 := mul_le_mul_of_nonneg_left hα.2 (le_max_right _ _)
      _ = max ((1 - τ) / 2) 0 := mul_one _
  linarith

lemma bddAbove_lorenzB1Obj {r : ℝ} {Φ : ℝ → ℝ → ℝ} (hr : |r| ≤ 1) (hΦ : TwoPointValid r Φ)
    (τ : ℝ) {β : ℝ} (hβ : β ∈ Icc (-1 : ℝ) 1) :
    BddAbove { z : ℝ | ∃ α_p ∈ Icc (0 : ℝ) 1, ∃ α_m ∈ Icc (0 : ℝ) 1, z = lorenzB1Obj r Φ τ β α_p α_m } := by
  have hr' := abs_le.mp hr
  have hw1 : 0 ≤ (1 - r) / 4 := by linarith
  have hw2 : 0 ≤ (1 + r) / 4 := by linarith
  obtain ⟨M1, hM1⟩ := bddAbove_lorenzBranchG hΦ hw1 hw2 τ hβ
  obtain ⟨M2, hM2⟩ := bddAbove_lorenzBranchG hΦ hw2 hw1 τ hβ
  refine ⟨M1 + M2, ?_⟩
  rintro _ ⟨α_p, hαp, α_m, hαm, rfl⟩
  rw [lorenzB1Obj_eq_add_branches]
  exact add_le_add (hM1 ⟨α_p, hαp, rfl⟩) (hM2 ⟨α_m, hαm, rfl⟩)

lemma lorenzB1Obj_le_U_b1 {r : ℝ} {Φ : ℝ → ℝ → ℝ} (hr : |r| ≤ 1) (hΦ : TwoPointValid r Φ)
    (τ : ℝ) {β α_p α_m : ℝ} (hβ : β ∈ Icc (-1 : ℝ) 1)
    (hαp : α_p ∈ Icc (0 : ℝ) 1) (hαm : α_m ∈ Icc (0 : ℝ) 1) :
    lorenzB1Obj r Φ τ β α_p α_m ≤ U_b1 r Φ τ β :=
  le_csSup (bddAbove_lorenzB1Obj hr hΦ τ hβ) ⟨α_p, hαp, α_m, hαm, rfl⟩

/-- Exact branch decoupling of `U_{b,1}(τ; β)`:
`U_{b,1}(τ; β) = U_branch ((1-r)/4) ((1+r)/4) Φ τ β + U_branch ((1+r)/4) ((1-r)/4) Φ τ β`. -/
theorem U_b1_eq_add_branches {r : ℝ} {Φ : ℝ → ℝ → ℝ} (hr : |r| ≤ 1) (hΦ : TwoPointValid r Φ)
    (τ : ℝ) {β : ℝ} (hβ : β ∈ Icc (-1 : ℝ) 1) :
    U_b1 r Φ τ β =
      U_branch ((1 - r) / 4) ((1 + r) / 4) Φ τ β +
      U_branch ((1 + r) / 4) ((1 - r) / 4) Φ τ β := by
  have hr' := abs_le.mp hr
  have hw1 : 0 ≤ (1 - r) / 4 := by linarith
  have hw2 : 0 ≤ (1 + r) / 4 := by linarith
  have hbdd1 := bddAbove_lorenzBranchG hΦ hw1 hw2 τ hβ
  have hbdd2 := bddAbove_lorenzBranchG hΦ hw2 hw1 τ hβ
  have hne1 : (lorenzBranchG ((1 - r) / 4) ((1 + r) / 4) Φ τ β '' Icc (0 : ℝ) 1).Nonempty :=
    ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  have hne2 : (lorenzBranchG ((1 + r) / 4) ((1 - r) / 4) Φ τ β '' Icc (0 : ℝ) 1).Nonempty :=
    ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  apply le_antisymm
  · unfold U_b1 U_branch
    refine csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
    rintro _ ⟨α_p, hαp, α_m, hαm, rfl⟩
    rw [lorenzB1Obj_eq_add_branches]
    exact add_le_add (le_csSup hbdd1 ⟨α_p, hαp, rfl⟩) (le_csSup hbdd2 ⟨α_m, hαm, rfl⟩)
  · have hstep : ∀ z₁ ∈ lorenzBranchG ((1 - r) / 4) ((1 + r) / 4) Φ τ β '' Icc (0 : ℝ) 1,
        ∀ z₂ ∈ lorenzBranchG ((1 + r) / 4) ((1 - r) / 4) Φ τ β '' Icc (0 : ℝ) 1,
        z₁ + z₂ ≤ U_b1 r Φ τ β := by
      rintro _ ⟨α_p, hαp, rfl⟩ _ ⟨α_m, hαm, rfl⟩
      rw [← lorenzB1Obj_eq_add_branches]
      exact lorenzB1Obj_le_U_b1 hr hΦ τ hβ hαp hαm
    have h1 : ∀ z₁ ∈ lorenzBranchG ((1 - r) / 4) ((1 + r) / 4) Φ τ β '' Icc (0 : ℝ) 1,
        U_branch ((1 + r) / 4) ((1 - r) / 4) Φ τ β ≤ U_b1 r Φ τ β - z₁ := by
      intro z₁ hz₁
      unfold U_branch
      exact csSup_le hne2 fun z₂ hz₂ => by linarith [hstep z₁ hz₁ z₂ hz₂]
    have h2 : U_branch ((1 - r) / 4) ((1 + r) / 4) Φ τ β ≤
        U_b1 r Φ τ β - U_branch ((1 + r) / 4) ((1 - r) / 4) Φ τ β := by
      change sSup (lorenzBranchG ((1 - r) / 4) ((1 + r) / 4) Φ τ β '' Icc (0 : ℝ) 1) ≤ _
      exact csSup_le hne1 fun z₁ hz₁ => by linarith [h1 z₁ hz₁]
    linarith

/-! ## 6. Elliptic-Cone Anchor Specification (Section 6.1, Eq. `eq:ell_rho`) -/

/-- Closed-form elliptic-cone anchor parameters matching Table 1 / `anchors/*.json`. -/
structure EllSpec where
  r : ℝ
  r_ell0 : ℝ
  r_ell1 : ℝ
  r_sb : ℝ
  c_ell : ℝ
  a_u : ℝ
  a_v : ℝ
  d_ell : ℝ
  eps : ℝ

/-- Variable correlation profile `ρ(x, y)` in Gaussian coordinates (Eq. `eq:ell_rho`). -/
noncomputable def ellRho (sp : EllSpec) (x y : ℝ) : ℝ :=
  sp.r_ell0 + (sp.r_ell1 - sp.r_ell0) *
    Real.exp (-(Real.sqrt (sp.a_u * (x + y) ^ 2 + sp.a_v * (x - y) ^ 2 + sp.d_ell ^ 2) - sp.d_ell))

lemma ellRho_mem_Icc {sp : EllSpec} (hord : sp.r_ell0 ≤ sp.r_ell1)
    (hau : 0 ≤ sp.a_u) (hav : 0 ≤ sp.a_v) (hd : 0 ≤ sp.d_ell) (x y : ℝ) :
    ellRho sp x y ∈ Icc sp.r_ell0 sp.r_ell1 := by
  unfold ellRho
  set R : ℝ := Real.sqrt (sp.a_u * (x + y) ^ 2 + sp.a_v * (x - y) ^ 2 + sp.d_ell ^ 2)
  have hRge : sp.d_ell ≤ R := by
    dsimp [R]
    calc sp.d_ell = Real.sqrt (sp.d_ell ^ 2) := (Real.sqrt_sq hd).symm
      _ ≤ Real.sqrt (sp.a_u * (x + y) ^ 2 + sp.a_v * (x - y) ^ 2 + sp.d_ell ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x + y), sq_nonneg (x - y)])
  have hexp_pos : 0 ≤ Real.exp (-(R - sp.d_ell)) := (Real.exp_pos _).le
  have hexp_le1 : Real.exp (-(R - sp.d_ell)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  constructor <;> nlinarith

end YuQ9.Ell

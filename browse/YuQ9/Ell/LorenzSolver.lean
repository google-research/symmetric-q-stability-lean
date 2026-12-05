/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YuQ9.Ell.Defs

/-!
# `YuQ9.Ell.LorenzSolver`: Separately-Convex & Supermodular Corner Supporting Planes and Lorenz Solver Soundness

Formalizes Lemma 6.4 and the box-uniform Lorenz solver soundness of Section 6.3 of
`refs/yu_q9_end_to_end_proof.tex` (corresponding to `certify_U_ell_box_arb` and
`certify_U_b1_ell_arb` in `certify_phi_ell_global.py`):

1. **One-sided derivatives on `[0, 1]`** (`rightDeriv01`, `leftDeriv01`): for any convex,
   nondecreasing, `1`-Lipschitz function on `[0, 1]`, the right/left derivatives exist everywhere,
   lie in `[0, 1]`, satisfy the exact convex subgradient inequalities up to the boundary endpoints
   `0` and `1`, and agree with the right/left difference-quotient limits.
2. **Lemma 6.4 (`corner_plane_ll`, `corner_plane_ur`)**: for any `Ψ : [0, 1]² → ℝ` that is
   separately convex, supermodular, and coordinatewise `1`-Lipschitz, both corner supporting
   lower planes hold on every sub-rectangle `[a₀, a₁] × [α_l, α_h] ⊆ [0, 1]²` (Eqs. `plane_ll`
   and `plane_ur`), along with outward-rounded subgradient versions (`corner_plane_ll_of_le`,
   `corner_plane_ur_of_ge`).
3. **Box-uniform upper bounds on `lorenzBranchG` (`planeL`, `planeH`)**: exact slopes
   `p_L, q_L, p_H, q_H`, 4-corner formulas matching `certify_U_b1_ell_arb`, convex combination
   `(1 - λ) A_L + λ A_H` maximized at the 4 corners (`lorenzBranchG_le_convexComb_max4`), and
   finite box-cover lift (`U_branch_le_of_cover`, `U_b1_le_of_branch_bounds`).
4. **1D 2-tangent kink-intersection upper bound** (`lorenzObj_le_one_tangent_left`,
   `lorenzObj_le_one_tangent_right`, `lorenzObj_le_two_tangent_kink`) for `certify_U_ell_box_arb`.
-/

namespace YuQ9.Ell

open Set Filter
open scoped Topology

/-! ## 1. One-Sided Derivatives for Convex `1`-Lipschitz Functions on `[0, 1]` -/

/-- Secant slope `(f y - f x) / (y - x)`. -/
noncomputable def secSlope (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (f y - f x) / (y - x)

/-- Monotonicity of secant slopes for a convex function on `[0, 1]`:
if `0 ≤ x < y ≤ z ≤ 1`, then `secSlope f x y ≤ secSlope f x z`. -/
lemma secSlope_mono_right {f : ℝ → ℝ} (hf : ConvexOn ℝ (Icc (0 : ℝ) 1) f)
    {x y z : ℝ} (hx0 : 0 ≤ x) (hxy : x < y) (hyz : y ≤ z) (hz1 : z ≤ 1) :
    secSlope f x y ≤ secSlope f x z := by
  have hxz : 0 < z - x := by linarith
  have hxy' : 0 < y - x := by linarith
  set t : ℝ := (y - x) / (z - x)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := (div_le_one hxz).mpr (by linarith)
  have hy_eq : (1 - t) * x + t * z = y := by
    dsimp [t]; field_simp [hxz.ne']; ring
  have hc := hf.2 (⟨hx0, by linarith⟩ : x ∈ Icc 0 1) (⟨by linarith, hz1⟩ : z ∈ Icc 0 1)
    (by linarith : 0 ≤ 1 - t) ht0 (by ring)
  simp only [smul_eq_mul] at hc
  rw [hy_eq] at hc
  have hdiff : f y - f x ≤ t * (f z - f x) := by linarith
  unfold secSlope
  rw [div_le_div_iff₀ hxy' hxz]
  have hmul : (f y - f x) * (z - x) ≤ (y - x) * (f z - f x) := by
    have := mul_le_mul_of_nonneg_right hdiff hxz.le
    dsimp [t] at this
    have heq : (y - x) / (z - x) * (f z - f x) * (z - x) = (y - x) * (f z - f x) := by
      field_simp [hxz.ne']
    linarith
  linarith

/-- Monotonicity of secant slopes on the left for a convex function on `[0, 1]`:
if `0 ≤ w ≤ y < z ≤ 1`, then `secSlope f w z ≤ secSlope f y z`. -/
lemma secSlope_mono_left {f : ℝ → ℝ} (hf : ConvexOn ℝ (Icc (0 : ℝ) 1) f)
    {w y z : ℝ} (hw0 : 0 ≤ w) (hwy : w ≤ y) (hyz : y < z) (hz1 : z ≤ 1) :
    secSlope f w z ≤ secSlope f y z := by
  have hwz : 0 < z - w := by linarith
  have hyz' : 0 < z - y := by linarith
  set t : ℝ := (z - y) / (z - w)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := (div_le_one hwz).mpr (by linarith)
  have hy_eq : t * w + (1 - t) * z = y := by
    dsimp [t]; field_simp [hwz.ne']; ring
  have hc := hf.2 (⟨hw0, by linarith⟩ : w ∈ Icc 0 1) (⟨by linarith, hz1⟩ : z ∈ Icc 0 1)
    ht0 (by linarith : 0 ≤ 1 - t) (by ring)
  simp only [smul_eq_mul] at hc
  rw [hy_eq] at hc
  have hdiff : t * (f z - f w) ≤ f z - f y := by linarith
  unfold secSlope
  rw [div_le_div_iff₀ hwz hyz']
  have hmul : (z - y) * (f z - f w) ≤ (f z - f y) * (z - w) := by
    have := mul_le_mul_of_nonneg_right hdiff hwz.le
    dsimp [t] at this
    have heq : (z - y) / (z - w) * (f z - f w) * (z - w) = (z - y) * (f z - f w) := by
      field_simp [hwz.ne']
    linarith
  linarith

/-- Right-hand derivative of `f` on `[0, 1]` (extended by `1` at `x = 1`). -/
noncomputable def rightDeriv01 (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < 1 then sInf (secSlope f x '' Ioc x 1) else 1

/-- Left-hand derivative of `f` on `[0, 1]` (extended by `0` at `x = 0`). -/
noncomputable def leftDeriv01 (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then sSup ((fun y => secSlope f y x) '' Ico 0 x) else 0

lemma rightDeriv01_mem_Icc {f : ℝ → ℝ}
    (hlip : ∀ x y, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → x ≤ y → 0 ≤ f y - f x ∧ f y - f x ≤ y - x)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    rightDeriv01 f x ∈ Icc (0 : ℝ) 1 := by
  unfold rightDeriv01
  split_ifs with hx1
  · have hne : (secSlope f x '' Ioc x 1).Nonempty := ⟨secSlope f x 1, 1, ⟨hx1, le_rfl⟩, rfl⟩
    have hlo : ∀ m ∈ secSlope f x '' Ioc x 1, (0 : ℝ) ≤ m := by
      rintro _ ⟨y, hy, rfl⟩
      unfold secSlope
      have hsub := (hlip x y hx ⟨by linarith [hx.1, hy.1], hy.2⟩ hy.1.le).1
      exact div_nonneg hsub (by linarith [hy.1])
    have hhi : secSlope f x 1 ≤ 1 := by
      unfold secSlope
      have hsub := (hlip x 1 hx ⟨zero_le_one, le_rfl⟩ hx.2).2
      exact (div_le_one (by linarith)).mpr hsub
    refine ⟨le_csInf hne hlo, ?_⟩
    exact (csInf_le ⟨0, hlo⟩ ⟨1, ⟨hx1, le_rfl⟩, rfl⟩).trans hhi
  · exact ⟨zero_le_one, le_rfl⟩

lemma leftDeriv01_mem_Icc {f : ℝ → ℝ}
    (hlip : ∀ x y, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → x ≤ y → 0 ≤ f y - f x ∧ f y - f x ≤ y - x)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    leftDeriv01 f x ∈ Icc (0 : ℝ) 1 := by
  unfold leftDeriv01
  split_ifs with hx0
  · have hne : ((fun y => secSlope f y x) '' Ico 0 x).Nonempty := ⟨secSlope f 0 x, 0, ⟨le_rfl, hx0⟩, rfl⟩
    have hhi : ∀ m ∈ (fun y => secSlope f y x) '' Ico 0 x, m ≤ (1 : ℝ) := by
      rintro _ ⟨y, hy, rfl⟩
      unfold secSlope
      have hsub := (hlip y x ⟨hy.1, by linarith [hy.2, hx.2]⟩ hx hy.2.le).2
      exact (div_le_one (by linarith [hy.2])).mpr hsub
    have hlo : 0 ≤ secSlope f 0 x := by
      unfold secSlope
      have hsub := (hlip 0 x ⟨le_rfl, zero_le_one⟩ hx hx.1).1
      exact div_nonneg hsub (by linarith)
    refine ⟨hlo.trans (le_csSup ⟨1, hhi⟩ ⟨0, ⟨le_rfl, hx0⟩, rfl⟩), ?_⟩
    exact csSup_le hne hhi
  · exact ⟨le_rfl, zero_le_one⟩

/-- Right subgradient inequality for convex `1`-Lipschitz `f` on `[0, 1]`:
for all `0 ≤ x ≤ y ≤ 1`, `rightDeriv01 f x * (y - x) ≤ f y - f x`. -/
lemma rightDeriv01_mul_le_sub {f : ℝ → ℝ}
    (hlip : ∀ x y, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → x ≤ y → 0 ≤ f y - f x ∧ f y - f x ≤ y - x)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hxy : x ≤ y) :
    rightDeriv01 f x * (y - x) ≤ f y - f x := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · have hx1 : x < 1 := lt_of_lt_of_le hlt hy.2
    have hbdd : BddBelow (secSlope f x '' Ioc x 1) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      unfold secSlope
      exact div_nonneg (hlip x z hx ⟨by linarith [hx.1, hz.1], hz.2⟩ hz.1.le).1 (by linarith [hz.1])
    have hle : rightDeriv01 f x ≤ secSlope f x y := by
      unfold rightDeriv01
      rw [if_pos hx1]
      exact csInf_le hbdd ⟨y, ⟨hlt, hy.2⟩, rfl⟩
    unfold secSlope at hle
    exact (le_div_iff₀ (by linarith)).mp hle

/-- Left subgradient inequality for convex `1`-Lipschitz `f` on `[0, 1]`:
for all `0 ≤ y ≤ x ≤ 1`, `f x - f y ≤ leftDeriv01 f x * (x - y)`. -/
lemma sub_le_leftDeriv01_mul {f : ℝ → ℝ}
    (hlip : ∀ x y, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → x ≤ y → 0 ≤ f y - f x ∧ f y - f x ≤ y - x)
    {x y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) (hyx : y ≤ x) :
    f x - f y ≤ leftDeriv01 f x * (x - y) := by
  rcases eq_or_lt_of_le hyx with rfl | hlt
  · simp
  · have hx0 : 0 < x := lt_of_le_of_lt hy.1 hlt
    have hbdd : BddAbove ((fun y => secSlope f y x) '' Ico 0 x) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      unfold secSlope
      exact (div_le_one (by linarith [hz.2])).mpr
        (hlip z x ⟨hz.1, by linarith [hz.2, hx.2]⟩ hx hz.2.le).2
    have hle : secSlope f y x ≤ leftDeriv01 f x := by
      unfold leftDeriv01
      rw [if_pos hx0]
      exact le_csSup hbdd ⟨y, ⟨hy.1, hlt⟩, rfl⟩
    unfold secSlope at hle
    exact (div_le_iff₀ (by linarith)).mp hle

/-- `rightDeriv01 f x` is the literal right-hand derivative limit for `x ∈ [0, 1)`. -/
theorem tendsto_secSlope_rightDeriv01 {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc (0 : ℝ) 1) f)
    (hlip : ∀ x y, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → x ≤ y → 0 ≤ f y - f x ∧ f y - f x ≤ y - x)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Tendsto (fun y => secSlope f x y) (𝓝[>] x) (𝓝 (rightDeriv01 f x)) := by
  have hne : (secSlope f x '' Ioc x 1).Nonempty := ⟨secSlope f x 1, 1, ⟨hx1, le_rfl⟩, rfl⟩
  have hbdd : BddBelow (secSlope f x '' Ioc x 1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    unfold secSlope
    exact div_nonneg (hlip x z ⟨hx0, hx1.le⟩ ⟨by linarith [hz.1], hz.2⟩ hz.1.le).1 (by linarith [hz.1])
  have hdef : rightDeriv01 f x = sInf (secSlope f x '' Ioc x 1) := by
    unfold rightDeriv01; rw [if_pos hx1]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, ⟨y₀, hy₀, rfl⟩, hm⟩ := exists_lt_of_csInf_lt hne (show sInf (secSlope f x '' Ioc x 1) < sInf _ + ε by linarith)
  filter_upwards [Ioo_mem_nhdsGT hy₀.1] with y hy
  rw [Real.dist_eq, hdef]
  have hy_mem : y ∈ Ioc x 1 := ⟨hy.1, hy.2.le.trans hy₀.2⟩
  have hlo : sInf (secSlope f x '' Ioc x 1) ≤ secSlope f x y := csInf_le hbdd ⟨y, hy_mem, rfl⟩
  have hhi : secSlope f x y ≤ secSlope f x y₀ := secSlope_mono_right hf hx0 hy.1 hy.2.le hy₀.2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- `leftDeriv01 f x` is the literal left-hand derivative limit for `x ∈ (0, 1]`. -/
theorem tendsto_secSlope_leftDeriv01 {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc (0 : ℝ) 1) f)
    (hlip : ∀ x y, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → x ≤ y → 0 ≤ f y - f x ∧ f y - f x ≤ y - x)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    Tendsto (fun y => secSlope f y x) (𝓝[<] x) (𝓝 (leftDeriv01 f x)) := by
  have hne : ((fun y => secSlope f y x) '' Ico 0 x).Nonempty := ⟨secSlope f 0 x, 0, ⟨le_rfl, hx0⟩, rfl⟩
  have hbdd : BddAbove ((fun y => secSlope f y x) '' Ico 0 x) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    unfold secSlope
    exact (div_le_one (by linarith [hz.2])).mpr
      (hlip z x ⟨hz.1, by linarith [hz.2]⟩ ⟨hx0.le, hx1⟩ hz.2.le).2
  have hdef : leftDeriv01 f x = sSup ((fun y => secSlope f y x) '' Ico 0 x) := by
    unfold leftDeriv01; rw [if_pos hx0]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, ⟨y₀, hy₀, rfl⟩, hm⟩ := exists_lt_of_lt_csSup hne (show sSup _ - ε < sSup ((fun y => secSlope f y x) '' Ico 0 x) by linarith)
  filter_upwards [Ioo_mem_nhdsLT hy₀.2] with y hy
  rw [Real.dist_eq, hdef]
  have hy_mem : y ∈ Ico 0 x := ⟨hy₀.1.trans hy.1.le, hy.2⟩
  have hhi : secSlope f y x ≤ sSup ((fun y => secSlope f y x) '' Ico 0 x) := le_csSup hbdd ⟨y, hy_mem, rfl⟩
  have hlo : secSlope f y₀ x ≤ secSlope f y x := secSlope_mono_left hf hy₀.1 hy.1.le hy.2 hx1
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-! ## 2. Lemma 6.4: Separately-Convex and Supermodular Corner Supporting Planes -/

/-- One-sided right partial derivative `Ψ_a^+(a, α)`. -/
noncomputable def partialRightA (Ψ : ℝ → ℝ → ℝ) (a α : ℝ) : ℝ :=
  rightDeriv01 (fun t => Ψ t α) a

/-- One-sided right partial derivative `Ψ_α^+(a, α)`. -/
noncomputable def partialRightB (Ψ : ℝ → ℝ → ℝ) (a α : ℝ) : ℝ :=
  rightDeriv01 (fun t => Ψ a t) α

/-- One-sided left partial derivative `Ψ_a^-(a, α)`. -/
noncomputable def partialLeftA (Ψ : ℝ → ℝ → ℝ) (a α : ℝ) : ℝ :=
  leftDeriv01 (fun t => Ψ t α) a

/-- One-sided left partial derivative `Ψ_α^-(a, α)`. -/
noncomputable def partialLeftB (Ψ : ℝ → ℝ → ℝ) (a α : ℝ) : ℝ :=
  leftDeriv01 (fun t => Ψ a t) α

lemma partialRightA_mem_Icc {Ψ : ℝ → ℝ → ℝ} (hlip : CoordOneLipschitzOn01 Ψ)
    {a α : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hα : α ∈ Icc (0 : ℝ) 1) :
    partialRightA Ψ a α ∈ Icc (0 : ℝ) 1 :=
  rightDeriv01_mem_Icc (fun x y hx hy hxy => hlip.1 x y α hx hy hxy hα) ha

lemma partialRightB_mem_Icc {Ψ : ℝ → ℝ → ℝ} (hlip : CoordOneLipschitzOn01 Ψ)
    {a α : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hα : α ∈ Icc (0 : ℝ) 1) :
    partialRightB Ψ a α ∈ Icc (0 : ℝ) 1 :=
  rightDeriv01_mem_Icc (fun x y hx hy hxy => hlip.2 a x y ha hx hy hxy) hα

lemma partialLeftA_mem_Icc {Ψ : ℝ → ℝ → ℝ} (hlip : CoordOneLipschitzOn01 Ψ)
    {a α : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hα : α ∈ Icc (0 : ℝ) 1) :
    partialLeftA Ψ a α ∈ Icc (0 : ℝ) 1 :=
  leftDeriv01_mem_Icc (fun x y hx hy hxy => hlip.1 x y α hx hy hxy hα) ha

lemma partialLeftB_mem_Icc {Ψ : ℝ → ℝ → ℝ} (hlip : CoordOneLipschitzOn01 Ψ)
    {a α : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hα : α ∈ Icc (0 : ℝ) 1) :
    partialLeftB Ψ a α ∈ Icc (0 : ℝ) 1 :=
  leftDeriv01_mem_Icc (fun x y hx hy hxy => hlip.2 a x y ha hx hy hxy) hα

/-- **Lemma 6.4, Eq. `eq:plane_ll` (Lower-left corner supporting plane):**
For supermodular, separately-convex, coordinatewise `1`-Lipschitz `Ψ` on `[0, 1]²`,
on every rectangle `[a₀, a₁] × [α_l, α_h] ⊆ [0, 1]²`:
`Ψ(a, α) ≥ Ψ(a₀, α_l) + Ψ_a^+(a₀, α_l) (a - a₀) + Ψ_α^+(a₀, α_l) (α - α_l)`. -/
theorem corner_plane_ll {Ψ : ℝ → ℝ → ℝ}
    (_hconv : SeparatelyConvexOn01 Ψ) (hsup : SupermodularOn01 Ψ) (hlip : CoordOneLipschitzOn01 Ψ)
    {a₀ a₁ α_l α_h a α : ℝ}
    (ha₀ : a₀ ∈ Icc (0 : ℝ) 1) (ha₁ : a₁ ∈ Icc (0 : ℝ) 1)
    (hαl : α_l ∈ Icc (0 : ℝ) 1) (hαh : α_h ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc a₀ a₁) (hα : α ∈ Icc α_l α_h) :
    Ψ a₀ α_l + partialRightA Ψ a₀ α_l * (a - a₀) + partialRightB Ψ a₀ α_l * (α - α_l) ≤ Ψ a α := by
  have ha_mem : a ∈ Icc (0 : ℝ) 1 := ⟨ha₀.1.trans ha.1, ha.2.trans ha₁.2⟩
  have hα_mem : α ∈ Icc (0 : ℝ) 1 := ⟨hαl.1.trans hα.1, hα.2.trans hαh.2⟩
  have hsm := hsup a₀ a α_l α ha₀ ha_mem ha.1 hαl hα_mem hα.1
  have h1 := rightDeriv01_mul_le_sub (f := fun t => Ψ t α_l)
    (fun x y hx hy hxy => hlip.1 x y α_l hx hy hxy hαl) ha₀ ha_mem ha.1
  have h2 := rightDeriv01_mul_le_sub (f := fun t => Ψ a₀ t)
    (fun x y hx hy hxy => hlip.2 a₀ x y ha₀ hx hy hxy) hαl hα_mem hα.1
  unfold partialRightA partialRightB
  linarith

/-- **Lemma 6.4, Eq. `eq:plane_ur` (Upper-right corner supporting plane):**
On every rectangle `[a₀, a₁] × [α_l, α_h] ⊆ [0, 1]²`:
`Ψ(a, α) ≥ Ψ(a₁, α_h) - Ψ_a^-(a₁, α_h) (a₁ - a) - Ψ_α^-(a₁, α_h) (α_h - α)`. -/
theorem corner_plane_ur {Ψ : ℝ → ℝ → ℝ}
    (_hconv : SeparatelyConvexOn01 Ψ) (hsup : SupermodularOn01 Ψ) (hlip : CoordOneLipschitzOn01 Ψ)
    {a₀ a₁ α_l α_h a α : ℝ}
    (ha₀ : a₀ ∈ Icc (0 : ℝ) 1) (ha₁ : a₁ ∈ Icc (0 : ℝ) 1)
    (hαl : α_l ∈ Icc (0 : ℝ) 1) (hαh : α_h ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc a₀ a₁) (hα : α ∈ Icc α_l α_h) :
    Ψ a₁ α_h - partialLeftA Ψ a₁ α_h * (a₁ - a) - partialLeftB Ψ a₁ α_h * (α_h - α) ≤ Ψ a α := by
  have ha_mem : a ∈ Icc (0 : ℝ) 1 := ⟨ha₀.1.trans ha.1, ha.2.trans ha₁.2⟩
  have hα_mem : α ∈ Icc (0 : ℝ) 1 := ⟨hαl.1.trans hα.1, hα.2.trans hαh.2⟩
  have hsm := hsup a a₁ α α_h ha_mem ha₁ ha.2 hα_mem hαh hα.2
  have h1 := sub_le_leftDeriv01_mul (f := fun t => Ψ t α_h)
    (fun x y hx hy hxy => hlip.1 x y α_h hx hy hxy hαh) ha_mem ha₁ ha.2
  have h2 := sub_le_leftDeriv01_mul (f := fun t => Ψ a₁ t)
    (fun x y hx hy hxy => hlip.2 a₁ x y ha₁ hx hy hxy) hα_mem hαh hα.2
  unfold partialLeftA partialLeftB
  linarith

/-- Outward-rounded lower-left corner plane: holds for any lower bounds `p_lo ≤ Ψ(a₀, α_l)`,
`ga_r ≤ Ψ_a^+(a₀, α_l)`, `gα_r ≤ Ψ_α^+(a₀, α_l)`. -/
theorem corner_plane_ll_of_le {Ψ : ℝ → ℝ → ℝ}
    (hconv : SeparatelyConvexOn01 Ψ) (hsup : SupermodularOn01 Ψ) (hlip : CoordOneLipschitzOn01 Ψ)
    {a₀ a₁ α_l α_h a α p_lo ga_r gα_r : ℝ}
    (ha₀ : a₀ ∈ Icc (0 : ℝ) 1) (ha₁ : a₁ ∈ Icc (0 : ℝ) 1)
    (hαl : α_l ∈ Icc (0 : ℝ) 1) (hαh : α_h ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc a₀ a₁) (hα : α ∈ Icc α_l α_h)
    (hp : p_lo ≤ Ψ a₀ α_l) (hga : ga_r ≤ partialRightA Ψ a₀ α_l) (hgα : gα_r ≤ partialRightB Ψ a₀ α_l) :
    p_lo + ga_r * (a - a₀) + gα_r * (α - α_l) ≤ Ψ a α := by
  have h := corner_plane_ll hconv hsup hlip ha₀ ha₁ hαl hαh ha hα
  have h1 : ga_r * (a - a₀) ≤ partialRightA Ψ a₀ α_l * (a - a₀) :=
    mul_le_mul_of_nonneg_right hga (by linarith [ha.1])
  have h2 : gα_r * (α - α_l) ≤ partialRightB Ψ a₀ α_l * (α - α_l) :=
    mul_le_mul_of_nonneg_right hgα (by linarith [hα.1])
  linarith

/-- Outward-rounded upper-right corner plane: holds for any lower bound `p_lo ≤ Ψ(a₁, α_h)` and
upper bounds `Ψ_a^-(a₁, α_h) ≤ ga_l`, `Ψ_α^-(a₁, α_h) ≤ gα_l`. -/
theorem corner_plane_ur_of_ge {Ψ : ℝ → ℝ → ℝ}
    (hconv : SeparatelyConvexOn01 Ψ) (hsup : SupermodularOn01 Ψ) (hlip : CoordOneLipschitzOn01 Ψ)
    {a₀ a₁ α_l α_h a α p_lo ga_l gα_l : ℝ}
    (ha₀ : a₀ ∈ Icc (0 : ℝ) 1) (ha₁ : a₁ ∈ Icc (0 : ℝ) 1)
    (hαl : α_l ∈ Icc (0 : ℝ) 1) (hαh : α_h ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc a₀ a₁) (hα : α ∈ Icc α_l α_h)
    (hp : p_lo ≤ Ψ a₁ α_h) (hga : partialLeftA Ψ a₁ α_h ≤ ga_l) (hgα : partialLeftB Ψ a₁ α_h ≤ gα_l) :
    p_lo - ga_l * (a₁ - a) - gα_l * (α_h - α) ≤ Ψ a α := by
  have h := corner_plane_ur hconv hsup hlip ha₀ ha₁ hαl hαh ha hα
  have h1 : partialLeftA Ψ a₁ α_h * (a₁ - a) ≤ ga_l * (a₁ - a) :=
    mul_le_mul_of_nonneg_right hga (by linarith [ha.2])
  have h2 : partialLeftB Ψ a₁ α_h * (α_h - α) ≤ gα_l * (α_h - α) :=
    mul_le_mul_of_nonneg_right hgα (by linarith [hα.2])
  linarith

/-! ## 3. Box-Uniform Affine Upper Planes on `lorenzBranchG` (Section 6.3) -/

/-- Exact `β`-slope `(1/2)(w_b g_{a,2} - w_a g_{a,1})` of the affine upper plane (Section 6.3). -/
noncomputable def planeSlopeP (wa wb ga1 ga2 : ℝ) : ℝ :=
  (1 / 2) * (wb * ga2 - wa * ga1)

/-- Exact `α`-slope `(1 - τ)/2 - (w_a g_{α,1} + w_b g_{α,2})` of the affine upper plane (Section 6.3). -/
noncomputable def planeSlopeQ (τ wa wb gb1 gb2 : ℝ) : ℝ :=
  (1 - τ) / 2 - (wa * gb1 + wb * gb2)

/-- Lower-left affine upper plane `A_L(β, α)` on `[b₀, b₁] × [α_l, α_h]` built from lower-left
corner planes at `((1 + b₀)/2, α_l)` and `((1 - b₁)/2, α_l)`. -/
noncomputable def planeL (τ wa wb b₀ b₁ α_l p1 ga1 gb1 p2 ga2 gb2 β α : ℝ) : ℝ :=
  ((1 - τ) / 2) * α -
    wa * (p1 + ga1 * ((1 + β) / 2 - (1 + b₀) / 2) + gb1 * (α - α_l)) -
    wb * (p2 + ga2 * ((1 - β) / 2 - (1 - b₁) / 2) + gb2 * (α - α_l))

/-- Upper-right affine upper plane `A_H(β, α)` on `[b₀, b₁] × [α_l, α_h]` built from upper-right
corner planes at `((1 + b₁)/2, α_h)` and `((1 - b₀)/2, α_h)`. -/
noncomputable def planeH (τ wa wb b₀ b₁ α_h p1 ga1 gb1 p2 ga2 gb2 β α : ℝ) : ℝ :=
  ((1 - τ) / 2) * α -
    wa * (p1 - ga1 * ((1 + b₁) / 2 - (1 + β) / 2) - gb1 * (α_h - α)) -
    wb * (p2 - ga2 * ((1 - b₀) / 2 - (1 - β) / 2) - gb2 * (α_h - α))

/-- Exact affine representation of `A_L` with slopes `p_L` and `q_L` (Section 6.3). -/
lemma planeL_eq_affine (τ wa wb b₀ b₁ α_l p1 ga1 gb1 p2 ga2 gb2 β α : ℝ) :
    planeL τ wa wb b₀ b₁ α_l p1 ga1 gb1 p2 ga2 gb2 β α =
      planeL τ wa wb b₀ b₁ α_l p1 ga1 gb1 p2 ga2 gb2 b₀ α_l +
      planeSlopeP wa wb ga1 ga2 * (β - b₀) +
      planeSlopeQ τ wa wb gb1 gb2 * (α - α_l) := by
  unfold planeL planeSlopeP planeSlopeQ
  ring

/-- Exact affine representation of `A_H` with slopes `p_H` and `q_H` (Section 6.3). -/
lemma planeH_eq_affine (τ wa wb b₀ b₁ α_h p1 ga1 gb1 p2 ga2 gb2 β α : ℝ) :
    planeH τ wa wb b₀ b₁ α_h p1 ga1 gb1 p2 ga2 gb2 β α =
      planeH τ wa wb b₀ b₁ α_h p1 ga1 gb1 p2 ga2 gb2 b₁ α_h -
      planeSlopeP wa wb ga1 ga2 * (b₁ - β) -
      planeSlopeQ τ wa wb gb1 gb2 * (α_h - α) := by
  unfold planeH planeSlopeP planeSlopeQ
  ring

/-- Exact 4-corner values of `A_L` matching `v00, v10, v01, v11` in `certify_U_b1_ell_arb`. -/
lemma planeL_corners (τ wa wb b₀ b₁ α_l α_h p1 ga1 gb1 p2 ga2 gb2 : ℝ) :
    let hdb := (b₁ - b₀) / 2
    let daw := α_h - α_l
    planeL τ wa wb b₀ b₁ α_l p1 ga1 gb1 p2 ga2 gb2 b₀ α_l =
      ((1 - τ) / 2) * α_l - (wa * p1 + wb * (p2 + ga2 * hdb)) ∧
    planeL τ wa wb b₀ b₁ α_l p1 ga1 gb1 p2 ga2 gb2 b₁ α_l =
      ((1 - τ) / 2) * α_l - (wa * (p1 + ga1 * hdb) + wb * p2) ∧
    planeL τ wa wb b₀ b₁ α_l p1 ga1 gb1 p2 ga2 gb2 b₀ α_h =
      ((1 - τ) / 2) * α_h - (wa * (p1 + gb1 * daw) + wb * (p2 + ga2 * hdb + gb2 * daw)) ∧
    planeL τ wa wb b₀ b₁ α_l p1 ga1 gb1 p2 ga2 gb2 b₁ α_h =
      ((1 - τ) / 2) * α_h - (wa * (p1 + ga1 * hdb + gb1 * daw) + wb * (p2 + gb2 * daw)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold planeL <;> ring

/-- Exact 4-corner values of `A_H` matching `u00, u10, u01, u11` in `certify_U_b1_ell_arb`. -/
lemma planeH_corners (τ wa wb b₀ b₁ α_l α_h p1 ga1 gb1 p2 ga2 gb2 : ℝ) :
    let hdb := (b₁ - b₀) / 2
    let daw := α_h - α_l
    planeH τ wa wb b₀ b₁ α_h p1 ga1 gb1 p2 ga2 gb2 b₀ α_l =
      ((1 - τ) / 2) * α_l - (wa * (p1 - ga1 * hdb - gb1 * daw) + wb * (p2 - gb2 * daw)) ∧
    planeH τ wa wb b₀ b₁ α_h p1 ga1 gb1 p2 ga2 gb2 b₁ α_l =
      ((1 - τ) / 2) * α_l - (wa * (p1 - gb1 * daw) + wb * (p2 - ga2 * hdb - gb2 * daw)) ∧
    planeH τ wa wb b₀ b₁ α_h p1 ga1 gb1 p2 ga2 gb2 b₀ α_h =
      ((1 - τ) / 2) * α_h - (wa * (p1 - ga1 * hdb) + wb * p2) ∧
    planeH τ wa wb b₀ b₁ α_h p1 ga1 gb1 p2 ga2 gb2 b₁ α_h =
      ((1 - τ) / 2) * α_h - (wa * p1 + wb * (p2 - ga2 * hdb)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold planeH <;> ring

/-- **Soundness of lower-left plane `A_L`:**
If `Ψ₁ ≤ Φ` and `Ψ₂ ≤ Φ` on `[0, 1]²` are separately convex, supermodular, and coordinatewise
`1`-Lipschitz, and `(p1, ga1, gb1)`, `(p2, ga2, gb2)` are lower bounds at `((1+b₀)/2, α_l)` and
`((1-b₁)/2, α_l)` respectively, then `G(β, α) ≤ A_L(β, α)` on `[b₀, b₁] × [α_l, α_h]`. -/
theorem lorenzBranchG_le_planeL
    {Φ Ψ₁ Ψ₂ : ℝ → ℝ → ℝ}
    (hΨ₁_le : ∀ a ∈ Icc (0 : ℝ) 1, ∀ α ∈ Icc (0 : ℝ) 1, Ψ₁ a α ≤ Φ a α)
    (hΨ₂_le : ∀ a ∈ Icc (0 : ℝ) 1, ∀ α ∈ Icc (0 : ℝ) 1, Ψ₂ a α ≤ Φ a α)
    (hconv1 : SeparatelyConvexOn01 Ψ₁) (hsup1 : SupermodularOn01 Ψ₁) (hlip1 : CoordOneLipschitzOn01 Ψ₁)
    (hconv2 : SeparatelyConvexOn01 Ψ₂) (hsup2 : SupermodularOn01 Ψ₂) (hlip2 : CoordOneLipschitzOn01 Ψ₂)
    {τ wa wb b₀ b₁ α_l α_h p1 ga1 gb1 p2 ga2 gb2 β α : ℝ}
    (hwa : 0 ≤ wa) (hwb : 0 ≤ wb)
    (hb₀ : b₀ ∈ Icc (-1 : ℝ) 1) (hb₁ : b₁ ∈ Icc (-1 : ℝ) 1)
    (hαl : α_l ∈ Icc (0 : ℝ) 1) (hαh : α_h ∈ Icc (0 : ℝ) 1)
    (hβ : β ∈ Icc b₀ b₁) (hα : α ∈ Icc α_l α_h)
    (hp1 : p1 ≤ Ψ₁ ((1 + b₀) / 2) α_l)
    (hga1 : ga1 ≤ partialRightA Ψ₁ ((1 + b₀) / 2) α_l)
    (hgb1 : gb1 ≤ partialRightB Ψ₁ ((1 + b₀) / 2) α_l)
    (hp2 : p2 ≤ Ψ₂ ((1 - b₁) / 2) α_l)
    (hga2 : ga2 ≤ partialRightA Ψ₂ ((1 - b₁) / 2) α_l)
    (hgb2 : gb2 ≤ partialRightB Ψ₂ ((1 - b₁) / 2) α_l) :
    lorenzBranchG wa wb Φ τ β α ≤ planeL τ wa wb b₀ b₁ α_l p1 ga1 gb1 p2 ga2 gb2 β α := by
  have hmp0 : (1 + b₀) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hb₀.1], by linarith [hb₀.2]⟩
  have hmp1 : (1 + b₁) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hb₁.1], by linarith [hb₁.2]⟩
  have hmm0 : (1 - b₁) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hb₁.2], by linarith [hb₁.1]⟩
  have hmm1 : (1 - b₀) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hb₀.2], by linarith [hb₀.1]⟩
  have hmp : (1 + β) / 2 ∈ Icc ((1 + b₀) / 2) ((1 + b₁) / 2) := ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
  have hmm : (1 - β) / 2 ∈ Icc ((1 - b₁) / 2) ((1 - b₀) / 2) := ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
  have hmp_01 : (1 + β) / 2 ∈ Icc (0 : ℝ) 1 := ⟨hmp0.1.trans hmp.1, hmp.2.trans hmp1.2⟩
  have hmm_01 : (1 - β) / 2 ∈ Icc (0 : ℝ) 1 := ⟨hmm0.1.trans hmm.1, hmm.2.trans hmm1.2⟩
  have hα_01 : α ∈ Icc (0 : ℝ) 1 := ⟨hαl.1.trans hα.1, hα.2.trans hαh.2⟩
  have h1 := (corner_plane_ll_of_le hconv1 hsup1 hlip1 hmp0 hmp1 hαl hαh hmp hα hp1 hga1 hgb1).trans
    (hΨ₁_le _ hmp_01 _ hα_01)
  have h2 := (corner_plane_ll_of_le hconv2 hsup2 hlip2 hmm0 hmm1 hαl hαh hmm hα hp2 hga2 hgb2).trans
    (hΨ₂_le _ hmm_01 _ hα_01)
  unfold lorenzBranchG planeL
  nlinarith

/-- **Soundness of upper-right plane `A_H`:**
If `Ψ₁ ≤ Φ` and `Ψ₂ ≤ Φ` on `[0, 1]²` are separately convex, supermodular, and coordinatewise
`1`-Lipschitz, and `(p1, ga1, gb1)`, `(p2, ga2, gb2)` are value lower bounds and left-partial upper
bounds at `((1+b₁)/2, α_h)` and `((1-b₀)/2, α_h)` respectively, then `G(β, α) ≤ A_H(β, α)` on
`[b₀, b₁] × [α_l, α_h]`. -/
theorem lorenzBranchG_le_planeH
    {Φ Ψ₁ Ψ₂ : ℝ → ℝ → ℝ}
    (hΨ₁_le : ∀ a ∈ Icc (0 : ℝ) 1, ∀ α ∈ Icc (0 : ℝ) 1, Ψ₁ a α ≤ Φ a α)
    (hΨ₂_le : ∀ a ∈ Icc (0 : ℝ) 1, ∀ α ∈ Icc (0 : ℝ) 1, Ψ₂ a α ≤ Φ a α)
    (hconv1 : SeparatelyConvexOn01 Ψ₁) (hsup1 : SupermodularOn01 Ψ₁) (hlip1 : CoordOneLipschitzOn01 Ψ₁)
    (hconv2 : SeparatelyConvexOn01 Ψ₂) (hsup2 : SupermodularOn01 Ψ₂) (hlip2 : CoordOneLipschitzOn01 Ψ₂)
    {τ wa wb b₀ b₁ α_l α_h p1 ga1 gb1 p2 ga2 gb2 β α : ℝ}
    (hwa : 0 ≤ wa) (hwb : 0 ≤ wb)
    (hb₀ : b₀ ∈ Icc (-1 : ℝ) 1) (hb₁ : b₁ ∈ Icc (-1 : ℝ) 1)
    (hαl : α_l ∈ Icc (0 : ℝ) 1) (hαh : α_h ∈ Icc (0 : ℝ) 1)
    (hβ : β ∈ Icc b₀ b₁) (hα : α ∈ Icc α_l α_h)
    (hp1 : p1 ≤ Ψ₁ ((1 + b₁) / 2) α_h)
    (hga1 : partialLeftA Ψ₁ ((1 + b₁) / 2) α_h ≤ ga1)
    (hgb1 : partialLeftB Ψ₁ ((1 + b₁) / 2) α_h ≤ gb1)
    (hp2 : p2 ≤ Ψ₂ ((1 - b₀) / 2) α_h)
    (hga2 : partialLeftA Ψ₂ ((1 - b₀) / 2) α_h ≤ ga2)
    (hgb2 : partialLeftB Ψ₂ ((1 - b₀) / 2) α_h ≤ gb2) :
    lorenzBranchG wa wb Φ τ β α ≤ planeH τ wa wb b₀ b₁ α_h p1 ga1 gb1 p2 ga2 gb2 β α := by
  have hmp0 : (1 + b₀) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hb₀.1], by linarith [hb₀.2]⟩
  have hmp1 : (1 + b₁) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hb₁.1], by linarith [hb₁.2]⟩
  have hmm0 : (1 - b₁) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hb₁.2], by linarith [hb₁.1]⟩
  have hmm1 : (1 - b₀) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hb₀.2], by linarith [hb₀.1]⟩
  have hmp : (1 + β) / 2 ∈ Icc ((1 + b₀) / 2) ((1 + b₁) / 2) := ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
  have hmm : (1 - β) / 2 ∈ Icc ((1 - b₁) / 2) ((1 - b₀) / 2) := ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
  have hmp_01 : (1 + β) / 2 ∈ Icc (0 : ℝ) 1 := ⟨hmp0.1.trans hmp.1, hmp.2.trans hmp1.2⟩
  have hmm_01 : (1 - β) / 2 ∈ Icc (0 : ℝ) 1 := ⟨hmm0.1.trans hmm.1, hmm.2.trans hmm1.2⟩
  have hα_01 : α ∈ Icc (0 : ℝ) 1 := ⟨hαl.1.trans hα.1, hα.2.trans hαh.2⟩
  have h1 := (corner_plane_ur_of_ge hconv1 hsup1 hlip1 hmp0 hmp1 hαl hαh hmp hα hp1 hga1 hgb1).trans
    (hΨ₁_le _ hmp_01 _ hα_01)
  have h2 := (corner_plane_ur_of_ge hconv2 hsup2 hlip2 hmm0 hmm1 hαl hαh hmm hα hp2 hga2 hgb2).trans
    (hΨ₂_le _ hmm_01 _ hα_01)
  unfold lorenzBranchG planeH
  nlinarith

/-- Any affine function `c + p β + q α` on a rectangle `[b₀, b₁] × [α_l, α_h]` is bounded above
by the maximum of its four corner values. -/
theorem affine_le_max4_corners (c p q b₀ b₁ α_l α_h β α : ℝ)
    (hβ : β ∈ Icc b₀ b₁) (hα : α ∈ Icc α_l α_h) :
    c + p * β + q * α ≤
      max (max (c + p * b₀ + q * α_l) (c + p * b₁ + q * α_l))
          (max (c + p * b₀ + q * α_h) (c + p * b₁ + q * α_h)) := by
  have hp : p * β ≤ max (p * b₀) (p * b₁) := by
    rcases le_total 0 p with hp0 | hp0
    · exact (mul_le_mul_of_nonneg_left hβ.2 hp0).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hβ.1 hp0).trans (le_max_left _ _)
  have hq : q * α ≤ max (q * α_l) (q * α_h) := by
    rcases le_total 0 q with hq0 | hq0
    · exact (mul_le_mul_of_nonneg_left hα.2 hq0).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hα.1 hq0).trans (le_max_left _ _)
  rcases max_choice (p * b₀) (p * b₁) with hp_eq | hp_eq <;>
    rcases max_choice (q * α_l) (q * α_h) with hq_eq | hq_eq
  · exact le_trans (by linarith) ((le_max_left _ _).trans (le_max_left _ _))
  · exact le_trans (by linarith) ((le_max_left _ _).trans (le_max_right _ _))
  · exact le_trans (by linarith) ((le_max_right _ _).trans (le_max_left _ _))
  · exact le_trans (by linarith) ((le_max_right _ _).trans (le_max_right _ _))

/-- **Convex combination corner bound (`(1 - λ) A_L + λ A_H`, Section 6.3):**
For any `A_L, A_H` affine upper bounds on `G` over `[b₀, b₁] × [α_l, α_h]` and any `λ ∈ [0, 1]`,
`G(β, α)` is bounded above by the maximum of the four corner values of `(1 - λ) A_L + λ A_H`. -/
theorem lorenzBranchG_le_convexComb_max4
    {G : ℝ → ℝ → ℝ} {b₀ b₁ α_l α_h lam cL pL qL cH pH qH : ℝ}
    (hlam : lam ∈ Icc (0 : ℝ) 1)
    (hL : ∀ β ∈ Icc b₀ b₁, ∀ α ∈ Icc α_l α_h, G β α ≤ cL + pL * β + qL * α)
    (hH : ∀ β ∈ Icc b₀ b₁, ∀ α ∈ Icc α_l α_h, G β α ≤ cH + pH * β + qH * α)
    {β α : ℝ} (hβ : β ∈ Icc b₀ b₁) (hα : α ∈ Icc α_l α_h) :
    let comb := fun b a => (1 - lam) * (cL + pL * b + qL * a) + lam * (cH + pH * b + qH * a)
    G β α ≤ max (max (comb b₀ α_l) (comb b₁ α_l)) (max (comb b₀ α_h) (comb b₁ α_h)) := by
  intro comb
  have h1 := hL β hβ α hα
  have h2 := hH β hβ α hα
  have hcomb_le : G β α ≤ comb β α := by
    dsimp [comb]
    have : G β α = (1 - lam) * G β α + lam * G β α := by ring
    rw [this]
    have h1m : 0 ≤ 1 - lam := by linarith [hlam.2]
    nlinarith [hlam.1]
  have hrew : ∀ b a, comb b a =
      ((1 - lam) * cL + lam * cH) + ((1 - lam) * pL + lam * pH) * b +
      ((1 - lam) * qL + lam * qH) * a := fun b a => by dsimp [comb]; ring
  refine hcomb_le.trans ?_
  simp_rw [hrew]
  exact affine_le_max4_corners _ _ _ b₀ b₁ α_l α_h β α hβ hα

/-- Direct specialization to `planeL` and `planeH`: any convex combination `(1 - λ) planeL + λ planeH`
with `λ ∈ [0, 1]` is bounded by the max of its four corner values on `[b₀, b₁] × [α_l, α_h]`. -/
theorem planeLH_convexComb_le_max4
    {G : ℝ → ℝ → ℝ}
    {τ wa wb b₀ b₁ α_l α_h p1L ga1L gb1L p2L ga2L gb2L p1H ga1H gb1H p2H ga2H gb2H lam : ℝ}
    (hlam : lam ∈ Icc (0 : ℝ) 1)
    (hL : ∀ β ∈ Icc b₀ b₁, ∀ α ∈ Icc α_l α_h,
      G β α ≤ planeL τ wa wb b₀ b₁ α_l p1L ga1L gb1L p2L ga2L gb2L β α)
    (hH : ∀ β ∈ Icc b₀ b₁, ∀ α ∈ Icc α_l α_h,
      G β α ≤ planeH τ wa wb b₀ b₁ α_h p1H ga1H gb1H p2H ga2H gb2H β α)
    {β α : ℝ} (hβ : β ∈ Icc b₀ b₁) (hα : α ∈ Icc α_l α_h) :
    let comb := fun b a =>
      (1 - lam) * planeL τ wa wb b₀ b₁ α_l p1L ga1L gb1L p2L ga2L gb2L b a +
      lam * planeH τ wa wb b₀ b₁ α_h p1H ga1H gb1H p2H ga2H gb2H b a
    G β α ≤ max (max (comb b₀ α_l) (comb b₁ α_l)) (max (comb b₀ α_h) (comb b₁ α_h)) := by
  intro comb
  set pL := planeSlopeP wa wb ga1L gb1L
  -- Use `planeL_eq_affine` and `planeH_eq_affine`.
  set cL0 := planeL τ wa wb b₀ b₁ α_l p1L ga1L gb1L p2L ga2L gb2L b₀ α_l -
    planeSlopeP wa wb ga1L ga2L * b₀ - planeSlopeQ τ wa wb gb1L gb2L * α_l
  set cH0 := planeH τ wa wb b₀ b₁ α_h p1H ga1H gb1H p2H ga2H gb2H b₁ α_h -
    planeSlopeP wa wb ga1H ga2H * b₁ - planeSlopeQ τ wa wb gb1H gb2H * α_h
  have hLeq : ∀ b a, planeL τ wa wb b₀ b₁ α_l p1L ga1L gb1L p2L ga2L gb2L b a =
      cL0 + planeSlopeP wa wb ga1L ga2L * b + planeSlopeQ τ wa wb gb1L gb2L * a := fun b a => by
    rw [planeL_eq_affine]; dsimp [cL0]; ring
  have hHeq : ∀ b a, planeH τ wa wb b₀ b₁ α_h p1H ga1H gb1H p2H ga2H gb2H b a =
      cH0 + planeSlopeP wa wb ga1H ga2H * b + planeSlopeQ τ wa wb gb1H gb2H * a := fun b a => by
    rw [planeH_eq_affine]; dsimp [cH0]; ring
  have hcomb_eq : ∀ b a, comb b a =
      (1 - lam) * (cL0 + planeSlopeP wa wb ga1L ga2L * b + planeSlopeQ τ wa wb gb1L gb2L * a) +
      lam * (cH0 + planeSlopeP wa wb ga1H ga2H * b + planeSlopeQ τ wa wb gb1H gb2H * a) :=
    fun b a => by dsimp [comb]; rw [hLeq, hHeq]
  simp_rw [hcomb_eq]
  exact lorenzBranchG_le_convexComb_max4 hlam
    (fun b hb a ha => by rw [← hLeq]; exact hL b hb a ha)
    (fun b hb a ha => by rw [← hHeq]; exact hH b hb a ha)
    hβ hα

/-! ## 4. 1D Lorenz Solver Soundness (`certify_U_ell_box_arb`) -/

/-- Left-endpoint tangent bound on `[α_l, α_h]` for `lorenzObj Φ τ μ α = (1 - τ) α - Φ(1 - μ, α)`
when `Ψ(1 - μ, ·) ≤ Φ(1 - μ, ·)` is convex with lower bound `pl ≤ Ψ(1 - μ, α_l)` and
slope lower bound `sl ≤ Ψ_α^+(1 - μ, α_l)`. -/
theorem lorenzObj_le_one_tangent_left
    {Φ : ℝ → ℝ → ℝ} {τ μ α_l α_h pl sl α : ℝ}
    (hα : α ∈ Icc α_l α_h)
    (hsub : ∀ a ∈ Icc α_l α_h, pl + sl * (a - α_l) ≤ Φ (1 - μ) a) :
    lorenzObj Φ τ μ α ≤ (1 - τ) * α_l - pl + max (1 - τ - sl) 0 * (α_h - α_l) := by
  have h1 := hsub α hα
  have hstep : (1 - τ) * α - (pl + sl * (α - α_l)) =
      (1 - τ) * α_l - pl + (1 - τ - sl) * (α - α_l) := by ring
  have h2 : (1 - τ - sl) * (α - α_l) ≤ max (1 - τ - sl) 0 * (α_h - α_l) := by
    calc (1 - τ - sl) * (α - α_l)
        ≤ max (1 - τ - sl) 0 * (α - α_l) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith [hα.1])
      _ ≤ max (1 - τ - sl) 0 * (α_h - α_l) :=
          mul_le_mul_of_nonneg_left (by linarith [hα.2]) (le_max_right _ _)
  unfold lorenzObj
  linarith

/-- Right-endpoint tangent bound on `[α_l, α_h]` for `lorenzObj Φ τ μ α`. -/
theorem lorenzObj_le_one_tangent_right
    {Φ : ℝ → ℝ → ℝ} {τ μ α_l α_h ph sh α : ℝ}
    (hα : α ∈ Icc α_l α_h)
    (hsub : ∀ a ∈ Icc α_l α_h, ph - sh * (α_h - a) ≤ Φ (1 - μ) a) :
    lorenzObj Φ τ μ α ≤ (1 - τ) * α_h - ph + max (sh - (1 - τ)) 0 * (α_h - α_l) := by
  have h1 := hsub α hα
  have hstep : (1 - τ) * α - (ph - sh * (α_h - α)) =
      (1 - τ) * α_h - ph + (sh - (1 - τ)) * (α_h - α) := by ring
  have h2 : (sh - (1 - τ)) * (α_h - α) ≤ max (sh - (1 - τ)) 0 * (α_h - α_l) := by
    calc (sh - (1 - τ)) * (α_h - α)
        ≤ max (sh - (1 - τ)) 0 * (α_h - α) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith [hα.2])
      _ ≤ max (sh - (1 - τ)) 0 * (α_h - α_l) :=
          mul_le_mul_of_nonneg_left (by linarith [hα.1]) (le_max_right _ _)
  unfold lorenzObj
  linarith

/-- **2-tangent kink-intersection upper bound** (`u_k` in `certify_U_ell_box_arb`):
when two supporting lower lines `pl + sl * (α - α_l)` and `ph - sh * (α_h - α)` satisfy
`sl < 1 - τ < sh`, the maximum of `lorenzObj Φ τ μ α` on `[α_l, α_h]` is bounded by the
intersection height at `d_int = (pl - ph + sh * (α_h - α_l)) / (sh - sl)` clamped to `[0, α_h - α_l]`. -/
theorem lorenzObj_le_two_tangent_kink
    {Φ : ℝ → ℝ → ℝ} {τ μ α_l α_h pl sl ph sh α : ℝ}
    (hα : α ∈ Icc α_l α_h)
    (hsl : sl < 1 - τ) (hsh : 1 - τ < sh)
    (hsubL : ∀ a ∈ Icc α_l α_h, pl + sl * (a - α_l) ≤ Φ (1 - μ) a)
    (hsubH : ∀ a ∈ Icc α_l α_h, ph - sh * (α_h - a) ≤ Φ (1 - μ) a) :
    let w := α_h - α_l
    let d_int := (pl - ph + sh * w) / (sh - sl)
    lorenzObj Φ τ μ α ≤
      if d_int ≤ 0 then (1 - τ) * α_l - pl
      else if w ≤ d_int then (1 - τ) * α_h - ph
      else (1 - τ) * α_l - pl + (1 - τ - sl) * d_int := by
  intro w d_int
  have hden : 0 < sh - sl := by linarith
  have hL : lorenzObj Φ τ μ α ≤ (1 - τ) * α_l - pl + (1 - τ - sl) * (α - α_l) := by
    have := hsubL α hα; unfold lorenzObj; linarith
  have hH : lorenzObj Φ τ μ α ≤ (1 - τ) * α_h - ph + (sh - (1 - τ)) * (α_h - α) := by
    have := hsubH α hα; unfold lorenzObj; linarith
  -- At `d = d_int`, the two linear upper bounds coincide!
  have hcross : (1 - τ) * α_l - pl + (1 - τ - sl) * d_int =
      (1 - τ) * α_h - ph + (sh - (1 - τ)) * (w - d_int) := by
    dsimp [d_int, w]
    field_simp [hden.ne']
    ring
  split_ifs with hd0 hdw
  · -- `d_int ≤ 0` ⇒ `pl - ph + sh * w ≤ 0` ⇒ on `[α_l, α_h]`, right bound is decreasing and at `α_l` ≤ `(1-τ)α_l - pl`.
    have hnum : pl - ph + sh * w ≤ 0 := by
      have := (div_le_iff₀ hden).mp hd0; linarith
    have hle1 : (1 - τ) * α_h - ph + (sh - (1 - τ)) * (α_h - α) ≤
        (1 - τ) * α_h - ph + (sh - (1 - τ)) * w := by
      have : α_h - α ≤ w := by dsimp [w]; linarith [hα.1]
      nlinarith
    have hle2 : (1 - τ) * α_h - ph + (sh - (1 - τ)) * w ≤ (1 - τ) * α_l - pl := by
      dsimp [w] at hnum ⊢; linarith
    linarith
  · -- `w ≤ d_int`: left bound increases up to `α_h` where it is `≤ (1-τ)α_h - ph`.
    have hnum : (sh - sl) * w ≤ pl - ph + sh * w := by
      have := (le_div_iff₀ hden).mp hdw; linarith
    have hle1 : (1 - τ) * α_l - pl + (1 - τ - sl) * (α - α_l) ≤
        (1 - τ) * α_l - pl + (1 - τ - sl) * w := by
      have : α - α_l ≤ w := by dsimp [w]; linarith [hα.2]
      nlinarith
    have hle2 : (1 - τ) * α_l - pl + (1 - τ - sl) * w ≤ (1 - τ) * α_h - ph := by
      dsimp [w] at hnum ⊢; linarith
    linarith
  · -- Interior intersection `0 < d_int < w`: split on `α - α_l ≤ d_int` vs `d_int ≤ α - α_l`.
    rcases le_total (α - α_l) d_int with hle | hge
    · nlinarith
    · have : α_h - α ≤ w - d_int := by dsimp [w]; linarith
      nlinarith

/-! ## 5. Finite Box-Cover Lift to `U_branch` and `U_{b,1}` -/

/-- If a finite list of sub-boxes covers `[B_lo, B_hi] × [0, 1]` and `G(β, α) ≤ M` on every sub-box,
then `U_branch wa wb Φ τ β ≤ M` uniformly for all `β ∈ [B_lo, B_hi]`. -/
theorem U_branch_le_of_cover
    {wa wb τ B_lo B_hi M : ℝ} {Φ : ℝ → ℝ → ℝ}
    (boxes : List (ℝ × ℝ × ℝ × ℝ))
    (hcov : ∀ β ∈ Icc B_lo B_hi, ∀ α ∈ Icc (0 : ℝ) 1,
      ∃ box ∈ boxes, β ∈ Icc box.1 box.2.1 ∧ α ∈ Icc box.2.2.1 box.2.2.2)
    (hbd : ∀ box ∈ boxes, ∀ β ∈ Icc box.1 box.2.1, ∀ α ∈ Icc box.2.2.1 box.2.2.2,
      lorenzBranchG wa wb Φ τ β α ≤ M)
    {β : ℝ} (hβ : β ∈ Icc B_lo B_hi) :
    U_branch wa wb Φ τ β ≤ M := by
  unfold U_branch
  refine csSup_le ⟨_, ⟨(0 : ℝ), ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
  rintro _ ⟨α, hα, rfl⟩
  obtain ⟨box, hmem, hβb, hαb⟩ := hcov β hβ α hα
  exact hbd box hmem β hβb α hαb

/-- Combining upper bounds `M₁, M₂` on the two branches of `U_{b,1}` gives a box-uniform upper bound
`U_{b,1}(τ; β) ≤ M₁ + M₂` for all `β ∈ [B_lo, B_hi]`. -/
theorem U_b1_le_of_branch_bounds
    {r τ B_lo B_hi M₁ M₂ : ℝ} {Φ : ℝ → ℝ → ℝ}
    (hr : |r| ≤ 1) (hΦ : TwoPointValid r Φ)
    (hB_sub : Icc B_lo B_hi ⊆ Icc (-1 : ℝ) 1)
    (hM₁ : ∀ β ∈ Icc B_lo B_hi, U_branch ((1 - r) / 4) ((1 + r) / 4) Φ τ β ≤ M₁)
    (hM₂ : ∀ β ∈ Icc B_lo B_hi, U_branch ((1 + r) / 4) ((1 - r) / 4) Φ τ β ≤ M₂)
    {β : ℝ} (hβ : β ∈ Icc B_lo B_hi) :
    U_b1 r Φ τ β ≤ M₁ + M₂ := by
  rw [U_b1_eq_add_branches hr hΦ τ (hB_sub hβ)]
  exact add_le_add (hM₁ β hβ) (hM₂ β hβ)

end YuQ9.Ell

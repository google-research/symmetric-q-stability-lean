/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Ell.Ball48AffSound
import YuQ9.Ell.EllTwoPtFastEval
import YuQ9.Ell.EllTwoPtPlackett

/-!
# `YuQ9.Ell.EllTwoPtFastGL3`: Soundness of 3-Point Gauss–Legendre Plackett & 6-Jet AD in `B48`

Part 1 of the soundness proof for `YuQ9.Ell.EllTwoPtFastEval`:
1. **`EllSpec48Mem`** & `mkEllSpec48_sound`, `checkPpfBracket48_sound`, `checkPpfTable48_sound`,
   `lookupPpf48_sound`, `checkArcsinBracket48_sound`, `Bmem48_tanhNonneg48`.
2. **Hermite–Rolle 3-point Gauss–Legendre error theorem** (`gl3_error_of_hasJet6`):
   for any `HasJet6 f0 f1 f2 f3 f4 f5 f6 (Icc a b)` with `a ≤ b` and `∀ t ∈ Icc a b, |f6 t| ≤ M`,
   `|∫ t in a..b, f0 t - ((b - a) / 18) * (5 * f0 tL + 8 * f0 tm + 5 * f0 tR)| ≤ ((b - a) ^ 7 / 2800) * M`.
3. **Exact 6-jet AD soundness** for `T(t) = tan t`, `E(t) = 1 / (2 cos t)`, `p(t) = 1 / (2 cos² t)`,
   `q(t) = sin t / (2 cos² t)`, `u(t) = -(A p(t) + B q(t))`, and `w(t) = exp(u(t))`.
4. **Soundness of `evalPlackettGL3Panel48`, `evalPlackettGL3Table48`, `evalPlackettGL3Range48`,
   `evalGaussLambdaNegInt48`, `evalEllRho48`, `evalEllFInt48`, `evalLsbQ48`, `evalEllFQ48`**.
-/

namespace YuQ9.Ell

open Set Filter YuHalf.Cert
open scoped Topology

/-! ## 1. `EllSpec48Mem`, `tanhNonneg48`, Verified Hints & `ppfTbl` -/

theorem Bmem48_qToB48 (q : QPair) : Bmem48 (qToB48 q) (qToReal q) := by
  unfold qToB48 qToReal; exact Bmem48_ofRat q.1 q.2

theorem exactEq48_sound {a b : B48} {x y : ℝ} (heq : exactEq48 a b = true)
    (ha : Bmem48 a x) (hb : Bmem48 b y) : x = y := by
  unfold exactEq48 at heq; simp only [Bool.and_eq_true] at heq
  have ha0 : a.R = 0 := Nat.eq_of_beq_eq_true heq.1.1.2
  have hb0 : b.R = 0 := Nat.eq_of_beq_eq_true heq.1.2
  have hM : a.M = b.M := Nat.eq_of_beq_eq_true heq.2
  have hx := ha heq.1.1.1.1
  have hy := hb heq.1.1.1.2
  unfold Bin48 B48.mid B48.rad at hx hy
  rw [ha0, Nat.cast_zero, zero_div] at hx
  rw [hb0, Nat.cast_zero, zero_div] at hy
  have hx' : x = ((a.M : ℝ) - 2 ^ 96) / 2 ^ 48 := sub_eq_zero.mp (abs_nonpos_iff.mp hx)
  have hy' : y = ((b.M : ℝ) - 2 ^ 96) / 2 ^ 48 := sub_eq_zero.mp (abs_nonpos_iff.mp hy)
  rw [hx', hy', hM]

theorem nonpos48_sound {a : B48} {x : ℝ} (h : nonpos48 a = true) (ha : Bmem48 a x) : x ≤ 0 :=
  B48.le_sound h ha Bmem48_zero

/-- Componentwise 48-bit ball membership for all 15 precomputed fields of `EllSpec48`. -/
structure EllSpec48Mem (sb : EllSpec48) (sp : EllSpec) : Prop where
  r : Bmem48 sb.r sp.r
  r0 : Bmem48 sb.r0 sp.r_ell0
  r1 : Bmem48 sb.r1 sp.r_ell1
  rsb : Bmem48 sb.rsb sp.r_sb
  delta : Bmem48 sb.delta (sp.r_ell1 - sp.r_ell0)
  c : Bmem48 sb.c sp.c_ell
  c0 : Bmem48 sb.c0 (1 - sp.c_ell)
  eps : Bmem48 sb.eps sp.eps
  au : Bmem48 sb.au sp.a_u
  av : Bmem48 sb.av sp.a_v
  d : Bmem48 sb.d sp.d_ell
  d2 : Bmem48 sb.d2 (sp.d_ell ^ 2)
  auav : Bmem48 sb.auav (sp.a_u * sp.a_v)
  apd2 : Bmem48 sb.apd2 ((sp.a_u + sp.a_v) * sp.d_ell ^ 2)
  amd2 : Bmem48 sb.amd2 ((sp.a_u - sp.a_v) * sp.d_ell ^ 2)

theorem mkEllSpec48_sound (sp : EllSpecQ) :
    EllSpec48Mem (mkEllSpec48 sp) (ellSpecQToReal sp) :=
  { r := Bmem48_qToB48 sp.r
    r0 := Bmem48_qToB48 sp.r_ell0
    r1 := Bmem48_qToB48 sp.r_ell1
    rsb := Bmem48_qToB48 sp.r_sb
    delta := Bmem48_sub (Bmem48_qToB48 sp.r_ell1) (Bmem48_qToB48 sp.r_ell0)
    c := Bmem48_qToB48 sp.c_ell
    c0 := Bmem48_sub Bmem48_one (Bmem48_qToB48 sp.c_ell)
    eps := Bmem48_qToB48 sp.eps
    au := Bmem48_qToB48 sp.a_u
    av := Bmem48_qToB48 sp.a_v
    d := Bmem48_qToB48 sp.d_ell
    d2 := Bmem48_sq (Bmem48_qToB48 sp.d_ell)
    auav := Bmem48_mul (Bmem48_qToB48 sp.a_u) (Bmem48_qToB48 sp.a_v)
    apd2 := Bmem48_mul (Bmem48_add (Bmem48_qToB48 sp.a_u) (Bmem48_qToB48 sp.a_v))
      (Bmem48_sq (Bmem48_qToB48 sp.d_ell))
    amd2 := Bmem48_mul (Bmem48_sub (Bmem48_qToB48 sp.a_u) (Bmem48_qToB48 sp.a_v))
      (Bmem48_sq (Bmem48_qToB48 sp.d_ell)) }

theorem Bmem48_tanhNonneg48 {a : B48} {z : ℝ} (ha : Bmem48 a z) :
    Bmem48 (tanhNonneg48 a) (Real.tanh z) := by
  unfold tanhNonneg48
  have h2z : Bmem48 (B48.scalePow2 a 1) (2 * z) := by
    have := Bmem48_scalePow2 ha 1
    rwa [show z * (2 : ℝ) ^ (1 : ℤ) = 2 * z by norm_num; ring] at this
  have h1 := Bmem48_div (Bmem48_sub (Bmem48_exp h2z) Bmem48_one) (Bmem48_add (Bmem48_exp h2z) Bmem48_one)
  have heq : (Real.exp (2 * z) - 1) / (Real.exp (2 * z) + 1) = Real.tanh z := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hpos : 0 < Real.exp z := Real.exp_pos z
    have h2 : Real.exp (2 * z) = Real.exp z * Real.exp z := by rw [two_mul, Real.exp_add]
    have hn : Real.exp (-z) = (Real.exp z)⁻¹ := Real.exp_neg z
    rw [h2, hn]; field_simp [hpos.ne']
  rwa [heq] at h1

theorem checkPpfBracket48_sound {uB xB : B48} {u : ℝ} (hu : Bmem48 uB u)
    (hu0 : 0 < u) (hu1 : u < 1) (hchk : checkPpfBracket48 uB xB = true) :
    Bmem48 xB (gaussInv u) := by
  unfold checkPpfBracket48 at hchk; simp only [Bool.and_eq_true] at hchk
  have hlo : gaussCdf xB.lbOf ≤ u := B48.le_sound hchk.1.2 (Bmem48_Phi (Bmem48_lowerBall xB)) hu
  have hhi : u ≤ gaussCdf xB.ubOf := B48.le_sound hchk.2 hu (Bmem48_Phi (Bmem48_upperBall xB))
  have hinv_eq : gaussCdf (gaussInv u) = u := gaussCdf_gaussInv hu0 hu1
  have hle1 : xB.lbOf ≤ gaussInv u := by
    by_contra hlt; push Not at hlt
    exact absurd (strictMono_gaussCdf hlt) (by rw [hinv_eq]; linarith)
  have hle2 : gaussInv u ≤ xB.ubOf := by
    by_contra hlt; push Not at hlt
    exact absurd (strictMono_gaussCdf hlt) (by rw [hinv_eq]; linarith)
  exact fun _ => (Bin48_iff_Icc xB (gaussInv u)).mpr ⟨hle1, hle2⟩

theorem checkPpfTable48Aux_sound (tbl : Array (QPair × B48)) :
    ∀ k (hk : k ≤ tbl.size), checkPpfTable48Aux tbl k = true →
      ∀ (i : Nat) (hi : i < k),
        0 < qToReal (tbl[i]'(Nat.lt_of_lt_of_le hi hk)).1 ∧
        qToReal (tbl[i]'(Nat.lt_of_lt_of_le hi hk)).1 < 1 ∧
        Bmem48 (tbl[i]'(Nat.lt_of_lt_of_le hi hk)).2
          (gaussInv (qToReal (tbl[i]'(Nat.lt_of_lt_of_le hi hk)).1)) := by
  intro k
  induction k with
  | zero => intro _ _ i hi; omega
  | succ m ih =>
    intro hk hchk
    unfold checkPpfTable48Aux at hchk
    have hm : m < tbl.size := Nat.lt_of_succ_le hk
    simp only [hm, ↓reduceDIte] at hchk
    split_ifs at hchk with he
    simp only [Bool.and_eq_true] at he
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | hEq
    · exact ih (Nat.le_of_succ_le hk) hchk i hlt
    · subst hEq
      have h0 : 0 < qToReal (tbl[i]'hm).1 := by
        have := qLt_sound he.1.1; rwa [show qToReal (0, 1) = 0 by unfold qToReal; norm_num] at this
      have h1 : qToReal (tbl[i]'hm).1 < 1 := by
        have := qLt_sound he.1.2; rwa [show qToReal (1, 1) = 1 by unfold qToReal; norm_num] at this
      exact ⟨h0, h1, checkPpfBracket48_sound (Bmem48_qToB48 (tbl[i]'hm).1) h0 h1 he.2⟩

theorem lookupPpf48_sound {tbl : Array (QPair × B48)} (htbl : checkPpfTable48 tbl = true)
    {idx : Nat} {q : QPair} {xB : B48} (hlook : lookupPpf48 tbl idx q = some xB) :
    0 < qToReal q ∧ qToReal q < 1 ∧ Bmem48 xB (gaussInv (qToReal q)) := by
  unfold lookupPpf48 at hlook; dsimp only at hlook
  split_ifs at hlook with hi heq
  · injection hlook with hx; subst hx
    have hq : qToReal (tbl[idx]'hi).1 = qToReal q := qPairEq_sound heq
    have h := checkPpfTable48Aux_sound tbl tbl.size le_rfl htbl idx hi
    rw [hq] at h; exact h

theorem checkArcsinBracket48_sound {rhoB thB : B48} {ρ : ℝ} (hρ : Bmem48 rhoB ρ)
    (hchk : checkArcsinBracket48 rhoB thB = true) :
    Bmem48 thB (Real.arcsin ρ) ∧ 0 ≤ thB.lbOf ∧ thB.ubOf < Real.pi / 2 ∧
    0 ≤ Real.arcsin ρ ∧ Real.arcsin ρ < Real.pi / 2 := by
  unfold checkArcsinBracket48 at hchk; simp only [Bool.and_eq_true] at hchk
  have hok : thB.ok = true := hchk.1.1.1.1
  have hlb_le_ub : thB.lbOf ≤ thB.ubOf := by
    unfold B48.lbOf B48.ubOf B48.rad; linarith [show (0 : ℝ) ≤ (thB.R : ℝ) / 2 ^ 48 by positivity]
  have hlb0 : 0 ≤ thB.lbOf :=
    B48.nonneg_sound hchk.1.1.1.2 (fun _ => (Bin48_iff_Icc thB thB.lbOf).mpr ⟨le_rfl, hlb_le_ub⟩)
  have hub_lt : thB.ubOf < Real.pi / 2 :=
    B48.lt_sound hchk.1.1.2 (fun _ => (Bin48_iff_Icc thB thB.ubOf).mpr ⟨hlb_le_ub, le_rfl⟩) Bmem48_halfPi
  have hsin_lo : Real.sin thB.lbOf ≤ ρ := B48.le_sound hchk.1.2 (Bmem48_sinCos01 (Bmem48_lowerBall thB)).1 hρ
  have hsin_hi : ρ ≤ Real.sin thB.ubOf := B48.le_sound hchk.2 hρ (Bmem48_sinCos01 (Bmem48_upperBall thB)).1
  have hlo_mem : thB.lbOf ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [Real.pi_pos], by linarith⟩
  have hub_mem : thB.ubOf ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [Real.pi_pos], hub_lt.le⟩
  have hle1 : thB.lbOf ≤ Real.arcsin ρ := by
    rw [← Real.arcsin_sin hlo_mem.1 hlo_mem.2]; exact Real.arcsin_le_arcsin hsin_lo
  have hle2 : Real.arcsin ρ ≤ thB.ubOf := by
    rw [← Real.arcsin_sin hub_mem.1 hub_mem.2]; exact Real.arcsin_le_arcsin hsin_hi
  exact ⟨fun _ => (Bin48_iff_Icc thB _).mpr ⟨hle1, hle2⟩, hlb0, hub_lt, le_trans hlb0 hle1, lt_of_le_of_lt hle2 hub_lt⟩

/-! ## 2. 6-Jet Calculus & Hermite–Rolle 3-Point Gauss–Legendre Error Theorem -/

/-- Exact 6-jet relation on a set `s ⊆ ℝ`: `f_k = f_0^(k) / k!` via first-order derivatives. -/
def HasJet6 (f0 f1 f2 f3 f4 f5 f6 : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s,
    HasDerivAt f0 (1 * f1 t) t ∧
    HasDerivAt f1 (2 * f2 t) t ∧
    HasDerivAt f2 (3 * f3 t) t ∧
    HasDerivAt f3 (4 * f4 t) t ∧
    HasDerivAt f4 (5 * f5 t) t ∧
    HasDerivAt f5 (6 * f6 t) t

/-- One Rolle step on `n + 1` strictly increasing zeros in `[a, b]`. -/
private lemma rolle_step {a b : ℝ} {n : ℕ} {f f' : ℝ → ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (p : Fin (n + 1) → ℝ) (hp_mem : ∀ i, p i ∈ Icc a b)
    (hp_mono : StrictMono p) (hp_zero : ∀ i, f (p i) = 0) :
    ∃ q : Fin n → ℝ,
      (∀ i, q i ∈ Ioo (p i.castSucc) (p i.succ)) ∧
      (∀ i, q i ∈ Icc a b) ∧
      StrictMono q ∧
      ∀ i, f' (q i) = 0 := by
  have hex : ∀ i : Fin n, ∃ x ∈ Ioo (p i.castSucc) (p i.succ), f' x = 0 := fun i => by
    have hlt : p i.castSucc < p i.succ := hp_mono (show i.castSucc < i.succ by change i.val < i.val + 1; omega)
    have hsub : Icc (p i.castSucc) (p i.succ) ⊆ Icc a b := fun x hx =>
      ⟨le_trans (hp_mem i.castSucc).1 hx.1, le_trans hx.2 (hp_mem i.succ).2⟩
    have hslope := exists_hasDerivAt_eq_slope f f' hlt
      (fun x hx => (hd x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx => hd x (hsub ⟨hx.1.le, hx.2.le⟩))
    obtain ⟨x, hx, hfx⟩ := hslope
    rw [hp_zero i.succ, hp_zero i.castSucc, sub_self, zero_div] at hfx
    exact ⟨x, hx, hfx⟩
  choose q hq_mem hq_zero using hex
  refine ⟨q, hq_mem, fun i => ⟨le_trans (hp_mem i.castSucc).1 (hq_mem i).1.le,
    le_trans (hq_mem i).2.le (hp_mem i.succ).2⟩, ?_, hq_zero⟩
  intro i j hij
  have hle : i.succ ≤ j.castSucc := by
    change i.val + 1 ≤ j.val; exact hij
  have hp_le : p i.succ ≤ p j.castSucc := hp_mono.monotone hle
  linarith [(hq_mem i).2, (hq_mem j).1]

/-- 5 iterated Rolle steps from 6 strictly increasing zeros in `[a, b]`. -/
private lemma rolle5 {a b : ℝ} {g1 g2 g3 g4 g5 g6 : ℝ → ℝ}
    (h1 : ∀ x ∈ Icc a b, HasDerivAt g1 (g2 x) x)
    (h2 : ∀ x ∈ Icc a b, HasDerivAt g2 (g3 x) x)
    (h3 : ∀ x ∈ Icc a b, HasDerivAt g3 (g4 x) x)
    (h4 : ∀ x ∈ Icc a b, HasDerivAt g4 (g5 x) x)
    (h5 : ∀ x ∈ Icc a b, HasDerivAt g5 (g6 x) x)
    (p : Fin 6 → ℝ) (hp_mem : ∀ i, p i ∈ Icc a b)
    (hp_mono : StrictMono p) (hp_zero : ∀ i, g1 (p i) = 0) :
    ∃ ξ ∈ Icc a b, g6 ξ = 0 := by
  obtain ⟨q5, _, hq5m, hq5s, hq5z⟩ := rolle_step h1 p hp_mem hp_mono hp_zero
  obtain ⟨q4, _, hq4m, hq4s, hq4z⟩ := rolle_step h2 q5 hq5m hq5s hq5z
  obtain ⟨q3, _, hq3m, hq3s, hq3z⟩ := rolle_step h3 q4 hq4m hq4s hq4z
  obtain ⟨q2, _, hq2m, hq2s, hq2z⟩ := rolle_step h4 q3 hq3m hq3s hq3z
  obtain ⟨q1, _, hq1m, _, hq1z⟩ := rolle_step h5 q2 hq2m hq2s hq2z
  exact ⟨q1 0, hq1m 0, hq1z 0⟩

/-- Explicit degree-5 Hermite interpolant on `[-1, 1]` at the 3 Gauss–Legendre nodes `-r, 0, r`
(`r = √(3/5)`), with zero division by `r` (using `r² = 3/5`, `3 / r = 5 r`). -/
private noncomputable def hermite5GL3 (r gM gM' g0 g0' gP gP' u : ℝ) : ℝ :=
  let p0 := (1 - (5 / 3) * u ^ 2) ^ 2
  let q0 := u * (1 - (5 / 3) * u ^ 2) ^ 2
  let pP := (25 / 36) * u ^ 2 * (u + r) ^ 2 * (4 - 5 * r * u)
  let qP := (25 / 36) * u ^ 2 * (u + r) ^ 2 * (u - r)
  let pM := (25 / 36) * u ^ 2 * (u - r) ^ 2 * (4 + 5 * r * u)
  let qM := (25 / 36) * u ^ 2 * (u - r) ^ 2 * (u + r)
  g0 * p0 + g0' * q0 + gP * pP + gP' * qP + gM * pM + gM' * qM

/-- Expand `hermite5GL3` into standard monomial basis `c0 + c1 u + c2 u² + c3 u³ + c4 u⁴ + c5 u⁵`. -/
private lemma hermite5GL3_poly (r gM gM' g0 g0' gP gP' : ℝ) :
    ∀ u : ℝ,
      hermite5GL3 r gM gM' g0 g0' gP gP' u =
        g0 + g0' * u +
        (-(10 / 3) * g0 + (25 / 9) * r ^ 2 * (gP + gM) + (25 / 36) * r ^ 3 * (gM' - gP')) * u ^ 2 +
        (-(10 / 3) * g0' + (25 / 36) * r * (8 - 5 * r ^ 2) * (gP - gM) - (25 / 36) * r ^ 2 * (gP' + gM')) * u ^ 3 +
        ((25 / 9) * g0 + (25 / 36) * (4 - 10 * r ^ 2) * (gP + gM) + (25 / 36) * r * (gP' - gM')) * u ^ 4 +
        ((25 / 9) * g0' - (125 / 36) * r * (gP - gM) + (25 / 36) * (gP' + gM')) * u ^ 5 := by
  intro u; unfold hermite5GL3; ring

private lemma hermite5GL3_integral {r : ℝ} (hr2 : r ^ 2 = 3 / 5) (gM gM' g0 g0' gP gP' : ℝ) :
    ∫ u in (-1 : ℝ)..1, hermite5GL3 r gM gM' g0 g0' gP gP' u =
      (5 / 9) * gM + (8 / 9) * g0 + (5 / 9) * gP := by
  set c0 := g0
  set c1 := g0'
  set c2 := -(10 / 3) * g0 + (25 / 9) * r ^ 2 * (gP + gM) + (25 / 36) * r ^ 3 * (gM' - gP')
  set c3 := -(10 / 3) * g0' + (25 / 36) * r * (8 - 5 * r ^ 2) * (gP - gM) - (25 / 36) * r ^ 2 * (gP' + gM')
  set c4 := (25 / 9) * g0 + (25 / 36) * (4 - 10 * r ^ 2) * (gP + gM) + (25 / 36) * r * (gP' - gM')
  set c5 := (25 / 9) * g0' - (125 / 36) * r * (gP - gM) + (25 / 36) * (gP' + gM')
  have hfeq : (fun u => hermite5GL3 r gM gM' g0 g0' gP gP' u) =
      fun u => c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 + c4 * u ^ 4 + c5 * u ^ 5 :=
    funext (hermite5GL3_poly r gM gM' g0 g0' gP gP')
  rw [hfeq]
  have h1 : ∫ u in (-1 : ℝ)..1, (c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 + c4 * u ^ 4 + c5 * u ^ 5) =
      c0 * (∫ _ in (-1 : ℝ)..1, (1 : ℝ)) +
      c1 * (∫ u in (-1 : ℝ)..1, u ^ 1) +
      c2 * (∫ u in (-1 : ℝ)..1, u ^ 2) +
      c3 * (∫ u in (-1 : ℝ)..1, u ^ 3) +
      c4 * (∫ u in (-1 : ℝ)..1, u ^ 4) +
      c5 * (∫ u in (-1 : ℝ)..1, u ^ 5) := by
    simp only [pow_one]
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun u : ℝ => c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 + c4 * u ^ 4).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun u : ℝ => c5 * u ^ 5).intervalIntegrable _ _)]
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun u : ℝ => c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun u : ℝ => c4 * u ^ 4).intervalIntegrable _ _)]
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun u : ℝ => c0 + c1 * u + c2 * u ^ 2).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun u : ℝ => c3 * u ^ 3).intervalIntegrable _ _)]
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun u : ℝ => c0 + c1 * u).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun u : ℝ => c2 * u ^ 2).intervalIntegrable _ _)]
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun u : ℝ => c1 * u).intervalIntegrable _ _)]
    rw [intervalIntegral.integral_const_mul (f := fun u : ℝ => u)]
    simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  rw [h1]
  have hi0 : ∫ _ in (-1 : ℝ)..1, (1 : ℝ) = 2 := by simp; norm_num
  have hi1 : ∫ u in (-1 : ℝ)..1, u ^ 1 = 0 := by rw [integral_pow]; norm_num
  have hi2 : ∫ u in (-1 : ℝ)..1, u ^ 2 = 2 / 3 := by rw [integral_pow]; norm_num
  have hi3 : ∫ u in (-1 : ℝ)..1, u ^ 3 = 0 := by rw [integral_pow]; norm_num
  have hi4 : ∫ u in (-1 : ℝ)..1, u ^ 4 = 2 / 5 := by rw [integral_pow]; norm_num
  have hi5 : ∫ u in (-1 : ℝ)..1, u ^ 5 = 0 := by rw [integral_pow]; norm_num
  rw [hi0, hi1, hi2, hi3, hi4, hi5]
  have h3 : r ^ 3 = r * r ^ 2 := by ring
  dsimp [c0, c2, c4]
  rw [h3, hr2]; ring

private lemma mkFin6_mono {a b x0 x1 x2 x3 x4 x5 : ℝ}
    (h0 : a ≤ x0) (h01 : x0 < x1) (h12 : x1 < x2) (h23 : x2 < x3) (h34 : x3 < x4) (h45 : x4 < x5) (h5 : x5 ≤ b)
    {f : ℝ → ℝ} (z0 : f x0 = 0) (z1 : f x1 = 0) (z2 : f x2 = 0) (z3 : f x3 = 0) (z4 : f x4 = 0) (z5 : f x5 = 0) :
    ∃ p : Fin 6 → ℝ, (∀ i, p i ∈ Icc a b) ∧ StrictMono p ∧ ∀ i, f (p i) = 0 := by
  let p : Fin 6 → ℝ := fun i =>
    match i.val with
    | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | _ => x5
  refine ⟨p, fun ⟨i, hi⟩ => ?_, fun ⟨i, hi⟩ ⟨j, hj⟩ hij => ?_, fun ⟨i, hi⟩ => ?_⟩
  · interval_cases i <;> simp only [p] <;> exact ⟨by linarith, by linarith⟩
  · have hij' : i < j := hij
    interval_cases i <;> interval_cases j <;> first | omega | (simp only [p]; linarith)
  · interval_cases i <;> simpa only [p]

/-- Pointwise Hermite–Rolle remainder on `[-1, 1]` for `HasJet6` functions. -/
private lemma gl3_pointwise_unit {g0 g1 g2 g3 g4 g5 g6 : ℝ → ℝ} {M : ℝ}
    (hjet : HasJet6 g0 g1 g2 g3 g4 g5 g6 (Icc (-1) 1))
    (hM : ∀ u ∈ Icc (-1) 1, |g6 u| ≤ M) :
    let r := Real.sqrt (3 / 5)
    ∀ u ∈ Icc (-1) 1,
      |g0 u - hermite5GL3 r (g0 (-r)) (g1 (-r)) (g0 0) (g1 0) (g0 r) (g1 r) u| ≤
        M * (u * (u ^ 2 - 3 / 5)) ^ 2 := by
  intro r u hu
  have hr2 : r ^ 2 = 3 / 5 := Real.sq_sqrt (by norm_num)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr_lt1 : r < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 ⟨by norm_num, by norm_num⟩)
  set c0 := g0 0
  set c1 := g1 0
  set c2 := -(10 / 3) * g0 0 + (25 / 9) * r ^ 2 * (g0 r + g0 (-r)) + (25 / 36) * r ^ 3 * (g1 (-r) - g1 r)
  set c3 := -(10 / 3) * g1 0 + (25 / 36) * r * (8 - 5 * r ^ 2) * (g0 r - g0 (-r)) - (25 / 36) * r ^ 2 * (g1 r + g1 (-r))
  set c4 := (25 / 9) * g0 0 + (25 / 36) * (4 - 10 * r ^ 2) * (g0 r + g0 (-r)) + (25 / 36) * r * (g1 r - g1 (-r))
  set c5 := (25 / 9) * g1 0 - (125 / 36) * r * (g0 r - g0 (-r)) + (25 / 36) * (g1 r + g1 (-r))
  let H : ℝ → ℝ := fun s => c0 + c1 * s + c2 * s ^ 2 + c3 * s ^ 3 + c4 * s ^ 4 + c5 * s ^ 5
  let H1 : ℝ → ℝ := fun s => c1 + 2 * c2 * s + 3 * c3 * s ^ 2 + 4 * c4 * s ^ 3 + 5 * c5 * s ^ 4
  let H2 : ℝ → ℝ := fun s => 2 * c2 + 6 * c3 * s + 12 * c4 * s ^ 2 + 20 * c5 * s ^ 3
  let H3 : ℝ → ℝ := fun s => 6 * c3 + 24 * c4 * s + 60 * c5 * s ^ 2
  let H4 : ℝ → ℝ := fun s => 24 * c4 + 120 * c5 * s
  let H5 : ℝ → ℝ := fun _ => 120 * c5
  have hH_eq : ∀ s, hermite5GL3 r (g0 (-r)) (g1 (-r)) (g0 0) (g1 0) (g0 r) (g1 r) s = H s :=
    hermite5GL3_poly r (g0 (-r)) (g1 (-r)) (g0 0) (g1 0) (g0 r) (g1 r)
  rw [hH_eq u]
  -- Derivatives of `H` (orders 1..6):
  have dH0 : ∀ s, HasDerivAt H (H1 s) s := fun s =>
    ((((((hasDerivAt_const s c0).add ((hasDerivAt_id s).const_mul c1)).add
      ((hasDerivAt_pow 2 s).const_mul c2)).add ((hasDerivAt_pow 3 s).const_mul c3)).add
      ((hasDerivAt_pow 4 s).const_mul c4)).add ((hasDerivAt_pow 5 s).const_mul c5)).congr_deriv (by dsimp [H1]; ring)
  have dH1 : ∀ s, HasDerivAt H1 (H2 s) s := fun s =>
    (((((hasDerivAt_const s c1).add ((hasDerivAt_id s).const_mul (2 * c2))).add
      ((hasDerivAt_pow 2 s).const_mul (3 * c3))).add ((hasDerivAt_pow 3 s).const_mul (4 * c4))).add
      ((hasDerivAt_pow 4 s).const_mul (5 * c5))).congr_deriv (by dsimp [H2]; ring)
  have dH2 : ∀ s, HasDerivAt H2 (H3 s) s := fun s =>
    ((((hasDerivAt_const s (2 * c2)).add ((hasDerivAt_id s).const_mul (6 * c3))).add
      ((hasDerivAt_pow 2 s).const_mul (12 * c4))).add ((hasDerivAt_pow 3 s).const_mul (20 * c5))).congr_deriv
      (by dsimp [H3]; ring)
  have dH3 : ∀ s, HasDerivAt H3 (H4 s) s := fun s =>
    (((hasDerivAt_const s (6 * c3)).add ((hasDerivAt_id s).const_mul (24 * c4))).add
      ((hasDerivAt_pow 2 s).const_mul (60 * c5))).congr_deriv (by dsimp [H4]; ring)
  have dH4 : ∀ s, HasDerivAt H4 (H5 s) s := fun s =>
    ((hasDerivAt_const s (24 * c4)).add ((hasDerivAt_id s).const_mul (120 * c5))).congr_deriv (by dsimp [H5]; ring)
  have dH5 : ∀ s, HasDerivAt H5 0 s := fun s => hasDerivAt_const s (120 * c5)
  -- Interpolation values `H(±r), H(0)` and derivatives `H1(±r), H1(0)`:
  have hH_val : H 0 = g0 0 ∧ H r = g0 r ∧ H (-r) = g0 (-r) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← hH_eq 0]; unfold hermite5GL3; ring
    · rw [← hH_eq r]; unfold hermite5GL3
      have h1 : (1 - 5 / 3 * r ^ 2) = 0 := by rw [hr2]; ring
      have h2 : (25 / 36) * r ^ 2 * (r + r) ^ 2 * (4 - 5 * r * r) = 1 := by
        have e : (25 / 36) * r ^ 2 * (r + r) ^ 2 * (4 - 5 * r * r) =
            (25 / 9) * (r ^ 2) ^ 2 * (4 - 5 * r ^ 2) := by ring
        rw [e, hr2]; norm_num
      rw [h1, h2]; ring
    · rw [← hH_eq (-r)]; unfold hermite5GL3
      have h1 : (1 - 5 / 3 * (-r) ^ 2) = 0 := by rw [neg_sq, hr2]; ring
      have h2 : (25 / 36) * (-r) ^ 2 * (-r - r) ^ 2 * (4 + 5 * r * (-r)) = 1 := by
        have e : (25 / 36) * (-r) ^ 2 * (-r - r) ^ 2 * (4 + 5 * r * (-r)) =
            (25 / 9) * (r ^ 2) ^ 2 * (4 - 5 * r ^ 2) := by ring
        rw [e, hr2]; norm_num
      rw [h1, h2]; ring
  have hH1_val : H1 0 = g1 0 ∧ H1 r = g1 r ∧ H1 (-r) = g1 (-r) := by
    have hr3 : r ^ 3 = (3 / 5) * r := by calc r ^ 3 = r * r ^ 2 := by ring
      _ = (3 / 5) * r := by rw [hr2]; ring
    have hr4 : r ^ 4 = 9 / 25 := by calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = 9 / 25 := by rw [hr2]; norm_num
    have hr5 : r ^ 5 = (9 / 25) * r := by calc r ^ 5 = r * r ^ 4 := by ring
      _ = (9 / 25) * r := by rw [hr4]; ring
    refine ⟨by dsimp [H1, c1]; ring, ?_, ?_⟩
    · dsimp [H1, c1, c2, c3, c4, c5]; ring_nf; rw [hr5, hr4, hr3, hr2]; ring
    · dsimp [H1, c1, c2, c3, c4, c5]; ring_nf; rw [hr5, hr4, hr3, hr2]; ring
  -- If `u ∈ {-r, 0, r}`, both sides are `0`!
  by_cases hu0 : u = 0
  · subst hu0; rw [hH_val.1, sub_self, abs_zero]; exact mul_nonneg hM_nn (sq_nonneg _)
  by_cases hur : u = r
  · subst hur; rw [hH_val.2.1, sub_self, abs_zero]; exact mul_nonneg hM_nn (sq_nonneg _)
  by_cases humr : u = -r
  · subst humr; rw [hH_val.2.2, sub_self, abs_zero]; exact mul_nonneg hM_nn (sq_nonneg _)
  -- Otherwise `u ∉ {-r, 0, r}`, so `ω(u)² > 0`!
  let ω2 : ℝ → ℝ := fun s => (s * (s ^ 2 - 3 / 5)) ^ 2
  have hω2_pos : 0 < ω2 u := by
    dsimp [ω2]; apply sq_pos_of_ne_zero
    apply mul_ne_zero hu0
    intro hsq; have : u ^ 2 = r ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with h | h
    · exact hur h
    · exact humr h
  set K : ℝ := (g0 u - H u) / ω2 u
  -- Derivatives of `ω2(s) = s^6 - (6/5) s^4 + (9/25) s^2`:
  let w1 : ℝ → ℝ := fun s => 6 * s ^ 5 - (24 / 5) * s ^ 3 + (18 / 25) * s
  let w2 : ℝ → ℝ := fun s => 30 * s ^ 4 - (72 / 5) * s ^ 2 + (18 / 25)
  let w3 : ℝ → ℝ := fun s => 120 * s ^ 3 - (144 / 5) * s
  let w4 : ℝ → ℝ := fun s => 360 * s ^ 2 - (144 / 5)
  let w5 : ℝ → ℝ := fun s => 720 * s
  have dw0 : ∀ s, HasDerivAt ω2 (w1 s) s := fun s => by
    have hf : ω2 = fun x => x ^ 6 - (6 / 5) * x ^ 4 + (9 / 25) * x ^ 2 := funext fun x => by dsimp [ω2]; ring
    rw [hf]
    exact (((hasDerivAt_pow 6 s).sub ((hasDerivAt_pow 4 s).const_mul (6 / 5))).add
      ((hasDerivAt_pow 2 s).const_mul (9 / 25))).congr_deriv (by dsimp [w1]; ring)
  have dw1 : ∀ s, HasDerivAt w1 (w2 s) s := fun s =>
    ((((hasDerivAt_pow 5 s).const_mul 6).sub ((hasDerivAt_pow 3 s).const_mul (24 / 5))).add
      ((hasDerivAt_id s).const_mul (18 / 25))).congr_deriv (by dsimp [w2]; ring)
  have dw2 : ∀ s, HasDerivAt w2 (w3 s) s := fun s =>
    ((((hasDerivAt_pow 4 s).const_mul 30).sub ((hasDerivAt_pow 2 s).const_mul (72 / 5))).add
      (hasDerivAt_const s (18 / 25))).congr_deriv (by dsimp [w3]; ring)
  have dw3 : ∀ s, HasDerivAt w3 (w4 s) s := fun s =>
    (((hasDerivAt_pow 3 s).const_mul 120).sub ((hasDerivAt_id s).const_mul (144 / 5))).congr_deriv (by dsimp [w4]; ring)
  have dw4 : ∀ s, HasDerivAt w4 (w5 s) s := fun s =>
    (((hasDerivAt_pow 2 s).const_mul 360).sub (hasDerivAt_const s (144 / 5))).congr_deriv (by dsimp [w5]; ring)
  have dw5 : ∀ s, HasDerivAt w5 720 s := fun s =>
    ((hasDerivAt_id s).const_mul 720).congr_deriv (by ring)
  -- `ψ(s) = g0(s) - H(s) - K * ω2(s)` and its 6 derivatives:
  let ψ0 : ℝ → ℝ := fun s => g0 s - H s - K * ω2 s
  let ψ1 : ℝ → ℝ := fun s => 1 * g1 s - H1 s - K * w1 s
  let ψ2 : ℝ → ℝ := fun s => 2 * g2 s - H2 s - K * w2 s
  let ψ3 : ℝ → ℝ := fun s => 6 * g3 s - H3 s - K * w3 s
  let ψ4 : ℝ → ℝ := fun s => 24 * g4 s - H4 s - K * w4 s
  let ψ5 : ℝ → ℝ := fun s => 120 * g5 s - H5 s - K * w5 s
  let ψ6 : ℝ → ℝ := fun s => 720 * g6 s - 0 - K * 720
  have dψ0 : ∀ s ∈ Icc (-1) 1, HasDerivAt ψ0 (ψ1 s) s := fun s hs =>
    ((hjet s hs).1.sub (dH0 s)).sub ((dw0 s).const_mul K)
  have dψ1 : ∀ s ∈ Icc (-1) 1, HasDerivAt ψ1 (ψ2 s) s := fun s hs =>
    ((((hjet s hs).2.1.const_mul 1).sub (dH1 s)).sub ((dw1 s).const_mul K)).congr_deriv (by dsimp [ψ2]; ring)
  have dψ2 : ∀ s ∈ Icc (-1) 1, HasDerivAt ψ2 (ψ3 s) s := fun s hs =>
    ((((hjet s hs).2.2.1.const_mul 2).sub (dH2 s)).sub ((dw2 s).const_mul K)).congr_deriv (by dsimp [ψ3]; ring)
  have dψ3 : ∀ s ∈ Icc (-1) 1, HasDerivAt ψ3 (ψ4 s) s := fun s hs =>
    ((((hjet s hs).2.2.2.1.const_mul 6).sub (dH3 s)).sub ((dw3 s).const_mul K)).congr_deriv (by dsimp [ψ4]; ring)
  have dψ4 : ∀ s ∈ Icc (-1) 1, HasDerivAt ψ4 (ψ5 s) s := fun s hs =>
    ((((hjet s hs).2.2.2.2.1.const_mul 24).sub (dH4 s)).sub ((dw4 s).const_mul K)).congr_deriv (by dsimp [ψ5]; ring)
  have dψ5 : ∀ s ∈ Icc (-1) 1, HasDerivAt ψ5 (ψ6 s) s := fun s hs =>
    ((((hjet s hs).2.2.2.2.2.const_mul 120).sub (dH5 s)).sub ((dw5 s).const_mul K)).congr_deriv (by dsimp [ψ6]; ring)
  -- Zeros of `ψ0` at `{-r, 0, r, u}` and zeros of `ψ1` at `{-r, 0, r}`:
  have hψ0_mr : ψ0 (-r) = 0 := by dsimp [ψ0, ω2]; rw [hH_val.2.2, neg_sq, hr2]; ring
  have hψ0_0 : ψ0 0 = 0 := by dsimp [ψ0, ω2]; rw [hH_val.1]; ring
  have hψ0_r : ψ0 r = 0 := by dsimp [ψ0, ω2]; rw [hH_val.2.1, hr2]; ring
  have hψ0_u : ψ0 u = 0 := by dsimp [ψ0, K]; field_simp [hω2_pos.ne']; ring
  have hψ1_mr : ψ1 (-r) = 0 := by
    dsimp [ψ1, w1]; rw [hH1_val.2.2]
    have e : 6 * (-r) ^ 5 - 24 / 5 * (-r) ^ 3 + 18 / 25 * -r = -(r * (6 * (r ^ 2) ^ 2 - 24 / 5 * r ^ 2 + 18 / 25)) := by ring
    rw [e, hr2]; ring
  have hψ1_0 : ψ1 0 = 0 := by dsimp [ψ1, w1]; rw [hH1_val.1]; ring
  have hψ1_r : ψ1 r = 0 := by
    dsimp [ψ1, w1]; rw [hH1_val.2.1]
    have e : 6 * r ^ 5 - 24 / 5 * r ^ 3 + 18 / 25 * r = r * (6 * (r ^ 2) ^ 2 - 24 / 5 * r ^ 2 + 18 / 25) := by ring
    rw [e, hr2]; ring
  -- Sort the 4 distinct zeros `{-r, 0, r, u}` into 4 cases and interleave with `{-r, 0, r}` to get 6 zeros of `ψ1`:
  have h6zeros : ∃ p : Fin 6 → ℝ, (∀ i, p i ∈ Icc (-1) 1) ∧ StrictMono p ∧ ∀ i, ψ1 (p i) = 0 := by
    have hrm_mem : -r ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have h0_mem : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hr_mem : r ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hrolle1 : ∀ {x y : ℝ}, x ∈ Icc (-1) 1 → y ∈ Icc (-1) 1 → x < y → ψ0 x = 0 → ψ0 y = 0 →
        ∃ z ∈ Ioo x y, ψ1 z = 0 := fun {x y} hx hy hxy zx zy => by
      have hsub : Icc x y ⊆ Icc (-1) 1 := fun s hs => ⟨le_trans hx.1 hs.1, le_trans hs.2 hy.2⟩
      obtain ⟨z, hz, hfz⟩ := exists_hasDerivAt_eq_slope ψ0 ψ1 hxy
        (fun s hs => (dψ0 s (hsub hs)).continuousAt.continuousWithinAt)
        (fun s hs => dψ0 s (hsub ⟨hs.1.le, hs.2.le⟩))
      rw [zy, zx, sub_self, zero_div] at hfz
      exact ⟨z, hz, hfz⟩
    rcases lt_or_gt_of_ne humr with h1 | h1
    · -- `u < -r < 0 < r`
      obtain ⟨a, ha, za⟩ := hrolle1 hu hrm_mem h1 hψ0_u hψ0_mr
      obtain ⟨b, hb, zb⟩ := hrolle1 hrm_mem h0_mem (by linarith) hψ0_mr hψ0_0
      obtain ⟨c, hc, zc⟩ := hrolle1 h0_mem hr_mem hr_pos hψ0_0 hψ0_r
      exact @mkFin6_mono (-1) 1 a (-r) b 0 c r (by linarith [hu.1, ha.1]) ha.2 hb.1 hb.2 hc.1 hc.2 hr_lt1.le ψ1 za hψ1_mr zb hψ1_0 zc hψ1_r
    · rcases lt_or_gt_of_ne hu0 with h2 | h2
      · -- `-r < u < 0 < r`
        obtain ⟨a, ha, za⟩ := hrolle1 hrm_mem hu h1 hψ0_mr hψ0_u
        obtain ⟨b, hb, zb⟩ := hrolle1 hu h0_mem h2 hψ0_u hψ0_0
        obtain ⟨c, hc, zc⟩ := hrolle1 h0_mem hr_mem hr_pos hψ0_0 hψ0_r
        exact @mkFin6_mono (-1) 1 (-r) a b 0 c r (by linarith) ha.1 (by linarith [ha.2, hb.1]) hb.2 hc.1 hc.2 hr_lt1.le ψ1 hψ1_mr za zb hψ1_0 zc hψ1_r
      · rcases lt_or_gt_of_ne hur with h3 | h3
        · -- `-r < 0 < u < r`
          obtain ⟨a, ha, za⟩ := hrolle1 hrm_mem h0_mem (by linarith) hψ0_mr hψ0_0
          obtain ⟨b, hb, zb⟩ := hrolle1 h0_mem hu h2 hψ0_0 hψ0_u
          obtain ⟨c, hc, zc⟩ := hrolle1 hu hr_mem h3 hψ0_u hψ0_r
          exact @mkFin6_mono (-1) 1 (-r) a 0 b c r (by linarith) ha.1 ha.2 hb.1 (by linarith [hb.2, hc.1]) hc.2 hr_lt1.le ψ1 hψ1_mr za hψ1_0 zb zc hψ1_r
        · -- `-r < 0 < r < u`
          obtain ⟨a, ha, za⟩ := hrolle1 hrm_mem h0_mem (by linarith) hψ0_mr hψ0_0
          obtain ⟨b, hb, zb⟩ := hrolle1 h0_mem hr_mem hr_pos hψ0_0 hψ0_r
          obtain ⟨c, hc, zc⟩ := hrolle1 hr_mem hu h3 hψ0_r hψ0_u
          exact @mkFin6_mono (-1) 1 (-r) a 0 b r c (by linarith) ha.1 ha.2 hb.1 hb.2 hc.1 (by linarith [hu.2, hc.2]) ψ1 hψ1_mr za hψ1_0 zb hψ1_r zc
  obtain ⟨p, hp_mem, hp_mono, hp_zero⟩ := h6zeros
  obtain ⟨ξ, hξ, hψ6⟩ := rolle5 dψ1 dψ2 dψ3 dψ4 dψ5 p hp_mem hp_mono hp_zero
  have hK_eq : K = g6 ξ := by dsimp [ψ6] at hψ6; linarith
  have hdiff : g0 u - H u = g6 ξ * ω2 u := by
    rw [← hK_eq]; dsimp [K]; field_simp [hω2_pos.ne']
  rw [hdiff, abs_mul, abs_of_pos hω2_pos]
  exact mul_le_mul_of_nonneg_right (hM ξ hξ) hω2_pos.le

/-- **Hermite–Rolle 3-Point Gauss–Legendre Error Theorem**:
for any `HasJet6 f0 f1 f2 f3 f4 f5 f6 (Icc a b)` with `a ≤ b` and `|f6 t| ≤ M` on `[a, b]`,
the 3-point Gauss–Legendre quadrature error is bounded by `((b - a) ^ 7 / 2800) * M`. -/
theorem gl3_error_of_hasJet6 {f0 f1 f2 f3 f4 f5 f6 : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b) (hjet : HasJet6 f0 f1 f2 f3 f4 f5 f6 (Icc a b))
    (hM : ∀ t ∈ Icc a b, |f6 t| ≤ M) :
    let h := b - a
    let tm := (a + b) / 2
    let off := Real.sqrt (3 / 5) * (h / 2)
    |(∫ t in a..b, f0 t) - (h / 18) * (5 * f0 (tm - off) + 8 * f0 tm + 5 * f0 (tm + off))| ≤
      (h ^ 7 / 2800) * M := by
  intro h tm off
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [h, tm, off]
  have hh_pos : 0 < h := sub_pos.mpr hlt
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hM a ⟨le_rfl, hab⟩)
  set d := h / 2
  have hd_pos : 0 < d := by positivity
  -- Rescale `g_k(u) = d^k * f_k(tm + d * u)` on `[-1, 1]`:
  let φ : ℝ → ℝ := fun u => tm + d * u
  have hφ_mem : ∀ u ∈ Icc (-1 : ℝ) 1, φ u ∈ Icc a b := fun u hu => by
    dsimp [φ, d, tm, h]; constructor <;> nlinarith [hu.1, hu.2]
  have hφ_d : ∀ u, HasDerivAt φ d u := fun u =>
    (((hasDerivAt_id u).const_mul d).const_add tm).congr_deriv (by ring)
  let g0 : ℝ → ℝ := fun u => f0 (φ u)
  let g1 : ℝ → ℝ := fun u => d * f1 (φ u)
  let g2 : ℝ → ℝ := fun u => d ^ 2 * f2 (φ u)
  let g3 : ℝ → ℝ := fun u => d ^ 3 * f3 (φ u)
  let g4 : ℝ → ℝ := fun u => d ^ 4 * f4 (φ u)
  let g5 : ℝ → ℝ := fun u => d ^ 5 * f5 (φ u)
  let g6 : ℝ → ℝ := fun u => d ^ 6 * f6 (φ u)
  have hgjet : HasJet6 g0 g1 g2 g3 g4 g5 g6 (Icc (-1) 1) := fun u hu => by
    have h := hjet (φ u) (hφ_mem u hu)
    refine ⟨((h.1.comp u (hφ_d u)).congr_deriv (by dsimp [g1]; ring)),
      (((h.2.1.comp u (hφ_d u)).const_mul d).congr_deriv (by dsimp [g2]; ring)),
      (((h.2.2.1.comp u (hφ_d u)).const_mul (d ^ 2)).congr_deriv (by dsimp [g3]; ring)),
      (((h.2.2.2.1.comp u (hφ_d u)).const_mul (d ^ 3)).congr_deriv (by dsimp [g4]; ring)),
      (((h.2.2.2.2.1.comp u (hφ_d u)).const_mul (d ^ 4)).congr_deriv (by dsimp [g5]; ring)),
      (((h.2.2.2.2.2.comp u (hφ_d u)).const_mul (d ^ 5)).congr_deriv (by dsimp [g6]; ring))⟩
  have hgM : ∀ u ∈ Icc (-1) 1, |g6 u| ≤ d ^ 6 * M := fun u hu => by
    dsimp [g6]; rw [abs_mul, abs_of_pos (pow_pos hd_pos 6)]
    exact mul_le_mul_of_nonneg_left (hM (φ u) (hφ_mem u hu)) (pow_nonneg hd_pos.le 6)
  set r := Real.sqrt (3 / 5)
  have hr2 : r ^ 2 = 3 / 5 := Real.sq_sqrt (by norm_num)
  have hpt := gl3_pointwise_unit hgjet hgM
  -- Change of variable `∫_a^b f0 = d * ∫_{-1}^1 g0`:
  have hcov : ∫ t in a..b, f0 t = d * ∫ u in (-1 : ℝ)..1, g0 u := by
    have hcomp := intervalIntegral.integral_comp_mul_add (f := f0) (a := -1) (b := 1) (c := d) (d := tm) hd_pos.ne'
    have hφ_eq : (fun u => f0 (d * u + tm)) = g0 := funext fun u => by dsimp [g0, φ]; ring_nf
    have ha_eq : d * (-1) + tm = a := by dsimp [d, tm, h]; ring
    have hb_eq : d * 1 + tm = b := by dsimp [d, tm, h]; ring
    rw [hφ_eq, ha_eq, hb_eq, smul_eq_mul] at hcomp
    rw [hcomp]; field_simp [hd_pos.ne']
  have hH_int := hermite5GL3_integral hr2 (g0 (-r)) (g1 (-r)) (g0 0) (g1 0) (g0 r) (g1 r)
  have hquad_eq : (h / 18) * (5 * f0 (tm - off) + 8 * f0 tm + 5 * f0 (tm + off)) =
      d * ∫ u in (-1 : ℝ)..1, hermite5GL3 r (g0 (-r)) (g1 (-r)) (g0 0) (g1 0) (g0 r) (g1 r) u := by
    rw [hH_int]; dsimp [g0, φ, d, off, r]; ring_nf
  have hg0_cont : ContinuousOn g0 (Icc (-1) 1) := fun u hu => (hgjet u hu).1.continuousAt.continuousWithinAt
  have hH_cont : Continuous (hermite5GL3 r (g0 (-r)) (g1 (-r)) (g0 0) (g1 0) (g0 r) (g1 r)) := by
    unfold hermite5GL3; fun_prop
  have hω_cont : Continuous (fun u : ℝ => d ^ 6 * M * (u * (u ^ 2 - 3 / 5)) ^ 2) := by fun_prop
  have hdiff_int : (∫ u in (-1 : ℝ)..1, g0 u) -
      (∫ u in (-1 : ℝ)..1, hermite5GL3 r (g0 (-r)) (g1 (-r)) (g0 0) (g1 0) (g0 r) (g1 r) u) =
      ∫ u in (-1 : ℝ)..1, (g0 u - hermite5GL3 r (g0 (-r)) (g1 (-r)) (g0 0) (g1 0) (g0 r) (g1 r) u) := by
    rw [intervalIntegral.integral_sub (hg0_cont.intervalIntegrable_of_Icc (by norm_num)) (hH_cont.intervalIntegrable _ _)]
  rw [hcov, hquad_eq, ← mul_sub, hdiff_int, abs_mul, abs_of_pos hd_pos]
  have habs_int : |∫ u in (-1 : ℝ)..1, (g0 u - hermite5GL3 r (g0 (-r)) (g1 (-r)) (g0 0) (g1 0) (g0 r) (g1 r) u)| ≤
      ∫ u in (-1 : ℝ)..1, (d ^ 6 * M * (u * (u ^ 2 - 3 / 5)) ^ 2) := by
    have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume) (by norm_num : (-1 : ℝ) ≤ 1)
      (f := fun u => g0 u - hermite5GL3 r (g0 (-r)) (g1 (-r)) (g0 0) (g1 0) (g0 r) (g1 r) u)
    have h2 : ∫ u in (-1 : ℝ)..1, |g0 u - hermite5GL3 r (g0 (-r)) (g1 (-r)) (g0 0) (g1 0) (g0 r) (g1 r) u| ≤
        ∫ u in (-1 : ℝ)..1, (d ^ 6 * M * (u * (u ^ 2 - 3 / 5)) ^ 2) :=
      intervalIntegral.integral_mono_on (by norm_num)
        ((hg0_cont.sub hH_cont.continuousOn).abs.intervalIntegrable_of_Icc (by norm_num))
        (hω_cont.intervalIntegrable _ _) (fun u hu => hpt u hu)
    exact le_trans h1 h2
  have hω_int : ∫ u in (-1 : ℝ)..1, (u * (u ^ 2 - 3 / 5)) ^ 2 = 8 / 175 := by
    have hf : (fun u : ℝ => (u * (u ^ 2 - 3 / 5)) ^ 2) =
        fun u => u ^ 6 - (6 / 5) * u ^ 4 + (9 / 25) * u ^ 2 := funext fun u => by ring
    rw [hf]
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun u : ℝ => u ^ 6 - (6 / 5) * u ^ 4).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun u : ℝ => (9 / 25) * u ^ 2).intervalIntegrable _ _)]
    rw [intervalIntegral.integral_sub
      ((continuous_pow 6).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun u : ℝ => (6 / 5) * u ^ 4).intervalIntegrable _ _)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [integral_pow, integral_pow, integral_pow]; norm_num
  have hbound : d * ∫ u in (-1 : ℝ)..1, (d ^ 6 * M * (u * (u ^ 2 - 3 / 5)) ^ 2) = (h ^ 7 / 2800) * M := by
    rw [intervalIntegral.integral_const_mul, hω_int]; dsimp [d]; ring
  nlinarith

/-! ## 3. Exact 6-Jet AD for Plackett Integrand `exp(-(A p(t) + B q(t)))` -/

private noncomputable def tanJet (t : ℝ) : Fin 8 → ℝ
  | ⟨0, _⟩ => Real.tan t
  | ⟨1, _⟩ => 1 + (Real.tan t) ^ 2
  | ⟨2, _⟩ => Real.tan t * (1 + (Real.tan t) ^ 2)
  | ⟨3, _⟩ => (1 / 3) * (2 * Real.tan t * (Real.tan t * (1 + (Real.tan t) ^ 2)) + (1 + (Real.tan t) ^ 2) ^ 2)
  | ⟨4, _⟩ => (1 / 2) * (Real.tan t * ((1 / 3) * (2 * Real.tan t * (Real.tan t * (1 + (Real.tan t) ^ 2)) + (1 + (Real.tan t) ^ 2) ^ 2)) +
      (1 + (Real.tan t) ^ 2) * (Real.tan t * (1 + (Real.tan t) ^ 2)))
  | ⟨5, _⟩ =>
      let T0 := Real.tan t; let T1 := 1 + T0 ^ 2; let T2 := T0 * T1
      let T3 := (1 / 3) * (2 * T0 * T2 + T1 ^ 2); let T4 := (1 / 2) * (T0 * T3 + T1 * T2)
      (1 / 5) * (2 * (T0 * T4 + T1 * T3) + T2 ^ 2)
  | ⟨6, _⟩ =>
      let T0 := Real.tan t; let T1 := 1 + T0 ^ 2; let T2 := T0 * T1
      let T3 := (1 / 3) * (2 * T0 * T2 + T1 ^ 2); let T4 := (1 / 2) * (T0 * T3 + T1 * T2)
      let T5 := (1 / 5) * (2 * (T0 * T4 + T1 * T3) + T2 ^ 2)
      (1 / 3) * (T0 * T5 + T1 * T4 + T2 * T3)
  | ⟨7, _⟩ =>
      let T0 := Real.tan t; let T1 := 1 + T0 ^ 2; let T2 := T0 * T1
      let T3 := (1 / 3) * (2 * T0 * T2 + T1 ^ 2); let T4 := (1 / 2) * (T0 * T3 + T1 * T2)
      let T5 := (1 / 5) * (2 * (T0 * T4 + T1 * T3) + T2 ^ 2)
      let T6 := (1 / 3) * (T0 * T5 + T1 * T4 + T2 * T3)
      (1 / 7) * (2 * (T0 * T6 + T1 * T5 + T2 * T4) + T3 ^ 2)

private lemma hasDerivAt_tan_of_cos_ne {t : ℝ} (hc : Real.cos t ≠ 0) :
    HasDerivAt Real.tan (1 + (Real.tan t) ^ 2) t := by
  rw [Real.tan_eq_sin_div_cos]
  have h := (Real.hasDerivAt_sin t).div (Real.hasDerivAt_cos t) hc
  have h1 : Real.cos t * Real.cos t - Real.sin t * -Real.sin t = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq t]
  have h2 : (Real.cos t * Real.cos t - Real.sin t * -Real.sin t) / Real.cos t ^ 2 =
      1 + (Real.sin t / Real.cos t) ^ 2 := by
    rw [h1]; field_simp [hc]; nlinarith [Real.sin_sq_add_cos_sq t]
  have htan : (fun x => Real.sin x / Real.cos x) = Real.tan := funext fun x => (Real.tan_eq_sin_div_cos x).symm
  rw [← htan]; exact h.congr_deriv h2

/-- Exact 6-jet of `p(t) = 1 / (2 cos² t)` and `q(t) = sin t / (2 cos² t)` on `[t₀, t₁] ⊆ [0, π/2)`. -/
private lemma plackett_pq_hasJet6 {t₀ t₁ : ℝ} (h0 : 0 ≤ t₀) (h1 : t₁ < Real.pi / 2) :
    let T0 : ℝ → ℝ := fun t => Real.tan t
    let T1 : ℝ → ℝ := fun t => 1 + (T0 t) ^ 2
    let T2 : ℝ → ℝ := fun t => T0 t * T1 t
    let T3 : ℝ → ℝ := fun t => (1 / 3) * (2 * (T0 t * T2 t) + (T1 t) ^ 2)
    let T4 : ℝ → ℝ := fun t => (T0 t * T3 t + T1 t * T2 t) / 2
    let T5 : ℝ → ℝ := fun t => (1 / 5) * (2 * (T0 t * T4 t + T1 t * T3 t) + (T2 t) ^ 2)
    let T6 : ℝ → ℝ := fun t => (1 / 3) * (T0 t * T5 t + T1 t * T4 t + T2 t * T3 t)
    let T7 : ℝ → ℝ := fun t => (1 / 7) * (2 * (T0 t * T6 t + T1 t * T5 t + T2 t * T4 t) + (T3 t) ^ 2)
    let p0 : ℝ → ℝ := fun t => T1 t / 2
    let p1 : ℝ → ℝ := fun t => T2 t
    let p2 : ℝ → ℝ := fun t => (3 * T3 t) / 2
    let p3 : ℝ → ℝ := fun t => 2 * T4 t
    let p4 : ℝ → ℝ := fun t => (5 * T5 t) / 2
    let p5 : ℝ → ℝ := fun t => 3 * T6 t
    let p6 : ℝ → ℝ := fun t => (7 * T7 t) / 2
    let E0 : ℝ → ℝ := fun t => (2 * Real.cos t)⁻¹
    let q0 : ℝ → ℝ := fun t => E0 t * T0 t
    let E1 : ℝ → ℝ := q0
    let q1 : ℝ → ℝ := fun t => E0 t * T1 t + E1 t * T0 t
    let E2 : ℝ → ℝ := fun t => q1 t / 2
    let q2 : ℝ → ℝ := fun t => E0 t * T2 t + E1 t * T1 t + E2 t * T0 t
    let E3 : ℝ → ℝ := fun t => (1 / 3) * q2 t
    let q3 : ℝ → ℝ := fun t => E0 t * T3 t + E1 t * T2 t + (E2 t * T1 t + E3 t * T0 t)
    let E4 : ℝ → ℝ := fun t => q3 t / 4
    let q4 : ℝ → ℝ := fun t => E0 t * T4 t + E1 t * T3 t + E2 t * T2 t + (E3 t * T1 t + E4 t * T0 t)
    let E5 : ℝ → ℝ := fun t => (1 / 5) * q4 t
    let q5 : ℝ → ℝ := fun t => E0 t * T5 t + E1 t * T4 t + (E2 t * T3 t + E3 t * T2 t) + (E4 t * T1 t + E5 t * T0 t)
    let E6 : ℝ → ℝ := fun t => (1 / 6) * q5 t
    let q6 : ℝ → ℝ := fun t => E0 t * T6 t + E1 t * T5 t + (E2 t * T4 t + E3 t * T3 t) + (E4 t * T2 t + E5 t * T1 t + E6 t * T0 t)
    HasJet6 p0 p1 p2 p3 p4 p5 p6 (Icc t₀ t₁) ∧
    HasJet6 q0 q1 q2 q3 q4 q5 q6 (Icc t₀ t₁) ∧
    (∀ t ∈ Icc t₀ t₁, p0 t = 1 / (2 * Real.cos t ^ 2) ∧ q0 t = Real.sin t / (2 * Real.cos t ^ 2)) := by
  intro T0 T1 T2 T3 T4 T5 T6 T7 p0 p1 p2 p3 p4 p5 p6 E0 q0 E1 q1 E2 q2 E3 q3 E4 q4 E5 q5 E6 q6
  have hcos_pos : ∀ t ∈ Icc t₀ t₁, 0 < Real.cos t := fun t ht =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [h0, ht.1, Real.pi_pos], lt_of_le_of_lt ht.2 h1⟩
  have dT0 : ∀ t ∈ Icc t₀ t₁, HasDerivAt T0 (1 * T1 t) t := fun t ht =>
    (hasDerivAt_tan_of_cos_ne (hcos_pos t ht).ne').congr_deriv (by dsimp [T1]; ring)
  have dT1 : ∀ t ∈ Icc t₀ t₁, HasDerivAt T1 (2 * T2 t) t := fun t ht =>
    ((hasDerivAt_const t 1).add ((hasDerivAt_pow 2 (T0 t)).comp t (dT0 t ht))).congr_deriv (by dsimp [T2]; ring)
  have dT2 : ∀ t ∈ Icc t₀ t₁, HasDerivAt T2 (3 * T3 t) t := fun t ht =>
    ((dT0 t ht).mul (dT1 t ht)).congr_deriv (by dsimp [T3]; ring)
  have dT3 : ∀ t ∈ Icc t₀ t₁, HasDerivAt T3 (4 * T4 t) t := fun t ht =>
    ((((((dT0 t ht).mul (dT2 t ht)).const_mul 2).add ((hasDerivAt_pow 2 (T1 t)).comp t (dT1 t ht))).const_mul (1 / 3))).congr_deriv
      (by dsimp [T4]; ring)
  have dT4 : ∀ t ∈ Icc t₀ t₁, HasDerivAt T4 (5 * T5 t) t := fun t ht =>
    ((((dT0 t ht).mul (dT3 t ht)).add ((dT1 t ht).mul (dT2 t ht))).div_const 2).congr_deriv
      (by dsimp [T5]; ring)
  have dT5 : ∀ t ∈ Icc t₀ t₁, HasDerivAt T5 (6 * T6 t) t := fun t ht =>
    (((((((dT0 t ht).mul (dT4 t ht)).add ((dT1 t ht).mul (dT3 t ht))).const_mul 2).add
      ((hasDerivAt_pow 2 (T2 t)).comp t (dT2 t ht))).const_mul (1 / 5))).congr_deriv
      (by dsimp [T6]; ring)
  have dT6 : ∀ t ∈ Icc t₀ t₁, HasDerivAt T6 (7 * T7 t) t := fun t ht =>
    (((((dT0 t ht).mul (dT5 t ht)).add ((dT1 t ht).mul (dT4 t ht))).add
      ((dT2 t ht).mul (dT3 t ht))).const_mul (1 / 3)).congr_deriv
      (by dsimp [T7]; ring)
  have dE0 : ∀ t ∈ Icc t₀ t₁, HasDerivAt E0 (1 * E1 t) t := fun t ht => by
    have hc := (hcos_pos t ht).ne'
    have h := ((Real.hasDerivAt_cos t).const_mul 2).inv (by positivity)
    exact h.congr_deriv (by dsimp [E1, q0, E0, T0]; rw [Real.tan_eq_sin_div_cos]; field_simp [hc])
  have dE1 : ∀ t ∈ Icc t₀ t₁, HasDerivAt E1 (2 * E2 t) t := fun t ht =>
    ((dE0 t ht).mul (dT0 t ht)).congr_deriv (by dsimp [E2, q1]; ring)
  have dE2 : ∀ t ∈ Icc t₀ t₁, HasDerivAt E2 (3 * E3 t) t := fun t ht =>
    ((((dE0 t ht).mul (dT1 t ht)).add ((dE1 t ht).mul (dT0 t ht))).div_const 2).congr_deriv
      (by dsimp [E3, q2]; ring)
  have dE3 : ∀ t ∈ Icc t₀ t₁, HasDerivAt E3 (4 * E4 t) t := fun t ht =>
    (((((dE0 t ht).mul (dT2 t ht)).add ((dE1 t ht).mul (dT1 t ht))).add
      ((dE2 t ht).mul (dT0 t ht))).const_mul (1 / 3)).congr_deriv (by dsimp [E4, q3]; ring)
  have dE4 : ∀ t ∈ Icc t₀ t₁, HasDerivAt E4 (5 * E5 t) t := fun t ht =>
    (((((dE0 t ht).mul (dT3 t ht)).add ((dE1 t ht).mul (dT2 t ht))).add
      (((dE2 t ht).mul (dT1 t ht)).add ((dE3 t ht).mul (dT0 t ht)))).div_const 4).congr_deriv
      (by dsimp [E5, q4]; ring)
  have dE5 : ∀ t ∈ Icc t₀ t₁, HasDerivAt E5 (6 * E6 t) t := fun t ht =>
    ((((((dE0 t ht).mul (dT4 t ht)).add ((dE1 t ht).mul (dT3 t ht))).add ((dE2 t ht).mul (dT2 t ht))).add
      (((dE3 t ht).mul (dT1 t ht)).add ((dE4 t ht).mul (dT0 t ht)))).const_mul (1 / 5)).congr_deriv
      (by dsimp [E6, q5]; ring)
  have dE6 : ∀ t ∈ Icc t₀ t₁, HasDerivAt E6 (q6 t) t := fun t ht =>
    ((((((dE0 t ht).mul (dT5 t ht)).add ((dE1 t ht).mul (dT4 t ht))).add
      (((dE2 t ht).mul (dT3 t ht)).add ((dE3 t ht).mul (dT2 t ht)))).add
      (((dE4 t ht).mul (dT1 t ht)).add ((dE5 t ht).mul (dT0 t ht)))).const_mul (1 / 6)).congr_deriv
      (by dsimp [q6]; ring)
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · refine ⟨((dT1 t ht).div_const 2).congr_deriv (by dsimp [p1]; ring),
      (dT2 t ht).congr_deriv (by dsimp [p2]; ring),
      (((dT3 t ht).const_mul 3).div_const 2).congr_deriv (by dsimp [p3]; ring),
      ((dT4 t ht).const_mul 2).congr_deriv (by dsimp [p4]; ring),
      (((dT5 t ht).const_mul 5).div_const 2).congr_deriv (by dsimp [p5]; ring),
      ((dT6 t ht).const_mul 3).congr_deriv (by dsimp [p6]; ring)⟩
  · have hq1_eq : q1 = fun s => 2 * E2 s := funext fun s => by dsimp [E2]; ring
    have hq2_eq : q2 = fun s => 3 * E3 s := funext fun s => by dsimp [E3]; ring
    have hq3_eq : q3 = fun s => 4 * E4 s := funext fun s => by dsimp [E4]; ring
    have hq4_eq : q4 = fun s => 5 * E5 s := funext fun s => by dsimp [E5]; ring
    have hq5_eq : q5 = fun s => 6 * E6 s := funext fun s => by dsimp [E6]; ring
    refine ⟨(dE1 t ht).congr_deriv (by dsimp [E2]; ring),
      by rw [hq1_eq]; exact ((dE2 t ht).const_mul 2).congr_deriv (by dsimp [E3]; ring),
      by rw [hq2_eq]; exact ((dE3 t ht).const_mul 3).congr_deriv (by dsimp [E4]; ring),
      by rw [hq3_eq]; exact ((dE4 t ht).const_mul 4).congr_deriv (by dsimp [E5]; ring),
      by rw [hq4_eq]; exact ((dE5 t ht).const_mul 5).congr_deriv (by dsimp [E6]; ring),
      by rw [hq5_eq]; exact ((dE6 t ht).const_mul 6).congr_deriv (by ring)⟩
  · have hc := (hcos_pos t ht).ne'
    constructor
    · dsimp [p0, T1, T0]; rw [Real.tan_eq_sin_div_cos]; field_simp [hc]; nlinarith [Real.sin_sq_add_cos_sq t]
    · dsimp [q0, E0, T0]; rw [Real.tan_eq_sin_div_cos]; field_simp [hc]

/-- Chain rule for 6-jet of `w(t) = exp(u(t))`: `k * w_k = ∑_{j=1}^k j * u_j * w_{k-j}`. -/
private lemma hasJet6_exp {u0 u1 u2 u3 u4 u5 u6 : ℝ → ℝ} {s : Set ℝ}
    (hu : HasJet6 u0 u1 u2 u3 u4 u5 u6 s) :
    let w0 : ℝ → ℝ := fun t => Real.exp (u0 t)
    let w1 : ℝ → ℝ := fun t => u1 t * w0 t
    let w2 : ℝ → ℝ := fun t => (2 * (u2 t * w0 t) + u1 t * w1 t) / 2
    let w3 : ℝ → ℝ := fun t => (1 / 3) * (3 * (u3 t * w0 t) + 2 * (u2 t * w1 t) + u1 t * w2 t)
    let w4 : ℝ → ℝ := fun t => (4 * (u4 t * w0 t) + 3 * (u3 t * w1 t) + (2 * (u2 t * w2 t) + u1 t * w3 t)) / 4
    let w5 : ℝ → ℝ := fun t => (1 / 5) * (5 * (u5 t * w0 t) + 4 * (u4 t * w1 t) + (3 * (u3 t * w2 t) + (2 * (u2 t * w3 t) + u1 t * w4 t)))
    let w6 : ℝ → ℝ := fun t => (1 / 6) * (6 * (u6 t * w0 t) + 5 * (u5 t * w1 t) + (4 * (u4 t * w2 t) + 3 * (u3 t * w3 t) + (2 * (u2 t * w4 t) + u1 t * w5 t)))
    HasJet6 w0 w1 w2 w3 w4 w5 w6 s := by
  intro w0 w1 w2 w3 w4 w5 w6 t ht
  obtain ⟨du0, du1, du2, du3, du4, du5⟩ := hu t ht
  have dw0 : HasDerivAt w0 (1 * w1 t) t := du0.exp.congr_deriv (by dsimp [w1, w0]; ring)
  have dw1 : HasDerivAt w1 (2 * w2 t) t := (du1.mul dw0).congr_deriv (by dsimp [w2]; ring)
  have dw2 : HasDerivAt w2 (3 * w3 t) t :=
    ((((du2.mul dw0).const_mul 2).add (du1.mul dw1)).div_const 2).congr_deriv (by dsimp [w3]; ring)
  have dw3 : HasDerivAt w3 (4 * w4 t) t :=
    ((((((du3.mul dw0).const_mul 3).add ((du2.mul dw1).const_mul 2)).add (du1.mul dw2)).const_mul (1 / 3))).congr_deriv
      (by dsimp [w4]; ring)
  have dw4 : HasDerivAt w4 (5 * w5 t) t :=
    ((((((du4.mul dw0).const_mul 4).add ((du3.mul dw1).const_mul 3)).add
      (((du2.mul dw2).const_mul 2).add (du1.mul dw3))).div_const 4)).congr_deriv (by dsimp [w5]; ring)
  have dw5 : HasDerivAt w5 (6 * w6 t) t :=
    ((((((du5.mul dw0).const_mul 5).add ((du4.mul dw1).const_mul 4)).add
      (((du3.mul dw2).const_mul 3).add (((du2.mul dw3).const_mul 2).add (du1.mul dw4)))).const_mul (1 / 5))).congr_deriv
      (by dsimp [w6]; ring)
  exact ⟨dw0, dw1, dw2, dw3, dw4, dw5⟩

/-! ## 4. Soundness of `PlackettGL3Panel48`, `PlackettGL3Table48`, `evalEllFQ48`, `evalLsbQ48` -/

/-- Exact Plackett integrand `exp(-(A + B2 sin t) / (2 cos² t))`. -/
noncomputable def plackettIntegrand (A B2 t : ℝ) : ℝ :=
  Real.exp (-((A + B2 * Real.sin t) / (2 * Real.cos t ^ 2)))

private lemma Bmem48_scale1 {a : B48} {x : ℝ} (h : Bmem48 a x) : Bmem48 (B48.scalePow2 a 1) (2 * x) := by
  have := Bmem48_scalePow2 h 1; rwa [show x * (2 : ℝ) ^ (1 : ℤ) = 2 * x by norm_num; ring] at this

private lemma Bmem48_scale2 {a : B48} {x : ℝ} (h : Bmem48 a x) : Bmem48 (B48.scalePow2 a 2) (4 * x) := by
  have := Bmem48_scalePow2 h 2; rwa [show x * (2 : ℝ) ^ (2 : ℤ) = 4 * x by norm_num; ring] at this

private lemma Bmem48_scale3 {a : B48} {x : ℝ} (h : Bmem48 a x) : Bmem48 (B48.scalePow2 a 3) (8 * x) := by
  have := Bmem48_scalePow2 h 3; rwa [show x * (2 : ℝ) ^ (3 : ℤ) = 8 * x by norm_num; ring] at this

private lemma Bmem48_scalem1 {a : B48} {x : ℝ} (h : Bmem48 a x) : Bmem48 (B48.scalePow2 a (-1)) (x / 2) := by
  have := Bmem48_scalePow2 h (-1); rwa [show x * (2 : ℝ) ^ (-1 : ℤ) = x / 2 by norm_num; ring] at this

private lemma Bmem48_scalem2 {a : B48} {x : ℝ} (h : Bmem48 a x) : Bmem48 (B48.scalePow2 a (-2)) (x / 4) := by
  have := Bmem48_scalePow2 h (-2); rwa [show x * (2 : ℝ) ^ (-2 : ℤ) = x / 4 by norm_num; ring] at this

/-- Soundness of one GL3 Plackett panel (`evalPlackettGL3Panel48`).
Requires `|B2| ≤ A` (automatically true for `A = x² + y², B2 = 2xy`), ensuring `Q(t) ≥ 0`. -/
theorem Bmem48_evalPlackettGL3Panel48 {t0B t1B hDiv18B h7Div2800B AB B2B : B48}
    {t₀ t₁ A B2 : ℝ}
    (ht0 : Bmem48 t0B t₀) (ht1 : Bmem48 t1B t₁)
    (hh18 : Bmem48 hDiv18B ((t₁ - t₀) / 18))
    (hh7 : Bmem48 h7Div2800B ((t₁ - t₀) ^ 7 / 2800))
    (hA : Bmem48 AB A) (hB2 : Bmem48 B2B B2)
    (hAB : |B2| ≤ A)
    (h0 : 0 ≤ t₀) (hle : t₀ ≤ t₁) (h1 : t₁ < Real.pi / 2) :
    Bmem48 (evalPlackettGL3Panel48 hDiv18B h7Div2800B AB B2B (mkPlackettGL3Panel48 t0B t1B))
      (∫ t in t₀..t₁, plackettIntegrand A B2 t) := by
  set p := mkPlackettGL3Panel48 t0B t1B
  set h := t₁ - t₀
  set tm := (t₀ + t₁) / 2
  set off := Real.sqrt (3 / 5) * (h / 2)
  set tL := tm - off
  set tR := tm + off
  -- Node enclosures:
  have htmB : Bmem48 (B48.scalePow2 (B48.add t0B t1B) (-1)) tm := Bmem48_scalem1 (Bmem48_add ht0 ht1)
  have hhalfHB : Bmem48 (B48.scalePow2 (B48.sub t1B t0B) (-1)) (h / 2) := Bmem48_scalem1 (Bmem48_sub ht1 ht0)
  have hoffB : Bmem48 (B48.mul B48.sqrt3Div5 (B48.scalePow2 (B48.sub t1B t0B) (-1))) off :=
    Bmem48_mul Bmem48_sqrt3Div5 hhalfHB
  have hnode : ∀ {tnB : B48} {tn : ℝ}, Bmem48 tnB tn →
      let (sn, cn) := B48.sinCos01 tnB
      let pn := B48.inv (B48.scalePow2 (B48.sq cn) 1)
      let qn := B48.mul sn pn
      Bmem48 (B48.expPt (B48.neg (B48.add (B48.mul AB pn) (B48.mul B2B qn)))) (plackettIntegrand A B2 tn) := by
    intro tnB tn htn
    have hsc := Bmem48_sinCos01 htn
    have hpn : Bmem48 (B48.inv (B48.scalePow2 (B48.sq (B48.sinCos01 tnB).2) 1)) (2 * Real.cos tn ^ 2)⁻¹ :=
      Bmem48_inv (Bmem48_scale1 (Bmem48_sq hsc.2))
    have hqn : Bmem48 (B48.mul (B48.sinCos01 tnB).1 (B48.inv (B48.scalePow2 (B48.sq (B48.sinCos01 tnB).2) 1)))
        (Real.sin tn * (2 * Real.cos tn ^ 2)⁻¹) := Bmem48_mul hsc.1 hpn
    have hexp := Bmem48_expPt (Bmem48_neg (Bmem48_add (Bmem48_mul hA hpn) (Bmem48_mul hB2 hqn)))
    have heq : Real.exp (-(A * (2 * Real.cos tn ^ 2)⁻¹ + B2 * (Real.sin tn * (2 * Real.cos tn ^ 2)⁻¹))) =
        plackettIntegrand A B2 tn := by
      unfold plackettIntegrand; congr 1; rw [div_eq_mul_inv]; ring
    rwa [heq] at hexp
  have hfL := hnode (Bmem48_sub htmB hoffB)
  have hfM := hnode htmB
  have hfR := hnode (Bmem48_add htmB hoffB)
  set quadR : ℝ := (h / 18) * (5 * plackettIntegrand A B2 tL + 8 * plackettIntegrand A B2 tm + 5 * plackettIntegrand A B2 tR)
  have hquadB : Bmem48 (B48.mul hDiv18B (B48.add (B48.mul B48.five
      (B48.add (B48.expPt (B48.neg (B48.add (B48.mul AB p.pL) (B48.mul B2B p.qL))))
               (B48.expPt (B48.neg (B48.add (B48.mul AB p.pR) (B48.mul B2B p.qR))))))
      (B48.scalePow2 (B48.expPt (B48.neg (B48.add (B48.mul AB p.pM) (B48.mul B2B p.qM)))) 3))) quadR := by
    have h1 := Bmem48_mul hh18 (Bmem48_add (Bmem48_mul Bmem48_five (Bmem48_add hfL hfR)) (Bmem48_scale3 hfM))
    have e : h / 18 * (5 * (plackettIntegrand A B2 tL + plackettIntegrand A B2 tR) + 8 * plackettIntegrand A B2 tm) = quadR := by
      dsimp [quadR]; ring
    rwa [e] at h1
  -- 6-jet membership for every `t ∈ [t₀, t₁]`:
  have hpq := plackett_pq_hasJet6 h0 h1
  intro hok; unfold evalPlackettGL3Panel48 at hok ⊢; dsimp only at hok ⊢
  -- Extract `w6B.ok = true` and `h7Div2800B.ok = true` from `hok`:
  set quadB := B48.mul hDiv18B (B48.add (B48.mul B48.five
      (B48.add (B48.expPt (B48.neg (B48.add (B48.mul AB p.pL) (B48.mul B2B p.qL))))
               (B48.expPt (B48.neg (B48.add (B48.mul AB p.pR) (B48.mul B2B p.qR))))))
      (B48.scalePow2 (B48.expPt (B48.neg (B48.add (B48.mul AB p.pM) (B48.mul B2B p.qM)))) 3))
  set q0Raw := B48.add (B48.mul AB p.p0) (B48.mul B2B p.q0)
  set w0B := if B48.nonneg q0Raw then B48.expNegHi q0Raw else if q0Raw.ok then B48.unitPos else ⟨0, 0, false⟩
  set u1B := B48.neg (B48.add (B48.mul AB p.p1) (B48.mul B2B p.q1))
  set u2B := B48.neg (B48.add (B48.mul AB p.p2) (B48.mul B2B p.q2))
  set u3B := B48.neg (B48.add (B48.mul AB p.p3) (B48.mul B2B p.q3))
  set u4B := B48.neg (B48.add (B48.mul AB p.p4) (B48.mul B2B p.q4))
  set u5B := B48.neg (B48.add (B48.mul AB p.p5) (B48.mul B2B p.q5))
  set u6B := B48.neg (B48.add (B48.mul AB p.p6) (B48.mul B2B p.q6))
  set w1B := B48.mul u1B w0B
  set w2B := B48.scalePow2 (B48.add (B48.scalePow2 (B48.mul u2B w0B) 1) (B48.mul u1B w1B)) (-1)
  set w3B := B48.mul B48.inv3 (B48.add (B48.add (B48.mul B48.three (B48.mul u3B w0B)) (B48.scalePow2 (B48.mul u2B w1B) 1)) (B48.mul u1B w2B))
  set w4B := B48.scalePow2 (B48.add (B48.add (B48.scalePow2 (B48.mul u4B w0B) 2) (B48.mul B48.three (B48.mul u3B w1B)))
    (B48.add (B48.scalePow2 (B48.mul u2B w2B) 1) (B48.mul u1B w3B))) (-2)
  set w5B := B48.mul B48.inv5 (B48.add (B48.add (B48.mul B48.five (B48.mul u5B w0B)) (B48.scalePow2 (B48.mul u4B w1B) 2))
    (B48.add (B48.mul B48.three (B48.mul u3B w2B)) (B48.add (B48.scalePow2 (B48.mul u2B w3B) 1) (B48.mul u1B w4B))))
  set w6B := B48.mul B48.inv6 (B48.add (B48.add (B48.mul B48.six (B48.mul u6B w0B)) (B48.mul B48.five (B48.mul u5B w1B)))
    (B48.add (B48.add (B48.scalePow2 (B48.mul u4B w2B) 2) (B48.mul B48.three (B48.mul u3B w3B)))
      (B48.add (B48.scalePow2 (B48.mul u2B w4B) 1) (B48.mul u1B w5B))))
  have hok_add : quadB.ok = true ∧ (B48.mul (B48.mul h7Div2800B w6B.absMax) B48.unitSym).ok = true := by
    have h := hok; rw [B48.add] at h; dsimp only at h; exact Bool.and_eq_true_iff.mp h
  have hok_err1 : (B48.mul h7Div2800B w6B.absMax).ok = true := by
    have h := hok_add.2; rw [B48.mul] at h; dsimp only at h; exact (Bool.and_eq_true_iff.mp h).1
  have hok_w6 : w6B.ok = true := by
    have h := hok_err1; rw [B48.mul] at h; dsimp only at h
    have h2 := (Bool.and_eq_true_iff.mp h).2; rw [B48.absMax] at h2; exact h2
  -- Define the exact 6-jet of `u(t) = -(A p(t) + B2 q(t))` and `w(t) = exp(u(t))`:
  let T0 : ℝ → ℝ := fun t => Real.tan t
  let T1 : ℝ → ℝ := fun t => 1 + (T0 t) ^ 2
  let T2 : ℝ → ℝ := fun t => T0 t * T1 t
  let T3 : ℝ → ℝ := fun t => (1 / 3) * (2 * (T0 t * T2 t) + (T1 t) ^ 2)
  let T4 : ℝ → ℝ := fun t => (T0 t * T3 t + T1 t * T2 t) / 2
  let T5 : ℝ → ℝ := fun t => (1 / 5) * (2 * (T0 t * T4 t + T1 t * T3 t) + (T2 t) ^ 2)
  let T6 : ℝ → ℝ := fun t => (1 / 3) * (T0 t * T5 t + T1 t * T4 t + T2 t * T3 t)
  let T7 : ℝ → ℝ := fun t => (1 / 7) * (2 * (T0 t * T6 t + T1 t * T5 t + T2 t * T4 t) + (T3 t) ^ 2)
  let p0 : ℝ → ℝ := fun t => T1 t / 2
  let p1 : ℝ → ℝ := fun t => T2 t
  let p2 : ℝ → ℝ := fun t => (3 * T3 t) / 2
  let p3 : ℝ → ℝ := fun t => 2 * T4 t
  let p4 : ℝ → ℝ := fun t => (5 * T5 t) / 2
  let p5 : ℝ → ℝ := fun t => 3 * T6 t
  let p6 : ℝ → ℝ := fun t => (7 * T7 t) / 2
  let E0 : ℝ → ℝ := fun t => (2 * Real.cos t)⁻¹
  let q0 : ℝ → ℝ := fun t => E0 t * T0 t
  let E1 : ℝ → ℝ := q0
  let q1 : ℝ → ℝ := fun t => E0 t * T1 t + E1 t * T0 t
  let E2 : ℝ → ℝ := fun t => q1 t / 2
  let q2 : ℝ → ℝ := fun t => E0 t * T2 t + E1 t * T1 t + E2 t * T0 t
  let E3 : ℝ → ℝ := fun t => (1 / 3) * q2 t
  let q3 : ℝ → ℝ := fun t => E0 t * T3 t + E1 t * T2 t + (E2 t * T1 t + E3 t * T0 t)
  let E4 : ℝ → ℝ := fun t => q3 t / 4
  let q4 : ℝ → ℝ := fun t => E0 t * T4 t + E1 t * T3 t + E2 t * T2 t + (E3 t * T1 t + E4 t * T0 t)
  let E5 : ℝ → ℝ := fun t => (1 / 5) * q4 t
  let q5 : ℝ → ℝ := fun t => E0 t * T5 t + E1 t * T4 t + (E2 t * T3 t + E3 t * T2 t) + (E4 t * T1 t + E5 t * T0 t)
  let E6 : ℝ → ℝ := fun t => (1 / 6) * q5 t
  let q6 : ℝ → ℝ := fun t => E0 t * T6 t + E1 t * T5 t + (E2 t * T4 t + E3 t * T3 t) + (E4 t * T2 t + E5 t * T1 t + E6 t * T0 t)
  let u0 : ℝ → ℝ := fun t => -(A * p0 t + B2 * q0 t)
  let u1 : ℝ → ℝ := fun t => -(A * p1 t + B2 * q1 t)
  let u2 : ℝ → ℝ := fun t => -(A * p2 t + B2 * q2 t)
  let u3 : ℝ → ℝ := fun t => -(A * p3 t + B2 * q3 t)
  let u4 : ℝ → ℝ := fun t => -(A * p4 t + B2 * q4 t)
  let u5 : ℝ → ℝ := fun t => -(A * p5 t + B2 * q5 t)
  let u6 : ℝ → ℝ := fun t => -(A * p6 t + B2 * q6 t)
  have huJet : HasJet6 u0 u1 u2 u3 u4 u5 u6 (Icc t₀ t₁) := fun t ht => by
    have dp := hpq.1 t ht; have dq := hpq.2.1 t ht
    refine ⟨(((dp.1.const_mul A).add (dq.1.const_mul B2)).neg).congr_deriv (by dsimp [u1]; ring),
      (((dp.2.1.const_mul A).add (dq.2.1.const_mul B2)).neg).congr_deriv (by dsimp [u2]; ring),
      (((dp.2.2.1.const_mul A).add (dq.2.2.1.const_mul B2)).neg).congr_deriv (by dsimp [u3]; ring),
      (((dp.2.2.2.1.const_mul A).add (dq.2.2.2.1.const_mul B2)).neg).congr_deriv (by dsimp [u4]; ring),
      (((dp.2.2.2.2.1.const_mul A).add (dq.2.2.2.2.1.const_mul B2)).neg).congr_deriv (by dsimp [u5]; ring),
      (((dp.2.2.2.2.2.const_mul A).add (dq.2.2.2.2.2.const_mul B2)).neg).congr_deriv (by dsimp [u6]; ring)⟩
  have hwJet := hasJet6_exp huJet
  -- Pointwise enclosure `|w6 t| ≤ w6B.absMax.mid` for every `t ∈ [t₀, t₁]`:
  have hw6_bd : ∀ t ∈ Icc t₀ t₁,
      |(1 / 6) * (6 * (u6 t * Real.exp (u0 t)) + 5 * (u5 t * (u1 t * Real.exp (u0 t))) +
        (4 * (u4 t * ((2 * (u2 t * Real.exp (u0 t)) + u1 t * (u1 t * Real.exp (u0 t))) / 2)) +
         3 * (u3 t * ((1 / 3) * (3 * (u3 t * Real.exp (u0 t)) + 2 * (u2 t * (u1 t * Real.exp (u0 t))) +
           u1 t * ((2 * (u2 t * Real.exp (u0 t)) + u1 t * (u1 t * Real.exp (u0 t))) / 2)))) +
         (2 * (u2 t * ((4 * (u4 t * Real.exp (u0 t)) + 3 * (u3 t * (u1 t * Real.exp (u0 t))) +
           (2 * (u2 t * ((2 * (u2 t * Real.exp (u0 t)) + u1 t * (u1 t * Real.exp (u0 t))) / 2)) +
            u1 t * ((1 / 3) * (3 * (u3 t * Real.exp (u0 t)) + 2 * (u2 t * (u1 t * Real.exp (u0 t))) +
              u1 t * ((2 * (u2 t * Real.exp (u0 t)) + u1 t * (u1 t * Real.exp (u0 t))) / 2))))) / 4)) +
          u1 t * ((1 / 5) * (5 * (u5 t * Real.exp (u0 t)) + 4 * (u4 t * (u1 t * Real.exp (u0 t))) +
            (3 * (u3 t * ((2 * (u2 t * Real.exp (u0 t)) + u1 t * (u1 t * Real.exp (u0 t))) / 2)) +
             (2 * (u2 t * ((1 / 3) * (3 * (u3 t * Real.exp (u0 t)) + 2 * (u2 t * (u1 t * Real.exp (u0 t))) +
               u1 t * ((2 * (u2 t * Real.exp (u0 t)) + u1 t * (u1 t * Real.exp (u0 t))) / 2)))) +
              u1 t * ((4 * (u4 t * Real.exp (u0 t)) + 3 * (u3 t * (u1 t * Real.exp (u0 t))) +
                (2 * (u2 t * ((2 * (u2 t * Real.exp (u0 t)) + u1 t * (u1 t * Real.exp (u0 t))) / 2)) +
                 u1 t * ((1 / 3) * (3 * (u3 t * Real.exp (u0 t)) + 2 * (u2 t * (u1 t * Real.exp (u0 t))) +
                   u1 t * ((2 * (u2 t * Real.exp (u0 t)) + u1 t * (u1 t * Real.exp (u0 t))) / 2))))) / 4))))))))| ≤
      w6B.absMax.mid := fun t ht => by
    -- Monotonicity of `tan` and `1/(2 cos)` on `[t₀, t₁] ⊆ [0, π/2)`:
    have hcos_pos : ∀ s ∈ Icc t₀ t₁, 0 < Real.cos s := fun s hs =>
      Real.cos_pos_of_mem_Ioo ⟨by linarith [h0, hs.1, Real.pi_pos], lt_of_le_of_lt hs.2 h1⟩
    have htan_mono : MonotoneOn Real.tan (Icc t₀ t₁) :=
      monotoneOn_of_deriv_nonneg (convex_Icc t₀ t₁)
        (fun s hs => (hasDerivAt_tan_of_cos_ne (hcos_pos s hs).ne').continuousAt.continuousWithinAt)
        (fun s hs => (hasDerivAt_tan_of_cos_ne (hcos_pos s (interior_subset hs)).ne').differentiableAt.differentiableWithinAt)
        (fun s hs => by rw [(hasDerivAt_tan_of_cos_ne (hcos_pos s (interior_subset hs)).ne').deriv]; positivity)
    have hcos_anti : AntitoneOn Real.cos (Icc t₀ t₁) :=
      antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁)
        Real.continuous_cos.continuousOn Real.differentiable_cos.differentiableOn
        (fun s hs => by
          rw [(Real.hasDerivAt_cos s).deriv]
          have hsin0 : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi (le_trans h0 (interior_subset hs).1)
            (by linarith [(interior_subset hs).2, Real.pi_pos])
          linarith)
    have hT0_lo : Real.tan t₀ ≤ T0 t := htan_mono ⟨le_rfl, hle⟩ ht ht.1
    have hT0_hi : T0 t ≤ Real.tan t₁ := htan_mono ht ⟨hle, le_rfl⟩ ht.2
    have hE0_lo : E0 t₀ ≤ E0 t := inv_anti₀ (by linarith [hcos_pos t ht]) (by linarith [hcos_anti ⟨le_rfl, hle⟩ ht ht.1])
    have hE0_hi : E0 t ≤ E0 t₁ := inv_anti₀ (by linarith [hcos_pos t₁ ⟨hle, le_rfl⟩]) (by linarith [hcos_anti ht ⟨hle, le_rfl⟩ ht.2])
    have hsc0 := Bmem48_sinCos01 ht0; have hsc1 := Bmem48_sinCos01 ht1
    have hT0B : Bmem48 (B48.hull (B48.div (B48.sinCos01 t0B).1 (B48.sinCos01 t0B).2)
        (B48.div (B48.sinCos01 t1B).1 (B48.sinCos01 t1B).2)) (T0 t) := by
      have h0d := Bmem48_div hsc0.1 hsc0.2; rw [← Real.tan_eq_sin_div_cos] at h0d
      have h1d := Bmem48_div hsc1.1 hsc1.2; rw [← Real.tan_eq_sin_div_cos] at h1d
      exact Bmem48_hull_between h0d h1d hT0_lo hT0_hi
    have hE0B : Bmem48 (B48.hull (B48.inv (B48.scalePow2 (B48.sinCos01 t0B).2 1))
        (B48.inv (B48.scalePow2 (B48.sinCos01 t1B).2 1))) (E0 t) :=
      Bmem48_hull_between (Bmem48_inv (Bmem48_scale1 hsc0.2)) (Bmem48_inv (Bmem48_scale1 hsc1.2)) hE0_lo hE0_hi
    have hT1B : Bmem48 _ (T1 t) := Bmem48_add Bmem48_one (Bmem48_sq hT0B)
    have hT2B : Bmem48 _ (T2 t) := Bmem48_mul hT0B hT1B
    have hT3B : Bmem48 _ (T3 t) := Bmem48_mul Bmem48_inv3 (Bmem48_add (Bmem48_scale1 (Bmem48_mul hT0B hT2B)) (Bmem48_sq hT1B))
    have hT4B : Bmem48 _ (T4 t) := Bmem48_scalem1 (Bmem48_add (Bmem48_mul hT0B hT3B) (Bmem48_mul hT1B hT2B))
    have hT5B : Bmem48 _ (T5 t) := Bmem48_mul Bmem48_inv5 (Bmem48_add (Bmem48_scale1 (Bmem48_add (Bmem48_mul hT0B hT4B) (Bmem48_mul hT1B hT3B))) (Bmem48_sq hT2B))
    have hT6B : Bmem48 _ (T6 t) := Bmem48_mul Bmem48_inv3 (Bmem48_add (Bmem48_add (Bmem48_mul hT0B hT5B) (Bmem48_mul hT1B hT4B)) (Bmem48_mul hT2B hT3B))
    have hT7B : Bmem48 _ (T7 t) := Bmem48_mul Bmem48_inv7 (Bmem48_add (Bmem48_scale1 (Bmem48_add (Bmem48_add (Bmem48_mul hT0B hT6B) (Bmem48_mul hT1B hT5B)) (Bmem48_mul hT2B hT4B))) (Bmem48_sq hT3B))
    have hp0B : Bmem48 p.p0 (p0 t) := Bmem48_scalem1 hT1B
    have hp1B : Bmem48 p.p1 (p1 t) := hT2B
    have hp2B : Bmem48 p.p2 (p2 t) := Bmem48_scalem1 (Bmem48_mul Bmem48_three hT3B)
    have hp3B : Bmem48 p.p3 (p3 t) := Bmem48_scale1 hT4B
    have hp4B : Bmem48 p.p4 (p4 t) := Bmem48_scalem1 (Bmem48_mul Bmem48_five hT5B)
    have hp5B : Bmem48 p.p5 (p5 t) := Bmem48_mul Bmem48_three hT6B
    have hp6B : Bmem48 p.p6 (p6 t) := Bmem48_scalem1 (Bmem48_mul (by simpa using Bmem48_ofNat 7) hT7B)
    have hq0B : Bmem48 p.q0 (q0 t) := Bmem48_mul hE0B hT0B
    have hq1B : Bmem48 p.q1 (q1 t) := Bmem48_add (Bmem48_mul hE0B hT1B) (Bmem48_mul hq0B hT0B)
    have hE2B : Bmem48 _ (E2 t) := Bmem48_scalem1 hq1B
    have hq2B : Bmem48 p.q2 (q2 t) := Bmem48_add (Bmem48_add (Bmem48_mul hE0B hT2B) (Bmem48_mul hq0B hT1B)) (Bmem48_mul hE2B hT0B)
    have hE3B : Bmem48 _ (E3 t) := Bmem48_mul Bmem48_inv3 hq2B
    have hq3B : Bmem48 p.q3 (q3 t) :=
      Bmem48_add (Bmem48_add (Bmem48_mul hE0B hT3B) (Bmem48_mul hq0B hT2B)) (Bmem48_add (Bmem48_mul hE2B hT1B) (Bmem48_mul hE3B hT0B))
    have hE4B : Bmem48 _ (E4 t) := Bmem48_scalem2 hq3B
    have hq4B : Bmem48 p.q4 (q4 t) :=
      Bmem48_add (Bmem48_add (Bmem48_add (Bmem48_mul hE0B hT4B) (Bmem48_mul hq0B hT3B)) (Bmem48_mul hE2B hT2B))
        (Bmem48_add (Bmem48_mul hE3B hT1B) (Bmem48_mul hE4B hT0B))
    have hE5B : Bmem48 _ (E5 t) := Bmem48_mul Bmem48_inv5 hq4B
    have hq5B : Bmem48 p.q5 (q5 t) :=
      Bmem48_add (Bmem48_add (Bmem48_add (Bmem48_mul hE0B hT5B) (Bmem48_mul hq0B hT4B))
          (Bmem48_add (Bmem48_mul hE2B hT3B) (Bmem48_mul hE3B hT2B)))
        (Bmem48_add (Bmem48_mul hE4B hT1B) (Bmem48_mul hE5B hT0B))
    have hE6B : Bmem48 _ (E6 t) := Bmem48_mul Bmem48_inv6 hq5B
    have hq6B : Bmem48 p.q6 (q6 t) :=
      Bmem48_add (Bmem48_add (Bmem48_add (Bmem48_mul hE0B hT6B) (Bmem48_mul hq0B hT5B))
          (Bmem48_add (Bmem48_mul hE2B hT4B) (Bmem48_mul hE3B hT3B)))
        (Bmem48_add (Bmem48_add (Bmem48_mul hE4B hT2B) (Bmem48_mul hE5B hT1B)) (Bmem48_mul hE6B hT0B))
    -- `Q(t) = A p0 t + B2 q0 t ≥ 0` because `|B2| ≤ A` and `|sin t| ≤ 1`:
    have hQt_nn : 0 ≤ A * p0 t + B2 * q0 t := by
      have hpq0 := hpq.2.2 t ht; dsimp only at hpq0
      change 0 ≤ A * ((1 + Real.tan t ^ 2) / 2) + B2 * ((2 * Real.cos t)⁻¹ * Real.tan t)
      rw [hpq0.1, hpq0.2]
      have hden : 0 < 2 * Real.cos t ^ 2 := mul_pos (by norm_num)
        (sq_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [h0, ht.1, Real.pi_pos], by linarith [h1, ht.2]⟩))
      rw [show A * (1 / (2 * Real.cos t ^ 2)) + B2 * (Real.sin t / (2 * Real.cos t ^ 2)) =
          (A + B2 * Real.sin t) / (2 * Real.cos t ^ 2) by ring]
      apply div_nonneg _ hden.le
      have hsin : |Real.sin t| ≤ 1 := Real.abs_sin_le_one t
      have hmul : |B2 * Real.sin t| ≤ A := by
        rw [abs_mul]; nlinarith [abs_nonneg B2, abs_nonneg (Real.sin t)]
      linarith [(abs_le.mp hmul).1]
    have hq0RawB : Bmem48 q0Raw (A * p0 t + B2 * q0 t) :=
      Bmem48_add (Bmem48_mul hA hp0B) (Bmem48_mul hB2 hq0B)
    have hw0B : Bmem48 w0B (Real.exp (u0 t)) := by
      dsimp only [w0B]
      split_ifs with hnn hokq
      · exact Bmem48_expNegHi hq0RawB
      · exact Bmem48_unitPos (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by dsimp [u0]; linarith [hQt_nn]))
      · intro hf; exact absurd hf (by decide)
    have hu1B : Bmem48 u1B (u1 t) := Bmem48_neg (Bmem48_add (Bmem48_mul hA hp1B) (Bmem48_mul hB2 hq1B))
    have hu2B : Bmem48 u2B (u2 t) := Bmem48_neg (Bmem48_add (Bmem48_mul hA hp2B) (Bmem48_mul hB2 hq2B))
    have hu3B : Bmem48 u3B (u3 t) := Bmem48_neg (Bmem48_add (Bmem48_mul hA hp3B) (Bmem48_mul hB2 hq3B))
    have hu4B : Bmem48 u4B (u4 t) := Bmem48_neg (Bmem48_add (Bmem48_mul hA hp4B) (Bmem48_mul hB2 hq4B))
    have hu5B : Bmem48 u5B (u5 t) := Bmem48_neg (Bmem48_add (Bmem48_mul hA hp5B) (Bmem48_mul hB2 hq5B))
    have hu6B : Bmem48 u6B (u6 t) := Bmem48_neg (Bmem48_add (Bmem48_mul hA hp6B) (Bmem48_mul hB2 hq6B))
    have hw1B := Bmem48_mul hu1B hw0B
    have hw2B := Bmem48_scalem1 (Bmem48_add (Bmem48_scale1 (Bmem48_mul hu2B hw0B)) (Bmem48_mul hu1B hw1B))
    have hw3B := Bmem48_mul Bmem48_inv3 (Bmem48_add (Bmem48_add (Bmem48_mul Bmem48_three (Bmem48_mul hu3B hw0B))
      (Bmem48_scale1 (Bmem48_mul hu2B hw1B))) (Bmem48_mul hu1B hw2B))
    have hw4B := Bmem48_scalem2 (Bmem48_add (Bmem48_add (Bmem48_scale2 (Bmem48_mul hu4B hw0B))
      (Bmem48_mul Bmem48_three (Bmem48_mul hu3B hw1B))) (Bmem48_add (Bmem48_scale1 (Bmem48_mul hu2B hw2B)) (Bmem48_mul hu1B hw3B)))
    have hw5B := Bmem48_mul Bmem48_inv5 (Bmem48_add (Bmem48_add (Bmem48_mul Bmem48_five (Bmem48_mul hu5B hw0B))
      (Bmem48_scale2 (Bmem48_mul hu4B hw1B))) (Bmem48_add (Bmem48_mul Bmem48_three (Bmem48_mul hu3B hw2B))
      (Bmem48_add (Bmem48_scale1 (Bmem48_mul hu2B hw3B)) (Bmem48_mul hu1B hw4B))))
    have hw6B_mem := Bmem48_mul Bmem48_inv6 (Bmem48_add (Bmem48_add (Bmem48_mul Bmem48_six (Bmem48_mul hu6B hw0B))
      (Bmem48_mul Bmem48_five (Bmem48_mul hu5B hw1B)))
      (Bmem48_add (Bmem48_add (Bmem48_scale2 (Bmem48_mul hu4B hw2B)) (Bmem48_mul Bmem48_three (Bmem48_mul hu3B hw3B)))
        (Bmem48_add (Bmem48_scale1 (Bmem48_mul hu2B hw4B)) (Bmem48_mul hu1B hw5B))))
    exact (B48.absMax_ge (hw6B_mem hok_w6)).1
  -- Apply `gl3_error_of_hasJet6` to `w0(t) = exp(u0(t)) = plackettIntegrand A B2 t`:
  have hf_eq : ∀ t ∈ Icc t₀ t₁, Real.exp (u0 t) = plackettIntegrand A B2 t := fun t ht => by
    have hpq0 := hpq.2.2 t ht; dsimp only at hpq0
    unfold plackettIntegrand
    change Real.exp (-(A * ((1 + Real.tan t ^ 2) / 2) + B2 * ((2 * Real.cos t)⁻¹ * Real.tan t))) = _
    rw [hpq0.1, hpq0.2]; congr 1; ring
  have hgl3 := gl3_error_of_hasJet6 hle hwJet hw6_bd
  dsimp only at hgl3
  have hint_eq : ∫ t in t₀..t₁, Real.exp (u0 t) = ∫ t in t₀..t₁, plackettIntegrand A B2 t :=
    intervalIntegral.integral_congr fun t ht => hf_eq t (by rwa [uIcc_of_le hle] at ht)
  have htL_mem : tL ∈ Icc t₀ t₁ := by
    have hr1 : Real.sqrt (3 / 5) ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hr0 : 0 ≤ Real.sqrt (3 / 5) := Real.sqrt_nonneg _
    dsimp [tL, tm, off, h]; constructor <;> nlinarith [hle]
  have htm_mem : tm ∈ Icc t₀ t₁ := ⟨by dsimp [tm]; linarith, by dsimp [tm]; linarith⟩
  have htR_mem : tR ∈ Icc t₀ t₁ := by
    have hr1 : Real.sqrt (3 / 5) ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hr0 : 0 ≤ Real.sqrt (3 / 5) := Real.sqrt_nonneg _
    dsimp [tR, tm, off, h]; constructor <;> nlinarith [hle]
  change |(∫ t in t₀..t₁, Real.exp (u0 t)) - (h / 18) * (5 * Real.exp (u0 tL) + 8 * Real.exp (u0 tm) + 5 * Real.exp (u0 tR))| ≤ _ at hgl3
  rw [hint_eq, hf_eq tL htL_mem, hf_eq tm htm_mem, hf_eq tR htR_mem] at hgl3
  -- Enclose `rem = ∫ f - quadR` inside `mul (mul h7Div2800B w6B.absMax) unitSym`:
  set rem : ℝ := (∫ t in t₀..t₁, plackettIntegrand A B2 t) - quadR
  set M_err : ℝ := ((t₁ - t₀) ^ 7 / 2800) * w6B.absMax.mid
  have hM_nn : 0 ≤ M_err := mul_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr hle) 7) (by norm_num))
    (le_trans (abs_nonneg _) (hw6_bd t₀ ⟨le_rfl, hle⟩))
  have hremB : Bmem48 (B48.mul (B48.mul h7Div2800B w6B.absMax) B48.unitSym) rem := by
    rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
    · have hrem0 : rem = 0 := abs_eq_zero.mp (le_antisymm (by linarith [hgl3]) (abs_nonneg _))
      rw [hrem0, show (0 : ℝ) = M_err * 0 by ring]
      exact Bmem48_mul (Bmem48_mul hh7 (Bmem48_absMax w6B)) (Bmem48_unitSym (by norm_num) (by norm_num))
    · have hratio : -1 ≤ rem / M_err ∧ rem / M_err ≤ 1 := by
        rw [← abs_le, abs_div, abs_of_pos hMpos, div_le_one hMpos]; exact hgl3
      have hmul := Bmem48_mul (Bmem48_mul hh7 (Bmem48_absMax w6B)) (Bmem48_unitSym hratio.1 hratio.2)
      rwa [mul_div_cancel₀ _ hMpos.ne'] at hmul
  have htot := Bmem48_add hquadB hremB hok
  rwa [show quadR + rem = ∫ t in t₀..t₁, plackettIntegrand A B2 t by dsimp [rem]; ring] at htot

/-- Panel array builder soundness (`mkPlackettGL3Panels48Aux`). -/
private lemma mkPlackettGL3Panels48Aux_spec (th0B hB : B48) :
    ∀ (n k : Nat) (acc : Array PlackettGL3Panel48),
      (mkPlackettGL3Panels48Aux th0B hB k n acc).size = acc.size + n ∧
      (∀ (j : Nat) (hj : j < acc.size) (hjr : j < (mkPlackettGL3Panels48Aux th0B hB k n acc).size),
        (mkPlackettGL3Panels48Aux th0B hB k n acc)[j]'hjr = acc[j]) ∧
      (∀ (j : Nat), j < n → ∀ (hjr : acc.size + j < (mkPlackettGL3Panels48Aux th0B hB k n acc).size),
        (mkPlackettGL3Panels48Aux th0B hB k n acc)[acc.size + j]'hjr =
          mkPlackettGL3Panel48 (B48.add th0B (B48.mul (B48.ofNat (k + j)) hB))
            (B48.add th0B (B48.mul (B48.ofNat (k + j + 1)) hB))) := by
  intro n
  induction n with
  | zero =>
    intro k acc
    refine ⟨by simp [mkPlackettGL3Panels48Aux], fun j hj _ => rfl, fun j hj _ => by omega⟩
  | succ m ih =>
    intro k acc
    have hstep : mkPlackettGL3Panels48Aux th0B hB k (m + 1) acc =
        mkPlackettGL3Panels48Aux th0B hB (k + 1) m (acc.push
          (mkPlackettGL3Panel48 (B48.add th0B (B48.mul (B48.ofNat k) hB))
            (B48.add th0B (B48.mul (B48.ofNat (k + 1)) hB)))) := rfl
    generalize hp : mkPlackettGL3Panel48 (B48.add th0B (B48.mul (B48.ofNat k) hB))
      (B48.add th0B (B48.mul (B48.ofNat (k + 1)) hB)) = pNew at hstep
    obtain ⟨hsz, hpre, hnew⟩ := ih (k + 1) (acc.push pNew)
    refine ⟨by rw [hstep, hsz, Array.size_push]; omega, ?_, ?_⟩
    · intro j hj hjr
      have hjr' : j < (mkPlackettGL3Panels48Aux th0B hB (k + 1) m (acc.push pNew)).size := by rwa [← hstep]
      have h1 := hpre j (by rw [Array.size_push]; omega) hjr'
      rw [Array.getElem_push_lt hj] at h1
      simpa only [hstep] using h1
    · intro j hj hjr
      cases j with
      | zero =>
        have hjr' : acc.size < (mkPlackettGL3Panels48Aux th0B hB (k + 1) m (acc.push pNew)).size := by
          simpa [Nat.add_zero, ← hstep] using hjr
        have h1 := hpre acc.size (by rw [Array.size_push]; omega) hjr'
        rw [Array.getElem_push_eq] at h1
        simpa only [hstep, Nat.add_zero, ← hp] using h1
      | succ j' =>
        have hidx : (acc.push pNew).size + j' = acc.size + (j' + 1) := by rw [Array.size_push]; omega
        have hjr' : (acc.push pNew).size + j' < (mkPlackettGL3Panels48Aux th0B hB (k + 1) m (acc.push pNew)).size := by
          rw [hidx, ← hstep]; exact hjr
        have h1 := hnew j' (by omega) hjr'
        have hk1 : k + 1 + j' = k + (j' + 1) := by omega
        simpa only [hstep, hidx, hk1] using h1

/-- Summation loop soundness (`sumPlackettGL3Panels48Aux`). -/
private lemma sumPlackettGL3Panels48Aux_sound {th0B hB hDiv18B h7Div2800B AB B2B : B48}
    {t₀ h A B2 : ℝ} {n : Nat}
    (hth0 : Bmem48 th0B t₀) (hh : Bmem48 hB h)
    (hh18 : Bmem48 hDiv18B (h / 18)) (hh7 : Bmem48 h7Div2800B (h ^ 7 / 2800))
    (hA : Bmem48 AB A) (hB2 : Bmem48 B2B B2) (hAB : |B2| ≤ A)
    (h0 : 0 ≤ t₀) (hh0 : 0 ≤ h) (h1 : t₀ + (n : ℝ) * h < Real.pi / 2)
    (panels : Array PlackettGL3Panel48) (hsz : panels.size = n)
    (hp : ∀ (j : Nat) (hj : j < n),
      panels[j]'(by omega) = mkPlackettGL3Panel48
        (B48.add th0B (B48.mul (B48.ofNat j) hB))
        (B48.add th0B (B48.mul (B48.ofNat (j + 1)) hB))) :
    ∀ k ≤ n, ∀ {accB : B48} {acc : ℝ}, Bmem48 accB acc →
      Bmem48 (sumPlackettGL3Panels48Aux hDiv18B h7Div2800B AB B2B panels k accB)
        (acc + ∫ t in t₀..(t₀ + (k : ℝ) * h), plackettIntegrand A B2 t) := by
  intro k hk
  induction k with
  | zero =>
    intro accB acc hacc
    unfold sumPlackettGL3Panels48Aux; simp [hacc]
  | succ m ih =>
    intro accB acc hacc
    unfold sumPlackettGL3Panels48Aux
    have hm : m < panels.size := by omega
    simp only [hm, ↓reduceDIte]
    rw [hp m (by omega)]
    set a_m := t₀ + (m : ℝ) * h
    set b_m := t₀ + ((m + 1 : ℕ) : ℝ) * h
    have ham_B : Bmem48 (B48.add th0B (B48.mul (B48.ofNat m) hB)) a_m :=
      Bmem48_add hth0 (Bmem48_mul (Bmem48_ofNat m) hh)
    have hbm_B : Bmem48 (B48.add th0B (B48.mul (B48.ofNat (m + 1)) hB)) b_m :=
      Bmem48_add hth0 (Bmem48_mul (Bmem48_ofNat (m + 1)) hh)
    have hdiff_m : b_m - a_m = h := by dsimp [a_m, b_m]; push_cast; ring
    have hpan := Bmem48_evalPlackettGL3Panel48 ham_B hbm_B
      (by rwa [hdiff_m]) (by rwa [hdiff_m]) hA hB2 hAB
      (by dsimp [a_m]; positivity) (by linarith)
      (by
        have hmn : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
        dsimp [b_m]; nlinarith)
    have hrec := ih (Nat.le_of_succ_le hk) (Bmem48_add hacc hpan)
    have hcont : ∀ t ∈ Icc t₀ b_m, ContinuousAt (plackettIntegrand A B2) t := fun t ht => by
      have hc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [h0, ht.1, Real.pi_pos], lt_of_le_of_lt ht.2 (by
          have hmn : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
          dsimp [b_m]; nlinarith)⟩
      unfold plackettIntegrand
      have hden : 2 * Real.cos t ^ 2 ≠ 0 := by positivity
      fun_prop (disch := assumption)
    have hint1 : IntervalIntegrable (plackettIntegrand A B2) MeasureTheory.volume t₀ a_m :=
      (ContinuousOn.intervalIntegrable_of_Icc (by dsimp [a_m]; nlinarith)
        (fun t ht => (hcont t ⟨ht.1, le_trans ht.2 (by linarith)⟩).continuousWithinAt))
    have hint2 : IntervalIntegrable (plackettIntegrand A B2) MeasureTheory.volume a_m b_m :=
      (ContinuousOn.intervalIntegrable_of_Icc (by linarith)
        (fun t ht => (hcont t ⟨le_trans (by dsimp [a_m]; nlinarith) ht.1, ht.2⟩).continuousWithinAt))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have heq : (acc + ∫ t in a_m..b_m, plackettIntegrand A B2 t) + ∫ t in t₀..a_m, plackettIntegrand A B2 t =
        acc + ∫ t in t₀..b_m, plackettIntegrand A B2 t := by linarith [hsplit]
    have heq' : (acc + ∫ t in a_m..b_m, plackettIntegrand A B2 t) +
        ∫ t in t₀..(t₀ + (m : ℝ) * h), plackettIntegrand A B2 t =
        acc + ∫ t in t₀..(t₀ + ((m + 1 : ℕ) : ℝ) * h), plackettIntegrand A B2 t := heq
    rwa [heq'] at hrec

theorem Bmem48_evalPlackettGL3Table48 {thMaxB AB B2B : B48} {θ A B2 : ℝ} (n : Nat)
    (hth : Bmem48 thMaxB θ) (hA : Bmem48 AB A) (hB2 : Bmem48 B2B B2) (hAB : |B2| ≤ A)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < Real.pi / 2) :
    Bmem48 (evalPlackettGL3Table48 (mkPlackettGL3Table48 thMaxB n) AB B2B)
      (∫ t in (0 : ℝ)..θ, plackettIntegrand A B2 t) := by
  intro hok; unfold evalPlackettGL3Table48 mkPlackettGL3Table48 at hok ⊢; dsimp only at hok ⊢
  obtain ⟨hsz, _, hnew⟩ := mkPlackettGL3Panels48Aux_spec B48.zero (B48.div thMaxB (B48.ofNat n)) n 0 #[]
  simp only [Array.size_empty, zero_add] at hsz hnew
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [hsz] at hok; simp at hok
  have hne : (mkPlackettGL3Panels48Aux B48.zero (B48.div thMaxB (B48.ofNat n)) 0 n #[]).size ≠ 0 := by omega
  simp only [beq_iff_eq, hne, ↓reduceIte] at hok ⊢
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  set h := θ / n
  have hhB : Bmem48 (B48.div thMaxB (B48.ofNat n)) h := Bmem48_div hth (Bmem48_ofNat n)
  have hh18B : Bmem48 (B48.mul (B48.div thMaxB (B48.ofNat n)) B48.inv18) (h / 18) := by
    have := Bmem48_mul hhB Bmem48_inv18; rwa [show h * (1 / 18) = h / 18 by ring] at this
  have hh7B : Bmem48 (B48.mul (B48.mul (B48.mul (B48.sq (B48.sq (B48.div thMaxB (B48.ofNat n))))
      (B48.sq (B48.div thMaxB (B48.ofNat n)))) (B48.div thMaxB (B48.ofNat n))) B48.inv2800) (h ^ 7 / 2800) := by
    have := Bmem48_mul (Bmem48_mul (Bmem48_mul (Bmem48_sq (Bmem48_sq hhB)) (Bmem48_sq hhB)) hhB) Bmem48_inv2800
    rwa [show ((h ^ 2) ^ 2 * h ^ 2 * h) * (1 / 2800) = h ^ 7 / 2800 by ring] at this
  have hsum := sumPlackettGL3Panels48Aux_sound Bmem48_zero hhB hh18B hh7B hA hB2 hAB le_rfl (by positivity)
    (by dsimp [h]; rw [zero_add, mul_div_cancel₀ _ hnr.ne']; exact hθ1)
    _ hsz (fun j hj => hnew j hj (by omega)) n le_rfl Bmem48_zero
  rw [hsz] at hok ⊢
  have heq : 0 + ∫ t in (0 : ℝ)..(0 + (n : ℝ) * h), plackettIntegrand A B2 t =
      ∫ t in (0 : ℝ)..θ, plackettIntegrand A B2 t := by
    dsimp [h]; rw [zero_add, zero_add, mul_div_cancel₀ _ hnr.ne']
  rw [heq] at hsum; exact hsum hok

theorem Bmem48_evalPlackettGL3Range48 {thLoB thHiB AB B2B : B48} {t₀ t₁ A B2 : ℝ} (n : Nat)
    (ht0 : Bmem48 thLoB t₀) (ht1 : Bmem48 thHiB t₁)
    (hA : Bmem48 AB A) (hB2 : Bmem48 B2B B2) (hAB : |B2| ≤ A) :
    Bmem48 (evalPlackettGL3Range48 thLoB thHiB AB B2B n)
      (∫ t in t₀..t₁, plackettIntegrand A B2 t) := by
  intro hok; unfold evalPlackettGL3Range48 at hok ⊢
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [beq_self_eq_true, ↓reduceIte] at hok ⊢
    split_ifs at hok ⊢ with heq
    have ht_eq : t₀ = t₁ := exactEq48_sound heq ht0 ht1
    rw [ht_eq, intervalIntegral.integral_same]; exact Bmem48_zero rfl
  · have hn0 : (n == 0) = false := beq_false_of_ne hn.ne'
    simp only [hn0, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    cases hdom : (B48.nonneg thLoB && B48.le thLoB thHiB && B48.lt thHiB B48.halfPi) with
    | false => simp [hdom] at hok
    | true =>
      simp only [hdom, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      simp only [Bool.and_eq_true] at hdom
      have h0 : 0 ≤ t₀ := B48.nonneg_sound hdom.1.1 ht0
      have hle : t₀ ≤ t₁ := B48.le_sound hdom.1.2 ht0 ht1
      have h1 : t₁ < Real.pi / 2 := B48.lt_sound hdom.2 ht1 Bmem48_halfPi
      have hnr : (0 : ℝ) < n := by exact_mod_cast hn
      set h := (t₁ - t₀) / n
      have hhB : Bmem48 (B48.div (B48.sub thHiB thLoB) (B48.ofNat n)) h :=
        Bmem48_div (Bmem48_sub ht1 ht0) (Bmem48_ofNat n)
      have hh18B : Bmem48 (B48.mul (B48.div (B48.sub thHiB thLoB) (B48.ofNat n)) B48.inv18) (h / 18) := by
        have := Bmem48_mul hhB Bmem48_inv18; rwa [show h * (1 / 18) = h / 18 by ring] at this
      have hh7B : Bmem48 (B48.mul (B48.mul (B48.mul (B48.sq (B48.sq (B48.div (B48.sub thHiB thLoB) (B48.ofNat n))))
          (B48.sq (B48.div (B48.sub thHiB thLoB) (B48.ofNat n)))) (B48.div (B48.sub thHiB thLoB) (B48.ofNat n))) B48.inv2800)
          (h ^ 7 / 2800) := by
        have := Bmem48_mul (Bmem48_mul (Bmem48_mul (Bmem48_sq (Bmem48_sq hhB)) (Bmem48_sq hhB)) hhB) Bmem48_inv2800
        rwa [show ((h ^ 2) ^ 2 * h ^ 2 * h) * (1 / 2800) = h ^ 7 / 2800 by ring] at this
      obtain ⟨hsz, _, hnew⟩ := mkPlackettGL3Panels48Aux_spec thLoB (B48.div (B48.sub thHiB thLoB) (B48.ofNat n)) n 0 #[]
      simp only [Array.size_empty, zero_add] at hsz hnew
      have hsum := sumPlackettGL3Panels48Aux_sound ht0 hhB hh18B hh7B hA hB2 hAB h0
        (div_nonneg (sub_nonneg.mpr hle) hnr.le)
        (by dsimp [h]; rw [mul_div_cancel₀ _ hnr.ne', add_sub_cancel]; exact h1)
        _ hsz (fun j hj => hnew j hj (by omega)) n le_rfl Bmem48_zero
      have heq : 0 + ∫ t in t₀..(t₀ + (n : ℝ) * h), plackettIntegrand A B2 t =
          ∫ t in t₀..t₁, plackettIntegrand A B2 t := by
        dsimp [h]; rw [zero_add, mul_div_cancel₀ _ hnr.ne', add_sub_cancel]
      rw [heq] at hsum; exact hsum hok

private lemma plackettG_eq_plackettIntegrand (A B2 : ℝ) :
    plackettG A B2 = plackettIntegrand A B2 := funext fun t => by
  unfold plackettG plackettQ plackettIntegrand; rfl

theorem Bmem48_evalGaussLambdaNegInt48 {thMaxB uB vB xB yB : B48} {γ u v : ℝ} (n : Nat)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hth : Bmem48 thMaxB (Real.arcsin γ))
    (hu : Bmem48 uB u) (hv : Bmem48 vB v) (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1)
    (hx : Bmem48 xB (gaussInv u)) (hy : Bmem48 yB (gaussInv v)) :
    Bmem48 (evalGaussLambdaNegInt48 (mkPlackettGL3Table48 thMaxB n) uB vB xB yB)
      (gaussLambda (-γ) u v) := by
  unfold evalGaussLambdaNegInt48
  set x := gaussInv u; set y := gaussInv v
  have hθ0 : 0 ≤ Real.arcsin γ := Real.arcsin_nonneg.mpr hγ0
  have hθ1 : Real.arcsin γ < Real.pi / 2 := by
    rw [← Real.arcsin_one]; exact Real.arcsin_lt_arcsin (by linarith) hγ1 le_rfl
  have hAB : |2 * x * y| ≤ x ^ 2 + y ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]
  have htbl := Bmem48_evalPlackettGL3Table48 n hth (Bmem48_add (Bmem48_sq hx) (Bmem48_sq hy))
    (by have := Bmem48_scale1 (Bmem48_mul hx hy); rwa [show 2 * (x * y) = 2 * x * y by ring] at this)
    hAB hθ0 hθ1
  have hsub := Bmem48_sub (Bmem48_mul hu hv) (Bmem48_div htbl Bmem48_twoPi)
  have hlam : gaussLambda (-γ) u v = u * v - (∫ t in (0 : ℝ)..Real.arcsin γ, plackettIntegrand (x ^ 2 + y ^ 2) (2 * x * y) t) / (2 * Real.pi) := by
    have hgn := gaussOrthant_neg_sin hθ0 hθ1 x y
    rw [Real.sin_arcsin (by linarith) hγ1.le] at hgn
    have hgl : gaussLambda (-γ) u v = gaussOrthant (-γ) x y := by
      unfold gaussLambda
      rw [if_neg (by push Not; exact ⟨hu0, hv0⟩), if_neg (not_le.mpr hu1), if_neg (not_le.mpr hv1)]
    rw [hgl, hgn, gaussCdf_gaussInv hu0 hu1, gaussCdf_gaussInv hv0 hv1, plackettG_eq_plackettIntegrand]; ring
  rwa [← hlam] at hsub

theorem Bmem48_evalEllRho48 {sb : EllSpec48} {sp : EllSpec} (hsb : EllSpec48Mem sb sp)
    {xB yB : B48} {x y : ℝ} (hx : Bmem48 xB x) (hy : Bmem48 yB y) :
    Bmem48 (evalEllRho48 sb xB yB) (ellRho sp x y) := by
  unfold evalEllRho48 ellRho
  exact Bmem48_add hsb.r0 (Bmem48_mul hsb.delta (Bmem48_exp (Bmem48_neg (Bmem48_sub
    (Bmem48_sqrt (Bmem48_add (Bmem48_add (Bmem48_mul hsb.au (Bmem48_sq (Bmem48_add hx hy)))
      (Bmem48_mul hsb.av (Bmem48_sq (Bmem48_sub hx hy)))) hsb.d2)) hsb.d))))

theorem Bmem48_evalEllFInt48 {sb : EllSpec48} {sp : EllSpec} (hsp : EllSpecValid sp)
    (hsb : EllSpec48Mem sb sp) {th0B uB vB xB yB th1B : B48} {u v : ℝ} (nR0 nEx : Nat)
    (hth0 : Bmem48 th0B (Real.arcsin sp.r_ell0))
    (hu : Bmem48 uB u) (hv : Bmem48 vB v) (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1)
    (hx : Bmem48 xB (gaussInv u)) (hy : Bmem48 yB (gaussInv v)) :
    Bmem48 (evalEllFInt48 sb (mkPlackettGL3Table48 th0B nR0) uB vB xB yB th1B nEx)
      (ellF sp u v) := by
  intro hok; unfold evalEllFInt48 at hok ⊢
  cases harc : checkArcsinBracket48 (evalEllRho48 sb xB yB) th1B with
  | false => simp [harc] at hok
  | true =>
    simp only [harc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    set x := gaussInv u; set y := gaussInv v
    set ρ := ellRho sp x y
    have hρB : Bmem48 (evalEllRho48 sb xB yB) ρ := Bmem48_evalEllRho48 hsb hx hy
    have hth1 := checkArcsinBracket48_sound hρB harc
    have hθ0_0 : 0 ≤ Real.arcsin sp.r_ell0 := Real.arcsin_nonneg.mpr hsp.r0_pos.le
    have hr0_lt1 : sp.r_ell0 < 1 := lt_trans hsp.r0_lt_r1 hsp.r1_lt_one
    have hθ0_1 : Real.arcsin sp.r_ell0 < Real.pi / 2 := by
      rw [← Real.arcsin_one]; exact Real.arcsin_lt_arcsin (by linarith [hsp.r0_pos]) hr0_lt1 le_rfl
    have hρ_mem := ellRho_mem_Icc hsp.r0_lt_r1.le hsp.au_pos.le hsp.av_pos.le hsp.d_pos.le x y
    have hρ_ge : sp.r_ell0 ≤ ρ := hρ_mem.1
    have hρ_lt1 : ρ < 1 := lt_of_le_of_lt hρ_mem.2 hsp.r1_lt_one
    have hθ1_ge : Real.arcsin sp.r_ell0 ≤ Real.arcsin ρ := Real.arcsin_le_arcsin hρ_ge
    have hAB : |2 * x * y| ≤ x ^ 2 + y ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]
    have hA_B := Bmem48_add (Bmem48_sq hx) (Bmem48_sq hy)
    have hB2_B : Bmem48 (B48.scalePow2 (B48.mul xB yB) 1) (2 * x * y) := by
      have := Bmem48_scale1 (Bmem48_mul hx hy); rwa [show 2 * (x * y) = 2 * x * y by ring] at this
    have hbase := Bmem48_sub (Bmem48_mul hu hv)
      (Bmem48_div (Bmem48_evalPlackettGL3Table48 nR0 hth0 hA_B hB2_B hAB hθ0_0 hθ0_1) Bmem48_twoPi)
    have hextra := Bmem48_div (Bmem48_evalPlackettGL3Range48 nEx hth0 hth1.1 hA_B hB2_B hAB) Bmem48_twoPi
    have htot := Bmem48_sub hbase hextra hok
    have hF_eq : ellF sp u v =
        u * v - (∫ t in (0 : ℝ)..Real.arcsin sp.r_ell0, plackettIntegrand (x ^ 2 + y ^ 2) (2 * x * y) t) / (2 * Real.pi) -
        (∫ t in Real.arcsin sp.r_ell0..Real.arcsin ρ, plackettIntegrand (x ^ 2 + y ^ 2) (2 * x * y) t) / (2 * Real.pi) := by
      have hgn := gaussOrthant_neg_sin hth1.2.2.2.1 hth1.2.2.2.2 x y
      rw [Real.sin_arcsin (by linarith [hsp.r0_pos, hρ_ge]) hρ_lt1.le] at hgn
      have hell : ellF sp u v = gaussOrthant (-ρ) x y := by
        unfold ellF
        rw [if_neg (by push Not; exact ⟨hu0, hv0⟩), if_neg (not_le.mpr hu1), if_neg (not_le.mpr hv1)]
      rw [hell, hgn, gaussCdf_gaussInv hu0 hu1, gaussCdf_gaussInv hv0 hv1, plackettG_eq_plackettIntegrand]
      have hcont : ∀ t ∈ Icc (0 : ℝ) (Real.arcsin ρ), ContinuousAt (plackettIntegrand (x ^ 2 + y ^ 2) (2 * x * y)) t := fun t ht => by
        have hc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], lt_of_le_of_lt ht.2 hth1.2.2.2.2⟩
        unfold plackettIntegrand
        have hden : 2 * Real.cos t ^ 2 ≠ 0 := by positivity
        fun_prop (disch := assumption)
      have hint1 := ContinuousOn.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hθ0_0 (fun t ht => (hcont t ⟨ht.1, le_trans ht.2 hθ1_ge⟩).continuousWithinAt)
      have hint2 := ContinuousOn.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hθ1_ge (fun t ht => (hcont t ⟨le_trans hθ0_0 ht.1, ht.2⟩).continuousWithinAt)
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]; ring
    rwa [← hF_eq] at htot

theorem Bmem48_evalLsbQ48 {thSbB : B48} {γ : ℝ} (nSb : Nat)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hth : Bmem48 thSbB (Real.arcsin γ))
    {ppfTbl : Array (QPair × B48)} (hppf : checkPpfTable48 ppfTbl = true)
    {u v : QPair} (hu01 : qToReal u ∈ Icc (0 : ℝ) 1) (hv01 : qToReal v ∈ Icc (0 : ℝ) 1)
    (iu iv : Nat) :
    Bmem48 (evalLsbQ48 (mkPlackettGL3Table48 thSbB nSb) ppfTbl u v iu iv)
      (gaussLambda (-γ) (qToReal u) (qToReal v)) := by
  unfold evalLsbQ48
  split_ifs with h0 hu1 hv1
  · rcases Bool.or_eq_true_iff.mp h0 with h | h
    · have hu0 : qToReal u = 0 := le_antisymm (by simpa [qToReal] using qPairLe_sound h) hu01.1
      rw [hu0, gaussLambda_zero_left]; exact Bmem48_zero
    · have hv0 : qToReal v = 0 := le_antisymm (by simpa [qToReal] using qPairLe_sound h) hv01.1
      rw [hv0, gaussLambda_zero_right]; exact Bmem48_zero
  · have hu : qToReal u = 1 := le_antisymm hu01.2 (by simpa [qToReal] using qPairLe_sound hu1)
    rw [hu, gaussLambda_one_left _ hv01.1]; exact Bmem48_qToB48 v
  · have hv : qToReal v = 1 := le_antisymm hv01.2 (by simpa [qToReal] using qPairLe_sound hv1)
    rw [hv, gaussLambda_one_right _ hu01.1 hu01.2]; exact Bmem48_qToB48 u
  · cases hlu : lookupPpf48 ppfTbl iu u with
    | none => intro hok; simp at hok
    | some xB =>
      cases hlv : lookupPpf48 ppfTbl iv v with
      | none => intro hok; simp at hok
      | some yB =>
        obtain ⟨hu0, hu1', hx⟩ := lookupPpf48_sound hppf hlu
        obtain ⟨hv0, hv1', hy⟩ := lookupPpf48_sound hppf hlv
        exact Bmem48_evalGaussLambdaNegInt48 nSb hγ0 hγ1 hth (Bmem48_qToB48 u) (Bmem48_qToB48 v) hu0 hu1' hv0 hv1' hx hy

theorem Bmem48_evalEllFQ48 {sb : EllSpec48} {sp : EllSpec} (hsp : EllSpecValid sp)
    (hsb : EllSpec48Mem sb sp) {th0B : B48} (nR0 : Nat)
    (hth0 : Bmem48 th0B (Real.arcsin sp.r_ell0))
    {ppfTbl : Array (QPair × B48)} (hppf : checkPpfTable48 ppfTbl = true)
    {u v : QPair} (hu01 : qToReal u ∈ Icc (0 : ℝ) 1) (hv01 : qToReal v ∈ Icc (0 : ℝ) 1)
    (iu iv : Nat) (th1B : B48) (nEx : Nat) :
    Bmem48 (evalEllFQ48 sb (mkPlackettGL3Table48 th0B nR0) ppfTbl u v iu iv th1B nEx)
      (ellF sp (qToReal u) (qToReal v)) := by
  unfold evalEllFQ48
  split_ifs with h0 hu1 hv1
  · rcases Bool.or_eq_true_iff.mp h0 with h | h
    · have hu0 : qToReal u = 0 := le_antisymm (by simpa [qToReal] using qPairLe_sound h) hu01.1
      rw [hu0, ellF_zero_left]; exact Bmem48_zero
    · have hv0 : qToReal v = 0 := le_antisymm (by simpa [qToReal] using qPairLe_sound h) hv01.1
      rw [hv0, ellF_zero_right]; exact Bmem48_zero
  · have hu : qToReal u = 1 := le_antisymm hu01.2 (by simpa [qToReal] using qPairLe_sound hu1)
    rw [hu, ellF_one_left sp hv01.1]; exact Bmem48_qToB48 v
  · have hv : qToReal v = 1 := le_antisymm hv01.2 (by simpa [qToReal] using qPairLe_sound hv1)
    rw [hv, ellF_one_right sp hu01.1 hu01.2]; exact Bmem48_qToB48 u
  · cases hlu : lookupPpf48 ppfTbl iu u with
    | none => intro hok; simp at hok
    | some xB =>
      cases hlv : lookupPpf48 ppfTbl iv v with
      | none => intro hok; simp at hok
      | some yB =>
        obtain ⟨hu0, hu1', hx⟩ := lookupPpf48_sound hppf hlu
        obtain ⟨hv0, hv1', hy⟩ := lookupPpf48_sound hppf hlv
        exact Bmem48_evalEllFInt48 hsp hsb nR0 nEx hth0 (Bmem48_qToB48 u) (Bmem48_qToB48 v) hu0 hu1' hv0 hv1' hx hy

end YuQ9.Ell

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Cert.LeafPolyBridge

/-!
# `YuQ9.Interior.SlabSoundCore`: Core Soundness Combinators for Interior Slabs (`q9_cover.json.gz`)

Provides zero-`sorry`, zero-`native_decide` bridge combinators connecting already-compiled
`Slab{K:02d}Poly3D` (`decide +kernel` 3D positivity shards) and `Part3D` root-grid partition
certificates to `SlabStrict` (without importing heavy exterior `Poly3D`/Fourier shards!).
`YuQ9.Interior.Assembly` connects `SlabStrict (3/20) (15/16)` directly to
`YuQ9.Exterior.InteriorBoxStrict` and `YuQ9.Exterior.monotoneQ9Strict_of_interior_uncond`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open QStab
open YuQ9.Base97
open YuQ9.Cert
open YuQ9.Cert.Poly3D
open YuQ9.Cert.LeafPolyBridge

/-- Strict `q = 9` stability on the interior `ρ`-slab `[rLo, rHi]` intersected with the
compact interior box `β ∈ [0, 15/16], v ∈ [0, 29/32], β² + v ∈ [2/5, 29/32]`. -/
def SlabStrict (rLo rHi : ℝ) : Prop :=
  ∀ {N : ℕ} {g : (Fin N → Bool) → ℝ} {i₀ : Fin N} {ρ : ℝ},
    YuQ9.Spec.IsBalanced g → YuQ9.Spec.IsBoolean g → YuQ9.Bridge.IsMonotone g →
    (∀ i : Fin N, |QStab.fc g {i}| ≤ QStab.fc g {i₀}) →
    (0 ≤ QStab.fc g {i₀} ∧ QStab.fc g {i₀} ≤ 15 / 16) →
    (0 ≤ QStab.W1 g - QStab.fc g {i₀} ^ 2 ∧ QStab.W1 g - QStab.fc g {i₀} ^ 2 ≤ 29 / 32) →
    (2 / 5 ≤ QStab.W1 g ∧ QStab.W1 g ≤ 29 / 32) →
    rLo ≤ ρ → ρ ≤ rHi →
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) < YuQ9.Spec.F9 ρ

/-- Exact unweighted Lorenz hinge expression for channel `ch` at `(r0, tau)`. -/
noncomputable def lorenzChanHingeReal (r0 : ℝ) (ch : LorenzChan) (tau a b : ℝ) : ℝ :=
  match ch with
  | .b       => max 0 (b - tau)
  | .oneSubB => max 0 (1 - b - tau)
  | .u       => (1 / 2) * max 0 ((1 + a - b) / 2 - tau) + (1 / 2) * max 0 ((1 - a - b) / 2 - tau)
  | .v       => (1 / 2) * max 0 ((1 + a + b) / 2 - tau) + (1 / 2) * max 0 ((1 - a + b) / 2 - tau)
  | .f       => (1 / 4) * max 0 ((1 + a + r0 * b) / 2 - tau) +
                (1 / 4) * max 0 ((1 - a - r0 * b) / 2 - tau) +
                (1 / 4) * max 0 ((1 + a - r0 * b) / 2 - tau) +
                (1 / 4) * max 0 ((1 - a + r0 * b) / 2 - tau)

/-- Unweighted Lorenz channel upper bound on `[0, r0] × [bLo, bHi]`:
exact typed seam for Track F2 (`YuQ9.Ell.SOSChannelSound`). -/
def LorenzBoundValid (r0 bLo bHi : ℝ) (ch : LorenzChan) (tau rhs : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (S : SectionLaw ι) (r : ℝ),
    0 ≤ r → r ≤ r0 → bLo ≤ S.β → S.β ≤ bHi →
    E (fun z => lorenzChanHingeReal r0 ch tau (S.a r z) (S.b r z)) ≤ rhs

lemma lorenzCutPolyReal_eq_mul (r0 : ℝ) (u : LorenzCutUse) (a b : ℝ) :
    lorenzCutPolyReal r0 u a b =
      Base97Sound.ratReal u.w * lorenzChanHingeReal r0 u.ch (Base97Sound.ratReal u.tau) a b := by
  unfold lorenzCutPolyReal lorenzChanHingeReal
  cases u.ch <;> ring

/-- Factors out nonnegative dual weight `u.w ≥ 0` from `LorenzCutValid` to unweighted `LorenzBoundValid`. -/
theorem lorenzCutValid_of_bound {r0 bLo bHi : ℝ} {u : LorenzCutUse}
    (hw_nn : 0 ≤ Base97Sound.ratReal u.w)
    (hb : LorenzBoundValid r0 bLo bHi u.ch (Base97Sound.ratReal u.tau) (Base97Sound.ratReal u.rhs)) :
    LorenzCutValid r0 bLo bHi u := by
  intro ι _ _ S r hr0 hrr0 hbLo hbHi
  have hrew : (fun z => lorenzCutPolyReal r0 u (S.a r z) (S.b r z)) =
      fun z => Base97Sound.ratReal u.w * lorenzChanHingeReal r0 u.ch (Base97Sound.ratReal u.tau) (S.a r z) (S.b r z) :=
    funext fun z => lorenzCutPolyReal_eq_mul r0 u (S.a r z) (S.b r z)
  rw [hrew, E_smul]
  exact mul_le_mul_of_nonneg_left (hb S r hr0 hrr0 hbLo hbHi) hw_nn

/-- Pure-`Bool` check that every Lorenz cut weight in a shard is nonnegative (`0 ≤ u.w`). -/
def shardLorenzWNonneg (lfs : List CertLeafData) : Bool :=
  lfs.all fun lf => lf.lorenz.all fun u => Base97Eval.qLe (0, 1) u.w

/-- Pure-`Bool` check across a list of shards that every Lorenz cut weight is nonnegative. -/
def shardsLorenzWNonneg (shs : List (List CertLeafData)) : Bool :=
  shs.all shardLorenzWNonneg

theorem shardLorenzWNonneg_sound {lfs : List CertLeafData} (h : shardLorenzWNonneg lfs = true) :
    ∀ lf ∈ lfs, ∀ u ∈ lf.lorenz, 0 ≤ Base97Sound.ratReal u.w := by
  intro lf hlf u hu
  have h1 := List.all_eq_true.mp h lf hlf
  have h2 := List.all_eq_true.mp h1 u hu
  have h3 := (Base97Sound.qLe_sound h2).2.2
  rwa [show Base97Sound.ratReal (0, 1) = 0 by unfold Base97Sound.ratReal; norm_num] at h3

/-- Generalized lockstep shard soundness supporting arbitrary active Lorenz cuts! -/
theorem checkShardAgainstPoly3D_sound_lorenz {fTable : List FourierCutEntry} {allow1 allow2 : Bool}
    (hfTable : ∀ e ∈ fTable, FourierCutValid e) :
    ∀ {lfs : List CertLeafData} {entries : List (ℕ × ℤ × Poly3DSpec × Poly3DCert)},
      (∀ lf ∈ lfs, ∀ u ∈ lf.lorenz,
        LorenzCutValid lf.box.rHi.toReal lf.box.bLo.toReal lf.box.bHi.toReal u) →
      checkShardAgainstPoly3D fTable allow1 allow2 lfs entries = true →
      entries.all (fun e => checkPoly3D e.2.2.1 e.2.2.2) = true →
      ∀ lf ∈ lfs, LeafCertified allow1 allow2 lf
  | [], _, _, _, _, _, h => nomatch h
  | lf :: lfs, (id1, c1, s1, cert1) :: (id2, c2, s2, cert2) :: (id3, c3, s3, cert3) :: es,
      hlor, hchk, hpoly, x, hx => by
    unfold checkShardAgainstPoly3D at hchk
    obtain ⟨_, h1⟩ := (YuQ9.Cert.band_eq_true _ _).mp hchk
    obtain ⟨_, h2⟩ := (YuQ9.Cert.band_eq_true _ _).mp h1
    obtain ⟨_, h3⟩ := (YuQ9.Cert.band_eq_true _ _).mp h2
    obtain ⟨_, h4⟩ := (YuQ9.Cert.band_eq_true _ _).mp h3
    obtain ⟨_, h5⟩ := (YuQ9.Cert.band_eq_true _ _).mp h4
    obtain ⟨_, h6⟩ := (YuQ9.Cert.band_eq_true _ _).mp h5
    obtain ⟨hleaf, hrest⟩ := (YuQ9.Cert.band_eq_true _ _).mp h6
    simp only [List.all_cons, Bool.and_eq_true] at hpoly
    obtain ⟨hp1, hp2, hp3, hprest⟩ := hpoly
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact checkCertLeaf_sound hfTable (hlor x (List.mem_cons_self ..)) hleaf hp1 hp2 hp3
    · exact checkShardAgainstPoly3D_sound_lorenz hfTable
        (fun y hy => hlor y (List.mem_cons_of_mem _ hy)) hrest hprest x hx'
  | _ :: _, [], _, hchk, _, _, _ => by simp [checkShardAgainstPoly3D] at hchk
  | _ :: _, [_], _, hchk, _, _, _ => by simp [checkShardAgainstPoly3D] at hchk
  | _ :: _, [_, _], _, hchk, _, _, _ => by simp [checkShardAgainstPoly3D] at hchk

/-- Single-shard step combinator for zero-Lorenz interior slabs (`allow1 = true, allow2 = true`). -/
theorem shard_step_noLorenz {fTable : List FourierCutEntry}
    (hfTable : ∀ e ∈ fTable, FourierCutValid e)
    {sh : List CertLeafData} {rest : List (List CertLeafData)}
    {entries : List (ℕ × ℤ × Poly3DSpec × Poly3DCert)}
    (hbr : checkShardAgainstPoly3D fTable true true sh entries = true)
    (hpo : entries.all (fun e => checkPoly3D e.2.2.1 e.2.2.2) = true)
    (htail : rest.all shardNoLorenz = true → ∀ s ∈ rest, ∀ lf ∈ s, LeafCertified true true lf) :
    (sh :: rest).all shardNoLorenz = true →
    ∀ s ∈ sh :: rest, ∀ lf ∈ s, LeafCertified true true lf := by
  intro hnl s hs
  simp only [List.all_cons, Bool.and_eq_true] at hnl
  rcases List.mem_cons.mp hs with rfl | hs'
  · exact checkShardAgainstPoly3D_sound hfTable (shardNoLorenz_sound hnl.1) hbr hpo
  · exact htail hnl.2 s hs'

/-- Single-shard step combinator for active-Lorenz interior slabs (`allow1 = true, allow2 = true`). -/
theorem shard_step_lorenz {fTable : List FourierCutEntry}
    (hfTable : ∀ e ∈ fTable, FourierCutValid e)
    {sh : List CertLeafData} {rest : List (List CertLeafData)}
    {entries : List (ℕ × ℤ × Poly3DSpec × Poly3DCert)}
    (hbr : checkShardAgainstPoly3D fTable true true sh entries = true)
    (hpo : entries.all (fun e => checkPoly3D e.2.2.1 e.2.2.2) = true)
    (htail : (∀ s ∈ rest, ∀ lf ∈ s, ∀ u ∈ lf.lorenz,
      LorenzCutValid lf.box.rHi.toReal lf.box.bLo.toReal lf.box.bHi.toReal u) →
      ∀ s ∈ rest, ∀ lf ∈ s, LeafCertified true true lf) :
    (∀ s ∈ sh :: rest, ∀ lf ∈ s, ∀ u ∈ lf.lorenz,
      LorenzCutValid lf.box.rHi.toReal lf.box.bLo.toReal lf.box.bHi.toReal u) →
    ∀ s ∈ sh :: rest, ∀ lf ∈ s, LeafCertified true true lf := by
  intro hlor s hs
  rcases List.mem_cons.mp hs with rfl | hs'
  · exact checkShardAgainstPoly3D_sound_lorenz hfTable (hlor s (List.mem_cons_self ..)) hbr hpo
  · exact htail (fun s' hs'' => hlor s' (List.mem_cons_of_mem _ hs'')) s hs'

/-- Master zero-smooth interior slab theorem: turns a slab's contiguous `r`-subslab `RootGrid3D`
certificates + certified `leafShards` + `exclTable` into `SlabStrict domain.rLo.toReal domain.rHi.toReal`. -/
theorem slabStrict_of_std_slabs
    {domain : Box3D} {subSlabs : List Interval1Q}
    {exclTable : List FourierExclEntry} {leafShards : List (List CertLeafData)}
    (hbLo : domain.bLo.toReal = 0) (hbHi : domain.bHi.toReal = 15 / 16)
    (hvLo : domain.vLo.toReal = 0) (hvHi : domain.vHi.toReal = 29 / 32)
    (hCover : checkIntervals1D domain.rLo domain.rHi subSlabs = true)
    (hSubGrids : ∀ iv ∈ subSlabs, ∃ g : RootGrid3D ExtLeaf,
      checkRootGrid3D (checkExtLeaf true true exclTable leafShards)
        ⟨iv.lo, iv.hi, domain.bLo, domain.bHi, domain.vLo, domain.vHi⟩ g = true ∧
      gridNoW1Gt25 g = true)
    (hExclTable : ∀ e ∈ exclTable, FourierExclValid e)
    (hShardsCert : ∀ sh ∈ leafShards, ∀ lf ∈ sh, LeafCertified true true lf) :
    SlabStrict domain.rLo.toReal domain.rHi.toReal := by
  intro N g i₀ ρ hbal hB hmono hmax ⟨hβ_lo, hβ_hi⟩ ⟨hv_lo, hv_hi⟩ ⟨hW_lo, hW_hi⟩ hρ_lo hρ_hi
  have hmem : MemBox3D domain ρ (QStab.fc g {i₀}) (QStab.W1 g - QStab.fc g {i₀} ^ 2) :=
    ⟨hρ_lo, hρ_hi, by rw [hbLo]; exact hβ_lo, by rw [hbHi]; exact hβ_hi,
     by rw [hvLo]; exact hv_lo, by rw [hvHi]; exact hv_hi⟩
  have hleaf := checkExtLeaf_sound (allow1 := true) (allow2 := true) (guardGt25 := true)
    (exclTable := exclTable) (leafShards := leafShards)
    hExclTable hShardsCert hbal hB hmono hmax (fun _ => hW_hi) (fun _ => hW_lo) (fun h => by cases h)
  have hleaf' : ∀ (box : Box3D) (lf : ExtLeaf),
      YuQ9.Cert.band (isNotW1Gt25 lf) (checkExtLeaf true true exclTable leafShards box lf) = true →
      ∀ r β v, MemBox3D box r β v →
        β = QStab.fc g {i₀} → v = QStab.W1 g - QStab.fc g {i₀} ^ 2 →
        YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp r g x)) < YuQ9.Spec.F9 r := by
    intro box lf hok
    exact hleaf box lf (by simpa using hok)
  have hcov : ∀ r β v, MemBox3D domain r β v →
      β = QStab.fc g {i₀} → v = QStab.W1 g - QStab.fc g {i₀} ^ 2 →
      YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp r g x)) < YuQ9.Spec.F9 r := by
    refine slabCover3D_sharded hCover ?_
    intro iv hiv
    obtain ⟨grid, hok, hno⟩ := hSubGrids iv hiv
    exact rootGrid3D_sound hleaf' (checkRootGrid3D_strengthen_noW1Gt25 hok hno)
  exact hcov ρ (QStab.fc g {i₀}) (QStab.W1 g - QStab.fc g {i₀} ^ 2) hmem rfl rfl

/-- Glues two adjacent `SlabStrict` intervals `[a, b]` and `[b, c]` into `[a, c]`. -/
theorem slabStrict_trans {a b c : ℝ} (h1 : SlabStrict a b) (h2 : SlabStrict b c) :
    SlabStrict a c := by
  intro N g i₀ ρ hbal hB hmono hmax hβ hv hW hlo hhi
  rcases le_total ρ b with hle | hge
  · exact h1 hbal hB hmono hmax hβ hv hW hlo hle
  · exact h2 hbal hB hmono hmax hβ hv hW hge hhi

end YuQ9.Interior

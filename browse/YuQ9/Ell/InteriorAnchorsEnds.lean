/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Ell.SOSChannelSound
import YuQ9.Ell.InteriorAnchorsLow
import YuQ9.Ell.InteriorAnchorsHigh

/-!
# `YuQ9.Ell.InteriorAnchorsEnds`: Unified Dispatch for All 15 Certified Low-`r` & High-`r` Interior 4D SOS Anchors

Combines `YuQ9.Ell.InteriorAnchorsLow` (`4` `Sqrt8` rungs covering `r ≤ 12/25`, Slabs `02–04`, `16,504`
Lorenz leaves) and `YuQ9.Ell.InteriorAnchorsHigh` (`11` `Poly10` rungs covering `r ∈ [29/40, 41/50]`,
Slabs `29–33`, `19,900` Lorenz leaves) into a single indexed lookup & 5-channel dispatch interface for
downstream interior slab bridges (`Track E1` / `YuQ9.Interior.Assembly`):

- `EndAnchorId`: enumeration of all `15` live-verified pure-kernel 4D SOS rungs (`30` `decide +kernel` shards).
- `endAnchorR`, `endAnchorPolyCerts`, `endAnchorSqrtCerts`, `endAnchorPhi`, `checkEndChannelCert`.
- `endAnchorLookup`: selects the tightest valid anchor rung `id` with `r₀ ≤ endAnchorR id` (sound via
  `endAnchorLookup_le`).
- `endAnchor_twoPointValid`: unified `TwoPointValid` across all `15` rungs.
- `endAnchor_channel_{b,one_sub_b,u,v,f}`: unified 5-channel upper-bound theorems matching
  `YuQ9.Ell.SOSChannelSound.lorenz_channel_*_of_SOS`.

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Ell.InteriorAnchorsEnds

open Set
open YuQ9.Ell YuQ9.Ell.PolySOSEval YuQ9.Ell.SqrtIdealSOSEval YuQ9.Ell.SOSChannelEval
open YuQ9.Ell.InteriorAnchorsLow YuQ9.Ell.InteriorAnchorsHigh

/-- Identifier for the `15` certified interior end-band 4D SOS anchor rungs (`4` Low-`r` + `11` High-`r`). -/
inductive EndAnchorId where
  | low_r0400
  | low_r0430
  | low_r0465
  | low_r0480
  | hi_r0725
  | hi_r0735
  | hi_r0746
  | hi_r0756
  | hi_r0767
  | hi_r0778
  | hi_r0789
  | hi_r0795
  | hi_r0797
  | hi_r0800
  | hi_r0820
  deriving DecidableEq, Repr

/-- Exact rational correlation ceiling `r_anc` for each end-band anchor rung. -/
def endAnchorR : EndAnchorId → QVal
  | .low_r0400 => low_r0400_rAnc
  | .low_r0430 => low_r0430_rAnc
  | .low_r0465 => low_r0465_rAnc
  | .low_r0480 => low_r0480_rAnc
  | .hi_r0725  => hi_r0725_rAnc
  | .hi_r0735  => hi_r0735_rAnc
  | .hi_r0746  => hi_r0746_rAnc
  | .hi_r0756  => hi_r0756_rAnc
  | .hi_r0767  => hi_r0767_rAnc
  | .hi_r0778  => hi_r0778_rAnc
  | .hi_r0789  => hi_r0789_rAnc
  | .hi_r0795  => hi_r0795_rAnc
  | .hi_r0797  => hi_r0797_rAnc
  | .hi_r0800  => hi_r0800_rAnc
  | .hi_r0820  => hi_r0820_rAnc

/-- Certified `PolySOSCertKron` atom list for each end-band anchor rung. -/
def endAnchorPolyCerts : EndAnchorId → List PolySOSCertKron
  | .low_r0400 => low_r0400_polyCerts
  | .low_r0430 => low_r0430_polyCerts
  | .low_r0465 => low_r0465_polyCerts
  | .low_r0480 => low_r0480_polyCerts
  | .hi_r0725  => hi_r0725_polyCerts
  | .hi_r0735  => hi_r0735_polyCerts
  | .hi_r0746  => hi_r0746_polyCerts
  | .hi_r0756  => hi_r0756_polyCerts
  | .hi_r0767  => hi_r0767_polyCerts
  | .hi_r0778  => hi_r0778_polyCerts
  | .hi_r0789  => hi_r0789_polyCerts
  | .hi_r0795  => hi_r0795_polyCerts
  | .hi_r0797  => hi_r0797_polyCerts
  | .hi_r0800  => hi_r0800_polyCerts
  | .hi_r0820  => hi_r0820_polyCerts

/-- Certified `SqrtSOSCertKron` atom list for each end-band anchor rung. -/
def endAnchorSqrtCerts : EndAnchorId → List SqrtSOSCertKron
  | .low_r0400 => low_r0400_sqrtCerts
  | .low_r0430 => low_r0430_sqrtCerts
  | .low_r0465 => low_r0465_sqrtCerts
  | .low_r0480 => low_r0480_sqrtCerts
  | .hi_r0725  => hi_r0725_sqrtCerts
  | .hi_r0735  => hi_r0735_sqrtCerts
  | .hi_r0746  => hi_r0746_sqrtCerts
  | .hi_r0756  => hi_r0756_sqrtCerts
  | .hi_r0767  => hi_r0767_sqrtCerts
  | .hi_r0778  => hi_r0778_sqrtCerts
  | .hi_r0789  => hi_r0789_sqrtCerts
  | .hi_r0795  => hi_r0795_sqrtCerts
  | .hi_r0797  => hi_r0797_sqrtCerts
  | .hi_r0800  => hi_r0800_sqrtCerts
  | .hi_r0820  => hi_r0820_sqrtCerts

/-- Dihedral multi-atom envelope `Φ` for each end-band anchor rung. -/
noncomputable def endAnchorPhi (id : EndAnchorId) : ℝ → ℝ → ℝ :=
  envelopePhi (endAnchorPolyCerts id) (endAnchorSqrtCerts id)

/-- Pure-kernel channel bound checker dispatched on an `EndAnchorId`. -/
def checkEndChannelCert (id : EndAnchorId) (bLo bHi tau uBound : QVal) (cc : ChannelCert) : Bool :=
  checkChannelCert (endAnchorPolyCerts id) (endAnchorSqrtCerts id) (endAnchorR id) bLo bHi tau uBound cc

/-- Low-`r` ladder ordered ascending (`r ≤ 12/25`). -/
def lowAnchorOrder : List EndAnchorId :=
  [.low_r0400, .low_r0430, .low_r0465, .low_r0480]

/-- High-`r` ladder ordered ascending (`r ∈ [29/40, 41/50]`). -/
def highAnchorOrder : List EndAnchorId :=
  [.hi_r0725, .hi_r0735, .hi_r0746, .hi_r0756, .hi_r0767, .hi_r0778,
   .hi_r0789, .hi_r0795, .hi_r0797, .hi_r0800, .hi_r0820]

/-- Complete ordered end-band ladder (`15` rungs). -/
def allEndAnchors : List EndAnchorId := lowAnchorOrder ++ highAnchorOrder

/-- Lookup the tightest certified end-band anchor rung with `r0 ≤ endAnchorR id`
(restricted to the Low-`r` band `r0 ≤ 12/25` or High-`r` band `72/100 ≤ r0 ≤ 41/50`). -/
def endAnchorLookup (r0 : QVal) : Option EndAnchorId :=
  if qLe r0 ⟨12, 25⟩ then
    lowAnchorOrder.find? fun id => qLe r0 (endAnchorR id)
  else if qLe ⟨72, 100⟩ r0 then
    highAnchorOrder.find? fun id => qLe r0 (endAnchorR id)
  else
    none

private lemma list_find_qLe_sound {ls : List EndAnchorId} {r0 : QVal} {id : EndAnchorId}
    (h : ls.find? (fun a => qLe r0 (endAnchorR a)) = some id) :
    evalQVal r0 ≤ evalQVal (endAnchorR id) := by
  have hpred : qLe r0 (endAnchorR id) = true :=
    List.find?_some (p := fun a => qLe r0 (endAnchorR a)) h
  exact (qLe_sound hpred).2.2

/-- Soundness of `endAnchorLookup`: any returned rung satisfies `r0 ≤ endAnchorR id`. -/
theorem endAnchorLookup_le {r0 : QVal} {id : EndAnchorId}
    (h : endAnchorLookup r0 = some id) :
    evalQVal r0 ≤ evalQVal (endAnchorR id) := by
  unfold endAnchorLookup at h
  split_ifs at h
  · exact list_find_qLe_sound h
  · exact list_find_qLe_sound h

theorem endAnchor_hp (id : EndAnchorId) : ∀ c ∈ endAnchorPolyCerts id,
    checkPolySOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal (endAnchorR id) := by
  cases id
  · exact low_r0400_hp
  · exact low_r0430_hp
  · exact low_r0465_hp
  · exact low_r0480_hp
  · exact hi_r0725_hp
  · exact hi_r0735_hp
  · exact hi_r0746_hp
  · exact hi_r0756_hp
  · exact hi_r0767_hp
  · exact hi_r0778_hp
  · exact hi_r0789_hp
  · exact hi_r0795_hp
  · exact hi_r0797_hp
  · exact hi_r0800_hp
  · exact hi_r0820_hp

theorem endAnchor_hs (id : EndAnchorId) : ∀ c ∈ endAnchorSqrtCerts id,
    checkSqrtSOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal (endAnchorR id) := by
  cases id
  · exact low_r0400_hs
  · exact low_r0430_hs
  · exact low_r0465_hs
  · exact low_r0480_hs
  · exact hi_r0725_hs
  · exact hi_r0735_hs
  · exact hi_r0746_hs
  · exact hi_r0756_hs
  · exact hi_r0767_hs
  · exact hi_r0778_hs
  · exact hi_r0789_hs
  · exact hi_r0795_hs
  · exact hi_r0797_hs
  · exact hi_r0800_hs
  · exact hi_r0820_hs

theorem endAnchor_twoPointValid (id : EndAnchorId) :
    TwoPointValid (evalQVal (endAnchorR id)) (endAnchorPhi id) := by
  cases id
  · exact low_r0400_twoPointValid
  · exact low_r0430_twoPointValid
  · exact low_r0465_twoPointValid
  · exact low_r0480_twoPointValid
  · exact hi_r0725_twoPointValid
  · exact hi_r0735_twoPointValid
  · exact hi_r0746_twoPointValid
  · exact hi_r0756_twoPointValid
  · exact hi_r0767_twoPointValid
  · exact hi_r0778_twoPointValid
  · exact hi_r0789_twoPointValid
  · exact hi_r0795_twoPointValid
  · exact hi_r0797_twoPointValid
  · exact hi_r0800_twoPointValid
  · exact hi_r0820_twoPointValid

/-- Unified `b`-channel upper bound dispatched on any certified `EndAnchorId`. -/
theorem endAnchor_channel_b {ι : Type*} [Fintype ι] [DecidableEq ι]
    (id : EndAnchorId) {bLo bHi tau uBound : QVal} {u : U1DEnvCert}
    (hchk : checkEndChannelCert id bLo bHi tau uBound (.oneFunc .chB u) = true)
    {r' : ℝ} (hr'0 : 0 ≤ r') (hrr : r' ≤ evalQVal (endAnchorR id))
    {d : (ι → Bool) → ℝ} (hd : ∀ z, d z ∈ Icc (0 : ℝ) 1) (hB_hi : QStab.E d ≤ evalQVal bHi) :
    QStab.E (fun z => max (QStab.T r' d z - evalQVal tau) 0) ≤ evalQVal uBound :=
  lorenz_channel_b_of_SOS (endAnchor_hp id) (endAnchor_hs id) hchk hr'0 hrr hd hB_hi

/-- Unified `(1 - b)`-channel upper bound dispatched on any certified `EndAnchorId`. -/
theorem endAnchor_channel_one_sub_b {ι : Type*} [Fintype ι] [DecidableEq ι]
    (id : EndAnchorId) {bLo bHi tau uBound : QVal} {u : U1DEnvCert}
    (hchk : checkEndChannelCert id bLo bHi tau uBound (.oneFunc .chOneSubB u) = true)
    {r' : ℝ} (hr'0 : 0 ≤ r') (hrr : r' ≤ evalQVal (endAnchorR id))
    {d : (ι → Bool) → ℝ} (hd : ∀ z, d z ∈ Icc (0 : ℝ) 1) (hB_lo : evalQVal bLo ≤ QStab.E d) :
    QStab.E (fun z => max (1 - QStab.T r' d z - evalQVal tau) 0) ≤ evalQVal uBound :=
  lorenz_channel_one_sub_b_of_SOS (endAnchor_hp id) (endAnchor_hs id) hchk hr'0 hrr hd hB_lo

/-- Unified `u`-channel upper bound dispatched on any certified `EndAnchorId`. -/
theorem endAnchor_channel_u {ι : Type*} [Fintype ι] [DecidableEq ι]
    (id : EndAnchorId) {bLo bHi tau uBound : QVal} {u : U1DEnvCert}
    (hchk : checkEndChannelCert id bLo bHi tau uBound (.oneFunc .chU u) = true)
    {r' : ℝ} (hr'0 : 0 ≤ r') (hrr : r' ≤ evalQVal (endAnchorR id))
    {c d : (ι → Bool) → ℝ} (hcd_abs : ∀ z, |c z| + d z ≤ 1) (hd0 : ∀ z, 0 ≤ d z)
    (hc_bal : QStab.E c = 0) (hB_lo : evalQVal bLo ≤ QStab.E d) :
    QStab.E (fun z => (max ((1 - QStab.T r' d z + QStab.T r' c z) / 2 - evalQVal tau) 0 +
                       max ((1 - QStab.T r' d z - QStab.T r' c z) / 2 - evalQVal tau) 0) / 2) ≤
      evalQVal uBound :=
  lorenz_channel_u_of_SOS (endAnchor_hp id) (endAnchor_hs id) hchk hr'0 hrr hcd_abs hd0 hc_bal hB_lo

/-- Unified `v`-channel upper bound dispatched on any certified `EndAnchorId`. -/
theorem endAnchor_channel_v {ι : Type*} [Fintype ι] [DecidableEq ι]
    (id : EndAnchorId) {bLo bHi tau uBound : QVal} {u : U1DEnvCert}
    (hchk : checkEndChannelCert id bLo bHi tau uBound (.oneFunc .chV u) = true)
    {r' : ℝ} (hr'0 : 0 ≤ r') (hrr : r' ≤ evalQVal (endAnchorR id))
    {c d : (ι → Bool) → ℝ} (hcd_abs : ∀ z, |c z| + d z ≤ 1) (hd0 : ∀ z, 0 ≤ d z)
    (hc_bal : QStab.E c = 0) (hB_hi : QStab.E d ≤ evalQVal bHi) :
    QStab.E (fun z => (max ((1 + QStab.T r' d z + QStab.T r' c z) / 2 - evalQVal tau) 0 +
                       max ((1 + QStab.T r' d z - QStab.T r' c z) / 2 - evalQVal tau) 0) / 2) ≤
      evalQVal uBound :=
  lorenz_channel_v_of_SOS (endAnchor_hp id) (endAnchor_hs id) hchk hr'0 hrr hcd_abs hd0 hc_bal hB_hi

/-- Unified quarter-weighted 4-hinge `f`-channel upper bound dispatched on any certified `EndAnchorId`. -/
theorem endAnchor_channel_f {ι : Type*} [Fintype ι] [DecidableEq ι]
    (id : EndAnchorId) {bLo bHi tau uBound : QVal} {fc : FChannelCert}
    (hchk : checkEndChannelCert id bLo bHi tau uBound (.fChan fc) = true)
    (hbl_lt : evalQVal bLo < evalQVal bHi)
    {r' r_box : ℝ} (hr'0 : 0 ≤ r') (hr'box : r' ≤ r_box) (hboxr : r_box ≤ evalQVal (endAnchorR id))
    {c d : (ι → Bool) → ℝ} (hcd_abs : ∀ z, |c z| + d z ≤ 1) (hd0 : ∀ z, 0 ≤ d z)
    (hc_bal : QStab.E c = 0)
    (hB_mem : QStab.E d ∈ Icc (evalQVal bLo) (evalQVal bHi)) :
    let f1 : (ι → Bool) → ℝ := fun z => (1 + QStab.T r' c z + r_box * QStab.T r' d z) / 2
    let f2 : (ι → Bool) → ℝ := fun z => (1 + QStab.T r' c z - r_box * QStab.T r' d z) / 2
    QStab.E (fun z => (max (f1 z - evalQVal tau) 0 + max (1 - f1 z - evalQVal tau) 0 +
                       max (f2 z - evalQVal tau) 0 + max (1 - f2 z - evalQVal tau) 0) / 4) ≤
      evalQVal uBound :=
  lorenz_channel_f_of_SOS (endAnchor_hp id) (endAnchor_hs id) hchk hbl_lt hr'0 hr'box hboxr hcd_abs hd0 hc_bal hB_mem

end YuQ9.Ell.InteriorAnchorsEnds

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Ell.EllTwoPtFastSound

/-!
# `YuQ9.Ell.EllTwoPtCover`: Fast Zero-Boilerplate Combinators for Full-Anchor Stage-2 Covers

Pure Lean 4 proof combinators (zero `decide +kernel`, zero `sorry`) connecting batched pure-`Init`
48-bit 2D & 4D shards (`checkEll2DFastShard`, `checkEll4DFastBatch`) into complete per-slab and
full-anchor `TwoPointValid` theorems via `twoPointValid_ellPhiTilde_of_cover`:

1. `slabDenPosBool` / `box4ValidBool` — one-shot `by decide` validity predicates.
2. `twoPt_of_shard2` / `twoPt_of_batch4_idx` — `O(1)` item extraction without unfolding large trees.
3. `box4_split0`..`box4_split3` + `box4_pruned` — zero-arithmetic binary partition cover of `Box4Q`.
4. `inBox4Q_unit_of_inSlab` — universal root box `[0, 1]⁴` (or tighter `[aLo, 1] × [0, aHi] × [bLo, 1] × [0, bHi]`).
5. `strip_of_collar_and_4d`, `slab_of_b_strips`, `slab_split_a`, `slab_split_b`, `canonical_of_slabs` —
   exact zero-gap assembly from 2D SB + 2D collars + 4D bulk shards to `TwoPointValid`.
-/

set_option autoImplicit false

namespace YuQ9.Ell

open Set

/-! ## 1. Decidable Rational Validity Helpers -/

def slabDenPosBool (sb : SlabBoundsQ) : Bool :=
  decide (0 < sb.aLo.2) && decide (0 < sb.aHi.2) &&
  decide (0 < sb.bLo.2) && decide (0 < sb.bHi.2) &&
  decide (0 < sb.twoHMin.2) && decide (0 < sb.twoHMax.2) &&
  decide (0 < sb.twoLMin.2) && decide (0 < sb.twoLMax.2)

lemma slabDenPos_of_bool {sb : SlabBoundsQ} (h : slabDenPosBool sb = true) : sb.denPos := by
  unfold slabDenPosBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2,
    h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

def box4ValidBool (b : Box4Q) : Bool :=
  qLe (0, 1) b.upl && qLe b.uph (1, 1) &&
  qLe (0, 1) b.uml && qLe b.umh (1, 1) &&
  qLe (0, 1) b.vpl && qLe b.vph (1, 1) &&
  qLe (0, 1) b.vml && qLe b.vmh (1, 1)

private lemma qLe_zero_den_le {q : QPair} (h : qLe (0, 1) q = true) :
    0 < q.2 ∧ 0 ≤ qToReal q := by
  have hd : 0 < q.2 := by
    unfold qLe at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2
  have hle := qPairLe_sound h
  rw [show qToReal (0, 1) = 0 by unfold qToReal; norm_num] at hle
  exact ⟨hd, hle⟩

private lemma qLe_one_den_le {q : QPair} (h : qLe q (1, 1) = true) :
    0 < q.2 ∧ qToReal q ≤ 1 := by
  have hd : 0 < q.2 := by
    unfold qLe at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1
  have hle := qPairLe_sound h
  rw [show qToReal (1, 1) = 1 by unfold qToReal; norm_num] at hle
  exact ⟨hd, hle⟩

lemma box4Valid_of_bool {b : Box4Q} (h : box4ValidBool b = true) :
    b.denPos ∧
    (0 ≤ qToReal b.upl ∧ qToReal b.uph ≤ 1 ∧ 0 ≤ qToReal b.uml ∧ qToReal b.umh ≤ 1 ∧
     0 ≤ qToReal b.vpl ∧ qToReal b.vph ≤ 1 ∧ 0 ≤ qToReal b.vml ∧ qToReal b.vmh ≤ 1) := by
  unfold box4ValidBool at h; simp only [Bool.and_eq_true] at h
  have h1 := qLe_zero_den_le h.1.1.1.1.1.1.1
  have h2 := qLe_one_den_le  h.1.1.1.1.1.1.2
  have h3 := qLe_zero_den_le h.1.1.1.1.1.2
  have h4 := qLe_one_den_le  h.1.1.1.1.2
  have h5 := qLe_zero_den_le h.1.1.1.2
  have h6 := qLe_one_den_le  h.1.1.2
  have h7 := qLe_zero_den_le h.1.2
  have h8 := qLe_one_den_le  h.2
  exact ⟨⟨h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1, h8.1⟩,
    ⟨h1.2, h2.2, h3.2, h4.2, h5.2, h6.2, h7.2, h8.2⟩⟩

def rect2ValidBool (hCap lCap al ah bl bh : QPair) : Bool :=
  decide (0 < hCap.2) && decide (0 < lCap.2) &&
  qLe (0, 1) al && qLe ah (1, 1) && qLe (0, 1) bl && qLe bh (1, 1)

/-! ## 2. O(1) 2D Shard & Batched 4D Item Dispatch -/

theorem twoPt_of_shard2 {spQ : EllSpecQ} {signKNeg : Bool} {th0B thSbB : B48} {nR0 nSb : Nat}
    {ppfTbl : Array (QPair × B48)} {hCap lCap al ah bl bh : QPair} {tree : Ell2DFastTree}
    (hsp : EllSpecValid (ellSpecQToReal spQ))
    (hsb_sin : Real.sin (Real.pi * (ellSpecQToReal spQ).r / 2) ≤ (ellSpecQToReal spQ).r_sb)
    (hhess : EllGlobalHessPos (ellSpecQToReal spQ))
    (hv : rect2ValidBool hCap lCap al ah bl bh = true)
    (hchk : checkEll2DFastShard spQ signKNeg th0B thSbB nR0 nSb ppfTbl hCap lCap al ah bl bh tree = true)
    {a b h l : ℝ}
    (ha1 : qToReal al ≤ a) (ha2 : a ≤ qToReal ah) (hb1 : qToReal bl ≤ b) (hb2 : b ≤ qToReal bh)
    (hab : a ≤ b) (hsum : a + b ≤ 1) (hh0 : 0 ≤ h) (hhCap : h ≤ qToReal hCap)
    (hl0 : 0 ≤ l) (hlCap : l ≤ qToReal lCap)
    (hap : a + h ∈ Icc (0 : ℝ) 1) (ham : a - h ∈ Icc (0 : ℝ) 1)
    (hbp : b + l ∈ Icc (0 : ℝ) 1) (hbm : b - l ∈ Icc (0 : ℝ) 1) :
    0 ≤ twoPtOp (ellSpecQToReal spQ).r (ellPhiTilde (ellSpecQToReal spQ)) a b h (if signKNeg then -l else l) := by
  unfold rect2ValidBool at hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  have h1 := qLe_zero_den_le hv.1.1.1.2
  have h2 := qLe_one_den_le  hv.1.1.2
  have h3 := qLe_zero_den_le hv.1.2
  have h4 := qLe_one_den_le  hv.2
  exact checkEll2DFastShard_sound hsp hsb_sin hhess hv.1.1.1.1.1 hv.1.1.1.1.2
    h1.1 h2.1 h3.1 h4.1 h1.2 h2.2 h3.2 h4.2 hchk
    ha1 ha2 hb1 hb2 hab hsum hh0 hhCap hl0 hlCap hap ham hbp hbm

theorem twoPt_of_batch4_idx {spQ : EllSpecQ} {signKNeg : Bool} {th0B thSbB : B48} {nR0 nSb : Nat}
    {ppfTbl : Array (QPair × B48)} {items : List (SlabBoundsQ × Box4Q × Ell4DFastTree)}
    (hsp : EllSpecValid (ellSpecQToReal spQ))
    (hsb_sin : Real.sin (Real.pi * (ellSpecQToReal spQ).r / 2) ≤ (ellSpecQToReal spQ).r_sb)
    (hhess : EllGlobalHessPos (ellSpecQToReal spQ))
    (hchk : checkEll4DFastBatch spQ signKNeg th0B thSbB nR0 nSb ppfTbl items = true)
    (idx : Nat) (hidx : idx < items.length)
    {sb : SlabBoundsQ} {b0 : Box4Q}
    (hsb_eq : (items[idx]'hidx).1 = sb) (hb_eq : (items[idx]'hidx).2.1 = b0)
    (hsb_d : slabDenPosBool sb = true) (hb_v : box4ValidBool b0 = true)
    {a b h l : ℝ} (hslab : InSlab sb a b h l) (hbox : InBox4Q b0 (a + h) (a - h) (b + l) (b - l)) :
    0 ≤ twoPtOp (ellSpecQToReal spQ).r (ellPhiTilde (ellSpecQToReal spQ)) a b h (if signKNeg then -l else l) := by
  have hmem : (sb, b0, (items[idx]'hidx).2.2) ∈ items := by
    rw [← hsb_eq, ← hb_eq]
    exact List.getElem_mem hidx
  obtain ⟨hd, h01⟩ := box4Valid_of_bool hb_v
  exact checkEll4DFastBatch_sound hsp hsb_sin hhess hchk hmem (slabDenPos_of_bool hsb_d) hd h01 hslab hbox

/-! ## 3. Zero-Arithmetic 4D Box Binary Partition Combinators -/

lemma box4_split0 {P : ℝ → ℝ → ℝ → ℝ → Prop} {b : Box4Q} (m : QPair)
    (hlo : ∀ a b_ h l, InBox4Q { b with uph := m } (a + h) (a - h) (b_ + l) (b_ - l) → P a b_ h l)
    (hhi : ∀ a b_ h l, InBox4Q { b with upl := m } (a + h) (a - h) (b_ + l) (b_ - l) → P a b_ h l) :
    ∀ a b_ h l, InBox4Q b (a + h) (a - h) (b_ + l) (b_ - l) → P a b_ h l := fun a b_ h l hm =>
  (le_total (a + h) (qToReal m)).elim
    (fun hle => hlo a b_ h l ⟨hm.1, hle, hm.2.2⟩)
    (fun hge => hhi a b_ h l ⟨hge, hm.2.1, hm.2.2⟩)

lemma box4_split1 {P : ℝ → ℝ → ℝ → ℝ → Prop} {b : Box4Q} (m : QPair)
    (hlo : ∀ a b_ h l, InBox4Q { b with umh := m } (a + h) (a - h) (b_ + l) (b_ - l) → P a b_ h l)
    (hhi : ∀ a b_ h l, InBox4Q { b with uml := m } (a + h) (a - h) (b_ + l) (b_ - l) → P a b_ h l) :
    ∀ a b_ h l, InBox4Q b (a + h) (a - h) (b_ + l) (b_ - l) → P a b_ h l := fun a b_ h l hm =>
  (le_total (a - h) (qToReal m)).elim
    (fun hle => hlo a b_ h l ⟨hm.1, hm.2.1, hm.2.2.1, hle, hm.2.2.2.2⟩)
    (fun hge => hhi a b_ h l ⟨hm.1, hm.2.1, hge, hm.2.2.2.1, hm.2.2.2.2⟩)

lemma box4_split2 {P : ℝ → ℝ → ℝ → ℝ → Prop} {b : Box4Q} (m : QPair)
    (hlo : ∀ a b_ h l, InBox4Q { b with vph := m } (a + h) (a - h) (b_ + l) (b_ - l) → P a b_ h l)
    (hhi : ∀ a b_ h l, InBox4Q { b with vpl := m } (a + h) (a - h) (b_ + l) (b_ - l) → P a b_ h l) :
    ∀ a b_ h l, InBox4Q b (a + h) (a - h) (b_ + l) (b_ - l) → P a b_ h l := fun a b_ h l hm =>
  (le_total (b_ + l) (qToReal m)).elim
    (fun hle => hlo a b_ h l ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hle, hm.2.2.2.2.2.2⟩)
    (fun hge => hhi a b_ h l ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hge, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2⟩)

lemma box4_split3 {P : ℝ → ℝ → ℝ → ℝ → Prop} {b : Box4Q} (m : QPair)
    (hlo : ∀ a b_ h l, InBox4Q { b with vmh := m } (a + h) (a - h) (b_ + l) (b_ - l) → P a b_ h l)
    (hhi : ∀ a b_ h l, InBox4Q { b with vml := m } (a + h) (a - h) (b_ + l) (b_ - l) → P a b_ h l) :
    ∀ a b_ h l, InBox4Q b (a + h) (a - h) (b_ + l) (b_ - l) → P a b_ h l := fun a b_ h l hm =>
  (le_total (b_ - l) (qToReal m)).elim
    (fun hle => hlo a b_ h l ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hle⟩)
    (fun hge => hhi a b_ h l ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hge, hm.2.2.2.2.2.2.2⟩)

lemma box4_prop {P : ℝ → ℝ → ℝ → ℝ → Prop} {sb : SlabBoundsQ} {b : Box4Q}
    (hsb : slabDenPosBool sb = true) (hb : box4ValidBool b = true)
    (hnext : ∀ a b_ h l, InSlab sb a b_ h l → InBox4Q (propBox4D sb b) (a + h) (a - h) (b_ + l) (b_ - l) → P a b_ h l) :
    ∀ a b_ h l, InSlab sb a b_ h l → InBox4Q b (a + h) (a - h) (b_ + l) (b_ - l) → P a b_ h l :=
  fun a b_ h l hs hm => hnext a b_ h l hs (propBox4D_sound (slabDenPos_of_bool hsb) (box4Valid_of_bool hb).1 hs hm)

lemma box4_pruned {P : Prop} {sb : SlabBoundsQ} {b : Box4Q}
    (hsb : slabDenPosBool sb = true) (hb : box4ValidBool b = true)
    (hemp : (propBox4D sb b).isEmpty = true)
    {a b_ h l : ℝ} (hs : InSlab sb a b_ h l) (hm : InBox4Q b (a + h) (a - h) (b_ + l) (b_ - l)) : P :=
  False.elim (Box4Q.isEmpty_sound hemp (propBox4D_sound (slabDenPos_of_bool hsb) (box4Valid_of_bool hb).1 hs hm))

/-- Canonical root 4D box `[0, 1]⁴`: automatically satisfied by any `InSlab` point! -/
def unitBox4Q : Box4Q :=
  { upl := (0, 1), uph := (1, 1), uml := (0, 1), umh := (1, 1),
    vpl := (0, 1), vph := (1, 1), vml := (0, 1), vmh := (1, 1) }

lemma inBox4Q_unit_of_inSlab {sb : SlabBoundsQ} {a b h l : ℝ} (hs : InSlab sb a b h l) :
    InBox4Q unitBox4Q (a + h) (a - h) (b + l) (b - l) := by
  have h0 : qToReal (0, 1) = 0 := by unfold qToReal; norm_num
  have h1 : qToReal (1, 1) = 1 := by unfold qToReal; norm_num
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hap, ham, hbp, hbm⟩ := hs
  unfold unitBox4Q InBox4Q; dsimp only
  exact ⟨by rw [h0]; exact hap.1, by rw [h1]; exact hap.2,
    by rw [h0]; exact ham.1, by rw [h1]; exact ham.2,
    by rw [h0]; exact hbp.1, by rw [h1]; exact hbp.2,
    by rw [h0]; exact hbm.1, by rw [h1]; exact hbm.2⟩

/-! ## 4. Strip, Slab & Full-Anchor Canonical Assembly Combinators -/

/-- Cover a strip `[aLo, aHi] × [bLo, bHi]` from:
1. 2D collar (`h ≤ h1 ∧ l ≤ l1`),
2. 4D region G1 (`2*h1 ≤ 2*h ≤ 1, 0 ≤ 2*l ≤ 1`),
3. 4D region G2 (`0 ≤ 2*h ≤ 2*h1, 2*l1 ≤ 2*l ≤ 1`). -/
lemma strip_of_collar_g1_g2 {P : ℝ → ℝ → ℝ → ℝ → Prop}
    {aLo aHi bLo bHi h1 l1 twoH1 twoL1 : QPair}
    (htwoH : qToReal twoH1 = 2 * qToReal h1)
    (htwoL : qToReal twoL1 = 2 * qToReal l1)
    (hCollar : ∀ a b h l,
      qToReal aLo ≤ a → a ≤ qToReal aHi → qToReal bLo ≤ b → b ≤ qToReal bHi →
      a ≤ b → a + b ≤ 1 → 0 ≤ h → h ≤ qToReal h1 → 0 ≤ l → l ≤ qToReal l1 →
      a + h ∈ Icc (0 : ℝ) 1 → a - h ∈ Icc (0 : ℝ) 1 →
      b + l ∈ Icc (0 : ℝ) 1 → b - l ∈ Icc (0 : ℝ) 1 → P a b h l)
    (hG1 : ∀ a b h l,
      InSlab { aLo := aLo, aHi := aHi, bLo := bLo, bHi := bHi,
               twoHMin := twoH1, twoHMax := (1, 1), twoLMin := (0, 1), twoLMax := (1, 1) } a b h l →
      P a b h l)
    (hG2 : ∀ a b h l,
      InSlab { aLo := aLo, aHi := aHi, bLo := bLo, bHi := bHi,
               twoHMin := (0, 1), twoHMax := twoH1, twoLMin := twoL1, twoLMax := (1, 1) } a b h l →
      P a b h l)
    {a b h l : ℝ}
    (ha1 : qToReal aLo ≤ a) (ha2 : a ≤ qToReal aHi) (hb1 : qToReal bLo ≤ b) (hb2 : b ≤ qToReal bHi)
    (hab : a ≤ b) (hsum : a + b ≤ 1) (hh0 : 0 ≤ h) (hl0 : 0 ≤ l)
    (hap : a + h ∈ Icc (0 : ℝ) 1) (ham : a - h ∈ Icc (0 : ℝ) 1)
    (hbp : b + l ∈ Icc (0 : ℝ) 1) (hbm : b - l ∈ Icc (0 : ℝ) 1) : P a b h l := by
  have h0 : qToReal (0, 1) = 0 := by unfold qToReal; norm_num
  have h1_r : qToReal (1, 1) = 1 := by unfold qToReal; norm_num
  have h2h : 2 * h ≤ 1 := by linarith [hap.2, ham.1]
  have h2l : 2 * l ≤ 1 := by linarith [hbp.2, hbm.1]
  rcases le_total h (qToReal h1) with hh | hh
  · rcases le_total l (qToReal l1) with hl | hl
    · exact hCollar a b h l ha1 ha2 hb1 hb2 hab hsum hh0 hh hl0 hl hap ham hbp hbm
    · exact hG2 a b h l ⟨ha1, ha2, hb1, hb2, by linarith [h0, hh0], by linarith [htwoH, hh],
        by linarith [htwoL, hl], by linarith [h1_r, h2l], hh0, hl0, hab, hsum, hap, ham, hbp, hbm⟩
  · exact hG1 a b h l ⟨ha1, ha2, hb1, hb2, by linarith [htwoH, hh], by linarith [h1_r, h2h],
      by linarith [h0, hl0], by linarith [h1_r, h2l], hh0, hl0, hab, hsum, hap, ham, hbp, hbm⟩

/-- Split a `b`-interval `[bLo, bHi]` at `bMid`. -/
lemma rect_split_b {P : ℝ → ℝ → ℝ → ℝ → Prop} {aLo aHi bLo bMid bHi : QPair}
    (h1 : ∀ a b h l, qToReal aLo ≤ a → a ≤ qToReal aHi → qToReal bLo ≤ b → b ≤ qToReal bMid →
      a ≤ b → a + b ≤ 1 → 0 ≤ h → 0 ≤ l →
      a + h ∈ Icc (0 : ℝ) 1 → a - h ∈ Icc (0 : ℝ) 1 →
      b + l ∈ Icc (0 : ℝ) 1 → b - l ∈ Icc (0 : ℝ) 1 → P a b h l)
    (h2 : ∀ a b h l, qToReal aLo ≤ a → a ≤ qToReal aHi → qToReal bMid ≤ b → b ≤ qToReal bHi →
      a ≤ b → a + b ≤ 1 → 0 ≤ h → 0 ≤ l →
      a + h ∈ Icc (0 : ℝ) 1 → a - h ∈ Icc (0 : ℝ) 1 →
      b + l ∈ Icc (0 : ℝ) 1 → b - l ∈ Icc (0 : ℝ) 1 → P a b h l)
    {a b h l : ℝ}
    (ha1 : qToReal aLo ≤ a) (ha2 : a ≤ qToReal aHi) (hb1 : qToReal bLo ≤ b) (hb2 : b ≤ qToReal bHi)
    (hab : a ≤ b) (hsum : a + b ≤ 1) (hh0 : 0 ≤ h) (hl0 : 0 ≤ l)
    (hap : a + h ∈ Icc (0 : ℝ) 1) (ham : a - h ∈ Icc (0 : ℝ) 1)
    (hbp : b + l ∈ Icc (0 : ℝ) 1) (hbm : b - l ∈ Icc (0 : ℝ) 1) : P a b h l :=
  (le_total b (qToReal bMid)).elim
    (fun hle => h1 a b h l ha1 ha2 hb1 hle hab hsum hh0 hl0 hap ham hbp hbm)
    (fun hge => h2 a b h l ha1 ha2 hge hb2 hab hsum hh0 hl0 hap ham hbp hbm)

/-- Split an `a`-slab `[aLo, aHi]` at `aMid` (for arbitrary `b ∈ [0, 1]` under `a ≤ b, a + b ≤ 1`). -/
lemma slab_split_a {P : ℝ → ℝ → ℝ → ℝ → Prop} {aLo aMid aHi : QPair}
    (h1 : ∀ a b h l, qToReal aLo ≤ a → a ≤ qToReal aMid →
      a ≤ b → a + b ≤ 1 → 0 ≤ h → 0 ≤ l →
      a + h ∈ Icc (0 : ℝ) 1 → a - h ∈ Icc (0 : ℝ) 1 →
      b + l ∈ Icc (0 : ℝ) 1 → b - l ∈ Icc (0 : ℝ) 1 → P a b h l)
    (h2 : ∀ a b h l, qToReal aMid ≤ a → a ≤ qToReal aHi →
      a ≤ b → a + b ≤ 1 → 0 ≤ h → 0 ≤ l →
      a + h ∈ Icc (0 : ℝ) 1 → a - h ∈ Icc (0 : ℝ) 1 →
      b + l ∈ Icc (0 : ℝ) 1 → b - l ∈ Icc (0 : ℝ) 1 → P a b h l)
    {a b h l : ℝ}
    (ha1 : qToReal aLo ≤ a) (ha2 : a ≤ qToReal aHi)
    (hab : a ≤ b) (hsum : a + b ≤ 1) (hh0 : 0 ≤ h) (hl0 : 0 ≤ l)
    (hap : a + h ∈ Icc (0 : ℝ) 1) (ham : a - h ∈ Icc (0 : ℝ) 1)
    (hbp : b + l ∈ Icc (0 : ℝ) 1) (hbm : b - l ∈ Icc (0 : ℝ) 1) : P a b h l :=
  (le_total a (qToReal aMid)).elim
    (fun hle => h1 a b h l ha1 hle hab hsum hh0 hl0 hap ham hbp hbm)
    (fun hge => h2 a b h l hge ha2 hab hsum hh0 hl0 hap ham hbp hbm)

/-- Lift a full-`b` (`b ∈ [aLo, 1 - aLo]`) proof on `[aLo, aHi]` to arbitrary `(a, b)` with `a ≤ b, a + b ≤ 1`. -/
lemma slab_of_full_b {P : ℝ → ℝ → ℝ → ℝ → Prop} {aLo aHi bHi : QPair}
    (hbHi : qToReal bHi = 1 - qToReal aLo)
    (hfull : ∀ a b h l, qToReal aLo ≤ a → a ≤ qToReal aHi → qToReal aLo ≤ b → b ≤ qToReal bHi →
      a ≤ b → a + b ≤ 1 → 0 ≤ h → 0 ≤ l →
      a + h ∈ Icc (0 : ℝ) 1 → a - h ∈ Icc (0 : ℝ) 1 →
      b + l ∈ Icc (0 : ℝ) 1 → b - l ∈ Icc (0 : ℝ) 1 → P a b h l)
    {a b h l : ℝ} (ha1 : qToReal aLo ≤ a) (ha2 : a ≤ qToReal aHi)
    (hab : a ≤ b) (hsum : a + b ≤ 1) (hh0 : 0 ≤ h) (hl0 : 0 ≤ l)
    (hap : a + h ∈ Icc (0 : ℝ) 1) (ham : a - h ∈ Icc (0 : ℝ) 1)
    (hbp : b + l ∈ Icc (0 : ℝ) 1) (hbm : b - l ∈ Icc (0 : ℝ) 1) : P a b h l :=
  hfull a b h l ha1 ha2 (le_trans ha1 hab) (by linarith [hbHi, ha1, hsum]) hab hsum hh0 hl0 hap ham hbp hbm

/-- Assemble `TwoPointValid` from `EllGlobalHessPos`, cutoff `aCut ≤ sp.eps / sp.c_ell`,
and separate `signKNeg = true` / `signKNeg = false` covers on `a ∈ [aCut, 1/2]`. -/
theorem twoPointValid_of_sign_covers {spQ : EllSpecQ} {aCut : QPair}
    (hhessAll : EllSpecValid (ellSpecQToReal spQ) ∧
      Real.sin (Real.pi * (ellSpecQToReal spQ).r / 2) ≤ (ellSpecQToReal spQ).r_sb ∧
      EllGlobalHessPos (ellSpecQToReal spQ))
    (haCut : qToReal aCut ≤ (ellSpecQToReal spQ).eps / (ellSpecQToReal spQ).c_ell)
    (hNeg : ∀ a b h l, qToReal aCut ≤ a → a ≤ qToReal (1, 2) →
      a ≤ b → a + b ≤ 1 → 0 ≤ h → 0 ≤ l →
      a + h ∈ Icc (0 : ℝ) 1 → a - h ∈ Icc (0 : ℝ) 1 →
      b + l ∈ Icc (0 : ℝ) 1 → b - l ∈ Icc (0 : ℝ) 1 →
      0 ≤ twoPtOp (ellSpecQToReal spQ).r (ellPhiTilde (ellSpecQToReal spQ)) a b h (-l))
    (hPos : ∀ a b h l, qToReal aCut ≤ a → a ≤ qToReal (1, 2) →
      a ≤ b → a + b ≤ 1 → 0 ≤ h → 0 ≤ l →
      a + h ∈ Icc (0 : ℝ) 1 → a - h ∈ Icc (0 : ℝ) 1 →
      b + l ∈ Icc (0 : ℝ) 1 → b - l ∈ Icc (0 : ℝ) 1 →
      0 ≤ twoPtOp (ellSpecQToReal spQ).r (ellPhiTilde (ellSpecQToReal spQ)) a b h l) :
    TwoPointValid (ellSpecQToReal spQ).r (ellPhiTilde (ellSpecQToReal spQ)) := by
  refine twoPointValid_ellPhiTilde_of_cover hhessAll.1 hhessAll.2.1 ?_
  intro signKNeg a b h l ha_gt hab hsum hh0 hl0 hap ham hbp hbm
  have ha1 : qToReal aCut ≤ a := le_trans haCut ha_gt.le
  have ha2 : a ≤ qToReal (1, 2) := by
    rw [show qToReal (1, 2) = 1 / 2 by unfold qToReal; norm_num]; linarith
  cases signKNeg
  · simpa using hPos a b h l ha1 ha2 hab hsum hh0 hl0 hap ham hbp hbm
  · simpa using hNeg a b h l ha1 ha2 hab hsum hh0 hl0 hap ham hbp hbm

end YuQ9.Ell

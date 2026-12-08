# Review guide: what is proved, where, and how it is checked

This guide is for human readers. It needs no Lean installation: the handwritten sources are in `browse/`, and the
complete sources are the v1.0.0 release assets `symmetric-q-stability-lean-sources-v1.0.0.tar.zst.part00` .. `part21`. Paths are relative to the repository root
(`YuQ9/…`, `YuHalf/…`, `QStab/…`; the same paths under `browse/`).

**Line numbers** refer to the released files. Every released `.lean` file begins with a 4-line license header, so
a released line number is the as-verified line number plus 4; the header and a few comment rewordings are the only
differences from the verified sources ([`SOURCE_COMMENT_NOTES.md`](SOURCE_COMMENT_NOTES.md)).

The paper is A. Javanmard, V. Mirrokni and D. P. Woodruff, *A Proof of the Symmetric q-Stability Conjecture for
Boolean Functions on [1/2, 9]*, [arXiv:2612.11578](https://arxiv.org/abs/2612.11578); numbers such as Theorem 1.3, Corollary 3.6 or Appendix L refer
to it.

Some source comments describe an intermediate development status (for example "remaining" slab hypotheses), and
many docstrings cite the numbering of an earlier standalone q = 9 manuscript. [`SOURCE_COMMENT_NOTES.md`](SOURCE_COMMENT_NOTES.md)
corrects them; the corrections are kept there rather than in the `.lean` files.

## 1. The specifications

Two files fix what is proved. Each imports only Mathlib and contains only definitions, the headline `Prop`s and
sanity examples (more examples are in `YuHalf/SpecSanity.lean` and `YuQ9/SpecSanity.lean`). Every headline theorem
has as its type literally one of these `Prop`s. These are the only files whose *meaning* must be checked by a human.

| file | lines as verified (released, with header) |
|---|---|
| `YuHalf/Spec.lean` (namespace `YuHalf.Spec`) | 208 (212) |
| `YuQ9/Spec.lean` (namespace `YuQ9.Spec`) | 245 (249) |

Their sha256 digests, both as verified (the values of Table 15 of the paper) and as released, are in
`LOCKS/SPEC_GATE_DIGESTS.tsv`, together with those of the gate `YuQ9/Gate.lean`.

The listings below are verbatim with docstrings omitted. They are the same as Listings 1–3 of the paper.

### 1.1 The model (identical in both files)

```lean
noncomputable def expect {N : ℕ} (f : (Fin N → Bool) → ℝ) : ℝ :=
  (∑ x, f x) / 2 ^ N
def IsBalanced {N : ℕ} (f : (Fin N → Bool) → ℝ) : Prop :=
  ∑ x, f x = 0
def IsBoolean {N : ℕ} (f : (Fin N → Bool) → ℝ) : Prop :=
  ∀ x, f x = 1 ∨ f x = -1
def IsBounded {N : ℕ} (f : (Fin N → Bool) → ℝ) : Prop :=
  ∀ x, |f x| ≤ 1
def IsDictator {N : ℕ} (f : (Fin N → Bool) → ℝ) : Prop :=
  ∃ i : Fin N, (∀ x, f x = if x i then 1 else -1) ∨ (∀ x, f x = if x i then -1 else 1)
noncomputable def noiseKernel {N : ℕ} (ρ : ℝ) (x y : Fin N → Bool) : ℝ :=
  ∏ i, if x i = y i then (1 + ρ) / 2 else (1 - ρ) / 2
noncomputable def noiseOp {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) : ℝ :=
  ∑ y, noiseKernel ρ x y * f y
```

- A point of {−1, 1}ᴺ is `x : Fin N → Bool`, with `true` read as +1. Every dimension N ≥ 0 is included.
- `noiseOp ρ f` is the Bonami–Beckner operator T_ρ f: each coordinate of y agrees with that of x with weight
  (1 + ρ)/2 and differs with weight (1 − ρ)/2, independently. For |ρ| ≤ 1 these are probabilities, so T_ρ f takes
  values in [−1, 1] when f does.
- `IsDictator f` means f = xᵢ or f = −xᵢ for some coordinate i. For N = 0 no function is a dictator.

### 1.2 q = 1/2: `YuHalf/Spec.lean`

```lean
noncomputable def D (t : ℝ) : ℝ :=
  Real.sqrt (1 + Real.sqrt (1 - t ^ 2))
noncomputable def deficit {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) : ℝ :=
  expect (fun x => D (noiseOp ρ f x)) - D |ρ|
def YuHalfEndpointOne : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → |ρ| = 1 →
      0 ≤ deficit ρ f ∧ (deficit ρ f = 0 ↔ IsBoolean f)
def YuHalfHighRhoBoolean : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBoolean f → 9 / 10 ≤ |ρ| → |ρ| ≤ 1 → 0 ≤ deficit ρ f
def YuHalfHighRhoBooleanEq : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBoolean f → 9 / 10 ≤ |ρ| → |ρ| < 1 → (deficit ρ f = 0 ↔ IsDictator f)
def YuHalfHighRhoBounded : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → 9 / 10 ≤ |ρ| → |ρ| ≤ 1 → 0 ≤ deficit ρ f
def YuHalfHighRhoBoundedEq : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → 9 / 10 ≤ |ρ| → |ρ| < 1 → (deficit ρ f = 0 ↔ IsDictator f)
def YuHalfFullBoolean : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBoolean f → |ρ| ≤ 1 → 0 ≤ deficit ρ f
def YuHalfFullBooleanEq : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBoolean f → 0 < |ρ| → |ρ| < 1 → (deficit ρ f = 0 ↔ IsDictator f)
def YuHalfFullBounded : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → |ρ| ≤ 1 → 0 ≤ deficit ρ f
def YuHalfFullBoundedEq : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| < 1 → (deficit ρ f = 0 ↔ IsDictator f)
```

For |t| ≤ 1, squaring shows D(t) = √((1 + t)/2) + √((1 − t)/2). With g = (1 + f)/2 this gives
E[D(T_ρ f)] = E[√(T_ρ g) + √(1 − T_ρ g)] and D(|ρ|) = √((1 − ρ)/2) + √((1 + ρ)/2). The hypotheses of every
proposition keep both arguments of `D` in [−1, 1], where the convention `Real.sqrt` (negative) = 0 is never used.
The theorems are `YuHalf.yuHalfEndpointOne`, …, `YuHalf.yuHalfFullBoundedEq` in `YuHalf/Headline.lean`.

### 1.3 q ∈ [1/2, 9]: `YuQ9/Spec.lean`

```lean
noncomputable def Sq (q t : ℝ) : ℝ :=
  ((1 + t) / 2) ^ q + ((1 - t) / 2) ^ q
def F9 (t : ℝ) : ℝ :=
  36 * t ^ 2 + 126 * t ^ 4 + 84 * t ^ 6 + 9 * t ^ 8
noncomputable def h2 (p : ℝ) : ℝ :=
  -(p * Real.log p + (1 - p) * Real.log (1 - p))
def YuBalancedCKBounded : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → |ρ| ≤ 1 →
      h2 ((1 + |ρ|) / 2) ≤ expect (fun x => h2 ((1 + noiseOp ρ f x) / 2))
def YuBalancedCKBoundedEq : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| < 1 →
      (expect (fun x => h2 ((1 + noiseOp ρ f x) / 2)) = h2 ((1 + |ρ|) / 2) ↔ IsDictator f)
def YuQHalfToOneBounded : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ q : ℝ),
    IsBalanced f → IsBounded f → |ρ| ≤ 1 → 1 / 2 ≤ q → q ≤ 1 →
      Sq q |ρ| ≤ expect (fun x => Sq q (noiseOp ρ f x))
def YuQHalfToOneBoundedEq : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ q : ℝ),
    IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| < 1 → 1 / 2 ≤ q → q < 1 →
      (expect (fun x => Sq q (noiseOp ρ f x)) = Sq q |ρ| ↔ IsDictator f)
def YuQOneToTwoBounded : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ q : ℝ),
    IsBalanced f → IsBounded f → |ρ| ≤ 1 → 1 ≤ q → q ≤ 2 →
      expect (fun x => Sq q (noiseOp ρ f x)) ≤ Sq q |ρ|
def YuQOneToTwoBoundedEq : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ q : ℝ),
    IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| < 1 → 1 < q → q ≤ 2 →
      (expect (fun x => Sq q (noiseOp ρ f x)) = Sq q |ρ| ↔ IsDictator f)
def YuQ9AtNineBoolean : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBoolean f → |ρ| ≤ 1 →
      expect (fun x => F9 (noiseOp ρ f x)) ≤ F9 |ρ|
def YuQ9AtNineBounded : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → |ρ| ≤ 1 →
      expect (fun x => F9 (noiseOp ρ f x)) ≤ F9 |ρ|
def YuQ9AtNineBoundedEq : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| < 1 →
      (expect (fun x => F9 (noiseOp ρ f x)) = F9 |ρ| ↔ IsDictator f)
def YuQ9Interval29Boolean : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ q : ℝ),
    IsBalanced f → IsBoolean f → |ρ| ≤ 1 → 2 ≤ q → q ≤ 9 →
      expect (fun x => Sq q (noiseOp ρ f x)) ≤ Sq q |ρ|
def YuQ9Interval19Boolean : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ q : ℝ),
    IsBalanced f → IsBoolean f → |ρ| ≤ 1 → 1 ≤ q → q ≤ 9 →
      expect (fun x => Sq q (noiseOp ρ f x)) ≤ Sq q |ρ|
def YuQ9Interval19Bounded : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ q : ℝ),
    IsBalanced f → IsBounded f → |ρ| ≤ 1 → 1 ≤ q → q ≤ 9 →
      expect (fun x => Sq q (noiseOp ρ f x)) ≤ Sq q |ρ|
def YuQ9Interval19BoundedEq : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ q : ℝ),
    IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| < 1 → 1 < q → q ≤ 9 →
      (expect (fun x => Sq q (noiseOp ρ f x)) = Sq q |ρ| ↔ IsDictator f)
```

- `Sq q t` uses the real power `x ^ (q : ℝ)`. Under the hypotheses its bases (1 ± t)/2 lie in [0, 1].
- `F9 = 256 · Sq 9 − 1` is proved as `YuQ9.SpecSanity.two_five_six_mul_Sq_nine_sub_one`
  (`YuQ9/SpecSanity.lean:119`), so `YuQ9AtNine*` is the q = 9 case of the symmetric 9-stability inequality.
- At q = 1, `Sq 1 t = 1`, so `YuQHalfToOneBounded` and `YuQOneToTwoBounded` hold trivially there; the q → 1 content is
  the entropy inequality `YuBalancedCKBounded`.
- The theorems are `YuQ9.yuBalancedCKBounded`, …, `YuQ9.yuQOneToTwoBoundedEq` in `YuQ9/HeadlineH0.lean` and
  `YuQ9.yuQ9AtNineBoolean`, …, `YuQ9.yuQ9Interval19BoundedEq` in `YuQ9/Headline.lean`. §3.6 explains how the latter
  seven are checked.

### 1.4 Mathlib definitions the specifications rely on

Quoted from Mathlib at the pinned revision `0df444a3…` (file:line; Mathlib files are not modified):

| name | definition | file |
|---|---|---|
| `Real.log` | `noncomputable def log (x : ℝ) : ℝ := if hx : x = 0 then 0 else expOrderIso.symm ⟨\|x\|, abs_pos.2 hx⟩`, the natural logarithm of \|x\|, with `log 0 = 0` | `Mathlib/Analysis/SpecialFunctions/Log/Basic.lean:44` |
| `Real.sqrt` | `@[irreducible] noncomputable def sqrt (x : ℝ) : ℝ := NNReal.sqrt (Real.toNNReal x)`; 0 for negative inputs | `Mathlib/Analysis/Real/Sqrt.lean:112` |
| `x ^ y` for `x y : ℝ` | `noncomputable def rpow (x y : ℝ) := ((x : ℂ) ^ (y : ℂ)).re` with `instance : Pow ℝ ℝ := ⟨rpow⟩`. For x > 0 it equals exp(y log x); 0 ^ 0 = 1 and 0 ^ y = 0 for y ≠ 0 | `Mathlib/Analysis/SpecialFunctions/Pow/Real.lean:35, 38` |
| `t ^ 2`, `2 ^ N` | powers with natural-number exponents (monoid power) | Mathlib core algebra |
| `\|a\|` | `abs a = a ⊔ -a` (the additive form of `mabs a := a ⊔ a⁻¹`) | `Mathlib/Algebra/Order/Group/Unbundled/Abs.lean:39` |
| `∑ x, …`, `∏ i, …` | `Finset.sum` / `Finset.prod` over `Finset.univ` of a `Fintype` (here `Fin N → Bool` and `Fin N`) | `Mathlib/Algebra/BigOperators/…` |

The conventions that matter:

- `h2 0 = h2 1 = 0` because `log 0 = 0`; `h2` is the binary entropy in nats.
- In `Sq`, the bases are in [0, 1] and q ≥ 1/2 > 0, so `rpow` agrees with the usual power, including 0^q = 0.
- `expect` is the uniform average 2⁻ᴺ ∑ₓ f(x).

## 2. Dictionary to the paper

### 2.1 Notation

| Lean | paper |
|---|---|
| `f : (Fin N → Bool) → ℝ`, `IsBoolean` / `IsBounded`, `IsBalanced` | f = 2g − 1 with g : {−1, 1}ⁿ → {0, 1} / [0, 1] and E[g] = 1/2 |
| `noiseOp ρ f` | T_ρ f, with T_ρ g = (1 + T_ρ f)/2 |
| `IsDictator f` | g is a dictator or an anti-dictator (g(x) = 𝟙{xᵢ = ±1}) |
| `Sq q t` | D_q(t); E[`Sq q (T_ρ f)`] = S^(ρ)_{q,sym}(g) and `Sq q \|ρ\|` = d^q + (1 − d)^q with d = (1 − \|ρ\|)/2 |
| `F9` | F₉ = 256·S₉ − 1, eq. (18) |
| `h2` (nats) | (ln 2)·h₂ with h₂ in bits; `h2 ((1 + \|ρ\|)/2)` = (ln 2)·h₂(d) |
| `D`, `deficit` | D(t) = √((1 + t)/2) + √((1 − t)/2) for \|t\| ≤ 1; Δ_ρ(f) |
| `QStab.Spec.R_old` = √(1 − ((11139/10000)² − 1)²) ≈ 0.9705814 | the paper's R_* = √(1 − (r_*² − 1)²), r_* = 11139/10000, eq. (43). (`QStab.Spec.R_star` is a different, larger radius; see [`SOURCE_COMMENT_NOTES.md`](SOURCE_COMMENT_NOTES.md) §6) |

### 2.2 Propositions and the paper's theorems

| Lean propositions | paper |
|---|---|
| `YuHalfFullBoolean`, `YuHalfFullBooleanEq` | Theorem 1.1, for all N ≥ 0 and ρ ∈ [−1, 1] (the paper states n ≥ 1, ρ ∈ [0, 1]) |
| `YuHalfFullBounded`, `YuHalfFullBoundedEq`, `YuHalfEndpointOne` | Theorem 1.2(1)–(2); clause (3) at ρ = 0 is immediate since T₀f ≡ 0 |
| `YuHalfHighRho*` (4) | the high-correlation regime 9/10 ≤ \|ρ\| ≤ 1 of Theorem 4.17 |
| `YuQ9AtNineBoolean`, `YuQ9AtNineBounded`, `YuQ9AtNineBoundedEq` | Theorem 1.3: the inequality and clause (1) |
| `YuQHalfToOneBounded(Eq)`, `YuBalancedCKBounded(Eq)`, `YuQ9Interval19Bounded(Eq)` | Corollary 3.6(1)–(3) with its interior equality characterization, for all N ≥ 0 (the corollary assumes n ≥ 1) |
| `YuQOneToTwoBounded(Eq)`, `YuQ9Interval29Boolean`, `YuQ9Interval19Boolean` | the sub-ranges q ∈ [1, 2], [2, 9] and [1, 9], recorded explicitly |

### 2.3 The mechanization boundary

From Appendix L.2 of the paper and the traceability audit:

- **Not in the specification.** Theorem 1.3(2)–(3) (the boundary correlations |ρ| = 1 and ρ = 0 at q = 9; elementary,
  Lemma 4.24(1)). The restatements of Corollary 3.6(2) in bits and as a mutual information I(g(X); Y) or I(B; Y); the
  specification uses the equivalent expectation form in nats. The general [a, b] interpolation property: Lean proves
  only the instances it needs, a = 1/2 and b ∈ {2, 9} (`YuQ9/Reduction/Descartes.lean:1170`). The converse of
  Lemma 4.24(4) (only the direction "equality ⇒ coordinate reflection" is proved, `YuQ9/Reduction/SortHull.lean:354`).
- **Pen-and-paper on the q = 1/2 side.** Lemma 3.8, Proposition A.1 and Theorem 3.10 (Appendix L.1).
- **Cited, not formalized.** The general Courtade–Kumar and Li–Médard theorems (Theorems 3.3, 3.4) and the q = 10
  counterexample.
- **Argued on paper, mechanized in Lean by a different route.**
  - Corollary 3.6 on q ∈ [1/2, 2] (including the balanced Courtade–Kumar inequality at q = 1) follows in Lean from
    Theorem 1.2 and the Parseval identity (26) by the Descartes-rule argument with (a, b) = (1/2, 2); only
    q ∈ (1, 9] uses Theorem 1.3 (§3.2).
  - The conclusion of Remark 3.7 is obtained by the same route rather than by Jensen's inequality.
  - The balanced Courtade–Kumar input of Proposition 4.29 on [99/100, 1): `YuQ9/Exterior/Claim5b.lean` uses
    `YuQ9.yuBalancedCKBounded` from `YuQ9.HeadlineH0` (inside `ck_master_lt`, `YuQ9/Exterior/Claim5b.lean:584`).
    `HeadlineH0` imports no exterior or interior module, so the use is non-circular.
  - Several results the paper cites are proved from first principles: the Eaton–Pinelis tail bounds
    (`YuQ9/Tails/EP3.lean`), the Sheppard-type Gaussian formula behind Lemma 4.39 (`YuQ9/Ell/Borell2D.lean`), and
    forward and reverse hypercontractivity (`YuQ9/HC/`).

## 3. Proof architecture

### 3.1 q = 1/2: `QStab` and `YuHalf`

- `QStab` proves the dictator inequality and its equality cases for balanced bounded f and |ρ| ≤ R_old ≈ 0.97058 (the
  paper's R_*): `QStab.halfOrderOld_both` (`QStab/Stage2/Assembly.lean:54`). Its Boolean core splits into the three
  regimes of Sections 4.2–4.4: |ρ| ≤ 1/4 (`QStab.boolean_quarter_ineq`, `QStab/Stage1/Assembly.lean:127`),
  1/4 ≤ |ρ| ≤ 27/50 (`QStab.Cont.flow_ineq`, `QStab/Stage2/Cont/Theorem.lean:96`) and 27/50 ≤ |ρ| ≤ R_old
  (`QStab.Sec9.boolean_section9_ineq`, `QStab/Stage2/Theorem91.lean:205`). The lift to bounded functions is
  `QStab.spec_of_boolean` (`QStab/Stage1/Assembly.lean:145`).
- `YuHalf` proves the high-correlation regime 9/10 ≤ ρ < 1 of Section 4.5 (`YuHalf.Induction.highRho_boolean_pos`,
  `YuHalf/Induction/Main.lean:160`) and combines it with `QStab` using 9/10 < R_old (`YuHalf.Bridge.nine_tenths_lt_R_old`,
  `YuHalf/Bridge/Endpoint.lean:120`), as in Section 4.6.
- Table 10 of the paper maps every section and theorem of the q = 1/2 proof to its modules.

### 3.2 Stage H0: q ∈ [1/2, 2] by the Descartes route (`YuQ9/HeadlineH0.lean`)

For a balanced Boolean non-dictator f and 0 < ρ < 1, let F(q) = E[Sq q (T_ρ f)] − Sq q ρ.

1. F(1/2) > 0, from `YuHalf` (bridged in `YuQ9/Bridge/Defs.lean`, which imports `YuHalf.Headline`).
2. F(2) < 0, from the Parseval identity (26) (`YuQ9/Reduction/Descartes.lean`).
3. The exponential Descartes rule of signs with multiplicities (`exp_descartes`, `YuQ9/Reduction/Descartes.lean:601`;
   `descartes_master_non_dictator`, `YuQ9/Reduction/Descartes.lean:1170`) then fixes the sign of F on [1/2, 1) and
   (1, 2], and of the entropy gap at q = 1: `delta_pos_Ico_half_one` (`YuQ9/Reduction/Descartes.lean:1382`),
   `ck_strict_boolean` (`YuQ9/Reduction/Descartes.lean:1391`), `delta_neg_Ioc_one_two`
   (`YuQ9/Reduction/Descartes.lean:1398`).
4. Convex-hull extremality lifts the strict Boolean inequalities to bounded f with the equality characterization:
   `even_strictConcave_bounded_and_eq` (`YuQ9/Reduction/SortHull.lean:230`) and `even_strictConvex_bounded_and_eq`
   (`YuQ9/Reduction/SortHull.lean:296`).

### 3.3 Stages H1 and H2: reduction to one monotone proposition

`YuQ9/Reduction/SortHull.lean:378` defines

```lean
def MonotoneQ9Strict : Prop :=
  ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g → 0 < ρ → ρ < 1 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ
```

and `YuQ9/Reduction/SortHull.lean:458` proves
`stageH1H2_of_monotoneQ9Strict : MonotoneQ9Strict → (the 7 Stage H1/H2 propositions)`. The reductions are those of
Lemma 4.24: reflection ρ ↦ −ρ (`noiseOp_neg_rho`, `YuQ9/Bridge/Defs.lean:144`), hull lifting (`hull_convex_ineq`,
`YuQ9/Reduction/SortHull.lean:199`), and coordinate compression to monotone functions (`compression_F9`,
`YuQ9/Reduction/SortHull.lean:354`; `boolean_F9_strict_of_monotone`, `YuQ9/Reduction/SortHull.lean:384`). The range
q ∈ (1, 9] then follows from F(9) < 0 by the same Descartes argument (`delta_neg_Ioc_one_nine_of_nine_neg`,
`YuQ9/Reduction/Descartes.lean:1408`).

`MonotoneQ9Strict` is split into an exterior and an interior part:
`YuQ9.Exterior.monotoneQ9Strict_of_interior_uncond : InteriorBoxStrict → MonotoneQ9Strict`
(`YuQ9/Exterior/Uncond.lean:54`), where `InteriorBoxStrict` (`YuQ9/Exterior/Assembly.lean:63`) is the strict
inequality on the interior box D = [3/20, 15/16] × [0, 15/16] × [0, 29/32] ∋ (ρ, β, v) with W₁ = β² + v ∈ [2/5, 29/32]
(Section 4.7, Table 1).

### 3.4 The exterior: Claims 1–5 (Propositions 4.25–4.29)

| claim | paper | main Lean theorem(s) | certificate data |
|---|---|---|---|
| 1: structural cap and low-β envelope | Prop. 4.25 | `claim1_structural_cap` (`YuQ9/Exterior/Claim1.lean:481`), `claim1_table2_envelope` (`YuQ9/Exterior/Claim1.lean:467`); `claim1_structural_cap_uncond` (`YuQ9/Exterior/BaseBridge.lean:53`) | the 10-piece envelope, `YuQ9/Exterior/Claim1Eval.lean` |
| 2: ρ ∈ (0, 3/20] | Prop. 4.26 | `claim2_small_rho_strict` (`YuQ9/Exterior/Claim2.lean:794`) | `checkTotalLt36` (`YuQ9/Exterior/Claim2Eval.lean:282`) |
| 3: near-dictators, δ_dict ≤ 1/32 | Prop. 4.27 | `claim3_near_dictator_strict` (`YuQ9/Exterior/Claim3.lean:709`) | the 16 boxes `ndBoxes` (`YuQ9/Exterior/Claim3Eval.lean:430`) |
| 4: W₁ ≤ 2/5 on [3/20, 99/100] | Prop. 4.28 | `claim4_low_w1_strict` (`YuQ9/Exterior/Assembly.lean:42`); `claim4_low_scalar_strict` (`YuQ9/Exterior/Claim4Scalar.lean:1381`), `claim4_high_scalar_strict` (`YuQ9/Exterior/Claim4Scalar.lean:1392`); `claim4_mid_strict` (`YuQ9/Exterior/Claim4Mid.lean:64`) | `YuQ9/Exterior/MidPoly3D/`, `YuQ9/Exterior/MidFourier.lean`, `YuQ9/Exterior/Claim4Scalar*.lean` |
| 5: ρ ∈ [15/16, 1] (Lean: 5a and 5b) | Prop. 4.29 | `claim5a_high_rho_strict` (`YuQ9/Exterior/Claim5a.lean:145`); `ck_master_lt` (`YuQ9/Exterior/Claim5b.lean:584`), `claim5b_high_rho_tail_of_W1_le` (`YuQ9/Exterior/Claim5b.lean:1021`) | `YuQ9/Exterior/HighRhoPoly3D/`, `YuQ9/Exterior/HighRhoFourierCut*`, `YuQ9/Exterior/HighRhoFourierExcl*`, `YuQ9/Exterior/Claim5bEval.lean` |

The finite Fourier hypotheses of the intermediate exterior theorems (`MidFourierHyp`, `HighRhoFourierCutHyp`,
`HighRhoFourierExclHyp`) are discharged in `YuQ9/Exterior/Uncond.lean`. The analytic engines behind the claims and
the interior are in `YuQ9/Base97/` (Proposition 4.30, Lemma 4.31), `YuQ9/Fourier/` (Theorems 4.32, 4.34,
Proposition 4.33), `YuQ9/Tails/` and `YuQ9/HC/` (Theorem 4.35, Proposition 4.36 and the tail and
hypercontractivity rows), and `YuQ9/Ell/` (Proposition 4.37, Lemmas 4.38–4.40).

### 3.5 The interior: 37 slabs

`YuQ9/Interior/SlabSoundCore.lean:29` defines `SlabStrict a b`: the strict q = 9 inequality for balanced monotone
Boolean g whose parameters lie in the interior box, for ρ ∈ [a, b]. `slabStrict_trans`
(`YuQ9/Interior/SlabSoundCore.lean:195`) glues adjacent slabs. `YuQ9.Interior.interiorBoxStrict_of_remaining_slabs`
(`YuQ9/Interior/Assembly.lean:121`) glues all 37 slabs of [3/20, 15/16] into `InteriorBoxStrict`:

- the 8 outer slabs 00–02 ([3/20, 2/5]) and 32–36 ([389/500, 15/16]) are proved closed in
  `YuQ9/Interior/Assembly.lean` and the modules it imports;
- the 29 middle slabs 03–31 ([2/5, 389/500]) enter as hypotheses `h03 … h31`. Each is proved separately as the
  closed theorem `YuQ9.Interior.slabNN_strict_uncond` in `YuQ9/Interior/SlabNNUncond.lean`.

The slab trees coincide with the exact rational cover `q9_cover.json.gz` (sha256 `c9e46280…2939`, Table 15 of the
paper): 13,772 roots, 263,006 splits and 276,778 leaves (230,443 standard, 25,717 low-β, 20,618 excluded).

### 3.6 The compositional assembly

`YuQ9/GateCheckBackbone.lean:35`:

```lean
theorem all13Headlines_of_remaining_slabs
    (h03 : SlabStrict (2 / 5) (93 / 200))
    (h04 : SlabStrict (93 / 200) (99 / 200))
    ...
    (h31 : SlabStrict (189 / 250) (389 / 500)) :
    YuBalancedCKBounded ∧ YuBalancedCKBoundedEq ∧
    YuQHalfToOneBounded ∧ YuQHalfToOneBoundedEq ∧
    YuQOneToTwoBounded ∧ YuQOneToTwoBoundedEq ∧
    YuQ9AtNineBoolean ∧ YuQ9AtNineBounded ∧ YuQ9AtNineBoundedEq ∧
    YuQ9Interval29Boolean ∧ YuQ9Interval19Boolean ∧
    YuQ9Interval19Bounded ∧ YuQ9Interval19BoundedEq
```

(29 hypotheses with consecutive endpoints 2/5, 93/200, 99/200, 257/500, 53/100, 271/500, 137/250, 139/250,
141/250, 143/250, 29/50, 147/250, 149/250, 151/250, 153/250, 31/50, 629/1000, 637/1000, 129/200, 653/1000,
661/1000, 669/1000, 169/250, 687/1000, 349/500, 71/100, 723/1000, 369/500, 189/250, 389/500.)

- The theorem and the backbone (Stage H0, the exterior, the outer slabs, the sort-hull reduction) are checked by the
  backbone gate run, and each `YuQ9.Interior.slabNN_strict_uncond : SlabStrict aₙₙ bₙₙ` by a slab gate run
  ([`HOW_TO_VERIFY.md`](HOW_TO_VERIFY.md)).
- The 13 propositions follow by applying the theorem to the 29 slab theorems. `BUILD/check_assembly.py` checks, by
  parsing the sources, that the hypotheses are `h03 … h31` in order, that each hypothesis and the statement of the
  corresponding `slabNN_strict_uncond` are the same text, that the intervals chain from 2/5 to 389/500, and that
  `SlabStrict` names the same constant `YuQ9.Interior.SlabStrict` in both places. With `--lean-check` it also compiles
  `final/CheckAssembly.lean` against a built backbone and compares the elaborated hypothesis types with these
  statements and with the type lines of the archived gate records (recorded for 26 of the 29 slabs).
- This final application has not been elaborated as a single Lean term, because loading the entire import closure
  into one process needs more than 220 GiB of memory. `YuQ9/Interior/AssemblyUncond.lean` (`monotoneQ9Strict_uncond`,
  `YuQ9/Interior/AssemblyUncond.lean:130`), `YuQ9/Headline.lean` and `YuQ9/GateCheckFull.lean` contain it for
  machines with enough memory.

## 4. Certificate families

Almost all of the source is generated certificate data. Every family follows one pattern:

1. a computable checker, a `def … : Bool`, written once in a handwritten module;
2. a soundness theorem proved in Lean: *checker accepts* ⇒ *mathematical statement*;
3. generated data modules with concrete numbers (exact rationals, dyadic or fixed-point balls, trees of boxes) that
   prove acceptance by kernel evaluation (`decide +kernel` or `rfl`);
4. bridge modules that apply the soundness theorem and assemble the per-leaf statements.

The checker and soundness names below are from the traceability audit and were re-checked against the sources.
Counts are from Appendix L.2 of the paper and the final verification record.

| family | size | checker / soundness | used in |
|---|---|---|---|
| Standard interior leaves: exact Kronecker Bernstein / Putinar–SOS split trees with an affine tail (`YuQ9/Interior/SlabNNPoly3D/`) | 230,443 leaves | `poly3D_cert_sound` (`YuQ9/Cert/Poly3DSound.lean:1207`); the leaf rows are bridged by `checkCertLeaf_sound` (`YuQ9/Cert/LeafPolyBridge.lean:1927`) and `checkExtLeaf_sound` (`YuQ9/Cert/LeafPolyBridge.lean:2308`) | `YuQ9/Interior/SlabNNBridge.lean` |
| Low-β (smooth) interior leaves: Taylor–Lagrange panels in 96-bit ball arithmetic (`YuQ9/Interior/SlabNNLowBeta/`) | 25,717 leaves in 12,854 shards | `slabStrict_of_int_slabs` (`YuQ9/Interior/SmoothBridgeSound.lean:1504`); ball arithmetic `YuHalf/Cert/Ball96*.lean`, `YuQ9/Cert/Ball96Ext*.lean` | `YuQ9/Interior/SlabNNSmoothBridge.lean` |
| Fourier cuts and `fourier_w1d` exclusions | 120,165 modules | the soundness modules `YuQ9/Cert/FourierSound*.lean` for the evaluators `YuQ9/Cert/FourierEval*.lean` (Theorem 4.32, Proposition 4.33, Theorem 4.34) | `YuQ9/Interior/Fourier/`, `YuQ9/Interior/SlabNNFourierExcl.lean` |
| Non-Fourier exclusions | part of the 20,618 excluded leaves | `YuQ9/Cert/Base97SoundExcl.lean:329–476` | the slab bridges |
| Elliptic-cone anchors: global Hessian (all 50 anchors of Table 9) | 50 | `ellGlobalHessPos_of_check` (`YuQ9/Ell/EllHessSound.lean:758`); tail lemma `ellGlobalHessPos_of_quarter` (`YuQ9/Ell/Hessian.lean:552`) | `YuQ9/Ell/Hess/` |
| Elliptic-cone anchors: four-dimensional two-point trees in 48-bit ball arithmetic (Anchors #1–#48) | 393,580 shards | `twoPointValid_ellPhiTilde_of_cover` (`YuQ9/Ell/EllTwoPtSound.lean:2076`); `YuQ9/Ell/Ball48.lean`, soundness by embedding into the 96-bit balls (`YuQ9/Ell/Ball48Sound.lean`); per anchor, for example `EllR0465_twoPointValid` (`YuQ9/Ell/TwoPtFast/R0465/EllR0465TwoPt.lean:40`) | slabs 03–31 via `YuQ9/Interior/EllAnchorBridge.lean`, `YuQ9/Ell/EllTwoPtBridgeSpec.lean` |
| End-anchor SOS subsolutions (15 rungs, 6 used) | 30 shards | `endAnchor_twoPointValid` (`YuQ9/Ell/InteriorAnchorsEnds.lean:193`), `envelopePhi` (`YuQ9/Ell/SOSChannelSound.lean:168`); one-dimensional summaries `U1DSummaryValid` (`YuQ9/Interior/LorenzAdapterSound.lean:102`) | slabs 02, 32, 33 |
| Exterior certificates | see §3.4 | `YuQ9/Exterior/Claim*Eval.lean`, `YuQ9/Exterior/MidPoly3D/`, `YuQ9/Exterior/HighRhoPoly3D/`, `YuQ9/Exterior/*Fourier*` | Claims 1–5 |
| Stein minorants | 5 quartics | `minorant_le_steinI3` (`YuQ9/Base97/SteinCertSound.lean:1084`), against the degree-181 minorant `poly181_le_steinI3` (`YuQ9/Base97/SteinCertSound.lean:593`) | Lemma 4.31 |

[`MANUSCRIPT_DEVIATIONS.md`](MANUSCRIPT_DEVIATIONS.md) lists where these certificates differ from the paper's archived
computations.

## 5. Traceability

Table 12 of the paper maps the q = 9 components to modules. With line numbers:

| paper | Lean |
|---|---|
| Lemma 4.24 (reductions) | `hull_convex_ineq` (`YuQ9/Reduction/SortHull.lean:199`), `compression_F9` (`YuQ9/Reduction/SortHull.lean:354`), `boolean_F9_strict_of_monotone` (`YuQ9/Reduction/SortHull.lean:384`), `noiseOp_neg_rho` (`YuQ9/Bridge/Defs.lean:144`) |
| Propositions 4.25–4.29 (Claims 1–5) | §3.4 |
| Proposition 4.30 (Base97 rows) | `SectionLaw` (`YuQ9/Base97/Equalities.lean:1071`), `eq_h0` (`YuQ9/Base97/Equalities.lean:1349`), `partial_noise_jensen` (`YuQ9/Base97/Equalities.lean:1291`), `YuQ9/Base97/CoreRows.lean`, `source_moment_enclosures` (`YuQ9/Base97/Rows.lean:641`), `anchor_expectation_bernstein10` (`YuQ9/Base97/BernsteinUr.lean:887`) |
| Lemma 4.31 (refined Peano–Stein–Fejér) | `khintchine_stein_master` (`YuQ9/Base97/Stein.lean:708`), `minorant_le_steinI3` (`YuQ9/Base97/SteinCertSound.lean:1084`) |
| Theorem 4.32 (Fourier–Khintchine) | `fourier_khintchine_bound` (`YuQ9/Fourier/Khintchine.lean:246`) |
| Proposition 4.33 (cosine lattice) | `cos2pi_box_exclude` (`YuQ9/Fourier/Cos2Pi.lean:667`) |
| Theorem 4.34 (S₄-Lagrange) | `s4_lagrange_Fcap_bound` (`YuQ9/Fourier/S4Lagrange.lean:858`) |
| Theorem 4.35 (even-degree spectral cap) | `weven_cap` (`YuQ9/Tails/Weven.lean:482`) |
| Proposition 4.36 (low-β chaos cuts) | `exp_y_upper` (`YuQ9/Tails/LowBeta.lean:50`), `erf_lin_bound` (`YuQ9/Tails/LowBeta.lean:646`) |
| hypercontractivity and tail rows | `sqrt_reverse_hc_indicator` (`YuQ9/HC/Reverse.lean:241`), `forward_hc_indicator` (`YuQ9/HC/Forward.lean:1856`), `ep3_abs` (`YuQ9/Tails/EP3.lean:612`) |
| Proposition 4.37 (two-point tensorization) | `TwoPointValid` (`YuQ9/Ell/Defs.lean:76`), `two_point_tensor_corr` (`YuQ9/Ell/Tensor.lean:112`), `lorenz_one_func` (`YuQ9/Ell/Tensor.lean:264`) |
| Lemma 4.38 (Hessian) | `ellTail_hess_pos` (`YuQ9/Ell/Hessian.lean:524`), `ellGlobalHessPos_of_quarter` (`YuQ9/Ell/Hessian.lean:552`), `ellGlobalHessPos_of_check` (`YuQ9/Ell/EllHessSound.lean:758`) |
| Lemma 4.39 (Sheppard–Borell) | `sheppard_borell_two_point` (`YuQ9/Ell/Borell2D.lean:720`), `sheppard_formula` (`YuQ9/Ell/Borell2DAux.lean:649`) |
| Lemma 4.40 (corner planes) | `corner_plane_ll` (`YuQ9/Ell/LorenzSolver.lean:285`), `corner_plane_ur` (`YuQ9/Ell/LorenzSolver.lean:305`) |
| Section 4.11 (37-slab partition, proof of Theorem 1.3) | §3.5–3.6 |

## 6. Red flags searched

- **Elaborated gate** (`YuQ9/Gate.lean`: 541 lines as verified, 545 released; digests in
  `LOCKS/SPEC_GATE_DIGESTS.tsv`). It works on the elaborated environment, not on source text. For given roots it
  traverses the kernel dependency cone (types, values, constructors, recursors; a superset of what `#print axioms`
  traverses) and fails the build if the cone contains:

  | kind | condition |
  |---|---|
  | `sorry` | `sorryAx` |
  | `native` | `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler`, `Lean.reduceBool` or `Lean.reduceNat` (`native_decide`, `bv_decide`, …) |
  | `axiom` | any axiom other than `propext`, `Quot.sound`, `Classical.choice` |
  | `missing` | a constant that is not in the kernel environment |
  | `implemented_by`, `extern`, `unsafe` | a project constant (any constant of `QStab`, `YuHalf` or `YuQ9`) with that attribute or flag |

  It also lists, as warnings, project constants that are `partial def` or other `opaque`. `#yuq9_gate_modules YuQ9
  YuHalf QStab` applies the same check to every constant of every imported project module. All 30 uniform clean-rebuild
  runs reported `errors=0 warnings=0`, `crosscheck PASS`, and the axiom set `[Classical.choice, Quot.sound, propext]`,
  both for the declaration cones and in module scope ([`HOW_TO_VERIFY.md`](HOW_TO_VERIFY.md) and
  [`final/VERIFICATION_RECORD.md`](final/VERIFICATION_RECORD.md) list the counts). This is the authoritative check.
- **Static source scan** (`scripts/gate.sh` with `scripts/scan_forbidden.py`; `scripts/gate_yuhalf.sh` does the same
  for `YuHalf` and `QStab`). It strips comments and string literals from every source file and searches for
  forbidden tokens, among them `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`,
  `opaque`, `partial def`, `macro`, `syntax`, `elab`, `run_cmd`, `initialize`, `IO.` and `Lean.Elab` (the gate file
  itself is exempted by its sha256 `46c3e9e1…3360`). It also checks the toolchain and Mathlib pins and that
  `YuQ9/Spec.lean` imports only Mathlib. Result on the complete published v1.0.0 source tree:
  `SCAN SUMMARY: files=656221 violations=0 allowlisted_restricted=0`.
- **`QStab` and `YuHalf`.** All 833 released files (`254` in `QStab`, `579` in `YuHalf`) passed the full-tree scan
  above with 0 violations, and the paper (Appendix L.1) also reports replay checks with `leanchecker --fresh` and
  `comparator`. Their constants lie in the module scope of the `YuQ9` gate runs.
- **Comments.** The static scan ignores comments and string literals, and the words `sorry` and `native_decide` do
  occur in comments (for example "ZERO `sorry`" in docstrings). In `QStab` and `YuHalf` they occur only in comments
  and in the gate file `YuHalf/Gate.lean`.

## 7. The trust base and the three axioms

- **Trusted.** The Lean `v4.33.1` kernel; Mathlib `0df444a3…` and its dependencies at the revisions pinned in
  `LOCKS/` (see [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md)); the two specification files of §1 and the
  Mathlib definitions of §1.4.
- **Checked outside the kernel.** For the compositional route, the agreement of the 29 slab statements with the 29
  hypotheses (§3.6, verified by `BUILD/check_assembly.py --lean-check`: `29/29`, `ASSEMBLY_CHECK: OK`). Because the
  clean rebuild compiled and gated all 656,221 released files directly, no trust in the pre-release comment scrub is
  needed to check the published proof (see [`SOURCE_COMMENT_NOTES.md`](SOURCE_COMMENT_NOTES.md)).
- **Not trusted.** All other modules of `QStab`, `YuHalf` and `YuQ9`: they are compiled from source and checked by
  the kernel and the gate.

`#print axioms` gives `[propext, Classical.choice, Quot.sound]` for every gated theorem. These are Lean's standard
axioms: propositional extensionality, the axiom of choice (the basis of classical logic in Lean and Mathlib), and
soundness of quotient types. Every Mathlib theorem about real numbers depends on the same three. There is no custom
axiom, no `sorryAx`, and no `Lean.ofReduceBool` or `Lean.trustCompiler`.

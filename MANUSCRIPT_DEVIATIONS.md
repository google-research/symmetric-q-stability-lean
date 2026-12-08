# Where the Lean proof certifies a step differently from the paper

The paper: A. Javanmard, V. Mirrokni and D. P. Woodruff, *A Proof of the Symmetric q-Stability Conjecture for
Boolean Functions on [1/2, 9]*, [arXiv:2612.11578](https://arxiv.org/abs/2612.11578). Numbers (Theorem 1.3, Corollary 3.6, Propositions 4.25–4.29,
Appendix L, Tables 9 and 15) refer to it.

The paper's computer-assisted steps for q = 9 rest on computations archived with the manuscript: the exact rational
cover `q9_cover.json.gz` with its dual multipliers, the exterior covers and certificates, the 50 anchor files, and
the independent verifier bundle `q9_audit_bundle` (Python with `flint.arb` and a C/GMP accelerator; Appendix L.3).
The Lean proof re-proves every such step inside Lean's kernel with its own certificates. The entries below are
the steps where it uses a different certificate (another subdivision, arithmetic or constant) or a different
argument. **In every case the Lean statement proved is exactly the proposition that the assembly consumes** (the
slab propositions `SlabStrict` and the exterior claims), so these deviations change only how a step is certified,
not what is proved (Appendix L.2).

The entries summarize section 3 of a Lean-versus-paper traceability audit, which re-checked every cited
`file:line` against the sources; the cited files and lines were checked again for this release. Paths are relative
to `YuQ9/`, and line numbers refer to the released files, which begin with a 4-line license header (as-verified
line + 4). No deviation is known for the q = 1/2 libraries `QStab` and `YuHalf`.

## 1. What is identical

- **Interior cover.** The 37 slab trees coincide with `q9_cover.json.gz` (sha256 `c9e46280…2939`, Table 15): the
  multisets of (axis, rational split) and the leaf kinds are the same, with 13,772 roots, 263,006 splits and 276,778
  leaves (230,443 standard, 25,717 low-β, 20,618 excluded). The slab bounds (`Interior/Assembly.lean:122–150`) are the
  paper's ladder.
- **Dual multipliers.** On the spot-checked leaves (6 leaves of slab 05) the multipliers h₀, …, h₄ and all λ are
  identical; the Fourier rows 115–132 are kept in a separate field with identical values.
- **Anchor parameters and Hessians.** All 50 anchor parameter sets equal Table 9 in all 9 columns (for example
  `Ell/Hess/EllR0465HessSpec.lean:11–20`), and global Hessian certificates exist for all 50. Lean and the bundle both
  certify the Hessian tail with R₀ = 12 (`Ell/Hess/EllR0465HessSpec.lean:22`), as the paper states.
- **Exterior.** The Claim 1 envelope (`Exterior/Claim1Eval.lean:48`), the 16 boxes of Claim 3, the 10 boxes of the low
  band of Claim 4, the 257-leaf subcover of its middle band (193 certified + 64 `w1_gt_2_5` exclusions, same λ), the
  1,451 certified leaves of Claim 5a with their λ, and the 10 Courtade–Kumar boxes and tail constants of Claim 5b
  (`Exterior/Claim5bEval.lean:138`) coincide with the bundle's certificates.
- **Stein minorants.** The same five rational quartics (`Base97/SteinCert.lean:146–150`).

## 2. Certificate-level deviations (same propositions)

- **Leaf positivity in the interior** (Section 4.11). The paper certifies each leaf by the Bernstein branch-and-bound
  of `bnb_gmp.c` on (t, b̄, L₀). Lean uses:
  - for the 230,443 standard leaves (`Interior/SlabNNPoly3D/`), exact Kronecker Bernstein / Putinar–SOS split trees
    plus an affine tail on T₀ × [0, ∞), with T₀ = {|ā| + b̄ ≤ 1} (`Cert/Poly3DDefs.lean:11–17`; `poly3D_cert_sound`,
    `Cert/Poly3DSound.lean:1207`); radicals enter as −Σ w√R; the rows are bridged by `checkCertLeaf_sound` and
    `checkExtLeaf_sound` (`Cert/LeafPolyBridge.lean:1927`, `Cert/LeafPolyBridge.lean:2308`);
  - for the 25,717 low-β leaves (`Interior/SlabNNLowBeta/`), Taylor–Lagrange panels in 96-bit ball arithmetic
    (`slabStrict_of_int_slabs`, `Interior/SmoothBridgeSound.lean:1504`; slab 05 alone has 25,667 Taylor-(5, 9) panels,
    `Interior/Slab05LowBeta.lean:284`), where the paper uses exact Bernstein bounds with folded tails.
  - The Fourier tilt cuts are discharged in `Interior/Fourier/SlabNN` (slab 05: 845 cuts,
    `Interior/Fourier/Slab05.lean:15`), and the `fourier_w1d` boxes in `Interior/SlabNNFourierExcl.lean` (slab 05: 39
    boxes = 186 leaves). The non-Fourier exclusions (`Cert/Base97SoundExcl.lean:329–476`) include an extra class
    `w1_gt_2_5`.
- **Anchors #1–#48** (Table 9, used on slabs 03–31). The four-dimensional two-point inequality is certified by trees
  in a 48-bit fixed-point ball arithmetic written in Lean (`Ell/Ball48.lean`, soundness `Ell/Ball48Sound.lean`; rules
  `coneCS`, `coneCSAff2`, `t2Fast`, `t2Aff`, `lip`, `sb*`) instead of the `flint.arb` boxes of the bundle. The trees
  are Lean's own subdivisions (`twoPointValid_ellPhiTilde_of_cover`, `Ell/EllTwoPtSound.lean:2076`). The
  slab-to-anchor assignment matches the cover: slabs 03–11 use the right-endpoint ladder anchor, slabs 12–30 the
  midpoint and ladder pair, slab 31 `r0778`.
- **Slabs 02, 32 and 33: end-anchor subsolutions.** On these three slabs the cover uses Anchor #1 (`r0465`; slab 02,
  1,345 Lorenz leaves) and Anchors #49 and #50 (`r0800`, `r0820`; slabs 32, 33). Lean uses different, separately
  certified two-point subsolutions there (`endAnchor_twoPointValid`, `Ell/InteriorAnchorsEnds.lean:193`): the maximum
  of a Fréchet floor and two sum-of-squares atoms, of degree 8 in (√a, √b) (`Sqrt8`) or of degree 10 in (a, b)
  (`Poly10`) (`envelopePhi`, `Ell/SOSChannelSound.lean:168`), each with kernel-checked four-dimensional SOS
  identities. Slab 02 uses the rung `low_r0400`, slab 32 the rungs `hi_r0789`, `hi_r0795`, `hi_r0797`, `hi_r0800`,
  and slab 33 the rung `hi_r0820`.
  - Their Lorenz functions are bounded by one-dimensional piecewise-Bernstein certificates `U1DEnvCert`, consumed via
    `U1DSummaryValid` (`Interior/LorenzAdapterSound.lean:102`) on all five channels.
  - Where such a bound does not meet the right-hand side of the cover's leaf, the leaf is re-checked with the bound as
    its new right-hand side (frozen-dual patching, `u.rhs := uBound`, then the gap is re-checked;
    `Interior/LorenzAdapterSound.lean:25`). This affects 19 of the 118 shards of slab 02, 32 of 32 in slab 32 and 33
    of 36 in slab 33.
- **Anchors #49 and #50 are not used.** No four-dimensional two-point tree exists for them; they are omitted from the
  48-anchor bundle (`Ell/EllTwoPtBridgeSpec.lean:235–237`), and slabs 32–33 use the end-anchor subsolutions above.
- **Claim 2** (Proposition 4.26). Lean certifies 126c₄ + 84c₆ + 9c₈ < 36 at r = 3/20 with caps K = (6, 37, 205) and
  M = (8, 51, 430) (`Exterior/Claim2Eval.lean:28–34`, `checkTotalLt36` at `Exterior/Claim2Eval.lean:282`). The paper's
  constant 25.089932 is not reproduced; the Lean constant is weaker but sufficient.
- **Claim 3** (Proposition 4.27). The 16 boxes are the bundle's; Lean checks only the sign of each gap, not its size.
- **Claim 4, high band** (Proposition 4.28, ρ ∈ [21/50, 99/100]). Lean uses its own cover:
  - 64 Lorenz boxes on [21/50, 17/25] with 15 exact-rational four-dimensional SOS anchors A0–A14, at r = 17/25,
    129/200, 31/50, 121/200, 117/200, 57/100, 111/200, 27/50, 21/40, 51/100, 99/200, 12/25, 93/200, 9/20 and 87/200
    (only 93/200, 99/200, 31/50 and 129/200 are ladder values);
  - 45 pure boxes on [17/25, 99/100], of which 26 have the same R-intervals as the archive's 26 pure boxes. None of the
    64 Lorenz boxes shares an R-interval with the archive's 26 Lorenz boxes.
  - The 21 elliptic-cone anchors used by the paper for this band are not used. In total Lean uses 119 scalar intervals
    for Claim 4, against the paper's 62 (10 + 52).
  - The 34 Fourier cuts of the middle band (`Exterior/MidFourier.lean`) are elementary, so that band does not need
    Theorem 4.32.
- **Claim 5a** (Proposition 4.29, [15/16, 99/100]). Of the 1,717 leaves, the 230 non-Fourier and 36 `fourier_w1d`
  exclusions (14 boxes) are checked as exclusions without checking their declared type: the checker `exclAnyOK`
  (`Cert/Base97Eval.lean:567`; soundness `exclAnyOK_sound`, `Cert/Base97Sound.lean:533`) accepts a box if any
  exclusion applies. The 45 Fourier cuts are discharged in `Exterior/HighRhoFourierCut.lean:497`.
- **Claim 5b** (Proposition 4.29, [99/100, 1)). Same boxes and constants as the bundle, evaluated in Lean's 96-bit ball
  arithmetic (`Ball96Ext`) instead of `flint.arb`.
- **Stein minorant.** The five quartics are certified against a degree-181 polynomial minorant of h_St
  (`poly181_le_steinI3`, `Base97/SteinCertSound.lean:593`); h_St(1) > 3/8 also comes from this polynomial. The paper and
  the bundle use degree 61.
- **Base97 row slots.** The disabled slots are {38, 39, 67, …, 75, 97} (`Cert/Base97EvalRows.lean:300`), which leaves
  86 + 16 = 102 active rows. Lean's rows 14, 15, 16 are the paper's rows 15, 16, 14.

## 3. Different arguments (same propositions)

- **Lemma 4.31, Part 1** is proved in a stronger form, with an extra factor 1/2.
- **Theorem 4.32**: the body bounds are proved algebraically (`Fourier/BodyAux.lean`) instead of by panel checks in
  ball arithmetic.
- **Theorem 4.34** is used under the extra side condition t_max ≥ T_cut (`Fourier/S4Lagrange.lean:875`).
- **Corollary 3.6 on q ∈ [1/2, 2]**, including the balanced Courtade–Kumar inequality at q = 1, follows from
  Theorem 1.2 and the Parseval identity (26) by the Descartes-rule argument with (a, b) = (1/2, 2)
  (`Reduction/Descartes.lean`, `Reduction/SortHull.lean`). The paper uses F_g(9) < 0 throughout; in Lean only
  q ∈ (1, 9] uses Theorem 1.3 (`Reduction/SortHull.lean:438`). The conclusion of Remark 3.7 is obtained by the same
  route rather than by Jensen's inequality.
- **The Courtade–Kumar input of Proposition 4.29** on [99/100, 1), which the paper's disclosure for the bundle counts
  as a pen-and-paper premise, is mechanized: `Exterior/Claim5b.lean` uses `YuQ9.yuBalancedCKBounded` from
  `YuQ9.HeadlineH0` (in `ck_master_lt`, `Exterior/Claim5b.lean:584`). `HeadlineH0` imports no exterior or interior
  module, so the use is non-circular.
- **Results the paper cites** are proved from first principles: Eaton–Pinelis tail bounds by Lindeberg replacement
  (`Tails/EP3.lean`), the Sheppard-type formula behind Lemma 4.39 by two-dimensional Ornstein–Uhlenbeck interpolation
  (`Ell/Borell2D.lean`), and forward and reverse hypercontractivity (`HC/`).

## 4. Differences of organization

- **Claim 3** is applied for δ_dict < 1/32 (`Exterior/Claim3.lean:736`); the case δ_dict = 1/32 is routed to Claims 4
  and 5 or to the interior box.
- **Claim 5** is split into 5a ([15/16, 99/100]) and 5b ([99/100, 1)), and ρ = 1 is covered only non-strictly (the
  strict inequality is needed only for ρ < 1).
- **Lemma 4.24(4)** is proved only in the direction "equality ⇒ coordinate reflection"
  (`Reduction/SortHull.lean:354`); the converse is not used.
- **The specification** quantifies over every dimension N ≥ 0, where Corollary 3.6 assumes n ≥ 1, and states the
  Courtade–Kumar inequality as an expectation in nats rather than in bits.

# Notes on source comments (errata)

**What changed between the verified and the released sources.** The released `.lean` files differ from the
as-verified files (the bytes that were compiled and gated, whose digests the paper lists in Table 15) in comments
only:
- every released `.lean` file begins with a 4-line license header (`/-`, `Copyright 2026 Google LLC`, the standard
  Apache-2.0 license notice on one line, `-/`);
- a handful of comments were reworded for publication: names of internal tools and agents became generic
  descriptions such as "AI-assisted audit", the name of a cluster scheduler became "distributed", and the module
  comments of `YuQ9/GateCheckBackbone.lean` and `YuQ9/GateCheckFull.lean` now call the gate "SHA256-allowlisted"
  (inclusive-language wording). Every rewording stays within one line.

Before publication, an internal comment-only verifier checked every one of the 656,221 released `.lean` files against
the pre-header tree (`records_ok=656221`, `records_failed=0`, `9` comment-only substitutions across 8 files,
`tree_problems=[]`), confirming identical comment-stripped token streams. In addition, the complete released source
tree was compiled from scratch and re-gated across all 30 uniform trust-gate runs (`final/VERIFICATION_RECORD.md`), so
independent verifiers verify the released files directly via `BUILD/verify_sources.py` (against `SOURCES_MANIFEST.tsv`
inside the source archive), `BUILD/build_plain.sh`, and `BUILD/run_gate.sh`. `LOCKS/SPEC_GATE_DIGESTS.tsv` lists the
digests of the statement, sanity and gate files both pre-header (paper Table 15) and as released, with the number of
reworded comments in each (one, in `QStab/Spec.lean`; one, in `YuQ9/GateCheckBackbone.lean`; none in the others).

**Why the corrections below are here and not in the `.lean` files.** Lean stores doc comments and declaration
positions in the compiled files, so every edit to a source, even of a comment, changes its compiled output and
widens the difference between the released and the verified sources that has to be audited. The changes above were
kept to the minimum needed for publication. Out-of-date or overstated comments are corrected in this file instead.
Lean's kernel does not read comments, so none of the points below affects any theorem.

**Line numbers** refer to the released files, which carry the license header (as-verified line + 4). The files under
`browse/` are byte-identical copies of the released sources.

## 1. The single-term assembly modules describe a check that was not run

- **Where:** [`YuQ9/Headline.lean`, lines 13–15 and 34](browse/YuQ9/Headline.lean#L13-L34);
  [`YuQ9/Interior/AssemblyUncond.lean`, lines 100–106 and 113–115](browse/YuQ9/Interior/AssemblyUncond.lean#L100-L115);
  [`YuQ9/GateCheckFull.lean`, lines 9–19](browse/YuQ9/GateCheckFull.lean#L9-L19).
- **The comments say:** these modules export "complete, unconditional, `sorry`-free proofs" of all 13 headlines
  with "ZERO `sorry`, ZERO `native_decide`, strictly `{propext, Classical.choice, Quot.sound}`", every leaf of all 37
  slabs "is kernel-verified", and `GateCheckFull` "runs" the gate on all 13 headline theorems.
- **Correction:** these three modules contain the single-term composition of the proof. They were **not** compiled
  for this release, because loading their import closure into one Lean process needs more than 220 GiB of memory.
  Their comments describe what compiling them would show, not a recorded result. The release establishes the 13
  propositions compositionally: `YuQ9.all13Headlines_of_remaining_slabs` (backbone gate run) plus the 29 slab
  theorems `YuQ9.Interior.slabNN_strict_uncond` (one gate run each, slabs 13 + 17 and 25–31 grouped), with the
  statements matched by `BUILD/check_assembly.py`. See [`README.md`](README.md) (*Verification status*) and
  [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) §3.6. The same holds for the theorem docstrings of `YuQ9/Headline.lean`.

## 2. "Remaining" slab hypotheses are discharged

- **Where:** [`YuQ9/Interior/Assembly.lean`, lines 25, 56 and 61–62](browse/YuQ9/Interior/Assembly.lean#L25-L62);
  the theorem names `interiorBoxStrict_of_remaining_slabs` (line 121), `monotoneQ9Strict_of_remaining_slabs`
  (line 194) and `YuQ9.all13Headlines_of_remaining_slabs` ([`YuQ9/GateCheckBackbone.lean`, line 35](browse/YuQ9/GateCheckBackbone.lean#L35)).
- **The comments say:** "Live Kernel-Verified End-to-End Interior Slabs Plugged In (`8 / 37` …)" and "Only the
  `29` middle slabs `03..31` (`[2/5, 389/500]`) remain in `interiorBoxStrict_of_remaining_slabs` and
  `monotoneQ9Strict_of_remaining_slabs`."
- **Correction:** "8 / 37" counts the slabs proved inside that module (the outer slabs 00–02 and 32–36). The 29
  middle slabs are hypotheses of these intermediate theorems, not open problems. Each is proved, with exactly the
  hypothesis's statement, as the closed theorem `YuQ9.Interior.slabNN_strict_uncond` in
  `YuQ9/Interior/SlabNNUncond.lean` (NN = 03, …, 31), and each of these theorems passed the trust gate. The word
  "remaining" in the three theorem names refers to these hypotheses; renaming them would change the sources and the
  compiled files.

## 3. End-anchor rungs: the stated coverage is larger than the use

- **Where:** [`YuQ9/Ell/InteriorAnchorsEnds.lean`, lines 12–14](browse/YuQ9/Ell/InteriorAnchorsEnds.lean#L12-L14)
  (module docstring).
- **The comment says:** the 4 low rungs (`Sqrt8`) cover "Slabs `02–04`, `16,504` Lorenz leaves" and the 11 high
  rungs (`Poly10`) cover "Slabs `29–33`, `19,900` Lorenz leaves".
- **Correction:** all 15 rungs are certified, but only 6 are used: `low_r0400` on slab 02, `hi_r0789`, `hi_r0795`,
  `hi_r0797`, `hi_r0800` on slab 32, and `hi_r0820` on slab 33. The other 9 (`low_r0430`, `low_r0465`, `low_r0480`,
  `hi_r0725`, `hi_r0735`, `hi_r0746`, `hi_r0756`, `hi_r0767`, `hi_r0778`) are referenced by no slab. Slabs 03–04 and
  29–31 use the ladder anchors #1–#48 instead (four-dimensional trees in 48-bit ball arithmetic). The Lorenz leaves
  that the rungs discharge are listed per slab in [`YuQ9/Interior/Assembly.lean`, lines 31–44](browse/YuQ9/Interior/Assembly.lean#L31-L44).
  See [`MANUSCRIPT_DEVIATIONS.md`](MANUSCRIPT_DEVIATIONS.md) §2.
- **Related:** `AllEllAnchorsTwoPtHyp` ([`YuQ9/Interior/EllAnchorBridge.lean`, lines 255–257](browse/YuQ9/Interior/EllAnchorBridge.lean#L255-L257),
  "Global Stage-2 hypothesis across all `50` elliptic-cone anchors") is only a definition. The proof uses the
  48-anchor bundle `All48EllTwoPtHyp` ([`YuQ9/Ell/EllTwoPtBridgeSpec.lean`, lines 235–237](browse/YuQ9/Ell/EllTwoPtBridgeSpec.lean#L235-L237)),
  whose 48 fields are all discharged; Anchors #49 and #50 are not used.

## 4. "Modulo" hypotheses of intermediate exterior theorems are discharged

- **Where:** [`YuQ9/Exterior/Assembly.lean`, lines 24, 28–30, 73 and 108–109](browse/YuQ9/Exterior/Assembly.lean#L24-L109);
  [`YuQ9/Exterior/Claim4Mid.lean`, lines 18 and 63](browse/YuQ9/Exterior/Claim4Mid.lean#L18-L63);
  [`YuQ9/Exterior/Claim5a.lean`, lines 30 and 144](browse/YuQ9/Exterior/Claim5a.lean#L30-L144);
  [`YuQ9/Exterior/Claim1.lean`, lines 21–23](browse/YuQ9/Exterior/Claim1.lean#L21-L23).
- **The comments say:** results hold "modulo ONLY the 3 finite exterior Fourier hypotheses" (`MidFourierHyp`,
  `HighRhoFourierCutHyp`, `HighRhoFourierExclHyp`), and Claim 1 states the refined Peano–Stein–Fejér bound as an
  interface `PeanoSteinKhintchine` "which plugs in directly in one line once `Stein.lean` lands".
- **Correction:** these are hypotheses of intermediate theorems, and all are discharged.
  - The three Fourier hypotheses are proved in `YuQ9/Exterior/MidFourier.lean`, `YuQ9/Exterior/HighRhoFourierCut.lean`
    and `YuQ9/Exterior/HighRhoFourierExcl.lean` and plugged in by
    [`YuQ9/Exterior/Uncond.lean`, lines 14–16](browse/YuQ9/Exterior/Uncond.lean#L14-L16); the unconditional
    exterior theorem is `monotoneQ9Strict_of_interior_uncond` (line 54 there).
  - `PeanoSteinKhintchine` is proved as `peanoSteinKhintchine_proved`
    ([`YuQ9/Exterior/BaseBridge.lean`, line 38](browse/YuQ9/Exterior/BaseBridge.lean#L38)), which gives
    `claim1_structural_cap_uncond` (line 53 there).

## 5. Docstrings cite an earlier standalone q = 9 manuscript

- **Where:** throughout `YuQ9`, for example
  [`YuQ9/Spec.lean`, lines 175 and 181](browse/YuQ9/Spec.lean#L175-L181) ("Theorem 1.1", "Corollary 1.2"; the same in
  `YuQ9/Headline.lean`, lines 64 and 68) and [`YuQ9/Exterior/Claim5b.lean`, lines 13–15](browse/YuQ9/Exterior/Claim5b.lean#L13-L15)
  ("Proposition 2.5 (Claim 5b) of `refs/yu_q9_end_to_end_proof.tex`").
- **Correction:** these numbers refer to an earlier standalone manuscript on the q = 9 case
  (`refs/yu_q9_end_to_end_proof.tex`), which is not part of this release and is superseded by the paper. References
  of the form "eq. (1845)" or "Lines 2378–2391" are line numbers of that file. The correspondence, by topic:

  | cited in the docstrings | topic | in the paper |
  |---|---|---|
  | Theorem 1.1 | q ∈ [2, 9] | Theorem 1.3 with Corollary 3.6(3) |
  | Corollary 1.2 | q ∈ [1, 9] | Corollary 3.6(2)–(3) |
  | Propositions 2.1–2.5 | Claims 1–5 | Propositions 4.25–4.29 |
  | Table 2 | the 10-piece envelope of Claim 1 | Table 6 |
  | Lemma 3.2; Section 3 | refined Peano–Stein–Fejér bound; Base97 rows | Lemma 4.31; Proposition 4.30 (Appendix H) |
  | Theorem 4.1 | Fourier–Khintchine bound | Theorem 4.32 |
  | Proposition 4.2 | cosine-lattice bound | Proposition 4.33 |
  | Theorem 4.3 | S₄-Lagrange bound (Mode 4) | Theorem 4.34 |
  | Sections 5.1, 5.3, 5.4 | partial-noise Jensen, reverse and forward hypercontractivity, Eaton–Pinelis tails | Appendix J |
  | Theorem 5.5 | even-degree spectral cap | Theorem 4.35 |
  | Proposition 5.6 | low-β chaos cuts | Proposition 4.36 |
  | Proposition 6.1 | two-point tensorization | Proposition 4.37 |
  | Lemmas 6.2, 6.3, 6.4 | Hessian, Sheppard–Borell, corner planes | Lemmas 4.38, 4.39, 4.40 |
  | Table 1 | the anchor table | Table 9 |

- Paths `refs/q9_audit_bundle/…` and names of Python functions (`exact_q9.py`, `certify_phi_ell_global.py`, …)
  refer to the independent cross-check bundle, which is shipped in `crosscheck/q9_audit_bundle/`.

## 6. The q = 1/2 docstrings cite development manuscripts; `QStab/Headline.lean` does not exist

- **Where:** [`YuHalf/Spec.lean`, lines 22–28](browse/YuHalf/Spec.lean#L22-L28) and
  [`QStab/Spec.lean`, lines 10–19 and 92–100](browse/QStab/Spec.lean#L10-L100).
- **The comments say:** the high-correlation regime is "Theorem 1.1" of a separately titled manuscript on
  ρ ∈ [0.90, 1]; the rest is "Theorem `half`" of `QStab`; and `QStab/Spec.lean` cites three development manuscripts,
  (M), (C) and (U), and says that "`QStab/Headline.lean` proves each headline".
- **Correction:**
  - The high-correlation theorem is the paper's Theorem 4.17 (Section 4.5), and Theorem `half` corresponds to the
    paper's Theorems 4.6, 4.10 and 4.13 (Sections 4.2–4.4). Those manuscripts are superseded by the paper.
  - There is no `QStab/Headline.lean`. Of the propositions of `QStab/Spec.lean`, only S2 and S2e
    (`HalfOrderOld`, `HalfOrderOldEquality`) are proved, together as `QStab.halfOrderOld_both`
    ([`QStab/Stage2/Assembly.lean`, line 54](browse/QStab/Stage2/Assembly.lean#L54)), and `YuHalf` uses exactly this.
    S1, S1e, S3a, S3a-e, S3b, S3b-e, S3 and S3e (radii 1/4, `R_109`, `R_108`, `R_star`) are stated but not proved in
    this release, and nothing depends on them. `QStab/Spec.lean` is not part of the trust base: no headline theorem
    of the release has one of its propositions as its type.
  - Naming: `QStab.Spec.R_old` = √(1 − ((11139/10000)² − 1)²) ≈ 0.9705814 is the radius that the paper calls R_*
    (eq. (43)). `QStab.Spec.R_star` ≈ 0.98713 is a different radius, from development manuscript (U), and is not used.

## 7. Development scripts and notes cited in comments

- About 200 doc comments in `QStab` cite one-off development scripts and notes under `scratch/…`, for example
  "Generated by `scratch/cb5/gen_cells.py` (do not edit)". These scripts wrote the certificate data modules once and
  are not part of the release. Nothing depends on them: the generated modules are the certificates, and Lean's
  kernel checks them directly. (The generators of the `YuQ9` data are in `generators/`.)
- Other comments refer to development artifacts that are not part of the release either: design and audit notes
  (paths such as `tasks/…`), benchmark notes, the names of internal work streams (`Track B1`, `Track E1`, `Track F2`,
  …) and of development stages (`Stage-2`, "live-verified", "pilot"). They are historical and carry no meaning for
  the proof.
- `YuQ9/Cert/Poly3DPilot.lean` and `YuQ9/Ell/EllR0637Pilot.lean` (with its two numeric shards) are development
  pilots. No other module imports them, so they are outside the import closure of every gated theorem.

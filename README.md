# The symmetric q-stability conjecture on [1/2, 9] in Lean 4

This repository contains a machine-checked Lean 4 proof of the symmetric q-stability conjecture for balanced
functions on the discrete cube, for every exponent q ∈ [1/2, 9] and every correlation ρ ∈ [−1, 1]. For every
n ≥ 0 and every g : {−1, 1}ⁿ → [0, 1] with E[g] = 1/2, writing d = (1 − |ρ|)/2 and T_ρ for the Bonami–Beckner noise
operator,

- E[(T_ρ g)^q + (1 − T_ρ g)^q] ≥ d^q + (1 − d)^q for q ∈ [1/2, 1], and ≤ for q ∈ [1, 9];
- E[h₂(T_ρ g)] ≥ h₂(d) (the balanced Courtade–Kumar inequality, the limit q → 1);
- for 0 < |ρ| < 1, equality holds (for q ≠ 1, and in the entropy inequality) if and only if g is a dictator or an
  anti-dictator.

The proof consists of three Lean libraries: `QStab` and `YuHalf` (the endpoint q = 1/2) and `YuQ9` (the endpoint
q = 9 and the consequences on the whole interval). It formalizes the main results (Theorems 1.1–1.3 and
Corollary 3.6) of A. Javanmard, V. Mirrokni and D. P. Woodruff, *A Proof of the Symmetric q-Stability Conjecture for
Boolean Functions on [1/2, 9]*, [arXiv:2612.11578](https://arxiv.org/abs/2612.11578).

- **Axioms.** Every gated theorem depends only on Lean's three standard axioms: propositional extensionality,
  choice, and quotient soundness. There is no `sorry`, no `native_decide` (no `Lean.ofReduceBool`) and no custom
  axiom. Every numerical certificate is checked by Lean's kernel.
- **Versions.** Lean `v4.33.1` (`leanprover/lean4:v4.33.1`, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and
  Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
- **Size.** The readable proof code of `YuQ9` is 142 modules (138,380 lines): the global reductions, the exterior
  claims, the analytic engines with their soundness theorems, the certificate checkers and the assembly. Across the
  complete published v1.0.0 source tree there are **656,221 `.lean` files** (`182,201,996,174` bytes / 169.7 GiB
  uncompressed, `1,781,952,636` lines): `QStab` (254 files, 5.5 MB, 86,961 lines), `YuHalf` (579 files, 39.2 MB,
  209,100 lines), and `YuQ9` (655,388 files, 182.16 GB, 1,781,656,575 lines, mostly machine-generated numerical
  certificates checked by Lean's kernel).

## What is proved

The statements are the `Prop` definitions of two specification files. Each imports only Mathlib and contains only
definitions, the headline propositions and sanity examples:

- [`YuHalf/Spec.lean`](browse/YuHalf/Spec.lean) (208 lines as verified; 212 with the license header): 9 propositions
  for q = 1/2;
- [`YuQ9/Spec.lean`](browse/YuQ9/Spec.lean) (245 lines as verified; 249 with the license header): 13 propositions for
  q ∈ [1/2, 9].

Their sha256 digests, as verified (Table 15 of the paper) and as released, are in `LOCKS/SPEC_GATE_DIGESTS.tsv`.

Both files use the same model. A point of the cube is `x : Fin N → Bool` (`true` read as +1), every dimension
`N ≥ 0` is allowed, and `f : (Fin N → Bool) → ℝ` is *balanced* if `∑ x, f x = 0`, *Boolean* if `f x = ±1`,
*bounded* if `|f x| ≤ 1`, and a *dictator* if `f = ±xᵢ`. `noiseOp ρ f` is T_ρ f, defined by its product kernel.

**Dictionary to the paper.**

| Lean | paper |
|---|---|
| `f` with values in {−1, 1} (Boolean) or [−1, 1] (bounded) | g = (1 + f)/2 with values in {0, 1} or [0, 1]; that is, f = 2g − 1 |
| `IsDictator f` (f = ±xᵢ) | g is a dictator or an anti-dictator |
| `Sq q t = ((1 + t)/2)^q + ((1 − t)/2)^q` | E[`Sq q (T_ρ f)`] = S^(ρ)_{q,sym}(g), and `Sq q \|ρ\|` = d^q + (1 − d)^q |
| `F9 t = 36t² + 126t⁴ + 84t⁶ + 9t⁸` | F₉ = 256·S₉ − 1 (proved as `two_five_six_mul_Sq_nine_sub_one` in `YuQ9/SpecSanity.lean`) |
| `h2 p = −(p log p + (1 − p) log(1 − p))`, natural logarithm | `h2` = (ln 2)·h₂, where the paper's h₂ is in bits |
| `D t = √(1 + √(1 − t²))`, `deficit ρ f = E[D(T_ρ f)] − D(\|ρ\|)` | for \|t\| ≤ 1, D(t) = √((1 + t)/2) + √((1 − t)/2) |

**The 13 propositions of `YuQ9.Spec`** (inequalities for all N ≥ 0, balanced f and |ρ| ≤ 1; equality cases for
0 < |ρ| < 1):

| proposition | statement | theorem |
|---|---|---|
| `YuBalancedCKBounded` | balanced Courtade–Kumar (q = 1), bounded f | `YuQ9.yuBalancedCKBounded` |
| `YuBalancedCKBoundedEq` | equality in it iff f is a dictator | `YuQ9.yuBalancedCKBoundedEq` |
| `YuQHalfToOneBounded` | `Sq q \|ρ\| ≤ E[Sq q (T_ρ f)]` for q ∈ [1/2, 1], bounded f | `YuQ9.yuQHalfToOneBounded` |
| `YuQHalfToOneBoundedEq` | equality iff dictator, q ∈ [1/2, 1) | `YuQ9.yuQHalfToOneBoundedEq` |
| `YuQOneToTwoBounded` | `E[Sq q (T_ρ f)] ≤ Sq q \|ρ\|` for q ∈ [1, 2], bounded f | `YuQ9.yuQOneToTwoBounded` |
| `YuQOneToTwoBoundedEq` | equality iff dictator, q ∈ (1, 2] | `YuQ9.yuQOneToTwoBoundedEq` |
| `YuQ9AtNineBoolean` | `E[F9 (T_ρ f)] ≤ F9 \|ρ\|`, Boolean f | `YuQ9.yuQ9AtNineBoolean` |
| `YuQ9AtNineBounded` | the same for bounded f | `YuQ9.yuQ9AtNineBounded` |
| `YuQ9AtNineBoundedEq` | equality iff dictator (q = 9) | `YuQ9.yuQ9AtNineBoundedEq` |
| `YuQ9Interval29Boolean` | `E[Sq q (T_ρ f)] ≤ Sq q \|ρ\|` for q ∈ [2, 9], Boolean f | `YuQ9.yuQ9Interval29Boolean` |
| `YuQ9Interval19Boolean` | the same for q ∈ [1, 9], Boolean f | `YuQ9.yuQ9Interval19Boolean` |
| `YuQ9Interval19Bounded` | the same for q ∈ [1, 9], bounded f | `YuQ9.yuQ9Interval19Bounded` |
| `YuQ9Interval19BoundedEq` | equality iff dictator, q ∈ (1, 9] | `YuQ9.yuQ9Interval19BoundedEq` |

The first six theorems are in `YuQ9/HeadlineH0.lean`, the last seven in `YuQ9/Headline.lean`. How the last seven are
checked is explained under *Verification status* below.

**The 9 propositions of `YuHalf.Spec`** (q = 1/2, stated with `deficit ρ f = E[D(T_ρ f)] − D(|ρ|)`), proved in
`YuHalf/Headline.lean` as `YuHalf.yuHalfEndpointOne`, `YuHalf.yuHalfHighRhoBoolean`, and so on:

| proposition | statement |
|---|---|
| `YuHalfEndpointOne` | \|ρ\| = 1, bounded f: `0 ≤ deficit ρ f`, and `deficit ρ f = 0 ↔ IsBoolean f` |
| `YuHalfHighRhoBoolean`, `YuHalfHighRhoBounded` | 9/10 ≤ \|ρ\| ≤ 1: `0 ≤ deficit ρ f` (Boolean, bounded f) |
| `YuHalfHighRhoBooleanEq`, `YuHalfHighRhoBoundedEq` | 9/10 ≤ \|ρ\| < 1: `deficit ρ f = 0 ↔ IsDictator f` |
| `YuHalfFullBoolean`, `YuHalfFullBounded` | \|ρ\| ≤ 1: `0 ≤ deficit ρ f` (Boolean, bounded f) |
| `YuHalfFullBooleanEq`, `YuHalfFullBoundedEq` | 0 < \|ρ\| < 1: `deficit ρ f = 0 ↔ IsDictator f` |

[`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) §1–2 reproduces both files verbatim, lists the Mathlib definitions they use, and
maps every proposition to the paper. Theorem 1.3(2)–(3) (the boundary correlations ρ = 0 and |ρ| = 1 at q = 9), the
restatements of Corollary 3.6(2) in bits and as a mutual information, and the general [a, b] interpolation property
are not part of the specification; see [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) §2.

## Verification status

| check | result |
|---|---|
| Clean from-scratch rebuild & uniform trust gate `YuQ9/Gate.lean` | **30 uniform runs** on a clean from-scratch rebuild of all 656,221 released `.lean` files: the backbone (`gate_backbone.log`) and one standalone run for each of the 29 middle slabs (`gate_slab03.log` .. `gate_slab31.log`). Every run printed `YUQ9_GATE: OK` with `errors=0 warnings=0`, axioms `[Classical.choice,Quot.sound,propext]` on both `decls` and `modules` scopes, `YUQ9_GATE_TEST: PASS crosscheck ... (equal)`, `#print axioms` exact, and (for all 29 middle slabs) `#check` matching the hypothesis type. The 30 declaration cones contain **235,382,276** kernel constants in total (`74,034 s` / `20.56 h` total gate wall time, peak RSS `103.0 GiB` on `slab12`). Unmodified records: `final/receipts/`; expected lines: `final/EXPECTED_GATE_LINES.tsv` (`30/30` byte-identical pass under `BUILD/check_gate_log.py`). |
| Compositional assembly of the 13 `YuQ9.Spec` propositions | `YuQ9.all13Headlines_of_remaining_slabs` (`YuQ9/GateCheckBackbone.lean`) proves their conjunction from 29 hypotheses `SlabStrict aₖ bₖ` (k = 03, …, 31; consecutive rational endpoints from 2/5 to 389/500). It passed the backbone gate run. Each hypothesis is proved, with the same statement, as the closed theorem `YuQ9.Interior.slabNN_strict_uncond`, and each of these 29 theorems passed its uniform gate run. `BUILD/check_assembly.py --lean-check` verified `29/29` elaborated hypotheses equal the released source statements and `29/29` equal the `#check` lines in `final/receipts/` (`ASSEMBLY_CHECK: OK`). |
| Single-term assembly | not elaborated: loading the whole import closure into one Lean process needs more than 220 GiB of memory. The single-term modules (`YuQ9/Interior/AssemblyUncond.lean`, `YuQ9/Headline.lean`, `YuQ9/GateCheckFull.lean`) are included for machines with enough memory. |
| q = 1/2 headlines | the 9 theorems of `YuHalf/Headline.lean` lie in the module scope of the backbone gate run (`YuQ9/Bridge/Defs.lean` imports `YuHalf.Headline`). The paper (Appendix L.1) also reports `leanchecker --fresh` (exit code 0 on all 11,332 compiled files, including Mathlib) and a `comparator` replay against `YuHalf/Spec.lean`. |
| Static source scan | `SCAN SUMMARY: files=656221 violations=0 allowlisted_restricted=0` on the complete published v1.0.0 source tree (`QStab`, `YuHalf`, `YuQ9`; `YuQ9/Gate.lean` exempted by SHA-256 `46c3e9e1…3360`; see [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) §6). |
| Released sources versus pre-header sources | differ only in comments (a 4-line Apache-2.0 header in every `.lean` file and 9 reviewed comment-only substitutions across 8 files): `verify_comment_only.py` verified `records_ok=656221`, `records_failed=0`, `tree_problems=[]`. All 656,221 released files were then compiled and gated directly in the 30 clean-rebuild runs above. |
| Source archive & manifest check | `BUILD/verify_sources.py`: `VERIFY_SOURCES: OK (656221 of 656221 manifest files present and matching)` against `SOURCES_MANIFEST.tsv` (`sha256: 69dcd4b9…0446`); deterministic split `.tar.zst` archive round-trip verified (`ROUNDTRIP_OK 656222 files`). |
| Independent numerical cross-check (`crosscheck/`) | the Python/`flint.arb` bundle for q = 9 and the `flint.arb` verifier for q = 1/2 re-check the computer-assisted steps with independent code (paper, Appendix L.1 and L.3). |

## How to verify

Full instructions, requirements and expected output: [`HOW_TO_VERIFY.md`](HOW_TO_VERIFY.md). In outline (Linux
x86-64; see the requirements there for memory and disk):

```bash
git clone https://github.com/google-research/symmetric-q-stability-lean && cd symmetric-q-stability-lean
# download the release assets of v1.0.0 into ./release/ (see HOW_TO_VERIFY.md), then:
(cd release && sha256sum -c SHA256SUMS.txt)
# unpack the split source archive into the repository root (-> QStab/ YuHalf/ YuQ9/ SOURCES_MANIFEST.tsv):
cat release/symmetric-q-stability-lean-sources-v1.0.0.tar.zst.part* | zstd -d --long=27 -c | tar xf -
python3 BUILD/verify_sources.py
# Lean v4.33.1 via elan; Mathlib 0df444a3 and its dependencies (see LOCKS/REBUILD_TRUSTED_BASE.md):
lake exe cache get && PKG=$PWD/.lake/packages
BUILD/build_plain.sh --packages "$PKG" --out out --lean "$LEAN" --target YuQ9.GateCheckBackbone
BUILD/run_gate.sh --component backbone --out out --packages "$PKG" --lean "$LEAN"
BUILD/build_plain.sh --packages "$PKG" --out out --lean "$LEAN" --target YuQ9.Interior.Slab16Uncond,YuQ9.Gate
BUILD/run_gate.sh --component slab16 --out out --packages "$PKG" --lean "$LEAN"     # ... or --component all
python3 BUILD/check_assembly.py --lean-check --out out --packages "$PKG" --lean "$LEAN"
```

What a human must check is only the two specification files and the Mathlib definitions they use; Lean's kernel
checks everything else. [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) explains the specifications, the proof architecture
and the certificate families. [`MANUSCRIPT_DEVIATIONS.md`](MANUSCRIPT_DEVIATIONS.md) lists the computer-assisted
steps where the Lean proof certifies the paper's claim with its own certificates or by a different argument.

## Repository layout

| path | what |
|---|---|
| `README.md` | this file |
| `HOW_TO_VERIFY.md` | step-by-step machine check: requirements, commands, expected output |
| `REVIEW_GUIDE.md` | for human readers: the specifications, the dictionary to the paper, the proof architecture, the certificate families, the trust base |
| `MANUSCRIPT_DEVIATIONS.md` | where the Lean proof certifies a step differently from the paper's archived computations |
| `SOURCE_COMMENT_NOTES.md` | what changed between the verified and the released sources, and errata for out-of-date or overstated comments |
| `CHANGELOG.md` | release history |
| `LOCKS/` | `lean-toolchain`, the toolchain commit, `lakefile.toml` and `lake-manifest.json` (Mathlib `0df444a3…` and its dependencies; working copies of these three files are at the repository root), `SPEC_GATE_DIGESTS.tsv`, and `REBUILD_TRUSTED_BASE.md` (how to fetch and check the toolchain and the Mathlib packages) |
| `BUILD/` | `build_plain.sh` / `build_plain.py` (plain-`lean` build in dependency order), `MODULE_OPTIONS.tsv` (per-module elaborator options for the clean rebuild), `run_gate.sh` (gate runs), `check_gate_log.py`, `check_assembly.py` (the compositional step), `verify_sources.py`, and `EXPECTED.md` |
| `final/` | the slab gate drivers `GateSlab03.lean` … `GateSlab31.lean`, `CheckAssembly.lean`, `EXPECTED_GATE_LINES.tsv` (60 exact expected lines across all 30 uniform runs), the 30 unmodified clean-rebuild receipts in `receipts/`, and `VERIFICATION_RECORD.md` |
| `scripts/` | the static source gates (`gate.sh` for `YuQ9`, `gate_yuhalf.sh` for `YuHalf` and `QStab`, the forbidden-token scanner `scan_forbidden.py`) |
| `browse/` | **read-only copies** of the handwritten sources of `YuQ9`, `YuHalf` and `QStab`, for reading on GitHub. The build does not use them |
| `crosscheck/` | the independent Python cross-check bundle for q = 9 and the `flint.arb` verifier for q = 1/2 |
| `generators/` | the Python generators of the certificate data modules |
| `CONTRIBUTING.md`, `CITATION.cff`, `THIRD_PARTY_NOTICES.md`, `LICENSE` | contribution policy, citation metadata, third-party notices, license |

**Release assets** (GitHub Release `v1.0.0`):

| asset | size | what |
|---|---:|---|
| `symmetric-q-stability-lean-sources-v1.0.0.tar.zst.part00` .. `part21` | 42 GiB (22 parts ≤ 2,000 MiB) | complete source trees of `QStab`, `YuHalf`, and `YuQ9` (656,221 `.lean` files, 169.7 GiB uncompressed) plus `SOURCES_MANIFEST.tsv` (`sha256: 69dcd4b9…0446`) |
| `q9_audit_bundle_v1.0.tar.zst` | 65 MiB | frozen q = 9 cross-check bundle v1.0 cited in the paper, byte-identical (see `crosscheck/README.md`) |
| `q9_cover.json.gz` | 64 MiB | exact rational 37-slab cover used by the cross-check bundle, unchanged (`sha256: c9e46280…2939`) |
| `yu_gm_090_1_bundle.tar.zst` | 567 KiB | frozen q = 1/2 [0.90, 1] certificate bundle cited in the paper, byte-identical (`sha256: 39587c44…044b`) |
| `SHA256SUMS.txt` | 2.6 KiB | SHA-256 digests of all 25 release assets |

The assets contain no third-party code and no compiled files; see [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md).

## Trust base

You trust:
- the Lean `v4.33.1` kernel;
- Mathlib `0df444a3…` and its dependencies, which you fetch yourself at the revisions pinned in `LOCKS/`;
- the two specification files (`YuHalf/Spec.lean`, `YuQ9/Spec.lean`) and the Mathlib definitions they use.

`LOCKS/REBUILD_TRUSTED_BASE.md` records that the official toolchain archive is byte-identical to the toolchain that
ran our builds, and that a fresh `lake exe cache get` reproduced every compiled Mathlib package file that `lean`
reads.

The compositional step adds one check outside the kernel: that the 29 slab theorems have exactly the types of the 29
hypotheses of `YuQ9.all13Headlines_of_remaining_slabs`. `BUILD/check_assembly.py` checks this on the sources and,
with `--lean-check`, on the elaborated types. On a machine with more than 220 GiB of memory, the single-term route
(`YuQ9/GateCheckFull.lean`) would remove this step. All other modules of `QStab`, `YuHalf` and `YuQ9` are not
trusted: they are compiled from source and checked by the kernel and the gate.

## Notes

- **Source comments.** The released `.lean` files differ from the files that were compiled and gated only in
  comments: a 4-line license header and a few comments reworded for publication. Some comments describe an
  intermediate development status (for example "remaining" slab hypotheses) or cite the numbering of an earlier
  standalone q = 9 manuscript instead of the paper. [`SOURCE_COMMENT_NOTES.md`](SOURCE_COMMENT_NOTES.md) documents the
  changes and corrects these comments; the corrections are kept there rather than in the `.lean` files. Lean's kernel
  does not read comments, so they do not affect the proof.
- **AI assistance.** As stated in the paper's Statement on AI Use, the proofs, the certification code, this Lean
  formalization and the manuscript were developed with extensive assistance from AI systems (Google Gemini models and
  multi-agent tooling). AI systems are not authors. The authors directed the research program and the proof
  architecture and take full responsibility for the work.

## Disclaimer

This is not an officially supported Google product. Issues and contributions are handled on a best effort basis.

Eligibility for the [Google Open Source Software Vulnerability Rewards Program](https://bughunters.google.com/open-source-security) is determined by the [Google Open Source Software Vulnerability Reward Program Rules](https://bughunters.google.com/about/rules/open-source/google-open-source-software-vulnerability-reward-program-rules).

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).
The release assets and their copies in `browse/` are covered by the same license.

## Citation

Please cite the paper (metadata also in [`CITATION.cff`](CITATION.cff)):

A. Javanmard, V. Mirrokni and D. P. Woodruff. *A Proof of the Symmetric q-Stability Conjecture for Boolean Functions
on [1/2, 9].* [arXiv:2612.11578](https://arxiv.org/abs/2612.11578).

```bibtex
@misc{javanmard_mirrokni_woodruff_symmetric_q_stability,
  title         = {A Proof of the Symmetric $q$-Stability Conjecture for Boolean Functions on $[1/2, 9]$},
  author        = {Javanmard, Adel and Mirrokni, Vahab and Woodruff, David P.},
  year          = {2026},
  eprint        = {2612.11578},
  archivePrefix = {arXiv},
  url           = {https://arxiv.org/abs/2612.11578}
}
```

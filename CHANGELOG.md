# Changelog

## v1.0.0: initial public release (`<RELEASE_DATE>`)

TODO(release): the release date, the tag `<RELEASE_TAG>`, and the asset names and digests.

- **Proof.** Lean 4 (`v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`) formalization of the symmetric
  q-stability conjecture on [1/2, 9]: the libraries `QStab` and `YuHalf` (q = 1/2; the 9 propositions of
  `YuHalf/Spec.lean`) and `YuQ9` (q = 9 and the consequences on [1/2, 9], including the balanced Courtade–Kumar
  inequality; the 13 propositions of `YuQ9/Spec.lean`).
- **Verification record.** 23 runs of the elaborated trust gate `YuQ9/Gate.lean`: the backbone (Stage H0, the
  exterior, the 8 outer slabs, the sort-hull reduction and the assembly theorem
  `YuQ9.all13Headlines_of_remaining_slabs`) and 22 runs covering the 29 middle slabs. All runs reported `errors=0
  warnings=0` and the axioms `[Classical.choice, Quot.sound, propext]`. The records are in `final/receipts/`.
- **Released sources.** Identical to the verified sources except for comments: a 4-line license header in every
  `.lean` file and a few comments reworded for publication. `tools/verify_comment_only.py` proves this and recovers
  the verified bytes; see `SOURCE_COMMENT_NOTES.md`.
- **Kit.** Build and gate scripts (`BUILD/`), toolchain and dependency pins (`LOCKS/`), slab gate drivers and expected
  gate lines (`final/`), read-only copies of the handwritten sources (`browse/`), the independent numerical
  cross-check (`crosscheck/`), the certificate generators (`generators/`), and the documentation: `README.md`,
  `HOW_TO_VERIFY.md`, `REVIEW_GUIDE.md`, `MANUSCRIPT_DEVIATIONS.md`, `SOURCE_COMMENT_NOTES.md`.
- **Pending.** A clean rebuild of the released sources on a compute cluster that re-runs all 23 gate runs uniformly
  (with the cross-check, which is missing from the records of slabs 11, 12 and 15), the static source scan of the
  published tree, and an independent end-to-end run of this kit. TODO(release): results will be added here.

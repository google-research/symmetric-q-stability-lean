# Changelog

## v1.0.0: initial public release (`2026-12-06`)

Tag: `v1.0.0`. Release assets: `symmetric-q-stability-lean-sources-v1.0.0.tar.zst.part00` .. `part21` (22 parts, 42 GiB compressed; 656,221 `.lean` files + `SOURCES_MANIFEST.tsv`, `182,201,996,174` bytes / 169.7 GiB uncompressed, `1,781,952,636` lines), `q9_audit_bundle_v1.0.tar.zst` (65 MiB), `yu_gm_090_1_bundle.tar.zst` (567 KiB), `q9_cover.json.gz` (64 MiB), and `SHA256SUMS.txt`.

- **Proof.** Lean 4 (`v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`) formalization of the symmetric
  q-stability conjecture on [1/2, 9]: the libraries `QStab` (254 files) and `YuHalf` (579 files; q = 1/2, the 9
  propositions of `YuHalf/Spec.lean`) and `YuQ9` (655,388 files; q = 9 and the consequences on [1/2, 9], including the
  balanced Courtade–Kumar inequality, the 13 propositions of `YuQ9/Spec.lean`).
- **Clean rebuild and uniform verification record.** All 656,221 released `.lean` files were compiled from scratch and
  checked with **30 uniform runs** of the elaborated trust gate `YuQ9/Gate.lean` (`BUILD/run_gate.sh`): the backbone
  (run 1) and one standalone run for each of the 29 middle slabs (`slab03` .. `slab31`, runs 2–30). Every run reported
  `YUQ9_GATE: OK` on both `decls` and `modules` scopes, `errors=0 warnings=0`, axioms
  `[Classical.choice, Quot.sound, propext]`, `#yuq9_gate_crosscheck` `PASS`, `#print axioms` exact, and (for all 29
  middle slabs) `#check` matching the 29 hypotheses of `YuQ9.all13Headlines_of_remaining_slabs` (`BUILD/check_assembly.py --lean-check`:
  `29/29`, `ASSEMBLY_CHECK: OK`). Unmodified receipts are in `final/receipts/`; expected lines in
  `final/EXPECTED_GATE_LINES.tsv` (`30/30` byte-identical pass under `BUILD/check_gate_log.py`).
- **Source hygiene and static scan.** All 656,221 released `.lean` files carry the 4-line Apache-2.0 header and passed
  comment-only verification (`records_ok=656221`, `records_failed=0`, `9` reviewed comment-only substitutions across 8
  files) and the static forbidden-token scan (`SCAN SUMMARY: files=656221 violations=0 allowlisted_restricted=0`, with
  `YuQ9/Gate.lean` exempted by SHA-256 `46c3e9e1…3360`). Four files whose working copy had diverged after the original
  campaign (`Slab32SmallBReuse.lean`, `Slab11LowBeta/L788.lean`, `Slab14LowBeta/L795.lean`, `Slab12LowBeta/L1059.lean`)
  were restored from the verified campaign archives prior to packing and verified in the 30 clean-rebuild gate runs.
- **Kit.** Build and gate scripts (`BUILD/`, including `BUILD/MODULE_OPTIONS.tsv`), toolchain and dependency pins
  (`LOCKS/`), slab gate drivers, expected gate lines and unmodified receipts (`final/`), read-only copies of the
  handwritten sources (`browse/`), the independent numerical cross-check (`crosscheck/`), the certificate generators
  (`generators/`), and the documentation: `README.md`, `HOW_TO_VERIFY.md`, `REVIEW_GUIDE.md`,
  `MANUSCRIPT_DEVIATIONS.md`, `SOURCE_COMMENT_NOTES.md`.

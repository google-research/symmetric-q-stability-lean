# How to verify the Lean proof of the symmetric q-stability conjecture on [1/2, 9]

The claim: the 13 propositions of `YuQ9/Spec.lean` (q ∈ [1/2, 9], including the balanced Courtade–Kumar inequality)
and the 9 propositions of `YuHalf/Spec.lean` (q = 1/2) are theorems of Lean 4, proved from Lean's three standard
axioms.

- **Axioms.** Every gated theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`,
  no `native_decide` and no custom axiom. Every numerical certificate is checked by Lean's kernel.
- **Versions.** Lean `v4.33.1` (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Mathlib
  `0df444a360eaa60ab8c11dca51a86af692955474`.
- **Structure of the check.** The 13 `YuQ9.Spec` propositions are assembled compositionally: one theorem,
  `YuQ9.all13Headlines_of_remaining_slabs`, derives all 13 from 29 slab propositions `SlabStrict aₖ bₖ`, and each of
  the 29 is proved as a closed theorem `YuQ9.Interior.slabNN_strict_uncond` (NN = 03, …, 31). These theorems are
  compiled and gated in separate Lean processes, because a single process that loads the whole import closure needs
  more than 220 GiB of memory.
- **Our checks (completed 2026-12-03).**
  - 23 gate runs (the backbone and 22 runs covering the 29 middle slabs): all `YUQ9_GATE: OK`, `errors=0 warnings=0`,
    axioms `[Classical.choice,Quot.sound,propext]`. The records are in `final/receipts/`.
  - The single-term assembly (`YuQ9/GateCheckFull.lean`) was not elaborated.
  - A clean rebuild of the released sources on a compute cluster, re-running all 23 gate runs uniformly with the
    cross-check: TODO(release), in preparation; results will be added.
  - An independent end-to-end run of this kit: TODO(release), not yet run.

## What you need

| item | where |
|---|---|
| this repository | `git clone <REPO_URL>` |
| the release assets of `<RELEASE_TAG>` | the GitHub Release page: `<ASSET_SOURCES_*>` (the complete sources of `QStab`, `YuHalf` and `YuQ9`) and `SHA256SUMS.txt` |
| Lean `v4.33.1` | the official release, installed with `elan` (below) |
| Mathlib `0df444a3…` and its dependencies | fetched with Lake at the revisions pinned in `LOCKS/lake-manifest.json` (below) |

The release assets contain only the project's own sources; Mathlib and its dependencies come from their upstream
repositories through Lake.

## Step 1: read what is claimed (everyone, about one hour)

1. Read [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) §1: the two specification files, reproduced verbatim (copies in
   `browse/YuHalf/Spec.lean` and `browse/YuQ9/Spec.lean`), and the Mathlib definitions they use. Check that they say
   what the paper's Theorems 1.1–1.3 and Corollary 3.6 say (§2 has the dictionary). This is the only part a human
   must check; Lean's kernel checks everything else.
2. Optionally continue with §3–5: the proof architecture, the compositional assembly, and the certificate families
   (checker, soundness theorem, kernel evaluation).
3. Read [`MANUSCRIPT_DEVIATIONS.md`](MANUSCRIPT_DEVIATIONS.md) and [`SOURCE_COMMENT_NOTES.md`](SOURCE_COMMENT_NOTES.md).

## Step 2: check the archived gate records (minutes, any machine with Python 3)

The records of the 23 runs are in `final/receipts/` (host names were replaced by neutral labels; every `YUQ9_GATE`
line is unchanged), and `final/VERIFICATION_RECORD.md` tabulates them together with the edits made to the records.
`BUILD/check_gate_log.py` checks a record: no Lean error, every `YUQ9_GATE` summary `OK` with `errors=0 warnings=0`
and axioms within {propext, Classical.choice, Quot.sound}, every `#print axioms` line and cross-check line consistent
with that, and the summary lines equal to `final/EXPECTED_GATE_LINES.tsv`. For example:

```bash
python3 BUILD/check_gate_log.py final/receipts/gate_NF0_backbone.log --component backbone --expected final/EXPECTED_GATE_LINES.tsv
```

Run it for each component (`backbone`, `slab03` … `slab31`) with its record file, which `final/VERIFICATION_RECORD.md`
lists; every record passes (exit status 0, `"ok": true`).

## Step 3: machine check (Linux x86-64)

**Requirements.**

| resource | need |
|---|---|
| platform | Linux x86-64. The scripts were run on Linux only; on Windows or macOS use a Linux machine or WSL2 |
| RAM | 128 GB for each gate run of a middle slab (one Lean process); the backbone needs much less. The optional single-term route needs more than 220 GiB in one process. TODO(release): reconcile with the measured peak memory in `BUILD/EXPECTED.md` (`run_gate.sh` records it with `/usr/bin/time -v`) |
| disk | each gate run needs only the compiled import closure of its theorems; building all of `YuQ9` (about 185,000 modules) produces several TB. TODO(release): per-run and total numbers, and the unpacked size of `<ASSET_SOURCES_*>` |
| time | the recorded gate runs took from about 11 minutes (slab 04) to about 7 hours (slab 12) of wall time each, after the build (table below). TODO(release): build times |
| software | `git`, `python3`, `sha256sum`, GNU `tar` and the decompressor for the asset format, `curl` or the GitHub CLI `gh`, and `elan` |

- **Memory maps.** A gate run imports up to 185,342 `YuQ9`/`YuHalf`/`QStab` modules (the run for slabs 25–31) in
  addition to Mathlib, and Lean memory-maps imported `.olean` files. This is far above the Linux default
  `vm.max_map_count` (65,530). Raise the limit before building or gating, for example
  `sudo sysctl -w vm.max_map_count=262144` (`build_plain.sh` warns below this value; check with
  `cat /proc/sys/vm/max_map_count`). See `BUILD/EXPECTED.md`.
- **Groupings.** The recorded runs gated slabs 13 and 17 together in one Lean process, and slabs 25–31 together in
  another; the other 20 middle slabs one per process. `run_gate.sh` gates every slab in its own process.

```bash
git clone <REPO_URL> symmetric-q-stability-lean
cd symmetric-q-stability-lean

# release assets -> ./release/  (either with the GitHub CLI ...)
gh release download <RELEASE_TAG> -R <REPO_URL> -D release
# (... or with curl, one asset at a time:
#  mkdir -p release && cd release && curl -fLO <REPO_URL>/releases/download/<RELEASE_TAG>/<asset> && cd ..)
(cd release && sha256sum -c SHA256SUMS.txt)

# sources: unpack into the repository root (-> QStab/ YuHalf/ YuQ9/ YuHalf.lean YuQ9.lean), then check every file
# against the manifest (TODO(release): asset names and the manifest file)
for a in release/<ASSET_SOURCES_*>; do tar -xf "$a"; done
python3 BUILD/verify_sources.py
# optional: confirm that the released sources differ from the verified ones only in comments
python3 tools/verify_comment_only.py          # TODO(release): arguments and expected output

# Lean v4.33.1, the official release (the scripts check the version and commit 819816b2...)
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain leanprover/lean4:v4.33.1
LEAN=$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean

# Mathlib 0df444a3 and its dependencies at the pinned revisions. The repository root holds working copies of
# LOCKS/lean-toolchain, LOCKS/lakefile.toml and LOCKS/lake-manifest.json, so from the root:
lake exe cache get            # clones the packages at the manifest revisions, downloads Mathlib's prebuilt .olean files
PKG=$PWD/.lake/packages
# LOCKS/REBUILD_TRUSTED_BASE.md shows how to check the revisions and the compiled package files against the pins.

# quick test: the statements and the gate (5 modules)
BUILD/build_plain.sh --packages "$PKG" --out out --lean "$LEAN" --target YuQ9.Spec,YuQ9.SpecSanity,YuQ9.Gate

# backbone: Stage H0, exterior, the 8 outer slabs, the sort-hull reduction and the assembly theorem (6,345 modules)
BUILD/build_plain.sh --packages "$PKG" --out out --lean "$LEAN" --target YuQ9.GateCheckBackbone
BUILD/run_gate.sh --component backbone --out out --packages "$PKG" --lean "$LEAN"

# one middle slab (NN = 03 .. 31): build its closure, then gate it
BUILD/build_plain.sh --packages "$PKG" --out out --lean "$LEAN" --target YuQ9.Interior.Slab16Uncond,YuQ9.Gate
BUILD/run_gate.sh --component slab16 --out out --packages "$PKG" --lean "$LEAN"
# ... or all components one after the other (needs every closure built):
BUILD/run_gate.sh --component all --out out --packages "$PKG" --lean "$LEAN"

# the compositional step: the 29 slab statements equal the 29 hypotheses of the assembly theorem
python3 BUILD/check_assembly.py
python3 BUILD/check_assembly.py --lean-check --out out --packages "$PKG" --lean "$LEAN"   # optional, needs the backbone build
```

**The scripts** (all print their full usage with `--help`):

- `BUILD/build_plain.sh --packages PKGDIR --out OUT [--sources SRC] [--lean LEAN] [--jobs N] [--mem-gb M]
  [--target M1,M2 | --libs L1,L2] …` compiles modules with plain `lean` in dependency order into a fresh output root.
  `PKGDIR` is the Mathlib package directory (for example `.lake/packages` after `lake exe cache get`), `SRC` the
  source root (default: the repository root), `--jobs` the number of parallel compiles, `--mem-gb` a budget for the
  sum of their memory estimates, and `--target` restricts the build to the import closure of the given modules. It
  checks the Lean version and commit, and it is restart-safe: rerun the same command after an interruption.
- `BUILD/run_gate.sh --component backbone|slabNN|all --out OUT --packages PKGDIR [--lean LEAN] [--work DIR]` runs the
  gate. For the backbone it re-elaborates `YuQ9/GateCheckBackbone.lean`, so the gate reports
  `module=YuQ9.GateCheckBackbone` as in the record. For a slab it feeds the driver `final/GateSlabNN.lean` to
  `lean --stdin` (so `module=_stdin`, as in the records); the driver imports the slab's modules and `YuQ9.Gate` and
  runs `#check`, `#yuq9_gate_check`, `#yuq9_gate_modules YuQ9 YuHalf QStab`, `#yuq9_gate_crosscheck` and
  `#print axioms` on `YuQ9.Interior.slabNN_strict_uncond`. Each run writes `gate_C.log`, `gate_C.time` and
  `gate_C.check.json` into the work directory (default `./gate_work`) and is checked with `BUILD/check_gate_log.py`.
- `BUILD/check_assembly.py [--sources SRC] [--lean-check --out OUT --packages PKGDIR]` checks, on the sources, that the
  hypotheses of `YuQ9.all13Headlines_of_remaining_slabs` are `h03 … h31` in order, that each has the same statement as
  `YuQ9.Interior.slabNN_strict_uncond` (for example `SlabStrict (151 / 250) (153 / 250)` for slab 16), that the
  intervals chain from 2/5 to 389/500, and that `SlabStrict` names the same constant in both places. With
  `--lean-check` it compiles `final/CheckAssembly.lean` against the backbone build and compares the elaborated
  hypothesis types as well.

**What you should see.**

- **Backbone.** Compiling `YuQ9/GateCheckBackbone.lean` prints (the module lists are abbreviated here):

  ```
  YUQ9_GATE: OK module=YuQ9.GateCheckBackbone scope=decls:YuQ9.yuBalancedCKBounded,YuQ9.yuBalancedCKBoundedEq,YuQ9.yuQHalfToOneBounded,+7 roots=10 n=825566 project=766114 library=59452 axioms=[Classical.choice,Quot.sound,propext] errors=0 warnings=0
  YUQ9_GATE: OK module=YuQ9.GateCheckBackbone scope=modules:YuQ9,YuHalf,QStab(6345) roots=803354 n=855035 project=790034 library=65001 axioms=[Classical.choice,Quot.sound,propext] errors=0 warnings=0
  YUQ9_GATE_TEST: PASS crosscheck scope=decls:YuQ9.yuBalancedCKBounded,YuQ9.yuBalancedCKBoundedEq,YuQ9.yuQHalfToOneBounded,+7 collectAxioms=[Classical.choice,Quot.sound,propext] gate=[Classical.choice,Quot.sound,propext] (equal)
  'YuQ9.yuBalancedCKBounded' depends on axioms: [propext, Classical.choice, Quot.sound]
  ...
  'YuQ9.all13Headlines_of_remaining_slabs' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```

  The 10 roots are the six Stage H0 theorems, `YuQ9.Interior.interiorBoxStrict_of_remaining_slabs`,
  `YuQ9.Interior.monotoneQ9Strict_of_remaining_slabs`, `YuQ9.Reduction.SortHull.stageH1H2_of_monotoneQ9Strict` and
  `YuQ9.all13Headlines_of_remaining_slabs`.

- **A slab** (slab 16 shown):

  ```
  @YuQ9.Interior.slab16_strict_uncond : YuQ9.Interior.SlabStrict (151 / 250) (153 / 250)
  YUQ9_GATE: OK module=_stdin scope=decls:YuQ9.Interior.slab16_strict_uncond roots=1 n=16016573 project=15957772 library=58801 axioms=[Classical.choice,Quot.sound,propext] errors=0 warnings=0
  YUQ9_GATE: OK module=_stdin scope=modules:YuQ9,YuHalf,QStab(108907) roots=16685298 n=16733820 project=16668711 library=65109 axioms=[Classical.choice,Quot.sound,propext] errors=0 warnings=0
  YUQ9_GATE_TEST: PASS crosscheck scope=decls:YuQ9.Interior.slab16_strict_uncond collectAxioms=[Classical.choice,Quot.sound,propext] gate=[Classical.choice,Quot.sound,propext] (equal)
  'YuQ9.Interior.slab16_strict_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```

- **Acceptance** for every run: both `YUQ9_GATE` lines say `OK` with `errors=0 warnings=0` and
  `axioms=[Classical.choice,Quot.sound,propext]`; the cross-check says `PASS … (equal)`; and the printed type has the
  slab's endpoints. A failing gate is a Lean error, so the run also fails. `n` is the number of kernel constants in
  the dependency cone, `project` of them are defined in `QStab`, `YuHalf` or `YuQ9`, and `library` in Lean core or
  Mathlib and its dependencies. For the same sources and the same roots, the declaration-cone counts should be
  reproduced exactly; `run_gate.sh` compares them with `final/EXPECTED_GATE_LINES.tsv` wherever the recorded run had
  the same roots (that is, not for slabs 13, 17 and 25–31, which were gated in groups). The module-scope counts depend
  on which modules the run imports.

**The 23 recorded runs.** The records of the backbone and of 26 of the 29 middle slabs include the type line, the
cross-check and `#print axioms`. The runs for slabs 11, 12 and 15 executed `#yuq9_gate_check` and
`#yuq9_gate_modules` only, so their records contain just the two gate lines; the clean rebuild re-runs all 23
uniformly (TODO(release)).

| run | `SlabStrict` interval | `n` (decls) | `project` (decls) | `library` (decls) | modules in module scope | gate wall time |
|---|---|---:|---:|---:|---:|---:|
| backbone | [3/20, 2/5] ∪ [389/500, 15/16] (outer slabs), exterior, Stage H0, assembly | 825,566 | 766,114 | 59,452 | 6,345 | not recorded |
| slab 03 | [2/5, 93/200] | 2,241,041 | 2,182,240 | 58,801 | 48,630 | 1,290 s |
| slab 04 | [93/200, 99/200] | 1,481,126 | 1,422,325 | 58,801 | 54,372 | 681 s |
| slab 05 | [99/200, 257/500] | 1,858,222 | 1,799,421 | 58,801 | 60,244 | 734 s |
| slab 06 | [257/500, 53/100] | 2,916,306 | 2,857,505 | 58,801 | 63,751 | 989 s |
| slab 07 | [53/100, 271/500] | 6,204,746 | 6,145,945 | 58,801 | 64,716 | 2,049 s |
| slab 08 | [271/500, 137/250] | 4,920,658 | 4,861,857 | 58,801 | 65,539 | 1,819 s |
| slab 09 | [137/250, 139/250] | 6,654,740 | 6,595,939 | 58,801 | 68,192 | 1,864 s |
| slab 10 | [139/250, 141/250] | 10,219,340 | 10,160,539 | 58,801 | 69,967 | 2,539 s |
| slab 11 | [141/250, 143/250] | 20,225,575 | 20,166,774 | 58,801 | 77,593 | 4,524 s |
| slab 12 | [143/250, 29/50] | 40,979,885 | 40,921,084 | 58,801 | 99,134 | 24,919 s |
| slabs 13 + 17 | [29/50, 147/250] and [153/250, 31/50] | 24,563,299 | 24,504,498 | 58,801 | 121,468 | 21,013 s |
| slab 14 | [147/250, 149/250] | 15,500,445 | 15,441,644 | 58,801 | 101,773 | not recorded |
| slab 15 | [149/250, 151/250] | 20,008,156 | 19,949,355 | 58,801 | 109,110 | 11,523 s |
| slab 16 | [151/250, 153/250] | 16,016,573 | 15,957,772 | 58,801 | 108,907 | not recorded |
| slab 18 | [31/50, 629/1000] | 10,287,951 | 10,229,150 | 58,801 | 102,702 | not recorded |
| slab 19 | [629/1000, 637/1000] | 6,147,984 | 6,089,183 | 58,801 | 84,997 | 2,369 s |
| slab 20 | [637/1000, 129/200] | 8,936,655 | 8,877,854 | 58,801 | 102,542 | 4,999 s |
| slab 21 | [129/200, 653/1000] | 4,485,258 | 4,426,457 | 58,801 | 85,286 | 2,017 s |
| slab 22 | [653/1000, 661/1000] | 4,456,775 | 4,397,974 | 58,801 | 89,265 | 3,227 s |
| slab 23 | [661/1000, 669/1000] | 2,926,295 | 2,867,494 | 58,801 | 76,024 | 1,550 s |
| slab 24 | [669/1000, 169/250] | 3,266,685 | 3,207,884 | 58,801 | 81,518 | 1,583 s |
| slabs 25–31 | [169/250, 389/500] (seven slabs: 169/250, 687/1000, 349/500, 71/100, 723/1000, 369/500, 189/250, 389/500) | 16,223,229 | 16,164,428 | 58,801 | 185,342 | not recorded |
| **total** | | **231,346,510** | | | | |

In every run the trusted library constants of the cone include some with `@[extern]` or `@[implemented_by]` (58 and
6 in each slab's declaration cone); the gate reports them and notes that they affect compiled code only. The kernel
never runs compiled code, and no project constant in the checked cones carries either attribute (the gate would
report it as an error).

## Optional: the single-term route (more than 220 GiB of memory)

`YuQ9/Interior/AssemblyUncond.lean` plugs the 29 slab theorems into the assembly, `YuQ9/Headline.lean` states the 13
headline theorems with no hypotheses, and `YuQ9/GateCheckFull.lean` runs the gate, the cross-check and
`#print axioms` on all 13. Building `YuQ9.GateCheckFull` loads the whole import closure into one Lean process, which
needs more than 220 GiB of resident memory. We have not run it. If you do
(`BUILD/build_plain.sh … --target YuQ9.GateCheckFull`), the acceptance criteria are the same as above, for the 13
theorems `YuQ9.yuBalancedCKBounded`, …, `YuQ9.yuQ9Interval19BoundedEq`.

## The trust base

You trust:
- the Lean `v4.33.1` kernel;
- Mathlib `0df444a3…` and its dependencies (fetched by you at the pinned revisions);
- the two specification files `YuHalf/Spec.lean` and `YuQ9/Spec.lean` and the Mathlib definitions they use;
- for the compositional route, the comparison of the 29 slab statements with the 29 hypotheses (`check_assembly.py`;
  29 statements that you can also compare by eye).

All other modules are compiled from source and checked by the kernel and the gate.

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
- **Our checks (clean from-scratch rebuild completed 2026-12-06).**
  - All 656,221 released `.lean` files were compiled from scratch and checked with **30 uniform gate runs** (the
    backbone and one standalone run per middle slab `slab03` .. `slab31`): all `YUQ9_GATE: OK`, `errors=0 warnings=0`,
    axioms `[Classical.choice,Quot.sound,propext]`, `#yuq9_gate_crosscheck` `PASS`, `#print axioms` exact, and all 29
    `#check` lines matching `BUILD/check_assembly.py --lean-check` (`29/29`, `ASSEMBLY_CHECK: OK`). Unmodified records
    are in `final/receipts/`.
  - Static forbidden-token scan across all 656,221 released files: `violations=0`, `allowlisted_restricted=0`.
  - The single-term assembly (`YuQ9/GateCheckFull.lean`) was not elaborated (needs > 220 GiB RAM in one process).

## What you need

| item | where |
|---|---|
| this repository | `git clone https://github.com/google-research/symmetric-q-stability-lean` |
| the release assets of `v1.0.0` | the GitHub Release page: `symmetric-q-stability-lean-sources-v1.0.0.tar.zst.part00` .. `part21` (42 GiB compressed; 656,221 `.lean` files + `SOURCES_MANIFEST.tsv`, 169.7 GiB uncompressed), frozen cross-check bundles, and `SHA256SUMS.txt` |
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

## Step 2: check the clean-rebuild gate records (seconds, any machine with Python 3)

The unmodified records of all 30 uniform runs are in `final/receipts/` (`gate_backbone.log`, `gate_slab03.log` ..
`gate_slab31.log`; zero edited lines and zero host names), and `final/VERIFICATION_RECORD.md` tabulates them.
`BUILD/check_gate_log.py` checks a record: no Lean error, every `YUQ9_GATE` summary `OK` with `errors=0 warnings=0`
and axioms within {propext, Classical.choice, Quot.sound}, every `#print axioms` line and cross-check line consistent
with that, and the summary lines byte-identical to `final/EXPECTED_GATE_LINES.tsv`. For example:

```bash
python3 BUILD/check_gate_log.py final/receipts/gate_backbone.log --component backbone --expected final/EXPECTED_GATE_LINES.tsv
```

Run it for each component (`backbone`, `slab03` … `slab31`) with its record file, which `final/VERIFICATION_RECORD.md`
lists; every record passes (exit status 0, `"ok": true`).

## Step 3: machine check (Linux x86-64)

**Requirements.**

| resource | need |
|---|---|
| platform | Linux x86-64. The scripts were run on Linux only; on Windows or macOS use a Linux machine or WSL2 |
| RAM | 128 GB for the largest middle-slab gate runs (measured peak RSS: `17.1 GiB` for the backbone, `30.9 GiB` for `slab04`, up to `103.0 GiB` for `slab12`; see `final/VERIFICATION_RECORD.md`). The optional single-term route needs more than 220 GiB in one process |
| disk | 42 GiB for the compressed source archive parts, `169.7 GiB` unpacked (`656,221` `.lean` files), `4.1 GB` for the compiled backbone closure, and ~`100–200 GB` per middle-slab closure (building all 656,221 modules simultaneously takes several TB) |
| time | the 30 uniform gate runs took from `10m 06s` (`slab04`) to `4h 06m 13s` (`slab12`) each (`20.56 h` total across all 30 runs; table below), after building the `.olean` closures |
| software | `git`, `python3`, `sha256sum`, GNU `tar`, `zstd` (with `--long=27`), `curl` or the GitHub CLI `gh`, and `elan` |

- **Memory maps.** A uniform middle-slab gate run imports up to `109,110` `YuQ9`/`YuHalf`/`QStab` modules (`slab15`) in
  addition to Mathlib, and Lean memory-maps imported `.olean` files. This is above the Linux default `vm.max_map_count`
  (`65,530`). Raise the limit before building or gating, for example `sudo sysctl -w vm.max_map_count=4194304` and
  `ulimit -n 131072` (`build_plain.sh` warns below `262144`). See `BUILD/EXPECTED.md`.
- **Uniform runs.** `run_gate.sh` gates the backbone and every middle slab (`slab03` .. `slab31`) individually in its
  own Lean process (30 runs total).

```bash
git clone https://github.com/google-research/symmetric-q-stability-lean symmetric-q-stability-lean
cd symmetric-q-stability-lean

# release assets -> ./release/  (either with the GitHub CLI ...)
gh release download v1.0.0 -R google-research/symmetric-q-stability-lean -D release
# (... or with curl, one asset at a time from the v1.0.0 release page)
(cd release && sha256sum -c SHA256SUMS.txt)

# sources: unpack the 22 split parts into the repository root (-> QStab/ YuHalf/ YuQ9/ SOURCES_MANIFEST.tsv),
# then verify all 656,221 files against SOURCES_MANIFEST.tsv:
cat release/symmetric-q-stability-lean-sources-v1.0.0.tar.zst.part* | zstd -d --long=27 -c | tar xf -
python3 BUILD/verify_sources.py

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
  YUQ9_GATE: OK module=YuQ9.GateCheckBackbone scope=decls:YuQ9.yuBalancedCKBounded,YuQ9.yuBalancedCKBoundedEq,YuQ9.yuQHalfToOneBounded,+7 roots=10 n=826783 project=767331 library=59452 axioms=[Classical.choice,Quot.sound,propext] errors=0 warnings=0
  YUQ9_GATE: OK module=YuQ9.GateCheckBackbone scope=modules:YuQ9,YuHalf,QStab(6345) roots=804571 n=856252 project=791251 library=65001 axioms=[Classical.choice,Quot.sound,propext] errors=0 warnings=0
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
  YUQ9_GATE: OK module=_stdin scope=decls:YuQ9.Interior.slab16_strict_uncond roots=1 n=16130654 project=16071853 library=58801 axioms=[Classical.choice,Quot.sound,propext] errors=0 warnings=0
  YUQ9_GATE: OK module=_stdin scope=modules:YuQ9,YuHalf,QStab(108907) roots=16919566 n=16968088 project=16902979 library=65109 axioms=[Classical.choice,Quot.sound,propext] errors=0 warnings=0
  YUQ9_GATE_TEST: PASS crosscheck scope=decls:YuQ9.Interior.slab16_strict_uncond collectAxioms=[Classical.choice,Quot.sound,propext] gate=[Classical.choice,Quot.sound,propext] (equal)
  'YuQ9.Interior.slab16_strict_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```

- **Acceptance** for every run: both `YUQ9_GATE` lines say `OK` with `errors=0 warnings=0` and
  `axioms=[Classical.choice,Quot.sound,propext]`; the cross-check says `PASS … (equal)`; and the printed type has the
  slab's endpoints. A failing gate is a Lean error, so the run also fails. `n` is the number of kernel constants in
  the dependency cone, `project` of them are defined in `QStab`, `YuHalf` or `YuQ9`, and `library` in Lean core or
  Mathlib and its dependencies. When built with `BUILD/MODULE_OPTIONS.tsv`, `run_gate.sh` compares every component
  byte-identically against `final/EXPECTED_GATE_LINES.tsv` (`exact=yes` on all 30 runs). Note that changing
  `Elab.async` affects only compiler-generated auxiliary `_proof_*` declaration counts in `project`, never theorem
  statements, library counts, or axioms.

**The 30 uniform clean-rebuild runs.** Every run below includes the type line (`#check` for all 29 slabs), both
`YUQ9_GATE` scopes, `#yuq9_gate_crosscheck` (`PASS`), and `#print axioms` (`[propext, Classical.choice, Quot.sound]`):

| run | `SlabStrict` interval | `n` (decls) | `project` (decls) | `library` (decls) | modules in module scope | gate wall time | peak RSS |
|---|---|---:|---:|---:|---:|---:|---:|
| backbone | [3/20, 2/5] ∪ [389/500, 15/16] (outer slabs), exterior, Stage H0, assembly | 826,783 | 767,331 | 59,452 | 6,345 | 1,135 s | 17.1 GiB |
| slab 03 | [2/5, 93/200] | 2,250,454 | 2,191,653 | 58,801 | 48,630 | 1,027 s | 46.2 GiB |
| slab 04 | [93/200, 99/200] | 1,500,795 | 1,441,994 | 58,801 | 54,372 | 606 s | 30.9 GiB |
| slab 05 | [99/200, 257/500] | 1,880,868 | 1,822,067 | 58,801 | 60,244 | 790 s | 33.3 GiB |
| slab 06 | [257/500, 53/100] | 2,945,417 | 2,886,616 | 58,801 | 63,751 | 1,125 s | 37.9 GiB |
| slab 07 | [53/100, 271/500] | 6,232,035 | 6,173,234 | 58,801 | 64,716 | 1,386 s | 43.9 GiB |
| slab 08 | [271/500, 137/250] | 4,956,668 | 4,897,867 | 58,801 | 65,539 | 1,672 s | 53.1 GiB |
| slab 09 | [137/250, 139/250] | 6,691,027 | 6,632,226 | 58,801 | 68,192 | 1,497 s | 46.9 GiB |
| slab 10 | [139/250, 141/250] | 10,260,177 | 10,201,376 | 58,801 | 69,967 | 2,198 s | 55.4 GiB |
| slab 11 | [141/250, 143/250] | 20,277,351 | 20,218,550 | 58,801 | 77,593 | 4,169 s | 77.0 GiB |
| slab 12 | [143/250, 29/50] | 41,080,514 | 41,021,713 | 58,801 | 99,134 | 14,773 s | 103.0 GiB |
| slab 13 | [29/50, 147/250] | 19,777,413 | 19,718,612 | 58,801 | 94,620 | 4,657 s | 95.8 GiB |
| slab 14 | [147/250, 149/250] | 15,601,421 | 15,542,620 | 58,801 | 101,773 | 4,544 s | 96.6 GiB |
| slab 15 | [149/250, 151/250] | 20,120,674 | 20,061,873 | 58,801 | 109,110 | 5,183 s | 102.5 GiB |
| slab 16 | [151/250, 153/250] | 16,130,654 | 16,071,853 | 58,801 | 108,907 | 4,610 s | 102.6 GiB |
| slab 17 | [153/250, 31/50] | 5,280,078 | 5,221,277 | 58,801 | 80,494 | 1,816 s | 64.8 GiB |
| slab 18 | [31/50, 629/1000] | 10,405,445 | 10,346,644 | 58,801 | 102,702 | 3,719 s | 91.2 GiB |
| slab 19 | [629/1000, 637/1000] | 6,211,731 | 6,152,930 | 58,801 | 84,997 | 1,794 s | 70.5 GiB |
| slab 20 | [637/1000, 129/200] | 9,068,233 | 9,009,432 | 58,801 | 102,542 | 3,320 s | 95.4 GiB |
| slab 21 | [129/200, 653/1000] | 4,563,443 | 4,504,642 | 58,801 | 85,286 | 1,529 s | 65.9 GiB |
| slab 22 | [653/1000, 661/1000] | 4,533,816 | 4,475,015 | 58,801 | 89,265 | 1,653 s | 63.4 GiB |
| slab 23 | [661/1000, 669/1000] | 2,975,863 | 2,917,062 | 58,801 | 76,024 | 1,103 s | 51.8 GiB |
| slab 24 | [669/1000, 169/250] | 3,328,961 | 3,270,160 | 58,801 | 81,518 | 1,105 s | 51.9 GiB |
| slab 25 | [169/250, 687/1000] | 3,676,368 | 3,617,567 | 58,801 | 81,177 | 1,709 s | 56.2 GiB |
| slab 26 | [687/1000, 349/500] | 3,158,477 | 3,099,676 | 58,801 | 83,063 | 1,380 s | 50.8 GiB |
| slab 27 | [349/500, 71/100] | 2,904,613 | 2,845,812 | 58,801 | 71,017 | 1,248 s | 47.3 GiB |
| slab 28 | [71/100, 723/1000] | 2,771,376 | 2,712,575 | 58,801 | 74,952 | 1,157 s | 45.4 GiB |
| slab 29 | [723/1000, 369/500] | 2,546,106 | 2,487,305 | 58,801 | 72,821 | 1,162 s | 44.3 GiB |
| slab 30 | [369/500, 189/250] | 1,241,721 | 1,182,920 | 58,801 | 50,659 | 662 s | 32.8 GiB |
| slab 31 | [189/250, 389/500] | 2,183,794 | 2,124,993 | 58,801 | 64,444 | 1,306 s | 48.5 GiB |
| **total (30 runs)** | | **235,382,276** | | | | **74,035 s (20.57 h)** | **103.0 GiB max** |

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

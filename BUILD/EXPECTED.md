# EXPECTED results of the build, the gate and the checks

All numbers below were measured on 2026-12-03 with Lean v4.33.1 (commit `819816b2…`), Mathlib `0df444a3…` and the
packages of `LOCKS/lake-manifest.json`, on one Linux build host (64 cores, 117 GB RAM), starting from empty output
directories. Commands are run from the repository root; `PKG` is a `.lake/packages` directory after
`lake exe cache get` (see `LOCKS/REBUILD_TRUSTED_BASE.md`) and `LEAN` the Lean 4.33.1 binary.

## 1. Build (`BUILD/build_plain.sh`)

```bash
BUILD/build_plain.sh --packages PKG --lean LEAN --out out_spec --target YuQ9.Spec,YuQ9.SpecSanity,YuQ9.Gate
BUILD/build_plain.sh --packages PKG --lean LEAN --out out_half --libs QStab,YuHalf
BUILD/build_plain.sh --packages PKG --lean LEAN --out out_bb   --target YuQ9.GateCheckBackbone
```

- Every selected module must compile with rc 0 and no error message; `OUT/.build/summary.json` must show
  `"n_failed": 0` and `"errors": 0`. The acceptance runs also had no warning (`"warnings": 0`, `"sorry_warnings": 0`).
- Each module is compiled with a Lake-format `--setup` file (package `symmetric_q_stability`, the `[leanOptions]` of
  `LOCKS/lakefile.toml`), so the `.olean`/`.ilean` bytes are those `lake build` writes. `--expect results.tsv` compares
  the olean sha256 of a rebuild with an earlier `results.tsv`. Byte equality is a convenience, not the acceptance
  criterion (compile + gate + checks). Release edits that touch comments change olean bytes (positions and doc
  strings are stored), not the checked content.
- `results.tsv` and `summary.json` describe the modules compiled by the last invocation; after a restart,
  `results.partial.tsv` holds all of them.

ACCEPTANCE_BUILD_TABLE

Memory: RSS counts the memory-mapped imports (mostly shared page cache). With `--jobs 46 --mem-gb 100` the scheduler
kept the host below its RAM; use `--mem-gb` about 80% of RAM and `--rss-from <earlier results.tsv>` for tighter
packing. A job starts only while `MemAvailable` stays above `--min-free-gb`. `ulimit -n` 131072 and
`vm.max_map_count` 4194304 were set on the build host; the importing modules here map far fewer files than the
default limits, but the middle-slab gates (section 2) import 10^5 modules.

The middle slabs (`YuQ9.Interior.Slab03Uncond` .. `Slab31Uncond`) and the whole of YuQ9 were built by the campaign on
several machines; their closures are TODO(release: module counts and sizes from SOURCES_MANIFEST.tsv).

## 2. Gate (`BUILD/run_gate.sh`)

```bash
BUILD/run_gate.sh --component backbone --out out_bb --packages PKG --lean LEAN
```

It re-elaborates `YuQ9/GateCheckBackbone.lean` against `out_bb` and checks the plain Lean output with
`BUILD/check_gate_log.py`. Expected: lean rc 0, no error, and these two summary lines, byte for byte (they are the
lines of the archived run `final/receipts/gate_NF0_backbone.log`):

```
YUQ9_GATE: OK module=YuQ9.GateCheckBackbone scope=decls:YuQ9.yuBalancedCKBounded,YuQ9.yuBalancedCKBoundedEq,YuQ9.yuQHalfToOneBounded,+7 roots=10 n=825566 project=766114 library=59452 axioms=[Classical.choice,Quot.sound,propext] errors=0 warnings=0
YUQ9_GATE: OK module=YuQ9.GateCheckBackbone scope=modules:YuQ9,YuHalf,QStab(6345) roots=803354 n=855035 project=790034 library=65001 axioms=[Classical.choice,Quot.sound,propext] errors=0 warnings=0
```

followed by `YUQ9_GATE_TEST: PASS crosscheck ... (equal)` and ten `#print axioms` lines, each
`depends on axioms: [propext, Classical.choice, Quot.sound]`. The script prints `check: PASS`.

ACCEPTANCE_GATE_TABLE

For the middle slabs, `BUILD/run_gate.sh --component slabNN` (NN = 03 .. 31) runs `final/GateSlabNN.lean` and
compares with `final/EXPECTED_GATE_LINES.tsv`: for the 20 slabs whose archived run checked that slab alone, both
summary lines must be reproduced byte for byte; for slabs 13, 17 and 25 .. 31 (archived in combined runs) the run must
pass but the cone sizes are smaller than the combined ones. Each needs the closure of `YuQ9.Interior.SlabNNUncond`
built in OUT. Archived wall times of these runs range from 681 s (slab04) to 24,919 s (slab12); see
`final/VERIFICATION_RECORD.md`. The archived receipts themselves pass the same checker:
`python3 BUILD/check_gate_log.py final/receipts/<file> --component <C> --expected final/EXPECTED_GATE_LINES.tsv`.

## 3. Assembly check (`BUILD/check_assembly.py`)

```bash
python3 BUILD/check_assembly.py                                                  # sources only
python3 BUILD/check_assembly.py --lean-check --out out_bb --packages PKG --lean LEAN
```

Expected output:

```
source check: 29/29 hypotheses identical to the slab statements; chain ok; SlabStrict declarations: ['YuQ9.Interior.SlabStrict']
lean check: 29/29 elaborated hypothesis types equal the source statements; 26/26 equal the archived #check lines
ASSEMBLY_CHECK: OK
```

(the second line only with `--lean-check`; the archived receipts print the type of 26 of the 29 slab theorems).

ACCEPTANCE_ASSEMBLY_NOTE

## 4. Sources (`BUILD/verify_sources.py`)

```bash
python3 BUILD/verify_sources.py                      # against SOURCES_MANIFEST.tsv at the repository root
```

Expected: `VERIFY_SOURCES: OK (N of N manifest files present and matching)` with N the number of rows of
`SOURCES_MANIFEST.tsv` (TODO(release)). For a partial tree (for example only the backbone closure) add `--subset`:
absent files are then allowed, present ones must match.

ACCEPTANCE_SOURCES_NOTE

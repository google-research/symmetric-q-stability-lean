# EXPECTED results of the build, the gate and the checks

All numbers below were measured on 2026-12-04 to 2026-12-06 on a clean from-scratch rebuild of the released v1.0.0
sources (`656,221` `.lean` files) with Lean v4.33.1 (commit `819816b2…`), Mathlib `0df444a3…` and the packages of
`LOCKS/lake-manifest.json`, starting from empty output directories. Commands are run from the repository root; `PKG` is
a `.lake/packages` directory after `lake exe cache get` (see `LOCKS/REBUILD_TRUSTED_BASE.md`) and `LEAN` the Lean
4.33.1 binary.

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

| selection | modules | `n_failed` | `errors` | `warnings` | output size | notes |
|---|---:|---:|---:|---:|---:|---|
| `--target YuQ9.Spec,YuQ9.SpecSanity,YuQ9.Gate` | 5 | 0 | 0 | 0 | < 2 MB | quick smoke test |
| `--libs QStab,YuHalf` | 833 | 0 | 0 | 0 | ~0.2 GB | complete q = 1/2 formalization |
| `--target YuQ9.GateCheckBackbone` | 6,345 | 0 | 0 | 0 | 4.1 GB | backbone closure (Stage H0, exterior, outer slabs, assembly) |
| all 3 libraries (`QStab`, `YuHalf`, `YuQ9`) | 656,221 | 0 | 0 | 0 | multi-TB | rebuilt across a compute cluster; see `BUILD/MODULE_OPTIONS.tsv` |

Memory: RSS counts the memory-mapped imports (mostly shared page cache). With `--jobs 46 --mem-gb 100` the scheduler
kept the host below its RAM; use `--mem-gb` about 80% of RAM and `--rss-from <earlier results.tsv>` for tighter
packing. A job starts only while `MemAvailable` stays above `--min-free-gb`. `ulimit -n` 131072 and
`vm.max_map_count` 4194304 were set on the build host; the importing modules here map far fewer files than the
default limits, but the middle-slab gates (section 2) import 10^5 modules.

The middle slabs (`YuQ9.Interior.Slab03Uncond` .. `Slab31Uncond`) have individual import closures ranging from
`48,630` (`slab03`) to `109,110` (`slab15`) project modules (`656,221` `.lean` files, `182.2 GB` / `169.7 GiB`
uncompressed across the whole tree in `SOURCES_MANIFEST.tsv`). Per-module elaborator options used by the clean rebuild
(`Elab.async=false` on `LowBeta` shards and 167 unsplit `Slab13`/`Slab30` `Poly3D.S#` shards; increased `maxRecDepth`
on large certificate shards and 3 `DataSmoothB` modules) are recorded in `BUILD/MODULE_OPTIONS.tsv`.

## 2. Gate (`BUILD/run_gate.sh`)

```bash
BUILD/run_gate.sh --component backbone --out out_bb --packages PKG --lean LEAN
```

It re-elaborates `YuQ9/GateCheckBackbone.lean` against `out_bb` and checks the plain Lean output with
`BUILD/check_gate_log.py`. Expected: lean rc 0, no error, and these two summary lines, byte for byte (from
`final/receipts/gate_backbone.log`):

```
YUQ9_GATE: OK module=YuQ9.GateCheckBackbone scope=decls:YuQ9.yuBalancedCKBounded,YuQ9.yuBalancedCKBoundedEq,YuQ9.yuQHalfToOneBounded,+7 roots=10 n=826783 project=767331 library=59452 axioms=[Classical.choice,Quot.sound,propext] errors=0 warnings=0
YUQ9_GATE: OK module=YuQ9.GateCheckBackbone scope=modules:YuQ9,YuHalf,QStab(6345) roots=804571 n=856252 project=791251 library=65001 axioms=[Classical.choice,Quot.sound,propext] errors=0 warnings=0
```

followed by `YUQ9_GATE_TEST: PASS crosscheck ... (equal)` and ten `#print axioms` lines, each
`depends on axioms: [propext, Classical.choice, Quot.sound]`. The script prints `check: PASS`.

| component | modules | decls `n` | wall time | peak RSS | receipt |
|---|---:|---:|---:|---:|---|
| `backbone` | 6,345 | 826,783 | 1,135 s | 17.1 GiB | `final/receipts/gate_backbone.log` |
| `slab04` (fastest slab) | 54,372 | 1,500,795 | 606 s | 30.9 GiB | `final/receipts/gate_slab04.log` |
| `slab16` (representative) | 108,907 | 16,130,654 | 4,610 s | 102.6 GiB | `final/receipts/gate_slab16.log` |
| `slab12` (largest slab) | 99,134 | 41,080,514 | 14,773 s | 103.0 GiB | `final/receipts/gate_slab12.log` |
| all 30 runs (`backbone` + `slab03`..`slab31`) | up to 109,110 | 235,382,276 total | 74,034 s (20.56 h) sum | 103.0 GiB max | `final/receipts/gate_*.log` |

For the middle slabs, `BUILD/run_gate.sh --component slabNN` (NN = 03 .. 31) runs `final/GateSlabNN.lean` and
compares with `final/EXPECTED_GATE_LINES.tsv`: all 60 summary lines across all 30 runs have `exact=yes` and match
byte-identically when built with `BUILD/MODULE_OPTIONS.tsv` (changing `Elab.async` affects only compiler-generated
auxiliary `_proof_*` counts in `project`, never theorem statements, library counts, or axioms). Measured wall times
range from `606 s` (`slab04`) to `14,773 s` (`slab12`); full per-slab times and peak RSS are in
`final/VERIFICATION_RECORD.md`. Every receipt in `final/receipts/` passes:
`python3 BUILD/check_gate_log.py final/receipts/gate_<C>.log --component <C> --expected final/EXPECTED_GATE_LINES.tsv`.

## 3. Assembly check (`BUILD/check_assembly.py`)

```bash
python3 BUILD/check_assembly.py                                                  # sources only
python3 BUILD/check_assembly.py --lean-check --out out_bb --packages PKG --lean LEAN
```

Expected output:

```
source check: 29/29 hypotheses identical to the slab statements; chain ok; SlabStrict declarations: ['YuQ9.Interior.SlabStrict']
lean check: 29/29 elaborated hypothesis types equal the source statements; 29/29 equal the archived #check lines
ASSEMBLY_CHECK: OK
```

(the second line only with `--lean-check`; all 29 uniform slab receipts print `#check @YuQ9.Interior.slabNN_strict_uncond`).

Verified on 2026-12-06 against the clean-rebuild backbone build and all 30 uniform receipts (`ASSEMBLY_CHECK: OK`).

## 4. Sources (`BUILD/verify_sources.py`)

```bash
python3 BUILD/verify_sources.py                      # against SOURCES_MANIFEST.tsv at the repository root
```

Expected: `VERIFY_SOURCES: OK (656221 of 656221 manifest files present and matching)` against `SOURCES_MANIFEST.tsv`
(`sha256: 69dcd4b9a4a409b3430463589c8f282a825a1d3a3552ba2607f7eacf7ebd0446`, shipped inside the v1.0.0 source archive).
For a partial tree (for example only the backbone closure) add `--subset`: absent files are then allowed, present ones
must match.

Verified on 2026-12-06 on the complete v1.0.0 source tree (`656,221 / 656,221` matched in 5 min on 16 threads, `0`
absent/mismatched/extra/duplicate).

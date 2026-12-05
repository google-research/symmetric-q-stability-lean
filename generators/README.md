# generators/

These are the Python scripts that produced the machine-generated Lean certificate files of `YuQ9` (the q = 9 part),
plus the `YuHalf` (q = 1/2) generators. The folder also holds the design notes and benchmark reports written while
the generators were developed, and small manifests that list the modules each generator emitted.

None of these scripts is part of the trusted base. Every certificate they emit is a Lean file that the Lean kernel
checks, so a bug in a generator can only make a certificate fail to check. It cannot make a false statement pass.
The scripts are published for transparency and reproducibility.

## Contents

| Files | Role |
|---|---|
| `gen_poly3d_lean.py`, `gen_lowbeta_shards.py`, `gen_poly3d_manifest.py` | 3D positivity shards `YuQ9/Interior/Slab*Poly3D/*` and smooth `low_beta` shards `YuQ9/Interior/Slab*LowBeta/*`, generated from the exact cover `q9_cover.json.gz` |
| `extract_fourier_witnesses.py`, `extract_interior_fourier.py` | Fourier cut certificates (`YuQ9/Exterior/*Fourier*`, `YuQ9/Interior/Fourier/**`) |
| `gen_ell_twopt_lean.py`, `gen_ell_twopt_anchor.py`, `gen_ell_twopt_fast.py`, `gen_ell_twopt_all.py`, `gen_ell_hess_lean.py`, `gen_ell_lorenz.py`, `optimize_ell_summaries.py` | Elliptic-cone (`ell_exp`) anchors: Hessian shards `YuQ9/Ell/Hess/*`, two-point batches `YuQ9/Ell/TwoPtFast/**` and Lorenz bounds |
| `gen_int_assembly.py`, `gen_ext_assembly.py`, `gen_fast_smooth_b.py`, `gen_std_lorenz.py` | Interior and exterior assembly modules, smooth-bridge and standard-Lorenz data shards |
| `gen_claim4_sos.py`, `gen_interior_sos_anchors.py`, `gen_interior_sos_anchors_ends.py` | Exact SOS certificates (Claim 4 anchors, interior SOS anchors) |
| `anchor4d_*.py`, `prototype_*.py`, `sos3d_*.py` | Exploratory audits, prototypes and benchmarks behind the design notes |
| `*_BENCHMARK.md`, `INTERIOR_SOS_DESIGN.md` | Design notes and benchmark reports |
| `ell_*_manifest.json`, `ell_*_{data_files,umbrellas,shards,...}.txt`, `smooth_bridge_*.txt`, `poly3d_local_audit.json` | Lists of the modules that the generators emitted (outputs, kept for cross-reference) |
| `ball96_sim.py`, `c24_sim.py`, `eval_sim.py`, `export_certs.py`, `gen_ytable.py`, `reformat_trees.py` | `YuHalf` (q = 1/2) generators: bit-exact Python mirrors of the `YuHalf/Cert/*Eval.lean` evaluators, plus the exporters of the `YuHalf/Cert/Data/*` certificates |

Some `QStab` module docstrings cite generator scripts under `scratch/` (for example `scratch/cb1b/gen.py`). Those
scripts were never part of a tracked tree and are not included.

## Running

Requirements: Python 3.11 or newer, [`python-flint`](https://pypi.org/project/python-flint/) (tested with 0.9.0),
`numpy`, `scipy` and, for the SOS prototypes, `cvxpy`. Scripts that compile Lean call Lean v4.33.1 at the standard
elan location `~/.elan/toolchains/leanprover--lean4---v4.33.1/`.

The scripts assume they run from this repository, with `generators/` directly below the repository root (the
directory that contains `QStab/`, `YuHalf/` and `YuQ9/`). Several q = 9 generators read the frozen q = 9 cross-check
bundle at `refs/q9_audit_bundle/`, as the development tree did. To provide it:

```bash
mkdir -p refs
ln -s ../crosscheck/q9_audit_bundle refs/q9_audit_bundle
# then download q9_cover.json.gz (release asset) into crosscheck/q9_audit_bundle/
```

Scratch outputs go to `scratch/`, an untracked working directory at the repository root.

## Differences from the development tree

The files are the development versions, with these changes:

* A two-line license header (`Copyright 2026 Google LLC`, then the standard Apache-2.0 license notice on one line)
  after the shebang line, if any. Line numbers in Python and shell files are therefore shifted by 2.
* Absolute workstation paths are replaced by paths derived from the script location: the repository root,
  `refs/q9_audit_bundle`, `scratch/` and the repository's `.lake` directories. The standard elan toolchain
  location replaces the workstation one.
* Mentions of internal compute infrastructure and workstation host names are removed from comments, docstrings
  and help strings. In `gen_ell_hess_lean.py` one command-line option and its function were renamed for the same
  reason; they are now `--emit-all-shards` and `emit_all_shards`.
* Not included: Python bytecode caches; two internal operations documents (a cluster job plan and a
  workstation-specific recipe); one cluster staging list of `.olean` files; and the 135 per-anchor manifests of
  `ell48_manifests/` (41 MB of generated module lists, outputs only). Those manifests are available as the release
  asset `generator-manifests-ell48.tar.zst` (about 0.7 MB).

No numerical constant, algorithm or emitted Lean text was changed.

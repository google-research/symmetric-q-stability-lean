# crosscheck/

These are two independent Python cross-checks of the mathematics. They are **not** part of the Lean trusted base,
because the Lean kernel checks the formal proof on its own (see `HOW_TO_VERIFY.md`). They are the computer-assisted
certificates of the companion paper, published so that the numbers can be reproduced without Lean.

| Directory | What it checks | Frozen release asset |
|---|---|---|
| `q9_audit_bundle/` | Zero-float audit bundle for Yu's symmetric q-stability conjecture at q ∈ [2, 9] (bundle v1.0 cited in the paper) | `q9_audit_bundle_v1.0` (all files byte-identical, including `q9_cover.json.gz`) |
| `qhalf/` | 96-bit zero-float `flint.arb` certificate for the q = 1/2 conjecture on ρ ∈ [0.90, 1] | `yu_gm_090_1_bundle` (certificate, its README, proof `.tex`/`.pdf`, `SHA256SUMS.txt`) |

`check_frozen_equivalence.py` proves that the in-repository copies differ from the frozen bundles only by license
headers (details below):

```bash
python3 crosscheck/check_frozen_equivalence.py     # prints RESULT: OK
```

## q9_audit_bundle/

**Requirements.** Python 3.11 or newer and [`python-flint`](https://pypi.org/project/python-flint/), tested with
0.9.0, for `flint.arb` ball arithmetic. Optionally `gcc` and the GMP runtime `libgmp.so.10`, which provide an
on-demand C accelerator (`bnb_gmp.c` is compiled at run time; no GMP headers are needed). Without them the bundle
falls back to the pure-Python reference kernel. Linux x86-64 with many cores is recommended.

**Data.** Download `q9_cover.json.gz` (66 MB; the exact 37-slab 3D cover) from the release assets into
`crosscheck/q9_audit_bundle/`, then check the manifest:

```bash
cd crosscheck/q9_audit_bundle
sha256sum -c SHA256SUMS            # every line must be OK (q9_cover.json.gz included)
```

**Tier 1 audit** (about 10 to 15 minutes on a multi-core machine; it refuses `python3 -O` and leaves all files
untouched):

```bash
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 \
  python3 run_fast_adversarial_audit.py --workers 32
```

The bundle's own `README.md` is reproduced unchanged from v1.0. It documents the individual Tier 1 steps and the
Tier 2 full replay: about 3.4 h for the 3D leaf replay (`certify_q9.py --workers N`) and about 34 h for the 4D anchor
re-certification (`certify_q9.py --recertify-anchors`).

**Frozen v1.0 bundle.** The paper cites the bundle by the sha256 of its manifest `SHA256SUMS`:
`c0cd4cbfd4808cc601f33c6cbd073fa95acb0ff978f2d449b32331df4444f07f`. The frozen bundle (the manifest plus the 84 files
it lists) is published **byte-identical** as a release asset. To check it after unpacking:

```bash
sha256sum SHA256SUMS      # must print c0cd4cbf...f07f
sha256sum -c SHA256SUMS
```

**How this directory differs from the frozen v1.0 bundle.** The files are compared against `SHA256SUMS.v1.0`, a
byte-identical copy of the frozen manifest.

| Files | Difference | Why |
|---|---|---|
| 61 files: `anchors/*.json`, the other `*.json`, `README.md`, `q9_proof.tex`, `q9_proof.pdf`, `base_modules/stein_minorants.json` | none (byte-identical) | |
| 21 Python modules (9 top level and 12 in `base_modules/`) | a 2-line license header (`# Copyright 2026 Google LLC`, then the standard Apache-2.0 license notice on one line) at the top; nothing else changed, and line numbers shift by 2 | open-source license header requirement |
| `bnb_gmp.c` | a 2-line license header (`/* Copyright 2026 Google LLC */`, then the standard Apache-2.0 license notice on one line as a `/* ... */` comment) at the top. Its sha256 therefore differs from the `f255aede...` quoted in the bundle README and in `full_replay_audit.json`, which refer to the frozen file. The accelerator names its compiled library after the hash of the source it actually compiles | license header |
| `q9_cover.json.gz` | not in git | 66 MB; published unchanged as a release asset |
| `SHA256SUMS` | regenerated for this directory: same file list and order. Hashes changed only for the 22 headered files; `q9_cover.json.gz` keeps its frozen hash | so that `sha256sum -c SHA256SUMS` and `run_fast_adversarial_audit.py` (Stage 1) work on this copy |
| `SHA256SUMS.v1.0` | added; byte-identical to the frozen `SHA256SUMS` | to tie this copy to the digest cited in the paper |

The frozen bundle had no Python bytecode caches in its manifest, and none are included here.

## qhalf/

`cert_yu_gm_arb.py` is the standalone 96-bit zero-float certificate for Yu's symmetric q = 1/2 Boolean
noise-stability conjecture on ρ ∈ [0.90, 1]. It uses Python with `python-flint` (`flint.arb`, `ctx.prec = 96`), has
no data files, and its built-in AST audit rejects floats, disallowed imports and hard-coded home paths.

```bash
python3 crosscheck/qhalf/cert_yu_gm_arb.py --workers 28    # about 30 s on 28-32 cores; --workers 1 takes about 5 min
```

**Frozen file.** The certificate as cited has sha256
`d189228cc60213b6301e4e5cbe21208c47b88695d6deabd0ac1935c93c38fe64`. It is published byte-identical, together with its
README, proof (`.tex`/`.pdf`) and `SHA256SUMS.txt`, as a release asset. The copy here differs only by the 2-line
license header after the shebang line. Line numbers are therefore shifted by 2 relative to the line references in
the frozen README, and the `[AST]` stage reports 2,076 lines instead of 2,074.

## Third-party components

None are redistributed here. The code depends at run time on `python-flint` (MIT license; its wheels bundle FLINT,
LGPL-3.0-or-later), on GMP (LGPL-3.0-or-later or GPL-2.0-or-later, loaded dynamically and only if present) and on GCC.
Users install all of them separately.

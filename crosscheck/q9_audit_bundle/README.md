# Self-Contained Zero-Float Audit Bundle: Conjecture 1.4 (Symmetric $q$-Stability) for $q \in [2, 9]$

This self-contained, zero-dependency-leakage bundle certifies Lei Yu's symmetric $q$-stability conjecture (arXiv:2410.10147, Conjecture 1.4) for every exponent $q \in [2, 9]$, every finite dimension $n \ge 1$, and every noise correlation $\rho \in [0, 1]$:

$$\mathbb{E}\!\left[S_q(T_\rho f)\right] \le S_q(\rho), \qquad S_q(t) := \left(\frac{1+t}{2}\right)^q + \left(\frac{1-t}{2}\right)^q$$

for all balanced Boolean functions $f : \{-1, 1\}^n \to \{-1, 1\}$.

**Self-containedness guarantees:**
- **Zero Hellinger conjectures & zero unused affine-Khintchine slots:** Biased and balanced Hellinger rows (`lam[38]`, `lam[39]`, `lam[67]`) and unused affine-Khintchine slots (`lam[69..75]`) are identically zero on every leaf and hard-banned (`ArithmeticError`) in `exact_q9.py`, `verify_exterior_q9.py`, and `certify_q9.py`.
- **Zero external $q \le 8$ bundle dependencies:** Banked $q=7,8$ rows (`lam[68]`, `lam[97]`) are identically zero and hard-banned in `exact_q9.py`, `verify_exterior_q9.py`, and `certify_q9.py`. All five exterior $q = 9$ claims of Lemma 1.2(3) are proved in Appendix A of `q9_proof.tex` and independently certified in zero-float arithmetic by `verify_exterior_q9.py` (using only Bonami--Beckner hypercontractivity, Peano--Stein--Fejér bounds, two zero-Hellinger section subcovers, 21 of the 50 `ell_exp` anchors — Tier-1 validated by default, full 4D replay via Tier-2 `--recertify-anchors` — and the Lean-4 verified Courtade--Kumar theorem, arXiv:2609.24931).
- **Zero-float trusted kernel & `-O` refusal:** All 21 active Python modules (9 top-level + 12 in `base_modules/`) refuse `python3 -O`, replace bare `assert`s with explicit `ArithmeticError`/`ValueError` checks, reject floating-point JSON literals via `parse_float` across all certified covers, `exterior_q9_certs.json`, `stein_minorants.json`, and all `base_modules` CLIs (while anchor JSONs retain 4 non-certified diagnostic/timing floats and strictly enforce `_q_exact`/`_is_exact_int` on every mathematical field), and resolve all paths relative to `Path(__file__).resolve()`. (`base_modules/` vendors the exact 13 transitive Base97 dependency files, and `certify_q9.py` / `audit_bnb_parity.py` read `q9_cover.json.gz` transparently via stdlib `gzip`.)

---

## Two-Tier Adversarial Audit Protocol

> **Auditors / External Models:** Start with **Tier 1** (`~10–15 min` on a multi-core machine). It exercises the entire mathematical, exterior, structural, falsification, boundary/tightest-leaf, and backend-parity attack surface without blocking for the ~3.4-hour full 3D leaf replay or the ~33.75-hour full 4D anchor re-certification. Run **Tier 2** when you want an independent 100% 3D leaf-by-leaf BnB replay and/or independent 4D anchor re-certification.

### Tier 1 — Fast Full-Surface Adversarial Audit (`~10–15 min`)

Run the single automated runner (refuses `-O`, leaves all bundle files untouched):

```bash
sha256sum -c SHA256SUMS
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 \
  PYTHONDONTWRITEBYTECODE=1 python3 run_fast_adversarial_audit.py --workers 32
```

Or execute each Tier-1 check individually:

```bash
# 1. Verify bundle integrity (every file hashed in SHA256SUMS, consistent with full_replay_audit.json):
sha256sum -c SHA256SUMS

# 2. Confirm assert-stripped (-O) execution is strictly refused across all 21 active Python modules:
python3 -O certify_q9.py
python3 -O verify_exterior_q9.py

# 3. Structural, exterior & anchor Tier-1 audit (~60-90s):
#    Audits all analytic constants, runs verify_exterior_q9.py (all 5 Lemma 1.2(3) exterior claims
#    including both zero-Hellinger subcovers), verifies the exact gap-free/overlap-free 3D rational
#    partition of all 37 slabs / 276,778 leaves, and runs Tier-1 anchor verification (metadata,
#    slab consistency, exact r_sb_hi == r_sb_hi_q < 1, exact global_hess binding, and exact 2D
#    global Hessian + Sheppard--Borell cutoff in flint.arb; full 4D anchor replay is Tier 2 via
#    --recertify-anchors).
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 \
  python3 certify_q9.py --structure-only --workers 32

# 4. Negative-control falsification suite & exact rational Boolean spot-checks under BOTH backends
#    (includes Base97 falsify=True hooks, verify_exterior_q9 --falsify, hard-banned rows 38/39/67/68/69..75/97,
#    forged global_hess/r_sb_hi, root + internal partition gap/overlap/seam/float tampers, all 6 exclusion
#    classes, and non-odd n=6 monotone Boolean check):
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 python3 certify_q9.py --falsify --workers 32
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 python3 certify_q9.py --falsify --reference --workers 32

# 5. Targeted pure-Python (--reference) adversarial leaf replay (handled automatically by
#    run_fast_adversarial_audit.py):
#    - Verifies 0 certified leaves use forbidden rows (38, 39, 67, 68, 69..75, 97).
#    - Full strict pure-Python (--reference) BnB replay of the 50 tightest-gap leaves recorded in
#      full_replay_audit.json (asserting exact bit-for-bit match to global worst gap), all 3 W_even
#      leaves, extreme boundary/corner/anchor-seam leaves (B -> 0 and nearest-neighbor seams around
#      B = 1/16, 1/10; V -> 0; R -> 3/20, 15/16; anchor seams), plus a stratified sample across all
#      37 slabs, all certified regimes (w1d_tilt=0..4, exp_y, erf_lin, Borell radicals, ep3), and all
#      6 exclusion classes.

# 6. Two-sided C/GMP vs pure-Python differential parity (write to /tmp to avoid mutating tracked files):
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 \
  python3 audit_bnb_parity.py --n-valid 60 --n-tampered 20 --workers 32 --out /tmp/fast_parity.json
```

### Tier 2 — Optional Full 100% 3D Leaf Replay & 4D Anchor Re-Certification

```bash
# Single-host full standalone 3D replay (exterior + 50 anchor metadata/2D-Hessian + 37 slabs / 276,778 leaves, ~3.4 h):
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 \
  python3 certify_q9.py --workers 60 --out /tmp/my_full_replay_audit.json

# Multi-machine deterministic sharded 3D replay (e.g., run k = 1..8 in parallel across 8 hosts):
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 \
  python3 certify_q9.py --shard 1/8 --workers 56 --out /tmp/shard_1_of_8.json

# Optional: full 4D global subsolution re-certification of all 50 ell_exp anchors on [0, 1]^4
# (476,785,682 flint.arb boxes total; shardable across hosts via --anchor-shard i/N, which exits
# cleanly after anchor sharding without re-running the 3D interior cover; --max-wall-slab 0 is
# unbounded by default, and --max-bisect-depth defaults to 6):
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 \
  python3 certify_q9.py --recertify-anchors --anchor-shard 1/10 --max-wall-slab 0 --workers 56

# Optional: strict pure-Python --reference replay (all slabs or selected slabs, e.g. 0..3,33..36):
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 \
  python3 certify_q9.py --reference --slabs 0,1,2,3,33,34,35,36 --workers 56 --out /tmp/ref_older8.json
```

---

## Bundle Layout (Zero Redundancy, Zero External Paths)

- `q9_proof.tex` / `q9_proof.pdf`: Complete mathematical manuscript detailing all exterior reductions (Appendix A), active Base97 rows (Appendix B), all 5 Fourier--Khintchine & tilted engines (Appendix C), elliptic-cone subsolution & second-order supermodular $U_{b,1}$ corner-plane solver (Appendix D), and synchronized verification statistics.
- `run_fast_adversarial_audit.py`: Automated Tier-1 fast adversarial audit runner (refuses `-O`, zero bundle mutation).
- `certify_q9.py`: Standalone zero-float verifier (refuses `-O`, rejects JSON floats on covers, reads `q9_cover.json.gz` or `q9_cover.json` transparently). Runs `verify_exterior_q9.py`, Tier-1 verification of all 50 `ell_exp` anchors, pre-computes all 102,635 unique Lorenz bounds before `fork()`, verifies exact gap-free 3D partition, groups leaves atomically by $(B, V)$ (6,783 groups), records `"anchors_4d_recertified"`, `"anchor_shard"`, and phase sub-timings in `--out`, and supports `--falsify`, `--reference`, `--structure-only`, `--recertify-anchors [--anchor-shard i/N] [--max-wall-slab S] [--max-bisect-depth D]`, `--shard k/N`, `--slabs`, and `--out`.
- `verify_exterior_q9.py` + `exterior_q9_certs.json` + `exterior_w1_mid_cover.json` (`257` leaves) + `exterior_high_rho_cover.json` (`1,717` leaves): Self-contained zero-float, zero-Hellinger, zero-Row-97 verifier for all five exterior $q = 9$ claims of Lemma 1.2(3).
- `exact_q9.py`: Zero-float exact rational + `flint.arb` single-box verifier (`verify(cert)`), hard-banning `lam[38, 39, 67, 68, 69..75, 97]`.
- `exact_fourier_w1d.py`: Zero-float `flint.arb` certifier for the Gaussian-smoothed Fourier--Khintchine theorem, `NEW_c`, `cos2pi`, 2D sub-cell tilted envelopes, and `w1d_tilt=4` 2-point Neyman--Pearson $\Phi_{\mu,\Delta,\tau}$ + $S_4$-Lagrange dual.
- `certify_phi_ell_global.py` / `certify_phi_subsolution.py`: Zero-float `flint.arb` global 4D certifiers for the closed-form elliptic-cone 2-point subsolution $\tilde\Phi_r$ and second-order separately-convex + supermodular box-uniform/separable Lorenz tail bounds (unused legacy `certify_phi_global.py` / `certify_phi_mix_global.py` have been removed).
- `bnb_gmp.c` (`412` total / `382` non-blank lines) / `bnb_gmp_loader.py` (`335` total / `292` non-blank lines): Optional zero-float C/GMP pure-integer accelerator scoped strictly to the non-radical (`not has_rad`) BnB path. Compiled on demand from source against `libgmp.so.10` into a `0o700` temp cache directory verified via `lstat` (non-symlink, owner UID, no group/other write bits; no `gmp.h` or prebuilt `.so` required) with compile-time `_Static_assert` ABI checks, runtime `__gmp_bits_per_limb` check, `size_t`/`INT_MAX` overflow guards, startup 160-bit ABI + positive/negative-vertex/split self-tests, and automatic fallback to strict pure Python (`--reference` across all parent and worker processes including non-`fork` start methods, or whenever `maxd > 63`).
- `audit_bnb_parity.py`: Reproducible two-sided differential parity audit between C/GMP and strict pure-Python `--reference` (separating genuine `bnb_gmp.c` nodes from `C.positive` and radical-fallback nodes, plus diverse `lorenz_w`/`lorenz_tau`/`lam_active` tampers).
- `base_modules/`: Exact 13 vendored transitive Base97 dependency files (`accelerate_exact.py`, `exact_advanced.py`, `exact_biased.py`, `exact_coupled.py`, `exact_enhanced.py`, `exact_envelope.py`, `exact_full.py`, `exact_quadratic.py`, `exact_refined.py`, `exact_stein97.py`, `island_exclusion.py`, `stein_kernel.py`, `stein_minorants.json`).
- `anchors/phi_ell_cert_r*.json`: Exact 50 independently certified `ell_exp` anchor certificates (`31` ladder + `19` midpoint; `476,785,682` total 4D `flint.arb` boxes, `left = 0`).
- `q9_cover.json.gz`: Gzipped exact 37-slab gap-free 3D cover (`64 MB` compressed / `581.77 MB` raw; zero Hellinger rows, zero Rows `68..75, 97`).
- `full_replay_audit.json`, `delta_verification_audit.json`, `backend_parity_audit.json`, `reference_older8_audit.json`: Machine-generated verification records (`full_replay_audit.json` and `backend_parity_audit.json` are generated directly on the final frozen shipped code and `q9_cover.json.gz` with `bnb_gmp.c` SHA-256 `f255aede...`; `delta_verification_audit.json` and `reference_older8_audit.json` preserve the post-patch delta and outer-8-slab `--reference` provenance records).
- `SHA256SUMS`: SHA-256 manifest covering every file in this bundle.

**Requirements:** Python 3.11+ with `python-flint` (`flint.arb`); optional `gcc` + `libgmp.so.10` for the on-demand C/GMP non-radical accelerator (falls back automatically to pure Python if absent).

---

## Synchronized Certificate Summary

*(Populated verbatim from `full_replay_audit.json`, `delta_verification_audit.json`, `backend_parity_audit.json`, and `reference_older8_audit.json`)*

- **Slabs:** 37 contiguous rational slabs covering $[3/20, 15/16] \times [0, 15/16] \times [0, 29/32]$ (`263,006` binary splits, `0` gaps, `0` overlaps, `0` pending)
- **Certified `ell_exp` anchors:** 50 (`31` primary ladder anchors over $r \in [93/200, 41/50]$ + `19` midpoint anchors; `476,785,682` total 4D `flint.arb` boxes; Tier-1 metadata + 2D global Hessian + cutoff checked in `certify_q9.py`, full 4D replay via `--recertify-anchors`)
- **Total leaves:** `276,778` (`6,783` unique atomic $(B, V)$ groups; `102,635` unique Lorenz bounds precomputed before `fork()`)
- **Certified dual boxes:** `256,160` (`245,844` Lorenz, `25,717` low-$\beta$ `exp_y`/`erf_lin`, `3` $W_{\mathrm{even}}$, `490` Borell $\sqrt{\cdot}$-RHC radical, **`0` forbidden Hellinger / Rows `68..75` / Row `97`**, `223,091` tilted Fourier: `w1d_tilt` 0=`33,069`, 1=`618`, 2=`3,136`, 3=`102,293`, 4=`117,044`)
- **Analytic exclusions:** `20,618` (`fourier_w1d`: `6,158`, `w1_range`: `5,609`, `refined`: `4,075`, `stein97`: `2,399`, `source_parseval`: `1,468`, `island_khintchine`: `909`)
- **Worst certified expectation gap (`full_replay_audit.json`, Leaf `#174553`):** `-386636409422897669086986693317674276566227 / 147083960950218502963200000000000000000000000000` ($\approx -2.628678 \times 10^{-6} < 0$)
- **Full standalone frozen-kernel replay wall time (`full_replay_audit.json`, 60 workers, C/GMP `f255aede` + dedup, Tier-1 anchor check):** `12,150.20 s` (`3.38 h`; persisted phase sub-timings: `7.37 s` for 50 anchors Tier-1, `42.66 s` for self-contained exterior Lemma 1.2(3), `92.54 s` for `102,635` unique zero-float `arb` Lorenz bounds, and `11,943.97 s` leaf replay)
- **Exterior $q=9$ proof (`verify_exterior_q9.py`):** 100% zero-float, zero-Hellinger, zero-Row-97 (`257` + `1,717` subcover leaves + `10` Courtade--Kumar intervals + `78` scalar/near-dictator boxes; `--falsify` 11/11 rejected)
- **Delta verification (`delta_verification_audit.json`):** All `2,242` Hellinger (`610`) + Row 97 (`1,434`) + `C2` (`198`) leaves repaired across all 37 slabs into `2,676` replacement leaves (`2,650` certified + `26` excluded) and 100% independently verified under BOTH C/GMP and strict `--reference` (`0` mismatches, worst repaired gap `-2.493697e-04`)
- **Two-sided C/GMP parity (`backend_parity_audit.json`, 56 workers, `q9_cover.json.gz`, `bnb_gmp.c` `f255aede`, `970.04 s`):** `401/401` valid leaves (`3,061,300` BnB nodes total: `2,468,607` genuine `bnb_gmp.c` + `27,995` non-radical `C.positive` + `564,698` Borell-radical fallback; `0` mismatches; `2.19x` non-radical / `2.21x` `gmp`-active speedup), `80/80` fixed $h_0 - 10^{-4}$ tampers (`2` rejected, `0` mismatches), `80/80` `--reference`-calibrated barely-failing BnB rejections (`68` non-radical / `66` genuinely rejected inside `bnb_gmp.c`; `74` `negative vertex`, `6` `subdivision limit`; `0` mismatches), `12/12` diverse `lorenz_w/2`/`lorenz_tau_up`/`lam_active/2` tampers (`12` rejected / `8` genuine `bnb_gmp.c`, `0` mismatches), `--falsify` passed under both backends
- **Pure-Python `--reference` provenance (`reference_older8_audit.json` + `delta_verification_audit.json`):** `2,676 / 2,676` newly repaired leaves verified under strict `--reference`, plus pre-repair `reference_older8_audit.json` covering the 8 older slabs (`0..3, 33..36`, `26,504` leaves, worst gap `-6.324616e-04`)

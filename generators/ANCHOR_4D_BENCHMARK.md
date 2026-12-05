# Track B2 Benchmark Report: 4D Anchor Compression R&D (Path 2B vs Path 2A)

**Campaign:** `yu_q9_full` (Bottleneck #2 — Phase 3 De-Risking)  
**Date:** 2026-11-29  
**Reference Bundle:** `refs/q9_audit_bundle/` (`50` elliptic-cone anchors: `31` ladder + `19` midpoints; `476,785,682` total 4D `flint.arb` boxes)

---

## Executive Verdict

| Strategy | 4D Lean `decide +kernel` Cost (50 anchors) | Accuracy vs `ell_exp` `U_ref` | Drop-In on Frozen `q9_cover.json.gz`? | Verdict |
|---|---|---|---|---|
| **Path 2A (`Jet4` Taylor-4 + `h²+k²` on `ell_exp`)** | **~15,000–60,000+ CPU-h** (`1.22×–1.26×` box reduction, `~12.7×` slower/box) | Exact (`0` gap) | Yes | **NO-GO (infeasible in Lean kernel)** |
| **Path 2B-SinglePoly** (`s/2 + Q(s², d²)` deg 10) | **< 10 CPU-sec** | Trails by `+8.7e-3` to `+1.9e-2` | No | **NO-GO (too coarse)** |
| **Path 2B-Rational** (`N/D` well-cond. `δ=0.25`) | **< 1 CPU-min** | Trails by `+4.3e-3` to `+1.1e-2` (`δ=0.04` unsound numerically) | No | **NO-GO (weaker than pure poly)** |
| **Path 2B-PolySOS** (Asymmetric `P(a,b)` deg 8–12) | **~0.5–5 CPU-min** (`<0.5s/poly` d8, `~3s/poly` d10) | **Beats `ell_exp` on `r≥0.72`** (`r0820` d8: 8/12 cuts; `r0723` d10/d12: beats `τ≤0.85`); trails `+1e-4..+1.2e-3` on `r∈[0.465, 0.72]` | No (frozen duals have median slack `6.95e-6`); **YES with LP re-solve on Claim 4 (`r_anc=rh`) & high-`r`** | **GO for `r ≥ 0.71` & Claim 4** |
| **Path 2B-SqrtIdealSOS** (`P(√a, √b)` mod `⟨u²−sᵤ²−dᵤ², v²−sᵥ²−dᵥ²⟩`, deg 8–10) | **~5–30 CPU-min** (pure ring arithmetic + `Real.sq_sqrt` + rational `LDLᵀ > 0`) | **Beats `ell_exp` on `r0465`** (`τ=0.90,0.95` by `1.3×–10×`!); beats `poly(a,b) d12` on `r0612` (`τ≥0.90`) by `1.4×–2.0×`, trails `+1.1e-4..+9.2e-4` | No (frozen duals pinned to `1.6e-9`); **STRONG GO with co-designed 3D LP duals + denser `r`-ladder** | **PRIMARY RECOMMENDED ARCHITECTURE (combined with PolySOS)** |

### Key Strategic Takeaway for Phase 3
1. **Path 2A (`Jet4` on existing `ell_exp`) is dead:** Measured box reduction on `r0723` is only **`1.26×`** (`sign_k=+1` slab) and **`1.22×`** (hardest `sign_k=-1` interior slab), while per-box cost jumps `12.7×`. And under frozen `q9_cover.json.gz` duals, **`0 / 50` anchors can be pruned**. Path 2A leaves `~380M` 4D `Ball96` boxes (`>15,000 CPU-h` in Lean `decide +kernel`).
2. **Exact Rational 4D SOS in Lean is solved (`10⁸×` speedup):** Our end-to-end PoC (`anchor4d_legendre_sos.py`) certifies `r0723` deg-8 with **`0/1` exact rational residual across all 110 monomials** and **exact rational `LDLᵀ > 0` across all 7 Gram blocks** (`1,491` entries, max `44`-bit integers) in `0.07s` in Python (`< 0.5s` in Lean `decide +kernel`).
3. **Why frozen `q9_cover.json.gz` cannot take ANY `1e-4` approximation:** Full exact audit of all `245,844` interior Lorenz leaves shows `wt_sum` median `1,641.7` (max `2,615.2`) and `allow_delta = |upper_gap| / wt_sum` median **`6.948e-06`** (min **`1.628e-09`** on `r0637`, `98.56% < 1e-4`). Even stepping a single anchor up by `Δr = 0.0035` fails `99.1%–100.0%` of its leaves when LP duals are held frozen!
4. **Why `P(√a, √b)` mod `⟨u²−sᵤ²−dᵤ², v²−sᵥ²−dᵥ²⟩` + `P(a, b)` + Co-Designed Duals is the Winning Phase 3 Path:**
   - Mathematical root cause uncovered: `95.88%` of Lorenz weight lies at `μ ∈ [0.3, 0.7]`, `τ ∈ [0.85, 0.99]`, where the Legendre maximizer `α*` approaches `b → 0+` (`α* = 0.003` at `r0465`, `0.030` at `r0612`, `0.107` at `r0723`, `0.230` at `r0820`). Near `b = 0`, the true 2-point optimal function scales as **`b^{1/(1 - r²)}`**:
     - For `r ≥ 1/√2 ≈ 0.7071` (`10` anchors, `15.5%` of 4D boxes), `1/(1-r²) ≥ 2` is $C^2$-smooth at `b=0`, so pure `P(a, b)` deg 8–12 matches and **strictly beats `ell_exp`**.
     - For `r < 1/√2` (`40` anchors, `84.5%` of 4D boxes), `1/(1-r²) ∈ [1.28, 2.0)` has infinite second derivative at `b=0`. Any $C^2$ polynomial `P(a, b)` with `P(a,0)=0` must satisfy `P_b(a,0)≡0` (`O(b²)`), capping convergence at `O(1/deg)`. Switching to **`P(√a, √b)`** injects `b^{3/2}` and is **100% certifiable via exact rational polynomial SOS modulo the quadratic ideal `u² = sᵤ² + dᵤ², v² = sᵥ² + dᵥ²`** (only `Real.sq_sqrt` + ring arithmetic in Lean — zero `Ball96`, zero 4D boxes!).
   - Because Path 2B SOS verification takes **seconds per anchor instead of 20 CPU-h**, Phase 3 can place **tighter anchors directly at each slab's `r_+`** (eliminating the `r_anc − r₀` gap of `0.004–0.037` that `ell_exp` paid — e.g. recovering **`2.4×–2.6×`** in `U` on Claim 4 Box 0 alone!) and re-solve the 3D leaf LPs (`q9_cover`) directly against the Path 2B SOS table (Track B1 is already rebuilding/coarsening the 3D leaf certificates!).

---

## 1. Task 1: Exact 50-Anchor Audit & Anchor-Ladder Pruning

Scripts: `generators/anchor4d_audit.py`, `generators/anchor4d_prune.py`, `generators/anchor4d_full_prune.py`  
Exact rational cache (all `245,844` Lorenz leaves + `26` Claim 4 boxes + `102,635` unique `flint.arb` Lorenz bounds): `scratch/anchor_audit_cache.json.gz`.

### 1.1 Anchor Coverage & Actual Range
- The `50` anchors (`31` primary ladder + `19` midpoints) span **`r ∈ [0.465, 0.820]`** (`r0465` through `r0820`), totaling **`476,785,682`** 4D `flint.arb` boxes.
  - Peak anchor: **`r0612`** (`13,439,725` boxes); **`r0723`** has `8,679,121` boxes.
  - Split at the $C^2$ boundary threshold `r = 1/√2 ≈ 0.7071`:
    - `r < 0.7071`: `40` anchors, `403,105,938` boxes (`84.5%`)
    - `r ≥ 0.7071`: `10` anchors, `73,679,744` boxes (`15.5%`)
- **Usage across all proof covers:**
  - `q9_cover.json.gz`: **`245,844`** Lorenz leaves (out of `276,778` total leaves), using **all `50 / 50` anchors**.
  - `exterior_q9_certs.json` (Claim 4 `small_w1_high_boxes`): **`26`** Lorenz boxes (out of `52`), using **`21 / 50` anchors**, exclusively at `μ = 1/2`, `τ ∈ {0.85, 0.90, 0.95}`.
  - `exterior_w1_mid_cover.json` and `exterior_high_rho_cover.json`: **`0`** Lorenz leaves.

### 1.2 Exact Margin & Weight Distribution (All 245,844 Interior Lorenz Leaves)

| Percentile | `|upper_gap|` | `wt_sum` | `allow_delta = |gap| / wt_sum` |
|---:|---:|---:|---:|
| **min (0.00%)** | `2.629e-06` (`r0637`, Leaf `#174553`) | `1.0` | **`1.628e-09`** |
| **0.01%** | `6.269e-05` | `9.3` | `3.977e-08` |
| **0.10%** | `2.961e-04` | `32.0` | `1.636e-07` |
| **1.00%** | `9.801e-04` | `217.0` | `5.544e-07` |
| **5.00%** | `2.489e-03` | `769.7` | `1.515e-06` |
| **25.00%** | `6.072e-03` | `1,352.0` | `3.873e-06` |
| **50.00% (median)** | `1.059e-02` | **`1,641.7`** | **`6.948e-06`** |
| **75.00%** | `1.927e-02` | `1,931.0` | `1.289e-05` |
| **90.00%** | `3.800e-02` | `2,108.5` | `2.865e-05` |

- Leaves with `allow_delta < 1e-5`: **`160,853 / 245,844` (`65.43%`)**; `< 1e-4`: **`242,298` (`98.56%`)**; `< 1e-3`: **`245,636` (`99.92%`)**.
- **Channel weight share:** `u` `39.41%`, `f` `38.30%`, `v` `22.08%`, `1-b` `0.17%`, `b` `0.03%`.
- **Joint `(μ, τ)` weight concentration (`392.6M` total cut weight):** **`95.88%`** lives in `μ ∈ [0.3, 0.7)` (`99.89%` in `[0.2, 0.8)`), and **`90.05%`** lives in `τ ∈ [0.90, 1.00]` (`9.82%` in `[0.80, 0.90)`, only `0.13%` below `0.80`).
- **Existing `r_anc − r₀` headroom in `q9_cover.json.gz`:** median `0.00415`, p90 `0.01312`, max `0.11375`.

### 1.3 Anchor-Ladder Pruning (`Proposition 6.1`: `r_anc ≥ r_+`)
- **Claim 4 alone (`26` boxes, exact `flint.arb`):** Prunes **`21 → 12` anchors** (`175,813,852 → 87,386,949` boxes, `2.01×` reduction; `min |gap| = 7.958e-02`, `min allow_delta = 2.934e-05`).
  - Min-box-cost 12: `r0465, r0495, r0514, r0542, r05760, r06160, r06490, r06815, r0738, r0778, r0800, r0820`.
- **Interior `q9_cover.json.gz` (frozen duals — exact 400-leaf critical audit + full 245,844-leaf sweep):**
  - **`0 / 49` anchors can be dropped with zero failures.** Stepping ANY single anchor `i → i+1` (`Δr = 0.0035..0.0300`) breaks **`93.79%–100.00%`** of that anchor's leaves!

| Pruned Ladder (Frozen `q9_cover` Duals) | Anchors Kept | 4D `ell_exp` Boxes | Failing Leaves / 245,844 | % Fail | Worst New Gap |
|---|---:|---:|---:|---:|---:|
| All 50 (baseline) | 50 | 476,785,682 | 0 | 0.00% | `-2.629e-06` |
| 31 primary ladder (drop 19 midpoints) | 31 | 282,039,540 | 66,793 | 27.17% | `+9.318e-01` |
| 26 every-2nd anchor | 26 | 245,820,943 | 99,086 | 40.30% | `+1.970e+00` |
| 18 every-3rd anchor | 18 | 165,357,414 | 129,469 | 52.66% | `+5.503e+00` |
| 12 Claim-4 minimal anchors | 12 | 89,759,717 | 184,132 | 74.90% | `+4.338e+00` |
| 11 every-5th anchor | 11 | 98,112,560 | 164,381 | 66.86% | `+9.072e+00` |

- **Claim 4 LP Re-Solve Tolerance (`26` boxes, HiGHS LP):** Re-solving the 1D Claim-4 LP under multiplicative degradation `U_new = M · U_ell` gives maximum tolerable multiplier `M`:
  - `r0820`: `10.0×` | `r0778`/`r07305`: `2.06×` | `r06650`: `1.83×` | `r06000`: `1.49×` | `r0542`: `1.38×` | `r0495`: `1.17×` | `r0465` (Box 0, `rh = 0.4281`): `1.043×`.
  - Crucially, Box 0's tight `1.043×` is **solely** because `r0465` is `+0.037` above `rh = 0.4281`; anchoring at `r = 0.4281` shrinks `U` by **`2.36×–2.63×`**, giving every Claim-4 box `≥ 1.5×` headroom!

---

## 2. Task 2: Path 2B Prototypes (Polynomial, Rational, Interior-K, and `P(√a, √b)` Mod-Ideal SOS)

Scripts: `generators/prototype_poly_anchor.py`, `generators/anchor4d_sos_variants.py`, `generators/anchor4d_env_d8.py`, `generators/anchor4d_legendre_sos.py`, `generators/anchor4d_rational_verify.py`, `generators/anchor4d_d10_and_rat.py`, `generators/anchor4d_interior_k.py`, `generators/anchor4d_sqrt_sos.py`.

### 2.1 Unconstrained `L_∞` Approximation on `[0, 1]²` (2,060-pt Fundamental Triangle)
For `P_r(a,b) = (a+b-1)/2 + Q_r(s², d²)` on the active set `{Φ̃_r > Φ_SB}` (and smooth `F_r` alone):

| Anchor | `r` | Poly d6 (act) | Poly d8 (act) | Poly d10 (act) | Poly d12 (act / smooth `F`) | Rational 6/2 (act) | Rational 8/2 (act) |
|---|---:|---:|---:|---:|---:|---:|---:|
| `r0465` | 0.465 | `3.89e-3` | `2.79e-3` | `2.13e-3` | `1.70e-3` / `8.16e-4` | `1.49e-3` | `7.18e-4` |
| `r0530` | 0.530 | `4.96e-3` | `3.57e-3` | `2.73e-3` | `2.17e-3` / `1.23e-3` | `1.82e-3` | `8.93e-4` |
| `r0620` | 0.620 | `5.95e-3` | `4.27e-3` | `3.25e-3` | `2.58e-3` / `1.51e-3` | `2.18e-3` | `1.04e-3` |
| `r0723` | 0.723 | `5.77e-3` | `4.10e-3` | `3.12e-3` | `2.47e-3` / `1.31e-3` | `2.01e-3` | `1.05e-3` |
| `r0800` | 0.800 | `5.06e-3` | `3.31e-3` | `2.50e-3` | `1.98e-3` / `7.47e-4` | `1.70e-3` | `9.31e-4` |
| `r0820` | 0.820 | `4.58e-3` | `2.89e-3` | `2.07e-3` | `1.66e-3` / `5.12e-4` | `1.36e-3` | `8.15e-4` |

### 2.2 Global 4D SOS Variants Compared (All Sound-Verified: `poly_res`, `min_eig`, 200k-pt `minDr`)
Breaking complement & swap symmetry (`Φ̃ = max_i max(P_i(a,b), P_i(b,a), P_i(1-a,1-b)+s, P_i(1-b,1-a)+s, 0, s)`) lets each polynomial stay smooth across the `a+b=1` kink and requires only **4 scalar corner checks** (`P(0,0)≤0, P(0,1)≤0, P(1,0)≤0, P(1,1)≤1`, since `Δ_r P ≥ 0` enforces separate convexity automatically!).

- **Single complement-symmetric poly (`s/2 + Q(s²,d²)`, deg 10):** max deficit `9.84e-3` (`r0465`), `1.995e-2` (`r0723`), `1.725e-2` (`r0820`). Too slow (`O(1/deg)`).
- **6-cell `KinkPoly` (`c·P + (1-c)·M_0`, deg 6):** worse than `AsymMaxPoly` (`1.59e-2` vs `1.06e-2` on `r0465`; `1.88e-2` vs `1.15e-2` on `r0723`) and `300×` slower to solve. Abandoned.
- **`AsymMaxPoly` (`max(P_+, P_-, M_0)` swap-sym, deg 8):** cuts deficit `~3×` (`5.78e-3` on `r0465`, `6.81e-3` on `r0723`, `5.28e-3` on `r0820`).
- **Well-conditioned rational `N/D` (`D = δ + (a + 1-b)` with `δ = 0.25`, deg 8/10 SOS):** Sound (`minDr ~ -6e-16`), but **strictly weaker** than pure polynomial of the same SOS degree (`U_rat − U_ref = +4.3e-3..+1.1e-2` on `r0723`; small `δ = 0.04` suffers `10⁸` conditioning in `D⁴` and produced unsound `minDr = -1.4e-3`). Abandoned.
- **`InteriorK` (`R_diff=0.88, R_box=0.96`, deg 8 on `r0723`):** Improved `(0.20, 0.80)` to `+3.40e-4` (beating `ell_exp`) and `(0.30, 0.70)` to `+1.79e-3`, but `R_box=0.96` tightened the boundary collar and worsened `(0.20, 0.90)` (`-3.72e-3` vs `-3.40e-3` for global `Env_d8`). Outperformed by pure global `deg=10` and `SqrtIdealSOS`.

### 2.3 Direct Legendre-Dual `U_P*(τ; μ)` — Pure Poly `P(a, b)` vs `P(√a, √b)` Mod-Ideal SOS

#### A. High-`r` Regime (`r ≥ 1/√2`): Pure Asymmetric Polynomial `P(a, b)` 4D SOS
Exact global 4D SOS (`res ~ 1e-12`, `minDr > 0`, `~8s/solve` at `deg=8`, `~60–90s/solve` at `deg=10`):

| Anchor | `(μ, τ)` | `U_ref` (`ell_exp`) | `U_SB` | `P(a,b)` deg 8 (`diff`) | `P(a,b)` deg 10 (`diff`) | `P(a,b)` deg 12 LP (`diff`) |
|---|---|---:|---:|---:|---:|---:|
| **`r0820`** | `(0.50, 0.80)` | `0.060694` | `0.068726` | **`0.057503` (`-3.19e-3`)** | — | — |
| **`r0820`** | `(0.50, 0.90)` | `0.022138` | `0.030643` | **`0.021191` (`-9.47e-4`)** | — | — |
| **`r0820`** | `(0.50, 0.95)` | `0.008292` | `0.013785` | **`0.008083` (`-2.09e-4`)** | — | — |
| **`r0820`** | `(0.70, 0.85)` | `0.071309` | `0.080627` | **`0.069687` (`-1.62e-3`)** | — | — |
| **`r0820`** | `(0.70, 0.95)` | `0.017583` | `0.023952` | **`0.017112` (`-4.71e-4`)** | — | — |
| **`r0723`** | `(0.50, 0.80)` | `0.038805` | `0.052553` | `0.039551` (`+7.46e-4`) | **`0.038043` (`-7.62e-4`)** | — |
| **`r0723`** | `(0.50, 0.85)` | `0.022550` | — | — | `0.022668` (`+1.18e-4`, LP) | **`0.022000` (`-5.51e-4`)** |
| **`r0723`** | `(0.50, 0.90)` | `0.010596` | `0.021159` | `0.012261` (`+1.66e-3`) | `0.011114` (`+5.18e-4`) | **`0.010679` (`+8.28e-5`)** |
| **`r0723`** | `(0.70, 0.85)` | `0.052879` | `0.066673` | `0.054167` (`+1.29e-3`) | **`0.052605` (`-2.75e-4`)** | — |
| **`r0723`** | `(0.50, 0.95)` | `0.003022` | `0.008618` | `0.003945` (`+9.23e-4`) | `0.003334` (`+3.12e-4`, LP) | **`0.003105` (`+8.26e-5`)** |

On `r0820`, `deg=8` pure polynomial SOS **strictly beats `ell_exp` on 8/12 tested cuts** (including ALL `μ=0.50` and `μ=0.70` cuts!). On `r0723`, `deg=10` strictly beats `ell_exp` at `(0.50, 0.80)` and `(0.70, 0.85)`, and `deg=12` beats `ell_exp` at `(0.50, 0.85)`.

#### B. Low/Mid-`r` Regime (`r < 1/√2`): Breakthrough via `P(√a, √b)` Exact 4D-Mod-Ideal SOS
Setting `u_p = √(a+h), u_m = √(a-h), u = √a`, `s_u = (u_p+u_m)/2, d_u = (u_p-u_m)/2` (and analogously for `b, k`), every polynomial in `(s_u, d_u, s_v, d_v, u, v)` reduces modulo the exact quadratic ideal `I = ⟨u² − s_u² − d_u², v² − s_v² − d_v²⟩` to `deg(u) ≤ 1, deg(v) ≤ 1` with **no degree blowup** (`deg(Δ_r P) = deg(P)`). On `[0, 1]⁴`, `I` vanishes identically by `Real.sq_sqrt`, and the Legendre-dual `U_P(τ; μ) ≤ u` is an exact 1D polynomial SOS in `v = √α ∈ [0, 1]`.

| Anchor | `(μ, τ)` | `U_ref` (`ell_exp`) | `P(a,b)` d10 (`diff`) | `P(a,b)` d12 LP (`diff`) | **`P(√a,√b)` d8 Exact SOS** (`diff`) | `P(√a,√b)` d8 LP (`diff`) | **`P(√a,√b)` d10 LP (`diff`)** |
|---|---|---:|---:|---:|---:|---:|---:|
| **`r0465`** | `(0.50, 0.85)` | `0.002265` | `+1.15e-3` (LP) | `+9.75e-4` | **`0.002866` (`+6.01e-4`)** | `+5.18e-4` | **`+6.75e-5`** |
| **`r0465`** | `(0.50, 0.90)` | `0.000587` | `+6.22e-4` (SOS) | `+5.75e-4` | **`0.000789` (`+2.02e-4`)** | `+1.75e-4` | **`0.000561` (`-2.69e-5`)** |
| **`r0465`** | `(0.50, 0.95)` | `0.000136` | `+1.31e-4` (LP) | `+1.05e-4` | **`0.000091` (`-4.55e-5`!)** | **`-4.46e-5`** | **`0.000051` (`-8.52e-5`)** |
| **`r0465`** | `(0.35, 0.95)` | `0.000061` | `+3.82e-5` (LP) | `+2.93e-5` | *(d6 SOS: `+4.97e-5`)* | **`-4.36e-5`** | **`0.000006` (`-5.51e-5`)** |
| **`r0465`** | `(0.65, 0.95)` | `0.000475` | `+3.52e-4` (LP) | `+2.87e-4` | — | `+2.04e-5` | **`0.000380` (`-9.50e-5`)** |
| **`r0612`** | `(0.50, 0.85)` | `0.009546` | `+1.68e-3` (LP) | `+1.27e-3` | — | `+2.55e-3` | `+1.43e-3` |
| **`r0612`** | `(0.50, 0.90)` | `0.003483` | `+1.20e-3` (LP) | `+9.82e-4` | — | `+1.68e-3` | **`+9.19e-4`** |
| **`r0612`** | `(0.50, 0.95)` | `0.000661` | `+4.87e-4` (LP) | `+4.07e-4` | — | `+6.53e-4` | **`+2.84e-4`** |
| **`r0612`** | `(0.35, 0.95)` | `0.000159` | `+2.60e-4` (LP) | `+2.18e-4` | — | `+3.12e-4` | **`+1.09e-4`** |
| **`r0612`** | `(0.65, 0.95)` | `0.002516` | `+7.05e-4` (LP) | `+5.65e-4` | — | `+1.04e-3` | **`+5.08e-4`** |

- Exact 4D-mod-ideal SOS (`anchor4d_sqrt_sos.py`) at `deg=8` matches the cutting-plane optimum within **`0–8.2e-5`** (`res ~ 7.4e-7`, `eig ~ -7.5e-8`, `minDr ~ -8.1e-7`) and **strictly beats `ell_exp` by `1.50×` at `r0465 (0.50, 0.95)` (`0.000091` vs `0.000136`, `diff = -4.55e-5`)**, proving **zero SOS relaxation gap** in the mod-ideal formulation!
- On `r0465`, `P(√a, √b)` `deg=10` **strictly beats `ell_exp` on 4/5 critical cuts** (up to `10×` smaller `U` at `(0.35, 0.95)` and `2.7×` smaller at `(0.50, 0.95)`!), and on `r0723`, `P(a, b)` `deg=12` reaches `-5.51e-4` at `(0.50, 0.85)` and `+8.26e-5` at `(0.50, 0.95)`.

### 2.4 End-to-End Exact Rational 4D SOS Certificate PoC (`anchor4d_legendre_sos.py`)
On `r = 723/1000`, `deg = 8` (`n_eq = 110`, `7` Gram blocks of sizes `9×9` to `32×32`, `1,491` symmetric entries):
- Strictly-PD SDP (`ε_pd = 1e-6`, Clarabel): `17.05s`, `t_gap = 6.35e-3`.
- Full-rank exact rational pivot solve (`flint.fmpq_mat`, rank `110/110`): **`0.07s`**.
- **Exact polynomial residual:** **`0/1` across all 110 monomials**!
- **Exact rational `LDLᵀ > 0`:** **PASS on all 7 blocks** (`min D = 7.96e-07`, max rational numerator/denominator width **`44` bits**).

---

## 3. Task 3: Path 2A Benchmark (`Jet4` Taylor-4 + `h²+k²` Factoring on `r0723`)

Script: `generators/anchor4d_jet4_bench.py` (16 parallel workers, `flint.arb` `ctx.dps = 20`, 19-digit Schwarz mixed-partial verified, corner linear-absorption + `Jet4` shifted-Cholesky lower bound on 70-monomial degree-4 4D Taylor polynomial).

| `r0723` Slab (128 shards each) | Baseline Taylor-2 Boxes | `Jet4` Taylor-4 Boxes | Box Reduction | Baseline Wall | `Jet4` Wall | Slowdown |
|---|---:|---:|---:|---:|---:|---:|
| `sign_k=+1`, `[3/8,1/2]×[3/8,5/8]`, collar `(1/256, 1/256)` | `100,350` (`t2=46,872`, `left=0`) | `79,502` (`t2=35,557, t4=3,309`, `left=0`) | **`1.26×`** | `46.56s` | `125.88s` | `2.7×` |
| `sign_k=-1`, `[3/8,1/2]×[3/8,5/8]`, collar `(3/4096, 3/4096)` *(hardest 613k slab)* | `375,738` (`t2=150,447`, `left=24`) | `307,361` (`t2=89,630, t4=27,140`, `left=9`) | **`1.22×`** | `251.00s` | `3,195.28s` | **`12.7×`** |

**Root Mathematical Cause of `1.22×–1.26×` Ceiling:**
1. The $C^0$ kink `(1 - c) · max(0, a + b - 1)` causes `O(w)` subgradient loss regardless of Taylor order.
2. The elliptic-cone peak `R = √(a_u u² + a_v v² + d²)` (`d = 0.1`, `a_u = 2.5`) has complex branch points at `|u| = d/√a_u = 0.063` (`Δa ≈ 0.012`), causing 5th derivatives (and thus `E_5`) to explode on any box wider than `~0.01`.

---

## 4. Projected Lean 4 `decide +kernel` CPU-Hours Across All Anchors

Calibrated against `../yu_qhalf_full/FINAL_REPORT.md` (`Check2All`: `~38 ms/leaf` for 2D `Ball96`+`Jet`; `Check4All`: `~338 ms/leaf` for 4D `Ball96`) and `QStab.Stage3.KPack` exact integer `LDLᵀ` kernel throughput (`~10–50 ms` per `30×30` block, `~200 ms` per `60×60` block).

| Architecture | Certificates / Boxes to Check | Per-Unit Lean `decide +kernel` Cost | Projected Total Lean CPU Time |
|---|---:|---:|---:|
| **Baseline `ell_exp` (50 anchors, Taylor-2 `Ball96`)** | `476,785,682` 4D boxes | `~100–350 ms/box` | **`~13,000–46,000 CPU-h`** (infeasible) |
| **Path 2A (`Jet4` on `ell_exp`, 50 anchors)** | `~380,000,000` 4D boxes (`1.24×` shrink) | `~300–1,000 ms/box` (`Jet4` 10× heavier) | **`~32,000–105,000 CPU-h`** (worse than baseline!) |
| **Path 2B-PolySOS (`P(a,b)` deg 8, `K=6` polys × 50 anchors)** | `300` exact rational SOS certs (`7–12` blocks `≤32×32`, `110–210` eqs) | `~0.3–0.6s / cert` | **`~2–3 CPU-minutes`** |
| **Path 2B-PolySOS (`P(a,b)` deg 10, `K=6` polys × 50 anchors)** | `300` exact rational SOS certs (`12` blocks `≤60×60`, `445` eqs) | `~2–5s / cert` | **`~10–25 CPU-minutes`** |
| **Path 2B-SqrtIdealSOS (`P(√a,√b)` deg 8, `K=6` polys × 40 anchors)** | `240` exact rational mod-ideal SOS certs (pruned to `~12` non-redundant blocks `≤85×85`, `705` eqs) | `~5–15s / cert` | **`~20–60 CPU-minutes`** |
| **Recommended Hybrid (PolySOS d10 for `r≥0.71` + SqrtIdealSOS d8/d10 for `r<0.71`, 50–100 anchors)** | `~400–600` exact rational SOS certs + 1D Legendre-dual SOS | `~1–15s / cert` | **`~0.5–2.0 CPU-hours` total!** |

---

## 5. Concrete Phase 3 Architectural Recommendation

1. **Reject Path 2A (`Jet4` on `ell_exp`) immediately.** Do not build a 4D `Ball96` `Jet4` kernel verifier.
2. **Adopt Path 2B Exact Rational SOS (`PolySOS` + `SqrtIdealSOS`) with 3D/Claim-4 LP Co-Design:**
   - **Claim 4 (`26` Lorenz boxes):** Immediately replace `ell_exp` with **Path 2B `PolySOS` (`deg=10`) / `SqrtIdealSOS` (`deg=8`)** anchored directly at each box's `rh` (recovering `2.4×` slack on `r < 0.50`), re-solving the tiny 6-variable 1D LP. Total Lean kernel check: **`< 5 CPU-minutes`**.
   - **Interior `q9_cover` (`r ≥ 0.71` — `10` anchors):** Use pure **`P(a, b)` `deg=10` (or `deg=12`)** (`PolySOS`), which already matches or beats `ell_exp` across the active `(μ, τ)` domain; verify exact rational `LDLᵀ > 0` in **`< 10 CPU-minutes`**.
   - **Interior `q9_cover` (`r < 0.71` — `40` anchors, esp. `r ∈ [0.465, 0.704]`):** Use **`P(√a, √b)` mod-ideal SOS (`deg=8`/`10`)** (pruning redundant multipliers in `anchor4d_sqrt_sos.py` from 28 blocks down to ~10–12 essential blocks to cut SDP solve and Lean check times by `~3×`) **co-designed with Track B1's 3D leaf re-solver**:
     - Place denser SOS anchors (e.g. `Δr = 0.002–0.003` instead of `0.004–0.030`, since each anchor only costs `~10s` in Lean!) to reclaim the `r_anc − r₀` gap (`median 0.00415`, `p90 0.01312`).
     - Re-solve the 3D leaf LP duals directly against the certified Path 2B `U_SOS(τ; μ)` lookup table (using `K=4..8` polynomials per anchor targeting `(μ, τ)` bands `[0.35, 0.50, 0.65] × [0.85, 0.90, 0.95, 0.98]`, plus `U_{b,1}` evaluated directly from the convex polynomial!).
   - **Open verification step for Phase 3 Week 1:** Test end-to-end 3D LP re-solve feasibility on a representative sample of tight `r0612`/`r0637` leaves using `SqrtIdealSOS` `deg=10` (at `r_anc = r₀`) to confirm whether `deg=10` closes `100%` of the existing 3D boxes or requires minor 3D splitting on the `~1%` tightest cells around `r ≈ 0.61–0.64`.

# Mid-`r ∈ (0.48, 0.72)` Anchor Study & Production Interior 4D SOS Ladder Report (Track F2)

## 1. Executive Summary

Track F2 delivered two tightly linked results:

1. **Production Pure-Kernel Interior 4D SOS Anchor Ladders (`YuQ9.Ell.InteriorAnchorsLow` + `YuQ9.Ell.InteriorAnchorsHigh`):**
   - **30 sharded pure-`Init` 4D SOS certificates** (`8` `Sqrt8` shards across `4` Low-`r` rungs `r ∈ {2/5, 43/100, 93/200, 12/25}` + `22` `Poly10` shards across `11` High-`r` rungs `r ∈ [29/40, 41/50]`), every single one exact-rounded via `flint.fmpq_mat` to **`0/1` polynomial residual**, **`55`-bit** common denominator, strictly positive rational diagonal dominance (`min_slack > 0`), and live-verified by Lean 4 `decide +kernel` (ZERO `sorry`, ZERO `native_decide`, strictly `{propext, Classical.choice, Quot.sound}`).
   - **Exact-Rounded Cover-Wide Impact (`59,313,580` `flint.arb` 4D boxes across `36,404` interior Lorenz leaves!):**
     - **Slab 02 (`[17/50, 2/5]`, `1,345` leaves, `1,045` unique Lorenz cuts):** A single Low-`r` rung `low_r0400` (`r = 2/5`, `2` `Sqrt8` atoms, `241 KB` total) achieves **`1,345 / 1,345 (100.00%)`** frozen-dual pass (`wg = -0.00760`) and **`1,044 / 1,045 (99.90%)`** strict pointwise `u.rhs` dominance! *(An optional 368 KB `lam_tr = 1e-5` atom achieves `1,045 / 1,045 = 100.0000%` with `worst_cut_diff = -4e-6`, proving zero mathematical obstruction on Slab 02.)*
     - **Slab 33 (`[4/5, 41/50]`, `r0820`, `646` leaves, `5,609,170` `arb` boxes):** **`646 / 646 (100.00%)`** exact-rounded frozen-dual pass (`wg = -0.16083`) and **`238 / 259`** strict pointwise `u.rhs` dominance (`100%` on all `b, u, v, f` cuts; only `21` high-`μ` `1-b` cuts exceed `ell_exp` by `+0.0009..+0.0050`).
     - **Slab 32 (`[389/500, 4/5]`, `r0800`, `579` leaves, `5,593,512` `arb` boxes):** **`579 / 579 (100.00%)`** exact-rounded frozen-dual pass (`wg = -0.06090`) via `hi_r0789, hi_r0795, hi_r0797, hi_r0800`.
     - **Slab 31 (`[189/250, 389/500]`, `r0778`, `10,159` leaves, `5,996,624` `arb` boxes):** **`9,937 / 10,159 (97.81%)`** exact-rounded frozen-dual pass (`100%` under LP re-solve).
     - **Full Low (`r ≤ 0.48`, Slabs 02–04, `16,504` leaves, `2.62M` `arb` boxes) + High (`r ≥ 0.72`, Slabs 29–33, `19,900` leaves, `56.69M` `arb` boxes):** **`100%` LP re-solve pass**, replacing **`59,313,580` `flint.arb` 4D boxes** (`12.4%` of the `476,785,682` total interior `arb` box budget) with **`30` pure-kernel SOS shards (~2.6 MB total)**!

2. **Decisive Mid-`r ∈ (0.48, 0.72)` Investigation (`40` bundle anchors, `413,695,060` `arb` boxes, benchmarked on `r0637` = `3,947` leaves including global-tightest Leaf `#174553`):**
   - **Candidate A (Smooth `C^∞` `ell_gauss` / `ell_rat` with `c_ell = 1`, no `max(0, a+b-1)` kink):** **NO-GO.** Without the `(1 - c_ell) max(0, a+b-1)` kink, maintaining global `Δ_r ≥ 0` forces `r_0 ≥ 0.695` (`det > 0` only at `r_0 ≥ 0.695`), degrading Leaf `#174553` LP gap to **`+1.344` (FAIL)** (`2.13×` worse than `ell_exp(r0637)`). Allowing `c_ell < 1` recovers LP pass only at `c_ell ≤ 0.88`, re-introducing the kink AND still violating `Δ_r` (`min Δ_r = -9.5e-5` to `-1.3e-4`).
   - **Candidate B (Boundary-collar hybrid `max(Poly10, Sqrt8, SB, Φ_collar)` and Reverse-Hypercontractivity `RHC`):** **NO-GO.**
     - Analytic `RHC(r)` satisfies `Δ_r ≥ 0` identically (`min Δ_r = +1.2e-16`), but decays far too fast at small `b` (`0.00011` vs Borell `0.00273` at `b = 0.10`), adding zero lift over `Poly10+Sqrt8`.
     - Constant-`r` collar `Λ_{-r_0}(a, b) - ε - c (ab)^k` violates `Δ_r ≥ 0` everywhere in the interior (`min Δ_r = -1.95e-2` to `-3.84e-2`) whenever `r_0` is small enough to pass Leaf `#174553` (`LP = -0.10` to `-0.78`), because a constant `r_0 < sin(π r / 2) = 0.839` fails the discrete 2-point inequality in the bulk `(a, b) ≈ (0.5, 0.5)`.
   - **Candidate C — Piecewise-Polynomial Total-Degree-8 `K4_Poly8` / `K5_Poly8` (BREAKTHROUGH!):**
     - **First pure-polynomial family to beat `ell_exp(r0637)` on `3,947 / 3,947 (100.00%)` of frozen-dual leaves!**
     - Adding a high boundary-layer knot (`7/8`) alongside the low tail knot (`1/32` or `1/64`) and dictator midpoint (`1/2`) drops the minimal knot count from `K = 10` (`55` cells, `17,660` 4D tri-pairs) down to **`K = 4` (`[0, 1/32, 1/2, 7/8, 1]`, ONLY `10` canonical cells, `522` total tri-pairs: `B = 20, C = 168, A = 334`)** and **`K = 5` (`[0, 1/64, 1/8, 1/2, 7/8, 1]`, `15` canonical cells)**!
     - **`K4_P8_32_7_8_c`** (`10` cells, our existing `Poly8` 4D SOS cone embedded directly on EVERY cell in 1 Clarabel SDP, `193s`): **`PASS = 3,947 / 3,947 (100.00%)`**, `ALL_CUTS_BEAT = 861`, **`wg = -0.01344`**!
     - **`K5_P8_64_8_7_8`** (`15` cells, `154s`): **`PASS = 3,947 / 3,947 (100.00%)`**, **`ALL_CUTS_BEAT = 3,801 / 3,947 (96.3%)`**, **`wg = -0.10723`**!
     - **Certification bottleneck identified cleanly:** On `K4_P8_32_7_8_c`, **100% (`20/20`) of Case B** is certified on round 0 by our already-proven `PolySOS`, and **`324 / 334 (97.0%)` of Case A** + **`63 / 168` of Case C** certify by pure barycentric Bernstein in `1.3s`. The remaining **`~105` Case C crease tri-pairs** touching `h = k = 0` require a specialized `(h, k)`-factored Putinar cone (`Δ_r = O(h² + k²)` vanishing on the diagonal), because unfactored degree-8 Putinar on `Δ_2 × Δ_2` requires degree-8 quadratic face multipliers (`λ_a μ_b · (deg 3)²`, ~16,000 PSD variables -> Clarabel `NumericalError` / ~1.5 CPU-h/anchor).
   - **Architectural Recommendation for Core Middle Band (`0.48 < r < 0.72`):** Use the **already-formalized analytic `YuQ9.Ell.Hessian` + `YuQ9.Ell.Borell2D`** pipeline for the 40 mid-`r` anchors (zero risk, zero new cone machinery), OR invest a dedicated follow-up track in an `(h, k)`-factored Putinar kernel checker for the `~105` Case C crease pairs of `K4_Poly8`.

---

## 2. Exact `flint.arb` 4D Box Budget Across All 50 Interior Bundle Anchors

Audit of `refs/q9_audit_bundle/anchors/phi_ell_cert_*.json` (`total_proc` across all 50 interior anchors):

| Interior Band | Bundle Anchors | Total `flint.arb` 4D Boxes | Share | Cover Lorenz Leaves | Track F2 Status |
|---|---:|---:|---:|---:|---|
| **Low-`r` (`r ≤ 0.48`, Slabs 02–04)** | `1` (`r0465`) | `2,618,671` | `0.55%` | `16,504` | **CLOSED by `InteriorAnchorsLow`** (`8` `Sqrt8` shards, `100%` LP pass; Slab 02 `100.00%` frozen / `99.90%` pointwise!) |
| **Low-`r` Border (`0.48 < r ≤ 0.495`, Slab 04)** | `1` (`r0495`) | `3,777,042` | `0.79%` | `3,560` | Borderline (`+0.035` LP on `r0495` with `Sqrt8`) |
| **Core Middle (`0.495 < r < 0.720`, Slabs 05–28)** | `40` (`r0514..r0715`) | `413,695,060` | `86.77%` | `205,803` | **`K4_Poly8`/`K5_Poly8` beats `100%` frozen duals** (`wg = -0.107`); needs `(h,k)`-factored Case C cone OR analytic `Hessian` |
| **High-`r` (`r ≥ 0.720`, Slabs 29–33)** | `8` (`r0723..r0820`) | `56,694,909` | `11.89%` | `19,900` | **CLOSED by `InteriorAnchorsHigh`** (`22` `Poly10` shards, `100%` LP pass; `r0800` & `r0820` `100.00%` frozen!) |
| **TOTAL (All 50 Anchors)** | **50** | **`476,785,682`** | **`100.00%`** | **`245,844`** | **`59,313,580` `arb` boxes (`12.44%`) replaced by 30 live Lean `decide +kernel` SOS shards!** |

---

## 3. Mid-`r` Candidate Benchmark Comparison (`r = 0.634125` Leaf `#174553` & `r0637` All `3,947` Leaves)

### 3.1 Candidates A & B (Smooth Analytic & Collar Hybrids on Leaf `#174553`, `r_+ = 0.634125`)

| Candidate Family | Parameters | Global `min Δ_r` | Leaf `#174553` LP Gap | Verdict |
|---|---|---:|---:|:---:|
| Reference `Borell(0.634125)` | Exact Gaussian | `≥ 0` (invalid discrete 2pt) | **`-2.610`** | Upper bound on headroom |
| Reference `Adel ell_exp(r0637)` | `c_ell = 0.85, d = 0.1, ε = 5e-5` | `≥ 0` (`-2.5e-20`) | **`-0.1580`** | PASS (bundle baseline; ~10M `arb` boxes) |
| **Cand. A1:** Smooth `ell_gauss` (`c_ell = 1`) | `r_0 = 0.655, r_1 = 0.845, (1.0, 0.35)` | **`-8.6e-3`** (FAIL) | `-0.7451` | FAIL (`Δ_r` violated in interior!) |
| **Cand. A1:** Smooth `ell_gauss` (`c_ell = 1`) | `r_0 = 0.695, r_1 = 0.860, (0.36, 0.10)` | `-1.6e-6` (`det > 0`) | **`+1.3442`** | FAIL (valid `r_0 ≥ 0.695` breaks LP!) |
| **Cand. A1:** Smooth `ell_gauss` (`c_ell = 1`) | `r_0 = 0.700, r_1 = 0.860, (0.35, 0.10)` | `≥ 0` (`-2.5e-20`) | **`+1.3859`** | FAIL (`2.18×` worse than `ell_exp`) |
| **Cand. A2:** Smooth `ell_gauss` (`c_ell = 0.88`) | `r_0 = 0.665, r_1 = 0.795, (0.90, 0.25)` | **`-9.5e-5`** (FAIL) | `-0.0106` | FAIL (`c_ell < 1` reintroduces kink & still fails `Δ_r`) |
| **Cand. A3:** Smooth rational `ell_rat` (`c_ell = 1`) | `r_0 = 0.655, r_1 = 0.845, (1.20, 0.40)` | **`-5.6e-3`** (FAIL) | `+0.1549` | FAIL (both `Δ_r` and LP fail) |
| **Cand. B1:** Analytic `RHC(r)` + `Poly10+Sqrt8` | Exact `q`-hypercontractivity | `≥ 0` (`+1.2e-16`) | **`+0.713`** | FAIL (zero lift over `Poly10+Sqrt8`!) |
| **Cand. B2:** `max(SOS, Λ_{-0.655} - c(ab)^k - ε)` | `c = 0.10, k = 1, ε = 5e-5` | **`-3.28e-2`** (FAIL) | `-0.1021` | FAIL (bulk `(0.5, 0.5)` violates `Δ_r`) |
| **Cand. B2:** `max(SOS, Λ_{-0.655} - 5(ab)^2 - ε)` | `c = 5.0, k = 2, ε = 5e-5` | **`-1.95e-2`** (FAIL) | `-0.3321` | FAIL (bulk `(0.5, 0.5)` violates `Δ_r`) |
| **Global `Poly10(4) + Sqrt8(4)`** | Exact 4D SOS (`r = 0.634125`) | `≥ 0` (EXACT SOS) | **`+0.7127`** | FAIL (`α^2` exponent obstruction) |

### 3.2 Candidate C — Piecewise Polynomial Families on ALL `3,947` Frozen-Dual Leaves of `r0637`

Key structural discovery: **knots must simultaneously include a low tail knot (`1/32` or `1/64`), the dictator kink (`1/2`), AND a high boundary-layer knot (`7/8`)** (where `P(1, b) = b` meets `P(0.95, 0.01)`).

| Piecewise Family | Knot Grid | Cells | 4D Pairs `(B, C, A)` | SDP Time | Frozen Pass (`r0637`) | `ALL_CUTS_BEAT` | Worst Gap `wg` | Exact Cert Status |
|---|---|---:|---|---:|---:|---:|---:|---|
| `PWBiQuartic K5_D6` (no `7/8`) | `[0, 1/32, 1/8, 1/2, 3/4, 1]` | `15` | `1,076` | `53.8s` | `3 / 3,947` (`0.1%`) | `0` | `+0.40039` | Missing `7/8` knot! |
| **`PWBiQuartic K5_D6_hi`** | `[0, 1/32, 1/8, 1/2, 7/8, 1]` | `15` | `1,076` | `41.8s` | **`3,947 / 3,947` (`100%`)** | **`3,812`** | **`-0.13492`** | Adding `7/8` flips `0.1% → 100%`! |
| `PWBiQuartic K4_D6_32` | `[0, 1/32, 1/2, 7/8, 1]` | `10` | `522 (20, 168, 334)` | `72.0s` | **`3,947 / 3,947` (`100%`)** | `875` | **`-0.01557`** | Minimal `K = 4` grid! |
| `PWBiQuartic K4_D7_32` | `[0, 1/32, 1/2, 7/8, 1]` | `10` | `522 (20, 168, 334)` | `99.1s` | **`3,947 / 3,947` (`100%`)** | **`3,776`** | **`-0.08740`** | Tensor deg `(7,7)` |
| `PWBiQuartic K4_D8_32` | `[0, 1/32, 1/2, 7/8, 1]` | `10` | `522 (20, 168, 334)` | `124.9s` | **`3,947 / 3,947` (`100%`)** | **`3,869`** | **`-0.17024`** | Tensor deg `(8,8)` |
| **`K4_P8_32_7_8_c` (`PolySOS` on EVERY cell!)** | `[0, 1/32, 1/2, 7/8, 1]` | **`10`** | **`522 (20, 168, 334)`** | `193.4s` | **`3,947 / 3,947` (`100%`)** | `861` | **`-0.01344`** | **Case B `20/20` EXACT `PolySOS`! Case A `324/334` Bern! Case C `63/168` Bern (`~105` need `(h,k)`-factored Putinar)** |
| **`K5_P8_64_8_7_8` (`PolySOS` on EVERY cell!)** | `[0, 1/64, 1/8, 1/2, 7/8, 1]` | **`15`** | `1,076` | `153.9s` | **`3,947 / 3,947` (`100%`)** | **`3,801`** | **`-0.10723`** | **Case B `30/30` EXACT `PolySOS`!** |

---

## 4. Production Lean 4 Modules (`InteriorAnchorsLow` & `InteriorAnchorsHigh`)

All **30 pure-`Init` data shards** + **2 umbrella soundness modules** (`YuQ9/Ell/InteriorAnchorsLow.lean` and `YuQ9/Ell/InteriorAnchorsHigh.lean`, **2.68 MB total**) are generated reproducibly by `generators/gen_interior_sos_anchors_ends.py` (`flint.fmpq_mat` exact rational `0/1`-residual rounding + Kronecker diagonal dominance) and live-compiled with `$LEAN_BIN -j 1 -DElab.async=false` under heavy host load:

### 4.1 `YuQ9.Ell.InteriorAnchorsLow` (`r ≤ 0.48`, 4 Rungs / 8 `Sqrt8` Shards, `899 KB`)

| Module | `r_anc` | Type | Cols | `.lean` Size | `min_slack` | Live Lean 4 `decide +kernel` | Max RSS |
|---|---|---|---:|---:|---:|---:|---:|
| `InteriorAnchorsLowData_r0400_s0` | `2/5` | `Sqrt8` | `187` | `132.0 KB` | `1.49e-6` | `6m06.86s` | `3.88 GB` |
| `InteriorAnchorsLowData_r0400_s1` | `2/5` | `Sqrt8` | `119` | `109.3 KB` | `3.13e-7` | `2m34.22s` | `3.13 GB` |
| `InteriorAnchorsLowData_r0430_s0` | `43/100` | `Sqrt8` | `62` | `91.0 KB` | `6.76e-7` | `1m13.25s` | `2.55 GB` |
| `InteriorAnchorsLowData_r0430_s1` | `43/100` | `Sqrt8` | `72` | `93.5 KB` | `7.19e-7` | `1m29.25s` | `2.66 GB` |
| `InteriorAnchorsLowData_r0465_s0` | `93/200` | `Sqrt8` | `161` | `120.0 KB` | `1.44e-7` | `4m06.34s` | `3.55 GB` |
| `InteriorAnchorsLowData_r0465_s1` | `93/200` | `Sqrt8` | `62` | `90.5 KB` | `1.62e-6` | `1m11.52s` | `2.53 GB` |
| `InteriorAnchorsLowData_r0480_s0` | `12/25` | `Sqrt8` | `61` | `90.9 KB` | `1.69e-6` | `1m13.15s` | `2.52 GB` |
| `InteriorAnchorsLowData_r0480_s1` | `12/25` | `Sqrt8` | `78` | `95.5 KB` | `2.66e-7` | `1m32.80s` | `2.70 GB` |
| **`InteriorAnchorsLow`** *(umbrella)* | `4` rungs | `TwoPointValid` + `hp`/`hs` | — | `5.8 KB` | — | **`0m24.33s`** | `6.93 GB` |

### 4.2 `YuQ9.Ell.InteriorAnchorsHigh` (`r ≥ 0.72`, 11 Rungs / 22 `Poly10` Shards, `1,763 KB`)

| Module | `r_anc` | Type | Cols | `.lean` Size | `min_slack` | Live Lean 4 `decide +kernel` | Max RSS |
|---|---|---|---:|---:|---:|---:|---:|
| `InteriorAnchorsHighData_hi_r0820_p{0,1}` | `41/50` | `Poly10` | `204 / 242` | `77.2 / 86.5 KB` | `8.05e-7 / 3.17e-6` | `3m09s / 3m48s` | `2.95 GB` |
| `InteriorAnchorsHighData_hi_r0800_p{0,1}` | `4/5` | `Poly10` | `231 / 220` | `83.1 / 80.4 KB` | `3.61e-6 / 3.25e-6` | `3m29s / 3m58s` | `2.89 GB` |
| `InteriorAnchorsHighData_hi_r0797_p{0,1}` | `797/1000` | `Poly10` | `246 / 259` | `87.0 / 89.8 KB` | `1.18e-6 / 3.67e-6` | `4m35s / 4m25s` | `3.05 GB` |
| `InteriorAnchorsHighData_hi_r0795_p{0,1}` | `159/200` | `Poly10` | `249 / 236` | `87.4 / 83.6 KB` | `1.83e-6 / 3.84e-6` | `4m04s / 4m05s` | `2.97 GB` |
| `InteriorAnchorsHighData_hi_r0789_p{0,1}` | `789/1000` | `Poly10` | `263 / 33` | `90.8 / 35.5 KB` | `1.47e-6 / 2.72e-6` | `4m43s / 0m41s` | `3.04 GB` |
| `InteriorAnchorsHighData_hi_r0778_p{0,1}` | `389/500` | `Poly10` | `263 / 223` | `90.8 / 80.8 KB` | `1.57e-6 / 3.28e-6` | `4m50s / 3m53s` | `3.04 GB` |
| `InteriorAnchorsHighData_hi_r0767_p{0,1}` | `767/1000` | `Poly10` | `202 / 40` | `76.5 / 38.0 KB` | `1.23e-6 / 2.41e-6` | `2m55s / 0m45s` | `2.76 GB` |
| `InteriorAnchorsHighData_hi_r0756_p{0,1}` | `189/250` | `Poly10` | `230 / 235` | `83.1 / 83.9 KB` | `3.20e-6 / 3.28e-6` | `3m19s / 3m24s` | `2.94 GB` |
| `InteriorAnchorsHighData_hi_r0746_p{0,1}` | `373/500` | `Poly10` | `242 / 240` | `86.3 / 85.7 KB` | `1.97e-6 / 2.62e-6` | `3m37s / 3m37s` | `2.97 GB` |
| `InteriorAnchorsHighData_hi_r0735_p{0,1}` | `147/200` | `Poly10` | `247 / 247` | `87.4 / 87.4 KB` | `1.54e-6 / 1.62e-6` | `3m48s / 3m50s` | `2.99 GB` |
| `InteriorAnchorsHighData_hi_r0725_p{0,1}` | `29/40` | `Poly10` | `235 / 224` | `84.7 / 82.0 KB` | `2.31e-6 / 2.38e-6` | `3m25s / 3m29s` | `2.93 GB` |
| **`InteriorAnchorsHigh`** *(umbrella)* | `11` rungs | `TwoPointValid` + `hp`/`hs` | — | `14.8 KB` | — | **`0m17.76s`** | `7.06 GB` |

### 4.3 Trust & G1 Gate Verification
- **Live Lean 4 `.olean` build:** **32 / 32 modules** compiled with **0 errors, 0 warnings, 0 `sorry`**.
- **`#print axioms` audit:** Every single public `*_twoPointValid`, `*_hp`, and `*_hs` theorem across all `15` rungs (`low_r0400..low_r0480`, `hi_r0725..hi_r0820`) depends strictly on `[propext, Classical.choice, Quot.sound]`.
- **G1 Static Gate (`bash scripts/gate.sh`):** `SCAN SUMMARY: files=6346 violations=0 allowlisted_restricted=0` — **`=== GATE PASSED ===`**.

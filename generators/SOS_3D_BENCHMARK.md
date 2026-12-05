# Track B1 Benchmark Report: 3D Interior Positivity Compression (`YuQ9`)

**Date:** 2026-11-29  
**Scope:** Bottleneck #1 — Compressing pointwise 3D positivity replay across the `256,160` certified leaves of `refs/q9_audit_bundle/q9_cover.json.gz` for Lean `v4.33.1` `decide +kernel` verification (strict G1 trust gate).  
**Code deliverables:** [`generators/prototype_sos_3d.py`](prototype_sos_3d.py), [`generators/sos3d_geom.py`](sos3d_geom.py), [`generators/sos3d_poly.py`](sos3d_poly.py), [`generators/sos3d_cert.py`](sos3d_cert.py), [`generators/sos3d_exact_sos.py`](sos3d_exact_sos.py), [`generators/sos3d_coarsen.py`](sos3d_coarsen.py).

---

## 1. Executive Summary

Naive replay of the `256,160` certified leaves in curved `(t, b)` coordinates (`bnb_gmp.c`) requires **~6,248 BnB nodes/leaf ≈ 1.60 billion 3D nodes** (`~10⁴–10⁵ CPU-hours` in Lean's kernel). Switching to **affine `(a, b)` coordinates** alone with naive full Lorenz hinge-line slicing does **not** solve the bottleneck (`~1.0×` vs curved `(t, b)`), because slicing all 15–21 Lorenz lines blindly explodes into an average of **151.5 convex polygons / 285.0 triangles per state** (`up to 291p / 545t`).

Instead, combining **five exact, 100%-sound techniques** cracks Bottleneck #1 completely:
1. **Exact Separable Affine Coordinates:** Every certified leaf across all 133 rows, `w1d_tilt ∈ {0..4}`, `ep3`, `weven`, `exp_y`, and `erf_lin` has the exact affine-coupled form $P_c(a,b,y) = F_c(a,b) + a A_c(y) + b B_c(y) + C_c(y)$ with **zero** nonlinear $(a,b)\cdot y$ cross terms (`3.66×` sparser than curved `(t,b)`).
2. **Zero-BnB 3-Vertex Affine Tail (`y ≥ 6`, `j = 1..12`):** Because $F_c(a,b)$ vanishes in $\partial_y^j P_c$ for $j \ge 1$, every tail derivative is **affine** in $(a,b)$ and certifies via 36 rational vertex checks (`240/240 = 100%` pass, `0` BnB nodes, `< 0.01 ms` in Lean).
3. **Polygon-First LP-Dual Hinge Minorization (Lorenz + `ep3` + RHC):** Instead of slicing all Lorenz lines, we keep convex polygons and solve a tiny `< 5 ms` HiGHS LP for exact rational minorant weights $\theta_i \in [0, 1]$ (with $\theta_i L_i \le \max(0, L_i)$ and $\theta_q (y - t_q)^3 \le (y - t_q)_+^3$), slicing **only** the single dual-violated line when LP-infeasible. This collapses `151.5p / 285.0t` down to **`28.3p / 41.5t`** per state (and eliminates all 40 Lorenz hinges on `c = -1` and `c = 0` of Leaf `#174553` in **2 and 5 leaves**!).
4. **5-Block Non-Degenerate Newton-Polytope Exact Rational 3D Putinar/SOS + Cost-Aware Hybrid (`LeanOpt-Hybrid`):** Every triangle tries fast 3D homogeneous barycentric Bernstein (≤ 7 leaves) before falling back to 1-shot exact integer-rounded 3D Putinar/SOS (verified via exact rational remainder `min(H_rem) ≥ 0`).
5. **High-Order Zero-Float `flint.arb` Taylor-(5,9) for `low_beta` (`exp_y`, `erf_lin`):** Preserves exact degree bounds `(deg_A ≤ 5, deg_C ≤ 12)` while cutting `y`-segments **`1.75×`** (`619 → 354`, up to `2.13×`).

### Headline Numbers (80-Leaf Benchmark: 50 Tightest + 30 Stratified Diverse)

| Method (all 100% exact over $\mathbb{Q}/\mathbb{Z}$) | Pass Rate | Vol. Check | Avg Leaves / Leaf | Compression vs Curved `(t,b)` | Lean `B=160` Est. (80-leaf / Diverse-30 / Stratum-Wtd) |
|---|---:|---:|---:|---:|---:|
| Curved `(t, b)` baseline (`bnb_gmp.c`) | 80/80 | — | `8,250.1` nodes | `1.0×` | `~10⁴–10⁵ CPU-h` |
| Naive Full-Slice Affine 3D Bern (`11`-leaf ablation) | 4/11* | — | `3,581` L (`4,812` n) | `~1.0×` | — |
| **Aff3D Polygon-LP + Pure Bern** (`use_sos=False`) | 70/80 | 210/210 | `1,564.6` L | `5.3×` | `1,038 / 611 / — CPU-h` |
| **Aff3D Polygon-LP + `MinLeaf-SOS`** (0-split → SOS) | **80/80 (100%)** | **240/240** | **`118.1` L** (`30.0`b + `88.0`s) | **`69.9×`** (`72.2×` top-50) | `1,326 / 683 / 1,032 CPU-h` |
| **Aff3D Polygon-LP + `LeanOpt-Hybrid`** (≤7b → SOS) | **80/80 (100%)** | **240/240** | **`226.6` L** (`177.5`b + `49.1`s) | **`36.4×`** (`2.0×` fewer SOS) | **`924 / 439 / 513.3 CPU-h`** |

*\*Full-Slice ablation ran on 11 representative leaves at `max_depth=16` (`max_nodes=2000/tri`); 7/11 hit depth cap on tight corners.*  
*Lean CPU-hour projections use actual Lean `v4.33.1` `decide +kernel` measurements on this machine (`kpack_rank_calib.lean`) at `B = 160` (outward 48-bit coefficient truncation).*

**Bottom line:** **`LeanOpt-Hybrid` at `B = 160` achieves `80/80 (100%)` exact verification across every stratum (including Leaf `#174553` at `-2.629e-6`) and projects to `~513 CPU-hours` (stratum-weighted; `439–700 CPU-h` across estimators) for all `256,160` leaves** — i.e., **`~1.2 hours` wall-clock on a 9×48-core cloudtop fleet** (or `~10.7 hours` on a single 48-core machine), reducing the curved `(t, b)` bottleneck by **`~20×–100×`** into an easily tractable Lean kernel build.

---

## 2. Exact Structural Audit of `q9_cover.json.gz` & Pointwise Polynomials

### 2.1 Full-Cover Census (`276,778` total leaves across `37` slabs)
Scanning all `256,160` certified leaves (`20,618` excluded) in `refs/q9_audit_bundle/q9_cover.json.gz`:
- **Compact cutoff:** `Y = 6` universally on **100%** of certified leaves (`256,160 / 256,160`).
- **Dual sparsity:** Average `nnz(lam) = 8.30 / 133`; only **75** of the 133 base rows ever appear with nonzero weight anywhere in the cover.
- **Feature prevalence:**
  - `lorenz`: **`245,844`** leaves (`96.0%`), max `21` items/leaf (`40`–`42` signed hinge terms across `±a` channels). Channel totals: `v = 1.51M`, `u = 930K`, `f = 783K`, `1-b = 54K`, `b = 28K`.
  - `non_lorenz`: **`10,316`** leaves (`4.0%`).
  - `ep3` (`(y - t_q)_+^3`): **`215,730`** leaves (`84.2%`).
  - `low_beta` smooth cuts: `exp_y = 25,717` (`10.0%`), `erf_lin = 22,671` (`8.9%`).
  - `rhc` (`-w sqrt(R_j(a,b))`): **`490`** leaves (`0.19%`), exclusively via rows `99` and `100` (zero instances of rows `101, 102`).
  - `weven` (quartic even-moment cut): **`3`** leaves total (`lids = [4711, 4713, 4714]`).
  - `w1d_tilt` distribution: `{0: 33,069 (12.9%), 1: 618 (0.2%), 2: 3,136 (1.2%), 3: 102,293 (39.9%), 4: 117,044 (45.7%)}`.

### 2.2 Exact Separable Affine-Coupled Structure & Sparsity
In curved `(t, b)` coordinates, $a = (2t - 1)(1 - b)$ inflates every power $a^k$ by $(1-b)^k$ and turns every linear Lorenz hinge into a curved hyperbola. Converting back via exact polynomial division by $(1-b)^{i_a}$ (`sos3d_poly.tb_to_affine_3d`, asserting zero remainder across all 240 benchmark states) yields the **universal exact decomposition** on the triangle $T = \{(a,b) : |a| + b \le 1,\ b \ge 0\} = \operatorname{conv}((-1,0), (1,0), (0,1))$:

$$P_c(a, b, y) = \underbrace{F_{\text{poly},c}(a,b) + \sum_{i} w_i \max(0, L_i(a,b)) - \sum_{j} w_j \sqrt{R_j(a,b)}}_{F_c(a,b)} \;+\; a \cdot A_c(y) \;+\; b \cdot B_c(y) \;+\; C_c(y)$$

Verified exact degree and sparsity bounds across all **80 benchmark leaves (240 states)**:

| Metric | Curved `(t, b, y)` | Affine `(a, b, y)` | Improvement |
|---|---:|---:|---:|
| Max degree in 2D | `deg_t ≤ 8, deg_b ≤ 8` (total 16) | **total `deg_ab ≤ 8`** | **2× lower total deg** |
| Max degree in `y` (`A, B, C`) | `deg_y ≤ 12` (coupled with `(t,b)`) | **`deg_A ≤ 5, deg_B ≤ 4, deg_C ≤ 12`** | **0 nonlinear `(a,b)·y` terms** |
| Avg nonzero monomials / state | `96.8` (max `100.0`) | **`26.5`** (`F: 16.7`, `A+B+C: 9.8`; max `28.7`) | **`3.66×` sparser** |
| Lorenz hinge boundaries | Curved hyperbolas `t = f(b)` | **Exact straight lines** $c_0 + c_a a + c_b b = 0$ | Exact polygon/tri edges |
| Tail `y ≥ 6` (`j = 1..12`) | Full 3D BnB on shifted $u = y - 6$ | **Affine in `(a,b)` → 3 vertices only** | **0 BnB nodes (`240/240` pass)** |

### 2.3 How Each Feature Enters the Affine Certificate
- **`w1d_tilt` (modes 0–4):** Enters only via `q9_extra_params(B, V, r0)` as exact rational coefficients of polynomial tilt terms (`b^2, b, a, y^4`), already folded cleanly into `(F_poly, A, B, C)` with total `deg_ab ≤ 8, deg_y ≤ 12`.
- **`lorenz` hinges:** All 5 channels (`b`, `1-b`, `f = (1-b±a)/2`, `u = (1+a±r_0 b)/2`, `v = (1-a±r_0 b)/2`) become exact rational affine lines $L_i(a,b) \ge 0$. Any crossing hinge is soundly minorized by $\theta_i w_i L_i(a,b)$ for exact rational $\theta_i \in [0, 1]$.
- **`ep3` cubic tails:** $\sum w_q (y - t_q)_+^3$ enters $C_c(y)$ strictly on $y \ge t_q$. On any interval $[y_a, y_b]$ straddling $t_q$, because $(y - t_q)^3 < 0 = (y - t_q)_+^3$ for $y < t_q$, any exact rational $\theta_q \in [0, 1]$ gives the globally sound cubic minorant $\theta_q w_q (y - t_q)^3 \le w_q (y - t_q)_+^3$ without forced splitting!
- **`rhc` radicals (`490` leaves):** Each $-w_j \sqrt{R_j(a,b)}$ ($R_j$ affine) is soundly minorized on any polygon $P$ by the exact AM-GM linear tangent $-w_j (R_j(a,b) + s_j^2)/(2 s_j)$ for rational $s_j > 0$. When RHC error dominates the LP dual gap, $P$ is sliced along the exact affine level line $R_j = 0$ (if crossing zero), $R_j = \text{hi}/4$ (geometric zoom near $\sqrt{0}$), or $R_j = (\text{lo}+\text{hi})/2$.
- **`weven` (`3` leaves):** Folds directly into $F_{\text{poly}}(a,b)$ (degree ≤ 8) and $C(y)$ (degree ≤ 12); requires zero special-casing.
- **`low_beta` (`exp_y`, `erf_lin`):** Exact zero-float `flint.arb` Hermite-recurrence **Taylor-(5,9)** enclosures (`deg_a = 5` on `erf_lin` $a$-term, `deg_1d = 9` on `exp_y` and `erf_lin` $c$-term, both strictly inside `(deg_A ≤ 5, deg_C ≤ 12)`) plus the exact 2D `y = K` slice (`tail0`) and 3-vertex affine tail (`j = 1..12`). Across all 7 `low_beta` benchmark leaves, Taylor-(5,9) cuts exact `y`-segments by **`1.75×`** (`619 → 354`, up to **`2.13×`** on Leaf `#142286`: `177 → 83`):

| Leaf ID | Bucket | Taylor-3 `y`-segs | Taylor-(5,9) `y`-segs | Seg. Reduction | Curved Nodes | `MinLeaf-SOS` L | `LeanOpt` L (`B=160` s) |
|---:|---|---:|---:|---:|---:|---:|---:|
| `5865` | `lowb_expy_only` | 36 | **30** | `1.20×` | 4,584 | 99 | 171 (`5.14 s`) |
| `125268` | `lowb_expy_only` | 63 | **39** | `1.62×` | 14,463 | 280 | 402 (`12.22 s`) |
| `188568` | `lowb_expy_only` | 78 | **42** | `1.86×` | 17,518 | 258 | 353 (`11.24 s`) |
| `5881` | `lowb_erf_lorenz` | 80 | **56** | `1.43×` | 11,944 | 177 | 257 (`7.88 s`) |
| `67731` | `lowb_erf_lorenz` | 106 | **54** | `1.96×` | 23,369 | 297 | 471 (`12.41 s`) |
| `142286` | `lowb_erf_lorenz` | 177 | **83** | **`2.13×`** | 11,508 | 348 | 468 (`15.10 s`) |
| `273082` | `lowb_erf_nolorenz` | 79 | **50** | `1.58×` | 17,592 | **58** (`303.3×`) | **88** (`6.00 s`) |
| **Total** | **7 smooth leaves** | **619** | **354** | **`1.75×`** | `100,978` | `1,517` (`66.6×`) | `2,210` (`70.0 s`) |

---

## 3. Why Full-Arrangement Slicing Fails (`~1.0×`) vs. Polygon-First LP-Dual + Exact 3D SOS (`69.9×`)

### 3.1 Ablation: Naive Full-Arrangement Slicing (`fullslice_ablation12.json`)
A natural first hypothesis was that slicing $T$ by all active Lorenz lines and running pure affine barycentric Bernstein on the resulting kink-free triangles might close almost every triangle in 0–4 splits. We tested this directly on 11 stratified leaves (`sos3d_exact_sos.certify_state_fullslice_bern`):

| Leaf ID | Stratum | Curved `(t,b)` Nodes | Full-Slice Polys / Tris (per state) | Initial 3D Cells | 0-Split Bern % | Full-Slice Leaves (Nodes) | Ratio vs Curved |
|---:|---|---:|---:|---:|---:|---:|---:|
| `174553` | `top50_#1` | 8,548 | `220p / 417t` | 5,004 | 93.8% | `6,545` L (`8,093` n, FL*) | `1.06×` |
| `89490` | `top50_#10` | 5,031 | `170p / 325t` | 2,925 | 95.2% | `3,847` L (`4,775` n, FL*) | `1.05×` |
| `173791` | `top50_#30` | 6,571 | `220p / 417t` | 3,753 | 92.1% | `5,255` L (`6,761` n, FL*) | `0.97×` |
| `5865` | `lowb_expy_only` | 4,584 | `84p / 149t` | 4,470 | 98.3% | `5,060` L (`5,650` n, OK) | `0.81×` |
| `5881` | `lowb_erf_lorenz` | 11,944 | `77p / 133t` | 7,448 | 98.7% | `8,069` L (`8,690` n, OK) | `1.37×` |
| `2418` | `rhc_lorenz` | 4,514 | `15p / 23t` | 138 | 45.7% | `522` L (`911` n, FL*) | `4.95×` |
| `4711` | `weven` | 337 | `1p / 1t` | 3 | 0.0% | `240` L (`477` n, OK) | `0.71×` |
| `4` | `non_lorenz` | 635 | `1p / 1t` | 3 | 0.0% | `763` L (`1,524` n, FL*) | `0.42×` |

**Key lesson:** Even though `92–99%` of full-sliced cells pass 0-split affine Bernstein, the $O(m^2)$ line arrangement creates **3,000–7,400 initial 3D cells** before Bernstein even starts, AND the remaining `2–8%` of cells around the tight interior minimum (`a·y + y^2` curvature) still force deep Bernstein subdivision — giving **`~1.0×`** net compression!

### 3.2 Our Solution: Polygon-First LP-Dual + 5-Block Exact Rational 3D Putinar/SOS
1. **Polygon-First LP-Dual Minorization (`sos3d_exact_sos._solve_opt_theta_dual`):**
   - Start from a single region $T \times [0, 6]$ (or $T \times [y_a, y_b]$ for smooth `low_beta`).
   - Keep **convex polygons** (clipping a convex polygon by a line always yields **2** polygons, never triangulating early into 3!).
   - Solve a tiny HiGHS LP ($\le 45$ vars, `~1–5 ms`) maximizing margin $t$ over $\theta_h \in [0, 1]^{m_h}, \theta_e \in [0, 1]^{m_e}$.
   - If $t^* \le \epsilon$, the LP dual multipliers $\alpha_k \ge 0$ immediately yield the exact non-linearity gap $\Delta_i = \sum_k \alpha_k w_i (\max(0, L_i(p_k)) - \theta_i L_i(p_k))$ for every Lorenz hinge, `ep3` knot, and RHC tangent; we slice along $\arg\max \Delta_i$.
   - Once $t^* > \epsilon$, quantize $\theta$ to exact rationals (`k/1024` or `k/4096`), run up to 2 counterexample cutting-plane rounds on the finer `9×9×25` triangle grid, and **only then** fan-triangulate the convex polygon into `v - 2` triangles.
   - **Result:** Across all 80 benchmark leaves, LP-Dual collapses `151.5` full-slice polygons / `285.0` triangles down to **`28.3` polygons / `41.5` triangles per state** (`5.4×` fewer polygons, `6.9×` fewer triangles).
2. **5-Block Non-Degenerate Newton-Polytope 3D Putinar/SOS (`ExactSOS3DEngine`):**
   - On each triangle $\Delta_2 = \{(v,w) \ge 0, u = 1-v-w \ge 0\}$ × $s \in [-1, 1]$ (where $y = \frac{y_a+y_b}{2} + \frac{y_b-y_a}{2} s$), we use 5 linearly independent PSD blocks (eliminating the $u + v + w = 1$ nullspace):
     - $Q_0$ (mult $1$, `25×25`): 2D degree $\le 4$ (`15` mons) + $s^1..s^6$ (`6` mons) + cross $\{vs, ws, vs^2, ws^2\}$ (`4` mons).
     - $Q_s$ (mult $1 - s^2$, `13×13`): 2D degree $\le 2$ (`6`) + $s^1..s^5$ (`5`) + $\{vs, ws\}$ (`2`).
     - $Q_{uv}, Q_{vw}, Q_{wu}$ (mult $uv, vw, wu$, three `10×10` pure-2D blocks of degree $\le 3$ — **zero `s` dependence!**).
   - Total Newton polytope: only **`160` monomials**; Clarabel solves in `~140–230 ms` with adaptive trace penalty (`tr_pen ∈ {5e-5, 2e-6, 1e-8}` matched to `fmin/sc`).
   - **100% Exact Integer/Rational Verification:** Eigendecompose each symmetric Gram matrix, round $(d_i > 0, p_i \in \mathbb{Z}^{n_b})$ at bits $\in \{14, 16, 22, 30, 38\}$, subtract exact rational $\sum d_i \cdot m \cdot p_i^2$ from $P$, and verify that **all exact rational 3D homogeneous barycentric-Bernstein coefficients of the remainder $R = P - \text{SOS}$ are $\ge 0$**.
   - **Exact 3D Volume Invariant:** Every certified state asserts exact rational volume conservation $\sum \operatorname{area}_2(\Delta_k)(y_{b,k} - y_{a,k}) = 2 K$ (`240/240 = 100%` verified!).
3. **Cost-Aware Hybrid (`LeanOpt-Hybrid`):**
   - Because 1 Lean 3D Bernstein leaf (`9.32 ms` at `B=160`) is `~20×` cheaper than 1 tight 3D SOS leaf (`~200 ms`), trying up to `7` Bernstein leaves (`max_nodes = 13`) before calling SOS eliminates `44%` of all SOS calls (`88.0 → 49.1` SOS leaves/leaf) and cuts Lean `decide +kernel` runtime by **`30–50%`** on medium/heavy Lorenz leaves.

---

## 4. Full 80-Leaf Benchmark Results

### 4.1 Stratified Summary Across All 80 Leaves (50 Tightest + 30 Diverse)

| Stratum (`n`) | Curved `(t,b)` Avg Nodes (Segs) | Full Slice Polys/Tris | LP-Dual Final Polys/Tris | `PureBern` Pass / Avg L | `MinLeaf-SOS` Pass / Avg L (`b + s`) / Ratio | `LeanOpt-Hybrid` Pass / Avg L (`b + s`) | Lean `B=160` s/leaf (`MinSOS` / `LeanOpt`) |
|---|---:|---:|---:|---:|---:|---:|---:|
| **ALL 80 LEAVES** (`80`) | `8,250.1` (`15.8`) | `151.5p / 285.0t` | **`28.3p / 41.5t`** | `70/80` (`1,564.6`) | **80/80** **`118.1`** (`30.0+88.0`, **`69.9×`**) | **80/80** `226.6` (`177.5+49.1`) | `18.64 s` / **`12.98 s`** |
| **Tightest 50** (`50`) | `9,879.3` (`9.6`) | `189.3p / 357.8t` | **`31.8p / 47.5t`** | `40/50` (`2,046.8`) | **50/50** **`136.8`** (`23.9+112.8`, **`72.2×`**) | **50/50** `272.7` (`207.5+65.1`) | `24.07 s` / **`17.07 s`** |
| **Diverse 30** (`30`) | `5,534.7` (`26.0`) | `88.7p / 163.7t` | **`22.6p / 31.4t`** | `30/30` (`921.6`) | **30/30** **`86.9`** (`40.2+46.7`, **`63.7×`**) | **30/30** `149.8` (`127.3+22.4`) | `9.59 s` / **`6.17 s`** |
| ↳ `weven` (all 3) (`3`) | `305.7` (`3.0`) | `1.0p / 1.0t` | `1.0p / 1.0t` | `3/3` (`223.7`) | **3/3** **`5.0`** (`0.0+5.0`, **`61.1×`**) | **3/3** `5.0` (`0.0+5.0`) | `1.13 s` / **`1.13 s`** |
| ↳ `non_lorenz` (`4`) | `428.5` (`3.0`) | `1.0p / 1.0t` | `1.0p / 1.0t` | `4/4` (`366.2`) | **4/4** **`3.0`** (`0.2+2.8`, **`142.8×`**) | **4/4** `3.0` (`0.2+2.8`) | `0.63 s` / **`0.63 s`** |
| ↳ `rhc_nolorenz` (`2`) | `1,365.5` (`7.5`) | `1.0p / 1.0t` | `11.5p / 13.3t` | `2/2` (`779.5`) | **2/2** **`28.5`** (`8.0+20.5`, **`47.9×`**) | **2/2** `34.0` (`16.5+17.5`) | `4.43 s` / **`3.97 s`** |
| ↳ `rhc_lorenz` (`2`) | `6,751.5` (`7.5`) | `26.0p / 43.0t` | `38.7p / 44.7t` | `2/2` (`2,948.5`) | **2/2** **`103.0`** (`31.0+72.0`, **`65.5×`**) | **2/2** `155.5` (`104.0+51.5`) | `15.51 s` / **`12.63 s`** |
| ↳ `lowb_expy_only` (`3`) | `12,188.3` (`59.0`) | `189.7p / 350.3t` | `47.4p / 71.8t` | `3/3` (`762.3`) | **3/3** **`212.3`** (`144.0+68.3`, **`57.4×`**) | **3/3** `308.7` (`277.0+31.7`) | `14.43 s` / **`9.53 s`** |
| ↳ `lowb_erf_lorenz` (`3`) | `15,607.0` (`121.0`) | `197.7p / 365.7t` | `64.6p / 93.1t` | `3/3` (`906.3`) | **3/3** **`274.0`** (`177.7+96.3`, **`57.0×`**) | **3/3** `398.7` (`358.7+40.0`) | `19.52 s` / **`11.80 s`** |
| ↳ `lowb_erf_nolor` (`1`) | `17,592.0` (`79.0`) | `1.0p / 1.0t` | `17.7p / 17.7t` | `1/1` (`569.0`) | **1/1** **`58.0`** (`22.0+36.0`, **`303.3×`**) | **1/1** `88.0` (`63.0+25.0`) | `7.94 s` / **`6.00 s`** |
| ↳ `lorenz_no_ep3` (`2`) | `1,604.0` (`3.0`) | `66.0p / 128.0t` | `11.0p / 13.8t` | `2/2` (`1,036.5`) | **2/2** **`31.0`** (`7.0+24.0`, **`51.7×`**) | **2/2** `57.5` (`42.0+15.5`) | `5.43 s` / **`3.95 s`** |
| ↳ `lorenz_wt0` (`2`) | `2,781.5` (`12.0`) | `100.5p / 183.0t` | `16.3p / 20.7t` | `2/2` (`1,192.0`) | **2/2** **`49.5`** (`12.0+37.5`, **`56.2×`**) | **2/2** `97.0` (`74.5+22.5`) | `7.91 s` / **`5.75 s`** |
| ↳ `lorenz_wt1` (`2`) | `4,824.5` (`10.5`) | `102.0p / 183.0t` | `17.5p / 24.5t` | `2/2` (`1,421.0`) | **2/2** **`64.0`** (`7.5+56.5`, **`75.4×`**) | **2/2** `111.5` (`72.5+39.0`) | `11.80 s` / **`9.62 s`** |
| ↳ `lorenz_wt2` (`2`) | `2,431.5` (`4.5`) | `62.0p / 111.0t` | `8.7p / 14.2t` | `2/2` (`459.0`) | **2/2** **`42.5`** (`3.0+39.5`, **`57.2×`**) | **2/2** `103.0` (`91.5+11.5`) | `8.02 s` / **`3.50 s`** |
| ↳ `lorenz_wt3_heavy` (`2`) | `8,777.0` (`15.0`) | `198.0p / 369.0t` | `29.8p / 43.8t` | `2/2` (`790.0`) | **2/2** **`121.0`** (`22.0+99.0`, **`72.5×`**) | **2/2** `323.5` (`303.5+20.0`) | `18.34 s` / **`7.19 s`** |
| ↳ `lorenz_wt4_heavy` (`2`) | `2,681.0` (`10.5`) | `189.5p / 359.0t` | `24.7p / 36.0t` | `2/2` (`1,342.5`) | **2/2** **`92.5`** (`18.5+74.0`, **`29.0×`**) | **2/2** `246.0` (`220.0+26.0`) | `14.58 s` / **`7.97 s`** |

### 4.2 Spotlight: Leaf `#174553` (Tightest Leaf in Cover) & Hardest Leaves

| Leaf ID | Bucket | `upper_gap` | Curved `(t,b)` Nodes | Full Slice Polys/Tris | `PureBern` Leaves | `MinLeaf-SOS` Leaves (`b+s`, Ratio) | `LeanOpt-Hybrid` Leaves (`b+s`, `B=160` Lean s) |
|---:|---|---:|---:|---:|---:|---:|---:|
| **`174553`** | **`top50_#1` (tightest)** | **`-2.63e-6`** | **`8,548`** | `220p / 417t` | `2,346` (OK) | **`132`** (`16b+116s`, **`64.8×`**) | **`230`** (`150b+80s`, **`19.98 s`**) |
| `110964` | `top50_#2` | `-1.46e-5` | `11,526` | `272p / 513t` | `1,849` (OK) | **`186`** (`22b+164s`, **`62.0×`**) | **`414`** (`333b+81s`, **`22.02 s`**) |
| `91837` | `top50_#3` | `-1.47e-5` | `9,204` | `198p / 377t` | FL (`25k` cap) | **`112`** (`11b+101s`, **`82.2×`**) | **`185`** (`113b+72s`, **`17.83 s`**) |
| `90287` | `top50_#4` | `-1.79e-5` | `6,808` | `178p / 341t` | FL (`25k` cap) | **`121`** (`16b+105s`, **`56.3×`**) | **`232`** (`168b+64s`, **`16.55 s`**) |
| `143755` | `top50_#5` | `-1.84e-5` | `9,195` | `172p / 325t` | `1,706` (OK) | **`119`** (`15b+104s`, **`77.3×`**) | **`251`** (`189b+62s`, **`16.15 s`**) |
| **`110024`** | `top50_#29` **(max nodes)** | `-6.99e-5` | **`38,917`** | `191p / 353t` | `2,681` (OK) | **`270`** (`75b+195s`, **`144.1×`**) | **`546`** (`456b+90s`, **`25.22 s`**) |
| `71456` | `top50_#48` | `-1.09e-4` | `36,459` | `225p / 419t` | `2,733` (OK) | **`268`** (`56b+212s`, **`136.0×`**) | **`520`** (`408b+112s`, **`30.05 s`**) |
| `95349` | `top50_#49` | `-1.09e-4` | `33,891` | `194p / 359t` | `2,444` (OK) | **`202`** (`44b+158s`, **`167.8×`**) | **`375`** (`289b+86s`, **`22.78 s`**) |
| `273082` | `lowb_erf_nolorenz` | `-3.60e-3` | `17,592` | `1p / 1t` | `569` (OK) | **`58`** (`22b+36s`, **`303.3×`**) | **`88`** (`63b+25s`, **`6.00 s`**) |
| `67731` | `lowb_erf_lorenz` | `-8.35e-3` | `23,369` | `225p / 419t` | `1,090` (OK) | **`297`** (`164b+133s`, **`78.7×`**) | **`471`** (`432b+39s`, **`12.41 s`**) |
| `4458` | `rhc_lorenz` | `-5.05e-3` | `8,989` | `37p / 63t` | `2,778` (OK) | **`105`** (`34b+71s`, **`85.6×`**) | **`165`** (`116b+49s`, **`12.27 s`**) |
| `4711` | `weven` | `-1.25e-1` | `337` | `1p / 1t` | `240` (OK) | **`5`** (`0b+5s`, **`67.4×`**) | **`5`** (`0b+5s`, **`1.14 s`**) |
| `4` | `non_lorenz` | `-1.09e-1` | `635` | `1p / 1t` | `866` (OK) | **`3`** (`0b+3s`, **`211.7×`**) | **`3`** (`0b+3s`, **`0.65 s`**) |

**Anatomy of Leaf `#174553` (`gap = -2.629e-6`, `40` Lorenz hinges, `3` `ep3` knots):**
- `c = -1`: **2 leaves** (`1` 0-split Bern + `1` exact SOS, `0` Lorenz splits!, `dep = 1`, `vol = 12` exact).
- `c =  0`: **5 leaves** (`2` 0-split Bern + `3` exact SOS, `0` Lorenz splits!, `dep = 4`, `vol = 12` exact).
- `c = +1`: **125 leaves** (`13` Bern + `112` exact SOS in `MinLeaf-SOS`, or `147` Bern + `76` SOS in `LeanOpt-Hybrid`), where a tight cluster of active hinges around $(a,b) \approx (+1, 0)$ genuinely forces local slicing.

---

## 5. Sibling-Leaf Coarsening Study (Slabs 0, 15, 30)

Using [`generators/sos3d_coarsen.py`](sos3d_coarsen.py), we tested bottom-up recursive sibling-leaf re-merging (`R`-axis right-child exact reuse where $r_0 = R_{\text{hi}}$ preserves pointwise positivity identically for non-`erf_lin` leaves; plus `B`/`V` child/blend + $h_0$ slack boost verified by `exact_q9.verify()`) across three representative slabs:

| Slab ID | Regime | Roots Tested | Orig. Cert Leaves | Merged Cert Leaves | Merges | Reduction | Compression | Merge Breakdown |
|---:|---|---:|---:|---:|---:|---:|---:|---|
| **Slab 0** | Low-$\rho$ (`w1d_tilt=0`) | `600 / 600` (all) | `808` | **`504`** | `304` | **`37.6%`** | **`1.60×`** | `R_exact_reuse=211` (`66%` of `R`), `B=42`, `V=51` |
| **Slab 15** | Mid-$\rho$ peak density (`w1d_tilt=3,4`) | `40 / 144` | `300` | **`300`** | `0` | **`0.0%`** | **`1.00×`** | `0/38 R`, `0/34 B`, `0/45 V` |
| **Slab 30** | High-$\rho$ (`w1d_tilt=3,4`) | `120 / 576` | `1,397` | **`1,298`** | `99` | **`7.1%`** | **`1.08×`** | `R_exact_reuse=91` (`34%` of `R`), `R_tilt4=3`, `R_erf=1`, `V_blend=4` |

**Structural root cause:** Inspecting `exact_q9.combined_q9` reveals why Slab 0 merges `37.6%` while Slab 15 merges `0.0%` without full cover-generator LP re-solving:
- On **Slab 0** (`w1d_tilt = 0`, rows `115–132` inactive), widening $B$ or $V$ barely perturbs the pointwise polynomial, so child-dual reuse + $h_0$ margin boost succeeds on `95%` of `B` splits and `57%` of `V` splits, plus `66%` of `R` splits via zero-cost reuse.
- On **Slabs 15 & 30** (`w1d_tilt = 3, 4`), $B$ and $V$ directly enter `q9_extra_params(B, V, r0)` (`tilt_w`, `tilt_d0`, `m_tilt`), shifting the linear spectral-tilt slopes and creating a slight negative vertex on the wider parent box even when `anchor_expectation_q9` still has negative gap (`17/30` on Slab 15, `11/30` on Slab 30). Meanwhile, `R`-axis exact reuse remains completely free and still captures `34%` of `R`-pairs on Slab 30.
- **Engineering takeaway:** Budget conservatively for **`~5–8%`** free global leaf reduction from zero-LP `R`-reuse + low-$\rho$ coarsening (not `2×–3×`). Do **not** depend on post-hoc coarsening — the `~36×–70×` affine Polygon-LP + 3D SOS compression already solves Bottleneck #1 on every leaf independently.

---

## 6. Empirically Calibrated Lean `v4.33.1` `decide +kernel` Projections (`256,160` Leaves)

### 6.1 Pure-`Init` Lean `v4.33.1` Microbenchmarks (`kpack_rank_calib.lean`)
Following `QStab.Stage3.KPack`, we wrote pure-`Init` (zero Mathlib imports!) Kronecker-packed 3D evaluators in Lean `v4.33.1` (`LEAN_NUM_THREADS=2`, `lake env lean`) using **direct `Int.add`/`Int.sub`/`Int.mul`** (avoiding `HAdd`/`HMul` typeclass overhead) and a flat **`structure Vec13`** (avoiding `Array.get!` kernel overhead, holding the 13 `y`-chunks of an `81`-slot 2D `(u, v, w)` packed GMP integer):

| Lean `v4.33.1` `decide +kernel` Check (22-bit `p_i, d_i`) | `B = 160` (48-bit outward trunc.) | `B = 320` (exact untruncated) | Truncation Speedup |
|---|---:|---:|---:|
| **3D deg-(8,12) Bernstein leaf** (`50` checks) | `466 ms` → **`9.32 ms / leaf`** | `850 ms` → **`17.0 ms / leaf`** | **`1.82×`** |
| **3D SOS leaf, rank `(12 3D + 10 2D)`** (`20` checks) | `1.98 s` → **`99.0 ms / leaf`** | `5.03 s` → **`251.5 ms / leaf`** | **`2.54×`** |
| **3D SOS leaf, rank `(30 3D + 25 2D)`** (`20` checks) | `4.05 s` → **`202.5 ms / leaf`** | `7.77 s` → **`388.5 ms / leaf`** | **`1.92×`** |

Exact rank-calibrated Lean `decide +kernel` runtime models matching all 6 measurements to `< 0.3 ms`:
- **`B = 160` (Recommended — outward 48-bit truncation):** $T_{160} = 9.32 N_{\text{Bern}} + 30.0 N_{\text{SOS}} + 4.31 \sum n_{\text{sq3}} + 1.72 \sum n_{\text{sq2}}\text{ ms}$.
- **`B = 320` (Untruncated exact rational):** $T_{320} = 17.0 N_{\text{Bern}} + 160.2 N_{\text{SOS}} + 5.71 \sum n_{\text{sq3}} + 2.28 \sum n_{\text{sq2}}\text{ ms}$.

**Why outward 48-bit truncation (`B = 160`) is a free `~2×` Lean win:** Without truncation, stacking 5–10 exact rational polygon line intersections inflates vertex denominators (`med maxB = 458`, `max = 722`). Truncating the polynomial coefficients of $P(v, w, s)$ outwardly to $2^{-48}$ and subtracting the exact $\ell_1$ rounding residual $\sum |e_k|$ from the constant term $c_{0,0,0}$ is sound in 3 lines of Lean (since $|v^i w^j s^k| \le 1$ on $\Delta_2 \times [-1,1]$) and caps `den(P) = 2^{48}`, keeping `B ≤ 160` (`81 × 160 = 12,960`-bit GMP integers) on every triangle!

### 6.2 Projected Total Lean `decide +kernel` CPU-Hours Across All `256,160` Leaves

| Estimator (Cover avg = `6,248` curved nodes/leaf) | `LeanOpt-Hybrid` (`B = 160`) | `LeanOpt-Hybrid` (`B = 160` + `8%` coarsen) | `MinLeaf-SOS` (`B = 160`) | `LeanOpt-Hybrid` (`B = 320` untrunc.) |
|---|---:|---:|---:|---:|
| **Stratum-Weighted Cover Census** *(primary)* | **`513.3 CPU-h`** | **`472.2 CPU-h`** | `1,031.9 CPU-h` | `951.5 CPU-h` |
| **Diverse-30 Avg** (`avg = 5,535` curved nodes) | **`438.9 CPU-h`** | **`403.8 CPU-h`** | `682.5 CPU-h` | `815.9 CPU-h` |
| **Node-Normalized 80-Leaf** (`× 6248 / 8250`) | **`699.5 CPU-h`** | **`643.5 CPU-h`** | `1,004.5 CPU-h` | `1,290.2 CPU-h` |
| **Unweighted 80-Leaf** *(hard-skewed: 62.5% top-50!)* | `923.7 CPU-h` | `849.8 CPU-h` | `1,326.4 CPU-h` | `1,703.7 CPU-h` |

*Wall-clock build time for **`513 CPU-hours`** (`LeanOpt-Hybrid`, `B = 160`):*
- On **9 cloudtops × 48 cores (`432` cores)**: **`~1.19 hours` (`71 minutes`)**!
- On **1 machine × 48 cores**: **`~10.7 hours` (single overnight build)**!
- Compare against naive curved `(t, b)` replay (`1.60B` nodes × `10–30 ms` ≈ `4,400–13,300+ CPU-h` even with ideal KPack, or `10⁴–10⁵ CPU-h` with unoptimized `Rat` / degree-16 arithmetic).

---

## 7. Recommended Lean Checker Architecture (`YuQ9/Cert/Poly3D*.lean`)

To maximize kernel speed while maintaining strict **G1** trust hygiene (pure-`Init` computational core, `decide +kernel` / `rfl`, zero `native_decide`/`sorry`/metaprogramming, axioms strictly $\subseteq \{\text{propext}, \text{Quot.sound}, \text{Classical.choice}\}$), we recommend a 4-module architecture modeled directly on `QStab.Stage3.KPack*` and `YuHalf.Cert.Ball96*`:

### 7.1 Module Layout
1. **`YuQ9/Cert/Poly3DDefs.lean`** *(pure `Init`, ZERO Mathlib imports)*
   - `structure Ctx2D` (precomputed $X = 2^B, X^2, X^3, X^4, Y = 2^{9B}, \dots, Y^4, \text{TOP}$ for `B = 160`, packing `9×9 = 81` 2D homogeneous barycentric slots into 1 GMP `Int`).
   - `structure Vec13` (13 flat `Int` fields for `y`-degrees `0..12` — **never** `Array Int`).
   - Exact compact certificate AST:
     - `structure RatQ` (`num : Int`, `den : Nat`)
     - `structure Poly3DData` (sparse `(ia, ib, iy)` or separated `(F_ab, A_y, B_y, C_y)` integer coefficients + common denominator)
     - `structure TriGeom` (`v0 v1 v2 : RatQ × RatQ`, `ya yb : RatQ`, exact `theta_h : List RatQ`, `theta_e : List RatQ`, `rhc_s : List RatQ`)
     - `inductive LeafCert3D | bern (pTrunc : Vec13) | sos (pTrunc : Vec13) (dScale : Nat) (sq3 : List (Nat × Vec25)) (sq2 : List (Nat × Vec10))`
     - `structure StateCert3D` (`tailCheck : Bool`, `cells : List (TriGeom × LeafCert3D)`)
2. **`YuQ9/Cert/Poly3DKernel.lean`** *(pure `Init`, ZERO Mathlib imports)*
   - **Direct `Int.add`/`Int.sub`/`Int.mul` arithmetic everywhere** (zero `+`/`*` typeclass lookups in hot loops!).
   - **`checkCover3D`:** Verifies exact domain tiling of $T \times [0, K]$ via either (a) explicit exact **BSP split tree** (`SplitTree`: `| leaf cert | cutLine (c0 ca cb) pos neg | cutY t lo hi`) so tiling soundness is structural induction with **zero overlap/area arithmetic**, OR (b) exact rational polygon-clip replay (`SplitTree` is strictly cleaner and ~10 lines to prove sound!).
     > **Key recommendation:** Emit the Polygon-First LP-Dual partition as a **binary `SplitTree`** (`cutLine L`, `cutY t`, `bisectEdge`, `triangulatePoly`, `leaf cert`)! Proving $\forall (a,b,y) \in T \times [0,K],\ \text{evalTree} \implies P(a,b,y) \ge 0$ is a **15-line structural induction** (`L(a,b) ≥ 0 ∨ L(a,b) ≤ 0`, `y ≤ t ∨ y ≥ t`), completely eliminating computational-geometry overlap/winding proofs in Lean!
   - **`checkTailAffine`:** Evaluates the 12 exact `y`-derivatives ($j = 1..12$) at $y = K$ at the 3 vertices $(-1,0), (1,0), (0,1)$ (`36` rational sign checks).
   - **`checkTrunc48`:** Checks that integer `pTrunc` plus exact $\ell_1$ error bound on $c_{0,0,0}$ lower-bounds the exact polynomial on the triangle.
   - **`checkBernLeaf` / `checkSosLeaf`:** Single-pass `Ctx2D` Kronecker evaluation in `Vec13` + `Nat.land z ctx.TOP == 0` nonnegativity check across all `81 × 13 = 1,053` homogeneous Bernstein slots.
3. **`YuQ9/Cert/Poly3DSound.lean`** *(imports `Mathlib` + `Poly3DKernel`)*
   - Proves the exact soundness bridge (once for the entire project, independent of the `256,160` leaves!):
     - `checkTailAffine_sound`: Affine convexity on $T$ + Taylor expansion at $y = K$ $\implies \partial_y^j P(a,b,K) \ge 0$ for all $(a,b) \in T$.
     - `minorant_lorenz_sound`: $0 \le \theta \le 1 \implies \theta w L \le w \max(0, L)$.
     - `minorant_ep3_sound`: $0 \le \theta \le 1 \implies \theta w (y - t)^3 \le w \max(0, y - t)^3$.
     - `minorant_rhc_sound`: $s > 0, R \ge 0 \implies -w (R + s^2)/(2s) \le -w \sqrt{R}$.
     - `trunc48_sound`: Outward 48-bit truncation with $\ell_1$ constant shift lower-bounds $P$ on $\Delta_2 \times [-1,1]$.
     - `checkBernLeaf_sound` & `checkSosLeaf_sound`: Unpacks `Ctx2D` Kronecker integer via the standard carry-free majorant bound (mirroring `QStab.Stage3.KPackSound`) $\implies R(u,v,w,s) \ge 0$ and $\text{SOS}(u,v,w,s) \ge 0 \implies P(u,v,w,s) \ge 0$.
     - `checkState3D_sound`: Structural induction over `SplitTree` combining all leaves + `checkTailAffine_sound` $\implies \forall (a,b) \in T, \forall y \ge 0,\ P_c(a,b,y) \ge 0$.
4. **`YuQ9/Cert/Poly3DData/Shard_0000..0511.lean`** *(512 parallel shards × ~500 leaves/shard)*
   - Each shard imports ONLY `Poly3DKernel` (pure `Init` — sub-second `.olean` load, `< 400 MB` RAM per worker!) and proves `theorem shard_k_ok : checkShard shard_k = true := by decide +kernel` in `~1 CPU-hour / shard` (~5–15 min/shard if split into `1,024` shards of `250` leaves = `~30 min` per shard on 1 core!).
   - **Estimated uncompressed certificate size:** With `LeanOpt-Hybrid` (`~178` Bern leaves at ~200 bytes + `~49` SOS leaves at ~3 KB ≈ `~180 KB/leaf`), `256,160` leaves ≈ `~46 GB` raw text (or `~10–15 GB` with compact base-64/integer encoding or sparse `p_i` encoding; sharded into 1,024–2,048 `.lean` files of `~10–25 MB` each, well within Lean's elaboration budget when stored as packed `Int`/`ByteArray` literals).

### 7.2 Remaining Engineering Risks & Mitigations
1. **Lean elaboration size for SOS square lists:** Storing `~49` SOS leaves × `~60` squares × `15` ints ≈ `44,000` integers per cover leaf as Lean AST `List` expressions can slow elaboration. **Mitigation:** Pack each square's integer vector into a single base-$2^{32}$ `Int` literal (1 `Int` per square instead of `25` AST nodes — **`25×` smaller Lean AST** and `10×` faster elaboration, unpacked inside the kernel by `Nat.shiftRight` / `Nat.land`!).
2. **Generator wall-clock across `256,160` leaves:** Current Python `LeanOpt-Hybrid` averages `~45 s/leaf` single-core (when running only `LeanOpt-Hybrid`, not all 3 modes!), i.e. `~3,200` Python CPU-hours (`~7.4 hours` wall-clock on 9×48 cores). Skipping redundant `PureBern` and `MinLeaf-SOS` passes plus warm-starting Clarabel cuts Python generation time to `~15–25 s/leaf` (`~3–4 hours` wall-clock on 9×48 cores).
3. **Zero-float `low_beta` Taylor-(5,9) Lean soundness:** Needs `Ball96` (or `ExpBound`/`ErfBound` from Track A/B2) to verify the 1D Taylor-(5,9) remainder certificates on the `~10%` `low_beta` leaves; all coefficients stay strictly inside `deg_A ≤ 5, deg_C ≤ 12`, so the 3D checker itself needs **zero** special-case logic for `low_beta`.

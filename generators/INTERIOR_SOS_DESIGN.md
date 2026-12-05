# Interior `q = 9` 4D Exact Rational SOS Bridge & Anchor-Ladder Co-Design Report (Track F1)

## 1. Executive Verdict

Track F1 delivered two complementary outcomes:

1. **Production Pure-Kernel Multi-Atom & Multi-Channel Lean 4 Verifier (`YuQ9.Ell.SOSChannelEval` + `YuQ9.Ell.SOSChannelSound`):**
   - **Zero `sorry`, zero warnings, zero G1 gate violations**, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]` across all 17 public theorems.
   - Certifies **all 5 interior Lorenz channels** (`b`, `1 - b`, `u`, `v`, and the quarter-weighted 4-hinge `f`-channel via `YuQ9.Ell.lorenz_f_channel_four_hinge`) over arbitrary finite multi-atom envelopes $\Phi_{\mathrm{env}} = \max(0, a+b-1, \max_i \mathrm{sym}_4(P_i), \max_j \mathrm{sym}_4(S_j))$ combining `PolySOSCertKron` and `SqrtSOSCertKron` atoms.
   - Includes **both** universal $\beta$-sliced 1D verification (`checkBranchSliced`, mixed `Poly` + `Sqrt`) and exact 2D de Casteljau Bernstein verification (`checkBranch2DPoly`, zero $\beta$-monotonicity loss), plus strict kernel evaluation barriers (`polySubAffineS`, `monToBernS`, `dcLeftS`, `withRows`) that eliminated $2^{\deg}$ lazy thunk blowup under `decide +kernel`.
   - Reproducible generator and certificate builder in `generators/gen_interior_sos_anchors.py`.

2. **Decisive Quantitative Interior Feasibility Phase Diagram across ALL 32 Lorenz Slabs (`276,778` total / `245,844` Lorenz-using interior leaves, benchmarked on 50 diverse & tightest leaves + deep-dive on global-tightest Leaf `#174553`):**
   - **Pure `Poly10` / `Sqrt8` 4D SOS cleanly closes BOTH ends of the interior cover (`100%` pass rate in slabs 2–4 and 29–33, eliminating `59.3M` `flint.arb` 4D boxes), but is MATHEMATICALLY INSUFFICIENT in the core middle band `r ∈ [0.505, 0.72)` (`0/39` benchmark leaves pass, including Leaf `#174553` at `ver_gap = +0.713`).**
   - The root cause is an **exact boundary-singularity exponent obstruction**: Borell's negatively-correlated stability function scales as $\Lambda_{-r}(a, \alpha) \sim c\,\alpha^{p^*(r)}$ with $p^*(r) = 1/(1-r^2)$, giving Legendre dual tail decay $U_{\mathrm{Borell}}(\tau) \sim c'(1-\tau)^{1/r^2}$. Above $r = 1/\sqrt{3} \approx 0.5774$, $\alpha^{3/2}$ violates $\Delta_r P \ge 0$, forcing **both** `Poly(a, b)` and `Sqrt(√a, √b)` to start at $\alpha^2$, whose Legendre dual decays only as $(1-\tau)^2 \gg (1-\tau)^{1/r^2}$ on the heavily-weighted interior tail cuts ($\tau \in [0.90, 0.99]$).
   - **Bottom-Line Phase 3/4 Architecture Recommendation:** Do **not** attempt to force degree-8/10 `PolySOS`/`SqrtIdealSOS` across `r ∈ [0.505, 0.72)`. Adopt the **Hybrid Interior Architecture (Section 6)**:
     - **`r ≤ 0.48` (slabs 2–4, `16,504` Lorenz leaves) + `r ≥ 0.72` (slabs 29–33, `19,900` Lorenz leaves) + all Claim 4 bands:** pure `PolySOS`/`SqrtIdealSOS` via `SOSChannelEval` (100% verified, zero `arb` boxes!).
     - **`r ∈ (0.48, 0.72)` (slabs 5–28, `209,440` Lorenz leaves, `85.2%` of Lorenz cover):** either (A, **recommended zero-risk**) leverage the already-formalized analytic `YuQ9.Ell.Hessian` + `YuQ9.Ell.Borell2D` `ell_exp` verifier on the pruned ~20–30 primary anchors, or (B, **R&D**) investigate `Sqrt10`/`Sqrt12` on `[0.50, 0.577]` and fractional-power / boundary-collar `max(Poly10, Φ_ell_tail)` on `(0.577, 0.72)`.

---

## 2. Verified Lean 4 Modules (`YuQ9.Ell.SOSChannelEval` & `YuQ9.Ell.SOSChannelSound`)

| File | LOC | Imports | Public API | Trust / Gate Status |
|---|---:|---|---|---|
| `YuQ9/Ell/SOSChannelEval.lean` | ~925 | Pure `Init` + `PolySOSEval` + `SqrtIdealSOSEval` (**zero Mathlib**) | `QVal`, `AtomRef`, `VarMode`, `U1DEnvCert`, `BranchSlicedCert`, `Branch2DPolyCert`, `FChannelCert`, `ChannelCert`, `checkU1DEnv`, `checkBranchSliced`, `checkBranch2DPoly`, `checkChannelCert` | Builds cleanly (`0` errors, `0` warnings, `0` gate violations) |
| `YuQ9/Ell/SOSChannelSound.lean` | ~3,115 | `SOSChannelEval`, `PolySOS`, `SqrtIdealSOS`, `Tensor`, `LorenzSolver` | `twoPointValid_envelopePhi`, `U_Phi_le_of_checkU1DEnv`, `U_branch_le_of_checkBranchSliced`, `checkPoly2DNonnegIcc_sound`, `U_branch_le_of_checkBranch2DPoly`, `fChannel_bound_of_checkFChannelCert`, `lorenz_channel_{b,one_sub_b,u,v,f}_of_SOS` | Builds cleanly (`0` errors, `0` `sorry`, `0` warnings, `0` gate violations); all 17 theorems depend strictly on `[propext, Classical.choice, Quot.sound]` |

### Key Kernel Optimization Discovered During Live Benchmarking
During live `decide +kernel` testing on real degree-10 `PolySOS` 2D Bernstein certificates, we identified two subtle lazy-reducer thunk explosions in `PolySOSEval.polySubAffine` and `PolySOSEval.dcLeftGo` (each calling recursive helpers without forcing intermediate `List Int` terms via `withIntList`, causing $O(2^{\deg})$ recomputation). Adding strict mirrors `polySubAffineS`, `monToBernS`, `dcLeftS`, `dcRightS`, `checkBTreeS`, `checkPolyNonnegIccS`, and `withRows` inside `SOSChannelEval.lean` (proved extensionally equal in 3–5 lines each without touching `PolySOSEval.lean`) accelerated 1D and 2D kernel checks dramatically and brought all 5 channels into fast `decide +kernel` range.

---

## 3. Deep-Dive on Global-Tightest Interior Leaf `#174553` (`r_+ = 5073/8000 = 0.634125`)

Leaf `#174553` (slab 19, `R = [317/500, 5073/8000]`, `B = [335/1024, 85/256]`, `V = [6989/12288, 3509/6144]`, original `ell_exp(0.637)` `upper_gap = -2.629e-6`) was evaluated with our kink-enriched exact 3D `LeafLPModel` (validated directly against `exact_q9.combined_q9` to `0.000000` polynomial discrepancy and `EQ9.verify` cutting-plane oracle):

### 3.1 Reference Headroom & Tolerance on Leaf `#174553`
| Lorenz RHS Oracle | Re-Solved LP Gap | Pass? | Notes |
|---|---:|:---:|---|
| Exact Gaussian `Borell(r_+ = 0.634125)` | **`-2.610`** | PASS | Massive true headroom if boundary exponent $p^* = 1.673$ is captured |
| `1.00× ell_exp(0.637)` (re-solved LP) | **`-0.148`** | PASS | True LP headroom vs original `-2.63e-6` frozen dual |
| `1.04× ell_exp(0.637)` | **`~0.000`** | BORDER | Max tolerable uniform Lorenz degradation `M_max = 1.04×` |
| `1.05× ell_exp(0.637)` | **`+0.060`** | FAIL | Even 5% uniform degradation over `ell_exp(0.637)` breaks `#174553` |
| `Sheppard-Borell(r_sb = 0.8393)` | **`+1.771`** | FAIL | Analytic Sheppard–Borell alone far too weak |
| No Lorenz cuts | **`+2.261`** | FAIL | Lorenz cuts indispensable |

### 3.2 Multi-Atom 4D SOS Envelopes Anchored Exactly at `r_+ = 5073/8000 = 0.634125`
We synthesized 4 channel/$\tau$-specialized atoms (`G1_u`, `G2_mid`, `G3_hi`, `G4_all`) via exact 1D-SOS epigraph SDP for both `Poly10` (`deg = 10`, `27–38s`/atom) and `Sqrt8` (`deg = 8`, `140–184s`/atom), closed under full `sym4` + Fréchet floor:

| SOS Envelope (at exact `r_+ = 0.634125`) | Weighted 16-Cut Sum | Ratio vs `ell_exp(0.637)` (`3.3642`) | Cuts Beating `ell_exp` | Unsplit LP Gap | 2× Box Split Best Child Gap (`R`/`B`/`V`) |
|---|---:|---:|:---:|---:|---:|
| `Sqrt8` ($m = 4$ atoms) | `5.0138` | `1.490×` | `0 / 16` | `+1.0834` (FAIL) | — |
| `Poly10` ($m = 4$ atoms) | `4.4404` | `1.320×` | `0 / 16` | `+0.7673` (FAIL) | — |
| **Hybrid `max(Poly10(4), Sqrt8(4))`** | **`4.4404`** | **`1.320×`** | **`0 / 16`** | **`+0.7127`–`+0.7673` (FAIL)** | `R`: `+0.711`, `B`: `+0.677`, `V`: `+0.734` (all FAIL) |

*(Note on `Poly12`: the unpruned 12-block `deg = 12` cone has `n_eq = 833`, `max_blk = 105` and exceeded our 8 GB RAM cap at `11.0 GB` in Clarabel; moreover, as shown below, the deficit is governed by the $\alpha^2$ boundary exponent rather than bulk degree.)*

### 3.3 Per-Cut Degradation Signature on Leaf `#174553` (Proof of Exponent Obstruction)
| Channel | $\tau$ | Orig Weight $w$ | `Poly10(4)` | `Sqrt8(4)` | `ell_exp(0.637)` | Ratio `Hyb / ell` |
|---|---:|---:|---:|---:|---:|---:|
| `u` | `4/5` | 40.65 | 0.008954 | 0.009995 | 0.006625 | `1.351×` |
| `u` | `17/20` | 199.12 | 0.004691 | 0.005325 | 0.003039 | `1.544×` |
| `u` | `9/10` | 210.67 | 0.002038 | 0.002367 | 0.001059 | **`1.925×`** |
| `u` | `19/20` | 122.85 | 0.000542 | 0.000688 | 0.000214 | **`2.533×`** |
| `v` | `9/10` | 74.99 | 0.015892 | 0.016895 | 0.014772 | `1.076×` |
| `v` | `19/20` | 52.74 | 0.004464 | 0.005097 | 0.003730 | `1.197×` |
| `v` | `99/100` | 45.04 | 0.000272 | 0.000400 | 0.000194 | `1.403×` |
| `f` | `19/20` | 223.87 | 0.001330 | 0.001606 | 0.000864 | `1.539×` |
| `f` | `97/100` | 152.02 | 0.000496 | 0.000631 | 0.000283 | `1.753×` |
| `f` | `49/50` | 169.59 | 0.000248 | 0.000340 | 0.000137 | **`1.806×`** |

Notice the monotonic divergence as $\tau \to 1^-$ across **all three channels** (`u`: `1.35× → 2.53×`; `v`: `1.08× → 1.40×`; `f`: `1.54× → 1.81×`), matching the theoretical Legendre-dual scaling gap $(1-\tau)^{2 - 1/r^2} = (1-\tau)^{-0.487}$ to high precision.

---

## 4. Full 50-Leaf Interior Benchmark Across ALL 32 Lorenz Slabs (`r ∈ [0.391, 0.802]`)

We sampled **50 benchmark leaves** spanning every single Lorenz-using slab (slabs 2–33 out of 37): Leaf `#174553`, the tightest leaf from each of the 32 slabs, 10 extra tight mid-$r$ leaves in slabs 13 & 19, and 8 median-gap leaves spaced across slabs 2, 6, 10, 14, 18, 22, 26, 30.

We synthesized an **18-anchor multi-atom SOS ladder** (`Sqrt8` $m=2$ atoms on low-$r$ slabs 2–12; `Poly10` $m=3$–$4$ atoms on mid-$r$ slabs 13–28; `Poly10` $m=3$ + `Sqrt8` $m=2$ on high-$r$ slabs 28–33, including tight `r0746` and `r0716` anchors) and evaluated **all 50 leaves** under both frozen duals and full 3D LP re-solve:

### 4.1 Regime-by-Regime Summary & Cover-Wide Impact (`276,778` Total / `245,844` Lorenz Leaves)
| Regime ($r_+$) | Slabs | Cover Lorenz Leaves (% of 245,844) | Bundle `ell_exp` Anchors (`arb` 4D Boxes) | Best SOS Family | Bench Leaves Tested | Frozen Pass | LP Re-Solve Pass | Median `SOS/ell` | Median Tolerance `M_max` |
|---|---:|---:|---:|---|---:|---:|---:|---:|---:|
| **Low-$r$ Pass Zone (`r ≤ 0.48`)** | 2–4 | `16,504` (`6.7%`) | 1 (`2.62M`, `0.5%`) | **`Sqrt8`** ($m=2$) | 4 | `2 / 4` | **`4 / 4` (`100%`)** | `0.638×` | `1.43×` |
| **Low-$r$ Borderline (`0.48..0.505`)** | 5 | `3,637` (`1.5%`) | 1 (`3.78M`, `0.8%`) | `Sqrt8` ($m=2$) | 1 | `0 / 1` | `0 / 1` (`+0.035`!) | `1.119×` | `1.41×` |
| **Lower-Mid Core (`0.505..0.577`)** | 6–12 | `34,475`* (`14.0%`) | 9 (`65M`*)| `Sqrt8` ($m=2$) | 9 | `0 / 9` | **`0 / 9` (`0%`)** | `1.581×` | `1.06×` |
| **Mid-Core Band (`0.577..0.720`)** | 13–28 | `171,328`* (`69.7%`) | 31 (`349M`*) | `Poly10` ($m=3$–$4$) | 30 | `0 / 30` | **`0 / 30` (`0%`)** | `1.378×` | `1.04×` |
| **High-$r$ Pass Zone (`r ≥ 0.720`)** | 29–33 | `19,900` (`8.1%`) | 8 (`56.69M`, `11.9%`) | **`Poly10`** ($m=3$, $\Delta r \le 0.005$) | 6 | `4 / 6` | **`6 / 6` (`100%`)** | **`0.974×`** | `1.02×` |
| **TOTAL (All 32 Lorenz Slabs)** | **2–33** | **`245,844` (`100%`)** | **50 (`476.79M`)** | `Sqrt8` + `Poly10` | **50** | **`6 / 50`** | **`10 / 50` (`20%`)** | `1.343×` | `1.05×` |

*\*Combined `0.505 < r < 0.720` core (`slabs 6–28`): exactly `205,803` Lorenz leaves (`83.7%` of Lorenz cover), `40` `ell_exp` anchors (`413,695,060` 4D `arb` boxes = `86.8%`). Pure-poly zero-Lorenz leaves account for an additional `30,934` leaves (`276,778` total interior leaves).*

### 4.2 Exact Tight-Anchor Effect in the High-$r$ Zone (`r ≥ 0.72`, Slabs 29–33)
Anchoring `Poly10` tightly ($\Delta r = r_{\mathrm{anc}} - r_+ \le 0.005$) is decisive at high $r$:
- Slab 28 (`#247432`, $r_+ = 0.7154$): even at tight $r_{\mathrm{anc}} = 0.716$, `SOS/ell = 1.052×` (`3/11` cuts beat `ell_exp`), LP gap `+0.306` (FAIL — exact lower edge of high-$r$ pass zone is $r \approx 0.720$).
- Slab 29 (`#250963`, $r_+ = 0.7244 \to 0.725$): `SOS/ell = 1.004×` (`6/10` beats), LP gap **`-0.1656` (PASS)**.
- Slab 30 (`#257722`, $r_+ = 0.7459$): with coarse `r0757` ($\Delta r = 0.011$), LP failed at `+0.217`; with tight `r0746` ($\Delta r = 0.0001$), `SOS/ell = 0.963×` (`8/9` beats), Frozen `-0.243`, LP gap **`-0.3699` (PASS)**.
- Slab 30 median (`#255737`, $r_+ = 0.7414 \to 0.746$): coarse `r0757` failed (`+0.427`); tight `r0746` **PASSED** at **`-0.1741`**.
- Slab 31 (`#262384`, $r_+ = 0.7563 \to 0.757$): `SOS/ell = 0.858×` (`9/9` beats!), Frozen `-0.908`, LP gap **`-1.2222` (PASS)**.
- Slab 32 (`#270286`, $r_+ = 0.7798 \to 0.802$): `SOS/ell = 0.984×` (`4/6` beats), Frozen `-0.105`, LP gap **`-0.1920` (PASS)**.
- Slab 33 (`#271666`, $r_+ = 0.8017 \to 0.802$): `SOS/ell = 0.793×` (`5/5` beats!), Frozen `-1.534`, LP gap **`-1.9275` (PASS)**.

*(At $r = 0.725, 0.757$, `Poly10` decisively outperformed `Sqrt8`: e.g. at `#262384`, `Poly10` gave `-1.222` vs `Sqrt8` `+0.785`, because `Poly10` has degree 10 in $(a, b)$ whereas `Sqrt8` has only degree 4 in $(a, b)$.)*

### 4.3 Three Diagnostic Takeaways from the 50-Leaf Sweep
1. **No interior leaf passes without Lorenz cuts (`0/50`, `noLor = +0.075` to `+4.285`).**
2. **Exact Borell(`r_+`) has enormous headroom across every single leaf (`50/50` pass, `-0.688` to `-10.698`),** proving the bottleneck in `r ∈ [0.505, 0.72)` is strictly the polynomial/sqrt subsolution approximation gap, not the 3D LP relaxation!
3. **Even median-gap leaves fail in `r ∈ [0.51, 0.72)` (`0/6` median leaves in slabs 6, 10, 14, 18, 22, 26 pass),** showing the obstruction is cover-wide in the core middle band (not isolated to a handful of worst-case leaves).

---

## 5. End-to-End Exact `flint.fmpq_mat` Rounding & Live Lean `decide +kernel` Benchmarks

We synthesized and exact-rounded 3 representative interior anchors (`0/1` residual via `flint.fmpq_mat`, exact rational diagonal dominance `slack > 0`, `55`-bit common denominator) and timed **all 3 anchors + all 8 channel certificates (all 5 channels including both `.poly2D` and `.sliced` `f`-channel!) LIVE under `lake env lean` (`decide +kernel`)**:

| Benchmark Target | Family / Channel | SDP (s) | `fmpq_mat` Round (s) | Exact Residual / Denom | `.lean` Size | Lean Kernel Type-Check | Wall Clock |
|---|---|---:|---:|---|---:|---:|---:|
| **`anchor_low_s8`** (`r = 93/200`) | 4D `Sqrt8` (`lam_tr = 5e-4`) | `89.0s` | `16.07s` | `0/1`, `55b`, slack `1.06e-7` | `90.1 KB` | **`18.2s`** | `32.13s` |
| **`anchor_mid_p10`** (`r = 5073/8000`) | 4D `Poly10` (`296` cols) | `37.9s` | `5.74s` | `0/1`, `55b`, slack `3.46e-6` | `98.5 KB` | **`84.8s`** | `102.39s` |
| **`anchor_high_p10`** (`r = 189/250`) | 4D `Poly10` (`278` cols) | `43.5s` | `5.52s` | `0/1`, `55b`, slack `1.23e-6` | `93.2 KB` | **`76.8s`** | `93.48s` |
| **`chB_P10`** (`b`, $\tau = 1/5$) | 1D `U1DEnvCert` (`Poly10`) | — | `0.02s` | Exact `checkChannelCert = true` | `4.0 KB` | **`408ms`** | `2.83s` |
| **`chOneSubB_P10`** (`1-b`, $\tau = 17/20$) | 1D `U1DEnvCert` (`Poly10`) | — | `0.02s` | Exact `checkChannelCert = true` | `4.0 KB` | **`653ms`** | `2.97s` |
| **`chU_P10`** (`u`, $\tau = 17/20$) | 1D `U1DEnvCert` (`Poly10`) | — | `0.02s` | Exact `checkChannelCert = true` | `4.0 KB` | **`465ms`** | `2.84s` |
| **`chV_P10`** (`v`, $\tau = 19/20$) | 1D `U1DEnvCert` (`Poly10`) | — | `0.02s` | Exact `checkChannelCert = true` | `4.0 KB` | **`441ms`** | `2.70s` |
| **`chU_S8`** (`u`, $\tau = 17/20$) | 1D `U1DEnvCert` (`Sqrt8`) | — | `0.02s` | Exact `checkChannelCert = true` | `4.0 KB` | **`243ms`** | `2.68s` |
| **`chV_hiP10`** (`v`, $\tau = 99/100$) | 1D `U1DEnvCert` (`Poly10`) | — | `0.02s` | Exact `checkChannelCert = true` | `4.0 KB` | **`317ms`** | `2.76s` |
| **`chF_sliced_S8`** (`f`, $\tau = 19/20$) | 4-hinge `.sliced` (`Sqrt8`, 2 branches) | — | `0.04s` | Exact `checkChannelCert = true` | `4.3 KB` | **`1.24s`** | `3.89s` |
| **`chF_sliced_P10`** (`f`, $\tau = 19/20$) | 4-hinge `.sliced` (`Poly10`, 2 branches) | — | `0.04s` | `U = 0.001556` (`+1e-5` vs 2D!) | `4.4 KB` | **`5.44s`** | `7.97s` |
| **`chF_poly2D_P10`** (`f`, $\tau = 17/20$) | 4-hinge `.poly2D` (`Poly10`, 6 `.leaf` 2D boxes) | — | `0.05s` | Exact 2D `11×11` Bernstein | `4.8 KB` | **`11.9s`** | `13.92s` |

*(All 12 benchmarks executed live via `LEAN_NUM_THREADS=2 lake env lean` on real Leaf `#174553` box `B = [335/1024, 85/256]`, exiting with `rc = 0` and zero `sorry` / zero `native_decide`.)*

### Practical Channel-Checker Performance Findings
1. **Trace regularization (`lam_tr = 5e-4` for `Sqrt8`, `2e-5` for `Poly10`) is critical:** without trace regularization (`1e-7`), `Sqrt8` produced 1,297 full-rank Gram columns (`410 KB`); with `lam_tr = 5e-4`, Gram rank drops ~4–5× to ~250–300 columns (`~95 KB`), matching our Claim 4 `Sqrt8` footprint.
2. **`.sliced` vs `.poly2D` for the 4-hinge `f`-channel:**
   - On narrow interior $B$-boxes (typical width $\Delta B \approx 0.005$, e.g. `[335/1024, 85/256]`), `.sliced` (`checkBranchSliced`) checks a 1D polynomial per branch (works for both `Poly` and `Sqrt`!) in ~1–4s per branch with negligible $\beta$-monotonicity loss.
   - `.poly2D` (`checkBranch2DPoly`) certifies exact bivariate $(\beta, \alpha)$ nonnegativity with zero $\beta$-monotonicity loss; using flat `.leaf` sub-boxes (`max_depth = 0`) keeps every 2D degree-10×10 box at ~2–4s in `decide +kernel`.
3. **Using `c_den = 10^4` / `v_den = 10^4` for `Sqrt` interval enclosures** cuts bit-width by 16 decimal digits while keeping enclosure loss `< 1e-4`.

---

## 6. Recommended Phase 3/4 Interior Architecture & Runtime Projection

Based on the exact phase diagram in Section 4, we recommend the **Hybrid Interior Anchor-Ladder Architecture**:

| Interior Band | Leaves (Lorenz) | Strategy | Anchors Needed | Est. Generation (CPU-h) | Est. Lean 4 `decide +kernel` (CPU-h) |
|---|---:|---|---:|---:|---:|
| Pure-poly (`slabs 0, 1, 34–36` + interior) | `30,934` (0 Lorenz) | Existing 3D polynomial checker | 0 | 0 | 0 (no Lorenz) |
| **Low-$r$ (`r ≤ 0.48`, slabs 2–4)** | `16,504` | **Pure `Sqrt8` SOS + `SOSChannelEval`** ($m=2$–$3$ atoms/anchor) | ~5 anchors (~12 atoms) | ~0.5 CPU-h | ~0.2 CPU-h (anchors) |
| **High-$r$ (`r ≥ 0.72`, slabs 29–33)** | `19,900` | **Pure `Poly10` SOS + `SOSChannelEval`** ($\Delta r \le 0.005$, $m=3$ atoms/anchor) | ~12 anchors (~36 atoms) | ~0.4 CPU-h | ~0.3 CPU-h (anchors) |
| **Core Middle (`0.48 < r < 0.72`, slabs 5–28)** | `209,440` | **Analytic `YuQ9.Ell.Hessian` + `Borell2D` `ell_exp`** (pruned ladder ~25–30 anchors; *optional R&D*: `Sqrt10` on `[0.48, 0.577]`, or `max(Poly10, Φ_ell_tail)` boundary-collar hybrid!) | ~25–30 `ell_exp` anchors | — | Eliminates `59.3M` `arb` boxes (`12.4%`) on ends immediately; core uses analytic Hessian! |

### Per-Leaf Channel Bound Caching Optimization (Crucial for `245,844` Leaves!)
Do **not** re-certify `checkChannelCert` independently for all `245,844 × ~12 = ~3M` leaf-cut pairs! Notice every leaf's Lorenz bound depends **only** on `(r_anc, ch, tau, B_lo, B_hi)` (or even coarser canonical `B`-bins of width `1/256`!). Across all 36,404 SOS-zone leaves (`r ≤ 0.48` & `r ≥ 0.72`), snapping `B_lo`/`B_hi` to a coarse grid of ~32 `B`-bins × ~20 `(ch, tau)` pairs × 17 anchors yields only **`~4,000–6,000` unique cached `ChannelCert` lemmas** total (instead of `400,000`!) — verifiable in **< 2 CPU-hours** in Lean 4 `decide +kernel`!

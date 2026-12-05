/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Ell.EllTwoPtBridgeSpec
import YuQ9.Interior.Slab03EllLorenz
import YuQ9.Interior.Slab04EllLorenz
import YuQ9.Interior.Slab05EllLorenz
import YuQ9.Interior.Slab06EllLorenz
import YuQ9.Interior.Slab07EllLorenz
import YuQ9.Interior.Slab08EllLorenz
import YuQ9.Interior.Slab09EllLorenz
import YuQ9.Interior.Slab10EllLorenz
import YuQ9.Interior.Slab11EllLorenz
import YuQ9.Interior.Slab12EllLorenz
import YuQ9.Interior.Slab13EllLorenz
import YuQ9.Interior.Slab14EllLorenz
import YuQ9.Interior.Slab15EllLorenz
import YuQ9.Interior.Slab16EllLorenz
import YuQ9.Interior.Slab17EllLorenz
import YuQ9.Interior.Slab18EllLorenz
import YuQ9.Interior.Slab19EllLorenz
import YuQ9.Interior.Slab20EllLorenz
import YuQ9.Interior.Slab21EllLorenz
import YuQ9.Interior.Slab22EllLorenz
import YuQ9.Interior.Slab23EllLorenz
import YuQ9.Interior.Slab24EllLorenz
import YuQ9.Interior.Slab25EllLorenz
import YuQ9.Interior.Slab26EllLorenz
import YuQ9.Interior.Slab27EllLorenz
import YuQ9.Interior.Slab28EllLorenz
import YuQ9.Interior.Slab29EllLorenz
import YuQ9.Interior.Slab30EllLorenz
import YuQ9.Interior.Slab31EllLorenz

/-!
# `YuQ9.Interior.EllLorenzAll`: Unified 29-Slab (`Slabs 03..31`) Elliptic-Cone Lorenz Umbrella

Plugs ALL `29 / 29` `Slab{03..31}EllLorenz` certificates (`87` theorems: `u1dArr_valid`,
`ub1Arr_valid`, `smoothLorenz_of_twoPt`) directly into Track F2's `48`-anchor Stage-2 seam
`YuQ9.Ell.TwoPtBridge.All48EllTwoPtHyp` (with exact definitional `rfl` bridge
`ellAnchorTwoPtHyp_<tag>_of_twoPt` from each `TwoPointValid` anchor theorem).

Together with the `8 / 8` unconditional outer slabs (`00..02, 32..36`) in `YuQ9.Interior.Assembly`,
this completes the full `37 / 37`-slab Lorenz backbone with `0.0` slack.

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open YuQ9.Ell
open YuQ9.Ell.TwoPtBridge
open YuQ9.Interior.EllAnchor
open YuQ9.Cert.LeafPolyBridge (LorenzCutValid)
open YuQ9.Interior.LorenzAdapter (U1DSummaryValid)

/-- Unified `29`-slab (`Slabs 03..31`) Lorenz certification bundle (`87` properties): valid
`u1dArr` + `ub1Arr` summary tables (ready for `std` `DataGrid` cuts) and full `smooth` Lorenz cuts. -/
structure All29EllLorenzCert : Prop where
  slab03_u1dArr : ∀ s ∈ Slab03EllSummaries.u1dArr.toList, U1DSummaryValid s
  slab03_ub1Arr : ∀ s ∈ Slab03EllSummaries.ub1Arr.toList, Ub1SummaryValid s
  slab03_smoothLorenz : ∀ sh ∈ Slab03Data.smoothShards, ∀ lf ∈ sh, ∀ u ∈ lf.base.lorenz,
    LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u
  slab04_u1dArr : ∀ s ∈ Slab04EllSummaries.u1dArr.toList, U1DSummaryValid s
  slab04_ub1Arr : ∀ s ∈ Slab04EllSummaries.ub1Arr.toList, Ub1SummaryValid s
  slab04_smoothLorenz : ∀ sh ∈ Slab04Data.smoothShards, ∀ lf ∈ sh, ∀ u ∈ lf.base.lorenz,
    LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u
  slab05_u1dArr : ∀ s ∈ Slab05EllSummaries.u1dArr.toList, U1DSummaryValid s
  slab05_ub1Arr : ∀ s ∈ Slab05EllSummaries.ub1Arr.toList, Ub1SummaryValid s
  slab05_smoothLorenz : ∀ sh ∈ Slab05Data.smoothShards, ∀ lf ∈ sh, ∀ u ∈ lf.base.lorenz,
    LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u
  slab06_u1dArr : ∀ s ∈ Slab06EllSummaries.u1dArr.toList, U1DSummaryValid s
  slab06_ub1Arr : ∀ s ∈ Slab06EllSummaries.ub1Arr.toList, Ub1SummaryValid s
  slab06_smoothLorenz : ∀ sh ∈ Slab06Data.smoothShards, ∀ lf ∈ sh, ∀ u ∈ lf.base.lorenz,
    LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u
  slab07_u1dArr : ∀ s ∈ Slab07EllSummaries.u1dArr.toList, U1DSummaryValid s
  slab07_ub1Arr : ∀ s ∈ Slab07EllSummaries.ub1Arr.toList, Ub1SummaryValid s
  slab07_smoothLorenz : ∀ sh ∈ Slab07Data.smoothShards, ∀ lf ∈ sh, ∀ u ∈ lf.base.lorenz,
    LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u
  slab08_u1dArr : ∀ s ∈ Slab08EllSummaries.u1dArr.toList, U1DSummaryValid s
  slab08_ub1Arr : ∀ s ∈ Slab08EllSummaries.ub1Arr.toList, Ub1SummaryValid s
  slab08_smoothLorenz : ∀ sh ∈ Slab08Data.smoothShards, ∀ lf ∈ sh, ∀ u ∈ lf.base.lorenz,
    LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u
  slab09_u1dArr : ∀ s ∈ Slab09EllSummaries.u1dArr.toList, U1DSummaryValid s
  slab09_ub1Arr : ∀ s ∈ Slab09EllSummaries.ub1Arr.toList, Ub1SummaryValid s
  slab09_smoothLorenz : ∀ sh ∈ Slab09Data.smoothShards, ∀ lf ∈ sh, ∀ u ∈ lf.base.lorenz,
    LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u
  slab10_u1dArr : ∀ s ∈ Slab10EllSummaries.u1dArr.toList, U1DSummaryValid s
  slab10_ub1Arr : ∀ s ∈ Slab10EllSummaries.ub1Arr.toList, Ub1SummaryValid s
  slab10_smoothLorenz : ∀ sh ∈ Slab10Data.smoothShards, ∀ lf ∈ sh, ∀ u ∈ lf.base.lorenz,
    LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u
  slab11_u1dArr : ∀ s ∈ Slab11EllSummaries.u1dArr.toList, U1DSummaryValid s
  slab11_ub1Arr : ∀ s ∈ Slab11EllSummaries.ub1Arr.toList, Ub1SummaryValid s
  slab11_smoothLorenz : ∀ sh ∈ Slab11Data.smoothShards, ∀ lf ∈ sh, ∀ u ∈ lf.base.lorenz,
    LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u
  slab12_u1dArr : ∀ s ∈ Slab12EllSummaries.u1dArr.toList, U1DSummaryValid s
  slab12_ub1Arr : ∀ s ∈ Slab12EllSummaries.ub1Arr.toList, Ub1SummaryValid s
  slab12_smoothLorenz : ∀ sh ∈ Slab12Data.smoothShards, ∀ lf ∈ sh, ∀ u ∈ lf.base.lorenz,
    LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u
  slab13_u1dArr : ∀ s ∈ Slab13EllSummaries.u1dArr.toList, U1DSummaryValid s
  slab13_ub1Arr : ∀ s ∈ Slab13EllSummaries.ub1Arr.toList, Ub1SummaryValid s
  slab13_smoothLorenz : ∀ sh ∈ Slab13Data.smoothShards, ∀ lf ∈ sh, ∀ u ∈ lf.base.lorenz,
    LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u
  slab14_u1dArr : ∀ s ∈ Slab14EllSummaries.u1dArr.toList, U1DSummaryValid s
  slab14_ub1Arr : ∀ s ∈ Slab14EllSummaries.ub1Arr.toList, Ub1SummaryValid s
  slab14_smoothLorenz : ∀ sh ∈ Slab14Data.smoothShards, ∀ lf ∈ sh, ∀ u ∈ lf.base.lorenz,
    LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u
  slab15_u1dArr : ∀ s ∈ Slab15EllSummaries.u1dArr.toList, U1DSummaryValid s
  slab15_ub1Arr : ∀ s ∈ Slab15EllSummaries.ub1Arr.toList, Ub1SummaryValid s
  slab15_smoothLorenz : ∀ sh ∈ Slab15Data.smoothShards, ∀ lf ∈ sh, ∀ u ∈ lf.base.lorenz,
    LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u
  slab16_u1dArr : ∀ s ∈ Slab16EllSummaries.u1dArr.toList, U1DSummaryValid s
  slab16_ub1Arr : ∀ s ∈ Slab16EllSummaries.ub1Arr.toList, Ub1SummaryValid s
  slab16_smoothLorenz : ∀ sh ∈ Slab16Data.smoothShards, ∀ lf ∈ sh, ∀ u ∈ lf.base.lorenz,
    LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u
  slab17_u1dArr : ∀ s ∈ Slab17EllSummaries.u1dArr.toList, U1DSummaryValid s
  slab17_ub1Arr : ∀ s ∈ Slab17EllSummaries.ub1Arr.toList, Ub1SummaryValid s
  slab17_smoothLorenz : ∀ sh ∈ Slab17Data.smoothShards, ∀ lf ∈ sh, ∀ u ∈ lf.base.lorenz,
    LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u
  slab18_u1dArr : ∀ s ∈ Slab18EllSummaries.u1dArr.toList, U1DSummaryValid s
  slab18_ub1Arr : ∀ s ∈ Slab18EllSummaries.ub1Arr.toList, Ub1SummaryValid s
  slab18_smoothLorenz : ∀ sh ∈ Slab18Data.smoothShards, ∀ lf ∈ sh, ∀ u ∈ lf.base.lorenz,
    LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u
  slab19_u1dArr : ∀ s ∈ Slab19EllSummaries.u1dArr.toList, U1DSummaryValid s
  slab19_ub1Arr : ∀ s ∈ Slab19EllSummaries.ub1Arr.toList, Ub1SummaryValid s
  slab19_smoothLorenz : ∀ sh ∈ Slab19Data.smoothShards, ∀ lf ∈ sh, ∀ u ∈ lf.base.lorenz,
    LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u
  slab20_u1dArr : ∀ s ∈ Slab20EllSummaries.u1dArr.toList, U1DSummaryValid s
  slab20_ub1Arr : ∀ s ∈ Slab20EllSummaries.ub1Arr.toList, Ub1SummaryValid s
  slab20_smoothLorenz : ∀ sh ∈ Slab20Data.smoothShards, ∀ lf ∈ sh, ∀ u ∈ lf.base.lorenz,
    LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u
  slab21_u1dArr : ∀ s ∈ Slab21EllSummaries.u1dArr.toList, U1DSummaryValid s
  slab21_ub1Arr : ∀ s ∈ Slab21EllSummaries.ub1Arr.toList, Ub1SummaryValid s
  slab21_smoothLorenz : ∀ sh ∈ Slab21Data.smoothShards, ∀ lf ∈ sh, ∀ u ∈ lf.base.lorenz,
    LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u
  slab22_u1dArr : ∀ s ∈ Slab22EllSummaries.u1dArr.toList, U1DSummaryValid s
  slab22_ub1Arr : ∀ s ∈ Slab22EllSummaries.ub1Arr.toList, Ub1SummaryValid s
  slab22_smoothLorenz : ∀ sh ∈ Slab22Data.smoothShards, ∀ lf ∈ sh, ∀ u ∈ lf.base.lorenz,
    LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u
  slab23_u1dArr : ∀ s ∈ Slab23EllSummaries.u1dArr.toList, U1DSummaryValid s
  slab23_ub1Arr : ∀ s ∈ Slab23EllSummaries.ub1Arr.toList, Ub1SummaryValid s
  slab23_smoothLorenz : ∀ sh ∈ Slab23Data.smoothShards, ∀ lf ∈ sh, ∀ u ∈ lf.base.lorenz,
    LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u
  slab24_u1dArr : ∀ s ∈ Slab24EllSummaries.u1dArr.toList, U1DSummaryValid s
  slab24_ub1Arr : ∀ s ∈ Slab24EllSummaries.ub1Arr.toList, Ub1SummaryValid s
  slab24_smoothLorenz : ∀ sh ∈ Slab24Data.smoothShards, ∀ lf ∈ sh, ∀ u ∈ lf.base.lorenz,
    LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u
  slab25_u1dArr : ∀ s ∈ Slab25EllSummaries.u1dArr.toList, U1DSummaryValid s
  slab25_ub1Arr : ∀ s ∈ Slab25EllSummaries.ub1Arr.toList, Ub1SummaryValid s
  slab25_smoothLorenz : ∀ sh ∈ Slab25Data.smoothShards, ∀ lf ∈ sh, ∀ u ∈ lf.base.lorenz,
    LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u
  slab26_u1dArr : ∀ s ∈ Slab26EllSummaries.u1dArr.toList, U1DSummaryValid s
  slab26_ub1Arr : ∀ s ∈ Slab26EllSummaries.ub1Arr.toList, Ub1SummaryValid s
  slab26_smoothLorenz : ∀ sh ∈ Slab26Data.smoothShards, ∀ lf ∈ sh, ∀ u ∈ lf.base.lorenz,
    LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u
  slab27_u1dArr : ∀ s ∈ Slab27EllSummaries.u1dArr.toList, U1DSummaryValid s
  slab27_ub1Arr : ∀ s ∈ Slab27EllSummaries.ub1Arr.toList, Ub1SummaryValid s
  slab27_smoothLorenz : ∀ sh ∈ Slab27Data.smoothShards, ∀ lf ∈ sh, ∀ u ∈ lf.base.lorenz,
    LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u
  slab28_u1dArr : ∀ s ∈ Slab28EllSummaries.u1dArr.toList, U1DSummaryValid s
  slab28_ub1Arr : ∀ s ∈ Slab28EllSummaries.ub1Arr.toList, Ub1SummaryValid s
  slab28_smoothLorenz : ∀ sh ∈ Slab28Data.smoothShards, ∀ lf ∈ sh, ∀ u ∈ lf.base.lorenz,
    LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u
  slab29_u1dArr : ∀ s ∈ Slab29EllSummaries.u1dArr.toList, U1DSummaryValid s
  slab29_ub1Arr : ∀ s ∈ Slab29EllSummaries.ub1Arr.toList, Ub1SummaryValid s
  slab29_smoothLorenz : ∀ sh ∈ Slab29Data.smoothShards, ∀ lf ∈ sh, ∀ u ∈ lf.base.lorenz,
    LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u
  slab30_u1dArr : ∀ s ∈ Slab30EllSummaries.u1dArr.toList, U1DSummaryValid s
  slab30_ub1Arr : ∀ s ∈ Slab30EllSummaries.ub1Arr.toList, Ub1SummaryValid s
  slab30_smoothLorenz : ∀ sh ∈ Slab30Data.smoothShards, ∀ lf ∈ sh, ∀ u ∈ lf.base.lorenz,
    LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u
  slab31_u1dArr : ∀ s ∈ Slab31EllSummaries.u1dArr.toList, U1DSummaryValid s
  slab31_ub1Arr : ∀ s ∈ Slab31EllSummaries.ub1Arr.toList, Ub1SummaryValid s
  slab31_smoothLorenz : ∀ sh ∈ Slab31Data.smoothShards, ∀ lf ∈ sh, ∀ u ∈ lf.base.lorenz,
    LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u

/-- One-line unified discharge of all `29 / 29` `Slab{03..31}EllLorenz` certificates (`87` theorems)
from Track F2's bundled `48`-anchor Stage-2 seam `All48EllTwoPtHyp`. -/
theorem all29_ellLorenz_of_all48TwoPt (h48 : All48EllTwoPtHyp) : All29EllLorenzCert where
  slab03_u1dArr := slab03_u1dArr_valid h48.r0465
  slab03_ub1Arr := slab03_ub1Arr_valid h48.r0465
  slab03_smoothLorenz := slab03_smoothLorenz_of_twoPt h48.r0465
  slab04_u1dArr := slab04_u1dArr_valid h48.r0495
  slab04_ub1Arr := slab04_ub1Arr_valid h48.r0495
  slab04_smoothLorenz := slab04_smoothLorenz_of_twoPt h48.r0495
  slab05_u1dArr := slab05_u1dArr_valid h48.r0514
  slab05_ub1Arr := slab05_ub1Arr_valid h48.r0514
  slab05_smoothLorenz := slab05_smoothLorenz_of_twoPt h48.r0514
  slab06_u1dArr := slab06_u1dArr_valid h48.r0530
  slab06_ub1Arr := slab06_ub1Arr_valid h48.r0530
  slab06_smoothLorenz := slab06_smoothLorenz_of_twoPt h48.r0530
  slab07_u1dArr := slab07_u1dArr_valid h48.r0542
  slab07_ub1Arr := slab07_ub1Arr_valid h48.r0542
  slab07_smoothLorenz := slab07_smoothLorenz_of_twoPt h48.r0542
  slab08_u1dArr := slab08_u1dArr_valid h48.r0548
  slab08_ub1Arr := slab08_ub1Arr_valid h48.r0548
  slab08_smoothLorenz := slab08_smoothLorenz_of_twoPt h48.r0548
  slab09_u1dArr := slab09_u1dArr_valid h48.r0556
  slab09_ub1Arr := slab09_ub1Arr_valid h48.r0556
  slab09_smoothLorenz := slab09_smoothLorenz_of_twoPt h48.r0556
  slab10_u1dArr := slab10_u1dArr_valid h48.r0564
  slab10_ub1Arr := slab10_ub1Arr_valid h48.r0564
  slab10_smoothLorenz := slab10_smoothLorenz_of_twoPt h48.r0564
  slab11_u1dArr := slab11_u1dArr_valid h48.r0572
  slab11_ub1Arr := slab11_ub1Arr_valid h48.r0572
  slab11_smoothLorenz := slab11_smoothLorenz_of_twoPt h48.r0572
  slab12_u1dArr := slab12_u1dArr_valid h48.r05760 h48.r0580
  slab12_ub1Arr := slab12_ub1Arr_valid h48.r05760 h48.r0580
  slab12_smoothLorenz := slab12_smoothLorenz_of_twoPt h48.r05760 h48.r0580
  slab13_u1dArr := slab13_u1dArr_valid h48.r05840 h48.r0588
  slab13_ub1Arr := slab13_ub1Arr_valid h48.r05840 h48.r0588
  slab13_smoothLorenz := slab13_smoothLorenz_of_twoPt h48.r05840 h48.r0588
  slab14_u1dArr := slab14_u1dArr_valid h48.r05920 h48.r0596
  slab14_ub1Arr := slab14_ub1Arr_valid h48.r05920 h48.r0596
  slab14_smoothLorenz := slab14_smoothLorenz_of_twoPt h48.r05920 h48.r0596
  slab15_u1dArr := slab15_u1dArr_valid h48.r06000 h48.r0604
  slab15_ub1Arr := slab15_ub1Arr_valid h48.r06000 h48.r0604
  slab15_smoothLorenz := slab15_smoothLorenz_of_twoPt h48.r06000 h48.r0604
  slab16_u1dArr := slab16_u1dArr_valid h48.r06080 h48.r0612
  slab16_ub1Arr := slab16_ub1Arr_valid h48.r06080 h48.r0612
  slab16_smoothLorenz := slab16_smoothLorenz_of_twoPt h48.r06080 h48.r0612
  slab17_u1dArr := slab17_u1dArr_valid h48.r06160 h48.r0620
  slab17_ub1Arr := slab17_ub1Arr_valid h48.r06160 h48.r0620
  slab17_smoothLorenz := slab17_smoothLorenz_of_twoPt h48.r06160 h48.r0620
  slab18_u1dArr := slab18_u1dArr_valid h48.r06245 h48.r0629
  slab18_ub1Arr := slab18_ub1Arr_valid h48.r06245 h48.r0629
  slab18_smoothLorenz := slab18_smoothLorenz_of_twoPt h48.r06245 h48.r0629
  slab19_u1dArr := slab19_u1dArr_valid h48.r06330 h48.r0637
  slab19_ub1Arr := slab19_ub1Arr_valid h48.r06330 h48.r0637
  slab19_smoothLorenz := slab19_smoothLorenz_of_twoPt h48.r06330 h48.r0637
  slab20_u1dArr := slab20_u1dArr_valid h48.r06410 h48.r0645
  slab20_ub1Arr := slab20_ub1Arr_valid h48.r06410 h48.r0645
  slab20_smoothLorenz := slab20_smoothLorenz_of_twoPt h48.r06410 h48.r0645
  slab21_u1dArr := slab21_u1dArr_valid h48.r06490 h48.r0653
  slab21_ub1Arr := slab21_ub1Arr_valid h48.r06490 h48.r0653
  slab21_smoothLorenz := slab21_smoothLorenz_of_twoPt h48.r06490 h48.r0653
  slab22_u1dArr := slab22_u1dArr_valid h48.r06570 h48.r0661
  slab22_ub1Arr := slab22_ub1Arr_valid h48.r06570 h48.r0661
  slab22_smoothLorenz := slab22_smoothLorenz_of_twoPt h48.r06570 h48.r0661
  slab23_u1dArr := slab23_u1dArr_valid h48.r06650 h48.r0669
  slab23_ub1Arr := slab23_ub1Arr_valid h48.r06650 h48.r0669
  slab23_smoothLorenz := slab23_smoothLorenz_of_twoPt h48.r06650 h48.r0669
  slab24_u1dArr := slab24_u1dArr_valid h48.r06725 h48.r0676
  slab24_ub1Arr := slab24_ub1Arr_valid h48.r06725 h48.r0676
  slab24_smoothLorenz := slab24_smoothLorenz_of_twoPt h48.r06725 h48.r0676
  slab25_u1dArr := slab25_u1dArr_valid h48.r06815 h48.r0687
  slab25_ub1Arr := slab25_ub1Arr_valid h48.r06815 h48.r0687
  slab25_smoothLorenz := slab25_smoothLorenz_of_twoPt h48.r06815 h48.r0687
  slab26_u1dArr := slab26_u1dArr_valid h48.r06925 h48.r0698
  slab26_ub1Arr := slab26_ub1Arr_valid h48.r06925 h48.r0698
  slab26_smoothLorenz := slab26_smoothLorenz_of_twoPt h48.r06925 h48.r0698
  slab27_u1dArr := slab27_u1dArr_valid h48.r07040 h48.r0710
  slab27_ub1Arr := slab27_ub1Arr_valid h48.r07040 h48.r0710
  slab27_smoothLorenz := slab27_smoothLorenz_of_twoPt h48.r07040 h48.r0710
  slab28_u1dArr := slab28_u1dArr_valid h48.r07165 h48.r0723
  slab28_ub1Arr := slab28_ub1Arr_valid h48.r07165 h48.r0723
  slab28_smoothLorenz := slab28_smoothLorenz_of_twoPt h48.r07165 h48.r0723
  slab29_u1dArr := slab29_u1dArr_valid h48.r07305 h48.r0738
  slab29_ub1Arr := slab29_ub1Arr_valid h48.r07305 h48.r0738
  slab29_smoothLorenz := slab29_smoothLorenz_of_twoPt h48.r07305 h48.r0738
  slab30_u1dArr := slab30_u1dArr_valid h48.r07470 h48.r0756
  slab30_ub1Arr := slab30_ub1Arr_valid h48.r07470 h48.r0756
  slab30_smoothLorenz := slab30_smoothLorenz_of_twoPt h48.r07470 h48.r0756
  slab31_u1dArr := slab31_u1dArr_valid h48.r0778
  slab31_ub1Arr := slab31_ub1Arr_valid h48.r0778
  slab31_smoothLorenz := slab31_smoothLorenz_of_twoPt h48.r0778

/-- Exact constructor of `All48EllTwoPtHyp` from the `48` raw Stage-2 `TwoPointValid` anchor theorems
(`YuQ9.Ell.EllR<Tag>_twoPointValid`, `r0465 .. r0778`). -/
theorem all48EllTwoPtHyp_of_twoPointValid
    (h_r0465 : TwoPointValid (ellSpecQToReal EllR0465Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0465Hess_spec)))
    (h_r0495 : TwoPointValid (ellSpecQToReal EllR0495Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0495Hess_spec)))
    (h_r0514 : TwoPointValid (ellSpecQToReal EllR0514Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0514Hess_spec)))
    (h_r0530 : TwoPointValid (ellSpecQToReal EllR0530Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0530Hess_spec)))
    (h_r0542 : TwoPointValid (ellSpecQToReal EllR0542Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0542Hess_spec)))
    (h_r0548 : TwoPointValid (ellSpecQToReal EllR0548Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0548Hess_spec)))
    (h_r0556 : TwoPointValid (ellSpecQToReal EllR0556Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0556Hess_spec)))
    (h_r0564 : TwoPointValid (ellSpecQToReal EllR0564Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0564Hess_spec)))
    (h_r0572 : TwoPointValid (ellSpecQToReal EllR0572Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0572Hess_spec)))
    (h_r05760 : TwoPointValid (ellSpecQToReal EllR05760Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR05760Hess_spec)))
    (h_r0580 : TwoPointValid (ellSpecQToReal EllR0580Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0580Hess_spec)))
    (h_r05840 : TwoPointValid (ellSpecQToReal EllR05840Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR05840Hess_spec)))
    (h_r0588 : TwoPointValid (ellSpecQToReal EllR0588Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0588Hess_spec)))
    (h_r05920 : TwoPointValid (ellSpecQToReal EllR05920Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR05920Hess_spec)))
    (h_r0596 : TwoPointValid (ellSpecQToReal EllR0596Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0596Hess_spec)))
    (h_r06000 : TwoPointValid (ellSpecQToReal EllR06000Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR06000Hess_spec)))
    (h_r0604 : TwoPointValid (ellSpecQToReal EllR0604Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0604Hess_spec)))
    (h_r06080 : TwoPointValid (ellSpecQToReal EllR06080Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR06080Hess_spec)))
    (h_r0612 : TwoPointValid (ellSpecQToReal EllR0612Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0612Hess_spec)))
    (h_r06160 : TwoPointValid (ellSpecQToReal EllR06160Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR06160Hess_spec)))
    (h_r0620 : TwoPointValid (ellSpecQToReal EllR0620Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0620Hess_spec)))
    (h_r06245 : TwoPointValid (ellSpecQToReal EllR06245Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR06245Hess_spec)))
    (h_r0629 : TwoPointValid (ellSpecQToReal EllR0629Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0629Hess_spec)))
    (h_r06330 : TwoPointValid (ellSpecQToReal EllR06330Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR06330Hess_spec)))
    (h_r0637 : TwoPointValid (ellSpecQToReal EllR0637Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0637Hess_spec)))
    (h_r06410 : TwoPointValid (ellSpecQToReal EllR06410Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR06410Hess_spec)))
    (h_r0645 : TwoPointValid (ellSpecQToReal EllR0645Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0645Hess_spec)))
    (h_r06490 : TwoPointValid (ellSpecQToReal EllR06490Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR06490Hess_spec)))
    (h_r0653 : TwoPointValid (ellSpecQToReal EllR0653Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0653Hess_spec)))
    (h_r06570 : TwoPointValid (ellSpecQToReal EllR06570Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR06570Hess_spec)))
    (h_r0661 : TwoPointValid (ellSpecQToReal EllR0661Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0661Hess_spec)))
    (h_r06650 : TwoPointValid (ellSpecQToReal EllR06650Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR06650Hess_spec)))
    (h_r0669 : TwoPointValid (ellSpecQToReal EllR0669Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0669Hess_spec)))
    (h_r06725 : TwoPointValid (ellSpecQToReal EllR06725Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR06725Hess_spec)))
    (h_r0676 : TwoPointValid (ellSpecQToReal EllR0676Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0676Hess_spec)))
    (h_r06815 : TwoPointValid (ellSpecQToReal EllR06815Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR06815Hess_spec)))
    (h_r0687 : TwoPointValid (ellSpecQToReal EllR0687Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0687Hess_spec)))
    (h_r06925 : TwoPointValid (ellSpecQToReal EllR06925Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR06925Hess_spec)))
    (h_r0698 : TwoPointValid (ellSpecQToReal EllR0698Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0698Hess_spec)))
    (h_r07040 : TwoPointValid (ellSpecQToReal EllR07040Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR07040Hess_spec)))
    (h_r0710 : TwoPointValid (ellSpecQToReal EllR0710Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0710Hess_spec)))
    (h_r07165 : TwoPointValid (ellSpecQToReal EllR07165Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR07165Hess_spec)))
    (h_r0723 : TwoPointValid (ellSpecQToReal EllR0723Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0723Hess_spec)))
    (h_r07305 : TwoPointValid (ellSpecQToReal EllR07305Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR07305Hess_spec)))
    (h_r0738 : TwoPointValid (ellSpecQToReal EllR0738Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0738Hess_spec)))
    (h_r07470 : TwoPointValid (ellSpecQToReal EllR07470Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR07470Hess_spec)))
    (h_r0756 : TwoPointValid (ellSpecQToReal EllR0756Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0756Hess_spec)))
    (h_r0778 : TwoPointValid (ellSpecQToReal EllR0778Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0778Hess_spec)))
    : All48EllTwoPtHyp where
  r0465 := ellAnchorTwoPtHyp_r0465_of_twoPt h_r0465
  r0495 := ellAnchorTwoPtHyp_r0495_of_twoPt h_r0495
  r0514 := ellAnchorTwoPtHyp_r0514_of_twoPt h_r0514
  r0530 := ellAnchorTwoPtHyp_r0530_of_twoPt h_r0530
  r0542 := ellAnchorTwoPtHyp_r0542_of_twoPt h_r0542
  r0548 := ellAnchorTwoPtHyp_r0548_of_twoPt h_r0548
  r0556 := ellAnchorTwoPtHyp_r0556_of_twoPt h_r0556
  r0564 := ellAnchorTwoPtHyp_r0564_of_twoPt h_r0564
  r0572 := ellAnchorTwoPtHyp_r0572_of_twoPt h_r0572
  r05760 := ellAnchorTwoPtHyp_r05760_of_twoPt h_r05760
  r0580 := ellAnchorTwoPtHyp_r0580_of_twoPt h_r0580
  r05840 := ellAnchorTwoPtHyp_r05840_of_twoPt h_r05840
  r0588 := ellAnchorTwoPtHyp_r0588_of_twoPt h_r0588
  r05920 := ellAnchorTwoPtHyp_r05920_of_twoPt h_r05920
  r0596 := ellAnchorTwoPtHyp_r0596_of_twoPt h_r0596
  r06000 := ellAnchorTwoPtHyp_r06000_of_twoPt h_r06000
  r0604 := ellAnchorTwoPtHyp_r0604_of_twoPt h_r0604
  r06080 := ellAnchorTwoPtHyp_r06080_of_twoPt h_r06080
  r0612 := ellAnchorTwoPtHyp_r0612_of_twoPt h_r0612
  r06160 := ellAnchorTwoPtHyp_r06160_of_twoPt h_r06160
  r0620 := ellAnchorTwoPtHyp_r0620_of_twoPt h_r0620
  r06245 := ellAnchorTwoPtHyp_r06245_of_twoPt h_r06245
  r0629 := ellAnchorTwoPtHyp_r0629_of_twoPt h_r0629
  r06330 := ellAnchorTwoPtHyp_r06330_of_twoPt h_r06330
  r0637 := ellAnchorTwoPtHyp_r0637_of_twoPt h_r0637
  r06410 := ellAnchorTwoPtHyp_r06410_of_twoPt h_r06410
  r0645 := ellAnchorTwoPtHyp_r0645_of_twoPt h_r0645
  r06490 := ellAnchorTwoPtHyp_r06490_of_twoPt h_r06490
  r0653 := ellAnchorTwoPtHyp_r0653_of_twoPt h_r0653
  r06570 := ellAnchorTwoPtHyp_r06570_of_twoPt h_r06570
  r0661 := ellAnchorTwoPtHyp_r0661_of_twoPt h_r0661
  r06650 := ellAnchorTwoPtHyp_r06650_of_twoPt h_r06650
  r0669 := ellAnchorTwoPtHyp_r0669_of_twoPt h_r0669
  r06725 := ellAnchorTwoPtHyp_r06725_of_twoPt h_r06725
  r0676 := ellAnchorTwoPtHyp_r0676_of_twoPt h_r0676
  r06815 := ellAnchorTwoPtHyp_r06815_of_twoPt h_r06815
  r0687 := ellAnchorTwoPtHyp_r0687_of_twoPt h_r0687
  r06925 := ellAnchorTwoPtHyp_r06925_of_twoPt h_r06925
  r0698 := ellAnchorTwoPtHyp_r0698_of_twoPt h_r0698
  r07040 := ellAnchorTwoPtHyp_r07040_of_twoPt h_r07040
  r0710 := ellAnchorTwoPtHyp_r0710_of_twoPt h_r0710
  r07165 := ellAnchorTwoPtHyp_r07165_of_twoPt h_r07165
  r0723 := ellAnchorTwoPtHyp_r0723_of_twoPt h_r0723
  r07305 := ellAnchorTwoPtHyp_r07305_of_twoPt h_r07305
  r0738 := ellAnchorTwoPtHyp_r0738_of_twoPt h_r0738
  r07470 := ellAnchorTwoPtHyp_r07470_of_twoPt h_r07470
  r0756 := ellAnchorTwoPtHyp_r0756_of_twoPt h_r0756
  r0778 := ellAnchorTwoPtHyp_r0778_of_twoPt h_r0778

/-- Direct end-to-end discharge of ALL `29 / 29` `Slab{03..31}` Lorenz certificates (`87` theorems)
from the `48` raw Stage-2 `TwoPointValid` anchor theorems (`r0465 .. r0778`). -/
theorem all29_ellLorenz_of_48_twoPointValid
    (h_r0465 : TwoPointValid (ellSpecQToReal EllR0465Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0465Hess_spec)))
    (h_r0495 : TwoPointValid (ellSpecQToReal EllR0495Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0495Hess_spec)))
    (h_r0514 : TwoPointValid (ellSpecQToReal EllR0514Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0514Hess_spec)))
    (h_r0530 : TwoPointValid (ellSpecQToReal EllR0530Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0530Hess_spec)))
    (h_r0542 : TwoPointValid (ellSpecQToReal EllR0542Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0542Hess_spec)))
    (h_r0548 : TwoPointValid (ellSpecQToReal EllR0548Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0548Hess_spec)))
    (h_r0556 : TwoPointValid (ellSpecQToReal EllR0556Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0556Hess_spec)))
    (h_r0564 : TwoPointValid (ellSpecQToReal EllR0564Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0564Hess_spec)))
    (h_r0572 : TwoPointValid (ellSpecQToReal EllR0572Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0572Hess_spec)))
    (h_r05760 : TwoPointValid (ellSpecQToReal EllR05760Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR05760Hess_spec)))
    (h_r0580 : TwoPointValid (ellSpecQToReal EllR0580Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0580Hess_spec)))
    (h_r05840 : TwoPointValid (ellSpecQToReal EllR05840Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR05840Hess_spec)))
    (h_r0588 : TwoPointValid (ellSpecQToReal EllR0588Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0588Hess_spec)))
    (h_r05920 : TwoPointValid (ellSpecQToReal EllR05920Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR05920Hess_spec)))
    (h_r0596 : TwoPointValid (ellSpecQToReal EllR0596Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0596Hess_spec)))
    (h_r06000 : TwoPointValid (ellSpecQToReal EllR06000Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR06000Hess_spec)))
    (h_r0604 : TwoPointValid (ellSpecQToReal EllR0604Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0604Hess_spec)))
    (h_r06080 : TwoPointValid (ellSpecQToReal EllR06080Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR06080Hess_spec)))
    (h_r0612 : TwoPointValid (ellSpecQToReal EllR0612Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0612Hess_spec)))
    (h_r06160 : TwoPointValid (ellSpecQToReal EllR06160Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR06160Hess_spec)))
    (h_r0620 : TwoPointValid (ellSpecQToReal EllR0620Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0620Hess_spec)))
    (h_r06245 : TwoPointValid (ellSpecQToReal EllR06245Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR06245Hess_spec)))
    (h_r0629 : TwoPointValid (ellSpecQToReal EllR0629Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0629Hess_spec)))
    (h_r06330 : TwoPointValid (ellSpecQToReal EllR06330Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR06330Hess_spec)))
    (h_r0637 : TwoPointValid (ellSpecQToReal EllR0637Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0637Hess_spec)))
    (h_r06410 : TwoPointValid (ellSpecQToReal EllR06410Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR06410Hess_spec)))
    (h_r0645 : TwoPointValid (ellSpecQToReal EllR0645Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0645Hess_spec)))
    (h_r06490 : TwoPointValid (ellSpecQToReal EllR06490Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR06490Hess_spec)))
    (h_r0653 : TwoPointValid (ellSpecQToReal EllR0653Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0653Hess_spec)))
    (h_r06570 : TwoPointValid (ellSpecQToReal EllR06570Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR06570Hess_spec)))
    (h_r0661 : TwoPointValid (ellSpecQToReal EllR0661Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0661Hess_spec)))
    (h_r06650 : TwoPointValid (ellSpecQToReal EllR06650Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR06650Hess_spec)))
    (h_r0669 : TwoPointValid (ellSpecQToReal EllR0669Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0669Hess_spec)))
    (h_r06725 : TwoPointValid (ellSpecQToReal EllR06725Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR06725Hess_spec)))
    (h_r0676 : TwoPointValid (ellSpecQToReal EllR0676Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0676Hess_spec)))
    (h_r06815 : TwoPointValid (ellSpecQToReal EllR06815Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR06815Hess_spec)))
    (h_r0687 : TwoPointValid (ellSpecQToReal EllR0687Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0687Hess_spec)))
    (h_r06925 : TwoPointValid (ellSpecQToReal EllR06925Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR06925Hess_spec)))
    (h_r0698 : TwoPointValid (ellSpecQToReal EllR0698Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0698Hess_spec)))
    (h_r07040 : TwoPointValid (ellSpecQToReal EllR07040Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR07040Hess_spec)))
    (h_r0710 : TwoPointValid (ellSpecQToReal EllR0710Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0710Hess_spec)))
    (h_r07165 : TwoPointValid (ellSpecQToReal EllR07165Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR07165Hess_spec)))
    (h_r0723 : TwoPointValid (ellSpecQToReal EllR0723Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0723Hess_spec)))
    (h_r07305 : TwoPointValid (ellSpecQToReal EllR07305Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR07305Hess_spec)))
    (h_r0738 : TwoPointValid (ellSpecQToReal EllR0738Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0738Hess_spec)))
    (h_r07470 : TwoPointValid (ellSpecQToReal EllR07470Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR07470Hess_spec)))
    (h_r0756 : TwoPointValid (ellSpecQToReal EllR0756Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0756Hess_spec)))
    (h_r0778 : TwoPointValid (ellSpecQToReal EllR0778Hess_spec).r (ellPhiTilde (ellSpecQToReal EllR0778Hess_spec)))
    : All29EllLorenzCert :=
  all29_ellLorenz_of_all48TwoPt (all48EllTwoPtHyp_of_twoPointValid
    h_r0465 h_r0495 h_r0514 h_r0530 h_r0542 h_r0548 h_r0556 h_r0564 h_r0572 h_r05760 h_r0580 h_r05840 h_r0588 h_r05920 h_r0596 h_r06000 h_r0604 h_r06080 h_r0612 h_r06160 h_r0620 h_r06245 h_r0629 h_r06330 h_r0637 h_r06410 h_r0645 h_r06490 h_r0653 h_r06570 h_r0661 h_r06650 h_r0669 h_r06725 h_r0676 h_r06815 h_r0687 h_r06925 h_r0698 h_r07040 h_r0710 h_r07165 h_r0723 h_r07305 h_r0738 h_r07470 h_r0756 h_r0778)

end YuQ9.Interior

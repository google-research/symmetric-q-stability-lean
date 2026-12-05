/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import QStab.Stage2.Theorem91

/-!
# Section 10 continuation: starting contract from Section 9 at `ρ_0 = 27/50`

Contract for the single input from `(M)` Section 9 (`Theorem 9.1` / `(C)` Proposition `induction`,
`refs/M/qstability_below_one_v6.txt` l. 3224–3228, `refs/check/corrections_and_improvements.tex`
l. 440–442, 587) required by the Section 10 continuation argument: at correlation `ρ_0 = 27/50 ∈ [13/25, R_{\rm old}]`,
every balanced Boolean function `f` satisfies `E D(T_{27/50} f) ≥ D(27/50)`, with equality only
for dictators.
-/

namespace QStab.Cont

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `(M)` Theorem 9.1 / `(C)` Proposition `induction` specialized to `ρ_0 = 27/50`
(`(M)` (10.1), l. 3225–3228; `(C)` l. 587): for balanced Boolean `f`,
`E D(T_{27/50} f) ≥ D(27/50)`, with equality only for dictators. -/
theorem sec9_at_27_50 {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0) :
    Spec.D (27 / 50) ≤ E (fun x => Spec.D (T (27 / 50) f x)) ∧
      (E (fun x => Spec.D (T (27 / 50) f x)) = Spec.D (27 / 50) → IsDictator f) :=
  ⟨Sec9.boolean_at_27_50_ineq hB hbal, (Sec9.boolean_at_27_50_eq hB hbal).mp⟩

end QStab.Cont


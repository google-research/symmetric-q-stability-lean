/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import QStab.Stage2.Cont.Cert.JDataA
import QStab.Stage2.Cont.Cert.JDataB

/-!
# C-B5 certificate: the `J`-table `jtab` (generated data)

`jtab : JT` (`QStab/Stage2/Cont/Cert/Iv.lean`): entries `k = 0, …, 3444` (`K = 3444`), numerators (scale `S = 2^64`)
of lower/upper bounds `lo_k ≤ S·J(t_k) ≤ hi_k` on the grid `t_k = k/4096`, built by the greedy recurrences of
`stepOK'` (generator `scratch/cb5_w5/GenJ.lean`; entries=3445 allOk=true last=(32359448883109833536, 32359450268467341542)).
Its validity `TabOK jtab` is checked by the kernel in `JCheck*.lean` and assembled in `JOk.lean`.
-/

namespace QStab.Cont.Cert

/-- The `J`-table: indices `< 1722` in `jtabA`, the others in `jtabB`. -/
def jtab : JT := .node 1722 jtabA jtabB

end QStab.Cont.Cert

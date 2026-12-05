/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Ell.EllHessSound
import YuQ9.Ell.EllR0637HessSpec
import YuQ9.Ell.EllR0637HessData0
import YuQ9.Ell.EllR0637HessData1
import YuQ9.Ell.EllR0637HessData2
import YuQ9.Ell.EllR0637HessData3
import YuQ9.Ell.EllR0637HessData4
import YuQ9.Ell.EllR0637HessData5
import YuQ9.Ell.EllR0637HessData6
import YuQ9.Ell.EllR0637HessData7
import YuQ9.Ell.EllR0637HessData8
import YuQ9.Ell.EllR0637HessData9
import YuQ9.Ell.EllR0637HessData10
import YuQ9.Ell.EllR0637HessData11
import YuQ9.Ell.EllR0637HessData12
import YuQ9.Ell.EllR0637HessData13
import YuQ9.Ell.EllR0637HessData14
import YuQ9.Ell.EllR0637HessData15
import YuQ9.Ell.EllR0637HessData16
import YuQ9.Ell.EllR0637HessData17
import YuQ9.Ell.EllR0637HessData18
import YuQ9.Ell.EllR0637HessData19
import YuQ9.Ell.EllR0637HessData20
import YuQ9.Ell.EllR0637HessData21
import YuQ9.Ell.EllR0637HessData22
import YuQ9.Ell.EllR0637HessData23

/-! # `YuQ9.Ell.EllR0637Hess`: Verified Global 2D Hessian Positivity (`EllGlobalHessPos`) -/

namespace YuQ9.Ell

noncomputable def EllR0637Hess_specReal : EllSpec :=
  ellSpecQToReal EllR0637Hess_spec

theorem EllR0637Hess_globalHessPos :
    EllSpecValid EllR0637Hess_specReal ∧
    Real.sin (Real.pi * EllR0637Hess_specReal.r / 2) ≤ EllR0637Hess_specReal.r_sb ∧
    EllGlobalHessPos EllR0637Hess_specReal := by
  refine ellGlobalHessPos_of_rectCover EllR0637Hess_header_ok fun x y hu1 hu2 hv1 hv2 => ?_
  unfold EllR0637Hess_U0 qToReal at hu1
  unfold EllR0637Hess_V0 qToReal at hv1
  norm_num at hu1 hv1
  rcases le_total (x + y) ((-4 : ℝ) / 1) with hcut | hcut
  ·
    refine ⟨EllR0637HessData0_uLo, EllR0637HessData0_uHi, EllR0637HessData0_vLo, EllR0637HessData0_vHi, EllR0637HessData0_tree,
      ?_, ?_, ?_, ?_, EllR0637HessData0_ok⟩
    · unfold EllR0637HessData0_uLo qToReal; norm_num; linarith
    · unfold EllR0637HessData0_uHi qToReal; norm_num; linarith
    · unfold EllR0637HessData0_vLo qToReal; norm_num; linarith
    · unfold EllR0637HessData0_vHi qToReal; norm_num; linarith
  ·
    rcases le_total (x + y) ((-2 : ℝ) / 1) with hcut | hcut
    ·
      refine ⟨EllR0637HessData1_uLo, EllR0637HessData1_uHi, EllR0637HessData1_vLo, EllR0637HessData1_vHi, EllR0637HessData1_tree,
        ?_, ?_, ?_, ?_, EllR0637HessData1_ok⟩
      · unfold EllR0637HessData1_uLo qToReal; norm_num; linarith
      · unfold EllR0637HessData1_uHi qToReal; norm_num; linarith
      · unfold EllR0637HessData1_vLo qToReal; norm_num; linarith
      · unfold EllR0637HessData1_vHi qToReal; norm_num; linarith
    ·
      rcases le_total (x - y) ((-19 : ℝ) / 2) with hcut | hcut
      ·
        refine ⟨EllR0637HessData2_uLo, EllR0637HessData2_uHi, EllR0637HessData2_vLo, EllR0637HessData2_vHi, EllR0637HessData2_tree,
          ?_, ?_, ?_, ?_, EllR0637HessData2_ok⟩
        · unfold EllR0637HessData2_uLo qToReal; norm_num; linarith
        · unfold EllR0637HessData2_uHi qToReal; norm_num; linarith
        · unfold EllR0637HessData2_vLo qToReal; norm_num; linarith
        · unfold EllR0637HessData2_vHi qToReal; norm_num; linarith
      ·
        rcases le_total (x + y) ((-1 : ℝ) / 1) with hcut | hcut
        ·
          rcases le_total (x - y) ((-19 : ℝ) / 4) with hcut | hcut
          ·
            refine ⟨EllR0637HessData3_uLo, EllR0637HessData3_uHi, EllR0637HessData3_vLo, EllR0637HessData3_vHi, EllR0637HessData3_tree,
              ?_, ?_, ?_, ?_, EllR0637HessData3_ok⟩
            · unfold EllR0637HessData3_uLo qToReal; norm_num; linarith
            · unfold EllR0637HessData3_uHi qToReal; norm_num; linarith
            · unfold EllR0637HessData3_vLo qToReal; norm_num; linarith
            · unfold EllR0637HessData3_vHi qToReal; norm_num; linarith
          ·
            rcases le_total (x + y) ((-3 : ℝ) / 2) with hcut | hcut
            ·
              refine ⟨EllR0637HessData4_uLo, EllR0637HessData4_uHi, EllR0637HessData4_vLo, EllR0637HessData4_vHi, EllR0637HessData4_tree,
                ?_, ?_, ?_, ?_, EllR0637HessData4_ok⟩
              · unfold EllR0637HessData4_uLo qToReal; norm_num; linarith
              · unfold EllR0637HessData4_uHi qToReal; norm_num; linarith
              · unfold EllR0637HessData4_vLo qToReal; norm_num; linarith
              · unfold EllR0637HessData4_vHi qToReal; norm_num; linarith
            ·
              rcases le_total (x - y) ((-19 : ℝ) / 8) with hcut | hcut
              ·
                refine ⟨EllR0637HessData5_uLo, EllR0637HessData5_uHi, EllR0637HessData5_vLo, EllR0637HessData5_vHi, EllR0637HessData5_tree,
                  ?_, ?_, ?_, ?_, EllR0637HessData5_ok⟩
                · unfold EllR0637HessData5_uLo qToReal; norm_num; linarith
                · unfold EllR0637HessData5_uHi qToReal; norm_num; linarith
                · unfold EllR0637HessData5_vLo qToReal; norm_num; linarith
                · unfold EllR0637HessData5_vHi qToReal; norm_num; linarith
              ·
                rcases le_total (x + y) ((-5 : ℝ) / 4) with hcut | hcut
                ·
                  refine ⟨EllR0637HessData6_uLo, EllR0637HessData6_uHi, EllR0637HessData6_vLo, EllR0637HessData6_vHi, EllR0637HessData6_tree,
                    ?_, ?_, ?_, ?_, EllR0637HessData6_ok⟩
                  · unfold EllR0637HessData6_uLo qToReal; norm_num; linarith
                  · unfold EllR0637HessData6_uHi qToReal; norm_num; linarith
                  · unfold EllR0637HessData6_vLo qToReal; norm_num; linarith
                  · unfold EllR0637HessData6_vHi qToReal; norm_num; linarith
                ·
                  rcases le_total (x - y) ((-19 : ℝ) / 16) with hcut | hcut
                  ·
                    refine ⟨EllR0637HessData7_uLo, EllR0637HessData7_uHi, EllR0637HessData7_vLo, EllR0637HessData7_vHi, EllR0637HessData7_tree,
                      ?_, ?_, ?_, ?_, EllR0637HessData7_ok⟩
                    · unfold EllR0637HessData7_uLo qToReal; norm_num; linarith
                    · unfold EllR0637HessData7_uHi qToReal; norm_num; linarith
                    · unfold EllR0637HessData7_vLo qToReal; norm_num; linarith
                    · unfold EllR0637HessData7_vHi qToReal; norm_num; linarith
                  ·
                    rcases le_total (x + y) ((-9 : ℝ) / 8) with hcut | hcut
                    ·
                      refine ⟨EllR0637HessData8_uLo, EllR0637HessData8_uHi, EllR0637HessData8_vLo, EllR0637HessData8_vHi, EllR0637HessData8_tree,
                        ?_, ?_, ?_, ?_, EllR0637HessData8_ok⟩
                      · unfold EllR0637HessData8_uLo qToReal; norm_num; linarith
                      · unfold EllR0637HessData8_uHi qToReal; norm_num; linarith
                      · unfold EllR0637HessData8_vLo qToReal; norm_num; linarith
                      · unfold EllR0637HessData8_vHi qToReal; norm_num; linarith
                    ·
                      refine ⟨EllR0637HessData9_uLo, EllR0637HessData9_uHi, EllR0637HessData9_vLo, EllR0637HessData9_vHi, EllR0637HessData9_tree,
                        ?_, ?_, ?_, ?_, EllR0637HessData9_ok⟩
                      · unfold EllR0637HessData9_uLo qToReal; norm_num; linarith
                      · unfold EllR0637HessData9_uHi qToReal; norm_num; linarith
                      · unfold EllR0637HessData9_vLo qToReal; norm_num; linarith
                      · unfold EllR0637HessData9_vHi qToReal; norm_num; linarith
        ·
          rcases le_total (x - y) ((-19 : ℝ) / 4) with hcut | hcut
          ·
            refine ⟨EllR0637HessData10_uLo, EllR0637HessData10_uHi, EllR0637HessData10_vLo, EllR0637HessData10_vHi, EllR0637HessData10_tree,
              ?_, ?_, ?_, ?_, EllR0637HessData10_ok⟩
            · unfold EllR0637HessData10_uLo qToReal; norm_num; linarith
            · unfold EllR0637HessData10_uHi qToReal; norm_num; linarith
            · unfold EllR0637HessData10_vLo qToReal; norm_num; linarith
            · unfold EllR0637HessData10_vHi qToReal; norm_num; linarith
          ·
            rcases le_total (x + y) ((-1 : ℝ) / 2) with hcut | hcut
            ·
              rcases le_total (x - y) ((-19 : ℝ) / 8) with hcut | hcut
              ·
                refine ⟨EllR0637HessData11_uLo, EllR0637HessData11_uHi, EllR0637HessData11_vLo, EllR0637HessData11_vHi, EllR0637HessData11_tree,
                  ?_, ?_, ?_, ?_, EllR0637HessData11_ok⟩
                · unfold EllR0637HessData11_uLo qToReal; norm_num; linarith
                · unfold EllR0637HessData11_uHi qToReal; norm_num; linarith
                · unfold EllR0637HessData11_vLo qToReal; norm_num; linarith
                · unfold EllR0637HessData11_vHi qToReal; norm_num; linarith
              ·
                rcases le_total (x + y) ((-3 : ℝ) / 4) with hcut | hcut
                ·
                  rcases le_total (x - y) ((-19 : ℝ) / 16) with hcut | hcut
                  ·
                    refine ⟨EllR0637HessData12_uLo, EllR0637HessData12_uHi, EllR0637HessData12_vLo, EllR0637HessData12_vHi, EllR0637HessData12_tree,
                      ?_, ?_, ?_, ?_, EllR0637HessData12_ok⟩
                    · unfold EllR0637HessData12_uLo qToReal; norm_num; linarith
                    · unfold EllR0637HessData12_uHi qToReal; norm_num; linarith
                    · unfold EllR0637HessData12_vLo qToReal; norm_num; linarith
                    · unfold EllR0637HessData12_vHi qToReal; norm_num; linarith
                  ·
                    rcases le_total (x + y) ((-7 : ℝ) / 8) with hcut | hcut
                    ·
                      refine ⟨EllR0637HessData13_uLo, EllR0637HessData13_uHi, EllR0637HessData13_vLo, EllR0637HessData13_vHi, EllR0637HessData13_tree,
                        ?_, ?_, ?_, ?_, EllR0637HessData13_ok⟩
                      · unfold EllR0637HessData13_uLo qToReal; norm_num; linarith
                      · unfold EllR0637HessData13_uHi qToReal; norm_num; linarith
                      · unfold EllR0637HessData13_vLo qToReal; norm_num; linarith
                      · unfold EllR0637HessData13_vHi qToReal; norm_num; linarith
                    ·
                      refine ⟨EllR0637HessData14_uLo, EllR0637HessData14_uHi, EllR0637HessData14_vLo, EllR0637HessData14_vHi, EllR0637HessData14_tree,
                        ?_, ?_, ?_, ?_, EllR0637HessData14_ok⟩
                      · unfold EllR0637HessData14_uLo qToReal; norm_num; linarith
                      · unfold EllR0637HessData14_uHi qToReal; norm_num; linarith
                      · unfold EllR0637HessData14_vLo qToReal; norm_num; linarith
                      · unfold EllR0637HessData14_vHi qToReal; norm_num; linarith
                ·
                  rcases le_total (x - y) ((-19 : ℝ) / 16) with hcut | hcut
                  ·
                    refine ⟨EllR0637HessData15_uLo, EllR0637HessData15_uHi, EllR0637HessData15_vLo, EllR0637HessData15_vHi, EllR0637HessData15_tree,
                      ?_, ?_, ?_, ?_, EllR0637HessData15_ok⟩
                    · unfold EllR0637HessData15_uLo qToReal; norm_num; linarith
                    · unfold EllR0637HessData15_uHi qToReal; norm_num; linarith
                    · unfold EllR0637HessData15_vLo qToReal; norm_num; linarith
                    · unfold EllR0637HessData15_vHi qToReal; norm_num; linarith
                  ·
                    rcases le_total (x + y) ((-5 : ℝ) / 8) with hcut | hcut
                    ·
                      refine ⟨EllR0637HessData16_uLo, EllR0637HessData16_uHi, EllR0637HessData16_vLo, EllR0637HessData16_vHi, EllR0637HessData16_tree,
                        ?_, ?_, ?_, ?_, EllR0637HessData16_ok⟩
                      · unfold EllR0637HessData16_uLo qToReal; norm_num; linarith
                      · unfold EllR0637HessData16_uHi qToReal; norm_num; linarith
                      · unfold EllR0637HessData16_vLo qToReal; norm_num; linarith
                      · unfold EllR0637HessData16_vHi qToReal; norm_num; linarith
                    ·
                      refine ⟨EllR0637HessData17_uLo, EllR0637HessData17_uHi, EllR0637HessData17_vLo, EllR0637HessData17_vHi, EllR0637HessData17_tree,
                        ?_, ?_, ?_, ?_, EllR0637HessData17_ok⟩
                      · unfold EllR0637HessData17_uLo qToReal; norm_num; linarith
                      · unfold EllR0637HessData17_uHi qToReal; norm_num; linarith
                      · unfold EllR0637HessData17_vLo qToReal; norm_num; linarith
                      · unfold EllR0637HessData17_vHi qToReal; norm_num; linarith
            ·
              rcases le_total (x - y) ((-19 : ℝ) / 8) with hcut | hcut
              ·
                refine ⟨EllR0637HessData18_uLo, EllR0637HessData18_uHi, EllR0637HessData18_vLo, EllR0637HessData18_vHi, EllR0637HessData18_tree,
                  ?_, ?_, ?_, ?_, EllR0637HessData18_ok⟩
                · unfold EllR0637HessData18_uLo qToReal; norm_num; linarith
                · unfold EllR0637HessData18_uHi qToReal; norm_num; linarith
                · unfold EllR0637HessData18_vLo qToReal; norm_num; linarith
                · unfold EllR0637HessData18_vHi qToReal; norm_num; linarith
              ·
                rcases le_total (x + y) ((-1 : ℝ) / 4) with hcut | hcut
                ·
                  rcases le_total (x - y) ((-19 : ℝ) / 16) with hcut | hcut
                  ·
                    refine ⟨EllR0637HessData19_uLo, EllR0637HessData19_uHi, EllR0637HessData19_vLo, EllR0637HessData19_vHi, EllR0637HessData19_tree,
                      ?_, ?_, ?_, ?_, EllR0637HessData19_ok⟩
                    · unfold EllR0637HessData19_uLo qToReal; norm_num; linarith
                    · unfold EllR0637HessData19_uHi qToReal; norm_num; linarith
                    · unfold EllR0637HessData19_vLo qToReal; norm_num; linarith
                    · unfold EllR0637HessData19_vHi qToReal; norm_num; linarith
                  ·
                    rcases le_total (x + y) ((-3 : ℝ) / 8) with hcut | hcut
                    ·
                      refine ⟨EllR0637HessData20_uLo, EllR0637HessData20_uHi, EllR0637HessData20_vLo, EllR0637HessData20_vHi, EllR0637HessData20_tree,
                        ?_, ?_, ?_, ?_, EllR0637HessData20_ok⟩
                      · unfold EllR0637HessData20_uLo qToReal; norm_num; linarith
                      · unfold EllR0637HessData20_uHi qToReal; norm_num; linarith
                      · unfold EllR0637HessData20_vLo qToReal; norm_num; linarith
                      · unfold EllR0637HessData20_vHi qToReal; norm_num; linarith
                    ·
                      refine ⟨EllR0637HessData21_uLo, EllR0637HessData21_uHi, EllR0637HessData21_vLo, EllR0637HessData21_vHi, EllR0637HessData21_tree,
                        ?_, ?_, ?_, ?_, EllR0637HessData21_ok⟩
                      · unfold EllR0637HessData21_uLo qToReal; norm_num; linarith
                      · unfold EllR0637HessData21_uHi qToReal; norm_num; linarith
                      · unfold EllR0637HessData21_vLo qToReal; norm_num; linarith
                      · unfold EllR0637HessData21_vHi qToReal; norm_num; linarith
                ·
                  rcases le_total (x - y) ((-19 : ℝ) / 16) with hcut | hcut
                  ·
                    refine ⟨EllR0637HessData22_uLo, EllR0637HessData22_uHi, EllR0637HessData22_vLo, EllR0637HessData22_vHi, EllR0637HessData22_tree,
                      ?_, ?_, ?_, ?_, EllR0637HessData22_ok⟩
                    · unfold EllR0637HessData22_uLo qToReal; norm_num; linarith
                    · unfold EllR0637HessData22_uHi qToReal; norm_num; linarith
                    · unfold EllR0637HessData22_vLo qToReal; norm_num; linarith
                    · unfold EllR0637HessData22_vHi qToReal; norm_num; linarith
                  ·
                    refine ⟨EllR0637HessData23_uLo, EllR0637HessData23_uHi, EllR0637HessData23_vLo, EllR0637HessData23_vHi, EllR0637HessData23_tree,
                      ?_, ?_, ?_, ?_, EllR0637HessData23_ok⟩
                    · unfold EllR0637HessData23_uLo qToReal; norm_num; linarith
                    · unfold EllR0637HessData23_uHi qToReal; norm_num; linarith
                    · unfold EllR0637HessData23_vLo qToReal; norm_num; linarith
                    · unfold EllR0637HessData23_vHi qToReal; norm_num; linarith

theorem EllR0637Hess_specValid : EllSpecValid EllR0637Hess_specReal :=
  EllR0637Hess_globalHessPos.1

theorem EllR0637Hess_sin_le_rsb :
    Real.sin (Real.pi * EllR0637Hess_specReal.r / 2) ≤ EllR0637Hess_specReal.r_sb :=
  EllR0637Hess_globalHessPos.2.1

theorem EllR0637Hess_hessPos : EllGlobalHessPos EllR0637Hess_specReal :=
  EllR0637Hess_globalHessPos.2.2

end YuQ9.Ell

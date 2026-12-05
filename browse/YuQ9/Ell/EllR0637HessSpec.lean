/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
import YuQ9.Ell.EllHessEval

/-! Pure-`Init` anchor spec & header certificate for `EllR0637Hess`. -/

namespace YuQ9.Ell

def EllR0637Hess_spec : EllSpecQ where
  r := (637, 1000)
  r_ell0 := (659, 1000)
  r_ell1 := (1569, 2000)
  r_sb := (882685, 1048576)
  c_ell := (17, 20)
  a_u := (9, 4)
  a_v := (2, 5)
  d_ell := (1, 10)
  eps := (1, 20000)

def EllR0637Hess_R0 : QPair := (12, 1)
def EllR0637Hess_U0 : QPair := (8, 1)
def EllR0637Hess_V0 : QPair := (19, 1)

theorem EllR0637Hess_header_ok :
    checkEllHessHeader EllR0637Hess_spec EllR0637Hess_R0 EllR0637Hess_U0 EllR0637Hess_V0 = true := by
  decide +kernel

end YuQ9.Ell

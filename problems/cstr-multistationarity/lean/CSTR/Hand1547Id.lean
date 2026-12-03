import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic

namespace CSTR.Hand1547

set_option maxHeartbeats 40000000
set_option maxRecDepth 200000

theorem slope_identity (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) (t Y W yd wd : ℝ)
    (hyp : 6*Y*k1*yd - d0 + d1*yd - 3*k0 - 6*k2*t + 3*k3*yd = 0) (hwp : 4*W*k5*wd - 2*Y*k4 + d2*wd - 2*k4*t*yd = 0) :
    (24*W*Y*k1*k5 + 4*W*d1*k5 + 12*W*k3*k5 + 6*Y*d2*k1 + d1*d2 + 3*d2*k3) * (48*W*Y^2*k1^2*k5*yd - 8*W*Y*d0*k1*k5 + 8*W*Y*d1*k1*k5*yd - 12*W*Y*d2*k1*k5*wd - 24*W*Y*k0*k1*k5 - 48*W*Y*k1*k2*k5*t + 72*W*Y*k1*k3*k5*yd - 8*W*d0*k3*k5 - 2*W*d1*d2*k5*wd + 8*W*d1*k3*k5*yd - 6*W*d2*k3*k5*wd - 24*W*k0*k3*k5 - 48*W*k2*k3*k5*t + 24*W*k3^2*k5*yd + 12*Y^2*d2*k1^2*yd + 6*Y^2*d2*k1*k4 - 2*Y*d0*d2*k1 + 2*Y*d1*d2*k1*yd + Y*d1*d2*k4 - 3*Y*d2^2*k1*wd - 6*Y*d2*k0*k1 - 12*Y*d2*k1*k2*t + 18*Y*d2*k1*k3*yd + 3*Y*d2*k3*k4 - 2*d0*d2*k3 + d0*d2*k4*t - d1*d2^2*wd/2 + 2*d1*d2*k3*yd - 3*d2^2*k3*wd/2 - 6*d2*k0*k3 + 3*d2*k0*k4*t - 12*d2*k2*k3*t + 6*d2*k2*k4*t^2 + 6*d2*k3^2*yd) = 0 := by
  linear_combination (192*W^2*Y^2*k1^2*k5^2 + 32*W^2*Y*d1*k1*k5^2 + 288*W^2*Y*k1*k3*k5^2 + 32*W^2*d1*k3*k5^2 + 96*W^2*k3^2*k5^2 + 96*W*Y^2*d2*k1^2*k5 + 16*W*Y*d1*d2*k1*k5 + 144*W*Y*d2*k1*k3*k5 - 24*W*Y*d2*k1*k4*k5*t + 16*W*d1*d2*k3*k5 - 4*W*d1*d2*k4*k5*t + 48*W*d2*k3^2*k5 - 12*W*d2*k3*k4*k5*t + 12*Y^2*d2^2*k1^2 + 2*Y*d1*d2^2*k1 + 18*Y*d2^2*k1*k3 - 6*Y*d2^2*k1*k4*t + 2*d1*d2^2*k3 - d1*d2^2*k4*t + 6*d2^2*k3^2 - 3*d2^2*k3*k4*t) * hyp + (-72*W*Y^2*d2*k1^2*k5 - 24*W*Y*d1*d2*k1*k5 - 72*W*Y*d2*k1*k3*k5 - 2*W*d1^2*d2*k5 - 12*W*d1*d2*k3*k5 - 18*W*d2*k3^2*k5 - 18*Y^2*d2^2*k1^2 - 6*Y*d1*d2^2*k1 - 18*Y*d2^2*k1*k3 - d1^2*d2^2/2 - 3*d1*d2^2*k3 - 9*d2^2*k3^2/2) * hwp

end CSTR.Hand1547

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Basic

namespace CSTR.Hand1550

/-- `det(-J) > 0` at every positive steady state of network 1550 (exact certificate, multiplier `x z`). -/
theorem det_pos (x y z : ℝ) (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2)
    (hA : -d0*x - k0*x + k1*y^2 - 2*k2*x^2 + 2*k3*z - k4*x*z + k5*y + u0 = 0) (hB : -d1*y + 2*k0*x - 2*k1*y^2 + k4*x*z - k5*y + u1 = 0) (hC : -d2*z + k2*x^2 - k3*z - k4*x*z + k5*y + u2 = 0) : 0 < d0*d1*d2 + d0*d1*k3 + d0*d1*k4*x + 4*d0*d2*k1*y + d0*d2*k5 + 4*d0*k1*k3*y + 4*d0*k1*k4*x*y + d0*k3*k5 + d1*d2*k0 + 4*d1*d2*k2*x + d1*d2*k4*z + d1*k0*k3 + d1*k0*k4*x + 6*d1*k2*k4*x^2 + 3*d1*k3*k4*z - d2*k0*k5 + 16*d2*k1*k2*x*y + 2*d2*k1*k4*y*z + 4*d2*k2*k5*x - 5*k0*k3*k5 + 20*k1*k2*k4*x^2*y + 10*k1*k3*k4*y*z := by
  have key : (x*z) * (d0*d1*d2 + d0*d1*k3 + d0*d1*k4*x + 4*d0*d2*k1*y + d0*d2*k5 + 4*d0*k1*k3*y + 4*d0*k1*k4*x*y + d0*k3*k5 + d1*d2*k0 + 4*d1*d2*k2*x + d1*d2*k4*z + d1*k0*k3 + d1*k0*k4*x + 6*d1*k2*k4*x^2 + 3*d1*k3*k4*z - d2*k0*k5 + 16*d2*k1*k2*x*y + 2*d2*k1*k4*y*z + 4*d2*k2*k5*x - 5*k0*k3*k5 + 20*k1*k2*k4*x^2*y + 10*k1*k3*k4*y*z) = d0*d1*k4*x^2*z + 2*d0*d2*k1*x*y*z + 2*d0*k1*k3*x*y*z + 4*d0*k1*k4*x^2*y*z + 2*d1*d2*k2*x^2*z + d1*k0*k4*x^2*z + 6*d1*k2*k4*x^3*z + 12*d2*k1*k2*x^2*y*z + d2*k1*k4*x*y*z^2 + 2*d2*k2*k5*x^2*z + 20*k1*k2*k4*x^3*y*z + 5*k1*k3*k4*x*y*z^2 + (d1*d2*u0*z + d1*k3*u0*z + 2*d1*k3*u2*z + 2*d2*k1*u0*y*z + d2*k1*u1*y*z + d2*k5*u0*z + d2*k5*u1*z + 2*k1*k3*u0*y*z + k1*k3*u1*y*z + 4*k1*k3*u2*y*z + k3*k5*u0*z + 3*k3*k5*u1*z + 2*k3*k5*u2*z) := by
    linear_combination (-d1*d2*z - d1*k3*z - 2*d2*k1*y*z - d2*k5*z - 2*k1*k3*y*z - k3*k5*z) * hA + (-d2*k1*y*z - d2*k5*z - k1*k3*y*z - 3*k3*k5*z) * hB + (-2*d1*k3*z - 4*k1*k3*y*z - 2*k3*k5*z) * hC
  have hR : 0 < d0*d1*k4*x^2*z + 2*d0*d2*k1*x*y*z + 2*d0*k1*k3*x*y*z + 4*d0*k1*k4*x^2*y*z + 2*d1*d2*k2*x^2*z + d1*k0*k4*x^2*z + 6*d1*k2*k4*x^3*z + 12*d2*k1*k2*x^2*y*z + d2*k1*k4*x*y*z^2 + 2*d2*k2*k5*x^2*z + 20*k1*k2*k4*x^3*y*z + 5*k1*k3*k4*x*y*z^2 + (d1*d2*u0*z + d1*k3*u0*z + 2*d1*k3*u2*z + 2*d2*k1*u0*y*z + d2*k1*u1*y*z + d2*k5*u0*z + d2*k5*u1*z + 2*k1*k3*u0*y*z + k1*k3*u1*y*z + 4*k1*k3*u2*y*z + k3*k5*u0*z + 3*k3*k5*u1*z + 2*k3*k5*u2*z) := by positivity
  have hm : 0 < x*z := by positivity
  rw [← key] at hR
  exact pos_of_mul_pos_right hR hm.le

end CSTR.Hand1550

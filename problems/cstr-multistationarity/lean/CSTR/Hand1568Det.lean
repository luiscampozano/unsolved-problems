import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Basic

namespace CSTR.Hand1568

set_option maxHeartbeats 40000000
set_option maxRecDepth 200000

/-- `det(-J) > 0` at every positive steady state of network 1568 (exact certificate). -/
theorem det_pos (x y z : ℝ) (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2)
    (hA : -d0*x - k0*x + k1*y^2 - 2*k2*x^2 + 2*k3*z + u0 = 0) (hB : -d1*y + 2*k0*x - 2*k1*y^2 - k4*y + k5*z^2 + u1 = 0) (hC : -d2*z + k2*x^2 - k3*z + 2*k4*y - 2*k5*z^2 + u2 = 0) : 0 < d0*d1*d2 + d0*d1*k3 + 4*d0*d1*k5*z + 4*d0*d2*k1*y + d0*d2*k4 + 4*d0*k1*k3*y + 16*d0*k1*k5*y*z + d0*k3*k4 + d1*d2*k0 + 4*d1*d2*k2*x + d1*k0*k3 + 4*d1*k0*k5*z + 16*d1*k2*k5*x*z + d2*k0*k4 + 16*d2*k1*k2*x*y + 4*d2*k2*k4*x - 7*k0*k3*k4 + 56*k1*k2*k5*x*y*z := by
  have key : (2*x*y) * (d0*d1*d2 + d0*d1*k3 + 4*d0*d1*k5*z + 4*d0*d2*k1*y + d0*d2*k4 + 4*d0*k1*k3*y + 16*d0*k1*k5*y*z + d0*k3*k4 + d1*d2*k0 + 4*d1*d2*k2*x + d1*k0*k3 + 4*d1*k0*k5*z + 16*d1*k2*k5*x*z + d2*k0*k4 + 16*d2*k1*k2*x*y + 4*d2*k2*k4*x - 7*k0*k3*k4 + 56*k1*k2*k5*x*y*z) = 8*d2*k0*k2*x^3 + 4*d2*k0*u0*x + 16*d2*k1*k2*x^2*y^2 + 2*d2*k1*u1*y^2 + 4*d2*k2*k5*x^2*z^2 + 4*d2*k2*u1*x^2 + 4*d2*k3*u1*z + 2*d2*u0*u1 + 4*k0*k3*u0*x + 2*k0*k3*u1*x + 8*k0*k3*u2*x + 8*k0*k5*u0*x*z + 98*k1*k2*k5*x^2*y^2*z + 4*k1*k5*u1*y^2*z + 2*k1*k5*u2*y^2*z + 2*k2*k5*u0*x^2*z + 8*k3*k5*u1*z^2 + 4*k3*k5*u2*z^2 + 4*k5*u0*u1*z + 2*k5*u0*u2*z + (4*d0*d2*k1*x*y^2 + 4*d0*k1*k3*x*y^2 + 24*d0*k1*k5*x*y^2*z + 2*d0*k3*u1*x + 4*d1*k1*k5*y^3*z + 16*d1*k2*k5*x^2*y*z + 8*d1*k3*k5*y*z^2 + 4*d1*k5*u0*y*z) := by
    linear_combination (-4*d1*k5*y*z - 4*d2*k0*x - 2*d2*u1 - 4*k0*k3*x - 8*k0*k5*x*z - 2*k2*k5*x^2*z - 4*k5*u1*z - 2*k5*u2*z) * hA + (-2*d0*d2*x - 2*d0*k3*x - 4*d0*k5*x*z - 2*d2*k0*x - 8*d2*k2*x^2 - 2*k0*k3*x - 4*k0*k5*x*z - 8*k2*k5*x^2*z) * hB + (-2*d0*k5*x*z - 8*k0*k3*x - 2*k0*k5*x*z - 4*k2*k5*x^2*z) * hC
  have hR : 0 < 8*d2*k0*k2*x^3 + 4*d2*k0*u0*x + 16*d2*k1*k2*x^2*y^2 + 2*d2*k1*u1*y^2 + 4*d2*k2*k5*x^2*z^2 + 4*d2*k2*u1*x^2 + 4*d2*k3*u1*z + 2*d2*u0*u1 + 4*k0*k3*u0*x + 2*k0*k3*u1*x + 8*k0*k3*u2*x + 8*k0*k5*u0*x*z + 98*k1*k2*k5*x^2*y^2*z + 4*k1*k5*u1*y^2*z + 2*k1*k5*u2*y^2*z + 2*k2*k5*u0*x^2*z + 8*k3*k5*u1*z^2 + 4*k3*k5*u2*z^2 + 4*k5*u0*u1*z + 2*k5*u0*u2*z + (4*d0*d2*k1*x*y^2 + 4*d0*k1*k3*x*y^2 + 24*d0*k1*k5*x*y^2*z + 2*d0*k3*u1*x + 4*d1*k1*k5*y^3*z + 16*d1*k2*k5*x^2*y*z + 8*d1*k3*k5*y*z^2 + 4*d1*k5*u0*y*z) := by positivity
  have hm : 0 < 2*x*y := by positivity
  rw [← key] at hR
  exact pos_of_mul_pos_right hR hm.le

end CSTR.Hand1568

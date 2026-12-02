import CSTR.Hand1275Red
import CSTR.Hand1275Id2

namespace CSTR.Hand1275

set_option maxHeartbeats 40000000
set_option maxRecDepth 200000

/-- At an admissible zero of `P`, the slope of `P` is positive. -/
theorem slope_pos (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2) (t : ℝ) (ht : 0 < t) (hY0 : 0 < d0*t + k0*t + 3*k2*t^2 - u0 + u1) (hZ0 : 0 < -2*d0*d1*t - 2*d0*k1*t^2 - 2*d0*k3*t - 4*d1*k2*t^2 + 2*d1*u0 + d1*u2 + 4*k0*k3*t - 4*k1*k2*t^3 + 2*k1*t*u0 + k1*t*u2 + 2*k3*u0 + 4*k3*u1 + 3*k3*u2)
    (hP : P k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t = 0) : 0 < Pd k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t := by
  have hden : 0 < d1 + k1*t + 3*k3 := by positivity
  obtain ⟨Y, hYd⟩ : ∃ Y : ℝ, Y = (d0*t + k0*t + 3*k2*t^2 - u0 + u1) / (d1 + k1*t + 3*k3) := ⟨_, rfl⟩
  obtain ⟨Z, hZd⟩ : ∃ Z : ℝ, Z = (-2*d0*d1*t - 2*d0*k1*t^2 - 2*d0*k3*t - 4*d1*k2*t^2 + 2*d1*u0 + d1*u2 + 4*k0*k3*t - 4*k1*k2*t^3 + 2*k1*t*u0 + k1*t*u2 + 2*k3*u0 + 4*k3*u1 + 3*k3*u2) / (d2 * (d1 + k1*t + 3*k3)) := ⟨_, rfl⟩
  have hY : Y * (d1 + k1*t + 3*k3) - (d0*t + k0*t + 3*k2*t^2 - u0 + u1) = 0 := by rw [hYd]; field_simp; ring
  have hZ : Z * (d2 * (d1 + k1*t + 3*k3)) - (-2*d0*d1*t - 2*d0*k1*t^2 - 2*d0*k3*t - 4*d1*k2*t^2 + 2*d1*u0 + d1*u2 + 4*k0*k3*t - 4*k1*k2*t^3 + 2*k1*t*u0 + k1*t*u2 + 2*k3*u0 + 4*k3*u1 + 3*k3*u2) = 0 := by rw [hZd]; field_simp; ring
  have hYp : 0 < Y := by rw [hYd]; exact div_pos hY0 hden
  have hZp : 0 < Z := by rw [hZd]; exact div_pos hZ0 (by positivity)
  have hdn : 0 < d1^3 + 3*d1^2*k1*t + 9*d1^2*k3 + 3*d1*k1^2*t^2 + 18*d1*k1*k3*t + 27*d1*k3^2 + k1^3*t^3 + 9*k1^2*k3*t^2 + 27*k1*k3^2*t + 27*k3^3 := by positivity
  -- the point (t, Y, Z) is a steady state
  have key := id1 k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t Y Z
  rw [hY, hZ, hP] at key
  have hC : u2 - d2*Z + 2*k4*t*Y - 2*k5*Z^2 = 0 := by
    have h2 : (d1^3 + 3*d1^2*k1*t + 9*d1^2*k3 + 3*d1*k1^2*t^2 + 18*d1*k1*k3*t + 27*d1*k3^2 + k1^3*t^3 + 9*k1^2*k3*t^2 + 27*k1*k3^2*t + 27*k3^3) * ((u2 - d2*Z + 2*k4*t*Y - 2*k5*Z^2) * (d2^2 * (d1 + k1*t + 3*k3)^2)) = 0 := by linear_combination key
    have hq : 0 < (d1^3 + 3*d1^2*k1*t + 9*d1^2*k3 + 3*d1*k1^2*t^2 + 18*d1*k1*k3*t + 27*d1*k3^2 + k1^3*t^3 + 9*k1^2*k3*t^2 + 27*k1*k3^2*t + 27*k3^3) * (d2^2 * (d1 + k1*t + 3*k3)^2) := by positivity
    have h7 : (u2 - d2*Z + 2*k4*t*Y - 2*k5*Z^2) * ((d1^3 + 3*d1^2*k1*t + 9*d1^2*k3 + 3*d1*k1^2*t^2 + 18*d1*k1*k3*t + 27*d1*k3^2 + k1^3*t^3 + 9*k1^2*k3*t^2 + 27*k1*k3^2*t + 27*k3^3) * (d2^2 * (d1 + k1*t + 3*k3)^2)) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 h7 with h | h
    · exact h
    · linarith
  have hAB : (u0 - d0*t - 2*k2*t^2 + 2*k3*Y - k4*t*Y + k5*Z^2) - (u1 - d1*Y + k0*t - k1*t*Y + k2*t^2 - k3*Y - k4*t*Y + k5*Z^2) = 0 := by linear_combination hY
  have hA : u0 - d0*t - 2*k2*t^2 + 2*k3*Y - k4*t*Y + k5*Z^2 = 0 := by
    have h3 : (u0 - d0*t - 2*k2*t^2 + 2*k3*Y - k4*t*Y + k5*Z^2) * (d1 + k1*t + 3*k3) = 0 := by
      linear_combination (-1/2) * hZ + (2 * k3) * hAB + (-(3 * k3 / 2) - (d1 + k1 * t) / 2) * hC
    rcases mul_eq_zero.1 h3 with h | h
    · exact h
    · linarith
  have hB : u1 - d1*Y + k0*t - k1*t*Y + k2*t^2 - k3*Y - k4*t*Y + k5*Z^2 = 0 := by linear_combination hA - hAB
  have hdet := det_pos t Y Z k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 ht hYp hZp hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 (by linear_combination hA) (by linear_combination hB) (by linear_combination hC)
  have key2 := id2 k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t Y Z
  rw [hY, hZ, hP] at key2
  have h4 : Pd k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t * (d1 + k1*t + 3*k3) = 2 * d2 * (d1 + k1*t + 3*k3)^2 * (8*Y*Z*k1*k3*k5 + Y*d1*d2*k4 + 2*Y*d2*k1*k3 + 3*Y*d2*k3*k4 + 4*Z*d0*d1*k5 + 4*Z*d0*k1*k5*t + 4*Z*d0*k3*k5 + 16*Z*d1*k2*k5*t - 8*Z*k0*k3*k5 + 16*Z*k1*k2*k5*t^2 + d0*d1*d2 + d0*d2*k1*t + d0*d2*k3 + d0*d2*k4*t + 4*d1*d2*k2*t - 2*d2*k0*k3 + d2*k0*k4*t + 4*d2*k1*k2*t^2 + 6*d2*k2*k4*t^2) := by
    have hq : 0 < d1^3 + 3*d1^2*k1*t + 9*d1^2*k3 + 3*d1*k1^2*t^2 + 18*d1*k1*k3*t + 27*d1*k3^2 + k1^3*t^3 + 9*k1^2*k3*t^2 + 27*k1*k3^2*t + 27*k3^3 := by positivity
    have h5 : (d1^3 + 3*d1^2*k1*t + 9*d1^2*k3 + 3*d1*k1^2*t^2 + 18*d1*k1*k3*t + 27*d1*k3^2 + k1^3*t^3 + 9*k1^2*k3*t^2 + 27*k1*k3^2*t + 27*k3^3) * (Pd k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t * (d1 + k1*t + 3*k3) - 2 * d2 * (d1 + k1*t + 3*k3)^2 * (8*Y*Z*k1*k3*k5 + Y*d1*d2*k4 + 2*Y*d2*k1*k3 + 3*Y*d2*k3*k4 + 4*Z*d0*d1*k5 + 4*Z*d0*k1*k5*t + 4*Z*d0*k3*k5 + 16*Z*d1*k2*k5*t - 8*Z*k0*k3*k5 + 16*Z*k1*k2*k5*t^2 + d0*d1*d2 + d0*d2*k1*t + d0*d2*k3 + d0*d2*k4*t + 4*d1*d2*k2*t - 2*d2*k0*k3 + d2*k0*k4*t + 4*d2*k1*k2*t^2 + 6*d2*k2*k4*t^2)) = 0 := by linear_combination key2
    rcases mul_eq_zero.1 h5 with h | h
    · linarith
    · linear_combination h
  have hm := mul_pos (show (0:ℝ) < 2 * d2 * (d1 + k1*t + 3*k3)^2 by positivity) hdet
  have h9 : Pd k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t * (d1 + k1*t + 3*k3) = 2 * d2 * (d1 + k1*t + 3*k3)^2 * (8*Y*Z*k1*k3*k5 + Y*d1*d2*k4 + 2*Y*d2*k1*k3 + 3*Y*d2*k3*k4 + 4*Z*d0*d1*k5 + 4*Z*d0*k1*k5*t + 4*Z*d0*k3*k5 + 16*Z*d1*k2*k5*t - 8*Z*k0*k3*k5 + 16*Z*k1*k2*k5*t^2 + d0*d1*d2 + d0*d2*k1*t + d0*d2*k3 + d0*d2*k4*t + 4*d1*d2*k2*t - 2*d2*k0*k3 + d2*k0*k4*t + 4*d2*k1*k2*t^2 + 6*d2*k2*k4*t^2) := by linear_combination h4
  have : 0 < Pd k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t * (d1 + k1*t + 3*k3) := by rw [h9]; exact lt_of_lt_of_eq hm (by ring)
  exact pos_of_mul_pos_left this hden.le

end CSTR.Hand1275

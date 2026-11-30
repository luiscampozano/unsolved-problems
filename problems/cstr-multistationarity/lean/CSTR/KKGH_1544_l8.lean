import CSTR.Field

namespace CSTR.KKGH_1544

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
theorem cell_1544_cmmm_7 (z0 z1 z2 K0 K1 K2 K3 K4 K5 : ℝ) (hkp0 : 0 < K0) (hkp1 : 0 < K1) (hkp2 : 0 < K2) (hkp3 : 0 < K3) (hkp4 : 0 < K4) (hkp5 : 0 < K5) (hzp0 : 0 < z0) (hs0 : 0 < -1 * (z0 - 1)) (hN0 : 0 < ((K0*z0 - K0 - K1*z1^2 + K1 + 2*K2*z0^2 - 2*K2 - 2*K3*z1 + 2*K3 + 2*K4*z0^2 - 2*K4 - 2*K5*z1*z2 + 2*K5) : ℝ)) (hU0 : 0 < ((K1*z0 - K1*z1^2 + 2*K2*z0^2 - 2*K2*z0 + 2*K3*z0 - 2*K3*z1 + 2*K4*z0^2 - 2*K4*z0 + 2*K5*z0 - 2*K5*z1*z2) : ℝ)) (hzp1 : 0 < z1) (hs1 : 0 < -1 * (z1 - 1)) (hN1 : 0 < ((-2*K0*z0 + 2*K0 + 2*K1*z1^2 - 2*K1 - K2*z0^2 + K2 + K3*z1 - K3 - K4*z0^2 + K4 + K5*z1*z2 - K5) : ℝ)) (hU1 : 0 < ((-2*K0*z0 + 2*K0*z1 + 2*K1*z1^2 - 2*K1*z1 - K2*z0^2 + K2*z1 - K4*z0^2 + K4*z1 + K5*z1*z2 - K5*z1) : ℝ)) (hzp2 : 0 < z2) (hs2 : 0 < -1 * (z2 - 1)) (hN2 : 0 < ((-K4*z0^2 + K4 + K5*z1*z2 - K5) : ℝ)) (hU2 : 0 < ((-K4*z0^2 + K4*z2 + K5*z1*z2 - K5*z2) : ℝ)) (hn0 : 0 ≤ ((-z1*z2 + z2) : ℝ)) (hn1 : 0 ≤ ((-z0^2 + z2) : ℝ)) (hn2 : 0 ≤ ((-z1*z2 + z1) : ℝ)) (hn3 : 0 ≤ ((z0 - z1*z2) : ℝ)) (hn4 : 0 ≤ ((-z1^2 + z1) : ℝ)) (hn5 : 0 ≤ ((-z0 + z1) : ℝ)) (hn6 : 0 ≤ ((z0^2 - z1*z2) : ℝ)) : False := by
  have t0 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp0) hn5) (le_of_lt hN0)) (le_of_lt hkp4)) (le_of_lt hkp4))
  have t1 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp0) hn0) (le_of_lt hU0)) (le_of_lt hkp4)) (le_of_lt hkp4))
  have t2 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs1) hn3) (le_of_lt hU0)) (le_of_lt hkp4)) (le_of_lt hkp4))
  have t3 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hn0 hn5) (le_of_lt hU0)) (le_of_lt hkp4)) (le_of_lt hkp4))
  have t4 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs1) hU1) hkp4) hkp4)
  have t5 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp0) hn5) (le_of_lt hU1)) (le_of_lt hkp4)) (le_of_lt hkp4))
  have t6 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp0) hn5) (le_of_lt hN2)) (le_of_lt hkp2)) (le_of_lt hkp4))
  have t7 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp0) hn5) (le_of_lt hN2)) (le_of_lt hkp2)) (le_of_lt hkp5))
  have t8 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp0) hn5) (le_of_lt hN2)) (le_of_lt hkp4)) (le_of_lt hkp4))
  have t9 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp0) hn6) (le_of_lt hN2)) (le_of_lt hkp2)) (le_of_lt hkp5))
  have t10 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs1) hn6) (le_of_lt hN2)) (le_of_lt hkp2)) (le_of_lt hkp4))
  have t11 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs1) hn6) (le_of_lt hN2)) (le_of_lt hkp2)) (le_of_lt hkp5))
  have t12 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs1) hn6) (le_of_lt hN2)) (le_of_lt hkp4)) (le_of_lt hkp4))
  have t13 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hn5 hn6) (le_of_lt hN2)) (le_of_lt hkp2)) (le_of_lt hkp5))
  have t14 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp0) hn0) (le_of_lt hU2)) (le_of_lt hkp2)) (le_of_lt hkp4))
  have t15 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp0) hn0) (le_of_lt hU2)) (le_of_lt hkp4)) (le_of_lt hkp4))
  have t16 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp0) hn4) (le_of_lt hU2)) (le_of_lt hkp2)) (le_of_lt hkp5))
  have t17 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs0) hn5) (le_of_lt hU2)) (le_of_lt hkp2)) (le_of_lt hkp4))
  have t18 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp1) hn5) (le_of_lt hU2)) (le_of_lt hkp2)) (le_of_lt hkp5))
  have t19 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp1) hn6) (le_of_lt hU2)) (le_of_lt hkp2)) (le_of_lt hkp4))
  have t20 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp1) hn6) (le_of_lt hU2)) (le_of_lt hkp4)) (le_of_lt hkp4))
  have t21 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs1) hn3) (le_of_lt hU2)) (le_of_lt hkp2)) (le_of_lt hkp4))
  have t22 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs1) hn3) (le_of_lt hU2)) (le_of_lt hkp4)) (le_of_lt hkp4))
  have t23 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs1) hn4) (le_of_lt hU2)) (le_of_lt hkp2)) (le_of_lt hkp5))
  have t24 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs1) hn5) (le_of_lt hU2)) (le_of_lt hkp4)) (le_of_lt hkp4))
  have t25 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp2) hn5) (le_of_lt hU2)) (le_of_lt hkp2)) (le_of_lt hkp4))
  have t26 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp2) hn5) (le_of_lt hU2)) (le_of_lt hkp4)) (le_of_lt hkp4))
  have t27 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hn3 hn5) (le_of_lt hU2)) (le_of_lt hkp2)) (le_of_lt hkp4))
  have t28 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hn3 hn5) (le_of_lt hU2)) (le_of_lt hkp4)) (le_of_lt hkp4))
  have t29 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hn4 hn5) (le_of_lt hU2)) (le_of_lt hkp2)) (le_of_lt hkp5))
  have t30 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hn5 hn5) (le_of_lt hU2)) (le_of_lt hkp4)) (le_of_lt hkp4))
  have t31 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hn2 hn3) (le_of_lt hkp2)) (le_of_lt hkp5)) (le_of_lt hkp5))
  have t32 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hn5 hn6) (le_of_lt hkp2)) (le_of_lt hkp4)) (le_of_lt hkp4))
  have t33 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hn6 hn6) (le_of_lt hkp2)) (le_of_lt hkp4)) (le_of_lt hkp4))
  have t34 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hn5 hn6) (le_of_lt hkp4)) (le_of_lt hkp4)) (le_of_lt hkp4))
  have t35 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hn6 hn6) (le_of_lt hkp4)) (le_of_lt hkp4)) (le_of_lt hkp4))
  have key : (0:ℝ) < 0 := by linear_combination (2 : ℝ) * t0 + (2 : ℝ) * t1 + (2 : ℝ) * t2 + (2 : ℝ) * t3 + (1 : ℝ) * t4 + (1 : ℝ) * t5 + (3 : ℝ) * t6 + (3 : ℝ) * t7 + (3 : ℝ) * t8 + (3 : ℝ) * t9 + (3 : ℝ) * t10 + (3 : ℝ) * t11 + (3 : ℝ) * t12 + (3 : ℝ) * t13 + (3 : ℝ) * t14 + (3 : ℝ) * t15 + (3 : ℝ) * t16 + (3 : ℝ) * t17 + (3 : ℝ) * t18 + (3 : ℝ) * t19 + (3 : ℝ) * t20 + (3 : ℝ) * t21 + (3 : ℝ) * t22 + (3 : ℝ) * t23 + (3 : ℝ) * t24 + (3 : ℝ) * t25 + (3 : ℝ) * t26 + (3 : ℝ) * t27 + (3 : ℝ) * t28 + (3 : ℝ) * t29 + (3 : ℝ) * t30 + (3 : ℝ) * t31 + (3 : ℝ) * t32 + (3 : ℝ) * t33 + (3 : ℝ) * t34 + (3 : ℝ) * t35
  exact absurd key (lt_irrefl 0)

end CSTR.KKGH_1544

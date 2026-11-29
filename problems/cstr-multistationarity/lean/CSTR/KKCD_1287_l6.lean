import CSTR.Field

namespace CSTR.KKCD_1287

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
theorem cell_1287_cmmm_5 (z0 z1 z2 K0 K1 K2 K3 K4 K5 : ℝ) (hkp0 : 0 < K0) (hkp1 : 0 < K1) (hkp2 : 0 < K2) (hkp3 : 0 < K3) (hkp4 : 0 < K4) (hkp5 : 0 < K5) (hzp0 : 0 < z0) (hs0 : 0 < -1 * (z0 - 1)) (hN0 : 0 < ((2*K2*z0^2 - 2*K2 - 2*K3*z2^2 + 2*K3 + K4*z0*z1 - K4 - K5*z1 + K5) : ℝ)) (hU0 : 0 < ((2*K2*z0^2 - 2*K2*z0 + 2*K3*z0 - 2*K3*z2^2 + K4*z0*z1 - K4*z0 + K5*z0 - K5*z1) : ℝ)) (hzp1 : 0 < z1) (hs1 : 0 < -1 * (z1 - 1)) (hN1 : 0 < ((-K0*z0 + K0 + K1*z0*z1 - K1) : ℝ)) (hU1 : 0 < ((-K0*z0 + K0*z1 + K1*z0*z1 - K1*z1) : ℝ)) (hzp2 : 0 < z2) (hs2 : 0 < -1 * (z2 - 1)) (hN2 : 0 < ((-2*K2*z0^2 + 2*K2 + 2*K3*z2^2 - 2*K3) : ℝ)) (hU2 : 0 < ((-2*K2*z0^2 + 2*K2*z2 + 2*K3*z2^2 - 2*K3*z2) : ℝ)) (hc5 : 0 < ((-z0*z1 + z2) : ℝ)) (hn0 : 0 ≤ ((z1 - z2^2) : ℝ)) (hn1 : 0 ≤ ((z0 - z2^2) : ℝ)) (hn2 : 0 ≤ ((z0*z1 - z2^2) : ℝ)) (hn3 : 0 ≤ ((z1 - z2) : ℝ)) (hn4 : 0 ≤ ((z0 - z2) : ℝ)) : False := by
  have t0 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs0) hn3) (le_of_lt hN0)) (le_of_lt hkp1))
  have t1 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp2) hn3) (le_of_lt hN0)) (le_of_lt hkp1))
  have t2 := (mul_nonneg (mul_nonneg (mul_nonneg hn3 hn4) (le_of_lt hN0)) (le_of_lt hkp1))
  have t3 := (mul_pos (mul_pos hs1 hU0) hkp0)
  have t4 := (mul_pos (mul_pos (mul_pos hs1 hs1) hU0) hkp0)
  have t5 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs1) hn0) (le_of_lt hU0)) (le_of_lt hkp0))
  have t6 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs1) hn3) (le_of_lt hU0)) (le_of_lt hkp0))
  have t7 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp2) hn0) (le_of_lt hU0)) (le_of_lt hkp0))
  have t8 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hc5) hn3) (le_of_lt hU0)) (le_of_lt hkp0))
  have t9 := (mul_nonneg (mul_nonneg (mul_nonneg hn2 hn3) (le_of_lt hU0)) (le_of_lt hkp0))
  have t10 := (mul_nonneg (mul_nonneg (mul_nonneg hn3 hn3) (le_of_lt hU0)) (le_of_lt hkp0))
  have t11 := (mul_pos (mul_pos (mul_pos hs0 hs1) hU1) hkp5)
  have t12 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs1) hn0) (le_of_lt hU1)) (le_of_lt hkp5))
  have t13 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs1) hn4) (le_of_lt hU1)) (le_of_lt hkp4))
  have t14 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs1) hn4) (le_of_lt hU1)) (le_of_lt hkp5))
  have t15 := (mul_pos (mul_pos (mul_pos hzp2 hc5) hU1) hkp5)
  have t16 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp2) hn2) (le_of_lt hU1)) (le_of_lt hkp5))
  have t17 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp2) hn4) (le_of_lt hU1)) (le_of_lt hkp4))
  have t18 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hc5) hn3) (le_of_lt hU1)) (le_of_lt hkp5))
  have t19 := (mul_nonneg (mul_nonneg (mul_nonneg hn2 hn3) (le_of_lt hU1)) (le_of_lt hkp5))
  have t20 := (mul_nonneg (mul_nonneg (mul_nonneg hn3 hn3) (le_of_lt hU1)) (le_of_lt hkp5))
  have t21 := (mul_nonneg (mul_nonneg (mul_nonneg hn3 hn4) (le_of_lt hU1)) (le_of_lt hkp4))
  have t22 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs0) hn3) (le_of_lt hN2)) (le_of_lt hkp1))
  have t23 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs0) hn4) (le_of_lt hN2)) (le_of_lt hkp0))
  have t24 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp2) hn3) (le_of_lt hN2)) (le_of_lt hkp1))
  have t25 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp2) hn4) (le_of_lt hN2)) (le_of_lt hkp0))
  have t26 := (mul_nonneg (mul_nonneg (mul_nonneg hn3 hn4) (le_of_lt hN2)) (le_of_lt hkp1))
  have t27 := (mul_nonneg (mul_nonneg (mul_nonneg hn4 hn4) (le_of_lt hN2)) (le_of_lt hkp0))
  have t28 := (mul_pos (mul_pos hs0 hU2) hkp0)
  have t29 := (mul_pos (mul_pos (mul_pos hs1 hc5) hkp0) hkp4)
  have t30 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs1) hn4) (le_of_lt hkp0)) (le_of_lt hkp4))
  have t31 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hc5) hn3) (le_of_lt hkp0)) (le_of_lt hkp4))
  have t32 := (mul_nonneg (mul_nonneg (mul_nonneg hn4 hn4) (le_of_lt hkp0)) (le_of_lt hkp4))
  have t33 := (mul_pos (mul_pos (mul_pos hs0 hc5) hkp1) hkp5)
  have t34 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs1) hn3) (le_of_lt hkp1)) (le_of_lt hkp4))
  have t35 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hc5) hn3) (le_of_lt hkp1)) (le_of_lt hkp4))
  have t36 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hc5) hn4) (le_of_lt hkp1)) (le_of_lt hkp4))
  have t37 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hc5) hn4) (le_of_lt hkp1)) (le_of_lt hkp5))
  have t38 := (mul_nonneg (mul_nonneg (mul_nonneg hn3 hn3) (le_of_lt hkp1)) (le_of_lt hkp4))
  have t39 := (mul_nonneg (mul_nonneg (mul_nonneg hn3 hn3) (le_of_lt hkp1)) (le_of_lt hkp5))
  have t40 := (mul_nonneg (mul_nonneg (mul_nonneg hn3 hn4) (le_of_lt hkp1)) (le_of_lt hkp4))
  have key : (0:ℝ) < 0 := by linear_combination (1/4 : ℝ) * t0 + (1/4 : ℝ) * t1 + (1/4 : ℝ) * t2 + (1/8 : ℝ) * t3 + (1/8 : ℝ) * t4 + (1/8 : ℝ) * t5 + (1/4 : ℝ) * t6 + (1/8 : ℝ) * t7 + (1/8 : ℝ) * t8 + (1/8 : ℝ) * t9 + (1/4 : ℝ) * t10 + (1/4 : ℝ) * t11 + (1/4 : ℝ) * t12 + (1/4 : ℝ) * t13 + (1/4 : ℝ) * t14 + (1/4 : ℝ) * t15 + (1/4 : ℝ) * t16 + (1/4 : ℝ) * t17 + (1/4 : ℝ) * t18 + (1/4 : ℝ) * t19 + (1/4 : ℝ) * t20 + (1/4 : ℝ) * t21 + (1/4 : ℝ) * t22 + (1/4 : ℝ) * t23 + (1/4 : ℝ) * t24 + (1/4 : ℝ) * t25 + (1/4 : ℝ) * t26 + (1/4 : ℝ) * t27 + (1/4 : ℝ) * t28 + (1/4 : ℝ) * t29 + (1/4 : ℝ) * t30 + (1/4 : ℝ) * t31 + (1/4 : ℝ) * t32 + (1/4 : ℝ) * t33 + (1/4 : ℝ) * t34 + (1/4 : ℝ) * t35 + (1/4 : ℝ) * t36 + (1/4 : ℝ) * t37 + (1/4 : ℝ) * t38 + (1/4 : ℝ) * t39 + (1/4 : ℝ) * t40
  exact absurd key (lt_irrefl 0)

end CSTR.KKCD_1287

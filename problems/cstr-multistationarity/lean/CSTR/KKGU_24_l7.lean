import CSTR.Field

namespace CSTR.KKGU_24

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
theorem cell_24_cmmp_6 (z0 z1 z2 K0 K1 K2 K3 K4 : ℝ) (hkp0 : 0 < K0) (hkp1 : 0 < K1) (hkp2 : 0 < K2) (hkp3 : 0 < K3) (hkp4 : 0 < K4) (hzp0 : 0 < z0) (hs0 : 0 < -1 * (z0 - 1)) (hN0 : 0 < ((2*K2*z0^2 - 2*K2 - 2*K3*z1*z2 + 2*K3 + K4*z0*z2 - K4) : ℝ)) (hU0 : 0 < ((2*K2*z0^2 - 2*K2*z0 + 2*K3*z0 - 2*K3*z1*z2 + K4*z0*z2 - K4*z0) : ℝ)) (hzp1 : 0 < z1) (hs1 : 0 < -1 * (z1 - 1)) (hN1 : 0 < ((-K0*z0 + K0 + K1*z0*z1 - K1 - K2*z0^2 + K2 + K3*z1*z2 - K3 - 2*K4*z0*z2 + 2*K4) : ℝ)) (hU1 : 0 < ((-K0*z0 + K0*z1 + K1*z0*z1 - K1*z1 - K2*z0^2 + K2*z1 + K3*z1*z2 - K3*z1 - 2*K4*z0*z2 + 2*K4*z1) : ℝ)) (hzp2 : 0 < z2) (hs2 : 0 < 1 * (z2 - 1)) (hN2 : 0 < ((K2*z0^2 - K2 - K3*z1*z2 + K3 - K4*z0*z2 + K4) : ℝ)) (hU2 : 0 < ((K2*z0^2 - K2*z2 - K3*z1*z2 + K3*z2 - K4*z0*z2 + K4*z2) : ℝ)) (hc6 : 0 < ((z0 - z1) : ℝ)) (hn0 : 0 ≤ ((z2 - 1) : ℝ)) (hn1 : 0 ≤ ((z1*z2 - z1) : ℝ)) (hn2 : 0 ≤ ((z0*z2 - z1) : ℝ)) (hn3 : 0 ≤ ((z0 - z1^2) : ℝ)) (hn4 : 0 ≤ ((z0*z2 - z1^2) : ℝ)) (hn5 : 0 ≤ ((z0*z2 - z0) : ℝ)) : False := by
  have t0 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs0) hn1) (le_of_lt hN0)) (le_of_lt hkp4))
  have t1 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp1) hn1) (le_of_lt hN0)) (le_of_lt hkp4))
  have t2 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hc6) hn1) (le_of_lt hN0)) (le_of_lt hkp4))
  have t3 := (mul_pos (mul_pos hs0 hU0) hkp3)
  have t4 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs0) hn0) (le_of_lt hU0)) (le_of_lt hkp4))
  have t5 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs0) hn3) (le_of_lt hU0)) (le_of_lt hkp3))
  have t6 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp1) hn3) (le_of_lt hU0)) (le_of_lt hkp3))
  have t7 := (mul_pos (mul_pos (mul_pos hs1 hs1) hU0) hkp3)
  have t8 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs1) hn0) (le_of_lt hU0)) (le_of_lt hkp4))
  have t9 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hc6) hn3) (le_of_lt hU0)) (le_of_lt hkp3))
  have t10 := (mul_pos (mul_pos hc6 hN1) hkp3)
  have t11 := (mul_pos (mul_pos hs0 hU1) hkp3)
  have t12 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs0) hn0) (le_of_lt hU1)) (le_of_lt hkp4))
  have t13 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs0) hn5) (le_of_lt hU1)) (le_of_lt hkp4))
  have t14 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp1) hn1) (le_of_lt hU1)) (le_of_lt hkp4))
  have t15 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hc6) hn1) (le_of_lt hU1)) (le_of_lt hkp4))
  have t16 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hc6) hn5) (le_of_lt hU1)) (le_of_lt hkp4))
  have t17 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs0) hn5) (le_of_lt hN2)) (le_of_lt hkp4))
  have t18 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp1) hn1) (le_of_lt hN2)) (le_of_lt hkp4))
  have t19 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hc6) hn1) (le_of_lt hN2)) (le_of_lt hkp4))
  have t20 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hc6) hn5) (le_of_lt hN2)) (le_of_lt hkp4))
  have t21 := (mul_pos (mul_pos (mul_pos hs2 hc6) hkp0) hkp4)
  have t22 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs0) hn1) (le_of_lt hkp1)) (le_of_lt hkp4))
  have t23 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs0) hn3) (le_of_lt hkp1)) (le_of_lt hkp3))
  have t24 := (mul_pos (mul_pos (mul_pos hc6 hc6) hkp1) hkp3)
  have t25 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs0) hn5) (le_of_lt hkp2)) (le_of_lt hkp4))
  have t26 := (mul_pos (mul_pos (mul_pos hs2 hc6) hkp2) hkp4)
  have t27 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hc6) hn5) (le_of_lt hkp2)) (le_of_lt hkp4))
  have t28 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs0) hn1) (le_of_lt hkp3)) (le_of_lt hkp4))
  have t29 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hc6) hn5) (le_of_lt hkp3)) (le_of_lt hkp4))
  have t30 := (mul_pos (mul_pos (mul_pos hs2 hc6) hkp4) hkp4)
  have t31 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs2) hn2) (le_of_lt hkp4)) (le_of_lt hkp4))
  have t32 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hc6) hn5) (le_of_lt hkp4)) (le_of_lt hkp4))
  have t33 := (mul_nonneg (mul_nonneg (mul_nonneg hn5 hn5) (le_of_lt hkp4)) (le_of_lt hkp4))
  have key : (0:ℝ) < 0 := by linear_combination (1/6 : ℝ) * t0 + (1/6 : ℝ) * t1 + (1/6 : ℝ) * t2 + (1/9 : ℝ) * t3 + (1/12 : ℝ) * t4 + (1/9 : ℝ) * t5 + (1/9 : ℝ) * t6 + (1/9 : ℝ) * t7 + (1/6 : ℝ) * t8 + (1/9 : ℝ) * t9 + (4/9 : ℝ) * t10 + (4/9 : ℝ) * t11 + (1/2 : ℝ) * t12 + (1/2 : ℝ) * t13 + (1/2 : ℝ) * t14 + (1/2 : ℝ) * t15 + (1/2 : ℝ) * t16 + (1/6 : ℝ) * t17 + (1/6 : ℝ) * t18 + (1/6 : ℝ) * t19 + (1/6 : ℝ) * t20 + (1/2 : ℝ) * t21 + (1/2 : ℝ) * t22 + (4/9 : ℝ) * t23 + (4/9 : ℝ) * t24 + (1/2 : ℝ) * t25 + (1/6 : ℝ) * t26 + (1/3 : ℝ) * t27 + (1/6 : ℝ) * t28 + (1/6 : ℝ) * t29 + (1/12 : ℝ) * t30 + (3/4 : ℝ) * t31 + (1/6 : ℝ) * t32 + (1/4 : ℝ) * t33
  exact absurd key (lt_irrefl 0)

end CSTR.KKGU_24

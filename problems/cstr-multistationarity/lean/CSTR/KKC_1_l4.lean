import CSTR.Field

namespace CSTR.KKC_1

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
theorem cell_1281_cmmm_3 (z0 z1 z2 K0 K1 K2 K3 K4 K5 : ℝ) (hkp0 : 0 < K0) (hkp1 : 0 < K1) (hkp2 : 0 < K2) (hkp3 : 0 < K3) (hkp4 : 0 < K4) (hkp5 : 0 < K5) (hzp0 : 0 < z0) (hs0 : 0 < -1 * (z0 - 1)) (hN0 : 0 < ((2*K2*z0^2 - 2*K2 - 2*K3*z1 + 2*K3) : ℝ)) (hU0 : 0 < ((2*K2*z0^2 - 2*K2*z0 + 2*K3*z0 - 2*K3*z1) : ℝ)) (hzp1 : 0 < z1) (hs1 : 0 < -1 * (z1 - 1)) (hN1 : 0 < ((-K0*z0 + K0 + K1*z0*z1 - K1 - K2*z0^2 + K2 + K3*z1 - K3 + K4*z1*z2 - K4 - K5*z2^2 + K5) : ℝ)) (hU1 : 0 < ((-K0*z0 + K0*z1 + K1*z0*z1 - K1*z1 - K2*z0^2 + K2*z1 + K4*z1*z2 - K4*z1 + K5*z1 - K5*z2^2) : ℝ)) (hzp2 : 0 < z2) (hs2 : 0 < -1 * (z2 - 1)) (hN2 : 0 < ((-K4*z1*z2 + K4 + K5*z2^2 - K5) : ℝ)) (hU2 : 0 < ((-K4*z1*z2 + K4*z2 + K5*z2^2 - K5*z2) : ℝ)) (hc3 : 0 < ((-z0 + z1*z2) : ℝ)) (hn0 : 0 ≤ ((z0 - z1) : ℝ)) (hn1 : 0 ≤ ((z1 - z2^2) : ℝ)) (hn2 : 0 ≤ ((z0 - z2^2) : ℝ)) : False := by
  have t0 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs0) hn0) (le_of_lt hN2)) (le_of_lt hkp3))
  have t1 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs2) hn0) (le_of_lt hN2)) (le_of_lt hkp3))
  have t2 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs2) hn2) (le_of_lt hN2)) (le_of_lt hkp3))
  have t3 := (mul_nonneg (mul_nonneg (mul_nonneg hn0 hn0) (le_of_lt hN2)) (le_of_lt hkp3))
  have t4 := (mul_pos (mul_pos hzp2 hU2) hkp3)
  have t5 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs0) hn0) (le_of_lt hU2)) (le_of_lt hkp3))
  have t6 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs0) hn1) (le_of_lt hU2)) (le_of_lt hkp3))
  have t7 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp1) hn0) (le_of_lt hU2)) (le_of_lt hkp3))
  have t8 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp1) hn2) (le_of_lt hU2)) (le_of_lt hkp3))
  have t9 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp2) hn0) (le_of_lt hU2)) (le_of_lt hkp3))
  have t10 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp2) hn1) (le_of_lt hU2)) (le_of_lt hkp3))
  have t11 := (mul_nonneg (mul_nonneg (mul_nonneg hn0 hn0) (le_of_lt hU2)) (le_of_lt hkp3))
  have t12 := (mul_nonneg (mul_nonneg (mul_nonneg hn0 hn2) (le_of_lt hU2)) (le_of_lt hkp3))
  have t13 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hkp3) hkp5)
  have t14 := (mul_pos (mul_pos (mul_pos hzp0 hc3) hkp3) hkp4)
  have t15 := (mul_pos (mul_pos (mul_pos hzp0 hc3) hkp3) hkp5)
  have t16 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp0) hn0) (le_of_lt hkp3)) (le_of_lt hkp4))
  have t17 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp0) hn1) (le_of_lt hkp3)) (le_of_lt hkp4))
  have t18 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs0) hn0) (le_of_lt hkp3)) (le_of_lt hkp5))
  have t19 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hkp3) hkp4)
  have t20 := (mul_pos (mul_pos (mul_pos hzp1 hs2) hkp3) hkp5)
  have t21 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp1) hn1) (le_of_lt hkp3)) (le_of_lt hkp5))
  have t22 := (mul_pos (mul_pos (mul_pos hs1 hc3) hkp3) hkp4)
  have t23 := (mul_pos (mul_pos (mul_pos hs1 hc3) hkp3) hkp5)
  have t24 := (mul_pos (mul_pos (mul_pos hzp2 hc3) hkp3) hkp4)
  have t25 := (mul_pos (mul_pos (mul_pos hzp2 hc3) hkp3) hkp5)
  have t26 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp2) hn0) (le_of_lt hkp3)) (le_of_lt hkp5))
  have t27 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp2) hn2) (le_of_lt hkp3)) (le_of_lt hkp5))
  have t28 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hc3) hn0) (le_of_lt hkp3)) (le_of_lt hkp4))
  have t29 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hc3) hn2) (le_of_lt hkp3)) (le_of_lt hkp4))
  have t30 := (mul_nonneg (mul_nonneg (mul_nonneg hn0 hn2) (le_of_lt hkp3)) (le_of_lt hkp5))
  have t31 := (mul_nonneg (mul_nonneg (mul_nonneg hn1 hn1) (le_of_lt hkp3)) (le_of_lt hkp4))
  have t32 := (mul_nonneg (mul_nonneg (mul_nonneg hn1 hn1) (le_of_lt hkp3)) (le_of_lt hkp5))
  have key : (0:ℝ) < 0 := by linear_combination (2 : ℝ) * t0 + (1 : ℝ) * t1 + (1 : ℝ) * t2 + (2 : ℝ) * t3 + (1 : ℝ) * t4 + (6 : ℝ) * t5 + (1 : ℝ) * t6 + (7 : ℝ) * t7 + (1 : ℝ) * t8 + (2 : ℝ) * t9 + (1 : ℝ) * t10 + (5 : ℝ) * t11 + (1 : ℝ) * t12 + (2 : ℝ) * t13 + (4 : ℝ) * t14 + (2 : ℝ) * t15 + (8 : ℝ) * t16 + (4 : ℝ) * t17 + (4 : ℝ) * t18 + (3 : ℝ) * t19 + (1 : ℝ) * t20 + (1 : ℝ) * t21 + (4 : ℝ) * t22 + (2 : ℝ) * t23 + (4 : ℝ) * t24 + (2 : ℝ) * t25 + (5 : ℝ) * t26 + (1 : ℝ) * t27 + (2 : ℝ) * t28 + (2 : ℝ) * t29 + (8 : ℝ) * t30 + (1 : ℝ) * t31 + (1 : ℝ) * t32
  exact absurd key (lt_irrefl 0)

end CSTR.KKC_1

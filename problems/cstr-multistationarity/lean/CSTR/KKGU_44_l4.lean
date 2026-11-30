import CSTR.Field

namespace CSTR.KKGU_44

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
theorem cell_44_cmpm_3 (z0 z1 z2 K0 K1 K2 K3 K4 : ℝ) (hkp0 : 0 < K0) (hkp1 : 0 < K1) (hkp2 : 0 < K2) (hkp3 : 0 < K3) (hkp4 : 0 < K4) (hzp0 : 0 < z0) (hs0 : 0 < -1 * (z0 - 1)) (hN0 : 0 < ((K0*z0 - K0 - K1*z1*z2 + K1 + K2*z0*z1 - K2 - K3*z2^2 + K3 + K4*z0*z1 - K4) : ℝ)) (hU0 : 0 < ((K1*z0 - K1*z1*z2 + K2*z0*z1 - K2*z0 + K3*z0 - K3*z2^2 + K4*z0*z1 - K4*z0) : ℝ)) (hzp1 : 0 < z1) (hs1 : 0 < 1 * (z1 - 1)) (hN1 : 0 < ((K0*z0 - K0 - K1*z1*z2 + K1 - K2*z0*z1 + K2 + K3*z2^2 - K3) : ℝ)) (hU1 : 0 < ((K0*z0 - K0*z1 - K1*z1*z2 + K1*z1 - K2*z0*z1 + K2*z1 - K3*z1 + K3*z2^2) : ℝ)) (hzp2 : 0 < z2) (hs2 : 0 < -1 * (z2 - 1)) (hN2 : 0 < ((-K0*z0 + K0 + K1*z1*z2 - K1 - 2*K2*z0*z1 + 2*K2 + 2*K3*z2^2 - 2*K3) : ℝ)) (hU2 : 0 < ((-K0*z0 + K0*z2 + K1*z1*z2 - K1*z2 - 2*K2*z0*z1 + 2*K2*z2 + 2*K3*z2^2 - 2*K3*z2) : ℝ)) (hc3 : 0 < ((-z0*z1 + z2) : ℝ)) (hn0 : 0 ≤ ((z1 - 1) : ℝ)) (hn1 : 0 ≤ ((z1 - z2) : ℝ)) (hn2 : 0 ≤ ((z1*z2 - z2) : ℝ)) : False := by
  have t0 := (mul_pos (mul_pos hc3 hN0) hkp1)
  have t1 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp0) hn2) (le_of_lt hN0)) (le_of_lt hkp4))
  have t2 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs0) hn2) (le_of_lt hN0)) (le_of_lt hkp4))
  have t3 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp2) hn2) (le_of_lt hN0)) (le_of_lt hkp1))
  have t4 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs2) hn2) (le_of_lt hN0)) (le_of_lt hkp1))
  have t5 := (mul_pos (mul_pos (mul_pos hzp2 hs2) hU0) hkp1)
  have t6 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs2) hn1) (le_of_lt hU0)) (le_of_lt hkp1))
  have t7 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp0) hn2) (le_of_lt hN2)) (le_of_lt hkp4))
  have t8 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs0) hn2) (le_of_lt hN2)) (le_of_lt hkp4))
  have t9 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp2) hn2) (le_of_lt hN2)) (le_of_lt hkp1))
  have t10 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs2) hn2) (le_of_lt hN2)) (le_of_lt hkp1))
  have t11 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hU2) hkp1)
  have t12 := (mul_pos (mul_pos (mul_pos hs0 hc3) hkp0) hkp1)
  have t13 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs0) hn2) (le_of_lt hkp0)) (le_of_lt hkp1))
  have t14 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs0) hn2) (le_of_lt hkp0)) (le_of_lt hkp4))
  have t15 := (mul_pos (mul_pos (mul_pos hs1 hc3) hkp1) hkp4)
  have t16 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs1) hn2) (le_of_lt hkp1)) (le_of_lt hkp1))
  have t17 := (mul_pos (mul_pos (mul_pos hs2 hc3) hkp1) hkp4)
  have t18 := (mul_pos (mul_pos (mul_pos hc3 hc3) hkp1) hkp4)
  have t19 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hc3) hn2) (le_of_lt hkp1)) (le_of_lt hkp1))
  have t20 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hc3) hn2) (le_of_lt hkp1)) (le_of_lt hkp4))
  have t21 := (mul_nonneg (mul_nonneg (mul_nonneg hn2 hn2) (le_of_lt hkp1)) (le_of_lt hkp1))
  have t22 := (mul_nonneg (mul_nonneg (mul_nonneg hn2 hn2) (le_of_lt hkp1)) (le_of_lt hkp4))
  have t23 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs2) hn2) (le_of_lt hkp4)) (le_of_lt hkp4))
  have t24 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hc3) hn2) (le_of_lt hkp4)) (le_of_lt hkp4))
  have key : (0:ℝ) < 0 := by linear_combination (1/2 : ℝ) * t0 + (1 : ℝ) * t1 + (1 : ℝ) * t2 + (1 : ℝ) * t3 + (1 : ℝ) * t4 + (1/2 : ℝ) * t5 + (1/2 : ℝ) * t6 + (1/2 : ℝ) * t7 + (1/2 : ℝ) * t8 + (1/4 : ℝ) * t9 + (1/4 : ℝ) * t10 + (1/4 : ℝ) * t11 + (1/4 : ℝ) * t12 + (1/2 : ℝ) * t13 + (1/2 : ℝ) * t14 + (1/2 : ℝ) * t15 + (1/4 : ℝ) * t16 + (1/2 : ℝ) * t17 + (1/2 : ℝ) * t18 + (1/4 : ℝ) * t19 + (1/2 : ℝ) * t20 + (1/4 : ℝ) * t21 + (1/2 : ℝ) * t22 + (1 : ℝ) * t23 + (1 : ℝ) * t24
  exact absurd key (lt_irrefl 0)

end CSTR.KKGU_44

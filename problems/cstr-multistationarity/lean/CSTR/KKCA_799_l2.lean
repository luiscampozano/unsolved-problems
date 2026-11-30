import CSTR.Field

namespace CSTR.KKCA_799

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
theorem cell_799_cmmm_1 (z0 z1 z2 K0 K1 K2 K3 K4 K5 : ℝ) (hkp0 : 0 < K0) (hkp1 : 0 < K1) (hkp2 : 0 < K2) (hkp3 : 0 < K3) (hkp4 : 0 < K4) (hkp5 : 0 < K5) (hzp0 : 0 < z0) (hs0 : 0 < -1 * (z0 - 1)) (hN0 : 0 < ((K0*z0 - K0 - K1*z1 + K1 + K2*z0 - K2 - K3*z1*z2 + K3 + 2*K4*z0^2 - 2*K4 - 2*K5*z2 + 2*K5) : ℝ)) (hU0 : 0 < ((K1*z0 - K1*z1 + K3*z0 - K3*z1*z2 + 2*K4*z0^2 - 2*K4*z0 + 2*K5*z0 - 2*K5*z2) : ℝ)) (hzp1 : 0 < z1) (hs1 : 0 < -1 * (z1 - 1)) (hN1 : 0 < ((-K0*z0 + K0 + K1*z1 - K1 - K2*z0 + K2 + K3*z1*z2 - K3) : ℝ)) (hU1 : 0 < ((-K0*z0 + K0*z1 - K2*z0 + K2*z1 + K3*z1*z2 - K3*z1) : ℝ)) (hzp2 : 0 < z2) (hs2 : 0 < -1 * (z2 - 1)) (hN2 : 0 < ((-K2*z0 + K2 + K3*z1*z2 - K3 - K4*z0^2 + K4 + K5*z2 - K5) : ℝ)) (hU2 : 0 < ((-K2*z0 + K2*z2 + K3*z1*z2 - K3*z2 - K4*z0^2 + K4*z2) : ℝ)) (hc1 : 0 < ((z0 - z1) : ℝ)) (hn0 : 0 ≤ ((z0 - z1*z2) : ℝ)) : False := by
  have t0 := (mul_pos (mul_pos hc1 hN1) hkp3)
  have t1 := (mul_pos hU1 hkp3)
  have t2 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp0) hn0) (le_of_lt hU1)) (le_of_lt hkp0))
  have t3 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp0) hn0) (le_of_lt hU1)) (le_of_lt hkp2))
  have t4 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs0) hn0) (le_of_lt hU1)) (le_of_lt hkp0))
  have t5 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs0) hn0) (le_of_lt hU1)) (le_of_lt hkp2))
  have t6 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp2) hn0) (le_of_lt hU1)) (le_of_lt hkp3))
  have t7 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs2) hn0) (le_of_lt hU1)) (le_of_lt hkp3))
  have t8 := (mul_pos (mul_pos (mul_pos hzp1 hc1) hkp0) hkp3)
  have t9 := (mul_pos (mul_pos (mul_pos hc1 hc1) hkp0) hkp3)
  have t10 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hc1) hn0) (le_of_lt hkp0)) (le_of_lt hkp0))
  have t11 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hc1) hn0) (le_of_lt hkp0)) (le_of_lt hkp2))
  have t12 := (mul_nonneg (mul_nonneg (mul_nonneg hn0 hn0) (le_of_lt hkp0)) (le_of_lt hkp3))
  have t13 := (mul_pos (mul_pos (mul_pos hs0 hc1) hkp1) hkp3)
  have t14 := (mul_pos (mul_pos (mul_pos hc1 hc1) hkp1) hkp3)
  have t15 := (mul_pos (mul_pos (mul_pos hzp1 hc1) hkp2) hkp3)
  have t16 := (mul_pos (mul_pos (mul_pos hc1 hc1) hkp2) hkp3)
  have t17 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hc1) hn0) (le_of_lt hkp2)) (le_of_lt hkp2))
  have t18 := (mul_nonneg (mul_nonneg (mul_nonneg hn0 hn0) (le_of_lt hkp2)) (le_of_lt hkp3))
  have t19 := (mul_pos (mul_pos (mul_pos hs0 hc1) hkp3) hkp3)
  have t20 := (mul_pos (mul_pos (mul_pos hzp1 hs2) hkp3) hkp3)
  have t21 := (mul_nonneg (mul_nonneg (mul_nonneg hn0 hn0) (le_of_lt hkp3)) (le_of_lt hkp3))
  have key : (0:ℝ) < 0 := by linear_combination (1/2 : ℝ) * t0 + (1/2 : ℝ) * t1 + (1/2 : ℝ) * t2 + (1/2 : ℝ) * t3 + (1/2 : ℝ) * t4 + (1/2 : ℝ) * t5 + (1/2 : ℝ) * t6 + (1/2 : ℝ) * t7 + (1/2 : ℝ) * t8 + (1/2 : ℝ) * t9 + (1/2 : ℝ) * t10 + (1 : ℝ) * t11 + (1/2 : ℝ) * t12 + (1/2 : ℝ) * t13 + (1/2 : ℝ) * t14 + (1/2 : ℝ) * t15 + (1/2 : ℝ) * t16 + (1/2 : ℝ) * t17 + (1/2 : ℝ) * t18 + (1/2 : ℝ) * t19 + (1/2 : ℝ) * t20 + (1/2 : ℝ) * t21
  exact absurd key (lt_irrefl 0)

end CSTR.KKCA_799

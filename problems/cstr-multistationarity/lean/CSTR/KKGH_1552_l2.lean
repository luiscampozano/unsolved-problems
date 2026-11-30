import CSTR.Field

namespace CSTR.KKGH_1552

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
theorem cell_1552_cmmm_1 (z0 z1 z2 K0 K1 K2 K3 K4 K5 : ℝ) (hkp0 : 0 < K0) (hkp1 : 0 < K1) (hkp2 : 0 < K2) (hkp3 : 0 < K3) (hkp4 : 0 < K4) (hkp5 : 0 < K5) (hzp0 : 0 < z0) (hs0 : 0 < -1 * (z0 - 1)) (hN0 : 0 < ((K0*z0 - K0 - K1*z1^2 + K1 + K2*z0*z2 - K2 - K3*z1 + K3) : ℝ)) (hU0 : 0 < ((K1*z0 - K1*z1^2 + K2*z0*z2 - K2*z0 + K3*z0 - K3*z1) : ℝ)) (hzp1 : 0 < z1) (hs1 : 0 < -1 * (z1 - 1)) (hN1 : 0 < ((-2*K0*z0 + 2*K0 + 2*K1*z1^2 - 2*K1 - K2*z0*z2 + K2 + K3*z1 - K3 + 2*K4*z1^2 - 2*K4 - 2*K5*z2 + 2*K5) : ℝ)) (hU1 : 0 < ((-2*K0*z0 + 2*K0*z1 + 2*K1*z1^2 - 2*K1*z1 - K2*z0*z2 + K2*z1 + 2*K4*z1^2 - 2*K4*z1 + 2*K5*z1 - 2*K5*z2) : ℝ)) (hzp2 : 0 < z2) (hs2 : 0 < -1 * (z2 - 1)) (hN2 : 0 < ((K2*z0*z2 - K2 - K3*z1 + K3 - K4*z1^2 + K4 + K5*z2 - K5) : ℝ)) (hU2 : 0 < ((K2*z0*z2 - K2*z2 - K3*z1 + K3*z2 - K4*z1^2 + K4*z2) : ℝ)) (hc1 : 0 < ((z1^2 - z2) : ℝ)) (hn0 : 0 ≤ ((z0 - z1^2) : ℝ)) : False := by
  have t0 := (mul_pos (mul_pos (mul_pos hs0 hU2) hkp2) hkp4)
  have t1 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs0) hn0) (le_of_lt hU2)) (le_of_lt hkp2)) (le_of_lt hkp4))
  have t2 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hzp1) hU2) hkp2) hkp4)
  have t3 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp2) hn0) (le_of_lt hU2)) (le_of_lt hkp2)) (le_of_lt hkp4))
  have t4 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hc1) hn0) (le_of_lt hU2)) (le_of_lt hkp2)) (le_of_lt hkp4))
  have t5 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hn0 hn0) (le_of_lt hU2)) (le_of_lt hkp2)) (le_of_lt hkp4))
  have t6 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp2) hkp2) hkp2) hkp4)
  have t7 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hc1) hkp2) hkp3) hkp4)
  have t8 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hc1) hkp2) hkp4) hkp4)
  have t9 := (mul_pos (mul_pos (mul_pos (mul_pos hzp1 hs1) hkp2) hkp3) hkp4)
  have t10 := (mul_pos (mul_pos (mul_pos (mul_pos hzp2 hc1) hkp2) hkp3) hkp4)
  have t11 := (mul_pos (mul_pos (mul_pos (mul_pos hzp2 hc1) hkp2) hkp4) hkp4)
  have t12 := (mul_pos (mul_pos (mul_pos (mul_pos hc1 hc1) hkp2) hkp3) hkp4)
  have t13 := (mul_pos (mul_pos (mul_pos (mul_pos hc1 hc1) hkp2) hkp4) hkp4)
  have t14 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hc1) hn0) (le_of_lt hkp2)) (le_of_lt hkp3)) (le_of_lt hkp4))
  have t15 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hc1) hn0) (le_of_lt hkp2)) (le_of_lt hkp4)) (le_of_lt hkp4))
  have key : (0:ℝ) < 0 := by linear_combination (1 : ℝ) * t0 + (1 : ℝ) * t1 + (1 : ℝ) * t2 + (1 : ℝ) * t3 + (1 : ℝ) * t4 + (1 : ℝ) * t5 + (1 : ℝ) * t6 + (1 : ℝ) * t7 + (1 : ℝ) * t8 + (1 : ℝ) * t9 + (1 : ℝ) * t10 + (1 : ℝ) * t11 + (1 : ℝ) * t12 + (1 : ℝ) * t13 + (1 : ℝ) * t14 + (1 : ℝ) * t15
  exact absurd key (lt_irrefl 0)

end CSTR.KKGH_1552

import CSTR.Field

namespace CSTR.KKGD_741

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
theorem cell_741_cmpm_1 (z0 z1 z2 K0 K1 K2 : ℝ) (hkp0 : 0 < K0) (hkp1 : 0 < K1) (hkp2 : 0 < K2) (hzp0 : 0 < z0) (hs0 : 0 < -1 * (z0 - 1)) (hN0 : 0 < ((K0*z0 - K0 + K1*z0*z1 - K1 - K2*z1*z2 + K2) : ℝ)) (hU0 : 0 < ((K1*z0*z1 - K1*z0 + K2*z0 - K2*z1*z2) : ℝ)) (hzp1 : 0 < z1) (hs1 : 0 < 1 * (z1 - 1)) (hN1 : 0 < ((K0*z0 - K0 - K2*z1*z2 + K2) : ℝ)) (hU1 : 0 < ((K0*z0 - K0*z1 - K2*z1*z2 + K2*z1) : ℝ)) (hzp2 : 0 < z2) (hs2 : 0 < -1 * (z2 - 1)) (hN2 : 0 < ((-K0*z0 + K0) : ℝ)) (hU2 : 0 < ((-K0*z0 + K0*z2) : ℝ)) (hc1 : 0 < ((-z1*z2 + 1) : ℝ)) (hn0 : 0 ≤ ((z1 - 1) : ℝ)) : False := by
  have t0 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp2) hn0) (le_of_lt hN0)) (le_of_lt hkp0)) (le_of_lt hkp1))
  have t1 := (mul_pos (mul_pos (mul_pos hc1 hU0) hkp0) hkp1)
  have t2 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs0) hU0) hkp0) hkp0)
  have t3 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs0) hU0) hkp0) hkp0)
  have t4 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp0) hn0) (le_of_lt hN2)) (le_of_lt hkp0)) (le_of_lt hkp2))
  have t5 := (mul_pos (mul_pos (mul_pos hc1 hU2) hkp1) hkp2)
  have t6 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp0) hn0) (le_of_lt hU2)) (le_of_lt hkp1)) (le_of_lt hkp1))
  have t7 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp2) hU2) hkp0) hkp2)
  have t8 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs2) hU2) hkp0) hkp2)
  have t9 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs0) hn0) (le_of_lt hU2)) (le_of_lt hkp0)) (le_of_lt hkp1))
  have t10 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs0) hn0) (le_of_lt hU2)) (le_of_lt hkp0)) (le_of_lt hkp2))
  have t11 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs0) hn0) (le_of_lt hU2)) (le_of_lt hkp1)) (le_of_lt hkp1))
  have key : (0:ℝ) < 0 := by linear_combination (1/4 : ℝ) * t0 + (1/4 : ℝ) * t1 + (1/4 : ℝ) * t2 + (1/4 : ℝ) * t3 + (1/4 : ℝ) * t4 + (1/4 : ℝ) * t5 + (1/4 : ℝ) * t6 + (1/4 : ℝ) * t7 + (1/4 : ℝ) * t8 + (1/4 : ℝ) * t9 + (1/4 : ℝ) * t10 + (1/4 : ℝ) * t11
  exact absurd key (lt_irrefl 0)

end CSTR.KKGD_741

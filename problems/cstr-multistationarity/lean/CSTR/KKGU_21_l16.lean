import CSTR.Field

namespace CSTR.KKGU_21

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
theorem cell_21_cmpm_15 (z0 z1 z2 K0 K1 K2 K3 K4 : ℝ) (hkp0 : 0 < K0) (hkp1 : 0 < K1) (hkp2 : 0 < K2) (hkp3 : 0 < K3) (hkp4 : 0 < K4) (hzp0 : 0 < z0) (hs0 : 0 < -1 * (z0 - 1)) (hN0 : 0 < ((2*K0*z0^2 - 2*K0 - 2*K1*z1*z2 + 2*K1 + K2*z0*z1 - K2 - K3*z2^2 + K3 + K4*z0*z1 - K4) : ℝ)) (hU0 : 0 < ((2*K0*z0^2 - 2*K0*z0 + 2*K1*z0 - 2*K1*z1*z2 + K2*z0*z1 - K2*z0 + K3*z0 - K3*z2^2 + K4*z0*z1 - K4*z0) : ℝ)) (hzp1 : 0 < z1) (hs1 : 0 < 1 * (z1 - 1)) (hN1 : 0 < ((K0*z0^2 - K0 - K1*z1*z2 + K1 - K2*z0*z1 + K2 + K3*z2^2 - K3) : ℝ)) (hU1 : 0 < ((K0*z0^2 - K0*z1 - K1*z1*z2 + K1*z1 - K2*z0*z1 + K2*z1 - K3*z1 + K3*z2^2) : ℝ)) (hzp2 : 0 < z2) (hs2 : 0 < -1 * (z2 - 1)) (hN2 : 0 < ((-K0*z0^2 + K0 + K1*z1*z2 - K1 - 2*K2*z0*z1 + 2*K2 + 2*K3*z2^2 - 2*K3) : ℝ)) (hU2 : 0 < ((-K0*z0^2 + K0*z2 + K1*z1*z2 - K1*z2 - 2*K2*z0*z1 + 2*K2*z2 + 2*K3*z2^2 - 2*K3*z2) : ℝ)) (hc15 : 0 < ((z1*z2 - z1) : ℝ)) (hn0 : 0 ≤ ((z1 - 1) : ℝ)) (hn1 : 0 ≤ ((z1 - z2) : ℝ)) (hn2 : 0 ≤ ((z1*z2 - z2) : ℝ)) (hn3 : 0 ≤ ((-z0^2 + z0) : ℝ)) (hn4 : 0 ≤ ((-z0*z1 + z1) : ℝ)) (hn5 : 0 ≤ ((z0*z1 - z2) : ℝ)) (hn6 : 0 ≤ ((z0*z1 - z2^2) : ℝ)) (hn7 : 0 ≤ ((1 - z2) : ℝ)) (hn8 : 0 ≤ ((-z0 + z1) : ℝ)) (hn9 : 0 ≤ ((-z2^2 + z2) : ℝ)) (hn10 : 0 ≤ ((z1*z2 - z2^2) : ℝ)) (hn11 : 0 ≤ ((-z0^2 + z0*z1) : ℝ)) (hn12 : 0 ≤ ((-z0*z1 + 1) : ℝ)) (hn13 : 0 ≤ ((z0 - z2) : ℝ)) (hn14 : 0 ≤ ((z0^2 - z2^2) : ℝ)) : False := by
  have t0 := (mul_pos (mul_pos (mul_pos hzp2 hN0) hkp0) hkp2)
  have t1 := (mul_nonneg (mul_nonneg (mul_nonneg hn5 (le_of_lt hN0)) (le_of_lt hkp0)) (le_of_lt hkp2))
  have t2 := (mul_nonneg (mul_nonneg (mul_nonneg hn12 (le_of_lt hN0)) (le_of_lt hkp0)) (le_of_lt hkp2))
  have t3 := (mul_pos (mul_pos (mul_pos hzp2 hN1) hkp0) hkp2)
  have t4 := (mul_nonneg (mul_nonneg (mul_nonneg hn5 (le_of_lt hN1)) (le_of_lt hkp0)) (le_of_lt hkp2))
  have t5 := (mul_nonneg (mul_nonneg (mul_nonneg hn12 (le_of_lt hN1)) (le_of_lt hkp0)) (le_of_lt hkp2))
  have t6 := (mul_pos (mul_pos (mul_pos hs1 hkp0) hkp1) hkp2)
  have t7 := (mul_pos (mul_pos (mul_pos hc15 hkp0) hkp1) hkp2)
  have t8 := (mul_nonneg (mul_nonneg (mul_nonneg hn11 (le_of_lt hkp0)) (le_of_lt hkp0)) (le_of_lt hkp2))
  have t9 := (mul_nonneg (mul_nonneg (mul_nonneg hn12 (le_of_lt hkp0)) (le_of_lt hkp0)) (le_of_lt hkp2))
  have t10 := (mul_nonneg (mul_nonneg (mul_nonneg hn12 (le_of_lt hkp0)) (le_of_lt hkp2)) (le_of_lt hkp4))
  have key : (0:ℝ) < 0 := by linear_combination (1 : ℝ) * t0 + (1 : ℝ) * t1 + (1 : ℝ) * t2 + (1 : ℝ) * t3 + (1 : ℝ) * t4 + (1 : ℝ) * t5 + (3 : ℝ) * t6 + (3 : ℝ) * t7 + (3 : ℝ) * t8 + (3 : ℝ) * t9 + (1 : ℝ) * t10
  exact absurd key (lt_irrefl 0)

end CSTR.KKGU_21

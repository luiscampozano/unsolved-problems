import CSTR.Field

namespace CSTR.KKGU_21

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
theorem cell_21_cmpm_24 (z0 z1 z2 K0 K1 K2 K3 K4 : ℝ) (hkp0 : 0 < K0) (hkp1 : 0 < K1) (hkp2 : 0 < K2) (hkp3 : 0 < K3) (hkp4 : 0 < K4) (hzp0 : 0 < z0) (hs0 : 0 < -1 * (z0 - 1)) (hN0 : 0 < ((2*K0*z0^2 - 2*K0 - 2*K1*z1*z2 + 2*K1 + K2*z0*z1 - K2 - K3*z2^2 + K3 + K4*z0*z1 - K4) : ℝ)) (hU0 : 0 < ((2*K0*z0^2 - 2*K0*z0 + 2*K1*z0 - 2*K1*z1*z2 + K2*z0*z1 - K2*z0 + K3*z0 - K3*z2^2 + K4*z0*z1 - K4*z0) : ℝ)) (hzp1 : 0 < z1) (hs1 : 0 < 1 * (z1 - 1)) (hN1 : 0 < ((K0*z0^2 - K0 - K1*z1*z2 + K1 - K2*z0*z1 + K2 + K3*z2^2 - K3) : ℝ)) (hU1 : 0 < ((K0*z0^2 - K0*z1 - K1*z1*z2 + K1*z1 - K2*z0*z1 + K2*z1 - K3*z1 + K3*z2^2) : ℝ)) (hzp2 : 0 < z2) (hs2 : 0 < -1 * (z2 - 1)) (hN2 : 0 < ((-K0*z0^2 + K0 + K1*z1*z2 - K1 - 2*K2*z0*z1 + 2*K2 + 2*K3*z2^2 - 2*K3) : ℝ)) (hU2 : 0 < ((-K0*z0^2 + K0*z2 + K1*z1*z2 - K1*z2 - 2*K2*z0*z1 + 2*K2*z2 + 2*K3*z2^2 - 2*K3*z2) : ℝ)) (hc24 : 0 < ((z0^2 - z1) : ℝ)) (hn0 : 0 ≤ ((z1 - 1) : ℝ)) (hn1 : 0 ≤ ((z1 - z2) : ℝ)) (hn2 : 0 ≤ ((z1*z2 - z2) : ℝ)) (hn3 : 0 ≤ ((-z0^2 + z0) : ℝ)) (hn4 : 0 ≤ ((-z0*z1 + z1) : ℝ)) (hn5 : 0 ≤ ((z0*z1 - z2) : ℝ)) (hn6 : 0 ≤ ((z0*z1 - z2^2) : ℝ)) (hn7 : 0 ≤ ((1 - z2) : ℝ)) (hn8 : 0 ≤ ((-z0 + z1) : ℝ)) (hn9 : 0 ≤ ((-z2^2 + z2) : ℝ)) (hn10 : 0 ≤ ((z1*z2 - z2^2) : ℝ)) (hn11 : 0 ≤ ((-z0^2 + z0*z1) : ℝ)) (hn12 : 0 ≤ ((-z0*z1 + 1) : ℝ)) (hn13 : 0 ≤ ((z0 - z2) : ℝ)) (hn14 : 0 ≤ ((z0^2 - z2^2) : ℝ)) (hn15 : 0 ≤ ((-z1*z2 + z1) : ℝ)) (hn16 : 0 ≤ ((1 - z0) : ℝ)) (hn17 : 0 ≤ ((z0 - z2^2) : ℝ)) (hn18 : 0 ≤ ((z1 - z2^2) : ℝ)) (hn19 : 0 ≤ ((z0*z1 - z0) : ℝ)) (hn20 : 0 ≤ ((z0*z1 - z1*z2) : ℝ)) (hn21 : 0 ≤ ((1 - z0^2) : ℝ)) (hn22 : 0 ≤ ((-z1*z2 + 1) : ℝ)) (hn23 : 0 ≤ ((1 - z2^2) : ℝ)) : False := by
  have t0 := (mul_pos (mul_pos (mul_pos hc24 hN2) hkp4) hkp4)
  have t1 := (mul_nonneg (mul_nonneg (mul_nonneg hn11 (le_of_lt hN2)) (le_of_lt hkp4)) (le_of_lt hkp4))
  have t2 := (mul_nonneg (mul_nonneg (mul_nonneg hn12 (le_of_lt hN2)) (le_of_lt hkp4)) (le_of_lt hkp4))
  have t3 := (mul_pos (mul_pos (mul_pos hzp2 hU2) hkp4) hkp4)
  have t4 := (mul_nonneg (mul_nonneg (mul_nonneg hn0 (le_of_lt hU2)) (le_of_lt hkp4)) (le_of_lt hkp4))
  have t5 := (mul_nonneg (mul_nonneg (mul_nonneg hn12 (le_of_lt hU2)) (le_of_lt hkp4)) (le_of_lt hkp4))
  have t6 := (mul_nonneg (mul_nonneg (mul_nonneg hn13 (le_of_lt hU2)) (le_of_lt hkp4)) (le_of_lt hkp4))
  have t7 := (mul_nonneg (mul_nonneg (mul_nonneg hn19 (le_of_lt hU2)) (le_of_lt hkp4)) (le_of_lt hkp4))
  have t8 := (mul_pos (mul_pos (mul_pos hs1 hkp0) hkp4) hkp4)
  have t9 := (mul_pos (mul_pos (mul_pos hc24 hkp0) hkp4) hkp4)
  have t10 := (mul_nonneg (mul_nonneg (mul_nonneg hn22 (le_of_lt hkp0)) (le_of_lt hkp4)) (le_of_lt hkp4))
  have t11 := (mul_pos (mul_pos (mul_pos hs0 hkp1) hkp4) hkp4)
  have t12 := (mul_pos (mul_pos (mul_pos hc24 hkp1) hkp4) hkp4)
  have t13 := (mul_nonneg (mul_nonneg (mul_nonneg hn3 (le_of_lt hkp1)) (le_of_lt hkp4)) (le_of_lt hkp4))
  have t14 := (mul_pos (mul_pos (mul_pos hs1 hkp2) hkp4) hkp4)
  have t15 := (mul_nonneg (mul_nonneg (mul_nonneg hn20 (le_of_lt hkp2)) (le_of_lt hkp4)) (le_of_lt hkp4))
  have t16 := (mul_pos (mul_pos (mul_pos hs0 hkp3) hkp4) hkp4)
  have t17 := (mul_pos (mul_pos (mul_pos hc24 hkp3) hkp4) hkp4)
  have t18 := (mul_nonneg (mul_nonneg (mul_nonneg hn2 (le_of_lt hkp3)) (le_of_lt hkp4)) (le_of_lt hkp4))
  have t19 := (mul_nonneg (mul_nonneg (mul_nonneg hn3 (le_of_lt hkp3)) (le_of_lt hkp4)) (le_of_lt hkp4))
  have t20 := (mul_nonneg (mul_nonneg (mul_nonneg hn9 (le_of_lt hkp3)) (le_of_lt hkp4)) (le_of_lt hkp4))
  have key : (0:ℝ) < 0 := by linear_combination (1/2 : ℝ) * t0 + (1/2 : ℝ) * t1 + (1/2 : ℝ) * t2 + (1/2 : ℝ) * t3 + (1/2 : ℝ) * t4 + (1/2 : ℝ) * t5 + (1/2 : ℝ) * t6 + (1/2 : ℝ) * t7 + (1 : ℝ) * t8 + (1/2 : ℝ) * t9 + (1/2 : ℝ) * t10 + (1/2 : ℝ) * t11 + (1/2 : ℝ) * t12 + (1/2 : ℝ) * t13 + (1 : ℝ) * t14 + (1 : ℝ) * t15 + (1 : ℝ) * t16 + (1 : ℝ) * t17 + (1 : ℝ) * t18 + (1 : ℝ) * t19 + (1 : ℝ) * t20
  exact absurd key (lt_irrefl 0)

end CSTR.KKGU_21

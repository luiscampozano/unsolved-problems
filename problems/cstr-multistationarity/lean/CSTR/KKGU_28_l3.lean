import CSTR.Field

namespace CSTR.KKGU_28

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
theorem cell_28_cmmp_2 (z0 z1 z2 K0 K1 K2 K3 : ℝ) (hkp0 : 0 < K0) (hkp1 : 0 < K1) (hkp2 : 0 < K2) (hkp3 : 0 < K3) (hzp0 : 0 < z0) (hs0 : 0 < -1 * (z0 - 1)) (hN0 : 0 < ((2*K0*z0^2 - 2*K0 - 2*K1*z1*z2 + 2*K1 + K2*z0 - K2 + K3*z0*z2 - K3) : ℝ)) (hU0 : 0 < ((2*K0*z0^2 - 2*K0*z0 + 2*K1*z0 - 2*K1*z1*z2 + K3*z0*z2 - K3*z0) : ℝ)) (hzp1 : 0 < z1) (hs1 : 0 < -1 * (z1 - 1)) (hN1 : 0 < ((-K0*z0^2 + K0 + K1*z1*z2 - K1 - 2*K2*z0 + 2*K2 - K3*z0*z2 + K3) : ℝ)) (hU1 : 0 < ((-K0*z0^2 + K0*z1 + K1*z1*z2 - K1*z1 - 2*K2*z0 + 2*K2*z1 - K3*z0*z2 + K3*z1) : ℝ)) (hzp2 : 0 < z2) (hs2 : 0 < 1 * (z2 - 1)) (hN2 : 0 < ((K0*z0^2 - K0 - K1*z1*z2 + K1) : ℝ)) (hU2 : 0 < ((K0*z0^2 - K0*z2 - K1*z1*z2 + K1*z2) : ℝ)) (hn0 : 0 ≤ ((z2 - 1) : ℝ)) (hn1 : 0 ≤ ((z1*z2 - 1) : ℝ)) : False := by
  have t0 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hN0) hkp0)
  have t1 := (mul_pos (mul_pos (mul_pos hs1 hs1) hN0) hkp0)
  have t2 := (mul_pos (mul_pos hzp0 hN1) hkp0)
  have t3 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hN1) hkp0)
  have t4 := (mul_pos (mul_pos (mul_pos hs1 hs1) hN1) hkp0)
  have t5 := (mul_pos hN2 hkp2)
  have t6 := (mul_pos (mul_pos hzp0 hN2) hkp0)
  have t7 := (mul_pos (mul_pos hzp1 hN2) hkp0)
  have t8 := (mul_pos (mul_pos hzp2 hN2) hkp3)
  have t9 := (mul_pos (mul_pos (mul_pos hzp1 hs2) hN2) hkp3)
  have t10 := (mul_pos (mul_pos (mul_pos hs1 hs2) hN2) hkp3)
  have t11 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hkp0) hkp0)
  have t12 := (mul_pos (mul_pos (mul_pos hzp0 hs1) hkp0) hkp3)
  have t13 := (mul_pos (mul_pos (mul_pos hs0 hs0) hkp0) hkp0)
  have t14 := (mul_pos (mul_pos (mul_pos hs0 hs0) hkp0) hkp3)
  have t15 := (mul_pos (mul_pos (mul_pos hs0 hzp1) hkp0) hkp2)
  have t16 := (mul_pos (mul_pos (mul_pos hs0 hs1) hkp0) hkp3)
  have t17 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp1) hn1) (le_of_lt hkp0)) (le_of_lt hkp1))
  have t18 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp1) hn1) (le_of_lt hkp0)) (le_of_lt hkp3))
  have t19 := (mul_pos (mul_pos (mul_pos hs1 hs2) hkp0) hkp3)
  have t20 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs1) hn1) (le_of_lt hkp0)) (le_of_lt hkp1))
  have t21 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs1) hn1) (le_of_lt hkp0)) (le_of_lt hkp3))
  have t22 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp0) hn1) (le_of_lt hkp1)) (le_of_lt hkp2))
  have t23 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs0) hn1) (le_of_lt hkp1)) (le_of_lt hkp2))
  have t24 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp1) hn1) (le_of_lt hkp1)) (le_of_lt hkp3))
  have t25 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs1) hn1) (le_of_lt hkp1)) (le_of_lt hkp3))
  have t26 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs2) hn1) (le_of_lt hkp1)) (le_of_lt hkp3))
  have key : (0:ℝ) < 0 := by linear_combination (1/4 : ℝ) * t0 + (1/4 : ℝ) * t1 + (1/8 : ℝ) * t2 + (1/4 : ℝ) * t3 + (1/4 : ℝ) * t4 + (1/4 : ℝ) * t5 + (1/8 : ℝ) * t6 + (1/4 : ℝ) * t7 + (1/16 : ℝ) * t8 + (1/16 : ℝ) * t9 + (1/16 : ℝ) * t10 + (1/2 : ℝ) * t11 + (1/8 : ℝ) * t12 + (1/4 : ℝ) * t13 + (1/16 : ℝ) * t14 + (1/4 : ℝ) * t15 + (1/8 : ℝ) * t16 + (1/4 : ℝ) * t17 + (1/8 : ℝ) * t18 + (1/8 : ℝ) * t19 + (1/4 : ℝ) * t20 + (1/8 : ℝ) * t21 + (1/4 : ℝ) * t22 + (1/4 : ℝ) * t23 + (1/16 : ℝ) * t24 + (1/16 : ℝ) * t25 + (1/8 : ℝ) * t26
  exact absurd key (lt_irrefl 0)

end CSTR.KKGU_28

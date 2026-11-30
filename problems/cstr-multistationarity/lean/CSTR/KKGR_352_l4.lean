import CSTR.Field

namespace CSTR.KKGR_352

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
theorem cell_352_cmmpmp_3 (z0 z1 z2 z3 z4 K0 K1 K2 K3 : ℝ) (hkp0 : 0 < K0) (hkp1 : 0 < K1) (hkp2 : 0 < K2) (hkp3 : 0 < K3) (hzp0 : 0 < z0) (hs0 : 0 < -1 * (z0 - 1)) (hN0 : 0 < ((K2*z0*z3 - K2 - K3*z1*z4 + K3) : ℝ)) (hU0 : 0 < ((K2*z0*z3 - K2*z0 + K3*z0 - K3*z1*z4) : ℝ)) (hzp1 : 0 < z1) (hs1 : 0 < -1 * (z1 - 1)) (hN1 : 0 < ((K0*z0*z1 - K0 - K1*z0*z2 + K1 - K2*z0*z3 + K2 + K3*z1*z4 - K3) : ℝ)) (hU1 : 0 < ((K0*z0*z1 - K0*z1 - K1*z0*z2 + K1*z1 - K2*z0*z3 + K2*z1 + K3*z1*z4 - K3*z1) : ℝ)) (hzp2 : 0 < z2) (hs2 : 0 < 1 * (z2 - 1)) (hN2 : 0 < ((K0*z0*z1 - K0 - K1*z0*z2 + K1) : ℝ)) (hU2 : 0 < ((K0*z0*z1 - K0*z2 - K1*z0*z2 + K1*z2) : ℝ)) (hzp3 : 0 < z3) (hs3 : 0 < -1 * (z3 - 1)) (hN3 : 0 < ((K2*z0*z3 - K2 - K3*z1*z4 + K3) : ℝ)) (hU3 : 0 < ((K2*z0*z3 - K2*z3 - K3*z1*z4 + K3*z3) : ℝ)) (hzp4 : 0 < z4) (hs4 : 0 < 1 * (z4 - 1)) (hN4 : 0 < ((K2*z0*z3 - K2 - K3*z1*z4 + K3) : ℝ)) (hU4 : 0 < ((K2*z0*z3 - K2*z4 - K3*z1*z4 + K3*z4) : ℝ)) (hn0 : 0 ≤ ((z4 - 1) : ℝ)) (hn1 : 0 ≤ ((z2 - 1) : ℝ)) (hn2 : 0 ≤ ((z0*z3 - 1) : ℝ)) : False := by
  have t0 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp3) hn2) (le_of_lt hN1)) (le_of_lt hkp0)) (le_of_lt hkp2))
  have t1 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs3) hn2) (le_of_lt hN1)) (le_of_lt hkp0)) (le_of_lt hkp2))
  have t2 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp3) hN2) hkp0) hkp2)
  have t3 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp3) hn2) (le_of_lt hU3)) (le_of_lt hkp0)) (le_of_lt hkp2))
  have t4 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs3) hn2) (le_of_lt hU3)) (le_of_lt hkp0)) (le_of_lt hkp2))
  have t5 := (mul_pos (mul_pos (mul_pos hs0 hkp0) hkp1) hkp2)
  have t6 := (mul_pos (mul_pos (mul_pos hs0 hkp0) hkp2) hkp2)
  have t7 := (mul_pos (mul_pos (mul_pos hs3 hkp0) hkp1) hkp2)
  have t8 := (mul_nonneg (mul_nonneg (mul_nonneg hn2 (le_of_lt hkp0)) (le_of_lt hkp0)) (le_of_lt hkp2))
  have t9 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs3) hkp0) hkp0) hkp2)
  have t10 := (mul_pos (mul_pos (mul_pos (mul_pos hzp0 hs3) hkp0) hkp2) hkp2)
  have t11 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs1) hkp0) hkp0) hkp2)
  have t12 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hs2) hkp0) hkp1) hkp2)
  have t13 := (mul_pos (mul_pos (mul_pos (mul_pos hs0 hzp3) hkp0) hkp0) hkp2)
  have t14 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs1) hn2) (le_of_lt hkp0)) (le_of_lt hkp0)) (le_of_lt hkp2))
  have t15 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp2) hn2) (le_of_lt hkp0)) (le_of_lt hkp1)) (le_of_lt hkp2))
  have t16 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp3) hn2) (le_of_lt hkp0)) (le_of_lt hkp2)) (le_of_lt hkp2))
  have t17 := (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs3) hn2) (le_of_lt hkp0)) (le_of_lt hkp2)) (le_of_lt hkp3))
  have key : (0:ℝ) < 0 := by linear_combination (1 : ℝ) * t0 + (1 : ℝ) * t1 + (1 : ℝ) * t2 + (1 : ℝ) * t3 + (1 : ℝ) * t4 + (1 : ℝ) * t5 + (1 : ℝ) * t6 + (1 : ℝ) * t7 + (1 : ℝ) * t8 + (1 : ℝ) * t9 + (1 : ℝ) * t10 + (1 : ℝ) * t11 + (1 : ℝ) * t12 + (1 : ℝ) * t13 + (1 : ℝ) * t14 + (1 : ℝ) * t15 + (1 : ℝ) * t16 + (1 : ℝ) * t17
  exact absurd key (lt_irrefl 0)

end CSTR.KKGR_352

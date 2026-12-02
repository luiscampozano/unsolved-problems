import CSTR.Field

namespace CSTR.KKGQ_342

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
theorem cell_342_cmmppm_4 (z0 z1 z2 z3 z4 K0 K1 K2 K3 : ℝ) (hkp0 : 0 < K0) (hkp1 : 0 < K1) (hkp2 : 0 < K2) (hkp3 : 0 < K3) (hzp0 : 0 < z0) (hs0 : 0 < -1 * (z0 - 1)) (hN0 : 0 < ((2*K0*z0^2 - 2*K0 - 2*K1*z1*z2 + 2*K1 + K2*z0*z3 - K2 - K3*z1*z4 + K3) : ℝ)) (hU0 : 0 < ((2*K0*z0^2 - 2*K0*z0 + 2*K1*z0 - 2*K1*z1*z2 + K2*z0*z3 - K2*z0 + K3*z0 - K3*z1*z4) : ℝ)) (hzp1 : 0 < z1) (hs1 : 0 < -1 * (z1 - 1)) (hN1 : 0 < ((-K0*z0^2 + K0 + K1*z1*z2 - K1 - K2*z0*z3 + K2 + K3*z1*z4 - K3) : ℝ)) (hU1 : 0 < ((-K0*z0^2 + K0*z1 + K1*z1*z2 - K1*z1 - K2*z0*z3 + K2*z1 + K3*z1*z4 - K3*z1) : ℝ)) (hzp2 : 0 < z2) (hs2 : 0 < 1 * (z2 - 1)) (hN2 : 0 < ((K0*z0^2 - K0 - K1*z1*z2 + K1) : ℝ)) (hU2 : 0 < ((K0*z0^2 - K0*z2 - K1*z1*z2 + K1*z2) : ℝ)) (hzp3 : 0 < z3) (hs3 : 0 < 1 * (z3 - 1)) (hN3 : 0 < ((-K2*z0*z3 + K2 + K3*z1*z4 - K3) : ℝ)) (hU3 : 0 < ((-K2*z0*z3 + K2*z3 + K3*z1*z4 - K3*z3) : ℝ)) (hzp4 : 0 < z4) (hs4 : 0 < -1 * (z4 - 1)) (hN4 : 0 < ((-K2*z0*z3 + K2 + K3*z1*z4 - K3) : ℝ)) (hU4 : 0 < ((-K2*z0*z3 + K2*z4 + K3*z1*z4 - K3*z4) : ℝ)) (hc4 : 0 < ((-z1*z2 + z1) : ℝ)) (hn0 : 0 ≤ ((z3 - 1) : ℝ)) (hn1 : 0 ≤ ((z2 - 1) : ℝ)) (hn2 : 0 ≤ ((z3 - z4) : ℝ)) (hn3 : 0 ≤ ((z2 - z4) : ℝ)) : False := by
  have t0 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp1) hn1) (le_of_lt hN0)) (le_of_lt hkp2))
  have t1 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp1) hn1) (le_of_lt hU1)) (le_of_lt hkp2))
  have t2 := (mul_pos (mul_pos (mul_pos hzp0 hc4) hN3) hkp2)
  have t3 := (mul_pos (mul_pos (mul_pos hs0 hc4) hN3) hkp2)
  have t4 := (mul_pos (mul_pos (mul_pos hzp1 hs2) hkp0) hkp2)
  have t5 := (mul_pos (mul_pos (mul_pos hzp1 hc4) hkp0) hkp2)
  have t6 := (mul_pos (mul_pos (mul_pos hs1 hc4) hkp1) hkp2)
  have t7 := (mul_pos (mul_pos (mul_pos hzp1 hs2) hkp2) hkp2)
  have t8 := (mul_pos (mul_pos (mul_pos hzp1 hc4) hkp2) hkp2)
  have t9 := (mul_pos (mul_pos (mul_pos hs1 hc4) hkp2) hkp3)
  have key : (0:ℝ) < 0 := by linear_combination (1/2 : ℝ) * t0 + (1 : ℝ) * t1 + (1/2 : ℝ) * t2 + (1/2 : ℝ) * t3 + (1 : ℝ) * t4 + (1 : ℝ) * t5 + (1 : ℝ) * t6 + (1 : ℝ) * t7 + (1 : ℝ) * t8 + (1 : ℝ) * t9
  exact absurd key (lt_irrefl 0)

end CSTR.KKGQ_342

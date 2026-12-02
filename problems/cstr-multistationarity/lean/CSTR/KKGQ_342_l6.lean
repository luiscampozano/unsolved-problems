import CSTR.Field

namespace CSTR.KKGQ_342

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
theorem cell_342_cmmppm_5 (z0 z1 z2 z3 z4 K0 K1 K2 K3 : ℝ) (hkp0 : 0 < K0) (hkp1 : 0 < K1) (hkp2 : 0 < K2) (hkp3 : 0 < K3) (hzp0 : 0 < z0) (hs0 : 0 < -1 * (z0 - 1)) (hN0 : 0 < ((2*K0*z0^2 - 2*K0 - 2*K1*z1*z2 + 2*K1 + K2*z0*z3 - K2 - K3*z1*z4 + K3) : ℝ)) (hU0 : 0 < ((2*K0*z0^2 - 2*K0*z0 + 2*K1*z0 - 2*K1*z1*z2 + K2*z0*z3 - K2*z0 + K3*z0 - K3*z1*z4) : ℝ)) (hzp1 : 0 < z1) (hs1 : 0 < -1 * (z1 - 1)) (hN1 : 0 < ((-K0*z0^2 + K0 + K1*z1*z2 - K1 - K2*z0*z3 + K2 + K3*z1*z4 - K3) : ℝ)) (hU1 : 0 < ((-K0*z0^2 + K0*z1 + K1*z1*z2 - K1*z1 - K2*z0*z3 + K2*z1 + K3*z1*z4 - K3*z1) : ℝ)) (hzp2 : 0 < z2) (hs2 : 0 < 1 * (z2 - 1)) (hN2 : 0 < ((K0*z0^2 - K0 - K1*z1*z2 + K1) : ℝ)) (hU2 : 0 < ((K0*z0^2 - K0*z2 - K1*z1*z2 + K1*z2) : ℝ)) (hzp3 : 0 < z3) (hs3 : 0 < 1 * (z3 - 1)) (hN3 : 0 < ((-K2*z0*z3 + K2 + K3*z1*z4 - K3) : ℝ)) (hU3 : 0 < ((-K2*z0*z3 + K2*z3 + K3*z1*z4 - K3*z3) : ℝ)) (hzp4 : 0 < z4) (hs4 : 0 < -1 * (z4 - 1)) (hN4 : 0 < ((-K2*z0*z3 + K2 + K3*z1*z4 - K3) : ℝ)) (hU4 : 0 < ((-K2*z0*z3 + K2*z4 + K3*z1*z4 - K3*z4) : ℝ)) (hc5 : 0 < ((-z0 + z1) : ℝ)) (hn0 : 0 ≤ ((z3 - 1) : ℝ)) (hn1 : 0 ≤ ((z2 - 1) : ℝ)) (hn2 : 0 ≤ ((z3 - z4) : ℝ)) (hn3 : 0 ≤ ((z2 - z4) : ℝ)) (hn4 : 0 ≤ ((z1*z2 - z1) : ℝ)) : False := by
  have t0 := (mul_pos (mul_pos hzp4 hc5) hN0)
  have t1 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp0) (le_of_lt hzp0)) hn4) (le_of_lt hN0))
  have t2 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp0) (le_of_lt hs1)) hn4) (le_of_lt hN0))
  have t3 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp0) (le_of_lt hc5)) hn3) (le_of_lt hN0))
  have t4 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp0) (le_of_lt hc5)) hn4) (le_of_lt hN0))
  have t5 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs1) (le_of_lt hc5)) hn3) (le_of_lt hN0))
  have t6 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hc5) (le_of_lt hc5)) hn3) (le_of_lt hN0))
  have t7 := (mul_pos hs1 hU0)
  have t8 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp0) (le_of_lt hs1)) hn1) (le_of_lt hU0))
  have t9 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp0) (le_of_lt hs1)) hn4) (le_of_lt hU0))
  have t10 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs1) (le_of_lt hs1)) hn1) (le_of_lt hU0))
  have t11 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs1) (le_of_lt hs1)) hn4) (le_of_lt hU0))
  have t12 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs1) (le_of_lt hc5)) hn4) (le_of_lt hU0))
  have t13 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp0) (le_of_lt hzp0)) hn1) (le_of_lt hN1))
  have t14 := (mul_pos (mul_pos hs0 hzp4) hU1)
  have t15 := (mul_nonneg (mul_nonneg (le_of_lt hc5) hn3) (le_of_lt hU1))
  have t16 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp0) (le_of_lt hs0)) hn1) (le_of_lt hU1))
  have t17 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp0) (le_of_lt hs1)) hn3) (le_of_lt hU1))
  have t18 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs1) (le_of_lt hs1)) hn3) (le_of_lt hU1))
  have t19 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs1) (le_of_lt hc5)) hn3) (le_of_lt hU1))
  have t20 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hs1) hkp0)
  have t21 := (mul_pos (mul_pos (mul_pos hzp0 hs0) hc5) hkp0)
  have t22 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp0) (le_of_lt hs1)) hn4) (le_of_lt hkp0))
  have t23 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp0) (le_of_lt hc5)) hn4) (le_of_lt hkp0))
  have t24 := (mul_pos (mul_pos (mul_pos hzp1 hs1) hc5) hkp0)
  have t25 := (mul_pos (mul_pos (mul_pos hs1 hs1) hc5) hkp0)
  have t26 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs1) (le_of_lt hs1)) hn4) (le_of_lt hkp0))
  have t27 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs1) (le_of_lt hc5)) hn4) (le_of_lt hkp0))
  have t28 := (mul_pos (mul_pos (mul_pos hzp4 hc5) hc5) hkp0)
  have t29 := (mul_pos (mul_pos (mul_pos hs4 hc5) hc5) hkp0)
  have t30 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hc5) (le_of_lt hc5)) hn4) (le_of_lt hkp0))
  have t31 := (mul_pos (mul_pos (mul_pos hzp0 hs2) hc5) hkp1)
  have t32 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hzp0) hn4) hn4) (le_of_lt hkp1))
  have t33 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs1) (le_of_lt hs1)) hn4) (le_of_lt hkp1))
  have t34 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs1) (le_of_lt hs2)) hn4) (le_of_lt hkp1))
  have t35 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs1) (le_of_lt hc5)) hn4) (le_of_lt hkp1))
  have t36 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hs1) hn4) hn4) (le_of_lt hkp1))
  have t37 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hc5) (le_of_lt hc5)) hn4) (le_of_lt hkp1))
  have t38 := (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hc5) hn4) hn4) (le_of_lt hkp1))
  have key : (0:ℝ) < 0 := by linear_combination (1/2 : ℝ) * t0 + (1/2 : ℝ) * t1 + (1/2 : ℝ) * t2 + (1/2 : ℝ) * t3 + (1/2 : ℝ) * t4 + (1/2 : ℝ) * t5 + (1/2 : ℝ) * t6 + (1/2 : ℝ) * t7 + (1/2 : ℝ) * t8 + (1/2 : ℝ) * t9 + (1/2 : ℝ) * t10 + (1/2 : ℝ) * t11 + (1/2 : ℝ) * t12 + (1/2 : ℝ) * t13 + (1/2 : ℝ) * t14 + (1/2 : ℝ) * t15 + (1/2 : ℝ) * t16 + (1/2 : ℝ) * t17 + (1/2 : ℝ) * t18 + (1/2 : ℝ) * t19 + (1/2 : ℝ) * t20 + (1/2 : ℝ) * t21 + (1 : ℝ) * t22 + (1 : ℝ) * t23 + (1/2 : ℝ) * t24 + (1/2 : ℝ) * t25 + (1/2 : ℝ) * t26 + (1 : ℝ) * t27 + (1/2 : ℝ) * t28 + (1/2 : ℝ) * t29 + (1/2 : ℝ) * t30 + (1/2 : ℝ) * t31 + (1/2 : ℝ) * t32 + (1/2 : ℝ) * t33 + (1/2 : ℝ) * t34 + (1 : ℝ) * t35 + (1/2 : ℝ) * t36 + (1/2 : ℝ) * t37 + (1/2 : ℝ) * t38
  exact absurd key (lt_irrefl 0)

end CSTR.KKGQ_342

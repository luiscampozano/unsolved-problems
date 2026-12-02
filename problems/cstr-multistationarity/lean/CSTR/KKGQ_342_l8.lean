import CSTR.Field
import CSTR.KKGQ_342_l1
import CSTR.KKGQ_342_l2
import CSTR.KKGQ_342_l3
import CSTR.KKGQ_342_l4
import CSTR.KKGQ_342_l5
import CSTR.KKGQ_342_l6
import CSTR.KKGQ_342_l7

namespace CSTR.KKGQ_342

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
theorem chain_342_cmmppm (z0 z1 z2 z3 z4 K0 K1 K2 K3 : ℝ) (hkp0 : 0 < K0) (hkp1 : 0 < K1) (hkp2 : 0 < K2) (hkp3 : 0 < K3) (hzp0 : 0 < z0) (hs0 : 0 < -1 * (z0 - 1)) (hN0 : 0 < ((2*K0*z0^2 - 2*K0 - 2*K1*z1*z2 + 2*K1 + K2*z0*z3 - K2 - K3*z1*z4 + K3) : ℝ)) (hU0 : 0 < ((2*K0*z0^2 - 2*K0*z0 + 2*K1*z0 - 2*K1*z1*z2 + K2*z0*z3 - K2*z0 + K3*z0 - K3*z1*z4) : ℝ)) (hzp1 : 0 < z1) (hs1 : 0 < -1 * (z1 - 1)) (hN1 : 0 < ((-K0*z0^2 + K0 + K1*z1*z2 - K1 - K2*z0*z3 + K2 + K3*z1*z4 - K3) : ℝ)) (hU1 : 0 < ((-K0*z0^2 + K0*z1 + K1*z1*z2 - K1*z1 - K2*z0*z3 + K2*z1 + K3*z1*z4 - K3*z1) : ℝ)) (hzp2 : 0 < z2) (hs2 : 0 < 1 * (z2 - 1)) (hN2 : 0 < ((K0*z0^2 - K0 - K1*z1*z2 + K1) : ℝ)) (hU2 : 0 < ((K0*z0^2 - K0*z2 - K1*z1*z2 + K1*z2) : ℝ)) (hzp3 : 0 < z3) (hs3 : 0 < 1 * (z3 - 1)) (hN3 : 0 < ((-K2*z0*z3 + K2 + K3*z1*z4 - K3) : ℝ)) (hU3 : 0 < ((-K2*z0*z3 + K2*z3 + K3*z1*z4 - K3*z3) : ℝ)) (hzp4 : 0 < z4) (hs4 : 0 < -1 * (z4 - 1)) (hN4 : 0 < ((-K2*z0*z3 + K2 + K3*z1*z4 - K3) : ℝ)) (hU4 : 0 < ((-K2*z0*z3 + K2*z4 + K3*z1*z4 - K3*z4) : ℝ)) : False := by
  rcases lt_or_ge 0 ((1 - z3) : ℝ) with hc0 | hc0
  · exact cell_342_cmmppm_0 z0 z1 z2 z3 z4 K0 K1 K2 K3 hkp0 hkp1 hkp2 hkp3 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hzp3 hs3 hN3 hU3 hzp4 hs4 hN4 hU4 hc0
  · have hn0 : 0 ≤ ((z3 - 1) : ℝ) := by linarith
    rcases lt_or_ge 0 ((1 - z2) : ℝ) with hc1 | hc1
    · exact cell_342_cmmppm_1 z0 z1 z2 z3 z4 K0 K1 K2 K3 hkp0 hkp1 hkp2 hkp3 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hzp3 hs3 hN3 hU3 hzp4 hs4 hN4 hU4 hc1 hn0
    · have hn1 : 0 ≤ ((z2 - 1) : ℝ) := by linarith
      rcases lt_or_ge 0 ((-z3 + z4) : ℝ) with hc2 | hc2
      · exact cell_342_cmmppm_2 z0 z1 z2 z3 z4 K0 K1 K2 K3 hkp0 hkp1 hkp2 hkp3 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hzp3 hs3 hN3 hU3 hzp4 hs4 hN4 hU4 hc2 hn0 hn1
      · have hn2 : 0 ≤ ((z3 - z4) : ℝ) := by linarith
        rcases lt_or_ge 0 ((-z2 + z4) : ℝ) with hc3 | hc3
        · exact cell_342_cmmppm_3 z0 z1 z2 z3 z4 K0 K1 K2 K3 hkp0 hkp1 hkp2 hkp3 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hzp3 hs3 hN3 hU3 hzp4 hs4 hN4 hU4 hc3 hn0 hn1 hn2
        · have hn3 : 0 ≤ ((z2 - z4) : ℝ) := by linarith
          rcases lt_or_ge 0 ((-z1*z2 + z1) : ℝ) with hc4 | hc4
          · exact cell_342_cmmppm_4 z0 z1 z2 z3 z4 K0 K1 K2 K3 hkp0 hkp1 hkp2 hkp3 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hzp3 hs3 hN3 hU3 hzp4 hs4 hN4 hU4 hc4 hn0 hn1 hn2 hn3
          · have hn4 : 0 ≤ ((z1*z2 - z1) : ℝ) := by linarith
            rcases lt_or_ge 0 ((-z0 + z1) : ℝ) with hc5 | hc5
            · exact cell_342_cmmppm_5 z0 z1 z2 z3 z4 K0 K1 K2 K3 hkp0 hkp1 hkp2 hkp3 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hzp3 hs3 hN3 hU3 hzp4 hs4 hN4 hU4 hc5 hn0 hn1 hn2 hn3 hn4
            · have hn5 : 0 ≤ ((z0 - z1) : ℝ) := by linarith
              exact cell_342_cmmppm_6 z0 z1 z2 z3 z4 K0 K1 K2 K3 hkp0 hkp1 hkp2 hkp3 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hzp3 hs3 hN3 hU3 hzp4 hs4 hN4 hU4 hn0 hn1 hn2 hn3 hn4 hn5

end CSTR.KKGQ_342

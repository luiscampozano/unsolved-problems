import CSTR.Field
import CSTR.KKGD_729_l1
import CSTR.KKGD_729_l2
import CSTR.KKGD_729_l3

namespace CSTR.KKGD_729

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
theorem chain_729_cmpm (z0 z1 z2 K0 K1 K2 : ℝ) (hkp0 : 0 < K0) (hkp1 : 0 < K1) (hkp2 : 0 < K2) (hzp0 : 0 < z0) (hs0 : 0 < -1 * (z0 - 1)) (hN0 : 0 < ((K0*z0 - K0 + K1*z0*z1 - K1 - K2*z1*z2 + K2) : ℝ)) (hU0 : 0 < ((K1*z0*z1 - K1*z0 + K2*z0 - K2*z1*z2) : ℝ)) (hzp1 : 0 < z1) (hs1 : 0 < 1 * (z1 - 1)) (hN1 : 0 < ((K0*z0 - K0 - K1*z0*z1 + K1 - K2*z1*z2 + K2) : ℝ)) (hU1 : 0 < ((K0*z0 - K0*z1 - K1*z0*z1 + K1*z1 - K2*z1*z2 + K2*z1) : ℝ)) (hzp2 : 0 < z2) (hs2 : 0 < -1 * (z2 - 1)) (hN2 : 0 < ((-K0*z0 + K0) : ℝ)) (hU2 : 0 < ((-K0*z0 + K0*z2) : ℝ)) : False := by
  rcases lt_or_ge 0 ((1 - z1) : ℝ) with hc0 | hc0
  · exact cell_729_cmpm_0 z0 z1 z2 K0 K1 K2 hkp0 hkp1 hkp2 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hc0
  · have hn0 : 0 ≤ ((z1 - 1) : ℝ) := by linarith
    rcases lt_or_ge 0 ((-z1*z2 + 1) : ℝ) with hc1 | hc1
    · exact cell_729_cmpm_1 z0 z1 z2 K0 K1 K2 hkp0 hkp1 hkp2 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hc1 hn0
    · have hn1 : 0 ≤ ((z1*z2 - 1) : ℝ) := by linarith
      exact cell_729_cmpm_2 z0 z1 z2 K0 K1 K2 hkp0 hkp1 hkp2 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hn0 hn1

end CSTR.KKGD_729

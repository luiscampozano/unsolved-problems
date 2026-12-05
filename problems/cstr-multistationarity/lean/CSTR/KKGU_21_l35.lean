import CSTR.Field
import CSTR.KKGU_21_l1
import CSTR.KKGU_21_l10
import CSTR.KKGU_21_l11
import CSTR.KKGU_21_l12
import CSTR.KKGU_21_l13
import CSTR.KKGU_21_l14
import CSTR.KKGU_21_l15
import CSTR.KKGU_21_l16
import CSTR.KKGU_21_l17
import CSTR.KKGU_21_l18
import CSTR.KKGU_21_l19
import CSTR.KKGU_21_l2
import CSTR.KKGU_21_l20
import CSTR.KKGU_21_l21
import CSTR.KKGU_21_l22
import CSTR.KKGU_21_l23
import CSTR.KKGU_21_l24
import CSTR.KKGU_21_l25
import CSTR.KKGU_21_l26
import CSTR.KKGU_21_l27
import CSTR.KKGU_21_l28
import CSTR.KKGU_21_l29
import CSTR.KKGU_21_l3
import CSTR.KKGU_21_l30
import CSTR.KKGU_21_l31
import CSTR.KKGU_21_l32
import CSTR.KKGU_21_l33
import CSTR.KKGU_21_l34
import CSTR.KKGU_21_l4
import CSTR.KKGU_21_l5
import CSTR.KKGU_21_l6
import CSTR.KKGU_21_l7
import CSTR.KKGU_21_l8
import CSTR.KKGU_21_l9

namespace CSTR.KKGU_21

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
theorem chain_21_cmpm (z0 z1 z2 K0 K1 K2 K3 K4 : ℝ) (hkp0 : 0 < K0) (hkp1 : 0 < K1) (hkp2 : 0 < K2) (hkp3 : 0 < K3) (hkp4 : 0 < K4) (hzp0 : 0 < z0) (hs0 : 0 < -1 * (z0 - 1)) (hN0 : 0 < ((2*K0*z0^2 - 2*K0 - 2*K1*z1*z2 + 2*K1 + K2*z0*z1 - K2 - K3*z2^2 + K3 + K4*z0*z1 - K4) : ℝ)) (hU0 : 0 < ((2*K0*z0^2 - 2*K0*z0 + 2*K1*z0 - 2*K1*z1*z2 + K2*z0*z1 - K2*z0 + K3*z0 - K3*z2^2 + K4*z0*z1 - K4*z0) : ℝ)) (hzp1 : 0 < z1) (hs1 : 0 < 1 * (z1 - 1)) (hN1 : 0 < ((K0*z0^2 - K0 - K1*z1*z2 + K1 - K2*z0*z1 + K2 + K3*z2^2 - K3) : ℝ)) (hU1 : 0 < ((K0*z0^2 - K0*z1 - K1*z1*z2 + K1*z1 - K2*z0*z1 + K2*z1 - K3*z1 + K3*z2^2) : ℝ)) (hzp2 : 0 < z2) (hs2 : 0 < -1 * (z2 - 1)) (hN2 : 0 < ((-K0*z0^2 + K0 + K1*z1*z2 - K1 - 2*K2*z0*z1 + 2*K2 + 2*K3*z2^2 - 2*K3) : ℝ)) (hU2 : 0 < ((-K0*z0^2 + K0*z2 + K1*z1*z2 - K1*z2 - 2*K2*z0*z1 + 2*K2*z2 + 2*K3*z2^2 - 2*K3*z2) : ℝ)) : False := by
  rcases lt_or_ge 0 ((1 - z1) : ℝ) with hc0 | hc0
  · exact cell_21_cmpm_0 z0 z1 z2 K0 K1 K2 K3 K4 hkp0 hkp1 hkp2 hkp3 hkp4 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hc0
  · have hn0 : 0 ≤ ((z1 - 1) : ℝ) := by linarith
    rcases lt_or_ge 0 ((-z1 + z2) : ℝ) with hc1 | hc1
    · exact cell_21_cmpm_1 z0 z1 z2 K0 K1 K2 K3 K4 hkp0 hkp1 hkp2 hkp3 hkp4 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hc1 hn0
    · have hn1 : 0 ≤ ((z1 - z2) : ℝ) := by linarith
      rcases lt_or_ge 0 ((-z1*z2 + z2) : ℝ) with hc2 | hc2
      · exact cell_21_cmpm_2 z0 z1 z2 K0 K1 K2 K3 K4 hkp0 hkp1 hkp2 hkp3 hkp4 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hc2 hn0 hn1
      · have hn2 : 0 ≤ ((z1*z2 - z2) : ℝ) := by linarith
        rcases lt_or_ge 0 ((z0^2 - z0) : ℝ) with hc3 | hc3
        · exact cell_21_cmpm_3 z0 z1 z2 K0 K1 K2 K3 K4 hkp0 hkp1 hkp2 hkp3 hkp4 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hc3 hn0 hn1 hn2
        · have hn3 : 0 ≤ ((-z0^2 + z0) : ℝ) := by linarith
          rcases lt_or_ge 0 ((z0*z1 - z1) : ℝ) with hc4 | hc4
          · exact cell_21_cmpm_4 z0 z1 z2 K0 K1 K2 K3 K4 hkp0 hkp1 hkp2 hkp3 hkp4 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hc4 hn0 hn1 hn2 hn3
          · have hn4 : 0 ≤ ((-z0*z1 + z1) : ℝ) := by linarith
            rcases lt_or_ge 0 ((-z0*z1 + z2) : ℝ) with hc5 | hc5
            · exact cell_21_cmpm_5 z0 z1 z2 K0 K1 K2 K3 K4 hkp0 hkp1 hkp2 hkp3 hkp4 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hc5 hn0 hn1 hn2 hn3 hn4
            · have hn5 : 0 ≤ ((z0*z1 - z2) : ℝ) := by linarith
              rcases lt_or_ge 0 ((-z0*z1 + z2^2) : ℝ) with hc6 | hc6
              · exact cell_21_cmpm_6 z0 z1 z2 K0 K1 K2 K3 K4 hkp0 hkp1 hkp2 hkp3 hkp4 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hc6 hn0 hn1 hn2 hn3 hn4 hn5
              · have hn6 : 0 ≤ ((z0*z1 - z2^2) : ℝ) := by linarith
                rcases lt_or_ge 0 ((z2 - 1) : ℝ) with hc7 | hc7
                · exact cell_21_cmpm_7 z0 z1 z2 K0 K1 K2 K3 K4 hkp0 hkp1 hkp2 hkp3 hkp4 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hc7 hn0 hn1 hn2 hn3 hn4 hn5 hn6
                · have hn7 : 0 ≤ ((1 - z2) : ℝ) := by linarith
                  rcases lt_or_ge 0 ((z0 - z1) : ℝ) with hc8 | hc8
                  · exact cell_21_cmpm_8 z0 z1 z2 K0 K1 K2 K3 K4 hkp0 hkp1 hkp2 hkp3 hkp4 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hc8 hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7
                  · have hn8 : 0 ≤ ((-z0 + z1) : ℝ) := by linarith
                    rcases lt_or_ge 0 ((z2^2 - z2) : ℝ) with hc9 | hc9
                    · exact cell_21_cmpm_9 z0 z1 z2 K0 K1 K2 K3 K4 hkp0 hkp1 hkp2 hkp3 hkp4 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hc9 hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8
                    · have hn9 : 0 ≤ ((-z2^2 + z2) : ℝ) := by linarith
                      rcases lt_or_ge 0 ((-z1*z2 + z2^2) : ℝ) with hc10 | hc10
                      · exact cell_21_cmpm_10 z0 z1 z2 K0 K1 K2 K3 K4 hkp0 hkp1 hkp2 hkp3 hkp4 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hc10 hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9
                      · have hn10 : 0 ≤ ((z1*z2 - z2^2) : ℝ) := by linarith
                        rcases lt_or_ge 0 ((z0^2 - z0*z1) : ℝ) with hc11 | hc11
                        · exact cell_21_cmpm_11 z0 z1 z2 K0 K1 K2 K3 K4 hkp0 hkp1 hkp2 hkp3 hkp4 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hc11 hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10
                        · have hn11 : 0 ≤ ((-z0^2 + z0*z1) : ℝ) := by linarith
                          rcases lt_or_ge 0 ((z0*z1 - 1) : ℝ) with hc12 | hc12
                          · exact cell_21_cmpm_12 z0 z1 z2 K0 K1 K2 K3 K4 hkp0 hkp1 hkp2 hkp3 hkp4 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hc12 hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11
                          · have hn12 : 0 ≤ ((-z0*z1 + 1) : ℝ) := by linarith
                            rcases lt_or_ge 0 ((-z0 + z2) : ℝ) with hc13 | hc13
                            · exact cell_21_cmpm_13 z0 z1 z2 K0 K1 K2 K3 K4 hkp0 hkp1 hkp2 hkp3 hkp4 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hc13 hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12
                            · have hn13 : 0 ≤ ((z0 - z2) : ℝ) := by linarith
                              rcases lt_or_ge 0 ((-z0^2 + z2^2) : ℝ) with hc14 | hc14
                              · exact cell_21_cmpm_14 z0 z1 z2 K0 K1 K2 K3 K4 hkp0 hkp1 hkp2 hkp3 hkp4 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hc14 hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13
                              · have hn14 : 0 ≤ ((z0^2 - z2^2) : ℝ) := by linarith
                                rcases lt_or_ge 0 ((z1*z2 - z1) : ℝ) with hc15 | hc15
                                · exact cell_21_cmpm_15 z0 z1 z2 K0 K1 K2 K3 K4 hkp0 hkp1 hkp2 hkp3 hkp4 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hc15 hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14
                                · have hn15 : 0 ≤ ((-z1*z2 + z1) : ℝ) := by linarith
                                  rcases lt_or_ge 0 ((z0 - 1) : ℝ) with hc16 | hc16
                                  · exact cell_21_cmpm_16 z0 z1 z2 K0 K1 K2 K3 K4 hkp0 hkp1 hkp2 hkp3 hkp4 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hc16 hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15
                                  · have hn16 : 0 ≤ ((1 - z0) : ℝ) := by linarith
                                    rcases lt_or_ge 0 ((-z0 + z2^2) : ℝ) with hc17 | hc17
                                    · exact cell_21_cmpm_17 z0 z1 z2 K0 K1 K2 K3 K4 hkp0 hkp1 hkp2 hkp3 hkp4 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hc17 hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16
                                    · have hn17 : 0 ≤ ((z0 - z2^2) : ℝ) := by linarith
                                      rcases lt_or_ge 0 ((-z1 + z2^2) : ℝ) with hc18 | hc18
                                      · exact cell_21_cmpm_18 z0 z1 z2 K0 K1 K2 K3 K4 hkp0 hkp1 hkp2 hkp3 hkp4 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hc18 hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17
                                      · have hn18 : 0 ≤ ((z1 - z2^2) : ℝ) := by linarith
                                        rcases lt_or_ge 0 ((-z0*z1 + z0) : ℝ) with hc19 | hc19
                                        · exact cell_21_cmpm_19 z0 z1 z2 K0 K1 K2 K3 K4 hkp0 hkp1 hkp2 hkp3 hkp4 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hc19 hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18
                                        · have hn19 : 0 ≤ ((z0*z1 - z0) : ℝ) := by linarith
                                          rcases lt_or_ge 0 ((-z0*z1 + z1*z2) : ℝ) with hc20 | hc20
                                          · exact cell_21_cmpm_20 z0 z1 z2 K0 K1 K2 K3 K4 hkp0 hkp1 hkp2 hkp3 hkp4 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hc20 hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19
                                          · have hn20 : 0 ≤ ((z0*z1 - z1*z2) : ℝ) := by linarith
                                            rcases lt_or_ge 0 ((z0^2 - 1) : ℝ) with hc21 | hc21
                                            · exact cell_21_cmpm_21 z0 z1 z2 K0 K1 K2 K3 K4 hkp0 hkp1 hkp2 hkp3 hkp4 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hc21 hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20
                                            · have hn21 : 0 ≤ ((1 - z0^2) : ℝ) := by linarith
                                              rcases lt_or_ge 0 ((z1*z2 - 1) : ℝ) with hc22 | hc22
                                              · exact cell_21_cmpm_22 z0 z1 z2 K0 K1 K2 K3 K4 hkp0 hkp1 hkp2 hkp3 hkp4 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hc22 hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21
                                              · have hn22 : 0 ≤ ((-z1*z2 + 1) : ℝ) := by linarith
                                                rcases lt_or_ge 0 ((z2^2 - 1) : ℝ) with hc23 | hc23
                                                · exact cell_21_cmpm_23 z0 z1 z2 K0 K1 K2 K3 K4 hkp0 hkp1 hkp2 hkp3 hkp4 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hc23 hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22
                                                · have hn23 : 0 ≤ ((1 - z2^2) : ℝ) := by linarith
                                                  rcases lt_or_ge 0 ((z0^2 - z1) : ℝ) with hc24 | hc24
                                                  · exact cell_21_cmpm_24 z0 z1 z2 K0 K1 K2 K3 K4 hkp0 hkp1 hkp2 hkp3 hkp4 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hc24 hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23
                                                  · have hn24 : 0 ≤ ((-z0^2 + z1) : ℝ) := by linarith
                                                    rcases lt_or_ge 0 ((z0*z2 - 1) : ℝ) with hc25 | hc25
                                                    · exact cell_21_cmpm_25 z0 z1 z2 K0 K1 K2 K3 K4 hkp0 hkp1 hkp2 hkp3 hkp4 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hc25 hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24
                                                    · have hn25 : 0 ≤ ((-z0*z2 + 1) : ℝ) := by linarith
                                                      rcases lt_or_ge 0 ((z0*z2 - z1) : ℝ) with hc26 | hc26
                                                      · exact cell_21_cmpm_26 z0 z1 z2 K0 K1 K2 K3 K4 hkp0 hkp1 hkp2 hkp3 hkp4 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hc26 hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25
                                                      · have hn26 : 0 ≤ ((-z0*z2 + z1) : ℝ) := by linarith
                                                        rcases lt_or_ge 0 ((1 - z1^2) : ℝ) with hc27 | hc27
                                                        · exact cell_21_cmpm_27 z0 z1 z2 K0 K1 K2 K3 K4 hkp0 hkp1 hkp2 hkp3 hkp4 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hc27 hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26
                                                        · have hn27 : 0 ≤ ((z1^2 - 1) : ℝ) := by linarith
                                                          rcases lt_or_ge 0 ((z0 - z1^2) : ℝ) with hc28 | hc28
                                                          · exact cell_21_cmpm_28 z0 z1 z2 K0 K1 K2 K3 K4 hkp0 hkp1 hkp2 hkp3 hkp4 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hc28 hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27
                                                          · have hn28 : 0 ≤ ((-z0 + z1^2) : ℝ) := by linarith
                                                            rcases lt_or_ge 0 ((-z1^2 + z2) : ℝ) with hc29 | hc29
                                                            · exact cell_21_cmpm_29 z0 z1 z2 K0 K1 K2 K3 K4 hkp0 hkp1 hkp2 hkp3 hkp4 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hc29 hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28
                                                            · have hn29 : 0 ≤ ((z1^2 - z2) : ℝ) := by linarith
                                                              rcases lt_or_ge 0 ((z0^2 - z1*z2) : ℝ) with hc30 | hc30
                                                              · exact cell_21_cmpm_30 z0 z1 z2 K0 K1 K2 K3 K4 hkp0 hkp1 hkp2 hkp3 hkp4 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hc30 hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29
                                                              · have hn30 : 0 ≤ ((-z0^2 + z1*z2) : ℝ) := by linarith
                                                                rcases lt_or_ge 0 ((z1 - 2) : ℝ) with hc31 | hc31
                                                                · exact cell_21_cmpm_31 z0 z1 z2 K0 K1 K2 K3 K4 hkp0 hkp1 hkp2 hkp3 hkp4 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hc31 hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30
                                                                · have hn31 : 0 ≤ ((2 - z1) : ℝ) := by linarith
                                                                  rcases lt_or_ge 0 ((z1 - 4) : ℝ) with hc32 | hc32
                                                                  · exact cell_21_cmpm_32 z0 z1 z2 K0 K1 K2 K3 K4 hkp0 hkp1 hkp2 hkp3 hkp4 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hc32 hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31
                                                                  · have hn32 : 0 ≤ ((4 - z1) : ℝ) := by linarith
                                                                    exact cell_21_cmpm_33 z0 z1 z2 K0 K1 K2 K3 K4 hkp0 hkp1 hkp2 hkp3 hkp4 hzp0 hs0 hN0 hU0 hzp1 hs1 hN1 hU1 hzp2 hs2 hN2 hU2 hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32

end CSTR.KKGU_21

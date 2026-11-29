import Sludge.ASM3

namespace Sludge

/-- Parámetros ASM3 por defecto (20 °C), TRS = 10 d, TRH = 6 h, S_S,in = 0. -/
noncomputable def p3W : P3 where
  D := 4
  d := 1/10
  kH := 3
  KX := 1
  kSTO := 5
  KS := 2
  KSTO := 1
  μH := 2
  bH := 1/5
  bSTO := 1/5
  YSTO := 85/100
  YH := 63/100
  Sin := 0
  Xsin := 602118653661/4086004600

/-- **ASM3, testigo**: dos equilibrios con biomasa (X_H ≈ 906,8 y ≈ 0,479 mg DQO/L). -/
theorem asm3_two_equilibria :
    IsEq3 p3W (7556/26567) (24315867261/102150115) (3269360304/20430023) (18526375056/20430023) ∧
    IsEq3 p3W (7556/26567) (90313468529307009/15359189141285) (3373488279/39945875530)
      (19116433581/39945875530) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    norm_num [p3W]

end Sludge

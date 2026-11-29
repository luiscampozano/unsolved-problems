import Sludge.Model

/-!
# L1.3 (b): con parámetros ASM1 por defecto hay dos equilibrios con biomasa

μ_H = 6 d⁻¹, K_S = 20, b_H = 0,62 d⁻¹, Y_H = 0,67, f_P = 0,08, k_h = 3 d⁻¹, K_X = 0,03
(Henze et al. 1987, 20 °C). TRS = 10 d, TRH = 6 h. Influente sin S_S y con
X_S,in = 351986711/2109250 ≈ 166,9 mg DQO/L. Generado por `scripts/fase1_L13_witness.py`.
-/

namespace Sludge

/-- Parámetros del testigo. -/
noncomputable def pW : Params where
  D := 4
  d := 1/10
  μm := 6
  Ks := 20
  b := 31/50
  Y := 67/100
  fP := 2/25
  kh := 3
  KX := 3/100
  Sin := 0
  Xsin := 351986711/2109250

theorem eq_high : IsEq pW (30/11) (185590/8437) (185590/143) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [fS, fXs, fX, monod, hyd, pW]

theorem eq_low : IsEq pW (30/11) (2512205543203212/384279406225) (6699694480/1182398173) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [fS, fXs, fX, monod, hyd, pW]

/-- Dos equilibrios con biomasa distintos (X ≈ 1297,8 y X ≈ 5,7 mg DQO/L). -/
theorem two_equilibria :
    ∃ S₁ Xs₁ X₁ S₂ Xs₂ X₂ : ℝ, IsEq pW S₁ Xs₁ X₁ ∧ IsEq pW S₂ Xs₂ X₂ ∧ X₁ ≠ X₂ :=
  ⟨_, _, _, _, _, _, eq_high, eq_low, by norm_num⟩

end Sludge

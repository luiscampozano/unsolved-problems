import Sludge.Model

/-!
# Cambiar el TRH con la misma edad de lodo solo escala los equilibrios

Si `(S, Xs, X)` es equilibrio con dilución `D` y se pasa a `D' = c D` (mismo `d = 1/TRS`,
mismo afluente), entonces `(S, c Xs, c X)` es equilibrio. Es una biyección: el número de
estados estacionarios del modelo de la fase 1 depende de la edad de lodo y del afluente, no del TRH.
-/

namespace Sludge

/-- El mismo conjunto de parámetros con otra dilución. -/
def Params.withD (p : Params) (D' : ℝ) : Params := { p with D := D' }

theorem hyd_smul {kh KX Xs X c : ℝ} (hc0 : 0 < c) :
    hyd kh KX (c * Xs) (c * X) = c * hyd kh KX Xs X := by
  unfold hyd
  by_cases h : KX * X + Xs = 0
  · have h' : KX * (c * X) + c * Xs = 0 := by
      have : KX * (c * X) + c * Xs = c * (KX * X + Xs) := by ring
      rw [this, h, mul_zero]
    rw [h, h']; simp
  · have h' : KX * (c * X) + c * Xs ≠ 0 := by
      have : KX * (c * X) + c * Xs = c * (KX * X + Xs) := by ring
      rw [this]; exact mul_ne_zero hc0.ne' h
    field_simp

theorem eq_scale_D {p : Params} {S Xs X c : ℝ} (hc0 : 0 < c) (h : IsEq p S Xs X) :
    IsEq (p.withD (c * p.D)) S (c * Xs) (c * X) := by
  obtain ⟨h1, h2, h3, hS, hXs, hX⟩ := h
  simp only [IsEq, fS, fXs, fX, Params.withD] at *
  rw [hyd_smul hc0]
  refine ⟨?_, ?_, ?_, hS, by positivity, by positivity⟩
  · have : c * p.D * (p.Sin - S) - monod p.μm p.Ks S * (c * X) / p.Y + c * hyd p.kh p.KX Xs X
        = c * (p.D * (p.Sin - S) - monod p.μm p.Ks S * X / p.Y + hyd p.kh p.KX Xs X) := by ring
    rw [this, h1, mul_zero]
  · have : c * p.D * p.Xsin - p.d * (c * Xs) + (1 - p.fP) * p.b * (c * X) - c * hyd p.kh p.KX Xs X
        = c * (p.D * p.Xsin - p.d * Xs + (1 - p.fP) * p.b * X - hyd p.kh p.KX Xs X) := by ring
    rw [this, h2, mul_zero]
  · have : (monod p.μm p.Ks S - p.b - p.d) * (c * X) = c * ((monod p.μm p.Ks S - p.b - p.d) * X) := by ring
    rw [this, h3, mul_zero]

end Sludge

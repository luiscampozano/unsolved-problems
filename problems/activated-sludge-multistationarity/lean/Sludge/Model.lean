import Mathlib

/-!
# Modelo de la fase 1: heterótrofos con muerte–regeneración e hidrólisis (ASM1 aerobio, OD fijo)

Tanque aireado con sedimentador ideal. Solubles salen con tasa `D = 1/TRH`;
particulados con tasa `d = 1/TRS`.

* `S`  : sustrato fácilmente biodegradable (S_S)
* `Xs` : sustrato lentamente biodegradable (X_S)
* `X`  : biomasa heterótrofa activa (X_BH)

```
S'  = D (S_in - S) - μ(S) X / Y + kh Xs X / (KX X + Xs)
Xs' = D Xs_in - d Xs + (1 - fP) b X - kh Xs X / (KX X + Xs)
X'  = (μ(S) - b - d) X
```
-/

namespace Sludge

/-- Velocidad específica de crecimiento de Monod. -/
noncomputable def monod (μm Ks S : ℝ) : ℝ := μm * S / (Ks + S)

/-- Hidrólisis de ASM1 (forma tipo Contois en el cociente Xs/X). -/
noncomputable def hyd (kh KX Xs X : ℝ) : ℝ := kh * Xs * X / (KX * X + Xs)

/-- Parámetros del modelo. -/
structure Params where
  D : ℝ
  d : ℝ
  μm : ℝ
  Ks : ℝ
  b : ℝ
  Y : ℝ
  fP : ℝ
  kh : ℝ
  KX : ℝ
  Sin : ℝ
  Xsin : ℝ

/-- Lado derecho de la ecuación de `S`. -/
noncomputable def fS (p : Params) (S Xs X : ℝ) : ℝ :=
  p.D * (p.Sin - S) - monod p.μm p.Ks S * X / p.Y + hyd p.kh p.KX Xs X

/-- Lado derecho de la ecuación de `Xs`. -/
noncomputable def fXs (p : Params) (_S Xs X : ℝ) : ℝ :=
  p.D * p.Xsin - p.d * Xs + (1 - p.fP) * p.b * X - hyd p.kh p.KX Xs X

/-- Lado derecho de la ecuación de `X`. -/
noncomputable def fX (p : Params) (S _Xs X : ℝ) : ℝ :=
  (monod p.μm p.Ks S - p.b - p.d) * X

/-- Equilibrio con biomasa: los tres lados derechos se anulan, `X > 0`, `S, Xs ≥ 0`. -/
def IsEq (p : Params) (S Xs X : ℝ) : Prop :=
  fS p S Xs X = 0 ∧ fXs p S Xs X = 0 ∧ fX p S Xs X = 0 ∧ 0 ≤ S ∧ 0 ≤ Xs ∧ 0 < X

end Sludge

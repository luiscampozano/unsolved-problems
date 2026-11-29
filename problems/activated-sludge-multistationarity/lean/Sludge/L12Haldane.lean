import Mathlib

/-!
# L1.2 (control positivo): Haldane con sedimentador ideal tiene biestabilidad

`S' = D (S_in − S) − μ(S) X / Y`, `X' = (μ(S) − b − d) X`, `μ(S) = μm S / (Ks + S + S²/Ki)`.
Testigo: μm = 1,24 d⁻¹, Ks = 20, Ki = 100, b = 0,2, TRS = 5 d (d = 0,2), TRH = 6 h (D = 4), Y = 0,6,
S_in = 300. Dos equilibrios con biomasa (S = 10 y S = 200) y el lavado con `μ(S_in) < b + d`.
-/

namespace Sludge

noncomputable def haldane (μm Ks Ki S : ℝ) : ℝ := μm * S / (Ks + S + S ^ 2 / Ki)

theorem haldane_two_equilibria :
    let μ := haldane (124/100) 20 100
    let D : ℝ := 4
    let m : ℝ := 2/10 + 2/10
    let Y : ℝ := 6/10
    let Sin : ℝ := 300
    -- equilibrio S = 10
    (D * (Sin - 10) - μ 10 * (Y * D * (Sin - 10) / m) / Y = 0 ∧ μ 10 - m = 0 ∧ 0 < Y * D * (Sin - 10) / m) ∧
    -- equilibrio S = 200
    (D * (Sin - 200) - μ 200 * (Y * D * (Sin - 200) / m) / Y = 0 ∧ μ 200 - m = 0 ∧
      0 < Y * D * (Sin - 200) / m) ∧
    -- el lavado es estable: el autovalor de X en el lavado es μ(S_in) − m < 0
    μ Sin - m < 0 := by
  intro μ D m Y Sin
  simp only [μ, D, m, Y, Sin, haldane]
  norm_num

end Sludge

import Mathlib.Analysis.Calculus.ImplicitFunction.Bivariate
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# A one-variable implicit function lemma

If `Y x` is, near `x₀`, the only positive solution `y` of `F x y = F x₀ (Y x₀)`, and `F` has continuous
partial derivatives with `∂F/∂y ≠ 0` at `(x₀, Y x₀)`, then `Y` has derivative `-F_x / F_y` at `x₀`.
-/

open Filter Topology

namespace CSTR

theorem implicit_hasDerivAt (F Fx Fy : ℝ → ℝ → ℝ) (Y : ℝ → ℝ) (x0 : ℝ)
    (hFx : ∀ᶠ v in 𝓝 (x0, Y x0), HasDerivAt (F · v.2) (Fx v.1 v.2) v.1)
    (hFy : ∀ᶠ v in 𝓝 (x0, Y x0), HasDerivAt (F v.1 ·) (Fy v.1 v.2) v.2)
    (cx : ContinuousAt (Function.uncurry Fx) (x0, Y x0))
    (cy : ContinuousAt (Function.uncurry Fy) (x0, Y x0))
    (hne : Fy x0 (Y x0) ≠ 0) (hY0 : 0 < Y x0)
    (huniq : ∀ᶠ x in 𝓝 x0, ∀ y, 0 < y → F x y = F x0 (Y x0) → y = Y x) :
    HasDerivAt Y (-(Fx x0 (Y x0)) / Fy x0 (Y x0)) x0 := by
  set u : ℝ × ℝ := (x0, Y x0)
  let f₁ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun a b => ContinuousLinearMap.toSpanSingleton ℝ (Fx a b)
  let f₂ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun a b => ContinuousLinearMap.toSpanSingleton ℝ (Fy a b)
  have df₁ : ∀ᶠ v in 𝓝 u, HasFDerivAt (F · v.2) (f₁ v.1 v.2) v.1 := hFx.mono fun v h => h.hasFDerivAt
  have df₂ : ∀ᶠ v in 𝓝 u, HasFDerivAt (F v.1 ·) (f₂ v.1 v.2) v.2 := hFy.mono fun v h => h.hasFDerivAt
  have hcont : Continuous (fun c : ℝ => ContinuousLinearMap.toSpanSingleton ℝ c) :=
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous
  have cf₁ : ContinuousAt (Function.uncurry f₁) u := hcont.continuousAt.comp cx
  have cf₂ : ContinuousAt (Function.uncurry f₂) u := hcont.continuousAt.comp cy
  have if₂u : (f₂ u.1 u.2).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 (Fy x0 (Y x0)) hne), ?_⟩
    ext; simp [f₂, u, mul_comm]
  set ψ := implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂u
  have hψ := (hasStrictFDerivAt_implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂u).hasFDerivAt.hasDerivAt
  have hev := eventually_apply_eq_iff_implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂u
  have hlim := tendsto_implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂u
  have hap := eventually_apply_implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂u
  have hpos : ∀ᶠ x in 𝓝 x0, 0 < ψ x := hlim.eventually (lt_mem_nhds hY0)
  have heq : ψ =ᶠ[𝓝 x0] Y := by
    filter_upwards [hap, hpos, huniq] with x h1 h2 h3
    exact h3 _ h2 h1
  refine (hψ.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  have hinv : (f₂ u.1 u.2).inverse = ContinuousLinearMap.toSpanSingleton ℝ (Fy x0 (Y x0))⁻¹ := by
    rw [ContinuousLinearMap.inverse_eq (f := f₂ u.1 u.2) (g := ContinuousLinearMap.toSpanSingleton ℝ (Fy x0 (Y x0))⁻¹)]
    · ext; simp [f₂, u, hne]
    · ext; simp [f₂, u, hne]
  simp [hinv, f₁, u, div_eq_inv_mul, mul_comm]

end CSTR

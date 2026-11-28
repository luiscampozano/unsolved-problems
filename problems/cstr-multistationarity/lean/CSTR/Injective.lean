import Mathlib

/-!
# The injectivity criterion for fully open CFSTRs (Craciun–Feinberg)

Over the reals, a network with `r` directed reactions `a ρ → b ρ` on `n` species, run in a
fully open CFSTR with mass-action kinetics, has vector field

  fᵢ(x) = uᵢ - dᵢ xᵢ + Σ_ρ k_ρ x^{a ρ} (b ρ i - a ρ i).

**Theorem** (`injective_of_det_ne_zero`). If the matrix

  M(κ, δ)ᵢⱼ = Σ_ρ κ_ρ (b ρ i - a ρ i) (a ρ j) - δᵢ [i = j]

is nonsingular for every positive `κ` and `δ`, then for all positive rate constants the field is
injective on the positive orthant; in particular there is at most one positive steady state.

The proof writes `f(x) - f(y) = M(κ, δ) (log x - log y)` with positive `κ`, `δ` that depend on
`x` and `y`, through `e^s - 1 = s · g(s)` with `g > 0`.
-/

namespace CSTR.Inj

open Finset Real

variable {n r : ℕ}

/-- `x ^ a = ∏ᵢ xᵢ ^ aᵢ`. -/
noncomputable def mono (x : Fin n → ℝ) (a : Fin n → ℕ) : ℝ := ∏ i, x i ^ a i

/-- The mass-action vector field of the fully open CFSTR. -/
noncomputable def field (a b : Fin r → Fin n → ℕ) (k : Fin r → ℝ) (u d x : Fin n → ℝ) (i : Fin n) : ℝ :=
  u i - d i * x i + ∑ ρ, k ρ * mono x (a ρ) * ((b ρ i : ℝ) - a ρ i)

/-- The matrix of the injectivity criterion. -/
noncomputable def M (a b : Fin r → Fin n → ℕ) (κ : Fin r → ℝ) (δ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∑ ρ, κ ρ * ((b ρ i : ℝ) - a ρ i) * a ρ j - if i = j then δ i else 0

/-- `g s = (e^s - 1) / s`, with `g 0 = 1`. -/
noncomputable def g (s : ℝ) : ℝ := if s = 0 then 1 else (exp s - 1) / s

lemma g_pos (s : ℝ) : 0 < g s := by
  unfold g
  split_ifs with h
  · exact one_pos
  · rcases lt_or_gt_of_ne h with hs | hs
    · exact div_pos_of_neg_of_neg (by linarith [(Real.exp_lt_exp.mpr hs).trans_eq Real.exp_zero]) hs
    · exact div_pos (by linarith [add_one_lt_exp (ne_of_gt hs)]) hs

lemma exp_sub_one (s : ℝ) : exp s - 1 = s * g s := by
  unfold g
  split_ifs with h
  · simp [h]
  · field_simp

lemma mono_eq_exp (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) (a : Fin n → ℕ) :
    mono x a = exp (∑ i, (a i : ℝ) * log (x i)) := by
  unfold mono
  rw [exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← log_pow, exp_log (pow_pos (hx i) _)]

theorem injective_of_det_ne_zero (a b : Fin r → Fin n → ℕ)
    (hM : ∀ κ δ, (∀ ρ, 0 < κ ρ) → (∀ i, 0 < δ i) → (M a b κ δ).det ≠ 0)
    (k : Fin r → ℝ) (u d : Fin n → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin n → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field a b k u d x = field a b k u d y) : x = y := by
  set L : Fin n → ℝ := fun i => log (x i) - log (y i) with hL
  set s : Fin r → ℝ := fun ρ => ∑ j, (a ρ j : ℝ) * L j with hs
  set κ : Fin r → ℝ := fun ρ => k ρ * mono y (a ρ) * g (s ρ) with hκ
  set δ : Fin n → ℝ := fun i => d i * y i * g (L i) with hδ
  have hmono : ∀ ρ, mono x (a ρ) - mono y (a ρ) = mono y (a ρ) * (s ρ * g (s ρ)) := by
    intro ρ
    rw [← exp_sub_one, mono_eq_exp x hx, mono_eq_exp y hy, mul_sub, ← exp_add, mul_one]
    congr 2
    simp only [hs, hL, mul_sub, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hx' : ∀ i, x i - y i = y i * (L i * g (L i)) := by
    intro i
    rw [← exp_sub_one, mul_sub, mul_one, hL]
    simp only
    rw [exp_sub, exp_log (hx i), exp_log (hy i), mul_div_cancel₀ _ (hy i).ne']
  have hmul : (M a b κ δ).mulVec L = 0 := by
    funext i
    have hi := congrFun hxy i
    simp only [field] at hi
    have key : ∑ ρ, k ρ * mono x (a ρ) * ((b ρ i : ℝ) - a ρ i)
        - ∑ ρ, k ρ * mono y (a ρ) * ((b ρ i : ℝ) - a ρ i) - d i * (x i - y i) = 0 := by linarith
    rw [← Finset.sum_sub_distrib] at key
    simp only [Matrix.mulVec, dotProduct, M, Pi.zero_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have e1 : ∑ x_1, ∑ ρ, κ ρ * ((b ρ i : ℝ) - a ρ i) * a ρ x_1 * L x_1
        = ∑ ρ, (k ρ * mono x (a ρ) * ((b ρ i : ℝ) - a ρ i) - k ρ * mono y (a ρ) * ((b ρ i : ℝ) - a ρ i)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      have hsum : ∑ j, κ ρ * ((b ρ i : ℝ) - a ρ i) * a ρ j * L j = κ ρ * ((b ρ i : ℝ) - a ρ i) * s ρ := by
        rw [hs, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsum]
      have h2 : k ρ * mono x (a ρ) * ((b ρ i : ℝ) - a ρ i) - k ρ * mono y (a ρ) * ((b ρ i : ℝ) - a ρ i)
          = k ρ * ((b ρ i : ℝ) - a ρ i) * (mono x (a ρ) - mono y (a ρ)) := by ring
      rw [h2, hmono ρ, hκ]
      ring
    simp only [Finset.sum_mul]
    rw [e1]
    have e2 : δ i * L i = d i * (x i - y i) := by rw [hx' i, hδ]; ring
    rw [e2]
    linarith
  have hL0 : L = 0 := by
    have hdet := hM κ δ (fun ρ => by
        have := hk ρ; have := g_pos (s ρ)
        have : 0 < mono y (a ρ) := Finset.prod_pos fun i _ => pow_pos (hy i) _
        positivity)
      (fun i => by have := hd i; have := hy i; have := g_pos (L i); positivity)
    exact Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
  funext i
  have h0 : Real.log (x i) - Real.log (y i) = 0 := congrFun hL0 i
  exact Real.log_injOn_pos (Set.mem_Ioi.mpr (hx i)) (Set.mem_Ioi.mpr (hy i)) (sub_eq_zero.mp h0)

end CSTR.Inj

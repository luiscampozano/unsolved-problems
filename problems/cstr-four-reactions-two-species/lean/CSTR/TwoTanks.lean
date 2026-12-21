import CSTR.Field

/-!
# The two-tank argument

`x` and `y` are two positive steady states of the same fully open network on two species, with `y₀ = l x₀` and
`y₁ = m x₁`.  Take weights `p₀, p₁` for the balances at `x` and `q₀, q₁` for the balances at `y`.  Then

  0 = Σᵢ (pᵢ fᵢ(x) - qᵢ fᵢ(y))
    = Σᵢ uᵢ (pᵢ - qᵢ) + Σᵢ dᵢ xᵢ (lᵢ qᵢ - pᵢ) + Σ_ρ k_ρ x^{a ρ} · coef (a ρ) (b ρ),

where `coef` depends only on the reaction and on `l, m, p, q`.  If no term is negative and an inflow or outflow term is
positive, there is no second steady state (`no_second_state`).  Physically: the weights say how to read the two tanks
together so that no reaction can hide the difference between the two states.

`unique_of_weights` turns this into uniqueness for *every* network, with any number of reactions, whose reactions belong
to a list `R` for which weights exist for each ratio `(l, m)`.  Rate constants may be zero.
-/

namespace CSTR.TwoTanks

/-- A complex: molecules of `A` and of `B`. -/
abbrev Cx := Fin 2 → ℕ

/-- Coefficient of `k x^a` for the reaction `a → b` in the weighted difference of the balances. -/
def coef (l m p0 p1 q0 q1 : ℝ) (a b : Cx) : ℝ :=
  ((b 0 : ℝ) - a 0) * (p0 - q0 * (l ^ a 0 * m ^ a 1)) + ((b 1 : ℝ) - a 1) * (p1 - q1 * (l ^ a 0 * m ^ a 1))

lemma coef_mk (l m p0 p1 q0 q1 : ℝ) (a0 a1 b0 b1 : ℕ) : coef l m p0 p1 q0 q1 ![a0, a1] ![b0, b1] =
    ((b0 : ℝ) - a0) * (p0 - q0 * (l ^ a0 * m ^ a1)) + ((b1 : ℝ) - a1) * (p1 - q1 * (l ^ a0 * m ^ a1)) := rfl

/-- Conditions on the weights for the ratios `l, m`: inflows, outflows, one of them strict, and the reactions of `R`. -/
def Weights (R : List (Cx × Cx)) (l m p0 p1 q0 q1 : ℝ) : Prop :=
  q0 ≤ p0 ∧ q1 ≤ p1 ∧ p0 ≤ l * q0 ∧ p1 ≤ m * q1 ∧ (q0 < p0 ∨ q1 < p1 ∨ p0 < l * q0 ∨ p1 < m * q1) ∧
    ∀ e ∈ R, 0 ≤ coef l m p0 p1 q0 q1 e.1 e.2

lemma mono_two (x : Fin 2 → ℝ) (a : Cx) : F.mono x a = x 0 ^ a 0 * x 1 ^ a 1 := by
  simp [F.mono, Fin.prod_univ_succ]

variable {r : ℕ}

theorem no_second_state {R : List (Cx × Cx)} {a b : Fin r → Cx} {k : Fin r → ℝ} {u d x y : Fin 2 → ℝ}
    (hF : ∀ ρ, (a ρ, b ρ) ∈ R) (hk : ∀ ρ, 0 ≤ k ρ) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i)
    (hfx : ∀ i, F.field a b k u d x i = 0) (hfy : ∀ i, F.field a b k u d y i = 0)
    {l m p0 p1 q0 q1 : ℝ} (hl : y 0 = l * x 0) (hm : y 1 = m * x 1) (hw : Weights R l m p0 p1 q0 q1) : False := by
  obtain ⟨U0, U1, D0, D1, hs, hR⟩ := hw
  have hy : ∀ ρ, F.mono y (a ρ) = l ^ a ρ 0 * m ^ a ρ 1 * F.mono x (a ρ) := by
    intro ρ; rw [mono_two, mono_two, hl, hm, mul_pow, mul_pow]; ring1
  have key : ∑ ρ, k ρ * F.mono x (a ρ) * coef l m p0 p1 q0 q1 (a ρ) (b ρ) =
      p0 * ∑ ρ, k ρ * F.mono x (a ρ) * ((b ρ 0 : ℝ) - a ρ 0) + p1 * ∑ ρ, k ρ * F.mono x (a ρ) * ((b ρ 1 : ℝ) - a ρ 1)
      - q0 * ∑ ρ, k ρ * F.mono y (a ρ) * ((b ρ 0 : ℝ) - a ρ 0)
      - q1 * ∑ ρ, k ρ * F.mono y (a ρ) * ((b ρ 1 : ℝ) - a ρ 1) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [hy, coef]; ring1
  have hsum : 0 ≤ ∑ ρ, k ρ * F.mono x (a ρ) * coef l m p0 p1 q0 q1 (a ρ) (b ρ) := by
    refine Finset.sum_nonneg fun ρ _ => mul_nonneg (mul_nonneg (hk ρ) ?_) (hR _ (hF ρ))
    rw [mono_two]; exact mul_nonneg (pow_nonneg (hx 0).le _) (pow_nonneg (hx 1).le _)
  have x0 := hfx 0
  have x1 := hfx 1
  have y0 := hfy 0
  have y1 := hfy 1
  simp only [F.field] at x0 x1 y0 y1
  rw [hl] at y0
  rw [hm] at y1
  have total : u 0 * (p0 - q0) + u 1 * (p1 - q1) + d 0 * x 0 * (l * q0 - p0) + d 1 * x 1 * (m * q1 - p1) +
      ∑ ρ, k ρ * F.mono x (a ρ) * coef l m p0 p1 q0 q1 (a ρ) (b ρ) = 0 := by
    rw [key]; linear_combination p0 * x0 + p1 * x1 - q0 * y0 - q1 * y1
  have a0 := mul_nonneg (hu 0).le (sub_nonneg.2 U0)
  have a1 := mul_nonneg (hu 1).le (sub_nonneg.2 U1)
  have b0 := mul_nonneg (mul_pos (hd 0) (hx 0)).le (sub_nonneg.2 D0)
  have b1 := mul_nonneg (mul_pos (hd 1) (hx 1)).le (sub_nonneg.2 D1)
  rcases hs with h | h | h | h
  · linarith [mul_pos (hu 0) (sub_pos.2 h)]
  · linarith [mul_pos (hu 1) (sub_pos.2 h)]
  · linarith [mul_pos (mul_pos (hd 0) (hx 0)) (sub_pos.2 h)]
  · linarith [mul_pos (mul_pos (hd 1) (hx 1)) (sub_pos.2 h)]

/-- For every pair of ratios (one of each pair of opposite changes) there are weights. -/
def HasWeights (R : List (Cx × Cx)) : Prop :=
  ∀ l m : ℝ, 0 < l → 0 < m → (1 < l ∨ l = 1 ∧ 1 < m) → ∃ p0 p1 q0 q1, Weights R l m p0 p1 q0 q1

/-- **Uniqueness for every network with reactions in `R`**, of any size and with rate constants `≥ 0`. -/
theorem unique_of_weights {R : List (Cx × Cx)} (hW : HasWeights R) {a b : Fin r → Cx} (hF : ∀ ρ, (a ρ, b ρ) ∈ R)
    {k : Fin r → ℝ} {u d x y : Fin 2 → ℝ} (hk : ∀ ρ, 0 ≤ k ρ) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hfx : ∀ i, F.field a b k u d x i = 0) (hfy : ∀ i, F.field a b k u d y i = 0) : x = y := by
  have main : ∀ {x y : Fin 2 → ℝ}, (∀ i, 0 < x i) → (∀ i, 0 < y i) → (∀ i, F.field a b k u d x i = 0) →
      (∀ i, F.field a b k u d y i = 0) → (x 0 < y 0 ∨ x 0 = y 0 ∧ x 1 < y 1) → False := by
    intro x y hx hy hfx hfy h
    have h1 : 1 < y 0 / x 0 ∨ y 0 / x 0 = 1 ∧ 1 < y 1 / x 1 := by
      rcases h with h | ⟨h, h'⟩
      · exact Or.inl ((one_lt_div (hx 0)).2 h)
      · exact Or.inr ⟨by rw [h]; exact div_self (hy 0).ne', (one_lt_div (hx 1)).2 h'⟩
    obtain ⟨p0, p1, q0, q1, hw⟩ := hW _ _ (div_pos (hy 0) (hx 0)) (div_pos (hy 1) (hx 1)) h1
    exact no_second_state hF hk hu hd hx hfx hfy (div_mul_cancel₀ _ (hx 0).ne').symm (div_mul_cancel₀ _ (hx 1).ne').symm hw
  rcases lt_trichotomy (x 0) (y 0) with h | h | h
  · exact (main hx hy hfx hfy (Or.inl h)).elim
  · rcases lt_trichotomy (x 1) (y 1) with h' | h' | h'
    · exact (main hx hy hfx hfy (Or.inr ⟨h, h'⟩)).elim
    · funext i; fin_cases i
      · exact h
      · exact h'
    · exact (main hy hx hfy hfx (Or.inr ⟨h.symm, h'⟩)).elim
  · exact (main hy hx hfy hfx (Or.inl h)).elim

/-- Exchange of `A` and `B` in a complex or a vector. -/
def sw {α : Type} (v : Fin 2 → α) : Fin 2 → α := ![v 1, v 0]

lemma field_sw (a b : Fin r → Cx) (k : Fin r → ℝ) (u d x : Fin 2 → ℝ) :
    F.field (fun ρ => sw (a ρ)) (fun ρ => sw (b ρ)) k (sw u) (sw d) (sw x) 0 = F.field a b k u d x 1 ∧
    F.field (fun ρ => sw (a ρ)) (fun ρ => sw (b ρ)) k (sw u) (sw d) (sw x) 1 = F.field a b k u d x 0 := by
  constructor <;> simp [F.field, mono_two, sw, mul_comm (x 1 ^ _)]

/-- The same theorem for the networks whose reactions belong to `R` after exchanging `A` and `B`. -/
theorem unique_of_weights_sw {R : List (Cx × Cx)} (hW : HasWeights R) {a b : Fin r → Cx}
    (hF : ∀ ρ, (sw (a ρ), sw (b ρ)) ∈ R)
    {k : Fin r → ℝ} {u d x y : Fin 2 → ℝ} (hk : ∀ ρ, 0 ≤ k ρ) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hfx : ∀ i, F.field a b k u d x i = 0) (hfy : ∀ i, F.field a b k u d y i = 0) : x = y := by
  have P : ∀ {v : Fin 2 → ℝ}, (∀ i, 0 < v i) → ∀ i, 0 < sw v i := fun h => Fin.forall_fin_two.2 ⟨h 1, h 0⟩
  have Z : ∀ {v : Fin 2 → ℝ}, (∀ i, F.field a b k u d v i = 0) →
      ∀ i, F.field (fun ρ => sw (a ρ)) (fun ρ => sw (b ρ)) k (sw u) (sw d) (sw v) i = 0 := fun {v} h =>
    Fin.forall_fin_two.2 ⟨(field_sw a b k u d v).1.trans (h 1), (field_sw a b k u d v).2.trans (h 0)⟩
  have e := unique_of_weights hW hF hk (P hu) (P hd) (P hx) (P hy) (Z hfx) (Z hfy)
  funext i; fin_cases i
  · exact congrFun e 1
  · exact congrFun e 0

end CSTR.TwoTanks

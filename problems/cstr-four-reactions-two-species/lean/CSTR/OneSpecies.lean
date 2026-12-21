import CSTR.AllSizes

/-!
# Removing a species: one-species networks with at most two molecules have at most one positive steady state

Removing a species deletes it from every complex, so each reaction `a → b` becomes a reaction between two numbers of
molecules of the other species.  With at most two molecules, `f(x) = c₀ + c₁ x + c₂ x²` with `c₀ > 0` and `c₂ ≤ 0`.
-/

namespace CSTR.Coverage

/-- The field of the fully open network on one species with reactions `a → b` (numbers of molecules). -/
noncomputable def field1 (rx : List (ℕ × ℕ)) (k : ℕ × ℕ → ℝ) (u d x : ℝ) : ℝ :=
  u - d * x + (rx.map fun e => k e * x ^ e.1 * ((e.2 : ℝ) - e.1)).sum

/-- The reactions left after keeping only species `i` (`0` for `A`, `1` for `B`). -/
def keep (i : ℕ) (rx : List (List ℕ × List ℕ)) : List (ℕ × ℕ) := rx.map fun e => (e.1.getD i 0, e.2.getD i 0)

lemma sum1 : ∀ (rx : List (ℕ × ℕ)) (k : ℕ × ℕ → ℝ), (∀ e ∈ rx, 0 ≤ k e) → (∀ e ∈ rx, e.1 ≤ 2 ∧ e.2 ≤ 2) →
    ∃ c0 c1 c2 : ℝ, 0 ≤ c0 ∧ c2 ≤ 0 ∧ ∀ x : ℝ, (rx.map fun e => k e * x ^ e.1 * ((e.2 : ℝ) - e.1)).sum = c0 + c1 * x + c2 * x ^ 2
  | [], _, _, _ => ⟨0, 0, 0, le_refl _, le_refl _, fun x => by simp⟩
  | (a, b) :: rx, k, hk, h => by
    obtain ⟨c0, c1, c2, h0, h2, H⟩ := sum1 rx k (fun e he => hk e (List.mem_cons_of_mem _ he)) (fun e he => h e (List.mem_cons_of_mem _ he))
    have k0 := hk (a, b) List.mem_cons_self
    obtain ⟨ha, hb⟩ := h (a, b) List.mem_cons_self
    have hb' : (b : ℝ) ≤ 2 := by exact_mod_cast hb
    simp only at ha
    simp only [List.map_cons, List.sum_cons, H]
    obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    · exact ⟨k (0, b) * b + c0, c1, c2, by positivity, h2, fun x => by push_cast; ring1⟩
    · exact ⟨c0, k (1, b) * (b - 1) + c1, c2, h0, h2, fun x => by push_cast; ring1⟩
    · refine ⟨c0, c1, k (2, b) * (b - 2) + c2, h0, ?_, fun x => by push_cast; ring1⟩
      have := mul_nonneg k0 (sub_nonneg.2 hb'); linarith

/-- **One species.** At most one positive steady state, for all constants `≥ 0`. -/
theorem unique_one_species (rx : List (ℕ × ℕ)) (h : ∀ e ∈ rx, e.1 ≤ 2 ∧ e.2 ≤ 2) (k : ℕ × ℕ → ℝ) (hk : ∀ e ∈ rx, 0 ≤ k e)
    {u d x y : ℝ} (hu : 0 < u) (hx : 0 < x) (hy : 0 < y) (hfx : field1 rx k u d x = 0) (hfy : field1 rx k u d y = 0) :
    x = y := by
  obtain ⟨c0, c1, c2, h0, h2, H⟩ := sum1 rx k hk h
  rw [field1, H] at hfx hfy
  have h3 : (y - x) * (u + c0 - c2 * (x * y)) = 0 := by linear_combination y * hfx - x * hfy
  rcases mul_eq_zero.1 h3 with h4 | h4
  · linarith
  · have := mul_nonneg (neg_nonneg.2 h2) (mul_pos hx hy).le; linarith

end CSTR.Coverage

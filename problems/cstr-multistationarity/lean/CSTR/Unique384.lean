import CSTR.Injective

/-!
# At most one steady state: networks that pass the Jacobian criterion

Each theorem: for all positive rate constants (reactions, inflows, outflows), two positive
steady states of the fully open CFSTR are equal.
-/

namespace CSTR.Unique384

open CSTR.Inj

theorem det_9999 (κ : Fin 2 → ℝ) (δ : Fin 4 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![1, 1, 0, 0], ![0, 0, 1, 1]] : Fin 2 → Fin 4 → ℕ) ![![0, 0, 1, 1], ![1, 1, 0, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hδ 0; have := hδ 1; have := hδ 2; have := hδ 3;
  have hM : M (![![1, 1, 0, 0], ![0, 0, 1, 1]] : Fin 2 → Fin 4 → ℕ) ![![0, 0, 1, 1], ![1, 1, 0, 0]] κ δ = !![-δ 0 - κ 0, -κ 0, κ 1, κ 1; -κ 0, -δ 1 - κ 0, κ 1, κ 1; κ 0, κ 0, -δ 2 - κ 1, -κ 1; κ 0, κ 0, -κ 1, -δ 3 - κ 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![1, 1, 0, 0], ![0, 0, 1, 1]] : Fin 2 → Fin 4 → ℕ) ![![0, 0, 1, 1], ![1, 1, 0, 0]] κ δ).det = ((κ 0) * (δ 0) * (δ 2) * (δ 3) + (κ 0) * (δ 1) * (δ 2) * (δ 3) + (κ 1) * (δ 0) * (δ 1) * (δ 2) + (κ 1) * (δ 0) * (δ 1) * (δ 3) + (δ 0) * (δ 1) * (δ 2) * (δ 3)) := by
    rw [hM]; simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]; ring
  have hQ : 0 < (κ 0) * (δ 0) * (δ 2) * (δ 3) + (κ 0) * (δ 1) * (δ 2) * (δ 3) + (κ 1) * (δ 0) * (δ 1) * (δ 2) + (κ 1) * (δ 0) * (δ 1) * (δ 3) + (δ 0) * (δ 1) * (δ 2) * (δ 3) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_9999 (k : Fin 2 → ℝ) (u d : Fin 4 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 4 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![1, 1, 0, 0], ![0, 0, 1, 1]] : Fin 2 → Fin 4 → ℕ) ![![0, 0, 1, 1], ![1, 1, 0, 0]] k u d x = field ![![1, 1, 0, 0], ![0, 0, 1, 1]] ![![0, 0, 1, 1], ![1, 1, 0, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_9999) k u d hk hd x y hx hy hxy


/-- Network 384, `A + B ⇄ C + D ; E + F ⇄ G + H`: the two reactions share no species, so the
system splits into two copies of the 4-species block above; uniqueness for the block gives
uniqueness for the network (avoids the 8 × 8 determinant). -/
theorem unique_384 (k : Fin 4 → ℝ) (u d : Fin 8 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 8 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![1, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 1]] : Fin 4 → Fin 8 → ℕ) ![![0, 0, 1, 1, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 1, 1, 0, 0]] k u d x = field ![![1, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 1]] ![![0, 0, 1, 1, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 1, 1, 0, 0]] k u d y) : x = y := by
  have h1 : (fun i : Fin 4 => x (Fin.castAdd 4 i)) = (fun i => y (Fin.castAdd 4 i)) := by
    apply unique_9999 ![k 0, k 1] (fun i => u (Fin.castAdd 4 i)) (fun i => d (Fin.castAdd 4 i))
    · intro ρ; fin_cases ρ <;> simp [hk]
    · intro i; exact hd _
    · intro i; exact hx _
    · intro i; exact hy _
    · funext i
      have h := congrFun hxy (Fin.castAdd 4 i)
      fin_cases i <;> simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h ⊢ <;> linarith
  have h2 : (fun i : Fin 4 => x (Fin.natAdd 4 i)) = (fun i => y (Fin.natAdd 4 i)) := by
    apply unique_9999 ![k 2, k 3] (fun i => u (Fin.natAdd 4 i)) (fun i => d (Fin.natAdd 4 i))
    · intro ρ; fin_cases ρ <;> simp [hk]
    · intro i; exact hd _
    · intro i; exact hx _
    · intro i; exact hy _
    · funext i
      have h := congrFun hxy (Fin.natAdd 4 i)
      fin_cases i <;> simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h ⊢ <;> linarith
  funext i
  exact Fin.addCases (m := 4) (n := 4) (motive := fun j => x j = y j)
    (fun j => congrFun h1 j) (fun j => congrFun h2 j) i

end CSTR.Unique384

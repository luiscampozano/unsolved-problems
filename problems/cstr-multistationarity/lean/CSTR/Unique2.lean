import CSTR.Injective

/-!
# At most one steady state: networks that pass the Jacobian criterion

Each theorem: for all positive rate constants (reactions, inflows, outflows), two positive
steady states of the fully open CFSTR are equal.
-/

namespace CSTR.Unique2

open CSTR.Inj

theorem det_1 (κ : Fin 4 → ℝ) (δ : Fin 2 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![0, 0], ![2, 0], ![0, 0], ![1, 1]] : Fin 4 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![0, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1;
  have hM : M (![![0, 0], ![2, 0], ![0, 0], ![1, 1]] : Fin 4 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![0, 0]] κ δ = !![-δ 0 - 4*κ 1 - κ 3, -κ 3; -κ 3, -δ 1 - κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![0, 0], ![2, 0], ![0, 0], ![1, 1]] : Fin 4 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![0, 0]] κ δ).det = (4 * (κ 1) * (κ 3) + 4 * (κ 1) * (δ 1) + (κ 3) * (δ 0) + (κ 3) * (δ 1) + (δ 0) * (δ 1)) := by
    rw [hM]; simp [Matrix.det_fin_two_of]; ring
  have hQ : 0 < 4 * (κ 1) * (κ 3) + 4 * (κ 1) * (δ 1) + (κ 3) * (δ 0) + (κ 3) * (δ 1) + (δ 0) * (δ 1) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_1 (k : Fin 4 → ℝ) (u d : Fin 2 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 2 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![0, 0], ![2, 0], ![0, 0], ![1, 1]] : Fin 4 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![0, 0]] k u d x = field ![![0, 0], ![2, 0], ![0, 0], ![1, 1]] ![![2, 0], ![0, 0], ![1, 1], ![0, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_1) k u d hk hd x y hx hy hxy

theorem det_2 (κ : Fin 4 → ℝ) (δ : Fin 2 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![0, 0], ![2, 0], ![0, 0], ![0, 2]] : Fin 4 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![0, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1;
  have hM : M (![![0, 0], ![2, 0], ![0, 0], ![0, 2]] : Fin 4 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![0, 0]] κ δ = !![-δ 0 - 4*κ 1, 0; 0, -δ 1 - 4*κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![0, 0], ![2, 0], ![0, 0], ![0, 2]] : Fin 4 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![0, 0]] κ δ).det = (16 * (κ 1) * (κ 3) + 4 * (κ 1) * (δ 1) + 4 * (κ 3) * (δ 0) + (δ 0) * (δ 1)) := by
    rw [hM]; simp [Matrix.det_fin_two_of]; ring
  have hQ : 0 < 16 * (κ 1) * (κ 3) + 4 * (κ 1) * (δ 1) + 4 * (κ 3) * (δ 0) + (δ 0) * (δ 1) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_2 (k : Fin 4 → ℝ) (u d : Fin 2 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 2 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![0, 0], ![2, 0], ![0, 0], ![0, 2]] : Fin 4 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![0, 0]] k u d x = field ![![0, 0], ![2, 0], ![0, 0], ![0, 2]] ![![2, 0], ![0, 0], ![0, 2], ![0, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_2) k u d hk hd x y hx hy hxy

theorem det_3 (κ : Fin 4 → ℝ) (δ : Fin 2 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![0, 0], ![2, 0], ![1, 0], ![0, 1]] : Fin 4 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![1, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1;
  have hM : M (![![0, 0], ![2, 0], ![1, 0], ![0, 1]] : Fin 4 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![1, 0]] κ δ = !![-δ 0 - 4*κ 1 - κ 2, κ 3; κ 2, -δ 1 - κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![0, 0], ![2, 0], ![1, 0], ![0, 1]] : Fin 4 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![1, 0]] κ δ).det = (4 * (κ 1) * (κ 3) + 4 * (κ 1) * (δ 1) + (κ 2) * (δ 1) + (κ 3) * (δ 0) + (δ 0) * (δ 1)) := by
    rw [hM]; simp [Matrix.det_fin_two_of]; ring
  have hQ : 0 < 4 * (κ 1) * (κ 3) + 4 * (κ 1) * (δ 1) + (κ 2) * (δ 1) + (κ 3) * (δ 0) + (δ 0) * (δ 1) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_3 (k : Fin 4 → ℝ) (u d : Fin 2 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 2 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![0, 0], ![2, 0], ![1, 0], ![0, 1]] : Fin 4 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![1, 0]] k u d x = field ![![0, 0], ![2, 0], ![1, 0], ![0, 1]] ![![2, 0], ![0, 0], ![0, 1], ![1, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_3) k u d hk hd x y hx hy hxy

theorem det_4 (κ : Fin 4 → ℝ) (δ : Fin 2 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![0, 0], ![2, 0], ![1, 0], ![1, 1]] : Fin 4 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1;
  have hM : M (![![0, 0], ![2, 0], ![1, 0], ![1, 1]] : Fin 4 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0]] κ δ = !![-δ 0 - 4*κ 1, 0; κ 2 - κ 3, -δ 1 - κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![0, 0], ![2, 0], ![1, 0], ![1, 1]] : Fin 4 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0]] κ δ).det = (4 * (κ 1) * (κ 3) + 4 * (κ 1) * (δ 1) + (κ 3) * (δ 0) + (δ 0) * (δ 1)) := by
    rw [hM]; simp [Matrix.det_fin_two_of]; ring
  have hQ : 0 < 4 * (κ 1) * (κ 3) + 4 * (κ 1) * (δ 1) + (κ 3) * (δ 0) + (δ 0) * (δ 1) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_4 (k : Fin 4 → ℝ) (u d : Fin 2 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 2 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![0, 0], ![2, 0], ![1, 0], ![1, 1]] : Fin 4 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![1, 1], ![1, 0]] k u d x = field ![![0, 0], ![2, 0], ![1, 0], ![1, 1]] ![![2, 0], ![0, 0], ![1, 1], ![1, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_4) k u d hk hd x y hx hy hxy

theorem det_5 (κ : Fin 4 → ℝ) (δ : Fin 2 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![0, 0], ![2, 0], ![1, 0], ![0, 2]] : Fin 4 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1;
  have hM : M (![![0, 0], ![2, 0], ![1, 0], ![0, 2]] : Fin 4 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 0]] κ δ = !![-δ 0 - 4*κ 1 - κ 2, 2*κ 3; 2*κ 2, -δ 1 - 4*κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![0, 0], ![2, 0], ![1, 0], ![0, 2]] : Fin 4 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 0]] κ δ).det = (16 * (κ 1) * (κ 3) + 4 * (κ 1) * (δ 1) + (κ 2) * (δ 1) + 4 * (κ 3) * (δ 0) + (δ 0) * (δ 1)) := by
    rw [hM]; simp [Matrix.det_fin_two_of]; ring
  have hQ : 0 < 16 * (κ 1) * (κ 3) + 4 * (κ 1) * (δ 1) + (κ 2) * (δ 1) + 4 * (κ 3) * (δ 0) + (δ 0) * (δ 1) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_5 (k : Fin 4 → ℝ) (u d : Fin 2 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 2 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![0, 0], ![2, 0], ![1, 0], ![0, 2]] : Fin 4 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![1, 0]] k u d x = field ![![0, 0], ![2, 0], ![1, 0], ![0, 2]] ![![2, 0], ![0, 0], ![0, 2], ![1, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_5) k u d hk hd x y hx hy hxy

theorem det_6 (κ : Fin 4 → ℝ) (δ : Fin 2 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![0, 0], ![2, 0], ![2, 0], ![0, 1]] : Fin 4 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![2, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1;
  have hM : M (![![0, 0], ![2, 0], ![2, 0], ![0, 1]] : Fin 4 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![2, 0]] κ δ = !![-δ 0 - 4*κ 1 - 4*κ 2, 2*κ 3; 2*κ 2, -δ 1 - κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![0, 0], ![2, 0], ![2, 0], ![0, 1]] : Fin 4 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![2, 0]] κ δ).det = (4 * (κ 1) * (κ 3) + 4 * (κ 1) * (δ 1) + 4 * (κ 2) * (δ 1) + (κ 3) * (δ 0) + (δ 0) * (δ 1)) := by
    rw [hM]; simp [Matrix.det_fin_two_of]; ring
  have hQ : 0 < 4 * (κ 1) * (κ 3) + 4 * (κ 1) * (δ 1) + 4 * (κ 2) * (δ 1) + (κ 3) * (δ 0) + (δ 0) * (δ 1) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_6 (k : Fin 4 → ℝ) (u d : Fin 2 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 2 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![0, 0], ![2, 0], ![2, 0], ![0, 1]] : Fin 4 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![2, 0]] k u d x = field ![![0, 0], ![2, 0], ![2, 0], ![0, 1]] ![![2, 0], ![0, 0], ![0, 1], ![2, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_6) k u d hk hd x y hx hy hxy

theorem det_7 (κ : Fin 4 → ℝ) (δ : Fin 2 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![0, 0], ![2, 0], ![1, 1], ![0, 1]] : Fin 4 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![1, 1]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1;
  have hM : M (![![0, 0], ![2, 0], ![1, 1], ![0, 1]] : Fin 4 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![1, 1]] κ δ = !![-δ 0 - 4*κ 1 - κ 2, -κ 2 + κ 3; 0, -δ 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![0, 0], ![2, 0], ![1, 1], ![0, 1]] : Fin 4 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![1, 1]] κ δ).det = (4 * (κ 1) * (δ 1) + (κ 2) * (δ 1) + (δ 0) * (δ 1)) := by
    rw [hM]; simp [Matrix.det_fin_two_of]; ring
  have hQ : 0 < 4 * (κ 1) * (δ 1) + (κ 2) * (δ 1) + (δ 0) * (δ 1) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_7 (k : Fin 4 → ℝ) (u d : Fin 2 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 2 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![0, 0], ![2, 0], ![1, 1], ![0, 1]] : Fin 4 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 1], ![1, 1]] k u d x = field ![![0, 0], ![2, 0], ![1, 1], ![0, 1]] ![![2, 0], ![0, 0], ![0, 1], ![1, 1]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_7) k u d hk hd x y hx hy hxy

theorem det_10 (κ : Fin 4 → ℝ) (δ : Fin 2 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![0, 0], ![2, 0], ![2, 0], ![0, 2]] : Fin 4 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![2, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1;
  have hM : M (![![0, 0], ![2, 0], ![2, 0], ![0, 2]] : Fin 4 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![2, 0]] κ δ = !![-δ 0 - 4*κ 1 - 4*κ 2, 4*κ 3; 4*κ 2, -δ 1 - 4*κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![0, 0], ![2, 0], ![2, 0], ![0, 2]] : Fin 4 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![2, 0]] κ δ).det = (16 * (κ 1) * (κ 3) + 4 * (κ 1) * (δ 1) + 4 * (κ 2) * (δ 1) + 4 * (κ 3) * (δ 0) + (δ 0) * (δ 1)) := by
    rw [hM]; simp [Matrix.det_fin_two_of]; ring
  have hQ : 0 < 16 * (κ 1) * (κ 3) + 4 * (κ 1) * (δ 1) + 4 * (κ 2) * (δ 1) + 4 * (κ 3) * (δ 0) + (δ 0) * (δ 1) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_10 (k : Fin 4 → ℝ) (u d : Fin 2 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 2 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![0, 0], ![2, 0], ![2, 0], ![0, 2]] : Fin 4 → Fin 2 → ℕ) ![![2, 0], ![0, 0], ![0, 2], ![2, 0]] k u d x = field ![![0, 0], ![2, 0], ![2, 0], ![0, 2]] ![![2, 0], ![0, 0], ![0, 2], ![2, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_10) k u d hk hd x y hx hy hxy

theorem det_12 (κ : Fin 4 → ℝ) (δ : Fin 2 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![0, 0], ![1, 1], ![1, 0], ![0, 1]] : Fin 4 → Fin 2 → ℕ) ![![1, 1], ![0, 0], ![0, 1], ![1, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1;
  have hM : M (![![0, 0], ![1, 1], ![1, 0], ![0, 1]] : Fin 4 → Fin 2 → ℕ) ![![1, 1], ![0, 0], ![0, 1], ![1, 0]] κ δ = !![-δ 0 - κ 1 - κ 2, -κ 1 + κ 3; -κ 1 + κ 2, -δ 1 - κ 1 - κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![0, 0], ![1, 1], ![1, 0], ![0, 1]] : Fin 4 → Fin 2 → ℕ) ![![1, 1], ![0, 0], ![0, 1], ![1, 0]] κ δ).det = (2 * (κ 1) * (κ 2) + 2 * (κ 1) * (κ 3) + (κ 1) * (δ 0) + (κ 1) * (δ 1) + (κ 2) * (δ 1) + (κ 3) * (δ 0) + (δ 0) * (δ 1)) := by
    rw [hM]; simp [Matrix.det_fin_two_of]; ring
  have hQ : 0 < 2 * (κ 1) * (κ 2) + 2 * (κ 1) * (κ 3) + (κ 1) * (δ 0) + (κ 1) * (δ 1) + (κ 2) * (δ 1) + (κ 3) * (δ 0) + (δ 0) * (δ 1) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_12 (k : Fin 4 → ℝ) (u d : Fin 2 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 2 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![0, 0], ![1, 1], ![1, 0], ![0, 1]] : Fin 4 → Fin 2 → ℕ) ![![1, 1], ![0, 0], ![0, 1], ![1, 0]] k u d x = field ![![0, 0], ![1, 1], ![1, 0], ![0, 1]] ![![1, 1], ![0, 0], ![0, 1], ![1, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_12) k u d hk hd x y hx hy hxy

theorem det_14 (κ : Fin 4 → ℝ) (δ : Fin 2 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![0, 0], ![1, 1], ![1, 0], ![1, 1]] : Fin 4 → Fin 2 → ℕ) ![![1, 1], ![0, 0], ![1, 1], ![1, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1;
  have hM : M (![![0, 0], ![1, 1], ![1, 0], ![1, 1]] : Fin 4 → Fin 2 → ℕ) ![![1, 1], ![0, 0], ![1, 1], ![1, 0]] κ δ = !![-δ 0 - κ 1, -κ 1; -κ 1 + κ 2 - κ 3, -δ 1 - κ 1 - κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![0, 0], ![1, 1], ![1, 0], ![1, 1]] : Fin 4 → Fin 2 → ℕ) ![![1, 1], ![0, 0], ![1, 1], ![1, 0]] κ δ).det = ((κ 1) * (κ 2) + (κ 1) * (δ 0) + (κ 1) * (δ 1) + (κ 3) * (δ 0) + (δ 0) * (δ 1)) := by
    rw [hM]; simp [Matrix.det_fin_two_of]; ring
  have hQ : 0 < (κ 1) * (κ 2) + (κ 1) * (δ 0) + (κ 1) * (δ 1) + (κ 3) * (δ 0) + (δ 0) * (δ 1) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_14 (k : Fin 4 → ℝ) (u d : Fin 2 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 2 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![0, 0], ![1, 1], ![1, 0], ![1, 1]] : Fin 4 → Fin 2 → ℕ) ![![1, 1], ![0, 0], ![1, 1], ![1, 0]] k u d x = field ![![0, 0], ![1, 1], ![1, 0], ![1, 1]] ![![1, 1], ![0, 0], ![1, 1], ![1, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_14) k u d hk hd x y hx hy hxy

theorem det_15 (κ : Fin 4 → ℝ) (δ : Fin 2 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![0, 0], ![1, 1], ![1, 0], ![0, 2]] : Fin 4 → Fin 2 → ℕ) ![![1, 1], ![0, 0], ![0, 2], ![1, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1;
  have hM : M (![![0, 0], ![1, 1], ![1, 0], ![0, 2]] : Fin 4 → Fin 2 → ℕ) ![![1, 1], ![0, 0], ![0, 2], ![1, 0]] κ δ = !![-δ 0 - κ 1 - κ 2, -κ 1 + 2*κ 3; -κ 1 + 2*κ 2, -δ 1 - κ 1 - 4*κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![0, 0], ![1, 1], ![1, 0], ![0, 2]] : Fin 4 → Fin 2 → ℕ) ![![1, 1], ![0, 0], ![0, 2], ![1, 0]] κ δ).det = (3 * (κ 1) * (κ 2) + 6 * (κ 1) * (κ 3) + (κ 1) * (δ 0) + (κ 1) * (δ 1) + (κ 2) * (δ 1) + 4 * (κ 3) * (δ 0) + (δ 0) * (δ 1)) := by
    rw [hM]; simp [Matrix.det_fin_two_of]; ring
  have hQ : 0 < 3 * (κ 1) * (κ 2) + 6 * (κ 1) * (κ 3) + (κ 1) * (δ 0) + (κ 1) * (δ 1) + (κ 2) * (δ 1) + 4 * (κ 3) * (δ 0) + (δ 0) * (δ 1) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_15 (k : Fin 4 → ℝ) (u d : Fin 2 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 2 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![0, 0], ![1, 1], ![1, 0], ![0, 2]] : Fin 4 → Fin 2 → ℕ) ![![1, 1], ![0, 0], ![0, 2], ![1, 0]] k u d x = field ![![0, 0], ![1, 1], ![1, 0], ![0, 2]] ![![1, 1], ![0, 0], ![0, 2], ![1, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_15) k u d hk hd x y hx hy hxy

theorem det_17 (κ : Fin 4 → ℝ) (δ : Fin 2 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![0, 0], ![1, 1], ![2, 0], ![0, 2]] : Fin 4 → Fin 2 → ℕ) ![![1, 1], ![0, 0], ![0, 2], ![2, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1;
  have hM : M (![![0, 0], ![1, 1], ![2, 0], ![0, 2]] : Fin 4 → Fin 2 → ℕ) ![![1, 1], ![0, 0], ![0, 2], ![2, 0]] κ δ = !![-δ 0 - κ 1 - 4*κ 2, -κ 1 + 4*κ 3; -κ 1 + 4*κ 2, -δ 1 - κ 1 - 4*κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![0, 0], ![1, 1], ![2, 0], ![0, 2]] : Fin 4 → Fin 2 → ℕ) ![![1, 1], ![0, 0], ![0, 2], ![2, 0]] κ δ).det = (8 * (κ 1) * (κ 2) + 8 * (κ 1) * (κ 3) + (κ 1) * (δ 0) + (κ 1) * (δ 1) + 4 * (κ 2) * (δ 1) + 4 * (κ 3) * (δ 0) + (δ 0) * (δ 1)) := by
    rw [hM]; simp [Matrix.det_fin_two_of]; ring
  have hQ : 0 < 8 * (κ 1) * (κ 2) + 8 * (κ 1) * (κ 3) + (κ 1) * (δ 0) + (κ 1) * (δ 1) + 4 * (κ 2) * (δ 1) + 4 * (κ 3) * (δ 0) + (δ 0) * (δ 1) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_17 (k : Fin 4 → ℝ) (u d : Fin 2 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 2 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![0, 0], ![1, 1], ![2, 0], ![0, 2]] : Fin 4 → Fin 2 → ℕ) ![![1, 1], ![0, 0], ![0, 2], ![2, 0]] k u d x = field ![![0, 0], ![1, 1], ![2, 0], ![0, 2]] ![![1, 1], ![0, 0], ![0, 2], ![2, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_17) k u d hk hd x y hx hy hxy

theorem det_22 (κ : Fin 4 → ℝ) (δ : Fin 2 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![1, 0], ![0, 1], ![2, 0], ![0, 2]] : Fin 4 → Fin 2 → ℕ) ![![0, 1], ![1, 0], ![0, 2], ![2, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1;
  have hM : M (![![1, 0], ![0, 1], ![2, 0], ![0, 2]] : Fin 4 → Fin 2 → ℕ) ![![0, 1], ![1, 0], ![0, 2], ![2, 0]] κ δ = !![-δ 0 - κ 0 - 4*κ 2, κ 1 + 4*κ 3; κ 0 + 4*κ 2, -δ 1 - κ 1 - 4*κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![1, 0], ![0, 1], ![2, 0], ![0, 2]] : Fin 4 → Fin 2 → ℕ) ![![0, 1], ![1, 0], ![0, 2], ![2, 0]] κ δ).det = ((κ 0) * (δ 1) + (κ 1) * (δ 0) + 4 * (κ 2) * (δ 1) + 4 * (κ 3) * (δ 0) + (δ 0) * (δ 1)) := by
    rw [hM]; simp [Matrix.det_fin_two_of]; ring
  have hQ : 0 < (κ 0) * (δ 1) + (κ 1) * (δ 0) + 4 * (κ 2) * (δ 1) + 4 * (κ 3) * (δ 0) + (δ 0) * (δ 1) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_22 (k : Fin 4 → ℝ) (u d : Fin 2 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 2 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![1, 0], ![0, 1], ![2, 0], ![0, 2]] : Fin 4 → Fin 2 → ℕ) ![![0, 1], ![1, 0], ![0, 2], ![2, 0]] k u d x = field ![![1, 0], ![0, 1], ![2, 0], ![0, 2]] ![![0, 1], ![1, 0], ![0, 2], ![2, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_22) k u d hk hd x y hx hy hxy

theorem det_43 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![0, 0, 0], ![2, 0, 0], ![0, 0, 0], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 1, 1], ![0, 0, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![0, 0, 0], ![2, 0, 0], ![0, 0, 0], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 1, 1], ![0, 0, 0]] κ δ = !![-δ 0 - 4*κ 1, 0, 0; 0, -δ 1 - κ 3, -κ 3; 0, -κ 3, -δ 2 - κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![0, 0, 0], ![2, 0, 0], ![0, 0, 0], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 1, 1], ![0, 0, 0]] κ δ).det = -(4 * (κ 1) * (κ 3) * (δ 1) + 4 * (κ 1) * (κ 3) * (δ 2) + 4 * (κ 1) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (κ 3) * (δ 0) * (δ 2) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < 4 * (κ 1) * (κ 3) * (δ 1) + 4 * (κ 1) * (κ 3) * (δ 2) + 4 * (κ 1) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (κ 3) * (δ 0) * (δ 2) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_43 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![0, 0, 0], ![2, 0, 0], ![0, 0, 0], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 1, 1], ![0, 0, 0]] k u d x = field ![![0, 0, 0], ![2, 0, 0], ![0, 0, 0], ![0, 1, 1]] ![![2, 0, 0], ![0, 0, 0], ![0, 1, 1], ![0, 0, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_43) k u d hk hd x y hx hy hxy

theorem det_44 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![0, 0, 0], ![2, 0, 0], ![1, 0, 0], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 1, 1], ![1, 0, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![0, 0, 0], ![2, 0, 0], ![1, 0, 0], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 1, 1], ![1, 0, 0]] κ δ = !![-δ 0 - 4*κ 1 - κ 2, κ 3, κ 3; κ 2, -δ 1 - κ 3, -κ 3; κ 2, -κ 3, -δ 2 - κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![0, 0, 0], ![2, 0, 0], ![1, 0, 0], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 1, 1], ![1, 0, 0]] κ δ).det = -(4 * (κ 1) * (κ 3) * (δ 1) + 4 * (κ 1) * (κ 3) * (δ 2) + 4 * (κ 1) * (δ 1) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (κ 3) * (δ 0) * (δ 2) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < 4 * (κ 1) * (κ 3) * (δ 1) + 4 * (κ 1) * (κ 3) * (δ 2) + 4 * (κ 1) * (δ 1) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (κ 3) * (δ 0) * (δ 2) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_44 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![0, 0, 0], ![2, 0, 0], ![1, 0, 0], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 1, 1], ![1, 0, 0]] k u d x = field ![![0, 0, 0], ![2, 0, 0], ![1, 0, 0], ![0, 1, 1]] ![![2, 0, 0], ![0, 0, 0], ![0, 1, 1], ![1, 0, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_44) k u d hk hd x y hx hy hxy

theorem det_45 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![0, 0, 0], ![2, 0, 0], ![0, 1, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 0, 1], ![0, 1, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![0, 0, 0], ![2, 0, 0], ![0, 1, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 0, 1], ![0, 1, 0]] κ δ = !![-δ 0 - 4*κ 1, 0, 0; 0, -δ 1 - κ 2, κ 3; 0, κ 2, -δ 2 - κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![0, 0, 0], ![2, 0, 0], ![0, 1, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 0, 1], ![0, 1, 0]] κ δ).det = -(4 * (κ 1) * (κ 2) * (δ 2) + 4 * (κ 1) * (κ 3) * (δ 1) + 4 * (κ 1) * (δ 1) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < 4 * (κ 1) * (κ 2) * (δ 2) + 4 * (κ 1) * (κ 3) * (δ 1) + 4 * (κ 1) * (δ 1) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_45 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![0, 0, 0], ![2, 0, 0], ![0, 1, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 0, 1], ![0, 1, 0]] k u d x = field ![![0, 0, 0], ![2, 0, 0], ![0, 1, 0], ![0, 0, 1]] ![![2, 0, 0], ![0, 0, 0], ![0, 0, 1], ![0, 1, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_45) k u d hk hd x y hx hy hxy

theorem det_46 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![0, 0, 0], ![2, 0, 0], ![1, 1, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 0, 1], ![1, 1, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![0, 0, 0], ![2, 0, 0], ![1, 1, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 0, 1], ![1, 1, 0]] κ δ = !![-δ 0 - 4*κ 1 - κ 2, -κ 2, κ 3; -κ 2, -δ 1 - κ 2, κ 3; κ 2, κ 2, -δ 2 - κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![0, 0, 0], ![2, 0, 0], ![1, 1, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 0, 1], ![1, 1, 0]] κ δ).det = -(4 * (κ 1) * (κ 2) * (δ 2) + 4 * (κ 1) * (κ 3) * (δ 1) + 4 * (κ 1) * (δ 1) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < 4 * (κ 1) * (κ 2) * (δ 2) + 4 * (κ 1) * (κ 3) * (δ 1) + 4 * (κ 1) * (δ 1) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_46 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![0, 0, 0], ![2, 0, 0], ![1, 1, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 0, 1], ![1, 1, 0]] k u d x = field ![![0, 0, 0], ![2, 0, 0], ![1, 1, 0], ![0, 0, 1]] ![![2, 0, 0], ![0, 0, 0], ![0, 0, 1], ![1, 1, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_46) k u d hk hd x y hx hy hxy

theorem det_47 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![0, 0, 0], ![2, 0, 0], ![0, 1, 0], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 1, 1], ![0, 1, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![0, 0, 0], ![2, 0, 0], ![0, 1, 0], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 1, 1], ![0, 1, 0]] κ δ = !![-δ 0 - 4*κ 1, 0, 0; 0, -δ 1, 0; 0, κ 2 - κ 3, -δ 2 - κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![0, 0, 0], ![2, 0, 0], ![0, 1, 0], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 1, 1], ![0, 1, 0]] κ δ).det = -(4 * (κ 1) * (κ 3) * (δ 1) + 4 * (κ 1) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < 4 * (κ 1) * (κ 3) * (δ 1) + 4 * (κ 1) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_47 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![0, 0, 0], ![2, 0, 0], ![0, 1, 0], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 1, 1], ![0, 1, 0]] k u d x = field ![![0, 0, 0], ![2, 0, 0], ![0, 1, 0], ![0, 1, 1]] ![![2, 0, 0], ![0, 0, 0], ![0, 1, 1], ![0, 1, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_47) k u d hk hd x y hx hy hxy

theorem det_48 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![0, 0, 0], ![2, 0, 0], ![0, 1, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 0, 2], ![0, 1, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![0, 0, 0], ![2, 0, 0], ![0, 1, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 0, 2], ![0, 1, 0]] κ δ = !![-δ 0 - 4*κ 1, 0, 0; 0, -δ 1 - κ 2, 2*κ 3; 0, 2*κ 2, -δ 2 - 4*κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![0, 0, 0], ![2, 0, 0], ![0, 1, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 0, 2], ![0, 1, 0]] κ δ).det = -(4 * (κ 1) * (κ 2) * (δ 2) + 16 * (κ 1) * (κ 3) * (δ 1) + 4 * (κ 1) * (δ 1) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < 4 * (κ 1) * (κ 2) * (δ 2) + 16 * (κ 1) * (κ 3) * (δ 1) + 4 * (κ 1) * (δ 1) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_48 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![0, 0, 0], ![2, 0, 0], ![0, 1, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 0, 2], ![0, 1, 0]] k u d x = field ![![0, 0, 0], ![2, 0, 0], ![0, 1, 0], ![0, 0, 2]] ![![2, 0, 0], ![0, 0, 0], ![0, 0, 2], ![0, 1, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_48) k u d hk hd x y hx hy hxy

theorem det_49 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![0, 0, 0], ![2, 0, 0], ![2, 0, 0], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 1, 1], ![2, 0, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![0, 0, 0], ![2, 0, 0], ![2, 0, 0], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 1, 1], ![2, 0, 0]] κ δ = !![-δ 0 - 4*κ 1 - 4*κ 2, 2*κ 3, 2*κ 3; 2*κ 2, -δ 1 - κ 3, -κ 3; 2*κ 2, -κ 3, -δ 2 - κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![0, 0, 0], ![2, 0, 0], ![2, 0, 0], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 1, 1], ![2, 0, 0]] κ δ).det = -(4 * (κ 1) * (κ 3) * (δ 1) + 4 * (κ 1) * (κ 3) * (δ 2) + 4 * (κ 1) * (δ 1) * (δ 2) + 4 * (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (κ 3) * (δ 0) * (δ 2) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < 4 * (κ 1) * (κ 3) * (δ 1) + 4 * (κ 1) * (κ 3) * (δ 2) + 4 * (κ 1) * (δ 1) * (δ 2) + 4 * (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (κ 3) * (δ 0) * (δ 2) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_49 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![0, 0, 0], ![2, 0, 0], ![2, 0, 0], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 1, 1], ![2, 0, 0]] k u d x = field ![![0, 0, 0], ![2, 0, 0], ![2, 0, 0], ![0, 1, 1]] ![![2, 0, 0], ![0, 0, 0], ![0, 1, 1], ![2, 0, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_49) k u d hk hd x y hx hy hxy

theorem det_50 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![0, 0, 0], ![2, 0, 0], ![1, 1, 0], ![1, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![1, 0, 1], ![1, 1, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![0, 0, 0], ![2, 0, 0], ![1, 1, 0], ![1, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![1, 0, 1], ![1, 1, 0]] κ δ = !![-δ 0 - 4*κ 1, 0, 0; -κ 2 + κ 3, -δ 1 - κ 2, κ 3; κ 2 - κ 3, κ 2, -δ 2 - κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![0, 0, 0], ![2, 0, 0], ![1, 1, 0], ![1, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![1, 0, 1], ![1, 1, 0]] κ δ).det = -(4 * (κ 1) * (κ 2) * (δ 2) + 4 * (κ 1) * (κ 3) * (δ 1) + 4 * (κ 1) * (δ 1) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < 4 * (κ 1) * (κ 2) * (δ 2) + 4 * (κ 1) * (κ 3) * (δ 1) + 4 * (κ 1) * (δ 1) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_50 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![0, 0, 0], ![2, 0, 0], ![1, 1, 0], ![1, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![1, 0, 1], ![1, 1, 0]] k u d x = field ![![0, 0, 0], ![2, 0, 0], ![1, 1, 0], ![1, 0, 1]] ![![2, 0, 0], ![0, 0, 0], ![1, 0, 1], ![1, 1, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_50) k u d hk hd x y hx hy hxy

theorem det_51 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![0, 0, 0], ![2, 0, 0], ![1, 1, 0], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 1, 1], ![1, 1, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![0, 0, 0], ![2, 0, 0], ![1, 1, 0], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 1, 1], ![1, 1, 0]] κ δ = !![-δ 0 - 4*κ 1 - κ 2, -κ 2 + κ 3, κ 3; 0, -δ 1, 0; κ 2, κ 2 - κ 3, -δ 2 - κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![0, 0, 0], ![2, 0, 0], ![1, 1, 0], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 1, 1], ![1, 1, 0]] κ δ).det = -(4 * (κ 1) * (κ 3) * (δ 1) + 4 * (κ 1) * (δ 1) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < 4 * (κ 1) * (κ 3) * (δ 1) + 4 * (κ 1) * (δ 1) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_51 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![0, 0, 0], ![2, 0, 0], ![1, 1, 0], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 1, 1], ![1, 1, 0]] k u d x = field ![![0, 0, 0], ![2, 0, 0], ![1, 1, 0], ![0, 1, 1]] ![![2, 0, 0], ![0, 0, 0], ![0, 1, 1], ![1, 1, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_51) k u d hk hd x y hx hy hxy

theorem det_52 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![0, 0, 0], ![2, 0, 0], ![1, 1, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 0, 2], ![1, 1, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![0, 0, 0], ![2, 0, 0], ![1, 1, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 0, 2], ![1, 1, 0]] κ δ = !![-δ 0 - 4*κ 1 - κ 2, -κ 2, 2*κ 3; -κ 2, -δ 1 - κ 2, 2*κ 3; 2*κ 2, 2*κ 2, -δ 2 - 4*κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![0, 0, 0], ![2, 0, 0], ![1, 1, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 0, 2], ![1, 1, 0]] κ δ).det = -(4 * (κ 1) * (κ 2) * (δ 2) + 16 * (κ 1) * (κ 3) * (δ 1) + 4 * (κ 1) * (δ 1) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < 4 * (κ 1) * (κ 2) * (δ 2) + 16 * (κ 1) * (κ 3) * (δ 1) + 4 * (κ 1) * (δ 1) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_52 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![0, 0, 0], ![2, 0, 0], ![1, 1, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 0, 2], ![1, 1, 0]] k u d x = field ![![0, 0, 0], ![2, 0, 0], ![1, 1, 0], ![0, 0, 2]] ![![2, 0, 0], ![0, 0, 0], ![0, 0, 2], ![1, 1, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_52) k u d hk hd x y hx hy hxy

theorem det_54 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![0, 0, 0], ![2, 0, 0], ![0, 2, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 0, 2], ![0, 2, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![0, 0, 0], ![2, 0, 0], ![0, 2, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 0, 2], ![0, 2, 0]] κ δ = !![-δ 0 - 4*κ 1, 0, 0; 0, -δ 1 - 4*κ 2, 4*κ 3; 0, 4*κ 2, -δ 2 - 4*κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![0, 0, 0], ![2, 0, 0], ![0, 2, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 0, 2], ![0, 2, 0]] κ δ).det = -(16 * (κ 1) * (κ 2) * (δ 2) + 16 * (κ 1) * (κ 3) * (δ 1) + 4 * (κ 1) * (δ 1) * (δ 2) + 4 * (κ 2) * (δ 0) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < 16 * (κ 1) * (κ 2) * (δ 2) + 16 * (κ 1) * (κ 3) * (δ 1) + 4 * (κ 1) * (δ 1) * (δ 2) + 4 * (κ 2) * (δ 0) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_54 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![0, 0, 0], ![2, 0, 0], ![0, 2, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![2, 0, 0], ![0, 0, 0], ![0, 0, 2], ![0, 2, 0]] k u d x = field ![![0, 0, 0], ![2, 0, 0], ![0, 2, 0], ![0, 0, 2]] ![![2, 0, 0], ![0, 0, 0], ![0, 0, 2], ![0, 2, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_54) k u d hk hd x y hx hy hxy

theorem det_55 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![0, 0, 0], ![1, 1, 0], ![0, 0, 0], ![1, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![1, 0, 1], ![0, 0, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![0, 0, 0], ![1, 1, 0], ![0, 0, 0], ![1, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![1, 0, 1], ![0, 0, 0]] κ δ = !![-δ 0 - κ 1 - κ 3, -κ 1, -κ 3; -κ 1, -δ 1 - κ 1, 0; -κ 3, 0, -δ 2 - κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![0, 0, 0], ![1, 1, 0], ![0, 0, 0], ![1, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![1, 0, 1], ![0, 0, 0]] κ δ).det = -((κ 1) * (κ 3) * (δ 0) + (κ 1) * (κ 3) * (δ 1) + (κ 1) * (κ 3) * (δ 2) + (κ 1) * (δ 0) * (δ 2) + (κ 1) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (κ 3) * (δ 1) * (δ 2) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < (κ 1) * (κ 3) * (δ 0) + (κ 1) * (κ 3) * (δ 1) + (κ 1) * (κ 3) * (δ 2) + (κ 1) * (δ 0) * (δ 2) + (κ 1) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (κ 3) * (δ 1) * (δ 2) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_55 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![0, 0, 0], ![1, 1, 0], ![0, 0, 0], ![1, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![1, 0, 1], ![0, 0, 0]] k u d x = field ![![0, 0, 0], ![1, 1, 0], ![0, 0, 0], ![1, 0, 1]] ![![1, 1, 0], ![0, 0, 0], ![1, 0, 1], ![0, 0, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_55) k u d hk hd x y hx hy hxy

theorem det_56 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![0, 0, 0], ![1, 1, 0], ![1, 0, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 0, 1], ![1, 0, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![0, 0, 0], ![1, 1, 0], ![1, 0, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 0, 1], ![1, 0, 0]] κ δ = !![-δ 0 - κ 1 - κ 2, -κ 1, κ 3; -κ 1, -δ 1 - κ 1, 0; κ 2, 0, -δ 2 - κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![0, 0, 0], ![1, 1, 0], ![1, 0, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 0, 1], ![1, 0, 0]] κ δ).det = -((κ 1) * (κ 2) * (δ 2) + (κ 1) * (κ 3) * (δ 0) + (κ 1) * (κ 3) * (δ 1) + (κ 1) * (δ 0) * (δ 2) + (κ 1) * (δ 1) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < (κ 1) * (κ 2) * (δ 2) + (κ 1) * (κ 3) * (δ 0) + (κ 1) * (κ 3) * (δ 1) + (κ 1) * (δ 0) * (δ 2) + (κ 1) * (δ 1) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_56 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![0, 0, 0], ![1, 1, 0], ![1, 0, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 0, 1], ![1, 0, 0]] k u d x = field ![![0, 0, 0], ![1, 1, 0], ![1, 0, 0], ![0, 0, 1]] ![![1, 1, 0], ![0, 0, 0], ![0, 0, 1], ![1, 0, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_56) k u d hk hd x y hx hy hxy

theorem det_57 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![0, 0, 0], ![1, 1, 0], ![1, 0, 0], ![1, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![1, 0, 1], ![1, 0, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![0, 0, 0], ![1, 1, 0], ![1, 0, 0], ![1, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![1, 0, 1], ![1, 0, 0]] κ δ = !![-δ 0 - κ 1, -κ 1, 0; -κ 1, -δ 1 - κ 1, 0; κ 2 - κ 3, 0, -δ 2 - κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![0, 0, 0], ![1, 1, 0], ![1, 0, 0], ![1, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![1, 0, 1], ![1, 0, 0]] κ δ).det = -((κ 1) * (κ 3) * (δ 0) + (κ 1) * (κ 3) * (δ 1) + (κ 1) * (δ 0) * (δ 2) + (κ 1) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < (κ 1) * (κ 3) * (δ 0) + (κ 1) * (κ 3) * (δ 1) + (κ 1) * (δ 0) * (δ 2) + (κ 1) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_57 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![0, 0, 0], ![1, 1, 0], ![1, 0, 0], ![1, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![1, 0, 1], ![1, 0, 0]] k u d x = field ![![0, 0, 0], ![1, 1, 0], ![1, 0, 0], ![1, 0, 1]] ![![1, 1, 0], ![0, 0, 0], ![1, 0, 1], ![1, 0, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_57) k u d hk hd x y hx hy hxy

theorem det_58 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![0, 0, 0], ![1, 1, 0], ![1, 0, 0], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 1, 1], ![1, 0, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![0, 0, 0], ![1, 1, 0], ![1, 0, 0], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 1, 1], ![1, 0, 0]] κ δ = !![-δ 0 - κ 1 - κ 2, -κ 1 + κ 3, κ 3; -κ 1 + κ 2, -δ 1 - κ 1 - κ 3, -κ 3; κ 2, -κ 3, -δ 2 - κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![0, 0, 0], ![1, 1, 0], ![1, 0, 0], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 1, 1], ![1, 0, 0]] κ δ).det = -(2 * (κ 1) * (κ 2) * (δ 2) + (κ 1) * (κ 3) * (δ 0) + (κ 1) * (κ 3) * (δ 1) + 2 * (κ 1) * (κ 3) * (δ 2) + (κ 1) * (δ 0) * (δ 2) + (κ 1) * (δ 1) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (κ 3) * (δ 0) * (δ 2) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < 2 * (κ 1) * (κ 2) * (δ 2) + (κ 1) * (κ 3) * (δ 0) + (κ 1) * (κ 3) * (δ 1) + 2 * (κ 1) * (κ 3) * (δ 2) + (κ 1) * (δ 0) * (δ 2) + (κ 1) * (δ 1) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (κ 3) * (δ 0) * (δ 2) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_58 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![0, 0, 0], ![1, 1, 0], ![1, 0, 0], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 1, 1], ![1, 0, 0]] k u d x = field ![![0, 0, 0], ![1, 1, 0], ![1, 0, 0], ![0, 1, 1]] ![![1, 1, 0], ![0, 0, 0], ![0, 1, 1], ![1, 0, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_58) k u d hk hd x y hx hy hxy

theorem det_59 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![0, 0, 0], ![1, 1, 0], ![1, 0, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 0, 2], ![1, 0, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![0, 0, 0], ![1, 1, 0], ![1, 0, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 0, 2], ![1, 0, 0]] κ δ = !![-δ 0 - κ 1 - κ 2, -κ 1, 2*κ 3; -κ 1, -δ 1 - κ 1, 0; 2*κ 2, 0, -δ 2 - 4*κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![0, 0, 0], ![1, 1, 0], ![1, 0, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 0, 2], ![1, 0, 0]] κ δ).det = -((κ 1) * (κ 2) * (δ 2) + 4 * (κ 1) * (κ 3) * (δ 0) + 4 * (κ 1) * (κ 3) * (δ 1) + (κ 1) * (δ 0) * (δ 2) + (κ 1) * (δ 1) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < (κ 1) * (κ 2) * (δ 2) + 4 * (κ 1) * (κ 3) * (δ 0) + 4 * (κ 1) * (κ 3) * (δ 1) + (κ 1) * (δ 0) * (δ 2) + (κ 1) * (δ 1) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_59 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![0, 0, 0], ![1, 1, 0], ![1, 0, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 0, 2], ![1, 0, 0]] k u d x = field ![![0, 0, 0], ![1, 1, 0], ![1, 0, 0], ![0, 0, 2]] ![![1, 1, 0], ![0, 0, 0], ![0, 0, 2], ![1, 0, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_59) k u d hk hd x y hx hy hxy

theorem det_60 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![0, 0, 0], ![1, 1, 0], ![2, 0, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 0, 1], ![2, 0, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![0, 0, 0], ![1, 1, 0], ![2, 0, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 0, 1], ![2, 0, 0]] κ δ = !![-δ 0 - κ 1 - 4*κ 2, -κ 1, 2*κ 3; -κ 1, -δ 1 - κ 1, 0; 2*κ 2, 0, -δ 2 - κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![0, 0, 0], ![1, 1, 0], ![2, 0, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 0, 1], ![2, 0, 0]] κ δ).det = -(4 * (κ 1) * (κ 2) * (δ 2) + (κ 1) * (κ 3) * (δ 0) + (κ 1) * (κ 3) * (δ 1) + (κ 1) * (δ 0) * (δ 2) + (κ 1) * (δ 1) * (δ 2) + 4 * (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < 4 * (κ 1) * (κ 2) * (δ 2) + (κ 1) * (κ 3) * (δ 0) + (κ 1) * (κ 3) * (δ 1) + (κ 1) * (δ 0) * (δ 2) + (κ 1) * (δ 1) * (δ 2) + 4 * (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_60 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![0, 0, 0], ![1, 1, 0], ![2, 0, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 0, 1], ![2, 0, 0]] k u d x = field ![![0, 0, 0], ![1, 1, 0], ![2, 0, 0], ![0, 0, 1]] ![![1, 1, 0], ![0, 0, 0], ![0, 0, 1], ![2, 0, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_60) k u d hk hd x y hx hy hxy

theorem det_61 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![0, 0, 0], ![1, 1, 0], ![1, 1, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 0, 1], ![1, 1, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![0, 0, 0], ![1, 1, 0], ![1, 1, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 0, 1], ![1, 1, 0]] κ δ = !![-δ 0 - κ 1 - κ 2, -κ 1 - κ 2, κ 3; -κ 1 - κ 2, -δ 1 - κ 1 - κ 2, κ 3; κ 2, κ 2, -δ 2 - κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![0, 0, 0], ![1, 1, 0], ![1, 1, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 0, 1], ![1, 1, 0]] κ δ).det = -((κ 1) * (κ 3) * (δ 0) + (κ 1) * (κ 3) * (δ 1) + (κ 1) * (δ 0) * (δ 2) + (κ 1) * (δ 1) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < (κ 1) * (κ 3) * (δ 0) + (κ 1) * (κ 3) * (δ 1) + (κ 1) * (δ 0) * (δ 2) + (κ 1) * (δ 1) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_61 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![0, 0, 0], ![1, 1, 0], ![1, 1, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 0, 1], ![1, 1, 0]] k u d x = field ![![0, 0, 0], ![1, 1, 0], ![1, 1, 0], ![0, 0, 1]] ![![1, 1, 0], ![0, 0, 0], ![0, 0, 1], ![1, 1, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_61) k u d hk hd x y hx hy hxy

theorem det_62 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![0, 0, 0], ![1, 1, 0], ![1, 0, 1], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 0, 1], ![1, 0, 1]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![0, 0, 0], ![1, 1, 0], ![1, 0, 1], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 0, 1], ![1, 0, 1]] κ δ = !![-δ 0 - κ 1 - κ 2, -κ 1, -κ 2 + κ 3; -κ 1, -δ 1 - κ 1, 0; 0, 0, -δ 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![0, 0, 0], ![1, 1, 0], ![1, 0, 1], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 0, 1], ![1, 0, 1]] κ δ).det = -((κ 1) * (κ 2) * (δ 2) + (κ 1) * (δ 0) * (δ 2) + (κ 1) * (δ 1) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < (κ 1) * (κ 2) * (δ 2) + (κ 1) * (δ 0) * (δ 2) + (κ 1) * (δ 1) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_62 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![0, 0, 0], ![1, 1, 0], ![1, 0, 1], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 0, 1], ![1, 0, 1]] k u d x = field ![![0, 0, 0], ![1, 1, 0], ![1, 0, 1], ![0, 0, 1]] ![![1, 1, 0], ![0, 0, 0], ![0, 0, 1], ![1, 0, 1]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_62) k u d hk hd x y hx hy hxy

theorem det_65 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![0, 0, 0], ![1, 1, 0], ![2, 0, 0], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 1, 1], ![2, 0, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![0, 0, 0], ![1, 1, 0], ![2, 0, 0], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 1, 1], ![2, 0, 0]] κ δ = !![-δ 0 - κ 1 - 4*κ 2, -κ 1 + 2*κ 3, 2*κ 3; -κ 1 + 2*κ 2, -δ 1 - κ 1 - κ 3, -κ 3; 2*κ 2, -κ 3, -δ 2 - κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![0, 0, 0], ![1, 1, 0], ![2, 0, 0], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 1, 1], ![2, 0, 0]] κ δ).det = -(6 * (κ 1) * (κ 2) * (δ 2) + (κ 1) * (κ 3) * (δ 0) + (κ 1) * (κ 3) * (δ 1) + 3 * (κ 1) * (κ 3) * (δ 2) + (κ 1) * (δ 0) * (δ 2) + (κ 1) * (δ 1) * (δ 2) + 4 * (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (κ 3) * (δ 0) * (δ 2) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < 6 * (κ 1) * (κ 2) * (δ 2) + (κ 1) * (κ 3) * (δ 0) + (κ 1) * (κ 3) * (δ 1) + 3 * (κ 1) * (κ 3) * (δ 2) + (κ 1) * (δ 0) * (δ 2) + (κ 1) * (δ 1) * (δ 2) + 4 * (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (κ 3) * (δ 0) * (δ 2) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_65 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![0, 0, 0], ![1, 1, 0], ![2, 0, 0], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 1, 1], ![2, 0, 0]] k u d x = field ![![0, 0, 0], ![1, 1, 0], ![2, 0, 0], ![0, 1, 1]] ![![1, 1, 0], ![0, 0, 0], ![0, 1, 1], ![2, 0, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_65) k u d hk hd x y hx hy hxy

theorem det_66 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![0, 0, 0], ![1, 1, 0], ![2, 0, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 0, 2], ![2, 0, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![0, 0, 0], ![1, 1, 0], ![2, 0, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 0, 2], ![2, 0, 0]] κ δ = !![-δ 0 - κ 1 - 4*κ 2, -κ 1, 4*κ 3; -κ 1, -δ 1 - κ 1, 0; 4*κ 2, 0, -δ 2 - 4*κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![0, 0, 0], ![1, 1, 0], ![2, 0, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 0, 2], ![2, 0, 0]] κ δ).det = -(4 * (κ 1) * (κ 2) * (δ 2) + 4 * (κ 1) * (κ 3) * (δ 0) + 4 * (κ 1) * (κ 3) * (δ 1) + (κ 1) * (δ 0) * (δ 2) + (κ 1) * (δ 1) * (δ 2) + 4 * (κ 2) * (δ 1) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < 4 * (κ 1) * (κ 2) * (δ 2) + 4 * (κ 1) * (κ 3) * (δ 0) + 4 * (κ 1) * (κ 3) * (δ 1) + (κ 1) * (δ 0) * (δ 2) + (κ 1) * (δ 1) * (δ 2) + 4 * (κ 2) * (δ 1) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_66 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![0, 0, 0], ![1, 1, 0], ![2, 0, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 0, 2], ![2, 0, 0]] k u d x = field ![![0, 0, 0], ![1, 1, 0], ![2, 0, 0], ![0, 0, 2]] ![![1, 1, 0], ![0, 0, 0], ![0, 0, 2], ![2, 0, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_66) k u d hk hd x y hx hy hxy

theorem det_67 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![0, 0, 0], ![1, 1, 0], ![1, 1, 0], ![1, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![1, 0, 1], ![1, 1, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![0, 0, 0], ![1, 1, 0], ![1, 1, 0], ![1, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![1, 0, 1], ![1, 1, 0]] κ δ = !![-δ 0 - κ 1, -κ 1, 0; -κ 1 - κ 2 + κ 3, -δ 1 - κ 1 - κ 2, κ 3; κ 2 - κ 3, κ 2, -δ 2 - κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![0, 0, 0], ![1, 1, 0], ![1, 1, 0], ![1, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![1, 0, 1], ![1, 1, 0]] κ δ).det = -((κ 1) * (κ 3) * (δ 0) + (κ 1) * (κ 3) * (δ 1) + (κ 1) * (κ 3) * (δ 2) + (κ 1) * (δ 0) * (δ 2) + (κ 1) * (δ 1) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < (κ 1) * (κ 3) * (δ 0) + (κ 1) * (κ 3) * (δ 1) + (κ 1) * (κ 3) * (δ 2) + (κ 1) * (δ 0) * (δ 2) + (κ 1) * (δ 1) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_67 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![0, 0, 0], ![1, 1, 0], ![1, 1, 0], ![1, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![1, 0, 1], ![1, 1, 0]] k u d x = field ![![0, 0, 0], ![1, 1, 0], ![1, 1, 0], ![1, 0, 1]] ![![1, 1, 0], ![0, 0, 0], ![1, 0, 1], ![1, 1, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_67) k u d hk hd x y hx hy hxy

theorem det_68 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![0, 0, 0], ![1, 1, 0], ![1, 1, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 0, 2], ![1, 1, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![0, 0, 0], ![1, 1, 0], ![1, 1, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 0, 2], ![1, 1, 0]] κ δ = !![-δ 0 - κ 1 - κ 2, -κ 1 - κ 2, 2*κ 3; -κ 1 - κ 2, -δ 1 - κ 1 - κ 2, 2*κ 3; 2*κ 2, 2*κ 2, -δ 2 - 4*κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![0, 0, 0], ![1, 1, 0], ![1, 1, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 0, 2], ![1, 1, 0]] κ δ).det = -(4 * (κ 1) * (κ 3) * (δ 0) + 4 * (κ 1) * (κ 3) * (δ 1) + (κ 1) * (δ 0) * (δ 2) + (κ 1) * (δ 1) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < 4 * (κ 1) * (κ 3) * (δ 0) + 4 * (κ 1) * (κ 3) * (δ 1) + (κ 1) * (δ 0) * (δ 2) + (κ 1) * (δ 1) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_68 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![0, 0, 0], ![1, 1, 0], ![1, 1, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 0, 2], ![1, 1, 0]] k u d x = field ![![0, 0, 0], ![1, 1, 0], ![1, 1, 0], ![0, 0, 2]] ![![1, 1, 0], ![0, 0, 0], ![0, 0, 2], ![1, 1, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_68) k u d hk hd x y hx hy hxy

theorem det_69 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![0, 0, 0], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 1, 1], ![1, 0, 1]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![0, 0, 0], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 1, 1], ![1, 0, 1]] κ δ = !![-δ 0 - κ 1 - κ 2, -κ 1 + κ 3, -κ 2 + κ 3; -κ 1 + κ 2, -δ 1 - κ 1 - κ 3, κ 2 - κ 3; 0, 0, -δ 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![0, 0, 0], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 1, 1], ![1, 0, 1]] κ δ).det = -(2 * (κ 1) * (κ 2) * (δ 2) + 2 * (κ 1) * (κ 3) * (δ 2) + (κ 1) * (δ 0) * (δ 2) + (κ 1) * (δ 1) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 2) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < 2 * (κ 1) * (κ 2) * (δ 2) + 2 * (κ 1) * (κ 3) * (δ 2) + (κ 1) * (δ 0) * (δ 2) + (κ 1) * (δ 1) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 2) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_69 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![0, 0, 0], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![0, 0, 0], ![0, 1, 1], ![1, 0, 1]] k u d x = field ![![0, 0, 0], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]] ![![1, 1, 0], ![0, 0, 0], ![0, 1, 1], ![1, 0, 1]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_69) k u d hk hd x y hx hy hxy

theorem det_71 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![1, 0, 0], ![0, 1, 0], ![1, 0, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1], ![1, 0, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![1, 0, 0], ![0, 1, 0], ![1, 0, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1], ![1, 0, 0]] κ δ = !![-δ 0 - κ 0 - κ 2, κ 1, κ 3; κ 0, -δ 1 - κ 1, 0; κ 2, 0, -δ 2 - κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![1, 0, 0], ![0, 1, 0], ![1, 0, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1], ![1, 0, 0]] κ δ).det = -((κ 0) * (κ 3) * (δ 1) + (κ 0) * (δ 1) * (δ 2) + (κ 1) * (κ 2) * (δ 2) + (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < (κ 0) * (κ 3) * (δ 1) + (κ 0) * (δ 1) * (δ 2) + (κ 1) * (κ 2) * (δ 2) + (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_71 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![1, 0, 0], ![0, 1, 0], ![1, 0, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1], ![1, 0, 0]] k u d x = field ![![1, 0, 0], ![0, 1, 0], ![1, 0, 0], ![0, 0, 1]] ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1], ![1, 0, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_71) k u d hk hd x y hx hy hxy

theorem det_72 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![1, 0, 0], ![1, 1, 0], ![1, 0, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1], ![1, 0, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![1, 0, 0], ![1, 1, 0], ![1, 0, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1], ![1, 0, 0]] κ δ = !![-δ 0 - κ 2, 0, κ 3; κ 0 - κ 1, -δ 1 - κ 1, 0; κ 2, 0, -δ 2 - κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![1, 0, 0], ![1, 1, 0], ![1, 0, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1], ![1, 0, 0]] κ δ).det = -((κ 1) * (κ 2) * (δ 2) + (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < (κ 1) * (κ 2) * (δ 2) + (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_72 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![1, 0, 0], ![1, 1, 0], ![1, 0, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1], ![1, 0, 0]] k u d x = field ![![1, 0, 0], ![1, 1, 0], ![1, 0, 0], ![0, 0, 1]] ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1], ![1, 0, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_72) k u d hk hd x y hx hy hxy

theorem det_73 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![1, 0, 0], ![0, 1, 0], ![1, 0, 0], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 0], ![1, 0, 0], ![0, 1, 1], ![1, 0, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![1, 0, 0], ![0, 1, 0], ![1, 0, 0], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 0], ![1, 0, 0], ![0, 1, 1], ![1, 0, 0]] κ δ = !![-δ 0 - κ 0 - κ 2, κ 1 + κ 3, κ 3; κ 0 + κ 2, -δ 1 - κ 1 - κ 3, -κ 3; κ 2, -κ 3, -δ 2 - κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![1, 0, 0], ![0, 1, 0], ![1, 0, 0], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 0], ![1, 0, 0], ![0, 1, 1], ![1, 0, 0]] κ δ).det = -((κ 0) * (κ 3) * (δ 1) + (κ 0) * (δ 1) * (δ 2) + (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (κ 3) * (δ 0) * (δ 2) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < (κ 0) * (κ 3) * (δ 1) + (κ 0) * (δ 1) * (δ 2) + (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (κ 3) * (δ 0) * (δ 2) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_73 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![1, 0, 0], ![0, 1, 0], ![1, 0, 0], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 0], ![1, 0, 0], ![0, 1, 1], ![1, 0, 0]] k u d x = field ![![1, 0, 0], ![0, 1, 0], ![1, 0, 0], ![0, 1, 1]] ![![0, 1, 0], ![1, 0, 0], ![0, 1, 1], ![1, 0, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_73) k u d hk hd x y hx hy hxy

theorem det_74 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![1, 0, 0], ![0, 1, 0], ![1, 0, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 0], ![1, 0, 0], ![0, 0, 2], ![1, 0, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![1, 0, 0], ![0, 1, 0], ![1, 0, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 0], ![1, 0, 0], ![0, 0, 2], ![1, 0, 0]] κ δ = !![-δ 0 - κ 0 - κ 2, κ 1, 2*κ 3; κ 0, -δ 1 - κ 1, 0; 2*κ 2, 0, -δ 2 - 4*κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![1, 0, 0], ![0, 1, 0], ![1, 0, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 0], ![1, 0, 0], ![0, 0, 2], ![1, 0, 0]] κ δ).det = -(4 * (κ 0) * (κ 3) * (δ 1) + (κ 0) * (δ 1) * (δ 2) + (κ 1) * (κ 2) * (δ 2) + 4 * (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < 4 * (κ 0) * (κ 3) * (δ 1) + (κ 0) * (δ 1) * (δ 2) + (κ 1) * (κ 2) * (δ 2) + 4 * (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_74 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![1, 0, 0], ![0, 1, 0], ![1, 0, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 0], ![1, 0, 0], ![0, 0, 2], ![1, 0, 0]] k u d x = field ![![1, 0, 0], ![0, 1, 0], ![1, 0, 0], ![0, 0, 2]] ![![0, 1, 0], ![1, 0, 0], ![0, 0, 2], ![1, 0, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_74) k u d hk hd x y hx hy hxy

theorem det_75 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![1, 0, 0], ![0, 1, 0], ![2, 0, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1], ![2, 0, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![1, 0, 0], ![0, 1, 0], ![2, 0, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1], ![2, 0, 0]] κ δ = !![-δ 0 - κ 0 - 4*κ 2, κ 1, 2*κ 3; κ 0, -δ 1 - κ 1, 0; 2*κ 2, 0, -δ 2 - κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![1, 0, 0], ![0, 1, 0], ![2, 0, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1], ![2, 0, 0]] κ δ).det = -((κ 0) * (κ 3) * (δ 1) + (κ 0) * (δ 1) * (δ 2) + 4 * (κ 1) * (κ 2) * (δ 2) + (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 2) + 4 * (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < (κ 0) * (κ 3) * (δ 1) + (κ 0) * (δ 1) * (δ 2) + 4 * (κ 1) * (κ 2) * (δ 2) + (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 2) + 4 * (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_75 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![1, 0, 0], ![0, 1, 0], ![2, 0, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1], ![2, 0, 0]] k u d x = field ![![1, 0, 0], ![0, 1, 0], ![2, 0, 0], ![0, 0, 1]] ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1], ![2, 0, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_75) k u d hk hd x y hx hy hxy

theorem det_76 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![1, 0, 0], ![0, 1, 0], ![1, 1, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1], ![1, 1, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![1, 0, 0], ![0, 1, 0], ![1, 1, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1], ![1, 1, 0]] κ δ = !![-δ 0 - κ 0 - κ 2, κ 1 - κ 2, κ 3; κ 0 - κ 2, -δ 1 - κ 1 - κ 2, κ 3; κ 2, κ 2, -δ 2 - κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![1, 0, 0], ![0, 1, 0], ![1, 1, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1], ![1, 1, 0]] κ δ).det = -(2 * (κ 0) * (κ 2) * (δ 2) + (κ 0) * (κ 3) * (δ 1) + (κ 0) * (δ 1) * (δ 2) + 2 * (κ 1) * (κ 2) * (δ 2) + (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < 2 * (κ 0) * (κ 2) * (δ 2) + (κ 0) * (κ 3) * (δ 1) + (κ 0) * (δ 1) * (δ 2) + 2 * (κ 1) * (κ 2) * (δ 2) + (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_76 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![1, 0, 0], ![0, 1, 0], ![1, 1, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1], ![1, 1, 0]] k u d x = field ![![1, 0, 0], ![0, 1, 0], ![1, 1, 0], ![0, 0, 1]] ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1], ![1, 1, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_76) k u d hk hd x y hx hy hxy

theorem det_77 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![1, 0, 0], ![1, 1, 0], ![0, 1, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1], ![0, 1, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![1, 0, 0], ![1, 1, 0], ![0, 1, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1], ![0, 1, 0]] κ δ = !![-δ 0, 0, 0; κ 0 - κ 1, -δ 1 - κ 1 - κ 2, κ 3; 0, κ 2, -δ 2 - κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![1, 0, 0], ![1, 1, 0], ![0, 1, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1], ![0, 1, 0]] κ δ).det = -((κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_77 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![1, 0, 0], ![1, 1, 0], ![0, 1, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1], ![0, 1, 0]] k u d x = field ![![1, 0, 0], ![1, 1, 0], ![0, 1, 0], ![0, 0, 1]] ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1], ![0, 1, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_77) k u d hk hd x y hx hy hxy

theorem det_81 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![1, 0, 0], ![0, 1, 0], ![2, 0, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 0], ![1, 0, 0], ![0, 0, 2], ![2, 0, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![1, 0, 0], ![0, 1, 0], ![2, 0, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 0], ![1, 0, 0], ![0, 0, 2], ![2, 0, 0]] κ δ = !![-δ 0 - κ 0 - 4*κ 2, κ 1, 4*κ 3; κ 0, -δ 1 - κ 1, 0; 4*κ 2, 0, -δ 2 - 4*κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![1, 0, 0], ![0, 1, 0], ![2, 0, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 0], ![1, 0, 0], ![0, 0, 2], ![2, 0, 0]] κ δ).det = -(4 * (κ 0) * (κ 3) * (δ 1) + (κ 0) * (δ 1) * (δ 2) + 4 * (κ 1) * (κ 2) * (δ 2) + 4 * (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 2) + 4 * (κ 2) * (δ 1) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < 4 * (κ 0) * (κ 3) * (δ 1) + (κ 0) * (δ 1) * (δ 2) + 4 * (κ 1) * (κ 2) * (δ 2) + 4 * (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 2) + 4 * (κ 2) * (δ 1) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_81 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![1, 0, 0], ![0, 1, 0], ![2, 0, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 0], ![1, 0, 0], ![0, 0, 2], ![2, 0, 0]] k u d x = field ![![1, 0, 0], ![0, 1, 0], ![2, 0, 0], ![0, 0, 2]] ![![0, 1, 0], ![1, 0, 0], ![0, 0, 2], ![2, 0, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_81) k u d hk hd x y hx hy hxy

theorem det_83 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![1, 0, 0], ![0, 1, 0], ![1, 1, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 0], ![1, 0, 0], ![0, 0, 2], ![1, 1, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![1, 0, 0], ![0, 1, 0], ![1, 1, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 0], ![1, 0, 0], ![0, 0, 2], ![1, 1, 0]] κ δ = !![-δ 0 - κ 0 - κ 2, κ 1 - κ 2, 2*κ 3; κ 0 - κ 2, -δ 1 - κ 1 - κ 2, 2*κ 3; 2*κ 2, 2*κ 2, -δ 2 - 4*κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![1, 0, 0], ![0, 1, 0], ![1, 1, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 0], ![1, 0, 0], ![0, 0, 2], ![1, 1, 0]] κ δ).det = -(2 * (κ 0) * (κ 2) * (δ 2) + 4 * (κ 0) * (κ 3) * (δ 1) + (κ 0) * (δ 1) * (δ 2) + 2 * (κ 1) * (κ 2) * (δ 2) + 4 * (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < 2 * (κ 0) * (κ 2) * (δ 2) + 4 * (κ 0) * (κ 3) * (δ 1) + (κ 0) * (δ 1) * (δ 2) + 2 * (κ 1) * (κ 2) * (δ 2) + 4 * (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_83 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![1, 0, 0], ![0, 1, 0], ![1, 1, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 0], ![1, 0, 0], ![0, 0, 2], ![1, 1, 0]] k u d x = field ![![1, 0, 0], ![0, 1, 0], ![1, 1, 0], ![0, 0, 2]] ![![0, 1, 0], ![1, 0, 0], ![0, 0, 2], ![1, 1, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_83) k u d hk hd x y hx hy hxy

theorem det_84 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![1, 0, 0], ![0, 1, 0], ![1, 0, 1], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 0], ![1, 0, 0], ![0, 1, 1], ![1, 0, 1]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![1, 0, 0], ![0, 1, 0], ![1, 0, 1], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 0], ![1, 0, 0], ![0, 1, 1], ![1, 0, 1]] κ δ = !![-δ 0 - κ 0 - κ 2, κ 1 + κ 3, -κ 2 + κ 3; κ 0 + κ 2, -δ 1 - κ 1 - κ 3, κ 2 - κ 3; 0, 0, -δ 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![1, 0, 0], ![0, 1, 0], ![1, 0, 1], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 0], ![1, 0, 0], ![0, 1, 1], ![1, 0, 1]] κ δ).det = -((κ 0) * (δ 1) * (δ 2) + (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 2) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < (κ 0) * (δ 1) * (δ 2) + (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 2) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_84 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![1, 0, 0], ![0, 1, 0], ![1, 0, 1], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 0], ![1, 0, 0], ![0, 1, 1], ![1, 0, 1]] k u d x = field ![![1, 0, 0], ![0, 1, 0], ![1, 0, 1], ![0, 1, 1]] ![![0, 1, 0], ![1, 0, 0], ![0, 1, 1], ![1, 0, 1]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_84) k u d hk hd x y hx hy hxy

theorem det_96 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![1, 0, 0], ![1, 1, 0], ![1, 0, 0], ![1, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 0, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![1, 0, 0], ![1, 1, 0], ![1, 0, 0], ![1, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 0, 0]] κ δ = !![-δ 0, 0, 0; κ 0 - κ 1, -δ 1 - κ 1, 0; κ 2 - κ 3, 0, -δ 2 - κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![1, 0, 0], ![1, 1, 0], ![1, 0, 0], ![1, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 0, 0]] κ δ).det = -((κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_96 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![1, 0, 0], ![1, 1, 0], ![1, 0, 0], ![1, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 0, 0]] k u d x = field ![![1, 0, 0], ![1, 1, 0], ![1, 0, 0], ![1, 0, 1]] ![![1, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 0, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_96) k u d hk hd x y hx hy hxy

theorem det_98 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![1, 0, 0], ![1, 1, 0], ![1, 0, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 2], ![1, 0, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![1, 0, 0], ![1, 1, 0], ![1, 0, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 2], ![1, 0, 0]] κ δ = !![-δ 0 - κ 2, 0, 2*κ 3; κ 0 - κ 1, -δ 1 - κ 1, 0; 2*κ 2, 0, -δ 2 - 4*κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![1, 0, 0], ![1, 1, 0], ![1, 0, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 2], ![1, 0, 0]] κ δ).det = -((κ 1) * (κ 2) * (δ 2) + 4 * (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < (κ 1) * (κ 2) * (δ 2) + 4 * (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_98 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![1, 0, 0], ![1, 1, 0], ![1, 0, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 2], ![1, 0, 0]] k u d x = field ![![1, 0, 0], ![1, 1, 0], ![1, 0, 0], ![0, 0, 2]] ![![1, 1, 0], ![1, 0, 0], ![0, 0, 2], ![1, 0, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_98) k u d hk hd x y hx hy hxy

theorem det_100 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![1, 0, 0], ![1, 1, 0], ![1, 0, 1], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1], ![1, 0, 1]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![1, 0, 0], ![1, 1, 0], ![1, 0, 1], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1], ![1, 0, 1]] κ δ = !![-δ 0 - κ 2, 0, -κ 2 + κ 3; κ 0 - κ 1, -δ 1 - κ 1, 0; 0, 0, -δ 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![1, 0, 0], ![1, 1, 0], ![1, 0, 1], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1], ![1, 0, 1]] κ δ).det = -((κ 1) * (κ 2) * (δ 2) + (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < (κ 1) * (κ 2) * (δ 2) + (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_100 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![1, 0, 0], ![1, 1, 0], ![1, 0, 1], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1], ![1, 0, 1]] k u d x = field ![![1, 0, 0], ![1, 1, 0], ![1, 0, 1], ![0, 0, 1]] ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1], ![1, 0, 1]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_100) k u d hk hd x y hx hy hxy

theorem det_101 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![1, 0, 0], ![1, 1, 0], ![0, 1, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 2], ![0, 1, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![1, 0, 0], ![1, 1, 0], ![0, 1, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 2], ![0, 1, 0]] κ δ = !![-δ 0, 0, 0; κ 0 - κ 1, -δ 1 - κ 1 - κ 2, 2*κ 3; 0, 2*κ 2, -δ 2 - 4*κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![1, 0, 0], ![1, 1, 0], ![0, 1, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 2], ![0, 1, 0]] κ δ).det = -(4 * (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < 4 * (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_101 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![1, 0, 0], ![1, 1, 0], ![0, 1, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 2], ![0, 1, 0]] k u d x = field ![![1, 0, 0], ![1, 1, 0], ![0, 1, 0], ![0, 0, 2]] ![![1, 1, 0], ![1, 0, 0], ![0, 0, 2], ![0, 1, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_101) k u d hk hd x y hx hy hxy

theorem det_102 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![1, 0, 0], ![1, 1, 0], ![2, 0, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1], ![2, 0, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![1, 0, 0], ![1, 1, 0], ![2, 0, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1], ![2, 0, 0]] κ δ = !![-δ 0 - 4*κ 2, 0, 2*κ 3; κ 0 - κ 1, -δ 1 - κ 1, 0; 2*κ 2, 0, -δ 2 - κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![1, 0, 0], ![1, 1, 0], ![2, 0, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1], ![2, 0, 0]] κ δ).det = -(4 * (κ 1) * (κ 2) * (δ 2) + (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 2) + 4 * (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < 4 * (κ 1) * (κ 2) * (δ 2) + (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 2) + 4 * (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_102 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![1, 0, 0], ![1, 1, 0], ![2, 0, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1], ![2, 0, 0]] k u d x = field ![![1, 0, 0], ![1, 1, 0], ![2, 0, 0], ![0, 0, 1]] ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1], ![2, 0, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_102) k u d hk hd x y hx hy hxy

theorem det_103 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![1, 0, 0], ![1, 1, 0], ![1, 1, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1], ![1, 1, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![1, 0, 0], ![1, 1, 0], ![1, 1, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1], ![1, 1, 0]] κ δ = !![-δ 0 - κ 2, -κ 2, κ 3; κ 0 - κ 1 - κ 2, -δ 1 - κ 1 - κ 2, κ 3; κ 2, κ 2, -δ 2 - κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![1, 0, 0], ![1, 1, 0], ![1, 1, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1], ![1, 1, 0]] κ δ).det = -((κ 0) * (κ 2) * (δ 2) + (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < (κ 0) * (κ 2) * (δ 2) + (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_103 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![1, 0, 0], ![1, 1, 0], ![1, 1, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1], ![1, 1, 0]] k u d x = field ![![1, 0, 0], ![1, 1, 0], ![1, 1, 0], ![0, 0, 1]] ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1], ![1, 1, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_103) k u d hk hd x y hx hy hxy

theorem det_104 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![1, 0, 0], ![1, 1, 0], ![0, 2, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1], ![0, 2, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![1, 0, 0], ![1, 1, 0], ![0, 2, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1], ![0, 2, 0]] κ δ = !![-δ 0, 0, 0; κ 0 - κ 1, -δ 1 - κ 1 - 4*κ 2, 2*κ 3; 0, 2*κ 2, -δ 2 - κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![1, 0, 0], ![1, 1, 0], ![0, 2, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1], ![0, 2, 0]] κ δ).det = -((κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 2) + 4 * (κ 2) * (δ 0) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 2) + 4 * (κ 2) * (δ 0) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_104 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![1, 0, 0], ![1, 1, 0], ![0, 2, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1], ![0, 2, 0]] k u d x = field ![![1, 0, 0], ![1, 1, 0], ![0, 2, 0], ![0, 0, 1]] ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1], ![0, 2, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_104) k u d hk hd x y hx hy hxy

theorem det_105 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![1, 0, 0], ![1, 1, 0], ![0, 1, 1], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1], ![0, 1, 1]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![1, 0, 0], ![1, 1, 0], ![0, 1, 1], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1], ![0, 1, 1]] κ δ = !![-δ 0, 0, 0; κ 0 - κ 1, -δ 1 - κ 1 - κ 2, -κ 2 + κ 3; 0, 0, -δ 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![1, 0, 0], ![1, 1, 0], ![0, 1, 1], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1], ![0, 1, 1]] κ δ).det = -((κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_105 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![1, 0, 0], ![1, 1, 0], ![0, 1, 1], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1], ![0, 1, 1]] k u d x = field ![![1, 0, 0], ![1, 1, 0], ![0, 1, 1], ![0, 0, 1]] ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1], ![0, 1, 1]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_105) k u d hk hd x y hx hy hxy

theorem det_108 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![1, 0, 0], ![1, 1, 0], ![2, 0, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 2], ![2, 0, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![1, 0, 0], ![1, 1, 0], ![2, 0, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 2], ![2, 0, 0]] κ δ = !![-δ 0 - 4*κ 2, 0, 4*κ 3; κ 0 - κ 1, -δ 1 - κ 1, 0; 4*κ 2, 0, -δ 2 - 4*κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![1, 0, 0], ![1, 1, 0], ![2, 0, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 2], ![2, 0, 0]] κ δ).det = -(4 * (κ 1) * (κ 2) * (δ 2) + 4 * (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 2) + 4 * (κ 2) * (δ 1) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < 4 * (κ 1) * (κ 2) * (δ 2) + 4 * (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 2) + 4 * (κ 2) * (δ 1) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_108 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![1, 0, 0], ![1, 1, 0], ![2, 0, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 2], ![2, 0, 0]] k u d x = field ![![1, 0, 0], ![1, 1, 0], ![2, 0, 0], ![0, 0, 2]] ![![1, 1, 0], ![1, 0, 0], ![0, 0, 2], ![2, 0, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_108) k u d hk hd x y hx hy hxy

theorem det_109 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![1, 0, 0], ![1, 1, 0], ![1, 1, 0], ![1, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 1, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![1, 0, 0], ![1, 1, 0], ![1, 1, 0], ![1, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 1, 0]] κ δ = !![-δ 0, 0, 0; κ 0 - κ 1 - κ 2 + κ 3, -δ 1 - κ 1 - κ 2, κ 3; κ 2 - κ 3, κ 2, -δ 2 - κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![1, 0, 0], ![1, 1, 0], ![1, 1, 0], ![1, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 1, 0]] κ δ).det = -((κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_109 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![1, 0, 0], ![1, 1, 0], ![1, 1, 0], ![1, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 1, 0]] k u d x = field ![![1, 0, 0], ![1, 1, 0], ![1, 1, 0], ![1, 0, 1]] ![![1, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 1, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_109) k u d hk hd x y hx hy hxy

theorem det_111 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![1, 0, 0], ![1, 1, 0], ![1, 1, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 2], ![1, 1, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![1, 0, 0], ![1, 1, 0], ![1, 1, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 2], ![1, 1, 0]] κ δ = !![-δ 0 - κ 2, -κ 2, 2*κ 3; κ 0 - κ 1 - κ 2, -δ 1 - κ 1 - κ 2, 2*κ 3; 2*κ 2, 2*κ 2, -δ 2 - 4*κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![1, 0, 0], ![1, 1, 0], ![1, 1, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 2], ![1, 1, 0]] κ δ).det = -((κ 0) * (κ 2) * (δ 2) + 4 * (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < (κ 0) * (κ 2) * (δ 2) + 4 * (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_111 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![1, 0, 0], ![1, 1, 0], ![1, 1, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 2], ![1, 1, 0]] k u d x = field ![![1, 0, 0], ![1, 1, 0], ![1, 1, 0], ![0, 0, 2]] ![![1, 1, 0], ![1, 0, 0], ![0, 0, 2], ![1, 1, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_111) k u d hk hd x y hx hy hxy

theorem det_116 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![1, 0, 0], ![1, 1, 0], ![0, 2, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 2], ![0, 2, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![1, 0, 0], ![1, 1, 0], ![0, 2, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 2], ![0, 2, 0]] κ δ = !![-δ 0, 0, 0; κ 0 - κ 1, -δ 1 - κ 1 - 4*κ 2, 4*κ 3; 0, 4*κ 2, -δ 2 - 4*κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![1, 0, 0], ![1, 1, 0], ![0, 2, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 2], ![0, 2, 0]] κ δ).det = -(4 * (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 2) + 4 * (κ 2) * (δ 0) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < 4 * (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 2) + 4 * (κ 2) * (δ 0) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_116 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![1, 0, 0], ![1, 1, 0], ![0, 2, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 0, 2], ![0, 2, 0]] k u d x = field ![![1, 0, 0], ![1, 1, 0], ![0, 2, 0], ![0, 0, 2]] ![![1, 1, 0], ![1, 0, 0], ![0, 0, 2], ![0, 2, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_116) k u d hk hd x y hx hy hxy

theorem det_119 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![1, 0, 0], ![0, 2, 0], ![1, 0, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![1, 0, 0], ![0, 0, 2], ![1, 0, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![1, 0, 0], ![0, 2, 0], ![1, 0, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![1, 0, 0], ![0, 0, 2], ![1, 0, 0]] κ δ = !![-δ 0 - κ 0 - κ 2, 2*κ 1, 2*κ 3; 2*κ 0, -δ 1 - 4*κ 1, 0; 2*κ 2, 0, -δ 2 - 4*κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![1, 0, 0], ![0, 2, 0], ![1, 0, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![1, 0, 0], ![0, 0, 2], ![1, 0, 0]] κ δ).det = -(4 * (κ 0) * (κ 3) * (δ 1) + (κ 0) * (δ 1) * (δ 2) + 4 * (κ 1) * (κ 2) * (δ 2) + 16 * (κ 1) * (κ 3) * (δ 0) + 4 * (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < 4 * (κ 0) * (κ 3) * (δ 1) + (κ 0) * (δ 1) * (δ 2) + 4 * (κ 1) * (κ 2) * (δ 2) + 16 * (κ 1) * (κ 3) * (δ 0) + 4 * (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_119 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![1, 0, 0], ![0, 2, 0], ![1, 0, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![1, 0, 0], ![0, 0, 2], ![1, 0, 0]] k u d x = field ![![1, 0, 0], ![0, 2, 0], ![1, 0, 0], ![0, 0, 2]] ![![0, 2, 0], ![1, 0, 0], ![0, 0, 2], ![1, 0, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_119) k u d hk hd x y hx hy hxy

theorem det_121 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![1, 0, 0], ![0, 2, 0], ![2, 0, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![1, 0, 0], ![0, 0, 1], ![2, 0, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![1, 0, 0], ![0, 2, 0], ![2, 0, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![1, 0, 0], ![0, 0, 1], ![2, 0, 0]] κ δ = !![-δ 0 - κ 0 - 4*κ 2, 2*κ 1, 2*κ 3; 2*κ 0, -δ 1 - 4*κ 1, 0; 2*κ 2, 0, -δ 2 - κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![1, 0, 0], ![0, 2, 0], ![2, 0, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![1, 0, 0], ![0, 0, 1], ![2, 0, 0]] κ δ).det = -((κ 0) * (κ 3) * (δ 1) + (κ 0) * (δ 1) * (δ 2) + 16 * (κ 1) * (κ 2) * (δ 2) + 4 * (κ 1) * (κ 3) * (δ 0) + 4 * (κ 1) * (δ 0) * (δ 2) + 4 * (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < (κ 0) * (κ 3) * (δ 1) + (κ 0) * (δ 1) * (δ 2) + 16 * (κ 1) * (κ 2) * (δ 2) + 4 * (κ 1) * (κ 3) * (δ 0) + 4 * (κ 1) * (δ 0) * (δ 2) + 4 * (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_121 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![1, 0, 0], ![0, 2, 0], ![2, 0, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![1, 0, 0], ![0, 0, 1], ![2, 0, 0]] k u d x = field ![![1, 0, 0], ![0, 2, 0], ![2, 0, 0], ![0, 0, 1]] ![![0, 2, 0], ![1, 0, 0], ![0, 0, 1], ![2, 0, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_121) k u d hk hd x y hx hy hxy

theorem det_122 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![1, 0, 0], ![0, 2, 0], ![1, 1, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![1, 0, 0], ![0, 0, 1], ![1, 1, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![1, 0, 0], ![0, 2, 0], ![1, 1, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![1, 0, 0], ![0, 0, 1], ![1, 1, 0]] κ δ = !![-δ 0 - κ 0 - κ 2, 2*κ 1 - κ 2, κ 3; 2*κ 0 - κ 2, -δ 1 - 4*κ 1 - κ 2, κ 3; κ 2, κ 2, -δ 2 - κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![1, 0, 0], ![0, 2, 0], ![1, 1, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![1, 0, 0], ![0, 0, 1], ![1, 1, 0]] κ δ).det = -(3 * (κ 0) * (κ 2) * (δ 2) + (κ 0) * (κ 3) * (δ 1) + (κ 0) * (δ 1) * (δ 2) + 6 * (κ 1) * (κ 2) * (δ 2) + 4 * (κ 1) * (κ 3) * (δ 0) + 4 * (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < 3 * (κ 0) * (κ 2) * (δ 2) + (κ 0) * (κ 3) * (δ 1) + (κ 0) * (δ 1) * (δ 2) + 6 * (κ 1) * (κ 2) * (δ 2) + 4 * (κ 1) * (κ 3) * (δ 0) + 4 * (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_122 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![1, 0, 0], ![0, 2, 0], ![1, 1, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![1, 0, 0], ![0, 0, 1], ![1, 1, 0]] k u d x = field ![![1, 0, 0], ![0, 2, 0], ![1, 1, 0], ![0, 0, 1]] ![![0, 2, 0], ![1, 0, 0], ![0, 0, 1], ![1, 1, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_122) k u d hk hd x y hx hy hxy

theorem det_123 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![1, 0, 0], ![0, 2, 0], ![0, 2, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![1, 0, 0], ![0, 0, 1], ![0, 2, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![1, 0, 0], ![0, 2, 0], ![0, 2, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![1, 0, 0], ![0, 0, 1], ![0, 2, 0]] κ δ = !![-δ 0 - κ 0, 2*κ 1, 0; 2*κ 0, -δ 1 - 4*κ 1 - 4*κ 2, 2*κ 3; 0, 2*κ 2, -δ 2 - κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![1, 0, 0], ![0, 2, 0], ![0, 2, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![1, 0, 0], ![0, 0, 1], ![0, 2, 0]] κ δ).det = -(4 * (κ 0) * (κ 2) * (δ 2) + (κ 0) * (κ 3) * (δ 1) + (κ 0) * (δ 1) * (δ 2) + 4 * (κ 1) * (κ 3) * (δ 0) + 4 * (κ 1) * (δ 0) * (δ 2) + 4 * (κ 2) * (δ 0) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < 4 * (κ 0) * (κ 2) * (δ 2) + (κ 0) * (κ 3) * (δ 1) + (κ 0) * (δ 1) * (δ 2) + 4 * (κ 1) * (κ 3) * (δ 0) + 4 * (κ 1) * (δ 0) * (δ 2) + 4 * (κ 2) * (δ 0) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_123 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![1, 0, 0], ![0, 2, 0], ![0, 2, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![1, 0, 0], ![0, 0, 1], ![0, 2, 0]] k u d x = field ![![1, 0, 0], ![0, 2, 0], ![0, 2, 0], ![0, 0, 1]] ![![0, 2, 0], ![1, 0, 0], ![0, 0, 1], ![0, 2, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_123) k u d hk hd x y hx hy hxy

theorem det_126 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![1, 0, 0], ![0, 2, 0], ![2, 0, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![1, 0, 0], ![0, 0, 2], ![2, 0, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![1, 0, 0], ![0, 2, 0], ![2, 0, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![1, 0, 0], ![0, 0, 2], ![2, 0, 0]] κ δ = !![-δ 0 - κ 0 - 4*κ 2, 2*κ 1, 4*κ 3; 2*κ 0, -δ 1 - 4*κ 1, 0; 4*κ 2, 0, -δ 2 - 4*κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![1, 0, 0], ![0, 2, 0], ![2, 0, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![1, 0, 0], ![0, 0, 2], ![2, 0, 0]] κ δ).det = -(4 * (κ 0) * (κ 3) * (δ 1) + (κ 0) * (δ 1) * (δ 2) + 16 * (κ 1) * (κ 2) * (δ 2) + 16 * (κ 1) * (κ 3) * (δ 0) + 4 * (κ 1) * (δ 0) * (δ 2) + 4 * (κ 2) * (δ 1) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < 4 * (κ 0) * (κ 3) * (δ 1) + (κ 0) * (δ 1) * (δ 2) + 16 * (κ 1) * (κ 2) * (δ 2) + 16 * (κ 1) * (κ 3) * (δ 0) + 4 * (κ 1) * (δ 0) * (δ 2) + 4 * (κ 2) * (δ 1) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_126 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![1, 0, 0], ![0, 2, 0], ![2, 0, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![1, 0, 0], ![0, 0, 2], ![2, 0, 0]] k u d x = field ![![1, 0, 0], ![0, 2, 0], ![2, 0, 0], ![0, 0, 2]] ![![0, 2, 0], ![1, 0, 0], ![0, 0, 2], ![2, 0, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_126) k u d hk hd x y hx hy hxy

theorem det_129 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![1, 0, 0], ![0, 2, 0], ![1, 1, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![1, 0, 0], ![0, 0, 2], ![1, 1, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![1, 0, 0], ![0, 2, 0], ![1, 1, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![1, 0, 0], ![0, 0, 2], ![1, 1, 0]] κ δ = !![-δ 0 - κ 0 - κ 2, 2*κ 1 - κ 2, 2*κ 3; 2*κ 0 - κ 2, -δ 1 - 4*κ 1 - κ 2, 2*κ 3; 2*κ 2, 2*κ 2, -δ 2 - 4*κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![1, 0, 0], ![0, 2, 0], ![1, 1, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![1, 0, 0], ![0, 0, 2], ![1, 1, 0]] κ δ).det = -(3 * (κ 0) * (κ 2) * (δ 2) + 4 * (κ 0) * (κ 3) * (δ 1) + (κ 0) * (δ 1) * (δ 2) + 6 * (κ 1) * (κ 2) * (δ 2) + 16 * (κ 1) * (κ 3) * (δ 0) + 4 * (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < 3 * (κ 0) * (κ 2) * (δ 2) + 4 * (κ 0) * (κ 3) * (δ 1) + (κ 0) * (δ 1) * (δ 2) + 6 * (κ 1) * (κ 2) * (δ 2) + 16 * (κ 1) * (κ 3) * (δ 0) + 4 * (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_129 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![1, 0, 0], ![0, 2, 0], ![1, 1, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![1, 0, 0], ![0, 0, 2], ![1, 1, 0]] k u d x = field ![![1, 0, 0], ![0, 2, 0], ![1, 1, 0], ![0, 0, 2]] ![![0, 2, 0], ![1, 0, 0], ![0, 0, 2], ![1, 1, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_129) k u d hk hd x y hx hy hxy

theorem det_130 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![1, 0, 0], ![0, 2, 0], ![1, 0, 1], ![0, 2, 0]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![1, 0, 0], ![0, 2, 0], ![1, 0, 1]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![1, 0, 0], ![0, 2, 0], ![1, 0, 1], ![0, 2, 0]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![1, 0, 0], ![0, 2, 0], ![1, 0, 1]] κ δ = !![-δ 0 - κ 0 - κ 2, 2*κ 1 + 2*κ 3, -κ 2; 2*κ 0 + 2*κ 2, -δ 1 - 4*κ 1 - 4*κ 3, 2*κ 2; -κ 2, 2*κ 3, -δ 2 - κ 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![1, 0, 0], ![0, 2, 0], ![1, 0, 1], ![0, 2, 0]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![1, 0, 0], ![0, 2, 0], ![1, 0, 1]] κ δ).det = -((κ 0) * (κ 2) * (δ 1) + (κ 0) * (δ 1) * (δ 2) + 4 * (κ 1) * (κ 2) * (δ 0) + 4 * (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 0) * (δ 1) + (κ 2) * (δ 1) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 2) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < (κ 0) * (κ 2) * (δ 1) + (κ 0) * (δ 1) * (δ 2) + 4 * (κ 1) * (κ 2) * (δ 0) + 4 * (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 0) * (δ 1) + (κ 2) * (δ 1) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 2) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_130 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![1, 0, 0], ![0, 2, 0], ![1, 0, 1], ![0, 2, 0]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![1, 0, 0], ![0, 2, 0], ![1, 0, 1]] k u d x = field ![![1, 0, 0], ![0, 2, 0], ![1, 0, 1], ![0, 2, 0]] ![![0, 2, 0], ![1, 0, 0], ![0, 2, 0], ![1, 0, 1]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_130) k u d hk hd x y hx hy hxy

theorem det_134 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![1, 0, 0], ![0, 2, 0], ![0, 2, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![1, 0, 0], ![0, 0, 2], ![0, 2, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![1, 0, 0], ![0, 2, 0], ![0, 2, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![1, 0, 0], ![0, 0, 2], ![0, 2, 0]] κ δ = !![-δ 0 - κ 0, 2*κ 1, 0; 2*κ 0, -δ 1 - 4*κ 1 - 4*κ 2, 4*κ 3; 0, 4*κ 2, -δ 2 - 4*κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![1, 0, 0], ![0, 2, 0], ![0, 2, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![1, 0, 0], ![0, 0, 2], ![0, 2, 0]] κ δ).det = -(4 * (κ 0) * (κ 2) * (δ 2) + 4 * (κ 0) * (κ 3) * (δ 1) + (κ 0) * (δ 1) * (δ 2) + 16 * (κ 1) * (κ 3) * (δ 0) + 4 * (κ 1) * (δ 0) * (δ 2) + 4 * (κ 2) * (δ 0) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < 4 * (κ 0) * (κ 2) * (δ 2) + 4 * (κ 0) * (κ 3) * (δ 1) + (κ 0) * (δ 1) * (δ 2) + 16 * (κ 1) * (κ 3) * (δ 0) + 4 * (κ 1) * (δ 0) * (δ 2) + 4 * (κ 2) * (δ 0) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_134 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![1, 0, 0], ![0, 2, 0], ![0, 2, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![1, 0, 0], ![0, 0, 2], ![0, 2, 0]] k u d x = field ![![1, 0, 0], ![0, 2, 0], ![0, 2, 0], ![0, 0, 2]] ![![0, 2, 0], ![1, 0, 0], ![0, 0, 2], ![0, 2, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_134) k u d hk hd x y hx hy hxy

theorem det_136 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![1, 0, 0], ![0, 1, 1], ![1, 1, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 1], ![1, 0, 0], ![0, 0, 1], ![1, 1, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![1, 0, 0], ![0, 1, 1], ![1, 1, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 1], ![1, 0, 0], ![0, 0, 1], ![1, 1, 0]] κ δ = !![-δ 0 - κ 0 - κ 2, κ 1 - κ 2, κ 1 + κ 3; κ 0 - κ 2, -δ 1 - κ 1 - κ 2, -κ 1 + κ 3; κ 0 + κ 2, -κ 1 + κ 2, -δ 2 - κ 1 - κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![1, 0, 0], ![0, 1, 1], ![1, 1, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 1], ![1, 0, 0], ![0, 0, 1], ![1, 1, 0]] κ δ).det = -(2 * (κ 0) * (κ 2) * (δ 2) + (κ 0) * (δ 1) * (δ 2) + 2 * (κ 1) * (κ 2) * (δ 0) + 2 * (κ 1) * (κ 2) * (δ 2) + 2 * (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 1) + (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < 2 * (κ 0) * (κ 2) * (δ 2) + (κ 0) * (δ 1) * (δ 2) + 2 * (κ 1) * (κ 2) * (δ 0) + 2 * (κ 1) * (κ 2) * (δ 2) + 2 * (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 1) + (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_136 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![1, 0, 0], ![0, 1, 1], ![1, 1, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 1], ![1, 0, 0], ![0, 0, 1], ![1, 1, 0]] k u d x = field ![![1, 0, 0], ![0, 1, 1], ![1, 1, 0], ![0, 0, 1]] ![![0, 1, 1], ![1, 0, 0], ![0, 0, 1], ![1, 1, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_136) k u d hk hd x y hx hy hxy

theorem det_138 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![1, 0, 0], ![0, 1, 1], ![2, 0, 0], ![0, 2, 0]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 1], ![1, 0, 0], ![0, 2, 0], ![2, 0, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![1, 0, 0], ![0, 1, 1], ![2, 0, 0], ![0, 2, 0]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 1], ![1, 0, 0], ![0, 2, 0], ![2, 0, 0]] κ δ = !![-δ 0 - κ 0 - 4*κ 2, κ 1 + 4*κ 3, κ 1; κ 0 + 4*κ 2, -δ 1 - κ 1 - 4*κ 3, -κ 1; κ 0, -κ 1, -δ 2 - κ 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![1, 0, 0], ![0, 1, 1], ![2, 0, 0], ![0, 2, 0]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 1], ![1, 0, 0], ![0, 2, 0], ![2, 0, 0]] κ δ).det = -((κ 0) * (δ 1) * (δ 2) + 4 * (κ 1) * (κ 2) * (δ 1) + 4 * (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 1) + (κ 1) * (δ 0) * (δ 2) + 4 * (κ 2) * (δ 1) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 2) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < (κ 0) * (δ 1) * (δ 2) + 4 * (κ 1) * (κ 2) * (δ 1) + 4 * (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 1) + (κ 1) * (δ 0) * (δ 2) + 4 * (κ 2) * (δ 1) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 2) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_138 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![1, 0, 0], ![0, 1, 1], ![2, 0, 0], ![0, 2, 0]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 1], ![1, 0, 0], ![0, 2, 0], ![2, 0, 0]] k u d x = field ![![1, 0, 0], ![0, 1, 1], ![2, 0, 0], ![0, 2, 0]] ![![0, 1, 1], ![1, 0, 0], ![0, 2, 0], ![2, 0, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_138) k u d hk hd x y hx hy hxy

theorem det_145 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![1, 0, 0], ![0, 1, 1], ![0, 2, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 1], ![1, 0, 0], ![0, 0, 2], ![0, 2, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![1, 0, 0], ![0, 1, 1], ![0, 2, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 1], ![1, 0, 0], ![0, 0, 2], ![0, 2, 0]] κ δ = !![-δ 0 - κ 0, κ 1, κ 1; κ 0, -δ 1 - κ 1 - 4*κ 2, -κ 1 + 4*κ 3; κ 0, -κ 1 + 4*κ 2, -δ 2 - κ 1 - 4*κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![1, 0, 0], ![0, 1, 1], ![0, 2, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 1], ![1, 0, 0], ![0, 0, 2], ![0, 2, 0]] κ δ).det = -(4 * (κ 0) * (κ 2) * (δ 2) + 4 * (κ 0) * (κ 3) * (δ 1) + (κ 0) * (δ 1) * (δ 2) + 8 * (κ 1) * (κ 2) * (δ 0) + 8 * (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 1) + (κ 1) * (δ 0) * (δ 2) + 4 * (κ 2) * (δ 0) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < 4 * (κ 0) * (κ 2) * (δ 2) + 4 * (κ 0) * (κ 3) * (δ 1) + (κ 0) * (δ 1) * (δ 2) + 8 * (κ 1) * (κ 2) * (δ 0) + 8 * (κ 1) * (κ 3) * (δ 0) + (κ 1) * (δ 0) * (δ 1) + (κ 1) * (δ 0) * (δ 2) + 4 * (κ 2) * (δ 0) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_145 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![1, 0, 0], ![0, 1, 1], ![0, 2, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 1, 1], ![1, 0, 0], ![0, 0, 2], ![0, 2, 0]] k u d x = field ![![1, 0, 0], ![0, 1, 1], ![0, 2, 0], ![0, 0, 2]] ![![0, 1, 1], ![1, 0, 0], ![0, 0, 2], ![0, 2, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_145) k u d hk hd x y hx hy hxy

theorem det_158 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![2, 0, 0], ![0, 2, 0], ![2, 0, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![2, 0, 0], ![0, 0, 2], ![2, 0, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![2, 0, 0], ![0, 2, 0], ![2, 0, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![2, 0, 0], ![0, 0, 2], ![2, 0, 0]] κ δ = !![-δ 0 - 4*κ 0 - 4*κ 2, 4*κ 1, 4*κ 3; 4*κ 0, -δ 1 - 4*κ 1, 0; 4*κ 2, 0, -δ 2 - 4*κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![2, 0, 0], ![0, 2, 0], ![2, 0, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![2, 0, 0], ![0, 0, 2], ![2, 0, 0]] κ δ).det = -(16 * (κ 0) * (κ 3) * (δ 1) + 4 * (κ 0) * (δ 1) * (δ 2) + 16 * (κ 1) * (κ 2) * (δ 2) + 16 * (κ 1) * (κ 3) * (δ 0) + 4 * (κ 1) * (δ 0) * (δ 2) + 4 * (κ 2) * (δ 1) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < 16 * (κ 0) * (κ 3) * (δ 1) + 4 * (κ 0) * (δ 1) * (δ 2) + 16 * (κ 1) * (κ 2) * (δ 2) + 16 * (κ 1) * (κ 3) * (δ 0) + 4 * (κ 1) * (δ 0) * (δ 2) + 4 * (κ 2) * (δ 1) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_158 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![2, 0, 0], ![0, 2, 0], ![2, 0, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![2, 0, 0], ![0, 0, 2], ![2, 0, 0]] k u d x = field ![![2, 0, 0], ![0, 2, 0], ![2, 0, 0], ![0, 0, 2]] ![![0, 2, 0], ![2, 0, 0], ![0, 0, 2], ![2, 0, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_158) k u d hk hd x y hx hy hxy

theorem det_160 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![2, 0, 0], ![0, 2, 0], ![1, 1, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![2, 0, 0], ![0, 0, 2], ![1, 1, 0]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![2, 0, 0], ![0, 2, 0], ![1, 1, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![2, 0, 0], ![0, 0, 2], ![1, 1, 0]] κ δ = !![-δ 0 - 4*κ 0 - κ 2, 4*κ 1 - κ 2, 2*κ 3; 4*κ 0 - κ 2, -δ 1 - 4*κ 1 - κ 2, 2*κ 3; 2*κ 2, 2*κ 2, -δ 2 - 4*κ 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![2, 0, 0], ![0, 2, 0], ![1, 1, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![2, 0, 0], ![0, 0, 2], ![1, 1, 0]] κ δ).det = -(8 * (κ 0) * (κ 2) * (δ 2) + 16 * (κ 0) * (κ 3) * (δ 1) + 4 * (κ 0) * (δ 1) * (δ 2) + 8 * (κ 1) * (κ 2) * (δ 2) + 16 * (κ 1) * (κ 3) * (δ 0) + 4 * (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < 8 * (κ 0) * (κ 2) * (δ 2) + 16 * (κ 0) * (κ 3) * (δ 1) + 4 * (κ 0) * (δ 1) * (δ 2) + 8 * (κ 1) * (κ 2) * (δ 2) + 16 * (κ 1) * (κ 3) * (δ 0) + 4 * (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + 4 * (κ 3) * (δ 0) * (δ 1) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_160 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![2, 0, 0], ![0, 2, 0], ![1, 1, 0], ![0, 0, 2]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![2, 0, 0], ![0, 0, 2], ![1, 1, 0]] k u d x = field ![![2, 0, 0], ![0, 2, 0], ![1, 1, 0], ![0, 0, 2]] ![![0, 2, 0], ![2, 0, 0], ![0, 0, 2], ![1, 1, 0]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_160) k u d hk hd x y hx hy hxy

theorem det_161 (κ : Fin 4 → ℝ) (δ : Fin 3 → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :
    (M (![![2, 0, 0], ![0, 2, 0], ![1, 0, 1], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![2, 0, 0], ![0, 1, 1], ![1, 0, 1]] κ δ).det ≠ 0 := by
  have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; have := hδ 0; have := hδ 1; have := hδ 2;
  have hM : M (![![2, 0, 0], ![0, 2, 0], ![1, 0, 1], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![2, 0, 0], ![0, 1, 1], ![1, 0, 1]] κ δ = !![-δ 0 - 4*κ 0 - κ 2, 4*κ 1 + κ 3, -κ 2 + κ 3; 4*κ 0 + κ 2, -δ 1 - 4*κ 1 - κ 3, κ 2 - κ 3; 0, 0, -δ 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring
  have hdet : (M (![![2, 0, 0], ![0, 2, 0], ![1, 0, 1], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![2, 0, 0], ![0, 1, 1], ![1, 0, 1]] κ δ).det = -(4 * (κ 0) * (δ 1) * (δ 2) + 4 * (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 2) + (δ 0) * (δ 1) * (δ 2)) := by
    rw [hM]; simp [Matrix.det_fin_three]; ring
  have hQ : 0 < 4 * (κ 0) * (δ 1) * (δ 2) + 4 * (κ 1) * (δ 0) * (δ 2) + (κ 2) * (δ 1) * (δ 2) + (κ 3) * (δ 0) * (δ 2) + (δ 0) * (δ 1) * (δ 2) := by positivity
  rw [hdet]; intro h0; linarith

theorem unique_161 (k : Fin 4 → ℝ) (u d : Fin 3 → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)
    (x y : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : field (![![2, 0, 0], ![0, 2, 0], ![1, 0, 1], ![0, 1, 1]] : Fin 4 → Fin 3 → ℕ) ![![0, 2, 0], ![2, 0, 0], ![0, 1, 1], ![1, 0, 1]] k u d x = field ![![2, 0, 0], ![0, 2, 0], ![1, 0, 1], ![0, 1, 1]] ![![0, 2, 0], ![2, 0, 0], ![0, 1, 1], ![1, 0, 1]] k u d y) : x = y :=
  injective_of_det_ne_zero _ _ (det_161) k u d hk hd x y hx hy hxy

end CSTR.Unique2

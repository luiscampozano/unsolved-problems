import CSTR.AllSizes

/-!
# Inheritance: adding reactions keeps two different steady states

Let `x, y` be two positive steady states of `rx₀` with `xᵢ ≠ yᵢ` for both species.  Add the reactions of `rx` that are not
in `rx₀` with a small constant `ε`, and keep `x` and `y`.  For each species the two equations `fᵢ(x) = fᵢ(y) = 0` are a
`2 × 2` linear system for `(uᵢ, dᵢ)`; its solution is `(uᵢ + ε νᵢ, dᵢ + ε δᵢ)`, which is positive for small `ε`.  The
Jacobian determinants are polynomials in `ε`, so they stay different from `0`.  No implicit function theorem is needed.
-/

namespace CSTR.Coverage

open CSTR.TwoTanks

/-- `∂(x^a)/∂xⱼ = aⱼ x^(a - eⱼ)`. -/
noncomputable def dm (x : Fin 2 → ℝ) (a : Cx) (j : Fin 2) : ℝ :=
  a j * (x 0 ^ (a 0 - if j = 0 then 1 else 0) * x 1 ^ (a 1 - if j = 1 then 1 else 0))

/-- The Jacobian matrix of `fieldR` at `x`. -/
noncomputable def jacR (rx : List (List ℕ × List ℕ)) (k : List ℕ × List ℕ → ℝ) (d x : Fin 2 → ℝ) (i j : Fin 2) : ℝ :=
  (if i = j then -d i else 0) + (rx.map fun e => k e * (dm x (cx e.1) j * ((cx e.2 i : ℝ) - cx e.1 i))).sum

/-- Its determinant. -/
noncomputable def detR (rx : List (List ℕ × List ℕ)) (k : List ℕ × List ℕ → ℝ) (d x : Fin 2 → ℝ) : ℝ :=
  jacR rx k d x 0 0 * jacR rx k d x 1 1 - jacR rx k d x 0 1 * jacR rx k d x 1 0

/-- Two positive steady states that differ in **both** species, both nondegenerate, for some positive constants. -/
def StrongMS (rx : List (List ℕ × List ℕ)) : Prop :=
  ∃ (k : List ℕ × List ℕ → ℝ) (u d x y : Fin 2 → ℝ), (∀ e ∈ rx, 0 < k e) ∧ (∀ i, 0 < u i) ∧ (∀ i, 0 < d i) ∧
    (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧ (∀ i, x i ≠ y i) ∧ (∀ i, fieldR rx k u d x i = 0) ∧ (∀ i, fieldR rx k u d y i = 0) ∧
    detR rx k d x ≠ 0 ∧ detR rx k d y ≠ 0

theorem StrongMS.toReal {rx : List (List ℕ × List ℕ)} (h : StrongMS rx) : MultistationaryR rx := by
  obtain ⟨k, u, d, x, y, h1, h2, h3, h4, h5, h6, h7, h8, -, -⟩ := h
  exact ⟨k, u, d, x, y, h1, h2, h3, h4, h5, fun h => h6 0 (congrFun h 0), h7, h8⟩

lemma small_pos {c0 : ℝ} (c1 c2 : ℝ) (h : 0 < c0) :
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ e, 0 < e → e ≤ e0 → 0 < c0 + e * c1 + e ^ 2 * c2 := by
  have hD : 0 < |c1| + |c2| + 1 := by positivity
  refine ⟨min 1 (c0 / (2 * (|c1| + |c2| + 1))), lt_min one_pos (by positivity), fun e he h' => ?_⟩
  have h1 : e ≤ 1 := h'.trans (min_le_left _ _)
  have h2 : e * (2 * (|c1| + |c2| + 1)) ≤ c0 := (le_div_iff₀ (by positivity)).1 (h'.trans (min_le_right _ _))
  have h3 : -(e * |c1|) ≤ e * c1 := by have := mul_le_mul_of_nonneg_left (neg_abs_le c1) he.le; linarith
  have h4 : -(e ^ 2 * |c2|) ≤ e ^ 2 * c2 := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le c2) (sq_nonneg e); linarith
  have h5 : e ^ 2 * |c2| ≤ e * |c2| := mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
  nlinarith

lemma small_ne {c0 : ℝ} (c1 c2 : ℝ) (h : c0 ≠ 0) :
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ e, 0 < e → e ≤ e0 → c0 + e * c1 + e ^ 2 * c2 ≠ 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · obtain ⟨e0, h0, H⟩ := small_pos (-c1) (-c2) (neg_pos.2 h)
    exact ⟨e0, h0, fun e he h' => by have := H e he h'; intro h2; linarith⟩
  · obtain ⟨e0, h0, H⟩ := small_pos c1 c2 h
    exact ⟨e0, h0, fun e he h' => (H e he h').ne'⟩

section
variable {rx₀ rx : List (List ℕ × List ℕ)}

/-- The added reactions. -/
def added (rx₀ rx : List (List ℕ × List ℕ)) : List (List ℕ × List ℕ) := rx.filter fun e => !decide (e ∈ rx₀)

/-- Old constants for the old reactions, `ε` for the added ones. -/
noncomputable def kNew (rx₀ : List (List ℕ × List ℕ)) (k : List ℕ × List ℕ → ℝ) (ε : ℝ) (e : List ℕ × List ℕ) : ℝ :=
  if e ∈ rx₀ then k e else ε

lemma sum_split (h₀ : rx₀.Nodup) (h : rx.Nodup) (hs : ∀ e ∈ rx₀, e ∈ rx) (k t : List ℕ × List ℕ → ℝ) (ε : ℝ) :
    (rx.map fun e => kNew rx₀ k ε e * t e).sum = (rx₀.map fun e => k e * t e).sum + ε * ((added rx₀ rx).map t).sum := by
  have hp : rx.Perm (rx₀ ++ added rx₀ rx) := by
    refine (List.perm_ext_iff_of_nodup h ?_).2 fun e => ?_
    · refine List.nodup_append.2 ⟨h₀, h.filter _, fun a ha b hb hab => ?_⟩
      subst hab
      simp [added, ha] at hb
    · by_cases he : e ∈ rx₀ <;> simp [added, he]
      exact hs e he
  rw [(hp.map _).sum_eq, List.map_append, List.sum_append, ← List.sum_map_mul_left]
  congr 1
  · exact congrArg List.sum (List.map_congr_left fun e he => by simp [kNew, he])
  · refine congrArg List.sum (List.map_congr_left fun e he => ?_)
    have : e ∉ rx₀ := by simpa using (List.mem_filter.1 he).2
    simp [kNew, this]

/-- **Inheritance.** If `rx₀` is contained in `rx`, two steady states of `rx₀` that differ in both species give two of
`rx`: the same `x` and `y`, with other inflows and outflows. -/
theorem StrongMS.mono (h₀ : rx₀.Nodup) (h : rx.Nodup) (hs : ∀ e ∈ rx₀, e ∈ rx) (H : StrongMS rx₀) : StrongMS rx := by
  obtain ⟨k, u, d, x, y, hk, hu, hd, hx, hy, hne, hfx, hfy, hdx, hdy⟩ := H
  -- the added reactions at a state, with constant 1
  set g : (Fin 2 → ℝ) → Fin 2 → ℝ := fun z i =>
    ((added rx₀ rx).map fun e => F.mono z (cx e.1) * ((cx e.2 i : ℝ) - cx e.1 i)).sum with hg
  set J : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ := fun z i j =>
    ((added rx₀ rx).map fun e => dm z (cx e.1) j * ((cx e.2 i : ℝ) - cx e.1 i)).sum with hJ
  set δ : Fin 2 → ℝ := fun i => (g x i - g y i) / (x i - y i) with hδ
  set ν : Fin 2 → ℝ := fun i => δ i * x i - g x i with hν
  have field_new : ∀ (ε : ℝ) (z : Fin 2 → ℝ) (i : Fin 2),
      fieldR rx (kNew rx₀ k ε) (fun i => u i + ε * ν i) (fun i => d i + ε * δ i) z i =
      fieldR rx₀ k u d z i + ε * (ν i - δ i * z i + g z i) := by
    intro ε z i
    have := sum_split h₀ h hs k (fun e => F.mono z (cx e.1) * ((cx e.2 i : ℝ) - cx e.1 i)) ε
    simp only [fieldR, mul_assoc] at this ⊢
    rw [this, hg]; ring1
  have jac_new : ∀ (ε : ℝ) (z : Fin 2 → ℝ) (i j : Fin 2),
      jacR rx (kNew rx₀ k ε) (fun i => d i + ε * δ i) z i j =
      jacR rx₀ k d z i j + ε * ((if i = j then -δ i else 0) + J z i j) := by
    intro ε z i j
    rw [jacR, jacR, sum_split h₀ h hs k (fun e => dm z (cx e.1) j * ((cx e.2 i : ℝ) - cx e.1 i)) ε, hJ]
    split <;> ring1
  have det_new : ∀ z, detR rx₀ k d z ≠ 0 → ∃ e0 : ℝ, 0 < e0 ∧ ∀ e, 0 < e → e ≤ e0 →
      detR rx (kNew rx₀ k e) (fun i => d i + e * δ i) z ≠ 0 := by
    intro z hz
    set M : Fin 2 → Fin 2 → ℝ := fun i j => (if i = j then -δ i else 0) + J z i j with hM
    obtain ⟨e0, h0, H⟩ := small_ne
      (jacR rx₀ k d z 0 0 * M 1 1 + M 0 0 * jacR rx₀ k d z 1 1 - jacR rx₀ k d z 0 1 * M 1 0 - M 0 1 * jacR rx₀ k d z 1 0)
      (M 0 0 * M 1 1 - M 0 1 * M 1 0) hz
    refine ⟨e0, h0, fun e he h' h2 => H e he h' ?_⟩
    rw [← h2, detR, detR, jac_new, jac_new, jac_new, jac_new]; ring1
  obtain ⟨a0, a0', A0⟩ := small_pos (ν 0) 0 (hu 0)
  obtain ⟨a1, a1', A1⟩ := small_pos (ν 1) 0 (hu 1)
  obtain ⟨b0, b0', B0⟩ := small_pos (δ 0) 0 (hd 0)
  obtain ⟨b1, b1', B1⟩ := small_pos (δ 1) 0 (hd 1)
  obtain ⟨c0, c0', C0⟩ := det_new x hdx
  obtain ⟨c1, c1', C1⟩ := det_new y hdy
  obtain ⟨ε, hε, l1, l2, l3, l4, l5, l6⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ a0 ∧ ε ≤ a1 ∧ ε ≤ b0 ∧ ε ≤ b1 ∧ ε ≤ c0 ∧ ε ≤ c1 :=
    ⟨min a0 (min a1 (min b0 (min b1 (min c0 c1)))), by simp only [lt_min_iff]; exact ⟨a0', a1', b0', b1', c0', c1'⟩,
      by simp, by simp, by simp, by simp, by simp, by simp⟩
  refine ⟨kNew rx₀ k ε, fun i => u i + ε * ν i, fun i => d i + ε * δ i, x, y, fun e _ => ?_,
    Fin.forall_fin_two.2 ⟨by have := A0 ε hε l1; linarith, by have := A1 ε hε l2; linarith⟩,
    Fin.forall_fin_two.2 ⟨by have := B0 ε hε l3; linarith, by have := B1 ε hε l4; linarith⟩,
    hx, hy, hne, fun i => ?_, fun i => ?_, C0 ε hε l5, C1 ε hε l6⟩
  · unfold kNew; split
    · exact hk e ‹_›
    · exact hε
  · rw [field_new, hfx i, hν]; ring1
  · have h1 : δ i * (x i - y i) = g x i - g y i := div_mul_cancel₀ _ (sub_ne_zero.2 (hne i))
    rw [field_new, hfy i]
    have : ν i - δ i * y i + g y i = 0 := by rw [hν]; linear_combination h1
    rw [this]; ring1

end

end CSTR.Coverage

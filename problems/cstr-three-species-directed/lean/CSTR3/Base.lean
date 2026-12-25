import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Fully open networks on three species

A complex is a triple of numbers of molecules of `A, B, C`; a reaction is a pair of complexes; a network is a finite set of
reactions.  Inflow and outflow of every species are always present, with positive rates `u` and `d`.
-/

namespace CSTR3

abbrev Cx := ℕ × ℕ × ℕ
abbrev Rx := Cx × Cx

/-- Molecules of species `i` in a complex. -/
def co (c : Cx) : Fin 3 → ℕ := ![c.1, c.2.1, c.2.2]
def size (c : Cx) : ℕ := c.1 + c.2.1 + c.2.2

/-- Bimolecular reactions that are not trivial and not flow reactions. -/
def IsRx (r : Rx) : Prop :=
  size r.1 ≤ 2 ∧ size r.2 ≤ 2 ∧ r.1 ≠ r.2 ∧ ¬(size r.1 = 0 ∧ size r.2 = 1) ∧ ¬(size r.1 = 1 ∧ size r.2 = 0)

/-- `z ^ c`. -/
def mono (z : Fin 3 → ℝ) (c : Cx) : ℝ := ∏ i, z i ^ co c i
/-- Net change of species `i`. -/
def dl (r : Rx) (i : Fin 3) : ℝ := (co r.2 i : ℝ) - co r.1 i

/-- Mass-action vector field of the fully open network `N`. -/
def field (N : Finset Rx) (k : Rx → ℝ) (u d z : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  u i - d i * z i + ∑ r ∈ N, k r * mono z r.1 * dl r i

/-- **Multistationary**: for some positive constants there are two different positive steady states.  They may agree in
one or two species. -/
def MS (N : Finset Rx) : Prop :=
  ∃ (k : Rx → ℝ) (u d x y : Fin 3 → ℝ), (∀ r ∈ N, 0 < k r) ∧ (∀ i, 0 < u i) ∧ (∀ i, 0 < d i) ∧ (∀ i, 0 < x i) ∧
    (∀ i, 0 < y i) ∧ x ≠ y ∧ (∀ i, field N k u d x i = 0) ∧ (∀ i, field N k u d y i = 0)

/-- Permutation of the species. -/
def pm (s : Equiv.Perm (Fin 3)) (c : Cx) : Cx := (co c (s 0), co c (s 1), co c (s 2))
def pmr (s : Equiv.Perm (Fin 3)) (r : Rx) : Rx := (pm s r.1, pm s r.2)

lemma co_pm (s : Equiv.Perm (Fin 3)) (c : Cx) (i : Fin 3) : co (pm s c) i = co c (s i) := by
  fin_cases i <;> rfl

lemma co_inj {a b : Cx} (h : ∀ i, co a i = co b i) : a = b := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  simp only [co, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

lemma pm_pm (s t : Equiv.Perm (Fin 3)) (c : Cx) : pm s (pm t c) = pm (t * s) c :=
  co_inj fun i => by rw [co_pm, co_pm, co_pm]; rfl

lemma pmr_pmr (s t : Equiv.Perm (Fin 3)) (r : Rx) : pmr s (pmr t r) = pmr (t * s) r := by
  simp [pmr, pm_pm]

lemma pm_one (c : Cx) : pm 1 c = c := co_inj fun i => by rw [co_pm]; rfl
lemma pmr_one (r : Rx) : pmr 1 r = r := by simp [pmr, pm_one]

lemma pmr_inj (s : Equiv.Perm (Fin 3)) : Function.Injective (pmr s) := fun a b h => by
  have := congrArg (pmr s⁻¹) h
  rwa [pmr_pmr, pmr_pmr, mul_inv_cancel, pmr_one, pmr_one] at this

lemma mono_pm (s : Equiv.Perm (Fin 3)) (z : Fin 3 → ℝ) (c : Cx) : mono (z ∘ s) (pm s c) = mono z c := by
  unfold mono
  rw [← Equiv.prod_comp s fun i => z i ^ co c i]
  exact Finset.prod_congr rfl fun i _ => by rw [co_pm]; rfl

lemma dl_pmr (s : Equiv.Perm (Fin 3)) (r : Rx) (i : Fin 3) : dl (pmr s r) i = dl r (s i) := by
  simp [dl, pmr, co_pm]

/-- `Aᵢ(l) = Σ K dᵢ (l^a - 1)` and `Bᵢ(l) = Σ K dᵢ (l^a - lᵢ)`. -/
def sA (N : Finset Rx) (K : Rx → ℝ) (l : Fin 3 → ℝ) (i : Fin 3) : ℝ := ∑ r ∈ N, K r * dl r i * (mono l r.1 - 1)
def sB (N : Finset Rx) (K : Rx → ℝ) (l : Fin 3 → ℝ) (i : Fin 3) : ℝ := ∑ r ∈ N, K r * dl r i * (mono l r.1 - l i)

/-- Two steady states in units where the first one is `(1,1,1)`; `l` is the second one. -/
def Two (N : Finset Rx) (l : Fin 3 → ℝ) : Prop :=
  ∃ (K : Rx → ℝ) (u d : Fin 3 → ℝ), (∀ r ∈ N, 0 < K r) ∧ (∀ i, 0 < u i) ∧ (∀ i, 0 < d i) ∧
    (∀ i, sA N K l i = d i * (l i - 1)) ∧ (∀ i, sB N K l i = u i * (l i - 1))

lemma mono_mul (x l : Fin 3 → ℝ) (c : Cx) : mono (fun i => l i * x i) c = mono l c * mono x c := by
  simp [mono, mul_pow, Finset.prod_mul_distrib]

lemma mono_pos {x : Fin 3 → ℝ} (h : ∀ i, 0 < x i) (c : Cx) : 0 < mono x c :=
  Finset.prod_pos fun i _ => pow_pos (h i) _

lemma mono_one (c : Cx) : mono (fun _ => 1) c = 1 := by simp [mono]

/-- From two steady states `x, y` to the normalized form, with `l = y / x`. -/
lemma two_of_states {N : Finset Rx} {k : Rx → ℝ} {u d x y : Fin 3 → ℝ} (hk : ∀ r ∈ N, 0 < k r) (hu : ∀ i, 0 < u i)
    (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hfx : ∀ i, field N k u d x i = 0) (hfy : ∀ i, field N k u d y i = 0) :
    Two N fun i => y i / x i := by
  have hy : y = fun i => (y i / x i) * x i := by funext i; exact (div_mul_cancel₀ _ (hx i).ne').symm
  have key : ∀ i, ∑ r ∈ N, k r * mono y r.1 * dl r i =
      ∑ r ∈ N, k r * mono x r.1 * dl r i * mono (fun i => y i / x i) r.1 := by
    intro i
    refine Finset.sum_congr rfl fun r _ => ?_
    conv_lhs => rw [hy, mono_mul]
    ring
  refine ⟨fun r => k r * mono x r.1, u, fun i => d i * x i, fun r hr => mul_pos (hk r hr) (mono_pos hx _), hu,
    fun i => mul_pos (hd i) (hx i), fun i => ?_, fun i => ?_⟩
  · have a := hfx i; have b := hfy i
    simp only [field] at a b
    rw [key] at b
    have e : sA N (fun r => k r * mono x r.1) (fun i => y i / x i) i =
        ∑ r ∈ N, k r * mono x r.1 * dl r i * mono (fun i => y i / x i) r.1 - ∑ r ∈ N, k r * mono x r.1 * dl r i := by
      rw [sA, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun r _ => by ring
    have h2 : d i * x i * (y i / x i) = d i * y i := by rw [mul_assoc, mul_div_cancel₀ _ (hx i).ne']
    rw [e]; linear_combination b - a - h2
  · have a := hfx i; have b := hfy i
    simp only [field] at a b
    rw [key] at b
    have e : sB N (fun r => k r * mono x r.1) (fun i => y i / x i) i =
        ∑ r ∈ N, k r * mono x r.1 * dl r i * mono (fun i => y i / x i) r.1
          - (∑ r ∈ N, k r * mono x r.1 * dl r i) * (y i / x i) := by
      rw [sB, Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun r _ => by ring
    have h2 : d i * x i * (y i / x i) = d i * y i := by rw [mul_assoc, mul_div_cancel₀ _ (hx i).ne']
    rw [e]; linear_combination b - a * (y i / x i) - h2

/-- The normalized form gives two steady states `(1,1,1)` and `l`. -/
lemma ms_of_two {N : Finset Rx} {l : Fin 3 → ℝ} (hl : ∀ i, 0 < l i) (hne : l ≠ fun _ => 1) (h : Two N l) : MS N := by
  obtain ⟨K, u, d, hK, hu, hd, hA, hB⟩ := h
  have key : ∀ i, u i - d i + ∑ r ∈ N, K r * dl r i = 0 ∨ l i = 1 := by
    intro i
    by_cases h1 : l i = 1
    · exact Or.inr h1
    · left
      have e : sA N K l i - sB N K l i = (∑ r ∈ N, K r * dl r i) * (l i - 1) := by
        rw [sA, sB, ← Finset.sum_sub_distrib, Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ => by ring
      rw [hA, hB] at e
      have : (u i - d i + ∑ r ∈ N, K r * dl r i) * (l i - 1) = 0 := by linear_combination -e
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 h1)
  -- where `l i = 1` the inflow and outflow are free: choose them large
  set S : Fin 3 → ℝ := fun i => ∑ r ∈ N, K r * dl r i with hS
  set d' : Fin 3 → ℝ := fun i => if l i = 1 then |S i| + 1 else d i with hd'
  have d'pos : ∀ i, 0 < d' i := by intro i; simp only [hd']; split <;> [positivity; exact hd i]
  have u'pos : ∀ i, 0 < d' i - S i := by
    intro i; simp only [hd']; split
    · linarith [le_abs_self (S i)]
    · rename_i h; have := (key i).resolve_right h; have := hu i; simp only [hS]; linarith
  refine ⟨K, fun i => d' i - S i, d', fun _ => 1, l, hK, u'pos, d'pos, fun _ => one_pos, hl, fun h => hne h.symm,
    fun i => ?_, fun i => ?_⟩
  · simp only [field, mono_one, mul_one, hS]; ring
  · have e : ∑ r ∈ N, K r * mono l r.1 * dl r i = sA N K l i + S i := by
      rw [sA, hS, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ => by ring
    simp only [field]
    rw [e, hA]
    by_cases h : l i = 1
    · rw [h]; ring
    · simp only [hd', h, if_false]; ring

/-- Permuting the species. -/
lemma Two.perm {N : Finset Rx} {l : Fin 3 → ℝ} (h : Two N l) (s : Equiv.Perm (Fin 3)) : Two (N.image (pmr s)) (l ∘ s) := by
  obtain ⟨K, u, d, hK, hu, hd, hA, hB⟩ := h
  have back : ∀ r, pmr s⁻¹ (pmr s r) = r := fun r => by rw [pmr_pmr, mul_inv_cancel, pmr_one]
  refine ⟨fun r => K (pmr s⁻¹ r), u ∘ s, d ∘ s, fun r hr => ?_, fun i => hu _, fun i => hd _, fun i => ?_, fun i => ?_⟩
  · obtain ⟨r0, h0, rfl⟩ := Finset.mem_image.1 hr
    simpa only [back] using hK r0 h0
  · rw [sA, Finset.sum_image fun a _ b _ h => pmr_inj s h]
    refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) (hA (s i))
    rw [back, dl_pmr, show (pmr s r).1 = pm s r.1 from rfl, mono_pm]
  · rw [sB, Finset.sum_image fun a _ b _ h => pmr_inj s h]
    refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) (hB (s i))
    rw [back, dl_pmr, show (pmr s r).1 = pm s r.1 from rfl, mono_pm]; rfl

end CSTR3

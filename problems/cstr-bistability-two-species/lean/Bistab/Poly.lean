import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Bistab.Defs

/-!
# The two balances as polynomials of degree two

`lc rx k w = Σ k e · w e` for an integer weight `w`.  The twelve coefficients of the two balances are of this form, so a linear
inequality between coefficients holds for all constants as soon as it holds reaction by reaction (`lc_le`).
-/

namespace Bistab

/-- `Σ k e · w e`. -/
noncomputable def lc (rx : List Rx) (k : Rx → ℝ) (w : Rx → ℤ) : ℝ := (rx.map fun e => k e * (w e : ℝ)).sum

lemma lc_nonneg {rx : List Rx} {k : Rx → ℝ} {w : Rx → ℤ} (hk : ∀ e ∈ rx, 0 < k e) (hw : ∀ e ∈ rx, 0 ≤ w e) : 0 ≤ lc rx k w := by
  refine List.sum_nonneg fun t ht => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 ht
  exact mul_nonneg (hk e he).le (by exact_mod_cast hw e he)

lemma lc_lin (rx : List Rx) (k : Rx → ℝ) (α β : ℤ) (v w : Rx → ℤ) :
    lc rx k (fun e => α * v e + β * w e) = α * lc rx k v + β * lc rx k w := by
  induction rx with
  | nil => simp [lc]
  | cons e rx ih =>
    simp only [lc, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; push_cast; ring

/-- Coefficients: `Aᵢ x`, `Bᵢ y`, ... in the balance of `A` (`w1`) and of `B` (`w2`), for the source complex `a`. -/
def w1 (a : ℕ × ℕ) (e : Rx) : ℤ := if e.1 = a then (e.2.1 : ℤ) - e.1.1 else 0
def w2 (a : ℕ × ℕ) (e : Rx) : ℤ := if e.1 = a then (e.2.2 : ℤ) - e.1.2 else 0

lemma lc_eq {rx : List Rx} {k : Rx → ℝ} (hk : ∀ e ∈ rx, 0 < k e) {α β : ℤ} {v w : Rx → ℤ} (h : ∀ e ∈ rx, 0 ≤ α * v e + β * w e) :
    0 ≤ α * lc rx k v + β * lc rx k w := by
  rw [← lc_lin]; exact lc_nonneg hk h

section
variable {rx : List Rx} (hr : ∀ e ∈ rx, e.1 ∈ complexes) (k : Rx → ℝ) (φ : ℕ × ℕ → ℝ)
include hr

/-- A sum over the reactions, collected by source complex. -/
lemma tot1 : tot rx k φ g1 = φ (0, 0) * lc rx k (w1 (0, 0)) + φ (1, 0) * lc rx k (w1 (1, 0)) + φ (0, 1) * lc rx k (w1 (0, 1)) +
    φ (2, 0) * lc rx k (w1 (2, 0)) + φ (1, 1) * lc rx k (w1 (1, 1)) + φ (0, 2) * lc rx k (w1 (0, 2)) := by
  induction rx with
  | nil => simp [tot, lc]
  | cons e rx ih =>
    have ih := ih fun e he => hr e (List.mem_cons_of_mem _ he)
    have h := hr e List.mem_cons_self
    simp only [tot, lc, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    obtain ⟨a, b⟩ := e
    simp only [complexes, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [w1, g1] <;> ring

lemma tot2 : tot rx k φ g2 = φ (0, 0) * lc rx k (w2 (0, 0)) + φ (1, 0) * lc rx k (w2 (1, 0)) + φ (0, 1) * lc rx k (w2 (0, 1)) +
    φ (2, 0) * lc rx k (w2 (2, 0)) + φ (1, 1) * lc rx k (w2 (1, 1)) + φ (0, 2) * lc rx k (w2 (0, 2)) := by
  induction rx with
  | nil => simp [tot, lc]
  | cons e rx ih =>
    have ih := ih fun e he => hr e (List.mem_cons_of_mem _ he)
    have h := hr e List.mem_cons_self
    simp only [tot, lc, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    obtain ⟨a, b⟩ := e
    simp only [complexes, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [w2, g2] <;> ring

end

/-- Two states of one quadratic system `f = a + A x + B y - C x² - S x y + E y²`, `g = b + L x + G y + H x² + I x y - Q y²`,
both steady, with positive determinant, positive and different. -/
structure Two (a A B C S E b L G H I Q x y X Y : ℝ) : Prop where
  a0 : 0 < a
  b0 : 0 < b
  B0 : 0 ≤ B
  C0 : 0 ≤ C
  E0 : 0 ≤ E
  L0 : 0 ≤ L
  H0 : 0 ≤ H
  Q0 : 0 ≤ Q
  x0 : 0 < x
  y0 : 0 < y
  X0 : 0 < X
  Y0 : 0 < Y
  ne : (x, y) ≠ (X, Y)
  f : a + A * x + B * y - C * x ^ 2 - S * (x * y) + E * y ^ 2 = 0
  g : b + L * x + G * y + H * x ^ 2 + I * (x * y) - Q * y ^ 2 = 0
  f' : a + A * X + B * Y - C * X ^ 2 - S * (X * Y) + E * Y ^ 2 = 0
  g' : b + L * X + G * Y + H * X ^ 2 + I * (X * Y) - Q * Y ^ 2 = 0
  d : 0 < (A - 2 * C * x - S * y) * (G + I * x - 2 * Q * y) - (B - S * x + 2 * E * y) * (L + 2 * H * x + I * y)
  d' : 0 < (A - 2 * C * X - S * Y) * (G + I * X - 2 * Q * Y) - (B - S * X + 2 * E * Y) * (L + 2 * H * X + I * Y)

lemma dirs_le : ∀ e ∈ dirs, e.1 ∈ complexes ∧ e.2.1 ≤ 2 ∧ e.2.2 ≤ 2 ∧ (0 ≤ w1 (0, 0) e ∧ 0 ≤ w2 (0, 0) e) ∧
    0 ≤ w1 (0, 1) e ∧ 0 ≤ -w1 (2, 0) e ∧ 0 ≤ w1 (0, 2) e ∧ 0 ≤ w2 (1, 0) e ∧ 0 ≤ w2 (2, 0) e ∧ 0 ≤ -w2 (0, 2) e := by decide +kernel

/-- Two stable states of a network are two states of its quadratic system. -/
theorem stable_two {rx : List Rx} (hd : ∀ e ∈ rx, e ∈ dirs) {k : Rx → ℝ} {u1 u2 d1 d2 x y X Y : ℝ} (hk : ∀ e ∈ rx, 0 < k e)
    (hu1 : 0 < u1) (hu2 : 0 < u2) (hne : (x, y) ≠ (X, Y)) (s : Stable rx k u1 u2 d1 d2 x y) (s' : Stable rx k u1 u2 d1 d2 X Y) :
      Two (u1 + lc rx k (w1 (0, 0))) (lc rx k (w1 (1, 0)) - d1) (lc rx k (w1 (0, 1))) (-lc rx k (w1 (2, 0))) (-lc rx k (w1 (1, 1))) (lc rx k (w1 (0, 2)))
        (u2 + lc rx k (w2 (0, 0))) (lc rx k (w2 (1, 0))) (lc rx k (w2 (0, 1)) - d2) (lc rx k (w2 (2, 0))) (lc rx k (w2 (1, 1))) (-lc rx k (w2 (0, 2))) x y X Y := by
  obtain ⟨hx, hy, ex, ey, -, hD⟩ := s
  obtain ⟨hX, hY, eX, eY, -, hD'⟩ := s'
  have hr : ∀ e ∈ rx, e.1 ∈ complexes := fun e he => (dirs_le e (hd e he)).1
  have N : ∀ w : Rx → ℤ, (∀ e ∈ dirs, 0 ≤ w e) → 0 ≤ lc rx k w := fun w hw => lc_nonneg hk fun e he => hw e (hd e he)
  have M : ∀ w : Rx → ℤ, (∀ e ∈ dirs, 0 ≤ -w e) → 0 ≤ -lc rx k w := fun w hw => by
    have := lc_eq (α := -1) (β := 0) (v := w) (w := w) hk fun e he => by have := hw e (hd e he); linarith
    push_cast at this; linarith
  have a1 := N _ fun e he => (dirs_le e he).2.2.2.1.1
  have a2 := N _ fun e he => (dirs_le e he).2.2.2.1.2
  simp only [f1, f2, de, j11, j12, j21, j22, tot1 hr, tot2 hr, mo, mox, moy] at ex ey eX eY hD hD'
  norm_num at ex ey eX eY hD hD'
  exact
    { a0 := by linarith
      b0 := by linarith
      B0 := N _ fun e he => (dirs_le e he).2.2.2.2.1
      C0 := M _ fun e he => (dirs_le e he).2.2.2.2.2.1
      E0 := N _ fun e he => (dirs_le e he).2.2.2.2.2.2.1
      L0 := N _ fun e he => (dirs_le e he).2.2.2.2.2.2.2.1
      H0 := N _ fun e he => (dirs_le e he).2.2.2.2.2.2.2.2.1
      Q0 := M _ fun e he => (dirs_le e he).2.2.2.2.2.2.2.2.2
      x0 := hx
      y0 := hy
      X0 := hX
      Y0 := hY
      ne := hne
      f := by linear_combination ex
      g := by linear_combination ey
      f' := by linear_combination eX
      g' := by linear_combination eY
      d := by linear_combination hD
      d' := by linear_combination hD' }

/-- Two different positive states differ in the amount of `A`. -/
lemma Two.x_ne {a A B C S E b L G H I Q x y X Y : ℝ} (h : Two a A B C S E b L G H I Q x y X Y) : x ≠ X := by
  rintro rfl
  have hy : y ≠ Y := fun e => h.ne (by rw [e])
  have e1 : (y - Y) * (G + I * x - Q * (y + Y)) = 0 := by linear_combination h.g - h.g'
  have e2 : G + I * x - Q * (y + Y) = 0 := (mul_eq_zero.1 e1).resolve_left (sub_ne_zero.2 hy)
  have e3 : b + L * x + H * x ^ 2 + Q * (y * Y) = 0 := by linear_combination h.g - y * e2
  have := h.b0; have := h.x0; have := h.y0; have := h.Y0; have := h.L0; have := h.H0; have := h.Q0
  have : 0 < b + L * x + H * x ^ 2 + Q * (y * Y) := by positivity
  linarith

lemma Two.symm {a A B C S E b L G H I Q x y X Y : ℝ} (h : Two a A B C S E b L G H I Q x y X Y) :
    Two a A B C S E b L G H I Q X Y x y :=
  ⟨h.a0, h.b0, h.B0, h.C0, h.E0, h.L0, h.H0, h.Q0, h.X0, h.Y0, h.x0, h.y0, h.ne.symm, h.f', h.g', h.f, h.g, h.d', h.d⟩

/-- Two different positive states differ in the amount of `B`. -/
lemma Two.y_ne {a A B C S E b L G H I Q x y X Y : ℝ} (h : Two a A B C S E b L G H I Q x y X Y) : y ≠ Y := by
  rintro rfl
  have hx : x ≠ X := h.x_ne
  have e1 : (x - X) * (A - S * y - C * (x + X)) = 0 := by linear_combination h.f - h.f'
  have e2 : A - S * y - C * (x + X) = 0 := (mul_eq_zero.1 e1).resolve_left (sub_ne_zero.2 hx)
  have e3 : a + B * y + E * y ^ 2 + C * (x * X) = 0 := by linear_combination h.f - x * e2
  have := h.a0; have := h.x0; have := h.y0; have := h.X0; have := h.B0; have := h.E0; have := h.C0
  have : 0 < a + B * y + E * y ^ 2 + C * (x * X) := by positivity
  linarith

/-- Two stable states of a network differ in both species. -/
theorem states_ne {rx : List Rx} (hd : ∀ e ∈ rx, e ∈ dirs) {k : Rx → ℝ} {u1 u2 d1 d2 x y X Y : ℝ} (hk : ∀ e ∈ rx, 0 < k e)
    (hu1 : 0 < u1) (hu2 : 0 < u2) (hne : (x, y) ≠ (X, Y)) (s : Stable rx k u1 u2 d1 d2 x y) (s' : Stable rx k u1 u2 d1 d2 X Y) :
    x ≠ X ∧ y ≠ Y :=
  ⟨(stable_two hd hk hu1 hu2 hne s s').x_ne, (stable_two hd hk hu1 hu2 hne s s').y_ne⟩

/-- **The trace is negative at every positive steady state**, so stability is the sign of the determinant. -/
theorem trace_neg {rx : List Rx} (hd : ∀ e ∈ rx, e ∈ dirs) {k : Rx → ℝ} {u1 u2 d1 d2 x y : ℝ} (hk : ∀ e ∈ rx, 0 < k e)
    (hu1 : 0 < u1) (hu2 : 0 < u2) (hx : 0 < x) (hy : 0 < y) (ex : f1 rx k u1 d1 x y = 0) (ey : f2 rx k u2 d2 x y = 0) :
    tr rx k d1 d2 x y < 0 := by
  have hr : ∀ e ∈ rx, e.1 ∈ complexes := fun e he => (dirs_le e (hd e he)).1
  have N : ∀ w : Rx → ℤ, (∀ e ∈ dirs, 0 ≤ w e) → 0 ≤ lc rx k w := fun w hw => lc_nonneg hk fun e he => hw e (hd e he)
  have M : ∀ w : Rx → ℤ, (∀ e ∈ dirs, 0 ≤ -w e) → 0 ≤ -lc rx k w := fun w hw => by
    have := lc_eq (α := -1) (β := 0) (v := w) (w := w) hk fun e he => by have := hw e (hd e he); linarith
    push_cast at this; linarith
  have a1 := N _ fun e he => (dirs_le e he).2.2.2.1.1
  have a2 := N _ fun e he => (dirs_le e he).2.2.2.1.2
  have b1 := N _ fun e he => (dirs_le e he).2.2.2.2.1
  have b2 := M _ fun e he => (dirs_le e he).2.2.2.2.2.1
  have b3 := N _ fun e he => (dirs_le e he).2.2.2.2.2.2.1
  have b4 := N _ fun e he => (dirs_le e he).2.2.2.2.2.2.2.1
  have b5 := N _ fun e he => (dirs_le e he).2.2.2.2.2.2.2.2.1
  have b6 := M _ fun e he => (dirs_le e he).2.2.2.2.2.2.2.2.2
  simp only [f1, f2, tr, j11, j22, tot1 hr, tot2 hr, mo, mox, moy] at ex ey ⊢
  norm_num at ex ey ⊢
  have p : ∀ {A B z : ℝ}, 0 < z → z * A + B = 0 → 0 < B → A < 0 := fun {A B z} hz h hB => by
    by_contra hc
    have := mul_nonneg hz.le (not_lt.1 hc); linarith
  have t1 := p (A := -d1 + (lc rx k (w1 (1, 0)) + 2 * x * lc rx k (w1 (2, 0)) + y * lc rx k (w1 (1, 1))))
    (B := u1 + lc rx k (w1 (0, 0)) + y * lc rx k (w1 (0, 1)) + x ^ 2 * -lc rx k (w1 (2, 0)) + y ^ 2 * lc rx k (w1 (0, 2)))
    hx (by linear_combination ex) (by positivity)
  have t2 := p (A := -d2 + (lc rx k (w2 (0, 1)) + 2 * y * lc rx k (w2 (0, 2)) + x * lc rx k (w2 (1, 1))))
    (B := u2 + lc rx k (w2 (0, 0)) + x * lc rx k (w2 (1, 0)) + y ^ 2 * -lc rx k (w2 (0, 2)) + x ^ 2 * lc rx k (w2 (2, 0)))
    hy (by linear_combination ey) (by positivity)
  linarith

end Bistab

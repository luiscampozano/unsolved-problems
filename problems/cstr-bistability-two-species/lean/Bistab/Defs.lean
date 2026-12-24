import CSTR.TwoTanks

/-!
# Fully open networks on two species, stability and bistability

A complex is `(p, q)`: `p` molecules of `A` and `q` of `B`.  A reaction is a pair of complexes `(source, target)`.
A network is a list of reactions `rx`; `k e > 0` is the rate constant of reaction `e`.  Fully open means that there is also
inflow (`u₁, u₂ > 0`) and outflow (`d₁ x, d₂ y` with `d₁, d₂ > 0`) of both species.  With mass-action kinetics:

  dx/dt = f₁ = u₁ - d₁ x + Σ k x^p y^q (p' - p),    dy/dt = f₂ = u₂ - d₂ y + Σ k x^p y^q (q' - q).

`Stable`: a steady state whose Jacobian matrix has negative trace and positive determinant (`Meaning.lean` proves that this is
the same as: both eigenvalues have negative real part).  `Bistable`: two different positive stable steady states for the same
positive constants.  The definitions are written over any field, so that witnesses can be checked over `ℚ`.
-/

namespace Bistab

/-- A reaction `(p, q) → (p', q')`. -/
abbrev Rx := (ℕ × ℕ) × (ℕ × ℕ)

section
variable {K : Type} [Field K]

/-- Molecules of `A` gained in the reaction. -/
def g1 (e : Rx) : K := (e.2.1 : K) - e.1.1
/-- Molecules of `B` gained in the reaction. -/
def g2 (e : Rx) : K := (e.2.2 : K) - e.1.2

/-- `x^p y^q`. -/
def mo (x y : K) (a : ℕ × ℕ) : K := x ^ a.1 * y ^ a.2
/-- `∂(x^p y^q)/∂x`. -/
def mox (x y : K) (a : ℕ × ℕ) : K := (a.1 : K) * x ^ (a.1 - 1) * y ^ a.2
/-- `∂(x^p y^q)/∂y`. -/
def moy (x y : K) (a : ℕ × ℕ) : K := x ^ a.1 * ((a.2 : K) * y ^ (a.2 - 1))

/-- `Σ k e · φ(source of e) · γ e` over the reactions of the network. -/
def tot (rx : List Rx) (k : Rx → K) (φ : ℕ × ℕ → K) (γ : Rx → K) : K := (rx.map fun e => k e * (φ e.1 * γ e)).sum

/-- Balance of `A`. -/
def f1 (rx : List Rx) (k : Rx → K) (u1 d1 x y : K) : K := u1 - d1 * x + tot rx k (mo x y) g1
/-- Balance of `B`. -/
def f2 (rx : List Rx) (k : Rx → K) (u2 d2 x y : K) : K := u2 - d2 * y + tot rx k (mo x y) g2

/-- The four entries of the Jacobian matrix. -/
def j11 (rx : List Rx) (k : Rx → K) (d1 x y : K) : K := -d1 + tot rx k (mox x y) g1
def j12 (rx : List Rx) (k : Rx → K) (x y : K) : K := tot rx k (moy x y) g1
def j21 (rx : List Rx) (k : Rx → K) (x y : K) : K := tot rx k (mox x y) g2
def j22 (rx : List Rx) (k : Rx → K) (d2 x y : K) : K := -d2 + tot rx k (moy x y) g2

/-- Trace and determinant of the Jacobian matrix. -/
def tr (rx : List Rx) (k : Rx → K) (d1 d2 x y : K) : K := j11 rx k d1 x y + j22 rx k d2 x y
def de (rx : List Rx) (k : Rx → K) (d1 d2 x y : K) : K :=
  j11 rx k d1 x y * j22 rx k d2 x y - j12 rx k x y * j21 rx k x y

/-- `(x, y)` is a positive steady state with negative trace and positive determinant. -/
def Stable [LT K] (rx : List Rx) (k : Rx → K) (u1 u2 d1 d2 x y : K) : Prop :=
  0 < x ∧ 0 < y ∧ f1 rx k u1 d1 x y = 0 ∧ f2 rx k u2 d2 x y = 0 ∧ tr rx k d1 d2 x y < 0 ∧ 0 < de rx k d1 d2 x y

end

/-- **Bistability**: some positive constants give two different positive stable steady states. -/
def Bistable (rx : List Rx) : Prop :=
  ∃ (k : Rx → ℝ) (u1 u2 d1 d2 x y X Y : ℝ), (∀ e ∈ rx, 0 < k e) ∧ 0 < u1 ∧ 0 < u2 ∧ 0 < d1 ∧ 0 < d2 ∧ (x, y) ≠ (X, Y) ∧
    Stable rx k u1 u2 d1 d2 x y ∧ Stable rx k u1 u2 d1 d2 X Y

/-- Bistability with **equal outflow constants** (one common dilution rate). -/
def BistableEq (rx : List Rx) : Prop :=
  ∃ (k : Rx → ℝ) (u1 u2 d x y X Y : ℝ), (∀ e ∈ rx, 0 < k e) ∧ 0 < u1 ∧ 0 < u2 ∧ 0 < d ∧ (x, y) ≠ (X, Y) ∧
    Stable rx k u1 u2 d d x y ∧ Stable rx k u1 u2 d d X Y

theorem BistableEq.toBistable {rx : List Rx} (h : BistableEq rx) : Bistable rx := by
  obtain ⟨k, u1, u2, d, x, y, X, Y, hk, h1, h2, h3, hne, hs, ht⟩ := h
  exact ⟨k, u1, u2, d, d, x, y, X, Y, hk, h1, h2, h3, h3, hne, hs, ht⟩

/-- The six complexes `0, A, B, 2A, A+B, 2B`. -/
def complexes : List (ℕ × ℕ) := [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]

/-- Inflow or outflow: `0 → A`, `0 → B`, `A → 0`, `B → 0`. -/
def isFlow (e : Rx) : Bool := e == ((0, 0), (1, 0)) || e == ((0, 0), (0, 1)) || e == ((1, 0), (0, 0)) || e == ((0, 1), (0, 0))

/-- All reactions between two different complexes that are not flow reactions. -/
def dirs : List Rx := complexes.flatMap fun a => (complexes.filter fun b => a != b && !isFlow (a, b)).map fun b => (a, b)

theorem dirs_length : dirs.length = 26 ∧ dirs.Nodup := by decide +kernel

theorem mem_dirs {e : Rx} : e ∈ dirs ↔ e.1 ∈ complexes ∧ e.2 ∈ complexes ∧ e.1 ≠ e.2 ∧ isFlow e = false := by
  obtain ⟨a, b⟩ := e
  simp only [dirs, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha, b', ⟨hb, h⟩, rfl, rfl⟩
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at h
    exact ⟨ha, hb, h.1, h.2⟩
  · rintro ⟨ha, hb, h, h'⟩
    exact ⟨a, ha, b, ⟨hb, by simp [h, h']⟩, rfl, rfl⟩

/-- Exchange of `A` and `B` in a reaction. -/
def sw (e : Rx) : Rx := ((e.1.2, e.1.1), (e.2.2, e.2.1))

@[simp] lemma sw_sw (e : Rx) : sw (sw e) = e := rfl

lemma dirs_sw : ∀ e ∈ dirs, sw e ∈ dirs := by decide +kernel

lemma sw_inj {a b : Rx} (h : sw a = sw b) : a = b := by rw [← sw_sw a, h, sw_sw]

end Bistab

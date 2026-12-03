import CSTR.NondegBridge
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Real.Basic

open Filter

/-!
# Bridge: the entries of `jac` are the partial derivatives of the field

The field `rhs`, the monomials and `jac` are copied for any nontrivially normed field `𝕜`
(`rhsG`, `monoG`, `jacG`); over `ℚ` they are the definitions of `Basic.lean`/`Nondeg.lean` (`rfl`).
Over `ℝ`, with the rational data cast to `ℝ`, the entry `(i, j)` of `jac` is the derivative of
species `i` of the field along coordinate `j`.
-/

namespace CSTR

section
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

def monoG (x : List 𝕜) (a : List ℕ) : 𝕜 := (List.zipWith (fun xi ai => xi ^ ai) x a).prod

def rateG (x : List 𝕜) (i : ℕ) : List ((List ℕ × List ℕ) × 𝕜) → 𝕜
  | [] => 0
  | ((a, b), k) :: rs => k * monoG x a * (((b.getD i 0 : ℕ) : 𝕜) - ((a.getD i 0 : ℕ) : 𝕜)) + rateG x i rs

def drateG (x : List 𝕜) (i j : ℕ) : List ((List ℕ × List ℕ) × 𝕜) → 𝕜
  | [] => 0
  | ((a, b), k) :: rs => k * (((a.getD j 0 : ℕ) : 𝕜) * monoG x (lower a j)) *
      (((b.getD i 0 : ℕ) : 𝕜) - ((a.getD i 0 : ℕ) : 𝕜)) + drateG x i j rs

def rhsG (n : ℕ) (rx : List (List ℕ × List ℕ)) (k u d x : List 𝕜) : List 𝕜 :=
  (List.range n).map fun i => u.getD i 0 - d.getD i 0 * x.getD i 0 + rateG x i (rx.zip k)

def jacG (n : ℕ) (rx : List (List ℕ × List ℕ)) (k d x : List 𝕜) : List (List 𝕜) :=
  (List.range n).map fun i => (List.range n).map fun j =>
    (if i = j then -(d.getD i 0) else 0) + drateG x i j (rx.zip k)

theorem lower_cons_zero (a0 : ℕ) (as : List ℕ) : lower (a0 :: as) 0 = (a0 - 1) :: as := by
  apply List.ext_getElem (by simp [lower])
  intro m h1 h2
  cases m <;> simp [lower]

theorem lower_cons_succ (a0 : ℕ) (as : List ℕ) (j : ℕ) : lower (a0 :: as) (j + 1) = a0 :: lower as j := by
  apply List.ext_getElem (by simp [lower])
  intro m h1 h2
  cases m <;> simp [lower]

theorem hasDerivAt_monoG : ∀ (x : List 𝕜) (a : List ℕ) (j : ℕ) (hj : j < x.length),
    HasDerivAt (fun t => monoG (x.set j t) a) (((a.getD j 0 : ℕ) : 𝕜) * monoG x (lower a j)) x[j]
  | [], _, _, hj => by simp at hj
  | x0 :: xs, [], j, hj => by
    simp only [monoG, List.zipWith_nil_right, List.prod_nil, List.getD_nil, Nat.cast_zero, zero_mul]
    exact hasDerivAt_const _ _
  | x0 :: xs, a0 :: as, 0, hj => by
    have h := (hasDerivAt_pow a0 x0).mul_const (monoG xs as)
    simp only [List.set_cons_zero, List.getElem_cons_zero, List.getD_cons_zero, lower_cons_zero]
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · simp [monoG]
    · simp [monoG]; ring
  | x0 :: xs, a0 :: as, j + 1, hj => by
    have h := (hasDerivAt_monoG xs as j (by simpa using hj)).const_mul (x0 ^ a0)
    simp only [List.set_cons_succ, List.getElem_cons_succ, List.getD_cons_succ, lower_cons_succ]
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · simp [monoG]
    · simp [monoG]; ring

theorem hasDerivAt_rateG (x : List 𝕜) (i j : ℕ) (hj : j < x.length) :
    ∀ rs : List ((List ℕ × List ℕ) × 𝕜),
    HasDerivAt (fun t => rateG (x.set j t) i rs) (drateG x i j rs) x[j]
  | [] => by simp only [rateG, drateG]; exact hasDerivAt_const _ _
  | ((a, b), k) :: rs => by
    have h : HasDerivAt (fun t => k * monoG (x.set j t) a * (((b.getD i 0 : ℕ) : 𝕜) - ((a.getD i 0 : ℕ) : 𝕜))
        + rateG (x.set j t) i rs)
        (k * (((a.getD j 0 : ℕ) : 𝕜) * monoG x (lower a j)) * (((b.getD i 0 : ℕ) : 𝕜) - ((a.getD i 0 : ℕ) : 𝕜))
        + drateG x i j rs) x[j] :=
      HasDerivAt.add (((hasDerivAt_monoG x a j hj).const_mul k).mul_const _) (hasDerivAt_rateG x i j hj rs)
    simpa only [rateG, drateG] using h

/-- Entry `(i, j)` of `jacG` is the derivative of species `i` of `rhsG` along coordinate `j`. -/
theorem jacG_hasDerivAt (n : ℕ) (rx : List (List ℕ × List ℕ)) (k u d x : List 𝕜) (hx : x.length = n)
    (i j : ℕ) (hi : i < n) (hj : j < n) :
    HasDerivAt (fun t => (rhsG n rx k u d (x.set j t)).getD i 0)
      (((jacG n rx k d x).getD i []).getD j 0) (x[j]'(by omega)) := by
  have hjx : j < x.length := by omega
  have hr := hasDerivAt_rateG x i j hjx (rx.zip k)
  have hcoord : HasDerivAt (fun t => (x.set j t).getD i 0) (if i = j then 1 else 0) (x[j]'hjx) := by
    by_cases hij : i = j
    · subst hij
      simp only [if_true]
      have : (fun t => (x.set i t).getD i 0) = fun t => t := by
        funext t; simp [List.getD_eq_getElem?_getD, hjx]
      rw [this]; exact hasDerivAt_id _
    · simp only [hij, if_false]
      have : (fun t => (x.set j t).getD i 0) = fun _ => x.getD i 0 := by
        funext t; simp [List.getD_eq_getElem?_getD, Ne.symm hij]
      rw [this]; exact hasDerivAt_const _ _
  have h : HasDerivAt (fun t => u.getD i 0 - d.getD i 0 * (x.set j t).getD i 0 + rateG (x.set j t) i (rx.zip k))
      (-(d.getD i 0 * if i = j then 1 else 0) + drateG x i j (rx.zip k)) (x[j]'hjx) :=
    HasDerivAt.add ((hcoord.const_mul (d.getD i 0)).const_sub (u.getD i 0)) hr
  have e1 : (fun t => (rhsG n rx k u d (x.set j t)).getD i 0) =
      fun t => u.getD i 0 - d.getD i 0 * (x.set j t).getD i 0 + rateG (x.set j t) i (rx.zip k) := by
    funext t; simp [rhsG, List.getD_eq_getElem?_getD, hi]
  rw [e1]
  refine h.congr_deriv ?_
  simp [jacG, List.getD_eq_getElem?_getD, hi, hj]
  split_ifs <;> ring

end

/-- Over `ℚ`, the generic definitions are those of `Basic.lean` and `Nondeg.lean`. -/
theorem monoG_rat : (monoG : List ℚ → List ℕ → ℚ) = mono := rfl

theorem rateG_rat (x : List ℚ) (i : ℕ) : ∀ rs, rateG x i rs = rate x i rs
  | [] => rfl
  | ((a, b), k) :: rs => by simp only [rateG, rate, monoG_rat, rateG_rat x i rs]

theorem drateG_rat (x : List ℚ) (i j : ℕ) : ∀ rs, drateG x i j rs = drate x i j rs
  | [] => rfl
  | ((a, b), k) :: rs => by simp only [drateG, drate, dmono, monoG_rat, drateG_rat x i j rs]

theorem rhsG_rat (n : ℕ) (rx : List (List ℕ × List ℕ)) (k u d x : List ℚ) : rhsG n rx k u d x = rhs n rx k u d x := by
  simp only [rhsG, rhs, rateG_rat]

theorem jacG_rat (n : ℕ) (rx : List (List ℕ × List ℕ)) (k d x : List ℚ) : jacG n rx k d x = jac n rx k d x := by
  simp only [jacG, jac, drateG_rat]

/-! ### Casting the rational data to `ℝ` -/

section cast

/-- Cast a list of rationals to reals. -/
abbrev castL (v : List ℚ) : List ℝ := List.map (fun q : ℚ => (Rat.cast q : ℝ)) v

theorem getD_castL (v : List ℚ) (i : ℕ) : (castL v).getD i 0 = ((v.getD i 0 : ℚ) : ℝ) := by
  simp only [castL, List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases v[i]? with _ | q <;> simp

theorem monoG_cast (x : List ℚ) (a : List ℕ) : monoG (castL x) a = ((monoG x a : ℚ) : ℝ) := by
  have h := map_list_prod (Rat.castHom ℝ) (List.zipWith (fun xi ai => xi ^ ai) x a)
  simp only [monoG, castL, List.zipWith_map_left]
  rw [List.map_zipWith] at h
  simpa using h.symm

theorem zip_castL (rx : List (List ℕ × List ℕ)) (k : List ℚ) :
    rx.zip (castL k) = (rx.zip k).map fun p => (p.1, ((p.2 : ℚ) : ℝ)) := by
  rw [castL, List.zip_map_right]; rfl

theorem rateG_cast (x : List ℚ) (i : ℕ) : ∀ rs : List ((List ℕ × List ℕ) × ℚ),
    rateG (castL x) i (rs.map fun p => (p.1, ((p.2 : ℚ) : ℝ))) = ((rateG x i rs : ℚ) : ℝ)
  | [] => by simp [rateG]
  | ((a, b), k) :: rs => by
    simp only [List.map_cons, rateG, rateG_cast x i rs, monoG_cast]; push_cast; ring

theorem drateG_cast (x : List ℚ) (i j : ℕ) : ∀ rs : List ((List ℕ × List ℕ) × ℚ),
    drateG (castL x) i j (rs.map fun p => (p.1, ((p.2 : ℚ) : ℝ))) = ((drateG x i j rs : ℚ) : ℝ)
  | [] => by simp [drateG]
  | ((a, b), k) :: rs => by
    simp only [List.map_cons, drateG, drateG_cast x i j rs, monoG_cast]; push_cast; ring

/-- The real field at the cast point is the cast of the rational field, so the steady states of the
witnesses are steady states of the real field. -/
theorem rhsG_cast (n : ℕ) (rx : List (List ℕ × List ℕ)) (k u d x : List ℚ) :
    rhsG n rx (castL k) (castL u) (castL d) (castL x) = castL (rhs n rx k u d x) := by
  rw [← rhsG_rat]
  simp only [rhsG, castL, List.map_map]
  apply List.map_congr_left
  intro i _
  have := rateG_cast x i (rx.zip k)
  rw [← zip_castL] at this
  simp only [Function.comp, getD_castL] at *
  rw [this]; push_cast; ring

theorem jacG_cast_entry (n : ℕ) (rx : List (List ℕ × List ℕ)) (k d x : List ℚ) (i j : ℕ) (hi : i < n) (hj : j < n) :
    ((jacG n rx (castL k) (castL d) (castL x)).getD i []).getD j 0 = ((((jac n rx k d x).getD i []).getD j 0 : ℚ) : ℝ) := by
  rw [← jacG_rat]
  have e : ∀ (M : List (List ℚ)), M = jacG n rx k d x → (M.getD i []).getD j 0 =
      (if i = j then -(d.getD i 0) else 0) + drateG x i j (rx.zip k) := by
    rintro M rfl; simp [jacG, List.getD_eq_getElem?_getD, hi, hj]
  have eR : ((jacG n rx (castL k) (castL d) (castL x)).getD i []).getD j 0 =
      (if i = j then -((castL d).getD i 0) else 0) + drateG (castL x) i j (rx.zip (castL k)) := by
    simp [jacG, List.getD_eq_getElem?_getD, hi, hj]
  rw [eR, e _ rfl, zip_castL, drateG_cast, getD_castL]
  split_ifs <;> push_cast <;> ring

/-- **Bridge.** For rational data with `x` of length `n`: every entry `(i, j)` of `jac` is the partial
derivative, along coordinate `j`, of species `i` of the real mass-action field at `x`; and `detL` of
`jac` is the determinant (`Matrix.det`) of that matrix of partial derivatives. So `NondegMultistationary`
is nondegeneracy in the usual sense: the Jacobian of the real field is invertible at both steady states. -/
theorem jac_is_jacobian (n : ℕ) (rx : List (List ℕ × List ℕ)) (k u d x : List ℚ) (hx : x.length = n) :
    (∀ (i j : Fin n), HasDerivAt
      (fun t : ℝ => (rhsG n rx (castL k) (castL u) (castL d) ((castL x).set j t)).getD i 0)
      (((toMat n (jac n rx k d x)) i j : ℚ) : ℝ) ((x.getD j 0 : ℚ) : ℝ)) ∧
    ((toMat n (jac n rx k d x)).map fun q => (q : ℝ)).det = ((detL n (jac n rx k d x) : ℚ) : ℝ) := by
  refine ⟨fun i j => ?_, ?_⟩
  · have hxl : (castL x).length = n := by simp [hx]
    have h := jacG_hasDerivAt n rx (castL k) (castL u) (castL d) (castL x) hxl i j i.2 j.2
    have hpt : (castL x)[(j : ℕ)]'(by omega) = ((x.getD j 0 : ℚ) : ℝ) := by
      simp [castL, List.getD_eq_getElem?_getD, show (j : ℕ) < x.length by omega]
    rw [hpt, jacG_cast_entry n rx k d x i j i.2 j.2] at h
    simpa [toMat] using h
  · rw [detL_eq_det]
    exact ((Rat.castHom ℝ).map_det (toMat n (jac n rx k d x))).symm

/-- A `NondegMultistationary` witness gives two different positive steady states of the **real**
mass-action field at which the matrix of partial derivatives (`jac_is_jacobian`) has nonzero
determinant. -/
theorem NondegMultistationary.real {n : ℕ} {rx : List (List ℕ × List ℕ)} (h : NondegMultistationary n rx) :
    ∃ k u d x y : List ℚ, Pos rx.length k ∧ Pos n u ∧ Pos n d ∧ Pos n x ∧ Pos n y ∧ x ≠ y ∧
      rhsG n rx (castL k) (castL u) (castL d) (castL x) = List.replicate n 0 ∧
      rhsG n rx (castL k) (castL u) (castL d) (castL y) = List.replicate n 0 ∧
      ((toMat n (jac n rx k d x)).map fun q => (q : ℝ)).det ≠ 0 ∧
      ((toMat n (jac n rx k d y)).map fun q => (q : ℝ)).det ≠ 0 := by
  obtain ⟨k, u, d, x, y, hk, hu, hd, hx, hy, hxy, ex, ey, dx, dy⟩ := h
  refine ⟨k, u, d, x, y, hk, hu, hd, hx, hy, hxy, ?_, ?_, ?_, ?_⟩
  · rw [rhsG_cast, ex]; simp [castL]
  · rw [rhsG_cast, ey]; simp [castL]
  · rw [(jac_is_jacobian n rx k u d x hx.1).2]; exact_mod_cast dx
  · rw [(jac_is_jacobian n rx k u d y hy.1).2]; exact_mod_cast dy

end cast

end CSTR

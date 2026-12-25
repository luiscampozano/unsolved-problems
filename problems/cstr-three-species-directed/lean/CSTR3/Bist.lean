import CSTR3.Min
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Complex.Basic

/-!
# Two stable steady states: definitions, the Routh–Hurwitz test, and a checker of rational witnesses

A steady state is **stable** when every complex eigenvalue of the Jacobian matrix has negative real part.  Only existence
is treated here: which atoms have, for some constants, two stable steady states.
-/

namespace CSTR3

/-- `∂(z^c)/∂z_j`. -/
def dmono (z : Fin 3 → ℝ) (c : Cx) : Fin 3 → ℝ :=
  ![c.1 * z 0 ^ (c.1 - 1) * z 1 ^ c.2.1 * z 2 ^ c.2.2, z 0 ^ c.1 * (c.2.1 * z 1 ^ (c.2.1 - 1)) * z 2 ^ c.2.2,
    z 0 ^ c.1 * z 1 ^ c.2.1 * (c.2.2 * z 2 ^ (c.2.2 - 1))]

/-- Jacobian matrix of `field` (`Meaning.lean` proves that its entries are the partial derivatives). -/
def jac (N : Finset Rx) (k : Rx → ℝ) (d z : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
  (if i = j then -d i else 0) + ∑ r ∈ N, k r * (dmono z r.1 j * dl r i)

/-- Every complex eigenvalue has negative real part. -/
def Stable (J : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ w : ℂ, (w • (1 : Matrix (Fin 3) (Fin 3) ℂ) - J.map fun x => (x : ℂ)).det = 0 → w.re < 0

/-- **Bistable**: for some positive constants there are two different positive stable steady states. -/
def Bistable (N : Finset Rx) : Prop :=
  ∃ (k : Rx → ℝ) (u d x y : Fin 3 → ℝ), (∀ r ∈ N, 0 < k r) ∧ (∀ i, 0 < u i) ∧ (∀ i, 0 < d i) ∧ (∀ i, 0 < x i) ∧
    (∀ i, 0 < y i) ∧ x ≠ y ∧ (∀ i, field N k u d x i = 0) ∧ (∀ i, field N k u d y i = 0) ∧
    Stable (jac N k d x) ∧ Stable (jac N k d y)

lemma Bistable.ms {N : Finset Rx} (h : Bistable N) : MS N := by
  obtain ⟨k, u, d, x, y, h1, h2, h3, h4, h5, h6, h7, h8, _, _⟩ := h
  exact ⟨k, u, d, x, y, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-! ## Routh–Hurwitz for `3 × 3` -/

lemma cubic_roots {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) (h : c < a * b) {w : ℂ}
    (hw : w ^ 3 + a * w ^ 2 + b * w + c = 0) : w.re < 0 := by
  obtain ⟨p, q⟩ := w
  have hb : 0 < b := by
    by_contra hb; push Not at hb; nlinarith
  rw [Complex.ext_iff] at hw
  simp only [pow_succ, pow_zero, one_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_re, Complex.add_im, Complex.mul_im, Complex.zero_im] at hw
  obtain ⟨h1, h2⟩ := hw
  show p < 0
  by_contra hp
  push Not at hp
  by_cases hq : q = 0
  · subst hq
    have := mul_nonneg hp hp
    have := mul_nonneg this hp
    nlinarith [mul_nonneg hb.le hp, mul_nonneg ha.le (mul_nonneg hp hp)]
  · have h3 : q * (3 * p ^ 2 - q ^ 2 + 2 * a * p + b) = 0 := by linear_combination h2
    have h4 : q ^ 2 = 3 * p ^ 2 + 2 * a * p + b := by
      have := (mul_eq_zero.1 h3).resolve_left hq; linarith
    have h5 : 8 * p ^ 3 + 8 * a * p ^ 2 + 2 * (b + a ^ 2) * p + (a * b - c) = 0 := by
      linear_combination -h1 - (3 * p + a) * h4
    have t1 : 0 ≤ p ^ 3 := by positivity
    have t2 : 0 ≤ a * p ^ 2 := by positivity
    have t3 : 0 ≤ (b + a ^ 2) * p := by positivity
    linarith

/-- The three Routh–Hurwitz conditions of a `3 × 3` matrix, over any field. -/
def Hur {α : Type} [Field α] [LT α] (J : Fin 3 → Fin 3 → α) : Prop :=
  0 < -(J 0 0 + J 1 1 + J 2 2) ∧
  0 < -(J 0 0 * (J 1 1 * J 2 2 - J 1 2 * J 2 1) - J 0 1 * (J 1 0 * J 2 2 - J 1 2 * J 2 0) + J 0 2 * (J 1 0 * J 2 1 - J 1 1 * J 2 0)) ∧
  -(J 0 0 * (J 1 1 * J 2 2 - J 1 2 * J 2 1) - J 0 1 * (J 1 0 * J 2 2 - J 1 2 * J 2 0) + J 0 2 * (J 1 0 * J 2 1 - J 1 1 * J 2 0)) <
    -(J 0 0 + J 1 1 + J 2 2) * ((J 0 0 * J 1 1 - J 0 1 * J 1 0) + (J 0 0 * J 2 2 - J 0 2 * J 2 0) + (J 1 1 * J 2 2 - J 1 2 * J 2 1))

theorem stable_of_hur {J : Matrix (Fin 3) (Fin 3) ℝ} (h : Hur J) : Stable J := by
  intro w hw
  refine cubic_roots h.1 h.2.1 h.2.2 ?_
  rw [Matrix.det_fin_three] at hw
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue,
    if_true, mul_one, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, if_false, mul_zero, zero_sub] at hw
  push_cast
  linear_combination hw

/-! ## Rational witnesses -/

abbrev QL := List (ℕ × ℚ)

def qmo (z : Fin 3 → ℚ) (c : Cx) : ℚ := z 0 ^ c.1 * z 1 ^ c.2.1 * z 2 ^ c.2.2
def qdm (z : Fin 3 → ℚ) (c : Cx) : Fin 3 → ℚ :=
  ![c.1 * z 0 ^ (c.1 - 1) * z 1 ^ c.2.1 * z 2 ^ c.2.2, z 0 ^ c.1 * (c.2.1 * z 1 ^ (c.2.1 - 1)) * z 2 ^ c.2.2,
    z 0 ^ c.1 * z 1 ^ c.2.1 * (c.2.2 * z 2 ^ (c.2.2 - 1))]
def qdl (r : Rx) (i : Fin 3) : ℚ := (co r.2 i : ℚ) - co r.1 i
def qS (L : QL) (f : Rx → ℚ) : ℚ := (L.map fun t => t.2 * f (rxi t.1)).sum
def qF (L : QL) (u d z : Fin 3 → ℚ) (i : Fin 3) : ℚ := u i - d i * z i + qS L fun r => qmo z r.1 * qdl r i
def qJ (L : QL) (d z : Fin 3 → ℚ) (i j : Fin 3) : ℚ := (if i = j then -d i else 0) + qS L fun r => qdm z r.1 j * qdl r i

/-- Real constants of a list of rational ones. -/
def KQ (L : QL) (r : Rx) : ℝ := (L.map fun t => if rxi t.1 = r then (t.2 : ℝ) else 0).sum

lemma sum_KQ (L : QL) (f : Rx → ℝ) (g : Rx → ℚ) (hfg : ∀ r, f r = g r) (N : Finset Rx) (h : ∀ t ∈ L, rxi t.1 ∈ N) :
    ∑ r ∈ N, KQ L r * f r = (qS L g : ℚ) := by
  induction L with
  | nil => simp [KQ, qS]
  | cons t L ih =>
    have := ih fun s hs => h s (by simp [hs])
    simp only [KQ, qS, List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, Rat.cast_add, Rat.cast_mul] at this ⊢
    rw [this]; congr 1
    rw [Finset.sum_eq_single (rxi t.1)]
    · simp [hfg]
    · intro r _ hr; simp [Ne.symm hr]
    · intro hr; exact absurd (h t (by simp)) hr

lemma KQ_pos (L : QL) (hL : ∀ t ∈ L, 0 < t.2) (r : Rx) (h : ∃ t ∈ L, rxi t.1 = r) : 0 < KQ L r := by
  have nn : ∀ M : QL, (∀ t ∈ M, 0 < t.2) → 0 ≤ KQ M r := fun M hM => List.sum_nonneg fun x hx => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    have : (0 : ℝ) < t.2 := by exact_mod_cast hM t ht
    split <;> [exact this.le; exact le_rfl]
  induction L with
  | nil => obtain ⟨t, ht, _⟩ := h; simp at ht
  | cons a L ih =>
    have e : KQ (a :: L) r = (if rxi a.1 = r then (a.2 : ℝ) else 0) + KQ L r := by simp [KQ]
    have hL' : ∀ t ∈ L, 0 < t.2 := fun t ht => hL t (by simp [ht])
    rw [e]
    by_cases ha : rxi a.1 = r
    · have : (0 : ℝ) < a.2 := by exact_mod_cast hL a (by simp)
      rw [if_pos ha]; exact add_pos_of_pos_of_nonneg this (nn L hL')
    · rw [if_neg ha, zero_add]
      obtain ⟨t, ht, h1⟩ := h
      rcases List.mem_cons.1 ht with rfl | ht
      · exact absurd h1 ha
      · exact ih hL' ⟨t, ht, h1⟩

/-- A witness: atom number, second state (the first is `(1,1,1)`), inflow, outflow, rate constants. -/
structure BW where
  q : ℕ
  y : Fin 3 → ℚ
  u : Fin 3 → ℚ
  d : Fin 3 → ℚ
  L : QL

instance (J : Fin 3 → Fin 3 → ℚ) : Decidable (Hur J) := by unfold Hur; infer_instance

def BW.OK (w : BW) : Prop :=
  w.q < nAtoms ∧ (w.L.map Prod.fst = (List.range 84).filter fun i => (getM atomsP w.q).testBit i) ∧
  (∀ t ∈ w.L, 0 < t.2) ∧ (∀ i, 0 < w.u i ∧ 0 < w.d i ∧ 0 < w.y i) ∧ w.y 0 ≠ 1 ∧
  (∀ i, qF w.L w.u w.d (fun _ => 1) i = 0 ∧ qF w.L w.u w.d w.y i = 0) ∧
  Hur (qJ w.L w.d fun _ => 1) ∧ Hur (qJ w.L w.d w.y)
instance (w : BW) : Decidable w.OK := by unfold BW.OK; infer_instance

lemma mono_q (z : Fin 3 → ℚ) (c : Cx) : mono (fun i => (z i : ℝ)) c = (qmo z c : ℚ) := by
  simp [mono, qmo, Fin.prod_univ_three, co]
lemma dmono_q (z : Fin 3 → ℚ) (c : Cx) (j : Fin 3) : dmono (fun i => (z i : ℝ)) c j = (qdm z c j : ℚ) := by
  fin_cases j <;> simp [dmono, qdm]
lemma dl_q (r : Rx) (i : Fin 3) : dl r i = (qdl r i : ℚ) := by simp [dl, qdl]

lemma field_q (L : QL) (u d z : Fin 3 → ℚ) (i : Fin 3) {N : Finset Rx} (h : ∀ t ∈ L, rxi t.1 ∈ N) :
    field N (KQ L) (fun i => (u i : ℝ)) (fun i => (d i : ℝ)) (fun i => (z i : ℝ)) i = (qF L u d z i : ℚ) := by
  have := sum_KQ L (fun r => mono (fun i => (z i : ℝ)) r.1 * dl r i) (fun r => qmo z r.1 * qdl r i)
    (fun r => by rw [mono_q, dl_q, Rat.cast_mul]) N h
  simp only [field, qF, mul_assoc] at this ⊢
  rw [this]; push_cast; ring

lemma jac_q (L : QL) (d z : Fin 3 → ℚ) (i j : Fin 3) {N : Finset Rx} (h : ∀ t ∈ L, rxi t.1 ∈ N) :
    jac N (KQ L) (fun i => (d i : ℝ)) (fun i => (z i : ℝ)) i j = (qJ L d z i j : ℚ) := by
  have := sum_KQ L (fun r => dmono (fun i => (z i : ℝ)) r.1 j * dl r i) (fun r => qdm z r.1 j * qdl r i)
    (fun r => by rw [dmono_q, dl_q, Rat.cast_mul]) N h
  simp only [jac, qJ] at this ⊢
  rw [this]; split <;> push_cast <;> ring

lemma hur_q {J : Matrix (Fin 3) (Fin 3) ℝ} {Q : Fin 3 → Fin 3 → ℚ} (e : ∀ i j, J i j = (Q i j : ℚ)) (h : Hur Q) : Hur J := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> simp only [e]
  · exact_mod_cast h1
  · exact_mod_cast h2
  · exact_mod_cast h3

/-- An accepted witness proves that the atom is bistable. -/
theorem bistable_of_ok {w : BW} (h : w.OK) : Bistable (atomN w.q) := by
  obtain ⟨_, hL, hk, hp, hy, hF, H1, H2⟩ := h
  have hN : atom w.q = w.L.map fun t => rxi t.1 := by
    rw [atom, ← hL, List.map_map]; rfl
  have hm : ∀ t ∈ w.L, rxi t.1 ∈ atomN w.q := fun t ht => by
    rw [atomN, List.mem_toFinset, hN]; exact List.mem_map_of_mem (f := fun t => rxi t.1) ht
  have one : (fun _ : Fin 3 => (1 : ℝ)) = fun i => (((fun _ => 1 : Fin 3 → ℚ) i : ℚ) : ℝ) := by funext i; simp
  refine ⟨KQ w.L, fun i => (w.u i : ℝ), fun i => (w.d i : ℝ), fun _ => 1, fun i => (w.y i : ℝ), fun r hr => ?_,
    fun i => Rat.cast_pos.2 (hp i).1, fun i => Rat.cast_pos.2 (hp i).2.1, fun _ => one_pos,
    fun i => Rat.cast_pos.2 (hp i).2.2, fun h => hy ?_, fun i => ?_, fun i => ?_, ?_, ?_⟩
  · rw [atomN, List.mem_toFinset, hN] at hr
    obtain ⟨t, ht, e⟩ := List.mem_map.1 hr
    exact KQ_pos w.L hk r ⟨t, ht, e⟩
  · have := congrFun h 0; exact_mod_cast this.symm
  · rw [one, field_q w.L w.u w.d _ i hm, (hF i).1, Rat.cast_zero]
  · rw [field_q w.L w.u w.d w.y i hm, (hF i).2, Rat.cast_zero]
  · rw [one]; exact stable_of_hur (hur_q (fun i j => jac_q w.L w.d _ i j hm) H1)
  · exact stable_of_hur (hur_q (fun i j => jac_q w.L w.d w.y i j hm) H2)

end CSTR3

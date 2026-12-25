import CSTR3.Pack

/-!
# Two states with both determinants negative: the algebra of a certificate

For fixed ratios `l` the rate constants `w` range over a cone.  Some of its inequalities `c_i > 0`, `i ∈ I ∪ J`, with one linear relation
`Σ_I α_i c_i = Σ_J α_j c_j`, `α ≥ 0`, write `w` as a nonnegative combination of vectors `g_p` (`cone_comb`).  The sum of the two
determinants is a cubic form in `w`, and it is `≥ 0` when its polarized coefficients at the vectors `g_p` are (`cubic_nonneg`).
-/

namespace CSTR3.KB

open Finset

/-- `Σ_ab q(a,b) w_a w_b = 0` if `q(a,b) + q(b,a) = 0`. -/
lemma quad_zero {n : ℕ} (q : ℕ → ℕ → ℝ) (w : ℕ → ℝ) (h : ∀ a < n, ∀ b < n, q a b + q b a = 0) :
    ∑ a ∈ range n, ∑ b ∈ range n, q a b * w a * w b = 0 := by
  have e : ∑ a ∈ range n, ∑ b ∈ range n, q a b * w a * w b = ∑ a ∈ range n, ∑ b ∈ range n, q b a * w a * w b := by
    rw [sum_comm]; exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have : ∑ a ∈ range n, ∑ b ∈ range n, q a b * w a * w b + ∑ a ∈ range n, ∑ b ∈ range n, q b a * w a * w b = 0 := by
    rw [← sum_add_distrib]; refine sum_eq_zero fun a ha => ?_
    rw [← sum_add_distrib]; refine sum_eq_zero fun b hb => ?_
    linear_combination (w a * w b) * h a (mem_range.1 ha) b (mem_range.1 hb)
  linarith

/-- `T w` is a combination of the vectors `g_p`. -/
lemma cone_comb {n R : ℕ} (w t μ : ℕ → ℝ) (hi hj g : ℕ → ℕ → ℝ) {r : ℕ} (hr : r < n)
    (h : ∀ a < n, ∀ b < n, ((if r = b then t a else 0) - ∑ p ∈ range R, μ p * g p r * hi p a * hj p b) +
      ((if r = a then t b else 0) - ∑ p ∈ range R, μ p * g p r * hi p b * hj p a) = 0) :
    (∑ a ∈ range n, t a * w a) * w r =
      ∑ p ∈ range R, (μ p * (∑ a ∈ range n, hi p a * w a) * (∑ a ∈ range n, hj p a * w a)) * g p r := by
  have := quad_zero (fun a b => (if r = b then t a else 0) - ∑ p ∈ range R, μ p * g p r * hi p a * hj p b) w h
  have e : ∀ a ∈ range n, ∑ b ∈ range n, ((if r = b then t a else 0) - ∑ p ∈ range R, μ p * g p r * hi p a * hj p b) * w a * w b =
      t a * w a * w r - ∑ p ∈ range R, μ p * g p r * (hi p a * w a) * ∑ b ∈ range n, hj p b * w b := fun a _ => by
    have e1 : ∀ b ∈ range n, ((if r = b then t a else 0) - ∑ p ∈ range R, μ p * g p r * hi p a * hj p b) * w a * w b =
        (if r = b then t a * w a * w b else 0) - ∑ p ∈ range R, μ p * g p r * (hi p a * w a) * (hj p b * w b) := fun b _ => by
      rw [sub_mul, sub_mul, sum_mul, sum_mul]
      congr 1
      · split <;> ring
      · exact sum_congr rfl fun p _ => by ring
    rw [sum_congr rfl e1, sum_sub_distrib, sum_ite_eq, if_pos (mem_range.2 hr), sum_comm]
    congr 1
    exact sum_congr rfl fun p _ => by rw [mul_sum]
  rw [sum_congr rfl e, sum_sub_distrib, sum_comm (s := range n) (t := range R)] at this
  rw [sum_mul, sub_eq_zero.1 this]
  exact sum_congr rfl fun p _ => by rw [← sum_mul, ← mul_sum]; ring

/-- Determinant of a `3 × 3` matrix given by a function. -/
def d3 (M : ℕ → ℕ → ℝ) : ℝ := M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) + M 0 1 * (M 1 2 * M 2 0 - M 1 0 * M 2 2) +
  M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)
/-- The same with the rows taken from three matrices. -/
def D3 (N : ℕ → ℕ → ℕ → ℝ) (p q s : ℕ) : ℝ := N p 0 0 * (N q 1 1 * N s 2 2 - N q 1 2 * N s 2 1) +
  N p 0 1 * (N q 1 2 * N s 2 0 - N q 1 0 * N s 2 2) + N p 0 2 * (N q 1 0 * N s 2 1 - N q 1 1 * N s 2 0)

lemma d3_sum {R : ℕ} (N : ℕ → ℕ → ℕ → ℝ) (ω : ℕ → ℝ) : d3 (fun i j => ∑ p ∈ range R, ω p * N p i j) =
    ∑ p ∈ range R, ∑ q ∈ range R, ∑ s ∈ range R, ω p * ω q * ω s * D3 N p q s := by
  have h2 : ∀ (a b : ℕ → ℝ), (∑ q ∈ range R, ω q * a q) * (∑ s ∈ range R, ω s * b s) =
      ∑ q ∈ range R, ∑ s ∈ range R, ω q * ω s * (a q * b s) := fun a b => by
    rw [sum_mul_sum]; exact sum_congr rfl fun q _ => sum_congr rfl fun s _ => by ring
  have h3 : ∀ (a : ℕ → ℝ) (b : ℕ → ℕ → ℝ), (∑ p ∈ range R, ω p * a p) * (∑ q ∈ range R, ∑ s ∈ range R, ω q * ω s * b q s) =
      ∑ p ∈ range R, ∑ q ∈ range R, ∑ s ∈ range R, ω p * ω q * ω s * (a p * b q s) := fun a b => by
    rw [sum_mul]; refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun q _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
  have h4 : ∀ a b c d : ℕ → ℝ, (∑ q ∈ range R, ω q * a q) * (∑ s ∈ range R, ω s * b s) - (∑ q ∈ range R, ω q * c q) * (∑ s ∈ range R, ω s * d s) =
      ∑ q ∈ range R, ∑ s ∈ range R, ω q * ω s * (a q * b s - c q * d s) := fun a b c d => by
    rw [h2, h2, ← sum_sub_distrib]; refine sum_congr rfl fun q _ => ?_
    rw [← sum_sub_distrib]; exact sum_congr rfl fun s _ => by ring
  simp only [d3]
  rw [h4, h4, h4, h3, h3, h3, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]; refine sum_congr rfl fun q _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun s _ => by simp only [D3]; ring

/-- Sum over the six orders. -/
def sym (f : ℕ → ℕ → ℕ → ℝ) (p q s : ℕ) : ℝ := f p q s + f p s q + f q p s + f q s p + f s p q + f s q p

lemma sum_sym {R : ℕ} (f : ℕ → ℕ → ℕ → ℝ) : ∑ p ∈ range R, ∑ q ∈ range R, ∑ s ∈ range R, sym f p q s =
    6 * ∑ p ∈ range R, ∑ q ∈ range R, ∑ s ∈ range R, f p q s := by
  have a : ∀ g : ℕ → ℕ → ℕ → ℝ, ∑ p ∈ range R, ∑ q ∈ range R, ∑ s ∈ range R, g p s q = ∑ p ∈ range R, ∑ q ∈ range R, ∑ s ∈ range R, g p q s :=
    fun g => sum_congr rfl fun p _ => sum_comm
  have b : ∀ g : ℕ → ℕ → ℕ → ℝ, ∑ p ∈ range R, ∑ q ∈ range R, ∑ s ∈ range R, g q p s = ∑ p ∈ range R, ∑ q ∈ range R, ∑ s ∈ range R, g p q s :=
    fun g => sum_comm
  have e1 := a f
  have e2 := b f
  have e3 : ∑ p ∈ range R, ∑ q ∈ range R, ∑ s ∈ range R, f q s p = ∑ p ∈ range R, ∑ q ∈ range R, ∑ s ∈ range R, f p q s := by
    rw [← e1]; exact b fun p q s => f p s q
  have e4 : ∑ p ∈ range R, ∑ q ∈ range R, ∑ s ∈ range R, f s p q = ∑ p ∈ range R, ∑ q ∈ range R, ∑ s ∈ range R, f p q s := by
    rw [← e2]; exact a fun p q s => f q p s
  have e5 : ∑ p ∈ range R, ∑ q ∈ range R, ∑ s ∈ range R, f s q p = ∑ p ∈ range R, ∑ q ∈ range R, ∑ s ∈ range R, f p q s := by
    rw [← e3]; exact a fun p q s => f q s p
  simp only [sym, sum_add_distrib]
  rw [e1, e2, e3, e4, e5]; ring

/-- It is enough to look at `p ≤ q ≤ s`. -/
lemma sym_wlog {R : ℕ} {f : ℕ → ℕ → ℕ → ℝ} (h : ∀ s < R, ∀ q ≤ s, ∀ p ≤ q, 0 ≤ sym f p q s) : ∀ p < R, ∀ q < R, ∀ s < R, 0 ≤ sym f p q s := by
  intro p hp q hq s hs
  have c1 : ∀ p q s, sym f p q s = sym f q p s := fun p q s => by simp only [sym]; ring
  have c2 : ∀ p q s, sym f p q s = sym f p s q := fun p q s => by simp only [sym]; ring
  rcases le_total p q with h1 | h1 <;> rcases le_total q s with h2 | h2 <;> rcases le_total p s with h3 | h3
  · exact h s hs q h2 p h1
  · exact h s hs q h2 p h1
  · rw [c2]; exact h q hq s h2 p h3
  · rw [c2, c1]; exact h q hq p h1 s h3
  · rw [c1]; exact h s hs p h3 q h1
  · rw [c1, c2]; exact h p hp s h3 q h2
  · rw [c1]; exact h s hs p h3 q h1
  · rw [c1, c2, c1]; exact h p hp q h1 s h2

/-- The sum of the determinants of two matrices, linear in `w`, is `≥ 0` (up to the sign `σ`). -/
lemma cubic_nonneg {n R : ℕ} (w ω : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (J : ℕ → ℕ → ℕ → ℕ → ℝ) {T σ : ℝ} (hT : 0 < T)
    (hw : ∀ r < n, T * w r = ∑ p ∈ range R, ω p * g p r) (h0 : ∀ p < R, 0 ≤ ω p)
    (h : ∀ s < R, ∀ q ≤ s, ∀ p ≤ q, 0 ≤ σ * (sym (D3 fun p i j => ∑ a ∈ range n, J 0 i j a * g p a) p q s +
      sym (D3 fun p i j => ∑ a ∈ range n, J 1 i j a * g p a) p q s)) :
    0 ≤ σ * (d3 (fun i j => ∑ a ∈ range n, w a * J 0 i j a) + d3 fun i j => ∑ a ∈ range n, w a * J 1 i j a) := by
  have hM : ∀ x, T ^ 3 * d3 (fun i j => ∑ a ∈ range n, w a * J x i j a) =
      d3 fun i j => ∑ p ∈ range R, ω p * ∑ a ∈ range n, J x i j a * g p a := fun x => by
    have : ∀ i j, ∑ p ∈ range R, ω p * ∑ a ∈ range n, J x i j a * g p a = T * ∑ a ∈ range n, w a * J x i j a := fun i j => by
      rw [mul_sum]
      calc _ = ∑ p ∈ range R, ∑ a ∈ range n, J x i j a * (ω p * g p a) :=
            sum_congr rfl fun p _ => by rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
        _ = ∑ a ∈ range n, ∑ p ∈ range R, J x i j a * (ω p * g p a) := sum_comm
        _ = _ := sum_congr rfl fun a ha => by rw [← mul_sum, ← hw a (mem_range.1 ha)]; ring
    simp only [this, d3]; ring
  set f : ℕ → ℕ → ℕ → ℝ := fun p q s => σ * (D3 (fun p i j => ∑ a ∈ range n, J 0 i j a * g p a) p q s +
    D3 (fun p i j => ∑ a ∈ range n, J 1 i j a * g p a) p q s) with hf
  have hs := sym_wlog (R := R) (f := f) fun s hs q hq p hp => by
    have := h s hs q hq p hp
    calc _ ≤ _ := this
      _ = _ := by simp only [sym, hf]; ring
  have key : 6 * (T ^ 3 * (σ * (d3 (fun i j => ∑ a ∈ range n, w a * J 0 i j a) + d3 fun i j => ∑ a ∈ range n, w a * J 1 i j a))) =
      ∑ p ∈ range R, ∑ q ∈ range R, ∑ s ∈ range R, ω p * ω q * ω s * sym f p q s := by
    rw [show T ^ 3 * (σ * (d3 (fun i j => ∑ a ∈ range n, w a * J 0 i j a) + d3 fun i j => ∑ a ∈ range n, w a * J 1 i j a)) =
      σ * (T ^ 3 * d3 (fun i j => ∑ a ∈ range n, w a * J 0 i j a) + T ^ 3 * d3 fun i j => ∑ a ∈ range n, w a * J 1 i j a) by ring,
      hM, hM, d3_sum, d3_sum, ← sum_add_distrib, mul_sum]
    have := sum_sym (R := R) fun p q s => ω p * ω q * ω s * f p q s
    rw [show ∑ p ∈ range R, ∑ q ∈ range R, ∑ s ∈ range R, ω p * ω q * ω s * sym f p q s =
      ∑ p ∈ range R, ∑ q ∈ range R, ∑ s ∈ range R, sym (fun p q s => ω p * ω q * ω s * f p q s) p q s from
      sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun s _ => by simp only [sym]; ring, this]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_add_distrib, mul_sum]; refine sum_congr rfl fun q _ => ?_
    rw [← sum_add_distrib, mul_sum]; exact sum_congr rfl fun s _ => by simp only [hf]; ring
  have : 0 ≤ ∑ p ∈ range R, ∑ q ∈ range R, ∑ s ∈ range R, ω p * ω q * ω s * sym f p q s :=
    sum_nonneg fun p hp => sum_nonneg fun q hq => sum_nonneg fun s hs' =>
      mul_nonneg (mul_nonneg (mul_nonneg (h0 p (mem_range.1 hp)) (h0 q (mem_range.1 hq))) (h0 s (mem_range.1 hs')))
        (hs p (mem_range.1 hp) q (mem_range.1 hq) s (mem_range.1 hs'))
  rw [← key] at this
  have T3 : 0 < 6 * T ^ 3 := by positivity
  by_contra hc
  push Not at hc
  have := mul_neg_of_pos_of_neg T3 hc
  linarith

end CSTR3.KB

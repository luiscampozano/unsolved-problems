import CSTR.Field

/-!
# Uniqueness when the two species are coupled only by a quadratic exchange

If the only reactions that involve both species are `2A ⇄ A + B`, `2A ⇄ 2B`, `A + B ⇄ 2B`, the steady states solve

  a₀ + a₁ x - a₂ x² = Q,   b₀ + b₁ y - b₂ y² = -Q,   Q = P x² + S x y - R y²,

with `a₀, b₀ > 0` (inflows), `a₂, b₂, P, R ≥ 0`, and `a₁, b₁, S` of any sign.  Dividing by `x` and by `y`, and with
`K = P x/y + S - R y/x`,

  a₀/x + a₁ - a₂ x = y K,   b₀/y + b₁ - b₂ y = -x K.

The left-hand sides are strictly decreasing in `x` and in `y`, and `K` is nondecreasing in `x/y`.  These three facts
rule out a second positive solution (`core`).  No certificate search is involved.
-/

namespace CSTR.Exchange

/-- `a₀/x + a₁ - a₂ x` is strictly decreasing. -/
lemma own_lt {a0 a1 a2 x x' : ℝ} (h0 : 0 < a0) (h2 : 0 ≤ a2) (hx : 0 < x) (h : x < x') :
    a0 / x' + a1 - a2 * x' < a0 / x + a1 - a2 * x := by
  have h3 : a0 / x' < a0 / x := div_lt_div_of_pos_left h0 hx h
  have h4 : a2 * x ≤ a2 * x' := mul_le_mul_of_nonneg_left h.le h2
  linarith

/-- `K = P x/y + S - R y/x` is nondecreasing in `x/y`. -/
lemma K_le {P S R x y x' y' : ℝ} (hP : 0 ≤ P) (hR : 0 ≤ R) (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x') (hy' : 0 < y')
    (h : x * y' ≤ x' * y) : P * (x / y) + S - R * (y / x) ≤ P * (x' / y') + S - R * (y' / x') := by
  have h1 : x / y ≤ x' / y' := (div_le_div_iff₀ hy hy').2 h
  have h2 : y' / x' ≤ y / x := (div_le_div_iff₀ hx' hx).2 (by linarith)
  have := mul_le_mul_of_nonneg_left h1 hP
  have := mul_le_mul_of_nonneg_left h2 hR
  linarith

/-- The order argument: `f`, `g` are the two left-hand sides at the two states. -/
lemma no_increase {x y x' y' K K' : ℝ} (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x') (hy' : 0 < y') (h : x < x')
    (hf : y' * K' < y * K) (hg1 : y < y' → x * K < x' * K') (hg2 : y' < y → x' * K' < x * K)
    (hK1 : x * y' ≤ x' * y → K ≤ K') (hK2 : x' * y ≤ x * y' → K' ≤ K) : False := by
  rcases lt_trichotomy y y' with hyy | hyy | hyy
  · have h1 := hg1 hyy
    -- `(x y' - x' y) K < 0`
    have h2 : (x * y' - x' * y) * K < 0 := by
      have a := mul_lt_mul_of_pos_right h1 hy'
      have b := mul_lt_mul_of_pos_left hf hx'
      linarith
    rcases le_total (x * y') (x' * y) with ht | ht
    · have hk := hK1 ht
      have h3 : K' < 0 := by
        by_contra hc
        have hc' : 0 ≤ K' := not_lt.1 hc
        have := mul_le_mul_of_nonneg_left hk hy.le
        have := mul_le_mul_of_nonneg_right hyy.le hc'
        linarith
      have := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 ht) (hk.trans h3.le)
      linarith
    · have hk := hK2 ht
      have h3 : 0 < K := by
        by_contra hc
        have hc' : K ≤ 0 := not_lt.1 hc
        have := mul_le_mul_of_nonneg_left hk hx'.le
        have := mul_le_mul_of_nonpos_right h.le hc'
        linarith
      have := mul_nonneg (sub_nonneg.2 ht) h3.le
      linarith
  · subst hyy
    have hk := hK1 (mul_le_mul_of_nonneg_right h.le hy.le)
    have := mul_le_mul_of_nonneg_left hk hy.le
    linarith
  · have h1 := hg2 hyy
    have hk := hK1 (mul_le_mul h.le hyy.le hy'.le hx'.le)
    rcases le_total 0 K' with hs | hs
    · have := mul_le_mul_of_nonneg_left hk hx.le
      have := mul_le_mul_of_nonneg_right h.le hs
      linarith
    · have := mul_le_mul_of_nonneg_left hk hy.le
      have := mul_le_mul_of_nonpos_right hyy.le hs
      linarith

/-- **At most one positive solution** of the exchange system. -/
theorem core {a0 a1 a2 b0 b1 b2 P S R x y x' y' : ℝ} (ha0 : 0 < a0) (ha2 : 0 ≤ a2) (hb0 : 0 < b0) (hb2 : 0 ≤ b2)
    (hP : 0 ≤ P) (hR : 0 ≤ R) (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x') (hy' : 0 < y')
    (h1 : a0 + a1 * x - a2 * x ^ 2 = P * x ^ 2 + S * x * y - R * y ^ 2)
    (h2 : b0 + b1 * y - b2 * y ^ 2 = -(P * x ^ 2 + S * x * y - R * y ^ 2))
    (h1' : a0 + a1 * x' - a2 * x' ^ 2 = P * x' ^ 2 + S * x' * y' - R * y' ^ 2)
    (h2' : b0 + b1 * y' - b2 * y' ^ 2 = -(P * x' ^ 2 + S * x' * y' - R * y' ^ 2)) : x = x' ∧ y = y' := by
  have e1 : ∀ s t : ℝ, 0 < s → 0 < t → a0 + a1 * s - a2 * s ^ 2 = P * s ^ 2 + S * s * t - R * t ^ 2 →
      a0 / s + a1 - a2 * s = t * (P * (s / t) + S - R * (t / s)) := by
    intro s t hs ht h; field_simp; linarith
  have e2 : ∀ s t : ℝ, 0 < s → 0 < t → b0 + b1 * t - b2 * t ^ 2 = -(P * s ^ 2 + S * s * t - R * t ^ 2) →
      b0 / t + b1 - b2 * t = -(s * (P * (s / t) + S - R * (t / s))) := by
    intro s t hs ht h; field_simp; linarith
  have E1 := e1 x y hx hy h1
  have E2 := e2 x y hx hy h2
  have E1' := e1 x' y' hx' hy' h1'
  have E2' := e2 x' y' hx' hy' h2'
  have ab : ∀ {s s'}, 0 < s → s < s' → a0 / s' + a1 - a2 * s' < a0 / s + a1 - a2 * s := fun p q => own_lt ha0 ha2 p q
  have bb : ∀ {s s'}, 0 < s → s < s' → b0 / s' + b1 - b2 * s' < b0 / s + b1 - b2 * s := fun p q => own_lt hb0 hb2 p q
  rcases lt_trichotomy x x' with h | h | h
  · exact (no_increase (K := P * (x / y) + S - R * (y / x)) (K' := P * (x' / y') + S - R * (y' / x'))
      hx hy hx' hy' h (by linarith [ab hx h]) (fun q => by linarith [bb hy q])
      (fun q => by linarith [bb hy' q]) (K_le (S := S) hP hR hx hy hx' hy') (K_le (S := S) hP hR hx' hy' hx hy)).elim
  · subst h
    refine ⟨rfl, ?_⟩
    rcases lt_trichotomy y y' with q | q | q
    · have k := mul_le_mul_of_nonneg_left (K_le (S := S) hP hR hx' hy' hx hy (mul_le_mul_of_nonneg_left q.le hx.le)) hx.le
      linarith [bb hy q]
    · exact q
    · have k := mul_le_mul_of_nonneg_left (K_le (S := S) hP hR hx hy hx' hy' (mul_le_mul_of_nonneg_left q.le hx.le)) hx.le
      linarith [bb hy' q]
  · exact (no_increase (K := P * (x' / y') + S - R * (y' / x')) (K' := P * (x / y) + S - R * (y / x))
      hx' hy' hx hy h (by linarith [ab hx' h]) (fun q => by linarith [bb hy' q])
      (fun q => by linarith [bb hy q]) (K_le (S := S) hP hR hx' hy' hx hy) (K_le (S := S) hP hR hx hy hx' hy')).elim

end CSTR.Exchange

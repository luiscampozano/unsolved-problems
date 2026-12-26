import CSTR3.NoBist

/-!
# Two families of networks that are not bistable

`A → 2A ; A+B → p C ; 2B → X` and `A → 2A ; A+B → p C ; B+C → X` (with `X` without `C`, and `p = 0` or `X` without `A`).  With `b` fixed, the
balances of `A` and `C` determine `a` and `c`; the steady states are the roots of a cubic polynomial `P` in `b`, and `det J` is a positive multiple of
`P'(b)`.  Two roots with `P' < 0` have the third one between them, and then `P > 0` at `b = (k₀ - d_A) / k₁`, where it is not.  This is the argument of
atom 113 with parameters.
-/

namespace CSTR3.KB

open Finset

lemma cubic_end {c3 c2 c1 c0 b1 b2 z : ℝ} (hb : b1 < b2) (h1 : c3 * b1 ^ 3 + c2 * b1 ^ 2 + c1 * b1 + c0 = 0)
    (h2 : c3 * b2 ^ 3 + c2 * b2 ^ 2 + c1 * b2 + c0 = 0) (d1 : 3 * c3 * b1 ^ 2 + 2 * c2 * b1 + c1 < 0) (d2 : 3 * c3 * b2 ^ 2 + 2 * c2 * b2 + c1 < 0)
    (hz : z < b1) : 0 < c3 * z ^ 3 + c2 * z ^ 2 + c1 * z + c0 := by
  set e := c2 + c3 * (b1 + b2) with he
  have hs : 0 < b2 - b1 := sub_pos.2 hb
  have R : c3 * (b1 ^ 2 + b1 * b2 + b2 ^ 2) + c2 * (b1 + b2) + c1 = 0 := by
    have : (b2 - b1) * (c3 * (b1 ^ 2 + b1 * b2 + b2 ^ 2) + c2 * (b1 + b2) + c1) = 0 := by linear_combination h2 - h1
    exact (mul_eq_zero.1 this).resolve_left hs.ne'
  have q1 : 0 < c3 * b1 + e := by
    have : (b2 - b1) * (c3 * b1 + e) = -(3 * c3 * b1 ^ 2 + 2 * c2 * b1 + c1) := by simp only [he]; linear_combination R
    exact (pos_iff_pos_of_mul_pos (by rw [this]; linarith)).1 hs
  have q2 : c3 * b2 + e < 0 := by
    have : (b2 - b1) * (c3 * b2 + e) = 3 * c3 * b2 ^ 2 + 2 * c2 * b2 + c1 := by simp only [he]; linear_combination -R
    by_contra h; push Not at h; have := mul_nonneg hs.le h; linarith
  have c3n : c3 < 0 := by by_contra h; push Not at h; nlinarith
  have q : 0 < c3 * z + e := by nlinarith
  have : c3 * z ^ 3 + c2 * z ^ 2 + c1 * z + c0 = (b1 - z) * (b2 - z) * (c3 * z + e) := by simp only [he]; linear_combination h1 + (z - b1) * R
  rw [this]; exact mul_pos (mul_pos (sub_pos.2 hz) (by linarith)) q

/-- `b / (k b + μ)` does not decrease. -/
lemma hom_mono {k m b1 b2 F1 F2 X1 X2 : ℝ} (hm : m ≤ 0) (hk : 0 < k) (b0 : 0 < b1) (hb : b1 < b2) (hF : F1 ≤ F2) (F0 : 0 ≤ F1)
    (e1 : X1 * (k * b1 - m) = F1) (e2 : X2 * (k * b2 - m) = F2) : X1 * b1 ≤ X2 * b2 := by
  have p1 : 0 < k * b1 - m := by have := mul_pos hk b0; linarith
  have p2 : 0 < k * b2 - m := by have := mul_pos hk (b0.trans hb); linarith
  have : X1 * b1 * ((k * b1 - m) * (k * b2 - m)) ≤ X2 * b2 * ((k * b1 - m) * (k * b2 - m)) := by
    have a1 : X1 * b1 * ((k * b1 - m) * (k * b2 - m)) = F1 * (b1 * (k * b2 - m)) := by rw [← e1]; ring
    have a2 : X2 * b2 * ((k * b1 - m) * (k * b2 - m)) = F2 * (b2 * (k * b1 - m)) := by rw [← e2]; ring
    rw [a1, a2]
    refine mul_le_mul hF ?_ (mul_pos b0 p2).le (F0.trans hF)
    nlinarith
  exact le_of_mul_le_mul_right this (mul_pos p1 p2)

lemma core1 {m k1 k2 uA uB dB α β a1 b1 a2 b2 : ℝ} (hk1 : 0 < k1) (hk2 : 0 < k2) (hA : 0 < uA) (hdB : 0 < dB) (hα : 0 ≤ α) (hβ : β ≤ 0)
    (pa1 : 0 < a1) (pb1 : 0 < b1) (hb : b1 < b2)
    (e1 : uA + m * a1 - k1 * a1 * b1 + α * k2 * b1 ^ 2 = 0) (e2 : uB - dB * b1 - k1 * a1 * b1 + β * k2 * b1 ^ 2 = 0)
    (f1 : uA + m * a2 - k1 * a2 * b2 + α * k2 * b2 ^ 2 = 0) (f2 : uB - dB * b2 - k1 * a2 * b2 + β * k2 * b2 ^ 2 = 0)
    (D1 : (m - k1 * b1) * (dB + k1 * a1 - 2 * β * k2 * b1) + k1 * b1 * (k1 * a1 - 2 * α * k2 * b1) < 0)
    (D2 : (m - k1 * b2) * (dB + k1 * a2 - 2 * β * k2 * b2) + k1 * b2 * (k1 * a2 - 2 * α * k2 * b2) < 0) : False := by
  have pb2 := pb1.trans hb
  rcases le_or_gt m 0 with hm | hm
  · have sq : b1 ^ 2 ≤ b2 ^ 2 := by nlinarith
    have key := hom_mono (F1 := uA + α * k2 * b1 ^ 2) (F2 := uA + α * k2 * b2 ^ 2) (X1 := a1) (X2 := a2) hm hk1 pb1 hb
      (by have := mul_le_mul_of_nonneg_left sq (mul_nonneg hα hk2.le); linarith) (by positivity) (by linear_combination e1) (by linear_combination f1)
    have h1 := mul_le_mul_of_nonneg_left key hk1.le
    have h2 := mul_le_mul_of_nonneg_left sq (mul_nonneg (neg_nonneg.2 hβ) hk2.le)
    have h3 := mul_lt_mul_of_pos_left hb hdB
    linarith
  · have z1 : m / k1 < b1 := by
      rw [div_lt_iff₀ hk1]
      have : 0 < a1 * (b1 * k1 - m) := by have : 0 ≤ α * k2 * b1 ^ 2 := by positivity
                                          linarith
      linarith [(mul_pos_iff_of_pos_left pa1).1 this]
    have := cubic_end (c3 := -α * k1 * k2 + β * k1 * k2) (c2 := -β * k2 * m - dB * k1) (c1 := dB * m - k1 * uA + k1 * uB) (c0 := -m * uB) hb
      (by linear_combination (-b1 * k1) * e1 + (b1 * k1 - m) * e2) (by linear_combination (-b2 * k1) * f1 + (b2 * k1 - m) * f2)
      (by refine lt_of_eq_of_lt ?_ D1; linear_combination (-k1) * e1 + k1 * e2) (by refine lt_of_eq_of_lt ?_ D2; linear_combination (-k1) * f1 + k1 * f2) z1
    set z := m / k1
    have hz : 0 < z := div_pos hm hk1
    have mz : m = k1 * z := (mul_div_cancel₀ m hk1.ne').symm
    have e : (-α * k1 * k2 + β * k1 * k2) * z ^ 3 + (-β * k2 * m - dB * k1) * z ^ 2 + (dB * m - k1 * uA + k1 * uB) * z + -m * uB = -(k1 * z * (uA + α * k2 * z ^ 2)) := by
      rw [mz]; ring
    rw [e] at this
    have : 0 < k1 * z * (uA + α * k2 * z ^ 2) := by positivity
    linarith

lemma core2 {m k1 k2 uA uB uC dB dC α β p a1 b1 c1 a2 b2 c2 : ℝ} (hk1 : 0 < k1) (hk2 : 0 < k2) (hA : 0 < uA) (hC : 0 < uC) (hdB : 0 < dB) (hdC : 0 < dC)
    (hα : 0 ≤ α) (hβ : β ≤ 0) (hp : 0 ≤ p) (h0 : p = 0 ∨ α = 0) (pa1 : 0 < a1) (pb1 : 0 < b1) (pc1 : 0 < c1) (pa2 : 0 < a2) (hb : b1 < b2)
    (e1 : uA + m * a1 - k1 * a1 * b1 + α * k2 * b1 * c1 = 0) (e2 : uB - dB * b1 - k1 * a1 * b1 + β * k2 * b1 * c1 = 0)
    (e3 : uC - dC * c1 + p * k1 * a1 * b1 - k2 * b1 * c1 = 0)
    (f1 : uA + m * a2 - k1 * a2 * b2 + α * k2 * b2 * c2 = 0) (f2 : uB - dB * b2 - k1 * a2 * b2 + β * k2 * b2 * c2 = 0)
    (f3 : uC - dC * c2 + p * k1 * a2 * b2 - k2 * b2 * c2 = 0)
    (D1 : (m - k1 * b1) * ((-dB - k1 * a1 + β * k2 * c1) * (-dC - k2 * b1) - β * k2 * b1 * (p * k1 * a1 - k2 * c1)) -
      (-(k1 * a1) + α * k2 * c1) * (-(k1 * b1) * (-dC - k2 * b1) - β * k2 * b1 * (p * k1 * b1)) +
      α * k2 * b1 * (-(k1 * b1) * (p * k1 * a1 - k2 * c1) - (-dB - k1 * a1 + β * k2 * c1) * (p * k1 * b1)) < 0)
    (D2 : (m - k1 * b2) * ((-dB - k1 * a2 + β * k2 * c2) * (-dC - k2 * b2) - β * k2 * b2 * (p * k1 * a2 - k2 * c2)) -
      (-(k1 * a2) + α * k2 * c2) * (-(k1 * b2) * (-dC - k2 * b2) - β * k2 * b2 * (p * k1 * b2)) +
      α * k2 * b2 * (-(k1 * b2) * (p * k1 * a2 - k2 * c2) - (-dB - k1 * a2 + β * k2 * c2) * (p * k1 * b2)) < 0) : False := by
  have pb2 := pb1.trans hb
  have αp : α * p = 0 := by rcases h0 with h | h <;> rw [h] <;> ring
  rcases le_or_gt m 0 with hm | hm
  · have key : a1 * b1 ≤ a2 * b2 ∧ c1 * b1 ≤ c2 * b2 := by
      have ab0 := mul_pos pa1 pb1
      have cb0 := mul_pos pc1 pb1
      rcases h0 with rfl | rfl
      · have kc := hom_mono (m := -dC) (F1 := uC) (F2 := uC) (X1 := c1) (X2 := c2) (by linarith) hk2 pb1 hb le_rfl hC.le (by linear_combination -e3) (by linear_combination -f3)
        refine ⟨hom_mono (F1 := uA + α * k2 * (c1 * b1)) (F2 := uA + α * k2 * (c2 * b2)) hm hk1 pb1 hb ?_ (by positivity) (by linear_combination e1) (by linear_combination f1), kc⟩
        have := mul_le_mul_of_nonneg_left kc (mul_nonneg hα hk2.le); linarith
      · have ka := hom_mono (F1 := uA) (F2 := uA) (X1 := a1) (X2 := a2) hm hk1 pb1 hb le_rfl hA.le (by linear_combination e1) (by linear_combination f1)
        refine ⟨ka, hom_mono (m := -dC) (F1 := uC + p * k1 * (a1 * b1)) (F2 := uC + p * k1 * (a2 * b2)) (by linarith) hk2 pb1 hb ?_ (by positivity) (by linear_combination -e3) (by linear_combination -f3)⟩
        have := mul_le_mul_of_nonneg_left ka (mul_nonneg hp hk1.le); linarith
    have h1 := mul_le_mul_of_nonneg_left key.1 hk1.le
    have h2 := mul_le_mul_of_nonneg_left key.2 (mul_nonneg (neg_nonneg.2 hβ) hk2.le)
    have h3 := mul_lt_mul_of_pos_left hb hdB
    linarith
  · have z1 : m / k1 < b1 := by
      rw [div_lt_iff₀ hk1]
      have : 0 < a1 * (b1 * k1 - m) := by have : 0 ≤ α * k2 * b1 * c1 := by positivity
                                          linarith
      linarith [(mul_pos_iff_of_pos_left pa1).1 this]
    have := cubic_end (c3 := -dB * k1 * k2) (c2 := -α * k1 * k2 * uC + β * k1 * k2 * p * uA + β * k1 * k2 * uC - dB * dC * k1 + dB * k2 * m - k1 * k2 * uA + k1 * k2 * uB)
      (c1 := -β * k2 * m * uC + dB * dC * m - dC * k1 * uA + dC * k1 * uB - k2 * m * uB) (c0 := -dC * m * uB) hb
      (by rcases h0 with rfl | rfl
          · linear_combination (-b1 * k1 * (b1 * k2 + dC)) * e1 + ((b1 * k1 - m) * (b1 * k2 + dC)) * e2 + (-b1 * k2 * (α * b1 * k1 - b1 * β * k1 + β * m)) * e3
          · linear_combination (b1 * k1 * (b1 * β * k2 * p - b1 * k2 - dC)) * e1 + ((b1 * k1 - m) * (b1 * k2 + dC)) * e2 + (b1 * β * k2 * (b1 * k1 - m)) * e3)
      (by rcases h0 with rfl | rfl
          · linear_combination (-b2 * k1 * (b2 * k2 + dC)) * f1 + ((b2 * k1 - m) * (b2 * k2 + dC)) * f2 + (-b2 * k2 * (α * b2 * k1 - b2 * β * k1 + β * m)) * f3
          · linear_combination (b2 * k1 * (b2 * β * k2 * p - b2 * k2 - dC)) * f1 + ((b2 * k1 - m) * (b2 * k2 + dC)) * f2 + (b2 * β * k2 * (b2 * k1 - m)) * f3)
      (by refine lt_of_eq_of_lt ?_ D1
          rcases h0 with rfl | rfl
          · linear_combination (-k1 * (2 * b1 * k2 + dC)) * e1 + (2 * b1 * k1 * k2 + dC * k1 - k2 * m) * e2 + (-k2 * (2 * α * b1 * k1 - 2 * b1 * β * k1 + β * m)) * e3
          · linear_combination (k1 * (2 * b1 * β * k2 * p - 2 * b1 * k2 - dC)) * e1 + (2 * b1 * k1 * k2 + dC * k1 - k2 * m) * e2 + (β * k2 * (2 * b1 * k1 - m)) * e3)
      (by refine lt_of_eq_of_lt ?_ D2
          rcases h0 with rfl | rfl
          · linear_combination (-k1 * (2 * b2 * k2 + dC)) * f1 + (2 * b2 * k1 * k2 + dC * k1 - k2 * m) * f2 + (-k2 * (2 * α * b2 * k1 - 2 * b2 * β * k1 + β * m)) * f3
          · linear_combination (k1 * (2 * b2 * β * k2 * p - 2 * b2 * k2 - dC)) * f1 + (2 * b2 * k1 * k2 + dC * k1 - k2 * m) * f2 + (β * k2 * (2 * b2 * k1 - m)) * f3) z1
    set z := m / k1
    have hz : 0 < z := div_pos hm hk1
    have mz : m = k1 * z := (mul_div_cancel₀ m hk1.ne').symm
    have e : -dB * k1 * k2 * z ^ 3 + (-α * k1 * k2 * uC + β * k1 * k2 * p * uA + β * k1 * k2 * uC - dB * dC * k1 + dB * k2 * m - k1 * k2 * uA + k1 * k2 * uB) * z ^ 2 +
        (-β * k2 * m * uC + dB * dC * m - dC * k1 * uA + dC * k1 * uB - k2 * m * uB) * z + -dC * m * uB =
        -(k1 * z * (uA * (dC + k2 * z) + α * k2 * z * uC + -β * k2 * z * p * uA)) := by rw [mz]; ring
    rw [e] at this
    have s1 : 0 ≤ -β * k2 * z * p * uA := by have := neg_nonneg.2 hβ; positivity
    have s2 : 0 ≤ α * k2 * z * uC := by positivity
    have s3 : 0 < uA * (dC + k2 * z) := by positivity
    have : 0 < k1 * z * (uA * (dC + k2 * z) + α * k2 * z * uC + -β * k2 * z * p * uA) := mul_pos (mul_pos hk1 hz) (by linarith)
    linarith

lemma sum_trip {r0 r1 r2 : Rx} (n1 : r0 ≠ r1) (n2 : r0 ≠ r2) (n3 : r1 ≠ r2) (F : Rx → ℝ) : ∑ r ∈ ({r0, r1, r2} : Finset Rx), F r = F r0 + (F r1 + F r2) := by
  rw [sum_insert (by simp [n1, n2]), sum_insert (by simp [n3]), sum_singleton]

theorem fam1 (p x y z : ℕ) (hy : y ≤ 2) : ¬ Bistable ({((1,0,0),(2,0,0)), ((1,1,0),(0,0,p)), ((0,2,0),(x,y,z))} : Finset Rx) := by
  rintro ⟨k, u, d, X, Y, hk, hu, hd, hX, hY, hXY, hfx, hfy, sx, sy⟩
  have n1 : (((1,0,0),(2,0,0)) : Rx) ≠ ((1,1,0),(0,0,p)) := by simp
  have n2 : (((1,0,0),(2,0,0)) : Rx) ≠ ((0,2,0),(x,y,z)) := by simp
  have n3 : (((1,1,0),(0,0,p)) : Rx) ≠ ((0,2,0),(x,y,z)) := by simp
  have k1 := hk ((1,1,0),(0,0,p)) (by simp)
  have k2 := hk ((0,2,0),(x,y,z)) (by simp)
  set K0 := k ((1,0,0),(2,0,0))
  set K1 := k ((1,1,0),(0,0,p))
  set K2 := k ((0,2,0),(x,y,z))
  have E : ∀ Z, (∀ i, field ({((1,0,0),(2,0,0)), ((1,1,0),(0,0,p)), ((0,2,0),(x,y,z))} : Finset Rx) k u d Z i = 0) → (u 0 + (K0 - d 0) * Z 0 - K1 * Z 0 * Z 1 + x * K2 * Z 1 ^ 2 = 0 ∧ u 1 - d 1 * Z 1 - K1 * Z 0 * Z 1 + (y - 2) * K2 * Z 1 ^ 2 = 0 ∧
      u 2 - d 2 * Z 2 + p * K1 * Z 0 * Z 1 + z * K2 * Z 1 ^ 2 = 0) := fun Z h => by
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    rw [field, sum_trip n1 n2 n3] at h0 h1 h2
    simp only [mono, Fin.prod_univ_three, dl, co, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_zero, pow_one, mul_one, one_mul,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2 ⊢
    exact ⟨by linear_combination h0, by linear_combination h1, by linear_combination h2⟩
  have DD : ∀ Z, (jac ({((1,0,0),(2,0,0)), ((1,1,0),(0,0,p)), ((0,2,0),(x,y,z))} : Finset Rx) k d Z).det < 0 → ((K0 - d 0) - K1 * Z 1) * (d 1 + K1 * Z 0 - 2 * (y - 2) * K2 * Z 1) + K1 * Z 1 * (K1 * Z 0 - 2 * x * K2 * Z 1) < 0 := fun Z h => by
    rw [Matrix.det_fin_three] at h
    simp only [jac, sum_trip n1 n2 n3] at h
    simp only [dmono, dl, co, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_zero, pow_one, mul_one, one_mul,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, if_true, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
      show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, if_false, Nat.sub_self, zero_mul, mul_zero, sub_zero, zero_add, add_zero,
      show 2 - 1 = 1 from rfl] at h
    by_contra hc; push Not at hc
    have := mul_nonneg (hd 2).le hc
    refine absurd h (not_lt.2 (this.trans (le_of_eq ?_))); ring
  obtain ⟨a1, a2, a3⟩ := E X hfx
  obtain ⟨b1, b2, b3⟩ := E Y hfy
  have DX := DD X sx.det_neg
  have DY := DD Y sy.det_neg
  have hβ : (y : ℝ) - 2 ≤ 0 := by have : (y : ℝ) ≤ 2 := by exact_mod_cast hy
                                 linarith
  rcases lt_trichotomy (X 1) (Y 1) with h | h | h
  · exact core1 k1 k2 (hu 0) (hd 1) (Nat.cast_nonneg x) hβ (hX 0) (hX 1) h a1 a2 b1 b2 DX DY
  · refine hXY ?_
    have c0 : X 0 = Y 0 := by
      rw [h] at a2
      have : K1 * Y 1 * (X 0 - Y 0) = 0 := by linear_combination b2 - a2
      linarith [(mul_eq_zero.1 this).resolve_left (mul_pos k1 (hY 1)).ne']
    have c2 : X 2 = Y 2 := by
      rw [h, c0] at a3
      have : d 2 * (X 2 - Y 2) = 0 := by linear_combination b3 - a3
      linarith [(mul_eq_zero.1 this).resolve_left (hd 2).ne']
    funext i; fin_cases i <;> [exact c0; exact h; exact c2]
  · exact core1 k1 k2 (hu 0) (hd 1) (Nat.cast_nonneg x) hβ (hY 0) (hY 1) h b1 b2 a1 a2 DY DX

theorem fam2 (p x y : ℕ) (hy : y ≤ 1) (h0 : p = 0 ∨ x = 0) : ¬ Bistable ({((1,0,0),(2,0,0)), ((1,1,0),(0,0,p)), ((0,1,1),(x,y,0))} : Finset Rx) := by
  rintro ⟨k, u, d, X, Y, hk, hu, hd, hX, hY, hXY, hfx, hfy, sx, sy⟩
  have n1 : (((1,0,0),(2,0,0)) : Rx) ≠ ((1,1,0),(0,0,p)) := by simp
  have n2 : (((1,0,0),(2,0,0)) : Rx) ≠ ((0,1,1),(x,y,0)) := by simp
  have n3 : (((1,1,0),(0,0,p)) : Rx) ≠ ((0,1,1),(x,y,0)) := by simp
  have k1 := hk ((1,1,0),(0,0,p)) (by simp)
  have k2 := hk ((0,1,1),(x,y,0)) (by simp)
  set K0 := k ((1,0,0),(2,0,0))
  set K1 := k ((1,1,0),(0,0,p))
  set K2 := k ((0,1,1),(x,y,0))
  have E : ∀ Z, (∀ i, field ({((1,0,0),(2,0,0)), ((1,1,0),(0,0,p)), ((0,1,1),(x,y,0))} : Finset Rx) k u d Z i = 0) → (u 0 + (K0 - d 0) * Z 0 - K1 * Z 0 * Z 1 + x * K2 * Z 1 * Z 2 = 0 ∧ u 1 - d 1 * Z 1 - K1 * Z 0 * Z 1 + (y - 1) * K2 * Z 1 * Z 2 = 0 ∧
      u 2 - d 2 * Z 2 + p * K1 * Z 0 * Z 1 - K2 * Z 1 * Z 2 = 0) := fun Z h => by
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    rw [field, sum_trip n1 n2 n3] at h0 h1 h2
    simp only [mono, Fin.prod_univ_three, dl, co, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_zero, pow_one, mul_one, one_mul,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2 ⊢
    exact ⟨by linear_combination h0, by linear_combination h1, by linear_combination h2⟩
  have DD : ∀ Z, (jac ({((1,0,0),(2,0,0)), ((1,1,0),(0,0,p)), ((0,1,1),(x,y,0))} : Finset Rx) k d Z).det < 0 → ((K0 - d 0) - K1 * Z 1) * ((-d 1 - K1 * Z 0 + (y - 1) * K2 * Z 2) * (-d 2 - K2 * Z 1) - (y - 1) * K2 * Z 1 * (p * K1 * Z 0 - K2 * Z 2)) -
      (-(K1 * Z 0) + x * K2 * Z 2) * (-(K1 * Z 1) * (-d 2 - K2 * Z 1) - (y - 1) * K2 * Z 1 * (p * K1 * Z 1)) +
      x * K2 * Z 1 * (-(K1 * Z 1) * (p * K1 * Z 0 - K2 * Z 2) - (-d 1 - K1 * Z 0 + (y - 1) * K2 * Z 2) * (p * K1 * Z 1)) < 0 := fun Z h => by
    rw [Matrix.det_fin_three] at h
    simp only [jac, sum_trip n1 n2 n3] at h
    simp only [dmono, dl, co, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_zero, pow_one, mul_one, one_mul,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, if_true, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
      show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, if_false, Nat.sub_self, zero_mul, mul_zero, sub_zero, zero_add, add_zero,
      show 2 - 1 = 1 from rfl] at h
    refine lt_of_eq_of_lt ?_ h; ring
  obtain ⟨a1, a2, a3⟩ := E X hfx
  obtain ⟨b1, b2, b3⟩ := E Y hfy
  have DX := DD X sx.det_neg
  have DY := DD Y sy.det_neg
  have hβ : (y : ℝ) - 1 ≤ 0 := by have : (y : ℝ) ≤ 1 := by exact_mod_cast hy
                                 linarith
  have h0' : (p : ℝ) = 0 ∨ (x : ℝ) = 0 := by rcases h0 with h | h <;> simp [h]
  rcases lt_trichotomy (X 1) (Y 1) with h | h | h
  · exact core2 k1 k2 (hu 0) (hu 2) (hd 1) (hd 2) (Nat.cast_nonneg x) hβ (Nat.cast_nonneg p) h0' (hX 0) (hX 1) (hX 2) (hY 0) h a1 a2 a3 b1 b2 b3 DX DY
  · refine hXY ?_
    rw [h] at a1 a2 a3
    -- `X 0 - Y 0` and `X 2 - Y 2` solve a homogeneous linear system
    have g3 : (d 2 + K2 * Y 1) * (X 2 - Y 2) = p * K1 * Y 1 * (X 0 - Y 0) := by linear_combination b3 - a3
    have g2 : K1 * Y 1 * (X 0 - Y 0) = (y - 1) * K2 * Y 1 * (X 2 - Y 2) := by linear_combination b2 - a2
    have q1 : 0 < d 2 + K2 * Y 1 := by have := mul_pos k2 (hY 1); linarith [hd 2]
    have c2 : X 2 = Y 2 := by
      have : (d 2 + K2 * Y 1 - p * ((y - 1) * K2 * Y 1)) * (X 2 - Y 2) = 0 := by linear_combination g3 + p * g2
      have q2 : 0 ≤ p * (-(y - 1) * K2 * Y 1) := mul_nonneg (Nat.cast_nonneg p) (mul_nonneg (mul_nonneg (by linarith) k2.le) (hY 1).le)
      linarith [(mul_eq_zero.1 this).resolve_left (by linarith)]
    have c0 : X 0 = Y 0 := by
      rw [c2, sub_self, mul_zero] at g2
      linarith [(mul_eq_zero.1 g2).resolve_left (mul_pos k1 (hY 1)).ne']
    funext i; fin_cases i <;> [exact c0; exact h; exact c2]
  · exact core2 k1 k2 (hu 0) (hu 2) (hd 1) (hd 2) (Nat.cast_nonneg x) hβ (Nat.cast_nonneg p) h0' (hY 0) (hY 1) (hY 2) (hX 0) h b1 b2 b3 a1 a2 a3 DY DX

end CSTR3.KB

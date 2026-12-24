import Bistab.Poly

/-!
# Two states with positive determinant are impossible in seven families

If `y²` appears in neither balance (`E = Q = 0`), then `y = (b + L x + H x²) / w` with `w = -G - I x > 0`, and the steady states
are roots of the cubic `P(x) = (a + A x - C x²) w + (B - S x)(b + L x + H x²)`, with `P'(x) = -det J` at a steady state.
Two roots with `P' < 0` force the signs `c₃ < 0 < c₂`, `c₁ < 0 < c₀`.  Each family contradicts one of them, directly, after
moving the origin to the pole of `y` (`shift`), or after a change of scale (`scale`).
-/

namespace Bistab

/-- Two roots of a cubic with negative slope: the third root lies between them and the leading coefficient is negative. -/
lemma cubic {c3 c2 c1 c0 r s : ℝ} (hrs : r < s) (pr : c3 * r ^ 3 + c2 * r ^ 2 + c1 * r + c0 = 0)
    (ps : c3 * s ^ 3 + c2 * s ^ 2 + c1 * s + c0 = 0) (dr : 3 * c3 * r ^ 2 + 2 * c2 * r + c1 < 0)
    (ds : 3 * c3 * s ^ 2 + 2 * c2 * s + c1 < 0) :
    ∃ q, r < q ∧ q < s ∧ c3 < 0 ∧ c2 = -c3 * (r + s + q) ∧ c1 = c3 * (r * s + r * q + s * q) ∧ c0 = -c3 * (r * s * q) := by
  have hne : s - r ≠ 0 := (sub_pos.2 hrs).ne'
  have h1 : c1 = -c3 * (r ^ 2 + r * s + s ^ 2) - c2 * (r + s) := by
    apply mul_left_cancel₀ hne; linear_combination ps - pr
  have a1 : 0 < c3 * r + (c2 + c3 * (r + s)) := by
    by_contra h
    have := mul_nonneg (sub_pos.2 hrs).le (sub_nonneg.2 (not_lt.1 h))
    rw [h1] at dr; nlinarith
  have a2 : c3 * s + (c2 + c3 * (r + s)) < 0 := by
    by_contra h
    have := mul_nonneg (sub_pos.2 hrs).le (not_lt.1 h)
    rw [h1] at ds; nlinarith
  have h3 : c3 < 0 := by
    by_contra h
    have := mul_nonneg (sub_pos.2 hrs).le (not_lt.1 h)
    nlinarith
  have hq : c3 * (-(c2 + c3 * (r + s)) / c3) = -(c2 + c3 * (r + s)) := mul_div_cancel₀ _ h3.ne
  generalize -(c2 + c3 * (r + s)) / c3 = q at hq
  refine ⟨q, ?_, ?_, h3, ?_, ?_, ?_⟩
  · by_contra h
    have := mul_le_mul_of_nonpos_left (not_lt.1 h) h3.le
    rw [hq] at this; linarith
  · by_contra h
    have := mul_le_mul_of_nonpos_left (not_lt.1 h) h3.le
    rw [hq] at this; linarith
  · linear_combination hq
  · linear_combination h1 - (r + s) * hq
  · linear_combination pr - r * h1 + r * s * hq

variable {a A B C S b L G H I x y X Y : ℝ}

/-- `w = -G - I x` is positive at a steady state. -/
lemma w_pos (h : Two a A B C S 0 b L G H I 0 x y X Y) : 0 < -G - I * x := by
  have := h.b0; have := h.x0; have := h.y0; have := h.L0; have := h.H0
  have e : (-G - I * x) * y = b + L * x + H * x ^ 2 := by linear_combination -h.g
  have : 0 < (-G - I * x) * y := by rw [e]; positivity
  exact pos_of_mul_pos_left this h.y0.le

/-- The steady states are roots of the cubic, with slope `-det J`. -/
lemma root (h : Two a A B C S 0 b L G H I 0 x y X Y) :
    (C * I - S * H) * x ^ 3 + (C * G - A * I + B * H - S * L) * x ^ 2 + (-A * G - a * I + B * L - S * b) * x + (B * b - a * G) = 0 ∧
    3 * (C * I - S * H) * x ^ 2 + 2 * (C * G - A * I + B * H - S * L) * x + (-A * G - a * I + B * L - S * b) < 0 := by
  constructor
  · linear_combination (-G - I * x) * h.f + (B - S * x) * h.g
  · have e : 3 * (C * I - S * H) * x ^ 2 + 2 * (C * G - A * I + B * H - S * L) * x + (-A * G - a * I + B * L - S * b) =
        -((A - 2 * C * x - S * y) * (G + I * x - 2 * 0 * y) - (B - S * x + 2 * 0 * y) * (L + 2 * H * x + I * y)) := by
      linear_combination (-I) * h.f - S * h.g
    rw [e]; linarith [h.d]

/-- The third root and the coefficients in terms of the three roots. -/
lemma third (h : Two a A B C S 0 b L G H I 0 x y X Y) (hlt : x < X) :
    ∃ q, x < q ∧ q < X ∧ C * I - S * H < 0 ∧ C * G - A * I + B * H - S * L = -(C * I - S * H) * (x + X + q) ∧
      -A * G - a * I + B * L - S * b = (C * I - S * H) * (x * X + x * q + X * q) ∧ B * b - a * G = -(C * I - S * H) * (x * X * q) := by
  obtain ⟨p1, d1⟩ := root h
  obtain ⟨p2, d2⟩ := root h.symm
  exact cubic hlt p1 p2 d1 d2

/-- The signs of the four coefficients. -/
lemma signs (h : Two a A B C S 0 b L G H I 0 x y X Y) (hlt : x < X) :
    C * I - S * H < 0 ∧ 0 < C * G - A * I + B * H - S * L ∧ -A * G - a * I + B * L - S * b < 0 ∧ 0 < B * b - a * G := by
  obtain ⟨q, h1, h2, h3, e2, e1, e0⟩ := third h hlt
  have hx := h.x0
  have hX := h.X0
  have hq : 0 < q := hx.trans h1
  refine ⟨h3, ?_, ?_, ?_⟩
  · rw [e2]; exact mul_pos (neg_pos.2 h3) (by positivity)
  · rw [e1]; exact mul_neg_of_neg_of_pos h3 (by positivity)
  · rw [e0]; exact mul_pos (neg_pos.2 h3) (by positivity)

/-- **Shift.** `I < 0 < G`: the states lie to the right of the pole `G / (-I)`. -/
lemma shift (h : Two a A B C S 0 b L G H I 0 x y X Y) (hlt : x < X) (hI : I < 0) (_hG : 0 < G) :
    0 < (C * G - A * I + B * H - S * L) * (-I) + 3 * (C * I - S * H) * G ∧
    3 * (C * I - S * H) * G ^ 2 + 2 * (C * G - A * I + B * H - S * L) * G * (-I) + (-A * G - a * I + B * L - S * b) * I ^ 2 < 0 := by
  obtain ⟨q, h1, h2, h3, e2, e1, -⟩ := third h hlt
  have w := w_pos h
  have p1 : 0 < x * (-I) - G := by linarith
  have p2 : 0 < q * (-I) - G := by nlinarith
  have p3 : 0 < X * (-I) - G := by nlinarith
  rw [e2, e1]
  refine ⟨?_, ?_⟩
  · have e : -(C * I - S * H) * (x + X + q) * (-I) + 3 * (C * I - S * H) * G =
        -(C * I - S * H) * ((x * (-I) - G) + (q * (-I) - G) + (X * (-I) - G)) := by ring
    rw [e]; exact mul_pos (neg_pos.2 h3) (by positivity)
  · have e : 3 * (C * I - S * H) * G ^ 2 + 2 * (-(C * I - S * H) * (x + X + q)) * G * (-I) +
        (C * I - S * H) * (x * X + x * q + X * q) * I ^ 2 =
        (C * I - S * H) * ((x * (-I) - G) * (q * (-I) - G) + (x * (-I) - G) * (X * (-I) - G) + (q * (-I) - G) * (X * (-I) - G)) := by ring
    rw [e]; exact mul_neg_of_neg_of_pos h3 (by positivity)

/-- **Scale.** `I > 0`: the states lie to the left of the pole `-G / I`, and this is impossible if `S ≥ 0` and `B H ≤ -C G`. -/
lemma scale (h : Two a A B C S 0 b L G H I 0 x y X Y) (hlt : x < X) (hI : 0 < I) (hS : 0 ≤ S) (hBH : B * H + C * G ≤ 0) : False := by
  obtain ⟨q, h1, h2, h3, e2, e1, e0⟩ := third h hlt
  have hx := h.x0
  have hX := h.X0
  have hq : 0 < q := hx.trans h1
  have p3 : 0 < -G - I * X := w_pos h.symm
  have p1 : 0 < -G - I * x := w_pos h
  have p2 : 0 < -G - I * q := by nlinarith
  have hG : 0 < -G := by have := mul_pos hI hX; linarith
  -- value of the cubic at the pole, times `I³`
  have v : (B * I + S * G) * (b * I ^ 2 + L * (-G) * I + H * G ^ 2) =
      (C * I - S * H) * ((-G - I * x) * (-G - I * X) * (-G - I * q)) := by
    linear_combination (-G) ^ 2 * I * e2 + (-G) * I ^ 2 * e1 + I ^ 3 * e0
  have hb := h.b0
  have hL := h.L0
  have hH := h.H0
  have hN : 0 < b * I ^ 2 + L * (-G) * I + H * G ^ 2 := by positivity
  have hneg : (B * I + S * G) * (b * I ^ 2 + L * (-G) * I + H * G ^ 2) < 0 := by
    rw [v]; exact mul_neg_of_neg_of_pos h3 (by positivity)
  have hB : B * I + S * G < 0 := by
    by_contra hc
    exact absurd (mul_nonneg (not_lt.1 hc) hN.le) (not_le.2 hneg)
  -- `I c₁ - G c₂ > 0`
  have k1 : 0 < I * (-A * G - a * I + B * L - S * b) + (-G) * (C * G - A * I + B * H - S * L) := by
    rw [e1, e2]
    have e : I * ((C * I - S * H) * (x * X + x * q + X * q)) + (-G) * (-(C * I - S * H) * (x + X + q)) =
        -(C * I - S * H) * (x * (-G - I * X) + q * (-G - I * X) + X * (-G - I * X) + I * (X * X - x * q)) := by ring
    rw [e]
    have : 0 < X * X - x * q := by nlinarith
    exact mul_pos (neg_pos.2 h3) (by positivity)
  have ha := h.a0
  have t1 : 0 < a * I ^ 2 := by positivity
  have t2 : 0 ≤ S * b * I := by positivity
  have t3 : L * (B * I + S * G) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hL hB.le
  have t4 : (-G) * (B * H + C * G) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hG.le hBH
  nlinarith

/-- Both orders of the two states. -/
lemma wlog_lt {P : Prop} (h : Two a A B C S 0 b L G H I 0 x y X Y)
    (H1 : ∀ x y X Y, Two a A B C S 0 b L G H I 0 x y X Y → x < X → P) : P := by
  rcases lt_or_gt_of_ne h.x_ne with hl | hl
  · exact H1 _ _ _ _ h hl
  · exact H1 _ _ _ _ h.symm hl

/-! ### The families -/

/-- **K1.** `c₃ ≥ 0`. -/
theorem K1 (h : Two a A B C S 0 b L G H I 0 x y X Y) (hc : S * H ≤ C * I) : False :=
  wlog_lt h fun _ _ _ _ h hl => by linarith [(signs h hl).1]

/-- **K2.** `H = 0`. -/
theorem K2 (h : Two a A B C S 0 b L G 0 I 0 x y X Y) (hA : A < 0) (hIS : I ≤ S) (hSL : 0 ≤ S ∨ L ≤ -A) : False :=
  wlog_lt h fun x y X Y h hl => by
    obtain ⟨s3, s2, -, -⟩ := signs h hl
    have hC := h.C0
    have hL := h.L0
    have hI : I < 0 := by
      by_contra hc
      have := mul_nonneg hC (not_lt.1 hc); linarith
    have key : -A * I - S * L ≤ 0 := by
      rcases hSL with hS | hS
      · have := mul_nonneg hS hL; nlinarith
      · nlinarith [mul_nonneg (sub_nonneg.2 hIS) hL, mul_nonneg (neg_nonneg.2 hI.le) (sub_nonneg.2 hS)]
    have hG : 0 < G := by
      by_contra hc
      have := mul_nonneg hC (neg_nonneg.2 (not_lt.1 hc)); linarith
    have := (shift h hl hI hG).1
    have t1 : (-A * I - S * L) * (-I) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg key (neg_nonneg.2 hI.le)
    have t2 : 0 ≤ C * G * (-I) := mul_nonneg (mul_nonneg hC hG.le) (neg_nonneg.2 hI.le)
    nlinarith

/-- **K3.** `H = L = 0`, `S = I`. -/
theorem K3 (h : Two a A B C I 0 b 0 G 0 I 0 x y X Y) : False :=
  wlog_lt h fun x y X Y h hl => by
    obtain ⟨s3, s2, s1, -⟩ := signs h hl
    have hC := h.C0
    have ha := h.a0
    have hb := h.b0
    have hI : I < 0 := by
      by_contra hc
      have := mul_nonneg hC (not_lt.1 hc); linarith
    have hAG : 0 < A * G := by nlinarith [mul_pos (add_pos ha hb) (neg_pos.2 hI)]
    by_cases hG : 0 < G
    · have hA : 0 < A := pos_of_mul_pos_left hAG hG.le
      obtain ⟨q1, q2⟩ := shift h hl hI hG
      have t1 : 0 < G * (A * I ^ 2 - 2 * C * G * (-I)) := mul_pos hG (by linarith)
      have t2 : 0 ≤ C * G ^ 2 * (-I) := by have := neg_pos.2 hI; positivity
      have t3 : 0 < (a + b) * (-I) * I ^ 2 := by have := neg_pos.2 hI; have := hI.ne; positivity
      nlinarith
    · have hG' : G ≤ 0 := not_lt.1 hG
      have hA : A < 0 := by
        by_contra hc
        have := mul_nonneg (not_lt.1 hc) (neg_nonneg.2 hG'); linarith
      nlinarith [mul_nonneg hC (neg_nonneg.2 hG'), mul_pos (neg_pos.2 hA) (neg_pos.2 hI)]

/-- **K4.** -/
theorem K4 (h : Two a A B C S 0 b L G H I 0 x y X Y) (hA : A < 0) (hIS : I ≤ S) (hSL : 0 ≤ S ∨ L ≤ -A)
    (hBH : B = 0 ∨ G < 0 ∧ B * H + C * G ≤ 0) : False :=
  wlog_lt h fun x y X Y h hl => by
    obtain ⟨-, s2, -, s0⟩ := signs h hl
    have hC := h.C0
    have hL := h.L0
    have ha := h.a0
    obtain ⟨-, hBH⟩ : G < 0 ∧ B * H + C * G ≤ 0 := by
      rcases hBH with rfl | hBH
      · have hG : G < 0 := by
          by_contra hc
          have := mul_nonneg ha.le (not_lt.1 hc); linarith
        exact ⟨hG, by nlinarith [mul_nonneg hC (neg_nonneg.2 hG.le)]⟩
      · exact hBH
    by_cases hI : 0 < I
    · exact scale h hl hI (hI.le.trans hIS) hBH
    · have hI := not_lt.1 hI
      have key : -A * I - S * L ≤ 0 := by
        rcases hSL with hS | hS
        · have := mul_nonneg hS hL; nlinarith
        · nlinarith [mul_nonneg (sub_nonneg.2 hIS) hL, mul_nonneg (neg_nonneg.2 hI) (sub_nonneg.2 hS)]
      linarith

/-- **K5.** -/
theorem K5 (h : Two a A B C S 0 b L G H I 0 x y X Y) (hI : 0 ≤ I) (hIS : I ≤ S) (hBH : B * H + C * G ≤ 0) : False :=
  wlog_lt h fun x y X Y h hl => by
    rcases hI.eq_or_lt with hI | hI
    · have s2 := (signs h hl).2.1
      have := mul_nonneg (hI ▸ hIS : (0 : ℝ) ≤ S) h.L0
      rw [← hI] at s2; linarith
    · exact scale h hl hI (hI.le.trans hIS) hBH

/-- **K6.** `L = 0`, `S = I`. -/
theorem K6 (h : Two a A B C I 0 b 0 G H I 0 x y X Y) (hHC : H ≤ C) (hG : G < 0) (hBH : B * H + C * G ≤ 0) : False :=
  wlog_lt h fun x y X Y h hl => by
    obtain ⟨s3, s2, s1, -⟩ := signs h hl
    have ha := h.a0
    have hb := h.b0
    have hI : I < 0 := by
      by_contra hc
      have := mul_nonneg (not_lt.1 hc) (sub_nonneg.2 hHC); linarith
    have hA : 0 < A := by
      by_contra hc
      have := mul_nonneg (neg_nonneg.2 (not_lt.1 hc)) (neg_nonneg.2 hI.le); linarith
    nlinarith [mul_pos hA (neg_pos.2 hG), mul_pos (add_pos ha hb) (neg_pos.2 hI)]

/-- **K7.** `f + g` is linear: the states lie on a line, and on it `f` is a polynomial of degree two. -/
theorem K7 {E : ℝ} (h : Two a A B C S E b L G C S E x y X Y) : False := by
  have hne := h.x_ne
  have l1 : a + b + (A + L) * x + (B + G) * y = 0 := by linear_combination h.f + h.g
  have l2 : a + b + (A + L) * X + (B + G) * Y = 0 := by linear_combination h.f' + h.g'
  have l3 : (A + L) * (x - X) + (B + G) * (y - Y) = 0 := by linear_combination l1 - l2
  have d := h.d
  have d' := h.d'
  -- the determinants are `T f_x - R f_y`, with `R = A + L`, `T = B + G`
  have e : (A - 2 * C * x - S * y) * (G + S * x - 2 * E * y) - (B - S * x + 2 * E * y) * (L + 2 * C * x + S * y) =
      (B + G) * (A - 2 * C * x - S * y) - (A + L) * (B - S * x + 2 * E * y) := by ring
  have e' : (A - 2 * C * X - S * Y) * (G + S * X - 2 * E * Y) - (B - S * X + 2 * E * Y) * (L + 2 * C * X + S * Y) =
      (B + G) * (A - 2 * C * X - S * Y) - (A + L) * (B - S * X + 2 * E * Y) := by ring
  rw [e] at d
  rw [e'] at d'
  have hT : B + G ≠ 0 := by
    intro hT
    rw [hT] at l3 d
    have : A + L = 0 := by
      have : (A + L) * (x - X) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hne)
    rw [this] at d; linarith
  -- secant identity for a quadratic: the slopes at the two roots along the line are opposite
  have s : (x - X) * (((B + G) * (A - 2 * C * x - S * y) - (A + L) * (B - S * x + 2 * E * y)) +
      ((B + G) * (A - 2 * C * X - S * Y) - (A + L) * (B - S * X + 2 * E * Y))) = 0 := by
    linear_combination 2 * (B + G) * (h.f - h.f') - (2 * B - S * (x + X) + 2 * E * (y + Y)) * l3
  have := (mul_eq_zero.1 s).resolve_left (sub_ne_zero.2 hne)
  linarith

end Bistab

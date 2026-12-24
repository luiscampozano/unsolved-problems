import Bistab.Poly

/-!
# Inheritance: adding reactions keeps bistability

Keep the two stable states and add the new reactions with a small constant `ε`.  For each species the two equations "balance = 0
at the first state" and "balance = 0 at the second state" are a `2 × 2` linear system for its inflow and outflow, solvable
because the states differ in that species.  Inflow, outflow, trace and determinant are polynomials in `ε`: they keep their
signs for small `ε`.  No implicit function theorem is needed.

With one common outflow constant (`BistableEq`) there is one more equation.  It is solved with the constant of one old reaction
`r`, which must have nonzero weight `ed r` (`BistableEq'`).
-/

namespace Bistab

/-- The states exchanged: `(x, y)` of `rx` is the state `(y, x)` of the exchanged network. -/
lemma tot_sw (rx : List Rx) (k : Rx → ℝ) (φ ψ : ℕ × ℕ → ℝ) (γ δ : Rx → ℝ) (h : ∀ a, φ (a.2, a.1) = ψ a) (h' : ∀ e, γ (sw e) = δ e) :
    tot (rx.map sw) (fun e => k (sw e)) φ γ = tot rx k ψ δ := by
  rw [tot, tot, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
  show k (sw (sw e)) * (φ (sw e).1 * γ (sw e)) = _
  rw [h', sw_sw]
  congr 2
  exact h e.1

lemma Stable.sw {rx : List Rx} {k : Rx → ℝ} {u1 u2 d1 d2 x y : ℝ} (h : Stable rx k u1 u2 d1 d2 x y) :
    Stable (rx.map sw) (fun e => k (Bistab.sw e)) u2 u1 d2 d1 y x := by
  obtain ⟨hx, hy, e1, e2, ht, hd⟩ := h
  have m : ∀ a : ℕ × ℕ, mo y x (a.2, a.1) = mo x y a := fun a => by simp only [mo]; ring
  have mx : ∀ a : ℕ × ℕ, mox y x (a.2, a.1) = moy x y a := fun a => by simp only [mox, moy]; ring
  have my : ∀ a : ℕ × ℕ, moy y x (a.2, a.1) = mox x y a := fun a => by simp only [mox, moy]; ring
  have p : ∀ e : Rx, (g1 (Bistab.sw e) : ℝ) = g2 e := fun _ => rfl
  have q : ∀ e : Rx, (g2 (Bistab.sw e) : ℝ) = g1 e := fun _ => rfl
  have a11 : j11 (rx.map Bistab.sw) (fun e => k (Bistab.sw e)) d2 y x = j22 rx k d2 x y := by rw [j11, j22, tot_sw _ _ _ _ _ _ mx p]
  have a22 : j22 (rx.map Bistab.sw) (fun e => k (Bistab.sw e)) d1 y x = j11 rx k d1 x y := by rw [j11, j22, tot_sw _ _ _ _ _ _ my q]
  have a12 : j12 (rx.map Bistab.sw) (fun e => k (Bistab.sw e)) y x = j21 rx k x y := by rw [j12, j21, tot_sw _ _ _ _ _ _ my p]
  have a21 : j21 (rx.map Bistab.sw) (fun e => k (Bistab.sw e)) y x = j12 rx k x y := by rw [j12, j21, tot_sw _ _ _ _ _ _ mx q]
  refine ⟨hy, hx, ?_, ?_, ?_, ?_⟩
  · rw [f1, tot_sw _ _ _ _ _ _ m p]; exact e2
  · rw [f2, tot_sw _ _ _ _ _ _ m q]; exact e1
  · rw [tr, a11, a22]; rw [tr] at ht; linarith
  · rw [de, a11, a22, a12, a21]; rw [de] at hd; linarith

/-- Exchanging `A` and `B` keeps bistability. -/
theorem Bistable.sw {rx : List Rx} (h : Bistable rx) : Bistable (rx.map sw) := by
  obtain ⟨k, u1, u2, d1, d2, x, y, X, Y, hk, h1, h2, h3, h4, hne, hs, ht⟩ := h
  refine ⟨fun e => k (Bistab.sw e), u2, u1, d2, d1, y, x, Y, X, fun e he => ?_, h2, h1, h4, h3, fun h => hne ?_, hs.sw, ht.sw⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
    exact hk a ha
  · simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩

theorem BistableEq.sw {rx : List Rx} (h : BistableEq rx) : BistableEq (rx.map sw) := by
  obtain ⟨k, u1, u2, d, x, y, X, Y, hk, h1, h2, h3, hne, hs, ht⟩ := h
  refine ⟨fun e => k (Bistab.sw e), u2, u1, d, y, x, Y, X, fun e he => ?_, h2, h1, h3, fun h => hne ?_, hs.sw, ht.sw⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
    exact hk a ha
  · simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩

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

section
variable {rx₀ rx : List Rx}

/-- The added reactions. -/
def added (rx₀ rx : List Rx) : List Rx := rx.filter fun e => !decide (e ∈ rx₀)

/-- New constants: `k + ε t` on the old reactions, `ε` on the added ones. -/
noncomputable def kNew (rx₀ : List Rx) (k t : Rx → ℝ) (ε : ℝ) (e : Rx) : ℝ := if e ∈ rx₀ then k e + ε * t e else ε

lemma tot_new (h₀ : rx₀.Nodup) (h : rx.Nodup) (hs : ∀ e ∈ rx₀, e ∈ rx) (k t : Rx → ℝ) (ε : ℝ) (φ : ℕ × ℕ → ℝ) (γ : Rx → ℝ) :
    tot rx (kNew rx₀ k t ε) φ γ = tot rx₀ k φ γ + ε * (tot rx₀ t φ γ + tot (added rx₀ rx) (fun _ => 1) φ γ) := by
  have hp : rx.Perm (rx₀ ++ added rx₀ rx) := by
    refine (List.perm_ext_iff_of_nodup h ?_).2 fun e => ?_
    · refine List.nodup_append.2 ⟨h₀, h.filter _, fun a ha b hb hab => ?_⟩
      subst hab
      simp [added, ha] at hb
    · by_cases he : e ∈ rx₀ <;> simp [added, he]
      exact hs e he
  have h1 : (rx₀.map fun e => kNew rx₀ k t ε e * (φ e.1 * γ e)).sum = tot rx₀ k φ γ + ε * tot rx₀ t φ γ := by
    rw [tot, tot, ← List.sum_map_mul_left, ← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun e he => ?_)
    simp only [kNew, he, if_true]; ring
  have h2 : ((added rx₀ rx).map fun e => kNew rx₀ k t ε e * (φ e.1 * γ e)).sum = ε * tot (added rx₀ rx) (fun _ => 1) φ γ := by
    rw [tot, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun e he => ?_)
    have : e ∉ rx₀ := by simpa using (List.mem_filter.1 he).2
    simp [kNew, this]
  rw [tot, (hp.map _).sum_eq, List.map_append, List.sum_append, h1, h2]; ring

/-- One stable state, with every constant moved by `ε` times something: it stays stable for small `ε`, if the balances stay `0`. -/
lemma Stable.move (h₀ : rx₀.Nodup) (h : rx.Nodup) (hs : ∀ e ∈ rx₀, e ∈ rx) {k t : Rx → ℝ} {u1 u2 d1 d2 x y : ℝ}
    (H : Stable rx₀ k u1 u2 d1 d2 x y) (v1 v2 e1 e2 : ℝ)
    (z1 : v1 - e1 * x + (tot rx₀ t (mo x y) g1 + tot (added rx₀ rx) (fun _ => 1) (mo x y) g1) = 0)
    (z2 : v2 - e2 * y + (tot rx₀ t (mo x y) g2 + tot (added rx₀ rx) (fun _ => 1) (mo x y) g2) = 0) :
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ ε, 0 < ε → ε ≤ e0 →
      Stable rx (kNew rx₀ k t ε) (u1 + ε * v1) (u2 + ε * v2) (d1 + ε * e1) (d2 + ε * e2) x y := by
  obtain ⟨hx, hy, b1, b2, ht, hd⟩ := H
  set N : (ℕ × ℕ → ℝ) → (Rx → ℝ) → ℝ := fun φ γ => tot rx₀ t φ γ + tot (added rx₀ rx) (fun _ => 1) φ γ with hN
  have T := fun ε φ γ => tot_new h₀ h hs k t ε φ γ
  obtain ⟨a, ha, A⟩ := small_pos (-(-e1 + N (mox x y) g1 + (-e2 + N (moy x y) g2))) 0 (neg_pos.2 ht)
  obtain ⟨b, hb, B⟩ := small_pos
    (j11 rx₀ k d1 x y * (-e2 + N (moy x y) g2) + (-e1 + N (mox x y) g1) * j22 rx₀ k d2 x y -
      (j12 rx₀ k x y * N (mox x y) g2 + N (moy x y) g1 * j21 rx₀ k x y))
    ((-e1 + N (mox x y) g1) * (-e2 + N (moy x y) g2) - N (moy x y) g1 * N (mox x y) g2) hd
  refine ⟨min a b, lt_min ha hb, fun ε he hle => ⟨hx, hy, ?_, ?_, ?_, ?_⟩⟩
  · rw [f1] at b1 ⊢; rw [T]; linear_combination b1 + ε * z1
  · rw [f2] at b2 ⊢; rw [T]; linear_combination b2 + ε * z2
  · have := A ε he (hle.trans (min_le_left _ _))
    simp only [tr, j11, j22, T, hN] at this ⊢; linarith
  · refine lt_of_lt_of_eq (B ε he (hle.trans (min_le_right _ _))) ?_
    simp only [de, j11, j12, j21, j22, T, hN]; ring

/-- **Inheritance.** Every network that contains a bistable network is bistable. -/
theorem Bistable.mono (h₀ : rx₀.Nodup) (h : rx.Nodup) (hd : ∀ e ∈ rx₀, e ∈ dirs) (hs : ∀ e ∈ rx₀, e ∈ rx) (H : Bistable rx₀) :
    Bistable rx := by
  have hne : ∃ (k : Rx → ℝ) (u1 u2 d1 d2 x y X Y : ℝ), (∀ e ∈ rx₀, 0 < k e) ∧ 0 < u1 ∧ 0 < u2 ∧ 0 < d1 ∧ 0 < d2 ∧ x ≠ X ∧ y ≠ Y ∧
      Stable rx₀ k u1 u2 d1 d2 x y ∧ Stable rx₀ k u1 u2 d1 d2 X Y := by
    obtain ⟨k, u1, u2, d1, d2, x, y, X, Y, hk, h1, h2, h3, h4, hne, s, s'⟩ := H
    obtain ⟨hx, hy⟩ := states_ne hd hk h1 h2 hne s s'
    exact ⟨k, u1, u2, d1, d2, x, y, X, Y, hk, h1, h2, h3, h4, hx, hy, s, s'⟩
  obtain ⟨k, u1, u2, d1, d2, x, y, X, Y, hk, h1, h2, h3, h4, hx, hy, s, s'⟩ := hne
  set p : (Rx → ℝ) → ℝ → ℝ → ℝ := fun γ x y => tot rx₀ (fun _ => 0) (mo x y) γ + tot (added rx₀ rx) (fun _ => 1) (mo x y) γ with hp
  set e1 := (p g1 x y - p g1 X Y) / (x - X) with he1
  set e2 := (p g2 x y - p g2 X Y) / (y - Y) with he2
  have q1 : e1 * (x - X) = p g1 x y - p g1 X Y := div_mul_cancel₀ _ (sub_ne_zero.2 hx)
  have q2 : e2 * (y - Y) = p g2 x y - p g2 X Y := div_mul_cancel₀ _ (sub_ne_zero.2 hy)
  obtain ⟨a, ha, A⟩ := s.move h₀ h hs (t := fun _ => 0) (e1 * x - p g1 x y) (e2 * y - p g2 x y) e1 e2
    (by simp only [hp]; ring) (by simp only [hp]; ring)
  obtain ⟨b, hb, B⟩ := s'.move h₀ h hs (t := fun _ => 0) (e1 * x - p g1 x y) (e2 * y - p g2 x y) e1 e2
    (by have := q1; simp only [hp] at this ⊢; linarith) (by have := q2; simp only [hp] at this ⊢; linarith)
  obtain ⟨c1, hc1, C1⟩ := small_pos (e1 * x - p g1 x y) 0 h1
  obtain ⟨c2, hc2, C2⟩ := small_pos (e2 * y - p g2 x y) 0 h2
  obtain ⟨c3, hc3, C3⟩ := small_pos e1 0 h3
  obtain ⟨c4, hc4, C4⟩ := small_pos e2 0 h4
  obtain ⟨ε, he, l1, l2, l3, l4, l5, l6⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ a ∧ ε ≤ b ∧ ε ≤ c1 ∧ ε ≤ c2 ∧ ε ≤ c3 ∧ ε ≤ c4 :=
    ⟨min a (min b (min c1 (min c2 (min c3 c4)))), by simp only [lt_min_iff]; exact ⟨ha, hb, hc1, hc2, hc3, hc4⟩,
      by simp, by simp, by simp, by simp, by simp, by simp⟩
  refine ⟨kNew rx₀ k (fun _ => 0) ε, _, _, _, _, x, y, X, Y, fun e _ => ?_, ?_, ?_, ?_, ?_, fun h => hx (Prod.mk.inj h).1, A ε he l1, B ε he l2⟩
  · unfold kNew; split
    · rename_i h; simpa using hk e h
    · exact he
  · have := C1 ε he l3; linarith
  · have := C2 ε he l4; linarith
  · have := C3 ε he l5; linarith
  · have := C4 ε he l6; linarith

/-- Weight of a reaction in the condition "both outflow constants are equal", at the states `(x, y)` and `(X, Y)`. -/
def ed {K : Type} [Field K] (x y X Y : K) (e : Rx) : K := (mo X Y e.1 - mo x y e.1) * (g1 e * (Y - y) - g2 e * (X - x))

/-- Bistability with equal outflow constants, with a reaction `r` of nonzero weight. -/
def BistableEq' (rx : List Rx) : Prop :=
  ∃ (k : Rx → ℝ) (u1 u2 d x y X Y : ℝ) (r : Rx), (∀ e ∈ rx, 0 < k e) ∧ 0 < u1 ∧ 0 < u2 ∧ 0 < d ∧ (x, y) ≠ (X, Y) ∧ r ∈ rx ∧
    ed x y X Y r ≠ 0 ∧ Stable rx k u1 u2 d d x y ∧ Stable rx k u1 u2 d d X Y

theorem BistableEq'.toEq {rx : List Rx} (h : BistableEq' rx) : BistableEq rx := by
  obtain ⟨k, u1, u2, d, x, y, X, Y, r, hk, h1, h2, h3, hne, -, -, s, s'⟩ := h
  exact ⟨k, u1, u2, d, x, y, X, Y, hk, h1, h2, h3, hne, s, s'⟩

lemma tot_single {rx : List Rx} (h : rx.Nodup) {r : Rx} (hr : r ∈ rx) (τ : ℝ) (φ : ℕ × ℕ → ℝ) (γ : Rx → ℝ) :
    tot rx (fun e => if e = r then τ else 0) φ γ = τ * (φ r.1 * γ r) := by
  induction rx with
  | nil => simp at hr
  | cons e rx ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    simp only [tot, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.1 hr with rfl | hr'
    · have : (rx.map fun e => (if e = r then τ else 0) * (φ e.1 * γ e)).sum = 0 := by
        refine List.sum_eq_zero fun t ht => ?_
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 ht
        have : e ≠ r := fun h => h1 (h ▸ he)
        simp [this]
      rw [this]; simp
    · have : e ≠ r := fun h => h1 (h ▸ hr')
      rw [ih h2 hr']; simp [this]

lemma ed_sum (rx : List Rx) (x y X Y : ℝ) : (rx.map (ed x y X Y)).sum =
    (tot rx (fun _ => 1) (mo X Y) g1 - tot rx (fun _ => 1) (mo x y) g1) * (Y - y) -
    (tot rx (fun _ => 1) (mo X Y) g2 - tot rx (fun _ => 1) (mo x y) g2) * (X - x) := by
  induction rx with
  | nil => simp [tot]
  | cons e rx ih =>
    simp only [tot, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, ed]; ring

/-- **Inheritance with equal outflow constants.** -/
theorem BistableEq'.mono (h₀ : rx₀.Nodup) (h : rx.Nodup) (hd : ∀ e ∈ rx₀, e ∈ dirs) (hs : ∀ e ∈ rx₀, e ∈ rx) (H : BistableEq' rx₀) :
    BistableEq rx := by
  obtain ⟨k, u1, u2, d, x, y, X, Y, r, hk, h1, h2, h3, hne, hr, hw, s, s'⟩ := H
  obtain ⟨hx, hy⟩ := states_ne hd hk h1 h2 hne s s'
  set q : (Rx → ℝ) → ℝ → ℝ → ℝ := fun γ x y => tot (added rx₀ rx) (fun _ => 1) (mo x y) γ with hq
  set τ : ℝ := -((added rx₀ rx).map (ed x y X Y)).sum / ed x y X Y r with hτ
  have hτ' : τ * ed x y X Y r = -((added rx₀ rx).map (ed x y X Y)).sum := div_mul_cancel₀ _ hw
  rw [ed_sum, ed] at hτ'
  set t : Rx → ℝ := fun e => if e = r then τ else 0 with ht
  have T : ∀ φ γ, tot rx₀ t φ γ = τ * (φ r.1 * γ r) := tot_single h₀ hr τ
  set p1 : ℝ → ℝ → ℝ := fun x y => τ * (mo x y r.1 * g1 r) + q g1 x y with hp1
  set p2 : ℝ → ℝ → ℝ := fun x y => τ * (mo x y r.1 * g2 r) + q g2 x y with hp2
  set η := (p1 x y - p1 X Y) / (x - X) with hη
  have q1 : η * (x - X) = p1 x y - p1 X Y := div_mul_cancel₀ _ (sub_ne_zero.2 hx)
  have q2 : η * (y - Y) = p2 x y - p2 X Y := by
    apply mul_right_cancel₀ (sub_ne_zero.2 hx)
    have : (p1 x y - p1 X Y) * (y - Y) = (p2 x y - p2 X Y) * (x - X) := by
      simp only [hp1, hp2, hq]; linear_combination hτ'
    linear_combination (y - Y) * q1 + this
  obtain ⟨a, ha, A⟩ := s.move h₀ h hs (t := t) (η * x - p1 x y) (η * y - p2 x y) η η
    (by rw [T]; simp only [hp1, hq]; ring) (by rw [T]; simp only [hp2, hq]; ring)
  obtain ⟨b, hb, B⟩ := s'.move h₀ h hs (t := t) (η * x - p1 x y) (η * y - p2 x y) η η
    (by rw [T]; have := q1; simp only [hp1, hq] at this ⊢; linarith) (by rw [T]; have := q2; simp only [hp2, hq] at this ⊢; linarith)
  obtain ⟨c1, hc1, C1⟩ := small_pos (η * x - p1 x y) 0 h1
  obtain ⟨c2, hc2, C2⟩ := small_pos (η * y - p2 x y) 0 h2
  obtain ⟨c3, hc3, C3⟩ := small_pos η 0 h3
  obtain ⟨c4, hc4, C4⟩ := small_pos τ 0 (hk r hr)
  obtain ⟨ε, he, l1, l2, l3, l4, l5, l6⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ a ∧ ε ≤ b ∧ ε ≤ c1 ∧ ε ≤ c2 ∧ ε ≤ c3 ∧ ε ≤ c4 :=
    ⟨min a (min b (min c1 (min c2 (min c3 c4)))), by simp only [lt_min_iff]; exact ⟨ha, hb, hc1, hc2, hc3, hc4⟩,
      by simp, by simp, by simp, by simp, by simp, by simp⟩
  refine ⟨kNew rx₀ k t ε, _, _, _, x, y, X, Y, fun e _ => ?_, ?_, ?_, ?_, fun h => hx (Prod.mk.inj h).1, A ε he l1, B ε he l2⟩
  · unfold kNew; split
    · rename_i h
      by_cases her : e = r
      · subst her
        have := C4 ε he l6
        simp only [ht, if_true]; linarith
      · simpa [ht, her] using hk e h
    · exact he
  · have := C1 ε he l3; linarith
  · have := C2 ε he l4; linarith
  · have := C3 ε he l5; linarith

end

end Bistab

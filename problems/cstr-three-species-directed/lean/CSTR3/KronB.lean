import CSTR3.Kron

/-!
# The same as `Kron.lean`, with digits of 128 bits

A polynomial in `p, q, r` with integer coefficients is evaluated at `p = B`, `q = B^n`, `r = B^(n m)` with `B = 2^128`.  If
its degrees in `p, q` are below `n, m` and the sum of the absolute values of its coefficients is below `2^127`, its
coefficients are the digits of that integer in base `B` whenever all those digits are below `2^127`.  Then they are all
nonnegative, and so is the polynomial for `p, q, r ≥ 0`.
-/

namespace CSTR3.KB

abbrev Bs : ℕ := 2 ^ 128

/-- Terms: coefficient and three exponents. -/
abbrev Tm := ℤ × ℕ × ℕ × ℕ

def ix (n m : ℕ) (t : Tm) : ℕ := t.2.1 + n * (t.2.2.1 + m * t.2.2.2)
/-- Real value. -/
def tv (p q r : ℝ) (L : List Tm) : ℝ := (L.map fun t => (t.1 : ℝ) * (p ^ t.2.1 * q ^ t.2.2.1 * r ^ t.2.2.2)).sum
/-- Packed value. -/
def tk (n m : ℕ) (L : List Tm) : ℤ := (L.map fun t => t.1 * (Bs : ℤ) ^ ix n m t).sum
def tn (L : List Tm) : ℕ := (L.map fun t => t.1.natAbs).sum

/-- `v` is the value at `p, q, r` of a polynomial of degrees `≤ a, b, c`, norm `≤ M` and packed value `k`. -/
def Rp (n m : ℕ) (p q r : ℝ) (a b c M : ℕ) (k : ℤ) (v : ℝ) : Prop :=
  ∃ L : List Tm, (∀ t ∈ L, t.2.1 ≤ a ∧ t.2.2.1 ≤ b ∧ t.2.2.2 ≤ c) ∧ tn L ≤ M ∧ tk n m L = k ∧ tv p q r L = v

variable {n m : ℕ} {p q r : ℝ} {a b c M a' b' c' M' : ℕ} {k k' : ℤ} {v v' : ℝ}

lemma Rp.mono (h : Rp n m p q r a b c M k v) (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (hM : M ≤ M') :
    Rp n m p q r a' b' c' M' k v := by
  obtain ⟨L, h1, h2, h3, h4⟩ := h
  exact ⟨L, fun t ht => ⟨(h1 t ht).1.trans ha, (h1 t ht).2.1.trans hb, (h1 t ht).2.2.trans hc⟩, h2.trans hM, h3, h4⟩

lemma Rp.add (h : Rp n m p q r a b c M k v) (h' : Rp n m p q r a b c M' k' v') :
    Rp n m p q r a b c (M + M') (k + k') (v + v') := by
  obtain ⟨L, h1, h2, h3, h4⟩ := h
  obtain ⟨L', h1', h2', h3', h4'⟩ := h'
  refine ⟨L ++ L', fun t ht => (List.mem_append.1 ht).elim (h1 t) (h1' t), ?_, ?_, ?_⟩
  · simp only [tn, List.map_append, List.sum_append] at *; omega
  · simp only [tk, List.map_append, List.sum_append] at *; rw [h3, h3']
  · simp only [tv, List.map_append, List.sum_append] at *; rw [h4, h4']

lemma Rp.zero : Rp n m p q r a b c 0 0 0 := ⟨[], by simp, by simp [tn], by simp [tk], by simp [tv]⟩

lemma Rp.neg (h : Rp n m p q r a b c M k v) : Rp n m p q r a b c M (-k) (-v) := by
  obtain ⟨L, h1, h2, h3, h4⟩ := h
  refine ⟨L.map fun t => (-t.1, t.2), ?_, ?_, ?_, ?_⟩
  · intro t ht; obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht; exact h1 s hs
  · simpa [tn, Function.comp_def] using h2
  · rw [← h3]; clear h1 h2 h3 h4
    induction L with
    | nil => simp [tk]
    | cons t L ih => simp only [tk, List.map_cons, List.sum_cons, ix] at *; rw [ih]; ring
  · rw [← h4]; clear h1 h2 h3 h4
    induction L with
    | nil => simp [tv]
    | cons t L ih => simp only [tv, List.map_cons, List.sum_cons] at *; rw [ih]; push_cast; ring

lemma Rp.sub (h : Rp n m p q r a b c M k v) (h' : Rp n m p q r a b c M' k' v') :
    Rp n m p q r a b c (M + M') (k - k') (v - v') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add h'.neg

lemma Rp.mulTerm (t : Tm) (h : Rp n m p q r a b c M k v) :
    Rp n m p q r (t.2.1 + a) (t.2.2.1 + b) (t.2.2.2 + c) (t.1.natAbs * M) (t.1 * (Bs : ℤ) ^ ix n m t * k)
      ((t.1 : ℝ) * (p ^ t.2.1 * q ^ t.2.2.1 * r ^ t.2.2.2) * v) := by
  obtain ⟨L, h1, h2, h3, h4⟩ := h
  refine ⟨L.map fun s => (t.1 * s.1, t.2.1 + s.2.1, t.2.2.1 + s.2.2.1, t.2.2.2 + s.2.2.2), ?_, ?_, ?_, ?_⟩
  · intro x hx; obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    have := h1 s hs; exact ⟨by simp only; omega, by simp only; omega, by simp only; omega⟩
  · refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_left _ h2); clear h1 h2 h3 h4
    induction L with
    | nil => simp [tn]
    | cons s L ih => simp only [tn, List.map_cons, List.sum_cons, Int.natAbs_mul] at *; rw [ih]; ring
  · rw [← h3]; clear h1 h2 h3 h4
    induction L with
    | nil => simp [tk]
    | cons s L ih =>
      simp only [tk, List.map_cons, List.sum_cons] at *; rw [ih]
      have : ix n m (t.1 * s.1, t.2.1 + s.2.1, t.2.2.1 + s.2.2.1, t.2.2.2 + s.2.2.2) = ix n m t + ix n m s := by
        simp only [ix]; ring
      rw [this, pow_add]; ring
  · rw [← h4]; clear h1 h2 h3 h4
    induction L with
    | nil => simp [tv]
    | cons s L ih => simp only [tv, List.map_cons, List.sum_cons] at *; rw [ih]; push_cast; ring

lemma Rp.mul (h : Rp n m p q r a b c M k v) (h' : Rp n m p q r a' b' c' M' k' v') :
    Rp n m p q r (a + a') (b + b') (c + c') (M * M') (k * k') (v * v') := by
  obtain ⟨L, h1, h2, h3, h4⟩ := h
  have gen : ∀ L : List Tm, (∀ t ∈ L, t.2.1 ≤ a ∧ t.2.2.1 ≤ b ∧ t.2.2.2 ≤ c) →
      Rp n m p q r (a + a') (b + b') (c + c') (tn L * M') (tk n m L * k') (tv p q r L * v') := by
    intro L
    induction L with
    | nil => intro _; simpa [tn, tk, tv] using (Rp.zero (n := n) (m := m) (p := p) (q := q) (r := r))
    | cons t L ih =>
      intro H
      have ht := H t (by simp)
      have e1 := (Rp.mulTerm t h').mono (a' := a + a') (b' := b + b') (c' := c + c') (by omega) (by omega) (by omega) le_rfl
      have e := e1.add (ih fun s hs => H s (by simp [hs]))
      simp only [tn, tk, tv, List.map_cons, List.sum_cons, add_mul] at e ⊢
      exact e
  have := gen L h1
  rw [h3, h4] at this
  exact this.mono le_rfl le_rfl le_rfl (Nat.mul_le_mul_right _ h2)

lemma Rp.nat (x : ℕ) : Rp n m p q r a b c x x x :=
  ⟨[((x : ℤ), 0, 0, 0)], by simp, by simp [tn], by simp [tk, ix], by simp [tv]⟩

lemma Rp.pow (h : Rp n m p q r a b c M k v) (e : ℕ) :
    Rp n m p q r (e * a) (e * b) (e * c) (M ^ e) (k ^ e) (v ^ e) := by
  induction e with
  | zero => simpa using (Rp.nat 1 : Rp n m p q r 0 0 0 1 (1 : ℕ) (1 : ℕ))
  | succ e ih =>
    have := ih.mul h
    simpa only [pow_succ, Nat.succ_mul] using this

lemma Rp.onep : Rp n m p q r 1 0 0 2 (1 + Bs : ℕ) (1 + p) :=
  ⟨[(1, 0, 0, 0), (1, 1, 0, 0)], by simp, by simp [tn], by simp [tk, ix], by simp [tv]⟩
lemma Rp.oneq : Rp n m p q r 0 1 0 2 (1 + Bs ^ n : ℕ) (1 + q) :=
  ⟨[(1, 0, 0, 0), (1, 0, 1, 0)], by simp, by simp [tn], by simp [tk, ix], by simp [tv]⟩
lemma Rp.oner : Rp n m p q r 0 0 1 2 (1 + Bs ^ (n * m) : ℕ) (1 + r) :=
  ⟨[(1, 0, 0, 0), (1, 0, 0, 1)], by simp, by simp [tn], by simp [tk, ix], by simp [tv]⟩

/-! ## Digits -/

/-- Digits of a number are the coefficients, when both are small. -/
lemma digits_eq : ∀ (E : ℕ) (f : ℕ → ℤ) (k : ℕ), (∀ e, |f e| < 2 ^ 127) → ∑ e ∈ Finset.range E, f e * (Bs : ℤ) ^ e = k →
    (∀ e < E, k / Bs ^ e % Bs < 2 ^ 127) → ∀ e < E, f e = (k / Bs ^ e % Bs : ℕ) := by
  intro E
  induction E with
  | zero => intro f k _ _ _ e he; exact absurd he (by omega)
  | succ E ih =>
    intro f k hf hs hd
    rw [Finset.sum_range_succ'] at hs
    have h0 : ∑ e ∈ Finset.range E, f (e + 1) * (Bs : ℤ) ^ (e + 1) = Bs * ∑ e ∈ Finset.range E, f (e + 1) * (Bs : ℤ) ^ e := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by rw [pow_succ]; ring
    rw [h0, pow_zero, mul_one] at hs
    set T := ∑ e ∈ Finset.range E, f (e + 1) * (Bs : ℤ) ^ e with hT
    have a0 := abs_lt.1 (hf 0)
    have d0 := hd 0 (by omega)
    rw [pow_zero, Nat.div_one] at d0
    have hB : (Bs : ℤ) = 340282366920938463463374607431768211456 := by norm_num [Bs]
    have hB' : Bs = 340282366920938463463374607431768211456 := by norm_num [Bs]
    rw [hB] at hs
    rw [hB'] at d0
    have e0 : f 0 = ((k % 340282366920938463463374607431768211456 : ℕ) : ℤ) := by push_cast; omega
    have eT : T = ((k / 340282366920938463463374607431768211456 : ℕ) : ℤ) := by push_cast at e0 ⊢; omega
    have := ih (fun e => f (e + 1)) (k / Bs) (fun e => hf _) (by rw [hB']; exact eT) (fun e he => by
      have := hd (e + 1) (by omega)
      rwa [pow_succ', ← Nat.div_div_eq_div_mul] at this)
    intro e he
    rcases e with _ | e
    · rw [pow_zero, Nat.div_one, hB']; exact e0
    · rw [pow_succ', ← Nat.div_div_eq_div_mul]; exact this e (by omega)

lemma sum_index (E : ℕ) {R : Type} [CommRing R] (g : ℕ → R) (n m : ℕ) (L : List Tm) (h : ∀ t ∈ L, ix n m t < E) :
    ∑ e ∈ Finset.range E, (((L.map fun t => if ix n m t = e then t.1 else 0).sum : ℤ) : R) * g e =
      (L.map fun t => (t.1 : R) * g (ix n m t)).sum := by
  induction L with
  | nil => simp
  | cons t L ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, Finset.sum_add_distrib]
    rw [ih fun s hs => h s (by simp [hs])]
    congr 1
    rw [Finset.sum_eq_single (ix n m t)]
    · simp
    · intro e _ he; simp [Ne.symm he]
    · intro he; exact absurd (Finset.mem_range.2 (h t (by simp))) he

lemma coef_le (n m e : ℕ) (L : List Tm) : |(L.map fun t => if ix n m t = e then t.1 else 0).sum| ≤ (tn L : ℤ) := by
  induction L with
  | nil => simp [tn]
  | cons t L ih =>
    simp only [tn, List.map_cons, List.sum_cons, Nat.cast_add, Int.natCast_natAbs] at ih ⊢
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    split <;> simp

/-- All digits of `k` in base `2^128`, among the first `E`, are below `2^127`. -/
def Small (E k : ℕ) : Prop := ∀ e < E, k / Bs ^ e % Bs < 2 ^ 127

private lemma ix_parts {n m i j l : ℕ} (hi : i < n) (hj : j < m) :
    (i + n * (j + m * l)) % n = i ∧ (i + n * (j + m * l)) / n % m = j ∧ (i + n * (j + m * l)) / n / m = l := by
  have hn : 0 < n := by omega
  have hm : 0 < m := by omega
  refine ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi], ?_, ?_⟩ <;>
    rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hi, Nat.zero_add]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  · rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hj, Nat.zero_add]

theorem Rp.sign {k : ℕ} (h : Rp n m p q r a b c M k v) (ha : a < n) (hb : b < m) (hM : M < 2 ^ 127)
    (hk : Small (n * (m * (c + 1))) k) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    0 ≤ v ∧ (k ≠ 0 → 0 < p → 0 < q → 0 < r → 0 < v) := by
  obtain ⟨L, h1, h2, h3, h4⟩ := h
  set E := n * (m * (c + 1)) with hE
  have hlt : ∀ t ∈ L, ix n m t < E := by
    intro t ht
    obtain ⟨i, j, l⟩ := h1 t ht
    have x1 : t.2.2.1 + m * t.2.2.2 + 1 ≤ m * (c + 1) := by nlinarith
    have x2 : n * (t.2.2.1 + m * t.2.2.2 + 1) ≤ E := Nat.mul_le_mul_left n x1
    unfold ix; nlinarith
  set f : ℕ → ℤ := fun e => (L.map fun t => if ix n m t = e then t.1 else 0).sum with hf
  have hfb : ∀ e, |f e| < 2 ^ 127 := fun e =>
    lt_of_le_of_lt (coef_le n m e L) (by exact_mod_cast lt_of_le_of_lt h2 hM)
  have hs : ∑ e ∈ Finset.range E, f e * (Bs : ℤ) ^ e = k := by
    have := sum_index E (R := ℤ) (fun e => (Bs : ℤ) ^ e) n m L hlt
    simp only [Int.cast_id] at this
    rw [← h3, tk, ← this]
  have hd := digits_eq E f k hfb hs hk
  set g : ℕ → ℝ := fun e => p ^ (e % n) * q ^ (e / n % m) * r ^ (e / n / m) with hg
  have hv : v = ∑ e ∈ Finset.range E, ((f e : ℤ) : ℝ) * g e := by
    rw [← h4, hf, sum_index E g n m L hlt, tv]
    congr 1
    refine List.map_congr_left fun t ht => ?_
    obtain ⟨i, j, l⟩ := h1 t ht
    obtain ⟨e1, e2, e3⟩ := ix_parts (l := t.2.2.2) (lt_of_le_of_lt i ha) (lt_of_le_of_lt j hb)
    simp only [hg, ix, e1, e2, e3]
  have hfnn : ∀ e ∈ Finset.range E, (0 : ℝ) ≤ ((f e : ℤ) : ℝ) := fun e he => by
    rw [hd e (Finset.mem_range.1 he)]; positivity
  have hgnn : ∀ e, 0 ≤ g e := fun e => by positivity
  refine ⟨by rw [hv]; exact Finset.sum_nonneg fun e he => mul_nonneg (hfnn e he) (hgnn e), fun k0 p0 q0 r0 => ?_⟩
  rw [hv]
  refine Finset.sum_pos' (fun e he => mul_nonneg (hfnn e he) (hgnn e)) ?_
  by_contra hno
  push Not at hno
  have hz : ∀ e ∈ Finset.range E, f e = 0 := by
    intro e he
    have h0 := hno e he
    have gp : 0 < g e := by positivity
    have : ((f e : ℤ) : ℝ) ≤ 0 := by
      by_contra hc; push Not at hc; exact absurd h0 (not_le.2 (mul_pos hc gp))
    exact_mod_cast le_antisymm this (hfnn e he)
  apply k0
  have : (k : ℤ) = 0 := by rw [← hs]; exact Finset.sum_eq_zero fun e he => by rw [hz e he, zero_mul]
  exact_mod_cast this

/-! ## The digit test with one `land` -/

/-- `Σ_{e<E} 2^127 · B^e`, by its defining equation. -/
def IsMask (E w : ℕ) : Prop := w * (Bs - 1) = 2 ^ 127 * (Bs ^ E - 1)

lemma pred_mul (y b : ℕ) (hb : 0 < b) : (y + 1) * b - 1 = b * y + (b - 1) := by
  rw [Nat.add_mul, Nat.mul_comm y b, one_mul]; omega

lemma mask_ar (w y : ℕ) (h : w * 340282366920938463463374607431768211455 = 170141183460469231731687303715884105728 * (340282366920938463463374607431768211456 * y + 340282366920938463463374607431768211455)) :
    w = 340282366920938463463374607431768211456 * (w / 340282366920938463463374607431768211456) + 170141183460469231731687303715884105728 ∧
      w / 340282366920938463463374607431768211456 * 340282366920938463463374607431768211455 = 170141183460469231731687303715884105728 * y := by omega

lemma mask_h (E w y : ℕ) (hy : Bs ^ E = y + 1) (h : IsMask (E + 1) w) :
    w * 340282366920938463463374607431768211455 = 170141183460469231731687303715884105728 * (340282366920938463463374607431768211456 * y + 340282366920938463463374607431768211455) := by
  have h1 : Bs ^ (E + 1) - 1 = Bs * y + (Bs - 1) := by rw [pow_succ Bs E, hy]; exact pred_mul _ _ (by norm_num [Bs])
  unfold IsMask at h
  rw [h1] at h
  exact h

lemma bit_step (v e : ℕ) : (2 ^ 128 * v + 2 ^ 127).testBit (127 + 128 * e) = true ↔ e = 0 ∨ ∃ e', e = e' + 1 ∧ v.testBit (127 + 128 * e') = true := by
  rw [Nat.testBit_two_pow_mul_add _ (Nat.pow_lt_pow_right (by norm_num) (by norm_num))]
  rcases e with _ | e
  · rw [if_pos (by norm_num)]
    exact ⟨fun _ => Or.inl rfl, fun _ => Nat.testBit_two_pow_self⟩
  · rw [if_neg (by omega), show 127 + 128 * (e + 1) - 128 = 127 + 128 * e by omega]
    exact ⟨fun h => Or.inr ⟨e, rfl, h⟩, fun h => by
      rcases h with h | ⟨e', h, h'⟩
      · omega
      · rwa [show e = e' by omega]⟩

lemma mask_bit : ∀ (E w : ℕ), IsMask E w → ∀ e < E, w.testBit (127 + 128 * e) = true := by
  intro E
  induction E with
  | zero => intro w _ e he; omega
  | succ E ih =>
    intro w h e he
    obtain ⟨y, hy⟩ : ∃ y, Bs ^ E = y + 1 := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero _ (by norm_num [Bs]))
    obtain ⟨a1, a2⟩ := mask_ar w y (mask_h E w y hy h)
    have hv : IsMask E (w / 340282366920938463463374607431768211456) := by
      unfold IsMask; rw [show Bs ^ E - 1 = y by rw [hy]; rfl]; exact a2
    rw [a1]
    refine (bit_step _ _).2 ?_
    rcases e with _ | e
    · exact Or.inl rfl
    · exact Or.inr ⟨e, rfl, ih _ hv e (by omega)⟩

lemma small_of_land {E w k : ℕ} (hw : IsMask E w) (h : k &&& w = 0) : Small E k := by
  intro e he
  have h1 := mask_bit E w hw e he
  have h2 : k.testBit (127 + 128 * e) = false := by
    have := congrArg (fun x => Nat.testBit x (127 + 128 * e)) h
    simpa [Nat.testBit_and, h1] using this
  have h3 : (k / Bs ^ e % Bs).testBit 127 = false := by
    have : Bs ^ e = 2 ^ (128 * e) := by rw [pow_mul]
    rw [this, show Bs = 2 ^ 128 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, h2]; simp
  have h4 : k / Bs ^ e % Bs < 2 ^ (127 + 1) := Nat.mod_lt _ (by norm_num [Bs])
  by_contra hc
  push Not at hc
  have := Nat.testBit_two_pow_add_eq (k / Bs ^ e % Bs - 2 ^ 127) 127
  rw [Nat.add_sub_cancel' hc, h3, Nat.testBit_lt_two_pow (by omega)] at this
  simp at this

end CSTR3.KB

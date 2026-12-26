import CSTR3.Core

/-!
# Packed polynomials in six variables, with digits of any size

Same idea as `KronB.lean`: a polynomial with integer coefficients is evaluated at powers of `B = 2 ^ (b + 1)` (the variables get the radices
`g.a, …, g.e`).  If the degrees are below the radices, the sum of the absolute values of the coefficients is below `2 ^ b` and every digit of the
number is below `2 ^ b`, the coefficients are the digits, so they are all nonnegative.
-/

namespace CSTR3.Mid

/-- Six exponents. -/
structure Ex where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ

def Ex.add (x y : Ex) : Ex := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d, x.e + y.e, x.f + y.f⟩
def Ex.zero : Ex := ⟨0, 0, 0, 0, 0, 0⟩
def Ex.le (x y : Ex) : Prop := x.a ≤ y.a ∧ x.b ≤ y.b ∧ x.c ≤ y.c ∧ x.d ≤ y.d ∧ x.e ≤ y.e ∧ x.f ≤ y.f

/-- Radices of the first five variables, and digits of `b + 1` bits. -/
structure Rad where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  bit : ℕ

def Rad.B (g : Rad) : ℕ := 2 ^ (g.bit + 1)

def ix (g : Rad) (x : Ex) : ℕ := x.a + g.a * (x.b + g.b * (x.c + g.c * (x.d + g.d * (x.e + g.e * x.f))))
lemma ix_add (g : Rad) (x y : Ex) : ix g (x.add y) = ix g x + ix g y := by simp only [ix, Ex.add]; ring

/-- Value of a monomial. -/
def mv (z : ℕ → ℝ) (x : Ex) : ℝ := z 0 ^ x.a * z 1 ^ x.b * z 2 ^ x.c * z 3 ^ x.d * z 4 ^ x.e * z 5 ^ x.f
lemma mv_add (z : ℕ → ℝ) (x y : Ex) : mv z (x.add y) = mv z x * mv z y := by simp only [mv, Ex.add, pow_add]; ring

abbrev Tm := ℤ × Ex
def tv (z : ℕ → ℝ) (L : List Tm) : ℝ := (L.map fun t => (t.1 : ℝ) * mv z t.2).sum
def tk (g : Rad) (L : List Tm) : ℤ := (L.map fun t => t.1 * (g.B : ℤ) ^ ix g t.2).sum
def tn (L : List Tm) : ℕ := (L.map fun t => t.1.natAbs).sum

/-- `v` is the value at `z` of a polynomial of degrees `≤ D`, norm `≤ M` and packed value `k`. -/
def Rp (g : Rad) (z : ℕ → ℝ) (D : Ex) (M : ℕ) (k : ℤ) (v : ℝ) : Prop :=
  ∃ L : List Tm, (∀ t ∈ L, t.2.le D) ∧ tn L ≤ M ∧ tk g L = k ∧ tv z L = v

variable {g : Rad} {z : ℕ → ℝ} {D D' : Ex} {M M' : ℕ} {k k' : ℤ} {v v' : ℝ}

lemma Ex.le.trans {x y w : Ex} (h : x.le y) (h' : y.le w) : x.le w := by
  obtain ⟨a, b, c, d, e, f⟩ := h; obtain ⟨a', b', c', d', e', f'⟩ := h'
  exact ⟨a.trans a', b.trans b', c.trans c', d.trans d', e.trans e', f.trans f'⟩
lemma Ex.le.add {x y w u : Ex} (h : x.le y) (h' : w.le u) : (x.add w).le (y.add u) := by
  obtain ⟨a, b, c, d, e, f⟩ := h; obtain ⟨a', b', c', d', e', f'⟩ := h'
  exact ⟨Nat.add_le_add a a', Nat.add_le_add b b', Nat.add_le_add c c', Nat.add_le_add d d', Nat.add_le_add e e', Nat.add_le_add f f'⟩

lemma Rp.mono (h : Rp g z D M k v) (hD : D.le D') (hM : M ≤ M') : Rp g z D' M' k v := by
  obtain ⟨L, h1, h2, h3, h4⟩ := h; exact ⟨L, fun t ht => (h1 t ht).trans hD, h2.trans hM, h3, h4⟩

lemma Rp.add (h : Rp g z D M k v) (h' : Rp g z D M' k' v') : Rp g z D (M + M') (k + k') (v + v') := by
  obtain ⟨L, h1, h2, h3, h4⟩ := h
  obtain ⟨L', h1', h2', h3', h4'⟩ := h'
  refine ⟨L ++ L', fun t ht => (List.mem_append.1 ht).elim (h1 t) (h1' t), ?_, ?_, ?_⟩
  · simp only [tn, List.map_append, List.sum_append] at *; omega
  · simp only [tk, List.map_append, List.sum_append] at *; rw [h3, h3']
  · simp only [tv, List.map_append, List.sum_append] at *; rw [h4, h4']

lemma Rp.zero : Rp g z D 0 0 0 := ⟨[], by simp, by simp [tn], by simp [tk], by simp [tv]⟩

lemma Rp.mulTerm (t : Tm) (h : Rp g z D M k v) (h0 : t.2.le D') :
    Rp g z (D'.add D) (t.1.natAbs * M) (t.1 * (g.B : ℤ) ^ ix g t.2 * k) ((t.1 : ℝ) * mv z t.2 * v) := by
  obtain ⟨L, h1, h2, h3, h4⟩ := h
  refine ⟨L.map fun s => (t.1 * s.1, t.2.add s.2), ?_, ?_, ?_, ?_⟩
  · intro x hx; obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx; exact h0.add (h1 s hs)
  · refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_left _ h2); clear h1 h2 h3 h4
    induction L with
    | nil => simp [tn]
    | cons s L ih => simp only [tn, List.map_cons, List.sum_cons, Int.natAbs_mul] at *; rw [ih]; ring
  · rw [← h3]; clear h1 h2 h3 h4
    induction L with
    | nil => simp [tk]
    | cons s L ih => simp only [tk, List.map_cons, List.sum_cons] at *; rw [ih, ix_add, pow_add]; ring
  · rw [← h4]; clear h1 h2 h3 h4
    induction L with
    | nil => simp [tv]
    | cons s L ih => simp only [tv, List.map_cons, List.sum_cons] at *; rw [ih, mv_add]; push_cast; ring

lemma Rp.mul (h : Rp g z D M k v) (h' : Rp g z D' M' k' v') : Rp g z (D.add D') (M * M') (k * k') (v * v') := by
  obtain ⟨L, h1, h2, h3, h4⟩ := h
  have gen : ∀ L : List Tm, (∀ t ∈ L, t.2.le D) → Rp g z (D.add D') (tn L * M') (tk g L * k') (tv z L * v') := by
    intro L
    induction L with
    | nil => intro _; simpa [tn, tk, tv] using (Rp.zero (g := g) (z := z) (D := D.add D'))
    | cons t L ih =>
      intro H
      have e := (Rp.mulTerm t h' (H t (by simp))).add (ih fun s hs => H s (by simp [hs]))
      simp only [tn, tk, tv, List.map_cons, List.sum_cons, add_mul] at e ⊢
      exact e
  have := gen L h1
  rw [h3, h4] at this
  exact this.mono ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩ (Nat.mul_le_mul_right _ h2)

lemma Rp.term (t : Tm) : Rp g z t.2 t.1.natAbs (t.1 * (g.B : ℤ) ^ ix g t.2) (t.1 * mv z t.2) :=
  ⟨[t], by simp [Ex.le], by simp [tn], by simp [tk], by simp [tv]⟩

lemma Rp.neg (h : Rp g z D M k v) : Rp g z D M (-k) (-v) := by
  have := (Rp.term (g := g) (z := z) (-1, Ex.zero)).mul h
  have h1 : Ex.zero.add D = D := by cases D; simp [Ex.add, Ex.zero]
  simp only [h1] at this
  simpa [ix, mv, Ex.zero] using this

/-! ## Digits -/

/-- All digits of `k` among the first `E` are below `2 ^ b`. -/
def Small (b E k : ℕ) : Prop := ∀ e < E, k / (2 ^ (b + 1)) ^ e % 2 ^ (b + 1) < 2 ^ b

lemma low_digit {H : ℕ} {f T : ℤ} {k : ℕ} (hf : |f| < H) (h : T * (2 * H) + f = k) (hd : k % (2 * H) < H) :
    f = ((k % (2 * H) : ℕ) : ℤ) ∧ T = ((k / (2 * H) : ℕ) : ℤ) := by
  have hH : (0 : ℤ) < H := lt_of_le_of_lt (abs_nonneg f) hf
  have e := Nat.div_add_mod k (2 * H)
  obtain ⟨f1, f2⟩ := abs_lt.1 hf
  have e' : (2 * (H : ℤ)) * ((k / (2 * H) : ℕ) : ℤ) + ((k % (2 * H) : ℕ) : ℤ) = k := by exact_mod_cast e
  have d1 : ((k % (2 * H) : ℕ) : ℤ) < H := by exact_mod_cast hd
  have d0 : (0 : ℤ) ≤ ((k % (2 * H) : ℕ) : ℤ) := Int.natCast_nonneg _
  generalize ((k % (2 * H) : ℕ) : ℤ) = u at *
  generalize ((k / (2 * H) : ℕ) : ℤ) = w at *
  have hz : (T - w) * (2 * H) = u - f := by linarith
  have : T - w = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · have : T - w ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ T - w := by omega
      nlinarith
  rw [this] at hz
  exact ⟨by linarith, by linarith⟩

lemma digits_eq {b : ℕ} : ∀ (E : ℕ) (f : ℕ → ℤ) (k : ℕ), (∀ e, |f e| < (2 ^ b : ℕ)) →
    ∑ e ∈ Finset.range E, f e * ((2 ^ (b + 1) : ℕ) : ℤ) ^ e = k → Small b E k → ∀ e < E, f e = (k / (2 ^ (b + 1)) ^ e % 2 ^ (b + 1) : ℕ) := by
  intro E
  induction E with
  | zero => intro f k _ _ _ e he; exact absurd he (by omega)
  | succ E ih =>
    intro f k hf hs hd
    have hB : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ]; ring
    rw [Finset.sum_range_succ'] at hs
    have h0 : ∑ e ∈ Finset.range E, f (e + 1) * ((2 ^ (b + 1) : ℕ) : ℤ) ^ (e + 1) =
        (∑ e ∈ Finset.range E, f (e + 1) * ((2 ^ (b + 1) : ℕ) : ℤ) ^ e) * (2 * (2 ^ b : ℕ)) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun e _ => by rw [pow_succ, hB]; push_cast; ring
    rw [h0, pow_zero, mul_one] at hs
    have d0 := hd 0 (by omega)
    rw [pow_zero, Nat.div_one, hB] at d0
    obtain ⟨e0, eT⟩ := low_digit (hf 0) hs d0
    have := ih (fun e => f (e + 1)) (k / (2 ^ (b + 1))) (fun e => hf _) (by rw [eT, hB]) (fun e he => by
      have := hd (e + 1) (by omega)
      rwa [pow_succ', ← Nat.div_div_eq_div_mul] at this)
    intro e he
    rcases e with _ | e
    · rw [pow_zero, Nat.div_one, hB]; exact e0
    · rw [pow_succ', ← Nat.div_div_eq_div_mul]; exact this e (by omega)

lemma sum_index (E : ℕ) {R : Type} [CommRing R] (w : ℕ → R) (L : List Tm) (h : ∀ t ∈ L, ix g t.2 < E) :
    ∑ e ∈ Finset.range E, (((L.map fun t => if ix g t.2 = e then t.1 else 0).sum : ℤ) : R) * w e =
      (L.map fun t => (t.1 : R) * w (ix g t.2)).sum := by
  induction L with
  | nil => simp
  | cons t L ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, Finset.sum_add_distrib]
    rw [ih fun s hs => h s (by simp [hs])]
    congr 1
    rw [Finset.sum_eq_single (ix g t.2)]
    · simp
    · intro e _ he; simp [Ne.symm he]
    · intro he; exact absurd (Finset.mem_range.2 (h t (by simp))) he

lemma coef_le (e : ℕ) (L : List Tm) : |(L.map fun t => if ix g t.2 = e then t.1 else 0).sum| ≤ (tn L : ℤ) := by
  induction L with
  | nil => simp [tn]
  | cons t L ih =>
    simp only [tn, List.map_cons, List.sum_cons, Nat.cast_add, Int.natCast_natAbs] at ih ⊢
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    split <;> simp

/-- Exponents of an index. -/
def un (g : Rad) (i : ℕ) : Ex :=
  ⟨i % g.a, i / g.a % g.b, i / g.a / g.b % g.c, i / g.a / g.b / g.c % g.d, i / g.a / g.b / g.c / g.d % g.e, i / g.a / g.b / g.c / g.d / g.e⟩

lemma dm {n i r : ℕ} (h : i < n) : (i + n * r) % n = i ∧ (i + n * r) / n = r :=
  ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h], by rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h, Nat.zero_add]⟩

lemma un_ix {x : Ex} (h : x.a < g.a ∧ x.b < g.b ∧ x.c < g.c ∧ x.d < g.d ∧ x.e < g.e) : un g (ix g x) = x := by
  obtain ⟨a, b, c, d, e⟩ := h
  simp only [un, ix, (dm a).1, (dm a).2, (dm b).1, (dm b).2, (dm c).1, (dm c).2, (dm d).1, (dm d).2, (dm e).1, (dm e).2]

def Rad.size (g : Rad) (f : ℕ) : ℕ := g.a * (g.b * (g.c * (g.d * (g.e * (f + 1)))))

lemma lt_mul' {i n r s : ℕ} (h : i < n) (h' : r < s) : i + n * r < n * s := by
  have : n * (r + 1) ≤ n * s := Nat.mul_le_mul_left n h'
  rw [Nat.mul_add, Nat.mul_one] at this; omega

lemma ix_lt {x : Ex} (h : x.a < g.a ∧ x.b < g.b ∧ x.c < g.c ∧ x.d < g.d ∧ x.e < g.e) {f : ℕ} (hf : x.f ≤ f) : ix g x < g.size f := by
  obtain ⟨a, b, c, d, e⟩ := h
  exact lt_mul' a (lt_mul' b (lt_mul' c (lt_mul' d (lt_mul' e (by omega)))))

theorem Rp.sign {k : ℕ} (h : Rp g z D M k v) (hD : D.a < g.a ∧ D.b < g.b ∧ D.c < g.c ∧ D.d < g.d ∧ D.e < g.e) (hM : M < 2 ^ g.bit)
    (hk : Small g.bit (g.size D.f) k) (hz : ∀ i, 0 ≤ z i) : 0 ≤ v := by
  obtain ⟨L, h1, h2, h3, h4⟩ := h
  have hb : ∀ t ∈ L, t.2.a < g.a ∧ t.2.b < g.b ∧ t.2.c < g.c ∧ t.2.d < g.d ∧ t.2.e < g.e := fun t ht => by
    obtain ⟨a, b, c, d, e, _⟩ := h1 t ht; obtain ⟨a', b', c', d', e'⟩ := hD
    exact ⟨a.trans_lt a', b.trans_lt b', c.trans_lt c', d.trans_lt d', e.trans_lt e'⟩
  set E := g.size D.f with hE
  have hlt : ∀ t ∈ L, ix g t.2 < E := fun t ht => ix_lt (hb t ht) (h1 t ht).2.2.2.2.2
  set f : ℕ → ℤ := fun e => (L.map fun t => if ix g t.2 = e then t.1 else 0).sum with hf
  have hfb : ∀ e, |f e| < (2 ^ g.bit : ℕ) := fun e => lt_of_le_of_lt (coef_le e L) (by exact_mod_cast lt_of_le_of_lt h2 hM)
  have hs : ∑ e ∈ Finset.range E, f e * ((2 ^ (g.bit + 1) : ℕ) : ℤ) ^ e = k := by
    have := sum_index E (R := ℤ) (fun e => (g.B : ℤ) ^ e) L hlt
    simp only [Int.cast_id] at this
    rw [← h3, tk, ← this]; rfl
  have hd := digits_eq E f k hfb hs hk
  have hv : v = ∑ e ∈ Finset.range E, ((f e : ℤ) : ℝ) * mv z (un g e) := by
    rw [← h4, hf, sum_index E (fun e => mv z (un g e)) L hlt, tv]
    congr 1
    exact List.map_congr_left fun t ht => by rw [un_ix (hb t ht)]
  rw [hv]
  refine Finset.sum_nonneg fun e he => mul_nonneg ?_ ?_
  · rw [hd e (Finset.mem_range.1 he)]; positivity
  · unfold mv; have := hz 0; have := hz 1; have := hz 2; have := hz 3; have := hz 4; have := hz 5; positivity

/-! ## The digit test with one `land` -/

/-- `Σ_{e<E} 2^b · B^e`, by its defining equation. -/
def IsMask (b E w : ℕ) : Prop := w * (2 ^ (b + 1) - 1) = 2 ^ b * ((2 ^ (b + 1)) ^ E - 1)

lemma mask_step {b E w : ℕ} (h : IsMask b (E + 1) w) : ∃ y, w = 2 ^ (b + 1) * y + 2 ^ b ∧ IsMask b E y := by
  unfold IsMask at *
  have p1 : 0 < 2 ^ b := by positivity
  obtain ⟨c, hc⟩ : ∃ c, 2 ^ (b + 1) = c + 2 := ⟨2 ^ (b + 1) - 2, by rw [pow_succ]; omega⟩
  obtain ⟨y, hy⟩ : ∃ y, (2 ^ (b + 1)) ^ E = y + 1 := Nat.exists_eq_succ_of_ne_zero (by positivity)
  have hg : (2 ^ (b + 1) - 1) ∣ ((2 ^ (b + 1)) ^ E - 1) := by simpa using Nat.sub_dvd_pow_sub_pow (2 ^ (b + 1)) 1 E
  obtain ⟨q, hq⟩ := hg
  have h1 : (2 ^ (b + 1)) ^ (E + 1) - 1 = (c + 2) * y + (c + 1) := by rw [pow_succ, hy, hc]; ring_nf; omega
  rw [h1] at h
  rw [hy] at hq ⊢
  rw [hc] at h hq ⊢
  simp only [Nat.add_sub_cancel, show c + 2 - 1 = c + 1 by omega] at h hq ⊢
  refine ⟨2 ^ b * q, ?_, by rw [hq]; ring⟩
  have : w * (c + 1) = ((c + 2) * (2 ^ b * q) + 2 ^ b) * (c + 1) := by rw [h, hq]; ring
  exact Nat.eq_of_mul_eq_mul_right (by omega) this

lemma small_of_land {b : ℕ} : ∀ {E w k : ℕ}, IsMask b E w → k &&& w = 0 → Small b E k := by
  intro E
  induction E with
  | zero => intro w k _ _ e he; omega
  | succ E ih =>
    intro w k hw h
    obtain ⟨y, rfl, hy⟩ := mask_step hw
    have hB : 0 < 2 ^ (b + 1) := by positivity
    have hlt : 2 ^ b < 2 ^ (b + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have e1 : (2 ^ (b + 1) * y + 2 ^ b) / 2 ^ (b + 1) = y := by
      rw [Nat.mul_add_div hB, Nat.div_eq_of_lt hlt, Nat.add_zero]
    have h1 : k / 2 ^ (b + 1) &&& y = 0 := by
      have := congrArg (· / 2 ^ (b + 1)) h
      simp only [Nat.zero_div] at this
      rwa [Nat.and_div_two_pow, e1] at this
    have h2 : k % 2 ^ (b + 1) < 2 ^ b := by
      have t : (k &&& (2 ^ (b + 1) * y + 2 ^ b)).testBit b = false := by rw [h]; simp
      have t2 : (2 ^ (b + 1) * y + 2 ^ b).testBit b = true := by
        rw [Nat.testBit_two_pow_mul_add _ hlt, if_pos (by omega)]; exact Nat.testBit_two_pow_self
      rw [Nat.testBit_and, t2, Bool.and_true] at t
      refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
      rcases Nat.eq_or_lt_of_le hi with rfl | hi
      · rw [Nat.testBit_mod_two_pow, t]; simp
      · rw [Nat.testBit_mod_two_pow]; simp; omega
    intro e he
    rcases e with _ | e
    · simpa using h2
    · rw [pow_succ', ← Nat.div_div_eq_div_mul]; exact ih hy h1 e (by omega)

end CSTR3.Mid

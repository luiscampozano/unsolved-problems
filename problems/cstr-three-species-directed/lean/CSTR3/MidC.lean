import CSTR3.MidT

/-!
# From two stable states to the midpoint criterion
-/

namespace CSTR3.Mid

open KB
open Finset

/-! ## Reactants with at most two molecules: exact expansions around `(1,1,1)` -/

lemma mono_exp {c : Cx} (hc : size c ≤ 2) (w : ℕ → ℝ) (σ : ℝ) (hσ : σ ^ 2 = 1) :
    mono (fun i : Fin 3 => 1 + σ * w i.val) c = 1 + σ * ∑ l ∈ range 3, (cn c l : ℝ) * w l +
      1 / 2 * ∑ j ∈ range 3, (∑ l ∈ range 3, (((cn c j : ℤ) * ((cn c l : ℤ) - if j = l then 1 else 0) : ℤ) : ℝ) * w l) * w j := by
  have key : mono (fun i : Fin 3 => 1 + σ * w i.val) c = 1 + σ * ∑ l ∈ range 3, (cn c l : ℝ) * w l +
      σ ^ 2 * (1 / 2 * ∑ j ∈ range 3, (∑ l ∈ range 3, (((cn c j : ℤ) * ((cn c l : ℤ) - if j = l then 1 else 0) : ℤ) : ℝ) * w l) * w j) := by
    have := mem_cxs hc
    simp only [cxs, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [mono, Fin.prod_univ_three, co, cn, sum_range_succ] <;> ring
  rw [key, hσ, one_mul]

lemma dmono_exp {c : Cx} (hc : size c ≤ 2) (w : ℕ → ℝ) (σ : ℝ) (j : Fin 3) :
    dmono (fun i : Fin 3 => 1 + σ * w i.val) c j = cn c j.val + σ * ∑ l ∈ range 3, (((cn c j.val : ℤ) * ((cn c l : ℤ) - if j.val = l then 1 else 0) : ℤ) : ℝ) * w l := by
  have := mem_cxs hc
  simp only [cxs, List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases j <;>
    simp [dmono, cn, sum_range_succ] <;> ring

/-! ## Two states `1 ± w` -/

/-- What is known of two states, with the outflows `D` and the inflows `u`. -/
structure Sts (rl : List ℕ) (k w u D : ℕ → ℝ) : Prop where
  k0 : ∀ r < 4, 0 < k r
  D0 : ∀ i < 3, 0 < D i
  u0 : ∀ i < 3, 0 < u i
  A : ∀ i < 3, Ar rl k w i = D i * w i
  U : ∀ i < 3, 2 * u i = 2 * D i - 2 * Fr rl k i - Qr rl k w i
  p : d3 (fun i j => Jr rl k i j + Nr rl k w i j - if i = j then D i else 0) < 0
  n : d3 (fun i j => Jr rl k i j - Nr rl k w i j - if i = j then D i else 0) < 0

lemma Nr_neg (rl : List ℕ) (k w : ℕ → ℝ) (i j : ℕ) : Nr rl k (fun i => -w i) i j = -Nr rl k w i j := by
  have := Nr_sc rl k w 1 (-1) i j
  simpa using this
lemma Sts.swap {rl : List ℕ} {k w u D : ℕ → ℝ} (h : Sts rl k w u D) : Sts rl k (fun i => -w i) u D := by
  have a := fun i => Ar_sc rl k w 1 (-1) i
  have q := fun i => Qr_sc rl k w 1 (-1) i
  simp only [one_mul, neg_mul] at a q
  refine ⟨h.k0, h.D0, h.u0, fun i hi => by rw [a, h.A i hi]; ring, fun i hi => by rw [q, h.U i hi]; ring, ?_, ?_⟩
  · simp only [Nr_neg, ← sub_eq_add_neg]; exact h.n
  · simp only [Nr_neg, sub_neg_eq_add]; exact h.p

lemma d3_two (M : ℕ → ℕ → ℕ → ℝ) (σ : ℝ) (hσ : σ ^ 2 = 1) : d3 (fun i j => M 0 i j + σ * M 1 i j) =
    D3 M 0 0 0 + σ * (D3 M 1 0 0 + D3 M 0 1 0 + D3 M 0 0 1 + D3 M 1 1 1) + (D3 M 0 1 1 + D3 M 1 0 1 + D3 M 1 1 0) := by
  have key : d3 (fun i j => M 0 i j + σ * M 1 i j) = D3 M 0 0 0 + σ * (D3 M 1 0 0 + D3 M 0 1 0 + D3 M 0 0 1 + σ ^ 2 * D3 M 1 1 1) +
      σ ^ 2 * (D3 M 0 1 1 + D3 M 1 0 1 + D3 M 1 1 0) := by simp only [d3, D3]; ring
  rw [key, hσ, one_mul, one_mul]

theorem adm_of_sts {rl : List ℕ} {k w u D : ℕ → ℝ} (h : Sts rl k w u D) {sg : ℕ → ℤ} (hs : ∀ i, (sg i : ℝ) ^ 2 = 1) (hp : ∀ i < 3, 0 < sg i * w i)
    (h1 : ∀ i < 3, sg i * w i < 1) : Adm rl sg k fun i => sg i * w i := by
  have ew : (fun i => (sg i : ℝ) * (sg i * w i)) = w := by funext i; have := hs i; linear_combination w i * this
  have w0 := hp 0 (by omega); have w1 := hp 1 (by omega); have w2 := hp 2 (by omega)
  -- the determinant of the constant part is zero
  have z0 : D3 (PP rl k w) 0 0 0 = 0 := by
    have hh : D3 (PP rl k w) 0 0 0 * w 0 = 0 := by
      have a0 : Ar rl k w 0 = Jr rl k 0 0 * w 0 + Jr rl k 0 1 * w 1 + Jr rl k 0 2 * w 2 := by simp [Ar, sum_range_succ]
      have a1 : Ar rl k w 1 = Jr rl k 1 0 * w 0 + Jr rl k 1 1 * w 1 + Jr rl k 1 2 * w 2 := by simp [Ar, sum_range_succ]
      have a2 : Ar rl k w 2 = Jr rl k 2 0 * w 0 + Jr rl k 2 1 * w 1 + Jr rl k 2 2 * w 2 := by simp [Ar, sum_range_succ]
      simp only [D3, PP, if_true, zero_ne_one, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat, if_false, a0, a1, a2]
      ring
    rcases mul_eq_zero.1 hh with h | h
    · exact h
    · rw [h] at w0; simp at w0
  have dd : ∀ σ : ℝ, σ ^ 2 = 1 → w 0 * w 1 * w 2 * d3 (fun i j => Jr rl k i j + σ * Nr rl k w i j - if i = j then D i else 0) =
      σ * (cr rl k w + gr rl k w) + Sr rl k w := by
    intro σ hσ
    have e := d3_two (PP rl k w) σ hσ
    rw [z0] at e
    have e2 : d3 (fun i j => PP rl k w 0 i j + σ * PP rl k w 1 i j) = w 0 * w 1 * w 2 * d3 (fun i j => Jr rl k i j + σ * Nr rl k w i j - if i = j then D i else 0) := by
      have a0 := h.A 0 (by omega); have a1 := h.A 1 (by omega); have a2 := h.A 2 (by omega)
      simp only [d3, PP, if_true, zero_ne_one, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat, if_false, a0, a1, a2]
      ring
    rw [← e2, e]; simp only [cr, gr, Sr]; ring
  have pw : 0 < (sg 0 * sg 1 * sg 2 : ℝ) * (w 0 * w 1 * w 2) := by
    have := mul_pos (mul_pos w0 w1) w2
    calc (0 : ℝ) < _ := this
      _ = _ := by ring
  have hP : (sg 0 * sg 1 * sg 2 : ℝ) * (Sr rl k w + (cr rl k w + gr rl k w)) < 0 := by
    have e := dd 1 (by norm_num)
    simp only [one_mul] at e
    have := mul_neg_of_pos_of_neg pw h.p
    rw [mul_assoc, e] at this; linarith
  have hN : (sg 0 * sg 1 * sg 2 : ℝ) * (Sr rl k w - (cr rl k w + gr rl k w)) < 0 := by
    have e := dd (-1) (by norm_num)
    simp only [neg_mul, one_mul, ← sub_eq_add_neg] at e
    have := mul_neg_of_pos_of_neg pw h.n
    rw [mul_assoc, e] at this; linarith
  refine ⟨h.k0, hp, h1, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [ew]
  · intro i hi
    have := hp i hi; have := h.D0 i hi
    rw [h.A i hi]
    calc (0 : ℝ) < D i * (sg i * w i) := by positivity
      _ = _ := by ring
  · intro i hi
    have := hp i hi; have := h.u0 i hi
    rw [h.A i hi]
    have e := h.U i hi
    have ei := congrFun ew i
    rw [ei]
    calc (0 : ℝ) < 2 * u i * (sg i * w i) := by positivity
      _ = _ := by rw [e]; ring
  · linarith
  · intro m hm
    have := hp m hm; have := h1 m hm
    nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 + sg m * w m) (neg_pos.2 hP), mul_pos (by linarith : (0 : ℝ) < 1 - sg m * w m) (neg_pos.2 hN)]
  · intro m hm
    have := hp m hm; have := h1 m hm
    nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - sg m * w m) (neg_pos.2 hP), mul_pos (by linarith : (0 : ℝ) < 1 + sg m * w m) (neg_pos.2 hN)]

/-! ## The network -/

lemma jac_mid {L : List ℕ} (h1 : L.Nodup) (h2 : ∀ i ∈ L, i < 84) (h4 : L.length = 4) (κ : Rx → ℝ) (δ : Fin 3 → ℝ) (w : ℕ → ℝ) (σ : ℝ) (i j : Fin 3) :
    jac (netL L) κ δ (fun i => 1 + σ * w i.val) i j =
      Jr L (fun a => κ (rs L a)) i.val j.val + σ * Nr L (fun a => κ (rs L a)) w i.val j.val - if i = j then δ i else 0 := by
  have H := netL_isRx h2
  rw [jac, netL, sum_congr rfl fun r hr => by rw [dmono_exp (H r hr).1], sum_list h1 h2, h4]
  simp only [Jr, Nr, mul_sum, ← sum_add_distrib]
  rw [add_comm, sub_eq_add_neg]
  congr 1
  · refine sum_congr rfl fun a _ => ?_
    rw [← dz_fin]; push_cast; rw [add_mul, mul_add, sum_mul, mul_sum]
    congr 1
    · ring
    · exact sum_congr rfl fun l _ => by ring
  · split <;> simp

lemma field_mid {L : List ℕ} (h1 : L.Nodup) (h2 : ∀ i ∈ L, i < 84) (h4 : L.length = 4) (κ : Rx → ℝ) (u δ : Fin 3 → ℝ) (w : ℕ → ℝ) (σ : ℝ) (hσ : σ ^ 2 = 1) (i : Fin 3) :
    field (netL L) κ u δ (fun i => 1 + σ * w i.val) i = u i - δ i * (1 + σ * w i.val) + (Fr L (fun a => κ (rs L a)) i.val +
      σ * Ar L (fun a => κ (rs L a)) w i.val + 1 / 2 * Qr L (fun a => κ (rs L a)) w i.val) := by
  have H := netL_isRx h2
  rw [field, netL, sum_congr rfl fun r hr => by rw [mono_exp (H r hr).1 w σ hσ], sum_list h1 h2, h4]
  congr 1
  simp only [Fr, Ar, Jr, Qr, Nr, sum_range_succ, sum_range_zero, ← dz_fin]
  push_cast; ring

def sgO (o i : ℕ) : ℤ := match o, i with
  | 1, _ + 2 => -1
  | 2, 1 => -1
  | 3, 0 => -1
  | _, _ => 1

lemma sgO_sq (o i : ℕ) : ((sgO o i : ℤ) : ℝ) ^ 2 = 1 := by unfold sgO; split <;> norm_num

/-- Some choice of signs fits `w` or `-w`. -/
lemma signs {w : ℕ → ℝ} (h : ∀ i < 3, w i ≠ 0) : ∃ o < 4, (∀ i < 3, 0 < (sgO o i : ℝ) * w i) ∨ ∀ i < 3, 0 < (sgO o i : ℝ) * -w i := by
  have a := lt_or_gt_of_ne (h 0 (by omega)); have b := lt_or_gt_of_ne (h 1 (by omega)); have c := lt_or_gt_of_ne (h 2 (by omega))
  have fin : ∀ {q : ℕ → Prop}, q 0 → q 1 → q 2 → ∀ i < 3, q i := fun a b c i hi => by interval_cases i <;> assumption
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c
  · exact ⟨0, by omega, Or.inr (fin (by simp [sgO, a]) (by simp [sgO, b]) (by simp [sgO, c]))⟩
  · exact ⟨1, by omega, Or.inr (fin (by simp [sgO, a]) (by simp [sgO, b]) (by simp [sgO, c]))⟩
  · exact ⟨2, by omega, Or.inr (fin (by simp [sgO, a]) (by simp [sgO, b]) (by simp [sgO, c]))⟩
  · exact ⟨3, by omega, Or.inl (fin (by simp [sgO, a]) (by simp [sgO, b]) (by simp [sgO, c]))⟩
  · exact ⟨3, by omega, Or.inr (fin (by simp [sgO, a]) (by simp [sgO, b]) (by simp [sgO, c]))⟩
  · exact ⟨2, by omega, Or.inl (fin (by simp [sgO, a]) (by simp [sgO, b]) (by simp [sgO, c]))⟩
  · exact ⟨1, by omega, Or.inl (fin (by simp [sgO, a]) (by simp [sgO, b]) (by simp [sgO, c]))⟩
  · exact ⟨0, by omega, Or.inl (fin (by simp [sgO, a]) (by simp [sgO, b]) (by simp [sgO, c]))⟩

/-- Cell and largest species for each order of the three values. -/
def rootV (p : ℕ) : Vt := match p with
  | 0 => ((1,1,1), (0,1,1), (0,0,1))
  | 1 => ((1,1,1), (0,1,1), (0,1,0))
  | 2 => ((1,1,1), (1,0,1), (0,0,1))
  | 3 => ((1,1,1), (1,0,1), (1,0,0))
  | 4 => ((1,1,1), (1,1,0), (0,1,0))
  | _ => ((1,1,1), (1,1,0), (1,0,0))
def rootM (p : ℕ) : ℕ := match p with | 0 => 2 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 1 | _ => 0

def cellOK (L : List ℕ) (o p : ℕ) (T : Tr) : Bool := chk L (sgO o) (rootM p) T (rootV p) 0 1 1 (fun _ => 0) true

/-- `W` as a function of a triple, constant from the third on. -/
def ext (a b c : ℝ) (i : ℕ) : ℝ := match i with | 0 => a | 1 => b | _ => c

lemma order {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h1 : a ≠ b) (h2 : b ≠ c) (h3 : a ≠ c) :
    ∃ p < 6, ∃ t0 t1 t2, 0 < t0 ∧ 0 < t1 ∧ 0 < t2 ∧ ext a b c = cell (rootV p) t0 t1 t2 := by
  have fin : ∀ {V : Vt} {t0 t1 t2 : ℝ}, a = cell V t0 t1 t2 0 → b = cell V t0 t1 t2 1 → c = cell V t0 t1 t2 2 → ext a b c = cell V t0 t1 t2 := by
    intro V t0 t1 t2 h0 h1 h2; funext i; rcases i with _ | _ | i
    · exact h0
    · exact h1
    · exact h2
  rcases lt_or_gt_of_ne h1 with x | x <;> rcases lt_or_gt_of_ne h2 with y | y <;> rcases lt_or_gt_of_ne h3 with z | z
  · exact ⟨0, by omega, a, b - a, c - b, ha, by linarith, by linarith, fin (by simp [cell, rootV, vr, cn]) (by simp [cell, rootV, vr, cn]) (by simp [cell, rootV, vr, cn])⟩
  · linarith
  · exact ⟨1, by omega, a, c - a, b - c, ha, by linarith, by linarith, fin (by simp [cell, rootV, vr, cn]) (by simp [cell, rootV, vr, cn]) (by simp [cell, rootV, vr, cn])⟩
  · exact ⟨4, by omega, c, a - c, b - a, hc, by linarith, by linarith, fin (by simp [cell, rootV, vr, cn]) (by simp [cell, rootV, vr, cn]) (by simp [cell, rootV, vr, cn])⟩
  · exact ⟨2, by omega, b, a - b, c - a, hb, by linarith, by linarith, fin (by simp [cell, rootV, vr, cn]) (by simp [cell, rootV, vr, cn]) (by simp [cell, rootV, vr, cn])⟩
  · exact ⟨3, by omega, b, c - b, a - c, hb, by linarith, by linarith, fin (by simp [cell, rootV, vr, cn]) (by simp [cell, rootV, vr, cn]) (by simp [cell, rootV, vr, cn])⟩
  · linarith
  · exact ⟨5, by omega, c, b - c, a - b, hc, by linarith, by linarith, fin (by simp [cell, rootV, vr, cn]) (by simp [cell, rootV, vr, cn]) (by simp [cell, rootV, vr, cn])⟩

/-- The three values can be taken different. -/
lemma Adm.distinct {rl : List ℕ} {sg : ℕ → ℤ} {k : ℕ → ℝ} {a b c : ℝ} (h : Adm rl sg k (ext a b c)) :
    ∃ a b c, Adm rl sg k (ext a b c) ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  have h1 := h.near (ext 1 2 4)
  have e : ∀ ε : ℝ, (fun i => ext a b c i + ε * ext 1 2 4 i) = ext (a + ε) (b + 2 * ε) (c + 4 * ε) := fun ε => by
    funext i; rcases i with _ | _ | i <;> simp only [ext] <;> ring
  simp only [e] at h1
  have ne : ∀ (x y m n : ℝ), m ≠ n → ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), x + m * ε ≠ y + n * ε := by
    intro x y m n hmn
    by_cases hxy : x = y
    · filter_upwards [self_mem_nhdsWithin] with ε hε h
      have hε : 0 < ε := hε
      subst hxy
      exact hmn (mul_right_cancel₀ hε.ne' (by linarith))
    · have c1 : Continuous fun ε : ℝ => x + m * ε - (y + n * ε) := by fun_prop
      have := (c1.tendsto 0).eventually_ne (b₂ := 0) (by simpa [sub_eq_zero] using hxy)
      exact (this.filter_mono nhdsWithin_le_nhds).mono fun ε h h' => h (by linarith)
  obtain ⟨ε, ⟨⟨g1, g2⟩, g3⟩, g4⟩ := (((h1.and (ne a b 1 2 (by norm_num))).and (ne b c 2 4 (by norm_num))).and (ne a c 1 4 (by norm_num))).exists
  exact ⟨_, _, _, g1, by simpa using g2, g3, by simpa using g4⟩

/-- **The midpoint criterion.** -/
theorem not_bistable_mid {L : List ℕ} (hL : (ltL L && autChk L && decide L.Nodup && Nat.beq L.length 4) = true)
    (hc : ∀ o < 4, ∀ p < 6, ∃ T, cellOK L o p T = true) : ¬ Bistable (netL L) := by
  rintro ⟨k, u, d, x, y, hk, hu, hd, hx, hy, hxy, hfx, hfy, sx, sy⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at hL
  obtain ⟨⟨⟨lt, ac⟩, nd⟩, l4⟩ := hL
  have lt := ltL_spec lt
  have h := badS_of_states hk hu hd hx hfx hfy sx.det_neg sy.det_neg
  obtain ⟨l, hl, hB, h1 | ⟨e, ha, le, h2⟩⟩ := uncoincide (netL_isRx lt) (fun i => div_pos (hy i) (hx i))
    (fun h => hxy (funext fun i => ((div_eq_one_iff_eq (hx i).ne').1 (congrFun h i)).symm)) h
  swap
  · obtain ⟨j, hj⟩ := exists_ne e
    exact aut_of_chk lt ac ha le (fun h => h2 j hj (congrFun h j)) hB
  clear hxy hfx hfy sx sy hx hy hk hu hd h
  obtain ⟨K, u, d, hK, hu, hd, f1, f2, j1, j2⟩ := hB
  -- units of the midpoint
  set μ : Fin 3 → ℝ := fun i => (1 + l i) / 2 with hμ
  have μ0 : ∀ i, 0 < μ i := fun i => by have := hl i; simp only [hμ]; positivity
  set w : ℕ → ℝ := ext ((l 0 - 1) / (l 0 + 1)) ((l 1 - 1) / (l 1 + 1)) ((l 2 - 1) / (l 2 + 1)) with hw
  have wv : ∀ i : Fin 3, w i.val = (l i - 1) / (l i + 1) := fun i => by fin_cases i <;> rfl
  have eP : (fun i => (1 + 1 * w i.val) * μ i) = l := by
    funext i; rw [wv]; have := hl i; have : l i + 1 ≠ 0 := by positivity
    simp only [hμ]; field_simp; ring
  have eN : (fun i => (1 + (-1) * w i.val) * μ i) = fun _ => 1 := by
    funext i; rw [wv]; have := hl i; have : l i + 1 ≠ 0 := by positivity
    simp only [hμ]; field_simp; ring
  set κ : Rx → ℝ := fun r => K r * mono μ r.1 with hκ
  have κ0 : ∀ r ∈ netL L, 0 < κ r := fun r hr => mul_pos (hK r hr) (mono_pos μ0 _)
  have sf : ∀ z : Fin 3 → ℝ, ∀ i, field (netL L) κ u (fun i => d i * μ i) z i = field (netL L) K u d (fun i => z i * μ i) i := fun z i => by
    simp only [field, mono_mul]; congr 1
    · ring
    · exact sum_congr rfl fun r _ => by ring
  have sj : ∀ z : Fin 3 → ℝ, (jac (netL L) K d fun i => z i * μ i).det < 0 → (jac (netL L) κ (fun i => d i * μ i) z).det < 0 := fun z hz => by
    have e : (jac (netL L) κ (fun i => d i * μ i) z).det = (jac (netL L) K d fun i => z i * μ i).det * (μ 0 * μ 1 * μ 2) := by
      simp only [Matrix.det_fin_three, jac_scale, hκ]; ring
    rw [e]; have := μ0 0; have := μ0 1; have := μ0 2; exact mul_neg_of_neg_of_pos hz (by positivity)
  have g1 := fun i => sf (fun i => 1 + 1 * w i.val) i
  have g2 := fun i => sf (fun i => 1 + (-1) * w i.val) i
  have q1 := sj (fun i => 1 + 1 * w i.val) (by rw [eP]; exact j2)
  have q2 := sj (fun i => 1 + (-1) * w i.val) (by rw [eN]; exact j1)
  simp only [eP, eN, f1, f2] at g1 g2
  set kk : ℕ → ℝ := fun a => if a < 4 then κ (rs L a) else 0 with hkk
  have cJ : ∀ i j, Jr L (fun a => κ (rs L a)) i j = Jr L kk i j := fun i j => sum_congr rfl fun a ha => by simp only [hkk, if_pos (mem_range.1 ha)]
  have cN : ∀ i j, Nr L (fun a => κ (rs L a)) w i j = Nr L kk w i j := fun i j => sum_congr rfl fun a ha => by simp only [hkk, if_pos (mem_range.1 ha)]
  have cF : ∀ i, Fr L (fun a => κ (rs L a)) i = Fr L kk i := fun i => sum_congr rfl fun a ha => by simp only [hkk, if_pos (mem_range.1 ha)]
  have cA : ∀ i, Ar L (fun a => κ (rs L a)) w i = Ar L kk w i := fun i => by simp only [Ar, cJ]
  have cQ : ∀ i, Qr L (fun a => κ (rs L a)) w i = Qr L kk w i := fun i => by simp only [Qr, cN]
  have r1 := fun i => (field_mid nd lt l4 κ u (fun i => d i * μ i) w 1 (by norm_num) i).symm.trans (g1 i)
  have r2 := fun i => (field_mid nd lt l4 κ u (fun i => d i * μ i) w (-1) (by norm_num) i).symm.trans (g2 i)
  simp only [cF, cA, cQ] at r1 r2
  let U : ℕ → ℝ := ext (u 0) (u 1) (u 2)
  let D : ℕ → ℝ := ext (d 0 * μ 0) (d 1 * μ 1) (d 2 * μ 2)
  have fin : ∀ {q : ℕ → Prop}, (∀ i : Fin 3, q i.val) → ∀ i < 3, q i := fun h i hi => h ⟨i, hi⟩
  have hU : ∀ i : Fin 3, U i.val = u i := fun i => by fin_cases i <;> rfl
  have hD : ∀ i : Fin 3, D i.val = d i * μ i := fun i => by fin_cases i <;> rfl
  have dt : ∀ σ : ℝ, (jac (netL L) κ (fun i => d i * μ i) fun i => 1 + σ * w i.val).det = d3 (fun i j => Jr L kk i j + σ * Nr L kk w i j - if i = j then D i else 0) := by
    intro σ
    have := d3_det (M := fun i j => Jr L kk i j + σ * Nr L kk w i j - if i = j then D i else 0) (J := jac (netL L) κ (fun i => d i * μ i) fun i => 1 + σ * w i.val) (v := fun _ => 1)
      (fun i j => by rw [jac_mid nd lt l4, cJ, cN, one_mul, hD]; simp only [Fin.val_inj])
    rw [this]; ring
  have ST : Sts L kk w U D := by
    refine ⟨fun r hr => ?_, fin fun i => by rw [hD]; exact mul_pos (hd i) (μ0 i), fin fun i => by rw [hU]; exact hu i, fin fun i => ?_, fin fun i => ?_, ?_, ?_⟩
    · simp only [hkk, if_pos hr]
      refine κ0 _ (mem_netL.2 ⟨L.getD r 0, ?_, rfl⟩)
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    · rw [hD]; linarith [r1 i, r2 i]
    · rw [hD, hU]; linarith [r1 i, r2 i]
    · have := dt 1; simp only [one_mul] at this q1; rw [← this]; exact q1
    · have := dt (-1); simp only [neg_mul, one_mul, ← sub_eq_add_neg] at this q2; rw [← this]; exact q2
  have wn : ∀ i < 3, w i ≠ 0 := fin fun i => by
    rw [wv]; have := hl i; exact div_ne_zero (sub_ne_zero.2 (h1 i)) (by positivity)
  have wa : ∀ i < 3, |w i| < 1 := fin fun i => by
    rw [wv, abs_div]; have := hl i; rw [abs_of_pos (by positivity : 0 < l i + 1), div_lt_one (by positivity), abs_lt]; constructor <;> linarith
  -- a signed version, common to the two orders of the states
  have fin' : ∀ w' : ℕ → ℝ, (∃ a b c, w' = ext a b c) → Sts L kk w' U D → (∀ i < 3, |w' i| < 1) → ∀ o < 4, (∀ i < 3, 0 < (sgO o i : ℝ) * w' i) → False := by
    rintro w' ⟨a, b, c, rfl⟩ hs ha o ho hp
    have A := adm_of_sts hs (sgO_sq o) hp fun i hi => by
      have h := ha i hi; rw [← abs_of_pos (hp i hi), abs_mul]
      have : |((sgO o i : ℤ) : ℝ)| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1 (by rw [sq_abs]; exact sgO_sq o i)
      rw [this, one_mul]; exact h
    have ex : (fun i => (sgO o i : ℝ) * ext a b c i) = ext (sgO o 0 * a) (sgO o 1 * b) (sgO o 2 * c) := by
      funext i; rcases i with _ | _ | _ | i
      · rfl
      · rfl
      · rfl
      · show ((sgO o (i + 3) : ℤ) : ℝ) * c = (sgO o 2 : ℤ) * c
        interval_cases o <;> rfl
    rw [ex] at A
    obtain ⟨a, b, c, A, n1, n2, n3⟩ := A.distinct
    obtain ⟨p, hp, t0, t1, t2, p0, p1, p2, hW⟩ := order (A.W0 0 (by omega)) (A.W0 1 (by omega)) (A.W0 2 (by omega)) n1 n2 n3
    obtain ⟨T, hT⟩ := hc o ho p hp
    have hm : rootM p < 3 := by interval_cases p <;> decide
    have b0 := A.W0 _ hm; have b1 := A.W1 _ hm
    refine chk_sound hm (fun r hr => by simp only [hkk]; rw [if_neg (by omega)]) T _ 0 1 1 _ true hT (fun _ _ => rfl) _ A ⟨⟨t0, t1, t2, p0, p1, p2, hW⟩, ?_, ?_⟩ fun i _ => by simp
    · push_cast; positivity
    · push_cast; nlinarith
  obtain ⟨o, ho, hs | hs⟩ := signs wn
  · exact fin' w ⟨_, _, _, rfl⟩ ST wa o ho hs
  · exact fin' (fun i => -w i) ⟨-((l 0 - 1) / (l 0 + 1)), -((l 1 - 1) / (l 1 + 1)), -((l 2 - 1) / (l 2 + 1)), by rw [hw]; funext i; rcases i with _ | _ | i <;> rfl⟩ ST.swap (fun i hi => by rw [abs_neg]; exact wa i hi) o ho hs

end CSTR3.Mid

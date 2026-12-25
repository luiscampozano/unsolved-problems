import CSTR3.Leaf

/-! # Correctness of the checker of one case -/

namespace CSTR3.KB

open Finset

variable {nn n gl : ℕ} {p q r : ℝ} {rs : ℕ → Rx} {s : ℕ → ℤ} {σ : ℤ} {hT jT gT lT : ℕ → P3} {gv lv w : ℕ → ℝ} {L : LeafD}

lemma dm1 {x R p : ℕ} (h : p < R) : (x * R + p) / R = x ∧ (x * R + p) % R = p := by
  have h0 : 0 < R := by omega
  constructor
  · rw [Nat.mul_comm, Nat.mul_add_div h0, Nat.div_eq_of_lt h, Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
lemma lt1 {x R p X : ℕ} (hx : x < X) (h : p < R) : x * R + p < X * R := by
  have : (x + 1) * R ≤ X * R := Nat.mul_le_mul_right _ hx
  rw [Nat.add_mul, Nat.one_mul] at this; omega

lemma Rep.congr {x : P3} {v v' : ℝ} (h : Rep nn nn p q r x v) (e : v = v') : Rep nn nn p q r x v' := e ▸ h

/-- Combination of rows. -/
lemma comb_rows (I : List (ℕ × ℕ)) (al : ℕ → ℝ) (H : ℕ → ℕ → ℝ) :
    ∑ a ∈ range n, (I.map fun x => al x.2 * H x.1 a).sum * w a = (I.map fun x => al x.2 * ∑ a ∈ range n, H x.1 a * w a).sum := by
  induction I with
  | nil => simp
  | cons x I ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib, ih]
    rw [mul_sum]; congr 1; exact sum_congr rfl fun a _ => by ring

lemma sum_pos_any {I : List (ℕ × ℕ)} {al : ℕ → ℝ} {c : ℕ → ℝ} (h0 : ∀ x, 0 ≤ al x) (hc : ∀ x ∈ I, 0 < c x.1) (h : ∃ x ∈ I, 0 < al x.2) :
    0 < (I.map fun x => al x.2 * c x.1).sum := by
  induction I with
  | nil => obtain ⟨x, hx, _⟩ := h; simp at hx
  | cons y I ih =>
    have nn : 0 ≤ (I.map fun x => al x.2 * c x.1).sum := List.sum_nonneg fun z hz => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz; exact mul_nonneg (h0 _) (hc x (by simp [hx])).le
    have cy := hc y (by simp)
    simp only [List.map_cons, List.sum_cons]
    obtain ⟨x, hx, h1⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact add_pos_of_pos_of_nonneg (mul_pos h1 cy) nn
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (h0 _) cy.le) (ih (fun z hz => hc z (by simp [hz])) ⟨x, hx, h1⟩)

theorem chkL_sound (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (h : chkL nn n gl σ hT jT gT lT L = true)
    (HT : ∀ t < n + 6, ∀ a < n, Rep nn nn p q r (hT (t * n + a)) (hR p q r rs s n t a))
    (HJ : ∀ x < 2, ∀ i < 3, ∀ j < 3, ∀ a < n, Rep nn nn p q r (jT (((x * 3 + i) * 3 + j) * n + a)) (jR p q r rs x i j a))
    (GT : ∀ i, Rep nn nn p q r (gT i) (gv i)) (LT : ∀ i, Rep nn nn p q r (lT i) (lv i))
    (g0 : ∀ i, 0 ≤ gv i) (g1 : ∀ i < gl, 0 < gv i) (l0 : ∀ i, 0 ≤ lv i)
    (hc : ∀ t < n + 6, 0 < ∑ a ∈ range n, hR p q r rs s n t a * w a) :
    0 ≤ (σ : ℝ) * (d3 (fun i j => ∑ a ∈ range n, w a * jR p q r rs 0 i j a) + d3 fun i j => ∑ a ∈ range n, w a * jR p q r rs 1 i j a) := by
  simp only [chkL, wT_eq, P3.f_eq, mulf_eq, addf_eq, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨hI, hJ⟩, hij⟩, hlen⟩, hstr⟩, hrel, hmain⟩ := h
  set H := hR p q r rs s n with hH
  set c : ℕ → ℝ := fun t => ∑ a ∈ range n, H t a * w a with hcd
  set al := fv gv lv with hal
  have al0 : ∀ x, 0 ≤ al x := fv_nonneg g0 l0
  have Ral : ∀ x, Rep nn nn p q r (fP gT lT x) (al x) := rep_fP GT LT
  have rowR : ∀ I : List (ℕ × ℕ), (∀ x ∈ I, x.1 < n + 6) → ∀ a < n,
      Rep nn nn p q r (sLP (fun x : ℕ × ℕ => (fP gT lT x.2).mul (hT (x.1 * n + a))) I) (I.map fun x => al x.2 * H x.1 a).sum :=
    fun I hI a ha => rep_sLP I fun x hx => (Ral _).mul (HT _ (hI x hx) a ha)
  set tI : ℕ → ℝ := fun a => (L.I.map fun x => al x.2 * H x.1 a).sum with htI
  set tJ : ℕ → ℝ := fun a => (L.J.map fun x => al x.2 * H x.1 a).sum with htJ
  have Rt : ∀ a < n, Rep nn nn p q r (cut n (fun a => sLP (fun x : ℕ × ℕ => (fP gT lT x.2).mul (hT (x.1 * n + a))) L.I) a) (tI a) :=
    rep_cut (rowR L.I hI)
  have rel : ∀ a < n, tI a = tJ a := fun a ha => by
    have := isZ_sound (allB_spec hrel a ha) ((Rt a ha).add (rowR L.J hJ a ha).neg) hp hq hr
    linarith
  set T := ∑ a ∈ range n, tI a * w a with hTd
  have TI : T = (L.I.map fun x => al x.2 * c x.1).sum := comb_rows L.I al H
  have TJ : T = (L.J.map fun x => al x.2 * c x.1).sum := by
    rw [hTd, sum_congr rfl fun a ha => by rw [rel a (mem_range.1 ha)]]; exact comb_rows L.J al H
  have T0 : 0 < T := by
    rcases Bool.or_eq_true_iff.1 hstr with h1 | h1
    · obtain ⟨x, hx, h2⟩ := List.any_eq_true.1 h1
      rw [TI]; exact sum_pos_any al0 (fun x hx => hc _ (hI x hx)) ⟨x, hx, fv_pos g1 h2⟩
    · obtain ⟨x, hx, h2⟩ := List.any_eq_true.1 h1
      rw [TJ]; exact sum_pos_any al0 (fun x hx => hc _ (hJ x hx)) ⟨x, hx, fv_pos g1 h2⟩
  rcases Bool.or_eq_true_iff.1 hmain with h1 | h1
  · rw [List.isEmpty_iff.1 h1] at TJ; simp at TJ; linarith
  simp only [Bool.and_eq_true] at h1
  obtain ⟨hQ, hC⟩ := h1
  set R := L.R with hR'
  set hi : ℕ → ℕ := fun p => (L.ij.getD p (0, 0)).1 with hhi
  set hj : ℕ → ℕ := fun p => (L.ij.getD p (0, 0)).2 with hhj
  have bij : ∀ p < R, hi p < n + 6 ∧ hj p < n + 6 := fun p hp => by
    have hm : L.ij.getD p (0, 0) ∈ L.ij := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have := hij _ hm; exact this
  set μ : ℕ → ℝ := fun p => al (L.mu.getD p 0) with hμ
  set g : ℕ → ℕ → ℝ := fun p' a => tv p q r (dc (L.g.getD (p' * n + a) 0)) with hg
  set mT := cut R fun i => fP gT lT (L.mu.getD i 0) with hmT
  set vT := cut (R * n) fun i => lP nn nn (dc (L.g.getD i 0)) with hvT
  have Rm : ∀ p' < R, Rep nn nn p q r (mT p') (μ p') := rep_cut fun i _ => Ral _
  have Rv : ∀ p' < R, ∀ a < n, Rep nn nn p q r (vT (p' * n + a)) (g p' a) := fun p' hp' a ha =>
    rep_cut (f := fun i => tv p q r (dc (L.g.getD i 0))) (fun i _ => rep_lP _) _ (lt1 hp' ha)
  -- the vectors generate
  set qr : ℕ → ℕ → ℕ → ℝ := fun r' a b => (if r' = b then tI a else 0) - ∑ p' ∈ range R, μ p' * g p' r' * H (hi p') a * H (hj p') b with hqr
  have Rq : ∀ r' < n, ∀ a < n, ∀ b < n, Rep nn nn p q r (qP3 R n mT vT
      (cut n fun a => sLP (fun x : ℕ × ℕ => (fP gT lT x.2).mul (hT (x.1 * n + a))) L.I) hT hi hj r' a b) (qr r' a b) := fun r' hr' a ha b hb => by
    simp only [qP3, addf_eq, mulf_eq]
    have h2 := rep_sP (n := nn) (m := nn) R fun p' hp' => ((Rm p' hp').mul (Rv p' hp' r' hr')).mul ((HT _ (bij p' hp').1 a ha).mul (HT _ (bij p' hp').2 b hb))
    have h3 : Rep nn nn p q r (if r' = b then cut n (fun a => sLP (fun x : ℕ × ℕ => (fP gT lT x.2).mul (hT (x.1 * n + a))) L.I) a else P3.zero)
        (if r' = b then tI a else 0) := by split <;> [exact Rt a ha; exact Rep.zero]
    have h4 := h3.add h2.neg
    have e : qr r' a b = (if r' = b then tI a else 0) + -∑ p' ∈ range R, μ p' * g p' r' * (H (hi p') a * H (hj p') b) := by
      simp only [hqr]; rw [sub_eq_add_neg]; congr 2; exact sum_congr rfl fun p' _ => by ring
    rw [e]; exact h4
  have qz : ∀ r' < n, ∀ a < n, ∀ b < n, qr r' a b + qr r' b a = 0 := fun r' hr' a ha b hb => by
    rcases le_total b a with h2 | h2
    · exact isZ_sound (allB_spec (allB_spec (allB_spec hQ r' hr') a ha) b (by omega)) ((Rq r' hr' a ha b hb).add (Rq r' hr' b hb a ha)) hp hq hr
    · rw [add_comm]
      exact isZ_sound (allB_spec (allB_spec (allB_spec hQ r' hr') b hb) a (by omega)) ((Rq r' hr' b hb a ha).add (Rq r' hr' a ha b hb)) hp hq hr
  have comb : ∀ r' < n, T * w r' = ∑ p' ∈ range R, (μ p' * c (hi p') * c (hj p')) * g p' r' := fun r' hr' =>
    cone_comb w tI μ (fun p => H (hi p)) (fun p => H (hj p)) g hr' (qz r' hr')
  -- the cubic form
  set Nf : ℕ → ℕ → ℕ → ℕ → ℝ := fun x p' i j => ∑ a ∈ range n, jR p q r rs x i j a * g p' a with hNf
  set N := cut (2 * R * 9) (NP n R jT vT) with hN
  have RN : ∀ x < 2, ∀ p' < R, ∀ i < 3, ∀ j < 3, Rep nn nn p q r (N (((x * R + p') * 3 + i) * 3 + j)) (Nf x p' i j) := fun x hx p' hp' i hi j hj => by
    have b1 := lt1 hx hp'
    rw [hN, cut, if_pos (by omega)]
    set u := x * R + p' with hu
    obtain ⟨u1, u2⟩ := dm1 (x := x) hp'
    rw [← hu] at u1 u2
    have e1 : ((u * 3 + i) * 3 + j) / 9 = u := by omega
    have e2 : ((u * 3 + i) * 3 + j) / 3 % 3 = i := by omega
    have e3 : ((u * 3 + i) * 3 + j) % 3 = j := by omega
    simp only [NP, mulf_eq]; rw [e1, e2, e3, u1, u2]
    exact rep_sP n fun a ha => (HJ x hx i hi j hj a ha).mul (Rv p' hp' a ha)
  have R1 : ∀ x < 2, ∀ q' < R, ∀ s' < R, ∀ j < 3, Rep nn nn p q r (X1 R N x q' s' j)
      (Nf x q' 1 ((j + 1) % 3) * Nf x s' 2 ((j + 2) % 3) + -(Nf x q' 1 ((j + 2) % 3) * Nf x s' 2 ((j + 1) % 3))) := fun x hx q' hq' s' hs' j hj => by
    have m1 : (j + 1) % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have m2 : (j + 2) % 3 < 3 := Nat.mod_lt _ (by norm_num)
    simp only [X1, addf_eq, mulf_eq]
    exact ((RN x hx q' hq' 1 (by norm_num) _ m1).mul (RN x hx s' hs' 2 (by norm_num) _ m2)).add
      ((RN x hx q' hq' 1 (by norm_num) _ m2).mul (RN x hx s' hs' 2 (by norm_num) _ m1)).neg
  set Yf : ℕ → ℕ → ℕ → ℕ → ℝ := fun x q' s' j => Nf x q' 1 ((j + 1) % 3) * Nf x s' 2 ((j + 2) % 3) + -(Nf x q' 1 ((j + 2) % 3) * Nf x s' 2 ((j + 1) % 3)) +
    (Nf x s' 1 ((j + 1) % 3) * Nf x q' 2 ((j + 2) % 3) + -(Nf x s' 1 ((j + 2) % 3) * Nf x q' 2 ((j + 1) % 3))) with hYf
  set X := cut (2 * R * R * 3) (XP R N) with hX
  have RX : ∀ x < 2, ∀ q' < R, ∀ s' < R, ∀ j < 3, Rep nn nn p q r (X (((x * R + q') * R + s') * 3 + j)) (Yf x q' s' j) := fun x hx q' hq' s' hs' j hj => by
    have b1 := lt1 (lt1 hx hq') hs'
    rw [hX, cut, if_pos (by omega)]
    obtain ⟨u1, u2⟩ := dm1 (x := x) hq'
    obtain ⟨v1, v2⟩ := dm1 (x := x * R + q') hs'
    set u := (x * R + q') * R + s' with hu
    have e1 : (u * 3 + j) / 3 = u := by omega
    have e3 : (u * 3 + j) % 3 = j := by omega
    rw [XP, e1, e3, v1, v2, u1, u2, addf_eq]
    exact (R1 x hx q' hq' s' hs' j hj).add (R1 x hx s' hs' q' hq' j hj)
  have RS : ∀ p' < R, ∀ q' < R, ∀ s' < R, Rep nn nn p q r (symP N X R p' q' s') (sym (D3 (Nf 0)) p' q' s' + sym (D3 (Nf 1)) p' q' s') := fun p' hp' q' hq' s' hs' => by
    have := rep_sP (n := nn) (m := nn) (p := p) (q := q) (r := r) 2 fun x hx => rep_sP (n := nn) (m := nn) (p := p) (q := q) (r := r) 3 fun j hj =>
      (((RN x hx p' hp' 0 (by norm_num) j hj).mul (RX x hx q' hq' s' hs' j hj)).add ((RN x hx q' hq' 0 (by norm_num) j hj).mul (RX x hx p' hp' s' hs' j hj))).add
        ((RN x hx s' hs' 0 (by norm_num) j hj).mul (RX x hx p' hp' q' hq' j hj))
    simp only [symP, addf_eq, mulf_eq]
    refine Rep.congr this ?_
    simp only [sum_range_succ, range_zero, sum_empty, sym, D3, hYf]
    norm_num
    ring
  refine cubic_nonneg w (fun p' => μ p' * c (hi p') * c (hj p')) g (jR p q r rs) T0 comb
    (fun p' hp' => mul_nonneg (mul_nonneg (al0 _) (hc _ (bij p' hp').1).le) (hc _ (bij p' hp').2).le) fun s' hs' q' hq' p' hp' => ?_
  have hz := allB_spec (allB_spec (allB_spec hC s' hs') q' (by omega)) p' (by omega)
  have := isZ_sound hz (((Rep.con σ).mul (RS p' (by omega) q' (by omega) s' hs')).add (Ral _).neg) hp hq hr
  have h5 := al0 (L.cub.getD (ix3 p' q' s') 0)
  linarith

end CSTR3.KB

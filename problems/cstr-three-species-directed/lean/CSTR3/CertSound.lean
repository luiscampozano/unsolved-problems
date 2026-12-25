import CSTR3.Cert

/-! # Correctness of the checker of weights -/

namespace CSTR3

lemma okW_real {st : Str} (hst : st.OK) {w : Wt} (h : okW st w) {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    ∃ v : ℝ, 0 ≤ v ∧ (vl st w ≠ 0 → 0 < v) ∧
      Rp st.n st.m p q r st.D.1 st.D.2.1 st.D.2.2 st.Mw (vl st w : ℕ) v := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨-, -, -, -, n1, n2, M1, M0, hm⟩ := hst
  have R := (rp_wt (n := st.n) (m := st.m) (p := p) (q := q) (r := r) st.D w h3).mono le_rfl le_rfl le_rfl h4
  rw [show ((pos st.n st.m w : ℤ) - neg st.n st.m w) = ((vl st w : ℕ) : ℤ) by simp only [vl]; push_cast [h1]; ring] at R
  have hM : st.Mw < 2 ^ 63 := by nlinarith
  have hsm := small_of_land hm h2
  have hsm' : Small (st.n * (st.m * (st.D.2.2 + 1))) (vl st w) := fun e he => hsm e (lt_of_lt_of_le he
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))))
  have := R.sign (by omega) (by omega) hM hsm' hp.le hq.le hr.le
  exact ⟨_, this.1, fun h => this.2 h hp hq hr, R⟩

lemma sel_rp {n m : ℕ} {p q r : ℝ} {a b c M : ℕ} {x y : ℕ} {u v : ℝ} (s : ℕ)
    (hx : Rp n m p q r a b c M x u) (hy : Rp n m p q r a b c M y v) :
    ∃ z w : ℝ, Rp n m p q r a b c M (sel s x y : ℕ) z ∧ Rp n m p q r a b c M (sel s y x : ℕ) w ∧ z - w = sg s * (u - v) := by
  rcases s with _ | _ | s
  · exact ⟨0, 0, (Rp.zero.mono le_rfl le_rfl le_rfl (Nat.zero_le _)), (Rp.zero.mono le_rfl le_rfl le_rfl (Nat.zero_le _)), by simp [sg]⟩
  · exact ⟨u, v, hx, hy, by simp [sg]⟩
  · exact ⟨v, u, hy, hx, by simp [sg]⟩

lemma co_le {c : Cx} (h : size c ≤ 2) : c.1 ≤ 2 ∧ c.2.1 ≤ 2 ∧ c.2.2 ≤ 2 := by unfold size at h; omega

/-- **Correctness.**  If the checker accepts a certificate, no network whose reactions belong to its set `S` has two
steady states whose ratio `l` lies in the stratum. -/
theorem cert_sound {st : Str} (hst : st.OK) {c : Cert} (hc : chkCert st c = true) {X Y Z : ℝ} (hX : 1 < X) (hY : 1 < Y)
    (hZ : 1 < Z) {l : Fin 3 → ℝ} (hl : ∀ i, l i * rm X Y Z st.o = rm X Y Z (st.e i)) {N : Finset Rx}
    (hN : ∀ r ∈ N, ∃ i < 84, c.S.testBit i = true ∧ rxi i = r) : ¬ Two N l := by
  obtain ⟨p, rfl⟩ : ∃ p, X = 1 + p := ⟨X - 1, by ring⟩
  obtain ⟨q, rfl⟩ : ∃ q, Y = 1 + q := ⟨Y - 1, by ring⟩
  obtain ⟨r, rfl⟩ : ∃ r, Z = 1 + r := ⟨Z - 1, by ring⟩
  have hp : 0 < p := by linarith
  have hq : 0 < q := by linarith
  have hr : 0 < r := by linarith
  have X0 : 0 < 1 + p := by linarith
  have Y0 : 0 < 1 + q := by linarith
  have Z0 : 0 < 1 + r := by linarith
  simp only [chkCert, fN_eq, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hw, hnz, hA⟩ := hc
  obtain ⟨ho, he, hs, hsrc, n1, n2, M1, M0, hm⟩ := id hst
  choose wo wo0 wop woR using fun i => okW_real hst (hw i).1 hp hq hr
  choose wi wi0 wip wiR using fun i => okW_real hst (hw i).2 hp hq hr
  set U := rm (1 + p) (1 + q) (1 + r) st.o with hU
  have Upos : 0 < U := rm_pos X0 Y0 Z0 _
  -- signs
  have hsg : ∀ i, 0 ≤ sg (st.s i) * (l i - 1) ∧ (st.s i ≠ 0 → 0 < sg (st.s i) * (l i - 1)) := by
    intro i
    have key : (l i - 1) * U = rm (1 + p) (1 + q) (1 + r) (st.e i) - U := by rw [← hl i]; ring
    rcases hs i with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩ | ⟨e, h1⟩
    · have := rm_lt hX hY hZ h1 h2
      have h3 : 0 < l i - 1 := by by_contra hc; push Not at hc; nlinarith
      rw [e]; simp only [sg, one_mul]; exact ⟨h3.le, fun _ => h3⟩
    · have := rm_lt hX hY hZ h1 (Ne.symm h2)
      have h3 : l i - 1 < 0 := by by_contra hc; push Not at hc; nlinarith
      rw [e]; simp only [sg]; constructor <;> [linarith; (intro _; linarith)]
    · rw [e]; simp [sg]
  -- bounds
  have Rt : ∀ x, ExOK st x → Rp st.n st.m p q r st.F.1 st.F.2.1 st.F.2.2 st.Mt (pw st.n st.m x : ℕ) (rm (1 + p) (1 + q) (1 + r) x) :=
    fun x hx => (rp_pw x).mono hx.1.1 hx.1.2.1 hx.1.2.2 hx.2
  refine dual (s := fun i => sg (st.s i)) wo0 wi0 (fun i => (hsg i).1) ?_ ?_
  · simp only [chkN, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hnz
    rcases hnz with (⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩
    · exact ⟨0, (hsg 0).2 a, b.imp (wop 0) (wip 0)⟩
    · exact ⟨1, (hsg 1).2 a, b.imp (wop 1) (wip 1)⟩
    · exact ⟨2, (hsg 2).2 a, b.imp (wop 2) (wip 2)⟩
  · intro x hx
    obtain ⟨i, hi, hiS, rfl⟩ := hN x hx
    obtain ⟨a, ha, t, ht, rfl, hrx⟩ := srcs_ok i hi
    simp only [chkA, fN_eq, List.all_eq_true] at hA
    have hAt := hA a ha t ht
    rw [hiS] at hAt
    simp only [Bool.not_true, Bool.false_or, chkR, fN_eq, Bool.and_eq_true] at hAt
    obtain ⟨hle, hland⟩ := hAt
    have hle := Nat.le_of_ble_eq_true hle
    have hland := Nat.eq_of_beq_eq_true hland
    obtain ⟨hta, hT⟩ := hsrc a ha
    have eT := te_val X0 Y0 Z0 hl hT
    rw [← hU] at eT
    have RT := Rt _ hta
    rw [eT] at RT
    have RU := Rt _ ho
    rw [← hU] at RU
    have RL : ∀ i, Rp st.n st.m p q r st.F.1 st.F.2.1 st.F.2.2 st.Mt (pw st.n st.m (st.e i) : ℕ) (l i * U) := fun i => by
      rw [hl i]; exact Rt _ (he i)
    have RA : ∀ i, Rp st.n st.m p q r (st.D.1 + st.F.1) (st.D.2.1 + st.F.2.1) (st.D.2.2 + st.F.2.2) (2 * (st.Mw * st.Mt))
        (((vl st (c.o i) + vl st (c.i i)) * pw st.n st.m (st.te a.1) : ℕ)) ((wo i + wi i) * (mono l a.1 * U)) := fun i => by
      have := ((woR i).add (wiR i)).mul RT
      convert this using 1
      · ring
      · push_cast; ring
    have RB : ∀ i, Rp st.n st.m p q r (st.D.1 + st.F.1) (st.D.2.1 + st.F.2.1) (st.D.2.2 + st.F.2.2) (2 * (st.Mw * st.Mt))
        ((vl st (c.o i) * pw st.n st.m st.o + vl st (c.i i) * pw st.n st.m (st.e i) : ℕ)) (wo i * U + wi i * (l i * U)) := fun i => by
      have := ((woR i).mul RU).add ((wiR i).mul (RL i))
      convert this using 1
      · ring
      · push_cast; ring
    choose z w Rz Rw hzw using fun i => sel_rp (st.s i) (RA i) (RB i)
    obtain ⟨sa, sb⟩ := srcs_le a ha
    obtain ⟨a0, a1, a2⟩ := co_le sa
    obtain ⟨b0, b1, b2⟩ := co_le (sb t ht)
    have P := ((((Rz 0).smul _ a0).add ((Rw 0).smul _ b0)).add (((Rz 1).smul _ a1).add ((Rw 1).smul _ b1))).add
      (((Rz 2).smul _ a2).add ((Rw 2).smul _ b2))
    have Q := ((((Rz 0).smul _ b0).add ((Rw 0).smul _ a0)).add (((Rz 1).smul _ b1).add ((Rw 1).smul _ a1))).add
      (((Rz 2).smul _ b2).add ((Rw 2).smul _ a2))
    have PQ := P.sub Q
    have PQ' := PQ.mono (M' := 48 * (st.Mw * st.Mt)) le_rfl le_rfl le_rfl (by ring_nf; exact le_rfl)
    have fin := Rp.sign (k := _) (by
      refine Eq.mp ?_ PQ'
      congr 1
      rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul,
        ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul]
      simp only [← Nat.cast_add]
      exact (Nat.cast_sub hle).symm) n1 n2 M1 (small_of_land hm hland) hp.le hq.le hr.le
    have F := fin.1
    have h0 := hzw 0
    have h1 := hzw 1
    have h2 := hzw 2
    rw [hrx]
    have e : (∑ i, sg (st.s i) * dl (a.1, t.2) i * (wo i * (mono l a.1 - 1) + wi i * (mono l a.1 - l i))) * U =
        ((t.2.1 : ℝ) - a.1.1) * (z 0 - w 0) + ((t.2.2.1 : ℝ) - a.1.2.1) * (z 1 - w 1) + ((t.2.2.2 : ℝ) - a.1.2.2) * (z 2 - w 2) := by
      rw [h0, h1, h2]
      simp only [Fin.sum_univ_three, dl, co, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have : (∑ i, sg (st.s i) * dl (a.1, t.2) i * (wo i * (mono l a.1 - 1) + wi i * (mono l a.1 - l i))) * U ≤ 0 := by
      rw [e]; linarith [F]
    by_contra hcon
    push Not at hcon
    exact absurd this (not_le.2 (mul_pos hcon Upos))

end CSTR3

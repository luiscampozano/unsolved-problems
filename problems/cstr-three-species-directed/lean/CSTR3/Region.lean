import CSTR3.NoBad

/-!
# One open cone: every permuted copy of the atoms of a list is excluded

Either by a polynomial weight (`Cert.lean`: no two steady states at all) or by a certificate of non-bistability (`Bad.lean`).
-/

namespace CSTR3.KB

open Finset

lemma netM_bit (rl : List ℕ) (i : ℕ) : (netM rl).testBit i = true ↔ i ∈ rl := by
  induction rl with
  | nil => simp [netM]
  | cons r rl ih =>
    have : netM (r :: rl) = netM rl ||| 2 ^ r := rfl
    rw [this, testBit_or_pow, ih, List.mem_cons, or_comm]

/-- `M` is the bit mask of the network `N`. -/
def IsM (M : ℕ) (N : Finset Rx) : Prop := ∀ r, r ∈ N ↔ ∃ i < 84, M.testBit i = true ∧ rxi i = r

/-- What a data file proves about its networks. -/
def NoB (R : List ℤ) (Ms : List ℕ) : Prop :=
  ∀ M ∈ Ms, ∀ N, IsM M N → ∀ c : ℕ → ℝ, (∀ h, 0 < c h) → ¬ Bad N fun i : Fin 3 => lR R c i.val

lemma noB_nil (R : List ℤ) : NoB R [] := fun M h => by simp at h
lemma NoB.append {R : List ℤ} {A B : List ℕ} (h : NoB R A) (h' : NoB R B) : NoB R (A ++ B) := fun M hM => by
  rcases List.mem_append.1 hM with h1 | h1 <;> [exact h M h1; exact h' M h1]

theorem noB_of_chk {R s : List ℤ} {nn : ℕ} {G : List ℕ} {nets : List NetD} {Ms : List ℕ} (h : chkCh R s nn G nets = true)
    (hm : nets.map (fun x => netM x.rl) = Ms) : NoB R Ms := by
  subst hm
  intro M hM N hN c hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hM
  have b84 : ∀ i ∈ x.rl, i < 84 := by
    have h' := h
    simp only [chkCh, Bool.and_eq_true, wT_eq, List.all_eq_true] at h'
    have := h'.2 x hx
    simp only [chkNet, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at this
    exact this.1.2
  have e : N = (x.rl.map rxi).toFinset := by
    ext r
    rw [hN r, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨i, _, h1, h2⟩; exact ⟨i, (netM_bit _ _).1 h1, h2⟩
    · rintro ⟨i, h1, h2⟩; exact ⟨i, b84 i h1, (netM_bit _ _).2 h1, h2⟩
  rw [e]
  exact not_bad_of_chk h hx hc fun i => rfl

/-- The network is contained in one of the sets `Ss`, or it is in the list `Ms` (written with recursors). -/
def inS (m : ℕ) (Ss : List ℕ) : Bool := List.rec false (fun S _ ih => Bool.rec ih true (Nat.beq (Nat.land m S) m)) Ss
def inM (m : ℕ) (Ms : List ℕ) : Bool := List.rec false (fun S _ ih => Bool.rec ih true (Nat.beq m S)) Ms
lemma inS_spec {m : ℕ} : ∀ {Ss : List ℕ}, inS m Ss = true → ∃ S ∈ Ss, m &&& S = m
  | [], h => by simp [inS] at h
  | S :: Ss, h => by
    cases hb : Nat.beq (Nat.land m S) m with
    | true => exact ⟨S, by simp, Nat.eq_of_beq_eq_true hb⟩
    | false =>
      have : inS m Ss = true := by simpa only [inS, hb] using h
      obtain ⟨T, h1, h2⟩ := inS_spec this
      exact ⟨T, by simp [h1], h2⟩
lemma inM_spec {m : ℕ} : ∀ {Ss : List ℕ}, inM m Ss = true → m ∈ Ss
  | [], h => by simp [inM] at h
  | S :: Ss, h => by
    cases hb : Nat.beq m S with
    | true => rw [Nat.eq_of_beq_eq_true hb]; simp
    | false =>
      have : inM m Ss = true := by simpa only [inM, hb] using h
      exact List.mem_cons_of_mem _ (inM_spec this)

/-- Bit `q` of `A`. -/
def bt (A q : ℕ) : Bool := Nat.beq (Nat.mod (Nat.shiftRight A q) 2) 1

def covF (A : ℕ) (Ss Ms : List ℕ) (a : ℕ) : Bool :=
  Bool.rec true (fN (getM imgP a) fun m => Bool.rec (inM m Ms) true (inS m Ss)) (Bool.and (Nat.blt a nImgs) (bt A (a / 6)))

lemma image_mask {q : ℕ} (hq : q < nAtoms) (s : Equiv.Perm (Fin 3)) : ∃ t < 6, IsM (getM imgP (6 * q + t)) ((atomN q).image (pmr s)) := by
  obtain ⟨t, ht, rfl⟩ := perms_all s
  have hq2 : q < 1292 := hq
  have ha : 6 * q + t < nImgs := by show 6 * q + t < 7752; omega
  have d1 : (6 * q + t) / 6 = q := by omega
  have d2 : (6 * q + t) % 6 = t := by omega
  have M1 : ∀ r < 84, (getM atomsP q).testBit r = (getM imgP (6 * q + t)).testBit (nthD (pTab.getD t []) r) := fun r hr => by
    have := img_bits ha r hr
    rwa [d1, d2] at this
  refine ⟨t, ht, fun r => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨r0, h0, rfl⟩ := mem_image.1 h
    obtain ⟨i, hi, rfl⟩ := atomN_rx h0
    exact ⟨_, pTab_lt t ht i hi, by rw [← M1 i hi]; exact (mem_atomN hi).1 h0, pTab_ok t ht i hi⟩
  · rintro ⟨j, hj, hb, rfl⟩
    obtain ⟨i, hi, e⟩ := pTab_surj t ht j hj
    rw [← e, ← M1 i hi] at hb
    rw [← e, pTab_ok t ht i hi]
    exact mem_image_of_mem _ ((mem_atomN hi).2 hb)

lemma cov_spec {A : ℕ} {Ss Ms : List ℕ} (h : allR (covF A Ss Ms) 13 0 = true) {q : ℕ} (hq : q < nAtoms) (hA : bt A q = true) (s : Equiv.Perm (Fin 3)) :
    ∃ M, IsM M ((atomN q).image (pmr s)) ∧ ((∃ S ∈ Ss, M &&& S = M) ∨ M ∈ Ms) := by
  obtain ⟨t, ht, hM⟩ := image_mask hq s
  have hq2 : q < 1292 := hq
  have ha : 6 * q + t < nImgs := by show 6 * q + t < 7752; omega
  have := allR_spec _ _ _ h (6 * q + t) (Nat.zero_le _) (lt_of_lt_of_le ha (by norm_num [nImgs]))
  have c : Bool.and (Nat.blt (6 * q + t) nImgs) (bt A ((6 * q + t) / 6)) = true := by
    rw [show (6 * q + t) / 6 = q by omega, hA, (by rw [Nat.blt_eq]; exact ha : Nat.blt (6 * q + t) nImgs = true)]; rfl
  simp only [covF, c, fN_eq] at this
  refine ⟨_, hM, ?_⟩
  cases hb : inS (getM imgP (6 * q + t)) Ss with
  | true => exact Or.inl (inS_spec hb)
  | false => rw [hb] at this; exact Or.inr (inM_spec this)

/-- A weight excludes two steady states. -/
theorem not_two_of_cert {st : Str} {R : Fin 3 → Fin 3 → ℤ} {certs : List Cert} (hR : st.Ray R) (hst : st.OK)
    (hc : (certs.all fun c => chkCert st c) = true) {S : ℕ} (hS : S ∈ certs.map Cert.S) {M : ℕ} (hM : M &&& S = M) {N : Finset Rx} (hN : IsM M N)
    {l : Fin 3 → ℝ} (hl : ∀ i, 0 < l i) (hr : RP R l) : ¬ Two N l := by
  obtain ⟨c, c0, hlog⟩ := hr
  obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hS
  refine cert_sound hst (List.all_eq_true.1 hc C hC) (X := Real.exp (c 0)) (Y := Real.exp (c 1)) (Z := Real.exp (c 2))
    (Real.one_lt_exp_iff.2 (c0 0)) (Real.one_lt_exp_iff.2 (c0 1)) (Real.one_lt_exp_iff.2 (c0 2)) (fun i => ?_) (fun r hr => ?_)
  · obtain ⟨h0, h1, h2⟩ := hR i
    have e0 : ((st.e i).1 : ℝ) = st.o.1 + R 0 i := by exact_mod_cast h0
    have e1 : ((st.e i).2.1 : ℝ) = st.o.2.1 + R 1 i := by exact_mod_cast h1
    have e2 : ((st.e i).2.2 : ℝ) = st.o.2.2 + R 2 i := by exact_mod_cast h2
    have L : ∀ x : Ex, rm (Real.exp (c 0)) (Real.exp (c 1)) (Real.exp (c 2)) x =
        Real.exp (x.1 * c 0 + x.2.1 * c 1 + x.2.2 * c 2) := fun x => by
      simp only [rm, ← Real.exp_nat_mul, ← Real.exp_add]
    rw [L, L, ← Real.exp_log (hl i), ← Real.exp_add, hlog i, e0, e1, e2]
    congr 1; ring
  · obtain ⟨i, hi, h1, h2⟩ := (hN r).1 hr
    refine ⟨i, hi, ?_, h2⟩
    rw [← hM, Nat.testBit_and, Bool.and_eq_true] at h1; exact h1.2

/-- No permuted copy of an atom of the list `A` is bistable with ratios in the open cone. -/
def ConeOK (A : ℕ) (Rl : List ℤ) : Prop :=
  ∀ q < nAtoms, bt A q = true → ∀ (s : Equiv.Perm (Fin 3)) (c : ℕ → ℝ), (∀ h, 0 < c h) → ¬ Bad ((atomN q).image (pmr s)) fun i : Fin 3 => lR Rl c i.val
/-- No permuted copy of an atom of the list `A` has two steady states with ratios in the stratum. -/
def FaceOK (A : ℕ) (R : Fin 3 → Fin 3 → ℤ) : Prop :=
  ∀ q < nAtoms, bt A q = true → ∀ (s : Equiv.Perm (Fin 3)) (l : Fin 3 → ℝ), (∀ i, 0 < l i) → RP R l → ¬ Two ((atomN q).image (pmr s)) l

/-- **One open cone.** -/
theorem cone_sound {A : ℕ} {Rl : List ℤ} {st : Str} {R : Fin 3 → Fin 3 → ℤ} {certs : List Cert} {Ss Ms : List ℕ} (hR : st.Ray R) (hst : st.OK)
    (hc : (certs.all fun c => chkCert st c) = true) (hS : certs.map Cert.S = Ss) (hRl : ∀ h i : Fin 3, R h i = rg Rl h.val i.val)
    (hcov : allR (covF A Ss Ms) 13 0 = true) (hM : NoB Rl Ms) :
    ConeOK A Rl := by
  intro q hq hA s c hc0 hb
  obtain ⟨M, h1, ⟨S, h2, h3⟩ | h2⟩ := cov_spec hcov hq hA s
  · subst hS
    refine not_two_of_cert hR hst hc h2 h3 h1 (fun i => Real.exp_pos _) ⟨fun h => c h.val, fun j => hc0 _, fun i => ?_⟩ hb.two
    rw [hRl, hRl, hRl]; exact Real.log_exp _
  · exact hM M h2 _ h1 c hc0 hb

/-- **One stratum** where only weights are used. -/
theorem face_sound {A : ℕ} {st : Str} {R : Fin 3 → Fin 3 → ℤ} {certs : List Cert} (hR : st.Ray R) (hst : st.OK)
    (hc : (certs.all fun c => chkCert st c) = true) (hcov : allR (covF A (certs.map Cert.S) []) 13 0 = true) :
    FaceOK A R := by
  intro q hq hA s l hl hr
  obtain ⟨M, h1, ⟨S, h2, h3⟩ | h2⟩ := cov_spec hcov hq hA s
  · exact not_two_of_cert hR hst hc h2 h3 h1 hl hr
  · simp at h2

end CSTR3.KB

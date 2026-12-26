import CSTR3.Region
import CSTR3.Flat
import CSTR3.Herit

/-!
# Networks given by lists: permutations, coverage of the cones, and the final argument without coincidences
-/

namespace CSTR3.KB

open Finset

/-- The list of reactions after permutation number `t` of the species. -/
def imL (t : ℕ) (L : List ℕ) : List ℕ := L.map fun i => nthD (pTab.getD t []) i

def ltL (L : List ℕ) : Bool := L.all fun i => Nat.blt i 84
lemma ltL_spec {L : List ℕ} (h : ltL L = true) : ∀ i ∈ L, i < 84 := fun i hi => by simpa [Nat.blt_eq] using List.all_eq_true.1 h i hi

lemma mem_netL {L : List ℕ} {r : Rx} : r ∈ netL L ↔ ∃ i ∈ L, rxi i = r := by simp [netL]

lemma netL_isRx {L : List ℕ} (h : ∀ i ∈ L, i < 84) : ∀ r ∈ netL L, IsRx r := fun r hr => by
  obtain ⟨i, hi, rfl⟩ := mem_netL.1 hr; exact (isRx_iff _).2 ⟨i, h i hi, rfl⟩

lemma netL_im {L : List ℕ} (h : ∀ i ∈ L, i < 84) {t : ℕ} (ht : t < 6) : (netL L).image (pmr (perms.getD t 1)) = netL (imL t L) := by
  ext r
  simp only [mem_image, mem_netL, imL, List.mem_map]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨_, ⟨i, hi, rfl⟩, pTab_ok t ht i (h i hi)⟩
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨_, ⟨i, hi, rfl⟩, (pTab_ok t ht i (h i hi)).symm⟩

lemma imL_lt {L : List ℕ} (h : ∀ i ∈ L, i < 84) {t : ℕ} (ht : t < 6) : ∀ i ∈ imL t L, i < 84 := fun i hi => by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi; exact pTab_lt t ht j (h j hj)

lemma isM_netL {L : List ℕ} (h : ∀ i ∈ L, i < 84) : IsM (netM L) (netL L) := fun r => by
  rw [mem_netL]
  constructor
  · rintro ⟨i, hi, e⟩; exact ⟨i, h i hi, (netM_bit _ _).2 hi, e⟩
  · rintro ⟨i, _, hb, e⟩; exact ⟨i, (netM_bit _ _).1 hb, e⟩

/-- Every permuted copy of the networks of `Ls` is excluded in the open cone. -/
def ConeL (Ls : List (List ℕ)) (Rl : List ℤ) : Prop :=
  ∀ L ∈ Ls, ∀ (s : Equiv.Perm (Fin 3)) (c : ℕ → ℝ), (∀ h, 0 < c h) → ¬ Bad ((netL L).image (pmr s)) fun i : Fin 3 => lR Rl c i.val

def covL (Ls : List (List ℕ)) (Ss Ms : List ℕ) : Bool :=
  Ls.all fun L => ltL L && (List.range 6).all fun t => inS (netM (imL t L)) Ss || inM (netM (imL t L)) Ms

theorem coneL_sound {Ls : List (List ℕ)} {Rl : List ℤ} {st : Str} {R : Fin 3 → Fin 3 → ℤ} {certs : List Cert} {Ss Ms : List ℕ} (hR : st.Ray R) (hst : st.OK)
    (hc : (certs.all fun c => chkCert st c) = true) (hS : certs.map Cert.S = Ss) (hRl : ∀ h i : Fin 3, R h i = rg Rl h.val i.val)
    (hcov : covL Ls Ss Ms = true) (hM : NoB Rl Ms) : ConeL Ls Rl := by
  intro L hL s c hc0 hb
  have h1 := List.all_eq_true.1 hcov L hL
  rw [Bool.and_eq_true] at h1
  have lt := ltL_spec h1.1
  obtain ⟨t, ht, rfl⟩ := perms_all s
  have h2 := List.all_eq_true.1 h1.2 t (List.mem_range.2 ht)
  rw [netL_im lt ht] at hb
  have hI := isM_netL (imL_lt lt ht)
  rw [Bool.or_eq_true] at h2
  rcases h2 with h2 | h2
  · subst hS
    obtain ⟨S, h3, h4⟩ := inS_spec h2
    refine not_two_of_cert hR hst hc h3 h4 hI (fun i => Real.exp_pos _) ⟨fun h => c h.val, fun j => hc0 _, fun i => ?_⟩ hb.two
    rw [hRl, hRl, hRl]; exact Real.log_exp _
  · exact hM _ (inM_spec h2) _ hI c hc0 hb

/-- The autonomous species of the list leave at most one bimolecular reactant. -/
def autChk (L : List ℕ) : Bool := (List.range 3).all fun e' =>
  let e : Fin 3 := if e' = 0 then 0 else if e' = 1 then 1 else 2
  (L.any fun a => decide (co (rxi a).1 e ≠ co (rxi a).2 e) && (List.finRange 3).any fun j => decide (j ≠ e) && decide (co (rxi a).1 j ≠ 0)) ||
  (L.all fun a => L.all fun b => !(decide (size (rem e (rxi a).1) = 2) && (List.finRange 3).any fun i => decide (i ≠ e) && decide (co (rxi a).1 i ≠ co (rxi a).2 i)) ||
    !(decide (size (rem e (rxi b).1) = 2) && (List.finRange 3).any fun i => decide (i ≠ e) && decide (co (rxi b).1 i ≠ co (rxi b).2 i)) ||
    decide (rem e (rxi a).1 = rem e (rxi b).1))

lemma dl_ne {r : Rx} {i : Fin 3} : dl r i ≠ 0 ↔ co r.1 i ≠ co r.2 i := by
  rw [dl, Ne, sub_eq_zero, Nat.cast_inj]; exact ⟨fun h h' => h h'.symm, fun h h' => h h'.symm⟩

lemma aut_of_chk {L : List ℕ} (h : ∀ i ∈ L, i < 84) (hc : autChk L = true) {e : Fin 3} (ha : Aut (netL L) e) {l : Fin 3 → ℝ} (le : l e = 1)
    (hl : l ≠ fun _ => 1) : ¬ BadS (netL L) l := by
  have h1 := List.all_eq_true.1 hc e.val (List.mem_range.2 e.2)
  have e' : (if e.val = 0 then (0 : Fin 3) else if e.val = 1 then 1 else 2) = e := by fin_cases e <;> rfl
  simp only [e', Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · exfalso
    obtain ⟨a, m, h2⟩ := List.any_eq_true.1 h1
    rw [Bool.and_eq_true, decide_eq_true_eq] at h2
    obtain ⟨j, -, h3⟩ := List.any_eq_true.1 h2.2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
    exact h3.2 (ha _ (mem_netL.2 ⟨a, m, rfl⟩) (dl_ne.2 h2.1) j h3.1)
  · have key : ∃ c, ∀ r ∈ netL L, (∃ i, i ≠ e ∧ dl r i ≠ 0) → size (rem e r.1) = 2 → rem e r.1 = c := by
      by_cases hx : ∃ r ∈ netL L, (∃ i, i ≠ e ∧ dl r i ≠ 0) ∧ size (rem e r.1) = 2
      · obtain ⟨r, hr, ⟨i, hi, hi'⟩, h2⟩ := hx
        refine ⟨rem e r.1, fun s hs ⟨j, hj, hj'⟩ h3 => ?_⟩
        obtain ⟨a, ha, rfl⟩ := mem_netL.1 hr
        obtain ⟨b, hb, rfl⟩ := mem_netL.1 hs
        have h4 := List.all_eq_true.1 (List.all_eq_true.1 h1 b hb) a ha
        have q1 : (decide (size (rem e (rxi b).1) = 2) && (List.finRange 3).any fun i => decide (i ≠ e) && decide (co (rxi b).1 i ≠ co (rxi b).2 i)) = true := by
          rw [Bool.and_eq_true, List.any_eq_true]
          exact ⟨by simpa using h3, j, List.mem_finRange _, by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hj, dl_ne.1 hj'⟩⟩
        have q2 : (decide (size (rem e (rxi a).1) = 2) && (List.finRange 3).any fun i => decide (i ≠ e) && decide (co (rxi a).1 i ≠ co (rxi a).2 i)) = true := by
          rw [Bool.and_eq_true, List.any_eq_true]
          exact ⟨by simpa using h2, i, List.mem_finRange _, by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hi, dl_ne.1 hi'⟩⟩
        rw [q1, q2] at h4
        simpa using h4
      · push Not at hx
        exact ⟨(0,0,0), fun r hr h2 h3 => absurd h3 (hx r hr h2)⟩
    obtain ⟨c, hk⟩ := key
    exact aut_one (netL_isRx h) ha c hk le hl

/-- Sorting the ratios. -/
theorem sorted_of_badS {N : Finset Rx} {l : Fin 3 → ℝ} (hl : ∀ i, 0 < l i) (hne : ∀ i, l i ≠ 1) (h : BadS N l) :
    ∃ (s : Equiv.Perm (Fin 3)) (l' : Fin 3 → ℝ), (∀ i, 0 < l' i) ∧ (∀ i, l' i ≠ 1) ∧ l' 1 ≤ l' 0 ∧ l' 2 ≤ l' 1 ∧ 1 ≤ l' 1 ∧ BadS (N.image (pmr s)) l' := by
  obtain ⟨s, h1, h2⟩ := exists_sort l
  rcases le_total 1 (l (s 1)) with h3 | h3
  · exact ⟨s, l ∘ s, fun i => hl _, fun i => hne _, h1, h2, h3, h.perm s⟩
  · -- exchange the two states
    obtain ⟨K, u, d, hK, hu, hd, f1, f2, d1, d2⟩ := h
    have h' := badS_of_states hK hu hd hl f2 f1 d2 d1
    have inv : ∀ i j, l i ≤ l j → 1 / l j ≤ 1 / l i := fun i j h => one_div_le_one_div_of_le (hl i) h
    have sw : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
    refine ⟨s * Equiv.swap 0 2, (fun i => 1 / l i) ∘ (s * Equiv.swap 0 2 : Equiv.Perm (Fin 3)), fun i => one_div_pos.2 (hl _), fun i h => ?_, ?_, ?_, ?_, h'.perm _⟩
    · exact hne _ (by have := (div_eq_one_iff_eq (hl _).ne').1 h; exact this.symm)
    · simpa [sw] using inv _ _ h2
    · simpa [sw] using inv _ _ h1
    · have := (one_le_div (hl (s 1))).2 h3
      simpa [sw] using this

end CSTR3.KB

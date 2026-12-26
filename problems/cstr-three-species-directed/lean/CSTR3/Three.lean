import CSTR3.TwoIff
import CSTR3.NoBistAll
import CSTR3.Cubic3
import CSTR3.W3Data
import CSTR3.Q00
import CSTR3.Q01
import CSTR3.Q02
import CSTR3.Q03
import CSTR3.Q04
import CSTR3.Q05
import CSTR3.Q06
import CSTR3.Q07
import CSTR3.Q08
import CSTR3.Q09
import CSTR3.Q10
import CSTR3.Q11
import CSTR3.Q12
import CSTR3.Q13
import CSTR3.Q14
import CSTR3.Q15
import CSTR3.Q16
import CSTR3.Q17
import CSTR3.Q18
import CSTR3.Q19

/-!
# Bistable networks with at most three reactions

`bistable_three_iff`: such a network is bistable if and only if it contains, up to a permutation of the species, one of the 10 networks of `min2`
or one of the 251 networks of `min3`.  `minimal_three_iff`: the networks of `min3` are the minimal ones with three reactions.
-/

set_option maxRecDepth 1000000

namespace CSTR3

open KB Finset

/-- The 251 minimal bistable networks with three reactions: 78 atoms and 173 that are not atoms. -/
def min3 : List (List ℕ) := min3a ++ min3b

def atomL (q : ℕ) : List ℕ := (List.range 84).filter fun i => (getM atomsP q).testBit i
lemma netL_atomL (q : ℕ) : netL (atomL q) = atomN q := rfl
lemma atomL_lt (q : ℕ) : ∀ i ∈ atomL q, i < 84 := fun i h => List.mem_range.1 (List.mem_filter.1 h).1

lemma netL_card {L : List ℕ} (h : ∀ i ∈ L, i < 84) (nd : L.Nodup) : (netL L).card = L.length := by
  rw [netL, List.toFinset_card_of_nodup (List.Nodup.map_on (fun a ha b hb h' => rxi_inj (h a ha) (h b hb) h') nd), List.length_map]

/-! ## The networks of the lists are bistable -/

theorem w2_net : w2.map (fun w => w.L.map Prod.fst) = min2 := by decide +kernel
theorem w3_net : w3s.map (fun w => w.L.map Prod.fst) = min3b := by decide +kernel
theorem min2_eq : min2 = (List.range' 12 10).map atomL := by decide +kernel
theorem min3a_eq : min3a = (bistIdx.filter fun q => (atomL q).length == 3).map atomL := by decide +kernel
theorem min2_shape : ∀ L ∈ min2, L.length = 2 ∧ L.Nodup ∧ ltL L = true := by decide +kernel
theorem min3_shape : ∀ L ∈ min3, L.length = 3 ∧ L.Nodup ∧ ltL L = true := by decide +kernel

lemma sb_min2 {L : List ℕ} (h : L ∈ min2) : SB (netL L) := by
  rw [← w2_net] at h
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 h
  exact sb_of_w3 (w2_ok w hw).1 (w2_ok w hw).2

lemma bist_min3 {L : List ℕ} (h : L ∈ min3) : Bistable (netL L) := by
  rcases List.mem_append.1 h with h | h
  · rw [min3a_eq] at h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
    exact bistable_atoms q (List.mem_filter.1 hq).1
  · rw [← w3_net] at h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 h
    exact bistable_of_w3 (w3s_ok w hw)

/-! ## Permutations -/

lemma im_im (M : Finset Rx) (a b : Equiv.Perm (Fin 3)) : (M.image (pmr a)).image (pmr b) = M.image (pmr (a * b)) := by
  rw [image_image]; exact image_congr fun r _ => pmr_pmr b a r
lemma im_one (M : Finset Rx) : M.image (pmr 1) = M := by rw [show pmr 1 = id from funext pmr_one, image_id]
lemma im_back (M : Finset Rx) (a : Equiv.Perm (Fin 3)) : (M.image (pmr a⁻¹)).image (pmr a) = M := by rw [im_im, inv_mul_cancel, im_one]
lemma im_back' (M : Finset Rx) (a : Equiv.Perm (Fin 3)) : (M.image (pmr a)).image (pmr a⁻¹) = M := by rw [im_im, mul_inv_cancel, im_one]
lemma im_card (M : Finset Rx) (a : Equiv.Perm (Fin 3)) : (M.image (pmr a)).card = M.card := card_image_of_injective _ (pmr_inj a)

lemma isRx_pmr {r : Rx} (h : IsRx r) (s : Equiv.Perm (Fin 3)) : IsRx (pmr s r) := by
  obtain ⟨t, ht, rfl⟩ := perms_all s
  obtain ⟨i, hi, rfl⟩ := (isRx_iff r).1 h
  exact (isRx_iff _).2 ⟨_, pTab_lt t ht i hi, pTab_ok t ht i hi⟩
lemma isRx_im {N : Finset Rx} (h : ∀ r ∈ N, IsRx r) (s : Equiv.Perm (Fin 3)) : ∀ r ∈ N.image (pmr s), IsRx r := fun r hr => by
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hr; exact isRx_pmr (h a ha) s

lemma nb_perm {M : Finset Rx} (h : ¬ Bistable M) (s : Equiv.Perm (Fin 3)) : ¬ Bistable (M.image (pmr s)) := fun hb =>
  h (by have := hb.perm s⁻¹; rwa [im_back'] at this)

/-- The network contains, up to a permutation of the species, one of the 261 networks. -/
def HasB (N : Finset Rx) : Prop := ∃ L ∈ min2 ++ min3, ∃ s : Equiv.Perm (Fin 3), (netL L).image (pmr s) ⊆ N

lemma HasB.perm {N : Finset Rx} (h : HasB N) (s : Equiv.Perm (Fin 3)) : HasB (N.image (pmr s)) := by
  obtain ⟨L, hL, t, ht⟩ := h
  exact ⟨L, hL, t * s, by rw [← im_im]; exact image_subset_image ht⟩

/-! ## The excluded networks -/

theorem coneL_ok : ∀ R ∈ cones, ConeL notC R := by
  simp only [cones, List.forall_mem_cons]
  exact ⟨Q00_sound, Q01_sound, Q02_sound, Q03_sound, Q04_sound, Q05_sound, Q06_sound, Q07_sound, Q08_sound, Q09_sound, Q10_sound, Q11_sound, Q12_sound, Q13_sound, Q14_sound, Q15_sound, Q16_sound, Q17_sound, Q18_sound, Q19_sound, fun _ h => by simp at h⟩
theorem notC_chk : ∀ L ∈ notC, ltL L = true ∧ autChk L = true := by decide +kernel

/-- **The 243 networks with certificates in cones are not bistable.** -/
theorem not_bistable_notC {L : List ℕ} (hL : L ∈ notC) : ¬ Bistable (netL L) := by
  rintro ⟨k, u, d, x, y, hk, hu, hd, hx, hy, hxy, hfx, hfy, sx, sy⟩
  have lt := ltL_spec (notC_chk L hL).1
  have h := badS_of_states hk hu hd hx hfx hfy sx.det_neg sy.det_neg
  obtain ⟨l, hl, hB, h1 | ⟨e, ha, le, h2⟩⟩ := uncoincide (netL_isRx lt) (fun i => div_pos (hy i) (hx i))
    (fun h => hxy (funext fun i => ((div_eq_one_iff_eq (hx i).ne').1 (congrFun h i)).symm)) h
  swap
  · obtain ⟨j, hj⟩ := exists_ne e
    exact aut_of_chk lt (notC_chk L hL).2 ha le (fun h => h2 j hj (congrFun h j)) hB
  obtain ⟨s, l', hl', h1', a, b, c, hB'⟩ := sorted_of_badS hl h1 hB
  have la := Real.log_le_log (hl' _) a
  have lb := Real.log_le_log (hl' _) b
  have lc := Real.log_nonneg c
  obtain ⟨R, hR, x, y, z, hx, hy, hz, g0, g1, g2⟩ := geoC la lb lc
  set c : ℕ → ℝ := fun h => if h = 0 then x else if h = 1 then y else z with hc
  have hL' : ∀ i : Fin 3, l' i = lR R c i.val := fun i => by
    rw [← Real.exp_log (hl' i), lR]; congr 1
    fin_cases i <;> [exact g0; exact g1; exact g2]
  obtain ⟨c', c0, hb'⟩ := hB'.bad.push hL' h1' fun h => by simp only [hc]; split <;> [exact hx; (split <;> [exact hy; exact hz])]
  exact coneL_ok R hR L hL s c' c0 hb'

theorem notK_shape : ∀ L ∈ notK, L = [8, L.getD 1 0, L.getD 2 0] ∧ (rxi (L.getD 1 0)).1 = (1,1,0) ∧ (rxi (L.getD 1 0)).2.1 = 0 ∧ (rxi (L.getD 1 0)).2.2.1 = 0 ∧
    (((rxi (L.getD 2 0)).1 = (0,2,0) ∧ (rxi (L.getD 2 0)).2.2.1 ≤ 2) ∨
      ((rxi (L.getD 2 0)).1 = (0,1,1) ∧ (rxi (L.getD 2 0)).2.2.1 ≤ 1 ∧ (rxi (L.getD 2 0)).2.2.2 = 0 ∧ ((rxi (L.getD 1 0)).2.2.2 = 0 ∨ (rxi (L.getD 2 0)).2.1 = 0))) := by
  decide +kernel

/-- **The 36 networks of the cubic polynomial are not bistable.** -/
theorem not_bistable_notK {L : List ℕ} (hL : L ∈ notK) : ¬ Bistable (netL L) := by
  obtain ⟨e, a1, a2, a3, h⟩ := notK_shape L hL
  generalize L.getD 1 0 = i at *
  generalize L.getD 2 0 = j at *
  have n : netL L = {((1,0,0),(2,0,0)), rxi i, rxi j} := by
    rw [e, netL, List.map_cons, List.map_cons, List.map_cons, List.map_nil, show rxi 8 = ((1,0,0),(2,0,0)) by decide +kernel]; ext r; simp
  have ei : rxi i = ((1,1,0),(0,0,(rxi i).2.2.2)) := by
    generalize rxi i = r at *; obtain ⟨r1, r2, r3, r4⟩ := r; simp only at *; subst a1 a2 a3; rfl
  rw [n, ei]
  rcases h with ⟨b1, b2⟩ | ⟨b1, b2, b3, b4⟩
  · have ej : rxi j = ((0,2,0),((rxi j).2.1, (rxi j).2.2.1, (rxi j).2.2.2)) := by rw [← b1]
    rw [ej]; exact fam1 _ _ _ _ b2
  · have ej : rxi j = ((0,1,1),((rxi j).2.1, (rxi j).2.2.1, 0)) := by rw [← b1, ← b3]
    rw [ej]; exact fam2 _ _ _ b2 b4

def crZ (r s : Rx) : ℤ := ((co r.2 0 : ℤ) - co r.1 0) * ((co s.2 1 : ℤ) - co s.1 1) - ((co r.2 1 : ℤ) - co r.1 1) * ((co s.2 0 : ℤ) - co s.1 0)
theorem notF_shape : ∀ L ∈ notF, ltL L = true ∧ (∀ a ∈ L, co (rxi a).2 2 = co (rxi a).1 2 ∧ co (rxi a).1 2 = 0) ∧ ∀ a ∈ L, ∀ b ∈ L,
    (co (rxi a).1 0 = 2 → co (rxi b).1 0 = 1 ∧ co (rxi b).1 1 = 1 → crZ (rxi a) (rxi b) ≤ 0) ∧ (co (rxi a).1 0 = 2 → co (rxi b).1 1 = 2 → crZ (rxi a) (rxi b) = 0) ∧
      (co (rxi a).1 0 = 1 ∧ co (rxi a).1 1 = 1 → co (rxi b).1 1 = 2 → crZ (rxi a) (rxi b) ≤ 0) := by decide +kernel

/-- **The 26 networks of two species are not bistable.** -/
theorem not_bistable_notF {L : List ℕ} (hL : L ∈ notF) : ¬ Bistable (netL L) := by
  obtain ⟨lt, h1, h2⟩ := notF_shape L hL
  have cr : ∀ r s, crs r s 0 1 = (crZ r s : ℝ) := fun r s => by simp [crs, crZ, dl]
  refine flat (netL_isRx (ltL_spec lt)) (e := 2) (f := 0) (g := 1) (by decide) (by decide) (by decide) (fun r hr => ?_) (fun r hr => ?_) fun r hr s hs => ?_
  · obtain ⟨a, ha, rfl⟩ := mem_netL.1 hr; rw [dl, (h1 a ha).1, sub_self]
  · obtain ⟨a, ha, rfl⟩ := mem_netL.1 hr; exact (h1 a ha).2
  · obtain ⟨a, ha, rfl⟩ := mem_netL.1 hr
    obtain ⟨b, hb, rfl⟩ := mem_netL.1 hs
    obtain ⟨p, q, t⟩ := h2 a ha b hb
    rw [cr]
    exact ⟨fun x y => by exact_mod_cast p x y, fun x y => by exact_mod_cast q x y, fun x y => by exact_mod_cast t x y⟩

/-! ## The table -/

def subL (A L : List ℕ) : Bool := A.all fun i => L.any fun j => Nat.beq i j
def sameL (A L : List ℕ) : Bool := subL A L && subL L A
def oneL (L : List ℕ) : Bool := L.all fun a => L.all fun b => decide (size (rxi a).1 ≠ 2) || decide (size (rxi b).1 ≠ 2) || decide ((rxi a).1 = (rxi b).1)

lemma subL_spec {A L : List ℕ} (h : subL A L = true) : netL A ⊆ netL L := fun r hr => by
  obtain ⟨i, hi, rfl⟩ := mem_netL.1 hr
  obtain ⟨j, hj, e⟩ := List.any_eq_true.1 (List.all_eq_true.1 h i hi)
  exact mem_netL.2 ⟨i, by rw [Nat.eq_of_beq_eq_true e]; exact hj, rfl⟩
lemma sameL_spec {A L : List ℕ} (h : sameL A L = true) : netL A = netL L := by
  rw [sameL, Bool.and_eq_true] at h; exact Subset.antisymm (subL_spec h.1) (subL_spec h.2)

lemma oneL_spec {L : List ℕ} (lt : ∀ i ∈ L, i < 84) (h : oneL L = true) : ¬ Bistable (netL L) := by
  have key : ∃ c, ∀ r ∈ netL L, size r.1 = 2 → r.1 = c := by
    by_cases hx : ∃ r ∈ netL L, size r.1 = 2
    · obtain ⟨r, hr, h2⟩ := hx
      refine ⟨r.1, fun s hs h3 => ?_⟩
      obtain ⟨a, ha, rfl⟩ := mem_netL.1 hr
      obtain ⟨b, hb, rfl⟩ := mem_netL.1 hs
      have := List.all_eq_true.1 (List.all_eq_true.1 h b hb) a ha
      simpa [h2, h3] using this
    · push Not at hx; exact ⟨(0,0,0), fun r hr h3 => absurd h3 (hx r hr)⟩
  obtain ⟨c, hc⟩ := key
  exact not_bistable_of_one_source (netL_isRx lt) c hc

/-- Entry `(q, i)` of the table is right. -/
def tabChk (q i : ℕ) : Bool :=
  let L := atomL q ++ [i]
  let e := tab3.getD (84 * q + i) (0, 0, 0)
  let im := fun X : List (List ℕ) => Nat.blt e.2.1 X.length && Nat.blt e.2.2 6 && ltL (X.getD e.2.1 []) && sameL (imL e.2.2 (X.getD e.2.1 [])) L
  match e.1 with
  | 0 => subL [i] (atomL q) || oneL L
  | 1 => Nat.blt e.2.1 min2.length && Nat.blt e.2.2 6 && ltL (min2.getD e.2.1 []) && subL (imL e.2.2 (min2.getD e.2.1 [])) L
  | 2 => im min3b
  | 3 => im notC
  | 4 => im notK
  | _ => im notF
theorem tab_ok : ∀ q < 12, ∀ i < 84, tabChk q i = true := by decide +kernel

lemma getD_mem {X : List (List ℕ)} {j : ℕ} (h : Nat.blt j X.length = true) : X.getD j [] ∈ X := by
  rw [Nat.blt_eq] at h; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem _

lemma tab_spec {q i : ℕ} (hq : q < 12) (hi : i < 84) (hn : i ∉ atomL q) (hb : Bistable (netL (atomL q ++ [i]))) : HasB (netL (atomL q ++ [i])) := by
  have lt : ∀ j ∈ atomL q ++ [i], j < 84 := fun j hj => by
    rcases List.mem_append.1 hj with h | h
    · exact atomL_lt q j h
    · rw [List.mem_singleton.1 h]; exact hi
  have T := tab_ok q hq i hi
  unfold tabChk at T
  simp only at T
  generalize tab3.getD (84 * q + i) (0, 0, 0) = e at T
  obtain ⟨c, j, t⟩ := e
  have no : ∀ {X : List (List ℕ)}, (∀ L ∈ X, ¬ Bistable (netL L)) →
      (Nat.blt j X.length && Nat.blt t 6 && ltL (X.getD j []) && sameL (imL t (X.getD j [])) (atomL q ++ [i])) = true → False := fun hX h => by
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine nb_perm (hX _ (getD_mem h1)) (perms.getD t 1) ?_
    rw [netL_im (ltL_spec h3) (by simpa [Nat.blt_eq] using h2), sameL_spec h4]; exact hb
  match c, T with
  | 0, T =>
    exfalso
    rcases Bool.or_eq_true_iff.1 T with h | h
    · obtain ⟨k, hk, e⟩ := List.any_eq_true.1 (List.all_eq_true.1 h i (by simp))
      rw [← Nat.eq_of_beq_eq_true e] at hk; exact hn hk
    · exact oneL_spec lt h hb
  | 1, T =>
    simp only [Bool.and_eq_true] at T
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := T
    exact ⟨_, List.mem_append_left _ (getD_mem h1), perms.getD t 1, by rw [netL_im (ltL_spec h3) (by simpa [Nat.blt_eq] using h2)]; exact subL_spec h4⟩
  | 2, T =>
    simp only [Bool.and_eq_true] at T
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := T
    exact ⟨_, List.mem_append_right _ (List.mem_append_right _ (getD_mem h1)), perms.getD t 1, by
      rw [netL_im (ltL_spec h3) (by simpa [Nat.blt_eq] using h2), sameL_spec h4]⟩
  | 3, T => exact (no (fun L h => not_bistable_notC h) T).elim
  | 4, T => exact (no (fun L h => not_bistable_notK h) T).elim
  | (c + 5), T => exact (no (fun L h => not_bistable_notF h) T).elim

theorem two_lt : ∀ q < nAtoms, (atomL q).length = 2 → q < 22 := by decide +kernel

lemma has_of_atom {N : Finset Rx} (hN : ∀ r ∈ N, IsRx r) (hc : N.card ≤ 3) (h : Bistable N) {q : ℕ} (hq : q < nAtoms) (hs : atomN q ⊆ N) : HasB N := by
  have len : (atomN q).card = (atomL q).length := by rw [atomN_card, atom, List.length_map]; rfl
  have l2 : 2 ≤ (atomL q).length := by have := (two_table q hq).1; rwa [atom, List.length_map] at this
  have l3 := card_le_card hs
  rw [len] at l3
  rcases (by omega : (atomL q).length = 3 ∨ (atomL q).length = 2) with e | e
  · have eN : atomN q = N := eq_of_subset_of_card_le hs (by omega)
    rw [← eN] at h
    refine ⟨atomL q, List.mem_append_right _ (List.mem_append_left _ ?_), 1, by rw [im_one, netL_atomL, eN]⟩
    rw [min3a_eq]
    exact List.mem_map_of_mem (List.mem_filter.2 ⟨(bistable_iff hq).1 h, by simp [e]⟩)
  · have q22 := two_lt q hq e
    by_cases q12 : 12 ≤ q
    · refine ⟨atomL q, List.mem_append_left _ ?_, 1, by rw [im_one]; exact hs⟩
      rw [min2_eq]
      exact List.mem_map_of_mem (List.mem_range'_1.2 ⟨q12, by omega⟩)
    · have hne : atomN q ≠ N := fun eN => by
        have := (two_table q hq).2 (by rw [atom, List.length_map]; exact e)
        rcases this with h1 | h1
        · exact not_bistable_atoms h1 (eN ▸ h)
        · have := (List.mem_range'_1.1 h1).1; omega
      obtain ⟨r, hr, hr'⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hs, hne⟩)
      obtain ⟨i, hi, rfl⟩ := (isRx_iff r).1 (hN r hr)
      have hn : i ∉ atomL q := fun h => hr' (mem_netL.2 ⟨i, h, rfl⟩)
      have eN : netL (atomL q ++ [i]) = N := by
        refine eq_of_subset_of_card_le (fun r h => ?_) ?_
        · obtain ⟨j, hj, rfl⟩ := mem_netL.1 h
          rcases List.mem_append.1 hj with h | h
          · exact hs (mem_netL.2 ⟨j, h, rfl⟩)
          · rw [List.mem_singleton.1 h]; exact hr
        · have : (insert (rxi i) (atomN q)).card ≤ (netL (atomL q ++ [i])).card := card_le_card fun r h => by
            rcases mem_insert.1 h with rfl | h
            · exact mem_netL.2 ⟨i, by simp, rfl⟩
            · obtain ⟨j, hj, rfl⟩ := mem_netL.1 h; exact mem_netL.2 ⟨j, List.mem_append_left _ hj, rfl⟩
          rw [card_insert_of_notMem hr', len, e] at this; omega
      rw [← eN] at h ⊢
      exact tab_spec (by omega) hi hn h

/-- **Bistability with at most three reactions.**  Such a network is bistable if and only if it contains, up to a permutation of the species, one of the
10 networks of `min2` or one of the 251 networks of `min3`. -/
theorem bistable_three_iff {N : Finset Rx} (hN : ∀ r ∈ N, IsRx r) (hc : N.card ≤ 3) :
    Bistable N ↔ ∃ L ∈ min2 ++ min3, ∃ s : Equiv.Perm (Fin 3), (netL L).image (pmr s) ⊆ N := by
  constructor
  · intro h
    obtain ⟨q, hq, s, hs⟩ := hasAtom_iff.1 ((classification hN).1 h.ms)
    have := has_of_atom (isRx_im hN s⁻¹) (by rw [im_card]; exact hc) (h.perm s⁻¹) hq (by rw [← im_back' (atomN q) s]; exact image_subset_image hs)
    have := this.perm s
    rwa [im_back] at this
  · rintro ⟨L, hL, s, hs⟩
    rcases List.mem_append.1 hL with h | h
    · have := ((sb_min2 h).mono (M := N.image (pmr s⁻¹)) (by rw [← im_back' (netL L) s]; exact image_subset_image hs)).bistable.perm s
      rwa [im_back] at this
    · obtain ⟨a, b, c⟩ := min3_shape L h
      have : (netL L).image (pmr s) = N := eq_of_subset_of_card_le hs (by rw [im_card, netL_card (ltL_spec c) b, a]; exact hc)
      exact this ▸ (bist_min3 h).perm s

/-- **Adding any number of reactions to one of the ten bistable networks with two reactions keeps the bistability.** -/
theorem bistable_of_min2 {N : Finset Rx} {L : List ℕ} (hL : L ∈ min2) (s : Equiv.Perm (Fin 3)) (hs : (netL L).image (pmr s) ⊆ N) : Bistable N := by
  have := ((sb_min2 hL).mono (M := N.image (pmr s⁻¹)) (by rw [← im_back' (netL L) s]; exact image_subset_image hs)).bistable.perm s
  rwa [im_back] at this

/-! ## Minimality and number -/

/-- No network of `min3` contains a permuted copy of one of `min2`. -/
theorem min3_free : (min3.all fun L => min2.all fun A => (List.range 6).all fun t => !(subL (imL t A) L)) = true := by decide +kernel

lemma subL_iff {A L : List ℕ} (ha : ∀ i ∈ A, i < 84) (hl : ∀ i ∈ L, i < 84) (h : netL A ⊆ netL L) : subL A L = true := by
  refine List.all_eq_true.2 fun i hi => List.any_eq_true.2 ?_
  obtain ⟨j, hj, e⟩ := mem_netL.1 (h (mem_netL.2 ⟨i, hi, rfl⟩))
  exact ⟨j, hj, by rw [rxi_inj (hl j hj) (ha i hi) e]; exact Nat.beq_refl i⟩

/-- **The minimal bistable networks with three reactions are exactly the 251 of `min3`**, up to a permutation of the species. -/
theorem minimal_three_iff {N : Finset Rx} (hN : ∀ r ∈ N, IsRx r) (hc : N.card = 3) :
    (Bistable N ∧ ∀ N' ⊂ N, ¬ Bistable N') ↔ ∃ L ∈ min3, ∃ s : Equiv.Perm (Fin 3), (netL L).image (pmr s) = N := by
  constructor
  · rintro ⟨h, hm⟩
    obtain ⟨L, hL, s, hs⟩ := (bistable_three_iff hN hc.le).1 h
    rcases List.mem_append.1 hL with h1 | h1
    · exfalso
      obtain ⟨a, b, c⟩ := min2_shape L h1
      refine hm _ (Finset.ssubset_iff_subset_ne.2 ⟨hs, fun e => ?_⟩) ((sb_min2 h1).bistable.perm s)
      have := congrArg card e
      rw [im_card, netL_card (ltL_spec c) b, a, hc] at this; omega
    · obtain ⟨a, b, c⟩ := min3_shape L h1
      exact ⟨L, h1, s, eq_of_subset_of_card_le hs (by rw [im_card, netL_card (ltL_spec c) b, a, hc])⟩
  · rintro ⟨L, hL, s, rfl⟩
    refine ⟨(bist_min3 hL).perm s, fun N' hs hb => ?_⟩
    have c2 : N'.card ≤ 2 := by have := card_lt_card hs; omega
    obtain ⟨q, hq, s', rfl⟩ := (bistable_two_iff (fun r hr => hN r (hs.1 hr)) c2).1 hb
    have hA : atomL q ∈ min2 := by rw [min2_eq]; exact List.mem_map_of_mem hq
    obtain ⟨-, -, lt⟩ := min3_shape L hL
    have h1 : (netL (atomL q)).image (pmr (s' * s⁻¹)) ⊆ netL L := by
      rw [← im_im, netL_atomL, ← im_back' (netL L) s]; exact image_subset_image hs.1
    obtain ⟨t, ht, e⟩ := perms_all (s' * s⁻¹)
    rw [← e, netL_im (atomL_lt q) ht] at h1
    have h2 := subL_iff (imL_lt (atomL_lt q) ht) (ltL_spec lt) h1
    have h3 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 min3_free L hL) _ hA) t (List.mem_range.2 ht)
    rw [h2] at h3; exact absurd h3 (by decide)

/-- There are 251, of which 78 are atoms and 173 are not. -/
theorem min3_count : min3.length = 251 ∧ min3a.length = 78 ∧ min3b.length = 173 ∧ min2.length = 10 := by decide +kernel

theorem min3_masks : ((List.range 251).all fun a => fN 0 fun _ => (List.range 6).all fun t => (List.range 251).all fun b =>
    Nat.beq a b || !(Nat.beq (netM (imL t (min3.getD a []))) (netM (min3.getD b [])))) = true := by decide +kernel

/-- **No two of the 251 networks are equivalent.** -/
theorem min3_distinct {a b : ℕ} (ha : a < 251) (hb : b < 251) (s : Equiv.Perm (Fin 3)) (h : (netL (min3.getD a [])).image (pmr s) = netL (min3.getD b [])) : a = b := by
  have mem : ∀ a < 251, min3.getD a [] ∈ min3 := fun a ha => getD_mem (by rw [min3_count.1, Nat.blt_eq]; exact ha)
  obtain ⟨-, -, la⟩ := min3_shape _ (mem a ha)
  obtain ⟨-, -, lb⟩ := min3_shape _ (mem b hb)
  obtain ⟨t, ht, rfl⟩ := perms_all s
  rw [netL_im (ltL_spec la) ht] at h
  have T := List.all_eq_true.1 min3_masks a (List.mem_range.2 ha)
  rw [fN_eq] at T
  have T := List.all_eq_true.1 (List.all_eq_true.1 T t (List.mem_range.2 ht)) b (List.mem_range.2 hb)
  have e : netM (imL t (min3.getD a [])) = netM (min3.getD b []) := by
    have l1 := imL_lt (ltL_spec la) ht
    have l2 := ltL_spec lb
    refine Nat.eq_of_testBit_eq fun i => Bool.eq_iff_iff.2 ?_
    rw [netM_bit, netM_bit]
    constructor
    · intro hi
      obtain ⟨j, hj, e⟩ := mem_netL.1 (h ▸ mem_netL.2 ⟨i, hi, rfl⟩)
      rwa [← rxi_inj (l2 j hj) (l1 i hi) e]
    · intro hi
      obtain ⟨j, hj, e⟩ := mem_netL.1 (h.symm ▸ mem_netL.2 ⟨i, hi, rfl⟩)
      rwa [← rxi_inj (l1 j hj) (l2 i hi) e]
  rw [e, Nat.beq_refl] at T
  simpa [Nat.beq_eq] using T

end CSTR3

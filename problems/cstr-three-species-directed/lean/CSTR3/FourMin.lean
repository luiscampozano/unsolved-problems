import CSTR3.Three
import CSTR3.FourBase

/-! # A checked network of four reactions is a minimal bistable network -/

set_option maxRecDepth 1000000

namespace CSTR3

open KB Finset

/-- A checked network with a witness is a minimal bistable network. -/
theorem minimal_of_chk4 {bad : List ℕ} (hbad : bad23 = bad) {w : W3} (hw : w.OK) (h : chk4 bad (w.L.map Prod.fst) = true) :
    Bistable (netL (w.L.map Prod.fst)) ∧ ∀ N' ⊂ netL (w.L.map Prod.fst), ¬ Bistable N' := by
  subst hbad
  refine ⟨bistable_of_w3 hw, fun N' hs hb => ?_⟩
  simp only [chk4, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩ := h
  set L := w.L.map Prod.fst
  have lt := ltL_spec h3
  have c4 : (netL L).card = 4 := by rw [netL_card lt (of_decide_eq_true h2)]; exact Nat.eq_of_beq_eq_true h1
  have c3 : N'.card ≤ 3 := by have := card_lt_card hs; omega
  obtain ⟨A, hA, s, hA'⟩ := (bistable_three_iff (fun r hr => netL_isRx lt r (hs.1 hr)) c3).1 hb
  have ltA : ∀ i ∈ A, i < 84 := by
    rcases List.mem_append.1 hA with h | h
    · exact ltL_spec (min2_shape A h).2.2
    · exact ltL_spec (min3_shape A h).2.2
  obtain ⟨t, ht, rfl⟩ := perms_all s
  rw [netL_im ltA ht] at hA'
  have sub := netM_sub (imL_lt ltA ht) lt (hA'.trans hs.1)
  have := List.all_eq_true.1 h4 (netM (imL t A)) (List.mem_flatMap.2 ⟨A, hA, List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩⟩)
  rw [sub, Nat.beq_refl] at this; exact absurd this (by decide)

/-- Two lists with the smallest masks of their classes and equivalent networks have the same mask. -/
lemma mask_eq_of_equiv {A B : List ℕ} {bad : List ℕ} (ha : chk4 bad A = true) (hb : chk4 bad B = true) (s : Equiv.Perm (Fin 3))
    (h : (netL A).image (pmr s) = netL B) : netM A = netM B := by
  simp only [chk4, Bool.and_eq_true] at ha hb
  obtain ⟨⟨-, la⟩, ma⟩ := (⟨⟨trivial, ha.1.1.2⟩, ha.2⟩ : (True ∧ ltL A = true) ∧ _)
  obtain ⟨⟨-, lb⟩, mb⟩ := (⟨⟨trivial, hb.1.1.2⟩, hb.2⟩ : (True ∧ ltL B = true) ∧ _)
  have same : ∀ {X Y : List ℕ}, (∀ i ∈ X, i < 84) → (∀ i ∈ Y, i < 84) → netL X = netL Y → netM X = netM Y := fun hx hy e => by
    have a := netM_sub hx hy e.le
    have b := netM_sub hy hx e.ge
    have c : ∀ m n : ℕ, Nat.land m n = Nat.land n m := Nat.land_comm
    rw [c] at b; exact a.symm.trans b
  have key : ∀ {X Y : List ℕ}, ltL X = true → ltL Y = true → (List.all (List.range 6) fun t => Nat.ble (netM X) (netM (imL t X))) = true →
      ∀ s : Equiv.Perm (Fin 3), (netL X).image (pmr s) = netL Y → netM X ≤ netM Y := fun lx ly mx s e => by
    obtain ⟨t, ht, rfl⟩ := perms_all s
    rw [netL_im (ltL_spec lx) ht] at e
    rw [← same (imL_lt (ltL_spec lx) ht) (ltL_spec ly) e]
    exact Nat.le_of_ble_eq_true (List.all_eq_true.1 mx t (List.mem_range.2 ht))
  refine le_antisymm (key la lb ma s h) (key lb la mb s⁻¹ ?_)
  rw [← h, im_back']

end CSTR3

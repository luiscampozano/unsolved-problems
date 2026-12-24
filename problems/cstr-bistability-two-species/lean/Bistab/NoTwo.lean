import Bistab.Cubic
import CSTR.DirFamilies

/-!
# Families of networks that are not bistable

`NB R`: no network with reactions in the list `R` is bistable.  The hypotheses are linear in the constants and are checked
reaction by reaction.
-/

namespace Bistab

/-- No network whose reactions belong to `R` is bistable. -/
def NB (R : List Rx) : Prop := ∀ rx : List Rx, (∀ e ∈ rx, e ∈ dirs) → (∀ e ∈ rx, e ∈ R) → ¬ Bistable rx

/-! ### Names of the coefficients, reaction by reaction -/
def cA := w1 (1, 0)
def cL := w2 (1, 0)
def cB := w1 (0, 1)
def cG := w2 (0, 1)
/-- `-C` -/
def cC := w1 (2, 0)
def cH := w2 (2, 0)
/-- `-S` -/
def cS := w1 (1, 1)
def cI := w2 (1, 1)
def cE := w1 (0, 2)
/-- `-Q` -/
def cQ := w2 (0, 2)

/-- `y²` does not appear. -/
def Nrm (R : List Rx) : Prop := ∀ e ∈ R, cE e = 0 ∧ cQ e = 0
instance (R : List Rx) : Decidable (Nrm R) := by unfold Nrm; infer_instance

section
variable {R rx : List Rx} {k : Rx → ℝ} (hk : ∀ e ∈ rx, 0 < k e) (hR : ∀ e ∈ rx, e ∈ R)
include hR

lemma lc0 {w : Rx → ℤ} (h : ∀ e ∈ R, w e = 0) : lc rx k w = 0 := by
  refine List.sum_eq_zero fun t ht => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 ht
  simp [h e (hR e he)]

include hk

lemma lc2 (α β : ℤ) (v w : Rx → ℤ) (h : ∀ e ∈ R, 0 ≤ α * v e + β * w e) : 0 ≤ (α : ℝ) * lc rx k v + (β : ℝ) * lc rx k w :=
  lc_eq hk fun e he => h e (hR e he)

end

/-- The two states of the normal form. -/
lemma two_of {R rx : List Rx} (hn : Nrm R) (hd : ∀ e ∈ rx, e ∈ dirs) (hR : ∀ e ∈ rx, e ∈ R) (h : Bistable rx) :
    ∃ (k : Rx → ℝ) (a b d1 d2 x y X Y : ℝ), (∀ e ∈ rx, 0 < k e) ∧ 0 < d1 ∧ 0 < d2 ∧
      Two a (lc rx k cA - d1) (lc rx k cB) (-lc rx k cC) (-lc rx k cS) 0 b (lc rx k cL) (lc rx k cG - d2) (lc rx k cH) (lc rx k cI) 0 x y X Y := by
  obtain ⟨k, u1, u2, d1, d2, x, y, X, Y, hk, h1, h2, h3, h4, hne, s, s'⟩ := h
  have t := stable_two hd hk h1 h2 hne s s'
  rw [show lc rx k (w1 (0, 2)) = 0 from lc0 hR fun e he => (hn e he).1,
    show lc rx k (w2 (0, 2)) = 0 from lc0 hR fun e he => (hn e he).2, neg_zero] at t
  exact ⟨k, _, _, d1, d2, x, y, X, Y, hk, h3, h4, t⟩

/-- **K1**, first form: `S = I ≥ 0`, `H ≤ C`. -/
theorem NB_K1a {R : List Rx} (hn : Nrm R) (h : ∀ e ∈ R, cS e + cI e = 0 ∧ 0 ≤ cI e ∧ cH e + cC e ≤ 0) : NB R := by
  intro rx hd hR hb
  obtain ⟨k, a, b, d1, d2, x, y, X, Y, hk, -, -, t⟩ := two_of hn hd hR hb
  have i1 := lc2 hk hR 1 1 cS cI fun e he => by linarith [(h e he).1]
  have i2 := lc2 hk hR (-1) (-1) cS cI fun e he => by linarith [(h e he).1]
  have i3 := lc2 hk hR 1 0 cI cI fun e he => by linarith [(h e he).2.1]
  have i4 := lc2 hk hR (-1) (-1) cH cC fun e he => by linarith [(h e he).2.2]
  push_cast at i1 i2 i3 i4
  have e1 : -lc rx k cS = lc rx k cI := by linarith
  rw [e1] at t
  exact K1 t (by nlinarith [mul_nonneg i3 i4])

/-- **K1**, second form: `H = 0`, `I ≥ 0`. -/
theorem NB_K1b {R : List Rx} (hn : Nrm R) (h : ∀ e ∈ R, cH e = 0 ∧ 0 ≤ cI e) : NB R := by
  intro rx hd hR hb
  obtain ⟨k, a, b, d1, d2, x, y, X, Y, hk, -, -, t⟩ := two_of hn hd hR hb
  have i3 := lc2 hk hR 1 0 cI cI fun e he => by linarith [(h e he).2]
  push_cast at i3
  rw [lc0 hR fun e he => (h e he).1] at t
  exact K1 t (by have := mul_nonneg t.C0 (by linarith : 0 ≤ lc rx k cI); linarith)

/-- **K1**, third form: `H = C = 0`. -/
theorem NB_K1c {R : List Rx} (hn : Nrm R) (h : ∀ e ∈ R, cH e = 0 ∧ cC e = 0) : NB R := by
  intro rx hd hR hb
  obtain ⟨k, a, b, d1, d2, x, y, X, Y, hk, -, -, t⟩ := two_of hn hd hR hb
  rw [lc0 hR fun e he => (h e he).1, lc0 hR fun e he => (h e he).2] at t
  exact K1 t (by simp)

/-- `S ≥ 0` or `L ≤ -A`. -/
def SLA (R : List Rx) : Prop := (∀ e ∈ R, cS e ≤ 0) ∨ ∀ e ∈ R, cL e + cA e ≤ 0
instance (R : List Rx) : Decidable (SLA R) := by unfold SLA; infer_instance

lemma sla {R rx : List Rx} {k : Rx → ℝ} (hk : ∀ e ∈ rx, 0 < k e) (hR : ∀ e ∈ rx, e ∈ R) (h : SLA R) {d1 : ℝ} (hd : 0 < d1) :
    0 ≤ -lc rx k cS ∨ lc rx k cL ≤ -(lc rx k cA - d1) := by
  rcases h with h | h
  · have := lc2 hk hR (-1) 0 cS cS fun e he => by linarith [h e he]
    push_cast at this; left; linarith
  · have := lc2 hk hR (-1) (-1) cL cA fun e he => by linarith [h e he]
    push_cast at this; right; linarith

/-- **K2.** -/
theorem NB_K2 {R : List Rx} (hn : Nrm R) (h : ∀ e ∈ R, cH e = 0 ∧ cA e ≤ 0 ∧ cI e + cS e ≤ 0) (hs : SLA R) : NB R := by
  intro rx hd hR hb
  obtain ⟨k, a, b, d1, d2, x, y, X, Y, hk, h1, -, t⟩ := two_of hn hd hR hb
  have i1 := lc2 hk hR (-1) 0 cA cA fun e he => by linarith [(h e he).2.1]
  have i2 := lc2 hk hR (-1) (-1) cI cS fun e he => by linarith [(h e he).2.2]
  push_cast at i1 i2
  rw [lc0 hR fun e he => (h e he).1] at t
  exact K2 t (by linarith) (by linarith) (sla hk hR hs h1)

/-- **K3.** -/
theorem NB_K3 {R : List Rx} (hn : Nrm R) (h : ∀ e ∈ R, cH e = 0 ∧ cL e = 0 ∧ cI e + cS e = 0) : NB R := by
  intro rx hd hR hb
  obtain ⟨k, a, b, d1, d2, x, y, X, Y, hk, -, -, t⟩ := two_of hn hd hR hb
  have i1 := lc2 hk hR 1 1 cI cS fun e he => by linarith [(h e he).2.2]
  have i2 := lc2 hk hR (-1) (-1) cI cS fun e he => by linarith [(h e he).2.2]
  push_cast at i1 i2
  rw [lc0 hR fun e he => (h e he).1, lc0 hR fun e he => (h e he).2.1, show -lc rx k cS = lc rx k cI by linarith] at t
  exact K3 t

/-- `G ≤ 0` and `B H ≤ -C G`: either `B ≤ -2 G` and `2 H ≤ C`, or `B ≤ -G` and `H ≤ C`. -/
def BHC (R : List Rx) : Prop := (∀ e ∈ R, cG e ≤ 0) ∧
  ((∀ e ∈ R, cB e + 2 * cG e ≤ 0 ∧ 2 * cH e + cC e ≤ 0) ∨ ∀ e ∈ R, cB e + cG e ≤ 0 ∧ cH e + cC e ≤ 0)
instance (R : List Rx) : Decidable (BHC R) := by unfold BHC; infer_instance

lemma bhc {R rx : List Rx} {k : Rx → ℝ} (hk : ∀ e ∈ rx, 0 < k e) (hR : ∀ e ∈ rx, e ∈ R) (h : BHC R) {d2 : ℝ} (hd : 0 < d2)
    (_hB : 0 ≤ lc rx k cB) (hC : 0 ≤ -lc rx k cC) (hH : 0 ≤ lc rx k cH) :
    lc rx k cG - d2 < 0 ∧ lc rx k cB * lc rx k cH + -lc rx k cC * (lc rx k cG - d2) ≤ 0 := by
  have i0 := lc2 hk hR (-1) 0 cG cG fun e he => by linarith [h.1 e he]
  push_cast at i0
  refine ⟨by linarith, ?_⟩
  rcases h.2 with h | h
  · have i1 := lc2 hk hR (-1) (-2) cB cG fun e he => by linarith [(h e he).1]
    have i2 := lc2 hk hR (-2) (-1) cH cC fun e he => by linarith [(h e he).2]
    push_cast at i1 i2
    nlinarith [mul_nonneg hH i1, mul_nonneg (by linarith : (0 : ℝ) ≤ -lc rx k cG) i2, mul_nonneg hC hd.le]
  · have i1 := lc2 hk hR (-1) (-1) cB cG fun e he => by linarith [(h e he).1]
    have i2 := lc2 hk hR (-1) (-1) cH cC fun e he => by linarith [(h e he).2]
    push_cast at i1 i2
    nlinarith [mul_nonneg hH i1, mul_nonneg (by linarith : (0 : ℝ) ≤ -lc rx k cG) i2, mul_nonneg hC hd.le]

/-- **K4.** -/
theorem NB_K4 {R : List Rx} (hn : Nrm R) (h : ∀ e ∈ R, cA e ≤ 0 ∧ cI e + cS e ≤ 0) (hs : SLA R)
    (hB : (∀ e ∈ R, cB e = 0) ∨ BHC R) : NB R := by
  intro rx hd hR hb
  obtain ⟨k, a, b, d1, d2, x, y, X, Y, hk, h1, h2, t⟩ := two_of hn hd hR hb
  have i1 := lc2 hk hR (-1) 0 cA cA fun e he => by linarith [(h e he).1]
  have i2 := lc2 hk hR (-1) (-1) cI cS fun e he => by linarith [(h e he).2]
  push_cast at i1 i2
  refine K4 t (by linarith) (by linarith) (sla hk hR hs h1) ?_
  rcases hB with hB | hB
  · exact Or.inl (lc0 hR hB)
  · exact Or.inr (bhc hk hR hB h2 t.B0 t.C0 t.H0)

/-- **K5.** -/
theorem NB_K5 {R : List Rx} (hn : Nrm R) (h : ∀ e ∈ R, 0 ≤ cI e ∧ cI e + cS e ≤ 0) (hB : BHC R) : NB R := by
  intro rx hd hR hb
  obtain ⟨k, a, b, d1, d2, x, y, X, Y, hk, -, h2, t⟩ := two_of hn hd hR hb
  have i1 := lc2 hk hR 1 0 cI cI fun e he => by linarith [(h e he).1]
  have i2 := lc2 hk hR (-1) (-1) cI cS fun e he => by linarith [(h e he).2]
  push_cast at i1 i2
  exact K5 t (by linarith) (by linarith) (bhc hk hR hB h2 t.B0 t.C0 t.H0).2

/-- **K6.** -/
theorem NB_K6 {R : List Rx} (hn : Nrm R) (h : ∀ e ∈ R, cL e = 0 ∧ cI e + cS e = 0 ∧ cH e + cC e ≤ 0) (hB : BHC R) : NB R := by
  intro rx hd hR hb
  obtain ⟨k, a, b, d1, d2, x, y, X, Y, hk, -, h2, t⟩ := two_of hn hd hR hb
  have i1 := lc2 hk hR 1 1 cI cS fun e he => by linarith [(h e he).2.1]
  have i2 := lc2 hk hR (-1) (-1) cI cS fun e he => by linarith [(h e he).2.1]
  have i3 := lc2 hk hR (-1) (-1) cH cC fun e he => by linarith [(h e he).2.2]
  push_cast at i1 i2 i3
  obtain ⟨b1, b2⟩ := bhc hk hR hB h2 t.B0 t.C0 t.H0
  rw [lc0 hR fun e he => (h e he).1, show -lc rx k cS = lc rx k cI by linarith] at t
  exact K6 t (by linarith) b1 b2

/-- **K7.** Reactions with a bimolecular source keep the number of molecules. -/
theorem NB_K7 {R : List Rx} (h : ∀ e ∈ R, cC e + cH e = 0 ∧ cS e + cI e = 0 ∧ cE e + cQ e = 0) : NB R := by
  rintro rx hd hR ⟨k, u1, u2, d1, d2, x, y, X, Y, hk, h1, h2, h3, h4, hne, s, s'⟩
  have t := stable_two hd hk h1 h2 hne s s'
  have E : ∀ v w : Rx → ℤ, (∀ e ∈ R, v e + w e = 0) → -lc rx k v = lc rx k w := fun v w h => by
    have i1 := lc2 hk hR 1 1 v w fun e he => by linarith [h e he]
    have i2 := lc2 hk hR (-1) (-1) v w fun e he => by linarith [h e he]
    push_cast at i1 i2; linarith
  have e1 : -lc rx k (w1 (2, 0)) = lc rx k (w2 (2, 0)) := E cC cH fun e he => (h e he).1
  have e2 : -lc rx k (w1 (1, 1)) = lc rx k (w2 (1, 1)) := E cS cI fun e he => (h e he).2.1
  have e3 : -lc rx k (w2 (0, 2)) = lc rx k (w1 (0, 2)) := E cQ cE fun e he => by linarith [(h e he).2.2]
  rw [e1, e2, e3] at t
  exact K7 t

/-! ### Sets with at most one steady state (weights of the previous work) -/

open CSTR.TwoTanks in
/-- A complex as a vector, as in the previous work. -/
def vec (a : ℕ × ℕ) : Cx := ![a.1, a.2]

open CSTR.TwoTanks in
lemma field_eq (rx : List Rx) (k : Rx → ℝ) (u d z : Fin 2 → ℝ) (i : Fin 2) :
    CSTR.F.field (fun ρ : Fin rx.length => vec rx[ρ].1) (fun ρ => vec rx[ρ].2) (fun ρ => k rx[ρ]) u d z i =
      u i - d i * z i + (rx.map fun e => k e * CSTR.F.mono z (vec e.1) * ((vec e.2 i : ℝ) - vec e.1 i)).sum := by
  rw [CSTR.F.field, ← Fin.sum_univ_fun_getElem]; rfl

open CSTR.TwoTanks in
/-- If the previous work gives weights for `R`, there is at most one steady state, hence no bistability. -/
theorem NB_W {R : List Rx} {D : List (Cx × Cx)} (hW : HasWeights D) (h : ∀ e ∈ R, (vec e.1, vec e.2) ∈ D) : NB R := by
  rintro rx hd hR ⟨k, u1, u2, d1, d2, x, y, X, Y, hk, h1, h2, h3, h4, hne, ⟨x0, y0, ex, ey, -, -⟩, ⟨X0, Y0, eX, eY, -, -⟩⟩
  have F : ∀ x y : ℝ, f1 rx k u1 d1 x y = 0 → f2 rx k u2 d2 x y = 0 → ∀ i,
      CSTR.F.field (fun ρ : Fin rx.length => vec rx[ρ].1) (fun ρ => vec rx[ρ].2) (fun ρ => k rx[ρ]) ![u1, u2] ![d1, d2] ![x, y] i = 0 := by
    intro x y ex ey
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [field_eq, ← ex, f1, tot]
      simp [mono_two, vec, mo, g1, mul_assoc]
    · rw [field_eq, ← ey, f2, tot]
      simp [mono_two, vec, mo, g2, mul_assoc]
  have e := unique_of_weights hW (a := fun ρ : Fin rx.length => vec rx[ρ].1) (b := fun ρ => vec rx[ρ].2) (k := fun ρ => k rx[ρ])
    (u := ![u1, u2]) (d := ![d1, d2]) (x := ![x, y]) (y := ![X, Y])
    (fun ρ => h _ (hR _ (List.getElem_mem ρ.2))) (fun ρ => (hk _ (List.getElem_mem ρ.2)).le)
    (Fin.forall_fin_two.2 ⟨h1, h2⟩) (Fin.forall_fin_two.2 ⟨h3, h4⟩) (Fin.forall_fin_two.2 ⟨x0, y0⟩) (Fin.forall_fin_two.2 ⟨X0, Y0⟩)
    (F x y ex ey) (F X Y eX eY)
  exact hne (by rw [show x = X from congrFun e 0, show y = Y from congrFun e 1])

end Bistab

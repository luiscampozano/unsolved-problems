import CSTR3.CertSound
import CSTR3.AtomData
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# One stratum: no network without an atom has two steady states there
-/

namespace CSTR3

/-- The reactions of atom number `q`. -/
def atom (q : ℕ) : List Rx := ((List.range 84).filter fun i => (getM atomsP q).testBit i).map rxi

/-- `N` contains an atom, up to a permutation of the species (**containment by reactions**). -/
def HasAtom (N : Finset Rx) : Prop := ∃ q < nAtoms, ∃ s : Equiv.Perm (Fin 3), ∀ r ∈ atom q, pmr s r ∈ N

/-- `∀ x ∈ [b, b + 2^d), f x`, by halves. -/
def allR (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, b => f b
  | d + 1, b => allR f d b && allR f d (b + 2 ^ d)

lemma allR_spec (f : ℕ → Bool) : ∀ d b, allR f d b = true → ∀ x, b ≤ x → x < b + 2 ^ d → f x = true := by
  intro d
  induction d with
  | zero => intro b h x h1 h2; rw [show x = b by simp at h2; omega]; exact h
  | succ d ih =>
    intro b h x h1 h2
    simp only [allR, Bool.and_eq_true] at h
    rw [pow_succ] at h2
    rcases lt_or_ge x (b + 2 ^ d) with h3 | h3
    · exact ih b h.1 x h1 h3
    · exact ih _ h.2 x h3 (by omega)

/-- Image `a` contains the permuted reaction of every reaction of its atom. -/
def imgChk (a : ℕ) : Bool :=
  !Nat.blt a nImgs || (Nat.blt (a / 6) nAtoms && fN (getM atomsP (a / 6)) fun x => fN (getM imgP a) fun y =>
    (List.range 84).all fun r => !x.testBit r || y.testBit (nthD (pTab.getD (a % 6) []) r))

theorem img_ok : allR imgChk 13 0 = true := by decide +kernel

theorem pTab_ok : ∀ s < 6, ∀ r < 84, rxi (nthD (pTab.getD s []) r) = pmr (perms.getD s 1) (rxi r) := by decide +kernel

lemma hasAtom_of_img {N : Finset Rx} {a : ℕ} (ha : a < nImgs)
    (h : ∀ i, (getM imgP a).testBit i = true → i < 84 ∧ rxi i ∈ N) : HasAtom N := by
  have h1 := allR_spec _ _ _ img_ok a (Nat.zero_le _) (lt_of_lt_of_le ha (by norm_num [nImgs]))
  simp only [imgChk, fN_eq, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, List.all_eq_true, List.mem_range] at h1
  rcases h1 with h1 | ⟨h1, h2⟩
  · exact absurd (by simpa [Nat.blt_eq] using ha) (by simp [h1])
  · refine ⟨a / 6, by simpa [Nat.blt_eq] using h1, perms.getD (a % 6) 1, fun r hr => ?_⟩
    simp only [atom, List.mem_map, List.mem_filter, List.mem_range] at hr
    obtain ⟨i, ⟨hi, hb⟩, rfl⟩ := hr
    rw [← pTab_ok _ (Nat.mod_lt _ (by norm_num)) i hi]
    refine (h _ ?_).2
    have := h2 i hi
    simpa [hb] using this

lemma getM_lt {A a i : ℕ} (h : (getM A a).testBit i = true) : i < 84 := by
  unfold getM at h
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_two_pow_sub_one] at h
  simpa using h.2

/-- Logarithms of the ratios are a positive combination of three integer rays (`(0,0,0)`: not used). -/
def RP (R : Fin 3 → Fin 3 → ℤ) (l : Fin 3 → ℝ) : Prop :=
  ∃ c : Fin 3 → ℝ, (∀ j, 0 < c j) ∧ ∀ i, Real.log (l i) = c 0 * R 0 i + c 1 * R 1 i + c 2 * R 2 i

/-- What is proved for each stratum. -/
def Good (R : Fin 3 → Fin 3 → ℤ) : Prop :=
  ∀ (N : Finset Rx) (l : Fin 3 → ℝ), (∀ r ∈ N, IsRx r) → ¬ HasAtom N → (∀ i, 0 < l i) → RP R l → ¬ Two N l

def Str.Ray (st : Str) (R : Fin 3 → Fin 3 → ℤ) : Prop :=
  ∀ i, ((st.e i).1 : ℤ) = st.o.1 + R 0 i ∧ ((st.e i).2.1 : ℤ) = st.o.2.1 + R 1 i ∧ ((st.e i).2.2 : ℤ) = st.o.2.2 + R 2 i
instance (st : Str) (R : Fin 3 → Fin 3 → ℤ) : Decidable (st.Ray R) := by unfold Str.Ray; infer_instance

theorem good_of {st : Str} {R : Fin 3 → Fin 3 → ℤ} {certs : List Cert} {code fuel : ℕ} (hR : st.Ray R) (hst : st.OK)
    (hc : (certs.all fun c => chkCert st c) = true)
    (ht : (run imgP nImgs (certs.map Cert.S) fuel code 0 0).isSome = true) : Good R := by
  intro N l hN hno hl ⟨c, c0, hlog⟩
  obtain ⟨S, hS, hcov⟩ := run_sound (P := fun i => i < 84 ∧ rxi i ∈ N) (fun a ha h => hno (hasAtom_of_img ha h)) fuel code 0 0
    (by simp) (by simp) (by intro h; rw [h] at ht; simp at ht)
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
  · obtain ⟨i, hi, rfl⟩ := (isRx_iff r).1 (hN r hr)
    exact ⟨i, hi, hcov i hi ⟨hi, hr⟩, rfl⟩

end CSTR3

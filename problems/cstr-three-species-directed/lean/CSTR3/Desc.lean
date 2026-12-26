import CSTR3.MidC
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Networks with reactants `A`, `A+B`, `2B`, `B+C`: a polynomial in the concentration of `B`

For a fixed concentration `b` of `B` the balances are linear in the other two, `G(b) (1, a, c) = 0`.  At a steady state `p = det G` vanishes and
`p' = -det (J - D)`, so two stable states are two positive roots with `p' > 0`.  If the coefficients of `p` have at most two changes of sign this is impossible.
-/

namespace CSTR3.Desc

open KB Mid
open Finset

/-! ## Signs -/

/-- The signs of `c 0, …, c 4`, multiplied by `τ`, are `≤ 0` before `m`, `≥ 0` from `m` to `n`, and `≤ 0` from `n` on. -/
def Two (c : ℕ → ℝ) : Prop := ∃ (τ : ℝ) (m n : ℕ), (τ = 1 ∨ τ = -1) ∧ m ≤ n ∧
  ∀ i < 5, (i < m → τ * c i ≤ 0) ∧ (m ≤ i → i < n → 0 ≤ τ * c i) ∧ (n ≤ i → τ * c i ≤ 0)

def pol (c : ℕ → ℝ) (t : ℝ) : ℝ := ∑ i ∈ range 5, c i * t ^ i
def pol' (c : ℕ → ℝ) (t : ℝ) : ℝ := c 1 + 2 * c 2 * t + 3 * c 3 * t ^ 2 + 4 * c 4 * t ^ 3

lemma pol_deriv (c : ℕ → ℝ) (t : ℝ) : HasDerivAt (pol c) (pol' c t) t := by
  have h := HasDerivAt.fun_sum (u := range 5) (A := fun i (t : ℝ) => c i * t ^ i) (A' := fun i => c i * (i * t ^ (i - 1))) (x := t)
    fun i _ => (hasDerivAt_pow i t).const_mul (c i)
  refine h.congr_deriv ?_
  simp only [sum_range_succ, sum_range_zero, pol']; push_cast; ring

/-- `t p' - m p` -/
def tw (c : ℕ → ℝ) (m : ℕ) (t : ℝ) : ℝ := ∑ i ∈ range 5, ((i : ℝ) - m) * c i * t ^ i
lemma tw_eq (c : ℕ → ℝ) (m : ℕ) (t : ℝ) : tw c m t = t * pol' c t - m * pol c t := by
  simp only [tw, pol, pol', sum_range_succ, sum_range_zero]; push_cast; ring

/-- One change of sign: from `x` to a smaller `y`, `tw` does not become smaller, up to a positive factor. -/
lemma tw_mono {c : ℕ → ℝ} {τ : ℝ} {m n : ℕ} (hmn : m ≤ n)
    (h : ∀ i < 5, (i < m → τ * c i ≤ 0) ∧ (m ≤ i → i < n → 0 ≤ τ * c i) ∧ (n ≤ i → τ * c i ≤ 0)) {x y : ℝ} (hy : 0 < y) (hxy : y < x) :
    (y / x) ^ n * (τ * tw c m x) ≤ τ * tw c m y := by
  have hx : 0 < x := hy.trans hxy
  have r0 : 0 < y / x := div_pos hy hx
  have r1 : y / x ≤ 1 := ((div_lt_one hx).2 hxy).le
  have ey : y = y / x * x := by field_simp
  simp only [tw, mul_sum]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨h1, h2, h3⟩ := h i (mem_range.1 hi)
  have e : τ * (((i : ℝ) - m) * c i * y ^ i) = (y / x) ^ i * (((i : ℝ) - m) * (τ * c i) * x ^ i) := by
    conv_lhs => rw [ey, mul_pow]
    ring
  have e2 : (y / x) ^ n * (τ * (((i : ℝ) - m) * c i * x ^ i)) = (y / x) ^ n * (((i : ℝ) - m) * (τ * c i) * x ^ i) := by ring
  rw [e, e2]
  have xi := pow_pos hx i
  rcases lt_or_ge i n with hn | hn
  · refine mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one r0.le r1 hn.le) (mul_nonneg ?_ xi.le)
    rcases lt_or_ge i m with hm | hm
    · have : (i : ℝ) < m := by exact_mod_cast hm
      nlinarith [h1 hm]
    · have : (m : ℝ) ≤ i := by exact_mod_cast hm
      exact mul_nonneg (by linarith) (h2 hm hn)
  · refine mul_le_mul_of_nonpos_right (pow_le_pow_of_le_one r0.le r1 hn) (mul_nonpos_of_nonpos_of_nonneg ?_ xi.le)
    have : (m : ℝ) ≤ i := by exact_mod_cast hmn.trans hn
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (h3 hn)

/-- **At most two changes of sign: no two positive roots with positive derivative.** -/
theorem no_two {c : ℕ → ℝ} (h : Two c) {x y : ℝ} (hx : 0 < x) (hxy : x < y) (px : pol c x = 0) (py : pol c y = 0) (dx : 0 < pol' c x) (dy : 0 < pol' c y) : False := by
  obtain ⟨τ, m, n, hτ, hmn, hs⟩ := h
  have hy := hx.trans hxy
  -- Rolle for `p / t ^ m`
  have hd : ∀ t, 0 < t → HasDerivAt (fun t => pol c t / t ^ m) (tw c m t / t ^ (m + 1)) t := fun t ht => by
    have := (pol_deriv c t).fun_div (hasDerivAt_pow m t) (pow_pos ht m).ne'
    refine this.congr_deriv ?_
    rw [tw_eq]
    rcases m with _ | m
    · simp; field_simp
    · simp only [Nat.add_sub_cancel]; field_simp; push_cast; ring
  obtain ⟨z, ⟨hz1, hz2⟩, hz⟩ := exists_hasDerivAt_eq_zero (f := fun t => pol c t / t ^ m) (f' := fun t => tw c m t / t ^ (m + 1)) hxy
    (fun t ht => (hd t (hx.trans_le ht.1)).continuousAt.continuousWithinAt) (by simp [px, py]) fun t ht => hd t (hx.trans ht.1)
  have z0 := hx.trans hz1
  have tz : tw c m z = 0 := (div_eq_zero_iff.1 hz).resolve_right (pow_pos z0 _).ne'
  have tx : 0 < tw c m x := by rw [tw_eq, px]; simp only [mul_zero, sub_zero]; positivity
  have ty : 0 < tw c m y := by rw [tw_eq, py]; simp only [mul_zero, sub_zero]; positivity
  have a1 := tw_mono hmn hs hx hz1
  have a2 := tw_mono hmn hs z0 hz2
  rw [tz] at a1 a2
  rcases hτ with rfl | rfl
  · have : 0 < (z / y) ^ n * (1 * tw c m y) := by have := div_pos z0 hy; positivity
    linarith
  · simp only [mul_zero] at a1; linarith

/-! ## The family -/

/-- Coefficients of `p`. `α, β, γ, ε`: rate constant times change of each species, for the reactants `A`, `A+B`, `2B`, `B+C`. -/
def co (α β γ ε u d : ℕ → ℝ) (i : ℕ) : ℝ :=
  let D := fun (x y z : ℕ → ℝ) => x 0 * (y 1 * z 2 - y 2 * z 1) - y 0 * (x 1 * z 2 - x 2 * z 1) + z 0 * (x 1 * y 2 - x 2 * y 1)
  let u1 : ℕ → ℝ := fun j => if j = 1 then -d 1 else 0
  let a0 : ℕ → ℝ := fun j => α j - if j = 0 then d 0 else 0
  let c0 : ℕ → ℝ := fun j => if j = 2 then -d 2 else 0
  match i with
  | 0 => D u a0 c0
  | 1 => D u1 a0 c0 + D u β c0 + D u a0 ε
  | 2 => D γ a0 c0 + D u1 β c0 + D u1 a0 ε + D u β ε
  | 3 => D γ β c0 + D γ a0 ε + D u1 β ε
  | 4 => D γ β ε
  | _ => 0

/-- Balance of species `i`. -/
def bal (α β γ ε u d : ℕ → ℝ) (a b c : ℝ) (i : ℕ) : ℝ :=
  u i - d i * (match i with | 0 => a | 1 => b | _ => c) + (α i * a + β i * (a * b) + γ i * b ^ 2 + ε i * (b * c))

/-- Jacobian. -/
def mj (α β γ ε : ℕ → ℝ) (a b c : ℝ) (i j : ℕ) : ℝ :=
  match j with | 0 => α i + β i * b | 1 => β i * a + 2 * γ i * b + ε i * c | _ => ε i * b

lemma root {α β γ ε u d : ℕ → ℝ} {a b c : ℝ} (h : ∀ i < 3, bal α β γ ε u d a b c i = 0) : pol (co α β γ ε u d) b = 0 ∧
    pol' (co α β γ ε u d) b = -d3 (fun i j => mj α β γ ε a b c i j - if i = j then d i else 0) := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
  simp only [bal] at h0 h1 h2
  have e0 : u 0 = d 0 * a - (α 0 * a + β 0 * (a * b) + γ 0 * b ^ 2 + ε 0 * (b * c)) := by linarith
  have e1 : u 1 = d 1 * b - (α 1 * a + β 1 * (a * b) + γ 1 * b ^ 2 + ε 1 * (b * c)) := by linarith
  have e2 : u 2 = d 2 * c - (α 2 * a + β 2 * (a * b) + γ 2 * b ^ 2 + ε 2 * (b * c)) := by linarith
  constructor
  · simp only [pol, co, sum_range_succ, sum_range_zero]; simp; rw [e0, e1, e2]; ring
  · simp only [pol', co, d3, mj]; simp; rw [e0, e1, e2]; ring

/-- `x` times the change of each species in reaction `r`. -/
def sc (x : ℝ) (r : ℕ) (i : ℕ) : ℝ := x * (dz (rxi r) i : ℤ)

/-- **The family.** -/
theorem not_bistable_desc {r0 r1 r2 r3 : ℕ} (hL : (ltL [r0, r1, r2, r3] && autChk [r0, r1, r2, r3] && decide [r0, r1, r2, r3].Nodup) = true)
    (h0 : (rxi r0).1 = (1,0,0)) (h1 : (rxi r1).1 = (1,1,0)) (h2 : (rxi r2).1 = (0,2,0)) (h3 : (rxi r3).1 = (0,1,1))
    (H : ∀ k0 k1 k2 k3 : ℝ, 0 < k0 → 0 < k1 → 0 < k2 → 0 < k3 → ∀ u d : ℕ → ℝ, (∀ i < 3, 0 < u i) → (∀ i < 3, 0 < d i) →
      Two (co (sc k0 r0) (sc k1 r1) (sc k2 r2) (sc k3 r3) u d)) : ¬ Bistable (netL [r0, r1, r2, r3]) := by
  rintro ⟨k, u, d, x, y, hk, hu, hd, hx, hy, hxy, hfx, hfy, sx, sy⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hL
  obtain ⟨⟨lt, ac⟩, nd⟩ := hL
  have lt := ltL_spec lt
  have h := badS_of_states hk hu hd hx hfx hfy sx.det_neg sy.det_neg
  obtain ⟨l, hl, hB, n1 | ⟨e, ha, le, n2⟩⟩ := uncoincide (netL_isRx lt) (fun i => div_pos (hy i) (hx i))
    (fun h => hxy (funext fun i => ((div_eq_one_iff_eq (hx i).ne').1 (congrFun h i)).symm)) h
  swap
  · obtain ⟨j, hj⟩ := exists_ne e
    exact aut_of_chk lt ac ha le (fun h => n2 j hj (congrFun h j)) hB
  clear hxy hfx hfy sx sy hx hy hk hu hd h
  obtain ⟨K, u, d, hK, hu, hd, f1, f2, j1, j2⟩ := hB
  have k0 := hK (rxi r0) (mem_netL.2 ⟨r0, by simp, rfl⟩)
  have k1 := hK (rxi r1) (mem_netL.2 ⟨r1, by simp, rfl⟩)
  have k2 := hK (rxi r2) (mem_netL.2 ⟨r2, by simp, rfl⟩)
  have k3 := hK (rxi r3) (mem_netL.2 ⟨r3, by simp, rfl⟩)
  let U : ℕ → ℝ := Mid.ext (u 0) (u 1) (u 2)
  let E : ℕ → ℝ := Mid.ext (d 0) (d 1) (d 2)
  have hU : ∀ i : Fin 3, U i.val = u i := fun i => by fin_cases i <;> rfl
  have hE : ∀ i : Fin 3, E i.val = d i := fun i => by fin_cases i <;> rfl
  have fin : ∀ {q : ℕ → Prop}, (∀ i : Fin 3, q i.val) → ∀ i < 3, q i := fun h i hi => h ⟨i, hi⟩
  have T := H _ _ _ _ k0 k1 k2 k3 U E (fin fun i => by rw [hU]; exact hu i) (fin fun i => by rw [hE]; exact hd i)
  have hs : ∀ F : Rx → ℝ, ∑ r ∈ netL [r0, r1, r2, r3], F r = F (rxi r0) + F (rxi r1) + F (rxi r2) + F (rxi r3) := fun F => by
    rw [netL, sum_list nd lt]; simp [sum_range_succ, rs]
  have B : ∀ z : Fin 3 → ℝ, (∀ i, field (netL [r0, r1, r2, r3]) K u d z i = 0) →
      ∀ i < 3, bal (sc (K (rxi r0)) r0) (sc (K (rxi r1)) r1) (sc (K (rxi r2)) r2) (sc (K (rxi r3)) r3) U E (z 0) (z 1) (z 2) i = 0 := fun z hz => fin fun i => by
    rw [← hz i, field, hs, h0, h1, h2, h3]
    fin_cases i <;> simp [bal, sc, mono, Fin.prod_univ_three, CSTR3.co, dz, cn, dl, U, E, Mid.ext] <;> ring
  have J : ∀ z : Fin 3 → ℝ, (jac (netL [r0, r1, r2, r3]) K d z).det =
      d3 (fun i j => mj (sc (K (rxi r0)) r0) (sc (K (rxi r1)) r1) (sc (K (rxi r2)) r2) (sc (K (rxi r3)) r3) (z 0) (z 1) (z 2) i j - if i = j then E i else 0) := fun z => by
    rw [Matrix.det_fin_three]
    simp only [jac, hs, h0, h1, h2, h3]
    simp [d3, mj, sc, dmono, CSTR3.co, dz, cn, dl, E, Mid.ext]
    ring
  have R1 := root (B _ f1); have R2 := root (B _ f2)
  have d1 : 0 < pol' (co (sc (K (rxi r0)) r0) (sc (K (rxi r1)) r1) (sc (K (rxi r2)) r2) (sc (K (rxi r3)) r3) U E) 1 := by
    rw [R1.2]; exact neg_pos.2 ((J fun _ => 1) ▸ j1)
  have d2 : 0 < pol' (co (sc (K (rxi r0)) r0) (sc (K (rxi r1)) r1) (sc (K (rxi r2)) r2) (sc (K (rxi r3)) r3) U E) (l 1) := by
    rw [R2.2]; exact neg_pos.2 (J l ▸ j2)
  rcases lt_or_gt_of_ne (n1 1) with hh | hh
  · exact no_two T (hl 1) hh R2.1 R1.1 d2 d1
  · exact no_two T one_pos hh R1.1 R2.1 d1 d2

end CSTR3.Desc

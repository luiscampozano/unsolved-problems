import CSTR3.NoBad

/-!
# Five atoms by hand

Atom 113, `A → 2A ; A+B → B+C ; B+C → 0`: the steady states are the roots of a cubic polynomial `P` in the concentration of `B`, and
`det J = -P'(b)`.  Two roots with `P' > 0` have the third one between them, and then `P` is negative at `b = (k₀ - d_A) / k₁`, where it is not.
Atoms 110, 119, 120 and 121 have a species that no reaction changes.
-/

namespace CSTR3.KB

open Finset

lemma cubic113 {L e b1 b2 z : ℝ} (hL : 0 < L) (h1 : 0 < (b1 - b2) * (L * b1 - e)) (h2 : 0 < (b2 - b1) * (L * b2 - e)) (z1 : z < b1) (z2 : z < b2) :
    (z - b1) * (z - b2) * (L * z - e) < 0 := by
  have hz : L * z - e < 0 := by
    rcases lt_trichotomy b1 b2 with h | h | h
    · have : L * b1 - e < 0 := by
        by_contra hc; push Not at hc; nlinarith [mul_nonneg (sub_nonneg.2 h.le) hc]
      nlinarith [mul_pos hL (sub_pos.2 z1)]
    · subst h; simp at h1
    · have : L * b2 - e < 0 := by
        by_contra hc; push Not at hc; nlinarith [mul_nonneg (sub_nonneg.2 h.le) hc]
      nlinarith [mul_pos hL (sub_pos.2 z2)]
  exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (sub_neg.2 z1) (sub_neg.2 z2)) hz

lemma core113 {k0 k1 k2 uA uB uC dA dB dC a1 b1 c1 a2 b2 c2 : ℝ} (hk1 : 0 < k1) (hk2 : 0 < k2) (hA : 0 < uA) (hB : 0 < dB)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (hb : b1 ≠ b2)
    (e1 : uA - dA * a1 + k0 * a1 - k1 * a1 * b1 = 0) (e2 : uB - dB * b1 - k2 * b1 * c1 = 0) (e3 : uC - dC * c1 + k1 * a1 * b1 - k2 * b1 * c1 = 0)
    (f1 : uA - dA * a2 + k0 * a2 - k1 * a2 * b2 = 0) (f2 : uB - dB * b2 - k2 * b2 * c2 = 0) (f3 : uC - dC * c2 + k1 * a2 * b2 - k2 * b2 * c2 = 0)
    (D1 : (k0 - dA - k1 * b1) * ((-dB - k2 * c1) * (-dC - k2 * b1) - (-(k2 * b1)) * (k1 * a1 - k2 * c1)) - (-(k1 * a1)) * (0 * (-dC - k2 * b1) - (-(k2 * b1)) * (k1 * b1)) < 0)
    (D2 : (k0 - dA - k1 * b2) * ((-dB - k2 * c2) * (-dC - k2 * b2) - (-(k2 * b2)) * (k1 * a2 - k2 * c2)) - (-(k1 * a2)) * (0 * (-dC - k2 * b2) - (-(k2 * b2)) * (k1 * b2)) < 0) :
    False := by
  set m := k0 - dA with hm
  set P : ℝ → ℝ := fun b => k2 * b * (k1 * b - m) * uC - dC * (uB - dB * b) * (k1 * b - m) + k1 * k2 * uA * b ^ 2 - k2 * b * (k1 * b - m) * (uB - dB * b) with hP
  set Q : ℝ → ℝ := fun b => k2 * (2 * k1 * b - m) * uC + dC * dB * (k1 * b - m) - dC * (uB - dB * b) * k1 + 2 * k1 * k2 * uA * b
    - k2 * (2 * k1 * b - m) * (uB - dB * b) + k2 * b * (k1 * b - m) * dB with hQ
  have P1 : P b1 = 0 := by
    simp only [hP]; linear_combination (b1 ^ 2 * k1 * k2) * e1 - (b1 * k2 + dC) * (k1 * b1 - m) * e2 + b1 * k2 * (k1 * b1 - m) * e3
  have P2 : P b2 = 0 := by
    simp only [hP]; linear_combination (b2 ^ 2 * k1 * k2) * f1 - (b2 * k2 + dC) * (k1 * b2 - m) * f2 + b2 * k2 * (k1 * b2 - m) * f3
  have Q1 : 0 < Q b1 := by
    have : Q b1 + ((k0 - dA - k1 * b1) * ((-dB - k2 * c1) * (-dC - k2 * b1) - (-(k2 * b1)) * (k1 * a1 - k2 * c1)) - (-(k1 * a1)) * (0 * (-dC - k2 * b1) - (-(k2 * b1)) * (k1 * b1))) = 0 := by
      simp only [hQ]; linear_combination (2 * b1 * k1 * k2) * e1 + (-2 * b1 * k1 * k2 + m * k2 - dC * k1) * e2 + k2 * (2 * b1 * k1 - m) * e3
    linarith
  have Q2 : 0 < Q b2 := by
    have : Q b2 + ((k0 - dA - k1 * b2) * ((-dB - k2 * c2) * (-dC - k2 * b2) - (-(k2 * b2)) * (k1 * a2 - k2 * c2)) - (-(k1 * a2)) * (0 * (-dC - k2 * b2) - (-(k2 * b2)) * (k1 * b2))) = 0 := by
      simp only [hQ]; linear_combination (2 * b2 * k1 * k2) * f1 + (-2 * b2 * k1 * k2 + m * k2 - dC * k1) * f2 + k2 * (2 * b2 * k1 - m) * f3
    linarith
  set L := dB * k1 * k2 with hL
  have L0 : 0 < L := by positivity
  set M := -(m * dB * k2) + dB * dC * k1 + k1 * k2 * uA - k1 * k2 * uB + k1 * k2 * uC with hM
  set e := -M - L * (b1 + b2) with he
  -- `P b = (b - b1) (b - b2) (L b - e)`
  set T := (P b1 - P b2) with hT
  set N1 := -(m * dB * dC) + m * k2 * uB - m * k2 * uC - dC * k1 * uB with hN1
  have Pe : ∀ b, P b = L * b ^ 3 + M * b ^ 2 + N1 * b + m * dC * uB := fun b => by simp only [hP, hL, hM, hN1]; ring
  have Qe : ∀ b, Q b = 3 * L * b ^ 2 + 2 * M * b + N1 := fun b => by simp only [hQ, hL, hM, hN1]; ring
  have hs : b1 - b2 ≠ 0 := sub_ne_zero.2 hb
  have R1 : L * (b1 ^ 2 + b1 * b2 + b2 ^ 2) + M * (b1 + b2) + N1 = 0 := by
    have : (b1 - b2) * (L * (b1 ^ 2 + b1 * b2 + b2 ^ 2) + M * (b1 + b2) + N1) = 0 := by
      have a := Pe b1; have b := Pe b2; rw [P1] at a; rw [P2] at b; linear_combination b - a
    exact (mul_eq_zero.1 this).resolve_left hs
  have fac : ∀ b, P b = (b - b1) * (b - b2) * (L * b - e) := fun b => by
    have a := Pe b1; rw [P1] at a
    rw [Pe]; simp only [he]; linear_combination (b - b1) * R1 - a
  have q1 : Q b1 = (b1 - b2) * (L * b1 - e) := by rw [Qe]; simp only [he]; linear_combination R1
  have q2 : Q b2 = (b2 - b1) * (L * b2 - e) := by rw [Qe]; simp only [he]; linear_combination R1
  have z1 : m / k1 < b1 := by
    rw [div_lt_iff₀ hk1]; have : 0 < a1 * (b1 * k1 - m) := by linarith
    linarith [(mul_pos_iff_of_pos_left ha1).1 this]
  have z2 : m / k1 < b2 := by
    rw [div_lt_iff₀ hk1]; have : 0 < a2 * (b2 * k1 - m) := by linarith
    linarith [(mul_pos_iff_of_pos_left ha2).1 this]
  have neg := cubic113 L0 (q1 ▸ Q1) (q2 ▸ Q2) z1 z2
  rw [← fac] at neg
  have : P (m / k1) = k1 * k2 * uA * (m / k1) ^ 2 := by
    have : k1 * (m / k1) - m = 0 := by field_simp; ring
    simp only [hP, this]; ring
  rw [this] at neg
  have : 0 ≤ k1 * k2 * uA * (m / k1) ^ 2 := by positivity
  linarith

lemma atom112 : atomN 112 = {rxi 8, rxi 46, rxi 66} := by decide +kernel

/-- **Atom 113 is not bistable.** -/
theorem not_bistable_113 : ¬ Bistable (atomN 112) := by
  rintro ⟨k, u, d, x, y, hk, hu, hd, hx, hy, hxy, hfx, hfy, sx, sy⟩
  rw [atom112] at *
  have n1 : rxi 8 ∉ ({rxi 46, rxi 66} : Finset Rx) := by decide +kernel
  have n2 : rxi 46 ∉ ({rxi 66} : Finset Rx) := by decide +kernel
  have r8 : rxi 8 = ((1,0,0),(2,0,0)) := by decide +kernel
  have r46 : rxi 46 = ((1,1,0),(0,1,1)) := by decide +kernel
  have r66 : rxi 66 = ((0,1,1),(0,0,0)) := by decide +kernel
  have F : ∀ z i, field {rxi 8, rxi 46, rxi 66} k u d z i = u i - d i * z i + (k (rxi 8) * mono z (rxi 8).1 * dl (rxi 8) i +
      (k (rxi 46) * mono z (rxi 46).1 * dl (rxi 46) i + k (rxi 66) * mono z (rxi 66).1 * dl (rxi 66) i)) := fun z i => by
    rw [field, sum_insert n1, sum_insert n2, sum_singleton]
  have J : ∀ z i j, jac {rxi 8, rxi 46, rxi 66} k d z i j = (if i = j then -d i else 0) + (k (rxi 8) * (dmono z (rxi 8).1 j * dl (rxi 8) i) +
      (k (rxi 46) * (dmono z (rxi 46).1 j * dl (rxi 46) i) + k (rxi 66) * (dmono z (rxi 66).1 j * dl (rxi 66) i))) := fun z i j => by
    rw [jac, sum_insert n1, sum_insert n2, sum_singleton]
  have k1 := hk (rxi 46) (by simp)
  have k2 := hk (rxi 66) (by simp)
  have E : ∀ z, (∀ i, field {rxi 8, rxi 46, rxi 66} k u d z i = 0) →
      u 0 - d 0 * z 0 + k (rxi 8) * z 0 - k (rxi 46) * z 0 * z 1 = 0 ∧ u 1 - d 1 * z 1 - k (rxi 66) * z 1 * z 2 = 0 ∧
      u 2 - d 2 * z 2 + k (rxi 46) * z 0 * z 1 - k (rxi 66) * z 1 * z 2 = 0 := fun z h => by
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    rw [F] at h0 h1 h2
    simp only [r8, r46, r66, mono, Fin.prod_univ_three, dl, co, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_zero, pow_one, mul_one, one_mul,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2 ⊢
    exact ⟨by linear_combination h0, by linear_combination h1, by linear_combination h2⟩
  have DD : ∀ z, (jac {rxi 8, rxi 46, rxi 66} k d z).det < 0 →
      (k (rxi 8) - d 0 - k (rxi 46) * z 1) * ((-d 1 - k (rxi 66) * z 2) * (-d 2 - k (rxi 66) * z 1) - (-(k (rxi 66) * z 1)) * (k (rxi 46) * z 0 - k (rxi 66) * z 2)) -
        (-(k (rxi 46) * z 0)) * (0 * (-d 2 - k (rxi 66) * z 1) - (-(k (rxi 66) * z 1)) * (k (rxi 46) * z 1)) < 0 := fun z h => by
    refine lt_of_eq_of_lt ?_ h
    rw [Matrix.det_fin_three]
    simp only [J]
    simp only [r8, r46, r66, dmono, dl, co, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_zero, pow_one, mul_one, one_mul,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, if_true, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
      show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, if_false, Nat.sub_self]
    ring
  obtain ⟨a1, a2, a3⟩ := E x hfx
  obtain ⟨b1, b2, b3⟩ := E y hfy
  refine core113 k1 k2 (hu 0) (hd 1) (hx 0) (hy 0) (fun h => hxy ?_) a1 a2 a3 b1 b2 b3 (DD x sx.det_neg) (DD y sy.det_neg)
  -- equal `B` gives equal states
  have hy1 := (hy 1).ne'
  have c2 : x 2 = y 2 := by
    have : k (rxi 66) * y 1 * (x 2 - y 2) = 0 := by rw [h] at a2; linear_combination b2 - a2
    rcases mul_eq_zero.1 this with h3 | h3
    · exact absurd h3 (mul_pos k2 (hy 1)).ne'
    · linarith
  have c0 : x 0 = y 0 := by
    have : k (rxi 46) * y 1 * (x 0 - y 0) = 0 := by rw [h, c2] at a3; linear_combination a3 - b3
    rcases mul_eq_zero.1 this with h3 | h3
    · exact absurd h3 (mul_pos k1 (hy 1)).ne'
    · linarith
  funext i; fin_cases i <;> [exact c0; exact h; exact c2]

/-- Species `e` is inert in atom `q`, and `c` is the only bimolecular reactant without it. -/
def inertChk (q : ℕ) (e : Fin 3) (c : Cx) : Bool :=
  (atom q).all fun r => decide (co r.1 e = co r.2 e) && decide (IsRx (remr e r)) && (decide (size (rem e r.1) ≠ 2) || decide (rem e r.1 = c)) &&
    (atom q).all fun r' => decide (remr e r ≠ remr e r') || decide (r = r')

instance (r : Rx) : Decidable (IsRx r) := by unfold IsRx; infer_instance

theorem not_bistable_inert {q : ℕ} {e : Fin 3} {c : Cx} (h : inertChk q e c = true) : ¬ Bistable (atomN q) := by
  rintro ⟨k, u, d, x, y, hk, hu, hd, hx, hy, hxy, hfx, hfy, sx, sy⟩
  simp only [inertChk, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have M : ∀ r, r ∈ atomN q → r ∈ atom q := fun r hr => List.mem_toFinset.1 hr
  refine inert e (fun r hr => (h r (M r hr)).1.1.2) (fun r hr => ?_) (fun a ha b hb hab => ?_) c (fun r hr h2 => ?_) (fun h => hxy ?_)
    (badS_of_states hk hu hd hx hfx hfy sx.det_neg sy.det_neg)
  · rw [dl, (h r (M r hr)).1.1.1, sub_self]
  · exact ((h a (M a ha)).2 b (M b hb)).resolve_left fun hn => hn hab
  · exact (h r (M r hr)).1.2.resolve_left fun hn => hn h2
  · funext i; exact ((div_eq_one_iff_eq (hx i).ne').1 (congrFun h i)).symm

theorem not_bistable_4 : ¬ Bistable (atomN 109) ∧ ¬ Bistable (atomN 118) ∧ ¬ Bistable (atomN 119) ∧ ¬ Bistable (atomN 120) :=
  ⟨not_bistable_inert (e := 2) (c := (1,1,0)) (by decide +kernel), not_bistable_inert (e := 1) (c := (0,0,2)) (by decide +kernel),
    not_bistable_inert (e := 1) (c := (0,0,2)) (by decide +kernel), not_bistable_inert (e := 1) (c := (0,0,2)) (by decide +kernel)⟩

end CSTR3.KB

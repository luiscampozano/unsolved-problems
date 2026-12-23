/-!
# Ronda 2, J3: hipótesis H-J3

`pago f c d`: lo que gana el alumno con la regla fija `f` si el examen cae el día `d`:
1 si esa víspera dio la alarma, menos `c` por cada alarma anterior (juego A de J1).
Vale en todo cuerpo ordenado, así que incluye los racionales y los reales.
Aquí `V` es el número que cumple `V·(1+c)^(N-1) = 1`. Que `V` sea el valor del juego A NO se prueba aquí (es J2).
-/
namespace Ronda2.HJ3
set_option linter.unusedSectionVars false
variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]
attribute [local instance] Lean.Grind.Semiring.natCast
def ind (b : Bool) : K := if b then 1 else 0
def falsas {N : Nat} (f : Fin N → Bool) : Nat → K
  | 0 => 0
  | k + 1 => falsas f k + (if h : k < N then ind (f ⟨k, h⟩) else 0)
def pago {N : Nat} (f : Fin N → Bool) (c : K) (d : Fin N) : K := ind (f d) - c * falsas f d.val

theorem falsas_nonneg {N : Nat} (f : Fin N → Bool) (k : Nat) : (0:K) ≤ falsas f k := by
  induction k with
  | zero => simp only [falsas]; grind
  | succ k ih => simp only [falsas, ind]; split <;> (try split) <;> grind

theorem falsas_todas {N : Nat} (f : Fin N → Bool) (h : ∀ t, f t = true) (k : Nat) (hk : k ≤ N) :
    falsas f k = ((k : Nat) : K) := by
  induction k with
  | zero => simp only [falsas]; grind
  | succ k ih =>
    have := ih (by omega)
    have hk' : k < N := by omega
    simp only [falsas, hk', dite_true, h, ind, if_true, this]; grind

/-- Toda regla sin azar garantiza como mucho `max(0, 1 - (N-1)c)`: algún día da ≤ 0 o ≤ 1-(N-1)c. -/
theorem garantia_regla_fija {N : Nat} (hN : 0 < N) (f : Fin N → Bool) (c : K) (hc : 0 ≤ c) :
    ∃ d, pago f c d ≤ 0 ∨ pago f c d ≤ 1 - ((N - 1 : Nat) : K) * c := by
  by_cases h : ∀ t, f t = true
  · refine ⟨⟨N - 1, by omega⟩, Or.inr ?_⟩
    simp only [pago, h, ind, if_true, falsas_todas f h (N-1) (by omega)]; grind
  · obtain ⟨t, ht⟩ : ∃ t, f t = false := by
      apply Classical.byContradiction; intro hn; apply h; intro t
      cases e : f t
      · exact absurd ⟨t, e⟩ hn
      · rfl
    refine ⟨t, Or.inl ?_⟩
    have h1 := falsas_nonneg (K := K) f t.val
    have h2 : 0 ≤ c * falsas f t.val := Lean.Grind.OrderedRing.mul_nonneg hc h1
    simp only [pago, ht, ind]; grind

theorem pot_pos (c : K) (hc : 0 ≤ c) (m : Nat) : 0 < (1 + c) ^ m := by
  induction m with
  | zero => grind
  | succ m ih =>
    have h1 : 0 < 1 + c := by grind
    have := Lean.Grind.OrderedRing.mul_pos ih h1
    grind

theorem cast_nonneg (m : Nat) : (0 : K) ≤ (m : K) := by
  induction m with
  | zero => grind
  | succ m ih => grind

theorem bernoulli (c : K) (hc : 0 ≤ c) (m : Nat) : (1 - (m : K) * c) * (1 + c) ^ m ≤ 1 := by
  induction m with
  | zero => grind
  | succ m ih =>
    have hP := pot_pos c hc m
    have hm := cast_nonneg (K := K) (m + 1)
    have h1 : 0 ≤ c * c := Lean.Grind.OrderedRing.mul_nonneg hc hc
    have h2 : 0 ≤ ((m + 1 : Nat) : K) * (c * c) := Lean.Grind.OrderedRing.mul_nonneg hm h1
    have h3 := Lean.Grind.OrderedRing.mul_nonneg h2 (by grind : 0 ≤ (1 + c) ^ m)
    have e : (1 - ((m + 1 : Nat) : K) * c) * (1 + c) ^ (m + 1)
        = (1 - (m : K) * c) * (1 + c) ^ m - ((m + 1 : Nat) : K) * (c * c) * (1 + c) ^ m := by
      have : ((m + 1 : Nat) : K) = (m : K) + 1 := by grind
      rw [this]; grind
    grind

theorem bernoulli_estricta (c : K) (hc : 0 < c) (m : Nat) (hm : 0 < m) :
    (1 - (m : K) * c) * (1 + c) ^ m < 1 := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hc' : 0 ≤ c := by grind
  have ih := bernoulli c hc' m
  have hP := pot_pos c hc' m
  have hm := cast_nonneg (K := K) m
  have h1 : 0 < c * c := Lean.Grind.OrderedRing.mul_pos hc hc
  have h2 : 0 < ((m : K) + 1) * (c * c) := Lean.Grind.OrderedRing.mul_pos (by grind) h1
  have h3 := Lean.Grind.OrderedRing.mul_pos h2 hP
  have e : (1 - ((m + 1 : Nat) : K) * c) * (1 + c) ^ (m + 1)
      = (1 - (m : K) * c) * (1 + c) ^ m - ((m : K) + 1) * (c * c) * (1 + c) ^ m := by
    have : ((m + 1 : Nat) : K) = (m : K) + 1 := by grind
    rw [this]; grind
  grind

/-- H-J3. Con N ≥ 2 y c > 0, toda regla sin azar tiene un dia en que gana menos que V = (1+c)^-(N-1). -/
theorem HJ3 {N : Nat} (hN : 2 ≤ N) (f : Fin N → Bool) (c V : K) (hc : 0 < c)
    (hV : V * (1 + c) ^ (N - 1) = 1) : ∃ d, pago f c d < V := by
  have hP := pot_pos c (by grind) (N - 1)
  have hVpos : 0 < V := by
    apply Classical.byContradiction; intro h
    have h0 : 0 ≤ -V := by grind
    have := Lean.Grind.OrderedRing.mul_nonneg h0 (by grind : 0 ≤ (1 + c) ^ (N - 1))
    grind
  obtain ⟨d, h | h⟩ := garantia_regla_fija (by omega) f c (by grind)
  · exact ⟨d, by grind⟩
  · refine ⟨d, ?_⟩
    apply Classical.byContradiction; intro hn
    have hb := bernoulli_estricta c hc (N - 1) (by omega)
    have h0 : 0 ≤ (1 - ((N - 1 : Nat) : K) * c) - V := by grind
    have := Lean.Grind.OrderedRing.mul_nonneg h0 (by grind : 0 ≤ (1 + c) ^ (N - 1))
    grind
end Ronda2.HJ3
#print axioms Ronda2.HJ3.HJ3
#print axioms Ronda2.HJ3.garantia_regla_fija
-- Se aplica a los racionales de Lean.
example (f : Fin 5 → Bool) (c V : Rat) (hc : 0 < c) (h : V * (1 + c)^(5-1) = 1) :=
  Ronda2.HJ3.HJ3 (by omega) f c V hc h

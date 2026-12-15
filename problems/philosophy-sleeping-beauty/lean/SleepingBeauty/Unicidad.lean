import Mathlib

/-!
# Unicidad general de la conducta de apuesta coherente (ronda 2, exploratorio)

Cierra el hueco que quedaba en `Ronda2.unicidad_dos_mundos`: vale para cualquier número
finito de mundos y de experiencias, sin usar el lema de Farkas.

* La agente valora las apuestas del domingo con la probabilidad objetiva `μ` (todas las
  reglas lo hacen) y las de cada experiencia `c` con pesos lineales `a c`.
* Es **inmune** si no existe ningún Dutch book: apuestas que acepta una por una (valor ≥ 0)
  y que suman una pérdida ≥ 1 en todos los mundos.

**Teorema.** Si es inmune, en cada experiencia posible sus pesos son un múltiplo positivo de
`μ(w)·n(c,w)`. Con `Ronda2.sin_dutch_book_normalizado`, que da la otra dirección, queda
caracterizada la única conducta coherente.

Idea de la prueba: si en alguna experiencia los pesos no son proporcionales a μ·n, existe una
apuesta allí que la agente acepta pero que vale menos que cero con los pesos μ·n. Una sola
apuesta compensadora el domingo completa el Dutch book.
-/

namespace SleepingBeauty.Unicidad

open Finset BigOperators

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Si toda apuesta aceptable con pesos `a` lo es también con pesos `v` (y `v ≠ 0`), entonces `a`
es un múltiplo positivo de `v`. -/
theorem proporcional (a v : W → ℝ) (hv : ∃ w, v w ≠ 0)
    (h : ∀ x : W → ℝ, 0 ≤ ∑ w, a w * x w → 0 ≤ ∑ w, v w * x w) :
    ∃ k : ℝ, 0 < k ∧ ∀ w, a w = k * v w := by
  -- 1) en el hiperplano Σ a x = 0, también Σ v x = 0
  have cero : ∀ x : W → ℝ, ∑ w, a w * x w = 0 → ∑ w, v w * x w = 0 := by
    intro x hx
    have h1 := h x (le_of_eq hx.symm)
    have h2 := h (fun w => -x w) (by simp only [mul_neg, Finset.sum_neg_distrib, hx, neg_zero, le_refl])
    simp only [mul_neg, Finset.sum_neg_distrib] at h2
    linarith
  -- 2) a no es idénticamente cero
  obtain ⟨w1, hw1⟩ := hv
  have ha : ∃ w0, a w0 ≠ 0 := by
    by_contra hc
    push_neg at hc
    have := cero (Pi.single w1 1) (by simp [hc])
    simp [Pi.single_apply] at this
    exact hw1 this
  obtain ⟨w0, hw0⟩ := ha
  -- 3) v w · a w0 = v w0 · a w para todo w
  have rel : ∀ w, v w * a w0 = v w0 * a w := by
    intro w
    let x : W → ℝ := fun u => (if u = w then a w0 else 0) - (if u = w0 then a w else 0)
    have hx : ∑ u, a u * x u = 0 := by
      simp only [x, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      ring
    have := cero x hx
    simp only [x, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at this
    linarith
  set l := v w0 / a w0 with hl
  have hvl : ∀ w, v w = l * a w := by
    intro w; rw [hl]; field_simp; linarith [rel w]
  -- 4) el signo: probando con x = a
  have hsq : 0 < ∑ w, a w * a w := by
    have hpos : 0 < a w0 * a w0 := mul_self_pos.mpr hw0
    calc 0 < a w0 * a w0 := hpos
      _ ≤ ∑ w, a w * a w :=
        Finset.single_le_sum (f := fun w => a w * a w) (fun w _ => mul_self_nonneg (a w))
          (Finset.mem_univ w0)
  have hva := h a hsq.le
  have hva' : ∑ w, v w * a w = l * ∑ w, a w * a w := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun w _ => ?_); rw [hvl w]; ring
  rw [hva'] at hva
  have hl0 : l ≠ 0 := by
    intro h0; apply hw1; rw [hvl w1, h0, zero_mul]
  have hlpos : 0 < l := lt_of_le_of_ne (nonneg_of_mul_nonneg_left hva hsq) (Ne.symm hl0)
  refine ⟨1 / l, by positivity, fun w => ?_⟩
  rw [hvl w]; field_simp

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- **Caracterización.** Una agente inmune a los Dutch books pondera cada experiencia posible en
proporción (positiva) a μ·n. -/
theorem caracterizacion [Nonempty W] (μ : W → ℝ) (hμ : ∀ w, 0 < μ w) (n a : C → W → ℝ)
    (inmune : ¬ ∃ (y : W → ℝ) (x : C → W → ℝ), 0 ≤ ∑ w, μ w * y w ∧
        (∀ c, 0 ≤ ∑ w, a c w * x c w) ∧ ∀ w, y w + ∑ c, n c w * x c w ≤ -1)
    (c : C) (hc : ∃ w, n c w ≠ 0) :
    ∃ k : ℝ, 0 < k ∧ ∀ w, a c w = k * (μ w * n c w) := by
  apply proporcional (a c) (fun w => μ w * n c w)
  · obtain ⟨w, hw⟩ := hc; exact ⟨w, mul_ne_zero (hμ w).ne' hw⟩
  intro x hx
  by_contra hneg
  push_neg at hneg
  set s := ∑ w, μ w * n c w * x w with hs
  have hM : 0 < ∑ w, μ w := Finset.sum_pos (fun w _ => hμ w) Finset.univ_nonempty
  set t := (∑ w, μ w) / (-s) with ht
  have htpos : 0 < t := div_pos hM (by linarith)
  let x' : W → ℝ := fun w => t * x w
  let X : C → W → ℝ := fun c' w => if c' = c then x' w else 0
  let y : W → ℝ := fun w => -(n c w * x' w) - 1
  apply inmune
  refine ⟨y, X, ?_, ?_, ?_⟩
  · -- domingo: valor exactamente 0
    have e1 : ∑ w, μ w * y w = -(t * s) - ∑ w, μ w := by
      simp only [y, x', hs, mul_sub, mul_neg, mul_one, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
        Finset.mul_sum]
      congr 1; congr 1; refine Finset.sum_congr rfl (fun w _ => ?_); ring
    have hs0 : s ≠ 0 := by linarith
    have e2 : t * s = -(∑ w, μ w) := by rw [ht]; field_simp
    rw [e1, e2]; linarith
  · intro c'
    by_cases hcc : c' = c
    · subst hcc
      simp only [X, x', if_true]
      have : ∑ w, a c' w * (t * x w) = t * ∑ w, a c' w * x w := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun w _ => ?_); ring
      rw [this]; exact mul_nonneg htpos.le hx
    · simp [X, hcc]
  · intro w
    have : ∑ c', n c' w * X c' w = n c w * x' w := by
      simp only [X, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [this]; simp only [y]; linarith


/-- **Corolario (factor constante).** Toda regla de las estudiadas valora la experiencia `c` con
pesos `g c w · μ w · n c w`:
* tercio+CDT: `g = 1/Z`;
* Lewis+CDT: `g = 1/(N·Z)`;
* mitad+CDT: `g = 1/(n·Z)`;
* tercio+EDT-celda: `g = n/Z`;
* Lewis+EDT-celda: `g = n/(N·Z)`;
* mitad+EDT-celda: `g = 1/Z`.

Si la agente es inmune, `g c` toma el mismo valor en todos los mundos donde `c` es posible. Así:
* Lewis+CDT cae exactamente cuando una misma experiencia es posible en mundos con distinto
  número de despertares `N`;
* mitad+CDT y tercio+EDT-celda caen cuando la experiencia se repite un número distinto de veces;
* Lewis+EDT-celda cae cuando `n/N` varía.

Las dos agentes con `g = 1/Z` no caen nunca. -/
theorem factor_constante [Nonempty W] (μ : W → ℝ) (hμ : ∀ w, 0 < μ w) (n g : C → W → ℝ)
    (inmune : ¬ ∃ (y : W → ℝ) (x : C → W → ℝ), 0 ≤ ∑ w, μ w * y w ∧
        (∀ c, 0 ≤ ∑ w, (g c w * (μ w * n c w)) * x c w) ∧ ∀ w, y w + ∑ c, n c w * x c w ≤ -1)
    (c : C) (w1 w2 : W) (h1 : n c w1 ≠ 0) (h2 : n c w2 ≠ 0) : g c w1 = g c w2 := by
  obtain ⟨k, _, hk⟩ := caracterizacion μ hμ n (fun c w => g c w * (μ w * n c w)) inmune c ⟨w1, h1⟩
  have e1 := hk w1
  have e2 := hk w2
  have m1 : μ w1 * n c w1 ≠ 0 := mul_ne_zero (hμ w1).ne' h1
  have m2 : μ w2 * n c w2 ≠ 0 := mul_ne_zero (hμ w2).ne' h2
  have g1 : g c w1 = k := mul_right_cancel₀ m1 e1
  have g2 : g c w2 = k := mul_right_cancel₀ m2 e2
  rw [g1, g2]

end SleepingBeauty.Unicidad

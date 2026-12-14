/-
F5 — Mapa de principios: el "teorema del conflicto" (adenda al pre-registro, diario §18).

Una teoría de la decisión aplica el principio de utilidad esperada (Nozick 1969, p. 118)
con unos pesos w(g | y). Δ = w(b | B) − w(b | AB) mide cuánto sube, según esos pesos,
la probabilidad de que la caja opaca esté llena si eliges solo B.
-/
import Newcomb.Tabla

namespace Newcomb

open Opcion

/-- Pago a ti si eliges y y el predictor predijo g ([WB], Tabla 1, p. 19). -/
def pago : Opcion → Opcion → ℚ
  | .AB, .AB => 1000
  | .AB, .B  => 1001000
  | .B,  .AB => 0
  | .B,  .B  => 1000000

/-- Dominancia (Nozick 1969, p. 118): AB domina estrictamente a B, para cada predicción. -/
theorem dominancia_AB : ∀ g, pago AB g > pago B g := by
  intro g; cases g <;> norm_num [pago]

/-- Utilidad esperada de y con pesos w (w y g = peso de la predicción g si eliges y). -/
def UE (w : Opcion → Opcion → ℚ) (y : Opcion) : ℚ := w y AB * pago y AB + w y B * pago y B

/-- Δ de una teoría. -/
def Delta (w : Opcion → Opcion → ℚ) : ℚ := w B B - w AB B

/-- H-7 (identidad): UE(B) − UE(AB) = 10⁶·Δ − 1000, para pesos con filas que suman 1. -/
theorem UE_diferencia (w : Opcion → Opcion → ℚ) (hAB : w AB AB + w AB B = 1)
    (hB : w B AB + w B B = 1) : UE w B - UE w AB = 1000000 * Delta w - 1000 := by
  simp only [UE, Delta, pago]
  linear_combination (-1000) * hAB

/-- H-7 (teorema del conflicto): la utilidad esperada prefiere B (contra la dominancia)
si y solo si Δ > 1/1000; empata si Δ = 1/1000. -/
theorem conflicto (w : Opcion → Opcion → ℚ) (hAB : w AB AB + w AB B = 1)
    (hB : w B AB + w B B = 1) :
    (UE w B > UE w AB ↔ Delta w > 1 / 1000) ∧ (UE w B = UE w AB ↔ Delta w = 1 / 1000) := by
  have e := UE_diferencia w hAB hB
  constructor <;> constructor <;> intro h <;> linarith

/-- H-7b: una teoría con pesos que no dependen del acto (CDT: Δ = 0) nunca prefiere B. -/
theorem CDT_sin_conflicto (w : Opcion → Opcion → ℚ) (hAB : w AB AB + w AB B = 1)
    (hB : w B AB + w B B = 1) (hcausal : w AB B = w B B) : UE w AB > UE w B := by
  have e := UE_diferencia w hAB hB
  simp only [Delta] at e
  rw [hcausal] at e
  linarith

/-- H-8 (puente con la fórmula D): el Δ de EDT (pesos = P(g | y)) vale D / (P(AB)·P(B)). -/
theorem Delta_EDT (P : Opcion → Opcion → ℚ) (hAB : 0 < PC P AB) (hB : 0 < PC P B) :
    Delta (condFC P) * (PC P AB * PC P B) = P AB AB * P B B - P AB B * P B AB := by
  have n1 : PC P AB ≠ 0 := ne_of_gt hAB
  have n2 : PC P B ≠ 0 := ne_of_gt hB
  simp only [Delta, condFC]
  have e1 : P B B / PC P B * PC P B = P B B := div_mul_cancel₀ _ n2
  have e2 : P AB B / PC P AB * PC P AB = P AB B := div_mul_cancel₀ _ n1
  have expand : (P B B / PC P B - P AB B / PC P AB) * (PC P AB * PC P B)
      = (P B B / PC P B * PC P B) * PC P AB - (P AB B / PC P AB * PC P AB) * PC P B := by ring
  rw [expand, e1, e2]
  simp only [PC]
  ring

/-- H-8 (corolario): EDT choca con la dominancia si y solo si D > P(AB)·P(B)/1000. -/
theorem EDT_conflicto_iff_D (P : Opcion → Opcion → ℚ) (hAB : 0 < PC P AB) (hB : 0 < PC P B)
    (f1 : condFC P AB AB + condFC P AB B = 1) (f2 : condFC P B AB + condFC P B B = 1) :
    UE (condFC P) B > UE (condFC P) AB ↔
      P AB AB * P B B - P AB B * P B AB > PC P AB * PC P B / 1000 := by
  rw [(conflicto (condFC P) f1 f2).1, ← Delta_EDT P hAB hB]
  have hp : 0 < PC P AB * PC P B := mul_pos hAB hB
  constructor
  · intro h; nlinarith
  · intro h
    by_contra hc
    push_neg at hc
    nlinarith

/-- H-7b con la tabla α: con elección mixta, el Δ de EDT es 2α − 1
(y por H-7 hay conflicto sii α > 0,5005, como en H-5). -/
theorem Delta_alfa (α zA zB : ℚ) (pA : 0 < zA) (pB : 0 < zB) :
    Delta (condFC (tablaAlfa α zA zB)) = 2 * α - 1 := by
  have n1 : zA ≠ 0 := ne_of_gt pA
  have n2 : zB ≠ 0 := ne_of_gt pB
  simp only [Delta, condFC, PC, tablaAlfa]
  have e1 : (1 - α) * zB + α * zB = zB := by ring
  have e2 : α * zA + (1 - α) * zA = zA := by ring
  rw [e1, e2, mul_div_assoc, mul_div_assoc, div_self n1, div_self n2]
  ring

end Newcomb

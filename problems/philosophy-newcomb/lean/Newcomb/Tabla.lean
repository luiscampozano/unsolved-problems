/-
F4 — Formalización del problema de Newcomb (Ing. Luis Campozano, MBA; redactado con Claude).

Fuentes:
* [N69]  Nozick 1969, en Rescher (ed.), Essays in Honor of C. G. Hempel, pp. 114–146.
* [WB]   Wolpert y Benford, preprint arXiv 0904.2540v3 (versión para Synthese 190:1637–1646).
* [LZ]   Li y Zenker 2021, Synthese 199:5125–5143.

Notación: `P y g` es la probabilidad conjunta de que tú elijas `y` y el predictor prediga `g`.
Toda probabilidad condicional lleva su hipótesis de denominador positivo (en Lean x/0 = 0).
-/
import Newcomb.Basico

namespace Newcomb

open Opcion

/-! ## 1. Marginales y condicionales -/

/-- P(y): probabilidad de tu elección. -/
def PC (P : Opcion → Opcion → ℚ) (y : Opcion) : ℚ := P y AB + P y B
/-- P(g): probabilidad de la predicción. -/
def PF (P : Opcion → Opcion → ℚ) (g : Opcion) : ℚ := P AB g + P B g
/-- P(y | g). -/
def condCF (P : Opcion → Opcion → ℚ) (y g : Opcion) : ℚ := P y g / PF P g
/-- P(g | y). -/
def condFC (P : Opcion → Opcion → ℚ) (y g : Opcion) : ℚ := P y g / PC P y

/-- Tabla 2 del apéndice de [WB] (p. 20): predictor de exactitud α y elección (zAB, zB). -/
def tablaAlfa (α zA zB : ℚ) : Opcion → Opcion → ℚ
  | .AB, .AB => α * zA
  | .AB, .B  => (1 - α) * zA
  | .B,  .AB => (1 - α) * zB
  | .B,  .B  => α * zB


/-- Fidelidad: toda tabla (de entradas ≥ 0) cuyo predictor acierta con exactitud α en el soporte
([WB] apéndice, p. 20: P(g | y) = αδ + (1 − α)(1 − δ) para P(y) ≠ 0) ES la tabla α con
zAB = P(AB) y zB = P(B). Así `lema_WB` no supone nada más que lo que dice el texto. -/
theorem representacion_alfa (P : Opcion → Opcion → ℚ) (α : ℚ) (hnn : ∀ y g, 0 ≤ P y g)
    (hacc : ∀ y g, 0 < PC P y → condFC P y g = if g = y then α else 1 - α) :
    ∀ y g, P y g = tablaAlfa α (PC P AB) (PC P B) y g := by
  intro y g
  by_cases h : 0 < PC P y
  · have e := hacc y g h
    rw [condFC, div_eq_iff (ne_of_gt h)] at e
    rw [e]
    cases y <;> cases g <;> simp [tablaAlfa]
  · have h0 : PC P y = 0 :=
      le_antisymm (not_lt.mp h) (by simp only [PC]; linarith [hnn y AB, hnn y B])
    have hyg : P y g = 0 := by
      simp only [PC] at h0
      cases g <;> linarith [hnn y AB, hnn y B]
    rw [hyg]
    cases y <;> cases g <;> simp [tablaAlfa, h0]

/-! ## 2. Fórmula propia: el desvío de la independencia es ±D -/

/-- En toda tabla 2×2 que suma 1, cada celda difiere del producto de sus marginales
exactamente en ±D, con D = a·d − b·c (a = P(AB,AB), b = P(AB,B), c = P(B,AB), d = P(B,B)). -/
theorem formula_D (a b c d : ℚ) (h : a + b + c + d = 1) :
    a - (a + b) * (a + c) = a * d - b * c ∧
    b - (a + b) * (b + d) = -(a * d - b * c) ∧
    c - (c + d) * (a + c) = -(a * d - b * c) ∧
    d - (c + d) * (b + d) = a * d - b * c := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (-a) * h
  · linear_combination (-b) * h
  · linear_combination (-c) * h
  · linear_combination (-d) * h

/-- Independencia (todas las celdas = producto de marginales) ⇔ D = 0. -/
theorem independencia_iff_D (a b c d : ℚ) (h : a + b + c + d = 1) :
    (a = (a + b) * (a + c) ∧ b = (a + b) * (b + d) ∧
      c = (c + d) * (a + c) ∧ d = (c + d) * (b + d)) ↔ a * d - b * c = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := formula_D a b c d h
  constructor
  · rintro ⟨e1, -, -, -⟩
    linarith
  · intro hD
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Con un predictor de exactitud α: D = (2α − 1)·zAB·zB. -/
theorem D_alfa (α zA zB : ℚ) :
    tablaAlfa α zA zB AB AB * tablaAlfa α zA zB B B
      - tablaAlfa α zA zB AB B * tablaAlfa α zA zB B AB = (2 * α - 1) * zA * zB := by
  simp only [tablaAlfa]
  ring

/-! ## 3. H-4: el lema de Wolpert y Benford ([WB], apéndice, p. 20) -/

/-- Si el predictor acierta con α ∈ (1/2, 1] y P(y | g) no depende de g (en el soporte),
entonces tu elección es pura: zAB = 0 o zB = 0. -/
theorem lema_WB (α zA zB : ℚ) (hα : 1 / 2 < α) (hα1 : α ≤ 1) (hA : 0 ≤ zA) (hB : 0 ≤ zB)
    (hind : 0 < PF (tablaAlfa α zA zB) AB → 0 < PF (tablaAlfa α zA zB) B →
      condCF (tablaAlfa α zA zB) AB AB = condCF (tablaAlfa α zA zB) AB B) :
    zA = 0 ∨ zB = 0 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨h1, h2⟩ := hcon
  have pA : 0 < zA := lt_of_le_of_ne hA (Ne.symm h1)
  have pB : 0 < zB := lt_of_le_of_ne hB (Ne.symm h2)
  have hα0 : 0 < α := by linarith
  have hα2 : 0 ≤ 1 - α := by linarith
  have m1 := mul_pos hα0 pA
  have m2 := mul_pos hα0 pB
  have m3 := mul_nonneg hα2 pA.le
  have m4 := mul_nonneg hα2 pB.le
  have g1 : 0 < PF (tablaAlfa α zA zB) AB := by
    simp only [PF, tablaAlfa]; linarith
  have g2 : 0 < PF (tablaAlfa α zA zB) B := by
    simp only [PF, tablaAlfa]; linarith
  have e := hind g1 g2
  simp only [condCF] at e
  rw [div_eq_div_iff (ne_of_gt g1) (ne_of_gt g2)] at e
  simp only [PF, tablaAlfa] at e
  have key : (2 * α - 1) * zA * zB = 0 := by linear_combination e
  have hpos : 0 < (2 * α - 1) * zA * zB := mul_pos (mul_pos (by linarith) pA) pB
  linarith

/-- Control: con elección pura la independencia sí se da (D = 0), para todo α. -/
theorem control_pura (α : ℚ) :
    tablaAlfa α 0 1 AB AB * tablaAlfa α 0 1 B B
      - tablaAlfa α 0 1 AB B * tablaAlfa α 0 1 B AB = 0 := by
  rw [D_alfa]; ring

/-- Control: con un predictor al azar (α = 1/2) también hay independencia. -/
theorem control_azar (zA zB : ℚ) :
    tablaAlfa (1 / 2) zA zB AB AB * tablaAlfa (1 / 2) zA zB B B
      - tablaAlfa (1 / 2) zA zB AB B * tablaAlfa (1 / 2) zA zB B AB = 0 := by
  rw [D_alfa]; ring

/-! ## 4. H-2: la prueba de Li y Zenker ([LZ] §5, pp. 5139–5140) -/

/-- Premisa (5) de [LZ]: P(C | F) = P(C) para todo F con P(F) > 0. -/
def premisa5 (P : Opcion → Opcion → ℚ) : Prop :=
  ∀ y g, 0 < PF P g → condCF P y g = PC P y

/-- Premisa (6) de [LZ]: existe (C, F) con P(C) > 0 y P(F | C) ≠ P(F). -/
def premisa6 (P : Opcion → Opcion → ℚ) : Prop :=
  ∃ y g, 0 < PC P y ∧ condFC P y g ≠ PF P g

/-- H-2 (validez): si todas las P(F) son positivas, (5) y (6) son contradictorias
(pasos (3)–(8′) de [LZ]). -/
theorem LZ_valida (P : Opcion → Opcion → ℚ) (hF : ∀ g, 0 < PF P g) :
    premisa5 P → ¬ premisa6 P := by
  rintro h5 ⟨y, g, hy, hne⟩
  apply hne
  have h := h5 y g (hF g)
  simp only [condCF] at h
  rw [div_eq_iff (ne_of_gt (hF g))] at h
  simp only [condFC]
  rw [div_eq_iff (ne_of_gt hy), h]
  ring

/-- Elección pura (siempre una caja) con predictor perfecto. -/
def tablaPura : Opcion → Opcion → ℚ
  | .B, .B => 1
  | _, _ => 0

/-- H-2a: en la elección pura con predictor perfecto, el predictor es perfecto en el soporte
(P(g | B) = δ), la premisa (5) es verdadera y la premisa (6) es FALSA.
La prueba de [LZ] no cubre este caso, que es el óptimo de quien toma una caja. -/
theorem H2a :
    (condFC tablaPura B B = 1 ∧ condFC tablaPura B AB = 0) ∧
    premisa5 tablaPura ∧ ¬ premisa6 tablaPura := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · norm_num [condFC, PC, tablaPura]
  · norm_num [condFC, PC, tablaPura]
  · intro y g hg
    cases y <;> cases g <;> simp_all [condCF, PF, PC, tablaPura]
  · rintro ⟨y, g, hy, hne⟩
    cases y <;> cases g <;> simp_all [condFC, PF, PC, tablaPura]

/-- H-2b: con elección mixta (zAB, zB > 0) y exactitud α > 1/2, la premisa (5) es falsa.
Es decir: en el caso mixto la incompatibilidad que afirma [LZ] sí se da. -/
theorem H2b (α zA zB : ℚ) (hα : 1 / 2 < α) (hα1 : α ≤ 1) (pA : 0 < zA) (pB : 0 < zB)
    (hz : zA + zB = 1) : ¬ premisa5 (tablaAlfa α zA zB) := by
  intro h5
  have hα0 : 0 < α := by linarith
  have hα2 : 0 ≤ 1 - α := by linarith
  have m1 := mul_pos hα0 pA
  have m4 := mul_nonneg hα2 pB.le
  have g1 : 0 < PF (tablaAlfa α zA zB) AB := by
    simp only [PF, tablaAlfa]; linarith
  have e := h5 AB AB g1
  simp only [condCF] at e
  rw [div_eq_iff (ne_of_gt g1)] at e
  simp only [PF, PC, tablaAlfa] at e
  have key : (2 * α - 1) * zA * zB = 0 := by linear_combination e + (α * zA) * hz
  have hpos : 0 < (2 * α - 1) * zA * zB := mul_pos (mul_pos (by linarith) pA) pB
  linarith

/-! ## 5. H-1: la nota 6 de [LZ] (p. 5136) contra la UE de [WB] (preprint v3, §2, p. 4) -/

/-- La UE de [WB] (suma de las cuatro celdas pesadas por la conjunta) es exactamente
P(AB)·eu(AB) + P(B)·eu(B), con eu condicional: la UE de una estrategia mixta. -/
theorem H1_identidad (a b c d : ℚ) (hAB : 0 < a + b) (hB : 0 < c + d) :
    1000 * a + 1001000 * b + 0 * c + 1000000 * d =
      (a + b) * ((1000 * a + 1001000 * b) / (a + b)) +
      (c + d) * ((0 * c + 1000000 * d) / (c + d)) := by
  have n1 : a + b ≠ 0 := ne_of_gt hAB
  have n2 : c + d ≠ 0 := ne_of_gt hB
  have e1 : (a + b) * ((1000 * a + 1001000 * b) / (a + b)) = 1000 * a + 1001000 * b := by
    field_simp
  have e2 : (c + d) * ((0 * c + 1000000 * d) / (c + d)) = 0 * c + 1000000 * d := by
    field_simp
  rw [e1, e2]
  ring

/-- El −40 del ejemplo de Jeffrey (nota 6 de [LZ]) no es la UE de ninguna estrategia mixta:
toda mezcla de −10 y −30 queda entre −30 y −10. -/
theorem H1_jeffrey (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : p * (-10) + (1 - p) * (-30) ≠ -40 := by
  intro h
  linarith

/-! ## 6. H-5 y las recomendaciones de cada red ([WB] §2, pp. 4–5) -/

/-- UE condicional de una caja y de dos cajas con exactitud α (pagos de [WB], Tabla 1, p. 19). -/
def ueB (α : ℚ) : ℚ := 1000000 * α
def ueAB (α : ℚ) : ℚ := 1000 * α + 1001000 * (1 - α)

/-- H-5: una caja conviene si y solo si α > 0,5005. -/
theorem H5_umbral (α : ℚ) : ueB α > ueAB α ↔ α > 1001 / 2000 := by
  simp only [ueB, ueAB]
  constructor <;> intro h <;> linarith

theorem H5_empate : ueB (1001 / 2000) = ueAB (1001 / 2000) := by
  norm_num [ueB, ueAB]

/-- WB-3 (red del Temeroso): con α > 0,5005, P(B) = 1 es el único óptimo. -/
theorem WB3_temeroso (α q : ℚ) (hα : 1001 / 2000 < α) (q1 : q < 1) :
    (1 - q) * ueAB α + q * ueB α < ueB α := by
  have h1 : 0 < 1 - q := by linarith
  have h2 : 0 < ueB α - ueAB α := by simp only [ueB, ueAB]; linarith
  have h3 := mul_pos h1 h2
  nlinarith

/-- WB-5 (red del Realista): para todo P(g) y todo h ≤ 1, tomar las dos cajas (h = 1) es óptimo.
La ventaja exacta está en `WB5_ventaja`. -/
theorem WB5_realista (g h : ℚ) (h1 : h ≤ 1) :
    h * (1000 * g + 1001000 * (1 - g)) + (1 - h) * (1000000 * (1 - g))
      ≤ 1 * (1000 * g + 1001000 * (1 - g)) + (1 - 1) * (1000000 * (1 - g)) := by
  nlinarith


/-- WB-5 (ventaja exacta, auditoría Gemini §6.3.2): UE_R(1) − UE_R(h) = 1000·(1 − h), sea cual sea P(g). -/
theorem WB5_ventaja (g h : ℚ) :
    (1 * (1000 * g + 1001000 * (1 - g)) + (1 - 1) * (1000000 * (1 - g)))
      - (h * (1000 * g + 1001000 * (1 - g)) + (1 - h) * (1000000 * (1 - g))) = 1000 * (1 - h) := by
  ring

/-! ## 7. H-6: escenarios [1] y [2] de [WB] (§4.3, p. 14) -/

/-- Escenario [1]: con predictor perfecto, tu elección fija P(g): P(g) = P(y). -/
theorem H6_escenario1 (zA zB : ℚ) :
    PF (tablaAlfa 1 zA zB) AB = zA ∧ PF (tablaAlfa 1 zA zB) B = zB := by
  constructor <;> simp only [PF, tablaAlfa] <;> ring

/-- Escenario [2]: si la conjunta es h(y)·P(g) y su marginal en y es p, entonces h = p:
la única conjunta posible es el producto (el juego del Realista). -/
theorem H6_escenario2 (h pg p : ℚ) (e : h * pg + h * (1 - pg) = p) : h = p := by
  linarith [show h * pg + h * (1 - pg) = h by ring]

/-- Escenario [2] completo (auditoría Gemini §6.3.1; [WB] §4.3, p. 14): tú fijas P(y) con
cualquier P(g | y) (estrategia del Temeroso) y W fija P(g) con la forma h(y)·P(g) (estrategia
del Realista). Si ambas describen la MISMA conjunta, entonces h = P(y) y la conjunta es el
producto P(y)·P(g): la intersección S_y ∩ S_W es exactamente el juego del Realista. -/
theorem H6_escenario2_completo (py h pg : Opcion → ℚ) (pgy : Opcion → Opcion → ℚ)
    (hrow : ∀ y, pgy y AB + pgy y B = 1) (hpg : pg AB + pg B = 1)
    (heq : ∀ y g, pgy y g * py y = h y * pg g) :
    (∀ y, h y = py y) ∧ ∀ y g, pgy y g * py y = py y * pg g := by
  have hh : ∀ y, h y = py y := by
    intro y
    have e1 := heq y AB
    have e2 := heq y B
    have r := hrow y
    linear_combination (-1) * e1 + (-1) * e2 + (-(h y)) * hpg + (py y) * r
  refine ⟨hh, ?_⟩
  intro y g
  rw [heq, hh]

end Newcomb

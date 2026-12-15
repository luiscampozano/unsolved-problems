import Fitch.Kripke
import Fitch.Salidas

/-!
# Los bordes de Tennant (diario §27, pre-registro)

Fuente: Tennant, "Is every truth knowable? Reply to Williamson", *Ratio* 14(3), 2001, p. 263
[DIRECTA]. ϕ es cartesiana si de Kϕ no se deriva ⊥ "modulo any necessarily true propositions".

* **Lectura 1** (`tennant_lectura1_colapso`): cartesiana = Kϕ consistente con la lógica base.
  Testigo: la fórmula ψ = (p ∧ ¬Kp) ∨ ◇(p ∧ ¬◇Kp).
  - Es cartesiana en toda lógica base válida en el marco del testigo, que tiene K y ◇ de
    equivalencia (S5 × S5), así que cubre de KT ⊗ K hasta S5 ⊗ S5 (`psi_cartesiana`).
  - Con TKP para p y para ψ, y K factivo, no puede haber una verdad desconocida, en modelos de
    **cualquier** tamaño, sin lógica clásica.
* **Lectura 2** (`tennant_lectura2_consistente`): cartesiana = Kϕ consistente con todas las
  verdades del modelo (incluidas las instancias de TKP). Hay un modelo con una verdad desconocida
  donde TKP vale para **toda** proposición (todo conjunto de mundos, así que toda fórmula).
-/

namespace Fitch.TennantSintactico

open Fitch.Kripke (K Dia moore)

variable {W : Type}

/-- ◇(p ∧ ¬◇Kp): "es posible una verdad que no se puede llegar a saber". -/
def theta (Rk Rm : W → W → Prop) (p : W → Prop) : W → Prop :=
  Dia Rm (fun y => p y ∧ ¬ Dia Rm (K Rk p) y)

/-- La fórmula testigo ψ = (p ∧ ¬Kp) ∨ ◇(p ∧ ¬◇Kp). -/
def psi (Rk Rm : W → W → Prop) (p : W → Prop) : W → Prop :=
  fun x => moore Rk p x ∨ theta Rk Rm p x

/-- **T1, lectura 1.** En cualquier modelo de Kripke (de cualquier tamaño) con K factivo:
si TKP vale para p en todos los mundos y para ψ en el mundo w0, entonces p no puede ser una
verdad desconocida en w0. No usa ningún axioma (es válido sin lógica clásica). -/
theorem tennant_lectura1_colapso (Rk Rm : W → W → Prop) (refl : ∀ w, Rk w w)
    (p : W → Prop)
    (tkp_p : ∀ w, p w → Dia Rm (K Rk p) w)
    (w0 : W) (tkp_psi : psi Rk Rm p w0 → Dia Rm (K Rk (psi Rk Rm p)) w0) :
    ¬ moore Rk p w0 := by
  intro hm
  obtain ⟨u, _, hku⟩ := tkp_psi (Or.inl hm)
  -- θ es falsa en todo mundo, porque TKP vale para p en todo mundo
  have hth : ∀ x, ¬ theta Rk Rm p x := by
    rintro x ⟨y, _, hpy, hny⟩
    exact hny (tkp_p y hpy)
  -- entonces todo sucesor epistémico de u cumple p ∧ ¬Kp, en particular p
  have hp : ∀ x, Rk u x → p x := by
    intro x hx
    cases hku x hx with
    | inl h => exact h.1
    | inr h => exact absurd h (hth x)
  -- pero en u mismo vale ¬Kp, y acabamos de ver Kp en u
  cases hku u (refl u) with
  | inl h => exact h.2 hp
  | inr h => exact hth u h

/-! ## Testigo: ψ y p son cartesianas (lectura 1)

Modelo de tres mundos 0, 1, 2. K tiene clases {0} y {1, 2}; ◇ tiene clases {0, 1} y {2}.
p vale solo en 1. En 0 se sabe ψ: Kψ es consistente. Ambas relaciones son de equivalencia, así
que el modelo valida S5 para K y para ◇ y es modelo de toda lógica base más débil. -/

def rkT : Fin 3 → Fin 3 → Prop := fun a b => (a = 0 ∧ b = 0) ∨ (a ≠ 0 ∧ b ≠ 0)
def rmT : Fin 3 → Fin 3 → Prop := fun a b => (a ≠ 2 ∧ b ≠ 2) ∨ (a = 2 ∧ b = 2)
def pT : Fin 3 → Prop := fun a => a = 1

instance : DecidableRel rkT := fun a b => by unfold rkT; infer_instance
instance : DecidableRel rmT := fun a b => by unfold rmT; infer_instance
instance : DecidablePred pT := fun a => by unfold pT; infer_instance

theorem rkT_equivalencia :
    (∀ a, rkT a a) ∧ (∀ a b, rkT a b → rkT b a) ∧ (∀ a b c, rkT a b → rkT b c → rkT a c) := by
  unfold rkT; decide

theorem rmT_equivalencia :
    (∀ a, rmT a a) ∧ (∀ a b, rmT a b → rmT b a) ∧ (∀ a b c, rmT a b → rmT b c → rmT a c) := by
  unfold rmT; decide

/-- Kψ es verdadera en el mundo 0 del testigo: ψ es cartesiana (lectura 1). -/
theorem psi_cartesiana : K rkT (psi rkT rmT pT) 0 := by
  unfold K psi moore theta Dia K rkT rmT pT; decide

/-- Kp es verdadera en algún mundo de algún modelo S5 × S5: p es cartesiana. -/
theorem p_cartesiana : K (fun (a b : Fin 1) => a = b) (fun _ => True) 0 := fun _ _ => trivial

/-- En el testigo, ψ es verdadera en el mundo 1, donde p es una verdad desconocida (control:
la fórmula no es vacía en modelos con verdades desconocidas). -/
theorem psi_en_moore : moore rkT pT 1 ∧ psi rkT rmT pT 1 := by
  unfold psi moore theta Dia K rkT rmT pT; decide

/-! ## T2, lectura 2: un modelo consistente

Dos mundos; K y ◇ totales; p vale solo en `true`. "Cartesiana módulo todas las verdades del
modelo" equivale a "Kq vale en algún mundo del modelo": si Kq no vale en ningún mundo, ¬Kq es una
de esas verdades; si vale en w, todas las verdades del modelo valen en w (argumento por
corrección, fuera de Lean; ver textos/clasificacion.md). -/

/-- Kq consistente con todas las verdades globales del modelo (versión semántica). -/
def Cartesiana2 (Rk : W → W → Prop) (q : W → Prop) : Prop :=
  ∃ w, K Rk q w ∧ ∀ n : W → Prop, (∀ u, n u) → n w

theorem cartesiana2_iff (Rk : W → W → Prop) (q : W → Prop) :
    Cartesiana2 Rk q ↔ ∃ w, K Rk q w :=
  ⟨fun ⟨w, h, _⟩ => ⟨w, h⟩, fun ⟨w, h⟩ => ⟨w, h, fun _ hn => hn w⟩⟩

/-- **T2.** Hay un modelo con K factivo y una verdad desconocida donde TKP en lectura 2 vale para
toda proposición q (todo conjunto de mundos, así que toda fórmula definible). -/
theorem tennant_lectura2_consistente :
    ∃ (Rk Rm : Bool → Bool → Prop) (p : Bool → Prop) (w0 : Bool),
      (∀ w, Rk w w) ∧ moore Rk p w0 ∧
      ∀ q : Bool → Prop, Cartesiana2 Rk q → ∀ w, q w → Dia Rm (K Rk q) w := by
  refine ⟨fun _ _ => True, fun _ _ => True, fun b => b = true, true,
    fun _ => trivial, ⟨rfl, fun h => by simpa using h false trivial⟩, ?_⟩
  intro q hq w _
  obtain ⟨v, hv⟩ := (cartesiana2_iff _ q).1 hq
  exact ⟨v, trivial, hv⟩

end Fitch.TennantSintactico

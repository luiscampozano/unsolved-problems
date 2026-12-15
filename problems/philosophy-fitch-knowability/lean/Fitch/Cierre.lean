import Fitch.Kripke
import Fitch.Agentes

/-!
# Sesión 3 — Celdas pendientes de la matriz: idealización (D8) frente a Edgington, Kvanvig, dinámica y Tennant

Mismo esquema que `Agentes.lean`: varios agentes `a : Ag`, `I a w` = "a está idealizado en w",
premisa (2) de Florio y Murzi: en todo v posible desde w, quien sabe q en v está idealizado en v.
-/

namespace Fitch.Cierre

open Fitch.Kripke (K Dia)
open Fitch.Agentes (Kalg)

variable {W Ag : Type}

/-- **D8 frente a Edgington y Kvanvig (actualidad o rigidización):** si lo que se pide saber es
"A(q ∧ nadie idealizado)" (verdadero en el mundo actual `act`), se sabe en cualquier mundo con K
factivo **sin saber q** en ese mundo; por eso la premisa (2), que habla de saber q, no se activa y
no hay contradicción. Lo muestra el modelo de abajo, junto con `Salidas.edg_ekp`. -/
theorem edg_idealizacion_bloqueada :
    let Rk : Bool → Bool → Prop := fun a b => a = false ∨ a = b
    let Rm : Bool → Bool → Prop := fun _ _ => True
    let q : Bool → Prop := fun b => b = false
    let I : Unit → Bool → Prop := fun _ b => b = true
    let act : Bool := false
    -- q verdadera en el mundo actual y nadie idealizado allí (premisa (3))
    q act ∧ (¬ ∃ a, I a act) ∧
    -- premisa (2): en todo mundo posible, quien sabe q está idealizado
    (∀ v, Rm act v → ∀ a, K Rk q v → I a v) ∧
    -- EKP para la conjunción rigidizada: en algún mundo posible se sabe A(q ∧ nadie idealizado)
    Dia Rm (Kalg (fun (_ : Unit) => Rk) (fun _ => q act ∧ ¬ ∃ a, I a act)) act := by
  intro Rk Rm q I act
  refine ⟨rfl, fun ⟨_, h⟩ => Bool.noConfusion h, ?_, ?_⟩
  · intro v _ a hk
    -- q nunca se sabe en este modelo: desde todo mundo se ve el mundo `true`, donde q es falsa
    cases v
    · exact absurd (hk true (Or.inl rfl)) (by decide)
    · exact absurd (hk true (Or.inr rfl)) (by decide)
  · exact ⟨true, trivial, (), fun _ _ => ⟨rfl, fun ⟨_, h⟩ => Bool.noConfusion h⟩⟩

/-- **D8 frente a la lectura dinámica**, si la premisa (2) vale también para el conocimiento
**después de un anuncio** (2'): "q ∧ nadie idealizado" es un hecho (no menciona K), así que la
cognoscibilidad dinámica restringida a hechos se le aplica; anunciarlo hace que se sepa q en w, y
por (2') el agente está idealizado en w, contra (3). La salida dinámica cae. -/
theorem din_idealizacion (Rk : Ag → W → W → Prop) (I : Ag → W → Prop) (q : W → Prop) (w : W)
    (ψ : W → Prop) (a : Ag) (hψ : ψ = fun u => q u ∧ ¬ ∃ b, I b u)
    (h2' : ∀ b, (∀ v, Rk b w v → ψ v → q v) → I b w)
    (h3 : ¬ ∃ b, I b w) : False :=
  h3 ⟨a, h2' a (fun v _ hv => by rw [hψ] at hv; exact hv.1)⟩

/-- **D8 frente a Tennant:** la conjunción "q ∧ nadie idealizado" **es cartesiana** (su
conocimiento es consistente: alguien no idealizado lo sabe en un mundo donde la premisa (2) no rige),
así que TKP se le aplica y la venganza (`Agentes.idealizacion_venganza`) pasa. -/
theorem tennant_idealizacion_cartesiana :
    let Rk : Unit → Bool → Bool → Prop := fun _ a b => a = b
    let I : Unit → Bool → Prop := fun _ _ => False
    let q : Bool → Prop := fun _ => True
    ∃ v, Kalg Rk (fun u => q u ∧ ¬ ∃ a, I a u) v := by
  intro Rk I q
  exact ⟨false, (), fun _ _ => ⟨trivial, fun ⟨_, h⟩ => h⟩⟩

end Fitch.Cierre

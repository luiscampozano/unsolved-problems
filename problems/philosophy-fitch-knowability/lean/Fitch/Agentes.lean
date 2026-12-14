import Fitch.Kripke

/-!
# F5 — Venganzas con agentes: idealización (Florio y Murzi 2009) y Humberstone (1985)

* D8: Florio y Murzi, post-print de Birkbeck, §3, fórmulas (2)–(4) [DIRECTA; notación modal por cotejar]
* D9: Humberstone 1985, en la reconstrucción de Fan 2026, §2 [INDIRECTA vía Fan]

Hay varios agentes `a : Ag`, cada uno con su relación epistémica `Rk a`. "Alguien sabe q" (Kq)
es ∃a, K_a q. `I a w`: en w, el agente a está "idealizado" (sus capacidades exceden las nuestras).
-/

namespace Fitch.Agentes

open Fitch.Kripke (K Dia)

variable {W Ag : Type}

/-- "Alguien sabe q". -/
def Kalg (Rk : Ag → W → W → Prop) (q : W → Prop) : W → Prop := fun w => ∃ a, K (Rk a) q w

/-- **D8, paso (4) de Florio y Murzi:** si en w es necesario que solo los idealizados sepan q
(premisa (2): □∀x (Kxq → Ix)), entonces q ∧ "no hay idealizados" no es posible de saber.
No usa lógica clásica. -/
theorem idealizacion_insabible (Rk : Ag → W → W → Prop) (Rm : W → W → Prop) (I : Ag → W → Prop)
    (refl : ∀ a w, Rk a w w) (q : W → Prop) (w : W)
    (h2 : ∀ v, Rm w v → ∀ a, K (Rk a) q v → I a v) :
    ¬ Dia Rm (Kalg Rk (fun u => q u ∧ ¬ ∃ a, I a u)) w := by
  rintro ⟨v, hv, a, hk⟩
  have hq : K (Rk a) q v := fun u hu => (hk u hu).1
  exact (hk v (refl a v)).2 ⟨a, h2 v hv a hq⟩

/-- **D8, la venganza:** KP (para "alguien sabe") + que q sea verdad + (2) + (3) "no hay
idealizados" es inconsistente, **también sin lógica clásica**: la salida intuicionista no la evita.
Es la conclusión de Florio y Murzi (§5) para el caso en que q es verdad. -/
theorem idealizacion_venganza (Rk : Ag → W → W → Prop) (Rm : W → W → Prop) (I : Ag → W → Prop)
    (refl : ∀ a w, Rk a w w) (q : W → Prop) (w : W)
    (kp : ∀ p : W → Prop, p w → Dia Rm (Kalg Rk p) w)
    (hq : q w) (h2 : ∀ v, Rm w v → ∀ a, K (Rk a) q v → I a v) (h3 : ¬ ∃ a, I a w) : False :=
  idealizacion_insabible Rk Rm I refl q w h2 (kp _ ⟨hq, h3⟩)

/-- **D9, Humberstone (vía Fan 2026, §2), dos agentes:** si toda verdad la sabe a o la sabe b
(cuantificando sobre todas las proposiciones, cerradas bajo ∧), entonces en cada mundo uno de los
dos lo sabe todo. Usa lógica clásica. -/
theorem humberstone (Ka Kb : W → W → Prop) (w : W)
    (h : ∀ p : W → Prop, p w → K Ka p w ∨ K Kb p w) :
    (∀ p : W → Prop, p w → K Ka p w) ∨ (∀ p : W → Prop, p w → K Kb p w) := by
  refine Classical.byCases (p := ∀ p : W → Prop, p w → K Ka p w) Or.inl (fun ha => Or.inr ?_)
  intro q hqw
  refine Classical.byContradiction fun hnkq => ha fun p hpw => Classical.byContradiction fun hnkp => ?_
  rcases h (fun u => p u ∧ q u) ⟨hpw, hqw⟩ with hk | hk
  · exact hnkp fun u hu => (hk u hu).1
  · exact hnkq fun u hu => (hk u hu).2

/-! ### D9 y la salida de Fan: modelo hallado por Z3 (`z3/fan_humberstone.py`, `resultados/fan_humberstone.json`)

Dos agentes con relaciones reflexivas y un dominio P cerrado bajo complemento, K_a y K_b, pero no
bajo ∧. Toda verdad de P la sabe a o la sabe b (en todos los estados), y en algún estado ninguno de
los dos sabe todas las verdades de P: la restricción de Fan bloquea a Humberstone. -/

section FanHumberstone
abbrev PF := Fin 3 → Bool
def ra (a b : Fin 3) : Bool := (a.val == 0 && b.val == 0) || (a.val == 0 && b.val == 1) || (a.val == 0 && b.val == 2) || (a.val == 1 && b.val == 1) || (a.val == 2 && b.val == 1) || (a.val == 2 && b.val == 2)
def rb (a b : Fin 3) : Bool := (a.val == 0 && b.val == 0) || (a.val == 1 && b.val == 0) || (a.val == 1 && b.val == 1) || (a.val == 2 && b.val == 0) || (a.val == 2 && b.val == 2)
def kR (r : Fin 3 → Fin 3 → Bool) (p : PF) : PF := fun a => (List.finRange 3).all fun b => !r a b || p b
def deL (l : List Bool) : PF := fun a => l.getD a.val false
def eqP (p q : PF) : Bool := (List.finRange 3).all fun a => p a == q a
def domH : List PF := [deL [false, false, false], deL [true, false, false], deL [false, true, false], deL [true, false, true], deL [false, true, true], deL [true, true, true]]
def enH (q : PF) : Bool := domH.any (eqP q)

theorem fh_reflexivas : (List.finRange 3).all (fun a => ra a a && rb a a) = true := by decide
theorem fh_clausuras :
    domH.all (fun q => enH (fun a => !q a) && enH (kR ra q) && enH (kR rb q)) = true := by decide
theorem fh_colectivo :
    (List.finRange 3).all (fun a => domH.all fun q => !q a || kR ra q a || kR rb q a) = true := by decide
theorem fh_ninguno_omnisciente :
    (List.finRange 3).any (fun a => domH.any (fun q => q a && !kR ra q a) &&
      domH.any (fun q => q a && !kR rb q a)) = true := by decide
end FanHumberstone

end Fitch.Agentes

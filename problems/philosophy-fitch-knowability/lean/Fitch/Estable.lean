import Fitch.Kripke

/-!
# F4 — Salida estable (Artemov y Protopopescu 2013; Wójcik 2026, §6) [DIRECTA]

Fórmulas transcritas del PDF de Wójcik, cotejadas sobre la imagen de las páginas 481–482:
* (SK)  □φ → ◇Kφ            (p. 481), atribuida a Artemov y Protopopescu
* (LSK) (φ ∧ ◇□φ) → ◇Kφ     (p. 482), "cognoscibilidad localmente estable"
* Proposición 6.1(b), condición de marco de (LSK):
  ∀x, y (x R□ y → ∃a (x R□ a ∧ ∀b (a R_K b → (y R□ b ∨ b = x))))
-/

namespace Fitch.Estable

open Fitch.Kripke (K Dia moore)

variable {W : Type}

def Box (Rm : W → W → Prop) (p : W → Prop) : W → Prop := fun w => ∀ v, Rm w v → p v

def LSK (Rk Rm : W → W → Prop) : Prop :=
  ∀ (p : W → Prop) (w : W), p w → Dia Rm (Box Rm p) w → Dia Rm (K Rk p) w

def CondLSK (Rk Rm : W → W → Prop) : Prop :=
  ∀ x y, Rm x y → ∃ a, Rm x a ∧ ∀ b, Rk a b → (Rm y b ∨ b = x)

/-- **Corrección de la condición de Wójcik** (una dirección de su Prop. 6.1): en todo marco que
cumple la condición, (LSK) vale para **todas** las proposiciones. -/
theorem lsk_de_condicion (Rk Rm : W → W → Prop) (c : CondLSK Rk Rm) : LSK Rk Rm := by
  intro p w hp ⟨y, hy, hbox⟩
  obtain ⟨a, ha, hb⟩ := c w y hy
  refine ⟨a, ha, fun b hab => ?_⟩
  rcases hb b hab with h | h
  · exact hbox b h
  · exact h ▸ hp

/-- Lo que (LSK) excluye: una verdad desconocida p **no** puede ser "posiblemente necesariamente
desconocida", es decir, la oración de Moore nunca es localmente estable donde es verdadera. -/
theorem lsk_moore (Rk Rm : W → W → Prop) (refl : ∀ w, Rk w w) (h : LSK Rk Rm) (p : W → Prop) (w : W) :
    moore Rk p w → ¬ Dia Rm (Box Rm (moore Rk p)) w := fun hm hd =>
  Fitch.Kripke.moore_insabible Rk Rm refl p w (h (moore Rk p) w hm hd)

/-- **D1 para S-STA:** dos mundos indistinguibles para K y con ◇ total. Se cumplen la condición
(y por tanto LSK para toda proposición), K es factivo, ◇ es reflexivo y hay una verdad desconocida. -/
theorem lsk_nono :
    CondLSK (W := Bool) (fun _ _ => True) (fun _ _ => True) ∧
    (∀ w : Bool, (fun _ _ => True : Bool → Bool → Prop) w w) ∧
    ∃ (p : Bool → Prop) (w : Bool), p w ∧ ¬ K (fun _ _ => True) p w :=
  ⟨fun x _ _ => ⟨x, trivial, fun _ _ => Or.inl trivial⟩, fun _ => trivial,
   fun b => b = true, true, rfl, fun h => Bool.noConfusion (h false trivial)⟩

end Fitch.Estable

import Fitch.Kripke
import Fitch.Salidas

/-!
# F4/F5 — Venganzas y salidas restantes en S1

* D6: el contraejemplo de Williamson (2000) contra Tennant, SEP §5.3 [INDIRECTA]
* D7: Brogaard y Salerno (2002), SKP + KK, SEP §5.3 [INDIRECTA]; afecta a Tennant y a Dummett
* S-TIP: tipos (Linsky 2009) [INDIRECTA]: colapso en una semántica extensional
* S-KVA: no rigidez (Kvanvig 2006), SEP §4.3 [INDIRECTA]: la oración de Moore rigidizada sí es sabible
-/

namespace Fitch.Venganzas

open Fitch.Kripke (K Dia moore)
open Fitch.Salidas (CartesianaEnModelo)

variable {W : Type}

/-- Una proposición es **rígida** si tiene el mismo valor en todos los mundos (como "n es par",
con n designado rígidamente). -/
def Rigida (e : W → Prop) : Prop := ∀ w v, e w ↔ e v

/-! ## D6: Williamson contra Tennant (SEP §5.3, líneas 1–8) -/

/-- **El argumento de Williamson es válido.** Si TKP se aplica a las dos conjunciones
q₁ = p ∧ (Kp → En) y q₂ = p ∧ (Kp → ¬En), con En rígida, entonces no hay verdades desconocidas.
No usa lógica clásica. -/
theorem williamson_valido (Rk Rm : W → W → Prop) (refl : ∀ w, Rk w w) (p e : W → Prop)
    (rig : Rigida e) (w : W)
    (kp1 : (p w ∧ (K Rk p w → e w)) → Dia Rm (K Rk (fun u => p u ∧ (K Rk p u → e u))) w)
    (kp2 : (p w ∧ (K Rk p w → ¬ e w)) → Dia Rm (K Rk (fun u => p u ∧ (K Rk p u → ¬ e u))) w) :
    ¬ (p w ∧ ¬ K Rk p w) := by
  rintro ⟨hp, hnk⟩
  obtain ⟨v, _, hv⟩ := kp1 ⟨hp, fun h => absurd h hnk⟩
  obtain ⟨v', _, hv'⟩ := kp2 ⟨hp, fun h => absurd h hnk⟩
  have kv : K Rk p v := fun u hu => (hv u hu).1
  have kv' : K Rk p v' := fun u hu => (hv' u hu).1
  have ev : e v := (hv v (refl v)).2 kv
  have nev' : ¬ e v' := (hv' v' (refl v')).2 kv'
  exact nev' ((rig v v').1 ev)

/-- **Réplica de Tennant, en la versión semántica.** Si En es rígida y falsa, la primera conjunción
no es cartesiana (nadie puede saberla en ningún mundo); si es rígida y verdadera, lo mismo le pasa
a la segunda. Así, con "cartesiana" leída como "Kq es posible en algún mundo", una de las dos
premisas de Williamson nunca está disponible. -/
theorem tennant_replica (Rk : W → W → Prop) (refl : ∀ w, Rk w w) (p e : W → Prop)
    (rig : Rigida e) (w0 : W) :
    ¬ CartesianaEnModelo Rk (fun u => p u ∧ (K Rk p u → e u)) ∨
    ¬ CartesianaEnModelo Rk (fun u => p u ∧ (K Rk p u → ¬ e u)) := by
  by_cases he : e w0
  · right
    rintro ⟨v, hv⟩
    exact (hv v (refl v)).2 (fun u hu => (hv u hu).1) ((rig w0 v).1 he)
  · left
    rintro ⟨v, hv⟩
    exact he ((rig w0 v).2 ((hv v (refl v)).2 (fun u hu => (hv u hu).1)))

/-! ## D7: Brogaard y Salerno (SEP §5.3, líneas 1–8) -/

/-- **El argumento de Brogaard y Salerno es válido**: con SKP (p ↔ ◇Kp) para p y para Kp, y KK
(Rk transitiva), no puede haber una verdad desconocida p. La "clausura" de la línea 5 se cumple
sola en la semántica de Kripke. No usa lógica clásica. -/
theorem brogaard_salerno (Rk Rm : W → W → Prop) (trans : ∀ a b c, Rk a b → Rk b c → Rk a c)
    (p : W → Prop) (w : W)
    (skp_p : p w → Dia Rm (K Rk p) w)
    (skp_Kp : Dia Rm (K Rk (K Rk p)) w → K Rk p w) :
    ¬ (p w ∧ ¬ K Rk p w) := by
  rintro ⟨hp, hnk⟩
  obtain ⟨v, hv, hk⟩ := skp_p hp
  exact hnk (skp_Kp ⟨v, hv, fun u hu z hz => hk z (trans v u z hu hz)⟩)

/-- En la semántica de Kripke, Kp es cartesiana en el modelo siempre que p lo sea y K sea transitivo
(KK): por eso la restricción de Tennant **no** bloquea a Brogaard y Salerno. Lo que la bloquea es
rechazar la mitad "◇Kp → p" (SKP es una tesis más fuerte que TKP). -/
theorem kp_cartesiana_si_p (Rk : W → W → Prop) (trans : ∀ a b c, Rk a b → Rk b c → Rk a c)
    (p : W → Prop) (h : CartesianaEnModelo Rk p) : CartesianaEnModelo Rk (K Rk p) := by
  obtain ⟨v, hv⟩ := h
  exact ⟨v, fun u hu z hz => hv z (trans v u z hu hz)⟩

/-! ## S-TIP: tipos (Linsky 2009) en una semántica extensional -/

/-- Si el nivel 0 de la jerarquía incluye **todas** las proposiciones (todos los conjuntos de
mundos), la cognoscibilidad de nivel 1 (p → ◇K₁p para todo p de nivel 0) colapsa en la
omnisciencia de K₁: la oración de Moore de nivel 1 denota el mismo conjunto de mundos que alguna
proposición de nivel 0. La salida por tipos necesita proposiciones hiperintensionales o un nivel 0
restringido, que es la salida de Fan con otro nombre [interpretación]. -/
theorem tipos_colapso_extensional (Rk1 Rm : W → W → Prop) (refl : ∀ w, Rk1 w w)
    (kp0 : ∀ (p : W → Prop) (w : W), p w → Dia Rm (K Rk1 p) w) :
    ∀ (p : W → Prop) (w : W), p w → K Rk1 p w :=
  Fitch.Kripke.fitch Rk1 Rm refl kp0

/-! ## S-KVA: no rigidez (Kvanvig 2006, SEP §4.3) -/

/-- Si "nadie sabe p" se **rigidiza** al mundo actual a, la oración de Moore pasa a ser
mR = "p en a y no se sabe p en a". mR tiene el mismo valor en todos los mundos, así que, si hay
una verdad desconocida en a, mR se sabe en **cualquier** mundo con K factivo: es sabible y la
paradoja se bloquea. El costo, visible en el teorema, es que saber mR resulta trivial: se "sabe"
en todo mundo sin ninguna evidencia, igual que con el operador de actualidad de Edgington
(`Salidas.edg_ekp`). Ver la objeción de Williamson (1987) [interpretación]. -/
theorem kvanvig_rigidizada (Rk : W → W → Prop) (p : W → Prop) (a : W)
    (hp : p a) (hnk : ¬ K Rk p a) (v : W) :
    K Rk (fun _ => p a ∧ ¬ K Rk p a) v :=
  fun _ _ => ⟨hp, hnk⟩

/-! ## S-BAS: Dummett (2001), "p ↔ ◇Kp, donde p es básica" (SEP §5.2) [INDIRECTA]

Modelo hallado por Z3 (búsqueda de una línea registrada en el diario, §17). Tres mundos; p es la
única oración básica. R_K: 0→{0}, 1→{1}, 2→{0,1,2}; R_□: 0→{0}, 1→{1}, 2→{0}; p = {0, 2}. -/

section Dummett
def rKd (a b : Fin 3) : Bool := a == b || a.val == 2
def rMd (a b : Fin 3) : Bool := (a.val == 0 && b.val == 0) || (a.val == 1 && b.val == 1) || (a.val == 2 && b.val == 0)
def pd : Fin 3 → Bool := fun a => a.val != 1
def kd (q : Fin 3 → Bool) : Fin 3 → Bool := fun a => (List.finRange 3).all fun b => !rKd a b || q b
def diad (q : Fin 3 → Bool) : Fin 3 → Bool := fun a => (List.finRange 3).any fun b => rMd a b && q b

/-- **D1 para Dummett:** p ↔ ◇Kp en todos los mundos, K factivo, ◇ serial, y p es una verdad
desconocida en el mundo 2. -/
theorem dummett_basico :
    ((List.finRange 3).all fun a => rKd a a && (pd a == diad (kd pd) a) &&
      (List.finRange 3).any (fun b => rMd a b)) &&
    (pd ⟨2, by decide⟩ && !kd pd ⟨2, by decide⟩) = true := by decide

/-- En ese modelo, Kp **no** cumple el bicondicional: si Kp fuera "básica", el modelo no serviría,
como predice Brogaard y Salerno (`brogaard_salerno`). -/
theorem dummett_Kp_no_basica :
    !((List.finRange 3).all fun a => kd pd a == diad (kd (kd pd)) a) = true := by decide
end Dummett

end Fitch.Venganzas

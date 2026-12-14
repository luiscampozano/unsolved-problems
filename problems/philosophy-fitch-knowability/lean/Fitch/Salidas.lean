import Fitch.Kripke
import Fitch.General
import Fitch.Contramodelos

/-!
# F4 — Salidas (primera tanda): intuicionista, Fan, dinámica, Edgington y Tennant (versión aproximada)

Cada salida responde primero a **D1**: ¿KP (en la forma de esa salida) es consistente con que haya
verdades desconocidas? Cuando sale barato, se responde también D2 (expresar la no omnisciencia)
o una venganza. Las fórmulas y sus fuentes están en `textos/citas.md`, sección 2.
-/

namespace Fitch.Salidas

open Fitch.Kripke (K Dia moore)

/-! ## S-INT: lógica intuicionista (Williamson 1982; Percival 1990) — SEP §3.2 y §3.4 [INDIRECTA] -/

section Intuicionista
open Fitch.General

variable {W : Type}

/-- **Venganza de Percival (SEP §3.4, (iii)) [D8-intuicionista]:** con KP y sin lógica clásica,
ninguna proposición queda "indecidida": ¬(¬Kp ∧ ¬K¬p). No usa `Classical.choice`. -/
theorem percival (K Dx : Pr W → Pr W) (hA : A K) (hB : B K) (hDB : DiaBot Dx) (hKP : KP K Dx)
    (p : Pr W) (w : W) : ¬ (¬ K p w ∧ ¬ K (neg p) w) := by
  rintro ⟨hnk, hnkn⟩
  have hnp : ¬ p w := fun hp => fitch_intuicionista K Dx hA hB hDB hKP p w hp hnk
  exact fitch_intuicionista K Dx hA hB hDB hKP (neg p) w hnp hnkn

end Intuicionista

/-- **D1 y D2 para S-INT:** en la cadena de Heyting de 3 elementos (`Contramodelos.sin_CL`) se cumplen
A, B, C, D y KP; la omnisciencia falla, y además se cumple la réplica de Williamson (SEP §3.4, (iv)):
¬∀p (Kp ∨ K¬p), es decir, hay un x con Kx ∨ K¬x ≠ ⊤. Es la forma en que el intuicionista sí puede
decir "no somos omniscientes" o "no todo está decidido". -/
def noTodoDecidido (m : Fitch.Contramodelos.Modelo) : Bool :=
  !(m.todos fun x => (max (m.k x) (m.k (m.neg x))) == m.N - 1)

theorem int_williamson_iv : noTodoDecidido Fitch.Contramodelos.sin_CL = true := by decide

/-! ## S-FAN: instanciación restringida (Fan 2026, arXiv:2611.29149, §3) [DIRECTA]

Contramodelo de 3 estados de Fan, transcrito literalmente:
S = {s, t, u}; R_□ = {(s,t), (s,u)}; R_K = reflexiva ∪ {(s,t), (s,u)};
P = {{s,t}, {u}, {t}, {s,u}}; V(p) = {s,t}.
Estados: s = 0, t = 1, u = 2. Proposiciones: listas de booleanos [en s, en t, en u]. -/

section Fan

def Est := Fin 3
def rK (a b : Fin 3) : Bool := a == b || (a.val == 0 && b.val != 0)
def rM (a b : Fin 3) : Bool := a.val == 0 && b.val != 0
abbrev PropF := Fin 3 → Bool
def kF (p : PropF) : PropF := fun a => (List.finRange 3).all fun b => !rK a b || p b
def diaF (p : PropF) : PropF := fun a => (List.finRange 3).any fun b => rM a b && p b
def conjF (p q : PropF) : PropF := fun a => p a && q a
def negF (p : PropF) : PropF := fun a => !p a
def deLista (l : List Bool) : PropF := fun a => l.getD a.val false
def eqF (p q : PropF) : Bool := (List.finRange 3).all fun a => p a == q a

/-- El dominio P de Fan. -/
def dominioP : List PropF :=
  [deLista [true, true, false], deLista [false, false, true], deLista [false, true, false], deLista [true, false, true]]
def enP (q : PropF) : Bool := dominioP.any (eqF q)
def pF : PropF := deLista [true, true, false]
def s0 : Fin 3 := ⟨0, by decide⟩

/-- En s, KP vale para todas las proposiciones de P. -/
theorem fan_kp_en_s : dominioP.all (fun q => !q s0 || diaF (kF q) s0) = true := by decide
/-- En s, la omnisciencia falla: p es verdad y no se sabe. -/
theorem fan_no_omni_en_s : (pF s0 && !kF pF s0) = true := by decide
/-- La oración de Moore p ∧ ¬Kp es verdad en s, pero no es posible saberla, y no está en P. -/
theorem fan_moore : (conjF pF (negF (kF pF)) s0 && !diaF (kF (conjF pF (negF (kF pF)))) s0
    && !enP (conjF pF (negF (kF pF)))) = true := by decide
/-- Clausuras que Fan exige a P: complemento y la operación K. -/
theorem fan_clausuras : dominioP.all (fun q => enP (negF q) && enP (kF q)) = true := by decide
/-- Clausura que Fan NO exige y que falla: P no está cerrado bajo intersección. -/
theorem fan_no_interseccion : !(dominioP.all fun q => dominioP.all fun r => enP (conjF q r)) = true := by decide
/-- **Observación (no pre-registrada):** en el modelo de Fan, KP vale en s pero **no en todos los
estados**: en t y en u no hay ningún estado posible (R_□ no tiene flechas desde ellos), así que ◇
siempre es falso allí. El contramodelo muestra la no-implicación como consecuencia **local** (en s),
que es lo que Fan afirma ("at s"). Si KP se exige como verdad en todo estado (axioma global),
este modelo no sirve; queda por ver si existe otro que sí (F4, segunda tanda). -/
theorem fan_kp_no_global :
    !((List.finRange 3).all (fun a => dominioP.all (fun q => !q a || diaF (kF q) a))) = true := by
  decide

/-! ### S-FAN con KP global (modelo hallado por Z3: `z3/fan_global.py`, `resultados/fan_global.json`)

Estados 0, 1, 2. R_K: 0→{0}, 1→{1}, 2→{0,1,2} (reflexiva). R_□: todos → {0,1}.
P = {{0}, {1}, {0,2}, {1,2}}: cerrado bajo complemento y bajo K, como exige Fan. -/

def rK2 (a b : Fin 3) : Bool := a == b || a.val == 2
def rM2 (_ b : Fin 3) : Bool := b.val != 2
def kG (p : PropF) : PropF := fun a => (List.finRange 3).all fun b => !rK2 a b || p b
def diaG (p : PropF) : PropF := fun a => (List.finRange 3).any fun b => rM2 a b && p b
def dominioG : List PropF :=
  [deLista [true, false, false], deLista [false, true, false], deLista [true, false, true], deLista [false, true, true]]
def enG (q : PropF) : Bool := dominioG.any (eqF q)

/-- R_K es reflexiva (K factivo). -/
theorem fanG_reflexiva : (List.finRange 3).all (fun a => rK2 a a) = true := by decide
/-- P está cerrado bajo complemento y bajo K. -/
theorem fanG_clausuras : dominioG.all (fun q => enG (negF q) && enG (kG q)) = true := by decide
/-- KP vale para todo X de P **en todos los estados**. -/
theorem fanG_kp_global :
    (List.finRange 3).all (fun a => dominioG.all (fun q => !q a || diaG (kG q) a)) = true := by decide
/-- Y aun así la omnisciencia falla: X = {0,2} es verdad en 2 y no se sabe en 2. -/
theorem fanG_no_omni :
    (List.finRange 3).any (fun a => dominioG.any (fun q => q a && !kG q a)) = true := by decide

end Fan

/-! ## S-DIN: lectura dinámica (van Benthem 2004; Balbiani et al. 2008) [DIRECTA, introducción]

"Sabible" = "sabido después de algún anuncio público verdadero". Anunciar ψ borra los estados donde
ψ es falso; el conocimiento después del anuncio es `Kψ`. -/

section Dinamica
variable {W : Type}

/-- Conocimiento después de anunciar ψ. -/
def Kd (Rk : W → W → Prop) (ψ p : W → Prop) : W → Prop := fun w => ∀ v, Rk w v → ψ v → p v

/-- Todo **hecho** (una proposición cuyo valor no depende de lo que se sabe) se aprende anunciándolo. -/
theorem din_hechos_aprendibles (Rk : W → W → Prop) (p : W → Prop) (w : W) (_ : p w) : Kd Rk p p w :=
  fun _ _ h => h

/-- La oración de Moore, **reevaluada después del anuncio**, nunca se sabe, sea cual sea el anuncio. -/
theorem din_moore_no_aprendible (Rk : W → W → Prop) (refl : ∀ w, Rk w w) (ψ p : W → Prop) (w : W)
    (hψ : ψ w) : ¬ Kd Rk ψ (fun u => p u ∧ ¬ Kd Rk ψ p u) w := by
  intro h
  have hw := h w (refl w) hψ
  exact hw.2 (fun v hv hψv => (h v hv hψv).1)

/-- Por eso la cognoscibilidad dinámica **irrestricta** ("toda verdad se sabe después de algún
anuncio", con la verdad reevaluada después del anuncio) falla en cuanto la oración de Moore es
verdadera, es decir, en cuanto hay una verdad desconocida (NonO). La lectura dinámica no elimina la
paradoja: la convierte en una refutación de KP irrestricta y deja en pie KP restringida a los hechos
(`din_hechos_aprendibles`). -/
theorem din_kp_irrestricta_falla (Rk : W → W → Prop) (refl : ∀ w, Rk w w) (p : W → Prop) (w : W) :
    ¬ ∃ ψ : W → Prop, ψ w ∧ Kd Rk ψ (fun u => p u ∧ ¬ Kd Rk ψ p u) w :=
  fun ⟨ψ, hψ, h⟩ => din_moore_no_aprendible Rk refl ψ p w hψ h

end Dinamica

/-! ## S-EDG: actualidad (Edgington 1985) — EKP: Ap → ◇KAp (SEP §4.1) [INDIRECTA]

Semántica de dos dimensiones: un mundo actual fijo `a`; `Ap` vale en cualquier mundo si p vale en `a`. -/

section Edgington
variable {W : Type}

def Act (a : W) (p : W → Prop) : W → Prop := fun _ => p a

/-- **D1 para S-EDG:** en todo marco con K factivo y ◇ serial, EKP se cumple para **todas** las
proposiciones; y es compatible con NonO (modelo de abajo). -/
theorem edg_ekp (Rk Rm : W → W → Prop) (_refl : ∀ w, Rk w w) (serial : ∀ w, ∃ v, Rm w v) (a : W)
    (p : W → Prop) (w : W) (h : Act a p w) : Dia Rm (K Rk (Act a p)) w := by
  obtain ⟨v, hv⟩ := serial w
  exact ⟨v, hv, fun _ _ => h⟩

/-- Modelo: dos mundos (false = actual, true), el actual no distingue entre ambos; p solo vale en el actual. -/
theorem edg_nono : ∃ p : Bool → Prop, p false ∧ ¬ K (fun a b => a = false ∨ a = b) p false :=
  ⟨fun b => b = false, rfl, fun h => Bool.noConfusion (h true (Or.inl rfl))⟩

end Edgington

/-! ## S-CART: restricción cartesiana (Tennant 1997, cap. 8) — SEP §5.1 [INDIRECTA]

**Aproximación declarada:** "Kp no es demostrablemente inconsistente" se aproxima, dentro de un
modelo, por "Kp vale en algún mundo del modelo". La versión fiel necesita una sintaxis
(fórmulas y demostrabilidad) y queda para la segunda tanda de F4. -/

section Tennant
variable {W : Type}

def CartesianaEnModelo (Rk : W → W → Prop) (p : W → Prop) : Prop := ∃ v, K Rk p v

/-- **D1 aproximado:** si la relación alética es total (todo es posible desde todo), la
cognoscibilidad restringida a proposiciones cartesianas (en el modelo) vale siempre. -/
theorem tennant_tkp (Rk Rm : W → W → Prop) (total : ∀ w v, Rm w v) (p : W → Prop)
    (hc : CartesianaEnModelo Rk p) (w : W) (_ : p w) : Dia Rm (K Rk p) w := by
  obtain ⟨v, hv⟩ := hc
  exact ⟨v, total w v, hv⟩

/-- La oración de Moore nunca es cartesiana (con K factivo): por eso TKP no se le aplica. -/
theorem tennant_moore_no_cartesiana (Rk : W → W → Prop) (refl : ∀ w, Rk w w) (p : W → Prop) :
    ¬ CartesianaEnModelo Rk (moore Rk p) := by
  rintro ⟨v, hv⟩
  exact Fitch.Kripke.moore_no_se_sabe Rk refl p v hv

end Tennant

end Fitch.Salidas

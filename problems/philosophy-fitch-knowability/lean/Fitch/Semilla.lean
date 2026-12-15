import Fitch.TennantIntuicionista
import Fitch.Estable

/-!
# R (diario §29): la "semilla disfrazada" en general

Una restricción de KP dice "q → ◇Kq para las q admitidas". Si el criterio de admisión se juzga
contra una **clase base** de modelos C (las verdades necesarias que se aceptan), q es cartesiana
cuando Kq se cumple en algún mundo de algún modelo de C.

* `semilla_caracterizacion`: si C admite q y admite la semilla
  σ_q = (p ∧ ¬Kp) ∨ ◇(q ∧ ¬◇Kq), entonces ningún modelo que cumpla TKP_C tiene una verdad desconocida.
* `semilla_necesaria` (contrarrecíproco): para que TKP_C sea compatible con una verdad desconocida,
  K◇(q ∧ ¬◇Kq) tiene que ser imposible en C para **toda** q cartesiana. La base ya tiene que
  contener, en forma débil, la cognoscibilidad de cada q cartesiana.
* `parche_atomico`: agregar a la base solo las instancias atómicas (p → ◇Kp) no basta; la semilla
  con q = ¬p sigue siendo cartesiana.
* `lsk_inmune`, `fan_inmune`: las salidas cuyo criterio se evalúa **dentro** del modelo (LSK de
  Wójcik, dominio de Fan) no son vulnerables, porque sus modelos certificados cumplen el principio
  para todo lo que admiten.
-/

namespace Fitch.Semilla

open Fitch.TennantIntuicionista (Fm evalC)

structure KModelo where
  W : Type
  rk : W → W → Prop
  rm : W → W → Prop
  val : W → Prop

def ev (M : KModelo) (φ : Fm) (w : M.W) : Prop := evalC M.rk M.rm M.val φ w

/-- θ_q = ◇(q ∧ ¬◇Kq) y la semilla σ_q = (p ∧ ¬Kp) ∨ θ_q. -/
def thetaF (q : Fm) : Fm := .dia (.and q (Fm.neg (.dia (.K q))))
def semillaF (q : Fm) : Fm := .or (.and .p (Fm.neg (.K .p))) (thetaF q)
def mooreF : Fm := .and .p (Fm.neg (.K .p))

/-- q es cartesiana respecto de la clase base C. -/
def Cart (C : KModelo → Prop) (φ : Fm) : Prop := ∃ M, C M ∧ ∃ v, ev M (.K φ) v

/-- TKP con criterio juzgado en C, en todos los mundos de N. -/
def TKP (C : KModelo → Prop) (N : KModelo) : Prop :=
  ∀ φ, Cart C φ → ∀ w, ev N φ w → ev N (.dia (.K φ)) w

theorem semilla_caracterizacion (C : KModelo → Prop) (N : KModelo) (refl : ∀ w, N.rk w w)
    (h : TKP C N) (q : Fm) (hq : Cart C q) (hs : Cart C (semillaF q)) :
    ∀ w, ¬ ev N mooreF w := by
  intro w hm
  obtain ⟨u, _, hku⟩ := h _ hs w (Or.inl hm)
  have hth : ∀ x, ¬ ev N (thetaF q) x := by
    rintro x ⟨y, _, hqy, hny⟩
    exact hny (h q hq y hqy)
  have hp : ∀ x, N.rk u x → ev N mooreF x := by
    intro x hx
    cases hku x hx with
    | inl h => exact h
    | inr h => exact absurd h (hth x)
  exact (hp u (refl u)).2 (fun x hx => (hp x hx).1)

/-- Basta con que K θ_q se cumpla en algún modelo de C para que la semilla sea cartesiana. -/
theorem semilla_cart_de_theta (C : KModelo → Prop) (q : Fm)
    (h : ∃ M, C M ∧ ∃ v, ev M (.K (thetaF q)) v) : Cart C (semillaF q) := by
  obtain ⟨M, hM, v, hv⟩ := h
  exact ⟨M, hM, v, fun u hu => Or.inr (hv u hu)⟩

/-- **Condición necesaria.** Si algún modelo con K factivo cumple TKP_C y tiene una verdad
desconocida, entonces para toda q cartesiana en C, K◇(q ∧ ¬◇Kq) es imposible en C. -/
theorem semilla_necesaria (C : KModelo → Prop) (N : KModelo) (refl : ∀ w, N.rk w w)
    (h : TKP C N) (w0 : N.W) (hm : ev N mooreF w0) :
    ∀ q, Cart C q → ¬ ∃ M, C M ∧ ∃ v, ev M (.K (thetaF q)) v :=
  fun q hq ht => semilla_caracterizacion C N refl h q hq (semilla_cart_de_theta C q ht) w0 hm

/-! ## Lectura 1 como caso particular, y el parche atómico -/

/-- Base de la lectura 1: K factivo (cualquier ◇). -/
def C0 (M : KModelo) : Prop := ∀ w, M.rk w w

/-- Base con el parche atómico: además, p → ◇Kp en todos los mundos. -/
def C1 (M : KModelo) : Prop := (∀ w, M.rk w w) ∧ ∀ w, ev M (.imp .p (.dia (.K .p))) w

/-- Testigo de 2 mundos (hallado por búsqueda exhaustiva): K es la identidad, ◇ va de 1 a 0, y p
es falsa en todas partes. Está en C1 (la instancia atómica vale de forma vacía) y en el mundo 1
se cumple K◇(¬p ∧ ¬◇K¬p). -/
def testigo1 : KModelo := ⟨Bool, Eq, fun a b => a = true ∧ b = false, fun _ => False⟩

theorem testigo1_en_C1 : C1 testigo1 :=
  ⟨fun _ => rfl, fun _ h => absurd h id⟩

theorem testigo1_theta : ev testigo1 (.K (thetaF (Fm.neg .p))) true := by
  intro u hu
  subst hu
  refine ⟨false, ⟨rfl, rfl⟩, fun h => h, ?_⟩
  rintro ⟨y, ⟨h1, _⟩, _⟩
  exact Bool.noConfusion h1

/-- ¬p es cartesiana en C1. -/
theorem negp_cart_C1 : Cart C1 (Fm.neg .p) :=
  ⟨testigo1, testigo1_en_C1, true, fun _ _ h => h⟩

/-- **El parche atómico no basta:** con la base C1, ningún modelo que cumpla TKP tiene una verdad
desconocida. -/
theorem parche_atomico (N : KModelo) (refl : ∀ w, N.rk w w) (h : TKP C1 N) :
    ∀ w, ¬ ev N mooreF w :=
  semilla_caracterizacion C1 N refl h (Fm.neg .p) negp_cart_C1
    (semilla_cart_de_theta C1 _ ⟨testigo1, testigo1_en_C1, true, testigo1_theta⟩)

/-! ## Inmunidad de los criterios internos -/

open Fitch.Kripke (K Dia moore) in
/-- **Criterio general de inmunidad.** Si un modelo cumple una restricción (para las q que admite,
q → ◇Kq) y tiene una verdad desconocida p, el criterio no admite ninguna semilla
(p ∧ ¬Kp) ∨ ◇(q ∧ ¬◇Kq) con q admitida. -/
theorem inmunidad {W : Type} (Adm : (W → Prop) → Prop) (Rk Rm : W → W → Prop)
    (refl : ∀ w, Rk w w)
    (kp : ∀ q, Adm q → ∀ w, q w → Dia Rm (K Rk q) w)
    (p : W → Prop) (w0 : W) (hm : moore Rk p w0) (q : W → Prop) (hq : Adm q) :
    ¬ Adm (fun x => moore Rk p x ∨ Dia Rm (fun y => q y ∧ ¬ Dia Rm (K Rk q) y) x) := by
  intro hs
  have hth : ∀ x, ¬ Dia Rm (fun y => q y ∧ ¬ Dia Rm (K Rk q) y) x := by
    rintro x ⟨y, _, hqy, hny⟩
    exact hny (kp q hq y hqy)
  obtain ⟨u, _, hku⟩ := kp _ hs w0 (Or.inl hm)
  have hp : ∀ x, Rk u x → moore Rk p x := fun x hx =>
    (hku x hx).elim id (fun h => absurd h (hth x))
  exact (hp u (refl u)).2 (fun x hx => (hp x hx).1)

open Fitch.Kripke (K Dia moore) in
/-- LSK (Wójcik): en su modelo certificado, LSK vale para **toda** proposición; la semilla no hace
daño porque su condición "φ ∧ ◇□φ" se evalúa en el modelo, con el principio ya vigente. -/
theorem lsk_inmune :
    ∃ (Rk Rm : Bool → Bool → Prop) (p : Bool → Prop) (w : Bool),
      (∀ w, Rk w w) ∧ Fitch.Estable.LSK Rk Rm ∧ moore Rk p w := by
  obtain ⟨c, refl, p, w, hp, hn⟩ := Fitch.Estable.lsk_nono
  exact ⟨_, _, p, w, refl, Fitch.Estable.lsk_de_condicion _ _ c, hp, hn⟩

open Fitch.Salidas in
/-- Fan (dominio global de 3 estados): ninguna semilla (p, q del dominio) pertenece al dominio,
para toda p con una verdad desconocida. Se revisan todas las proposiciones del modelo. -/
theorem fan_inmune :
    dominioG.all (fun p => dominioG.all (fun q =>
      !((List.finRange 3).any (fun a => p a && !kG p a)) ||
      !enG (fun x => (p x && !kG p x) ||
        diaG (fun y => q y && !diaG (kG q) y) x))) = true := by decide

end Fitch.Semilla

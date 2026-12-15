/-
Kamm frente a Otsuka sobre el lazo (diario §25–26). Rasgos y fuentes: z3/f7_intencion.py y textos/fichas.md.
Ing. Luis Campozano, MBA; formalización con Claude (Anthropic).
-/
import Mathlib.Tactic

namespace Tranvia.Intencion

inductive C | fiesta | seis | puente | lazo
  deriving DecidableEq, Repr

/-- sin el efecto, la meta fracasa -/
def sirve : C → Bool | .fiesta => false | .seis => false | .puente => true | .lazo => true
/-- el agente no actuaría si creyera que el efecto no ocurrirá -/
def condicion : C → Bool | _ => true
/-- el daño evitado es consecuencia del acto, comparando QUIÉN muere -/
def consRes : C → Bool | .fiesta => true | .seis => true | .puente => false | .lazo => false
/-- ídem, comparando también CÓMO (ruta / lado) -/
def consSuc : C → Bool | .fiesta => true | .seis => true | .puente => false | .lazo => true

/-- Veredictos textuales: Otsuka 2008 (seis, n. 25) y Kamm 2007 (§III fiesta, §IX lazo). -/
def otsuka : C → Bool | .fiesta => false | .seis => false | .puente => true | .lazo => true
def kamm : C → Bool | .fiesta => false | .seis => false | .puente => true | .lazo => false

/-- K-1: el criterio de Anscombe–Bennett (actuar «para que» = condición de la acción)
contradice el veredicto compartido de la fiesta. -/
theorem K1 : condicion .fiesta ≠ kamm .fiesta ∧ condicion .fiesta ≠ otsuka .fiesta := by decide

/-- K-2: el principio de mitigación con grano «resultado» es exactamente Otsuka. -/
theorem K2_otsuka : ∀ c, (sirve c && !consRes c) = otsuka c := by intro c; cases c <;> rfl

/-- K-2: el mismo principio con grano «suceso» es exactamente Kamm. -/
theorem K2_kamm : ∀ c, (sirve c && !consSuc c) = kamm c := by intro c; cases c <;> rfl

/-- K-3 (revisada): ninguna regla que use solo sirve, condición y consecuencia por resultado
reproduce a Kamm: puente y lazo son indistinguibles con esos rasgos. -/
theorem K3_kamm_necesita_suceso :
    ∀ f : Bool → Bool → Bool → Bool, ¬ ∀ c, f (sirve c) (condicion c) (consRes c) = kamm c := by
  intro f h
  have hpl : kamm .puente = kamm .lazo := (h .puente).symm.trans (h .lazo)
  exact absurd hpl (by decide)

/-- K-3 (revisada): a Otsuka le basta «sirve», sin noción de consecuencia. -/
theorem K3_otsuka_basta_sirve : ∀ c, sirve c = otsuka c := by intro c; cases c <;> rfl



/-- Auditoría 2, Otsuka n. 26: con la meta «minimizar muertes», el golpe sirve también en «seis». -/
def sirveMin : C → Bool | .fiesta => false | _ => true

/-- Con esa meta, «sirve» ya no basta para Otsuka… -/
theorem n26_sirve_no_basta : ¬ ∀ c, sirveMin c = otsuka c := fun h => absurd (h .seis) (by decide)

/-- …pero M con grano «resultado» sigue reproduciéndolo. -/
theorem n26_mit_resultado : ∀ c, (sirveMin c && !consRes c) = otsuka c := by intro c; cases c <;> rfl

end Tranvia.Intencion

/-! ## Granos de consecuencias (diario §28; z3/f8_granos.py) -/
namespace Tranvia.Granos

inductive C | fiesta | seis | puente | lazo | circulo
  deriving DecidableEq, Repr

inductive Grano | resultado | trayectoria | historia
  deriving DecidableEq, Repr

def sirve : C → Bool | .fiesta => false | .seis => false | _ => true

/-- Con el acto y sin el efecto, ¿el daño difiere del de no actuar, con el grano dado? -/
def cons : Grano → C → Bool
  | .resultado, .fiesta => true | .resultado, .seis => true | .resultado, _ => false
  | .trayectoria, .puente => false | .trayectoria, _ => true
  | .historia, _ => true

/-- Principio de mitigación: se actúa «para que» e sii e sirve y no solo evita daño causado por el acto. -/
def M (g : Grano) (c : C) : Bool := sirve c && !cons g c

def kamm : C → Bool | .puente => true | _ => false
def otsuka : C → Option Bool
  | .fiesta => some false | .seis => some false | .puente => some true | .lazo => some true | .circulo => none

/-- G-1: con grano «historia», M declara no buscado TODO efecto, también en el puente
(contra el veredicto compartido). -/
theorem G1 : ∀ c, M .historia c = false := by intro c; cases c <;> rfl

theorem G1_puente : M .historia .puente ≠ kamm .puente := by decide

/-- G-2: grano «trayectoria» = Kamm en los 5 casos (incluido el círculo perfecto, n. 13). -/
theorem G2_kamm : ∀ c, M .trayectoria c = kamm c := by intro c; cases c <;> rfl

/-- G-2: grano «resultado» = Otsuka en los 4 casos que juzga. -/
theorem G2_otsuka : ∀ c, ∀ v, otsuka c = some v → M .resultado c = v := by
  intro c v h; cases c <;> simp [otsuka] at h <;> subst h <;> rfl

/-- G-3: de los tres granos, solo «trayectoria» reproduce a Kamm. -/
theorem G3 : ∀ g, (∀ c, M g c = kamm c) ↔ g = .trayectoria := by
  intro g; cases g
  · simp only [reduceCtorEq, iff_false, not_forall]; exact ⟨.lazo, by decide⟩
  · simp only [iff_true]; exact G2_kamm
  · simp only [reduceCtorEq, iff_false, not_forall]; exact ⟨.puente, by decide⟩

end Tranvia.Granos

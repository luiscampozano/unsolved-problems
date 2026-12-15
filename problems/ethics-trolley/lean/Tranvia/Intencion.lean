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

end Tranvia.Intencion

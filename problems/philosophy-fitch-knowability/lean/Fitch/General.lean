/-!
# F3 — Núcleo en la semántica S2 (operadores arbitrarios: el "menú" de piezas)

Pre-registro: diario, §11.1 (S2) e hipótesis H1, H2 y H3.

Las proposiciones son predicados `W → Prop` (el álgebra de Boole de los subconjuntos de `W`).
`K`, `Bx` (□) y `Dx` (◇) son operaciones **cualesquiera** sobre proposiciones: no se supone que sean normales.
Cada regla de la prueba (SEP §2) entra como hipótesis explícita:

* (A) distribución: K(p ∧ q) ⊢ Kp ∧ Kq
* (B) factividad:   Kp ⊢ p
* (C) necesitación, en la forma que la prueba usa: □⊤
* (D) □¬p ⊢ ¬◇p
* (KP) p ⊢ ◇Kp

H3: (C) y (D) solo sirven para obtener ◇⊥ = ⊥ ("lo imposible no es posible").
-/

namespace Fitch.General

variable {W : Type}

abbrev Pr (W : Type) := W → Prop

def conj (p q : Pr W) : Pr W := fun w => p w ∧ q w
def neg (p : Pr W) : Pr W := fun w => ¬ p w
def bot : Pr W := fun _ => False
def top : Pr W := fun _ => True

/-- Las reglas, como hipótesis separables. -/
def A (K : Pr W → Pr W) : Prop := ∀ p q w, K (conj p q) w → K p w ∧ K q w
def B (K : Pr W → Pr W) : Prop := ∀ p w, K p w → p w
def C (Bx : Pr W → Pr W) : Prop := ∀ w, Bx top w
def D (Bx Dx : Pr W → Pr W) : Prop := ∀ p w, Bx (neg p) w → ¬ Dx p w
def DiaBot (Dx : Pr W → Pr W) : Prop := ∀ w, ¬ Dx bot w
def KP (K Dx : Pr W → Pr W) : Prop := ∀ p w, p w → Dx (K p) w
def Omni (K : Pr W → Pr W) : Prop := ∀ p w, p w → K p w

/-- **H3, primera mitad:** (C) y (D) implican ◇⊥ = ⊥. -/
theorem CD_implica_DiaBot (Bx Dx : Pr W → Pr W) (hC : C Bx) (hD : D Bx Dx) : DiaBot Dx := by
  intro w
  have hneg : (neg (bot : Pr W)) = top := funext fun _ => propext ⟨fun _ => trivial, fun _ h => h⟩
  exact hD bot w (hneg ▸ hC w)

/-- Con (A) y (B), ninguna oración de Moore se sabe: K(p ∧ ¬Kp) es la proposición vacía. -/
theorem K_moore_vacio (K : Pr W → Pr W) (hA : A K) (hB : B K) (p : Pr W) :
    K (conj p (neg (K p))) = bot := by
  funext w
  apply propext
  constructor
  · intro h
    obtain ⟨hk, hkn⟩ := hA p (neg (K p)) w h
    exact hB (neg (K p)) w hkn hk
  · intro h; exact h.elim

/-- **H2 en S2:** sin lógica clásica, {A, B, ◇⊥=⊥, KP} solo da p → ¬¬Kp. -/
theorem fitch_intuicionista (K Dx : Pr W → Pr W) (hA : A K) (hB : B K) (hDB : DiaBot Dx)
    (hKP : KP K Dx) (p : Pr W) (w : W) (hp : p w) : ¬¬ K p w := by
  intro hnk
  have h := hKP (conj p (neg (K p))) w ⟨hp, hnk⟩
  rw [K_moore_vacio K hA hB p] at h
  exact hDB w h

/-- **H1 y H3:** con lógica clásica, {A, B, ◇⊥=⊥, KP} implica omnisciencia. -/
theorem fitch_minimo (K Dx : Pr W → Pr W) (hA : A K) (hB : B K) (hDB : DiaBot Dx)
    (hKP : KP K Dx) : Omni K :=
  fun p w hp => Classical.byContradiction (fitch_intuicionista K Dx hA hB hDB hKP p w hp)

/-- **H1:** la forma de la SEP, con las cuatro reglas (A)–(D). -/
theorem fitch_sep (K Bx Dx : Pr W → Pr W) (hA : A K) (hB : B K) (hC : C Bx) (hD : D Bx Dx)
    (hKP : KP K Dx) : Omni K :=
  fitch_minimo K Dx hA hB (CD_implica_DiaBot Bx Dx hC hD) hKP

/-- (B) solo se usa en una instancia: K¬Kp ⊢ ¬Kp, que es la factividad aplicada a una
proposición del tipo "no se sabe que p". Versión con esa factividad restringida (B⁻). -/
def Bmenos (K : Pr W → Pr W) : Prop := ∀ p w, K (neg (K p)) w → ¬ K p w

theorem fitch_factividad_restringida (K Dx : Pr W → Pr W) (hA : A K) (hB : Bmenos K)
    (hDB : DiaBot Dx) (hKP : KP K Dx) : Omni K := by
  intro p w hp
  apply Classical.byContradiction
  intro hnk
  have h := hKP (conj p (neg (K p))) w ⟨hp, hnk⟩
  have hv : K (conj p (neg (K p))) = bot := by
    funext v; apply propext; constructor
    · intro hk
      obtain ⟨h1, h2⟩ := hA p (neg (K p)) v hk
      exact hB p v h2 h1
    · intro h; exact h.elim
  rw [hv] at h
  exact hDB w h

/-- **Explica el resultado de la salida paraconsistente** (`z3/paraconsistente.py`): sin usar
(A), (B) ni la lógica clásica, KP y ◇⊥ = ⊥ implican que ninguna verdad está **del todo** fuera
del conocimiento: si Kp no vale en ningún punto, p tampoco. En la Lógica de la Paradoja (LP),
donde "designado" es "distinto de ⊥", esto dice que toda verdad queda (al menos) designadamente
sabida. Por eso la salida paraconsistente solo da verdades desconocidas en álgebras con más
valores no designados que ⊥. -/
theorem kp_sin_ignorancia_total (K Dx : Pr W → Pr W) (hDB : DiaBot Dx) (hKP : KP K Dx)
    (p : Pr W) (hK : ∀ v, ¬ K p v) : ∀ w, ¬ p w := by
  intro w hp
  have hvac : K p = bot := funext fun v => propext ⟨fun h => hK v h, fun h => h.elim⟩
  have h := hKP p w hp
  rw [hvac] at h
  exact hDB w h

end Fitch.General

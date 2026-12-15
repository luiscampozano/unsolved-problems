import Fitch.TennantSintactico

/-!
# I1 (diario §29): las dos lecturas de Tennant en semántica intuicionista

Inmersión **profunda**: las fórmulas son datos (`Fm`) y el forzamiento usa un preorden de
información `le`, como en las semánticas de Kripke para lógica modal intuicionista (Fischer Servi;
Simpson 1994).
* → y K miran a todos los estados de información futuros.
* ◇ es existencial.
* K es factivo (`rk` reflexiva).

* `colapso_intuicionista`: el colapso de la lectura 1 vale en **todo** modelo intuicionista. No
  usa persistencia ni condiciones de marco, solo que `le` y `rk` sean reflexivas. Por completitud
  de la lógica modal intuicionista respecto de sus modelos (Simpson 1994; argumento fuera de
  Lean), eso significa inconsistencia intuicionista.
* `psi_cartesiana_int`: Kψ se fuerza en un modelo intuicionista (el testigo clásico con orden
  discreto), así que ψ es cartesiana también con lógica base intuicionista (por corrección).
* `lectura2_intuicionista`: el modelo de la lectura 2, visto como modelo intuicionista, cumple
  TKP para toda fórmula cartesiana y tiene una verdad desconocida.
-/

namespace Fitch.TennantIntuicionista

inductive Fm where
  | p | bot
  | and (a b : Fm) | or (a b : Fm) | imp (a b : Fm)
  | K (a : Fm) | dia (a : Fm)

def Fm.neg (a : Fm) : Fm := .imp a .bot

structure IModelo (W : Type) where
  le : W → W → Prop
  rk : W → W → Prop
  rm : W → W → Prop
  val : W → Prop

variable {W : Type}

/-- Forzamiento intuicionista. -/
def fuerza (M : IModelo W) : Fm → W → Prop
  | .p, w => M.val w
  | .bot, _ => False
  | .and a b, w => fuerza M a w ∧ fuerza M b w
  | .or a b, w => fuerza M a w ∨ fuerza M b w
  | .imp a b, w => ∀ v, M.le w v → fuerza M a v → fuerza M b v
  | .K a, w => ∀ v, M.le w v → ∀ u, M.rk v u → fuerza M a u
  | .dia a, w => ∃ u, M.rm w u ∧ fuerza M a u

/-- La fórmula testigo ψ = (p ∧ ¬Kp) ∨ ◇(p ∧ ¬◇Kp). -/
def psiF : Fm := .or (.and .p (Fm.neg (.K .p))) (.dia (.and .p (Fm.neg (.dia (.K .p)))))

/-- **Lectura 1, intuicionista.** En todo modelo intuicionista con `le` y `rk` reflexivas: si TKP
para p se fuerza en todo estado y TKP para ψ se fuerza en w0, la oración de Moore no se fuerza en w0. -/
theorem colapso_intuicionista (M : IModelo W) (le_refl : ∀ w, M.le w w) (rk_refl : ∀ w, M.rk w w)
    (tkp_p : ∀ w, fuerza M (.imp .p (.dia (.K .p))) w)
    (w0 : W) (tkp_psi : fuerza M (.imp psiF (.dia (.K psiF))) w0) :
    ¬ fuerza M (.and .p (Fm.neg (.K .p))) w0 := by
  intro hm
  obtain ⟨u, _, hku⟩ := tkp_psi w0 (le_refl w0) (Or.inl hm)
  -- θ = ◇(p ∧ ¬◇Kp) no se fuerza en ningún estado
  have hth : ∀ x, ¬ fuerza M (.dia (.and .p (Fm.neg (.dia (.K .p))))) x := by
    rintro x ⟨y, _, hpy, hny⟩
    exact hny y (le_refl y) (tkp_p y y (le_refl y) hpy)
  -- todo estado epistémicamente accesible desde un futuro de u fuerza p ∧ ¬Kp
  have hm' : ∀ v, M.le u v → ∀ x, M.rk v x → fuerza M (.and .p (Fm.neg (.K .p))) x := by
    intro v hv x hx
    cases hku v hv x hx with
    | inl h => exact h
    | inr h => exact absurd h (hth x)
  have hKp : fuerza M (.K .p) u := fun v hv x hx => (hm' v hv x hx).1
  exact (hm' u (le_refl u) u (rk_refl u)).2 u (le_refl u) hKp

/-! ## Modelos con orden discreto: el forzamiento intuicionista coincide con la verdad clásica -/

/-- Verdad clásica de una fórmula en un modelo de Kripke (mismos operadores que `Fitch.Kripke`). -/
def evalC (Rk Rm : W → W → Prop) (val : W → Prop) : Fm → W → Prop
  | .p, w => val w
  | .bot, _ => False
  | .and a b, w => evalC Rk Rm val a w ∧ evalC Rk Rm val b w
  | .or a b, w => evalC Rk Rm val a w ∨ evalC Rk Rm val b w
  | .imp a b, w => evalC Rk Rm val a w → evalC Rk Rm val b w
  | .K a, w => Fitch.Kripke.K Rk (evalC Rk Rm val a) w
  | .dia a, w => Fitch.Kripke.Dia Rm (evalC Rk Rm val a) w

/-- Un modelo clásico visto como intuicionista, con orden discreto (`le` = igualdad). -/
def discreto (Rk Rm : W → W → Prop) (val : W → Prop) : IModelo W := ⟨Eq, Rk, Rm, val⟩

theorem fuerza_discreto (Rk Rm : W → W → Prop) (val : W → Prop) :
    ∀ (φ : Fm) (w : W), fuerza (discreto Rk Rm val) φ w ↔ evalC Rk Rm val φ w := by
  intro φ
  induction φ with
  | p => intro w; exact Iff.rfl
  | bot => intro w; exact Iff.rfl
  | and a b iha ihb => intro w; exact and_congr (iha w) (ihb w)
  | or a b iha ihb => intro w; exact or_congr (iha w) (ihb w)
  | imp a b iha ihb =>
    intro w
    constructor
    · intro h ha; exact (ihb w).1 (h w rfl ((iha w).2 ha))
    · intro h v hv ha; subst hv; exact (ihb _).2 (h ((iha _).1 ha))
  | K a iha =>
    intro w
    constructor
    · intro h u hu; exact (iha u).1 (h w rfl u hu)
    · intro h v hv u hu; subst hv; exact (iha u).2 (h u hu)
  | dia a iha =>
    intro w
    constructor
    · rintro ⟨u, hu, ha⟩; exact ⟨u, hu, (iha u).1 ha⟩
    · rintro ⟨u, hu, ha⟩; exact ⟨u, hu, (iha u).2 ha⟩

/-- Con orden discreto se cumplen la persistencia y las condiciones de marco de Fischer Servi /
Simpson (F1, F2): el testigo es un modelo intuicionista legítimo. -/
theorem discreto_es_IK (Rk Rm : W → W → Prop) (val : W → Prop) :
    let M := discreto Rk Rm val
    (∀ w, M.le w w) ∧ (∀ a b c, M.le a b → M.le b c → M.le a c) ∧
    (∀ w v, M.le w v → M.val w → M.val v) ∧
    (∀ w v u, M.le w v → M.rm w u → ∃ u', M.rm v u' ∧ M.le u u') ∧
    (∀ w u v, M.rm w u → M.le u v → ∃ w', M.le w w' ∧ M.rm w' v) := by
  refine ⟨fun _ => rfl, fun _ _ _ h1 h2 => h1.trans h2, fun _ _ h hv => h ▸ hv,
    fun w v u h hu => ⟨u, h ▸ hu, rfl⟩, fun w u v hu h => ⟨w, rfl, h ▸ hu⟩⟩

open Fitch.TennantSintactico in
/-- **ψ es cartesiana también con base intuicionista:** Kψ se fuerza en el mundo 0 del testigo
de 3 mundos, visto como modelo intuicionista discreto. -/
theorem psi_cartesiana_int : fuerza (discreto rkT rmT pT) (.K psiF) 0 :=
  (fuerza_discreto rkT rmT pT (.K psiF) 0).2 psi_cartesiana

open Fitch.TennantSintactico in
/-- Control: en ese modelo, el mundo 1 fuerza la oración de Moore y ψ. -/
theorem psi_en_moore_int :
    fuerza (discreto rkT rmT pT) (.and .p (Fm.neg (.K .p))) 1 ∧
    fuerza (discreto rkT rmT pT) psiF 1 :=
  ⟨(fuerza_discreto rkT rmT pT _ 1).2 psi_en_moore.1, (fuerza_discreto rkT rmT pT _ 1).2 psi_en_moore.2⟩

/-- **Lectura 2, intuicionista.** En el modelo de dos estados (orden discreto, K y ◇ totales,
p solo en `true`): TKP se fuerza para toda fórmula cuya Kφ se fuerce en algún estado (cartesiana
módulo las verdades del modelo), y `true` fuerza la oración de Moore. -/
theorem lectura2_intuicionista :
    let M := discreto (W := Bool) (fun _ _ => True) (fun _ _ => True) (fun b => b = true)
    fuerza M (.and .p (Fm.neg (.K .p))) true ∧
    ∀ φ : Fm, (∃ v, fuerza M (.K φ) v) → ∀ w, fuerza M (.imp φ (.dia (.K φ))) w := by
  intro M
  refine ⟨⟨rfl, fun v hv hk => ?_⟩, ?_⟩
  · subst hv; exact Bool.noConfusion (hk true rfl false trivial)
  · rintro φ ⟨v, hv⟩ w x _ _
    exact ⟨v, trivial, hv⟩

end Fitch.TennantIntuicionista

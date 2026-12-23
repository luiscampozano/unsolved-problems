/-!
# F3b — Núcleo general de la paradoja del examen sorpresa (`N ≥ 1`)

Formalización en Lean 4 (sin Mathlib, sin tácticas de decisión nativa y sin axiomas extra) de los
choques mínimos del núcleo epistémico temporal (`H1a` / `H2` del pre-registro §11 y §12).

Alcance mínimo comprobado para todo `N ≥ 1` (`hN : 0 < N`, mundo real `w0`):
- `Obs_global` y `Ret_global` (o `Ret_ant_w0_r0` en el caso `A5b` de Binkley): alcance global / intertemporal.
- `T_w0_t0`, `D_w0_t0` y `KK_w0_t0`: bastan **únicamente en `w0` y en `t = 0`**.

Para `N = 1`, los teoremas `choque_n1_T` y `choque_n1_ES` no usan `Obs`, `Ret` ni `KK`,
y `choque_n1_D_KK` no usa `Obs` ni `Ret` (Binkley 1968, p. 130).

Referencias (ver `textos/citas.md`):
- Binkley (1968), *J. Philos.* 65(5):127–136 (pp. 129–134).
- Wright y Sudbury (1977), *Australas. J. Philos.* 55(1):41–58 (pp. 43–57).
- Chow (1998; v4 2011), *Amer. Math. Monthly* 105(1):41–51 (pp. 7–9).
-/

namespace SurpriseExam.Nucleo

/-- Modelo de Kripke multi-tiempo para una semana de `N` días (`0, …, N − 1`). -/
structure Modelo (W : Type) (N : Nat) where
  E : Fin N → W → Prop
  R : Fin N → W → W → Prop

/-- Existencia única del examen en el mundo `w`. -/
def Modelo.E_exacto {W : Type} {N : Nat} (M : Modelo W N) (w : W) : Prop :=
  (∃ d : Fin N, M.E d w) ∧ ∀ d₁ d₂ : Fin N, M.E d₁ w → M.E d₂ w → d₁ = d₂

/-- Operador de conocimiento en la víspera del día `t`: `K_t P w`. -/
def Modelo.K {W : Type} {N : Nat} (M : Modelo W N) (t : Fin N) (P : W → Prop) (w : W) : Prop :=
  ∀ v : W, M.R t w v → P v

/-- Sorpresa no autorreferencial en `w`: si hay examen el día `d`, no se sabe en su víspera. -/
def Modelo.S {W : Type} {N : Nat} (M : Modelo W N) (w : W) : Prop :=
  ∀ d : Fin N, M.E d w → ¬ M.K d (M.E d) w

/-- Conjunción del anuncio: existencia única y sorpresa. -/
def Modelo.Anuncio {W : Type} {N : Nat} (M : Modelo W N) (w : W) : Prop :=
  M.E_exacto w ∧ M.S w

/-- Conocimiento inicial del anuncio en `w0`, `t = 0`. -/
def Modelo.K_Anuncio {W : Type} {N : Nat} (M : Modelo W N) (hN : 0 < N) (w0 : W) : Prop :=
  M.K ⟨0, hN⟩ M.Anuncio w0

/-! ## Hipótesis mínimas (locales en `w0`, `t = 0`) -/

def Modelo.T_w0_t0 {W : Type} {N : Nat} (M : Modelo W N) (hN : 0 < N) (w0 : W) : Prop :=
  M.R ⟨0, hN⟩ w0 w0

def Modelo.D_w0_t0 {W : Type} {N : Nat} (M : Modelo W N) (hN : 0 < N) (w0 : W) : Prop :=
  ∃ v : W, M.R ⟨0, hN⟩ w0 v

def Modelo.KK_w0_t0 {W : Type} {N : Nat} (M : Modelo W N) (hN : 0 < N) (w0 : W) : Prop :=
  ∀ u v : W, M.R ⟨0, hN⟩ w0 u → M.R ⟨0, hN⟩ u v → M.R ⟨0, hN⟩ w0 v

/-- Anticipación de Binkley `A5b` restringida a `w0` y `r = 0`: `R_0 w0 u ∧ R_t u v → R_0 w0 v`. -/
def Modelo.Ret_ant_w0_r0 {W : Type} {N : Nat} (M : Modelo W N) (hN : 0 < N) (w0 : W) : Prop :=
  ∀ (t : Fin N), 0 < t.val → ∀ u v : W, M.R ⟨0, hN⟩ w0 u → M.R t u v → M.R ⟨0, hN⟩ w0 v

/-! ## Hipótesis globales y versiones locales auxiliares (para contramodelos) -/

def Modelo.T_global {W : Type} {N : Nat} (M : Modelo W N) : Prop :=
  ∀ (t : Fin N) (w : W), M.R t w w

def Modelo.D_global {W : Type} {N : Nat} (M : Modelo W N) : Prop :=
  ∀ (t : Fin N) (w : W), ∃ v : W, M.R t w v

def Modelo.KK_global {W : Type} {N : Nat} (M : Modelo W N) : Prop :=
  ∀ (t : Fin N) (w u v : W), M.R t w u → M.R t u v → M.R t w v

def Modelo.Obs_global {W : Type} {N : Nat} (M : Modelo W N) : Prop :=
  ∀ (t : Fin N) (w : W),
    (∀ j : Fin N, j.val < t.val → ¬ M.E j w) →
    ∀ v : W, M.R t w v → ∀ j : Fin N, j.val < t.val → ¬ M.E j v

def Modelo.Obs_local {W : Type} {N : Nat} (M : Modelo W N) (w0 : W) : Prop :=
  ∀ (t : Fin N),
    (∀ j : Fin N, j.val < t.val → ¬ M.E j w0) →
    ∀ v : W, M.R t w0 v → ∀ j : Fin N, j.val < t.val → ¬ M.E j v

def Modelo.Ret_global {W : Type} {N : Nat} (M : Modelo W N) : Prop :=
  ∀ (r t : Fin N), r.val < t.val → ∀ w v : W, M.R t w v → M.R r w v

def Modelo.Ret_local {W : Type} {N : Nat} (M : Modelo W N) (w0 : W) : Prop :=
  ∀ (r t : Fin N), r.val < t.val → ∀ v : W, M.R t w0 v → M.R r w0 v

def Modelo.Ret_ant_global {W : Type} {N : Nat} (M : Modelo W N) : Prop :=
  ∀ (r t : Fin N), r.val < t.val → ∀ w u v : W, M.R r w u → M.R t u v → M.R r w v

/-! ## Utilidad clásica -/

private theorem existe_contraejemplo {α : Type} {P : α → Prop} (h : ¬ ∀ x, P x) :
    ∃ x, ¬ P x := by
  apply Classical.byContradiction
  intro hne
  apply h
  intro x
  apply Classical.byContradiction
  intro hnx
  exact hne ⟨x, hnx⟩

/-! ## Inducción hacia atrás general con `Ret_global` (`A5a`) y `KK_w0_t0` -/

/--
Para todo `N ≥ 1`, si `K_Anuncio`, `Obs_global`, `Ret_global` y `KK_w0_t0` valen,
ningún mundo accesible desde `w0` en `t = 0` tiene examen en un día `d ≥ N − k`.
-/
theorem eliminacion_hacia_atras {W : Type} {N : Nat} (M : Modelo W N) (hN : 0 < N) (w0 : W)
    (hKA : M.K_Anuncio hN w0)
    (hObs : M.Obs_global)
    (hRet : M.Ret_global)
    (hKK : M.KK_w0_t0 hN w0) :
    ∀ (k : Nat) (v : W), M.R ⟨0, hN⟩ w0 v → ∀ d : Fin N, N - k ≤ d.val → ¬ M.E d v := by
  intro k
  induction k with
  | zero =>
    intro v _ d hd
    have hlt := d.isLt
    omega
  | succ k ih =>
    intro v hv d hd hed
    have ⟨hEx_v, hS_v⟩ := hKA v hv
    have hnotK := hS_v d hed
    have ⟨u, hnu⟩ := existe_contraejemplo hnotK
    have hRdu : M.R d v u := Classical.byContradiction fun hnr => hnu (fun hr => False.elim (hnr hr))
    have hnotEu : ¬ M.E d u := fun heu => hnu (fun _ => heu)
    have hprev_v : ∀ j : Fin N, j.val < d.val → ¬ M.E j v := by
      intro j hj hej
      have heq := hEx_v.2 j d hej hed
      have := congrArg Fin.val heq
      omega
    have hprev_u : ∀ j : Fin N, j.val < d.val → ¬ M.E j u :=
      hObs d v hprev_v u hRdu
    have hR0vu : M.R ⟨0, hN⟩ v u := by
      by_cases h0 : d.val = 0
      · have heq : d = ⟨0, hN⟩ := Fin.ext h0
        simpa [heq] using hRdu
      · have hpos : (⟨0, hN⟩ : Fin N).val < d.val := by
          change 0 < d.val
          omega
        exact hRet ⟨0, hN⟩ d hpos v u hRdu
    have hR0u : M.R ⟨0, hN⟩ w0 u := hKK v u hv hR0vu
    have ⟨d', hd'⟩ := (hKA u hR0u).1.1
    by_cases hlt : d'.val < d.val
    · exact hprev_u d' hlt hd'
    · by_cases heq : d'.val = d.val
      · have hfin : d' = d := Fin.ext heq
        exact hnotEu (hfin ▸ hd')
      · exact ih u hR0u d' (by omega) hd'

/-- Corolario: la relación epistémica inicial `R_0` desde `w0` queda vacía. -/
theorem R0_vacia {W : Type} {N : Nat} (M : Modelo W N) (hN : 0 < N) (w0 : W)
    (hKA : M.K_Anuncio hN w0)
    (hObs : M.Obs_global)
    (hRet : M.Ret_global)
    (hKK : M.KK_w0_t0 hN w0) :
    ∀ v : W, ¬ M.R ⟨0, hN⟩ w0 v := by
  intro v hv
  have ⟨d, hd⟩ := (hKA v hv).1.1
  exact eliminacion_hacia_atras M hN w0 hKA hObs hRet hKK N v hv d (by omega) hd

/-! ## Los tres choques mínimos de F3a para todo `N ≥ 1` -/

/-- Choque mínimo 1 (con `T` solo en `w0`, `t = 0`). -/
theorem choque_general_T {W : Type} {N : Nat} (M : Modelo W N) (hN : 0 < N) (w0 : W)
    (hKA : M.K_Anuncio hN w0)
    (hObs : M.Obs_global)
    (hRet : M.Ret_global)
    (hKK : M.KK_w0_t0 hN w0)
    (hT : M.T_w0_t0 hN w0) : False :=
  R0_vacia M hN w0 hKA hObs hRet hKK w0 hT

/-- Choque mínimo 2 (con `D` solo en `w0`, `t = 0`). -/
theorem choque_general_D {W : Type} {N : Nat} (M : Modelo W N) (hN : 0 < N) (w0 : W)
    (hKA : M.K_Anuncio hN w0)
    (hObs : M.Obs_global)
    (hRet : M.Ret_global)
    (hKK : M.KK_w0_t0 hN w0)
    (hD : M.D_w0_t0 hN w0) : False :=
  let ⟨v, hv⟩ := hD
  R0_vacia M hN w0 hKA hObs hRet hKK v hv

/-- Choque mínimo 3 (con `E` y `S` en `w0`, sin `T` ni `D`). -/
theorem choque_general_ES {W : Type} {N : Nat} (M : Modelo W N) (hN : 0 < N) (w0 : W)
    (hE : M.E_exacto w0)
    (hS : M.S w0)
    (hKA : M.K_Anuncio hN w0)
    (hObs : M.Obs_global)
    (hRet : M.Ret_global)
    (hKK : M.KK_w0_t0 hN w0) : False := by
  have ⟨d, hd⟩ := hE.1
  have hnotK := hS d hd
  have ⟨u, hnu⟩ := existe_contraejemplo hnotK
  have hRdu : M.R d w0 u := Classical.byContradiction fun hnr => hnu (fun hr => False.elim (hnr hr))
  have hR0u : M.R ⟨0, hN⟩ w0 u := by
    by_cases h0 : d.val = 0
    · have heq : d = ⟨0, hN⟩ := Fin.ext h0
      simpa [heq] using hRdu
    · have hpos : (⟨0, hN⟩ : Fin N).val < d.val := by
        change 0 < d.val
        omega
      exact hRet ⟨0, hN⟩ d hpos w0 u hRdu
  exact R0_vacia M hN w0 hKA hObs hRet hKK u hR0u

/-! ## Dos choques generales con `Ret_ant` (Binkley `A5b`) -/

/--
Bajo `Ret_ant_w0_r0` (sin `KK`), ningún mundo accesible desde `w0` en `t = 0`
puede tener examen en un día `d > 0` con `N − k ≤ d`.
-/
theorem eliminacion_RetAnt {W : Type} {N : Nat} (M : Modelo W N) (hN : 0 < N) (w0 : W)
    (hKA : M.K_Anuncio hN w0)
    (hObs : M.Obs_global)
    (hRetAnt : M.Ret_ant_w0_r0 hN w0) :
    ∀ (k : Nat) (v : W), M.R ⟨0, hN⟩ w0 v → ∀ d : Fin N, 0 < d.val → N - k ≤ d.val → ¬ M.E d v := by
  intro k
  induction k with
  | zero =>
    intro v _ d _ hd
    have hlt := d.isLt
    omega
  | succ k ih =>
    intro v hv d hd_pos hd hed
    have ⟨hEx_v, hS_v⟩ := hKA v hv
    have hnotK := hS_v d hed
    have ⟨u, hnu⟩ := existe_contraejemplo hnotK
    have hRdu : M.R d v u := Classical.byContradiction fun hnr => hnu (fun hr => False.elim (hnr hr))
    have hnotEu : ¬ M.E d u := fun heu => hnu (fun _ => heu)
    have hprev_v : ∀ j : Fin N, j.val < d.val → ¬ M.E j v := by
      intro j hj hej
      have heq := hEx_v.2 j d hej hed
      have := congrArg Fin.val heq
      omega
    have hprev_u : ∀ j : Fin N, j.val < d.val → ¬ M.E j u :=
      hObs d v hprev_v u hRdu
    have hR0u : M.R ⟨0, hN⟩ w0 u := hRetAnt d hd_pos v u hv hRdu
    have ⟨d', hd'⟩ := (hKA u hR0u).1.1
    by_cases hlt : d'.val < d.val
    · exact hprev_u d' hlt hd'
    · by_cases heq : d'.val = d.val
      · have hfin : d' = d := Fin.ext heq
        exact hnotEu (hfin ▸ hd')
      · exact ih u hR0u d' (by omega) (by omega) hd'

theorem solo_dia0_RetAnt {W : Type} {N : Nat} (M : Modelo W N) (hN : 0 < N) (w0 : W)
    (hKA : M.K_Anuncio hN w0)
    (hObs : M.Obs_global)
    (hRetAnt : M.Ret_ant_w0_r0 hN w0) :
    ∀ v : W, M.R ⟨0, hN⟩ w0 v → M.E ⟨0, hN⟩ v := by
  intro v hv
  have ⟨d, hd⟩ := (hKA v hv).1.1
  by_cases h0 : d.val = 0
  · have heq : d = ⟨0, hN⟩ := Fin.ext h0
    exact heq ▸ hd
  · exfalso
    exact eliminacion_RetAnt M hN w0 hKA hObs hRetAnt N v hv d (by omega) (by omega) hd

/-- Con `Ret_ant` (`A5b`) y `T_w0_t0`, no se requiere `KK`. -/
theorem choque_general_RetAnt_T {W : Type} {N : Nat} (M : Modelo W N) (hN : 0 < N) (w0 : W)
    (hKA : M.K_Anuncio hN w0)
    (hObs : M.Obs_global)
    (hRetAnt : M.Ret_ant_w0_r0 hN w0)
    (hT : M.T_w0_t0 hN w0) : False := by
  have he0 := solo_dia0_RetAnt M hN w0 hKA hObs hRetAnt w0 hT
  have hnotK := (hKA w0 hT).2 ⟨0, hN⟩ he0
  exact hnotK (fun v hv => solo_dia0_RetAnt M hN w0 hKA hObs hRetAnt v hv)

/-- Con `Ret_ant` (`A5b`) y `D_w0_t0`, basta `KK_w0_t0`. -/
theorem choque_general_RetAnt_D_KK {W : Type} {N : Nat} (M : Modelo W N) (hN : 0 < N) (w0 : W)
    (hKA : M.K_Anuncio hN w0)
    (hObs : M.Obs_global)
    (hRetAnt : M.Ret_ant_w0_r0 hN w0)
    (hD : M.D_w0_t0 hN w0)
    (hKK : M.KK_w0_t0 hN w0) : False := by
  have ⟨v, hv⟩ := hD
  have he0 := solo_dia0_RetAnt M hN w0 hKA hObs hRetAnt v hv
  have hnotK := (hKA v hv).2 ⟨0, hN⟩ he0
  have ⟨u, hnu⟩ := existe_contraejemplo hnotK
  have hR0vu : M.R ⟨0, hN⟩ v u := Classical.byContradiction fun hnr => hnu (fun hr => False.elim (hnr hr))
  have hnotEu : ¬ M.E ⟨0, hN⟩ u := fun heu => hnu (fun _ => heu)
  have hR0u : M.R ⟨0, hN⟩ w0 u := hKK v u hv hR0vu
  exact hnotEu (solo_dia0_RetAnt M hN w0 hKA hObs hRetAnt u hR0u)

/-! ## Caso `N = 1` aparte (sin `Obs`, `Ret` ni `KK` en `T` y `E + S`) -/

private theorem n1_E0 {W : Type} (M : Modelo W 1) (w : W) (hE : M.E_exacto w) :
    M.E ⟨0, by decide⟩ w := by
  have ⟨d, hd⟩ := hE.1
  have heq : d = ⟨0, by decide⟩ := Fin.ext (by have := d.isLt; omega)
  exact heq ▸ hd

/-- En `N = 1`, `{Cierre, K_Anuncio, T_w0_t0}` es inconsistente (sin `Obs`, `Ret` ni `KK`). -/
theorem choque_n1_T {W : Type} (M : Modelo W 1) (w0 : W)
    (hKA : M.K_Anuncio (by decide) w0)
    (hT : M.T_w0_t0 (by decide) w0) : False := by
  have he0 := n1_E0 M w0 (hKA w0 hT).1
  have hnotK := (hKA w0 hT).2 ⟨0, by decide⟩ he0
  exact hnotK (fun v hv => n1_E0 M v (hKA v hv).1)

/-- Control de Luis en `N = 1`: `{Cierre, E, S, K_Anuncio}` es inconsistente (sin `T`, `D`, `Obs`, `Ret` ni `KK`). -/
theorem choque_n1_ES {W : Type} (M : Modelo W 1) (w0 : W)
    (hE : M.E_exacto w0)
    (hS : M.S w0)
    (hKA : M.K_Anuncio (by decide) w0) : False := by
  have he0 := n1_E0 M w0 hE
  have hnotK := hS ⟨0, by decide⟩ he0
  have ⟨u, hnu⟩ := existe_contraejemplo hnotK
  have hR0u : M.R ⟨0, by decide⟩ w0 u := Classical.byContradiction fun hnr => hnu (fun hr => False.elim (hnr hr))
  have hnotEu : ¬ M.E ⟨0, by decide⟩ u := fun heu => hnu (fun _ => heu)
  exact hnotEu (n1_E0 M u (hKA u hR0u).1)

/-- En `N = 1`, `{Cierre, D_w0_t0, KK_w0_t0, K_Anuncio}` es inconsistente (Binkley 1968, p. 130; sin `Obs` ni `Ret`). -/
theorem choque_n1_D_KK {W : Type} (M : Modelo W 1) (w0 : W)
    (hKA : M.K_Anuncio (by decide) w0)
    (hD : M.D_w0_t0 (by decide) w0)
    (hKK : M.KK_w0_t0 (by decide) w0) : False := by
  have ⟨v, hv⟩ := hD
  have he0 := n1_E0 M v (hKA v hv).1
  have hnotK := (hKA v hv).2 ⟨0, by decide⟩ he0
  have ⟨u, hnu⟩ := existe_contraejemplo hnotK
  have hR0vu : M.R ⟨0, by decide⟩ v u := Classical.byContradiction fun hnr => hnu (fun hr => False.elim (hnr hr))
  have hnotEu : ¬ M.E ⟨0, by decide⟩ u := fun heu => hnu (fun _ => heu)
  have hR0u : M.R ⟨0, by decide⟩ w0 u := hKK v u hv hR0vu
  exact hnotEu (n1_E0 M u (hKA u hR0u).1)

end SurpriseExam.Nucleo

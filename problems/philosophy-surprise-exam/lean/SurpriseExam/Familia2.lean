import SurpriseExam.Nucleo
import SurpriseExam.Contramodelos

/-!
# F4a — Familia 2: Soluciones epistémicas estáticas y modales (`F2-Q`, `F2-BC`)

Formalización en Lean 4 (sin Mathlib, sin tácticas de decisión nativa y sin axiomas extra),
reutilizando `SurpriseExam.Nucleo` y `SurpriseExam.Contramodelos`.

## Textos que formaliza cada variante (ver `textos/citas.md`)

- **`F2-Q` (Quine / Williams — dos reducciones):**
  - Williams, J. N. (2007), *"The Surprise Exam Paradoxes: Disentangling Two Reductios"*,
    *J. Philos. Res.* 32:67–94 (§§II, VIII, X) `[DIRECTA]`.
  - Kaplan, D. y Montague, R. (1960), *"A Paradox Regained"*, *Notre Dame J. Formal Logic*
    1(3):79–90 (pp. 80–82, `D1`, falacia `A2` vs. `A2'`) `[DIRECTA]`.
  - Wright, C. y Sudbury, A. (1977), *"The Paradox of the Unexpected Examination"*,
    *Australas. J. Philos.* 55(1):41–58 (pp. 48–49) `[DIRECTA]`.
  - Quine, W. V. O. (1953), *"On a So-Called Paradox"*, *Mind* 62(245):65–67 (pp. 65–66)
    `[INDIRECTA — reconstrucción citada vía Williams 2007, K&M 1960 y W&S 1977]`.
- **`F2-BC` (Binkley `A5b`/`A5c` y Chow `(‡)` sincrónico):**
  - Binkley, R. (1968), *"The Surprise Examination in Modal Logic"*, *J. Philos.*
    65(5):127–136 (pp. 129–135: `A1–A4, A5a–c`, pruebas pp. 130, 134–135) `[DIRECTA]`.
  - Chow, T. Y. (1998; v4 2011), *"The Surprise Examination or Unexpected Hanging Paradox"*,
    *Amer. Math. Monthly* 105(1):41–51 (§3, pp. 7–9, `(‡)`, `KD, KI, KE`) `[DIRECTA]`.
  - Sorensen, R. A. (1982), *"Recalcitrant Variations of the Prediction Paradox"*,
    *Australas. J. Philos.* 60(4):355–362 (pp. 359–360, `(2)`) `[DIRECTA]`.
-/

namespace SurpriseExam.Familia2

open SurpriseExam.Nucleo SurpriseExam.Contramodelos

/-! ## Predicados auxiliares sobre `Modelo` -/

/-- Simetría global de la relación epistémica (axioma `B`, junto con `T` y `KK` da `S5`). -/
def Sym_global {W : Type} {N : Nat} (M : Modelo W N) : Prop :=
  ∀ (t : Fin N) (w v : W), M.R t w v → M.R t v w

/-- Conocimiento inicial únicamente de la existencia única del examen (`K_0 E`). -/
def K_E {W : Type} {N : Nat} (M : Modelo W N) (hN : 0 < N) (w0 : W) : Prop :=
  M.K ⟨0, hN⟩ M.E_exacto w0

/-- Principio `A5c` de Binkley (1968, p. 133): `J_r P → ¬ J_r ¬ J_t P` (en `w`). -/
def A5c_modal {W : Type} {N : Nat} (M : Modelo W N) (r t : Fin N) (w : W) : Prop :=
  ∀ P : W → Prop, M.K r P w → ¬ M.K r (fun u => ¬ M.K t P u) w

/-- Condición de marco exacta correspondiente a `A5c`. -/
def A5c_frame {W : Type} {N : Nat} (M : Modelo W N) (r t : Fin N) (w : W) : Prop :=
  ∃ u : W, M.R r w u ∧ ∀ v : W, M.R t u v → M.R r w v

/-- `A5c` global para todo par de tiempos `r < t` y todo mundo `w`. -/
def A5c_global {W : Type} {N : Nat} (M : Modelo W N) : Prop :=
  ∀ (r t : Fin N), r.val < t.val → ∀ w : W, A5c_modal M r t w

/-! ## 1. `F2-Q` (Quine 1953 / Williams 2007): versión más fuerte en `S5` temporal -/

/--
Modelo `S5` temporal de `N + 1` mundos (`Fin (N + 1)`): los mundos `0, …, N − 1` tienen
examen en el día correspondiente y el mundo `N` no tiene examen.
En cada día `t`, los mundos con examen anterior ya se distinguen; entre los restantes
(incluido el mundo sin examen) hay indistinguibilidad total (`S5`).
-/
def m_F2Q (N : Nat) : Modelo (Fin (N + 1)) N where
  E d w := w.val = d.val
  R t w v := (w.val < t.val ∧ v = w) ∨ (t.val ≤ w.val ∧ t.val ≤ v.val)

/--
`F2-Q` abandona únicamente `K_Anuncio` y preserva `S5` completo (`T, D, B, KK`), `Obs` y
`Ret` globales para todo `N ≥ 1`. En todo día `d` (incluido el último día `N − 1`) el
examen ocurre y es sorpresa; en la víspera del último día siguen abiertas las opciones
"examen sorpresa en `N − 1`" y "sin examen".
-/
theorem F2Q_modelo_S5 (N : Nat) (hN : 0 < N) :
    let M := m_F2Q N
    M.T_global ∧ M.D_global ∧ Sym_global M ∧ M.KK_global ∧
    M.Obs_global ∧ M.Ret_global ∧
    (∀ d : Fin N,
      let wd : Fin (N + 1) := ⟨d.val, by omega⟩
      M.E_exacto wd ∧ M.S wd ∧ ¬ M.K_Anuncio hN wd) ∧
    (let dlast : Fin N := ⟨N - 1, by omega⟩
     let wlast : Fin (N + 1) := ⟨N - 1, by omega⟩
     let wnone : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
     M.R dlast wlast wlast ∧ M.R dlast wlast wnone ∧ ¬ M.E_exacto wnone) := by
  intro M
  have hT : M.T_global := by
    intro t w
    dsimp [M, m_F2Q]
    by_cases hlt : w.val < t.val
    · left; exact ⟨hlt, rfl⟩
    · right; exact ⟨by omega, by omega⟩
  refine ⟨hT, fun t w => ⟨w, hT t w⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t w v hR
    dsimp [M, m_F2Q] at hR ⊢
    rcases hR with ⟨hwlt, hvw⟩ | ⟨htw, htv⟩
    · subst hvw; left; exact ⟨hwlt, rfl⟩
    · right; exact ⟨htv, htw⟩
  · intro t w u v h1 h2
    dsimp [M, m_F2Q] at h1 h2 ⊢
    rcases h1 with ⟨_, huw⟩ | ⟨htw, htu⟩
    · subst huw; exact h2
    · rcases h2 with ⟨hult, _⟩ | ⟨_, htv⟩
      · omega
      · right; exact ⟨htw, htv⟩
  · intro t w hprev v hR j hj
    dsimp [M, m_F2Q] at hR ⊢
    have htw : t.val ≤ w.val := by
      by_cases hwlt : w.val < t.val
      · exfalso
        exact hprev ⟨w.val, by omega⟩ hwlt rfl
      · omega
    have htv : t.val ≤ v.val := by
      rcases hR with ⟨h1, _⟩ | ⟨_, h2⟩
      · omega
      · exact h2
    intro hveqj
    omega
  · intro r t hrt w v hR
    dsimp [M, m_F2Q] at hR ⊢
    rcases hR with ⟨hwlt, hvw⟩ | ⟨htw, htv⟩
    · by_cases hwr : w.val < r.val
      · left; exact ⟨hwr, hvw⟩
      · right; subst hvw; exact ⟨by omega, by omega⟩
    · right; exact ⟨by omega, by omega⟩
  · intro d wd
    refine ⟨⟨⟨d, rfl⟩, fun d₁ d₂ h1 h2 => Fin.ext (h1.symm.trans h2)⟩, ?_, ?_⟩
    · intro d' hd' hK
      have hdv : d'.val = d.val := hd'.symm
      let wnone : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
      have hR : M.R d' wd wnone := Or.inr ⟨by change d'.val ≤ d.val; omega, by change d'.val ≤ N; omega⟩
      have hbad : N = d'.val := hK wnone hR
      have hlt : d'.val < N := d'.isLt
      omega
    · intro hKA
      let wnone : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
      have hR : M.R ⟨0, hN⟩ wd wnone := Or.inr ⟨Nat.zero_le _, Nat.zero_le _⟩
      have ⟨d', hd'⟩ := (hKA wnone hR).1.1
      have hbad : N = d'.val := hd'
      have hlt : d'.val < N := d'.isLt
      omega
  · refine ⟨Or.inr ⟨Nat.le_refl (N - 1), Nat.le_refl (N - 1)⟩,
            Or.inr ⟨Nat.le_refl (N - 1), by change N - 1 ≤ N; omega⟩, ?_⟩
    intro ⟨⟨d', hd'⟩, _⟩
    have hbad : N = d'.val := hd'
    have hlt : d'.val < N := d'.isLt
    omega

/-- Reducción débil de Quine / Williams: con `Obs`, `Ret`, `KK` y `T` se refuta `K_Anuncio`. -/
theorem F2Q_reduccion_debil {W : Type} {N : Nat} (M : Modelo W N) (hN : 0 < N) (w0 : W)
    (hObs : M.Obs_global) (hRet : M.Ret_global)
    (hKK : M.KK_w0_t0 hN w0) (hT : M.T_w0_t0 hN w0) :
    ¬ M.K_Anuncio hN w0 :=
  fun hKA => choque_general_T M hN w0 hKA hObs hRet hKK hT

/--
Coste de `F2-Q` ante la baraja de Ayer / sobre sellado (`C7`): si el alumno sabe aunque
sea solo `E_exacto` (`K_E`), el último día `N − 1` no puede ser sorpresa (`¬S w0`).
-/
theorem F2Q_coste_KE_ultimo_dia {W : Type} {N : Nat} (M : Modelo W N) (hN : 0 < N) (w0 : W)
    (hE : M.E_exacto w0) (hKE : K_E M hN w0)
    (hObs : M.Obs_global) (hRet : M.Ret_global)
    (hElast : M.E ⟨N - 1, by omega⟩ w0) : ¬ M.S w0 := by
  intro hS
  let dlast : Fin N := ⟨N - 1, by omega⟩
  apply hS dlast hElast
  intro v hv
  have hprev_w0 : ∀ j : Fin N, j.val < dlast.val → ¬ M.E j w0 := by
    intro j hj hej
    have heq := hE.2 j dlast hej hElast
    have hval := congrArg Fin.val heq
    omega
  have hprev_v : ∀ j : Fin N, j.val < dlast.val → ¬ M.E j v :=
    hObs dlast w0 hprev_w0 v hv
  have hR0v : M.R ⟨0, hN⟩ w0 v := by
    by_cases h0 : dlast.val = 0
    · have heq : dlast = ⟨0, hN⟩ := Fin.ext h0
      simpa [heq] using hv
    · have hpos : (⟨0, hN⟩ : Fin N).val < dlast.val := by
        change 0 < dlast.val
        omega
      exact hRet ⟨0, hN⟩ dlast hpos w0 v hv
  have ⟨d', hd'⟩ := (hKE v hR0v).1
  have hd'eq : d' = dlast := by
    apply Fin.ext
    have hltN : d'.val < N := d'.isLt
    by_cases hlt : d'.val < dlast.val
    · exact False.elim (hprev_v d' hlt hd')
    · have hdlast : dlast.val = N - 1 := rfl
      change d'.val = N - 1
      omega
  exact hd'eq ▸ hd'

/-- Coste de `F2-Q` en `N = 1`: saber `E` ya destruye `S`, incluso sin `Obs`, `Ret`, `T` ni `KK`. -/
theorem F2Q_coste_KE_n1 {W : Type} (M : Modelo W 1) (w0 : W)
    (hE : M.E_exacto w0) (hKE : K_E M (by decide) w0) : ¬ M.S w0 := by
  intro hS
  have ⟨d, hd⟩ := hE.1
  have hd0 : d = ⟨0, by decide⟩ := Fin.ext (by have := d.isLt; omega)
  apply hS ⟨0, by decide⟩ (hd0 ▸ hd)
  intro v hv
  have ⟨d', hd'⟩ := (hKE v hv).1
  have hd'0 : d' = ⟨0, by decide⟩ := Fin.ext (by have := d'.isLt; omega)
  exact hd'0 ▸ hd'

/-- Incluso reteniendo `K_0 E`, sigue siendo imposible saber `S` (`¬K_0 S`). -/
theorem F2Q_coste_KE_sin_KS {W : Type} {N : Nat} (M : Modelo W N) (hN : 0 < N) (w0 : W)
    (hKE : K_E M hN w0) (hObs : M.Obs_global) (hRet : M.Ret_global)
    (hKK : M.KK_w0_t0 hN w0) (hT : M.T_w0_t0 hN w0) :
    ¬ M.K ⟨0, hN⟩ M.S w0 :=
  fun hKS => choque_general_T M hN w0 (fun v hv => ⟨hKE v hv, hKS v hv⟩) hObs hRet hKK hT

/-! ## 2. `F2-BC` (Binkley 1968 `A5b`/`A5c` y Chow 1998 `(‡)` en `KT`) -/

/-- Correspondencia exacta entre `A5c` modal (`J_r P → ¬J_r ¬J_t P`) y su condición de marco. -/
theorem F2BC_A5c_correspondencia {W : Type} {N : Nat} (M : Modelo W N)
    (r t : Fin N) (w : W) : A5c_modal M r t w ↔ A5c_frame M r t w := by
  constructor
  · intro h
    have hnot := h (fun v => M.R r w v) (fun _ hv => hv)
    apply Classical.byContradiction
    intro hne
    apply hnot
    intro u hru hKu
    apply hne
    exact ⟨u, hru, fun v htv => hKu v htv⟩
  · intro ⟨u, hru, hall⟩ P hKP hKneg
    exact hKneg u hru (fun v htv => hKP v (hall v htv))

/-- Binkley (1968, p. 134): con `A5b` (`Ret_ant`), `D` y `KK`, se refuta `K_Anuncio`. -/
theorem F2BC_binkley_A5b_niega_KAnuncio {W : Type} {N : Nat} (M : Modelo W N) (hN : 0 < N) (w0 : W)
    (hObs : M.Obs_global) (hRetAnt : M.Ret_ant_w0_r0 hN w0)
    (hD : M.D_w0_t0 hN w0) (hKK : M.KK_w0_t0 hN w0) :
    ¬ M.K_Anuncio hN w0 :=
  fun hKA => choque_general_RetAnt_D_KK M hN w0 hKA hObs hRetAnt hD hKK

/--
Binkley (1968, pp. 133–135): sustituyendo `A5b` por `A5c` (`J_r P → ¬J_r ¬J_t P`), el
mismo modelo `m_sin_Ret N` (`∀ N ≥ 2`) satisface `E`, `S`, `K_Anuncio`, `T`, `D`, `Obs`,
`KK` y `A5c_global`, mientras rechaza `Ret_global` (`A5a`) y `Ret_ant_w0_r0` (`A5b`).
-/
theorem F2BC_binkley_A5c_modelo (N : Nat) (hN2 : 2 ≤ N) :
    let hN : 0 < N := by omega
    let M := m_sin_Ret N
    M.E_exacto 0 ∧ M.S 0 ∧ M.K_Anuncio hN 0 ∧
    M.T_global ∧ M.D_global ∧ M.Obs_global ∧ M.KK_global ∧
    A5c_global M ∧ ¬ M.Ret_global ∧ ¬ M.Ret_ant_w0_r0 hN 0 := by
  intro hN M
  have hbase := cm_sin_Ret N hN2
  rcases hbase with ⟨hEx0, hS0, hKA0, hT, hD, hObs, hKK, _, hnoRet⟩
  refine ⟨hEx0, hS0, hKA0, hT, hD, hObs, hKK, ?_, hnoRet, ?_⟩
  · intro r t hrt w
    rw [F2BC_A5c_correspondencia]
    by_cases ht1 : t.val = 1
    · have hr0 : r.val = 0 := by omega
      by_cases hw2 : w = 2
      · refine ⟨2, ?_, ?_⟩
        · dsimp [M, m_sin_Ret]; simp [hr0, hw2]
        · intro v _; dsimp [M, m_sin_Ret]; simp [hr0, hw2]
      · refine ⟨0, ?_, ?_⟩
        · dsimp [M, m_sin_Ret]; simp [hr0]
        · intro v htv
          dsimp [M, m_sin_Ret] at htv ⊢
          simp only [ht1, ↓reduceIte] at htv
          have hv0 : v = 0 := htv.1 trivial
          subst hv0
          simp [hr0]
    · refine ⟨w, hT r w, ?_⟩
      intro v htv
      dsimp [M, m_sin_Ret] at htv
      have ht0 : t.val ≠ 0 := by omega
      simp only [ht0, ht1, ↓reduceIte] at htv
      subst htv
      exact hT r w
  · intro hRA
    have h01 : M.R ⟨0, hN⟩ 0 1 := by dsimp [M, m_sin_Ret]; simp
    have h12 : M.R ⟨1, by omega⟩ 1 2 := by dsimp [M, m_sin_Ret]; simp
    have h02 : M.R ⟨0, hN⟩ 0 2 := hRA ⟨1, by omega⟩ (by change 0 < 1; omega) 1 2 h01 h12
    dsimp [M, m_sin_Ret] at h02
    rcases h02 with h1 | h2
    · cases h1
    · exact h2 rfl

/--
Coste de `A5c` en `N = 1`: `A5c_global` se cumple vacuamente (no existen `r < t` en `Fin 1`),
pero `K_Anuncio` sigue cayendo bajo `D` y `KK` (Binkley 1968, p. 130).
-/
theorem F2BC_binkley_A5c_falla_n1 {W : Type} (M : Modelo W 1) (w0 : W)
    (hD : M.D_w0_t0 (by decide) w0) (hKK : M.KK_w0_t0 (by decide) w0) :
    A5c_global M ∧ ¬ M.K_Anuncio (by decide) w0 := by
  refine ⟨?_, fun hKA => choque_n1_D_KK M w0 hKA hD hKK⟩
  intro r t hrt
  have h1 := r.isLt
  have h2 := t.isLt
  omega

/-- Modelo epistémico sincrónico de 2 agentes (`a` y `b`) para Chow (1998, p. 8) / Sorensen (1982, p. 359). -/
structure Modelo2A (W : Type) where
  P1 : W → Prop
  P2 : W → Prop
  Ra : W → W → Prop
  Rb : W → W → Prop

def Modelo2A.Ka {W : Type} (M : Modelo2A W) (P : W → Prop) (w : W) : Prop :=
  ∀ v : W, M.Ra w v → P v

def Modelo2A.Kb {W : Type} (M : Modelo2A W) (P : W → Prop) (w : W) : Prop :=
  ∀ v : W, M.Rb w v → P v

/-- Fórmula `(‡)` de Chow (1998, p. 8) / versión `(2)` de Sorensen (1982, p. 359). -/
def Modelo2A.AnuncioChow {W : Type} (M : Modelo2A W) (w : W) : Prop :=
  (M.P1 w ∨ M.P2 w) ∧
  (M.P1 w → ¬ M.Ka M.P1 w) ∧
  (M.P2 w → ¬ M.Kb M.P2 w) ∧
  (M.P2 w → M.Kb (fun v => ¬ M.P1 v) w)

/--
Teorema de Chow (1998, p. 8) en `KT` (sin `Ret`, sin `KK` y sin paso del tiempo):
el agente `a` no puede saber que `b` sabe `(‡)` (`¬K_a K_b (‡)`).
-/
theorem F2BC_chow_KT {W : Type} (M : Modelo2A W) (w0 : W)
    (hTa : M.Ra w0 w0) (hTb : ∀ v : W, M.Ra w0 v → M.Rb v v) :
    ¬ M.Ka (M.Kb M.AnuncioChow) w0 := by
  intro hKaKb
  have hKaP1 : M.Ka M.P1 w0 := by
    intro v hRav
    have hKbAn : M.Kb M.AnuncioChow v := hKaKb v hRav
    have hAnv : M.AnuncioChow v := hKbAn v (hTb v hRav)
    rcases hAnv.1 with hp1 | hp2
    · exact hp1
    · exfalso
      have hnotKbP2 : ¬ M.Kb M.P2 v := hAnv.2.2.1 hp2
      have hKbNotP1 : M.Kb (fun u => ¬ M.P1 u) v := hAnv.2.2.2 hp2
      apply hnotKbP2
      intro u hRbu
      rcases (hKbAn u hRbu).1 with hp1u | hp2u
      · exact False.elim (hKbNotP1 u hRbu hp1u)
      · exact hp2u
  have hAn0 : M.AnuncioChow w0 := hKaKb w0 hTa w0 (hTb w0 hTa)
  have hP1_0 : M.P1 w0 := hKaP1 w0 hTa
  exact hAn0.2.1 hP1_0 hKaP1

/-- Modelo explícito de Chow (`Fin 2`) donde `(‡)` es verdadero y `b` lo sabe, pero falla `K_a K_b (‡)`. -/
def m_chow_sin_KaKb : Modelo2A (Fin 2) where
  P1 w := w = 0
  P2 _ := False
  Ra _ _ := True
  Rb w v := w = v

theorem F2BC_chow_modelo_sin_KaKb :
    let M := m_chow_sin_KaKb
    M.Ra 0 0 ∧ (∀ w : Fin 2, M.Rb w w) ∧
    M.AnuncioChow 0 ∧ M.Kb M.AnuncioChow 0 ∧ ¬ M.Ka (M.Kb M.AnuncioChow) 0 := by
  intro M
  have hAn0 : M.AnuncioChow 0 := by
    refine ⟨Or.inl rfl, ?_, fun h => False.elim h, fun h => False.elim h⟩
    intro _ hKa
    have hbad : (1 : Fin 2) = 0 := hKa 1 trivial
    cases hbad
  refine ⟨trivial, fun _ => rfl, hAn0, ?_, ?_⟩
  · intro v hv
    subst hv
    exact hAn0
  · exact F2BC_chow_KT M 0 trivial (fun _ _ => rfl)

/-! ## 3. Refuerzo Paso 0(a) (F4b): `m_semana N` como modelo principal de `F2-BC (A5c)` y `F3-WS` -/

/--
Modelo semanal de `N + 1` mundos (`Fin (N + 1)`): el mundo `N` es "sin examen" y cada
mundo `d < N` tiene examen exactamente el día `d`.
- En `t = 0`: `R_0 w v := v.val < N ∨ w.val = N` (todo día `< N` es posible desde
  cualquier día de examen, y el mundo sin examen sigue viendo todos).
- En `t ≥ 1`: idéntico a `m_F2Q` (los exámenes pasados ya se distinguen; los futuros y
  el mundo sin examen siguen indistinguibles).
-/
def m_semana (N : Nat) : Modelo (Fin (N + 1)) N where
  E d w := w.val = d.val
  R t w v :=
    if t.val = 0 then (v.val < N ∨ w.val = N)
    else (w.val < t.val ∧ v = w) ∨ (t.val ≤ w.val ∧ t.val ≤ v.val)

/--
Refuerzo Paso 0(a) (F4b; propuesto por la sesión coordinadora (Claude) y aprobado por Luis,
`2026-12-21`): para todo `N ≥ 2`, `m_semana N` satisface `T, D, KK, Obs` y
`A5c` globales, refuta `Ret_global` y `Ret_ant_w0_r0` en `0`, cumple `E_exacto`, `S` y
`K_Anuncio` en **todo** día `d < N` (no solo en los días `0` y `1` como `m_sin_Ret N`),
y pierde `K(Anuncio)` en la víspera del último día `N − 1`.
-/
theorem F2BC_semana_modelo (N : Nat) (hN2 : 2 ≤ N) :
    let hN : 0 < N := by omega
    let M := m_semana N
    let dlast : Fin N := ⟨N - 1, by omega⟩
    let wlast : Fin (N + 1) := ⟨N - 1, by omega⟩
    M.T_global ∧ M.D_global ∧ M.KK_global ∧ M.Obs_global ∧
    A5c_global M ∧ ¬ M.Ret_global ∧ ¬ M.Ret_ant_w0_r0 hN ⟨0, by omega⟩ ∧
    (∀ d : Fin N,
      let wd : Fin (N + 1) := ⟨d.val, by omega⟩
      M.E_exacto wd ∧ M.S wd ∧ M.K_Anuncio hN wd) ∧
    ¬ M.K dlast M.Anuncio wlast := by
  intro hN M dlast wlast
  have hT : M.T_global := by
    intro t w
    dsimp [M, m_semana]
    by_cases ht0 : t.val = 0
    · simp only [ht0, ↓reduceIte]
      have hwlt := w.isLt
      by_cases hlt : w.val < N
      · left; exact hlt
      · right; omega
    · simp only [ht0, ↓reduceIte]
      by_cases hlt : w.val < t.val
      · left; exact ⟨hlt, trivial⟩
      · right; exact ⟨by omega, by omega⟩
  have hEx : ∀ d : Fin N, M.E_exacto ⟨d.val, by omega⟩ := fun d =>
    ⟨⟨d, rfl⟩, fun d₁ d₂ h1 h2 => Fin.ext (h1.symm.trans h2)⟩
  have hS : ∀ d : Fin N, M.S ⟨d.val, by omega⟩ := by
    intro d d' hd' hK
    have hdv : d'.val = d.val := hd'.symm
    by_cases hd0 : d'.val = 0
    · let w1 : Fin (N + 1) := ⟨1, by omega⟩
      have hR : M.R d' ⟨d.val, by omega⟩ w1 := by
        dsimp [M, m_semana]
        simp only [hd0, ↓reduceIte]
        left; change 1 < N; omega
      have hbad : (1 : Nat) = d'.val := hK w1 hR
      omega
    · let wnone : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
      have hR : M.R d' ⟨d.val, by omega⟩ wnone := by
        dsimp [M, m_semana]
        simp only [hd0, ↓reduceIte]
        right; exact ⟨by change d'.val ≤ d.val; omega, by change d'.val ≤ N; omega⟩
      have hbad : N = d'.val := hK wnone hR
      have := d'.isLt
      omega
  refine ⟨hT, fun t w => ⟨w, hT t w⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t w u v h1 h2
    dsimp [M, m_semana] at h1 h2 ⊢
    by_cases ht0 : t.val = 0
    · simp only [ht0, ↓reduceIte] at h1 h2 ⊢
      rcases h1 with hu | hw
      · rcases h2 with hv | huN
        · left; exact hv
        · omega
      · right; exact hw
    · simp only [ht0, ↓reduceIte] at h1 h2 ⊢
      rcases h1 with ⟨_, huw⟩ | ⟨htw, htu⟩
      · subst huw; exact h2
      · rcases h2 with ⟨hult, _⟩ | ⟨_, htv⟩
        · omega
        · right; exact ⟨htw, htv⟩
  · intro t w hprev v hR j hj
    dsimp [M, m_semana] at hR ⊢
    by_cases ht0 : t.val = 0
    · omega
    · simp only [ht0, ↓reduceIte] at hR
      have htw : t.val ≤ w.val := by
        by_cases hwlt : w.val < t.val
        · exfalso
          exact hprev ⟨w.val, by omega⟩ hwlt rfl
        · omega
      have htv : t.val ≤ v.val := by
        rcases hR with ⟨h1, _⟩ | ⟨_, h2⟩
        · omega
        · exact h2
      intro hveqj
      omega
  · intro r t hrt w
    rw [F2BC_A5c_correspondencia]
    by_cases hr0 : r.val = 0
    · have ht0 : t.val ≠ 0 := by omega
      by_cases hwN : w.val = N
      · refine ⟨w, ?_, ?_⟩
        · dsimp [M, m_semana]; simp only [hr0, ↓reduceIte]; right; exact hwN
        · intro _ _; dsimp [M, m_semana]; simp only [hr0, ↓reduceIte]; right; exact hwN
      · let w0 : Fin (N + 1) := ⟨0, by omega⟩
        refine ⟨w0, ?_, ?_⟩
        · dsimp [M, m_semana]; simp only [hr0, ↓reduceIte]; left; exact hN
        · intro v htv
          dsimp [M, m_semana] at htv ⊢
          simp only [ht0, ↓reduceIte] at htv
          simp only [hr0, ↓reduceIte]
          rcases htv with ⟨_, hvw⟩ | ⟨htle, _⟩
          · subst hvw; left; exact hN
          · change t.val ≤ 0 at htle; omega
    · have ht0 : t.val ≠ 0 := by omega
      refine ⟨w, hT r w, ?_⟩
      intro v htv
      dsimp [M, m_semana] at htv ⊢
      simp only [ht0, ↓reduceIte] at htv
      simp only [hr0, ↓reduceIte]
      rcases htv with ⟨hwlt, hvw⟩ | ⟨htw, htv⟩
      · by_cases hwr : w.val < r.val
        · left; exact ⟨hwr, hvw⟩
        · right; subst hvw; exact ⟨by omega, by omega⟩
      · right; exact ⟨by omega, by omega⟩
  · intro hRet
    let w1 : Fin (N + 1) := ⟨1, by omega⟩
    let wnone : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
    have hR1 : M.R ⟨1, by omega⟩ w1 wnone := by
      dsimp [M, m_semana]
      right; exact ⟨by change 1 ≤ 1; omega, by change 1 ≤ N; omega⟩
    have hR0 : M.R ⟨0, hN⟩ w1 wnone := hRet ⟨0, hN⟩ ⟨1, by omega⟩ (by change 0 < 1; omega) w1 wnone hR1
    dsimp [M, m_semana] at hR0
    rcases hR0 with h | h
    · change N < N at h; omega
    · change 1 = N at h; omega
  · intro hRA
    let w0 : Fin (N + 1) := ⟨0, by omega⟩
    let w1 : Fin (N + 1) := ⟨1, by omega⟩
    let wnone : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
    have h01 : M.R ⟨0, hN⟩ w0 w1 := by
      dsimp [M, m_semana]
      left; change 1 < N; omega
    have h1n : M.R ⟨1, by omega⟩ w1 wnone := by
      dsimp [M, m_semana]
      right; exact ⟨by change 1 ≤ 1; omega, by change 1 ≤ N; omega⟩
    have h0n : M.R ⟨0, hN⟩ w0 wnone := hRA ⟨1, by omega⟩ (by change 0 < 1; omega) w1 wnone h01 h1n
    dsimp [M, m_semana] at h0n
    rcases h0n with h | h
    · change N < N at h; omega
    · change 0 = N at h; omega
  · intro d wd
    refine ⟨hEx d, hS d, ?_⟩
    intro v hv
    dsimp [M, m_semana] at hv
    have hvlt : v.val < N := by
      rcases hv with h | h
      · exact h
      · have : d.val = N := h
        have := d.isLt
        omega
    exact ⟨hEx ⟨v.val, hvlt⟩, hS ⟨v.val, hvlt⟩⟩
  · intro hKl
    let wnone : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
    have hR : M.R dlast wlast wnone := by
      dsimp [M, m_semana]
      have hne0 : dlast.val ≠ 0 := by change N - 1 ≠ 0; omega
      simp only [hne0, ↓reduceIte]
      right; exact ⟨Nat.le_refl (N - 1), by change N - 1 ≤ N; omega⟩
    have ⟨d', hd'⟩ := (hKl wnone hR).1.1
    have hbad : N = d'.val := hd'
    have := d'.isLt
    omega

end SurpriseExam.Familia2

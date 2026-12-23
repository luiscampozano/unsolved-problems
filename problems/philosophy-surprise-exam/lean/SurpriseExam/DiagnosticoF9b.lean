import SurpriseExam.Nucleo
import SurpriseExam.Familia2
import SurpriseExam.Familia3
import SurpriseExam.Familia5KK
import SurpriseExam.Familia6DZ
import SurpriseExam.Bateria

/-!
# F9b — Diagnóstico de sorpresa trivial (`H1`) y control `mQ2_F9b` (`H6`)

Teoremas posteriores a la auditoría independiente (`review/claude_review.md`, `2026-12-22`).
**No** forman una prueba `C` nueva ni cambian veredictos congelados: diagnostican en qué
modelos testigo la cláusula de sorpresa (`S` / `S_K` / `σ`) resulta automáticamente verdadera
en todos los días de examen (en particular por la accesibilidad persistente de un mundo sin
examen `wnone`), y documentan `mQ2_F9b` (`H6`).

Los teoremas `DiagF9b_F3MIX_S_K_trivial`, `DiagF9b_F3MIX_anuncioK_es_E_exacto`,
`DiagF9b_F2Q_S_trivial` y `DiagF9b_F2Q_mQ2_reduce` incorporan al proyecto las pruebas de
`review/claude_checks/TrivialidadF3MIX.lean` y `review/claude_checks/SorpresaTrivialQuine.lean`
(aportadas por la auditoría y la coordinación de Claude).
-/

namespace SurpriseExam.DiagnosticoF9b

open SurpriseExam.Nucleo
open SurpriseExam.Familia2
open SurpriseExam.Familia3
open SurpriseExam.Familia5KK
open SurpriseExam.Familia6DZ
open SurpriseExam.Bateria

/--
`H1` (adaptado de `review/claude_checks/TrivialidadF3MIX.lean`):
en todo `ModeloPlaus W N` con un mundo sin examen `wn`, `R_K d` siempre mantiene accesible
`wn`, de modo que la sorpresa epistémica `S_K` vale automáticamente en todo mundo `w` con
a lo sumo un examen.
-/
theorem DiagF9b_F3MIX_S_K_trivial {W : Type} {N : Nat} (M : ModeloPlaus W N)
    (wn : W) (hwn : ∀ j : Fin N, ¬ M.E j wn)
    (w : W) (hu : ∀ i j : Fin N, M.E i w → M.E j w → i = j) :
    M.aModeloK.S w := by
  intro d hd hK
  apply hwn d
  apply hK wn
  intro j hj
  constructor
  · intro hjw
    have := hu j d hjw hd
    have := congrArg Fin.val this
    omega
  · intro hjn
    exact absurd hjn (hwn j)

/--
Consecuencia de `H1`: tanto en `m_F3KB_dos_niveles N` como en `m_F3KB_derrota N`,
`Anuncio_K w ↔ E_exacto w` para todo mundo `w : Fin (N + 1)` (la sorpresa `S_K` no
restringe nada).
-/
theorem DiagF9b_F3MIX_anuncioK_es_E_exacto (N : Nat) (w : Fin (N + 1)) :
    ((m_F3KB_dos_niveles N).aModeloK.Anuncio w ↔ (m_F3KB_dos_niveles N).aModeloK.E_exacto w) ∧
    ((m_F3KB_derrota N).aModeloK.Anuncio w ↔ (m_F3KB_derrota N).aModeloK.E_exacto w) := by
  have hwn_dos : ∀ j : Fin N, ¬ (m_F3KB_dos_niveles N).E j ⟨N, Nat.lt_succ_self N⟩ := by
    intro j hj
    have hj' : N = j.val := hj
    have := j.isLt
    omega
  have hwn_der : ∀ j : Fin N, ¬ (m_F3KB_derrota N).E j ⟨N, Nat.lt_succ_self N⟩ := by
    intro j hj
    have hj' : N = j.val := hj
    have := j.isLt
    omega
  exact ⟨⟨fun h => h.1, fun h => ⟨h, DiagF9b_F3MIX_S_K_trivial _ ⟨N, Nat.lt_succ_self N⟩ hwn_dos w h.2⟩⟩,
         ⟨fun h => h.1, fun h => ⟨h, DiagF9b_F3MIX_S_K_trivial _ ⟨N, Nat.lt_succ_self N⟩ hwn_der w h.2⟩⟩⟩

/--
`H1` extendido a `F2-Q` (adaptado de `review/claude_checks/SorpresaTrivialQuine.lean`):
en `m_F2Q N`, la sorpresa `S w` vale en **todos** los mundos `w : Fin (N + 1)`.
-/
theorem DiagF9b_F2Q_S_trivial (N : Nat) (w : Fin (N + 1)) : (m_F2Q N).S w := by
  intro d hd hK
  have hd' : w.val = d.val := hd
  have hl := d.isLt
  have h := hK ⟨N, Nat.lt_succ_self N⟩ (Or.inr ⟨by omega, by change d.val ≤ N; omega⟩)
  have h' : N = d.val := h
  omega

/--
Modelo alternativo `mQ2_F9b` para `F2-Q` (`N = 2`, adaptado de
`review/claude_checks/SorpresaTrivialQuine.lean`): clases `{0, 2}` y `{1}` en `t = 0`,
identidad en `t = 1`.
-/
def mQ2_F9b : Modelo (Fin 3) 2 where
  E d w := w.val = d.val
  R t w v := (t.val = 0 ∧ (w.val = 1 ↔ v.val = 1)) ∨ (t.val ≠ 0 ∧ w.val = v.val)

/--
Control `H6` sobre `mQ2_F9b`: muestra que en `S5 + Obs + Ret` sin `K_0(Anuncio)`, `R 0`
**sí** puede descartar un día (`¬R 0 0 1`) con sorpresa no trivial (`¬S 1`), pero sigue sin
descartar el mundo sin examen (`R 0 0 2`).
-/
theorem DiagF9b_F2Q_mQ2_reduce :
    mQ2_F9b.E_exacto 0 ∧ mQ2_F9b.S 0 ∧ ¬ mQ2_F9b.K_Anuncio (by decide) 0 ∧
    mQ2_F9b.R 0 0 0 ∧ ¬ mQ2_F9b.R 0 0 1 ∧ mQ2_F9b.R 0 0 2 ∧ ¬ mQ2_F9b.S 1 ∧
    mQ2_F9b.T_global ∧ mQ2_F9b.KK_global ∧ mQ2_F9b.Obs_global ∧ mQ2_F9b.Ret_global := by
  have hnotS1 : ¬ mQ2_F9b.S 1 := by
    intro hS
    apply hS 1 rfl
    intro v hR
    rcases hR with ⟨h0, _⟩ | ⟨_, hveq⟩
    · cases h0
    · change v.val = 1
      omega
  repeat unfold Modelo.K_Anuncio
  unfold Modelo.Anuncio Modelo.T_global Modelo.KK_global Modelo.Obs_global Modelo.Ret_global
  unfold Modelo.E_exacto Modelo.S
  unfold Modelo.K
  unfold mQ2_F9b
  dsimp only
  refine ⟨⟨⟨0, rfl⟩, by decide⟩, by decide, ?_, by decide, by decide, by decide, ?_,
          by decide, by decide, by decide, by decide⟩
  · intro h
    obtain ⟨⟨⟨d, hd⟩, _⟩, _⟩ := h 2 (Or.inl ⟨rfl, by decide⟩)
    have := d.isLt
    have h2 : (2 : Nat) = d.val := hd
    omega
  · intro hS
    exact hnotS1 hS

/--
`H1` extendido a `m_semana N` (testigo principal de `F2-B` y `F3-WS`, `∀ N ≥ 2`):
la sorpresa `S w` vale en **todos** los mundos `w : Fin (N + 1)` (`d = 0` confunde `0` con `1`;
`d ≥ 1` confunde `d` con `wnone = N`).
-/
theorem DiagF9b_m_semana_S_trivial (N : Nat) (hN2 : 2 ≤ N) (w : Fin (N + 1)) :
    (m_semana N).S w := by
  intro d hd hK
  have hdw : w.val = d.val := hd
  by_cases hd0 : d.val = 0
  · have hR : (m_semana N).R d w ⟨1, by omega⟩ := by
      dsimp [m_semana]
      simp only [hd0, ↓reduceIte]
      exact Or.inl (by omega)
    have hbad : (1 : Nat) = d.val := hK ⟨1, by omega⟩ hR
    omega
  · have hR : (m_semana N).R d w ⟨N, Nat.lt_succ_self N⟩ := by
      dsimp [m_semana]
      simp only [hd0, ↓reduceIte]
      exact Or.inr ⟨by omega, by omega⟩
    have hbad : N = d.val := hK ⟨N, Nat.lt_succ_self N⟩ hR
    have := d.isLt
    omega

/--
`H1` extendido a `m_chow_fuerte` (testigo único de `F2-C`): ambas cláusulas de sorpresa
valen en los `3` mundos (`{0, 1, 2}`); `AnuncioChow` solo falla en `2` por `¬(P1 ∨ P2)`.
-/
theorem DiagF9b_m_chow_fuerte_S_trivial (w : Fin 3) :
    (m_chow_fuerte.P1 w → ¬ m_chow_fuerte.Ka m_chow_fuerte.P1 w) ∧
    (m_chow_fuerte.P2 w → ¬ m_chow_fuerte.Kb m_chow_fuerte.P2 w) := by
  have hlt := w.isLt
  by_cases h0 : w.val = 0
  · have hw0 : w = 0 := Fin.ext h0
    subst hw0
    refine ⟨fun _ hKa => ?_, fun h => (by cases h)⟩
    have hbad : (1 : Fin 3) = 0 := hKa 1 (Or.inr ⟨by decide, by decide⟩)
    cases hbad
  · by_cases h1 : w.val = 1
    · have hw1 : w = 1 := Fin.ext h1
      subst hw1
      refine ⟨fun h => (by cases h), fun _ hKb => ?_⟩
      have hbad : (2 : Fin 3) = 1 := hKb 2 (Or.inr ⟨by decide, by decide⟩)
      cases hbad
    · have hw2 : w = 2 := Fin.ext (by change w.val = 2; omega)
      subst hw2
      exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

/--
En `m_margen N` (`F5-KK`, sobre `Fin N` sin `wnone`), la sorpresa **sí** falla en el último
día `N − 1` (`∀ N ≥ 1`).
-/
theorem DiagF9b_F5KK_m_margen_S_puede_fallar (N : Nat) (hN : 0 < N) :
    ¬ (m_margen N).S ⟨N - 1, by omega⟩ := by
  intro hS
  apply hS ⟨N - 1, by omega⟩ rfl
  intro v hR
  have hlt := v.isLt
  apply Fin.ext
  rcases hR with ⟨h1, h2⟩ | ⟨_, h2, _, _⟩
  · change N - 1 < N - 1 at h1
    omega
  · change v.val = N - 1
    change N - 1 ≤ v.val at h2
    omega

/--
`H1` extendido a `m_S5_R N` (`F6-DZ`, `∀ N ≥ 1`): la cláusula de sorpresa de `sigma_S5`
vale en **todo** día de examen `d < N` gracias a `none_run N`.
-/
theorem DiagF9b_F6DZ_mS5R_S_trivial_en_dias (N : Nat) (_hN : 0 < N) (d : Fin N) :
    ¬ Box (m_S5_R N) (fun v => ((m_S5_R N).run v).val ≤ d.val) ⟨d.val, by omega⟩ := by
  intro hBox
  have hbad := hBox (none_run N) trivial
  change N ≤ d.val at hbad
  have := d.isLt
  omega

/--
`H7` (`F9b`): prueba en Lean 4 si un único testigo (`m_F3KB_derrota N`, `∀ N ≥ 2`)
pasa `C1–C5` además de `C9`.
- **SÍ pasa `C1`, `C2`, `C3`, `C4` (sobre `K`) y `C5`** para todo `N ≥ 2` (y pierde la
  creencia `B_{N−1} E_{N−1}` en la víspera del último día).
- **NO pasa `C6` (`N = 1`):** para `N = 1` el orden es plano (`rank = 1`) y `¬B_0 Anuncio_K`.
- **NO pasa `Ret_B`:** `¬(m_F3KB_derrota N).aModeloB.Ret_global` para todo `N ≥ 2`.
- *(Además, `S_K` sigue siendo trivial en `m_F3KB_derrota N` por `DiagF9b_F3MIX_anuncioK_es_E_exacto`.)*
-/
theorem DiagF9b_F3MIX_derrota_C1_a_C5 (N : Nat) (hN2 : 2 ≤ N) :
    let hN : 0 < N := by omega
    let M := m_F3KB_derrota N
    let dlast : Fin N := ⟨N - 1, by omega⟩
    let wlast : Fin (N + 1) := ⟨N - 1, by omega⟩
    (∀ d : Fin N,
      let wd : Fin (N + 1) := ⟨d.val, by omega⟩
      M.aModeloK.E_exacto wd ∧ M.aModeloK.S wd ∧ M.aModeloB.K ⟨0, hN⟩ M.aModeloK.Anuncio wd) ∧
    (∀ w : Fin (N + 1),
      M.R_B ⟨0, hN⟩ w ⟨0, by omega⟩ ∧ ¬ M.R_B ⟨0, hN⟩ w ⟨N, Nat.lt_succ_self N⟩) ∧
    (M.aModeloK.T_global ∧ M.aModeloK.KK_global ∧ M.aModeloK.Obs_global ∧ M.aModeloK.Ret_global) ∧
    (∀ d : Fin N,
      let wd : Fin (N + 1) := ⟨d.val, by omega⟩
      M.aModeloB.K ⟨0, hN⟩ (M.aModeloB.K ⟨0, hN⟩ M.aModeloK.Anuncio) wd) ∧
    ¬ M.aModeloB.K dlast (M.E dlast) wlast ∧
    ¬ (m_F3KB_derrota 1).aModeloB.K ⟨0, by decide⟩ (m_F3KB_derrota 1).aModeloK.Anuncio ⟨0, by decide⟩ ∧
    ¬ M.aModeloB.Ret_global := by
  intro hN M dlast wlast
  have hEx_of_lt : ∀ v : Fin (N + 1), v.val < N → M.aModeloK.E_exacto v := fun v hv =>
    ⟨⟨⟨v.val, hv⟩, rfl⟩, fun _ _ h1 h2 => Fin.ext (h1.symm.trans h2)⟩
  have hS_of_lt : ∀ v : Fin (N + 1), v.val < N → M.aModeloK.S v := fun v hv =>
    DiagF9b_F3MIX_S_K_trivial M ⟨N, Nat.lt_succ_self N⟩
      (fun j hj => by have : N = j.val := hj; have := j.isLt; omega)
      v (hEx_of_lt v hv).2
  have hB0_anuncio : ∀ w : Fin (N + 1), M.aModeloB.K ⟨0, hN⟩ M.aModeloK.Anuncio w := by
    intro w v hv
    let w0 : Fin (N + 1) := ⟨0, by omega⟩
    have hle : M.rank v ≤ M.rank w0 := hv.2 w0 (fun _ hj => False.elim (Nat.not_lt_zero _ hj))
    dsimp [M, m_F3KB_derrota] at hle
    have h0lt : w0.val < N - 1 := by change 0 < N - 1; omega
    simp only [h0lt, ↓reduceIte] at hle
    have hvlt : v.val < N - 1 := by
      by_cases h : v.val < N - 1
      · exact h
      · simp only [h, ↓reduceIte] at hle; omega
    have hvN : v.val < N := by omega
    exact ⟨hEx_of_lt v hvN, hS_of_lt v hvN⟩
  have hK_props := F3KB_K_es_S5_Obs_Ret M
  have hder := F3KB_modelo_derrota N hN2
  have hnoRetB := (Bateria_F3KB_C10a_retencion_y_derrota).2 N hN2
  refine ⟨?_, ?_, ?_, ?_, hder.2.2.2.2.2, ?_, hnoRetB⟩
  · intro d
    exact ⟨hEx_of_lt ⟨d.val, by omega⟩ d.isLt, hS_of_lt ⟨d.val, by omega⟩ d.isLt, hB0_anuncio ⟨d.val, by omega⟩⟩
  · intro w
    constructor
    · refine ⟨fun _ hj => False.elim (Nat.not_lt_zero _ hj), fun u _ => ?_⟩
      dsimp [M, m_F3KB_derrota]
      have h0lt : (0 : Nat) < N - 1 := by omega
      simp only [h0lt, ↓reduceIte]
      exact Nat.zero_le _
    · intro hR
      have hle : M.rank ⟨N, Nat.lt_succ_self N⟩ ≤ M.rank ⟨0, by omega⟩ :=
        hR.2 ⟨0, by omega⟩ (fun _ hj => False.elim (Nat.not_lt_zero _ hj))
      dsimp [M, m_F3KB_derrota] at hle
      have h0lt : (0 : Nat) < N - 1 := by omega
      have hnot : ¬ (N < N - 1) := by omega
      simp only [h0lt, hnot, ↓reduceIte] at hle
      omega
  · rcases hK_props with ⟨hT, _, _, hKK, hObs, hRet⟩
    exact ⟨hT, hKK, hObs, hRet⟩
  · intro d wd v _ u hu
    exact hB0_anuncio v u hu
  · intro hB1
    have hR : (m_F3KB_derrota 1).R_B ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ :=
      ⟨fun _ hj => False.elim (Nat.not_lt_zero _ hj), fun u _ => by
        change (if (1 : Nat) < 1 - 1 then 0 else 1) ≤ (if u.val < 1 - 1 then 0 else 1)
        exact Nat.le_refl 1⟩
    obtain ⟨⟨⟨d, hd⟩, _⟩, _⟩ := hB1 ⟨1, by decide⟩ hR
    have : (1 : Nat) = d.val := hd
    have := d.isLt
    omega

end SurpriseExam.DiagnosticoF9b

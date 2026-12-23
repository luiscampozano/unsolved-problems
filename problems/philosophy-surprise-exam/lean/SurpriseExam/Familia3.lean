import SurpriseExam.Nucleo
import SurpriseExam.Contramodelos
import SurpriseExam.Familia2

/-!
# F4a — Familia 3: Pérdida de conocimiento y revisión de creencias (`F3-WS`, `F3-KB`)

Formalización en Lean 4 (sin Mathlib, sin tácticas de decisión nativa y sin axiomas extra),
reutilizando `SurpriseExam.Nucleo`, `SurpriseExam.Contramodelos` y `SurpriseExam.Familia2`.

## Textos que formaliza cada variante (ver `textos/citas.md`)

- **`F3-WS` (Wright y Sudbury — pérdida de conocimiento sin retención):**
  - Wright, C. y Sudbury, A. (1977), *"The Paradox of the Unexpected Examination"*,
    *Australas. J. Philos.* 55(1):41–58 (§III pp. 43–49, §V pp. 53–57, teoremas pp. 53–54)
    `[DIRECTA]`.
  - Objeción de retención de Chihara, C. S. (1985), *Philos. Studies* 47(2):191–199
    `[INDIRECTA — vía Marcoci 2010, pp. 14–15]`.
- **`F3-KB` (Kripke / Baltag–Smets — plausibilidad y evidencia derrotadora):**
  - **`INDIRECTA — reconstrucción propia a partir de fuente secundaria`** (vía Marcoci, A.,
    2010, *The Surprise Examination Paradox in Dynamic Epistemic Logic*, ILLC MoL-2010-18,
    pp. 13–15, 18, citando Kripke 2011 n. 8 y Baltag & Smets 2010 cap. 3; resumen OUP de
    Kripke 2011). Un filósofo con acceso a los originales debe cotejar la fidelidad textual.
-/

namespace SurpriseExam.Familia3

open SurpriseExam.Nucleo SurpriseExam.Contramodelos SurpriseExam.Familia2

/-! ## 1. `F3-WS` (Wright y Sudbury 1977): sin `d(iv)` (`Ret`) ni `d(vii)` (`Ret_ant`) -/

/--
Para todo `N ≥ 2`, `m_sin_Ret N` evaluado en `w = 1` (examen en el día 1) satisface los
axiomas `d(i), d(ii), d(iii), d(v), d(vi)` de Wright y Sudbury (`E`, `S`, `K_Anuncio`,
`T`, `D`, `Obs`, `KK`), abandona `Ret_global` (`d(iv)`) y `Ret_ant_global` (`d(vii)`), y
exhibe pérdida explícita de conocimiento del anuncio al pasar de `t = 0` a `t = 1`.
-/
theorem F3WS_modelo_perdida (N : Nat) (hN2 : 2 ≤ N) :
    let hN : 0 < N := by omega
    let M := m_sin_Ret N
    M.E_exacto 1 ∧ M.S 1 ∧ M.K_Anuncio hN 1 ∧
    M.T_global ∧ M.D_global ∧ M.Obs_global ∧ M.KK_global ∧
    ¬ M.Ret_global ∧ ¬ M.Ret_ant_global ∧
    ¬ M.K ⟨1, by omega⟩ M.Anuncio 1 := by
  intro hN M
  have hbase := cm_sin_Ret N hN2
  rcases hbase with ⟨hEx0, hS0, _, hT, hD, hObs, hKK, _, hnoRet⟩
  have hEx1 : M.E_exacto 1 := by
    refine ⟨⟨⟨1, by omega⟩, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
    intro d₁ d₂ h1 h2
    apply Fin.ext
    rcases h1 with ⟨_, h1⟩ | ⟨h1, _⟩ <;> rcases h2 with ⟨_, h2⟩ | ⟨h2, _⟩ <;> simp_all
  have hS1 : M.S 1 := by
    intro d hd hK
    rcases hd with ⟨_, h⟩ | ⟨h1, _⟩
    · cases h
    · have hR12 : M.R d 1 2 := by
        dsimp [M, m_sin_Ret]
        simp [h1]
      have hE2 := hK 2 hR12
      rcases hE2 with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  have hKA1 : M.K_Anuncio hN 1 := by
    intro v hv
    dsimp [M, m_sin_Ret] at hv
    have hne2 : v ≠ 2 := by
      rcases hv with h | h
      · cases h
      · exact h
    match v with
    | ⟨0, _⟩ => exact ⟨hEx0, hS0⟩
    | ⟨1, _⟩ => exact ⟨hEx1, hS1⟩
    | ⟨2, _⟩ => exact False.elim (hne2 rfl)
  refine ⟨hEx1, hS1, hKA1, hT, hD, hObs, hKK, hnoRet, ?_, ?_⟩
  · intro hRA
    have h01 : M.R ⟨0, hN⟩ 1 1 := hT ⟨0, hN⟩ 1
    have h12 : M.R ⟨1, by omega⟩ 1 2 := by dsimp [M, m_sin_Ret]; simp
    have h02 : M.R ⟨0, hN⟩ 1 2 := hRA ⟨0, hN⟩ ⟨1, by omega⟩ (by change 0 < 1; omega) 1 1 2 h01 h12
    dsimp [M, m_sin_Ret] at h02
    rcases h02 with h1 | h2
    · cases h1
    · exact h2 rfl
  · intro hK1
    have h12 : M.R ⟨1, by omega⟩ 1 2 := by dsimp [M, m_sin_Ret]; simp
    have ⟨d, hd⟩ := (hK1 2 h12).1.1
    rcases hd with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

/--
Wright y Sudbury (1977, pp. 53–54): en la víspera del último día sin examen previo,
retener conocimiento de `E_exacto` (`A_n`) fuerza conocer `E_{N−1}` y perder el
conocimiento de `S` (`C*`) y del anuncio completo (`A_n ∧ C*`).
-/
theorem F3WS_perdida_conocimiento_ultimo_dia {W : Type} {N : Nat} (M : Modelo W N) (hN : 0 < N)
    (w : W) (hObs : M.Obs_global)
    (hprev : ∀ j : Fin N, j.val < N - 1 → ¬ M.E j w)
    (hKE_last : M.K ⟨N - 1, by omega⟩ M.E_exacto w)
    (hT_last : M.R ⟨N - 1, by omega⟩ w w) :
    M.K ⟨N - 1, by omega⟩ (M.E ⟨N - 1, by omega⟩) w ∧
    ¬ M.S w ∧
    ¬ M.K ⟨N - 1, by omega⟩ M.S w ∧
    ¬ M.K ⟨N - 1, by omega⟩ M.Anuncio w := by
  let dlast : Fin N := ⟨N - 1, by omega⟩
  have hKlastE : M.K dlast (M.E dlast) w := by
    intro v hv
    have hprev_v : ∀ j : Fin N, j.val < dlast.val → ¬ M.E j v :=
      hObs dlast w hprev v hv
    have ⟨d', hd'⟩ := (hKE_last v hv).1
    have hdeq : d' = dlast := by
      apply Fin.ext
      have hltN : d'.val < N := d'.isLt
      by_cases hlt : d'.val < dlast.val
      · exact False.elim (hprev_v d' hlt hd')
      · have hdlast : dlast.val = N - 1 := rfl
        change d'.val = N - 1
        omega
    exact hdeq ▸ hd'
  have hElast : M.E dlast w := hKlastE w hT_last
  have hnotS : ¬ M.S w := fun hS => hS dlast hElast hKlastE
  have hnotKS : ¬ M.K dlast M.S w := fun hKS => hnotS (hKS w hT_last)
  have hnotKAn : ¬ M.K dlast M.Anuncio w := fun hKA => hnotKS (fun v hv => (hKA v hv).2)
  exact ⟨hKlastE, hnotS, hnotKS, hnotKAn⟩

/-- Coste ante la garantía de retención de Chihara (`C10a`): reponer `Ret_global` restablece `False`. -/
theorem F3WS_coste_chihara_C10a {W : Type} {N : Nat} (M : Modelo W N) (hN : 0 < N) (w0 : W)
    (hKA : M.K_Anuncio hN w0) (hObs : M.Obs_global)
    (hRet : M.Ret_global) (hKK : M.KK_global) (hT : M.T_global) : False :=
  choque_general_T M hN w0 hKA hObs hRet (hKK ⟨0, hN⟩ w0) (hT ⟨0, hN⟩ w0)

/-- Coste ante la variante de 1 día (`C6`): abandonar `Ret` no salva `N = 1`. -/
theorem F3WS_coste_n1_C6 {W : Type} (M : Modelo W 1) (w0 : W)
    (hKA : M.K_Anuncio (by decide) w0) (hT : M.T_global) : False :=
  choque_n1_T M w0 hKA (hT ⟨0, by decide⟩ w0)

/-! ## 2. `F3-KB` (`INDIRECTA — reconstrucción propia a partir de fuente secundaria`) -/

/--
Modelo de plausibilidad sobre `N` días (rango `0` = más plausible).
Reconstrucción propia a partir de Marcoci (2010, pp. 13–15, 18), citando Kripke (2011, n. 8)
y Baltag & Smets (2010, cap. 3).
-/
structure ModeloPlaus (W : Type) (N : Nat) where
  E : Fin N → W → Prop
  rank : W → Nat

/-- Relación de conocimiento duro `K_t`: indistinguibilidad respecto a los días `< t`. -/
def ModeloPlaus.R_K {W : Type} {N : Nat} (M : ModeloPlaus W N) (t : Fin N) (w v : W) : Prop :=
  ∀ j : Fin N, j.val < t.val → (M.E j w ↔ M.E j v)

/-- Relación de creencia revisable `B_t`: mundos de rango mínimo compatibles con lo observado. -/
def ModeloPlaus.R_B {W : Type} {N : Nat} (M : ModeloPlaus W N) (t : Fin N) (w v : W) : Prop :=
  M.R_K t w v ∧ ∀ u : W, M.R_K t w u → M.rank v ≤ M.rank u

def ModeloPlaus.aModeloK {W : Type} {N : Nat} (M : ModeloPlaus W N) : Modelo W N where
  E := M.E
  R := M.R_K

def ModeloPlaus.aModeloB {W : Type} {N : Nat} (M : ModeloPlaus W N) : Modelo W N where
  E := M.E
  R := M.R_B

/-- El conocimiento duro `R_K` forma un marco `S5` con `Obs_global` y `Ret_global`. -/
theorem F3KB_K_es_S5_Obs_Ret {W : Type} {N : Nat} (M : ModeloPlaus W N) :
    M.aModeloK.T_global ∧ M.aModeloK.D_global ∧ Sym_global M.aModeloK ∧
    M.aModeloK.KK_global ∧ M.aModeloK.Obs_global ∧ M.aModeloK.Ret_global := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _; exact Iff.rfl
  · intro _ w; exact ⟨w, fun _ _ => Iff.rfl⟩
  · intro _ _ _ h j hj; exact (h j hj).symm
  · intro _ _ _ _ h1 h2 j hj; exact (h1 j hj).trans (h2 j hj)
  · intro _ _ hprev _ hR j hj hej; exact hprev j hj ((hR j hj).mpr hej)
  · intro _ _ hrt _ _ hR j hj; exact hR j (Nat.lt_trans hj hrt)

/--
La creencia condicional `R_B` satisface `4` (`KK`), `5` (euclidiana), `Obs_global` y
monotonía racional AGM (`RM`): si algún mundo más plausible en `r` sigue compatible
con la nueva observación en `t`, los más plausibles en `t` ya lo eran en `r`.
-/
theorem F3KB_B_es_K45_Obs_RM {W : Type} {N : Nat} (M : ModeloPlaus W N) :
    M.aModeloB.KK_global ∧
    (∀ (t : Fin N) (w u v : W), M.R_B t w u → M.R_B t w v → M.R_B t u v) ∧
    M.aModeloB.Obs_global ∧
    (∀ (r t : Fin N), r.val < t.val → ∀ w u : W,
      M.R_B r w u → M.R_K t w u → ∀ v : W, M.R_B t w v → M.R_B r w v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t w u v h1 h2
    refine ⟨fun j hj => (h1.1 j hj).trans (h2.1 j hj), ?_⟩
    intro x hwx
    have hux : M.R_K t u x := fun j hj => (h1.1 j hj).symm.trans (hwx j hj)
    exact h2.2 x hux
  · intro t w u v h1 h2
    refine ⟨fun j hj => (h1.1 j hj).symm.trans (h2.1 j hj), ?_⟩
    intro x hux
    have hwx : M.R_K t w x := fun j hj => (h1.1 j hj).trans (hux j hj)
    exact h2.2 x hwx
  · intro _ _ hprev _ hR j hj hej; exact hprev j hj ((hR.1 j hj).mpr hej)
  · intro r t hrt w u hBu hKtu v hBv
    have hKrv : M.R_K r w v := fun j hj => hBv.1 j (Nat.lt_trans hj hrt)
    refine ⟨hKrv, ?_⟩
    intro x hKrx
    exact Nat.le_trans (hBv.2 u hKtu) (hBu.2 x hKrx)

/-- Modelo de plausibilidad en 2 niveles (`rank 0`: días `0..N−1`; `rank 1`: sin examen). -/
def m_F3KB_dos_niveles (N : Nat) : ModeloPlaus (Fin (N + 1)) N where
  E d w := w.val = d.val
  rank w := if w.val < N then 0 else 1

/--
Versión fuerte de `F3-KB` (`∀ N ≥ 1`): el estudiante tiene creencia doxástica derrotable
`B_0(E ∧ S_K)` en todo día de examen y el examen resulta sorpresa real (`S_K`) incluso el
último día. Precio: `B` no es factiva (`¬T_B`) y falla `K_0(E ∧ S_K)`.
-/
theorem F3KB_modelo_dos_niveles (N : Nat) (hN : 0 < N) :
    let M := m_F3KB_dos_niveles N
    M.aModeloB.D_global ∧
    (∀ d : Fin N,
      let wd : Fin (N + 1) := ⟨d.val, by omega⟩
      M.aModeloK.E_exacto wd ∧ M.aModeloK.S wd ∧
      M.aModeloB.K ⟨0, hN⟩ M.aModeloK.Anuncio wd ∧
      ¬ M.aModeloK.K_Anuncio hN wd) ∧
    ¬ M.aModeloB.T_global := by
  intro M
  have hEx_of_lt : ∀ v : Fin (N + 1), v.val < N → M.aModeloK.E_exacto v := by
    intro v hv
    exact ⟨⟨⟨v.val, hv⟩, rfl⟩, fun d₁ d₂ h1 h2 => Fin.ext (h1.symm.trans h2)⟩
  have hS_of_lt : ∀ v : Fin (N + 1), v.val < N → M.aModeloK.S v := by
    intro v hv d hd hK
    have hdv : d.val = v.val := hd.symm
    let wnone : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
    have hR : M.R_K d v wnone := by
      intro j hj
      constructor
      · intro h; change v.val = j.val at h; omega
      · intro h; change N = j.val at h; have := j.isLt; omega
    have hbad : N = d.val := hK wnone hR
    have := d.isLt
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro t w
    by_cases hlt : w.val < t.val
    · refine ⟨w, fun _ _ => Iff.rfl, ?_⟩
      intro u hwu
      have hiff := hwu ⟨w.val, by omega⟩ hlt
      have huw : u.val = w.val := hiff.mp rfl
      have : u = w := Fin.ext huw
      subst this
      exact Nat.le_refl _
    · let wt : Fin (N + 1) := ⟨t.val, by omega⟩
      refine ⟨wt, ?_, ?_⟩
      · intro j hj
        constructor
        · intro h; change w.val = j.val at h; omega
        · intro h; change t.val = j.val at h; omega
      · intro u _
        dsimp [M, m_F3KB_dos_niveles]
        have htN : wt.val < N := t.isLt
        simp only [htN, ↓reduceIte]
        exact Nat.zero_le _
  · intro d wd
    have hlt : wd.val < N := d.isLt
    refine ⟨hEx_of_lt wd hlt, hS_of_lt wd hlt, ?_, ?_⟩
    · intro v hv
      have hle : M.rank v ≤ M.rank wd := hv.2 wd (fun _ hj => False.elim (Nat.not_lt_zero _ hj))
      dsimp [M, m_F3KB_dos_niveles] at hle
      simp only [hlt, ↓reduceIte] at hle
      have hvlt : v.val < N := by
        by_cases h : v.val < N
        · exact h
        · simp only [h, ↓reduceIte] at hle; omega
      exact ⟨hEx_of_lt v hvlt, hS_of_lt v hvlt⟩
    · intro hKA
      let wnone : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
      have hR : M.R_K ⟨0, hN⟩ wd wnone := fun _ hj => False.elim (Nat.not_lt_zero _ hj)
      have ⟨d', hd'⟩ := (hKA wnone hR).1.1
      have hbad : N = d'.val := hd'
      have := d'.isLt
      omega
  · intro hT
    let wnone : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
    let w0 : Fin (N + 1) := ⟨0, by omega⟩
    have hle : M.rank wnone ≤ M.rank w0 :=
      (hT ⟨0, hN⟩ wnone).2 w0 (fun _ hj => False.elim (Nat.not_lt_zero _ hj))
    dsimp [M, m_F3KB_dos_niveles] at hle
    have hwn : ¬ (wnone.val < N) := Nat.lt_irrefl N
    have h0n : w0.val < N := hN
    simp only [hwn, h0n, ↓reduceIte] at hle
    omega

/-- Modelo de plausibilidad con derrota (`rank 0`: días `0..N−2`; `rank 1`: `N−1` y sin examen). -/
def m_F3KB_derrota (N : Nat) : ModeloPlaus (Fin (N + 1)) N where
  E d w := w.val = d.val
  rank w := if w.val < N - 1 then 0 else 1

/--
Evidencia derrotadora en `F3-KB` (`∀ N ≥ 2`): al inicio el alumno cree el anuncio
`B_0(E ∧ S_K)`; al llegar la víspera del último día sin examen previo, la evidencia
revisa su creencia a rango 1 y deja de creer tanto `E_exacto` como `E_{N−1}`.
-/
theorem F3KB_modelo_derrota (N : Nat) (hN2 : 2 ≤ N) :
    let hN : 0 < N := by omega
    let M := m_F3KB_derrota N
    let dlast : Fin N := ⟨N - 1, by omega⟩
    let wlast : Fin (N + 1) := ⟨N - 1, by omega⟩
    M.aModeloB.D_global ∧
    M.aModeloK.E_exacto wlast ∧ M.aModeloK.S wlast ∧
    M.aModeloB.K ⟨0, hN⟩ M.aModeloK.Anuncio wlast ∧
    ¬ M.aModeloB.K dlast M.aModeloK.E_exacto wlast ∧
    ¬ M.aModeloB.K dlast (M.E dlast) wlast := by
  intro hN M dlast wlast
  have hEx_of_lt : ∀ v : Fin (N + 1), v.val < N → M.aModeloK.E_exacto v := by
    intro v hv
    exact ⟨⟨⟨v.val, hv⟩, rfl⟩, fun d₁ d₂ h1 h2 => Fin.ext (h1.symm.trans h2)⟩
  have hS_of_lt : ∀ v : Fin (N + 1), v.val < N → M.aModeloK.S v := by
    intro v hv d hd hK
    have hdv : d.val = v.val := hd.symm
    let wnone : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
    have hR : M.R_K d v wnone := by
      intro j hj
      constructor
      · intro h; change v.val = j.val at h; omega
      · intro h; change N = j.val at h; have := j.isLt; omega
    have hbad : N = d.val := hK wnone hR
    have := d.isLt
    omega
  let wnone : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
  have hRB_none : M.R_B dlast wlast wnone := by
    refine ⟨?_, ?_⟩
    · intro j hj
      constructor
      · intro h; change N - 1 = j.val at h; omega
      · intro h; change N = j.val at h; omega
    · intro u hu
      have huge : N - 1 ≤ u.val := by
        by_cases hlt : u.val < N - 1
        · exfalso
          have := (hu ⟨u.val, by omega⟩ hlt).mpr rfl
          change N - 1 = u.val at this
          omega
        · omega
      dsimp [M, m_F3KB_derrota]
      have h1 : ¬ (wnone.val < N - 1) := by change ¬ (N < N - 1); omega
      have h2 : ¬ (u.val < N - 1) := by omega
      simp only [h1, h2, ↓reduceIte]
      exact Nat.le_refl 1
  refine ⟨?_, hEx_of_lt wlast (by change N - 1 < N; omega),
          hS_of_lt wlast (by change N - 1 < N; omega), ?_, ?_, ?_⟩
  · intro t w
    by_cases hlt : w.val < t.val
    · refine ⟨w, fun _ _ => Iff.rfl, ?_⟩
      intro u hwu
      have huw : u.val = w.val := (hwu ⟨w.val, by omega⟩ hlt).mp rfl
      have : u = w := Fin.ext huw
      subst this
      exact Nat.le_refl _
    · by_cases htlast : t.val < N - 1
      · let wt : Fin (N + 1) := ⟨t.val, by omega⟩
        refine ⟨wt, ?_, ?_⟩
        · intro j hj
          constructor
          · intro h; change w.val = j.val at h; omega
          · intro h; change t.val = j.val at h; omega
        · intro u _
          dsimp [M, m_F3KB_derrota]
          have htlt : wt.val < N - 1 := htlast
          simp only [htlt, ↓reduceIte]
          exact Nat.zero_le _
      · refine ⟨wlast, ?_, ?_⟩
        · intro j hj
          constructor
          · intro h; change w.val = j.val at h; omega
          · intro h; change N - 1 = j.val at h; omega
        · intro u hu
          have huge : N - 1 ≤ u.val := by
            by_cases hult : u.val < N - 1
            · exfalso
              have htval : t.val = N - 1 := by have := t.isLt; omega
              have hlt' : (⟨u.val, by omega⟩ : Fin N).val < t.val := by change u.val < t.val; omega
              have := (hu ⟨u.val, by omega⟩ hlt').mpr rfl
              change w.val = u.val at this
              omega
            · omega
          dsimp [M, m_F3KB_derrota]
          have h1 : ¬ (wlast.val < N - 1) := by change ¬ (N - 1 < N - 1); omega
          have h2 : ¬ (u.val < N - 1) := by omega
          simp only [h1, h2, ↓reduceIte]
          exact Nat.le_refl 1
  · intro v hv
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
  · intro hKB
    have ⟨d', hd'⟩ := (hKB wnone hRB_none).1
    have hbad : N = d'.val := hd'
    have := d'.isLt
    omega
  · intro hKB
    have hbad : N = N - 1 := hKB wnone hRB_none
    omega

/--
Refuerzo Paso 0(a) (F4b; propuesto por la sesión coordinadora (Claude) y aprobado por Luis,
`2026-12-21`): `m_semana N` como modelo principal de `F3-WS` (`∀ N ≥ 2`).
Permite examen en **todo** día `d < N` (no solo días 0 y 1), cumple `T, D, KK, Obs`
globales y `E_exacto, S, K_Anuncio` en cada día `d < N`, abandona `Ret_global` y
`Ret_ant_global`, y pierde `K(Anuncio)` en la víspera del último día `N − 1`.
-/
theorem F3WS_modelo_semana (N : Nat) (hN2 : 2 ≤ N) :
    let hN : 0 < N := by omega
    let M := m_semana N
    M.T_global ∧ M.D_global ∧ M.KK_global ∧ M.Obs_global ∧
    ¬ M.Ret_global ∧ ¬ M.Ret_ant_global ∧
    (∀ d : Fin N,
      let wd : Fin (N + 1) := ⟨d.val, by omega⟩
      M.E_exacto wd ∧ M.S wd ∧ M.K_Anuncio hN wd) ∧
    ¬ M.K ⟨N - 1, by omega⟩ M.Anuncio ⟨N - 1, by omega⟩ := by
  intro hN M
  have hbase := F2BC_semana_modelo N hN2
  rcases hbase with ⟨hT, hD, hKK, hObs, _, hnoRet, hnoRetAnt0, hall, hloss⟩
  refine ⟨hT, hD, hKK, hObs, hnoRet, ?_, hall, hloss⟩
  intro hRA
  apply hnoRetAnt0
  intro t ht u v h0u htv
  exact hRA ⟨0, hN⟩ t ht ⟨0, by omega⟩ u v h0u htv

/-- Principio del buen orden en `Nat` (sin depender de `Nat.find` de Mathlib). -/
private theorem existe_min_nat {P : Nat → Prop} (n : Nat) (hn : P n) :
    ∃ m : Nat, P m ∧ ∀ k : Nat, P k → m ≤ k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ k : Nat, k < n ∧ P k
    · rcases hlt with ⟨k, hkn, hPk⟩
      exact ih k hkn hPk
    · refine ⟨n, hn, ?_⟩
      intro k hPk
      by_cases hkn : k < n
      · exact False.elim (hlt ⟨k, hkn, hPk⟩)
      · omega

/--
Refuerzo Paso 0(b) (F4b; propuesto por la sesión coordinadora (Claude) y aprobado por Luis,
`2026-12-21`): como `R_K` es reflexiva y `rank : W → Nat` toma valores en los
naturales, siempre existe un mundo accesible de rango mínimo; por tanto `D_global` vale
automáticamente para todo `ModeloPlaus`.
-/
theorem F3KB_D_global_auto {W : Type} {N : Nat} (M : ModeloPlaus W N) :
    M.aModeloB.D_global := by
  intro t w
  have hex : ∃ n : Nat, ∃ v : W, M.R_K t w v ∧ M.rank v = n :=
    ⟨M.rank w, w, fun _ _ => Iff.rfl, rfl⟩
  rcases hex with ⟨n, hn⟩
  have ⟨m, hm, hmin⟩ := existe_min_nat (P := fun k => ∃ v : W, M.R_K t w v ∧ M.rank v = k) n hn
  rcases hm with ⟨v, hKv, hrv⟩
  refine ⟨v, hKv, ?_⟩
  intro u hKu
  rw [hrv]
  exact hmin (M.rank u) ⟨u, hKu, rfl⟩

/--
Teorema de coste para `F3-KB` (`∀ N ≥ 1`): si la sorpresa se interpreta doxásticamente
(`S_B` dentro de `aModeloB`), cualquier modelo de plausibilidad con orden fijo `rank`
(monotonía racional AGM) sigue refutando `B_0(E ∧ S_B)`.
Paso 0(b) (eliminación de `hD` propuesta por la sesión coordinadora (Claude) y aprobada
por Luis, `2026-12-21`): ya **no** requiere la hipótesis `hD`, pues se deduce de
`F3KB_D_global_auto`.
-/
theorem F3KB_colapso_RM_doxastico {W : Type} {N : Nat} (M : ModeloPlaus W N)
    (hN : 0 < N) (w0 : W) :
    ¬ M.aModeloB.K_Anuncio hN w0 := by
  intro hKA
  have hElim : ∀ (k : Nat) (v : W), M.R_B ⟨0, hN⟩ w0 v →
      ∀ d : Fin N, N - k ≤ d.val → ¬ M.E d v := by
    intro k
    induction k with
    | zero =>
      intro _ _ d hd
      have := d.isLt
      omega
    | succ k ih =>
      intro v hv d hd hed
      have ⟨hEx_v, hS_v⟩ := hKA v hv
      have hnotK := hS_v d hed
      have ⟨u, hnu⟩ : ∃ u : W, ¬ (M.R_B d v u → M.E d u) := by
        apply Classical.byContradiction
        intro hne
        apply hnotK
        intro u hr
        apply Classical.byContradiction
        intro hnE
        exact hne ⟨u, fun hf => hnE (hf hr)⟩
      have hRdu : M.R_B d v u := Classical.byContradiction fun hnr => hnu (fun hr => False.elim (hnr hr))
      have hnotEu : ¬ M.E d u := fun heu => hnu (fun _ => heu)
      have hprev_v : ∀ j : Fin N, j.val < d.val → ¬ M.E j v := by
        intro j hj hej
        have heq := hEx_v.2 j d hej hed
        have := congrArg Fin.val heq
        omega
      have hprev_u : ∀ j : Fin N, j.val < d.val → ¬ M.E j u :=
        fun j hj hej => hprev_v j hj ((hRdu.1 j hj).mpr hej)
      have hrank_uv : M.rank u ≤ M.rank v := hRdu.2 v (fun _ _ => Iff.rfl)
      have hR0u : M.R_B ⟨0, hN⟩ w0 u := by
        refine ⟨fun _ hj => False.elim (Nat.not_lt_zero _ hj), ?_⟩
        intro x hKx
        exact Nat.le_trans hrank_uv (hv.2 x hKx)
      have ⟨d', hd'⟩ := (hKA u hR0u).1.1
      by_cases hlt : d'.val < d.val
      · exact hprev_u d' hlt hd'
      · by_cases heq : d'.val = d.val
        · have hfin : d' = d := Fin.ext heq
          exact hnotEu (hfin ▸ hd')
        · exact ih u hR0u d' (by omega) hd'
  have ⟨v, hv⟩ := F3KB_D_global_auto M ⟨0, hN⟩ w0
  have ⟨d, hd⟩ := (hKA v hv).1.1
  exact hElim N v hv d (by omega) hd

end SurpriseExam.Familia3

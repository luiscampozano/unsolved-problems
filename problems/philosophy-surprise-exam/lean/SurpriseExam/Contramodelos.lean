import SurpriseExam.Nucleo

/-!
# F3b — Contramodelos certificados en Lean 4

Todos los contramodelos se demuestran directamente sobre las definiciones de
`SurpriseExam.Nucleo` (sin tácticas de decisión nativa, sin axiomas extra).

Incluye:
1. Un contramodelo por cada pieza retirada (`K_Anuncio`, `Obs`, `Ret`, `KK`,
   `T`/`D` + `S`, `T`/`D` + `E`, y `Cierre` en semántica algebraica `ModeloAlg`).
2. Régimen local para `N ≥ 2` (`cm_regimen_local`, coincide con `cm_sin_Obs`).
3. Régimen M solo `Ret` local (`cm_solo_Ret_local`, coincide con `cm_sin_Ret`).
4. `Ret_ant` (`A5b`) con `E + S` sin `T` ni `D` (`cm_RetAnt_ES`).
5. Artefacto acotado en `N = 1`: `cm_n1_M3_Cierre_D_E_KAnuncio` (`M = 3`) junto
   con la imposibilidad `imposible_n1_M2_Cierre_D_E_KAnuncio` (`M = 2`), más
   `cm_n1_M2_Cierre_D_S_KAnuncio` (`M = 2`).
-/

namespace SurpriseExam.Contramodelos

open SurpriseExam.Nucleo

private theorem fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ x : Fin 2, P x
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

private theorem fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ x : Fin 3, P x
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

/-! ## 1. Contramodelos por pieza retirada (`N ≥ 2` / `N ≥ 1`) -/

/-- Sin `K_Anuncio` (`∀ N ≥ 2`, `W = Fin N`). -/
def m_sin_K_Anuncio (N : Nat) : Modelo (Fin N) N where
  E d w := d = w
  R t w v := (w.val < t.val ∧ v = w) ∨ (t.val ≤ w.val ∧ t.val ≤ v.val)

theorem cm_sin_K_Anuncio (N : Nat) (hN2 : 2 ≤ N) :
    let hN : 0 < N := by omega
    let M := m_sin_K_Anuncio N
    let w0 : Fin N := ⟨0, hN⟩
    M.E_exacto w0 ∧ M.S w0 ∧ M.T_global ∧ M.D_global ∧
    M.Obs_global ∧ M.Ret_global ∧ M.KK_global ∧ ¬ M.K_Anuncio hN w0 := by
  intro hN M w0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨w0, rfl⟩, fun d₁ d₂ h1 h2 => h1.trans h2.symm⟩
  · intro d hd hK
    have hd0 : d = w0 := hd
    let w1 : Fin N := ⟨1, by omega⟩
    have hR01 : M.R d w0 w1 := by
      subst hd0
      right
      exact ⟨Nat.le_refl 0, Nat.zero_le 1⟩
    have heq : d = w1 := hK w1 hR01
    have := congrArg Fin.val (hd0.symm.trans heq)
    change 0 = 1 at this
    omega
  · intro t w
    by_cases hlt : w.val < t.val
    · left; exact ⟨hlt, rfl⟩
    · right; exact ⟨by omega, by omega⟩
  · intro t w
    refine ⟨w, ?_⟩
    by_cases hlt : w.val < t.val
    · left; exact ⟨hlt, rfl⟩
    · right; exact ⟨by omega, by omega⟩
  · intro t w hprev v hR j hj
    have htw : t.val ≤ w.val := by
      by_cases hwlt : w.val < t.val
      · exact False.elim (hprev w hwlt rfl)
      · omega
    have htv : t.val ≤ v.val := by
      rcases hR with ⟨h1, _⟩ | ⟨_, h2⟩
      · omega
      · exact h2
    intro hjeqv
    have hjv : j.val = v.val := congrArg Fin.val hjeqv
    omega
  · intro r t hrt w v hR
    rcases hR with ⟨hwlt, hvw⟩ | ⟨htw, htv⟩
    · by_cases hwr : w.val < r.val
      · left; exact ⟨hwr, hvw⟩
      · right; exact ⟨by omega, by subst hvw; omega⟩
    · right; exact ⟨by omega, by omega⟩
  · intro t w u v h1 h2
    rcases h1 with ⟨_, huw⟩ | ⟨htw, htu⟩
    · simpa [huw] using h2
    · rcases h2 with ⟨hult, _⟩ | ⟨_, htv⟩
      · omega
      · right; exact ⟨htw, htv⟩
  · intro hKA
    let vlast : Fin N := ⟨N - 1, by omega⟩
    have hR0last : M.R w0 w0 vlast := Or.inr ⟨Nat.le_refl 0, Nat.zero_le (N - 1)⟩
    have hSlast := (hKA vlast hR0last).2
    apply hSlast vlast rfl
    intro u hRu
    rcases hRu with ⟨h, _⟩ | ⟨_, hle⟩
    · omega
    · apply Fin.ext
      have hlt : u.val < N := u.isLt
      have hle' : N - 1 ≤ u.val := hle
      change N - 1 = u.val
      omega

/-- Sin `Obs_global` (`∀ N ≥ 2`, `W = Fin 2`). También satisface `Obs_local 0` (régimen local). -/
def m_sin_Obs (N : Nat) : Modelo (Fin 2) N where
  E d w := (d.val = 0 ∧ w = 0) ∨ (d.val = 1 ∧ w = 1)
  R _ _ _ := True

theorem cm_sin_Obs (N : Nat) (hN2 : 2 ≤ N) :
    let hN : 0 < N := by omega
    let M := m_sin_Obs N
    M.E_exacto 0 ∧ M.S 0 ∧ M.K_Anuncio hN 0 ∧
    M.T_global ∧ M.D_global ∧ M.Ret_global ∧ M.KK_global ∧
    M.Obs_local 0 ∧ ¬ M.Obs_global := by
  intro hN M
  have hEx0 : M.E_exacto 0 := by
    refine ⟨⟨⟨0, hN⟩, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
    intro d₁ d₂ h1 h2
    apply Fin.ext
    rcases h1 with ⟨h1, _⟩ | ⟨_, h1⟩ <;> rcases h2 with ⟨h2, _⟩ | ⟨_, h2⟩ <;> simp_all
  have hEx1 : M.E_exacto 1 := by
    refine ⟨⟨⟨1, by omega⟩, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
    intro d₁ d₂ h1 h2
    apply Fin.ext
    rcases h1 with ⟨_, h1⟩ | ⟨h1, _⟩ <;> rcases h2 with ⟨_, h2⟩ | ⟨h2, _⟩ <;> simp_all
  have hS0 : M.S 0 := by
    intro d hd hK
    rcases hd with ⟨_, _⟩ | ⟨_, h⟩
    · have hE1 := hK 1 trivial
      rcases hE1 with ⟨_, h⟩ | ⟨_, _⟩ <;> simp_all
    · cases h
  have hS1 : M.S 1 := by
    intro d hd hK
    rcases hd with ⟨_, h⟩ | ⟨_, _⟩
    · cases h
    · have hE0 := hK 0 trivial
      rcases hE0 with ⟨_, _⟩ | ⟨_, h⟩ <;> simp_all
  refine ⟨hEx0, hS0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v _
    exact fin2_cases ⟨hEx0, hS0⟩ ⟨hEx1, hS1⟩ v
  · intro _ _; trivial
  · intro _ w; exact ⟨w, trivial⟩
  · intro _ _ _ _ _ _; trivial
  · intro _ _ _ _ _ _; trivial
  · intro t hprev v _ j hj
    have ht0 : t.val = 0 := by
      by_cases h0 : t.val = 0
      · exact h0
      · exfalso
        exact hprev ⟨0, hN⟩ (by change 0 < t.val; omega) (Or.inl ⟨rfl, rfl⟩)
    omega
  · intro hObs
    have hprev1 : ∀ j : Fin N, j.val < (⟨1, by omega⟩ : Fin N).val → ¬ M.E j 1 := by
      intro j hj hej
      change j.val < 1 at hj
      rcases hej with ⟨_, h1⟩ | ⟨h1, _⟩
      · cases h1
      · omega
    exact hObs ⟨1, by omega⟩ 1 hprev1 0 trivial ⟨0, hN⟩ (by change 0 < 1; omega) (Or.inl ⟨rfl, rfl⟩)

/-- Régimen local para `N ≥ 2`: `Obs` solo local en `w0 = 0`, resto global. -/
theorem cm_regimen_local (N : Nat) (hN2 : 2 ≤ N) :
    let hN : 0 < N := by omega
    let M := m_sin_Obs N
    M.E_exacto 0 ∧ M.S 0 ∧ M.K_Anuncio hN 0 ∧
    M.T_global ∧ M.D_global ∧ M.Ret_global ∧ M.KK_global ∧
    M.Obs_local 0 ∧ ¬ M.Obs_global :=
  cm_sin_Obs N hN2

/-- Sin `Ret_global` (`∀ N ≥ 2`, `W = Fin 3`). También satisface `Ret_local 0` (solo `Ret` local). -/
def m_sin_Ret (N : Nat) : Modelo (Fin 3) N where
  E d w := (d.val = 0 ∧ w = 0) ∨ (d.val = 1 ∧ w = 1)
  R t w v :=
    if t.val = 0 then (w = 2 ∨ v ≠ 2)
    else if t.val = 1 then (w = 0 → v = 0) ∧ (w ≠ 0 → v ≠ 0)
    else w = v

theorem cm_sin_Ret (N : Nat) (hN2 : 2 ≤ N) :
    let hN : 0 < N := by omega
    let M := m_sin_Ret N
    M.E_exacto 0 ∧ M.S 0 ∧ M.K_Anuncio hN 0 ∧
    M.T_global ∧ M.D_global ∧ M.Obs_global ∧ M.KK_global ∧
    M.Ret_local 0 ∧ ¬ M.Ret_global := by
  intro hN M
  have hEx0 : M.E_exacto 0 := by
    refine ⟨⟨⟨0, hN⟩, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
    intro d₁ d₂ h1 h2
    apply Fin.ext
    rcases h1 with ⟨h1, _⟩ | ⟨_, h1⟩ <;> rcases h2 with ⟨h2, _⟩ | ⟨_, h2⟩ <;> simp_all
  have hEx1 : M.E_exacto 1 := by
    refine ⟨⟨⟨1, by omega⟩, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
    intro d₁ d₂ h1 h2
    apply Fin.ext
    rcases h1 with ⟨_, h1⟩ | ⟨h1, _⟩ <;> rcases h2 with ⟨_, h2⟩ | ⟨h2, _⟩ <;> simp_all
  have hS0 : M.S 0 := by
    intro d hd hK
    rcases hd with ⟨h0, _⟩ | ⟨_, h⟩
    · have hR01 : M.R d 0 1 := by
        dsimp [M, m_sin_Ret]
        simp [h0]
      have hE1 := hK 1 hR01
      rcases hE1 with ⟨_, h⟩ | ⟨_, _⟩ <;> simp_all
    · cases h
  have hS1 : M.S 1 := by
    intro d hd hK
    rcases hd with ⟨_, h⟩ | ⟨h1, _⟩
    · cases h
    · have hR12 : M.R d 1 2 := by
        dsimp [M, m_sin_Ret]
        simp [h1]
      have hE2 := hK 2 hR12
      rcases hE2 with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  have hT : M.T_global := by
    intro t w
    dsimp [M, m_sin_Ret]
    by_cases ht0 : t.val = 0
    · simp only [ht0, ↓reduceIte]
      by_cases hw : w = 2
      · left; exact hw
      · right; exact hw
    · by_cases ht1 : t.val = 1
      · simp only [ht1, ↓reduceIte]
        exact ⟨id, id⟩
      · simp only [ht0, ht1, ↓reduceIte]
  refine ⟨hEx0, hS0, ?_, hT, fun t w => ⟨w, hT t w⟩, ?_, ?_, ?_, ?_⟩
  · intro v hv
    dsimp [M, m_sin_Ret] at hv
    have hne2 : v ≠ 2 := by
      rcases hv with h | h
      · cases h
      · exact h
    match v with
    | ⟨0, _⟩ => exact ⟨hEx0, hS0⟩
    | ⟨1, _⟩ => exact ⟨hEx1, hS1⟩
    | ⟨2, _⟩ => exact False.elim (hne2 rfl)
  · intro t w hprev v hR j hj
    dsimp [M, m_sin_Ret] at hR
    by_cases ht0 : t.val = 0
    · omega
    · by_cases ht1 : t.val = 1
      · simp only [ht1, ↓reduceIte] at hR
        have hwne0 : w ≠ 0 := by
          intro hw0
          subst hw0
          exact hprev ⟨0, hN⟩ (by change 0 < t.val; omega) (Or.inl ⟨rfl, rfl⟩)
        have hvne0 : v ≠ 0 := hR.2 hwne0
        intro hej
        rcases hej with ⟨_, h0⟩ | ⟨h1, _⟩
        · exact hvne0 h0
        · omega
      · simp only [ht0, ht1, ↓reduceIte] at hR
        subst hR
        exact hprev j hj
  · intro t w u v h1 h2
    dsimp [M, m_sin_Ret] at h1 h2 ⊢
    by_cases ht0 : t.val = 0
    · simp only [ht0, ↓reduceIte] at h1 h2 ⊢
      rcases h1 with hw2 | hu2
      · left; exact hw2
      · rcases h2 with hu2' | hv2
        · exact False.elim (hu2 hu2')
        · right; exact hv2
    · by_cases ht1 : t.val = 1
      · simp only [ht1, ↓reduceIte] at h1 h2 ⊢
        exact ⟨fun hw0 => h2.1 (h1.1 hw0), fun hwne0 => h2.2 (h1.2 hwne0)⟩
      · simp only [ht0, ht1, ↓reduceIte] at h1 h2 ⊢
        exact h1.trans h2
  · intro r t hrt v hR
    dsimp [M, m_sin_Ret] at hR
    by_cases ht0 : t.val = 0
    · omega
    · by_cases ht1 : t.val = 1
      · simp only [ht1, ↓reduceIte] at hR
        have hv0 : v = 0 := hR.1 trivial
        subst hv0
        exact hT r 0
      · simp only [ht0, ht1, ↓reduceIte] at hR
        subst hR
        exact hT r 0
  · intro hRet
    have hR12 : M.R ⟨1, by omega⟩ 1 2 := by
      dsimp [M, m_sin_Ret]
      simp
    have hR02 : M.R ⟨0, hN⟩ 1 2 := hRet ⟨0, hN⟩ ⟨1, by omega⟩ (by change 0 < 1; omega) 1 2 hR12
    dsimp [M, m_sin_Ret] at hR02
    rcases hR02 with h1 | h2
    · cases h1
    · exact h2 rfl

/-- Régimen M (solo `Ret` local en `w0 = 0`, resto global) para `N ≥ 2`. -/
theorem cm_solo_Ret_local (N : Nat) (hN2 : 2 ≤ N) :
    let hN : 0 < N := by omega
    let M := m_sin_Ret N
    M.E_exacto 0 ∧ M.S 0 ∧ M.K_Anuncio hN 0 ∧
    M.T_global ∧ M.D_global ∧ M.Obs_global ∧ M.KK_global ∧
    M.Ret_local 0 ∧ ¬ M.Ret_global :=
  cm_sin_Ret N hN2

/-- Sin `KK_w0_t0` (`∀ N ≥ 2`, `W = Fin 3`). -/
def m_sin_KK (N : Nat) : Modelo (Fin 3) N where
  E d w := (d.val = 0 ∧ w = 0) ∨ (d.val = 1 ∧ w = 1)
  R t w v :=
    if t.val = 0 then (w = 0 → v ≠ 2)
    else if t.val = 1 then (w = 0 → v = 0) ∧ (w ≠ 0 → v ≠ 0)
    else w = v

theorem cm_sin_KK (N : Nat) (hN2 : 2 ≤ N) :
    let hN : 0 < N := by omega
    let M := m_sin_KK N
    M.E_exacto 0 ∧ M.S 0 ∧ M.K_Anuncio hN 0 ∧
    M.T_global ∧ M.D_global ∧ M.Obs_global ∧ M.Ret_global ∧ ¬ M.KK_w0_t0 hN 0 := by
  intro hN M
  have hEx0 : M.E_exacto 0 := by
    refine ⟨⟨⟨0, hN⟩, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
    intro d₁ d₂ h1 h2
    apply Fin.ext
    rcases h1 with ⟨h1, _⟩ | ⟨_, h1⟩ <;> rcases h2 with ⟨h2, _⟩ | ⟨_, h2⟩ <;> simp_all
  have hEx1 : M.E_exacto 1 := by
    refine ⟨⟨⟨1, by omega⟩, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
    intro d₁ d₂ h1 h2
    apply Fin.ext
    rcases h1 with ⟨_, h1⟩ | ⟨h1, _⟩ <;> rcases h2 with ⟨_, h2⟩ | ⟨h2, _⟩ <;> simp_all
  have hS0 : M.S 0 := by
    intro d hd hK
    rcases hd with ⟨h0, _⟩ | ⟨_, h⟩
    · have hR01 : M.R d 0 1 := by
        dsimp [M, m_sin_KK]
        simp [h0]
      have hE1 := hK 1 hR01
      rcases hE1 with ⟨_, h⟩ | ⟨_, _⟩ <;> simp_all
    · cases h
  have hS1 : M.S 1 := by
    intro d hd hK
    rcases hd with ⟨_, h⟩ | ⟨h1, _⟩
    · cases h
    · have hR12 : M.R d 1 2 := by
        dsimp [M, m_sin_KK]
        simp [h1]
      have hE2 := hK 2 hR12
      rcases hE2 with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  have hT : M.T_global := by
    intro t w
    dsimp [M, m_sin_KK]
    by_cases ht0 : t.val = 0
    · simp only [ht0, ↓reduceIte]
      intro hw0; subst hw0; decide
    · by_cases ht1 : t.val = 1
      · simp only [ht1, ↓reduceIte]
        exact ⟨id, id⟩
      · simp only [ht0, ht1, ↓reduceIte]
  refine ⟨hEx0, hS0, ?_, hT, fun t w => ⟨w, hT t w⟩, ?_, ?_, ?_⟩
  · intro v hv
    dsimp [M, m_sin_KK] at hv
    have hne2 : v ≠ 2 := hv rfl
    match v with
    | ⟨0, _⟩ => exact ⟨hEx0, hS0⟩
    | ⟨1, _⟩ => exact ⟨hEx1, hS1⟩
    | ⟨2, _⟩ => exact False.elim (hne2 rfl)
  · intro t w hprev v hR j hj
    dsimp [M, m_sin_KK] at hR
    by_cases ht0 : t.val = 0
    · omega
    · by_cases ht1 : t.val = 1
      · simp only [ht1, ↓reduceIte] at hR
        have hwne0 : w ≠ 0 := by
          intro hw0
          subst hw0
          exact hprev ⟨0, hN⟩ (by change 0 < t.val; omega) (Or.inl ⟨rfl, rfl⟩)
        have hvne0 : v ≠ 0 := hR.2 hwne0
        intro hej
        rcases hej with ⟨_, h0⟩ | ⟨h1, _⟩
        · exact hvne0 h0
        · omega
      · simp only [ht0, ht1, ↓reduceIte] at hR
        subst hR
        exact hprev j hj
  · intro r t hrt w v hR
    dsimp [M, m_sin_KK] at hR ⊢
    by_cases ht0 : t.val = 0
    · omega
    · by_cases ht1 : t.val = 1
      · have hr0 : r.val = 0 := by omega
        simp only [ht1, ↓reduceIte] at hR
        simp only [hr0, ↓reduceIte]
        intro hw0
        rw [hR.1 hw0]
        decide
      · simp only [ht0, ht1, ↓reduceIte] at hR
        subst hR
        exact hT r w
  · intro hKK
    have h01 : M.R ⟨0, hN⟩ 0 1 := by dsimp [M, m_sin_KK]; simp
    have h12 : M.R ⟨0, hN⟩ 1 2 := by dsimp [M, m_sin_KK]; simp
    have h02 := hKK 1 2 h01 h12
    dsimp [M, m_sin_KK] at h02
    exact h02 rfl rfl

/-- Sin `T`, `D` ni `S` (`∀ N ≥ 1`, `W = Fin 1`). -/
def m_sin_T_D_S (N : Nat) : Modelo (Fin 1) N where
  E d _ := d.val = 0
  R _ _ _ := False

theorem cm_sin_T_D_S (N : Nat) (hN : 0 < N) :
    let M := m_sin_T_D_S N
    M.E_exacto 0 ∧ M.K_Anuncio hN 0 ∧
    M.Obs_global ∧ M.Ret_global ∧ M.KK_global ∧
    ¬ M.T_w0_t0 hN 0 ∧ ¬ M.D_w0_t0 hN 0 ∧ ¬ M.S 0 := by
  intro M
  refine ⟨⟨⟨⟨0, hN⟩, rfl⟩, fun d₁ d₂ h1 h2 => Fin.ext (h1.trans h2.symm)⟩,
          fun _ h => False.elim h,
          fun _ _ _ _ h => False.elim h,
          fun _ _ _ _ _ h => False.elim h,
          fun _ _ _ _ h => False.elim h,
          id,
          fun ⟨_, h⟩ => h,
          fun hS => hS ⟨0, hN⟩ rfl (fun _ h => False.elim h)⟩

/-- Sin `T`, `D` ni `E` (`∀ N ≥ 1`, `W = Fin 1`). -/
def m_sin_T_D_E (N : Nat) : Modelo (Fin 1) N where
  E _ _ := False
  R _ _ _ := False

theorem cm_sin_T_D_E (N : Nat) (hN : 0 < N) :
    let M := m_sin_T_D_E N
    M.S 0 ∧ M.K_Anuncio hN 0 ∧
    M.Obs_global ∧ M.Ret_global ∧ M.KK_global ∧
    ¬ M.T_w0_t0 hN 0 ∧ ¬ M.D_w0_t0 hN 0 ∧ ¬ M.E_exacto 0 := by
  intro M
  refine ⟨fun _ h => False.elim h,
          fun _ h => False.elim h,
          fun _ _ _ _ h => False.elim h,
          fun _ _ _ _ _ h => False.elim h,
          fun _ _ _ _ h => False.elim h,
          id,
          fun ⟨_, h⟩ => h,
          fun ⟨⟨_, h⟩, _⟩ => h⟩

/-- Modelo algebraico booleano sobre `Fin 2` para certificar el contramodelo sin `Cierre`. -/
structure ModeloAlg (N : Nat) where
  E : Fin N → Fin 2 → Bool
  K : Fin N → (Fin 2 → Bool) → (Fin 2 → Bool)

def k_no_cierre (P : Fin 2 → Bool) (w : Fin 2) : Bool :=
  if P 0 && P 1 then (w == 1) else P w

def m_sin_Cierre (N : Nat) : ModeloAlg N where
  E d _ := d.val == 0
  K _ := k_no_cierre

def ModeloAlg.E_exacto {N : Nat} (M : ModeloAlg N) (w : Fin 2) : Bool :=
  ((List.finRange N).filter (fun d => M.E d w)).length == 1

def ModeloAlg.S {N : Nat} (M : ModeloAlg N) (w : Fin 2) : Bool :=
  (List.finRange N).all (fun d => !M.E d w || !M.K d (M.E d) w)

def ModeloAlg.Anuncio {N : Nat} (M : ModeloAlg N) (w : Fin 2) : Bool :=
  M.E_exacto w && M.S w

/-- Sin `Cierre` (`∀ N ≥ 1`, `W = Fin 2`, operadores `K_t` no normales). -/
theorem cm_sin_Cierre (N : Nat) (hN : 0 < N) :
    let M := m_sin_Cierre N
    M.E_exacto 0 = true ∧
    M.S 0 = true ∧
    M.K ⟨0, hN⟩ M.Anuncio 0 = true ∧
    (∀ t P w, M.K t P w = true → P w = true) ∧
    (∀ t P w, ¬ (M.K t P w = true ∧ M.K t (fun x => !P x) w = true)) ∧
    (∀ t w, 0 < t.val → (∀ j : Fin N, j.val < t.val → M.E j w = false) →
            M.K t (fun x => (List.finRange N).all (fun j => !(decide (j.val < t.val)) || !M.E j x)) w = true) ∧
    (∀ r t P w, r.val < t.val → M.K r P w = true → M.K t P w = true) ∧
    (∀ t P w, M.K t P w = true → M.K t (M.K t P) w = true) ∧
    ¬ (∀ P Q w, M.K ⟨0, hN⟩ (fun x => P x && Q x) w = true →
                M.K ⟨0, hN⟩ P w = true ∧ M.K ⟨0, hN⟩ Q w = true) := by
  intro M
  have hEx : ∀ w : Fin 2, M.E_exacto w = true := by
    intro w
    dsimp [ModeloAlg.E_exacto, M, m_sin_Cierre]
    have hcount : ((List.finRange N).filter (fun d => d.val == 0)).length = 1 := by
      cases N with
      | zero => omega
      | succ k =>
        rw [List.finRange_succ]
        simp only [List.filter_cons, Fin.val_zero, beq_self_eq_true, ↓reduceIte, List.length_cons]
        have hnil : (List.map Fin.succ (List.finRange k)).filter (fun d => d.val == 0) = [] := by
          rw [List.filter_eq_nil_iff]
          intro d hd
          rw [List.mem_map] at hd
          rcases hd with ⟨x, _, rfl⟩
          simp
        rw [hnil]
        rfl
    simp [hcount]
  have hK0_val : ∀ w : Fin 2, M.K ⟨0, hN⟩ (M.E ⟨0, hN⟩) w = (w == 1) := by
    intro w
    dsimp [M, m_sin_Cierre, k_no_cierre]
  have hS_val : ∀ w : Fin 2, M.S w = (w == 0) := by
    intro w
    dsimp [ModeloAlg.S]
    cases N with
    | zero => omega
    | succ k =>
      rw [List.finRange_succ]
      have hrest : (List.map Fin.succ (List.finRange k)).all
          (fun d => !M.E d w || !M.K d (M.E d) w) = true := by
        rw [List.all_eq_true]
        intro d hd
        rw [List.mem_map] at hd
        rcases hd with ⟨x, _, rfl⟩
        simp [M, m_sin_Cierre]
      simp only [List.all_cons, hrest, Bool.and_true]
      have h0 : M.E 0 w = true := by simp [M, m_sin_Cierre]
      have hk0 : M.K 0 (M.E 0) w = (w == 1) := hK0_val w
      rw [h0, hk0]
      match w with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
  have hAnun : M.Anuncio = (fun w => w == 0) := by
    funext w
    simp [ModeloAlg.Anuncio, hEx w, hS_val w]
  have hT : ∀ t P w, M.K t P w = true → P w = true := by
    intro _ P w hK
    dsimp [M, m_sin_Cierre, k_no_cierre] at hK
    split at hK
    · rename_i hand
      simp [Bool.and_eq_true] at hand
      match w with
      | ⟨0, _⟩ => exact hand.1
      | ⟨1, _⟩ => exact hand.2
    · exact hK
  refine ⟨hEx 0, by simp [hS_val 0], ?_, hT, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hAnun]
    dsimp [M, m_sin_Cierre, k_no_cierre]
  · intro t P w ⟨h1, h2⟩
    have hp := hT t P w h1
    have hnp := hT t (fun x => !P x) w h2
    simp [hp] at hnp
  · intro t w htpos hprev
    exfalso
    have h0 : (⟨0, hN⟩ : Fin N).val < t.val := by change 0 < t.val; exact htpos
    have hf := hprev ⟨0, hN⟩ h0
    simp [M, m_sin_Cierre] at hf
  · intro _ _ _ _ _ h; exact h
  · intro _ P w hK
    dsimp [M, m_sin_Cierre, k_no_cierre] at hK ⊢
    by_cases h0 : P 0 = true
    · by_cases h1 : P 1 = true
      · simp [h0, h1] at hK ⊢
        exact hK
      · simp [h0, h1] at hK ⊢
        exact hK
    · simp [h0] at hK ⊢
      exact hK
  · intro hDist
    have hP0 := hDist (fun x => x == 0) (fun _ => true) 0 (by dsimp [M, m_sin_Cierre, k_no_cierre]; decide)
    have hbad := hP0.2
    dsimp [M, m_sin_Cierre, k_no_cierre] at hbad
    cases hbad

/-! ## 2. `Ret_ant` (`A5b`) con `E + S` sin `T` ni `D` (`∀ N ≥ 2`) -/

def m_RetAnt_ES (N : Nat) : Modelo (Fin 2) N where
  E d w := d.val = 1 ∧ w = 0
  R t _ _ := t.val = 1

theorem cm_RetAnt_ES (N : Nat) (hN2 : 2 ≤ N) :
    let hN : 0 < N := by omega
    let M := m_RetAnt_ES N
    M.E_exacto 0 ∧ M.S 0 ∧ M.K_Anuncio hN 0 ∧
    M.Obs_global ∧ M.Ret_ant_global ∧ M.KK_global ∧
    ¬ M.T_w0_t0 hN 0 ∧ ¬ M.D_w0_t0 hN 0 := by
  intro hN M
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨⟨1, by omega⟩, ⟨rfl, rfl⟩⟩, ?_⟩
    intro d₁ d₂ h1 h2
    exact Fin.ext (h1.1.trans h2.1.symm)
  · intro d hd hK
    have hd1 : d.val = 1 := hd.1
    have hE1 := hK 1 hd1
    cases hE1.2
  · intro _ h; cases h
  · intro t _ _ _ hR j hj hej
    dsimp [M, m_RetAnt_ES] at hR hej
    omega
  · intro r t hrt _ _ _ hRr hRt
    dsimp [M, m_RetAnt_ES] at hRr hRt
    omega
  · intro _ _ _ _ h _; exact h
  · intro h; cases h
  · intro ⟨_, h⟩; cases h

/-! ## 3. Artefacto acotado en `N = 1` (`M = 3` vs. `M = 2`) y 6.º MSS (`M = 2`) -/

/-- Testigo real `M = 3` de `{Cierre, D, E, K_Anuncio}` en `N = 1`: `E_0 = {0, 2}`, `R_0 = {0→2, 1→2, 2→1}`. -/
def m_n1_M3_Cierre_D_E_KAnuncio : Modelo (Fin 3) 1 where
  E _ w := w ≠ 1
  R _ w v := (w = 0 ∧ v = 2) ∨ (w = 1 ∧ v = 2) ∨ (w = 2 ∧ v = 1)

theorem cm_n1_M3_Cierre_D_E_KAnuncio :
    let M := m_n1_M3_Cierre_D_E_KAnuncio
    let h1 : 0 < 1 := by decide
    M.E_exacto 0 ∧ M.K_Anuncio h1 0 ∧ M.D_global ∧
    ¬ M.S 0 ∧ ¬ M.T_w0_t0 h1 0 ∧ ¬ M.KK_w0_t0 h1 0 := by
  intro M h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨0, by show (0 : Fin 3) ≠ 1; decide⟩, fun d₁ d₂ _ _ => Fin.ext (by omega)⟩
  · intro v hv
    rcases hv with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · refine ⟨⟨⟨0, by show (2 : Fin 3) ≠ 1; decide⟩, fun d₁ d₂ _ _ => Fin.ext (by omega)⟩, ?_⟩
      intro d hd hK
      have hbad := hK 1 (Or.inr (Or.inr ⟨rfl, rfl⟩))
      exact hbad rfl
    · cases h
    · cases h
  · intro _ w
    match w with
    | ⟨0, _⟩ => exact ⟨2, Or.inl ⟨rfl, rfl⟩⟩
    | ⟨1, _⟩ => exact ⟨2, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    | ⟨2, _⟩ => exact ⟨1, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  · intro hS
    apply hS 0 (by show (0 : Fin 3) ≠ 1; decide)
    intro v hv
    rcases hv with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · show (2 : Fin 3) ≠ 1; decide
    · cases h
    · cases h
  · intro hT; rcases hT with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  · intro hKK
    have h01 := hKK 2 1 (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inr ⟨rfl, rfl⟩))
    rcases h01 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h

/-- Imposibilidad en `M = 2` del mismo subconjunto `{Cierre, D, E, K_Anuncio}` en `N = 1`. -/
theorem imposible_n1_M2_Cierre_D_E_KAnuncio (M : Modelo (Fin 2) 1)
    (hE : M.E_exacto 0)
    (hKA : M.K_Anuncio (by decide) 0)
    (hD : M.D_w0_t0 (by decide) 0) : False := by
  have he0_0 : M.E ⟨0, by decide⟩ 0 := by
    have ⟨d, hd⟩ := hE.1
    have : d = ⟨0, by decide⟩ := Fin.ext (by have := d.isLt; omega)
    exact this ▸ hd
  have ⟨v, hv⟩ := hD
  have he0_v : M.E ⟨0, by decide⟩ v := by
    have ⟨d, hd⟩ := (hKA v hv).1.1
    have : d = ⟨0, by decide⟩ := Fin.ext (by have := d.isLt; omega)
    exact this ▸ hd
  have hnotK := (hKA v hv).2 ⟨0, by decide⟩ he0_v
  have ⟨u, hu⟩ : ∃ u : Fin 2, ¬ (M.R ⟨0, by decide⟩ v u → M.E ⟨0, by decide⟩ u) := by
    apply Classical.byContradiction
    intro hne
    apply hnotK
    intro u hr
    apply Classical.byContradiction
    intro hnE
    exact hne ⟨u, fun hf => hnE (hf hr)⟩
  have hRvu : M.R ⟨0, by decide⟩ v u := Classical.byContradiction fun hnr => hu (fun hr => False.elim (hnr hr))
  have hnotEu : ¬ M.E ⟨0, by decide⟩ u := fun heu => hu (fun _ => heu)
  match hv_eq : v with
  | ⟨0, _⟩ =>
    subst hv_eq
    have ⟨d, hd⟩ := (hKA u hRvu).1.1
    have : d = ⟨0, by decide⟩ := Fin.ext (by have := d.isLt; omega)
    exact hnotEu (this ▸ hd)
  | ⟨1, _⟩ =>
    subst hv_eq
    match u with
    | ⟨0, _⟩ => exact hnotEu he0_0
    | ⟨1, _⟩ => exact hnotEu he0_v

/-- Testigo `M = 2` de `{Cierre, D, S, K_Anuncio}` en `N = 1`: `E_0 = {1}`, `R_0 = {0→1, 1→0}`. -/
def m_n1_M2_Cierre_D_S_KAnuncio : Modelo (Fin 2) 1 where
  E _ w := w = 1
  R _ w v := w ≠ v

theorem cm_n1_M2_Cierre_D_S_KAnuncio :
    let M := m_n1_M2_Cierre_D_S_KAnuncio
    let h1 : 0 < 1 := by decide
    M.S 0 ∧ M.K_Anuncio h1 0 ∧ M.D_global ∧
    ¬ M.E_exacto 0 ∧ ¬ M.T_w0_t0 h1 0 ∧ ¬ M.KK_w0_t0 h1 0 := by
  intro M h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ h; cases h
  · intro v hv
    match v with
    | ⟨0, _⟩ => exact False.elim (hv rfl)
    | ⟨1, _⟩ =>
      refine ⟨⟨⟨⟨0, by decide⟩, rfl⟩, fun d₁ d₂ _ _ => Fin.ext (by omega)⟩, ?_⟩
      intro _ _ hK
      have hbad := hK 0 (by show (1 : Fin 2) ≠ 0; decide)
      cases hbad
  · intro _ w
    match w with
    | ⟨0, _⟩ => exact ⟨1, by show (0 : Fin 2) ≠ 1; decide⟩
    | ⟨1, _⟩ => exact ⟨0, by show (1 : Fin 2) ≠ 0; decide⟩
  · intro ⟨⟨_, h⟩, _⟩; cases h
  · intro h; exact h rfl
  · intro hKK
    exact hKK 1 0 (by show (0 : Fin 2) ≠ 1; decide) (by show (1 : Fin 2) ≠ 0; decide) rfl

end SurpriseExam.Contramodelos

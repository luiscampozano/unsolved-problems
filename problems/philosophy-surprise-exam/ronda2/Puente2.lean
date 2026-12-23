import SurpriseExam
/-!
# Ronda 2, J3: puente para las variantes sin vísperas explícitas (segunda parte)

F1-HM, F2-C, F6-KR, F6-DZ, F7-RAM, y lo que la teoría demuestra en F1-KM y F1-FB, que no tienen modelo testigo.
Definiciones repetidas de `Puente.lean` (los archivos de `ronda2/` se compilan sueltos).
-/
namespace Ronda2.Puente2
open SurpriseExam.Nucleo SurpriseExam.Familia1 SurpriseExam.Familia2

structure Traduccion (W : Type) (N : Nat) where
  limpio  : Fin N → W → Prop
  actitud : Fin N → W → Prop
  absurda : Fin N → W → Prop
def Traduccion.Da {W : Type} {N : Nat} (T : Traduccion W N) (f : Fin N → Prop) : Prop :=
  (∀ t, ∃ w, T.limpio t w) ∧ ∀ t w, T.limpio t w → (T.actitud t w ↔ f t)
def Traduccion.Sana {W : Type} {N : Nat} (T : Traduccion W N) (t : Fin N) : Prop :=
  ∀ w, T.limpio t w → ¬ T.absurda t w
def Traduccion.Degenerada {W : Type} {N : Nat} (T : Traduccion W N) (t : Fin N) : Prop :=
  ∀ w, T.limpio t w → T.absurda t w
def nunca (N : Nat) : Fin N → Prop := fun _ => False
def soloUltima (N : Nat) : Fin N → Prop := fun t => t.val = N - 1
def dosUltimas (N : Nat) : Fin N → Prop := fun t => N - 2 ≤ t.val

/-! ## F1-HM: modelo universal `evalHM`, mundos = valuaciones -/

theorem hmK (φ : Formula) (v : Nat → Bool) :
    evalHM φ v ↔ evalK (fun _ _ _ => True) (fun n u => u n = true) φ v := by
  induction φ generalizing v with
  | bot => exact Iff.rfl
  | atom _ => exact Iff.rfl
  | imp a b iha ihb => simp only [evalHM, evalK, iha, ihb]
  | box _ a iha =>
    simp only [evalHM, evalK]
    exact ⟨fun h u _ => (iha u).mp (h u), fun h u => (iha u).mpr (h u trivial)⟩

/-- Víspera `t` con el anuncio `A`: `Pr((A ∧ no antes de t) → E_t)`. -/
def deHM (N : Nat) (A : Formula) : Traduccion (Nat → Bool) N where
  limpio t v := ∀ j : Nat, j < t.val → ¬ v j = true
  actitud t v := evalHM (Pr ((A.and (no_antes_f t.val)).imp (E_f t.val))) v
  absurda t v := evalHM (Pr ((A.and (no_antes_f t.val)).imp .bot)) v

def dia (d : Nat) : Nat → Bool := fun k => decide (k = d)

theorem dia_I1 (N d : Nat) (hd : d < N) : evalHM (I1_HM N) (dia d) := by
  rw [hmK, I1_HM, evalK_E_unico]
  refine ⟨⟨d, hd, decide_eq_true rfl⟩, fun a b _ _ ha hb => ?_⟩
  have h1 : a = d := of_decide_eq_true ha
  have h2 : b = d := of_decide_eq_true hb
  omega
theorem dia_limpio (t d : Nat) (h : t ≤ d) : evalHM (no_antes_f t) (dia d) := by
  rw [hmK, evalK_no_antes]
  intro j hj e
  have : j = d := of_decide_eq_true e; omega
theorem and_hm {a b : Formula} {v : Nat → Bool} : evalHM (a.and b) v ↔ evalHM a v ∧ evalHM b v := by
  rw [hmK, evalK_and, ← hmK, ← hmK]
theorem existe_dia {N t : Nat} {v : Nat → Bool} (h : evalHM (I1_HM N) v) (hn : evalHM (no_antes_f t) v) :
    ∃ d, d < N ∧ t ≤ d ∧ evalHM (E_f d) v := by
  rw [hmK, I1_HM, evalK_E_unico] at h
  rw [hmK, evalK_no_antes] at hn
  obtain ⟨⟨d, hd, hv⟩, _⟩ := h
  by_cases hlt : d < t
  · exact absurd hv (hn d hlt)
  · exact ⟨d, hd, by omega, hv⟩

/-- F1-HM, medir: alarma solo la última noche. -/
theorem F1HM_medir_ultima (N : Nat) :
    (deHM N (I1_HM N)).Da (soloUltima N) ∧ ∀ t, (deHM N (I1_HM N)).Sana t := by
  refine ⟨⟨fun t => ⟨fun _ => false, fun _ _ h => by cases h⟩, fun t w _ => ⟨fun h => ?_, fun e v hv => ?_⟩⟩, fun t w _ h => ?_⟩
  · have ht := t.isLt
    have := h (dia (N-1)) (and_hm.mpr ⟨dia_I1 N (N-1) (by omega), dia_limpio _ _ (by omega)⟩)
    show t.val = N - 1
    exact of_decide_eq_true this
  · have e' : t.val = N - 1 := e
    obtain ⟨d, hd, htd, hE⟩ := existe_dia (and_hm.mp hv).1 (and_hm.mp hv).2
    have : d = t.val := by omega
    exact this ▸ hE
  · exact h (dia t.val) (and_hm.mpr ⟨dia_I1 N _ t.isLt, dia_limpio _ _ (Nat.le_refl _)⟩)

/-- F1-HM, aceptar (`I1' ∧ I4'`, `N ≥ 2`): alarma las dos últimas noches; la última es contradictoria. -/
theorem F1HM_aceptar (N : Nat) (hN : 2 ≤ N) :
    let T := deHM N ((I1_HM N).and (I4_HM N (I2_sem N)))
    T.Da (dosUltimas N) ∧ (∀ t, t.val < N - 1 → T.Sana t) ∧ T.Degenerada ⟨N - 1, by omega⟩ := by
  intro T
  have ⟨_, hsi, hno⟩ := F1HM_I4_consistente_salvo_ultimo N hN
  have si : ∀ d, d < N - 1 → evalHM ((I1_HM N).and (I4_HM N (I2_sem N))) (dia d) :=
    fun d hd => (hsi ⟨d, by omega⟩ hd).1
  have dd : ∀ {t : Nat} {v : Nat → Bool}, evalHM (((I1_HM N).and (I4_HM N (I2_sem N))).and (no_antes_f t)) v →
      ∃ d, d < N - 1 ∧ t ≤ d ∧ evalHM (E_f d) v := by
    intro t v hv
    have ⟨h1, h2⟩ := and_hm.mp hv
    obtain ⟨d, hd, htd, hE⟩ := existe_dia (and_hm.mp h1).1 h2
    have : d ≠ N - 1 := fun e => hno v h1 (e ▸ hE)
    exact ⟨d, by omega, htd, hE⟩
  refine ⟨⟨fun t => ⟨fun _ => false, fun _ _ h => by cases h⟩, fun t w _ => ⟨fun h => ?_, fun e v hv => ?_⟩⟩, fun t ht w _ h => ?_, fun w _ v hv => ?_⟩
  · show N - 2 ≤ t.val
    by_cases hlt : t.val < N - 2
    · have : t.val = N - 2 := of_decide_eq_true
        (h (dia (N-2)) (and_hm.mpr ⟨si _ (by omega), dia_limpio _ _ (by omega)⟩))
      omega
    · omega
  · have e' : N - 2 ≤ t.val := e
    obtain ⟨d, hd, htd, hE⟩ := dd hv
    have : d = t.val := by omega
    exact this ▸ hE
  · exact h (dia t.val) (and_hm.mpr ⟨si _ ht, dia_limpio _ _ (Nat.le_refl _)⟩)
  · obtain ⟨d, hd, htd, _⟩ := dd hv
    simp at htd; omega

/-! ## F2-C: dos días, `m_chow_fuerte` -/

def deChow {W : Type} (M : Modelo2A W) : Traduccion W 2 where
  limpio t w := t.val = 1 → ¬ M.P1 w
  actitud t w := if t.val = 0 then M.Ka M.P1 w else M.Kb M.P2 w
  absurda t w := if t.val = 0 then M.Ka (fun _ => False) w else M.Kb (fun _ => False) w

/-- F2-C: nunca alarma. -/
theorem F2C_nunca :
    (deChow SurpriseExam.Bateria.m_chow_fuerte).Da (nunca 2) ∧
    ∀ t, (deChow SurpriseExam.Bateria.m_chow_fuerte).Sana t := by
  have a : ∀ w : Fin 3, SurpriseExam.Bateria.m_chow_fuerte.Ra w (if w = 2 then 2 else 1) := by
    intro w; by_cases h : w = 2 <;> simp [SurpriseExam.Bateria.m_chow_fuerte, h]
  have b : ∀ w : Fin 3, w ≠ 0 → SurpriseExam.Bateria.m_chow_fuerte.Rb w 2 :=
    fun w h => Or.inr ⟨h, by decide⟩
  refine ⟨⟨fun t => ⟨2, fun _ h => by cases h⟩, fun t w h => ⟨fun hK => ?_, False.elim⟩⟩, fun t w h hK => ?_⟩
  · match t with
    | ⟨0, _⟩ =>
      have h1 : (if w = 2 then (2 : Fin 3) else 1) = 0 := hK _ (a w)
      by_cases h2 : w = 2 <;> simp [h2] at h1
    | ⟨1, _⟩ =>
      have h1 : (2 : Fin 3) = 1 := hK 2 (b w (h rfl)); cases h1
  · match t with
    | ⟨0, _⟩ => exact hK _ (a w)
    | ⟨1, _⟩ => exact hK 2 (b w (h rfl))

/-! ## F6-KR: `V_KR_bloqueo` en el marco `GL` `0 → 1` -/
section KR
open SurpriseExam.F6KR

/-- Cláusula revisada: demuestra `E_t` y ningún otro día. -/
def clausula_KR (N : Nat) (S : Formula) (t : Nat) : Formula :=
  (Pr_TS S ((no_antes_f t).imp (E_f t))).and
    (conj_lista (((List.range N).filter (· ≠ t)).map (fun j => (Pr_TS S ((no_antes_f t).imp (E_f j))).neg)))

def deKR (N d : Nat) (act : Nat → Formula) : Traduccion (Fin 2) N where
  limpio t w := ∀ j, j < t.val → ¬ V_KR_bloqueo N d j w
  actitud t w := evalK Rel_GL2 (V_KR_bloqueo N d) (act t.val) w
  absurda t w := evalK Rel_GL2 (V_KR_bloqueo N d) (Pr_TS (.atom (N+10)) ((no_antes_f t.val).imp .bot)) w

theorem kr0 {N d t : Nat} {φ : Formula} (ht : t < N) :
    evalK Rel_GL2 (V_KR_bloqueo N d) (Pr_TS (.atom (N+10)) ((no_antes_f t).imp φ)) 0 ↔
      evalK Rel_GL2 (V_KR_bloqueo N d) φ 1 := by
  constructor
  · intro h
    refine h 1 ⟨rfl, rfl⟩ (Or.inl rfl) (evalK_no_antes.mpr ?_)
    intro j hj hv
    rcases hv with h | ⟨h, _⟩ | ⟨_, h⟩
    · omega
    · cases h
    · omega
  · intro h v hv _ _
    rw [hv.2]; exact h
theorem kr1 {N d : Nat} {φ : Formula} :
    evalK Rel_GL2 (V_KR_bloqueo N d) (Pr_TS (.atom (N+10)) φ) 1 := by
  intro v hv; have := hv.1; cases this

theorem limpio0 {N d : Nat} (hN : 2 ≤ N) (_hd : d < N - 1) (act) : (deKR N d act).limpio ⟨0, by omega⟩ 0 ∧ (deKR N d act).limpio ⟨0, by omega⟩ 1 :=
  ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩

/-- F6-KR, aceptar: no hay regla. Dos mundos con la misma historia responden distinto. -/
theorem F6KR_aceptar_sin_regla (N d : Nat) (hN : 2 ≤ N) (hd : d < N - 1) :
    ¬ ∃ f, (deKR N d (fun t => Pr_TS (.atom (N+10)) ((no_antes_f t).imp (E_f t)))).Da f := by
  intro ⟨f, _, h⟩
  have l := limpio0 hN hd (fun t => Pr_TS (.atom (N+10)) ((no_antes_f t).imp (E_f t)))
  have h1 := (h ⟨0, by omega⟩ 1 l.2).mp kr1
  have h0 : evalK Rel_GL2 (V_KR_bloqueo N d) (Pr_TS (.atom (N+10)) ((no_antes_f 0).imp (E_f 0))) 0 :=
    (h ⟨0, by omega⟩ 0 l.1).mpr h1
  rcases (kr0 (by omega)).mp h0 with h | ⟨h, _⟩ | ⟨_, h⟩
  · omega
  · cases h
  · omega

/-- F6-KR, medir con la cláusula revisada: nunca se cumple. -/
theorem F6KR_medir_nunca (N d : Nat) (hN : 2 ≤ N) (_hd : d < N - 1) :
    (deKR N d (clausula_KR N (.atom (N+10)))).Da (nunca N) := by
  refine ⟨fun t => ⟨1, fun j hj hv => ?_⟩, fun t w hw => ⟨fun h => ?_, False.elim⟩⟩
  · have := t.isLt
    rcases hv with h | ⟨h, _⟩ | ⟨_, h⟩
    · omega
    · cases h
    · omega
  · have ht := t.isLt
    have h' := evalK_and.mp h
    match w with
    | ⟨0, _⟩ =>
      have hle : t.val ≤ d := by
        by_cases hlt : d < t.val
        · exact absurd (Or.inr (Or.inl ⟨rfl, rfl⟩)) (hw d hlt)
        · omega
      rcases (kr0 ht).mp h'.1 with h | ⟨h, _⟩ | ⟨_, h⟩
      · omega
      · cases h
      · omega
    | ⟨1, _⟩ =>
      have h2 := evalK_conj_lista.mp h'.2
      by_cases h0 : t.val = 0
      · exact h2 _ (List.mem_map.mpr ⟨1, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [h0]⟩, rfl⟩) kr1
      · exact h2 _ (List.mem_map.mpr ⟨0, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp; omega⟩, rfl⟩) kr1

/-- La actitud de F6-KR en la víspera 0 es contradictoria en un mundo y no en el otro. -/
theorem F6KR_absurda_mixta (N d : Nat) (hN : 2 ≤ N) (act) :
    (deKR N d act).absurda ⟨0, by omega⟩ 1 ∧ ¬ (deKR N d act).absurda ⟨0, by omega⟩ 0 :=
  ⟨kr1, fun h => (kr0 (φ := .bot) (by omega)).mp h⟩
end KR

/-! ## F6-DZ: `m_S5_R` -/
section DZ
open SurpriseExam.Familia6DZ

def deDZ (N : Nat) : Traduccion (Run N) N where
  limpio t r := t.val ≤ r.val
  actitud t r := Box (m_S5_R N) (fun s => s.val ≤ t.val) r
  absurda _ r := Box (m_S5_R N) (fun _ => False) r

/-- F6-DZ: nunca alarma. -/
theorem F6DZ_nunca (N : Nat) : (deDZ N).Da (nunca N) ∧ ∀ t, (deDZ N).Sana t := by
  refine ⟨⟨fun t => ⟨none_run N, by have := t.isLt; simp [deDZ, none_run]; try omega⟩, fun t r _ => ⟨fun h => ?_, False.elim⟩⟩, fun t r _ h => h r trivial⟩
  have h1 : N ≤ t.val := h (none_run N) trivial
  have := t.isLt; omega

/-- Lo mismo con la condición "no fue antes" dentro de la caja. -/
theorem F6DZ_nunca' (N : Nat) (t : Fin N) (r : Run N) :
    ¬ Box (m_S5_R N) (fun s => t.val ≤ s.val → s.val = t.val) r := by
  intro h
  have h1 : N = t.val := h (none_run N) trivial (by have := t.isLt; simp [none_run]; try omega)
  have := t.isLt; omega
end DZ

/-! ## F7-RAM: `M_SEP3`, tres días -/
section RAM
open SurpriseExam.Familia7RAM

abbrev Vivo := ∀ _ : Unit, Node3 → Prop
def f7 (φ : FormCEPAL) (a : ∀ s : M_SEP3.World, (M_SEP3.beth s).Node → Prop) : Prop :=
  forces M_SEP3 φ a () .r

/-- Víspera `t`: `ψ t` después de anunciar que no fue antes, partiendo de la máscara `a`. -/
def deRAM (a : ∀ s : M_SEP3.World, (M_SEP3.beth s).Node → Prop) : Traduccion Unit 3 where
  limpio t _ := match t with
    | 0 => a () .r
    | 1 => f7 (.diaA (.neg p1) .top) a
    | 2 => f7 (.diaA (.neg p1) (.diaA (.neg p2) .top)) a
  actitud t _ := match t with
    | 0 => f7 (.know p1) a
    | 1 => f7 (.diaA (.neg p1) (.know p2)) a
    | 2 => f7 (.diaA (.neg p1) (.diaA (.neg p2) (.know p3))) a
  absurda t _ := match t with
    | 0 => f7 (.know .bot) a
    | 1 => f7 (.diaA (.neg p1) (.know .bot)) a
    | 2 => f7 (.diaA (.neg p1) (.diaA (.neg p2) (.know .bot))) a

/-- F7-RAM antes del anuncio: alarma solo la última noche. -/
theorem F7RAM_medir_ultima :
    (deRAM (todoVivo M_SEP3)).Da (soloUltima 3) ∧ ∀ t, (deRAM (todoVivo M_SEP3)).Sana t := by
  have ⟨_, h1, h2, _, hex, h3⟩ := F7RAM_modelo_3dias_satisfacible
  have e1 := hex.2.1
  have e2 := hex.2.2.2.1
  have e3 := hex.2.2.2.2
  have k3 : f7 (.diaA (.neg p1) (.diaA (.neg p2) (.know p3))) (todoVivo M_SEP3) := by
    refine ⟨e2.1, e2.2.1, ?_⟩
    apply Classical.byContradiction
    intro hk
    refine h3 .r trivial (show le3 .r .r from trivial) ⟨e3, e2.1, e2.2.1, ?_⟩
    intro _ _ _ hf
    exact hk hf
  refine ⟨⟨fun t => ⟨(), ?_⟩, fun t w _ => ?_⟩, fun t w _ h => ?_⟩
  · match t with
    | 0 => trivial
    | 1 => exact e1
    | 2 => exact e2
  · match t with
    | 0 => exact ⟨fun h => absurd h (h1.2 .r trivial (show le3 .r .r from trivial)), fun h => by simp [soloUltima] at h⟩
    | 1 => exact ⟨fun h => absurd h.2 (h2.2.2 .r h2.2.1 (show le3 .r .r from trivial)), fun h => by simp [soloUltima] at h⟩
    | 2 => exact ⟨fun _ => rfl, fun _ => k3⟩
  · match t with
    | 0 => exact h () trivial trivial .r trivial
    | 1 => exact h.2 () trivial h.1 .r h.1
    | 2 => exact h.2.2 () trivial h.2.1 .r h.2.1

/-- Persistencia de la raíz a cualquier nodo vivo en `M_SEP3`. -/
theorem persiste (φ : FormCEPAL) (a : ∀ s : M_SEP3.World, (M_SEP3.beth s).Node → Prop) (hr : a () .r)
    (y : Node3) (hy : a () y) (h : forces M_SEP3 φ a () .r) : forces M_SEP3 φ a () y := by
  have barra : ∀ B : Node3 → Prop, (∀ b, a () b → le3 b y → B b → B y) →
      isBarOn (Θ := beth3) (a ()) .r B → isBarOn (Θ := beth3) (a ()) y B := by
    intro B hB hb C hC
    have hCr : C .r = true := hC.2.2 .r hr (fun x _ => Or.inr trivial)
    obtain ⟨b, hCb, _, hBb⟩ := hb C ⟨hCr, hC.2⟩
    rcases hC.2.1.2 b y hCb hC.1 with hle | hle
    · exact ⟨y, hC.1, beth3.le_refl y, hB b (hC.2.1.1 b hCb) hle hBb⟩
    · exact ⟨b, hCb, hle, hBb⟩
  have caso : ∀ b, le3 b y → b = .r ∨ b = y := by
    intro b hb; cases b <;> cases y <;> first | exact Or.inl rfl | exact Or.inr rfl | cases hb
  induction φ with
  | atom p => exact barra _ (fun b _ hle hv => beth3.val_mono hle hv) h
  | top => trivial
  | bot => exact h
  | neg _ _ => exact fun b hb _ => h b hb trivial
  | and _ _ i1 i2 => exact ⟨i1 h.1, i2 h.2⟩
  | or _ _ i1 i2 =>
    refine barra _ (fun b _ hle hf => ?_) h
    rcases caso b hle with rfl | rfl
    · exact hf.imp i1 i2
    · exact hf
  | imp _ _ _ _ => exact fun b hb _ => h b hb trivial
  | know _ _ => exact h
  | boxA _ _ _ _ => exact h
  | diaA _ _ _ _ => exact h

/-- El anuncio no elimina ningún nodo de `M_SEP3`: aceptar no cambia el modelo. -/
theorem F7RAM_anuncio_no_elimina : keepAlive M_SEP3 (todoVivo M_SEP3) anuncio_RAM = todoVivo M_SEP3 := by
  funext s x
  apply propext
  refine ⟨fun _ => trivial, fun _ => ⟨trivial, fun h => ?_⟩⟩
  exact h x trivial (beth3.le_refl x)
    (persiste anuncio_RAM _ trivial x trivial F7RAM_modelo_3dias_satisfacible.2.2.2.1)

/-- F7-RAM después del anuncio: la misma regla. -/
theorem F7RAM_aceptar_ultima :
    let T := deRAM (keepAlive M_SEP3 (todoVivo M_SEP3) anuncio_RAM)
    T.Da (soloUltima 3) ∧ ∀ t, T.Sana t := by
  intro T
  have : T = deRAM (todoVivo M_SEP3) := by simp only [T, F7RAM_anuncio_no_elimina]
  rw [this]; exact F7RAM_medir_ultima
end RAM

/-! ## Variantes sin modelo testigo: lo que demuestra la teoría (dato aparte, no es una regla de J1.5) -/

/-- F1-FB: la teoría demuestra la alarma todas las noches, y también que esa actitud es contradictoria. -/
theorem F1FB_teoria (N : Nat) (S : Formula) (t : Nat) :
    Prov (fun φ => φ = diag_FB N S) rSoloR1 [] (Pr ((S.and (no_antes_f t)).imp (E_f t))) ∧
    Prov (fun φ => φ = diag_FB N S) rSoloR1 [] (Pr ((S.and (no_antes_f t)).imp .bot)) := by
  have h := F1FB_H1b_minimo N S
  have k : Prov (fun φ => φ = diag_FB N S) rSoloR1 [S.and (no_antes_f t)] .bot :=
    .impE (h.weaken (fun _ hx => nomatch hx)) (Prov.hyp List.mem_cons_self).andEL
  exact ⟨.r1 rfl (.impI (.botE k)), .r1 rfl (.impI k)⟩

/-- F1-KM-D5: la teoría es inconsistente, así que demuestra cualquier actitud y su negación. -/
theorem F1KMD5_teoria (φ : Formula) :
    Prov (fun φ => φ = diag_D5) rKM_all [] (Pr φ) ∧ Prov (fun φ => φ = diag_D5) rKM_all [] (Pr φ).neg :=
  ⟨.botE F1KM_D5_inconsistente, .botE F1KM_D5_inconsistente⟩
/-- F1-KM-D3 (dos días): con `B1–B4` la teoría demuestra la actitud de las dos vísperas. Prueba adaptada de `F1KM_refuta_D3`. -/
theorem F1KMD3_teoria :
    Prov (fun φ => φ = diag_D3) rSoloR1 []
      (((B1_km.and B2_km).and (B3_km.and B4_km)).imp (Form.box .ks (D3_km.imp M_km))) ∧
    Prov (fun φ => φ = diag_D3) rSoloR1 []
      (((B1_km.and B2_km).and (B3_km.and B4_km)).imp (M_km.neg.imp (Form.box .km (D3_km.imp T_km)))) := by
  let Γ : FormulaKM → Prop := fun φ => φ = diag_D3
  have hDiag : ∀ Δ, Prov Γ rSoloR1 Δ diag_D3 := fun _ => .ax rfl
  -- Paso (2): ⊢ ¬M → (D3 → T)
  have h2 : Prov Γ rSoloR1 [] (M_km.neg.imp (D3_km.imp T_km)) := by
    apply Prov.impI; apply Prov.impI
    apply Prov.orE (Prov.impE (hDiag _).iffEL (.hyp List.mem_cons_self))
    · exact .botE (Prov.impE (.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
                         (Prov.hyp List.mem_cons_self).andEL.andEL)
    · exact (Prov.hyp List.mem_cons_self).andEL.andER
  -- Paso (6): ⊢ pr(¬M → (D3 → T))
  have h6 : Prov Γ rSoloR1 [] (Form.box .pr (M_km.neg.imp (D3_km.imp T_km))) :=
    .r1 rfl h2
  -- Paso (8): ⊢ (B1 ∧ B2) → (D3 → ¬T)
  have h8 : Prov Γ rSoloR1 [] ((B1_km.and B2_km).imp (D3_km.imp T_km.neg)) := by
    apply Prov.impI; apply Prov.impI; apply Prov.impI
    let Δ0 : List FormulaKM := [T_km, D3_km, B1_km.and B2_km]
    have hD3 : Prov Γ rSoloR1 Δ0 D3_km := Prov.hyp (List.mem_cons_of_mem _ List.mem_cons_self)
    have hT  : Prov Γ rSoloR1 Δ0 T_km := Prov.hyp List.mem_cons_self
    have hB1 : Prov Γ rSoloR1 Δ0 B1_km := (Prov.hyp (φ := B1_km.and B2_km) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).andEL
    have hB2 : Prov Γ rSoloR1 Δ0 B2_km := (Prov.hyp (φ := B1_km.and B2_km) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).andER
    apply Prov.orE (Prov.impE (hDiag Δ0).iffEL hD3)
    · let d1 : FormulaKM := (M_km.and T_km.neg).and (Form.box .ks (D3_km.imp M_km)).neg
      have hd1 : Prov Γ rSoloR1 (d1 :: Δ0) d1 := Prov.hyp List.mem_cons_self
      exact .impE hd1.andEL.andER (hT.weaken (fun _ hm => List.mem_cons_of_mem _ hm))
    · let d2 : FormulaKM := (M_km.neg.and T_km).and (Form.box .km (D3_km.imp T_km)).neg
      let Δ2 : List FormulaKM := d2 :: Δ0
      have hd2 : Prov Γ rSoloR1 Δ2 d2 := Prov.hyp List.mem_cons_self
      have hnM : Prov Γ rSoloR1 Δ2 M_km.neg := hd2.andEL.andEL
      have hnKm : Prov Γ rSoloR1 Δ2 (Form.box .km (D3_km.imp T_km)).neg := hd2.andER
      have hKm_nM : Prov Γ rSoloR1 Δ2 (Form.box .km M_km.neg) :=
        .impE (hB1.weaken (fun _ hm => List.mem_cons_of_mem _ hm)) hnM
      have hKm_imp : Prov Γ rSoloR1 Δ2 (Form.box .km (D3_km.imp T_km)) :=
        .impE (hB2.weaken (fun _ hm => List.mem_cons_of_mem _ hm))
              ((h6.weaken (fun _ hm => nomatch hm)).andI hKm_nM)
      exact .impE hnKm hKm_imp
  -- Paso (9–10): ⊢ (B1 ∧ B2) → (D3 → M)
  have hB12_D3M : Prov Γ rSoloR1 [] ((B1_km.and B2_km).imp (D3_km.imp M_km)) := by
    apply Prov.impI; apply Prov.impI
    let Δ0 : List FormulaKM := [D3_km, B1_km.and B2_km]
    have hB12 : Prov Γ rSoloR1 Δ0 (B1_km.and B2_km) := Prov.hyp (List.mem_cons_of_mem _ List.mem_cons_self)
    have hD3  : Prov Γ rSoloR1 Δ0 D3_km := Prov.hyp List.mem_cons_self
    have hnT  : Prov Γ rSoloR1 Δ0 T_km.neg := Prov.impE (Prov.impE (h8.weaken (fun _ hm => nomatch hm)) hB12) hD3
    apply Prov.orE (Prov.impE (hDiag Δ0).iffEL hD3)
    · let d1 : FormulaKM := (M_km.and T_km.neg).and (Form.box .ks (D3_km.imp M_km)).neg
      have hd1 : Prov Γ rSoloR1 (d1 :: Δ0) d1 := Prov.hyp List.mem_cons_self
      exact hd1.andEL.andEL
    · let d2 : FormulaKM := (M_km.neg.and T_km).and (Form.box .km (D3_km.imp T_km)).neg
      have hd2 : Prov Γ rSoloR1 (d2 :: Δ0) d2 := Prov.hyp List.mem_cons_self
      exact .botE (Prov.impE (hnT.weaken (fun _ hm => List.mem_cons_of_mem _ hm)) hd2.andEL.andER)
  have hPr_B12 : Prov Γ rSoloR1 [] (Form.box .pr ((B1_km.and B2_km).imp (D3_km.imp M_km))) :=
    .r1 rfl hB12_D3M
  refine ⟨?_, ?_⟩
  · apply Prov.impI
    let Δ0 : List FormulaKM := [(B1_km.and B2_km).and (B3_km.and B4_km)]
    have hH : Prov Γ rSoloR1 Δ0 ((B1_km.and B2_km).and (B3_km.and B4_km)) := Prov.hyp List.mem_cons_self
    exact .impE hH.andER.andER ((hPr_B12.weaken (fun _ hm => nomatch hm)).andI hH.andER.andEL)
  · apply Prov.impI; apply Prov.impI
    let Δ0 : List FormulaKM := [M_km.neg, (B1_km.and B2_km).and (B3_km.and B4_km)]
    have hH : Prov Γ rSoloR1 Δ0 ((B1_km.and B2_km).and (B3_km.and B4_km)) := Prov.hyp (List.mem_cons_of_mem _ List.mem_cons_self)
    exact .impE hH.andEL.andER ((h6.weaken (fun _ hm => nomatch hm)).andI (.impE hH.andEL.andEL (Prov.hyp List.mem_cons_self)))
end Ronda2.Puente2

#print axioms Ronda2.Puente2.F1HM_medir_ultima
#print axioms Ronda2.Puente2.F1HM_aceptar
#print axioms Ronda2.Puente2.F2C_nunca
#print axioms Ronda2.Puente2.F6KR_aceptar_sin_regla
#print axioms Ronda2.Puente2.F6KR_medir_nunca
#print axioms Ronda2.Puente2.F6KR_absurda_mixta
#print axioms Ronda2.Puente2.F6DZ_nunca
#print axioms Ronda2.Puente2.F6DZ_nunca'
#print axioms Ronda2.Puente2.F7RAM_medir_ultima
#print axioms Ronda2.Puente2.F7RAM_anuncio_no_elimina
#print axioms Ronda2.Puente2.F7RAM_aceptar_ultima
#print axioms Ronda2.Puente2.F1FB_teoria
#print axioms Ronda2.Puente2.F1KMD5_teoria
#print axioms Ronda2.Puente2.F1KMD3_teoria

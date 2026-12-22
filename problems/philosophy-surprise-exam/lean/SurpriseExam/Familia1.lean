/-!
# F4b — Familia 1: Autorreferencia sintáctica, `H1b` mínimo, Kaplan–Montague y Halpern–Moses

Formalización sintáctica pura en Lean 4 (sin Mathlib, sin tácticas de decisión nativa y
sin axiomas extra): fórmulas como tipo inductivo (`Form`) y derivabilidad como predicado
inductivo (`Prov`) con interruptores modulares (`Reglas`: `R1`, `K_Pr`, `4_Pr`, `Löb`,
`T`/`S1`, `S2`, `S3`).

## Textos que formaliza cada variante (ver `textos/citas.md`)

- **`F1-FB` y `H1b` (Fitch / Chow / Breitner):**
  - Chow, T. Y. (1998; v4 2011), *"The Surprise Examination or Unexpected Hanging Paradox"*,
    *Amer. Math. Monthly* 105(1):41–51 (§2, p. 6, `(†)`) `[DIRECTA]`.
  - Breitner, J. (2016), *"Surprise Paradox"*, *Archive of Formal Proofs* (pp. 4–5,
    Lemas 7, 8, 10–13) `[DIRECTA]`.
  - Fitch, F. B. (1964), *"A Gödelized Formulation of the Prediction Paradox"*,
    *Amer. Phil. Quart.* 1(2):161–164 `[INDIRECTA — vía Chow 1998 y Breitner 2016]`.
- **`F1-KM` (Kaplan y Montague — `D3` y El Conocedor `D5`):**
  - Kaplan, D. y Montague, R. (1960), *"A Paradox Regained"*, *Notre Dame J. Formal Logic*
    1(3):79–90 (pp. 83–84 `D3` y `B1–B4`; pp. 87–89 `D5`, `E1–E3`, `S1–S3`) `[DIRECTA]`.
  - O'Connor (1948), Cohen (1950), Shaw (1958) `[INDIRECTA — vía Kaplan & Montague 1960]`.
- **`F1-HM` (Halpern y Moses — puntos fijos `I2'–I5'`):**
  - Halpern, J. Y. y Moses, Y. (1986), *"Taken by Surprise: The Paradox of the Surprise
    Test Revisited"*, *J. Philos. Logic* 15(3):281–304 (pp. 283–295: `I1'–I5'`, `A0–A5`,
    `R0–R1`, teoremas pp. 291–294, semántica §4 p. 295) `[DIRECTA]`.
-/

namespace SurpriseExam.Familia1

/-! ## 1. Sintaxis inductiva y conectivos derivados (Paso 1) -/

/-- Fórmulas modales sintácticas parametrizadas por el tipo de índices modales `ι`. -/
inductive Form (ι : Type) : Type where
  | bot  : Form ι
  | atom : Nat → Form ι
  | imp  : Form ι → Form ι → Form ι
  | box  : ι → Form ι → Form ι
  deriving DecidableEq

/-- Fórmulas con un único operador modal (`Pr`). -/
abbrev Formula := Form Unit

def Form.neg {ι : Type} (φ : Form ι) : Form ι := φ.imp .bot
def Form.top {ι : Type} : Form ι := Form.bot.imp .bot
def Form.and {ι : Type} (φ ψ : Form ι) : Form ι := (φ.imp ψ.neg).neg
def Form.or  {ι : Type} (φ ψ : Form ι) : Form ι := φ.neg.imp ψ
def Form.iff {ι : Type} (φ ψ : Form ι) : Form ι := (φ.imp ψ).and (ψ.imp φ)

/-- Operador sintáctico de demostrabilidad `Pr(φ)`. -/
def Pr (φ : Formula) : Formula := Form.box () φ

/-- Consistencia sintáctica `Con(φ) := ¬Pr(¬φ)`. -/
def Con (φ : Formula) : Formula := (Pr φ.neg).neg

/-- Proposición "el examen ocurre el día `d`". -/
def E_f {ι : Type} (d : Nat) : Form ι := .atom d

/-- Disyunción `⋁_{d < k} E_d`. -/
def disj_hasta {ι : Type} : Nat → Form ι
  | 0     => .bot
  | k + 1 => (disj_hasta k).or (E_f k)

/-- Conjunción de una lista de fórmulas. -/
def conj_lista {ι : Type} : List (Form ι) → Form ι
  | []      => .top
  | φ :: xs => φ.and (conj_lista xs)

/-- "No hubo examen antes del día `k`": `∧_{j < k} ¬E_j`. -/
def no_antes_f {ι : Type} : Nat → Form ι
  | 0     => .top
  | k + 1 => (no_antes_f k).and (E_f k).neg

/-- "No hay examen en ningún otro día `j ∈ {0, …, N − 1} \\ {d}`". -/
def distinto_f {ι : Type} (N d : Nat) : Form ι :=
  conj_lista (((List.range N).filter (· ≠ d)).map (fun j => (E_f j).neg))

/-- Existencia única del examen en `{0, …, N − 1}` (`I1` / `E`). -/
def E_unico_f {ι : Type} (N : Nat) : Form ι :=
  (disj_hasta N).and (conj_lista ((List.range N).map (fun d => (E_f d).imp (distinto_f N d))))

/-! ## 2. Derivabilidad sintáctica modular `Prov` (Paso 1) -/

/-- Interruptores independientes para distinguir exactamente qué reglas usa cada prueba. -/
structure Reglas where
  usarR1  : Bool := false
  usarK   : Bool := false
  usar4   : Bool := false
  usarLob : Bool := false
  usarT   : Bool := false
  usarS2  : Bool := false
  usarS3  : Bool := false
  deriving DecidableEq

def rSoloR1 : Reglas := { usarR1 := true }
def rR1K    : Reglas := { usarR1 := true, usarK := true }
def rHBL    : Reglas := { usarR1 := true, usarK := true, usar4 := true }
def rGL     : Reglas := { usarR1 := true, usarK := true, usar4 := true, usarLob := true }
def rSinR1  : Reglas := { usarK := true, usar4 := true, usarLob := true, usarT := true }
def rHM_I5  : Reglas := { usarR1 := true, usarT := true }
def rKM_all : Reglas := { usarT := true, usarS2 := true, usarS3 := true }

/--
Derivabilidad clásica (deducción natural) con reglas modales separadas.
`R` es índice para permitir que `rS3` (Kaplan–Montague `S3`) invoque únicamente el
cálculo proposicional puro `{}` sobre los axiomas `Γ`.
-/
inductive Prov {ι : Type} (Γ : Form ι → Prop) :
    Reglas → List (Form ι) → Form ι → Prop where
  | hyp  {R Δ φ} : φ ∈ Δ → Prov Γ R Δ φ
  | ax   {R Δ φ} : Γ φ → Prov Γ R Δ φ
  | impI {R Δ φ ψ} : Prov Γ R (φ :: Δ) ψ → Prov Γ R Δ (φ.imp ψ)
  | impE {R Δ φ ψ} : Prov Γ R Δ (φ.imp ψ) → Prov Γ R Δ φ → Prov Γ R Δ ψ
  | botE {R Δ φ} : Prov Γ R Δ .bot → Prov Γ R Δ φ
  | dne  {R Δ φ} : Prov Γ R Δ φ.neg.neg → Prov Γ R Δ φ
  | r1   {R Δ i φ} : R.usarR1 = true → Prov Γ R [] φ → Prov Γ R Δ (.box i φ)
  | kPr  {R Δ i φ ψ} : R.usarK = true →
      Prov Γ R Δ ((Form.box i (φ.imp ψ)).imp ((Form.box i φ).imp (Form.box i ψ)))
  | four {R Δ i φ} : R.usar4 = true →
      Prov Γ R Δ ((Form.box i φ).imp (Form.box i (Form.box i φ)))
  | lob  {R Δ i φ} : R.usarLob = true →
      Prov Γ R Δ ((Form.box i ((Form.box i φ).imp φ)).imp (Form.box i φ))
  | axT  {R Δ i φ} : R.usarT = true →
      Prov Γ R Δ ((Form.box i φ).imp φ)
  | axS2 {R Δ i φ} : R.usarS2 = true →
      Prov Γ R Δ (Form.box i ((Form.box i φ).imp φ))
  | rS3  {R Δ i} {φ ψ : Form ι} : R.usarS3 = true →
      Prov Γ {} [] (φ.imp ψ) → Prov Γ R Δ ((Form.box i φ).imp (Form.box i ψ))

/-! ## 3. Lemas proposicionales reutilizables sobre `Prov` -/

theorem Prov.weaken {ι : Type} {Γ : Form ι → Prop} {R : Reglas} {Δ Δ' : List (Form ι)}
    {φ : Form ι} (h : Prov Γ R Δ φ) (hsub : ∀ ψ, ψ ∈ Δ → ψ ∈ Δ') : Prov Γ R Δ' φ := by
  induction h generalizing Δ' with
  | hyp hm => exact .hyp (hsub _ hm)
  | ax ha => exact .ax ha
  | impI _ ih =>
    apply Prov.impI
    apply ih
    intro ψ hm
    cases hm with
    | head => exact List.mem_cons_self
    | tail _ ht => exact List.mem_cons_of_mem _ (hsub _ ht)
  | impE _ _ ih1 ih2 => exact .impE (ih1 hsub) (ih2 hsub)
  | botE _ ih => exact .botE (ih hsub)
  | dne _ ih => exact .dne (ih hsub)
  | r1 hR hφ _ => exact .r1 hR hφ
  | kPr hR => exact .kPr hR
  | four hR => exact .four hR
  | lob hR => exact .lob hR
  | axT hR => exact .axT hR
  | axS2 hR => exact .axS2 hR
  | rS3 hR hp => exact .rS3 hR hp

theorem Prov.topI {ι : Type} {Γ : Form ι → Prop} {R : Reglas} {Δ : List (Form ι)} :
    Prov Γ R Δ .top :=
  .impI (.hyp List.mem_cons_self)

theorem Prov.negI {ι : Type} {Γ : Form ι → Prop} {R : Reglas} {Δ : List (Form ι)} {φ : Form ι}
    (h : Prov Γ R (φ :: Δ) .bot) : Prov Γ R Δ φ.neg :=
  .impI h

theorem Prov.negE {ι : Type} {Γ : Form ι → Prop} {R : Reglas} {Δ : List (Form ι)} {φ : Form ι}
    (hn : Prov Γ R Δ φ.neg) (hp : Prov Γ R Δ φ) : Prov Γ R Δ .bot :=
  .impE hn hp

theorem Prov.andI {ι : Type} {Γ : Form ι → Prop} {R : Reglas} {Δ : List (Form ι)} {φ ψ : Form ι}
    (h1 : Prov Γ R Δ φ) (h2 : Prov Γ R Δ ψ) : Prov Γ R Δ (φ.and ψ) :=
  .impI (Prov.impE (Prov.impE (.hyp List.mem_cons_self)
                      (h1.weaken (fun _ hm => List.mem_cons_of_mem _ hm)))
               (h2.weaken (fun _ hm => List.mem_cons_of_mem _ hm)))

theorem Prov.andEL {ι : Type} {Γ : Form ι → Prop} {R : Reglas} {Δ : List (Form ι)} {φ ψ : Form ι}
    (h : Prov Γ R Δ (φ.and ψ)) : Prov Γ R Δ φ := by
  apply Prov.dne
  apply Prov.impI
  apply Prov.impE (h.weaken (fun _ hm => List.mem_cons_of_mem _ hm))
  apply Prov.impI
  exact .botE (Prov.impE (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
                     (.hyp List.mem_cons_self))

theorem Prov.andER {ι : Type} {Γ : Form ι → Prop} {R : Reglas} {Δ : List (Form ι)} {φ ψ : Form ι}
    (h : Prov Γ R Δ (φ.and ψ)) : Prov Γ R Δ ψ := by
  apply Prov.dne
  apply Prov.impI
  apply Prov.impE (h.weaken (fun _ hm => List.mem_cons_of_mem _ hm))
  apply Prov.impI
  exact .hyp (List.mem_cons_of_mem _ List.mem_cons_self)

theorem Prov.orIL {ι : Type} {Γ : Form ι → Prop} {R : Reglas} {Δ : List (Form ι)} {φ ψ : Form ι}
    (h : Prov Γ R Δ φ) : Prov Γ R Δ (φ.or ψ) :=
  .impI (.botE (Prov.impE (.hyp List.mem_cons_self)
                      (h.weaken (fun _ hm => List.mem_cons_of_mem _ hm))))

theorem Prov.orIR {ι : Type} {Γ : Form ι → Prop} {R : Reglas} {Δ : List (Form ι)} {φ ψ : Form ι}
    (h : Prov Γ R Δ ψ) : Prov Γ R Δ (φ.or ψ) :=
  .impI (h.weaken (fun _ hm => List.mem_cons_of_mem _ hm))

theorem Prov.orE {ι : Type} {Γ : Form ι → Prop} {R : Reglas} {Δ : List (Form ι)}
    {φ ψ χ : Form ι}
    (hor : Prov Γ R Δ (φ.or ψ))
    (h1 : Prov Γ R (φ :: Δ) χ)
    (h2 : Prov Γ R (ψ :: Δ) χ) : Prov Γ R Δ χ := by
  apply Prov.dne
  apply Prov.impI
  have hnφ : Prov Γ R (χ.neg :: Δ) φ.neg := by
    apply Prov.impI
    have hχ : Prov Γ R (φ :: χ.neg :: Δ) χ :=
      h1.weaken (fun _ hm => by
        cases hm with
        | head => exact List.mem_cons_self
        | tail _ ht => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
    exact .impE (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)) hχ
  have hψ : Prov Γ R (χ.neg :: Δ) ψ :=
    .impE (hor.weaken (fun _ hm => List.mem_cons_of_mem _ hm)) hnφ
  have hχ2 : Prov Γ R (χ.neg :: Δ) χ :=
    .impE (.impI (h2.weaken (fun _ hm => by
      cases hm with
      | head => exact List.mem_cons_self
      | tail _ ht => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))) hψ
  exact .impE (.hyp List.mem_cons_self) hχ2

theorem Prov.iffEL {ι : Type} {Γ : Form ι → Prop} {R : Reglas} {Δ : List (Form ι)} {φ ψ : Form ι}
    (h : Prov Γ R Δ (φ.iff ψ)) : Prov Γ R Δ (φ.imp ψ) :=
  h.andEL

theorem Prov.iffER {ι : Type} {Γ : Form ι → Prop} {R : Reglas} {Δ : List (Form ι)} {φ ψ : Form ι}
    (h : Prov Γ R Δ (φ.iff ψ)) : Prov Γ R Δ (ψ.imp φ) :=
  h.andER

theorem Prov.iffI {ι : Type} {Γ : Form ι → Prop} {R : Reglas} {Δ : List (Form ι)} {φ ψ : Form ι}
    (h1 : Prov Γ R Δ (φ.imp ψ)) (h2 : Prov Γ R Δ (ψ.imp φ)) : Prov Γ R Δ (φ.iff ψ) :=
  h1.andI h2

theorem Prov.conj_lista_mem {ι : Type} {Γ : Form ι → Prop} {R : Reglas} {Δ : List (Form ι)}
    {xs : List (Form ι)} {φ : Form ι}
    (hmem : φ ∈ xs) (hc : Prov Γ R Δ (conj_lista xs)) : Prov Γ R Δ φ := by
  induction xs with
  | nil => cases hmem
  | cons a rest ih =>
    cases hmem with
    | head => exact hc.andEL
    | tail _ ht => exact ih ht hc.andER

theorem Prov.no_antes_mem {ι : Type} {Γ : Form ι → Prop} {R : Reglas} {Δ : List (Form ι)}
    {k j : Nat} (hjk : j < k) (hna : Prov Γ R Δ (no_antes_f k)) :
    Prov Γ R Δ (E_f j).neg := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases heq : j = k
    · subst heq; exact hna.andER
    · exact ih (by omega) hna.andEL

theorem Prov.E_unico_distinto {ι : Type} {Γ : Form ι → Prop} {R : Reglas} {Δ : List (Form ι)}
    {N d j : Nat} (hd : d < N) (hj : j < N) (hneq : j ≠ d)
    (hE : Prov Γ R Δ (E_unico_f N)) (hEd : Prov Γ R Δ (E_f d)) :
    Prov Γ R Δ (E_f j).neg := by
  have hmap : (((E_f d : Form ι).imp (distinto_f N d)) : Form ι) ∈
      (List.range N).map (fun x => ((E_f x : Form ι).imp (distinto_f N x))) :=
    List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩
  have hdist : Prov Γ R Δ (distinto_f N d) :=
    .impE (Prov.conj_lista_mem hmap hE.andER) hEd
  have hmemj : ((E_f j : Form ι).neg) ∈ ((List.range N).filter (· ≠ d)).map (fun x => (E_f x : Form ι).neg) :=
    List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hj, decide_eq_true hneq⟩, rfl⟩
  exact Prov.conj_lista_mem hmemj hdist

theorem Prov.E_unico_no_antes {ι : Type} {Γ : Form ι → Prop} {R : Reglas} {Δ : List (Form ι)}
    {N d : Nat} (hd : d < N)
    (hE : Prov Γ R Δ (E_unico_f N)) (hEd : Prov Γ R Δ (E_f d)) :
    Prov Γ R Δ (no_antes_f d) := by
  have haux : ∀ k : Nat, k ≤ d → Prov Γ R Δ (no_antes_f k) := by
    intro k
    induction k with
    | zero => intro _; exact .topI
    | succ k ih =>
      intro hk
      exact (ih (by omega)).andI (Prov.E_unico_distinto hd (by omega) (by omega) hE hEd)
  exact haux d (Nat.le_refl d)

/-! ## 4. Semántica de Kripke, corrección de `GL` y marco finito transitivo e irreflexivo -/

/-- Evaluación de Kripke multi-modal sobre un marco `(W, Rel)` y valuación `V`. -/
def evalK {ι W : Type} (Rel : ι → W → W → Prop) (V : Nat → W → Prop) :
    Form ι → W → Prop
  | .bot,     _ => False
  | .atom n,  w => V n w
  | .imp φ ψ, w => evalK Rel V φ w → evalK Rel V ψ w
  | .box i φ, w => ∀ v : W, Rel i w v → evalK Rel V φ v

theorem evalK_neg {ι W : Type} {Rel : ι → W → W → Prop} {V : Nat → W → Prop}
    {φ : Form ι} {w : W} : evalK Rel V φ.neg w ↔ ¬ evalK Rel V φ w := Iff.rfl

theorem evalK_top {ι W : Type} {Rel : ι → W → W → Prop} {V : Nat → W → Prop}
    {w : W} : evalK Rel V .top w := id

theorem evalK_and {ι W : Type} {Rel : ι → W → W → Prop} {V : Nat → W → Prop}
    {φ ψ : Form ι} {w : W} :
    evalK Rel V (φ.and ψ) w ↔ evalK Rel V φ w ∧ evalK Rel V ψ w := by
  constructor
  · intro h
    constructor
    · apply Classical.byContradiction; intro hn; exact h (fun hp => False.elim (hn hp))
    · apply Classical.byContradiction; intro hn; exact h (fun _ hp => hn hp)
  · intro ⟨h1, h2⟩ h; exact h h1 h2

theorem evalK_or {ι W : Type} {Rel : ι → W → W → Prop} {V : Nat → W → Prop}
    {φ ψ : Form ι} {w : W} :
    evalK Rel V (φ.or ψ) w ↔ evalK Rel V φ w ∨ evalK Rel V ψ w := by
  constructor
  · intro h
    by_cases hp : evalK Rel V φ w
    · left; exact hp
    · right; exact h hp
  · intro hor hn
    rcases hor with h1 | h2
    · exact False.elim (hn h1)
    · exact h2

theorem evalK_iff {ι W : Type} {Rel : ι → W → W → Prop} {V : Nat → W → Prop}
    {φ ψ : Form ι} {w : W} :
    evalK Rel V (φ.iff ψ) w ↔ (evalK Rel V φ w ↔ evalK Rel V ψ w) := by
  rw [Form.iff, evalK_and]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

theorem evalK_conj_lista {ι W : Type} {Rel : ι → W → W → Prop} {V : Nat → W → Prop}
    {xs : List (Form ι)} {w : W} :
    evalK Rel V (conj_lista xs) w ↔ ∀ φ ∈ xs, evalK Rel V φ w := by
  induction xs with
  | nil => simp [conj_lista, evalK_top]
  | cons a rest ih =>
    simp only [conj_lista, evalK_and, ih, List.mem_cons]
    constructor
    · intro ⟨h1, h2⟩ φ hm
      rcases hm with rfl | ht
      · exact h1
      · exact h2 φ ht
    · intro h
      exact ⟨h a (Or.inl rfl), fun φ ht => h φ (Or.inr ht)⟩

theorem evalK_no_antes {ι W : Type} {Rel : ι → W → W → Prop} {V : Nat → W → Prop}
    {k : Nat} {w : W} :
    evalK Rel V (no_antes_f k) w ↔ ∀ j : Nat, j < k → ¬ V j w := by
  induction k with
  | zero =>
    simp only [no_antes_f, evalK_top]
    exact ⟨fun _ _ h => False.elim (Nat.not_lt_zero _ h), fun _ => trivial⟩
  | succ k ih =>
    simp only [no_antes_f, evalK_and, ih, evalK_neg, evalK, E_f]
    constructor
    · intro ⟨h1, h2⟩ j hj
      by_cases heq : j = k
      · subst heq; exact h2
      · exact h1 j (by omega)
    · intro h
      exact ⟨fun j hj => h j (by omega), h k (Nat.lt_succ_self k)⟩

theorem evalK_disj_hasta {ι W : Type} {Rel : ι → W → W → Prop} {V : Nat → W → Prop}
    {k : Nat} {w : W} :
    evalK Rel V (disj_hasta k) w ↔ ∃ d : Nat, d < k ∧ V d w := by
  induction k with
  | zero =>
    simp only [disj_hasta, evalK]
    exact ⟨False.elim, fun ⟨_, h, _⟩ => Nat.not_lt_zero _ h⟩
  | succ k ih =>
    simp only [disj_hasta, evalK_or, ih, evalK, E_f]
    constructor
    · intro h
      rcases h with ⟨d, hd, hv⟩ | hk
      · exact ⟨d, by omega, hv⟩
      · exact ⟨k, Nat.lt_succ_self k, hk⟩
    · intro ⟨d, hd, hv⟩
      by_cases heq : d = k
      · right; exact heq ▸ hv
      · left; exact ⟨d, by omega, hv⟩

theorem evalK_E_unico {ι W : Type} {Rel : ι → W → W → Prop} {V : Nat → W → Prop}
    {N : Nat} {w : W} :
    evalK Rel V (E_unico_f N) w ↔
      (∃ d : Nat, d < N ∧ V d w) ∧ ∀ d j : Nat, d < N → j < N → V d w → V j w → j = d := by
  simp only [E_unico_f, evalK_and, evalK_disj_hasta, evalK_conj_lista]
  constructor
  · intro ⟨hex, hall⟩
    refine ⟨hex, ?_⟩
    intro d j hd hj hVd hVj
    by_cases heq : j = d
    · exact heq
    · have h1 := hall ((E_f d).imp (distinto_f N d))
        (List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩) hVd
      rw [distinto_f, evalK_conj_lista] at h1
      have h2 := h1 (E_f j).neg
        (List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hj, decide_eq_true heq⟩, rfl⟩)
      exact False.elim (h2 hVj)
  · intro ⟨hex, huniq⟩
    refine ⟨hex, ?_⟩
    intro φ hm
    rcases List.mem_map.mp hm with ⟨d, hd_mem, rfl⟩
    have hd : d < N := List.mem_range.mp hd_mem
    intro hVd
    rw [distinto_f, evalK_conj_lista]
    intro ψ hψ
    rcases List.mem_map.mp hψ with ⟨j, hj_mem, rfl⟩
    rcases List.mem_filter.mp hj_mem with ⟨hj_r, hne_b⟩
    have hj : j < N := List.mem_range.mp hj_r
    have hne : j ≠ d := by
      intro heq; subst heq; simp at hne_b
    intro hVj
    exact hne (huniq d j hd hj hVd hVj)

/-- Corrección del cálculo proposicional puro `{}` sobre cualquier marco de Kripke. -/
theorem sound_base {ι W : Type} {Rel : ι → W → W → Prop} {V : Nat → W → Prop}
    {Γ : Form ι → Prop} {R : Reglas} {Δ : List (Form ι)} {φ : Form ι}
    (hR : R = {})
    (hΓ : ∀ ψ, Γ ψ → ∀ w : W, evalK Rel V ψ w)
    (hp : Prov Γ R Δ φ) :
    ∀ w : W, (∀ ψ ∈ Δ, evalK Rel V ψ w) → evalK Rel V φ w := by
  induction hp with
  | hyp hm => intro w hΔ; exact hΔ _ hm
  | ax ha => intro w _; exact hΓ _ ha w
  | impI _ ih =>
    intro w hΔ hφ
    apply ih hR w
    intro ψ hm
    cases hm with
    | head => exact hφ
    | tail _ ht => exact hΔ _ ht
  | impE _ _ ih1 ih2 => intro w hΔ; exact ih1 hR w hΔ (ih2 hR w hΔ)
  | botE _ ih => intro w hΔ; exact False.elim (ih hR w hΔ)
  | dne _ ih =>
    intro w hΔ
    apply Classical.byContradiction
    intro hn
    exact ih hR w hΔ hn
  | r1 h1 _ _ => subst hR; cases h1
  | kPr h1 => subst hR; cases h1
  | four h1 => subst hR; cases h1
  | lob h1 => subst hR; cases h1
  | axT h1 => subst hR; cases h1
  | axS2 h1 => subst hR; cases h1
  | rS3 h1 _ _ => subst hR; cases h1

/--
Corrección de `GL` (incluye `R1`, `K_Pr`, `4_Pr`, `Löb` y `rS3`) respecto a cualquier
marco de Kripke transitivo y conversamente bien fundado (todo marco finito transitivo
e irreflexivo lo es).
-/
theorem sound_GL {ι W : Type} {Rel : ι → W → W → Prop} {V : Nat → W → Prop}
    {Γ : Form ι → Prop} {R : Reglas} {Δ : List (Form ι)} {φ : Form ι}
    (htrans : ∀ (i : ι) (w u v : W), Rel i w u → Rel i u v → Rel i w v)
    (hwf : ∀ i : ι, WellFounded (fun v w : W => Rel i w v))
    (hΓ : ∀ ψ, Γ ψ → ∀ w : W, evalK Rel V ψ w)
    (hnoT : R.usarT = false) (hnoS2 : R.usarS2 = false)
    (hp : Prov Γ R Δ φ) :
    ∀ w : W, (∀ ψ ∈ Δ, evalK Rel V ψ w) → evalK Rel V φ w := by
  induction hp with
  | hyp hm => intro w hΔ; exact hΔ _ hm
  | ax ha => intro w _; exact hΓ _ ha w
  | impI _ ih =>
    intro w hΔ hφ
    apply ih hnoT hnoS2 w
    intro ψ hm
    cases hm with
    | head => exact hφ
    | tail _ ht => exact hΔ _ ht
  | impE _ _ ih1 ih2 => intro w hΔ; exact ih1 hnoT hnoS2 w hΔ (ih2 hnoT hnoS2 w hΔ)
  | botE _ ih => intro w hΔ; exact False.elim (ih hnoT hnoS2 w hΔ)
  | dne _ ih =>
    intro w hΔ
    apply Classical.byContradiction
    intro hn
    exact ih hnoT hnoS2 w hΔ hn
  | r1 _ _ ih =>
    intro w _ v _
    exact ih hnoT hnoS2 v (fun _ hm => nomatch hm)
  | kPr _ =>
    intro w _ himp hbox v hRv
    exact himp v hRv (hbox v hRv)
  | four _ =>
    intro w _ hbox u hwu v huv
    exact hbox v (htrans _ w u v hwu huv)
  | @lob _ _ i ψ _ =>
    intro w _ hbox
    refine (hwf i).induction (C := fun x => evalK Rel V (Form.box i ((Form.box i ψ).imp ψ)) x → evalK Rel V (Form.box i ψ) x) w (fun x ihx hx => ?_) hbox
    intro v hxv
    exact hx v hxv (ihx v hxv (fun u hvu => hx u (htrans i x v u hxv hvu)))
  | axT h1 => rw [hnoT] at h1; cases h1
  | axS2 h1 => rw [hnoS2] at h1; cases h1
  | rS3 _ hp0 _ =>
    intro w _ hbox v hRv
    exact sound_base rfl hΓ hp0 v (fun _ hm => nomatch hm) (hbox v hRv)

/-- Marco finito `GL` canónico de 2 mundos (`0 → 1`): transitivo e irreflexivo. -/
def Rel_GL2 : Unit → Fin 2 → Fin 2 → Prop := fun _ w v => w = 0 ∧ v = 1

theorem Rel_GL2_trans : ∀ (i : Unit) (w u v : Fin 2),
    Rel_GL2 i w u → Rel_GL2 i u v → Rel_GL2 i w v := by
  intro _ _ _ _ ⟨_, hu1⟩ ⟨hu0, _⟩
  rw [hu1] at hu0
  cases hu0

theorem Rel_GL2_irref : ∀ w : Fin 2, ¬ Rel_GL2 () w w := by
  intro _ ⟨h0, h1⟩
  rw [h0] at h1
  cases h1

theorem Rel_GL2_wf : ∀ i : Unit, WellFounded (fun v w : Fin 2 => Rel_GL2 i w v) := by
  intro _
  refine ⟨fun w => ?_⟩
  match w with
  | ⟨1, _⟩ =>
    exact Acc.intro 1 (fun _ ⟨h0, _⟩ => nomatch h0)
  | ⟨0, _⟩ =>
    exact Acc.intro 0 (fun v ⟨_, hv1⟩ => by
      subst hv1
      exact Acc.intro 1 (fun _ ⟨h0, _⟩ => nomatch h0))

/-! ## 5. Paso 1 (no vacuidad diagonal) y Paso 2 (`H1b` y `F1-FB` con reglas mínimas) -/

/-- Lado derecho de Fitch (1964) / Chow (1998, p. 6) / Breitner (2016, pp. 4–5) para `N` días. -/
def rhs_FB (N : Nat) (S : Formula) : Formula :=
  (E_unico_f N).and
    (conj_lista ((List.range N).map (fun d =>
      (E_f d).imp (Pr ((S.and (no_antes_f d)).imp (E_f d))).neg)))

/-- Lema diagonal de `F1-FB` / `H1b` declarado como hipótesis explícita. -/
def diag_FB (N : Nat) (S : Formula) : Formula := S.iff (rhs_FB N S)

/--
No vacuidad sintáctica (Paso 1): `S = ⊥` satisface derivablemente `diag_FB N ⊥`
en `rSoloR1`, sin axiomas extra.
-/
theorem F1_diagonal_instancia_sintactica (N : Nat) :
    Prov (fun _ => False) rSoloR1 [] (diag_FB N .bot) := by
  refine Prov.iffI (.impI (.botE (.hyp List.mem_cons_self))) ?_
  apply Prov.impI
  have hE : Prov (fun _ => False) rSoloR1 [rhs_FB N .bot] (E_unico_f N) :=
    (Prov.hyp List.mem_cons_self).andEL
  have hRhs : Prov (fun _ => False) rSoloR1 [rhs_FB N .bot] (conj_lista ((List.range N).map (fun d => (E_f d).imp (Pr ((Form.bot.and (no_antes_f d)).imp (E_f d))).neg))) := (Prov.hyp List.mem_cons_self).andER
  have hContra : ∀ d : Nat, d < N →
      Prov (fun _ => False) rSoloR1 [rhs_FB N .bot] (E_f d).neg := by
    intro d hd
    have hmem : ((E_f d).imp (Pr ((Form.bot.and (no_antes_f d)).imp (E_f d))).neg) ∈
        (List.range N).map (fun j =>
          (E_f j).imp (Pr ((Form.bot.and (no_antes_f j)).imp (E_f j))).neg) :=
      List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩
    have himp := Prov.conj_lista_mem hmem hRhs
    have hbot : Prov (fun _ : Formula => False) rSoloR1 []
        (((Form.bot : Formula).and (no_antes_f d)).imp (E_f d)) :=
      Prov.impI (Prov.botE (Prov.andEL (Prov.hyp List.mem_cons_self)))
    have hpr : Prov (fun _ => False) rSoloR1 [rhs_FB N .bot]
        (Pr ((Form.bot.and (no_antes_f d)).imp (E_f d))) :=
      .r1 rfl hbot
    exact .impI (Prov.impE (Prov.impE (himp.weaken (fun _ hm => List.mem_cons_of_mem _ hm))
                              (.hyp List.mem_cons_self))
                       (hpr.weaken (fun _ hm => List.mem_cons_of_mem _ hm)))
  have hkill : ∀ k : Nat, k ≤ N →
      Prov (fun _ => False) rSoloR1 [rhs_FB N .bot] (disj_hasta k).neg := by
    intro k
    induction k with
    | zero => intro _; exact .impI (.hyp List.mem_cons_self)
    | succ k ih =>
      intro hk
      apply Prov.impI
      apply Prov.orE (.hyp List.mem_cons_self)
      · exact Prov.impE ((ih (by omega)).weaken (fun _ hm => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
                    (.hyp List.mem_cons_self)
      · exact Prov.impE ((hContra k (by omega)).weaken (fun _ hm => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
                    (.hyp List.mem_cons_self)
  exact .impE (hkill N (Nat.le_refl N)) hE.andEL

/--
No vacuidad semántica (Paso 1): en el marco finito transitivo e irreflexivo `Rel_GL2`
(`Fin 2`, `0 → 1`), un átomo distinto de `⊥` (`S = atom (N + 10)`) satisface `diag_FB N S`
en ambos mundos y `E_unico_f N` en el mundo `0`.
-/
theorem F1_diagonal_modelo_GL_finito (N : Nat) (hN : 0 < N) :
    let S : Formula := .atom (N + 10)
    let V : Nat → Fin 2 → Prop := fun k w => k = 0 ∧ w = 0
    (∀ (w u v : Fin 2), Rel_GL2 () w u → Rel_GL2 () u v → Rel_GL2 () w v) ∧
    (∀ w : Fin 2, ¬ Rel_GL2 () w w) ∧
    evalK Rel_GL2 V (E_unico_f N) 0 ∧
    (∀ w : Fin 2, evalK Rel_GL2 V (diag_FB N S) w) := by
  intro S V
  refine ⟨Rel_GL2_trans (), Rel_GL2_irref, ?_, ?_⟩
  · rw [evalK_E_unico]
    refine ⟨⟨0, hN, rfl, rfl⟩, ?_⟩
    intro d j _ _ ⟨hd0, _⟩ ⟨hj0, _⟩
    omega
  · intro w
    rw [diag_FB, evalK_iff]
    match w with
    | ⟨0, _⟩ =>
      constructor
      · intro hS; exact False.elim (by have := hS.1; omega)
      · intro hrhs
        rw [rhs_FB, evalK_and, evalK_conj_lista] at hrhs
        have h0 := hrhs.2
          ((E_f 0).imp (Pr ((S.and (no_antes_f 0)).imp (E_f 0))).neg)
          (List.mem_map.mpr ⟨0, List.mem_range.mpr hN, rfl⟩)
          ⟨rfl, rfl⟩
        apply False.elim
        apply h0
        intro v ⟨_, hv1⟩ hS1
        subst hv1
        have : (1 : Fin 2) = 0 := (evalK_and.mp hS1).1.2
        cases this
    | ⟨1, _⟩ =>
      constructor
      · intro hS; exact False.elim (by have := hS.1; omega)
      · intro hrhs
        rw [rhs_FB, evalK_and, evalK_E_unico] at hrhs
        rcases hrhs.1.1 with ⟨_, _, _, h10⟩
        cases h10

/-- Auxiliar: de `disj_hasta N`, `no_antes_f d`, y `¬E_j` para `d < j < N`, se sigue `E_d`. -/
private theorem derivar_Ed_desde_disj {Γ : Formula → Prop} {R : Reglas} {Δ : List Formula}
    {N d : Nat} (hd : d < N)
    (hdisj : Prov Γ R Δ (disj_hasta N))
    (hna : Prov Γ R Δ (no_antes_f d))
    (hsup : ∀ j : Nat, d < j → j < N → Prov Γ R Δ (E_f j).neg) :
    Prov Γ R Δ (E_f d) := by
  have haux : ∀ m : Nat, m ≤ N →
      Prov Γ R Δ ((disj_hasta m).imp (E_f d)) := by
    intro m
    induction m with
    | zero => intro _; exact .impI (.botE (.hyp List.mem_cons_self))
    | succ m ih =>
      intro hm
      apply Prov.impI
      apply Prov.orE (.hyp List.mem_cons_self)
      · exact Prov.impE ((ih (by omega)).weaken (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
                    (.hyp List.mem_cons_self)
      · by_cases hlt : m < d
        · exact Prov.botE (Prov.impE ((Prov.no_antes_mem hlt hna).weaken (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
                             (.hyp List.mem_cons_self))
        · by_cases heq : m = d
          · subst heq; exact .hyp List.mem_cons_self
          · exact Prov.botE (Prov.impE ((hsup m (by omega) (by omega)).weaken (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
                               (.hyp List.mem_cons_self))
  exact .impE (haux N (Nat.le_refl N)) hdisj

/--
**Resultado principal `H1b` / `F1-FB` para todo `N ≥ 1` (Paso 2):**
confirma la conjetura propuesta por la sesión coordinadora (Claude) y aprobada por Luis
(corrección de atribución `2026-12-21`) — bastan lógica proposicional clásica, el lema diagonal
`diag_FB N S` y la regla **`R1`**, **sin** `K_Pr`, **sin** `4_Pr`, **sin** `Löb` y **sin**
`K_Anuncio`. Novedad: Breitner (2016) ya usa solo `R1` con 2 días; aquí se agrega todo
`N ≥ 1` y los contramodelos de minimalidad. (Refinamiento fechado de `H1b` en §15 del diario.)
-/
theorem F1FB_H1b_minimo (N : Nat) (S : Formula) :
    Prov (fun φ => φ = diag_FB N S) rSoloR1 [] S.neg := by
  let Γ : Formula → Prop := fun φ => φ = diag_FB N S
  have hDiag : ∀ Δ, Prov Γ rSoloR1 Δ (diag_FB N S) := fun _ => .ax rfl
  have hElim : ∀ k : Nat, ∀ d : Nat, d < N → N - k ≤ d →
      Prov Γ rSoloR1 [] (S.imp (E_f d).neg) := by
    intro k
    induction k with
    | zero => intro d hd hge; omega
    | succ k ih =>
      intro d hd hge
      have hStep : Prov Γ rSoloR1 [] ((S.and (no_antes_f d)).imp (E_f d)) := by
        apply Prov.impI
        have hS : Prov Γ rSoloR1 [S.and (no_antes_f d)] S :=
          (Prov.hyp List.mem_cons_self).andEL
        have hna : Prov Γ rSoloR1 [S.and (no_antes_f d)] (no_antes_f d) :=
          (Prov.hyp List.mem_cons_self).andER
        have hE : Prov Γ rSoloR1 [S.and (no_antes_f d)] (E_unico_f N) :=
          (Prov.impE (hDiag _).iffEL hS).andEL
        apply derivar_Ed_desde_disj hd hE.andEL hna
        intro j hdj hjN
        exact .impE ((ih j hjN (by omega)).weaken (fun _ hm => nomatch hm)) hS
      have hPrStep : Prov Γ rSoloR1 [S] (Pr ((S.and (no_antes_f d)).imp (E_f d))) :=
        .r1 rfl hStep
      apply Prov.impI
      have hRhs := (Prov.impE (hDiag [S]).iffEL (.hyp List.mem_cons_self)).andER
      have hmem : ((E_f d).imp (Pr ((S.and (no_antes_f d)).imp (E_f d))).neg) ∈
          (List.range N).map (fun j =>
            (E_f j).imp (Pr ((S.and (no_antes_f j)).imp (E_f j))).neg) :=
        List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩
      have hEd_negPr := Prov.conj_lista_mem hmem hRhs
      exact .impI (Prov.impE (Prov.impE (hEd_negPr.weaken (fun _ hm => List.mem_cons_of_mem _ hm))
                                (.hyp List.mem_cons_self))
                         (hPrStep.weaken (fun _ hm => List.mem_cons_of_mem _ hm)))
  apply Prov.impI
  have hE : Prov Γ rSoloR1 [S] (E_unico_f N) :=
    (Prov.impE (hDiag _).iffEL (.hyp List.mem_cons_self)).andEL
  have hkill : ∀ m : Nat, m ≤ N → Prov Γ rSoloR1 [S] (disj_hasta m).neg := by
    intro m
    induction m with
    | zero => intro _; exact .impI (.hyp List.mem_cons_self)
    | succ m ih =>
      intro hm
      apply Prov.impI
      apply Prov.orE (.hyp List.mem_cons_self)
      · exact Prov.impE ((ih (by omega)).weaken (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
                    (.hyp List.mem_cons_self)
      · have hnEm : Prov Γ rSoloR1 [S] (E_f m).neg :=
          .impE ((hElim N m (by omega) (by omega)).weaken (fun _ hx => nomatch hx))
                (.hyp List.mem_cons_self)
        exact Prov.impE (hnEm.weaken (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
                    (.hyp List.mem_cons_self)
  exact .impE (hkill N (Nat.le_refl N)) hE.andEL

/-- Contramodelo 1 (Paso 2): sin el lema diagonal, ni siquiera `GL` completo deriva `¬S`. -/
theorem F1FB_contramodelo_sin_diagonal (N : Nat) (_hN : 0 < N) :
    ¬ Prov (fun _ : Formula => False) rGL [] ((Form.atom (N + 10) : Formula)).neg := by
  intro hp
  have hV : evalK Rel_GL2 (fun k w => k = N + 10 ∧ w = 0) (Form.atom (N + 10)).neg 0 :=
    sound_GL Rel_GL2_trans Rel_GL2_wf (fun _ hf => False.elim hf) rfl rfl hp 0 (fun _ hm => nomatch hm)
  exact hV ⟨rfl, rfl⟩

/-- Evaluación booleana sin `R1` (toda fórmula `Pr φ` evalúa a `False`). -/
def eval_sin_R1 (V : Nat → Prop) : Formula → Prop
  | .bot      => False
  | .atom n   => V n
  | .imp φ ψ  => eval_sin_R1 V φ → eval_sin_R1 V ψ
  | .box _ _  => False

private theorem sound_sin_R1 {Γ : Formula → Prop} {V : Nat → Prop} {R : Reglas}
    {Δ : List Formula} {φ : Formula}
    (hR : R = rSinR1)
    (hΓ : ∀ ψ, Γ ψ → eval_sin_R1 V ψ)
    (hp : Prov Γ R Δ φ) :
    (∀ ψ ∈ Δ, eval_sin_R1 V ψ) → eval_sin_R1 V φ := by
  induction hp with
  | hyp hm => intro hΔ; exact hΔ _ hm
  | ax ha => intro _; exact hΓ _ ha
  | impI _ ih =>
    intro hΔ hφ
    apply ih hR
    intro ψ hm
    cases hm with
    | head => exact hφ
    | tail _ ht => exact hΔ _ ht
  | impE _ _ ih1 ih2 => intro hΔ; exact ih1 hR hΔ (ih2 hR hΔ)
  | botE _ ih => intro hΔ; exact False.elim (ih hR hΔ)
  | dne _ ih =>
    intro hΔ
    apply Classical.byContradiction
    intro hn
    exact ih hR hΔ hn
  | r1 h1 _ _ => subst hR; cases h1
  | kPr _ => intro _ h; exact False.elim h
  | four _ => intro _ h; exact False.elim h
  | lob _ => intro _ h; exact False.elim h
  | axT _ => intro _ h; exact False.elim h
  | axS2 h1 => subst hR; cases h1
  | rS3 h1 _ _ => subst hR; cases h1

/--
Contramodelo 2 (Paso 2): sin `R1`, incluso con `diag_FB N S`, `K_Pr`, `4_Pr`, `Löb` y `T`,
no se deriva `¬S`.
-/
theorem F1FB_contramodelo_sin_R1 (N : Nat) (hN : 0 < N) :
    let S : Formula := .atom (N + 10)
    ¬ Prov (fun φ => φ = diag_FB N S) rSinR1 [] S.neg := by
  intro S hp
  let V : Nat → Prop := fun k => k = 0 ∨ k = N + 10
  have hS : eval_sin_R1 V S := Or.inr rfl
  have hE : eval_sin_R1 V (E_unico_f N) := by
    have hdisj : ∀ k : Nat, eval_sin_R1 V (disj_hasta k) ↔ ∃ d : Nat, d < k ∧ V d := by
      intro k
      induction k with
      | zero => exact ⟨False.elim, fun ⟨_, h, _⟩ => Nat.not_lt_zero _ h⟩
      | succ k ih =>
        constructor
        · intro h
          by_cases hk : eval_sin_R1 V (disj_hasta k)
          · rcases ih.mp hk with ⟨d, hd, hv⟩; exact ⟨d, by omega, hv⟩
          · exact ⟨k, Nat.lt_succ_self k, h hk⟩
        · intro ⟨d, hd, hv⟩ hk
          by_cases heq : d = k
          · exact heq ▸ hv
          · exact False.elim (hk (ih.mpr ⟨d, by omega, hv⟩))
    have hconj : ∀ xs : List Formula, (∀ φ ∈ xs, eval_sin_R1 V φ) → eval_sin_R1 V (conj_lista xs) := by
      intro xs
      induction xs with
      | nil => intro _; exact id
      | cons a rest ih =>
        intro h hall
        exact hall (h a List.mem_cons_self) (ih (fun φ hm => h φ (List.mem_cons_of_mem _ hm)))
    intro hall
    apply hall ((hdisj N).mpr ⟨0, hN, Or.inl rfl⟩)
    apply hconj
    intro φ hm
    rcases List.mem_map.mp hm with ⟨d, hd_r, rfl⟩
    have hd : d < N := List.mem_range.mp hd_r
    intro hVd
    apply hconj
    intro ψ hψ
    rcases List.mem_map.mp hψ with ⟨j, hj_r, rfl⟩
    rcases List.mem_filter.mp hj_r with ⟨hj_mem, hne_b⟩
    have hj : j < N := List.mem_range.mp hj_mem
    have hne : j ≠ d := by intro heq; subst heq; simp at hne_b
    intro hVj
    rcases hVd with rfl | h1
    · rcases hVj with rfl | h2
      · exact hne rfl
      · omega
    · omega
  have hdiag : eval_sin_R1 V (diag_FB N S) := by
    have hrhs : eval_sin_R1 V (rhs_FB N S) := by
      intro hall
      apply hall hE
      have hconj : ∀ xs : List Formula, (∀ φ ∈ xs, eval_sin_R1 V φ) → eval_sin_R1 V (conj_lista xs) := by
        intro xs
        induction xs with
        | nil => intro _; exact id
        | cons a rest ih =>
          intro h g
          exact g (h a List.mem_cons_self) (ih (fun φ hm => h φ (List.mem_cons_of_mem _ hm)))
      apply hconj
      intro φ hm
      rcases List.mem_map.mp hm with ⟨_, _, rfl⟩
      intro _ hpr
      exact hpr
    intro hall
    exact hall (fun _ => hrhs) (fun _ => hS)
  have hnegS : eval_sin_R1 V S.neg :=
    sound_sin_R1 rfl (fun _ hψ => by subst hψ; exact hdiag) hp (fun _ hm => nomatch hm)
  exact hnegS hS

/-! ## 6. Paso 3: `F1-KM` (Kaplan y Montague 1960, pp. 83–89) -/

/-- Tres operadores modales para `D3` de Kaplan y Montague (1960, p. 83). -/
inductive ModKM : Type where
  | pr : ModKM
  | ks : ModKM
  | km : ModKM
  deriving DecidableEq

abbrev FormulaKM := Form ModKM

def M_km  : FormulaKM := .atom 0
def T_km  : FormulaKM := .atom 1
def D3_km : FormulaKM := .atom 2

/-- Equivalencia diagonal `(1)` de Kaplan y Montague (1960, p. 83). -/
def diag_D3 : FormulaKM :=
  D3_km.iff
    (((M_km.and T_km.neg).and (Form.box .ks (D3_km.imp M_km)).neg).or
     ((M_km.neg.and T_km).and (Form.box .km (D3_km.imp T_km)).neg))

def B1_km : FormulaKM := M_km.neg.imp (Form.box .km M_km.neg)
def B2_km : FormulaKM :=
  ((Form.box .pr (M_km.neg.imp (D3_km.imp T_km))).and (Form.box .km M_km.neg)).imp
    (Form.box .km (D3_km.imp T_km))
def B3_km : FormulaKM := Form.box .ks (B1_km.and B2_km)
def B4_km : FormulaKM :=
  ((Form.box .pr ((B1_km.and B2_km).imp (D3_km.imp M_km))).and (Form.box .ks (B1_km.and B2_km))).imp
    (Form.box .ks (D3_km.imp M_km))

/--
Kaplan y Montague (1960, pp. 83–84, ecuación `(12)`):
`B1 ∧ B2 ∧ B3 ∧ B4 ⊢ ¬D3`, usando únicamente lógica proposicional clásica, `diag_D3`
y `R1` sobre `pr`.
-/
theorem F1KM_refuta_D3 :
    Prov (fun φ => φ = diag_D3) rSoloR1 []
      (((B1_km.and B2_km).and (B3_km.and B4_km)).imp D3_km.neg) := by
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
  -- Paso (11–12): (B1 ∧ B2 ∧ B3 ∧ B4) ⊢ ¬D3
  apply Prov.impI; apply Prov.impI
  let Δ0 : List FormulaKM := [D3_km, (B1_km.and B2_km).and (B3_km.and B4_km)]
  have hH  : Prov Γ rSoloR1 Δ0 ((B1_km.and B2_km).and (B3_km.and B4_km)) := Prov.hyp (List.mem_cons_of_mem _ List.mem_cons_self)
  have hD3 : Prov Γ rSoloR1 Δ0 D3_km := Prov.hyp List.mem_cons_self
  have hB12 : Prov Γ rSoloR1 Δ0 (B1_km.and B2_km) := hH.andEL
  have hB3  : Prov Γ rSoloR1 Δ0 B3_km := hH.andER.andEL
  have hB4  : Prov Γ rSoloR1 Δ0 B4_km := hH.andER.andER
  have hnT  : Prov Γ rSoloR1 Δ0 T_km.neg := Prov.impE (Prov.impE (h8.weaken (fun _ hm => nomatch hm)) hB12) hD3
  have hKs  : Prov Γ rSoloR1 Δ0 (Form.box .ks (D3_km.imp M_km)) :=
    .impE hB4 ((hPr_B12.weaken (fun _ hm => nomatch hm)).andI hB3)
  apply Prov.orE (Prov.impE (hDiag Δ0).iffEL hD3)
  · let d1 : FormulaKM := (M_km.and T_km.neg).and (Form.box .ks (D3_km.imp M_km)).neg
    have hd1 : Prov Γ rSoloR1 (d1 :: Δ0) d1 := Prov.hyp List.mem_cons_self
    exact .impE hd1.andER (hKs.weaken (fun _ hm => List.mem_cons_of_mem _ hm))
  · let d2 : FormulaKM := (M_km.neg.and T_km).and (Form.box .km (D3_km.imp T_km)).neg
    have hd2 : Prov Γ rSoloR1 (d2 :: Δ0) d2 := Prov.hyp List.mem_cons_self
    exact .impE (hnT.weaken (fun _ hm => List.mem_cons_of_mem _ hm)) hd2.andEL.andER

/-- Proposición autorreferencial `D5` de "El Conocedor" (Kaplan y Montague 1960, p. 87). -/
def D5_f : Formula := .atom 0
def diag_D5 : Formula := D5_f.iff (Pr D5_f.neg)

/--
El Conocedor (Kaplan y Montague 1960, pp. 87–88): `D5 ↔ K(¬D5)` junto con `S1` (`T`),
`S2` (`K(Kφ → φ)`) y `S3` (cierre bajo implicación derivable) deriva `⊥`.
-/
theorem F1KM_D5_inconsistente :
    Prov (fun φ => φ = diag_D5) rKM_all [] .bot := by
  let Γ : Formula → Prop := fun φ => φ = diag_D5
  have hDiag : ∀ Δ, Prov Γ rKM_all Δ diag_D5 := fun _ => .ax rfl
  -- (2) ⊢ ¬D5
  have hnD5 : Prov Γ rKM_all [] D5_f.neg := by
    apply Prov.impI
    have hK : Prov Γ rKM_all [D5_f] (Pr D5_f.neg) := Prov.impE (hDiag _).iffEL (.hyp List.mem_cons_self)
    have hn : Prov Γ rKM_all [D5_f] D5_f.neg := Prov.impE (.axT rfl) hK
    exact .impE hn (.hyp List.mem_cons_self)
  -- E1 → ¬D5 es derivable en cálculo proposicional puro `{}` + `diag_D5`
  let E1 : Formula := (Pr D5_f.neg).imp D5_f.neg
  have hE1_imp : Prov Γ {} [] (E1.imp D5_f.neg) := by
    apply Prov.impI
    apply Prov.impI
    have hK : Prov Γ {} [D5_f, E1] (Pr D5_f.neg) := Prov.impE (.ax rfl : Prov Γ {} _ diag_D5).iffEL (.hyp List.mem_cons_self)
    have hn : Prov Γ {} [D5_f, E1] D5_f.neg := Prov.impE (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)) hK
    exact .impE hn (.hyp List.mem_cons_self)
  -- (3) S2 + S3 ⇒ ⊢ K(¬D5) ⇒ ⊢ D5
  have hK_nD5 : Prov Γ rKM_all [] (Pr D5_f.neg) := Prov.impE (.rS3 rfl hE1_imp) (.axS2 rfl)
  have hD5 : Prov Γ rKM_all [] D5_f := Prov.impE (hDiag _).iffER hK_nD5
  exact .impE hnD5 hD5

/--
Par 1 de Kaplan y Montague (`{S2, S3}`, sin `S1`): modelo de 1 mundo irreflexivo donde
`diag_D5` vale, `S2` y `S3` son válidos, no se deriva `⊥`, y `S1` falla en `⊥`.
-/
theorem F1KM_D5_modelo_S2_S3 :
    let Rel : Unit → Fin 1 → Fin 1 → Prop := fun _ _ _ => False
    let V : Nat → Fin 1 → Prop := fun _ _ => True
    evalK Rel V diag_D5 0 ∧
    ¬ evalK Rel V ((Pr .bot).imp .bot) 0 ∧
    ¬ Prov (fun φ => φ = diag_D5) { usarS2 := true, usarS3 := true } [] .bot := by
  intro Rel V
  have hdiag : evalK Rel V diag_D5 0 := by
    rw [diag_D5, evalK_iff]
    exact ⟨fun _ _ hf => False.elim hf, fun _ => trivial⟩
  refine ⟨hdiag, fun h => h (fun _ hf => False.elim hf), ?_⟩
  intro hp
  have hwf : ∀ i : Unit, WellFounded (fun v w : Fin 1 => Rel i w v) :=
    fun _ => ⟨fun w => Acc.intro w (fun _ hf => False.elim hf)⟩
  have hsound : ∀ {R Δ φ}, R = { usarS2 := true, usarS3 := true } →
      Prov (fun ψ => ψ = diag_D5) R Δ φ →
      ∀ w : Fin 1, (∀ ψ ∈ Δ, evalK Rel V ψ w) → evalK Rel V φ w := by
    intro R Δ φ hR h
    induction h with
    | hyp hm => intro w hΔ; exact hΔ _ hm
    | ax ha => subst ha; intro w _; match w with | ⟨0, _⟩ => exact hdiag
    | impI _ ih =>
      intro w hΔ hφ
      apply ih hR w
      intro ψ hm; cases hm with | head => exact hφ | tail _ ht => exact hΔ _ ht
    | impE _ _ ih1 ih2 => intro w hΔ; exact ih1 hR w hΔ (ih2 hR w hΔ)
    | botE _ ih => intro w hΔ; exact False.elim (ih hR w hΔ)
    | dne _ ih => intro w hΔ; exact Classical.byContradiction (fun hn => ih hR w hΔ hn)
    | r1 h1 _ _ => subst hR; cases h1
    | kPr h1 => subst hR; cases h1
    | four h1 => subst hR; cases h1
    | lob h1 => subst hR; cases h1
    | axT h1 => subst hR; cases h1
    | axS2 _ => intro _ _ _ hf; exact False.elim hf
    | rS3 _ _ _ => intro _ _ _ _ hf; exact False.elim hf
  exact hsound rfl hp 0 (fun _ hm => nomatch hm)

/--
Par 2 de Kaplan y Montague (`{S1, S3}`, sin `S2`): modelo de 2 mundos (`0 → 0`, `0 → 1`)
con `V(D5) = {1}` donde `diag_D5` vale en ambos mundos, `S1` y `S3` son válidos en `0`,
no se deriva `⊥`, y `S2` falla en `0` para `¬D5`.
-/
theorem F1KM_D5_modelo_S1_S3 :
    let Rel : Unit → Fin 2 → Fin 2 → Prop := fun _ w _ => w = 0
    let V : Nat → Fin 2 → Prop := fun _ w => w = 1
    (∀ w : Fin 2, evalK Rel V diag_D5 w) ∧
    ¬ evalK Rel V (Pr ((Pr D5_f.neg).imp D5_f.neg)) 0 ∧
    ¬ Prov (fun φ => φ = diag_D5) { usarT := true, usarS3 := true } [] .bot := by
  intro Rel V
  have hdiag : ∀ w : Fin 2, evalK Rel V diag_D5 w := by
    intro w
    rw [diag_D5, evalK_iff]
    match w with
    | ⟨0, _⟩ =>
      constructor
      · intro h; cases h
      · intro hK; exact False.elim (hK 1 rfl rfl)
    | ⟨1, _⟩ =>
      constructor
      · intro _ _ h; cases h
      · intro _; rfl
  refine ⟨hdiag, ?_, ?_⟩
  · intro hS2
    have hbad : evalK Rel V ((Pr D5_f.neg).imp D5_f.neg) 1 := hS2 1 rfl
    exact hbad (fun _ h => nomatch h) rfl
  · intro hp
    have hsound : ∀ {R Δ φ}, R = { usarT := true, usarS3 := true } →
        Prov (fun ψ => ψ = diag_D5) R Δ φ →
        (∀ ψ ∈ Δ, evalK Rel V ψ 0) → evalK Rel V φ 0 := by
      intro R Δ φ hR h
      induction h with
      | hyp hm => intro hΔ; exact hΔ _ hm
      | ax ha => subst ha; intro _; exact hdiag 0
      | impI _ ih =>
        intro hΔ hφ
        apply ih hR
        intro ψ hm; cases hm with | head => exact hφ | tail _ ht => exact hΔ _ ht
      | impE _ _ ih1 ih2 => intro hΔ; exact ih1 hR hΔ (ih2 hR hΔ)
      | botE _ ih => intro hΔ; exact False.elim (ih hR hΔ)
      | dne _ ih => intro hΔ; exact Classical.byContradiction (fun hn => ih hR hΔ hn)
      | r1 h1 _ _ => subst hR; cases h1
      | kPr h1 => subst hR; cases h1
      | four h1 => subst hR; cases h1
      | lob h1 => subst hR; cases h1
      | axT _ => intro _ hK; exact hK 0 rfl
      | axS2 h1 => subst hR; cases h1
      | rS3 _ hp0 _ =>
        intro _ hK v hRv
        have hΓ : ∀ ψ, ψ = diag_D5 → ∀ w : Fin 2, evalK Rel V ψ w :=
          fun _ heq w => heq ▸ hdiag w
        exact sound_base rfl hΓ hp0 v (fun _ hm => nomatch hm) (hK v hRv)
    exact hsound rfl hp (fun _ hm => nomatch hm)

/-- Reconocedor sintáctico de instancias exactas de `S1`: `Pr(φ) → φ`. -/
def isS1 : Formula → Bool
  | .imp (.box () φ) ψ => decide (φ = ψ)
  | _                  => false

/-- Evaluación sintáctica no normal donde `Pr(φ)` vale exactamente cuando `φ` es instancia de `S1`. -/
def eval_S1_S2 : Formula → Prop
  | .bot      => False
  | .atom _   => False
  | .imp φ ψ  => eval_S1_S2 φ → eval_S1_S2 ψ
  | .box () φ => isS1 φ = true

private theorem eval_S1_S2_isS1 (φ : Formula) : isS1 φ = true → eval_S1_S2 φ := by
  induction φ with
  | bot => intro h; cases h
  | atom _ => intro h; cases h
  | box _ _ => intro h; cases h
  | imp a b _ ihb =>
    cases a with
    | bot => intro h; cases h
    | atom _ => intro h; cases h
    | imp _ _ => intro h; cases h
    | box i χ =>
      cases i
      intro h
      have heq : χ = b := of_decide_eq_true h
      subst heq
      intro hbox
      exact ihb (by dsimp [eval_S1_S2] at hbox; exact hbox)

/--
Par 3 de Kaplan y Montague (`{S1, S2}`, sin `S3`): interpretación donde `Pr(φ)` vale si y
solo si `φ` tiene la forma `S1`. Satisface `diag_D5`, `S1` y `S2`, no deriva `⊥`, y refuta `S3`.
-/
theorem F1KM_D5_modelo_S1_S2 :
    eval_S1_S2 diag_D5 ∧
    ¬ eval_S1_S2 ((Pr ((Pr D5_f.neg).imp D5_f.neg)).imp (Pr D5_f.neg)) ∧
    ¬ Prov (fun φ => φ = diag_D5) { usarT := true, usarS2 := true } [] .bot := by
  have hdiag : eval_S1_S2 diag_D5 := by
    intro hall
    have h1 : eval_S1_S2 D5_f → eval_S1_S2 (Pr D5_f.neg) := fun h => False.elim h
    have h2 : eval_S1_S2 (Pr D5_f.neg) → eval_S1_S2 D5_f := fun h => by cases h
    exact hall h1 h2
  refine ⟨hdiag, ?_, ?_⟩
  · intro hbad
    have hf : isS1 D5_f.neg = true := hbad (by show isS1 ((Pr D5_f.neg).imp D5_f.neg) = true; rfl)
    cases hf
  · intro hp
    have hsound : ∀ {R Δ φ}, R = { usarT := true, usarS2 := true } →
        Prov (fun ψ => ψ = diag_D5) R Δ φ →
        (∀ ψ ∈ Δ, eval_S1_S2 ψ) → eval_S1_S2 φ := by
      intro R Δ φ hR h
      induction h with
      | hyp hm => intro hΔ; exact hΔ _ hm
      | ax ha => subst ha; intro _; exact hdiag
      | impI _ ih =>
        intro hΔ hφ
        apply ih hR
        intro ψ hm; cases hm with | head => exact hφ | tail _ ht => exact hΔ _ ht
      | impE _ _ ih1 ih2 => intro hΔ; exact ih1 hR hΔ (ih2 hR hΔ)
      | botE _ ih => intro hΔ; exact False.elim (ih hR hΔ)
      | dne _ ih => intro hΔ; exact Classical.byContradiction (fun hn => ih hR hΔ hn)
      | r1 h1 _ _ => subst hR; cases h1
      | kPr h1 => subst hR; cases h1
      | four h1 => subst hR; cases h1
      | lob h1 => subst hR; cases h1
      | axT _ => intro _ hbox; exact eval_S1_S2_isS1 _ hbox
      | axS2 _ => intro _; show isS1 ((Pr _).imp _) = true; simp [isS1, Pr]
      | rS3 h1 _ _ => subst hR; cases h1
    exact hsound rfl hp (fun _ hm => nomatch hm)

/-! ## 7. Paso 4: `F1-HM` (Halpern y Moses 1986, pp. 290–295) -/

/-- `I1'` (p. 290): exactamente un día de examen en `{0, …, N − 1}`. -/
def I1_HM (N : Nat) : Formula := E_unico_f N

/-- Cuerpo de `I2'` (ecuación `(*)` en p. 291, generalizado a `N` días). -/
def rhs_HM_I2 (N : Nat) (I2 : Formula) : Formula :=
  conj_lista ((List.range N).map (fun d =>
    (E_f d).imp (Pr ((((I1_HM N).and I2).and (no_antes_f d)).imp (E_f d))).neg))

/-- Punto fijo `(*)` para `I2'` (p. 291). -/
def diag_HM_I2 (N : Nat) (I2 : Formula) : Formula := I2.iff (rhs_HM_I2 N I2)

/-- `I3'` (p. 292–293): condicionado a `Con(I1' ∧ I2')`. -/
def I3_HM (N : Nat) (I2 : Formula) : Formula :=
  (Con ((I1_HM N).and I2)).imp (rhs_HM_I2 N I2)

/-- `I4'` (p. 293): `I3'` más la condición basada únicamente en `Con(I1')`. -/
def I4_HM (N : Nat) (I2 : Formula) : Formula :=
  (I3_HM N I2).and
    ((Con (I1_HM N)).imp
      (conj_lista ((List.range N).map (fun d =>
        (E_f d).imp (Pr (((I1_HM N).and (no_antes_f d)).imp (E_f d))).neg))))

/-- Cuerpo de `I5'` (ecuación `(**)` en p. 293). -/
def rhs_HM_I5 (N : Nat) (I5 : Formula) : Formula :=
  (Con ((I1_HM N).and I5)).imp (rhs_HM_I2 N I5)

def diag_HM_I5 (N : Nat) (I5 : Formula) : Formula := I5.iff (rhs_HM_I5 N I5)

/-- Semántica de la Sección 4 de Halpern y Moses (1986, p. 295): `S5` universal sobre valuaciones. -/
def evalHM : Formula → (Nat → Bool) → Prop
  | .bot,     _ => False
  | .atom n,  v => v n = true
  | .imp φ ψ, v => evalHM φ v → evalHM ψ v
  | .box _ φ, _ => ∀ v' : Nat → Bool, evalHM φ v'

/-- Representante semántico exacto del punto fijo `I2'`: `∧_{d < N} ¬T_d`. -/
def I2_sem (N : Nat) : Formula := no_antes_f N

private theorem evalHM_eq_evalK (φ : Formula) (v : Nat → Bool) :
    evalHM φ v ↔ evalK (fun _ _ _ => True) (fun n u => u n = true) φ v := by
  induction φ generalizing v with
  | bot => exact Iff.rfl
  | atom _ => exact Iff.rfl
  | imp a b iha ihb =>
    simp only [evalHM, evalK, iha, ihb]
  | box _ a iha =>
    simp only [evalHM, evalK]
    constructor
    · intro h v' _; exact (iha v').mp (h v')
    · intro h v'; exact (iha v').mpr (h v' trivial)

private theorem evalHM_I2_sem_diag (N : Nat) (v : Nat → Bool) :
    evalHM (diag_HM_I2 N (I2_sem N)) v := by
  have hunsat : ∀ v' : Nat → Bool, ¬ evalHM ((I1_HM N).and (I2_sem N)) v' := by
    intro v' h
    rw [evalHM_eq_evalK, evalK_and, I1_HM, evalK_E_unico, I2_sem, evalK_no_antes] at h
    rcases h.1.1 with ⟨d, hd, hvd⟩
    exact h.2 d hd hvd
  rw [evalHM_eq_evalK, diag_HM_I2, evalK_iff, rhs_HM_I2, evalK_conj_lista,
      I2_sem, evalK_no_antes]
  constructor
  · intro hna φ hm
    rcases List.mem_map.mp hm with ⟨d, hd_r, rfl⟩
    have hd : d < N := List.mem_range.mp hd_r
    intro hEd
    exact False.elim (hna d hd hEd)
  · intro hall d hd hEd
    have hnegPr := hall
      ((E_f d).imp (Pr ((((I1_HM N).and (I2_sem N)).and (no_antes_f d)).imp (E_f d))).neg)
      (List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩)
      hEd
    apply hnegPr
    intro v' _ hprem
    have hI := (evalK_and.mp hprem).1
    exact False.elim (hunsat v' ((evalHM_eq_evalK _ v').mpr hI))

/-- Halpern y Moses (1986, pp. 291–292): `I1' ∧ I2'` es refutable solo con `diag_HM_I2` y `R1`. -/
theorem F1HM_I2_inconsistente (N : Nat) (I2 : Formula) :
    Prov (fun φ => φ = diag_HM_I2 N I2) rSoloR1 [] ((I1_HM N).and I2).neg := by
  let Γ : Formula → Prop := fun φ => φ = diag_HM_I2 N I2
  have hDiag : ∀ Δ, Prov Γ rSoloR1 Δ (diag_HM_I2 N I2) := fun _ => .ax rfl
  have hElim : ∀ k : Nat, ∀ d : Nat, d < N → N - k ≤ d →
      Prov Γ rSoloR1 [] (((I1_HM N).and I2).imp (E_f d).neg) := by
    intro k
    induction k with
    | zero => intro _ _ h; omega
    | succ k ih =>
      intro d hd hge
      have hStep : Prov Γ rSoloR1 [] ((((I1_HM N).and I2).and (no_antes_f d)).imp (E_f d)) := by
        apply Prov.impI
        have hI12 : Prov Γ rSoloR1 [((I1_HM N).and I2).and (no_antes_f d)] ((I1_HM N).and I2) := (Prov.hyp List.mem_cons_self).andEL
        have hna  : Prov Γ rSoloR1 [((I1_HM N).and I2).and (no_antes_f d)] (no_antes_f d) := (Prov.hyp List.mem_cons_self).andER
        apply derivar_Ed_desde_disj hd hI12.andEL.andEL hna
        intro j hdj hjN
        exact Prov.impE ((ih j hjN (by omega)).weaken (fun _ hm => nomatch hm)) hI12
      have hPr := Prov.r1 (i := ()) (Δ := [(I1_HM N).and I2]) rfl hStep
      apply Prov.impI
      have hRhs : Prov Γ rSoloR1 [(I1_HM N).and I2] (rhs_HM_I2 N I2) := Prov.impE (hDiag [(I1_HM N).and I2]).iffEL (Prov.hyp List.mem_cons_self).andER
      have hmem : ((E_f d).imp (Pr ((((I1_HM N).and I2).and (no_antes_f d)).imp (E_f d))).neg) ∈
          (List.range N).map (fun j =>
            (E_f j).imp (Pr ((((I1_HM N).and I2).and (no_antes_f j)).imp (E_f j))).neg) :=
        List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩
      have himp := Prov.conj_lista_mem hmem hRhs
      exact .impI (Prov.impE (Prov.impE (himp.weaken (fun _ hm => List.mem_cons_of_mem _ hm))
                                (.hyp List.mem_cons_self))
                         (hPr.weaken (fun _ hm => List.mem_cons_of_mem _ hm)))
  apply Prov.impI
  have hE : Prov Γ rSoloR1 [(I1_HM N).and I2] (E_unico_f N) := (Prov.hyp List.mem_cons_self).andEL
  have hkill : ∀ m : Nat, m ≤ N → Prov Γ rSoloR1 [(I1_HM N).and I2] (disj_hasta m).neg := by
    intro m
    induction m with
    | zero => intro _; exact .impI (.hyp List.mem_cons_self)
    | succ m ih =>
      intro hm
      apply Prov.impI
      apply Prov.orE (.hyp List.mem_cons_self)
      · exact Prov.impE ((ih (by omega)).weaken (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
                    (.hyp List.mem_cons_self)
      · have hnEm : Prov Γ rSoloR1 [(I1_HM N).and I2] (E_f m).neg :=
          Prov.impE ((hElim N m (by omega) (by omega)).weaken (fun _ hx => nomatch hx))
                (.hyp List.mem_cons_self)
        exact Prov.impE (hnEm.weaken (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
                    (.hyp List.mem_cons_self)
  exact Prov.impE (hkill N (Nat.le_refl N)) hE.andEL

/-- Halpern y Moses (1986, pp. 292–293): `I1' ∧ I3'` es consistente con todo día `0, …, N − 1`. -/
theorem F1HM_I3_consistente_todos_dias (N : Nat) (_hN : 0 < N) :
    (∀ v : Nat → Bool, evalHM (diag_HM_I2 N (I2_sem N)) v) ∧
    (∀ d : Fin N,
      let vd : Nat → Bool := fun k => decide (k = d.val)
      evalHM ((I1_HM N).and (I3_HM N (I2_sem N))) vd ∧ evalHM (E_f d.val) vd) := by
  refine ⟨evalHM_I2_sem_diag N, ?_⟩
  intro d vd
  have hnotCon : ¬ evalHM (Con ((I1_HM N).and (I2_sem N))) vd := by
    intro hC
    apply hC
    intro v' hI12
    rw [evalHM_eq_evalK, evalK_and, I1_HM, evalK_E_unico, I2_sem, evalK_no_antes] at hI12
    rcases hI12.1.1 with ⟨j, hj, hvj⟩
    exact hI12.2 j hj hvj
  refine ⟨?_, ?_⟩
  · rw [evalHM_eq_evalK, evalK_and]
    refine ⟨?_, fun hC => False.elim (hnotCon ((evalHM_eq_evalK _ vd).mpr hC))⟩
    rw [I1_HM, evalK_E_unico]
    refine ⟨⟨d.val, d.isLt, decide_eq_true rfl⟩, ?_⟩
    intro a b _ _ ha hb
    have h1 : a = d.val := of_decide_eq_true ha
    have h2 : b = d.val := of_decide_eq_true hb
    omega
  · exact decide_eq_true rfl

/-- Halpern y Moses (1986, p. 293): `I4'` junto con `Con(I1')` (`A3`) y `R1` descarta `N − 1`. -/
theorem F1HM_I4_descarta_ultimo (N : Nat) (hN : 0 < N) (I2 : Formula) :
    Prov (fun φ => φ = Con (I1_HM N)) rSoloR1 [] ((I4_HM N I2).imp (E_f (N - 1)).neg) := by
  let Γ : Formula → Prop := fun φ => φ = Con (I1_HM N)
  have hStep : Prov Γ rSoloR1 [] (((I1_HM N).and (no_antes_f (N - 1))).imp (E_f (N - 1))) := by
    apply Prov.impI
    have hE  : Prov Γ rSoloR1 [(I1_HM N).and (no_antes_f (N - 1))] (E_unico_f N) := (Prov.hyp List.mem_cons_self).andEL
    have hna : Prov Γ rSoloR1 [(I1_HM N).and (no_antes_f (N - 1))] (no_antes_f (N - 1)) := (Prov.hyp List.mem_cons_self).andER
    exact derivar_Ed_desde_disj (by omega) hE.andEL hna (fun _ h1 h2 => False.elim (by omega))
  have hPr := Prov.r1 (i := ()) (Δ := [I4_HM N I2]) rfl hStep
  apply Prov.impI
  have hConj := Prov.impE (Prov.hyp List.mem_cons_self).andER (.ax rfl : Prov Γ rSoloR1 [I4_HM N I2] (Con (I1_HM N)))
  have hmem : ((E_f (N - 1)).imp (Pr (((I1_HM N).and (no_antes_f (N - 1))).imp (E_f (N - 1)))).neg) ∈
      (List.range N).map (fun j =>
        (E_f j).imp (Pr (((I1_HM N).and (no_antes_f j)).imp (E_f j))).neg) :=
    List.mem_map.mpr ⟨N - 1, List.mem_range.mpr (by omega), rfl⟩
  have himp := Prov.conj_lista_mem hmem hConj
  exact .impI (Prov.impE (Prov.impE (himp.weaken (fun _ hm => List.mem_cons_of_mem _ hm))
                            (.hyp List.mem_cons_self))
                     (hPr.weaken (fun _ hm => List.mem_cons_of_mem _ hm)))

/-- Halpern y Moses (1986, p. 293): `I1' ∧ I4'` es consistente con `{0, …, N − 2}` y descarta `N − 1`. -/
theorem F1HM_I4_consistente_salvo_ultimo (N : Nat) (hN2 : 2 ≤ N) :
    (∀ v : Nat → Bool, evalHM (diag_HM_I2 N (I2_sem N)) v) ∧
    (∀ d : Fin N, d.val < N - 1 →
      let vd : Nat → Bool := fun k => decide (k = d.val)
      evalHM ((I1_HM N).and (I4_HM N (I2_sem N))) vd ∧ evalHM (E_f d.val) vd) ∧
    (∀ v : Nat → Bool, evalHM ((I1_HM N).and (I4_HM N (I2_sem N))) v → ¬ evalHM (E_f (N - 1)) v) := by
  have hConI1 : ∀ v : Nat → Bool, evalHM (Con (I1_HM N)) v := by
    intro _ hPr
    let vlast : Nat → Bool := fun k => decide (k = N - 1)
    apply hPr vlast
    rw [evalHM_eq_evalK, I1_HM, evalK_E_unico]
    refine ⟨⟨N - 1, by omega, decide_eq_true rfl⟩, ?_⟩
    intro a b _ _ ha hb
    have h1 : a = N - 1 := of_decide_eq_true ha
    have h2 : b = N - 1 := of_decide_eq_true hb
    omega
  refine ⟨evalHM_I2_sem_diag N, ?_, ?_⟩
  · intro d hd vd
    have hI13 := (F1HM_I3_consistente_todos_dias N (by omega)).2 d
    refine ⟨?_, hI13.2⟩
    have h13k := evalK_and.mp ((evalHM_eq_evalK _ vd).mp hI13.1)
    rw [evalHM_eq_evalK, evalK_and]
    refine ⟨h13k.1, ?_⟩
    rw [I4_HM, evalK_and]
    refine ⟨h13k.2, ?_⟩
    · intro _
      rw [evalK_conj_lista]
      intro φ hm
      rcases List.mem_map.mp hm with ⟨j, hj_r, rfl⟩
      have hj : j < N := List.mem_range.mp hj_r
      intro hEj
      have hjd : j = d.val := of_decide_eq_true hEj
      subst hjd
      intro hPr
      let vlast : Nat → Bool := fun k => decide (k = N - 1)
      have hbad := hPr vlast trivial
      have hprem : evalK (fun _ _ _ => True) (fun n u => u n = true)
          ((I1_HM N).and (no_antes_f d.val)) vlast := by
        rw [evalK_and, I1_HM, evalK_E_unico, evalK_no_antes]
        refine ⟨⟨⟨N - 1, by omega, decide_eq_true rfl⟩, ?_⟩, ?_⟩
        · intro a b _ _ ha hb
          have h1 : a = N - 1 := of_decide_eq_true ha
          have h2 : b = N - 1 := of_decide_eq_true hb
          omega
        · intro m hm heq
          have : m = N - 1 := of_decide_eq_true heq
          omega
      have hdlast : d.val = N - 1 := of_decide_eq_true (hbad hprem)
      omega
  · intro v hI14 hElast
    have h4 := (evalK_and.mp ((evalHM_eq_evalK _ v).mp hI14)).2
    rw [I4_HM, evalK_and] at h4
    have hlist := h4.2 ((evalHM_eq_evalK _ v).mp (hConI1 v))
    rw [evalK_conj_lista] at hlist
    have hneg := hlist
      ((E_f (N - 1)).imp (Pr (((I1_HM N).and (no_antes_f (N - 1))).imp (E_f (N - 1)))).neg)
      (List.mem_map.mpr ⟨N - 1, List.mem_range.mpr (by omega), rfl⟩)
      hElast
    apply hneg
    intro v' _ hprem
    rw [evalK_and, I1_HM, evalK_E_unico, evalK_no_antes] at hprem
    rcases hprem.1.1 with ⟨j, hj, hvj⟩
    by_cases hlt : j < N - 1
    · exact False.elim (hprem.2 j hlt hvj)
    · have : j = N - 1 := by omega
      exact this ▸ hvj

/--
Halpern y Moses (1986, pp. 293–294, ecuación `(**)`): `I5'` no admite solución bajo
`diag_HM_I5`, `Con(I1')` (`A3`), `R1` y `T` (dual de `A1`).
-/
theorem F1HM_I5_sin_solucion (N : Nat) (I5 : Formula) :
    Prov (fun φ => φ = diag_HM_I5 N I5 ∨ φ = Con (I1_HM N)) rHM_I5 [] .bot := by
  let Γ : Formula → Prop := fun φ => φ = diag_HM_I5 N I5 ∨ φ = Con (I1_HM N)
  have hDiag : ∀ Δ, Prov Γ rHM_I5 Δ (diag_HM_I5 N I5) := fun _ => .ax (Or.inl rfl)
  have hCon1 : ∀ Δ, Prov Γ rHM_I5 Δ (Con (I1_HM N)) := fun _ => .ax (Or.inr rfl)
  -- De (I1' ∧ I5') se sigue rhs_HM_I2 (usando T para obtener Con(I1' ∧ I5'))
  have hRhs : ∀ Δ, Prov Γ rHM_I5 Δ (((I1_HM N).and I5).imp (rhs_HM_I2 N I5)) := by
    intro Δ
    apply Prov.impI
    have hI15 : Prov Γ rHM_I5 (((I1_HM N).and I5) :: Δ) ((I1_HM N).and I5) := Prov.hyp List.mem_cons_self
    have hC15 : Prov Γ rHM_I5 (((I1_HM N).and I5) :: Δ) (Con ((I1_HM N).and I5)) :=
      .impI (Prov.impE (Prov.impE (.axT rfl) (.hyp List.mem_cons_self))
                   (hI15.weaken (fun _ hm => List.mem_cons_of_mem _ hm)))
    exact .impE (Prov.impE (hDiag _).iffEL hI15.andER) hC15
  -- Inducción descendente idéntica a I2' ⇒ ⊢ ¬(I1' ∧ I5')
  have hElim : ∀ k : Nat, ∀ d : Nat, d < N → N - k ≤ d →
      Prov Γ rHM_I5 [] (((I1_HM N).and I5).imp (E_f d).neg) := by
    intro k
    induction k with
    | zero => intro _ _ h; omega
    | succ k ih =>
      intro d hd hge
      have hStep : Prov Γ rHM_I5 [] ((((I1_HM N).and I5).and (no_antes_f d)).imp (E_f d)) := by
        apply Prov.impI
        let Δ0 : List Formula := [((I1_HM N).and I5).and (no_antes_f d)]
        have hI15 : Prov Γ rHM_I5 Δ0 ((I1_HM N).and I5) := (Prov.hyp List.mem_cons_self).andEL
        have hna  : Prov Γ rHM_I5 Δ0 (no_antes_f d) := (Prov.hyp List.mem_cons_self).andER
        apply derivar_Ed_desde_disj hd hI15.andEL.andEL hna
        intro j hdj hjN
        exact .impE ((ih j hjN (by omega)).weaken (fun _ hm => nomatch hm)) hI15
      have hPr := Prov.r1 (i := ()) (Δ := [(I1_HM N).and I5]) rfl hStep
      apply Prov.impI
      have hR : Prov Γ rHM_I5 [(I1_HM N).and I5] (rhs_HM_I2 N I5) := Prov.impE (hRhs [(I1_HM N).and I5]) (Prov.hyp List.mem_cons_self)
      have hmem : ((E_f d).imp (Pr ((((I1_HM N).and I5).and (no_antes_f d)).imp (E_f d))).neg) ∈
          (List.range N).map (fun j =>
            (E_f j).imp (Pr ((((I1_HM N).and I5).and (no_antes_f j)).imp (E_f j))).neg) :=
        List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩
      have himp := Prov.conj_lista_mem hmem hR
      exact .impI (Prov.impE (Prov.impE (himp.weaken (fun _ hm => List.mem_cons_of_mem _ hm))
                                (.hyp List.mem_cons_self))
                         (hPr.weaken (fun _ hm => List.mem_cons_of_mem _ hm)))
  have hnotI15 : Prov Γ rHM_I5 [] ((I1_HM N).and I5).neg := by
    apply Prov.impI
    have hE : Prov Γ rHM_I5 [(I1_HM N).and I5] (E_unico_f N) := (Prov.hyp List.mem_cons_self).andEL
    have hkill : ∀ m : Nat, m ≤ N → Prov Γ rHM_I5 [(I1_HM N).and I5] (disj_hasta m).neg := by
      intro m
      induction m with
      | zero => intro _; exact .impI (.hyp List.mem_cons_self)
      | succ m ih =>
        intro hm
        apply Prov.impI
        apply Prov.orE (.hyp List.mem_cons_self)
        · exact Prov.impE ((ih (by omega)).weaken (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
                      (.hyp List.mem_cons_self)
        · have hnEm : Prov Γ rHM_I5 [(I1_HM N).and I5] (E_f m).neg :=
            .impE ((hElim N m (by omega) (by omega)).weaken (fun _ hx => nomatch hx))
                  (.hyp List.mem_cons_self)
          exact Prov.impE (hnEm.weaken (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
                      (.hyp List.mem_cons_self)
    exact .impE (hkill N (Nat.le_refl N)) hE.andEL
  -- ⊢ Pr(¬(I1' ∧ I5')) ⇒ ⊢ I5' ⇒ ⊢ ¬I1' ⇒ ⊢ Pr(¬I1'), contradiciendo Con(I1')
  have hPr_not15 : Prov Γ rHM_I5 [] (Pr ((I1_HM N).and I5).neg) := Prov.r1 rfl hnotI15
  have hI5 : Prov Γ rHM_I5 [] I5 :=
    .impE (hDiag []).iffER
          (.impI (.botE (Prov.impE (.hyp List.mem_cons_self) (hPr_not15.weaken (fun _ hm => nomatch hm)))))
  have hnotI1 : Prov Γ rHM_I5 [] (I1_HM N).neg :=
    .impI (Prov.impE (hnotI15.weaken (fun _ hm => nomatch hm))
                 ((Prov.hyp List.mem_cons_self).andI (hI5.weaken (fun _ hm => nomatch hm))))
  exact .impE (hCon1 []) (.r1 rfl hnotI1)

end SurpriseExam.Familia1

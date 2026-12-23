/-!
# Ronda 2, J2: los juegos A, B y C para todo `N`

Vale en todo cuerpo ordenado `K` (incluye los racionales y los reales) y para todo `c ≥ 0`, salvo donde se pide `c > 0`.

- Regla del alumno: `p t` = probabilidad de dar la alarma la víspera del día `t`, si aún no hubo examen.
  `mezcla_por_noche` prueba que toda mezcla finita de reglas sin azar equivale a un `p` así.
- Sorteo del profesor: `q d` = probabilidad de poner el examen el día `d`.
- `util c p d` = lo que gana el alumno si el examen es el día `d`: acierto menos `c` por cada falsa alarma.
- "Sorpresa" es aquí de ACCIÓN: no hubo alarma la víspera. No dice nada sobre saber.

La fórmula del juego A ya está, en otra forma, en Geanakoplos (1996, Prop. 2), y el papel del costo, en Sober (1998).
-/
namespace Ronda2.JuegoValor
set_option linter.unusedSectionVars false
open Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]
attribute [local instance] Semiring.natCast

/-! ## Sumas finitas -/
def suma (f : Nat → K) : Nat → K
  | 0 => 0
  | n + 1 => suma f n + f n

theorem suma_congr {f g : Nat → K} {n : Nat} (h : ∀ i, i < n → f i = g i) : suma f n = suma g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [suma, ih (fun i hi => h i (by omega)), h n (by omega)]
theorem suma_le {f g : Nat → K} {n : Nat} (h : ∀ i, i < n → f i ≤ g i) : suma f n ≤ suma g n := by
  induction n with
  | zero => simp only [suma]; grind
  | succ n ih => have := ih (fun i hi => h i (by omega)); have := h n (by omega); simp only [suma]; grind
theorem suma_nonneg {f : Nat → K} {n : Nat} (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ suma f n := by
  induction n with
  | zero => simp only [suma]; grind
  | succ n ih => have := ih (fun i hi => h i (by omega)); have := h n (by omega); simp only [suma]; grind
theorem suma_mono {f : Nat → K} {m n : Nat} (hmn : m ≤ n) (h : ∀ i, i < n → 0 ≤ f i) : suma f m ≤ suma f n := by
  induction n with
  | zero => have : m = 0 := by omega
            subst this; grind
  | succ n ih =>
    by_cases e : m = n + 1
    · subst e; grind
    · have := ih (by omega) (fun i hi => h i (by omega)); have := h n (by omega); simp only [suma]; grind
theorem suma_add (f g : Nat → K) (n : Nat) : suma (fun i => f i + g i) n = suma f n + suma g n := by
  induction n with
  | zero => simp only [suma]; grind
  | succ n ih => simp only [suma, ih]; grind
theorem suma_mul (a : K) (f : Nat → K) (n : Nat) : suma (fun i => a * f i) n = a * suma f n := by
  induction n with
  | zero => simp only [suma]; grind
  | succ n ih => simp only [suma, ih]; grind
theorem suma_cero {f : Nat → K} {n : Nat} (h : ∀ i, i < n → f i = 0) : suma f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [suma, ih (fun i hi => h i (by omega)), h n (by omega)]; grind
theorem suma_una {f : Nat → K} {n t : Nat} (ht : t < n) (h : ∀ i, i < n → i ≠ t → f i = 0) : suma f n = f t := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [suma]
    by_cases e : t = n
    · subst e; rw [suma_cero (fun i hi => h i (by omega) (by omega))]; grind
    · rw [ih (by omega) (fun i hi hn => h i (by omega) hn), h n (by omega) (fun x => e x.symm)]; grind
/-- Si `f ≤ g` y las sumas coinciden, `f = g`. -/
theorem suma_igual {f g : Nat → K} {n : Nat} (h : ∀ i, i < n → f i ≤ g i) (hs : suma g n ≤ suma f n) :
    ∀ i, i < n → f i = g i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [suma] at hs
    have h1 := suma_le (fun i (hi : i < n) => h i (by omega))
    have h2 := h n (by omega)
    intro i hi
    by_cases e : i = n
    · subst e; grind
    · exact ih (fun i hi => h i (by omega)) (by grind) i (by omega)

/-! ## El juego -/
def util (c : K) (p : Nat → K) (d : Nat) : K := p d - c * suma p d
/-- Pago esperado del alumno contra el sorteo `q`. -/
def pagoMedio (c : K) (N : Nat) (p q : Nat → K) : K := suma (fun d => q d * util c p d) N
/-- Probabilidad de que el examen NO sorprenda: hubo alarma la víspera. -/
def noSorpresa (N : Nat) (p q : Nat → K) : K := suma (fun d => q d * p d) N
def Regla (N : Nat) (p : Nat → K) : Prop := ∀ t, t < N → 0 ≤ p t ∧ p t ≤ 1
def Sorteo (N : Nat) (q : Nat → K) : Prop := (∀ d, d < N → 0 ≤ q d) ∧ suma q N = 1
/-- Lo que vale para el alumno avisar la noche `t`: acierta con `q t`, falla si el examen cae después. -/
def ganancia (c : K) (N : Nat) (q : Nat → K) (t : Nat) : K := q t - c * (suma q N - suma q (t + 1))

theorem abel (c Q : K) (p q : Nat → K) (n : Nat) :
    suma (fun d => q d * util c p d) n
      = suma (fun t => p t * (q t - c * (Q - suma q (t + 1)))) n + c * (Q - suma q n) * suma p n := by
  induction n with
  | zero => simp only [suma]; grind
  | succ n ih => simp only [suma, util] at ih ⊢; rw [ih]; grind
/-- El pago medio es lineal en las probabilidades por noche. -/
theorem pagoMedio_eq (c : K) (N : Nat) (p q : Nat → K) :
    pagoMedio c N p q = suma (fun t => p t * ganancia c N q t) N := by
  have := abel c (suma q N) p q N
  simp only [pagoMedio, ganancia]; rw [this]; grind

/-! ### Reglas con azar: basta la probabilidad de cada noche -/
def ind (b : Bool) : K := if b then 1 else 0
/-- `m` reglas sin azar `F i` con pesos `w i`: su pago medio es el de la probabilidad por noche. -/
theorem mezcla_por_noche (c : K) (m : Nat) (w : Nat → K) (F : Nat → Nat → Bool) (d : Nat) :
    suma (fun i => w i * util c (fun t => ind (F i t)) d) m
      = util c (fun t => suma (fun i => w i * ind (F i t)) m) d := by
  have fub : ∀ n, suma (fun t => suma (fun i => w i * ind (F i t)) m) n
      = suma (fun i => w i * suma (fun t => ind (F i t)) n) m := by
    intro n
    induction n with
    | zero => simp only [suma]; rw [suma_cero (fun i _ => by grind)]
    | succ n ih =>
      simp only [suma]; rw [ih, ← suma_add]
      exact suma_congr (fun i _ => by grind)
  simp only [util]; rw [fub d, ← suma_mul]
  have : ∀ a b : K, a - b = a + (-1) * b := by intro a b; grind
  rw [this, ← suma_mul, ← suma_add]
  exact suma_congr (fun i _ => by grind)
theorem mezcla_es_regla (N m : Nat) (w : Nat → K) (F : Nat → Nat → Bool) (hw : Sorteo m w) :
    Regla N (fun t => suma (fun i => w i * ind (F i t)) m) := by
  intro t _
  have b : ∀ i, (0 : K) ≤ ind (F i t) ∧ ind (F i t) ≤ (1 : K) := by
    intro i; simp only [ind]; split <;> grind
  constructor
  · exact suma_nonneg (fun i hi => OrderedRing.mul_nonneg (hw.1 i hi) (b i).1)
  · have := suma_le (n := m) (f := fun i => w i * ind (F i t)) (g := w) (fun i hi => by
      have := OrderedRing.mul_nonneg (hw.1 i hi) (show 0 ≤ 1 - ind (F i t) by have := (b i).2; grind)
      grind)
    have := hw.2
    grind

/-! ## Estrategias óptimas. `r` es `1/(1+c)` -/
/-- Alumno: alarma la noche `t` con probabilidad `r^(N-1-t)`. -/
def pOpt (r : K) (N t : Nat) : K := r ^ (N - 1 - t)
/-- Profesor: `c·r^(t+1)` cada día, y lo que queda, `r^(N-1)`, el último. -/
def qOpt (c r : K) (N t : Nat) : K := if t + 1 = N then r ^ t else c * r ^ (t + 1)

theorem r_pos {c r : K} (hc : 0 ≤ c) (hr : r * (1 + c) = 1) : 0 < r := by
  apply Classical.byContradiction; intro h
  have := OrderedRing.mul_nonneg (show 0 ≤ -r by grind) (show 0 ≤ 1 + c by grind)
  grind
theorem r_le {c r : K} (hc : 0 ≤ c) (hr : r * (1 + c) = 1) : r ≤ 1 := by
  have := OrderedRing.mul_nonneg (show 0 ≤ r by have := r_pos hc hr; grind) hc; grind
theorem r_lt {c r : K} (hc : 0 < c) (hr : r * (1 + c) = 1) : r < 1 := by
  have := OrderedRing.mul_pos (r_pos (by grind) hr) hc; grind
theorem pot_pos {r : K} (h : 0 < r) (n : Nat) : 0 < r ^ n := by
  induction n with
  | zero => grind
  | succ n ih => have := OrderedRing.mul_pos ih h; grind
theorem pot_le {r : K} (h : 0 < r) (h1 : r ≤ 1) (n : Nat) : r ^ n ≤ 1 := by
  induction n with
  | zero => grind
  | succ n ih =>
    have := OrderedRing.mul_nonneg (show 0 ≤ r ^ n by have := pot_pos h n; grind) (show 0 ≤ 1 - r by grind)
    rw [Semiring.pow_succ]; generalize r ^ n = x at *; grind
theorem pot_lt {r : K} (h : 0 < r) (h1 : r < 1) (n : Nat) (hn : 0 < n) : r ^ n < 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have := OrderedRing.mul_pos (pot_pos h m) (show 0 < 1 - r by grind)
  have := pot_le h (by grind) m
  rw [Semiring.pow_succ]; generalize r ^ m = x at *; grind

theorem pOpt_regla {c r : K} (hc : 0 ≤ c) (hr : r * (1 + c) = 1) (N : Nat) : Regla N (pOpt r N) :=
  fun _ _ => ⟨by have := pot_pos (r_pos hc hr); unfold pOpt; grind, pot_le (r_pos hc hr) (r_le hc hr) _⟩
theorem pOpt_paso {c r : K} (hr : r * (1 + c) = 1) {N t : Nat} (h : t + 1 < N) :
    pOpt r N (t + 1) = (1 + c) * pOpt r N t := by
  unfold pOpt
  have : N - 1 - t = (N - 1 - (t + 1)) + 1 := by omega
  rw [this]; grind

/-- **Punto 2.** La regla `pOpt` gana exactamente `r^(N-1)` sea cual sea el día. -/
theorem punto2 {c r : K} (hr : r * (1 + c) = 1) {N : Nat} :
    ∀ d, d < N → util c (pOpt r N) d = r ^ (N - 1) := by
  intro d
  induction d with
  | zero => intro _; simp only [util, suma, pOpt]; grind
  | succ d ih =>
    intro h
    have h1 := ih (by omega)
    have h2 := pOpt_paso hr h
    simp only [util, suma] at h1 ⊢; grind

theorem qOpt_suma {c r : K} (hr : r * (1 + c) = 1) {N n : Nat} (h : n < N) : suma (qOpt c r N) n = 1 - r ^ n := by
  induction n with
  | zero => simp only [suma]; grind
  | succ n ih =>
    simp only [suma, qOpt]; rw [ih (by omega), if_neg (by omega)]; grind
theorem qOpt_total {c r : K} (hr : r * (1 + c) = 1) {N : Nat} (hN : 0 < N) : suma (qOpt c r N) N = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  simp only [suma]; rw [qOpt_suma hr (by omega)]; simp only [qOpt, if_true]; grind
theorem qOpt_sorteo {c r : K} (hc : 0 ≤ c) (hr : r * (1 + c) = 1) {N : Nat} (hN : 0 < N) : Sorteo N (qOpt c r N) := by
  refine ⟨fun d _ => ?_, qOpt_total hr hN⟩
  have hp := fun n => pot_pos (r_pos hc hr) n
  simp only [qOpt]; split
  · have := hp d; grind
  · exact OrderedRing.mul_nonneg hc (by have := hp (d+1); grind)
/-- Frente a `qOpt c' r'`, avisar antes de la última noche vale `(c'-c)·r'^(t+1)`; la última, `r'^(N-1)`. -/
theorem qOpt_ganancia {c c' r' : K} (hr : r' * (1 + c') = 1) {N t : Nat} (ht : t < N) :
    ganancia c N (qOpt c' r' N) t = if t + 1 = N then r' ^ (N - 1) else (c' - c) * r' ^ (t + 1) := by
  unfold ganancia
  rw [qOpt_total hr (by omega)]
  split
  · rename_i e
    rw [e, qOpt_total hr (by omega)]; simp only [qOpt, e, if_true]
    have : t = N - 1 := by omega
    subst this; grind
  · rename_i e
    rw [qOpt_suma hr (by omega)]; simp only [qOpt, e, if_false]; grind

/-- Contra `qOpt`, toda regla gana exactamente `r^(N-1)` por su probabilidad de avisar la última noche. -/
theorem contra_qOpt {c r : K} (hr : r * (1 + c) = 1) {N : Nat} (hN : 0 < N) (p : Nat → K) :
    pagoMedio c N p (qOpt c r N) = p (N - 1) * r ^ (N - 1) := by
  rw [pagoMedio_eq, suma_una (t := N - 1) (by omega)]
  · rw [qOpt_ganancia hr (by omega), if_pos (by omega)]
  · intro i hi hne; rw [qOpt_ganancia hr hi, if_neg (by omega)]; grind
/-- **Punto 1.** Contra el sorteo `qOpt`, ninguna regla, con azar o sin él, gana más de `r^(N-1)`. -/
theorem punto1 {c r : K} (hc : 0 ≤ c) (hr : r * (1 + c) = 1) {N : Nat} (hN : 0 < N) (p : Nat → K) (hp : Regla N p) :
    pagoMedio c N p (qOpt c r N) ≤ r ^ (N - 1) := by
  rw [contra_qOpt hr hN]
  have h := pot_pos (r_pos hc hr) (N - 1)
  have := OrderedRing.mul_nonneg (show 0 ≤ 1 - p (N - 1) by have := (hp (N - 1) (by omega)).2; grind)
    (show 0 ≤ r ^ (N - 1) by grind)
  grind

/-- `(1+c)⁻¹` cumple la ecuación de `r`. -/
theorem inv_ok {c : K} (hc : 0 ≤ c) : (1 + c)⁻¹ * (1 + c) = 1 := by
  have : (1 + c) ≠ 0 := by intro h; grind
  have := Field.mul_inv_cancel this
  grind
/-- **Valor del juego A:** `((1+c)⁻¹)^(N-1)`, para todo `N ≥ 1` y todo `c ≥ 0`. -/
theorem valor_juego_A {c : K} (hc : 0 ≤ c) {N : Nat} (hN : 0 < N) :
    (∃ p, Regla N p ∧ ∀ d, d < N → util c p d = ((1 + c)⁻¹) ^ (N - 1)) ∧
    (∃ q, Sorteo N q ∧ ∀ p, Regla N p → pagoMedio c N p q ≤ ((1 + c)⁻¹) ^ (N - 1)) :=
  ⟨⟨_, pOpt_regla hc (inv_ok hc) N, punto2 (inv_ok hc)⟩, ⟨_, qOpt_sorteo hc (inv_ok hc) hN, punto1 hc (inv_ok hc) hN⟩⟩

/-! ## Punto 3: unicidad, con `c > 0` -/
/-- Si una regla garantiza el valor todos los días, es `pOpt`. -/
theorem punto3_alumno {c r : K} (hc : 0 < c) (hr : r * (1 + c) = 1) {N : Nat} (p : Nat → K) (hp : Regla N p)
    (h : ∀ d, d < N → r ^ (N - 1) ≤ util c p d) : ∀ t, t < N → p t = pOpt r N t := by
  have baja : ∀ d, d ≤ N → ∀ t, t < d → pOpt r N t ≤ p t := by
    intro d
    induction d with
    | zero => intro _ t ht; omega
    | succ d ih =>
      intro hd t ht
      by_cases e : t = d
      · subst e
        have h1 := h t (by omega)
        have h2 := punto2 hr t (show t < N by omega)
        have h3 := suma_le (ih (by omega))
        have h4 := OrderedRing.mul_nonneg (show 0 ≤ c by grind) (show 0 ≤ suma p t - suma (pOpt r N) t by grind)
        simp only [util] at h1 h2; grind
      · exact ih (by omega) t (by omega)
  intro t ht
  have hN : N - 1 < N := by omega
  have ult : p (N - 1) = pOpt r N (N - 1) := by
    have h1 := baja N (Nat.le_refl _) (N - 1) hN
    have h2 := (hp (N - 1) hN).2
    have h3 : pOpt r N (N - 1) = 1 := by unfold pOpt; rw [Nat.sub_self]; grind
    grind
  by_cases e : t = N - 1
  · subst e; exact ult
  · have h1 := h (N - 1) hN
    have h2 := punto2 hr (N - 1) hN
    simp only [util] at h1 h2
    have hs : suma p (N - 1) ≤ suma (pOpt r N) (N - 1) := by
      apply Classical.byContradiction; intro hn
      have := OrderedRing.mul_pos hc (show 0 < suma p (N - 1) - suma (pOpt r N) (N - 1) by grind)
      grind
    exact (suma_igual (fun i hi => baja N (Nat.le_refl _) i (by omega)) hs t (by omega)).symm

/-- Si `p` cambia en una sola noche, el pago medio cambia en `δ · ganancia`. -/
theorem cambiar_una (c δ : K) (N : Nat) (p q : Nat → K) {t : Nat} (ht : t < N) :
    pagoMedio c N (fun i => p i + (if i = t then δ else 0)) q = pagoMedio c N p q + δ * ganancia c N q t := by
  rw [pagoMedio_eq, pagoMedio_eq]
  have : suma (fun i => (if i = t then δ else 0) * ganancia c N q i) N = δ * ganancia c N q t := by
    rw [suma_una ht (fun i _ hne => by simp only [hne, if_false]; grind)]; simp only [if_true]
  rw [← this, ← suma_add]
  exact suma_congr (fun i _ => by grind)

/-- Si un sorteo impide ganar más que el valor, es `qOpt`. -/
theorem punto3_profesor {c r : K} (hc : 0 < c) (hr : r * (1 + c) = 1) {N : Nat} (q : Nat → K) (hq : Sorteo N q)
    (h : ∀ p, Regla N p → pagoMedio c N p q ≤ r ^ (N - 1)) : ∀ d, d < N → q d = qOpt c r N d := by
  have hc' : 0 ≤ c := by grind
  have hR := pOpt_regla hc' hr N
  have base : pagoMedio c N (pOpt r N) q = r ^ (N - 1) := by
    unfold pagoMedio
    rw [suma_congr (g := fun d => r ^ (N - 1) * q d) (fun d hd => by rw [punto2 hr d hd]; grind), suma_mul, hq.2]; grind
  have g0 : ∀ t, t + 1 < N → ganancia c N q t = 0 := by
    intro t ht
    have pos : 0 < pOpt r N t := pot_pos (r_pos hc' hr) _
    have lt : pOpt r N t < 1 := pot_lt (r_pos hc' hr) (r_lt hc hr) _ (by omega)
    have var : ∀ δ, 0 ≤ pOpt r N t + δ → pOpt r N t + δ ≤ 1 → δ * ganancia c N q t ≤ 0 := by
      intro δ h1 h2
      have := h (fun i => pOpt r N i + (if i = t then δ else 0)) (fun i hi => by
        by_cases e : i = t
        · subst e; simp only [if_true]; exact ⟨h1, h2⟩
        · simp only [e, if_false]; have := hR i hi; grind)
      rw [cambiar_una c δ N _ q (by omega), base] at this; grind
    have v1 := var (1 - pOpt r N t) (by grind) (by grind)
    have v2 := var (- pOpt r N t) (by grind) (by grind)
    apply Classical.byContradiction; intro hne
    have : ganancia c N q t < 0 ∨ 0 < ganancia c N q t := by grind
    rcases this with hneg | hpos
    · have := OrderedRing.mul_pos pos (show 0 < -ganancia c N q t by grind); grind
    · have := OrderedRing.mul_pos (show 0 < 1 - pOpt r N t by grind) hpos; grind
  have ac : ∀ n, n < N → suma q n = 1 - r ^ n := by
    intro n
    induction n with
    | zero => intro _; simp only [suma]; grind
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := g0 n hn
      simp only [ganancia, hq.2, suma] at h2 ⊢
      -- (1+c)·(1 - suma (n+1)) = 1 - suma n
      have h3 : (1 + c) * (1 - (suma q n + q n)) = r ^ n := by grind
      have h4 : r * ((1 + c) * (1 - (suma q n + q n))) = r * r ^ n := by rw [h3]
      grind
  intro d hd
  by_cases e : d + 1 = N
  · have h1 := ac d hd
    have h2 := hq.2
    rw [← e] at h2; simp only [suma] at h2
    simp only [qOpt, e, if_true]; grind
  · have h1 := ac d hd
    have h2 := ac (d + 1) (by omega)
    simp only [suma] at h2
    simp only [qOpt, e, if_false]; grind

/-! ## Punto 5: sin azar, lo mejor es `max(0, 1-(N-1)c)` -/
/-- Avisar todas las noches garantiza `1-(N-1)c`; no avisar nunca, `0`. -/
theorem punto5_alcanza {c : K} (hc : 0 ≤ c) {N d : Nat} (hd : d < N) :
    1 - ((N - 1 : Nat) : K) * c ≤ util c (fun _ => (1 : K)) d ∧ util c (fun _ => (0 : K)) d = 0 := by
  have s1 : ∀ n, suma (fun _ => (1 : K)) n = (n : K) := by
    intro n
    induction n with
    | zero => simp only [suma]; grind
    | succ n ih => simp only [suma, ih]; grind
  have cast : ∀ k : Nat, (0 : K) ≤ (k : K) := by
    intro k; rw [← s1 k]; exact suma_nonneg (fun _ _ => by grind)
  constructor
  · obtain ⟨k, hk⟩ : ∃ k, N - 1 = d + k := ⟨N - 1 - d, by omega⟩
    have h1 := OrderedRing.mul_nonneg (cast k) hc
    simp only [util, s1, hk]
    have : ((d + k : Nat) : K) = (d : K) + (k : K) := by grind
    rw [this]; grind
  · simp only [util]; rw [suma_cero (fun _ _ => rfl)]; grind
/-- Ninguna regla sin azar garantiza más: algún día gana `≤ 0` o `≤ 1-(N-1)c`. -/
theorem punto5_cota {c : K} (hc : 0 ≤ c) {N : Nat} (hN : 0 < N) (f : Nat → Bool) :
    ∃ d, d < N ∧ (util c (fun t => ind (f t)) d ≤ 0 ∨ util c (fun t => ind (f t)) d ≤ 1 - ((N - 1 : Nat) : K) * c) := by
  by_cases h : ∀ t, t < N → f t = true
  · refine ⟨N - 1, by omega, Or.inr ?_⟩
    have := (punto5_alcanza hc (show N - 1 < N by omega)).1
    have e : util c (fun t => (ind (f t) : K)) (N - 1) = util c (fun _ => (1 : K)) (N - 1) := by
      simp only [util]
      rw [suma_congr (g := fun _ => (1 : K)) (fun i hi => by simp only [h i (by omega), ind, if_true]), h (N - 1) (by omega)]
      simp only [ind, if_true]
    have s1 : ∀ n, suma (fun _ => (1 : K)) n = (n : K) := by
      intro n
      induction n with
      | zero => simp only [suma]; grind
      | succ n ih => simp only [suma, ih]; grind
    rw [e]; simp only [util, s1]; grind
  · obtain ⟨t, ht, hf⟩ : ∃ t, t < N ∧ f t = false := by
      apply Classical.byContradiction; intro hn; apply h; intro t ht
      cases e : f t
      · exact absurd ⟨t, ht, e⟩ hn
      · rfl
    refine ⟨t, ht, Or.inl ?_⟩
    have h1 : (0 : K) ≤ suma (fun t => ind (f t)) t := suma_nonneg (fun i _ => by simp only [ind]; split <;> grind)
    have h2 := OrderedRing.mul_nonneg hc h1
    simp only [util, hf, ind] at h2 ⊢; grind

/-! ## Respuesta óptima del alumno -/
def MejorAlumno (c : K) (N : Nat) (p q : Nat → K) : Prop :=
  Regla N p ∧ ∀ p', Regla N p' → pagoMedio c N p' q ≤ pagoMedio c N p q
/-- En una respuesta óptima se avisa seguro donde conviene y nunca donde no conviene. -/
theorem mejor_signo {c : K} {N : Nat} {p q : Nat → K} (h : MejorAlumno c N p q) {t : Nat} (ht : t < N) :
    (0 < ganancia c N q t → p t = 1) ∧ (ganancia c N q t < 0 → p t = 0) := by
  have hb := h.1 t ht
  have var : ∀ δ, 0 ≤ p t + δ → p t + δ ≤ 1 → δ * ganancia c N q t ≤ 0 := by
    intro δ h1 h2
    have := h.2 (fun i => p i + (if i = t then δ else 0)) (fun i hi => by
      by_cases e : i = t
      · subst e; simp only [if_true]; exact ⟨h1, h2⟩
      · simp only [e, if_false]; have := h.1 i hi; grind)
    rw [cambiar_una c δ N _ q ht] at this; grind
  constructor
  · intro hg
    apply Classical.byContradiction; intro hne
    have := OrderedRing.mul_pos (show 0 < 1 - p t by grind) hg
    have := var (1 - p t) (by grind) (by grind); grind
  · intro hg
    apply Classical.byContradiction; intro hne
    have := OrderedRing.mul_pos (show 0 < p t by grind) (show 0 < -ganancia c N q t by grind)
    have := var (- p t) (by grind) (by grind); grind

/-! ## Punto 4, juego B: el profesor solo quiere sorprender y no se compromete -/
/-- Equilibrio de Nash: cada uno responde lo mejor posible al otro. El profesor minimiza la no sorpresa. -/
def EquilibrioB (c : K) (N : Nat) (p q : Nat → K) : Prop :=
  MejorAlumno c N p q ∧ Sorteo N q ∧ ∀ q', Sorteo N q' → noSorpresa N p q ≤ noSorpresa N p q'

theorem ultimo_dia_posible {N : Nat} {q : Nat → K} (hq : Sorteo N q) :
    ∃ m, m < N ∧ 0 < q m ∧ suma q (m + 1) = suma q N := by
  have key : ∀ n, n ≤ N → 0 < suma q n → ∃ m, m < n ∧ 0 < q m ∧ suma q (m + 1) = suma q n := by
    intro n
    induction n with
    | zero => intro _ h; simp only [suma] at h; grind
    | succ n ih =>
      intro hn h
      have h0 := hq.1 n (by omega)
      by_cases e : q n = 0
      · simp only [suma, e] at h
        obtain ⟨m, hm, h1, h2⟩ := ih (by omega) (by grind)
        exact ⟨m, by omega, h1, by rw [h2]; simp only [suma, e]; grind⟩
      · exact ⟨n, by omega, by grind, rfl⟩
  exact key N (Nat.le_refl _) (by rw [hq.2]; grind)

/-- **Juego B.** En todo equilibrio el alumno avisa todas las noches y la no sorpresa es 1: no hay sorpresa. -/
theorem juegoB {c : K} {N : Nat} {p q : Nat → K} (h : EquilibrioB c N p q) :
    (∀ t, t < N → p t = 1) ∧ noSorpresa N p q = 1 := by
  obtain ⟨hA, hq, hP⟩ := h
  obtain ⟨m, hm, hqm, hs⟩ := ultimo_dia_posible hq
  have hpm : p m = 1 := (mejor_signo hA hm).1 (by unfold ganancia; rw [hs]; grind)
  -- como `p ≤ 1`, la no sorpresa es ≤ 1; poner el examen seguro el día `t` da `p t`
  have puro : ∀ t, t < N → noSorpresa N p q ≤ p t := by
    intro t ht
    have s : Sorteo N (fun i => if i = t then (1 : K) else 0) := by
      refine ⟨fun i _ => by simp only []; split <;> grind, ?_⟩
      rw [suma_una ht (fun i _ hne => by simp only [hne, if_false])]; simp only [if_true]
    have := hP _ s
    have e : noSorpresa N p (fun i => if i = t then (1 : K) else 0) = p t := by
      unfold noSorpresa
      rw [suma_una ht (fun i _ hne => by simp only [hne, if_false]; grind)]; simp only [if_true]; grind
    rw [e] at this; exact this
  -- cada término `q d * p d ≥ q d * v`, con igualdad total
  have h1 : suma (fun d => noSorpresa N p q * q d) N = noSorpresa N p q := by rw [suma_mul, hq.2]; grind
  have h2 := suma_igual (n := N) (f := fun d => noSorpresa N p q * q d) (g := fun d => q d * p d)
    (fun d hd => by
      have := OrderedRing.mul_nonneg (hq.1 d hd) (show 0 ≤ p d - noSorpresa N p q by have := puro d hd; grind)
      grind) (by rw [h1]; unfold noSorpresa; grind) m hm
  have hv : noSorpresa N p q = 1 := by
    apply Classical.byContradiction; intro hne
    have hle := puro m hm
    have := OrderedRing.mul_pos hqm (show 0 < 1 - noSorpresa N p q by grind)
    simp only [hpm] at h2; grind
  exact ⟨fun t ht => by have := puro t ht; have := (hA.1 t ht).2; grind, hv⟩

/-- El equilibrio de B existe: avisar siempre, contra el sorteo `qOpt`. -/
theorem juegoB_existe {c r : K} (hc : 0 ≤ c) (hr : r * (1 + c) = 1) {N : Nat} (hN : 0 < N) :
    EquilibrioB c N (fun _ => 1) (qOpt c r N) := by
  have hq := qOpt_sorteo hc hr hN
  refine ⟨⟨fun _ _ => by grind, fun p' hp' => ?_⟩, hq, fun q' hq' => ?_⟩
  · have := punto1 hc hr hN p' hp'
    rw [contra_qOpt hr hN (fun _ => 1)]; grind
  · have e : ∀ q : Nat → K, noSorpresa N (fun _ => 1) q = suma q N := by
      intro q; exact suma_congr (fun i _ => by grind)
    rw [e, e, hq.2, hq'.2]; grind

/-! ## Punto 4, juego C: el profesor anuncia en público su sorteo y lo cumple -/
/-- **Juego C, cota.** Sea cual sea el sorteo anunciado, si el alumno responde lo mejor posible,
la no sorpresa es al menos `r^(N-1)`. -/
theorem juegoC_cota {c r : K} (hc : 0 ≤ c) (hr : r * (1 + c) = 1) {N : Nat} {p q : Nat → K}
    (hq : Sorteo N q) (h : MejorAlumno c N p q) : r ^ (N - 1) ≤ noSorpresa N p q := by
  have h1 := h.2 _ (pOpt_regla hc hr N)
  have base : pagoMedio c N (pOpt r N) q = r ^ (N - 1) := by
    unfold pagoMedio
    rw [suma_congr (g := fun d => r ^ (N - 1) * q d) (fun d hd => by rw [punto2 hr d hd]; grind), suma_mul, hq.2]; grind
  have h2 : pagoMedio c N p q ≤ noSorpresa N p q := suma_le (fun d hd => by
    have := OrderedRing.mul_nonneg (hq.1 d hd)
      (OrderedRing.mul_nonneg hc (suma_nonneg (f := p) (n := d) (fun i hi => (h.1 i (by omega)).1)))
    simp only [util]; grind)
  grind

/-- La regla que avisa solo la última noche. -/
def soloUltima (N t : Nat) : K := if t + 1 = N then 1 else 0
theorem noSorpresa_ultima {N : Nat} (hN : 0 < N) {p q : Nat → K} (h : ∀ t, t + 1 < N → p t = 0) (h1 : p (N - 1) = 1) :
    noSorpresa N p q = q (N - 1) := by
  unfold noSorpresa
  rw [suma_una (t := N - 1) (by omega) (fun i hi hne => by rw [h i (by omega)]; grind), h1]; grind

/-- **Juego C, se alcanza** con `qOpt` si el alumno, cuando le da igual, no avisa. -/
theorem juegoC_alcanza {c r : K} (hc : 0 ≤ c) (hr : r * (1 + c) = 1) {N : Nat} (hN : 0 < N) :
    MejorAlumno c N (soloUltima N) (qOpt c r N) ∧ noSorpresa N (soloUltima N) (qOpt c r N) = r ^ (N - 1) := by
  have hu : (soloUltima N (N - 1) : K) = 1 := by unfold soloUltima; rw [if_pos (by omega)]
  refine ⟨⟨fun t _ => by unfold soloUltima; split <;> grind, fun p' hp' => ?_⟩, ?_⟩
  · have := punto1 hc hr hN p' hp'
    rw [contra_qOpt hr hN (soloUltima N), hu]; grind
  · rw [noSorpresa_ultima hN (fun t ht => by unfold soloUltima; rw [if_neg (by omega)]) hu]
    unfold qOpt; rw [if_pos (by omega)]

/-- **Variante V3 y empates.** Si el profesor sortea como si el costo fuera `c' < c`, el alumno tiene una sola
respuesta óptima y la no sorpresa es exactamente `r'^(N-1)`, con `r' = 1/(1+c')`. -/
theorem juegoC_sin_empates {c c' r' : K} (hc' : 0 ≤ c') (hlt : c' < c) (hr : r' * (1 + c') = 1) {N : Nat} (hN : 0 < N)
    {p : Nat → K} (h : MejorAlumno c N p (qOpt c' r' N)) :
    (∀ t, t < N → p t = soloUltima N t) ∧ noSorpresa N p (qOpt c' r' N) = r' ^ (N - 1) := by
  have hp := fun n => pot_pos (r_pos hc' hr) n
  have a : ∀ t, t + 1 < N → p t = 0 := by
    intro t ht
    apply (mejor_signo h (show t < N by omega)).2
    rw [qOpt_ganancia hr (by omega), if_neg (by omega)]
    have := OrderedRing.mul_pos (show 0 < c - c' by grind) (hp (t + 1)); grind
  have b : p (N - 1) = 1 := by
    apply (mejor_signo h (show N - 1 < N by omega)).1
    rw [qOpt_ganancia hr (by omega), if_pos (by omega)]; exact hp _
  refine ⟨fun t ht => ?_, ?_⟩
  · unfold soloUltima
    by_cases e : t + 1 = N
    · have : t = N - 1 := by omega
      rw [if_pos e, this, b]
    · rw [if_neg e, a t (by omega)]
  · rw [noSorpresa_ultima hN a b]; unfold qOpt; rw [if_pos (by omega)]

theorem pot_dif {r r' : K} (h0 : 0 < r) (h1 : r ≤ r') (h2 : r' ≤ 1) (n : Nat) : r' ^ n - r ^ n ≤ (n : K) * (r' - r) := by
  induction n with
  | zero => grind
  | succ n ih =>
    have a := pot_le (show 0 < r' by grind) h2 n
    have a' := pot_pos (show 0 < r' by grind) n
    have b := OrderedRing.mul_nonneg (show 0 ≤ 1 - r' ^ n by grind) (show 0 ≤ r' - r by grind)
    have hd : 0 ≤ r' ^ n - r ^ n := by
      clear ih a a' b
      induction n with
      | zero => grind
      | succ n ih =>
        have x := OrderedRing.mul_nonneg ih (show 0 ≤ r' by grind)
        have y := OrderedRing.mul_nonneg (show 0 ≤ r ^ n by have := pot_pos h0 n; grind) (show 0 ≤ r' - r by grind)
        rw [Semiring.pow_succ, Semiring.pow_succ]; generalize r ^ n = u at *; generalize r' ^ n = v at *; grind
    have e := OrderedRing.mul_nonneg hd (show 0 ≤ 1 - r by grind)
    have : ((n + 1 : Nat) : K) = (n : K) + 1 := by grind
    rw [this, Semiring.pow_succ, Semiring.pow_succ]; generalize r ^ n = u at *; generalize r' ^ n = v at *
    generalize (n : K) = m at *; grind

theorem inv_pos {x : K} (h : 0 < x) : 0 < x⁻¹ ∧ x * x⁻¹ = 1 := by
  have e := Field.mul_inv_cancel (show x ≠ 0 by intro h'; rw [h'] at h; exact absurd h (by grind))
  refine ⟨?_, e⟩
  apply Classical.byContradiction; intro hn
  have := OrderedRing.mul_nonneg (show 0 ≤ x by grind) (show 0 ≤ -x⁻¹ by grind)
  generalize x⁻¹ = y at *; grind
theorem cast_nonneg (k : Nat) : (0 : K) ≤ (k : K) := by
  induction k with
  | zero => grind
  | succ k ih => grind
/-- Hay un paso `δ > 0` tan pequeño como haga falta. -/
theorem paso_pequeno {r ε : K} (hr1 : r < 1) (hε : 0 < ε) (n : Nat) :
    ∃ δ : K, 0 < δ ∧ r + δ ≤ 1 ∧ (n : K) * δ < ε := by
  have hn := cast_nonneg (K := K) n
  generalize (n : K) = m at *
  obtain ⟨hi, e⟩ := inv_pos (show 0 < m + 1 by grind)
  generalize (m + 1)⁻¹ = y at *
  have hδ := OrderedRing.mul_pos hε hi
  have e2 : m * (ε * y) = ε - ε * y := by grind
  by_cases hle : r + ε * y ≤ 1
  · exact ⟨_, hδ, hle, by rw [e2]; generalize ε * y = z at *; grind⟩
  · refine ⟨1 - r, by grind, by grind, ?_⟩
    have := OrderedRing.mul_nonneg hn (show 0 ≤ ε * y - (1 - r) by generalize ε * y = z at *; grind)
    have e3 : m * (ε * y - (1 - r)) = m * (ε * y) - m * (1 - r) := by grind
    rw [e3, e2] at this
    generalize ε * y = z at *; generalize m * (1 - r) = u at *; grind
/-- Todo `r'` entre `r` y 1 corresponde a un costo menor. -/
theorem costo_de {c r r' : K} (hc : 0 < c) (hr : r * (1 + c) = 1) (h0 : 0 < r) (h1 : r < r') (h2 : r' ≤ 1) :
    ∃ c', 0 ≤ c' ∧ c' < c ∧ r' * (1 + c') = 1 := by
  obtain ⟨hi, e⟩ := inv_pos (show 0 < r' by grind)
  generalize r'⁻¹ = y at *
  refine ⟨y - 1, ?_, ?_, ?_⟩
  · have := OrderedRing.mul_nonneg (show 0 ≤ 1 - r' by grind) (show 0 ≤ y by grind)
    have e3 : (1 - r') * y = y - 1 := by grind
    rw [e3] at this; exact this
  · have a := OrderedRing.mul_pos hi (OrderedRing.mul_pos (show 0 < r' - r by grind) (show 0 < 1 + c by grind))
    have e3 : y * ((r' - r) * (1 + c)) = (1 + c) - y := by grind
    rw [e3] at a; grind
  · grind

/-- **Juego C sin depender de los empates** (`c > 0`): para todo `ε > 0` hay un sorteo con el que TODA respuesta
óptima deja la no sorpresa por debajo de `r^(N-1) + ε`. -/
theorem juegoC_infimo {c r ε : K} (hc : 0 < c) (hr : r * (1 + c) = 1) (hε : 0 < ε) {N : Nat} (hN : 0 < N) :
    ∃ q, Sorteo N q ∧ ∀ p, MejorAlumno c N p q → noSorpresa N p q < r ^ (N - 1) + ε := by
  have hr0 := r_pos (show 0 ≤ c by grind) hr
  obtain ⟨δ, hδ, h1, h2⟩ := paso_pequeno (r_lt hc hr) hε (N - 1)
  obtain ⟨c', hc', hlt, hr'⟩ := costo_de hc hr hr0 (show r < r + δ by grind) h1
  refine ⟨_, qOpt_sorteo hc' hr' hN, fun p hp => ?_⟩
  rw [(juegoC_sin_empates hc' hlt hr' hN hp).2]
  have a := pot_dif hr0 (show r ≤ r + δ by grind) h1 (N - 1)
  have e : r + δ - r = δ := by grind
  rw [e] at a
  generalize ((N - 1 : Nat) : K) * δ = z at *
  generalize (r + δ) ^ (N - 1) = u at *; generalize r ^ (N - 1) = v at *; grind

/-! ## Variante V2: si puede no haber examen, el valor es 0 -/
theorem variante_V2 {c : K} (hc : 0 ≤ c) {N : Nat} :
    (∀ p, Regla N p → 0 - c * suma p N ≤ 0) ∧ (∀ d, util c (fun _ => (0 : K)) d = 0) ∧ 0 - c * suma (fun _ => (0 : K)) N = 0 := by
  refine ⟨fun p hp => ?_, fun d => ?_, ?_⟩
  · have := OrderedRing.mul_nonneg hc (suma_nonneg (fun i hi => (hp i hi).1)); grind
  · simp only [util]; rw [suma_cero (fun _ _ => rfl)]; grind
  · rw [suma_cero (fun _ _ => rfl)]; grind
/-! ## J4: qué pasa si se quita cada hipótesis (contraejemplos a los teoremas de arriba) -/
/-- **El valor de A no es la probabilidad de sorpresa.** Con las estrategias óptimas la no sorpresa es `r^N·(1+N·c)`. -/
theorem noSorpresa_en_A {c r : K} (hr : r * (1 + c) = 1) {N : Nat} (hN : 0 < N) :
    noSorpresa N (pOpt r N) (qOpt c r N) = r ^ N * (1 + (N : K) * c) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have parte : ∀ n, n ≤ m → suma (fun d => qOpt c r (m + 1) d * pOpt r (m + 1) d) n = (n : K) * (c * r ^ (m + 1)) := by
    intro n
    induction n with
    | zero => intro _; simp only [suma]; grind
    | succ n ih =>
      intro h
      simp only [suma]; rw [ih (by omega)]
      simp only [qOpt, pOpt]; rw [if_neg (by omega)]
      have e : r ^ (m + 1) = r ^ (n + 1) * r ^ (m + 1 - 1 - n) := by rw [← Semiring.pow_add]; congr 1; omega
      have e2 : ((n + 1 : Nat) : K) = (n : K) + 1 := by grind
      rw [e2, e]; generalize r ^ (n + 1) = x; generalize r ^ (m + 1 - 1 - n) = y; generalize (n : K) = z; grind
  unfold noSorpresa
  simp only [suma]; rw [parte m (Nat.le_refl _)]
  simp only [qOpt, pOpt, if_true]
  have e0 : m + 1 - 1 - m = 0 := by omega
  have e2 : ((m + 1 : Nat) : K) = (m : K) + 1 := by grind
  have e3 : r ^ m = r ^ (m + 1) * (1 + c) := by rw [Semiring.pow_succ]; generalize r ^ m = x; grind
  rw [e0, e2, e3]; generalize r ^ (m + 1) = x; generalize (m : K) = z; grind

/-- **Sin último día no hay juego B.** Con días sin fin y `c > 0` hay un sorteo sobre todos los naturales
(sus sumas parciales son `1 - s^n`) con el que avisar cualquier noche hace perder: el alumno no avisa nunca. -/
theorem sin_ultimo_dia {c : K} (hc : 0 < c) :
    ∃ (s : K) (q : Nat → K), 0 < s ∧ s < 1 ∧ (∀ d, 0 < q d) ∧ (∀ n, suma q n = 1 - s ^ n) ∧
      ∀ t, q t - c * (1 - suma q (t + 1)) < 0 := by
  -- s = 1/(1+c/2)
  obtain ⟨hi, hi2⟩ := inv_pos (show (0 : K) < 2 by grind)
  have hh : 0 < c * (2 : K)⁻¹ := OrderedRing.mul_pos hc hi
  have hlt : c * (2 : K)⁻¹ < c := by
    have : c * (2 : K)⁻¹ + c * (2 : K)⁻¹ = c := by grind
    generalize c * (2 : K)⁻¹ = h at *; grind
  generalize c * (2 : K)⁻¹ = h at *
  obtain ⟨h1, h2⟩ := inv_pos (show 0 < 1 + h by grind)
  have hs : (1 + h)⁻¹ < 1 := r_lt hh (by grind)
  generalize (1 + h)⁻¹ = s at *
  have hsum : ∀ n, suma (fun d => (1 - s) * s ^ d) n = 1 - s ^ n := by
    intro n
    induction n with
    | zero => simp only [suma]; grind
    | succ n ih => simp only [suma]; rw [ih, Semiring.pow_succ]; generalize s ^ n = x; grind
  refine ⟨s, fun d => (1 - s) * s ^ d, h1, hs, fun d => OrderedRing.mul_pos (by grind) (pot_pos h1 d), hsum, fun t => ?_⟩
  rw [hsum]
  have a := OrderedRing.mul_pos (show 0 < c - h by grind) (pot_pos h1 (t + 1))
  have e : (1 - s) * s ^ t = h * s ^ (t + 1) := by rw [Semiring.pow_succ]; generalize s ^ t = x; grind
  have e2 : (1 - s) * s ^ t - c * (1 - (1 - s ^ (t + 1))) = -((c - h) * s ^ (t + 1)) := by
    rw [e]; generalize s ^ (t + 1) = x; grind
  simp only [] at *; rw [e2]; generalize (c - h) * s ^ (t + 1) = x at *; grind

/-- **`c ≥ 0` hace falta.** Con `c = -1/2` y dos días, ninguna regla garantiza `(1+c)^-(N-1) = 2`. -/
theorem costo_negativo_falla (p : Nat → Rat) (hp : Regla 2 p) : ¬ ∀ d, d < 2 → (2 : Rat) ≤ util (-1/2) p d := by
  intro h
  have h0 := h 0 (by omega)
  have h1 := (hp 0 (by omega)).2
  simp only [util, suma] at h0; grind

/-- **`c > 0` hace falta en la unicidad.** Con `c = 0` cualquier sorteo es óptimo para el profesor. -/
theorem costo_cero_no_unico {N : Nat} (q : Nat → K) (hq : Sorteo N q) (p : Nat → K) (hp : Regla N p) :
    pagoMedio 0 N p q ≤ 1 := by
  have := suma_le (n := N) (f := fun d => q d * util 0 p d) (g := q) (fun d hd => by
    have := OrderedRing.mul_nonneg (hq.1 d hd) (show 0 ≤ 1 - p d by have := (hp d hd).2; grind)
    simp only [util]; grind)
  unfold pagoMedio; rw [hq.2] at this; exact this

/-- **Lo que se pierde con Levy.** `j t` = probabilidad de que la alarma de la noche `t`, si suena, esté justificada.
Si solo cuenta la alarma justificada, la no sorpresa baja, y si la última noche nunca lo está, un alumno que avisa
siempre es sorprendido con seguridad por un examen el último día. La cota de C y el resultado de B no se trasladan. -/
theorem levy_baja {N : Nat} {p q j : Nat → K} (hp : Regla N p) (hq : Sorteo N q) (hj : Regla N j) :
    noSorpresa N (fun t => p t * j t) q ≤ noSorpresa N p q := suma_le (fun d hd => by
  have := OrderedRing.mul_nonneg (hq.1 d hd) (OrderedRing.mul_nonneg (hp d hd).1 (show 0 ≤ 1 - j d by have := (hj d hd).2; grind))
  grind)
theorem levy_ultimo_dia {N : Nat} (hN : 0 < N) (j : Nat → K) (h0 : j (N - 1) = 0) :
    noSorpresa N (fun t => 1 * j t) (fun d => if d = N - 1 then (1 : K) else 0) = 0 := by
  unfold noSorpresa
  rw [suma_una (t := N - 1) (by omega) (fun i _ hne => by simp only [hne, if_false]; grind)]
  simp only [h0]; grind
end Ronda2.JuegoValor

#print axioms Ronda2.JuegoValor.mezcla_por_noche
#print axioms Ronda2.JuegoValor.mezcla_es_regla
#print axioms Ronda2.JuegoValor.punto1
#print axioms Ronda2.JuegoValor.punto2
#print axioms Ronda2.JuegoValor.valor_juego_A
#print axioms Ronda2.JuegoValor.punto3_alumno
#print axioms Ronda2.JuegoValor.punto3_profesor
#print axioms Ronda2.JuegoValor.juegoB
#print axioms Ronda2.JuegoValor.juegoB_existe
#print axioms Ronda2.JuegoValor.juegoC_cota
#print axioms Ronda2.JuegoValor.juegoC_alcanza
#print axioms Ronda2.JuegoValor.juegoC_sin_empates
#print axioms Ronda2.JuegoValor.juegoC_infimo
#print axioms Ronda2.JuegoValor.punto5_alcanza
#print axioms Ronda2.JuegoValor.punto5_cota
#print axioms Ronda2.JuegoValor.variante_V2
#print axioms Ronda2.JuegoValor.noSorpresa_en_A
#print axioms Ronda2.JuegoValor.sin_ultimo_dia
#print axioms Ronda2.JuegoValor.costo_negativo_falla
#print axioms Ronda2.JuegoValor.costo_cero_no_unico
#print axioms Ronda2.JuegoValor.levy_baja
#print axioms Ronda2.JuegoValor.levy_ultimo_dia
-- Los enunciados se aplican a los racionales de Lean.
example (c : Rat) (hc : 0 ≤ c) := Ronda2.JuegoValor.valor_juego_A hc (N := 5) (by omega)

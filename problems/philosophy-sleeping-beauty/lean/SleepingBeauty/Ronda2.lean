import Mathlib

/-!
# Bella Durmiente, ronda 2: teoremas generales (pre-registro §11.2 del diario)

## R1-a / R1-b: inmunidad a los Dutch books

Modelo finito general:
* `W` mundos y `C` experiencias (celdas), ambos finitos; el domingo es una celda más
  con `n c w = 1` en todos los mundos.
* `μ w > 0` es la probabilidad objetiva (chance) de cada mundo.
* `n c w ≥ 0` es cuántas veces vive la Bella la experiencia `c` en el mundo `w`.
* `x c w` es lo que paga, en el mundo `w`, la apuesta que el corredor ofrece en la
  celda `c` (una por cada vez que se vive `c`).

Un agente cuya valoración de la apuesta en `c` es proporcional (con constante
positiva) a `Σ_w μ w · n c w · x c w` **nunca** acepta un Dutch book. Así valoran:
* tercio + CDT: credibilidad ∝ μ·n, valor = Σ cred·x;
* Regla Mitadista + EDT-celda: credibilidad ∝ μ·[n ≥ 1], valor = Σ cred·n·x,
  y μ·[n ≥ 1]·n = μ·n.

Antecedentes: Briggs (2010) y Conitzer (2017, arXiv 1705.06332, Prop. 1) dan
resultados de este tipo para tercio + CDT; aquí queda probado en general y por máquina.
-/

namespace SleepingBeauty.Ronda2

open Finset BigOperators

variable {W C : Type*} [Fintype W] [Fintype C]

/-- Teorema de inmunidad: si cada apuesta tiene valor ≥ 0 con la ponderación μ·n, no puede
haber pérdida ≥ 1 en todos los mundos. -/
theorem sin_dutch_book [Nonempty W] (μ : W → ℝ) (hμ : ∀ w, 0 < μ w) (n : C → W → ℝ)
    (x : C → W → ℝ)
    (acepta : ∀ c, 0 ≤ ∑ w, μ w * n c w * x c w)
    (perdida : ∀ w, ∑ c, n c w * x c w ≤ -1) : False := by
  have h1 : 0 ≤ ∑ c, ∑ w, μ w * n c w * x c w := Finset.sum_nonneg (fun c _ => acepta c)
  have h2 : ∑ c, ∑ w, μ w * n c w * x c w = ∑ w, μ w * ∑ c, n c w * x c w := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    ring
  have h3 : ∑ w, μ w * ∑ c, n c w * x c w ≤ ∑ w, μ w * (-1) :=
    Finset.sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left (perdida w) (hμ w).le)
  have h4 : ∑ w, μ w * (-1 : ℝ) < 0 := by
    have : 0 < ∑ w, μ w := Finset.sum_pos (fun w _ => hμ w) Finset.univ_nonempty
    simp only [mul_neg, mul_one, Finset.sum_neg_distrib]
    linarith
  linarith

/-- La misma conclusión cuando la valoración en cada celda se multiplica por una constante
positiva `k c` (la normalización de la credibilidad). -/
theorem sin_dutch_book_normalizado [Nonempty W] (μ : W → ℝ) (hμ : ∀ w, 0 < μ w)
    (n : C → W → ℝ) (k : C → ℝ) (hk : ∀ c, 0 < k c) (x : C → W → ℝ)
    (acepta : ∀ c, 0 ≤ ∑ w, (k c * μ w * n c w) * x c w)
    (perdida : ∀ w, ∑ c, n c w * x c w ≤ -1) : False := by
  refine sin_dutch_book μ hμ n x (fun c => ?_) perdida
  have h := acepta c
  have e : ∑ w, (k c * μ w * n c w) * x c w = k c * ∑ w, μ w * n c w * x c w := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun w _ => ?_); ring
  rw [e] at h
  exact (mul_nonneg_iff_of_pos_left (hk c)).mp h

/-- R1-b: la ponderación de la Regla Mitadista con EDT-celda, μ·[n ≥ 1]·n, es igual a μ·n
(n es un conteo natural). Por eso ese agente valora igual que tercio + CDT. -/
theorem mitad_edt_igual_tercio_cdt (μ : ℝ) (n : ℕ) :
    (if 1 ≤ n then μ else 0) * (n : ℝ) = μ * n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · rw [if_pos (by omega)]

/-! ## R3-a: exactitud (generaliza Kierland y Monton 2005, que usaron Brier)

`s1 x` es la inexactitud de dar credibilidad `x` a "cara" si salió cara, y `s0 x` si salió
sello. La regla es *estrictamente propia* si, para cualquier probabilidad q en [0, 1],
reportar `q` minimiza estrictamente la inexactitud esperada.
Con chance p de cara, `nH` despertares si cara y `nT` si sello, y la misma credibilidad `x`
en todos los despertares:
* inexactitud total esperada: p·nH·s1 x + (1-p)·nT·s0 x  → mínimo único en el valor tercerista;
* inexactitud promedio esperada: p·s1 x + (1-p)·s0 x     → mínimo único en p (mitad). -/

def EstrictamentePropia (s1 s0 : ℝ → ℝ) : Prop :=
  ∀ q x : ℝ, 0 ≤ q → q ≤ 1 → x ≠ q → q * s1 q + (1 - q) * s0 q < q * s1 x + (1 - q) * s0 x

/-- La inexactitud total se minimiza estrictamente en q* = p·nH / (p·nH + (1-p)·nT). -/
theorem total_minimo_tercerista (s1 s0 : ℝ → ℝ) (hs : EstrictamentePropia s1 s0)
    (p nH nT : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hH : 0 < nH) (hT : 0 < nT) (x : ℝ)
    (hx : x ≠ p * nH / (p * nH + (1 - p) * nT)) :
    p * nH * s1 (p * nH / (p * nH + (1 - p) * nT))
        + (1 - p) * nT * s0 (p * nH / (p * nH + (1 - p) * nT))
      < p * nH * s1 x + (1 - p) * nT * s0 x := by
  have hZ : 0 < p * nH + (1 - p) * nT := by nlinarith
  set Z := p * nH + (1 - p) * nT with hZdef
  set q := p * nH / Z with hqdef
  have hq0 : 0 ≤ q := div_nonneg (by nlinarith) hZ.le
  have hq1 : q ≤ 1 := by
    rw [hqdef, div_le_one hZ, hZdef]; nlinarith
  have hpH : p * nH = Z * q := by rw [hqdef]; field_simp
  have hpT : (1 - p) * nT = Z * (1 - q) := by
    rw [mul_sub, mul_one, ← hpH, hZdef]; ring
  have key := hs q x hq0 hq1 hx
  rw [hpH, hpT]
  nlinarith [mul_lt_mul_of_pos_left key hZ]

/-- La inexactitud promedio se minimiza estrictamente en p. -/
theorem promedio_minimo_mitad (s1 s0 : ℝ → ℝ) (hs : EstrictamentePropia s1 s0)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : ℝ) (hx : x ≠ p) :
    p * s1 p + (1 - p) * s0 p < p * s1 x + (1 - p) * s0 x :=
  hs p x hp0 hp1 hx

/-- Brier es estrictamente propia. -/
theorem brier_estrictamente_propia :
    EstrictamentePropia (fun x => (1 - x) ^ 2) (fun x => x ^ 2) := by
  intro q x _ _ hx
  have : 0 < (x - q) ^ 2 := by
    have : x - q ≠ 0 := sub_ne_zero.mpr hx
    positivity
  nlinarith [this]

/-- Caso clásico: con Brier, p = 1/2, nH = 1, nT = 2, el mínimo total está en 1/3. -/
theorem clasico_total_un_tercio :
    (1/2 : ℝ) * 1 / ((1/2) * 1 + (1 - 1/2) * 2) = 1/3 := by norm_num


/-! ## Unicidad (dos mundos): cualquier otra forma de apostar cae

Si en alguna experiencia `c`, posible en los dos mundos, la agente pondera las apuestas con pesos
`(a1, a2)` NO proporcionales a `(μ1·n1, μ2·n2)`, existe un Dutch book que usa solo una apuesta el
domingo y una en `c`. Junto con `sin_dutch_book`, la conducta de apuesta μ·n queda caracterizada
como la única inmune en variantes de dos mundos. (El caso general sale por dualidad lineal; no se
formalizó. En la familia A, 41 692 perturbaciones de μ·n cayeron todas: `resultados/r1_unicidad.json`.) -/
theorem unicidad_dos_mundos (μ1 μ2 n1 n2 a1 a2 : ℝ) (h1 : 0 < μ1) (h2 : 0 < μ2)
    (hn1 : 0 < n1) (hn2 : 0 < n2) (hdist : a1 * (μ2 * n2) ≠ a2 * (μ1 * n1)) :
    ∃ α β y1 y2 : ℝ, 0 ≤ a1 * α + a2 * β ∧ 0 ≤ μ1 * y1 + μ2 * y2 ∧
      n1 * α + y1 ≤ -1 ∧ n2 * β + y2 ≤ -1 := by
  set D := μ1 * n1 * a2 - μ2 * n2 * a1 with hD
  have hD0 : D ≠ 0 := by intro h; apply hdist; linarith
  -- apuesta en c: (α, β) = t·(a2, -a1), de valor 0 para la agente; t elegido para que el
  -- domingo sea aceptable
  set t := -(μ1 + μ2) / D with ht
  refine ⟨t * a2, -(t * a1), -(n1 * (t * a2)) - 1, -(n2 * (-(t * a1))) - 1, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · have e : μ1 * (-(n1 * (t * a2)) - 1) + μ2 * (-(n2 * (-(t * a1))) - 1)
        = -(t * D) - (μ1 + μ2) := by rw [hD]; ring
    have e2 : t * D = -(μ1 + μ2) := by rw [ht]; field_simp
    rw [e, e2]; linarith
  · linarith
  · linarith


/-! ## Distinguibilidad: sin repeticiones exactas, la Regla Mitadista da credibilidad tercerista

Si ninguna experiencia se repite dentro de un mismo mundo (`n ∈ {0, 1}`), lo que ocurre apenas
la Bella nota cualquier detalle al azar distinto en cada despertar (el "Technicolor" de Titelbaum
2008), la ponderación de la Regla Mitadista, μ·[n ≥ 1], coincide con la tercerista, μ·n. Además,
EDT-celda (μ·[n≥1]·n) coincide con CDT. -/

theorem mitad_igual_tercio_sin_repeticion (μ : ℝ) (n : ℕ) (hn : n ≤ 1) :
    (if 1 ≤ n then μ else 0) = μ * n := by
  interval_cases n <;> simp

/-- La credibilidad normalizada de la Regla Mitadista es igual a la tercerista cuando ninguna
experiencia se repite dentro de un mundo. -/
theorem credibilidad_mitad_igual_tercio {W : Type*} [Fintype W] (μ : W → ℝ) (n : W → ℕ)
    (hn : ∀ w, n w ≤ 1) (w : W) :
    (if 1 ≤ n w then μ w else 0) / ∑ v, (if 1 ≤ n v then μ v else 0)
      = μ w * n w / ∑ v, μ v * n v := by
  have h : ∀ v, (if 1 ≤ n v then μ v else 0) = μ v * n v :=
    fun v => mitad_igual_tercio_sin_repeticion (μ v) (n v) (hn v)
  simp only [h]


/-! ## Invariancia ante un detalle irrelevante (Technicolor; Titelbaum 2008)

Cada despertar ocurre en un cuarto rojo o azul al azar (1/2), independiente de la moneda; con
sello, un día de cada color. La Bella ve rojo. Mundos posibles: cara-rojo (1/4, n=1, N=1),
sello rojo-azul (1/4, n=1, N=2), sello azul-rojo (1/4, n=1, N=2). Sin el color, las reglas dan
P(cara) = 1/3 (tercio), 1/2 (Lewis), 1/2 (mitad). -/

/-- tercio: 1/3 con y sin color (invariante). -/
theorem technicolor_tercio : (1/4 : ℚ) * 1 / ((1/4) * 1 + (1/4) * 1 + (1/4) * 1) = 1/3 := by norm_num
/-- Lewis: 1/2 con y sin color (invariante). -/
theorem technicolor_lewis :
    (1/4 : ℚ) * (1/1) / ((1/4) * (1/1) + (1/4) * (1/2) + (1/4) * (1/2)) = 1/2 := by norm_num
/-- Regla Mitadista: pasa de 1/2 a 1/3 por ver un color irrelevante (no invariante). -/
theorem technicolor_mitad : (1/4 : ℚ) / ((1/4) + (1/4) + (1/4)) = 1/3 ∧ (1/3 : ℚ) ≠ 1/2 := by norm_num

end SleepingBeauty.Ronda2

import Mathlib

/-!
# L2.1 con amonificación exacta (X_ND → S_ND → S_NH), OD fijo

Igual que `L21_unique`, pero sin amonificación instantánea: el N orgánico particulado X_ND se hidroliza a S_ND
(al ritmo de la hidrólisis de X_S, `h·X_ND` con `h = k_h/(K_X + r)`, `r = X_S/X_H`) y S_ND se amonifica a
`k_a·S_ND·X_H`. Con OD fijo, S = S* y N = N* quedan fijados por las tasas de crecimiento, y el equilibrio de
coexistencia queda descrito por (todo dividido o multiplicado por constantes ya absorbidas):

* `h (K_X + r) = k_h`                                  (hidrólisis por unidad de X_S)
* `c + h r X_H = mY X_H`                               (S; `c = D(S_in − S*)`, `mY = m_H/Y_H`)
* `C1 + fb (b_H X_H + b_A X_A) = d r X_H + h r X_H`    (X_S; `fb = 1 − f_P`, `C1 = D X_S,in`)
* `Dxn + e (b_H X_H + b_A X_A) = (d + h) X_ND`         (X_ND; `Dxn = D X_ND,in`, `e = i_XB − f_P i_XP`)
* `Dsn + h X_ND = D S_ND + k_a S_ND X_H`               (S_ND; `Dsn = D S_ND,in`)
* `K1 + k_a S_ND X_H = iXBm X_H + qmA X_A`             (S_NH; `K1 = D(N_in − N*)`, `iXBm = i_XB m_H`,
                                                         `qmA = (i_XB + 1/Y_A) m_A`)

**Teorema `L21_amon_unique`.** Si `Q' = qmA − e b_A > 0`, `a = mY − fb b_H > 0`, `e b_H ≤ iXBm` y
`fb b_A (k_a (Dsn + Dxn) Q' + e b_H D Q'/4 + k_a e b_A (Dsn + Dxn + K1)) < a Q' D Q'`,
la coexistencia es única (X_H y X_A). Dividida por `D Q'` la condición no depende del TRH:
`a Q' > fb b_A [k_a (S_ND,in + X_ND,in) + e b_H/4 + k_a e b_A X̄_A]`, `X̄_A = (N_in − N* + S_ND,in + X_ND,in)/Q'`.
Se cumple con BSM1 y ASM1 por defecto para toda TRS de 3 a 100 d (`scripts/fase7_L21_amon_cond.py`).

Idea: si X_H crece, la DQO obliga a que X_A crezca al menos `a/(fb b_A)` por unidad de X_H; pero X_A solo puede
crecer tanto como crezca la amonificación, y esta está acotada por el N orgánico disponible.
-/

namespace Sludge

structure AmonP where
  D : ℝ
  d : ℝ
  ka : ℝ
  kh : ℝ
  KX : ℝ
  mY : ℝ
  c : ℝ
  C1 : ℝ
  fb : ℝ
  bH : ℝ
  bA : ℝ
  e : ℝ
  iXBm : ℝ
  qmA : ℝ
  Dsn : ℝ
  Dxn : ℝ
  K1 : ℝ

/-- Hipótesis sobre los parámetros, incluida la condición suficiente. -/
structure AmonP.Good (p : AmonP) : Prop where
  hD : 0 < p.D
  hd : 0 < p.d
  hka : 0 ≤ p.ka
  hkh : 0 < p.kh
  hKX : 0 < p.KX
  hc : 0 < p.c
  hfb : 0 < p.fb
  hbH : 0 ≤ p.bH
  hbA : 0 < p.bA
  he : 0 ≤ p.e
  heb : p.e * p.bH ≤ p.iXBm
  hQ : 0 < p.qmA - p.e * p.bA
  hDsn : 0 ≤ p.Dsn
  hDxn : 0 ≤ p.Dxn
  ha : 0 < p.mY - p.fb * p.bH
  cond : p.fb * p.bA * (p.ka * (p.Dsn + p.Dxn) * (p.qmA - p.e * p.bA)
            + p.e * p.bH * p.D * (p.qmA - p.e * p.bA) / 4 + p.ka * p.e * p.bA * (p.Dsn + p.Dxn + p.K1))
          < (p.mY - p.fb * p.bH) * (p.qmA - p.e * p.bA) * p.D * (p.qmA - p.e * p.bA)

/-- Equilibrio de coexistencia con la cadena de N exacta. -/
structure AmonP.Eq (p : AmonP) (x y r h n s : ℝ) : Prop where
  hx : 0 < x
  hy : 0 < y
  hr : 0 < r
  hn : 0 ≤ n
  hs : 0 ≤ s
  eH : h * (p.KX + r) = p.kh
  eS : p.c + h * r * x = p.mY * x
  eX : p.C1 + p.fb * (p.bH * x + p.bA * y) = p.d * r * x + h * r * x
  eND : p.Dxn + p.e * (p.bH * x + p.bA * y) = (p.d + h) * n
  eSD : p.Dsn + h * n = p.D * s + p.ka * s * x
  eN : p.K1 + p.ka * s * x = p.iXBm * x + p.qmA * y

/-- Cota de X_A por el balance total de N. -/
lemma amon_XA_bound {p : AmonP} (g : p.Good) {x y r h n s : ℝ} (E : p.Eq x y r h n s) :
    (p.qmA - p.e * p.bA) * y ≤ p.Dsn + p.Dxn + p.K1 := by
  have id : (p.qmA - p.e * p.bA) * y
      = p.Dsn + p.Dxn + p.K1 - p.d * n - p.D * s - (p.iXBm - p.e * p.bH) * x := by
    linear_combination -E.eN - E.eSD - E.eND
  have h1 : 0 ≤ p.d * n := mul_nonneg g.hd.le E.hn
  have h2 : 0 ≤ p.D * s := mul_nonneg g.hD.le E.hs
  have h3 : 0 ≤ (p.iXBm - p.e * p.bH) * x := mul_nonneg (by linarith [g.heb]) E.hx.le
  linarith


/-- Parte B: el salto de amonificación por cambio de X_H con V fijo. -/
lemma amon_partB {D ka x₁ x₂ V₁ Dsn Dxn e bH bA y₁ t s₁ : ℝ} (hD : 0 < D) (hka : 0 ≤ ka) (hx₁ : 0 < x₁)
    (hlt : x₁ < x₂) (hV : V₁ ≤ Dsn + Dxn + e * bH * x₁ + e * bA * y₁) (hDs : 0 ≤ Dsn + Dxn)
    (heH : 0 ≤ e * bH) (heA : 0 ≤ e * bA * y₁)
    (htu : t * (D + ka * x₂) = ka * x₂ * V₁) (sV : s₁ * (D + ka * x₁) = V₁) :
    D * (t - ka * s₁ * x₁) ≤ (x₂ - x₁) * (ka * (Dsn + Dxn) + e * bH * D / 4 + ka * (e * bA * y₁)) := by
  have k1 : 0 ≤ ka * x₁ := mul_nonneg hka hx₁.le
  have k12 : ka * x₁ ≤ ka * x₂ := mul_le_mul_of_nonneg_left hlt.le hka
  have hu₁ : D ≤ D + ka * x₁ := by linarith
  have hu₂ : D ≤ D + ka * x₂ := by linarith
  have hu₁p : 0 < D + ka * x₁ := by linarith
  have hu₂p : 0 < D + ka * x₂ := by linarith
  have hUp : 0 < (D + ka * x₁) * (D + ka * x₂) := mul_pos hu₁p hu₂p
  have id : (t - ka * s₁ * x₁) * ((D + ka * x₁) * (D + ka * x₂)) = ka * D * V₁ * (x₂ - x₁) := by
    linear_combination (D + ka * x₁) * htu - ka * x₁ * (D + ka * x₂) * sV
  have hU : D * D ≤ (D + ka * x₁) * (D + ka * x₂) := mul_le_mul hu₁ hu₂ hD.le hu₁p.le
  have hU4 : 4 * (ka * D * x₁) ≤ (D + ka * x₁) * (D + ka * x₂) := by
    have a1 : (D + ka * x₁) * (D + ka * x₁) ≤ (D + ka * x₁) * (D + ka * x₂) :=
      mul_le_mul_of_nonneg_left (by linarith) hu₁p.le
    have a2 : 4 * (ka * D * x₁) ≤ (D + ka * x₁) * (D + ka * x₁) := by
      have := sq_nonneg (D - ka * x₁); nlinarith
    linarith
  set U := (D + ka * x₁) * (D + ka * x₂) with hUd
  have c0 : 0 ≤ ka * D * D := by positivity
  have s1 : ka * D * D * V₁ ≤ ka * D * D * (Dsn + Dxn + e * bH * x₁ + e * bA * y₁) :=
    mul_le_mul_of_nonneg_left hV c0
  have t1 : D * D * (ka * (Dsn + Dxn)) ≤ U * (ka * (Dsn + Dxn)) :=
    mul_le_mul_of_nonneg_right hU (mul_nonneg hka hDs)
  have t2 : 4 * (ka * D * x₁) * (e * bH * D / 4) ≤ U * (e * bH * D / 4) :=
    mul_le_mul_of_nonneg_right hU4 (by have := mul_nonneg heH hD.le; linarith)
  have t3 : D * D * (ka * (e * bA * y₁)) ≤ U * (ka * (e * bA * y₁)) :=
    mul_le_mul_of_nonneg_right hU (mul_nonneg hka heA)
  have key : ka * D * V₁ * D ≤ U * (ka * (Dsn + Dxn) + e * bH * D / 4 + ka * (e * bA * y₁)) := by
    have e1 : ka * D * D * (Dsn + Dxn + e * bH * x₁ + e * bA * y₁)
        = D * D * (ka * (Dsn + Dxn)) + 4 * (ka * D * x₁) * (e * bH * D / 4) + D * D * (ka * (e * bA * y₁)) := by
      ring
    have e2 : U * (ka * (Dsn + Dxn) + e * bH * D / 4 + ka * (e * bA * y₁))
        = U * (ka * (Dsn + Dxn)) + U * (e * bH * D / 4) + U * (ka * (e * bA * y₁)) := by ring
    have e3 : ka * D * V₁ * D = ka * D * D * V₁ := by ring
    linarith
  have hΔ : 0 ≤ x₂ - x₁ := by linarith
  have lhs : D * (t - ka * s₁ * x₁) * U = (x₂ - x₁) * (ka * D * V₁ * D) := by
    rw [hUd]; linear_combination D * id
  have rhs : (x₂ - x₁) * (ka * D * V₁ * D) ≤
      (x₂ - x₁) * (U * (ka * (Dsn + Dxn) + e * bH * D / 4 + ka * (e * bA * y₁))) :=
    mul_le_mul_of_nonneg_left key hΔ
  have : D * (t - ka * s₁ * x₁) * U ≤
      (x₂ - x₁) * (ka * (Dsn + Dxn) + e * bH * D / 4 + ka * (e * bA * y₁)) * U := by
    rw [lhs]; linarith [rhs, show (x₂ - x₁) * (U * (ka * (Dsn + Dxn) + e * bH * D / 4 + ka * (e * bA * y₁)))
      = (x₂ - x₁) * (ka * (Dsn + Dxn) + e * bH * D / 4 + ka * (e * bA * y₁)) * U by ring]
  exact le_of_mul_le_mul_right this hUp

/-- Cierre aritmético de la contradicción. -/
lemma amon_final {a D Q fbA B Δ dy L : ℝ} (hD : 0 < D) (hQ : 0 < Q) (hΔ : 0 < Δ)
    (hcod : a * Δ < fbA * dy) (hfbA : 0 < fbA) (hstep : D * Q * dy ≤ Δ * B)
    (c4 : fbA * B * Q ≤ L) (cond : L < a * Q * D * Q) : False := by
  have hDQ : 0 < D * Q := mul_pos hD hQ
  have c1 : a * Δ * (D * Q) < fbA * dy * (D * Q) := mul_lt_mul_of_pos_right hcod hDQ
  have c2 : fbA * (D * Q * dy) ≤ fbA * (Δ * B) := mul_le_mul_of_nonneg_left hstep hfbA.le
  have c3 : (a * D * Q) * Δ < (fbA * B) * Δ := by
    have e1 : a * Δ * (D * Q) = (a * D * Q) * Δ := by ring
    have e2 : fbA * dy * (D * Q) = fbA * (D * Q * dy) := by ring
    have e3 : fbA * (Δ * B) = (fbA * B) * Δ := by ring
    linarith
  have c3' : a * D * Q < fbA * B := lt_of_mul_lt_mul_right c3 hΔ.le
  have c5 : a * D * Q * Q < fbA * B * Q := mul_lt_mul_of_pos_right c3' hQ
  have : a * Q * D * Q = a * D * Q * Q := by ring
  linarith

/-- El caso x₁ < x₂ es imposible. -/
lemma amon_contra {p : AmonP} (g : p.Good) {x₁ y₁ r₁ h₁ n₁ s₁ x₂ y₂ r₂ h₂ n₂ s₂ : ℝ}
    (E₁ : p.Eq x₁ y₁ r₁ h₁ n₁ s₁) (E₂ : p.Eq x₂ y₂ r₂ h₂ n₂ s₂) (hlt : x₁ < x₂) : False := by
  have hx₁ := E₁.hx; have hx₂ := E₂.hx; have hr₁ := E₁.hr; have hr₂ := E₂.hr
  have hD := g.hD; have hd := g.hd; have hka := g.hka; have hKX := g.hKX
  -- hidrólisis por unidad de X_H crece con X_H
  have hG : h₁ * r₁ < h₂ * r₂ := by
    have a1 : (p.mY - h₁ * r₁) * x₁ = p.c := by linear_combination -E₁.eS
    have a2 : (p.mY - h₂ * r₂) * x₂ = p.c := by linear_combination -E₂.eS
    have p1 : 0 < p.mY - h₁ * r₁ := by
      by_contra hc; push Not at hc
      have : (p.mY - h₁ * r₁) * x₁ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hx₁.le
      linarith [g.hc]
    by_contra hc; push Not at hc
    have : (p.mY - h₁ * r₁) * x₁ < (p.mY - h₂ * r₂) * x₂ := by
      calc (p.mY - h₁ * r₁) * x₁ < (p.mY - h₁ * r₁) * x₂ := mul_lt_mul_of_pos_left hlt p1
        _ ≤ (p.mY - h₂ * r₂) * x₂ := mul_le_mul_of_nonneg_right (by linarith) hx₂.le
    linarith
  have hr : r₁ < r₂ := by
    have id : (h₂ * r₂ - h₁ * r₁) * ((p.KX + r₁) * (p.KX + r₂)) = p.kh * p.KX * (r₂ - r₁) := by
      linear_combination r₂ * (p.KX + r₁) * E₂.eH - r₁ * (p.KX + r₂) * E₁.eH
    have : 0 < (h₂ * r₂ - h₁ * r₁) * ((p.KX + r₁) * (p.KX + r₂)) :=
      mul_pos (by linarith) (by positivity)
    have : 0 < p.kh * p.KX * (r₂ - r₁) := by linarith
    have hk : 0 < p.kh * p.KX := mul_pos g.hkh hKX
    by_contra hc; push Not at hc
    have : p.kh * p.KX * (r₂ - r₁) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk.le (by linarith)
    linarith
  have hh₁ : 0 < h₁ := by
    by_contra hc; push Not at hc
    have : h₁ * (p.KX + r₁) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (by linarith)
    linarith [E₁.eH, g.hkh]
  have hh : h₂ < h₁ := by
    have e2 : h₂ * (p.KX + r₂) = h₁ * (p.KX + r₁) := by rw [E₂.eH, E₁.eH]
    by_contra hc; push Not at hc
    have : h₁ * (p.KX + r₁) < h₂ * (p.KX + r₂) := by
      calc h₁ * (p.KX + r₁) < h₁ * (p.KX + r₂) := mul_lt_mul_of_pos_left (by linarith) hh₁
        _ ≤ h₂ * (p.KX + r₂) := mul_le_mul_of_nonneg_right hc (by linarith)
    linarith
  have hh₂ : 0 < h₂ := by
    by_contra hc; push Not at hc
    have : h₂ * (p.KX + r₂) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (by linarith)
    linarith [E₂.eH, g.hkh]
  -- balance de DQO: X_A tiene que crecer
  set a := p.mY - p.fb * p.bH with ha_def
  have cod : p.fb * p.bA * (y₂ - y₁) = a * (x₂ - x₁) + p.d * (r₂ * x₂ - r₁ * x₁) := by
    rw [ha_def]; linear_combination E₂.eX - E₁.eX + E₂.eS - E₁.eS
  have hrx : r₁ * x₁ < r₂ * x₂ := by nlinarith
  have hcod : a * (x₂ - x₁) < p.fb * p.bA * (y₂ - y₁) := by
    have : 0 < p.d * (r₂ * x₂ - r₁ * x₁) := mul_pos hd (by linarith)
    linarith
  have hy : y₁ < y₂ := by
    have : 0 < a * (x₂ - x₁) := mul_pos g.ha (by linarith)
    have hfbA : 0 < p.fb * p.bA := mul_pos g.hfb g.hbA
    by_contra hc; push Not at hc
    have : p.fb * p.bA * (y₂ - y₁) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hfbA.le (by linarith)
    linarith
  -- N orgánico: P = producción de X_ND
  set P₁ := p.Dxn + p.e * (p.bH * x₁ + p.bA * y₁) with hP₁
  set P₂ := p.Dxn + p.e * (p.bH * x₂ + p.bA * y₂) with hP₂
  have hdP : P₂ - P₁ = p.e * p.bH * (x₂ - x₁) + p.e * p.bA * (y₂ - y₁) := by rw [hP₁, hP₂]; ring
  have hdP0 : 0 ≤ P₂ - P₁ := by
    rw [hdP]
    have := mul_nonneg (mul_nonneg g.he g.hbH) (by linarith : (0:ℝ) ≤ x₂ - x₁)
    have := mul_nonneg (mul_nonneg g.he g.hbA.le) (by linarith : (0:ℝ) ≤ y₂ - y₁)
    linarith
  have hn : n₁ ≤ n₂ := by
    have a1 : (p.d + h₁) * n₁ = P₁ := by rw [hP₁]; linear_combination -E₁.eND
    have a2 : (p.d + h₂) * n₂ = P₂ := by rw [hP₂]; linear_combination -E₂.eND
    have : (p.d + h₂) * n₁ ≤ (p.d + h₁) * n₁ := mul_le_mul_of_nonneg_right (by linarith) E₁.hn
    by_contra hc; push Not at hc
    have : (p.d + h₂) * n₂ < (p.d + h₂) * n₁ := mul_lt_mul_of_pos_left hc (by linarith)
    linarith
  -- V = S_ND hidrolizado + afluente; crece a lo más lo que crece P
  set V₁ := p.Dsn + h₁ * n₁ with hV₁
  set V₂ := p.Dsn + h₂ * n₂ with hV₂
  have hdV : V₂ - V₁ ≤ P₂ - P₁ := by
    have : V₂ - V₁ = P₂ - P₁ - p.d * (n₂ - n₁) := by
      rw [hV₁, hV₂, hP₁, hP₂]; linear_combination E₁.eND - E₂.eND
    have : 0 ≤ p.d * (n₂ - n₁) := mul_nonneg hd.le (by linarith)
    linarith
  have hV₁le : V₁ ≤ p.Dsn + P₁ := by
    have : h₁ * n₁ = P₁ - p.d * n₁ := by rw [hP₁]; linear_combination -E₁.eND
    have : 0 ≤ p.d * n₁ := mul_nonneg hd.le E₁.hn
    rw [hV₁]; linarith
  have hV₁0 : 0 ≤ V₁ := by
    have := mul_nonneg hh₁.le E₁.hn
    rw [hV₁]; linarith [g.hDsn]
  -- amonificación A = k_a S_ND X_H, con S_ND (D + k_a X_H) = V
  set u₁ := p.D + p.ka * x₁ with hu₁
  set u₂ := p.D + p.ka * x₂ with hu₂
  have hu₁p : 0 < u₁ := by have := mul_nonneg hka hx₁.le; rw [hu₁]; linarith
  have hu₂p : 0 < u₂ := by have := mul_nonneg hka hx₂.le; rw [hu₂]; linarith
  have sV₁ : s₁ * u₁ = V₁ := by rw [hu₁, hV₁]; linear_combination -E₁.eSD
  have sV₂ : s₂ * u₂ = V₂ := by rw [hu₂, hV₂]; linear_combination -E₂.eSD
  -- t := k_a x₂ V₁ / u₂ separa el salto en dos partes
  set t := p.ka * x₂ * V₁ / u₂ with ht
  have htu : t * u₂ = p.ka * x₂ * V₁ := by rw [ht]; field_simp
  have partA : p.ka * s₂ * x₂ - t ≤ P₂ - P₁ := by
    have id : (p.ka * s₂ * x₂ - t) * u₂ = p.ka * x₂ * (V₂ - V₁) := by
      linear_combination p.ka * x₂ * sV₂ - htu
    have k1 : p.ka * x₂ ≤ u₂ := by rw [hu₂]; linarith
    have k0 : 0 ≤ p.ka * x₂ := mul_nonneg hka hx₂.le
    have : p.ka * x₂ * (V₂ - V₁) ≤ u₂ * (P₂ - P₁) := by
      calc p.ka * x₂ * (V₂ - V₁) ≤ p.ka * x₂ * (P₂ - P₁) := mul_le_mul_of_nonneg_left hdV k0
        _ ≤ u₂ * (P₂ - P₁) := mul_le_mul_of_nonneg_right k1 hdP0
    by_contra hc; push Not at hc
    have : (P₂ - P₁) * u₂ < (p.ka * s₂ * x₂ - t) * u₂ := mul_lt_mul_of_pos_right hc hu₂p
    linarith
  set Δ := x₂ - x₁ with hΔ
  have hΔp : 0 < Δ := by rw [hΔ]; linarith
  set B := p.ka * (p.Dsn + p.Dxn) + p.e * p.bH * p.D / 4 + p.ka * p.e * p.bA * y₁ with hB
  have partB : p.D * (t - p.ka * s₁ * x₁) ≤ Δ * B := by
    have hVb : V₁ ≤ p.Dsn + p.Dxn + p.e * p.bH * x₁ + p.e * p.bA * y₁ := by
      have : p.Dsn + P₁ = p.Dsn + p.Dxn + p.e * p.bH * x₁ + p.e * p.bA * y₁ := by rw [hP₁]; ring
      linarith
    have r := amon_partB hD hka hx₁ hlt hVb (by linarith [g.hDsn, g.hDxn]) (mul_nonneg g.he g.hbH)
      (mul_nonneg (mul_nonneg g.he g.hbA.le) E₁.hy.le) (by rw [← hu₂]; exact htu) (by rw [← hu₁]; exact sV₁)
    rw [hB, hΔ]; linarith [r, show p.ka * (p.e * p.bA * y₁) = p.ka * p.e * p.bA * y₁ by ring]
  -- balance de amonio: q m_A ΔX_A = ΔA − iXBm ΔX_H
  have hN : p.qmA * (y₂ - y₁) = (p.ka * s₂ * x₂ - p.ka * s₁ * x₁) - p.iXBm * Δ := by
    rw [hΔ]; linear_combination E₁.eN - E₂.eN
  set Q := p.qmA - p.e * p.bA with hQd
  have hQp : 0 < Q := g.hQ
  have hstep : p.D * Q * (y₂ - y₁) ≤ Δ * B := by
    have : p.D * (p.ka * s₂ * x₂ - t) ≤ p.D * (P₂ - P₁) := mul_le_mul_of_nonneg_left partA hD.le
    have hb : p.D * (p.e * p.bH * Δ) ≤ p.D * (p.iXBm * Δ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right g.heb hΔp.le) hD.le
    have : p.D * Q * (y₂ - y₁) = p.D * (p.ka * s₂ * x₂ - t) + p.D * (t - p.ka * s₁ * x₁)
        - p.D * (p.iXBm * Δ) - p.D * (p.e * p.bA * (y₂ - y₁)) := by
      rw [hQd]; linear_combination p.D * hN
    have : p.D * (P₂ - P₁) = p.D * (p.e * p.bH * Δ) + p.D * (p.e * p.bA * (y₂ - y₁)) := by
      rw [hdP, hΔ]; ring
    linarith
  -- contradicción con la condición
  have hXA := amon_XA_bound g E₁
  have hfbA : 0 < p.fb * p.bA := mul_pos g.hfb g.hbA
  have c4 : p.fb * p.bA * B * Q ≤ p.fb * p.bA * (p.ka * (p.Dsn + p.Dxn) * Q
      + p.e * p.bH * p.D * Q / 4 + p.ka * p.e * p.bA * (p.Dsn + p.Dxn + p.K1)) := by
    have hkeb : 0 ≤ p.ka * p.e * p.bA := mul_nonneg (mul_nonneg hka g.he) g.hbA.le
    have h1 : p.ka * p.e * p.bA * (Q * y₁) ≤ p.ka * p.e * p.bA * (p.Dsn + p.Dxn + p.K1) :=
      mul_le_mul_of_nonneg_left (by rw [hQd]; exact hXA) hkeb
    have h2 : B * Q = p.ka * (p.Dsn + p.Dxn) * Q + p.e * p.bH * p.D * Q / 4
        + p.ka * p.e * p.bA * (Q * y₁) := by rw [hB]; ring
    have h3 : B * Q ≤ p.ka * (p.Dsn + p.Dxn) * Q + p.e * p.bH * p.D * Q / 4
        + p.ka * p.e * p.bA * (p.Dsn + p.Dxn + p.K1) := by linarith
    have := mul_le_mul_of_nonneg_left h3 hfbA.le
    linarith [show p.fb * p.bA * B * Q = p.fb * p.bA * (B * Q) by ring]
  have hcond := g.cond
  rw [← hQd, ← ha_def] at hcond
  exact amon_final hD hQp hΔp (by rw [hΔ]; exact hcod) hfbA hstep c4 hcond

/-- **L2.1 con amonificación exacta:** bajo la condición suficiente, la coexistencia es única. -/
theorem L21_amon_unique {p : AmonP} (g : p.Good) {x₁ y₁ r₁ h₁ n₁ s₁ x₂ y₂ r₂ h₂ n₂ s₂ : ℝ}
    (E₁ : p.Eq x₁ y₁ r₁ h₁ n₁ s₁) (E₂ : p.Eq x₂ y₂ r₂ h₂ n₂ s₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have hx : x₁ = x₂ := by
    rcases lt_trichotomy x₁ x₂ with h | h | h
    · exact (amon_contra g E₁ E₂ h).elim
    · exact h
    · exact (amon_contra g E₂ E₁ h).elim
  refine ⟨hx, ?_⟩
  -- con X_H igual, r es igual (la hidrólisis por X_H queda fijada) y la DQO fija X_A
  subst hx
  have hG : h₁ * r₁ = h₂ * r₂ := by
    have := E₁.eS; have := E₂.eS
    have hx := E₁.hx
    have : (h₁ * r₁ - h₂ * r₂) * x₁ = 0 := by linear_combination E₁.eS - E₂.eS
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have hr : r₁ = r₂ := by
    have id : (h₂ * r₂ - h₁ * r₁) * ((p.KX + r₁) * (p.KX + r₂)) = p.kh * p.KX * (r₂ - r₁) := by
      linear_combination r₂ * (p.KX + r₁) * E₂.eH - r₁ * (p.KX + r₂) * E₁.eH
    rw [hG, sub_self, zero_mul] at id
    have hk : 0 < p.kh * p.KX := mul_pos g.hkh g.hKX
    have : r₂ - r₁ = 0 := by
      rcases mul_eq_zero.mp id.symm with h | h
      · linarith
      · exact h
    linarith
  subst hr
  have : p.fb * p.bA * (y₂ - y₁) = 0 := by linear_combination E₂.eX - E₁.eX + E₂.eS - E₁.eS
  have hfbA : 0 < p.fb * p.bA := mul_pos g.hfb g.hbA
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · linarith

end Sludge

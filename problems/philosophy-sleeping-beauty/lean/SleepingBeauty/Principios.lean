import Mathlib

/-!
# Bella Durmiente: principios y teoremas (F4)

Cada principio es un predicado sobre las credibilidades de la Bella, con la
misma forma que en `textos/principios.md` y en `z3/mapa_principios.py`.

Variables (números reales):
* `pm`             P⁻(H), domingo.
* `dh1 dh2 dt1 dt2` P*(H1), P*(H2), P*(T1), P*(T2): mientras sueña
  (variante de Ackermans 2026, preprint PhilSci-Archive 30110, §2).
* `wh1 wt1 wt2`    P(H1), P(T1), P(T2): al despertar (H2 queda descartado),
  de modo que P(H) = `wh1`.
* `pp`             P⁺(H), después de saber que es lunes.

Fuentes:
Elga, A. (2000) Analysis 60:143–147 · Lewis, D. (2001) Analysis 61:171–176 ·
Ackermans, L. B. (2026) "A Nightmare for Lewisian Halfers", preprint.
-/

namespace SleepingBeauty

/-- Todas las credibilidades de la Bella con los axiomas de probabilidad. -/
structure Cred where
  pm : ℝ
  pp : ℝ
  dh1 : ℝ
  dh2 : ℝ
  dt1 : ℝ
  dt2 : ℝ
  wh1 : ℝ
  wt1 : ℝ
  wt2 : ℝ
  pm_nn : 0 ≤ pm
  pm_le : pm ≤ 1
  pp_nn : 0 ≤ pp
  pp_le : pp ≤ 1
  dh1_nn : 0 ≤ dh1
  dh2_nn : 0 ≤ dh2
  dt1_nn : 0 ≤ dt1
  dt2_nn : 0 ≤ dt2
  d_suma : dh1 + dh2 + dt1 + dt2 = 1
  wh1_nn : 0 ≤ wh1
  wt1_nn : 0 ≤ wt1
  wt2_nn : 0 ≤ wt2
  w_suma : wh1 + wt1 + wt2 = 1

variable (c : Cred)

/-- AZAR: P⁻(H) = 1/2. Lewis 2001, p. 173, premisa (5). -/
def AZAR : Prop := c.pm = 1/2
/-- NADA-NUEVO: P(H) = P⁻(H). Lewis 2001, p. 174, (L1); p. 173, (6). -/
def NADA_NUEVO : Prop := c.wh1 = c.pm
/-- NADA-SUEÑO: P*(H) = P⁻(H). Ackermans 2026, §2.1 (L1 aplicado al sueño). -/
def NADA_SUENO : Prop := c.dh1 + c.dh2 = c.pm
/-- MITAD: P(H) = 1/2. Lewis 2001, p. 174, (L2). -/
def MITAD : Prop := c.wh1 = 1/2
/-- IND: P(T1) = P(T2). Elga 2000, p. 144; Lewis 2001, p. 173, (1). -/
def IND : Prop := c.wt1 = c.wt2
/-- SUEÑO-IND: P*(H1) = P*(H2) y P*(T1) = P*(T2). Ackermans 2026, §3.1, segunda ruta
(indiferencia restringida de Elga 2004). -/
def SUENO_IND : Prop := c.dh1 = c.dh2 ∧ c.dt1 = c.dt2
/-- SUEÑO-INDEP: P*(H1) = P*(H)·P*(M). Ackermans 2026, §3.2. -/
def SUENO_INDEP : Prop := c.dh1 = (c.dh1 + c.dh2) * (c.dh1 + c.dt1)
/-- SUEÑO-H2>0: P*(H2) > 0. Ackermans 2026, §2.2. -/
def SUENO_H2 : Prop := 0 < c.dh2
/-- T2>0: P(T2) > 0. Halpern 2004, §1, p. 3 (darle 0 a e3 "seems quite unreasonable"). -/
def T2_POS : Prop := 0 < c.wt2
/-- COND-L: P⁺(H) = P(H | H1 ∨ T1). Lewis 2001, p. 173, (2). -/
def COND_L : Prop := 0 < c.wh1 + c.wt1 ∧ c.pp * (c.wh1 + c.wt1) = c.wh1
/-- E1: P⁺(H) = 1/2. Elga 2000, p. 145; Lewis 2001, p. 173, (E1). -/
def E1 : Prop := c.pp = 1/2
/-- COND-D: P(X) = P*(X | H1 ∨ T1 ∨ T2). Ackermans 2026, §2.3, ec. (1). -/
def COND_D : Prop :=
  c.dh2 < 1 ∧ c.wh1 * (1 - c.dh2) = c.dh1 ∧ c.wt1 * (1 - c.dh2) = c.dt1 ∧
    c.wt2 * (1 - c.dh2) = c.dt2

/-! ## H-A: el núcleo tercerista (Elga 2000, pp. 144–145) -/

/-- E1 + COND-L obligan a P(H1) = P(T1) (Elga 2000, p. 145). -/
theorem elga_paso1 (hc : COND_L c) (he : E1 c) : c.wh1 = c.wt1 := by
  obtain ⟨_, h⟩ := hc; unfold E1 at he; rw [he] at h; linarith

/-- IND + COND-L + E1 ⟹ P(H) = 1/3 (Elga 2000, p. 145). -/
theorem elga_tercio (hi : IND c) (hc : COND_L c) (he : E1 c) : c.wh1 = 1/3 := by
  have h := elga_paso1 c hc he
  have hs := c.w_suma; unfold IND at hi; linarith

/-- Choque H-A: {MITAD, IND, COND-L, E1} es inconsistente. -/
theorem choque_A (hm : MITAD c) (hi : IND c) (hc : COND_L c) (he : E1 c) : False := by
  have := elga_tercio c hi hc he; unfold MITAD at hm; linarith

/-- Choque H-A': {MITAD, T2>0, COND-L, E1} es inconsistente: sin usar la indiferencia. -/
theorem choque_A' (hm : MITAD c) (ht : T2_POS c) (hc : COND_L c) (he : E1 c) : False := by
  have h := elga_paso1 c hc he
  have hs := c.w_suma; unfold MITAD at hm; unfold T2_POS at ht; linarith

/-! ## H-B: la posición lewisiana da P⁺(H) = 2/3 (Lewis 2001, p. 174, L6) -/

theorem lewis_dos_tercios (hm : MITAD c) (hi : IND c) (hc : COND_L c) : c.pp = 2/3 := by
  obtain ⟨_, h⟩ := hc
  have hs := c.w_suma; unfold MITAD at hm; unfold IND at hi
  have ht1 : c.wt1 = 1/4 := by linarith
  rw [hm, ht1] at h; linarith

/-! ## H-C: el argumento de Ackermans (2026), §2–§3 -/

/-- Ackermans 2026, §2.2–§2.3, ec. (4): AZAR + NADA-SUEÑO + SUEÑO-H2>0 + COND-D ⟹ P(H) < 1/2. -/
theorem ackermans_menor_mitad (ha : AZAR c) (hn : NADA_SUENO c) (h2 : SUENO_H2 c)
    (hd : COND_D c) : c.wh1 < 1/2 := by
  obtain ⟨hlt, hh, _, _⟩ := hd
  unfold AZAR at ha; unfold NADA_SUENO at hn; unfold SUENO_H2 at h2
  have hpos : 0 < 1 - c.dh2 := by linarith
  by_contra hcon
  have hcon : 1/2 ≤ c.wh1 := not_lt.mp hcon
  have := mul_le_mul_of_nonneg_right hcon hpos.le
  nlinarith

/-- La refutación de Ackermans contra el mitadismo lewisiano:
{AZAR, NADA-NUEVO, NADA-SUEÑO, SUEÑO-H2>0, COND-D} es inconsistente (MUS 4 de Z3). -/
theorem ackermans_choque (ha : AZAR c) (hl : NADA_NUEVO c) (hn : NADA_SUENO c)
    (h2 : SUENO_H2 c) (hd : COND_D c) : False := by
  have := ackermans_menor_mitad c ha hn h2 hd
  unfold NADA_NUEVO at hl; unfold AZAR at ha; linarith

/-- Hallazgo F3 (MUS 12 de Z3): el choque NO necesita la moneda justa.
NADA-NUEVO + NADA-SUEÑO + SUEÑO-H2>0 + COND-D obligan a P(T2) = 0. -/
theorem ackermans_sin_azar (hl : NADA_NUEVO c) (hn : NADA_SUENO c) (h2 : SUENO_H2 c)
    (hd : COND_D c) : c.wt2 = 0 := by
  obtain ⟨hlt, hh, _, ht2⟩ := hd
  unfold NADA_NUEVO at hl; unfold NADA_SUENO at hn; unfold SUENO_H2 at h2
  have e1 : (c.dh1 + c.dh2) * (1 - c.dh2) = c.dh1 := by rw [hn, ← hl]; exact hh
  have e2 : c.dh2 * (1 - c.dh1 - c.dh2) = 0 := by linear_combination e1
  rcases mul_eq_zero.mp e2 with h | h
  · linarith
  · have hs := c.d_suma
    have hdt2 : c.dt2 = 0 := by linarith [c.dt1_nn, c.dt2_nn]
    rw [hdt2] at ht2
    have hpos : (1 - c.dh2) ≠ 0 := by linarith
    rcases mul_eq_zero.mp ht2 with h' | h'
    · exact h'
    · exact absurd h' hpos

/-- Hallazgo F3: la independencia del §3.2 es redundante: la implica la indiferencia del §3.1. -/
theorem indep_redundante (hi : SUENO_IND c) : SUENO_INDEP c := by
  obtain ⟨hh, ht⟩ := hi
  unfold SUENO_INDEP
  have hs := c.d_suma
  have h12 : c.dh1 + c.dt1 = 1/2 := by linarith
  rw [h12, ← hh]; ring

/-- Ackermans 2026, §3, sin la independencia: AZAR + NADA-SUEÑO + SUEÑO-IND + COND-D ⟹ P(H) = 1/3. -/
theorem ackermans_tercio (ha : AZAR c) (hn : NADA_SUENO c) (hi : SUENO_IND c)
    (hd : COND_D c) : c.wh1 = 1/3 := by
  obtain ⟨hlt, hh, _, _⟩ := hd
  obtain ⟨hi1, _⟩ := hi
  unfold AZAR at ha; unfold NADA_SUENO at hn
  have hd2 : c.dh2 = 1/4 := by linarith
  have hd1 : c.dh1 = 1/4 := by linarith
  rw [hd2, hd1] at hh; linarith

/-- La salida lewisiana obliga a P*(H2) = 0 (MITAD + AZAR + NADA-SUEÑO + COND-D). -/
theorem escape_lewisiano (ha : AZAR c) (hn : NADA_SUENO c) (hd : COND_D c)
    (hm : MITAD c) : c.dh2 = 0 := by
  obtain ⟨_, hh, _, _⟩ := hd
  unfold AZAR at ha; unfold NADA_SUENO at hn; unfold MITAD at hm
  rw [hm] at hh; linarith

/-- …pero la indiferencia del sueño (que Lewis acepta despierto) da P*(H2) = 1/4. -/
theorem indiferencia_da_H2 (ha : AZAR c) (hn : NADA_SUENO c) (hi : SUENO_IND c) :
    c.dh2 = 1/4 := by
  obtain ⟨hh, _⟩ := hi; unfold AZAR at ha; unfold NADA_SUENO at hn; linarith

/-! ## Modelos: cada posición es coherente (testigos numéricos) -/

/-- Tercerista completo (MSS 20 de Z3): cumple todo salvo NADA-NUEVO y MITAD. -/
noncomputable def tercerista : Cred where
  pm := 1/2; pp := 1/2; dh1 := 1/4; dh2 := 1/4; dt1 := 1/4; dt2 := 1/4
  wh1 := 1/3; wt1 := 1/3; wt2 := 1/3
  pm_nn := by norm_num
  pm_le := by norm_num
  pp_nn := by norm_num
  pp_le := by norm_num
  dh1_nn := by norm_num
  dh2_nn := by norm_num
  dt1_nn := by norm_num
  dt2_nn := by norm_num
  d_suma := by norm_num
  wh1_nn := by norm_num
  wt1_nn := by norm_num
  wt2_nn := by norm_num
  w_suma := by norm_num

theorem tercerista_coherente :
    AZAR tercerista ∧ NADA_SUENO tercerista ∧ IND tercerista ∧ SUENO_IND tercerista ∧
    SUENO_INDEP tercerista ∧ SUENO_H2 tercerista ∧ T2_POS tercerista ∧
    COND_L tercerista ∧ E1 tercerista ∧ COND_D tercerista := by
  simp only [AZAR, NADA_SUENO, IND, SUENO_IND, SUENO_INDEP, SUENO_H2, T2_POS, COND_L, E1,
    COND_D, tercerista]
  norm_num

/-- Lewisiano que rechaza L1 en el sueño (MSS 16): soñando, P*(H) = 2/3. -/
noncomputable def lewis_sin_nada_sueno : Cred where
  pm := 1/2; pp := 2/3; dh1 := 1/3; dh2 := 1/3; dt1 := 1/6; dt2 := 1/6
  wh1 := 1/2; wt1 := 1/4; wt2 := 1/4
  pm_nn := by norm_num
  pm_le := by norm_num
  pp_nn := by norm_num
  pp_le := by norm_num
  dh1_nn := by norm_num
  dh2_nn := by norm_num
  dt1_nn := by norm_num
  dt2_nn := by norm_num
  d_suma := by norm_num
  wh1_nn := by norm_num
  wt1_nn := by norm_num
  wt2_nn := by norm_num
  w_suma := by norm_num

theorem lewis_sin_nada_sueno_coherente :
    AZAR lewis_sin_nada_sueno ∧ NADA_NUEVO lewis_sin_nada_sueno ∧ MITAD lewis_sin_nada_sueno ∧
    IND lewis_sin_nada_sueno ∧ SUENO_IND lewis_sin_nada_sueno ∧
    SUENO_INDEP lewis_sin_nada_sueno ∧ SUENO_H2 lewis_sin_nada_sueno ∧
    T2_POS lewis_sin_nada_sueno ∧ COND_L lewis_sin_nada_sueno ∧ COND_D lewis_sin_nada_sueno := by
  simp only [AZAR, NADA_NUEVO, MITAD, IND, SUENO_IND, SUENO_INDEP, SUENO_H2, T2_POS, COND_L,
    COND_D, lewis_sin_nada_sueno]
  norm_num

/-- Lewisiano que niega la indiferencia en el sueño y pone P*(H2) = 0 (MSS 4). -/
noncomputable def lewis_h2_cero : Cred where
  pm := 1/2; pp := 2/3; dh1 := 1/2; dh2 := 0; dt1 := 1/4; dt2 := 1/4
  wh1 := 1/2; wt1 := 1/4; wt2 := 1/4
  pm_nn := by norm_num
  pm_le := by norm_num
  pp_nn := by norm_num
  pp_le := by norm_num
  dh1_nn := by norm_num
  dh2_nn := by norm_num
  dt1_nn := by norm_num
  dt2_nn := by norm_num
  d_suma := by norm_num
  wh1_nn := by norm_num
  wt1_nn := by norm_num
  wt2_nn := by norm_num
  w_suma := by norm_num

theorem lewis_h2_cero_coherente :
    AZAR lewis_h2_cero ∧ NADA_NUEVO lewis_h2_cero ∧ NADA_SUENO lewis_h2_cero ∧
    MITAD lewis_h2_cero ∧ IND lewis_h2_cero ∧ T2_POS lewis_h2_cero ∧
    COND_L lewis_h2_cero ∧ COND_D lewis_h2_cero := by
  simp only [AZAR, NADA_NUEVO, NADA_SUENO, MITAD, IND, T2_POS, COND_L, COND_D, lewis_h2_cero]
  norm_num

/-- Lewisiano que no condiciona al despertar (MSS 18): sus creencias soñando son libres. -/
noncomputable def lewis_sin_cond_d : Cred where
  pm := 1/2; pp := 2/3; dh1 := 1/4; dh2 := 1/4; dt1 := 1/4; dt2 := 1/4
  wh1 := 1/2; wt1 := 1/4; wt2 := 1/4
  pm_nn := by norm_num
  pm_le := by norm_num
  pp_nn := by norm_num
  pp_le := by norm_num
  dh1_nn := by norm_num
  dh2_nn := by norm_num
  dt1_nn := by norm_num
  dt2_nn := by norm_num
  d_suma := by norm_num
  wh1_nn := by norm_num
  wt1_nn := by norm_num
  wt2_nn := by norm_num
  w_suma := by norm_num

theorem lewis_sin_cond_d_coherente :
    AZAR lewis_sin_cond_d ∧ NADA_NUEVO lewis_sin_cond_d ∧ NADA_SUENO lewis_sin_cond_d ∧
    MITAD lewis_sin_cond_d ∧ IND lewis_sin_cond_d ∧ SUENO_IND lewis_sin_cond_d ∧
    SUENO_INDEP lewis_sin_cond_d ∧ SUENO_H2 lewis_sin_cond_d ∧ T2_POS lewis_sin_cond_d ∧
    COND_L lewis_sin_cond_d := by
  simp only [AZAR, NADA_NUEVO, NADA_SUENO, MITAD, IND, SUENO_IND, SUENO_INDEP, SUENO_H2, T2_POS,
    COND_L, lewis_sin_cond_d]
  norm_num

/-- Doble mitadista (Bostrom 2007): coherente si rechaza COND-L. -/
noncomputable def doble_mitad : Cred where
  pm := 1/2; pp := 1/2; dh1 := 1/2; dh2 := 0; dt1 := 1/4; dt2 := 1/4
  wh1 := 1/2; wt1 := 1/4; wt2 := 1/4
  pm_nn := by norm_num
  pm_le := by norm_num
  pp_nn := by norm_num
  pp_le := by norm_num
  dh1_nn := by norm_num
  dh2_nn := by norm_num
  dt1_nn := by norm_num
  dt2_nn := by norm_num
  d_suma := by norm_num
  wh1_nn := by norm_num
  wt1_nn := by norm_num
  wt2_nn := by norm_num
  w_suma := by norm_num

theorem doble_mitad_coherente :
    AZAR doble_mitad ∧ NADA_NUEVO doble_mitad ∧ MITAD doble_mitad ∧ IND doble_mitad ∧
    T2_POS doble_mitad ∧ E1 doble_mitad ∧ ¬ COND_L doble_mitad := by
  simp only [AZAR, NADA_NUEVO, MITAD, IND, T2_POS, E1, COND_L, doble_mitad]
  norm_num

/-! ## H-D (Luna 2020, §2–5): núcleo formal

Si "cara" y "despertar-cara" son el mismo evento de un único espacio de
probabilidad, ninguna probabilidad puede darles 1/2 y 1/3. El argumento
sustantivo de Luna (que son co-implicados vía la ley fuerte de los grandes
números) NO se formaliza aquí: queda marcado NO VERIFICADO. -/

theorem luna_nucleo {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (A B : Set Ω) (hAB : A = B) (hA : μ A = 1/2) (hB : μ B = 1/3) : False := by
  subst hAB
  rw [hA] at hB
  have : (1/2 : ENNReal) ≠ 1/3 := by
    rw [ne_eq, ENNReal.div_eq_div_iff] <;> norm_num
  exact this hB

end SleepingBeauty

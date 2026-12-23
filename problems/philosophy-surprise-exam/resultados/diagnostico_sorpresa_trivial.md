# F9b — Diagnóstico posterior de sorpresa trivial (`H1`) en las `16` variantes

> **Aviso metodológico:** este es un **diagnóstico posterior a la auditoría independiente** (`review/claude_review.md`, hallazgo `H1`, y comprobaciones de `review/F9b-correcciones.md`, `2026-12-22`). **NO es una prueba `C` nueva** y **NO cambia ningún veredicto congelado** en `resultados/matriz_principal.{json,md}` (ni en `v1/v2/v3`).

## Pregunta evaluada
En el **modelo testigo principal** de cada variante, ¿puede **fallar** la cláusula de sorpresa (`S`, `S_K`, `σ`, o las cláusulas de no-predicción de Chow) en algún mundo de día de examen?

- **`SÍ`**: existe un mundo del modelo (o de la clase del testigo) donde la sorpresa falla.
- **`NO`**: la sorpresa es automáticamente verdadera en todos los mundos de examen del modelo testigo principal (no puede fallar; no restringe el modelo).
- **`NO APLICA`**: la variante es una refutación sintáctica y no posee modelo testigo consistente del anuncio.

## Tabla completa (`16` variantes)

| Variante | ¿Puede fallar la sorpresa? | Modelo testigo principal | Teorema Lean 4 | Contraste / nota |
|---|---|---|---|---|
| `F1-KM-D3` | **`NO APLICA`** | Refutación sintáctica (`diag_D3`) | `F1KM_refuta_D3` | Sin modelo consistente del anuncio `D3`. |
| `F1-KM-D5` | **`NO APLICA`** | Refutación sintáctica (`diag_D5`) | `F1KM_D5_inconsistente` | Inconsistente con `S1–S3` (y con `T + R1`). |
| `F1-FB` | **`NO APLICA`** | Refutación sintáctica (`diag_FB`) | `F1FB_H1b_minimo` | Prueba `⊢ ¬S_auto` para todo `N ≥ 1`. |
| `F1-HM` | **`SÍ`** | `evalHM` con `I1' ∧ I4'` (`N ≥ 2`) | `F1HM_I4_descarta_ultimo` | La sorpresa falla en el último día `E_{N−1}` (descartado). |
| `F2-Q` | **`NO`** | `m_F2Q N` (`∀ N ≥ 1`) | `DiagF9b_F2Q_S_trivial` | En `m_F2Q N`, `S w` vale en **todos** los mundos (por `wnone = N`). **Contraste:** **`SÍ`** en `mQ2_F9b` (`¬S 1`, `DiagF9b_F2Q_mQ2_reduce`). |
| `F2-B` | **`NO`** | `m_semana N` (`∀ N ≥ 2`) | `DiagF9b_m_semana_S_trivial` | `d = 0` confunde `0` con `1`; `d ≥ 1` confunde `d` con `wnone = N`. **Contraste:** **`SÍ`** en baraja `C7` (`Fin N`, sin `wnone`). |
| `F2-C` | **`NO`** | `m_chow_fuerte` (`Fin 3`, `S5`) | `DiagF9b_m_chow_fuerte_S_trivial` | Ambas cláusulas de sorpresa valen en `{0, 1, 2}`; `AnuncioChow` solo falla en `2` por `¬(P1 ∨ P2)`. |
| `F3-WS` | **`NO`** | `m_semana N` (`∀ N ≥ 2`) | `DiagF9b_m_semana_S_trivial` | Igual que `F2-B`. **Contraste:** **`SÍ`** en baraja `C7` (`Fin N`, sin `wnone`). |
| `F3-BS` | **`SÍ`** | `m_BS_lineal N` (`0 ← … ← N − 1`) | `F3BS_punto_fijo_lineal` | Falla en **todos** los mundos (`K ¬S_B`); es modelo negativo (`C1/C2 = FD`). |
| `F3-MIX` | **`NO`** | `m_F3KB_dos_niveles N` y `m_F3KB_derrota N` | `DiagF9b_F3MIX_S_K_trivial`, `DiagF9b_F3MIX_anuncioK_es_E_exacto` | En ambos modelos, `Anuncio_K w ↔ E_exacto w` (`S_K` no restringe nada). **Contraste:** **`SÍ`** en baraja `C7` (`Fin N`, sin `wnone`). |
| `F4-PAL` | **`SÍ`** | `X_inicial N` / `paso_PAL` (`N ≥ 2`) | `F4PAL_una_actualizacion`, `F4PAL_fallo_exito_C5` | El último día `N − 1` pierde la sorpresa (y `N − 2` tras actualizar). |
| `F4-TOP` | **`NO`** (`C1–C2`) / **`SÍ`** (`C3/C5`, `N` días) | `baseIndiscreto2` / `baseCofinitaNat` (`C1–C2`); `baseMixto3'` (`C3/C5`) | `F4TOP_indiscreto_2_nucleo_total`, `Bateria_F4TOP_C3_C5_nucleo_propio`, `F4TOP_N_dias_nucleo_vacio` | Sin puntos aislados (`d_∞ = X`) nunca falla; en `baseMixto3'` falla en `2`; en `baseDias N` falla en todo punto. |
| `F5-KK` | **`SÍ`** | `m_margen N` (`Fin N`, `N ≥ 3`) | `DiagF9b_F5KK_m_margen_S_puede_fallar` | En `Fin N` sin `wnone`, `¬S (N − 1)` vale para todo `N ≥ 1`. |
| `F6-KR` | **`NO`** (en `{0, 1}` de `V_KR_bloqueo`) / **`SÍ`** (clase `GL`) | `V_KR_bloqueo N d` (`Fin 2`); clase `GL` con refuerzo | `F6KR_bloqueo_penultimo`, `F6KR_ultimo_dia_con_noPr_neq` | En los 2 mundos del testigo `V_KR_bloqueo` vale `S`; en la clase `GL` con refuerzo, `E_{N−1}` sí refuta `S`. |
| `F6-DZ` | **`NO`** (días de `m_S5_R N`) | `m_S5_R N` (`Run N`) | `DiagF9b_F6DZ_mS5R_S_trivial_en_dias` | Por `none_run N`, la cláusula de sorpresa de `sigma_S5` vale en todo día `d < N` (`sigma_S5` solo falla en `none_run` por `¬isDay`). **Contraste:** **`SÍ`** en `m_S5_D N` (`C7`). |
| `F7-RAM` | **`SÍ`** | `M_SEP3` (árbol de Beth, 3 hojas) | `F7RAM_modelo_3dias_satisfacible` | `¬phi3` vale en la raíz de `M_SEP3` (en la rama `¬p_1, ¬p_2`, se sabe `p_3`). |

## Causa estructural común (hallazgo de F9b)

No es exclusivo de `F3-MIX`: **siempre que el modelo testigo incluye un mundo sin examen (`wnone` / `none_run`) que permanece accesible por `R_K` (o `R_d`) en la víspera de cada día de examen, la sorpresa epistémica `¬K_d E_d` se cumple sola y deja de restringir nada.** Eso afecta a los testigos principales de cinco variantes (`F3-MIX`, `F2-Q`, `F2-B`, `F3-WS` y `F6-DZ`, además de `m_chow_fuerte` en `F2-C` por las dos clases de equivalencia y de los espacios sin puntos aislados en `F4-TOP`).

Por contraste, los modelos sin mundo sin examen (`F1-HM`, `F3-BS`, `F4-PAL`, `F5-KK`, `F7-RAM` y los testigos de baraja `C7` sobre `Fin N`) **sí** admiten mundos donde la sorpresa falla — y en `F2-Q`, el modelo alternativo `mQ2_F9b` (`DiagF9b_F2Q_mQ2_reduce`) muestra que basta aislar el día `1` para tener `¬S 1` (aunque `R 0` sigue sin descartar `wnone = 2`).

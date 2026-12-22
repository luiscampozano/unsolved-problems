# F5 — Matriz certificada `13 × 11` y análisis de `H6` / robustez

- **Generado por:** `scripts/generar_matriz.py` (no editar a mano).
- **Fuente de teoremas verificada:** `lean/teoremas.txt` (`146` teoremas).
- **Exclusión:** `F5-NC` queda fuera del cuerpo principal (solo apéndice).
- **Leyenda:** `P` = `PASA` · `FD` = `FALLO POR DISEÑO` · `F!` = `FALLO DESCUBIERTO` · `FA` = `FUERA DE ALCANCE`.
- **Nota de alcance:** *sin* clasificación en `(a)/(b)/(c)` (reservada para F8).

## 1. Matriz resumida (`13 × 11 = 143` casillas)

| Variante | Fam. | Fidelidad | C1 | C2 | C3 | C4 | C5 | C6 | C7 | C8 | C9 | C10a | C10b | P / FD / F! / FA |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `F1-KM` | F1 | DIRECTA / INDIRECTA | FD | FD | FD | P | FD | FD | F! | FA | F! | FA | FA | 1 / 5 / 2 / 3 |
| `F1-FB` | F1 | DIRECTA / INDIRECTA | FD | FD | FD | P | FD | FD | F! | FA | F! | FA | FA | 1 / 5 / 2 / 3 |
| `F1-HM` | F1 | DIRECTA | P | P | P | P | F! | F! | P | FA | P | FA | FA | 6 / 0 / 2 / 3 |
| `F2-Q` | F2 | DIRECTA / INDIRECTA | P | P | F! | P | FD | P | P | P | P | P | FA | 8 / 1 / 1 / 1 |
| `F2-BC` | F2 | DIRECTA | P | P | P | P | P | F! | P | P | P | F! | FA | 8 / 0 / 2 / 1 |
| `F3-WS` | F3 | DIRECTA | P | P | P | P | P | F! | P | F! | P | F! | FA | 7 / 0 / 3 / 1 |
| `F3-KB` | F3 | INDIRECTA* | P | P | P | P | P | P | P | P | P | P | FA | 10 / 0 / 0 / 1 |
| `F4-PAL` | F4 | DIRECTA / INDIRECTA | P | P | P | P | FD | F! | P | FA | P | P | FA | 7 / 1 / 1 / 2 |
| `F4-TOP` | F4 | DIRECTA | P | P | P | P | P | F! | F! | FA | P | FA | P | 7 / 0 / 2 / 2 |
| `F5-KK` | F5 | INDIRECTA* | P | P | P | P | P | F! | P | F! | P | P | FA | 8 / 0 / 2 / 1 |
| `F6-KR` | F6 | DIRECTA | P | P | P | FD | P | F! | P | FA | P | FA | FA | 6 / 1 / 1 / 3 |
| `F6-DZ` | F6 | DIRECTA | P | P | F! | P | P | P | P | FA | P | FA | FA | 7 / 0 / 1 / 3 |
| `F7-RAM` | F7 | DIRECTA / INDIRECTA | P | P | P | FD | P | F! | F! | FA | P | FA | FA | 5 / 1 / 2 / 3 |
| **Totales (`P/FD/F!/FA`)** | — | — | 11/2/0/0 | 11/2/0/0 | 9/2/2/0 | 11/2/0/0 | 8/4/1/0 | 3/2/8/0 | 9/0/4/0 | 3/0/2/8 | 11/0/2/0 | 4/0/2/7 | 1/0/0/12 | **81 / 14 / 21 / 27** |

**Control de integridad:** `13 × 11 = 143` casillas; respaldos: `LEAN` = 102, `LEAN+TEXTO` = 14, `TEXTO` = 27, `ARGUMENTO` = 0; casillas solo `ARGUMENTO` = 0.

## 2. Desglose en 3 niveles de `(F7-RAM, C4)`

| Nivel evaluado | Resultado en Lean 4 | Teorema de respaldo |
|---|---|---|
| (1) Modelo finito de 3 días `M_SEP3` | Valen `p_3 ∨ ¬p_3`, `T` y `Cierre`; **falla bivalencia semántica** (`⊭ p_3`, `⊭ ¬p_3`) | `F7RAM_no_bivalencia_p3_y_LEM_finito`, `F7RAM_T_y_Cierre_S5` |
| (2) Todo poset/árbol de Beth **finito** | Valen **todas** las tautologías clásicas proposicionales | `F7RAM_beth_finito_tautologias_clasicas` |
| (3) Clase general `IS6`/`CEPAL` (incl. árboles infinitos `M_inf`) | **Falla incluso `p_3 ∨ ¬p_3` objeto** (`FALLO POR DISEÑO`, Ramezanian 2013 §1.1 `A1`, §3) | `F7RAM_beth_infinito_refuta_LEM_objeto`, `F7RAM_T_y_Cierre_S5` |

## 3. Hipótesis `H6` y análisis de robustez (`a`, `b`, `c`)

- **Veredicto `H6` (base `13 × 11`):** ninguna variante pasa las 11 pruebas (`0` de `13`). Máximo alcanzado: **`10/11`** por `F3-KB`.
- **Variantes consistentes (`C1 = PASA`):** `11` de `13` (`F1-HM, F2-Q, F2-BC, F3-WS, F3-KB, F4-PAL, F4-TOP, F5-KK, F6-KR, F6-DZ, F7-RAM`).
- **Frontera de Pareto (consistentes):** `F3-KB, F4-TOP`.
- **Pares consistentes incomparables (base `13 × 11`):** **`31`** pares a nivel de variante (`16` pares entre familias distintas).

### 3.1 Pares consistentes incomparables en la base (`13 × 11`)

| Par incomparable | PASA solo el 1.º | PASA solo el 2.º |
|---|---|---|
| `F1-HM` vs. `F2-Q` | `C3` | `C6, C8, C10a` |
| `F1-HM` vs. `F4-TOP` | `C7` | `C5, C10b` |
| `F1-HM` vs. `F6-KR` | `C4` | `C5` |
| `F1-HM` vs. `F6-DZ` | `C3` | `C5, C6` |
| `F1-HM` vs. `F7-RAM` | `C4, C7` | `C5` |
| `F2-Q` vs. `F2-BC` | `C6, C10a` | `C3, C5` |
| `F2-Q` vs. `F3-WS` | `C6, C8, C10a` | `C3, C5` |
| `F2-Q` vs. `F4-PAL` | `C6, C8` | `C3` |
| `F2-Q` vs. `F4-TOP` | `C6, C7, C8, C10a` | `C3, C5, C10b` |
| `F2-Q` vs. `F5-KK` | `C6, C8` | `C3, C5` |
| `F2-Q` vs. `F6-KR` | `C4, C6, C8, C10a` | `C3, C5` |
| `F2-Q` vs. `F6-DZ` | `C8, C10a` | `C5` |
| `F2-Q` vs. `F7-RAM` | `C4, C6, C7, C8, C10a` | `C3, C5` |
| `F2-BC` vs. `F4-PAL` | `C5, C8` | `C10a` |
| `F2-BC` vs. `F4-TOP` | `C7, C8` | `C10b` |
| `F2-BC` vs. `F5-KK` | `C8` | `C10a` |
| `F2-BC` vs. `F6-DZ` | `C3, C8` | `C6` |
| `F3-WS` vs. `F4-PAL` | `C5` | `C10a` |
| `F3-WS` vs. `F4-TOP` | `C7` | `C10b` |
| `F3-WS` vs. `F6-DZ` | `C3` | `C6` |
| `F3-KB` vs. `F4-TOP` | `C6, C7, C8, C10a` | `C10b` |
| `F4-PAL` vs. `F4-TOP` | `C7, C10a` | `C5, C10b` |
| `F4-PAL` vs. `F6-KR` | `C4, C10a` | `C5` |
| `F4-PAL` vs. `F6-DZ` | `C3, C10a` | `C5, C6` |
| `F4-PAL` vs. `F7-RAM` | `C4, C7, C10a` | `C5` |
| `F4-TOP` vs. `F5-KK` | `C10b` | `C7, C10a` |
| `F4-TOP` vs. `F6-KR` | `C4, C10b` | `C7` |
| `F4-TOP` vs. `F6-DZ` | `C3, C10b` | `C6, C7` |
| `F5-KK` vs. `F6-DZ` | `C3, C10a` | `C6` |
| `F6-KR` vs. `F6-DZ` | `C3` | `C4, C6` |
| `F6-DZ` vs. `F7-RAM` | `C4, C6, C7` | `C3` |

### 3.2 Robustez `(a)` sin variantes `INDIRECTA` (`F3-KB`, `F5-KK`) y `(b)` solo `LEAN`

- **`(a)` Sin `INDIRECTA` (`11` variantes, `9` consistentes):** ninguna pasa las 11; máximo **`8/11`** por `F2-Q`, `F2-BC`. Frontera de Pareto: `F2-Q, F2-BC, F4-PAL, F4-TOP, F6-DZ`. Pares incomparables: **`26`**.
- **`(b)` Solo casillas `LEAN`/`LEAN+TEXTO`:** idéntico a la base (`True`), pues el 100 % de las casillas `PASA`, `FD` y `F!` tiene respaldo en Lean 4.

### 3.3 Robustez `(c)` — *Leave-one-out* (quitando una prueba `C` cada vez)

| Prueba omitida | Máx. (13 var.) | ¿10/10 (13)? | Pares incomp. (13) | Máx. (11 no-ind.) | ¿10/10 (11)? | Pares incomp. (11) |
|---|---|---|---|---|---|---|
| sin `C1` | `9/10` (F3-KB) | NO | 31 | `7/10` (F2-Q, F2-BC) | NO | 26 |
| sin `C2` | `9/10` (F3-KB) | NO | 31 | `7/10` (F2-Q, F2-BC) | NO | 26 |
| sin `C3` | `9/10` (F3-KB) | NO | 25 | `8/10` (F2-Q) | NO | 20 |
| sin `C4` | `9/10` (F3-KB) | NO | 30 | `7/10` (F2-Q, F2-BC) | NO | 25 |
| sin `C5` | `9/10` (F3-KB) | NO | 25 | `8/10` (F2-Q) | NO | 20 |
| sin `C6` | `9/10` (F3-KB) | NO | 28 | `8/10` (F2-BC) | NO | 24 |
| sin `C7` | `9/10` (F3-KB) | NO | 28 | `7/10` (F2-Q, F2-BC, F4-TOP) | NO | 23 |
| sin `C8` | `9/10` (F3-KB) | NO | 30 | `7/10` (F2-Q, F2-BC, F3-WS, F4-PAL, F4-TOP, F6-DZ) | NO | 26 |
| sin `C9` | `9/10` (F3-KB) | NO | 31 | `7/10` (F2-Q, F2-BC) | NO | 26 |
| sin `C10a` | `9/10` (F3-KB) | NO | 28 | `8/10` (F2-BC) | NO | 24 |
| sin `C10b` | `10/10` (F3-KB) | SÍ (F3-KB) | 27 | `8/10` (F2-Q, F2-BC) | NO | 24 |

- **Pares incomparables que sobreviven a TODAS las eliminaciones de 1 prueba (sobre 13):** **`9`** — `F2-Q vs F2-BC`, `F2-Q vs F3-WS`, `F2-Q vs F4-TOP`, `F2-Q vs F5-KK`, `F2-Q vs F6-KR`, `F2-Q vs F7-RAM`, `F4-PAL vs F4-TOP`, `F4-PAL vs F6-DZ`, `F4-TOP vs F6-DZ`.
- **Pares que dejan de ser incomparables al omitir una sola prueba (sobre 13):** `F1-HM vs F2-Q` (cae sin `C3`); `F1-HM vs F4-TOP` (cae sin `C7`); `F1-HM vs F6-DZ` (cae sin `C3`); `F1-HM vs F6-KR` (cae sin `C4, C5`); `F1-HM vs F7-RAM` (cae sin `C5`); `F2-BC vs F4-PAL` (cae sin `C10a`); `F2-BC vs F4-TOP` (cae sin `C10b`); `F2-BC vs F5-KK` (cae sin `C8, C10a`); `F2-BC vs F6-DZ` (cae sin `C6`); `F2-Q vs F4-PAL` (cae sin `C3`); `F2-Q vs F6-DZ` (cae sin `C5`); `F3-KB vs F4-TOP` (cae sin `C10b`); `F3-WS vs F4-PAL` (cae sin `C5, C10a`); `F3-WS vs F4-TOP` (cae sin `C7, C10b`); `F3-WS vs F6-DZ` (cae sin `C3, C6`); `F4-PAL vs F6-KR` (cae sin `C5`); `F4-PAL vs F7-RAM` (cae sin `C5`); `F4-TOP vs F5-KK` (cae sin `C10b`); `F4-TOP vs F6-KR` (cae sin `C7`); `F5-KK vs F6-DZ` (cae sin `C6`); `F6-DZ vs F7-RAM` (cae sin `C3`); `F6-KR vs F6-DZ` (cae sin `C3`).
- **Pares incomparables que sobreviven a TODAS las eliminaciones de 1 prueba (sobre 11 sin `INDIRECTA`):** **`8`** — `F2-Q vs F2-BC`, `F2-Q vs F3-WS`, `F2-Q vs F4-TOP`, `F2-Q vs F6-KR`, `F2-Q vs F7-RAM`, `F4-PAL vs F4-TOP`, `F4-PAL vs F6-DZ`, `F4-TOP vs F6-DZ`.
- **Pares que dejan de ser incomparables al omitir una sola prueba (sobre 11 sin `INDIRECTA`):** `F1-HM vs F2-Q` (cae sin `C3`); `F1-HM vs F4-TOP` (cae sin `C7`); `F1-HM vs F6-DZ` (cae sin `C3`); `F1-HM vs F6-KR` (cae sin `C4, C5`); `F1-HM vs F7-RAM` (cae sin `C5`); `F2-BC vs F4-PAL` (cae sin `C10a`); `F2-BC vs F4-TOP` (cae sin `C10b`); `F2-BC vs F6-DZ` (cae sin `C6`); `F2-Q vs F4-PAL` (cae sin `C3`); `F2-Q vs F6-DZ` (cae sin `C5`); `F3-WS vs F4-PAL` (cae sin `C5, C10a`); `F3-WS vs F4-TOP` (cae sin `C7, C10b`); `F3-WS vs F6-DZ` (cae sin `C3, C6`); `F4-PAL vs F6-KR` (cae sin `C5`); `F4-PAL vs F7-RAM` (cae sin `C5`); `F4-TOP vs F6-KR` (cae sin `C7`); `F6-DZ vs F7-RAM` (cae sin `C3`); `F6-KR vs F6-DZ` (cae sin `C3`).

## 4. Las 5 casillas más dudosas (y precaución adicional)

1. **`(F3-KB, C4)` → `PASA`:** Depende de evaluar C4 sobre el conocimiento duro K (S5) y no sobre la creencia revisable B (KD45), que rechaza T (F3KB_modelo_dos_niveles). Si se evaluara sobre la actitud que recibe el anuncio (B), pasaria a FALLO POR DISEÑO.
2. **`(F3-KB, C10a)` → `PASA`:** Es variante INDIRECTA (reconstruccion propia sin texto abierto de Kripke 2011 ni Baltag–Smets 2010). Pasa en m_F3KB_dos_niveles (donde Ret_B se cumple), pero falla Ret_B en m_F3KB_derrota, que es justamente el modelo de evidencia derrotadora.
3. **`(F6-KR, C4)` → `FALLO POR DISEÑO`:** Distingue entre factividad interna de Pr en GL (donde GL + T ⊢ ⊥, probado en Bateria_GL_con_T_inconsistente) y la metateoria aritmetica clasica de Kritchman y Raz (donde los autores no pretenden que Pr sea T). Evaluar T sobre la metateoria cambiaria esta casilla a PASA.
4. **`(F2-Q, C3)` → `FALLO DESCUBIERTO`:** El fallo de contenido informativo se demuestra sobre nuestro modelo m_F2Q N (R 0 universal). Aunque recoge la perdida de informacion al no saber el anuncio, no refuta necesariamente toda lectura filosofica posible de Quine (1953) o Williams (2007).
5. **`(F2-BC, C8)` → `PASA`:** F2-BC agrupa dos sub-variantes: Binkley (1968, A5c temporal) y Chow (1998, (‡) sincrónico). El PASA proviene de Chow (F2BC_chow_modelo_sin_KaKb); Binkley A5c por separado no resuelve C8 (F2BC_chow_KT).

> Precaución adicional en `(F6-KR, C3)`: el `PASA` depende de la hipótesis adicional explícita registrada en F4b (`¬Pr_{T,S}(m≠N)` o `(m=N → Pr_{T,S}(m≥N))` + `Con(T,S)`), porque sin ella existe el contramodelo `0 → 1` (`F6KR_contramodelo_sin_hipotesis_extra`). Esta pieza fue propuesta por la sesión coordinadora (Claude) y requiere revisión humana independiente.

## 5. Detalle certificado por casilla (`143` entradas)

### `F1-KM` — Kaplan–Montague (1960) — D3 y D5/S1–S3 (`M2`, `DIRECTA / INDIRECTA`)

| Criterio | Veredicto | Respaldo | Teoremas Lean 4 | Alcance y nota / cita |
|---|---|---|---|---|
| `C1` | `FALLO POR DISEÑO` | `LEAN+TEXTO` | `F1KM_refuta_D3`, `F1KM_D5_inconsistente` | **Cita:** Kaplan & Montague (1960), pp. 83–84 (D3, prueba de ¬D3), pp. 87–88 (D5 y S1–S3). **Alcance:** Variante F1-KM (D3 y D5/S1–S3). Diagnostico disolutivo: la formulacion autorreferencial D3 resulta refutable y D5 con S1–S3 es inconsistente. |
| `C2` | `FALLO POR DISEÑO` | `LEAN+TEXTO` | `F1KM_refuta_D3` | **Cita:** Kaplan & Montague (1960), pp. 83–84 (D3). **Alcance:** Variante F1-KM (D3). Al probarse ⊢ ¬D3, no hay ejecucion consistente bajo el anuncio D3. |
| `C3` | `FALLO POR DISEÑO` | `LEAN+TEXTO` | `F1KM_refuta_D3` | **Cita:** Kaplan & Montague (1960), pp. 83–84 (D3). **Alcance:** Variante F1-KM (D3). Sin modelo consistente sobreviviente de D3, no hay reduccion informativa consistente. |
| `C4` | `PASA` | `LEAN` | `Bateria_M2_clasica_T_Cierre` | **Alcance:** Formalismo M2 (rR1KT: clasica + T + cierre K). Conserva logica clasica (dne), factividad T (tAx) y cierre K (kPr) con consistencia validada en evalHM. |
| `C5` | `FALLO POR DISEÑO` | `LEAN+TEXTO` | `F1KM_refuta_D3`, `F1KM_D5_inconsistente` | **Cita:** Kaplan & Montague (1960), pp. 82–84 (D2–D3) y pp. 87–88 (D5). **Alcance:** Variante F1-KM (D3 y D5). La sorpresa autorreferencial sobre el propio anuncio se autoderriba por diseño en la lectura de K&M. |
| `C6` | `FALLO POR DISEÑO` | `LEAN+TEXTO` | `F1KM_D5_inconsistente` | **Cita:** Kaplan & Montague (1960), pp. 87–88 (D5, S1–S3). **Alcance:** Variante F1-KM (D5, El Conocedor, N=1). La forma mooreana sintactica D5 ↔ K_s(¬D5) es el nucleo inconsistente declarado con S1, S2 y S3. |
| `C7` | `FALLO DESCUBIERTO` | `LEAN` | `F1KM_refuta_D3` | **Alcance:** Variante F1-KM (D3 de 2 dias sin mundo sin examen). La refutacion de D3 no depende del mundo sin examen; fijar la fecha de antemano (L=D) no restaura consistencia. |
| `C8` | `FUERA DE ALCANCE` | `TEXTO` | — | **Alcance:** Formalismo M2. M2 carece de dos agentes sincronicos independientes K_a ≠ K_b; ks y km son tiempos de un unico estudiante con puente B4. |
| `C9` | `FALLO DESCUBIERTO` | `LEAN` | `Bateria_F1KM_C9_condicional_refuta_E` | **Alcance:** Variante F1-KM (D3 condicional de 2 dias). Incluso en forma condicional (E → S_cond), D3_cond con B1c–B4c refuta la existencia del examen (M ⊻ T). |
| `C10a` | `FUERA DE ALCANCE` | `TEXTO` | — | **Alcance:** Formalismo M2. El vocabulario de M2 (Pr y pares ks/km) no incluye operadores temporales indexados K_r, K_t para formular Ret_global. |
| `C10b` | `FUERA DE ALCANCE` | `TEXTO` | — | **Alcance:** Formalismo M2. Sintaxis modal finitaria sin topologia evidencial infinita ni derivada de Cantor d_∞. |

### `F1-FB` — Fitch (1964) / Chow (1998) / Breitner (2016) — gödelizada (`M2`, `DIRECTA / INDIRECTA`)

| Criterio | Veredicto | Respaldo | Teoremas Lean 4 | Alcance y nota / cita |
|---|---|---|---|---|
| `C1` | `FALLO POR DISEÑO` | `LEAN+TEXTO` | `F1FB_H1b_minimo` | **Cita:** Chow (1998), §2 p. 6 ((†)); Breitner (2016), pp. 4–5 (⊢ Neg P, N=2). **Alcance:** Variante F1-FB (∀ N ≥ 1, solo R1 + diagonal). Prueba ⊢ ¬S_auto para todo N ≥ 1: el enfoque disolutivo concluye que el anuncio autorreferencial es falso/inconsistente. |
| `C2` | `FALLO POR DISEÑO` | `LEAN+TEXTO` | `F1FB_H1b_minimo` | **Cita:** Chow (1998), §2 p. 6 ((†)); Breitner (2016), pp. 4–5. **Alcance:** Variante F1-FB (∀ N ≥ 1). Como ⊢ ¬S_auto, no admite ejecucion consistente junto con el anuncio. |
| `C3` | `FALLO POR DISEÑO` | `LEAN+TEXTO` | `F1FB_H1b_minimo` | **Cita:** Chow (1998), §2 p. 6 ((†)); Breitner (2016), pp. 4–5. **Alcance:** Variante F1-FB (∀ N ≥ 1). Sin satisfacibilidad del anuncio, no existe reduccion consistente de posibilidades. |
| `C4` | `PASA` | `LEAN` | `Bateria_M2_clasica_T_Cierre` | **Alcance:** Formalismo M2 (rR1KT: clasica + T + cierre K). Conserva logica clasica, factividad T y cierre K (consistencia verificada en evalHM). |
| `C5` | `FALLO POR DISEÑO` | `LEAN+TEXTO` | `F1FB_H1b_minimo` | **Cita:** Chow (1998), §2 p. 6 ((†)); Breitner (2016), pp. 4–5. **Alcance:** Variante F1-FB (∀ N ≥ 1). La sorpresa autorreferencial sobre el propio anuncio S se autorrefuta ya con R1 y lema diagonal. |
| `C6` | `FALLO POR DISEÑO` | `LEAN+TEXTO` | `F1FB_H1b_minimo` | **Cita:** Chow (1998), §2 p. 6 y §4 p. 9; Breitner (2016), pp. 4–5. **Alcance:** Variante F1-FB (instancia N=1). En N=1, F1FB_H1b_minimo 1 S deriva ⊢ ¬S; la lectura autorreferencial declara inconsistente incluso el caso de 1 dia. |
| `C7` | `FALLO DESCUBIERTO` | `LEAN` | `F1FB_H1b_minimo` | **Alcance:** Variante F1-FB (∀ N ≥ 1, sin mundo sin examen). La derivacion ⊢ ¬S no usa un mundo sin examen; fijar la fecha de antemano no impide la refutacion sintactica. |
| `C8` | `FUERA DE ALCANCE` | `TEXTO` | — | **Alcance:** Formalismo M2. M2 carece de dos agentes sincronicos independientes K_a ≠ K_b. |
| `C9` | `FALLO DESCUBIERTO` | `LEAN` | `Bateria_F1FB_C9_condicional_refuta_E` | **Alcance:** Variante F1-FB (∀ N ≥ 1, forma condicional). La variante condicional autorreferencial diag_FB_cond N S deriva ⊢ S → ¬E_unico_f N solo con R1. |
| `C10a` | `FUERA DE ALCANCE` | `TEXTO` | — | **Alcance:** Formalismo M2. Pr no posee indices temporales K_r, K_t para formular Ret_global. |
| `C10b` | `FUERA DE ALCANCE` | `TEXTO` | — | **Alcance:** Formalismo M2. Sintaxis modal finitaria sin topologia evidencial infinita ni derivada de Cantor d_∞. |

### `F1-HM` — Halpern–Moses (1986) — punto fijo I4' (`M2`, `DIRECTA`)

| Criterio | Veredicto | Respaldo | Teoremas Lean 4 | Alcance y nota / cita |
|---|---|---|---|---|
| `C1` | `PASA` | `LEAN` | `F1HM_I4_consistente_salvo_ultimo` | **Alcance:** Propuesta consistente I4' de F1-HM (∀ N ≥ 2; nota: I2' inconsistente, I3' consistente con {0..N−1}, I5' sin solucion). diag_HM_I2 y I1' ∧ I4' son satisfacibles en evalHM para todo d < N − 1. |
| `C2` | `PASA` | `LEAN` | `F1HM_I4_consistente_salvo_ultimo` | **Alcance:** Propuesta consistente I4' de F1-HM (∀ N ≥ 2). Ejecutable en todo dia d ∈ {0..N−2} bajo I1' ∧ I4'. |
| `C3` | `PASA` | `LEAN` | `F1HM_I4_descarta_ultimo`, `F1HM_I4_consistente_salvo_ultimo` | **Alcance:** Propuesta consistente I4' de F1-HM (∀ N ≥ 2). Bajo Con(I1') y R1, I4' descarta estrictamente el ultimo dia N − 1 y conserva {0..N−2}. |
| `C4` | `PASA` | `LEAN` | `Bateria_F1HM_evalHM_C4` | **Alcance:** Semantica S5 universal evalHM de F1-HM. Valida logica clasica (LEM), factividad T y cierre deductivo K en todo modelo evalHM. |
| `C5` | `FALLO DESCUBIERTO` | `LEAN` | `Bateria_F1HM_I4_fallo_C5`, `F1HM_I5_sin_solucion` | **Alcance:** Propuesta I4' (y nota sobre I5') en F1-HM. Con Con(I1') y R1, I4' prueba Pr(((I1' ∧ I4') ∧ no_antes(N−2)) → E_{N−2}), rompiendo la sorpresa en el nuevo ultimo dia; ademas I5' no tiene solucion. |
| `C6` | `FALLO DESCUBIERTO` | `LEAN` | `Bateria_F1HM_I4_fallo_n1_C6` | **Alcance:** Propuesta I4' de F1-HM en N=1. Para N=1, Con(I1') y R1 derivan ¬(I1' ∧ I4'). |
| `C7` | `PASA` | `LEAN` | `F1HM_I4_consistente_salvo_ultimo` | **Alcance:** Propuesta I4' de F1-HM (∀ N ≥ 2). I1' obliga a que el examen ocurra exactamente en {0..N−1} (sin mundo sin examen), y I1' ∧ I4' sigue satisfacible en {0..N−2}. |
| `C8` | `FUERA DE ALCANCE` | `TEXTO` | — | **Alcance:** Formalismo M2. M2 carece de dos agentes sincronicos independientes K_a ≠ K_b. |
| `C9` | `PASA` | `LEAN` | `Bateria_F1HM_C9_condicional` | **Alcance:** Propuesta I4' de F1-HM (∀ N ≥ 2, forma condicional). I4' es consistente tanto con ¬I1' (sin examen) como con I1' ∧ E_d para todo d < N − 1. |
| `C10a` | `FUERA DE ALCANCE` | `TEXTO` | — | **Alcance:** Formalismo M2. El operador Pr de H&M (1986) no tiene indices temporales K_r, K_t para formular Ret_global. |
| `C10b` | `FUERA DE ALCANCE` | `TEXTO` | — | **Alcance:** Formalismo M2. Sintaxis modal finitaria sin topologia evidencial infinita ni derivada de Cantor d_∞. |

### `F2-Q` — Quine (1953) / Williams (2007) — dos reducciones (`M1`, `DIRECTA / INDIRECTA`)

| Criterio | Veredicto | Respaldo | Teoremas Lean 4 | Alcance y nota / cita |
|---|---|---|---|---|
| `C1` | `PASA` | `LEAN` | `F2Q_modelo_S5` | **Alcance:** Modelo m_F2Q N (∀ N ≥ 1, S5 temporal). El anuncio E ∧ S es verdadero en todo dia d ∈ {0..N−1} (sin exigir K_0(E ∧ S)). |
| `C2` | `PASA` | `LEAN` | `F2Q_modelo_S5` | **Alcance:** Modelo m_F2Q N (∀ N ≥ 1). Compatible con que el examen ocurra y sea sorpresa en cualquier dia d, incluso el ultimo N − 1. |
| `C3` | `FALLO DESCUBIERTO` | `LEAN` | `Bateria_F2Q_C3_mF2Q_no_reduce`, `F2Q_coste_KE_ultimo_dia`, `F2Q_coste_KE_n1` | **Alcance:** Modelo testigo m_F2Q N (y subvariante con K_0 E); no refuta necesariamente toda lectura de Quine/Williams. En m_F2Q N, R 0 es universal sobre Fin (N+1): el anuncio no elimina ningun mundo (tampoco wnone). Si se impone K_0 E, colapsa el ultimo dia y N=1. |
| `C4` | `PASA` | `LEAN` | `Bateria_M1_C4_clasica_y_cierre`, `F2Q_modelo_S5` | **Alcance:** Modelo m_F2Q N (S5 temporal). Mantiene logica clasica, factividad T y cierre deductivo K (ademas de B, KK, Obs y Ret). |
| `C5` | `FALLO POR DISEÑO` | `LEAN+TEXTO` | `F2Q_modelo_S5`, `F2Q_reduccion_debil` | **Cita:** Williams (2007), §§II, VIII, X; Kaplan & Montague (1960), pp. 80–82; Wright & Sudbury (1977), pp. 48–49. **Alcance:** Variante F2-Q (∀ N ≥ 1). Por diseño niega que el alumno sepa el anuncio (¬K_0(E ∧ S)), distinguiendo la reduccion debil ⊢ ¬K_0(E ∧ S) de la fuerte. |
| `C6` | `PASA` | `LEAN` | `F2Q_modelo_S5` | **Alcance:** Modelo m_F2Q 1 (N=1). Sobrevive en N=1 porque el alumno no adquiere K_0(E_1 ∧ ¬K_0 E_1). |
| `C7` | `PASA` | `LEAN` | `Bateria_F2Q_C7_baraja` | **Alcance:** Modelo baraja de F2-Q sobre Fin N (∀ N ≥ 2, sin wnone). Con E fijado en Fin N y S5 + Obs + Ret, E ∧ S vale en d < N − 1 (con ¬K_0 Anuncio y fallo solo en el ultimo dia N − 1). |
| `C8` | `PASA` | `LEAN` | `F2BC_chow_KT`, `F2BC_chow_modelo_sin_KaKb` | **Alcance:** Modelo sincrónico Modelo2A en KT (Chow 1998, (‡)). El rechazo de conocimiento del anuncio (¬K_a K_b (‡)) resuelve tambien el caso sincrónico multiagente. |
| `C9` | `PASA` | `LEAN` | `Bateria_F2Q_C9_condicional` | **Alcance:** Modelo m_F2Q N (∀ N ≥ 2, forma condicional). E_exacto y AnuncioCond valen en d < N − 1, pero ¬K_0 AnuncioCond (por Bateria_C9_choque_nucleo). |
| `C10a` | `PASA` | `LEAN` | `F2Q_modelo_S5` | **Alcance:** Modelo m_F2Q N (∀ N ≥ 1). Conserva Ret_global de Chihara sin contradiccion porque ya renuncio a K_0 Anuncio. |
| `C10b` | `FUERA DE ALCANCE` | `TEXTO` | — | **Alcance:** Formalismo M1. Horizonte temporal finito Fin N sin base topologica evidencial ni derivada de Cantor d_∞. |

### `F2-BC` — Binkley (1968, A5c) y Chow (1998, (‡)) (`M1`, `DIRECTA`)

| Criterio | Veredicto | Respaldo | Teoremas Lean 4 | Alcance y nota / cita |
|---|---|---|---|---|
| `C1` | `PASA` | `LEAN` | `F2BC_semana_modelo` | **Alcance:** Modelo m_semana N (∀ N ≥ 2, Binkley A5c). Satisface E, S y K_0 Anuncio en todo dia d < N con T, D, KK, Obs y A5c globales. |
| `C2` | `PASA` | `LEAN` | `F2BC_semana_modelo` | **Alcance:** Modelo m_semana N (∀ N ≥ 2). Permite examen sorpresa ejecutable en todo dia d < N (incluidos dias intermedios y ultimo). |
| `C3` | `PASA` | `LEAN` | `Bateria_F2BC_F3WS_C3_reduce` | **Alcance:** Modelo m_semana N (∀ N ≥ 2). R 0 retiene todos los dias con examen (0..N−1) y excluye el mundo sin examen wnone. |
| `C4` | `PASA` | `LEAN` | `Bateria_M1_C4_clasica_y_cierre`, `F2BC_semana_modelo` | **Alcance:** Modelo m_semana N (∀ N ≥ 2). Valida logica clasica, factividad T y cierre deductivo K globales. |
| `C5` | `PASA` | `LEAN` | `F2BC_semana_modelo` | **Alcance:** Modelo m_semana N (∀ N ≥ 2). K_0 Anuncio y S valen conjuntamente en todo dia d < N en m_semana N. |
| `C6` | `FALLO DESCUBIERTO` | `LEAN` | `F2BC_binkley_A5c_falla_n1` | **Alcance:** Variante F2-BC (A5c de Binkley, N=1). Sustituir A5b por A5c no salva la variante mooreana de 1 dia (A5c no interviene en N=1). |
| `C7` | `PASA` | `LEAN` | `Bateria_F2BC_F3WS_C7_baraja` | **Alcance:** Modelo baraja sobre Fin N (∀ N ≥ 3, sin wnone). Con E fijado en Fin N y T, D, KK, Obs, A5c globales, E ∧ S y K_0 Anuncio valen en todo d < N − 1. |
| `C8` | `PASA` | `LEAN` | `F2BC_chow_modelo_sin_KaKb`, `F2BC_chow_KT` | **Alcance:** Variante combinada F2-BC (evaluada con la solucion de Chow; Binkley A5c falla por F2BC_chow_KT). La rama de Chow (renunciar a K_a K_b (‡)) pasa en Modelo2A sobre KT; anotada en las 5 casillas mas dudosas por fusionar dos sub-variantes. |
| `C9` | `PASA` | `LEAN` | `Bateria_F2BC_F3WS_C9_condicional` | **Alcance:** Modelo testigo m_semana_cond N (∀ N ≥ 3, enmienda 2026-12-22). Conserva T, D, KK, Obs y A5c globales junto con E_exacto, AnuncioCond y K_0 AnuncioCond en d < N − 1. |
| `C10a` | `FALLO DESCUBIERTO` | `LEAN` | `F3WS_coste_chihara_C10a` | **Alcance:** Variante F2-BC (A5c) con Ret_global impuesto. Si se exige externamente Ret_global junto con Obs, KK, T y K_0 Anuncio, el choque general produce contradiccion. |
| `C10b` | `FUERA DE ALCANCE` | `TEXTO` | — | **Alcance:** Formalismo M1. Horizonte temporal finito Fin N sin base topologica evidencial ni derivada de Cantor d_∞. |

### `F3-WS` — Wright–Sudbury (1977) — sin retención (`M1`, `DIRECTA`)

| Criterio | Veredicto | Respaldo | Teoremas Lean 4 | Alcance y nota / cita |
|---|---|---|---|---|
| `C1` | `PASA` | `LEAN` | `F3WS_modelo_semana` | **Alcance:** Modelo m_semana N (∀ N ≥ 2, sin Ret ni Ret_ant). Satisface E, S y K_0 Anuncio en todo dia d < N con T, D, KK y Obs globales. |
| `C2` | `PASA` | `LEAN` | `F3WS_modelo_semana` | **Alcance:** Modelo m_semana N (∀ N ≥ 2). Ejecutable en todo dia d < N, perdiendo conocimiento del anuncio en la vispera del ultimo dia. |
| `C3` | `PASA` | `LEAN` | `Bateria_F2BC_F3WS_C3_reduce` | **Alcance:** Modelo m_semana N (∀ N ≥ 2). R 0 retiene los dias de examen (0..N−1) y excluye wnone. |
| `C4` | `PASA` | `LEAN` | `Bateria_M1_C4_clasica_y_cierre`, `F3WS_modelo_semana` | **Alcance:** Modelo m_semana N (∀ N ≥ 2). Valida logica clasica, factividad T y cierre deductivo K globales. |
| `C5` | `PASA` | `LEAN` | `F3WS_modelo_semana` | **Alcance:** Modelo m_semana N (∀ N ≥ 2). Sostiene K_0 Anuncio y S en todo dia d < N (la perdida solo ocurre al llegar a N − 1). |
| `C6` | `FALLO DESCUBIERTO` | `LEAN` | `F3WS_coste_n1_C6` | **Alcance:** Variante F3-WS (N=1). Abandonar Ret y Ret_ant no salva N=1, pues choque_n1_T no emplea retencion. |
| `C7` | `PASA` | `LEAN` | `Bateria_F2BC_F3WS_C7_baraja` | **Alcance:** Modelo baraja sobre Fin N (∀ N ≥ 3, sin wnone). Sin Ret, el modelo sobre Fin N mantiene T, D, KK, Obs, E ∧ S y K_0 Anuncio para d < N − 1. |
| `C8` | `FALLO DESCUBIERTO` | `LEAN` | `F2BC_chow_KT` | **Alcance:** Variante F3-WS frente a caso sincrónico (sin paso del tiempo). El estudiante designado sincrónico no usa Ret ni paso del tiempo; por ello quitar Ret no bloquea la derivacion en KT. |
| `C9` | `PASA` | `LEAN` | `Bateria_F2BC_F3WS_C9_condicional` | **Alcance:** Modelo testigo m_semana_cond N (∀ N ≥ 3, enmienda 2026-12-22). Satisface E_exacto, AnuncioCond y K_0 AnuncioCond para todo d < N − 1 (con T, D, KK y Obs globales). |
| `C10a` | `FALLO DESCUBIERTO` | `LEAN` | `F3WS_coste_chihara_C10a` | **Alcance:** Variante F3-WS bajo garantia externa de Chihara (Ret_global). Al imponer externamente Ret_global sobre Obs, KK, T y K_0 Anuncio, se restablece False (objecion de Chihara 1985). |
| `C10b` | `FUERA DE ALCANCE` | `TEXTO` | — | **Alcance:** Formalismo M1. Horizonte temporal finito Fin N sin base topologica evidencial ni derivada de Cantor d_∞. |

### `F3-KB` — Kripke (2011) / Baltag–Smets (2010) — plausibilidad (`M1-Plaus`, `INDIRECTA`)

| Criterio | Veredicto | Respaldo | Teoremas Lean 4 | Alcance y nota / cita |
|---|---|---|---|---|
| `C1` | `PASA` | `LEAN` | `F3KB_modelo_dos_niveles` | **Alcance:** Modelo m_F3KB_dos_niveles N (∀ N ≥ 1; INDIRECTA — reconstruccion propia). Satisface Anuncio_K y creencia inicial B_0(Anuncio_K) en todo dia d < N. |
| `C2` | `PASA` | `LEAN` | `F3KB_modelo_dos_niveles` | **Alcance:** Modelo m_F3KB_dos_niveles N (∀ N ≥ 1; INDIRECTA). Ejecutable con sorpresa real S_K en todo dia d ∈ {0..N−1}, incluido el ultimo. |
| `C3` | `PASA` | `LEAN` | `Bateria_F3KB_C3_reduce_doxastico` | **Alcance:** Operador doxastico B_0 en m_F3KB_dos_niveles N (∀ N ≥ 1; INDIRECTA). R_B 0 excluye wnone mientras retiene los dias de examen; nota: K_0 por si solo no reduce R_K 0. |
| `C4` | `PASA` | `LEAN` | `Bateria_M1_C4_clasica_y_cierre`, `F3KB_K_es_S5_Obs_Ret`, `F3KB_modelo_dos_niveles` | **Alcance:** Evaluado en el operador epistemico K (S5) de M1-Plaus; el operador B (KD45) rechaza T (INDIRECTA). K conserva logica clasica, T y cierre K; B rechaza T por construccion (casilla incluida entre las 5 mas dudosas). |
| `C5` | `PASA` | `LEAN` | `F3KB_modelo_dos_niveles` | **Alcance:** Modelo m_F3KB_dos_niveles N (∀ N ≥ 1; INDIRECTA). B_0(Anuncio_K) y S_K valen en todo dia d < N (mientras K_0(Anuncio_K) sigue siendo falso). |
| `C6` | `PASA` | `LEAN` | `F3KB_modelo_dos_niveles`, `choque_n1_T`, `F3KB_colapso_RM_doxastico` | **Alcance:** Modelo m_F3KB_dos_niveles 1 (actitud mixta B_0 / S_K; INDIRECTA). Para N=1, B_0(E_1 ∧ ¬K_0 E_1) es consistente; en cambio K_0 cae por choque_n1_T y B_0 sobre S_B colapsa por F3KB_colapso_RM_doxastico. |
| `C7` | `PASA` | `LEAN` | `Bateria_F3KB_C7_baraja` | **Alcance:** Modelo plausibilidad sobre Fin N (∀ N ≥ 2, sin wnone; INDIRECTA). Con E fijado en Fin N, Anuncio_K y B_0(Anuncio_K) valen para todo d < N − 1. |
| `C8` | `PASA` | `LEAN` | `Bateria_F3KB_C8_dos_niveles` | **Alcance:** Modelo sincrónico de 2 agentes con Ka,Kb (S5) y Ba,Bb (KD45) (INDIRECTA). Satisface AnuncioChow_K, Bb(AnuncioChow_K) y Ba(Bb(AnuncioChow_K)) en w = 0. |
| `C9` | `PASA` | `LEAN` | `Bateria_F3KB_C9_condicional` | **Alcance:** Modelo testigo m_F3KB_derrota N (∀ N ≥ 2, enmienda 2026-12-22; INDIRECTA). Satisface E_exacto, AnuncioCond_K y B_0(AnuncioCond_K) en w = 0. |
| `C10a` | `PASA` | `LEAN` | `Bateria_F3KB_C10a_retencion_y_derrota`, `F3KB_K_es_S5_Obs_Ret` | **Alcance:** Modelo m_F3KB_dos_niveles N (Ret_K y Ret_B; contraste con m_F3KB_derrota donde falla Ret_B; INDIRECTA). Con Ret_K y Ret_B globales, m_F3KB_dos_niveles conserva B_0(Anuncio_K) y S_K (B_{N−1} cree E_{N−1} sin saberlo). En m_F3KB_derrota falla Ret_B (casilla en top 5 dudosas). |
| `C10b` | `FUERA DE ALCANCE` | `TEXTO` | — | **Alcance:** Formalismo M1-Plaus. Horizonte temporal finito Fin N y plausibilidad en Nat, sin base topologica evidencial ni d_∞. |

### `F4-PAL` — Gerbrandy (2007) / Baltag et al. (2022 §4) — PAL (`M3a`, `DIRECTA / INDIRECTA`)

| Criterio | Veredicto | Respaldo | Teoremas Lean 4 | Alcance y nota / cita |
|---|---|---|---|---|
| `C1` | `PASA` | `LEAN` | `F4PAL_consistente_e_informativo_ge2` | **Alcance:** Modelo PAL sobre Fin N (∀ N ≥ 2). Tras una actualizacion [SURPRISE], el submodelo resultante es no vacio ({0..N−2}). |
| `C2` | `PASA` | `LEAN` | `F4PAL_consistente_e_informativo_ge2`, `F4PAL_puente_Nucleo` | **Alcance:** Modelo PAL sobre Fin N (∀ N ≥ 2). Sobrevive al menos un dia ejecutable w con E_exacto w tras actualizar. |
| `C3` | `PASA` | `LEAN` | `F4PAL_consistente_e_informativo_ge2`, `F4PAL_una_actualizacion` | **Alcance:** Modelo PAL sobre Fin N (∀ N ≥ 2). Elimina exactamente el ultimo dia N − 1 y retiene los dias {0..N−2}. |
| `C4` | `PASA` | `LEAN` | `Bateria_M1_C4_clasica_y_cierre`, `F4PAL_puente_Nucleo` | **Alcance:** Submodelo m_PAL A (S5, ∀ A no vacio). En cada etapa no vacia, m_PAL A satisface logica clasica, T y cierre deductivo K. |
| `C5` | `FALLO POR DISEÑO` | `LEAN+TEXTO` | `F4PAL_fallo_exito_C5`, `F4PAL_n2_mooreano` | **Cita:** Baltag, Bezhanishvili & Fernández-Duque (KR 2022), §4 pp. 38–39 (reconstruccion de Gerbrandy 2007). **Alcance:** Variante F4-PAL (∀ N ≥ 2). Falla Éxito ([SURPRISE]SURPRISE): en el nuevo ultimo dia N − 2 la formula SURPRISE pasa a ser falsa tras actualizar. |
| `C6` | `FALLO DESCUBIERTO` | `LEAN` | `F4PAL_fallo_n1_C6` | **Alcance:** Variante F4-PAL (N=1). Para N=1, una sola actualizacion [SURPRISE] vacia por completo X_inicial 1. |
| `C7` | `PASA` | `LEAN` | `F4PAL_consistente_e_informativo_ge2`, `F4PAL_una_actualizacion` | **Alcance:** Modelo PAL sobre Fin N (∀ N ≥ 2, ya sin wnone). La construccion ya fija E sobre Fin N (L=D) y sobrevive con {0..N−2}. |
| `C8` | `FUERA DE ALCANCE` | `TEXTO` | — | **Alcance:** Formalismo M3a. Familia4PAL formaliza un unico agente sobre Fin N (K_PAL), sin dos agentes sincronicos K_a, K_b. |
| `C9` | `PASA` | `LEAN` | `Bateria_F4PAL_C9_condicional` | **Alcance:** Actualizacion condicional paso_PAL_cond sobre Fin (N+1) (∀ N ≥ 2). Elimina N − 1 y preserva tanto {0..N−2} (con examen) como N (sin examen). |
| `C10a` | `PASA` | `LEAN` | `F4PAL_puente_Nucleo`, `F4PAL_consistente_e_informativo_ge2` | **Alcance:** Submodelo m_PAL (paso_PAL (X_inicial N)) (∀ N ≥ 2, enmienda 2026-12-22). El puente m_PAL ya satisface Ret_global (ademas de Obs_global y KK_global) manteniendo dias sobrevivientes {0..N−2}; no se duplica el fallo declarado de C5. |
| `C10b` | `FUERA DE ALCANCE` | `TEXTO` | — | **Alcance:** Formalismo M3a. Modelos S5 discretos finitos Fin N sin base topologica infinita ni d_∞ (la extension infinita corresponde a F4-TOP). |

### `F4-TOP` — Baltag–Bezhanishvili–Fernández-Duque (KR 2022) — topológica (`M3b`, `DIRECTA`)

| Criterio | Veredicto | Respaldo | Teoremas Lean 4 | Alcance y nota / cita |
|---|---|---|---|---|
| `C1` | `PASA` | `LEAN` | `F4TOP_indiscreto_2_nucleo_total`, `F4TOP_cofinita_Nat_nucleo_total` | **Alcance:** Topologias evidenciales sin puntos aislados (baseIndiscreto2, baseCofinitaNat, ℚ). El punto fijo ⊙⊤ (d_∞) es no vacio en bases fuertes sin puntos aislados. |
| `C2` | `PASA` | `LEAN` | `F4TOP_indiscreto_2_nucleo_total`, `F4TOP_sin_aislados_nucleo_total` | **Alcance:** Topologias evidenciales sin puntos aislados. Los puntos del nucleo perfecto d_∞(X) = X sobreviven ejecutables a la actualizacion iterada. |
| `C3` | `PASA` | `LEAN` | `Bateria_F4TOP_C3_C5_nucleo_propio` | **Alcance:** Base mixta finita baseMixto3' sobre Fin 3. d_∞(univ) = {0, 1}: retiene dos puntos y descarta estrictamente el punto aislado 2. |
| `C4` | `PASA` | `LEAN` | `Bateria_F4TOP_C4_interior_S4` | **Alcance:** Operador interior topologico intT sobre toda BaseFuerte X. Valida logica clasica, factividad T (intT(A) ⊆ A) y cierre deductivo K (sistema S4). |
| `C5` | `PASA` | `LEAN` | `Bateria_F4TOP_C3_C5_nucleo_propio`, `F4TOP_dInf_punto_fijo_maximo` | **Alcance:** Toda BaseFuerte X (idempotencia de d_∞) y testigo baseMixto3'. Al ser mayor punto fijo, d_∞(d_∞(A)) = d_∞(A): la sorpresa persiste tras actualizar. |
| `C6` | `FALLO DESCUBIERTO` | `LEAN` | `Bateria_F4TOP_C6_C7_finito_T0_vacio`, `F4TOP_N_dias_nucleo_vacio` | **Alcance:** N=1 y todo espacio finito T_0 (incluido el modelo discreto de N dias). En Fin 1 (y en todo espacio finito T_0), d_∞(univ) = ∅. |
| `C7` | `FALLO DESCUBIERTO` | `LEAN` | `Bateria_F4TOP_C6_C7_finito_T0_vacio`, `F4TOP_N_dias_nucleo_vacio` | **Alcance:** Todo espacio finito T_0 sobre Fin N (cartas distinguibles). Fijar cartas distinguibles (T_0 finito) vacia necesariamente el nucleo perfecto d_∞ = ∅. |
| `C8` | `FUERA DE ALCANCE` | `TEXTO` | — | **Alcance:** Formalismo M3b. Familia4TOP usa una unica base topologica monoagente (X, T), sin dos agentes K_a, K_b. |
| `C9` | `PASA` | `LEAN` | `Bateria_F4TOP_C9_condicional` | **Alcance:** Subconjunto propio E = {0, 1} ⊊ Fin 3 en baseMixto3'. El nucleo perfecto condicional coincide exactamente con E (∀ x, d_∞(E) x ↔ E x). |
| `C10a` | `FUERA DE ALCANCE` | `TEXTO` | — | **Alcance:** Formalismo M3b. Topologia estatica (X, T) sin operadores temporalmente indexados K_r, K_t ni retencion. |
| `C10b` | `PASA` | `LEAN` | `F4TOP_infinite_surprise_rango3`, `F4TOP_A_KR_literal_rango2`, `F4TOP_cofinita_Nat_nucleo_total`, `F4TOP_racionales_nucleo_total`, `F4TOP_sin_aislados_nucleo_total` | **Alcance:** Espacios infinitos: PtInf (Infinite Surprise) y cofinita/ℚ (sin puntos aislados). d_∞(A) = ∅ con rango 3 en variante (posible errata impresa KR 2022 p. 39: formula literal da rango 2) y d_∞ = X ≠ ∅ en espacios sin puntos aislados. |

### `F5-KK` — McLelland–Chihara (1975) / Williamson (1992, 2000) — sin KK (`M1`, `INDIRECTA`)

| Criterio | Veredicto | Respaldo | Teoremas Lean 4 | Alcance y nota / cita |
|---|---|---|---|---|
| `C1` | `PASA` | `LEAN` | `F5KK_modelo_N_ge_3` | **Alcance:** Modelo de margen m_margen N (∀ N ≥ 3; INDIRECTA — reconstruccion propia). Satisface E, S y K_0 Anuncio en w = 0 con T, Obs y Ret globales (sin KK). |
| `C2` | `PASA` | `LEAN` | `F5KK_modelo_N_ge_3` | **Alcance:** Modelo m_margen N (∀ N ≥ 3; INDIRECTA). Examen sorpresa ejecutable tras K_0 Anuncio en m_margen N (N ≥ 3). |
| `C3` | `PASA` | `LEAN` | `Bateria_F5KK_C3_reduce` | **Alcance:** Modelo m_margen N (∀ N ≥ 3; INDIRECTA). En w = 0, R 0 retiene el mundo 0 y excluye estrictamente el ultimo dia N − 1. |
| `C4` | `PASA` | `LEAN` | `Bateria_M1_C4_clasica_y_cierre`, `F5KK_propiedades_marco` | **Alcance:** Modelo m_margen N (∀ N ≥ 1; INDIRECTA). Conserva logica clasica, factividad T y cierre deductivo K (mas B, Obs y Ret), rechazando solo KK para N ≥ 3. |
| `C5` | `PASA` | `LEAN` | `F5KK_modelo_N_ge_3`, `F5KK_iteracion_exacta` | **Alcance:** Modelo m_margen N (∀ N ≥ 3; INDIRECTA). Sostiene K_0^k(Anuncio) exactamente mientras w + k < N − 1 (fallando KK global). |
| `C6` | `FALLO DESCUBIERTO` | `LEAN` | `F5KK_coste_N1_general` | **Alcance:** General para todo modelo reflexivo con N=1 (no solo m_margen). En N=1, choque_n1_T no emplea KK; renunciar a KK nunca salva el caso mooreano de 1 dia. |
| `C7` | `PASA` | `LEAN` | `F5KK_modelo_N_ge_3` | **Alcance:** Modelo m_margen N (∀ N ≥ 3, ya sobre Fin N sin wnone; INDIRECTA). El modelo de margen ya fija E sobre Fin N (L=D); nota: el fallo en N=2 es propio de m_margen 2, no de toda solucion sin KK. |
| `C8` | `FALLO DESCUBIERTO` | `LEAN` | `F2BC_chow_KT` | **Alcance:** Caso sincrónico multiagente en KT (sin KK). La prueba de Chow en KT no requiere KK; rechazar KK no bloquea el estudiante designado sincrónico. |
| `C9` | `PASA` | `LEAN` | `Bateria_F5KK_C9_condicional` | **Alcance:** Modelo m_margen N (∀ N ≥ 3; INDIRECTA). E_exacto, AnuncioCond y K_0 AnuncioCond valen en w = 0. |
| `C10a` | `PASA` | `LEAN` | `F5KK_propiedades_marco`, `F5KK_modelo_N_ge_3` | **Alcance:** Modelo m_margen N (∀ N ≥ 3; INDIRECTA). m_margen N cumple Ret_global junto con T, Obs y K_0 Anuncio sin colapsar. |
| `C10b` | `FUERA DE ALCANCE` | `TEXTO` | — | **Alcance:** Formalismo M1. Horizonte temporal finito Fin N sin base topologica evidencial ni derivada de Cantor d_∞. |

### `F6-KR` — Kritchman–Raz (2010) — incompletitud / Con(T,S) (`M2`, `DIRECTA`)

| Criterio | Veredicto | Respaldo | Teoremas Lean 4 | Alcance y nota / cita |
|---|---|---|---|---|
| `C1` | `PASA` | `LEAN` | `F6KR_bloqueo_penultimo` | **Alcance:** Anuncio revisado diag_KR N S en modelo GL Rel_GL2 (∀ N ≥ 2). Satisfacible en el modelo V_KR_bloqueo junto con S y Con(T, S). |
| `C2` | `PASA` | `LEAN` | `F6KR_bloqueo_penultimo` | **Alcance:** Modelo V_KR_bloqueo (∀ N ≥ 2, todo dia d < N − 1). Compatible con la ocurrencia del examen E_d para todo d < N − 1 y Con(T, S). |
| `C3` | `PASA` | `LEAN` | `F6KR_ultimo_dia_con_noPr_neq`, `F6KR_ultimo_dia_con_obs_y_Con`, `F6KR_bloqueo_penultimo`, `F6KR_contramodelo_sin_hipotesis_extra` | **Alcance:** Derivacion sintactica CON hipotesis adicional explicita de F4b (¬Pr(m≠N) o m=N→Pr(m≥N) + Con); sin ella hay contramodelo 0→1. Con el refuerzo explicito de F4b descarta el ultimo dia N − 1 y bloquea el penultimo; requiere revision humana en auditoria (marcado en nota de F6KR.lean). |
| `C4` | `FALLO POR DISEÑO` | `LEAN+TEXTO` | `Bateria_GL_con_T_inconsistente` | **Cita:** Kritchman & Raz (2010), arXiv:1011.4974, pp. 4 (condiciones HBL) y 7 (Con(T,S) no demostrable en T+S). **Alcance:** Operador interno de demostrabilidad Pr en GL (no la metateoria aritmetica clasica). La logica de demostrabilidad GL satisface R1 y Löb, pero refuta el esquema factivo interno T (Pr φ → φ) porque GL + T ⊢ ⊥ (casilla en top 5 dudosas). |
| `C5` | `PASA` | `LEAN` | `F6KR_bloqueo_penultimo` | **Alcance:** Modelo V_KR_bloqueo (∀ N ≥ 2, d < N − 1). En todo dia d < N − 1 persiste ¬Pr_{T,S}(m≥d → m=d) junto con S, Con(T,S) y E_d. |
| `C6` | `FALLO DESCUBIERTO` | `LEAN` | `Bateria_F6KR_C6_fallo_n1` | **Alcance:** Anuncio revisado diag_KR 1 S (N=1). Para N=1, Prov {diag_KR 1 S} rSoloR1 [] S.neg: refuta el anuncio ya con R1 (sin necesitar el segundo teorema de incompletitud). |
| `C7` | `PASA` | `LEAN` | `F6KR_bloqueo_penultimo` | **Alcance:** Modelo V_KR_bloqueo (∀ N ≥ 2, dias en 0..N−1 sin wnone). El dominio ya fija el examen en {0..N−1} (L=D) y el bloqueo en penultimo dia se mantiene. |
| `C8` | `FUERA DE ALCANCE` | `TEXTO` | — | **Alcance:** Formalismo M2. M2 carece de dos agentes sincronicos independientes K_a ≠ K_b. |
| `C9` | `PASA` | `LEAN` | `Bateria_F6KR_C9_condicional` | **Alcance:** Anuncio condicional diag_KR_cond N S en V_KR_bloqueo (∀ N ≥ 2, d < N − 1). Satisfacible en ambos mundos de Rel_GL2 junto con S, Con(T,S) y E_d en el mundo 0. |
| `C10a` | `FUERA DE ALCANCE` | `TEXTO` | — | **Alcance:** Formalismo M2. El predicado aritmético Pr_{T,S} no tiene indices temporales K_r, K_t para formular Ret_global. |
| `C10b` | `FUERA DE ALCANCE` | `TEXTO` | — | **Alcance:** Formalismo M2. Sintaxis modal finitaria sin topologia evidencial infinita ni derivada de Cantor d_∞. |

### `F6-DZ` — Dietzfelbinger (2026) — S5 existencial (◇σ) (`M4a`, `DIRECTA`)

| Criterio | Veredicto | Respaldo | Teoremas Lean 4 | Alcance y nota / cita |
|---|---|---|---|---|
| `C1` | `PASA` | `LEAN` | `F6DZ_S5_existencial_H5`, `F6DZ_teorema_4_1` | **Alcance:** Lectura existencial ◇σ en m_S5_R N (∀ N ≥ 1) y Teorema 4.1. El anuncio del profesor racional entendido como ◇σ (o □◇σ) es consistente. |
| `C2` | `PASA` | `LEAN` | `F6DZ_S5_existencial_H5`, `F6DZ_teorema_4_1` | **Alcance:** Modelo m_S5_R N (∀ N ≥ 1) y Teorema 4.1. Todos los dias de examen siguen siendo ejecutables tras el anuncio existencial. |
| `C3` | `FALLO DESCUBIERTO` | `LEAN` | `F6DZ_S5_C3_no_reduce`, `F6DZ_teorema_4_1` | **Alcance:** Lectura existencial ◇σ en m_S5_R N (∀ N ≥ 1) y Teorema 4.1 (K_{𝒜_R} = R). H5 certificada: ◇σ es verdadero en todo mundo accesible en S5 y por tanto no elimina ninguna posibilidad previa. |
| `C4` | `PASA` | `LEAN` | `Bateria_F6DZ_C4_S5` | **Alcance:** ModeloS5DZ W N (operador Box en S5). Conserva logica clasica, factividad T y cierre deductivo K. |
| `C5` | `PASA` | `LEAN` | `F6DZ_S5_existencial_H5`, `F6DZ_S5_Dia_iff_BoxDia` | **Alcance:** Modelo m_S5_R N (∀ N ≥ 1). ◇σ ↔ □◇σ vale tras actualizar en S5, manteniendo sorpresa posible. |
| `C6` | `PASA` | `LEAN` | `F6DZ_S5_existencial_H5` | **Alcance:** Modelo m_S5_R 1 (lectura existencial ◇σ, N=1). En N=1, ◇σ es consistente (mientras □σ es inconsistente por F6DZ_S5_Box_sigma_inconsistente). |
| `C7` | `PASA` | `LEAN` | `Bateria_F6DZ_C7_baraja` | **Alcance:** Modelo m_S5_D N sobre Fin N (∀ N ≥ 2, sin none_run, L=D). ◇σ y □◇σ siguen siendo consistentes para N ≥ 2 aun sin mundo sin examen. |
| `C8` | `FUERA DE ALCANCE` | `TEXTO` | — | **Alcance:** Formalismo M4a. Familia6DZ formaliza un unico espacio de corridas/axiomas monoagente, sin dos agentes K_a, K_b. |
| `C9` | `PASA` | `LEAN` | `Bateria_F6DZ_C9_condicional` | **Alcance:** Modelo m_S5_R N con sigma_cond (∀ N ≥ 2). ◇sigma_cond y □◇sigma_cond valen en todo mundo y sigma_cond vale en d < N − 1. |
| `C10a` | `FUERA DE ALCANCE` | `TEXTO` | — | **Alcance:** Formalismo M4a. Formalismo estatico/sincronico sin operadores temporales K_r, K_t para formular Ret_global. |
| `C10b` | `FUERA DE ALCANCE` | `TEXTO` | — | **Alcance:** Formalismo M4a. Universo finito Run N = Fin (N + 1) sin base topologica evidencial ni d_∞. |

### `F7-RAM` — Ramezanian (2013) — IS6/CEPAL constructiva (`M4b`, `DIRECTA / INDIRECTA`)

| Criterio | Veredicto | Respaldo | Teoremas Lean 4 | Alcance y nota / cita |
|---|---|---|---|---|
| `C1` | `PASA` | `LEAN` | `F7RAM_modelo_3dias_satisfacible` | **Alcance:** Modelo Beth–Kripke M_SEP3 (3 dias, constructivo sin Classical.choice). El anuncio_RAM es satisfacible en la raiz del modelo de 3 dias. |
| `C2` | `PASA` | `LEAN` | `F7RAM_modelo_3dias_satisfacible` | **Alcance:** Modelo Beth–Kripke M_SEP3 (constructivo sin Classical.choice). Ejecutable en las tres ramas (dias 1, 2 y 3) del modelo no predeterminado. |
| `C3` | `PASA` | `LEAN` | `Bateria_F7RAM_C3_elimina_mundo_sin_examen` | **Alcance:** Modelo M_antes_RAM (constructivo, sin Classical.choice). Anunciar anuncio_RAM conserva el mundo beth3 y elimina el mundo clasico vacio sin examen. |
| `C4` | `FALLO POR DISEÑO` | `LEAN+TEXTO` | `F7RAM_no_bivalencia_p3_y_LEM_finito`, `F7RAM_beth_finito_tautologias_clasicas`, `F7RAM_beth_infinito_refuta_LEM_objeto`, `F7RAM_T_y_Cierre_S5` | **Cita:** Ramezanian (2013), arXiv:1302.0975v1, §1.1 (axioma A1, logica intuicionista IS6) y §3 (CEPAL sobre modelos Beth–Kripke). **Alcance:** 3 niveles separados: (1) M_SEP3: valen p_3∨¬p_3, T y Cierre, pero falla bivalencia semantica; (2) todo poset/arbol de Beth FINITO: valen todas las tautologias clasicas proposicionales; (3) clase general IS6/CEPAL (con arboles infinitos como M_inf): falla incluso p_3∨¬p_3 objeto. El rechazo de la logica clasica (IS6/CEPAL) es por diseño; el analisis en 3 niveles corrige la nota previa de citas.md (desviacion fechada en §17.1 del diario). |
| `C5` | `PASA` | `LEAN` | `Bateria_F7RAM_C5_post_anuncio` | **Alcance:** Modelo M_SEP3 (constructivo, sin Classical.choice). Satisface tanto [anuncio_RAM]anuncio_RAM como ⟨anuncio_RAM⟩anuncio_RAM. |
| `C6` | `FALLO DESCUBIERTO` | `LEAN` | `Bateria_F7RAM_C6_fallo_n1` | **Alcance:** Todo modelo Beth–Kripke reflexivo y M_SEP1 (constructivo, sin Classical.choice). La forma mooreana K(p_1 ∧ ¬K p_1) es insatisfacible en todo modelo reflexivo, y p_1 ∧ ¬K p_1 falla en M_SEP1 (1 hoja). |
| `C7` | `FALLO DESCUBIERTO` | `LEAN` | `F7RAM_clasico_ejecutabilidad_imposible`, `F7RAM_clasico_retroceso_K_colapso` | **Alcance:** Modelos clasicos predeterminados (esClasico M). Al fijar el futuro de antemano (baraja de Ayer / L=D), se recupera logica clasica y la ejecutabilidad colapsa. |
| `C8` | `FUERA DE ALCANCE` | `TEXTO` | — | **Alcance:** Formalismo M4b. BethKripkeModel es monoagente (rel : World → World → Prop), sin dos agentes K_a, K_b. |
| `C9` | `PASA` | `LEAN` | `Bateria_F7RAM_C9_condicional` | **Alcance:** Modelo M_SEP3_cond (4 hojas incl. dnone; constructivo sin Classical.choice). anuncio_RAM_cond ∧ ⟨p_1⟩⊤ es satisfacible en la raiz. |
| `C10a` | `FUERA DE ALCANCE` | `TEXTO` | — | **Alcance:** Formalismo M4b. CEPAL formalizado aqui posee un unico operador K sin indices temporales K_r, K_t para Ret_global. |
| `C10b` | `FUERA DE ALCANCE` | `TEXTO` | — | **Alcance:** Formalismo M4b. Aunque M_inf es un arbol de Beth infinito, Familia7RAM carece de topologia evidencial y derivada de Cantor d_∞. |


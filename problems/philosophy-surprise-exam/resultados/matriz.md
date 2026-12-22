# F5b — Matriz certificada `v2` (`15 × 11`) y comparación estricta frente a `v1` (`13 × 11`)

- **Generado por:** `scripts/generar_matriz.py` (no editar a mano).
- **Origen y regla anti-sesgo:** estas correcciones de F5b se decidieron **después de ver los veredictos de `v1`** y fueron **propuestas por la sesión coordinadora (Claude)** (aprobadas por Luis). `matriz_v1.{json,md}` se conservan sin cambios.
- **Fuente de teoremas verificada:** `lean/teoremas.txt` (`154` teoremas).
- **Exclusión:** `F5-NC` queda fuera del cuerpo principal (solo apéndice).
- **Leyenda (4 veredictos congelados):** `P` = `PASA` · `FD` = `FALLO POR DISEÑO` · `F!` = `FALLO DESCUBIERTO` · `FA` = `FUERA DE ALCANCE`.
- **Nota de alcance:** *sin* clasificación en `(a)/(b)/(c)` (reservada para F8).

## 1. Matriz principal `v2` (`15 × 11 = 165` casillas)

| Variante | Fam. | Fidelidad | C1 | C2 | C3 | C4 | C5 | C6 | C7 | C8 | C9 | C10a | C10b | P / FD / F! / FA | Condición aparte |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `F1-KM-D3` | F1 | DIRECTA / INDIRECTA | FD | FD | FD | P | FD | FA | F! | FA | F! | FA | FA | 1 / 4 / 2 / 4 | — |
| `F1-KM-D5` | F1 | DIRECTA / INDIRECTA | FD | FD | FD | FD | FD | FD | FA | FA | FA | FA | FA | 0 / 6 / 0 / 5 | — |
| `F1-FB` | F1 | DIRECTA / INDIRECTA | FD | FD | FD | P | FD | FD | F! | FA | F! | FA | FA | 1 / 5 / 2 / 3 | — |
| `F1-HM` | F1 | DIRECTA | P | P | P | P | F! | F! | P | FA | P | FA | FA | 6 / 0 / 2 / 3 | — |
| `F2-Q` | F2 | DIRECTA / INDIRECTA | P | P | F! | P | FD | P | P | P | P | P | FA | 8 / 1 / 1 / 1 | — |
| `F2-B` | F2 | DIRECTA | P | P | P | P | P | F! | P | F! | P | F! | FA | 7 / 0 / 3 / 1 | — |
| `F2-C` | F2 | DIRECTA | P | P | P | P | P | F! | F! | P | F! | FA | FA | 6 / 0 / 3 / 2 | — |
| `F3-WS` | F3 | DIRECTA | P | P | P | P | P | F! | P | F! | P | F! | FA | 7 / 0 / 3 / 1 | — |
| `F3-KB` | F3 | INDIRECTA* | P | P | P | FD | P | P | P | P | P | P | FA | 9 / 1 / 0 / 1 | — |
| `F4-PAL` | F4 | DIRECTA / INDIRECTA | P | P | P | P | FD | F! | P | FA | P | P | FA | 7 / 1 / 1 / 2 | — |
| `F4-TOP` | F4 | DIRECTA | P | P | P | P | P | F! | F! | FA | P | FA | P | 7 / 0 / 2 / 2 | — |
| `F5-KK` | F5 | INDIRECTA* | P | P | P | P | P | F! | P | F! | P | P | FA | 8 / 0 / 2 / 1 | — |
| `F6-KR` | F6 | DIRECTA | P | P | P† | FD | P | F! | P | FA | P | FA | FA | 6 / 1 / 1 / 3 | C3: PASA CONDICIONADO |
| `F6-DZ` | F6 | DIRECTA | P | P | F! | P | P | P | P | FA | P | FA | FA | 7 / 0 / 1 / 3 | — |
| `F7-RAM` | F7 | DIRECTA / INDIRECTA | P | P | P | FD | P | F! | F! | FA | P | FA | FA | 5 / 1 / 2 / 3 | — |
| **Totales (`P/FD/F!/FA`)** | — | — | 12/3/0/0 | 12/3/0/0 | 10/3/2/0 | 11/4/0/0 | 9/5/1/0 | 3/2/9/1 | 9/0/5/1 | 3/0/3/9 | 11/0/3/1 | 4/0/2/9 | 1/0/0/14 | **85 / 20 / 25 / 35** | `1` casilla† |

**Control de integridad:** `15 × 11 = 165` casillas; respaldos: `LEAN` = 110, `LEAN+TEXTO` = 20, `TEXTO` = 35, `ARGUMENTO` = 0; casillas solo `ARGUMENTO` = `0`.  
† `(F6-KR, C3)` mantiene el veredicto congelado `PASA` (sin crear un quinto veredicto) y se marca aparte como **`PASA CONDICIONADO`** (requiere hipótesis adicional explícita de F4b; ver §4).

## 2. Lecturas auxiliares / sensibilidad (fuera de los totales `15 × 11`)

| Lectura auxiliar | C1 | C2 | C3 | C4 | C5 | C6 | C7 | C8 | C9 | C10a | C10b | P / FD / F! / FA | Nota |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `F3-KB (lectura solo K, exigiendo K_0 Anuncio_K)` | F! | F! | F! | P | F! | F! | F! | F! | F! | F! | FA | 1 / 0 / 9 / 1 | En todo ModeloPlaus W N, exigir K_0(Anuncio_K) colapsa (choque_general_T) y R_K 0 es universal en m_F3KB_dos_niveles. |
| `F3-KB (lectura solo K, sin exigir K_0 Anuncio_K — coincide con F2-Q)` | P | P | F! | P | FD | P | P | P | P | P | FA | 8 / 1 / 1 / 1 | Renunciar a K_0(Anuncio_K) bajo S5+Obs+Ret reproduce exactamente el perfil de F2-Q (m_F2Q N). |
| `F4-TOP (lectura solo N días discretos, baseDias N hN)` | F! | F! | F! | P | F! | F! | F! | FA | F! | FA | FA | 1 / 0 / 7 / 3 | Restringida a la semana discreta de N días, d_∞(E) = ∅ para todo E ⊆ Fin N; la variante deja de ser consistente en C1–C3, C5–C7 y C9. |

## 3. Coherencia de testigos en `C1–C5` (Paso 3)

| Variante | ¿Un mismo modelo / familia `N` cubre `C1–C5`? | Detalle |
|---|---|---|
| `F1-KM-D3` | N/A (refutación) | Prueba sintáctica única `F1KM_refuta_D3` para `C1–C3, C5`; `C4` usa modelo `S5` de 1 mundo (`Bateria_F1KM_D3_C4_consistente`). |
| `F1-KM-D5` | N/A (refutación) | Prueba sintáctica única `F1KM_D5_inconsistente` para `C1–C3, C5`; `C4` usa `Bateria_F1KM_D5_C4_inconsistente` (`{R1, T}`). |
| `F1-FB` | N/A (refutación) | Familia sintáctica única `F1FB_H1b_minimo N` (`∀ N ≥ 1`) para `C1–C3, C5`; `C4` usa modelo `S5` de 1 mundo (`Bateria_F1FB_C4_consistente N`). |
| `F1-HM` | SÍ (misma familia `N`) | `evalHM` con `I1' ∧ I4'` (`∀ N ≥ 2`) cubre `C1–C4`; `C5` prueba el fallo sintáctico de `I4'` (y no existencia de `I5'`). |
| `F2-Q` | SÍ (misma familia `N`) | `m_F2Q N` (`∀ N ≥ 1`) sirve para `C1–C5` (además `C6, C9, C10a`); solo `C7` quita `wnone` (`Fin N`) y `C8` usa `Modelo2A`. |
| `F2-B` | SÍ (misma familia `N`) | `m_semana N` (`∀ N ≥ 2`) sirve para `C1–C5`; `C7` quita `wnone`, `C9` usa `m_semana_cond N`. |
| `F2-C` | SÍ (modelo único) | `m_chow_fuerte` (`Fin 3`, `S5`) sirve para `C1–C5` **y** `C8` simultáneamente (reforzado en F5b). |
| `F3-WS` | SÍ (misma familia `N`) | `m_semana N` (`∀ N ≥ 2`) sirve para `C1–C5`; `C7` quita `wnone`, `C9` usa `m_semana_cond N`. |
| `F3-KB` | SÍ en `C1–C5` (`C9` cambia) | `m_F3KB_dos_niveles N` (`∀ N ≥ 1`) cubre `C1–C5` (y `C6, C10a`). En `C9` cambia a `m_F3KB_derrota N` (`N ≥ 2`), donde `Ret_B` falla; `C7` quita `wnone` y `C8` usa 2 agentes. |
| `F4-PAL` | SÍ (misma familia `N`) | `X_inicial N` / `paso_PAL` (`∀ N ≥ 2`) cubre `C1–C5` y `C7, C10a`; `C9` añade `wnone` (`Fin (N+1)`). |
| `F4-TOP` | NO (múltiples espacios; ninguno es `N` días) | `C1–C2` usan `baseIndiscreto2`/`baseCofinitaNat` (`d_∞ = X`); `C3, C5` usan `baseMixto3'` (`d_∞ = {0,1}`); `C4` es universal (`intT`); `C10b` usa `PtInf`/`ℚ`/cofinita. En `baseDias N hN` (`solo N días`), `C1–C3, C5–C7, C9` fallan. |
| `F5-KK` | SÍ (misma familia `N`) | `m_margen N` (`∀ N ≥ 3`) cubre `C1–C5` **y** `C7, C9, C10a`. |
| `F6-KR` | SÍ (misma familia `N`, salvo `C4`) | `V_KR_bloqueo N d` (`∀ N ≥ 2`) cubre `C1, C2, C5` (y `C7, C9`); `C3` usa derivación sintáctica condicionada (`F4b`); `C4` es `GL + T ⊢ ⊥`. |
| `F6-DZ` | SÍ (misma familia `N`) | `m_S5_R N` (`∀ N ≥ 1`) cubre `C1–C5` (y `C6, C9`); `C7` usa `m_S5_D N` (`Fin N`). |
| `F7-RAM` | NO (3 testigos Beth distintos) | `C1, C2, C5` usan `M_SEP3` (3 hojas); `C3` usa `M_antes_RAM` (añade mundo vacío); `C4` cruza `M_SEP3`, árboles finitos y `M_inf`; `C9` usa `M_SEP3_cond` (4 hojas). |

## 4. Comparación estricta (`FA` no es fallo) — `v1` vs. `v2`

> **Regla corregida:** dos variantes consistentes son incomparables *solo* si cada una `PASA` al menos una prueba en la que la otra tiene `FALLO POR DISEÑO` o `FALLO DESCUBIERTO`. `FUERA DE ALCANCE` **no** cuenta como fallo.

> **Aviso estructural sobre `"ninguna pasa las 11"`:** el criterio `C10b` (topología evidencial infinita) solo es expresable en `F4-TOP`, que a su vez es `FA` en `C8` y `C10a`. Por tanto, `"0 pasan las 11"` es **en parte un artefacto estructural de alcance**. El criterio sustantivo no trivial es la cláusula de `§11.5 (a)`: **`0 FD` y `0 F!`**.

### 4.1 Recálculo estricto de `v1` (`13 × 11`, archivada en `matriz_v1.{json,md}`)

- **Cláusula `§11.5 (a)` (`0 FD` y `0 F!`):** **`['F3-KB']`** (`F3-KB`, variante `INDIRECTA`, con `10 P / 0 FD / 0 F! / 1 FA`; a nivel de familia, `F3` incluye `F3-WS` con `3 F!`).
- **Pares estrictos incomparables en `v1`:** **`26`** (coincide con el recálculo de Claude: **`True`**).
- **Sobreviven a quitar cualquier prueba `C` en `v1`:** **`6`** — `F2-Q vs F2-BC`, `F2-Q vs F3-WS`, `F2-Q vs F4-TOP`, `F2-Q vs F5-KK`, `F2-Q vs F6-KR`, `F2-Q vs F7-RAM`.
- **Sin `INDIRECTA` en `v1` (`11` var., `9` consist.):** `sin_fallos (§11.5a) = []`, `23` pares, `5` sobreviven LOO.

### 4.2 Resultados estrictos de `v2` (`15 × 11`) y sensibilidades

| Escenario (`v2`) | Variantes | Consistentes | `0 FD, 0 F!` (`§11.5a`) | Pares incomp. | Sobreviven LOO criterios |
|---|---|---|---|---|---|
| Base `v2` (`F3-KB` vara `B`, `F4-TOP` general) | 15 | 12 | ninguna | **43** | **7** (`F2-Q–F2-B`, `F2-Q–F2-C`, `F2-Q–F3-WS`, `F2-Q–F4-TOP`, `F2-Q–F5-KK`, `F2-Q–F6-KR`, `F2-Q–F7-RAM`) |
| Sin `INDIRECTA` (`F3-KB`, `F5-KK`) | 13 | 10 | ninguna | **31** | **6** (`F2-Q–F2-B`, `F2-Q–F2-C`, `F2-Q–F3-WS`, `F2-Q–F4-TOP`, `F2-Q–F6-KR`, `F2-Q–F7-RAM`) |
| Sin casilla `(F6-KR, C3)` (`PASA CONDICIONADO` → `FA`) | 15 | 12 | ninguna | **42** | **6** (`F2-Q–F2-B`, `F2-Q–F2-C`, `F2-Q–F3-WS`, `F2-Q–F4-TOP`, `F2-Q–F5-KK`, `F2-Q–F7-RAM`) |
| Sin `(F6-KR, C3)` y sin `INDIRECTA` | 13 | 10 | ninguna | **30** | **5** (`F2-Q–F2-B`, `F2-Q–F2-C`, `F2-Q–F3-WS`, `F2-Q–F4-TOP`, `F2-Q–F7-RAM`) |
| Con `F4-TOP (solo N días)` | 15 | 11 | ninguna | **37** | **6** (`F2-Q–F2-B`, `F2-Q–F2-C`, `F2-Q–F3-WS`, `F2-Q–F5-KK`, `F2-Q–F6-KR`, `F2-Q–F7-RAM`) |
| Con `F4-TOP (solo N días)` y sin `INDIRECTA` | 13 | 9 | ninguna | **26** | **5** (`F2-Q–F2-B`, `F2-Q–F2-C`, `F2-Q–F3-WS`, `F2-Q–F6-KR`, `F2-Q–F7-RAM`) |
| Sin `F2-Q` y sin `INDIRECTA` | 12 | 9 | ninguna | **23** | **0** (ninguno) |

### 4.3 *Leave-one-criterion-out* en `v2` (quitando 1 prueba `C` cada vez)

| Prueba omitida | `0 FD, 0 F!` (15 var.) | Pares incomp. (15) | `0 FD, 0 F!` (13 no-ind.) | Pares incomp. (13) |
|---|---|---|---|---|
| sin `C1` | ninguna | 43 | ninguna | 31 |
| sin `C2` | ninguna | 43 | ninguna | 31 |
| sin `C3` | `F6-DZ` | 31 | `F6-DZ` | 21 |
| sin `C4` | `F3-KB` | 29 | ninguna | 26 |
| sin `C5` | ninguna | 33 | ninguna | 21 |
| sin `C6` | ninguna | 38 | ninguna | 27 |
| sin `C7` | ninguna | 40 | ninguna | 28 |
| sin `C8` | ninguna | 40 | ninguna | 29 |
| sin `C9` | ninguna | 42 | ninguna | 30 |
| sin `C10a` | ninguna | 41 | ninguna | 29 |
| sin `C10b` | ninguna | 43 | ninguna | 31 |

### 4.4 *Leave-one-variant-out* en `v2` (quitando 1 variante consistente cada vez)

| Variante omitida | Consist. | Pares base | Mín. pares al quitar 1 criterio | Pares fijos que sobreviven a TODO LOO |
|---|---|---|---|---|
| sin `F1-HM` | 11 | 36 | 24 | **7** |
| sin `F2-Q` **← crítica** | 11 | 33 | 20 | **0** |
| sin `F2-B` | 11 | 38 | 25 | **6** |
| sin `F2-C` | 11 | 33 | 22 | **6** |
| sin `F3-WS` | 11 | 38 | 25 | **6** |
| sin `F3-KB` | 11 | 34 | 23 | **7** |
| sin `F4-PAL` | 11 | 34 | 22 | **7** |
| sin `F4-TOP` | 11 | 37 | 25 | **6** |
| sin `F5-KK` | 11 | 39 | 26 | **6** |
| sin `F6-KR` | 11 | 37 | 26 | **6** |
| sin `F6-DZ` | 11 | 33 | 20 | **7** |
| sin `F7-RAM` | 11 | 38 | 25 | **6** |

*(Nota clave: al quitar `F2-Q` siguen quedando **`33`** pares incomparables en la base —**`23`** sin `INDIRECTA`— y al menos **`20`** bajo cualquier eliminación de 1 criterio, pero **`0`** pares concretos sobreviven simultáneamente a **las 11** eliminaciones: la doble redundancia de los 7 pares fijos depende por entero de `F2-Q`.)*

## 5. Decisión de `H6` en `v1` y en `v2`, y balance de cambios (Paso 5)

- **`H6` en `v1` (`13 × 11`):** ninguna variante pasa las 11 pruebas (artefacto estructural de `C10b`); hay `26` pares estrictos incomparables (`6` resisten todo LOO). **Salvedad crucial (`§11.5a`):** `F3-KB` (`INDIRECTA`) tiene **`0 FD` y `0 F!`** (`10 P, 1 FA`), cumpliendo esa cláusula a nivel de variante (no a nivel de familia completa `F3`, ni sin `INDIRECTA`).
- **`H6` en `v2` (`15 × 11`):** **CONFIRMADA** en la cláusula sustantiva (`0` variantes pasan las 11 **y** `0` variantes quedan con `0 FD, 0 F!`, tanto con `INDIRECTA` como sin `INDIRECTA`). Hay `43` pares estrictos incomparables (`31` sin `INDIRECTA`), `7` sobreviven a cualquier eliminación de 1 criterio (`6` sin `INDIRECTA`, `5` además sin `(F6-KR, C3)`).
- **Sin clasificación `(a)/(b)/(c)`:** reservada para F8.

### Qué cambia entre `v1` y `v2`
- Tamaño de la matriz: `13 × 11 = 143` (`v1`) → `15 × 11 = 165` (`v2`) al separar `F1-KM` en `D3`/`D5` y `F2-BC` en `F2-B`/`F2-C`.
- Cláusula `§11.5 (a)` (`0 FD` y `0 F!`): en `v1` la cumple **`F3-KB`** (`10 P / 0 FD / 0 F! / 1 FA`, variante `INDIRECTA`); en `v2` **ninguna** variante la cumple (`F3-KB` pasa a `9 P / 1 FD / 0 F! / 1 FA` al usar la vara `B` en `C4`).
- Veredicto `(F1-KM-D5, C4)`: pasa de `PASA` (`v1`, sin diagonal) a **`FALLO POR DISEÑO`** (`v2`, `diag_D5 + R1 + T ⊢ ⊥`, sin axiomas).
- Veredicto `(F2-B, C8)`: al separar Binkley de Chow, `F2-B` pasa a **`FALLO DESCUBIERTO`** (`F2BC_chow_KT`) mientras `F2-C` pasa `C1–C5, C8` en un único modelo `S5` (`m_chow_fuerte`) y falla en `C7` y `C9`.
- Pares estrictos incomparables (`P` vs `FD`/`F!`, sin contar `FA`): `26` pares (`6` sobreviven LOO) en `v1` → `43` pares (`7` sobreviven LOO) en `v2` (la diferencia proviene de separar `F2-BC` en `F2-B` y `F2-C`, añadiendo `F2-Q vs F2-C`).
- Lectura `F4-TOP (solo N días)`: se explicita que si se restringe a `baseDias N hN`, `F4-TOP` cae de `7 P` (`C1–C5, C9, C10b`) a `1 P / 0 FD / 7 F! / 3 FA` y sale de las variantes consistentes.
- Condicionalidad de `(F6-KR, C3)`: marcada en columna aparte `PASA CONDICIONADO` (sin crear quinto veredicto) y verificada sin ella (`42` pares, `6` sobreviven LOO).

### Qué se mantiene entre `v1` y `v2`
- En ambas (`v1` y `v2`), **ninguna** variante obtiene `PASA` en las 11 pruebas (en parte por el artefacto estructural de `C10b`, solo expresable en `F4-TOP`, que es `FA` en `C8` y `C10a`).
- En ambas (`v1` y `v2`), **sin `INDIRECTA`**, ninguna variante queda sin fallos (`0 FD, 0 F!`) ni alcanza `10/10` en ninguna eliminación de 1 criterio.
- En ambas (`v1` y `v2`), **`100 %` de las casillas `P`, `FD` y `F!`** tienen respaldo directo en Lean 4 (`0` casillas solo `ARGUMENTO`).
- El núcleo de pares incomparables que resiste quitar cualquier criterio individual está anclado en **`F2-Q`** (6 pares en `v1`, 7 en `v2` — al quitar `F2-Q`, `LOO_surv` cae de `7` a `0`, aunque quedan `33` pares base).
- Los fallos de `C6` (`N = 1`) en `F1-FB`, `F1-HM`, `F2-B`, `F2-C`, `F3-WS`, `F4-PAL`, `F4-TOP`, `F5-KK`, `F6-KR` y `F7-RAM`, y la asimetría `F4-TOP` (`C10b` vs. `C6–C7`), no cambian.
- Los 3 niveles de `(F7-RAM, C4)` y el contraste `F6-KR` (`GL + T ⊢ ⊥`) permanecen idénticos.

## 6. Detalle certificado por casilla (`v2`: `165` entradas)

### `F1-KM-D3` — Kaplan–Montague (1960) — D3 (2 días) (`M2`, `DIRECTA / INDIRECTA`)
- **Vara evaluada:** rSoloR1 / rR1KT con diag_D3.

| Criterio | Veredicto | Condición | Respaldo | Teoremas Lean 4 | Alcance y nota / cita |
|---|---|---|---|---|---|
| `C1` | `FALLO POR DISEÑO` | — | `LEAN+TEXTO` | `F1KM_refuta_D3` | **Cita:** Kaplan & Montague (1960), pp. 83–84 (D3, prueba de ¬D3). **Alcance:** Variante F1-KM-D3 (D3 de 2 días con B1–B4). B1–B4 prueban ¬D3 usando solo R1 y diag_D3. |
| `C2` | `FALLO POR DISEÑO` | — | `LEAN+TEXTO` | `F1KM_refuta_D3` | **Cita:** Kaplan & Montague (1960), pp. 83–84 (D3). **Alcance:** Variante F1-KM-D3. Al derivarse ⊢ ¬D3, no hay ejecución consistente bajo el anuncio D3. |
| `C3` | `FALLO POR DISEÑO` | — | `LEAN+TEXTO` | `F1KM_refuta_D3` | **Cita:** Kaplan & Montague (1960), pp. 83–84 (D3). **Alcance:** Variante F1-KM-D3. Sin modelo consistente sobreviviente de D3, no hay reducción informativa consistente. |
| `C4` | `PASA` | — | `LEAN` | `Bateria_F1KM_D3_C4_consistente` | **Alcance:** Variante F1-KM-D3 bajo rR1KT (clásica + T + cierre + R1) + diag_D3 + B1–B4 + E2_km. Consistente en modelo S5 de 1 mundo (M=True, T=False, D3=False): las reglas propias más diag_D3 no derivan ⊥ por sí solas (sin imponer D3 como verdadero). |
| `C5` | `FALLO POR DISEÑO` | — | `LEAN+TEXTO` | `F1KM_refuta_D3` | **Cita:** Kaplan & Montague (1960), pp. 82–84 (D2–D3). **Alcance:** Variante F1-KM-D3. La sorpresa autorreferencial D3 se autoderriba por diseño con B1–B4. |
| `C6` | `FUERA DE ALCANCE` | — | `TEXTO` | — | **Alcance:** Variante F1-KM-D3. D3 formula un anuncio de 2 días (M, T) con dos índices ks y km; el caso de 1 día (N=1) corresponde a F1-KM-D5. |
| `C7` | `FALLO DESCUBIERTO` | — | `LEAN` | `F1KM_refuta_D3` | **Alcance:** Variante F1-KM-D3 (2 días sin mundo sin examen). La refutación de D3 no usa un mundo sin examen; fijar la fecha de antemano (L=D) no restaura consistencia. |
| `C8` | `FUERA DE ALCANCE` | — | `TEXTO` | — | **Alcance:** Formalismo M2. ks y km en D3 representan dos instantes de un único estudiante con puente B4, no dos agentes sincrónicos independientes K_a ≠ K_b. |
| `C9` | `FALLO DESCUBIERTO` | — | `LEAN` | `Bateria_F1KM_C9_condicional_refuta_E` | **Alcance:** Variante F1-KM-D3 (D3 condicional de 2 días). Incluso en forma condicional (E → S_cond), D3_cond con B1c–B4c refuta la existencia del examen (M ⊻ T). |
| `C10a` | `FUERA DE ALCANCE` | — | `TEXTO` | — | **Alcance:** Formalismo M2. M2 (Pr y ks/km) carece de operadores temporales indexados K_r, K_t para formular Ret_global. |
| `C10b` | `FUERA DE ALCANCE` | — | `TEXTO` | — | **Alcance:** Formalismo M2. Sintaxis modal finitaria sin topología evidencial infinita ni derivada de Cantor d_∞. |

### `F1-KM-D5` — Kaplan–Montague (1960) — D5 (El Conocedor) (`M2`, `DIRECTA / INDIRECTA`)
- **Vara evaluada:** rKM_all / {R1, T} con diag_D5.

| Criterio | Veredicto | Condición | Respaldo | Teoremas Lean 4 | Alcance y nota / cita |
|---|---|---|---|---|---|
| `C1` | `FALLO POR DISEÑO` | — | `LEAN+TEXTO` | `F1KM_D5_inconsistente` | **Cita:** Kaplan & Montague (1960), pp. 87–88 (D5 y S1–S3). **Alcance:** Variante F1-KM-D5 (D5 ↔ Pr(¬D5) con S1–S3). El Conocedor es inconsistente con S1, S2 y S3. |
| `C2` | `FALLO POR DISEÑO` | — | `LEAN+TEXTO` | `F1KM_D5_inconsistente` | **Cita:** Kaplan & Montague (1960), pp. 87–88 (D5 y S1–S3). **Alcance:** Variante F1-KM-D5. Al derivarse ⊥, no existe ejecución consistente. |
| `C3` | `FALLO POR DISEÑO` | — | `LEAN+TEXTO` | `F1KM_D5_inconsistente` | **Cita:** Kaplan & Montague (1960), pp. 87–88 (D5 y S1–S3). **Alcance:** Variante F1-KM-D5. Sin modelo consistente, no hay reducción informativa consistente. |
| `C4` | `FALLO POR DISEÑO` | — | `LEAN+TEXTO` | `Bateria_F1KM_D5_C4_inconsistente` | **Cita:** Kaplan & Montague (1960), pp. 87–88 (D5 y S1/T; la propia diagonal D5 es incompatible con T y necesitación R1). **Alcance:** Variante F1-KM-D5 con sus axiomas propios (diag_D5 + R1 + T, sin axiomas extra). CORREGIDA en F5b: T da ¬D5, R1 da Pr(¬D5) y diag_D5 da D5, derivando ⊥ sin necesitar S2, S3 ni K_Pr. |
| `C5` | `FALLO POR DISEÑO` | — | `LEAN+TEXTO` | `F1KM_D5_inconsistente` | **Cita:** Kaplan & Montague (1960), pp. 87–88 (D5). **Alcance:** Variante F1-KM-D5. D5 se autoderriba por diseño al exigir su propia incognoscibilidad. |
| `C6` | `FALLO POR DISEÑO` | — | `LEAN+TEXTO` | `F1KM_D5_inconsistente` | **Cita:** Kaplan & Montague (1960), pp. 87–88 (D5). **Alcance:** Variante F1-KM-D5 (forma mooreana sintáctica, 1 proposición). D5 es el núcleo inconsistente de 1 día/proposición con S1–S3 (y ya con R1 + T). |
| `C7` | `FUERA DE ALCANCE` | — | `TEXTO` | — | **Alcance:** Variante F1-KM-D5. D5 consta de una sola proposición autorreferencial sin días ni estructura de baraja (L=D). |
| `C8` | `FUERA DE ALCANCE` | — | `TEXTO` | — | **Alcance:** Formalismo M2. M2 carece de dos agentes sincrónicos independientes K_a ≠ K_b. |
| `C9` | `FUERA DE ALCANCE` | — | `TEXTO` | — | **Alcance:** Variante F1-KM-D5. D5 no posee antecedente de existencia de examen E para construir E → S_cond. |
| `C10a` | `FUERA DE ALCANCE` | — | `TEXTO` | — | **Alcance:** Formalismo M2. M2 carece de operadores temporales indexados K_r, K_t para formular Ret_global. |
| `C10b` | `FUERA DE ALCANCE` | — | `TEXTO` | — | **Alcance:** Formalismo M2. Sintaxis modal finitaria sin topología evidencial infinita ni derivada de Cantor d_∞. |

### `F1-FB` — Fitch (1964) / Chow (1998) / Breitner (2016) — gödelizada (`M2`, `DIRECTA / INDIRECTA`)
- **Vara evaluada:** rSoloR1 / rR1KT con diag_FB.

| Criterio | Veredicto | Condición | Respaldo | Teoremas Lean 4 | Alcance y nota / cita |
|---|---|---|---|---|---|
| `C1` | `FALLO POR DISEÑO` | — | `LEAN+TEXTO` | `F1FB_H1b_minimo` | **Cita:** Chow (1998), §2 p. 6 ((†)); Breitner (2016), pp. 4–5 (⊢ Neg P, N=2). **Alcance:** Variante F1-FB (∀ N ≥ 1, solo R1 + diagonal). Prueba ⊢ ¬S_auto para todo N ≥ 1. |
| `C2` | `FALLO POR DISEÑO` | — | `LEAN+TEXTO` | `F1FB_H1b_minimo` | **Cita:** Chow (1998), §2 p. 6 ((†)); Breitner (2016), pp. 4–5. **Alcance:** Variante F1-FB (∀ N ≥ 1). Como ⊢ ¬S_auto, no admite ejecución consistente junto con el anuncio. |
| `C3` | `FALLO POR DISEÑO` | — | `LEAN+TEXTO` | `F1FB_H1b_minimo` | **Cita:** Chow (1998), §2 p. 6 ((†)); Breitner (2016), pp. 4–5. **Alcance:** Variante F1-FB (∀ N ≥ 1). Sin satisfacibilidad del anuncio, no hay reducción consistente. |
| `C4` | `PASA` | — | `LEAN` | `Bateria_F1FB_C4_consistente` | **Alcance:** Variante F1-FB (∀ N ≥ 1) bajo rR1KT + diag_FB N S + E_unico_f N. Revisada en F5b: consistente en modelo S5 de 1 mundo (E_0=True, S=False); clásica + T + cierre + R1 + diag_FB no derivan ⊥ (solo refutan S). |
| `C5` | `FALLO POR DISEÑO` | — | `LEAN+TEXTO` | `F1FB_H1b_minimo` | **Cita:** Chow (1998), §2 p. 6 ((†)); Breitner (2016), pp. 4–5. **Alcance:** Variante F1-FB (∀ N ≥ 1). La sorpresa autorreferencial S se autorrefuta ya con R1 y lema diagonal. |
| `C6` | `FALLO POR DISEÑO` | — | `LEAN+TEXTO` | `F1FB_H1b_minimo` | **Cita:** Chow (1998), §2 p. 6 y §4 p. 9; Breitner (2016), pp. 4–5. **Alcance:** Variante F1-FB (instancia N=1). En N=1, F1FB_H1b_minimo 1 S deriva ⊢ ¬S. |
| `C7` | `FALLO DESCUBIERTO` | — | `LEAN` | `F1FB_H1b_minimo` | **Alcance:** Variante F1-FB (∀ N ≥ 1, sin mundo sin examen). La derivación ⊢ ¬S no usa un mundo sin examen; fijar la fecha (L=D) no la evita. |
| `C8` | `FUERA DE ALCANCE` | — | `TEXTO` | — | **Alcance:** Formalismo M2. M2 carece de dos agentes sincrónicos independientes K_a ≠ K_b. |
| `C9` | `FALLO DESCUBIERTO` | — | `LEAN` | `Bateria_F1FB_C9_condicional_refuta_E` | **Alcance:** Variante F1-FB (∀ N ≥ 1, forma condicional). diag_FB_cond N S deriva ⊢ S → ¬E_unico_f N solo con R1. |
| `C10a` | `FUERA DE ALCANCE` | — | `TEXTO` | — | **Alcance:** Formalismo M2. Pr no posee índices temporales K_r, K_t para formular Ret_global. |
| `C10b` | `FUERA DE ALCANCE` | — | `TEXTO` | — | **Alcance:** Formalismo M2. Sintaxis modal finitaria sin topología evidencial infinita ni derivada de Cantor d_∞. |

### `F1-HM` — Halpern–Moses (1986) — punto fijo I4' (`M2`, `DIRECTA`)
- **Vara evaluada:** evalHM (S5 universal, propuesta I4').

| Criterio | Veredicto | Condición | Respaldo | Teoremas Lean 4 | Alcance y nota / cita |
|---|---|---|---|---|---|
| `C1` | `PASA` | — | `LEAN` | `F1HM_I4_consistente_salvo_ultimo` | **Alcance:** Propuesta consistente I4' de F1-HM (∀ N ≥ 2). diag_HM_I2 y I1' ∧ I4' son satisfacibles en evalHM para todo d < N − 1. |
| `C2` | `PASA` | — | `LEAN` | `F1HM_I4_consistente_salvo_ultimo` | **Alcance:** Propuesta consistente I4' de F1-HM (∀ N ≥ 2). Ejecutable en todo día d ∈ {0..N−2} bajo I1' ∧ I4'. |
| `C3` | `PASA` | — | `LEAN` | `F1HM_I4_descarta_ultimo`, `F1HM_I4_consistente_salvo_ultimo` | **Alcance:** Propuesta consistente I4' de F1-HM (∀ N ≥ 2). Bajo Con(I1') y R1, I4' descarta estrictamente N − 1 y conserva {0..N−2}. |
| `C4` | `PASA` | — | `LEAN` | `Bateria_F1HM_evalHM_C4` | **Alcance:** Semántica S5 universal evalHM de F1-HM. Valida lógica clásica (LEM), factividad T y cierre deductivo K. |
| `C5` | `FALLO DESCUBIERTO` | — | `LEAN` | `Bateria_F1HM_I4_fallo_C5`, `F1HM_I5_sin_solucion` | **Alcance:** Propuesta I4' (y nota sobre I5') en F1-HM. I4' prueba Pr(((I1' ∧ I4') ∧ no_antes(N−2)) → E_{N−2}), rompiendo sorpresa en el nuevo último día; I5' carece de solución. |
| `C6` | `FALLO DESCUBIERTO` | — | `LEAN` | `Bateria_F1HM_I4_fallo_n1_C6` | **Alcance:** Propuesta I4' de F1-HM en N=1. Para N=1, Con(I1') y R1 derivan ¬(I1' ∧ I4'). |
| `C7` | `PASA` | — | `LEAN` | `F1HM_I4_consistente_salvo_ultimo` | **Alcance:** Propuesta I4' de F1-HM (∀ N ≥ 2). I1' fija el examen en {0..N−1} sin mundo sin examen, y I1' ∧ I4' sigue satisfacible en {0..N−2}. |
| `C8` | `FUERA DE ALCANCE` | — | `TEXTO` | — | **Alcance:** Formalismo M2. M2 carece de dos agentes sincrónicos independientes K_a ≠ K_b. |
| `C9` | `PASA` | — | `LEAN` | `Bateria_F1HM_C9_condicional` | **Alcance:** Propuesta I4' de F1-HM (∀ N ≥ 2, forma condicional). I4' es consistente tanto con ¬I1' como con I1' ∧ E_d para todo d < N − 1. |
| `C10a` | `FUERA DE ALCANCE` | — | `TEXTO` | — | **Alcance:** Formalismo M2. El operador Pr de H&M (1986) no tiene índices temporales K_r, K_t para Ret_global. |
| `C10b` | `FUERA DE ALCANCE` | — | `TEXTO` | — | **Alcance:** Formalismo M2. Sintaxis modal finitaria sin topología evidencial infinita ni d_∞. |

### `F2-Q` — Quine (1953) / Williams (2007) — dos reducciones (`M1`, `DIRECTA / INDIRECTA`)
- **Vara evaluada:** K_d (S5 temporal sin K_0 Anuncio).

| Criterio | Veredicto | Condición | Respaldo | Teoremas Lean 4 | Alcance y nota / cita |
|---|---|---|---|---|---|
| `C1` | `PASA` | — | `LEAN` | `F2Q_modelo_S5` | **Alcance:** Modelo m_F2Q N (∀ N ≥ 1, S5 temporal). E ∧ S es verdadero en todo día d ∈ {0..N−1} (sin exigir K_0(E ∧ S)). |
| `C2` | `PASA` | — | `LEAN` | `F2Q_modelo_S5` | **Alcance:** Modelo m_F2Q N (∀ N ≥ 1). Compatible con examen sorpresa en cualquier día d, incluido N − 1. |
| `C3` | `FALLO DESCUBIERTO` | — | `LEAN` | `Bateria_F2Q_C3_mF2Q_no_reduce`, `F2Q_coste_KE_ultimo_dia`, `F2Q_coste_KE_n1` | **Alcance:** Modelo testigo m_F2Q N (y subvariante con K_0 E); no refuta necesariamente toda lectura filosófica de Quine/Williams. En m_F2Q N, R 0 es universal sobre Fin (N+1): no elimina ningún mundo (tampoco wnone). Si se añade K_0 E, colapsan el último día y N=1. |
| `C4` | `PASA` | — | `LEAN` | `Bateria_M1_C4_clasica_y_cierre`, `F2Q_modelo_S5` | **Alcance:** Modelo m_F2Q N (S5 temporal). Mantiene lógica clásica, factividad T y cierre deductivo K (más B, KK, Obs y Ret). |
| `C5` | `FALLO POR DISEÑO` | — | `LEAN+TEXTO` | `F2Q_modelo_S5`, `F2Q_reduccion_debil` | **Cita:** Williams (2007), §§II, VIII, X; Kaplan & Montague (1960), pp. 80–82; Wright & Sudbury (1977), pp. 48–49. **Alcance:** Variante F2-Q (∀ N ≥ 1). Por diseño niega K_0(E ∧ S), distinguiendo la reducción débil ⊢ ¬K_0(E ∧ S) de la fuerte. |
| `C6` | `PASA` | — | `LEAN` | `F2Q_modelo_S5` | **Alcance:** Modelo m_F2Q 1 (N=1). Sobrevive en N=1 porque no adquiere K_0(E_1 ∧ ¬K_0 E_1). |
| `C7` | `PASA` | — | `LEAN` | `Bateria_F2Q_C7_baraja` | **Alcance:** Modelo baraja de F2-Q sobre Fin N (∀ N ≥ 2, sin wnone). Con E fijado en Fin N y S5 + Obs + Ret, E ∧ S vale en d < N − 1 (con ¬K_0 Anuncio). |
| `C8` | `PASA` | — | `LEAN` | `F2BC_chow_KT`, `F2BC_chow_modelo_sin_KaKb` | **Alcance:** Modelo sincrónico Modelo2A en KT (Chow 1998, (‡)). Rechazar conocimiento del anuncio (¬K_a K_b (‡)) resuelve el caso sincrónico multiagente. |
| `C9` | `PASA` | — | `LEAN` | `Bateria_F2Q_C9_condicional` | **Alcance:** Modelo m_F2Q N (∀ N ≥ 2, forma condicional). E_exacto y AnuncioCond valen en d < N − 1 (con ¬K_0 AnuncioCond). |
| `C10a` | `PASA` | — | `LEAN` | `F2Q_modelo_S5` | **Alcance:** Modelo m_F2Q N (∀ N ≥ 1). Conserva Ret_global de Chihara sin contradicción. |
| `C10b` | `FUERA DE ALCANCE` | — | `TEXTO` | — | **Alcance:** Formalismo M1. Horizonte temporal finito Fin N sin base topológica evidencial ni d_∞. |

### `F2-B` — Binkley (1968) — A5c temporal (`M1`, `DIRECTA`)
- **Vara evaluada:** J_t / K_t (T, D, KK, Obs, A5c sin Ret).

| Criterio | Veredicto | Condición | Respaldo | Teoremas Lean 4 | Alcance y nota / cita |
|---|---|---|---|---|---|
| `C1` | `PASA` | — | `LEAN` | `F2BC_semana_modelo` | **Alcance:** Modelo m_semana N (∀ N ≥ 2, Binkley A5c). Satisface E, S y K_0 Anuncio en todo día d < N con T, D, KK, Obs y A5c globales. |
| `C2` | `PASA` | — | `LEAN` | `F2BC_semana_modelo` | **Alcance:** Modelo m_semana N (∀ N ≥ 2). Permite examen sorpresa ejecutable en todo día d < N. |
| `C3` | `PASA` | — | `LEAN` | `Bateria_F2BC_F3WS_C3_reduce` | **Alcance:** Modelo m_semana N (∀ N ≥ 2). R 0 retiene {0..N−1} y excluye wnone. |
| `C4` | `PASA` | — | `LEAN` | `Bateria_M1_C4_clasica_y_cierre`, `F2BC_semana_modelo` | **Alcance:** Modelo m_semana N (∀ N ≥ 2). Valida lógica clásica, factividad T y cierre deductivo K globales. |
| `C5` | `PASA` | — | `LEAN` | `F2BC_semana_modelo` | **Alcance:** Modelo m_semana N (∀ N ≥ 2). K_0 Anuncio y S valen conjuntamente en todo día d < N. |
| `C6` | `FALLO DESCUBIERTO` | — | `LEAN` | `F2BC_binkley_A5c_falla_n1` | **Alcance:** Variante F2-B (A5c de Binkley, N=1). Sustituir A5b por A5c no salva la variante mooreana de 1 día. |
| `C7` | `PASA` | — | `LEAN` | `Bateria_F2BC_F3WS_C7_baraja` | **Alcance:** Modelo baraja sobre Fin N (∀ N ≥ 3, sin wnone). Con E fijado en Fin N y T, D, KK, Obs, A5c globales, E ∧ S y K_0 Anuncio valen en todo d < N − 1. |
| `C8` | `FALLO DESCUBIERTO` | — | `LEAN` | `F2BC_chow_KT` | **Alcance:** Variante F2-B frente a caso sincrónico multiagente (sin paso del tiempo ni A5c). CORREGIDA en F5b al separar Binkley de Chow: A5c temporal no bloquea ¬K_a K_b (‡) en KT. |
| `C9` | `PASA` | — | `LEAN` | `Bateria_F2BC_F3WS_C9_condicional` | **Alcance:** Modelo testigo m_semana_cond N (∀ N ≥ 3). Conserva T, D, KK, Obs y A5c globales junto con E_exacto, AnuncioCond y K_0 AnuncioCond en d < N − 1. |
| `C10a` | `FALLO DESCUBIERTO` | — | `LEAN` | `F3WS_coste_chihara_C10a` | **Alcance:** Variante F2-B (A5c) con Ret_global impuesto. Exigir externamente Ret_global junto con Obs, KK, T y K_0 Anuncio produce contradicción. |
| `C10b` | `FUERA DE ALCANCE` | — | `TEXTO` | — | **Alcance:** Formalismo M1. Horizonte temporal finito Fin N sin base topológica evidencial ni d_∞. |

### `F2-C` — Chow (1998) — (‡) sincrónico (`M1-2A`, `DIRECTA`)
- **Vara evaluada:** K_a ∧ K_b (S5 sincrónico, sin K_a K_b).

| Criterio | Veredicto | Condición | Respaldo | Teoremas Lean 4 | Alcance y nota / cita |
|---|---|---|---|---|---|
| `C1` | `PASA` | — | `LEAN` | `Bateria_F2C_chow_fuerte` | **Alcance:** Modelo S5 m_chow_fuerte (Fin 3, vara K_a ∧ K_b). En un único modelo S5 de 3 mundos valen P1 0, AnuncioChow 0, K_a AnuncioChow 0 y K_b AnuncioChow 0 (con ¬K_a K_b). |
| `C2` | `PASA` | — | `LEAN` | `Bateria_F2C_chow_fuerte` | **Alcance:** Modelo S5 m_chow_fuerte (Fin 3). La situación P1 0 es ejecutable junto con K_a AnuncioChow 0 y K_b AnuncioChow 0. |
| `C3` | `PASA` | — | `LEAN` | `Bateria_F2C_chow_fuerte` | **Alcance:** Modelo S5 m_chow_fuerte (Fin 3). Tanto Ra 0 como Rb 0 retienen el mundo 0 y excluyen estrictamente el mundo 2 (sin opción). |
| `C4` | `PASA` | — | `LEAN` | `Bateria_F2C_chow_fuerte` | **Alcance:** Modelo S5 m_chow_fuerte (Ra y Rb reflexivas, simétricas y transitivas). Conserva lógica clásica, factividad T y cierre deductivo K para ambos agentes a y b. |
| `C5` | `PASA` | — | `LEAN` | `Bateria_F2C_chow_fuerte` | **Alcance:** Modelo S5 m_chow_fuerte (Fin 3). K_a AnuncioChow 0, K_b AnuncioChow 0 y sorpresa ¬K_a P1 0 persisten simultáneamente (renunciando solo a K_a K_b). |
| `C6` | `FALLO DESCUBIERTO` | — | `LEAN` | `choque_n1_T` | **Alcance:** Forma de 1 opción / 1 día (choque_n1_T en KT). Con un solo agente y 1 día, T y K_0(E_1 ∧ ¬K_0 E_1) derivan contradicción sin requerir K_a K_b. |
| `C7` | `FALLO DESCUBIERTO` | — | `LEAN` | `Bateria_F2C_C7_baraja_imposible` | **Alcance:** Todo Modelo2A con L=D (∀ w, P1 w ∨ P2 w) y Ra reflexiva. Sin mundo 'ninguno', K_a(AnuncioChow) es imposible en todo marco reflexivo para a. |
| `C8` | `PASA` | — | `LEAN` | `Bateria_F2C_chow_fuerte`, `F2BC_chow_KT` | **Alcance:** Modelo S5 m_chow_fuerte (Fin 3, vara K_a ∧ K_b sin K_a K_b). Es el escenario nativo de Chow (1998, p. 8): K_a y K_b valen por separado aunque ¬K_a K_b. |
| `C9` | `FALLO DESCUBIERTO` | — | `LEAN` | `Bateria_F2C_C9_condicional_imposible` | **Alcance:** Todo Modelo2A con Ra reflexiva bajo K_a(AnuncioChowCond). Bajo K_a(AnuncioChowCond) y reflexividad de a, se refuta P1 ∨ P2 en w0. |
| `C10a` | `FUERA DE ALCANCE` | — | `TEXTO` | — | **Alcance:** Formalismo M1-2A. Modelo2A es estático/sincrónico sin índices temporales r < t para formular Ret_global. |
| `C10b` | `FUERA DE ALCANCE` | — | `TEXTO` | — | **Alcance:** Formalismo M1-2A. Modelo finito de 3 mundos sin base topológica evidencial ni derivada de Cantor d_∞. |

### `F3-WS` — Wright–Sudbury (1977) — sin retención (`M1`, `DIRECTA`)
- **Vara evaluada:** D^s_t (T, D, KK, Obs sin Ret).

| Criterio | Veredicto | Condición | Respaldo | Teoremas Lean 4 | Alcance y nota / cita |
|---|---|---|---|---|---|
| `C1` | `PASA` | — | `LEAN` | `F3WS_modelo_semana` | **Alcance:** Modelo m_semana N (∀ N ≥ 2, sin Ret ni Ret_ant). Satisface E, S y K_0 Anuncio en todo día d < N con T, D, KK y Obs globales. |
| `C2` | `PASA` | — | `LEAN` | `F3WS_modelo_semana` | **Alcance:** Modelo m_semana N (∀ N ≥ 2). Ejecutable en todo día d < N, perdiendo conocimiento del anuncio en la víspera de N − 1. |
| `C3` | `PASA` | — | `LEAN` | `Bateria_F2BC_F3WS_C3_reduce` | **Alcance:** Modelo m_semana N (∀ N ≥ 2). R 0 retiene {0..N−1} y excluye wnone. |
| `C4` | `PASA` | — | `LEAN` | `Bateria_M1_C4_clasica_y_cierre`, `F3WS_modelo_semana` | **Alcance:** Modelo m_semana N (∀ N ≥ 2). Valida lógica clásica, factividad T y cierre deductivo K globales. |
| `C5` | `PASA` | — | `LEAN` | `F3WS_modelo_semana` | **Alcance:** Modelo m_semana N (∀ N ≥ 2). Sostiene K_0 Anuncio y S en todo día d < N. |
| `C6` | `FALLO DESCUBIERTO` | — | `LEAN` | `F3WS_coste_n1_C6` | **Alcance:** Variante F3-WS (N=1). Abandonar Ret y Ret_ant no salva N=1. |
| `C7` | `PASA` | — | `LEAN` | `Bateria_F2BC_F3WS_C7_baraja` | **Alcance:** Modelo baraja sobre Fin N (∀ N ≥ 3, sin wnone). Sin Ret, el modelo sobre Fin N mantiene T, D, KK, Obs, E ∧ S y K_0 Anuncio para d < N − 1. |
| `C8` | `FALLO DESCUBIERTO` | — | `LEAN` | `F2BC_chow_KT` | **Alcance:** Variante F3-WS frente a caso sincrónico. El estudiante designado sincrónico no usa Ret; quitar Ret no bloquea Chow en KT. |
| `C9` | `PASA` | — | `LEAN` | `Bateria_F2BC_F3WS_C9_condicional` | **Alcance:** Modelo testigo m_semana_cond N (∀ N ≥ 3). Satisface E_exacto, AnuncioCond y K_0 AnuncioCond para d < N − 1. |
| `C10a` | `FALLO DESCUBIERTO` | — | `LEAN` | `F3WS_coste_chihara_C10a` | **Alcance:** Variante F3-WS bajo Ret_global externo. Al imponer externamente Ret_global sobre Obs, KK, T y K_0 Anuncio, se restablece False. |
| `C10b` | `FUERA DE ALCANCE` | — | `TEXTO` | — | **Alcance:** Formalismo M1. Horizonte temporal finito Fin N sin base topológica evidencial ni d_∞. |

### `F3-KB` — Kripke (2011) / Baltag–Smets (2010) — plausibilidad (vara B) (`M1-Plaus`, `INDIRECTA`)
- **Vara evaluada:** B_t (KD45 revisable, actitud que recibe el anuncio).

| Criterio | Veredicto | Condición | Respaldo | Teoremas Lean 4 | Alcance y nota / cita |
|---|---|---|---|---|---|
| `C1` | `PASA` | — | `LEAN` | `F3KB_modelo_dos_niveles` | **Alcance:** Modelo m_F3KB_dos_niveles N (∀ N ≥ 1; INDIRECTA, vara B). Satisface Anuncio_K y creencia inicial B_0(Anuncio_K) en todo día d < N. |
| `C2` | `PASA` | — | `LEAN` | `F3KB_modelo_dos_niveles` | **Alcance:** Modelo m_F3KB_dos_niveles N (∀ N ≥ 1; INDIRECTA, vara B). Ejecutable con sorpresa S_K en todo día d ∈ {0..N−1}, incluido el último. |
| `C3` | `PASA` | — | `LEAN` | `Bateria_F3KB_C3_reduce_doxastico` | **Alcance:** Operador B_0 en m_F3KB_dos_niveles N (∀ N ≥ 1; INDIRECTA, vara B). R_B 0 excluye wnone mientras retiene {0..N−1}. |
| `C4` | `FALLO POR DISEÑO` | — | `LEAN+TEXTO` | `F3KB_modelo_dos_niveles`, `F3KB_B_es_K45_Obs_RM` | **Cita:** Marcoci (2010), pp. 13–15, 18 (reconstruyendo Baltag & Smets 2010 cap. 3 y Kripke 2011 n. 8: actitud revisable/doxástica no factiva; INDIRECTA). **Alcance:** Operador B (KD45 revisable), que es la actitud que recibe el anuncio en F3-KB (INDIRECTA). CORREGIDA en F5b (una sola vara): B satisface lógica clásica, cierre K y D/4/5, pero rechaza factividad T (¬T_B). Ver lectura aparte 'solo K' en §3. |
| `C5` | `PASA` | — | `LEAN` | `F3KB_modelo_dos_niveles` | **Alcance:** Modelo m_F3KB_dos_niveles N (∀ N ≥ 1; INDIRECTA, vara B). B_0(Anuncio_K) y S_K valen en todo día d < N. |
| `C6` | `PASA` | — | `LEAN` | `F3KB_modelo_dos_niveles`, `choque_n1_T`, `F3KB_colapso_RM_doxastico` | **Alcance:** Modelo m_F3KB_dos_niveles 1 (actitud B_0 sobre contenido epistémico Anuncio_K; INDIRECTA). En N=1, B_0(E_1 ∧ ¬K_0 E_1) es consistente (en contraste, K_0 cae por choque_n1_T y B_0 sobre S_B cae por F3KB_colapso_RM_doxastico). |
| `C7` | `PASA` | — | `LEAN` | `Bateria_F3KB_C7_baraja` | **Alcance:** Modelo plausibilidad sobre Fin N (∀ N ≥ 2, sin wnone; INDIRECTA). Con E fijado en Fin N, Anuncio_K y B_0(Anuncio_K) valen para todo d < N − 1. |
| `C8` | `PASA` | — | `LEAN` | `Bateria_F3KB_C8_dos_niveles` | **Alcance:** Modelo sincrónico 2 agentes con Ka,Kb (S5) y Ba,Bb (KD45) (INDIRECTA). Satisface AnuncioChow_K, Bb(AnuncioChow_K) y Ba(Bb(AnuncioChow_K)) en w = 0. |
| `C9` | `PASA` | — | `LEAN` | `Bateria_F3KB_C9_condicional` | **Alcance:** Modelo testigo m_F3KB_derrota N (∀ N ≥ 2; INDIRECTA). Satisface E_exacto, AnuncioCond_K y B_0(AnuncioCond_K) en w = 0 (usa m_F3KB_derrota, distinto del testigo de C1–C5). |
| `C10a` | `PASA` | — | `LEAN` | `Bateria_F3KB_C10a_retencion_y_derrota`, `F3KB_K_es_S5_Obs_Ret` | **Alcance:** Modelo m_F3KB_dos_niveles N (Ret_K y Ret_B; contraste con m_F3KB_derrota; INDIRECTA). En m_F3KB_dos_niveles, Ret_K y Ret_B se cumplen (B_{N−1} cree E_{N−1} sin saberlo). En m_F3KB_derrota falla Ret_B. |
| `C10b` | `FUERA DE ALCANCE` | — | `TEXTO` | — | **Alcance:** Formalismo M1-Plaus. Horizonte temporal finito Fin N y plausibilidad en Nat, sin topología evidencial ni d_∞. |

### `F4-PAL` — Gerbrandy (2007) / Baltag et al. (2022 §4) — PAL (`M3a`, `DIRECTA / INDIRECTA`)
- **Vara evaluada:** K_PAL (S5 con 1 actualización [SURPRISE]).

| Criterio | Veredicto | Condición | Respaldo | Teoremas Lean 4 | Alcance y nota / cita |
|---|---|---|---|---|---|
| `C1` | `PASA` | — | `LEAN` | `F4PAL_consistente_e_informativo_ge2` | **Alcance:** Modelo PAL sobre Fin N (∀ N ≥ 2). Tras 1 actualización [SURPRISE], el submodelo resultante es no vacío ({0..N−2}). |
| `C2` | `PASA` | — | `LEAN` | `F4PAL_consistente_e_informativo_ge2`, `F4PAL_puente_Nucleo` | **Alcance:** Modelo PAL sobre Fin N (∀ N ≥ 2). Sobrevive al menos un día ejecutable con E_exacto tras actualizar. |
| `C3` | `PASA` | — | `LEAN` | `F4PAL_consistente_e_informativo_ge2`, `F4PAL_una_actualizacion` | **Alcance:** Modelo PAL sobre Fin N (∀ N ≥ 2). Elimina exactamente N − 1 y retiene {0..N−2}. |
| `C4` | `PASA` | — | `LEAN` | `Bateria_M1_C4_clasica_y_cierre`, `F4PAL_puente_Nucleo` | **Alcance:** Submodelo m_PAL A (S5, ∀ A no vacío). En cada etapa no vacía satisface lógica clásica, T y cierre deductivo K. |
| `C5` | `FALLO POR DISEÑO` | — | `LEAN+TEXTO` | `F4PAL_fallo_exito_C5`, `F4PAL_n2_mooreano` | **Cita:** Baltag, Bezhanishvili & Fernández-Duque (KR 2022), §4 pp. 38–39 (reconstrucción de Gerbrandy 2007). **Alcance:** Variante F4-PAL (∀ N ≥ 2). Falla Éxito ([SURPRISE]SURPRISE): en N − 2 la fórmula SURPRISE pasa a ser falsa tras actualizar. |
| `C6` | `FALLO DESCUBIERTO` | — | `LEAN` | `F4PAL_fallo_n1_C6` | **Alcance:** Variante F4-PAL (N=1). Para N=1, [SURPRISE] vacía por completo X_inicial 1. |
| `C7` | `PASA` | — | `LEAN` | `F4PAL_consistente_e_informativo_ge2`, `F4PAL_una_actualizacion` | **Alcance:** Modelo PAL sobre Fin N (∀ N ≥ 2, sin wnone). Ya fija E sobre Fin N (L=D) y sobrevive con {0..N−2}. |
| `C8` | `FUERA DE ALCANCE` | — | `TEXTO` | — | **Alcance:** Formalismo M3a. Familia4PAL formaliza un único agente sobre Fin N (K_PAL), sin dos agentes sincrónicos K_a, K_b. |
| `C9` | `PASA` | — | `LEAN` | `Bateria_F4PAL_C9_condicional` | **Alcance:** Actualización condicional paso_PAL_cond sobre Fin (N+1) (∀ N ≥ 2). Elimina N − 1 y preserva {0..N−2} y N. |
| `C10a` | `PASA` | — | `LEAN` | `F4PAL_puente_Nucleo`, `F4PAL_consistente_e_informativo_ge2` | **Alcance:** Submodelo m_PAL (paso_PAL (X_inicial N)) (∀ N ≥ 2). El puente m_PAL ya satisface Ret_global manteniendo {0..N−2}. |
| `C10b` | `FUERA DE ALCANCE` | — | `TEXTO` | — | **Alcance:** Formalismo M3a. Modelos S5 discretos finitos Fin N sin base topológica infinita ni d_∞. |

### `F4-TOP` — Baltag–Bezhanishvili–Fernández-Duque (KR 2022) — topológica (`M3b`, `DIRECTA`)
- **Vara evaluada:** intT (S4) y d_∞ sobre BaseFuerte general.

| Criterio | Veredicto | Condición | Respaldo | Teoremas Lean 4 | Alcance y nota / cita |
|---|---|---|---|---|---|
| `C1` | `PASA` | — | `LEAN` | `F4TOP_indiscreto_2_nucleo_total`, `F4TOP_cofinita_Nat_nucleo_total` | **Alcance:** Espacios evidenciales sin puntos aislados (NO la semana de N días; ver lectura aparte). d_∞ es no vacío en bases fuertes sin puntos aislados (en N días discretos es vacío). |
| `C2` | `PASA` | — | `LEAN` | `F4TOP_indiscreto_2_nucleo_total`, `F4TOP_sin_aislados_nucleo_total` | **Alcance:** Espacios evidenciales sin puntos aislados (NO la semana de N días). Los puntos de d_∞(X) = X sobreviven ejecutables a la actualización iterada. |
| `C3` | `PASA` | — | `LEAN` | `Bateria_F4TOP_C3_C5_nucleo_propio` | **Alcance:** Base mixta finita baseMixto3' sobre Fin 3 (NO baseDias N). d_∞(univ) = {0, 1}: retiene dos puntos y descarta el aislado 2. |
| `C4` | `PASA` | — | `LEAN` | `Bateria_F4TOP_C4_interior_S4` | **Alcance:** Operador interior topológico intT sobre toda BaseFuerte X. Valida lógica clásica, factividad T y cierre deductivo K (S4). |
| `C5` | `PASA` | — | `LEAN` | `Bateria_F4TOP_C3_C5_nucleo_propio`, `F4TOP_dInf_punto_fijo_maximo` | **Alcance:** Toda BaseFuerte X (idempotencia) y testigo no vacío baseMixto3'. d_∞(d_∞(A)) = d_∞(A): la sorpresa persiste tras actualizar (en N días es vacío). |
| `C6` | `FALLO DESCUBIERTO` | — | `LEAN` | `Bateria_F4TOP_C6_C7_finito_T0_vacio`, `F4TOP_N_dias_nucleo_vacio` | **Alcance:** N=1 y todo espacio finito T_0. En Fin 1 (y todo finito T_0), d_∞(univ) = ∅. |
| `C7` | `FALLO DESCUBIERTO` | — | `LEAN` | `Bateria_F4TOP_C6_C7_finito_T0_vacio`, `F4TOP_N_dias_nucleo_vacio` | **Alcance:** Todo espacio finito T_0 sobre Fin N. Cartas distinguibles (T_0 finito) vacían necesariamente d_∞ = ∅. |
| `C8` | `FUERA DE ALCANCE` | — | `TEXTO` | — | **Alcance:** Formalismo M3b. Familia4TOP usa una única base topológica monoagente (X, T), sin K_a, K_b. |
| `C9` | `PASA` | — | `LEAN` | `Bateria_F4TOP_C9_condicional` | **Alcance:** Subconjunto E = {0, 1} ⊊ Fin 3 en baseMixto3' (en baseDias N falla por Bateria_F4TOP_soloNdias_C9_vacio). El núcleo perfecto condicional coincide exactamente con E en baseMixto3'. |
| `C10a` | `FUERA DE ALCANCE` | — | `TEXTO` | — | **Alcance:** Formalismo M3b. Topología estática (X, T) sin operadores temporalmente indexados K_r, K_t. |
| `C10b` | `PASA` | — | `LEAN` | `F4TOP_infinite_surprise_rango3`, `F4TOP_A_KR_literal_rango2`, `F4TOP_cofinita_Nat_nucleo_total`, `F4TOP_racionales_nucleo_total`, `F4TOP_sin_aislados_nucleo_total` | **Alcance:** Espacios infinitos: PtInf (Infinite Surprise) y cofinita/ℚ. d_∞(A) = ∅ rango 3 en variante (posible errata KR 2022 p. 39: fórmula literal rango 2) y d_∞ = X ≠ ∅ sin puntos aislados. |

### `F5-KK` — McLelland–Chihara (1975) / Williamson (1992, 2000) — sin KK (`M1`, `INDIRECTA`)
- **Vara evaluada:** K_t (T, B, Obs, Ret sin KK).

| Criterio | Veredicto | Condición | Respaldo | Teoremas Lean 4 | Alcance y nota / cita |
|---|---|---|---|---|---|
| `C1` | `PASA` | — | `LEAN` | `F5KK_modelo_N_ge_3` | **Alcance:** Modelo m_margen N (∀ N ≥ 3; INDIRECTA). Satisface E, S y K_0 Anuncio en w = 0 con T, Obs y Ret globales (sin KK). |
| `C2` | `PASA` | — | `LEAN` | `F5KK_modelo_N_ge_3` | **Alcance:** Modelo m_margen N (∀ N ≥ 3; INDIRECTA). Examen sorpresa ejecutable tras K_0 Anuncio. |
| `C3` | `PASA` | — | `LEAN` | `Bateria_F5KK_C3_reduce` | **Alcance:** Modelo m_margen N (∀ N ≥ 3; INDIRECTA). En w = 0, R 0 retiene 0 y excluye N − 1. |
| `C4` | `PASA` | — | `LEAN` | `Bateria_M1_C4_clasica_y_cierre`, `F5KK_propiedades_marco` | **Alcance:** Modelo m_margen N (∀ N ≥ 1; INDIRECTA). Conserva lógica clásica, T y cierre K (más B, Obs y Ret), rechazando KK para N ≥ 3. |
| `C5` | `PASA` | — | `LEAN` | `F5KK_modelo_N_ge_3`, `F5KK_iteracion_exacta` | **Alcance:** Modelo m_margen N (∀ N ≥ 3; INDIRECTA). Sostiene K_0^k(Anuncio) exactamente mientras w + k < N − 1. |
| `C6` | `FALLO DESCUBIERTO` | — | `LEAN` | `F5KK_coste_N1_general` | **Alcance:** Todo modelo reflexivo con N=1 (no solo m_margen). En N=1, choque_n1_T no emplea KK. |
| `C7` | `PASA` | — | `LEAN` | `F5KK_modelo_N_ge_3` | **Alcance:** Modelo m_margen N (∀ N ≥ 3 sobre Fin N sin wnone; INDIRECTA). Ya fija E sobre Fin N (L=D); el fallo en N=2 es propio de m_margen 2. |
| `C8` | `FALLO DESCUBIERTO` | — | `LEAN` | `F2BC_chow_KT` | **Alcance:** Caso sincrónico multiagente en KT (sin KK). La prueba de Chow en KT no requiere KK. |
| `C9` | `PASA` | — | `LEAN` | `Bateria_F5KK_C9_condicional` | **Alcance:** Modelo m_margen N (∀ N ≥ 3; INDIRECTA). E_exacto, AnuncioCond y K_0 AnuncioCond valen en w = 0. |
| `C10a` | `PASA` | — | `LEAN` | `F5KK_propiedades_marco`, `F5KK_modelo_N_ge_3` | **Alcance:** Modelo m_margen N (∀ N ≥ 3; INDIRECTA). m_margen N cumple Ret_global junto con T, Obs y K_0 Anuncio. |
| `C10b` | `FUERA DE ALCANCE` | — | `TEXTO` | — | **Alcance:** Formalismo M1. Horizonte temporal finito Fin N sin base topológica evidencial ni d_∞. |

### `F6-KR` — Kritchman–Raz (2010) — incompletitud / Con(T,S) (`M2`, `DIRECTA`)
- **Vara evaluada:** Pr_{T,S} en GL + diag_KR.

| Criterio | Veredicto | Condición | Respaldo | Teoremas Lean 4 | Alcance y nota / cita |
|---|---|---|---|---|---|
| `C1` | `PASA` | — | `LEAN` | `F6KR_bloqueo_penultimo` | **Alcance:** diag_KR N S en modelo GL Rel_GL2 (∀ N ≥ 2). Satisfacible en V_KR_bloqueo junto con S y Con(T, S). |
| `C2` | `PASA` | — | `LEAN` | `F6KR_bloqueo_penultimo` | **Alcance:** Modelo V_KR_bloqueo (∀ N ≥ 2, d < N − 1). Compatible con E_d para todo d < N − 1 y Con(T, S). |
| `C3` | `PASA` | PASA CONDICIONADO | `LEAN` | `F6KR_ultimo_dia_con_noPr_neq`, `F6KR_ultimo_dia_con_obs_y_Con`, `F6KR_bloqueo_penultimo`, `F6KR_contramodelo_sin_hipotesis_extra` | **Alcance:** Derivación sintáctica CON hipótesis adicional de F4b (sin ella existe contramodelo 0→1). PASA CONDICIONADO (en columna aparte, sin crear quinto veredicto): requiere ¬Pr_{T,S}(m≠N) o (m=N → Pr_{T,S}(m≥N)) + Con(T,S). Pieza propuesta por Claude; requiere revisión humana. |
| `C4` | `FALLO POR DISEÑO` | — | `LEAN+TEXTO` | `Bateria_GL_con_T_inconsistente` | **Cita:** Kritchman & Raz (2010), arXiv:1011.4974, pp. 4 (condiciones HBL) y 7 (Con(T,S) no demostrable en T+S). **Alcance:** Operador interno Pr en GL (no la metateoría aritmética clásica). GL + T ⊢ ⊥ (factividad interna refutada; evaluar sobre la metateoría clásica cambiaría a PASA). |
| `C5` | `PASA` | — | `LEAN` | `F6KR_bloqueo_penultimo` | **Alcance:** Modelo V_KR_bloqueo (∀ N ≥ 2, d < N − 1). Persiste ¬Pr_{T,S}(m≥d → m=d) junto con S, Con(T,S) y E_d. |
| `C6` | `FALLO DESCUBIERTO` | — | `LEAN` | `Bateria_F6KR_C6_fallo_n1` | **Alcance:** diag_KR 1 S (N=1). Para N=1, Prov {diag_KR 1 S} rSoloR1 [] S.neg. |
| `C7` | `PASA` | — | `LEAN` | `F6KR_bloqueo_penultimo` | **Alcance:** Modelo V_KR_bloqueo (∀ N ≥ 2, días en 0..N−1 sin wnone). El dominio ya fija el examen en {0..N−1} (L=D). |
| `C8` | `FUERA DE ALCANCE` | — | `TEXTO` | — | **Alcance:** Formalismo M2. M2 carece de dos agentes sincrónicos independientes K_a ≠ K_b. |
| `C9` | `PASA` | — | `LEAN` | `Bateria_F6KR_C9_condicional` | **Alcance:** diag_KR_cond N S en V_KR_bloqueo (∀ N ≥ 2, d < N − 1). Satisfacible en ambos mundos de Rel_GL2 junto con S, Con(T,S) y E_d en el mundo 0. |
| `C10a` | `FUERA DE ALCANCE` | — | `TEXTO` | — | **Alcance:** Formalismo M2. Pr_{T,S} no posee índices temporales K_r, K_t para Ret_global. |
| `C10b` | `FUERA DE ALCANCE` | — | `TEXTO` | — | **Alcance:** Formalismo M2. Sintaxis modal finitaria sin topología evidencial infinita ni d_∞. |

### `F6-DZ` — Dietzfelbinger (2026) — S5 existencial (◇σ) (`M4a`, `DIRECTA`)
- **Vara evaluada:** ◇σ / □◇σ en S5.

| Criterio | Veredicto | Condición | Respaldo | Teoremas Lean 4 | Alcance y nota / cita |
|---|---|---|---|---|---|
| `C1` | `PASA` | — | `LEAN` | `F6DZ_S5_existencial_H5`, `F6DZ_teorema_4_1` | **Alcance:** Lectura existencial ◇σ en m_S5_R N (∀ N ≥ 1) y Teorema 4.1. El anuncio entendido como ◇σ (o □◇σ) es consistente. |
| `C2` | `PASA` | — | `LEAN` | `F6DZ_S5_existencial_H5`, `F6DZ_teorema_4_1` | **Alcance:** Modelo m_S5_R N (∀ N ≥ 1) y Teorema 4.1. Todos los días de examen siguen ejecutables tras el anuncio existencial. |
| `C3` | `FALLO DESCUBIERTO` | — | `LEAN` | `F6DZ_S5_C3_no_reduce`, `F6DZ_teorema_4_1` | **Alcance:** Lectura existencial ◇σ en m_S5_R N (∀ N ≥ 1) y Teorema 4.1. ◇σ no elimina ninguna posibilidad previa (K_{𝒜_R} = R). |
| `C4` | `PASA` | — | `LEAN` | `Bateria_F6DZ_C4_S5` | **Alcance:** ModeloS5DZ W N (operador Box en S5). Conserva lógica clásica, factividad T y cierre deductivo K. |
| `C5` | `PASA` | — | `LEAN` | `F6DZ_S5_existencial_H5`, `F6DZ_S5_Dia_iff_BoxDia` | **Alcance:** Modelo m_S5_R N (∀ N ≥ 1). ◇σ ↔ □◇σ vale tras actualizar en S5. |
| `C6` | `PASA` | — | `LEAN` | `F6DZ_S5_existencial_H5` | **Alcance:** Modelo m_S5_R 1 (lectura ◇σ, N=1). En N=1, ◇σ es consistente (□σ es inconsistente). |
| `C7` | `PASA` | — | `LEAN` | `Bateria_F6DZ_C7_baraja` | **Alcance:** Modelo m_S5_D N sobre Fin N (∀ N ≥ 2, L=D). ◇σ y □◇σ siguen siendo consistentes para N ≥ 2. |
| `C8` | `FUERA DE ALCANCE` | — | `TEXTO` | — | **Alcance:** Formalismo M4a. Familia6DZ es monoagente, sin dos agentes K_a, K_b. |
| `C9` | `PASA` | — | `LEAN` | `Bateria_F6DZ_C9_condicional` | **Alcance:** Modelo m_S5_R N con sigma_cond (∀ N ≥ 2). ◇sigma_cond y □◇sigma_cond valen en todo mundo. |
| `C10a` | `FUERA DE ALCANCE` | — | `TEXTO` | — | **Alcance:** Formalismo M4a. Formalismo estático/sincrónico sin índices temporales K_r, K_t. |
| `C10b` | `FUERA DE ALCANCE` | — | `TEXTO` | — | **Alcance:** Formalismo M4a. Universo finito Run N = Fin (N + 1) sin topología evidencial ni d_∞. |

### `F7-RAM` — Ramezanian (2013) — IS6/CEPAL constructiva (`M4b`, `DIRECTA / INDIRECTA`)
- **Vara evaluada:** K constructivo en Beth–Kripke (IS6/CEPAL).

| Criterio | Veredicto | Condición | Respaldo | Teoremas Lean 4 | Alcance y nota / cita |
|---|---|---|---|---|---|
| `C1` | `PASA` | — | `LEAN` | `F7RAM_modelo_3dias_satisfacible` | **Alcance:** Modelo Beth–Kripke M_SEP3 (constructivo sin Classical.choice). anuncio_RAM es satisfacible en la raíz de M_SEP3. |
| `C2` | `PASA` | — | `LEAN` | `F7RAM_modelo_3dias_satisfacible` | **Alcance:** Modelo Beth–Kripke M_SEP3 (constructivo sin Classical.choice). Ejecutable en las tres ramas (días 1, 2 y 3). |
| `C3` | `PASA` | — | `LEAN` | `Bateria_F7RAM_C3_elimina_mundo_sin_examen` | **Alcance:** Modelo M_antes_RAM (constructivo, sin Classical.choice). Conserva beth3 y elimina el mundo clásico vacío sin examen. |
| `C4` | `FALLO POR DISEÑO` | — | `LEAN+TEXTO` | `F7RAM_no_bivalencia_p3_y_LEM_finito`, `F7RAM_beth_finito_tautologias_clasicas`, `F7RAM_beth_infinito_refuta_LEM_objeto`, `F7RAM_T_y_Cierre_S5` | **Cita:** Ramezanian (2013), arXiv:1302.0975v1, §1.1 (axioma A1, IS6) y §3 (CEPAL sobre Beth–Kripke). **Alcance:** 3 niveles: (1) M_SEP3 (p_3∨¬p_3, T y Cierre valen; falla bivalencia); (2) todo poset/árbol finito (valen todas las tautologías clásicas proposicionales); (3) clase general IS6/CEPAL (M_inf refuta p_3∨¬p_3 objeto). El rechazo de lógica clásica en la clase general es por diseño (IS6/CEPAL). |
| `C5` | `PASA` | — | `LEAN` | `Bateria_F7RAM_C5_post_anuncio` | **Alcance:** Modelo M_SEP3 (constructivo, sin Classical.choice). Satisface [anuncio_RAM]anuncio_RAM y ⟨anuncio_RAM⟩anuncio_RAM. |
| `C6` | `FALLO DESCUBIERTO` | — | `LEAN` | `Bateria_F7RAM_C6_fallo_n1` | **Alcance:** Todo modelo Beth–Kripke reflexivo y M_SEP1 (constructivo, sin Classical.choice). K(p_1 ∧ ¬K p_1) es insatisfacible en todo modelo reflexivo, y p_1 ∧ ¬K p_1 falla en M_SEP1. |
| `C7` | `FALLO DESCUBIERTO` | — | `LEAN` | `F7RAM_clasico_ejecutabilidad_imposible`, `F7RAM_clasico_retroceso_K_colapso` | **Alcance:** Modelos clásicos predeterminados (esClasico M). Al fijar el futuro de antemano (L=D), se recupera lógica clásica y la ejecutabilidad colapsa. |
| `C8` | `FUERA DE ALCANCE` | — | `TEXTO` | — | **Alcance:** Formalismo M4b. BethKripkeModel es monoagente, sin dos agentes K_a, K_b. |
| `C9` | `PASA` | — | `LEAN` | `Bateria_F7RAM_C9_condicional` | **Alcance:** Modelo M_SEP3_cond (4 hojas; constructivo sin Classical.choice). anuncio_RAM_cond ∧ ⟨p_1⟩⊤ es satisfacible en la raíz. |
| `C10a` | `FUERA DE ALCANCE` | — | `TEXTO` | — | **Alcance:** Formalismo M4b. CEPAL formalizado posee un único operador K sin índices temporales K_r, K_t. |
| `C10b` | `FUERA DE ALCANCE` | — | `TEXTO` | — | **Alcance:** Formalismo M4b. Aunque M_inf es un árbol infinito, carece de topología evidencial y derivada de Cantor d_∞. |


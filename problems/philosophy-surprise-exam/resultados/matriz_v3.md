# Matriz certificada v3 — Fase F6: Abogado del diablo (`22 × 11`)

> **Regla anti-sesgo:** las definiciones de las 7 filas `+` y los 5 candidatos sin fila `+` se congelaron **antes** de asignar veredictos en [`resultados/definiciones_f6.md`](definiciones_f6.md) (commit `784a06c5`). Ninguna fila de `matriz_v2` fue reemplazada ni alterada; `matriz_v1.{json,md}` y `matriz_v2.{json,md}` permanecen intactas.
> **Independencia:** **`F3-KB+`** y **`F2-Q+`** fueron propuestas por la sesión coordinadora (**Claude**) y aprobadas por Luis; su auditoría por Claude no es independiente.

- **Teoremas leídos y verificados:** `165` en `lean/teoremas.txt` (0 `sorry`, 0 `native_decide`, solo axiomas estándar).
- **Totales `v3` (`22 × 11 = 242` casillas):** `136 P / 21 FD / 34 F! / 51 FA` (`LEAN`: `170`, `LEAN+TEXTO`: `21`, `TEXTO`: `51`, `ARGUMENTO`: `0`).
- **4 veredictos congelados exclusivamente:** `P` = `PASA`, `FD` = `FALLO POR DISEÑO`, `F!` = `FALLO DESCUBIERTO`, `FA` = `FUERA DE ALCANCE`. `(F6-KR, C3)` y `(F6-KR+, C3)` conservan `PASA` con columna aparte **`PASA CONDICIONADO`**.

## 1. Tabla completa `v3` (`22 × 11`)

| Variante | C1 | C2 | C3 | C4 | C5 | C6 | C7 | C8 | C9 | C10a | C10b | P/FD/F!/FA | Cond. / Notas |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| F1-KM-D3 | FD | FD | FD | P | FD | FA | F! | FA | F! | FA | FA | `1/4/2/4` |  |
| F1-KM-D5 | FD | FD | FD | FD | FD | FD | FA | FA | FA | FA | FA | `0/6/0/5` |  |
| F1-FB | FD | FD | FD | P | FD | FD | F! | FA | F! | FA | FA | `1/5/2/3` |  |
| F1-HM | P | P | P | P | F! | F! | P | FA | P | FA | FA | `6/0/2/3` |  |
| F2-Q | P | P | F! | P | FD | P | P | P | P | P | FA | `8/1/1/1` |  |
| F2-B | P | P | P | P | P | F! | P | F! | P | F! | FA | `7/0/3/1` |  |
| F2-C | P | P | P | P | P | F! | F! | P | F! | FA | FA | `6/0/3/2` |  |
| F3-WS | P | P | P | P | P | F! | P | F! | P | F! | FA | `7/0/3/1` |  |
| F3-KB | P | P | P | FD | P | P | P | P | P | P | FA | `9/1/0/1` | `INDIRECTA` |
| F4-PAL | P | P | P | P | FD | F! | P | FA | P | P | FA | `7/1/1/2` |  |
| F4-TOP | P | P | P | P | P | F! | F! | FA | P | FA | P | `7/0/2/2` |  |
| F5-KK | P | P | P | P | P | F! | P | F! | P | P | FA | `8/0/2/1` | `INDIRECTA` |
| F6-KR | P | P | P* | FD | P | F! | P | FA | P | FA | FA | `6/1/1/3` |  |
| F6-DZ | P | P | F! | P | P | P | P | FA | P | FA | FA | `7/0/1/3` |  |
| F7-RAM | P | P | P | FD | P | F! | F! | FA | P | FA | FA | `5/1/2/3` |  |
| **F3-KB+** | P | P | P | P | P | P | P | P | P | P | FA | `10/0/0/1` | `+` `[Claude]` `INDIRECTA` |
| **F2-Q+** | P | P | P | P | FD | F! | P | P | P | P | FA | `8/1/1/1` | `+` `[Claude]` |
| **F6-DZ+** | P | P | P | P | P | F! | P | FA | P | FA | FA | `7/0/1/3` | `+` |
| **F7-RAM+** | P | P | P | P | P | F! | F! | FA | P | FA | FA | `6/0/2/3` | `+` |
| **F6-KR+** | P | P | P* | P | P | F! | P | FA | P | FA | FA | `7/0/1/3` | `+` `CAMBIA VARA` |
| **F2-C+** | P | P | P | P | F! | F! | P | P | P | FA | FA | `7/0/2/2` | `+` |
| **F1-HM+** | P | P | F! | P | F! | P | P | FA | P | FA | FA | `6/0/2/3` | `+` |

*Nota:* `P*` indica `PASA` con condición aparte **`PASA CONDICIONADO`** (hipótesis adicional de F4b en `F6-KR` y `F6-KR+`).

## 2. Procedencia, cambios respecto a `v2` y coherencia de testigos de las 7 filas `+`

| Fila `+` | Base `v2` | Procedencia | Cambios de casilla (`v2 → v3`) | Coste / observación |
|---|---|---|---|---|
| `F3-KB+` | `F3-KB` | INDIRECTA — reconstrucción propia vía Marcoci (2010, pp. 13–15, 18) sobre Baltag & Smets (2010, cap. 3) y Kripke (2011, n. 8) | C4: FD→P | m_F3KB_dos_niveles N (∀ N ≥ 1) en C1–C5, C10a; reutiliza C6–C9 de v2; **cumple §11.5 (a) (`0 FD, 0 F!`)** con etiqueta `INDIRECTA`. Coste exploratorio fuera de batería: `B_{N−1} E_{N−1}` y colapso con sorpresa `B`. |
| `F2-Q+` | `F2-Q` | reconstrucción propia sobre Quine (1953, p. 66, [INDIRECTA]) y Williams (2007, §§II, VIII, X, [DIRECTA]) | C3: F!→P, C6: P→F! | m_F2Q_plus N (∀ N ≥ 2) en C1–C5, C9, C10a; m_F2Qplus_C8 en C8; C7 baraja Fin N |
| `F6-DZ+` | `F6-DZ` | reconstrucción propia sobre Dietzfelbinger (2026, §§4.3, 6, [DIRECTA], cf. A_d en Thm. 4.1(d)) | C3: F!→P, C6: P→F! | m_S5_DZ_plus N (∀ N ≥ 2) en C1–C5, C9; m_S5_D N en C7 |
| `F7-RAM+` | `F7-RAM` | reconstrucción propia sobre Ramezanian (2013, §3, [DIRECTA]) | C4: FD→P | Subclase finita reflexiva (M_SEP3, M_antes_RAM, M_SEP1, M_SEP3_cond) |
| `F6-KR+` | `F6-KR` | reconstrucción propia sobre Kritchman & Raz (2010, pp. 4, 7–8, [DIRECTA]) | C4: FD→P | Mismos testigos de F6-KR en C1–C3, C5–C9; evalHM metateórica en C4; **CAMBIA VARA** en `C4` (clásica y `T` metateóricas; `GL + T ⊢ ⊥` sigue intacto). |
| `F2-C+` | `F2-C` | reconstrucción propia sobre Chow (1998, §3, pp. 8–9, [DIRECTA]); sin cita de renuncia a K_a (‡) | C5: P→F!, C7: F!→P, C9: F!→P | Testigo único m_chow_baraja_Kb (Fin 2, S5, L=D) en C1–C5, C7–C9 |
| `F1-HM+` | `F1-HM` | DIRECTA: Halpern & Moses (1986, pp. 292–293), fórmula I3' := Con(I1' ∧ I2') → I2' | C3: P→F!, C6: F!→P | Familia evalHM sobre {0..N−1} (∀ N ≥ 1) en C1–C7, C9 |

## 3. Los 5 candidatos sin fila `+` (imposibilidades probadas en Lean vs. `no encontré`)

| Candidato | Estado | Teoremas Lean | Detalle |
|---|---|---|---|
| `F4-PAL+` | IMPOSIBLE (probado en Lean) | `Abogado_F4PALplus_imposible_Ndias` | Ningún subconjunto no vacío A : Fin N → Prop puede satisfacer ∀ w, A w → SURPRISE_PAL A w (anuncio persistente). Fuera de este esquema en N días: no encontré otra mejora dentro de PAL monoagente S5. |
| `F5-KK+` | Bloqueos C6 y C8 probados en Lean; resto: no encontré | `F5KK_coste_N1_general`, `F2BC_chow_KT` | Dentro de T + Cierre + K_0(Anuncio) + Obs + Ret, C6 (N=1) y C8 (KT 2 agentes) siguen imposibles; fuera de esa vara: no encontré refuerzo. |
| `F2-B+` | Bloqueos C6, C8 y C10a probados en Lean; resto: no encontré | `F2BC_binkley_A5c_falla_n1`, `F2BC_chow_KT`, `F3WS_coste_chihara_C10a` | Con T + D + KK + Obs + K_0(Anuncio), C6, C8 y C10a siguen bloqueadas; fuera de esa vara: no encontré refuerzo. |
| `F3-WS+` | Bloqueos C6, C8 y C10a probados en Lean; resto: no encontré | `F3WS_coste_n1_C6`, `F2BC_chow_KT`, `F3WS_coste_chihara_C10a` | Con T + D + KK + Obs + K_0(Anuncio), C6, C8 y C10a siguen bloqueadas; fuera de esa vara: no encontré refuerzo. |
| `F4-TOP+` | Bloqueos C6, C7 y N días probados en Lean; resto: no encontré | `Bateria_F4TOP_C6_C7_finito_T0_vacio`, `F4TOP_N_dias_nucleo_vacio`, `Bateria_F4TOP_C3_C5_nucleo_propio` | En Fin 1 (C6), en todo espacio finito T_0 (C7) y en la topología discreta de N días, d_∞ es vacío; baseMixto3' unifica testigos de C1–C5 y C9 sin cambiar ningún veredicto. Fuera de BaseFuerte: no encontré. |

## 4. Comparación estricta de escenarios (`P` frente a `FD`/`F!`; `FA` no es fallo)

| Escenario | Var. | Consist. | `0 FD, 0 F!` (`§11.5a`) | Pares incomp. | Sobreviven LOO criterios |
|---|---|---|---|---|---|
| v3 completo (22 filas) | 22 | 19 | `F3-KB+` | **92** | **13** (`F2-C vs F1-HM+`, `F2-Q vs F2-B`, `F2-Q vs F2-C`, `F2-Q vs F3-WS`, `F2-Q vs F4-TOP`, `F2-Q vs F5-KK`, `F2-Q vs F6-KR`, `F2-Q vs F7-RAM`, `F2-Q vs F7-RAM+`, `F4-TOP vs F1-HM+`, `F6-KR vs F1-HM+`, `F7-RAM vs F1-HM+`, `F7-RAM+ vs F1-HM+`) |
| v3 sin INDIRECTA (19 filas) | 19 | 16 | ninguna | **71** | **12** (`F2-C vs F1-HM+`, `F2-Q vs F2-B`, `F2-Q vs F2-C`, `F2-Q vs F3-WS`, `F2-Q vs F4-TOP`, `F2-Q vs F6-KR`, `F2-Q vs F7-RAM`, `F2-Q vs F7-RAM+`, `F4-TOP vs F1-HM+`, `F6-KR vs F1-HM+`, `F7-RAM vs F1-HM+`, `F7-RAM+ vs F1-HM+`) |
| v3 sin PASA CONDICIONADO (22 filas) | 22 | 19 | `F3-KB+` | **90** | **11** (`F2-C vs F1-HM+`, `F2-Q vs F2-B`, `F2-Q vs F2-C`, `F2-Q vs F3-WS`, `F2-Q vs F4-TOP`, `F2-Q vs F5-KK`, `F2-Q vs F7-RAM`, `F2-Q vs F7-RAM+`, `F4-TOP vs F1-HM+`, `F7-RAM vs F1-HM+`, `F7-RAM+ vs F1-HM+`) |
| v3 sin INDIRECTA y sin PASA CONDICIONADO (19 filas) | 19 | 16 | ninguna | **69** | **10** (`F2-C vs F1-HM+`, `F2-Q vs F2-B`, `F2-Q vs F2-C`, `F2-Q vs F3-WS`, `F2-Q vs F4-TOP`, `F2-Q vs F7-RAM`, `F2-Q vs F7-RAM+`, `F4-TOP vs F1-HM+`, `F7-RAM vs F1-HM+`, `F7-RAM+ vs F1-HM+`) |
| SOLO las 7 filas '+' | 7 | 7 | `F3-KB+` | **7** | **1** (`F7-RAM+ vs F1-HM+`) |
| SOLO filas '+' sin INDIRECTA (6 filas) | 6 | 6 | ninguna | **7** | **1** (`F7-RAM+ vs F1-HM+`) |
| CARTERA SOLO '+' (15 filas) | 15 | 12 | `F3-KB+` | **24** | **2** (`F1-HM+ vs F4-TOP`, `F1-HM+ vs F7-RAM+`) |
| CARTERA SOLO '+' sin INDIRECTA (13 filas) | 13 | 10 | ninguna | **21** | **2** (`F1-HM+ vs F4-TOP`, `F1-HM+ vs F7-RAM+`) |
| CARTERA SOLO '+' sin PASA CONDICIONADO (15 filas) | 15 | 12 | `F3-KB+` | **24** | **2** (`F1-HM+ vs F4-TOP`, `F1-HM+ vs F7-RAM+`) |
| CARTERA SOLO '+' sin F6-KR+ (14 filas) | 14 | 11 | `F3-KB+` | **23** | **2** (`F1-HM+ vs F4-TOP`, `F1-HM+ vs F7-RAM+`) |
| CARTERA SOLO '+' sin INDIRECTA ni F6-KR+ (12 filas) | 12 | 9 | ninguna | **20** | **2** (`F1-HM+ vs F4-TOP`, `F1-HM+ vs F7-RAM+`) |
| CARTERA SOLO '+' con F4-TOP (solo N días) | 15 | 11 | `F3-KB+` | **20** | **1** (`F1-HM+ vs F7-RAM+`) |
| CARTERA SOLO '+' con F4-TOP (solo N días) sin INDIRECTA | 13 | 9 | ninguna | **17** | **1** (`F1-HM+ vs F7-RAM+`) |

### 4.1 *Leave-one-criterion-out* en `CARTERA SOLO '+'` (con y sin `INDIRECTA`)

| Criterio eliminado | Con `INDIRECTA`: `sin_fallos` | Pares | Sin `INDIRECTA`: `sin_fallos` | Pares |
|---|---|---|---|---|
| `sin C1` | `F3-KB+` | 24 | ninguna | 21 |
| `sin C2` | `F3-KB+` | 24 | ninguna | 21 |
| `sin C3` | `F3-KB+` | 21 | ninguna | 18 |
| `sin C4` | `F3-KB+` | 24 | ninguna | 21 |
| `sin C5` | `F3-KB+` | 10 | ninguna | 9 |
| `sin C6` | `F3-KB+`, `F6-KR+`, `F6-DZ+` | 16 | `F6-KR+`, `F6-DZ+` | 14 |
| `sin C7` | `F3-KB+` | 18 | ninguna | 15 |
| `sin C8` | `F3-KB+` | 20 | ninguna | 19 |
| `sin C9` | `F3-KB+` | 24 | ninguna | 21 |
| `sin C10a` | `F3-KB+` | 22 | ninguna | 19 |
| `sin C10b` | `F3-KB+` | 24 | ninguna | 21 |

### 4.2 *Leave-one-variant-out* en `CARTERA SOLO '+'` (con `INDIRECTA`)

| Variante eliminada | Pares base | Mínimo bajo LOO criterios | Sobreviven a todo LOO |
|---|---|---|---|
| `sin F1-KM-D3` | 24 | 10 | 2 |
| `sin F1-KM-D5` | 24 | 10 | 2 |
| `sin F1-FB` | 24 | 10 | 2 |
| `sin F1-HM+` | 14 | 0 | 0 |
| `sin F2-Q+` | 18 | 9 | 2 |
| `sin F2-B` | 20 | 9 | 2 |
| `sin F2-C+` | 18 | 9 | 2 |
| `sin F3-WS` | 20 | 9 | 2 |
| `sin F3-KB+` | 24 | 10 | 2 |
| `sin F4-PAL` | 19 | 9 | 2 |
| `sin F4-TOP` | 20 | 9 | 1 |
| `sin F5-KK` | 21 | 9 | 2 |
| `sin F6-KR+` | 23 | 9 | 2 |
| `sin F6-DZ+` | 23 | 9 | 2 |
| `sin F7-RAM+` | 20 | 9 | 1 |

## 5. Pregunta clave: ¿sobrevive la conclusión si se usan SOLO las versiones `+`?

- **Si se admite `INDIRECTA` (`F3-KB+`):** **NO sobrevive** la cláusula de ausencia de ganador (`§11.5a`), porque **`F3-KB+`** obtiene `10 P / 0 FD / 0 F! / 1 FA` tanto en `v3` completo (`22` filas), como en `SOLO las 7 filas '+'`, como en `CARTERA SOLO '+'` (`15` filas), y resiste cualquier eliminación individual de criterio.
- **Si se excluye `INDIRECTA`:** en las 11 pruebas completas nadie queda con `0 FD, 0 F!` (`7` pares / `1` LOO en las 6 filas `+` sin `INDIRECTA`; `21` pares / `2` LOO en `CARTERA SOLO '+'` sin `INDIRECTA`, cayendo desde `7` en `v2`!). **Sin embargo**, si se retira **`C6` (`N = 1`)** en `CARTERA SOLO '+'` sin `INDIRECTA`, **tanto `F6-DZ+` como `F6-KR+` quedan con `0 FD, 0 F!`** (mientras en `v2` solo `F6-DZ` quedaba sin fallos al quitar `C3`).
- **Pares fijos que sobreviven a todo LOO:** pasan de **`7`** en `v2` (`6` sin `INDIRECTA`) a **`1`** en `SOLO las 7 filas '+'` (`F7-RAM+ vs F1-HM+`) y **`2`** en `CARTERA SOLO '+'` (`F4-TOP vs F1-HM+`, `F7-RAM+ vs F1-HM+`), aunque el conteo total de pares base sigue siendo alto (`24` / `21`).
- **Sin clasificación `(a)/(b)/(c)` todavía:** reservada exclusivamente para F8.


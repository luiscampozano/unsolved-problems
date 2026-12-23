# Matriz principal certificada (`16 × 11`, Fase F6b + correcciones F9b)

- **Rama:** `antigravity/examen-sorpresa`.
- **Regla anti-sesgo (por qué esta es la matriz principal):** `resultados/traduccion_operativa.md` (congelada **antes** de asignar veredictos, línea 71) evalúa `C4` de `M1-Plaus` sobre `K` (`S5`). El cambio a `B` (`KD45`) en `v2` se decidió *después* de ver `v1` y fue propuesto por la sesión coordinadora (Claude). Por tanto:
  - **`matriz_principal.{json,md}`** es **`v1` corregida solo en errores objetivos**: `(F1-KM-D5, C4) = FD`, separación de filas fusionadas (`F1-KM → D3/D5`, `F2-BC → F2-B/F2-C`), corrección de atribución de F6b y desviación fechada de F9b (`2026-12-22`: `H2`, `H3`, `H4` más notas `H5`, `H6` y tabla `H8`).
  - **`matriz_v2.{json,md}`** (vara `B` post-hoc en `C4`) y **`matriz_v3.{json,md}`** (abogado del diablo `+` y `CARTERA SOLO '+'`) se conservan intactas como **análisis de sensibilidad secundarios**.
- **Teoremas verificados en Lean 4:** `177/177` (`lean/teoremas.txt`).
- **Leyenda:** `P` = `PASA`, `FD` = `FALLO POR DISEÑO`, `F!` = `FALLO DESCUBIERTO`, `FA` = `FUERA DE ALCANCE`, `P*` = `PASA` con columna aparte `Condición: PASA CONDICIONADO` (`(F6-KR, C3)`).
- **Totales globales (`16 × 11 = 176` casillas):** **`88 P / 25 FD / 26 F! / 37 FA`** (`LEAN`: `114`, `LEAN+TEXTO`: `25`, `TEXTO`: `37`, `ARGUMENTO`: `0`).

## 1. Correcciones de atribución (F6b) y desviación fechada F9b (sin editar `textos/citas.md`)

| Variante | Cambio en F6b | Procedencia verificada |
|---|---|---|
| **`F3-WS`** | Incorpora a **Kripke (2011)** (antes mal ubicado en `F3-KB`) | `DIRECTA`: Wright & Sudbury (1977, pp. 49–53) + Kripke (2011, pp. 30–40, rechazo de premisa `(9)` / retención; nota 12 p. 40). |
| **`F3-BS`** *(nueva)* | Formaliza la propuesta real de **Baltag & Smets** (sorpresa con `B`) | `DIRECTA`: Baltag (2009, 70 slides abiertas, slides 47–48, 60–70) y Marcoci (2010, cap. 3, pp. 41–45). `INDIRECTA`: LORI 2025, DOI `10.1007/978-981-95-2481-5_3` (sin copia abierta legal en DBLP/OpenAlex). |
| **`F3-MIX`** *(ex `F3-KB`)* | Renombrada; retirada toda atribución a Kripke o Baltag–Smets | **`RECONSTRUCCIÓN PROPIA`** (ningún autor publicado encontrado tras revisar Marcoci 2010 cap. 3–4, Baltag 2009, Kripke 2011, Wright–Sudbury, Binkley, Williams, Holliday y Olin). |

**Desviación fechada F9b (`2026-12-22`, tras la auditoría `review/claude_review.md`):**

| Hallazgo | Casilla | Cambio | Motivo |
|---|---|---|---|
| `H2` | `(F3-WS, C10a)` | `F!` → **`FD`** | Wright & Sudbury (1977, pp. 53, 56: `d(iv)`) y Kripke (2011, pp. 35–38: premisa `(9)`) rechazan explícitamente `Ret`. |
| `H3` | `(F2-B, C10a)` | `F!` (sin cambio) | Se sustituye la cita con `T` por `Nucleo.choque_general_D` (acorde con `KD4` de Binkley). |
| `H4` | `(F3-BS, C10a)` | `F!` → **`FA`** | Misma regla de no duplicación que `F4-PAL/C10a` (`traduccion_operativa.md` l. 169): evita duplicar `C1 = FD`. |
| `H5` | `(F3-BS, C3)` | `P` (sin cambio) | Se declara que `F3-BS` es posterior al congelamiento de `traduccion_operativa.md`; sensibilidad `C3 = FD` en §7. |
| `H6` | `(F2-Q, C3)` | `F!` (sin cambio) | Regla congelada l. 58 acotada al modelo `m_F2Q N`; `DiagF9b_F2Q_mQ2_reduce` muestra que no es imposibilidad general. |

## 2. Matriz principal (`16 × 11`)

| Variante | Fam. | Fidelidad | C1 | C2 | C3 | C4 | C5 | C6 | C7 | C8 | C9 | C10a | C10b | P / FD / F! / FA | Consist. |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `F1-KM-D3` | `F1` | DIRECTA / INDIRECTA | FD | FD | FD | P | FD | FA | F! | FA | F! | FA | FA | 1/4/2/4 | No |
| `F1-KM-D5` | `F1` | DIRECTA / INDIRECTA | FD | FD | FD | FD | FD | FD | FA | FA | FA | FA | FA | 0/6/0/5 | No |
| `F1-FB` | `F1` | DIRECTA / INDIRECTA | FD | FD | FD | P | FD | FD | F! | FA | F! | FA | FA | 1/5/2/3 | No |
| `F1-HM` | `F1` | DIRECTA | P | P | P | P | F! | F! | P | FA | P | FA | FA | 6/0/2/3 | Sí |
| `F2-Q` | `F2` | DIRECTA / INDIRECTA | P | P | F! | P | FD | P | P | P | P | P | FA | 8/1/1/1 | Sí |
| `F2-B` | `F2` | DIRECTA | P | P | P | P | P | F! | P | F! | P | F! | FA | 7/0/3/1 | Sí |
| `F2-C` | `F2` | DIRECTA | P | P | P | P | P | F! | F! | P | F! | FA | FA | 6/0/3/2 | Sí |
| `F3-WS` | `F3` | DIRECTA | P | P | P | P | P | F! | P | F! | P | FD | FA | 7/1/2/1 | Sí |
| `F3-BS` | `F3` | DIRECTA / INDIRECTA | FD | FD | P | P | FD | FD | FD | F! | F! | FA | FA | 2/5/2/2 | No |
| `F3-MIX` | `F3` | **RECONSTR. PROPIA** | P | P | P | P | P | P | P | P | P | P | FA | 10/0/0/1 | Sí |
| `F4-PAL` | `F4` | DIRECTA / INDIRECTA | P | P | P | P | FD | F! | P | FA | P | P | FA | 7/1/1/2 | Sí |
| `F4-TOP` | `F4` | DIRECTA | P | P | P | P | P | F! | F! | FA | P | FA | P | 7/0/2/2 | Sí |
| `F5-KK` | `F5` | INDIRECTA | P | P | P | P | P | F! | P | F! | P | P | FA | 8/0/2/1 | Sí |
| `F6-KR` | `F6` | DIRECTA | P | P | P* | FD | P | F! | P | FA | P | FA | FA | 6/1/1/3 | Sí |
| `F6-DZ` | `F6` | DIRECTA | P | P | F! | P | P | P | P | FA | P | FA | FA | 7/0/1/3 | Sí |
| `F7-RAM` | `F7` | DIRECTA / INDIRECTA | P | P | P | FD | P | F! | F! | FA | P | FA | FA | 5/1/2/3 | Sí |

*(Nota: `(F6-KR, C3)` lleva la marca `P*` porque en la columna aparte `Condición` figura `PASA CONDICIONADO` a la hipótesis adicional de F4b. No existe un quinto veredicto.)*

## 3. Detalle certificado de las filas afectadas (`F3-BS` y `F3-MIX`)

### 3.1 `F3-BS` (Baltag & Smets — sorpresa con `B`)

| Prueba | Veredicto | Respaldo | Teoremas Lean 4 | Nota / Cita de diseño |
|---|---|---|---|---|
| `C1` | `FALLO POR DISEÑO` | `LEAN+TEXTO` | `F3KB_colapso_RM_doxastico`, `F3BS_punto_fijo_lineal` | En todo ModeloPlaus W N se refuta B_0(E ∧ S_B); en m_BS_lineal N vale K ¬S_B (anuncio insatisfacible tipo Moore). **Cita:** Baltag (2009), slides 48, 61–62, 65; Marcoci (2010), §3.3–3.4 pp. 42–43 (anuncio insatisfacible tipo Moore). |
| `C2` | `FALLO POR DISEÑO` | `LEAN+TEXTO` | `F3BS_punto_fijo_lineal` | En el punto fijo lineal falla S_B en todo día w : Fin N; el examen nunca sorprende tras la actualización. **Cita:** Baltag (2009), slides 61–62, 65; Marcoci (2010), §3.4(2) p. 43 (en el punto fijo lineal el examen nunca sorprende). |
| `C3` | `PASA` | `LEAN` | `F3BS_punto_fijo_lineal` | En m_BS_lineal N (N ≥ 2), R_B 0 restringe estrictamente {0..N−1} a {0}, aprendiendo B_0 E_0 ∧ K ¬S_B (Baltag 2009 slide 70; traduccion_operativa.md l. 59). Aviso H5 (F9b): F3-BS se creó en F6b (después de congelar traduccion_operativa.md); se mantiene P y se muestra sensibilidad con C3 = FD en la tabla H2–H8 (no altera consistencia ni pares porque F3-BS es inconsistente en C1/C2). |
| `C4` | `PASA` | `LEAN` | `F3KB_K_es_S5_Obs_Ret`, `Bateria_M1_C4_clasica_y_cierre` | Evaluada sobre K (S5) conforme a traduccion_operativa.md l. 71 (congelada antes de veredictos). Sensibilidad bajo vara B de v2: FD porque ¬T_B (F3BS_punto_fijo_lineal; Baltag 2009 slides 10, 27; Marcoci 2010 p. 42 n. 5). |
| `C5` | `FALLO POR DISEÑO` | `LEAN+TEXTO` | `F3KB_colapso_RM_doxastico`, `F3BS_punto_fijo_lineal` | Tras la actualización radical ⇑(S_B), el punto fijo lineal satisface K ¬S_B (sin vigencia de la sorpresa). **Cita:** Baltag (2009), slides 48, 61–62; Marcoci (2010), §3.3 p. 43 (K¬surprise tras la actualización). |
| `C6` | `FALLO POR DISEÑO` | `LEAN+TEXTO` | `F3KB_colapso_RM_doxastico`, `F3BS_punto_fijo_lineal` | Para N = 1, B_0(E ∧ S_B) colapsa en todo ModeloPlaus y en m_BS_lineal 1 falla S_B en el único día. **Cita:** Baltag (2009), slide 48; Marcoci (2010), §3.3 p. 43 ('even on Monday!', incluye N = 1). |
| `C7` | `FALLO POR DISEÑO` | `LEAN+TEXTO` | `F3KB_colapso_RM_doxastico`, `F3BS_punto_fijo_lineal` | Sin mundo sin examen (L = D), B_0(E ∧ S_B) sigue refutado en todo ModeloPlaus y K ¬S_B vale en todo día. **Cita:** Baltag (2009), slides 47–48 (asume K(⋁ i), i.e., L = D sin mundo sin examen); Marcoci (2010), §3.3 p. 43 y §3.4(7) p. 44. |
| `C8` | `FALLO DESCUBIERTO` | `LEAN` | `F3BS_C8_colapso_doxastico` | En todo modelo doxástico de 2 agentes con D_a y 4_a (sin T ni D_b), Ba(‡_B) ∧ Ba(Bb(‡_B)) deriva False (0 axiomas). |
| `C9` | `FALLO DESCUBIERTO` | `LEAN` | `F3BS_C9_condicional_colapso` | En todo ModeloPlaus W N (∀ N ≥ 1, con a lo sumo un examen por mundo), B_0(E → S_cond_B) fuerza B_0(¬E_exacto) e impide E_exacto ∧ AnuncioCond_B. |
| `C10a` | `FUERA DE ALCANCE` | `TEXTO` | — | Regla H4 (F9b), análoga a F4-PAL/C10a (traduccion_operativa.md l. 169): evita duplicar el fallo de C1 (FD), ya que B_0(E ∧ S_B) colapsa en todo ModeloPlaus W N (F3KB_colapso_RM_doxastico) aun cuando K cumple Ret_global. Nota: en m_BS_lineal N (N ≥ 2) sí falla Ret_B (F3BS_punto_fijo_lineal). |
| `C10b` | `FUERA DE ALCANCE` | `TEXTO` | — | Horizonte temporal finito Fin N y plausibilidad en Nat, sin topología evidencial ni d_∞. |

### 3.2 `F3-MIX` (antigua `F3-KB`, `reconstrucción propia` — `C4` sobre `K` por `traduccion_operativa.md` l. 71)

| Prueba | Veredicto | Respaldo | Teoremas Lean 4 | Nota |
|---|---|---|---|---|
| `C1` | `PASA` | `LEAN` | `F3KB_modelo_dos_niveles` | Satisface Anuncio_K y creencia inicial B_0(Anuncio_K) en todo día d < N. |
| `C2` | `PASA` | `LEAN` | `F3KB_modelo_dos_niveles` | Ejecutable con sorpresa S_K en todo día d ∈ {0..N−1}, incluido el último. |
| `C3` | `PASA` | `LEAN` | `Bateria_F3KB_C3_reduce_doxastico` | R_B 0 excluye wnone mientras retiene {0..N−1}. |
| `C4` | `PASA` | `LEAN` | `Bateria_M1_C4_clasica_y_cierre`, `F3KB_K_es_S5_Obs_Ret` | Evaluada sobre K (S5) por la regla congelada antes de veredictos (traduccion_operativa.md l. 71). Sensibilidad en v2 (vara B post-hoc): C4 = FD porque ¬T_B. Coste exploratorio fuera de batería: si la sorpresa se mide con B, colapsa (F3KB_colapso_RM_doxastico). |
| `C5` | `PASA` | `LEAN` | `F3KB_modelo_dos_niveles` | B_0(Anuncio_K) y S_K valen en todo día d < N. |
| `C6` | `PASA` | `LEAN` | `F3KB_modelo_dos_niveles`, `choque_n1_T`, `F3KB_colapso_RM_doxastico` | En N=1, B_0(E_1 ∧ ¬K_0 E_1) es consistente (en contraste, K_0 cae por choque_n1_T y B_0 sobre S_B cae por F3KB_colapso_RM_doxastico). |
| `C7` | `PASA` | `LEAN` | `Bateria_F3KB_C7_baraja` | Con E fijado en Fin N, Anuncio_K y B_0(Anuncio_K) valen para todo d < N − 1. |
| `C8` | `PASA` | `LEAN` | `Bateria_F3KB_C8_dos_niveles` | Satisface AnuncioChow_K, Bb(AnuncioChow_K) y Ba(Bb(AnuncioChow_K)) en w = 0. |
| `C9` | `PASA` | `LEAN` | `Bateria_F3KB_C9_condicional` | Satisface E_exacto, AnuncioCond_K y B_0(AnuncioCond_K) en w = 0 (usa m_F3KB_derrota, distinto del testigo de C1–C5). |
| `C10a` | `PASA` | `LEAN` | `Bateria_F3KB_C10a_retencion_y_derrota`, `F3KB_K_es_S5_Obs_Ret` | En m_F3KB_dos_niveles, Ret_K y Ret_B se cumplen (B_{N−1} cree E_{N−1} sin saberlo). En m_F3KB_derrota falla Ret_B. |
| `C10b` | `FUERA DE ALCANCE` | `TEXTO` | — | Horizonte temporal finito Fin N y plausibilidad en Nat, sin topología evidencial ni d_∞. |

- **Coste exploratorio de `F3-MIX` (fuera de batería):** la víspera del último día el alumno ya cree el examen (`B_{N−1} E_{N−1}`, `Abogado_F3KBplus_exploratorio_cree_ultimo`), y **si la sorpresa se mide con `B` en lugar de `K`, colapsa en todo `ModeloPlaus`** (`F3KB_colapso_RM_doxastico` + `F3BS_punto_fijo_lineal`, cayendo al perfil de `F3-BS`: `2 P / 5 FD / 3 F! / 1 FA`).

## 4. Aplicación literal de `§11.5 (a)`: nivel de variante vs. nivel de familia

El texto congelado de `§11.5 (a)` dice literalmente: *"si una única **familia** consistente obtiene `PASA` en las 11 pruebas (o sin ningún `FALLO POR DISEÑO` ni `FALLO DESCUBIERTO`), o si todas las rivales resultan internamente inconsistentes."* Como no especifica cómo agregar variantes dentro de una familia, **se presentan ambas lecturas sin elegir la que convenga**:

| Corte sobre `matriz_principal` | Var. (consist.) | Fam. consist. | Nivel variante: `11/11` | Nivel variante: `0 FD, 0 F!` | Nivel familia **Existencial** (*alguna* var. consist.) | Nivel familia **Conjuntiva** (*todas* las var. consist. / *todas*) |
|---|---|---|---|---|---|---|
| Completa (`16` filas, con `F3-MIX`) | 16 (12) | 7 | ninguna | `F3-MIX` | `F3` | ninguna / ninguna |
| Solo literatura atribuida (`15` filas, sin `F3-MIX`) | 15 (11) | 7 | ninguna | ninguna | ninguna | ninguna / ninguna |
| Sin `INDIRECTA` pura (`15` filas, sin `F5-KK`, con `F3-MIX`) | 15 (11) | 6 | ninguna | `F3-MIX` | `F3` | ninguna / ninguna |
| Solo literatura atribuida directa (`14` filas, sin `F3-MIX` ni `F5-KK`) | 14 (10) | 6 | ninguna | ninguna | ninguna | ninguna / ninguna |

- **Segunda cláusula de `§11.5 (a)` (*"todas las rivales resultan internamente inconsistentes"*):** **`False`** en los cuatro cortes (`11–12` variantes consistentes repartidas en `6–7` familias).
- **Detalle de la familia `F3` en `completa_16`:** `F3-WS` (`DIRECTA`, consistente, `1 FD, 2 F!`), `F3-BS` (`DIRECTA / INDIRECTA`, inconsistente, `5 FD, 2 F!`), `F3-MIX` (`RECONSTRUCCIÓN PROPIA`, consistente, `0 FD, 0 F!`). Por eso:
  - **Bajo agregación existencial con `F3-MIX`:** `F3` es la única familia que cumple `§11.5 (a)` (exclusivamente por `F3-MIX`, sin autor publicado).
  - **Bajo agregación conjuntiva (incluso con `F3-MIX`) o excluyendo `F3-MIX` (solo literatura publicada):** **ninguna** familia ni variante cumple `§11.5 (a)`.
- **Declaración estructural sobre `"11/11"`:** `C10b` solo es expresable en `F4-TOP`, que es `FA` en `C8` y `C10a`; por ello `0` pasan `11/11` es en parte estructural.

## 5. Comparación estricta de pares incomparables y robustez (`matriz_principal`)

| Escenario (`matriz_principal`) | Var. | Consist. | `0 FD, 0 F!` | Pares incomp. (tot. / interfam.) | Sobreviven LOO `C` (tot. / interfam.) | Pares fam. |
|---|---|---|---|---|---|---|
| Completa (`16` filas, con `F3-MIX`) | 16 | 12 | `F3-MIX` | **34** (29 interfam.) | **7** (5 interfam.) | 15/21 |
| Solo literatura atribuida (`15` filas, sin `F3-MIX`) | 15 | 11 | ninguna | **34** (29 interfam.) | **7** (5 interfam.) | 15/21 |
| Sin `INDIRECTA` pura (`15` filas, sin `F5-KK`, con `F3-MIX`) | 15 | 11 | `F3-MIX` | **31** (26 interfam.) | **6** (4 interfam.) | 13/15 |
| Solo literatura atribuida directa (`14` filas, sin `F3-MIX` ni `F5-KK`) | 14 | 10 | ninguna | **31** (26 interfam.) | **6** (4 interfam.) | 13/15 |
| Sin `(F6-KR, C3)` (`PASA CONDICIONADO` → `FA`, `16` filas) | 16 | 12 | `F3-MIX` | **33** (29 interfam.) | **6** (4 interfam.) | 15/21 |
| Sin `(F6-KR, C3)` y sin `F3-MIX` (`15` filas) | 15 | 11 | ninguna | **33** (29 interfam.) | **6** (4 interfam.) | 15/21 |
| Con `F4-TOP (solo N días)` (`16` filas) | 16 | 11 | `F3-MIX` | **29** (25 interfam.) | **6** (4 interfam.) | 14/21 |
| Con `F4-TOP (solo N días)` y sin `F3-MIX` (`15` filas) | 15 | 10 | ninguna | **29** (25 interfam.) | **6** (4 interfam.) | 14/21 |
| Sin `F2-Q` (`15` filas, con `F3-MIX`) | 15 | 11 | `F3-MIX` | **25** (22 interfam.) | **0** (0 interfam.) | 15/21 |
| Sin `F2-Q` y sin `F3-MIX` (`14` filas) | 14 | 10 | ninguna | **25** (22 interfam.) | **0** (0 interfam.) | 15/21 |

- **Desglose intra-familia vs. familias distintas en `base_16` (y `solo_lit_15`):** `34` pares totales = **`29` entre familias distintas** + `5` intra-familia (`F2-Q vs F2-B`, `F2-Q vs F2-C`, `F2-B vs F2-C`, `F4-PAL vs F4-TOP`, `F6-KR vs F6-DZ`).
- **Pares que sobreviven a todo *leave-one-criterion-out* en `base_16` (7 totales = `5` entre familias distintas + `2` intra-familia):** `F2-Q vs F2-B`, `F2-Q vs F2-C`, `F2-Q vs F3-WS`, `F2-Q vs F4-TOP`, `F2-Q vs F5-KK`, `F2-Q vs F6-KR`, `F2-Q vs F7-RAM` *(intra-familia: `F2-Q vs F2-B`, `F2-Q vs F2-C`; todos bajan a `0` si `(F2-Q, C3)` es `FA` o `PASA`)*. 
- **Pares que sobreviven a todo LOO en `solo_lit_15` (7 totales = `5` interfam.):** `F2-Q vs F2-B`, `F2-Q vs F2-C`, `F2-Q vs F3-WS`, `F2-Q vs F4-TOP`, `F2-Q vs F5-KK`, `F2-Q vs F6-KR`, `F2-Q vs F7-RAM`.

### 5.1 *Leave-one-criterion-out* (`base_16` y `solo_lit_15`)

| Criterio omitido | `base_16`: `0 FD, 0 F!` | `base_16`: pares | `solo_lit_15`: `0 FD, 0 F!` | `solo_lit_15`: pares |
|---|---|---|---|---|
| sin `C1` | `F3-MIX` | 34 | ninguna | 34 |
| sin `C2` | `F3-MIX` | 34 | ninguna | 34 |
| sin `C3` | `F3-MIX`, `F6-DZ` | 23 | `F6-DZ` | 23 |
| sin `C4` | `F3-MIX` | 29 | ninguna | 29 |
| sin `C5` | `F3-MIX` | 24 | ninguna | 24 |
| sin `C6` | `F3-MIX` | 29 | ninguna | 29 |
| sin `C7` | `F3-MIX` | 31 | ninguna | 31 |
| sin `C8` | `F3-MIX` | 31 | ninguna | 31 |
| sin `C9` | `F3-MIX` | 33 | ninguna | 33 |
| sin `C10a` | `F3-MIX` | 32 | ninguna | 32 |
| sin `C10b` | `F3-MIX` | 34 | ninguna | 34 |

### 5.2 *Leave-one-variant-out* (efecto de quitar `F2-Q` y `F3-MIX`)

| Variante omitida (`base_16`) | Pares base | Mín. pares LOO `C` | Sobreviven LOO `C` |
|---|---|---|---|
| sin `F1-KM-D3` | 34 | 23 | 7 |
| sin `F1-KM-D5` | 34 | 23 | 7 |
| sin `F1-FB` | 34 | 23 | 7 |
| sin `F1-HM` | 28 | 19 | 7 |
| sin `F2-Q` | 25 | 15 | 0 |
| sin `F2-B` | 30 | 20 | 6 |
| sin `F2-C` | 25 | 15 | 6 |
| sin `F3-WS` | 30 | 20 | 6 |
| sin `F3-BS` | 34 | 23 | 7 |
| sin `F3-MIX` | 34 | 23 | 7 |
| sin `F4-PAL` | 26 | 17 | 7 |
| sin `F4-TOP` | 29 | 19 | 6 |
| sin `F5-KK` | 31 | 21 | 6 |
| sin `F6-KR` | 28 | 18 | 6 |
| sin `F6-DZ` | 25 | 15 | 7 |
| sin `F7-RAM` | 29 | 19 | 6 |

## 6. Comparación con los análisis de sensibilidad secundarios (`v1`, `v2` y `v3`)

| Análisis | Papel | Var. (consist.) | `0 FD, 0 F!` (nivel variante) | Pares incomp. | Sobreviven LOO `C` |
|---|---|---|---|---|---|
| `matriz_principal` (con `F3-MIX`) | **PRINCIPAL** (regla congelada `traduccion_operativa.md` l. 71) | 16 (12) | `F3-MIX` | **34** | **7** |
| `matriz_principal` (sin `F3-MIX`) | **PRINCIPAL** (solo literatura publicada atribuida) | 15 (11) | ninguna | **34** | **7** |
| `matriz_v1` (archivada, con `F3-KB`) | Histórica (`F5`, antes de separar filas y atribución) | 13 (11) | `F3-KB` | **26** | **6** |
| `matriz_v2` (vara `B` en `C4`) | Sensibilidad secundaria (decisión post-hoc Claude, `F5b`) | 15 (12) | ninguna | **43** | **7** |
| `matriz_v3` completa (`22` filas) | Sensibilidad secundaria (abogado del diablo `+`, `F6`) | 22 (19) | `F3-KB+` | **92** | **13** |
| `v3`: `CARTERA SOLO '+'` | Sensibilidad secundaria (mejor versión `+` por variante) | 15 (12) | `F3-KB+` | **24** | **2** |
| `v3`: `CARTERA SOLO '+'` sin `INDIRECTA` | Sensibilidad secundaria (sin `F3-KB+` ni `F5-KK`) | 13 (10) | ninguna | **21** | **2** |

- **Sensibilidad interna de `F3-BS` (`C4` bajo vara `B` y `C3` exigiendo supervivencia del anuncio):**
  - Con `C4` bajo vara `B` (`FD`): perfil `F3-BS` = `1 P / 6 FD / 2 F! / 2 FA`; `n_pares` = `34`; `n_sobreviven_loo` = `7`; `sin_fallos` = `F3-MIX`.
  - Con `C4` bajo vara `B` y `C3` exigiendo anuncio (`FD`): perfil `F3-BS` = `0 P / 7 FD / 2 F! / 2 FA`; `n_pares` = `34`; `n_sobreviven_loo` = `7`; `sin_fallos` = `F3-MIX`.

## 7. Sensibilidad a hallazgos de auditoría (`H2–H8`, F9b)

Tabla calculada dinámicamente desde `matriz_principal` (contraste con `review/claude_checks/sensibilidad_hallazgos.py`). Las filas `H5` y `H8` (`F1-HM/C5`, `F4-TOP/C6–C7`, `F6-KR/C4`) **no** modifican la matriz principal; solo muestran el efecto de aplicarlas.

| Escenario (`16` filas / `15` sin `F3-MIX`) | Consist. | Pares incomp. (tot. / interfam.) | Sobreviven LOO `C` (tot. / interfam.) | Pares familias | `0 FD, 0 F!` (`16` / `15`) |
|---|---|---|---|---|---|
| Base corregida F9b (`H2, H3, H4`) | 12 / 11 | **34** / 29 | **7** / 5 | 15/21 | `F3-MIX` / ninguna |
| `+ H5 (F3-BS/C3=FD) + H8 (F1-HM/C5=FD, F4-TOP/C6–C7=FD)` | 12 / 11 | **34** / 29 | **7** / 5 | 15/21 | `F3-MIX` / ninguna |
| `+ H5 + H8 + F6-KR/C4=FA` | 12 / 11 | **30** / 25 | **6** / 4 | 15/21 | `F3-MIX` / ninguna |
| `H6: F2-Q/C3=FA` (desde base F9b) | 12 / 11 | **32** / 27 | **0** / 0 | 15/21 | `F3-MIX` / ninguna |
| `H6: F2-Q/C3=PASA` (desde base F9b) | 12 / 11 | **33** / 28 | **0** / 0 | 15/21 | `F3-MIX` / ninguna |

*(Nota: los pares y LOO coinciden exactamente entre `16` filas y `15` filas sin `F3-MIX` porque `F3-MIX` tiene `0` fallos y no entra en ningún par estrictamente incomparable.)*

*Nota final: no se clasifica el problema en `(a)/(b)/(c)` aquí; eso corresponde a la fase F8 (`textos/clasificacion.md`).*

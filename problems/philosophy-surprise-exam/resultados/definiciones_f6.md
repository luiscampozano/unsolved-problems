# Definiciones congeladas — Fase F6: Abogado del diablo (previas a veredictos)

> **Regla anti-sesgo:** este archivo se redacta y se confirma (*commit* y *push*) **antes** de evaluar ni asignar ningún veredicto en `matriz_v3`. Por ello **no contiene veredictos** (`PASA`, `FALLO POR DISEÑO`, `FALLO DESCUBIERTO`, `FUERA DE ALCANCE`), sino únicamente las definiciones operativas, la procedencia, la vara de evaluación y los testigos objetivo de cada variante reforzada (`+`) y de cada candidato a verificación de imposibilidad.

- **Fecha y hora de congelación (Ecuador, UTC−5):** `2026-12-22 08:49`
- **Rama:** `antigravity/examen-sorpresa`
- **Alcance de F6:** máximo una versión reforzada por variante, en una **fila aparte con sufijo `+`**. Ninguna fila de `matriz_v2` se reemplaza ni se modifica; `matriz_v1.{json,md}` y `matriz_v2.{json,md}` permanecen intactas.
- **Atribución `[Claude]` (independencia):** las propuestas **`F3-KB+`** (actitud mixta declarada desde el inicio) y **`F2-Q+`** (`K_0 E` sin `K_0 S` en dos clases aisladas) fueron propuestas por la sesión coordinadora (**Claude**) y aprobadas por Luis. Su auditoría por Claude no es independiente en esas piezas; debe declararse en el paper.

---

## 1. Las 7 variantes reforzadas (`+`) que se añadirán como filas aparte en `matriz_v3`

### 1.1 `F3-KB+` — `[Claude]`
- **Base en `v2`:** `F3-KB` (`M1-Plaus`, Kripke 2011 / Baltag–Smets 2010).
- **Procedencia:** **`INDIRECTA — reconstrucción propia`** a partir de Marcoci (2010, pp. 13–15 y 18), que resume Baltag y Smets (2010, cap. 3) y Kripke (2011, n. 8).
- **Definición operativa (una sola vara mixta declarada desde el inicio):** conocimiento duro `K_t` (`S5`, relación `R_K`) para los hechos (`E`) y para definir la sorpresa (`S_K`), y creencia revisable `B_t` (`KD45`, relación `R_B`) como actitud receptora del anuncio (`B_0(E ∧ S_K)`). A diferencia de `v2` (que aplicó `B` también en `C4`), esta variante declara explícitamente la división de funciones `K` (hechos/sorpresa) frente a `B` (recepción del anuncio) como su única vara fija en las 11 pruebas.
- **Testigo objetivo:** `m_F3KB_dos_niveles N` (`∀ N ≥ 1`, `rank 0` para días `< N` y `rank 1` para `wnone = N`) como testigo principal en `C1–C5` y `C10a` (reutilizando los testigos de `v2` para `C6–C9`).
- **Coste exploratorio fuera de la batería (no se añade como prueba nueva):** comprobar en `m_F3KB_dos_niveles N` que en la víspera del último día el alumno ya **cree** que el examen es mañana (`B_{N-1} E_{N-1}`), y recordar el colapso cuando la sorpresa se mide con `B` en lugar de `K` (`F3KB_colapso_RM_doxastico`).

### 1.2 `F2-Q+` — `[Claude]`
- **Base en `v2`:** `F2-Q` (`M1`, Quine 1953 / Williams 2007).
- **Procedencia:** **`reconstrucción propia`** sobre Quine (1953, p. 66, `[INDIRECTA]`) y Williams (2007, §§II, VIII, X, `[DIRECTA]`).
- **Definición operativa (una sola vara):** el alumno sabe que habrá examen (`K_0 E_exacto`), pero **no** sabe que será sorpresa (`¬K_0 S`). Vara: `K_t` en `S5` con `Obs_global` y `Ret_global`, exigiendo `K_0 E_exacto` sin `K_0 S`.
- **Testigo objetivo (`C1–C7, C9–C10a`):** familia parametrizada `m_F2Q_plus N` sobre `Fin (N + 1)` con `E d w := w.val = d.val`, que separa los `N` días de examen (`< N`) y el mundo sin examen (`wnone = N`) en dos clases de equivalencia aisladas para todo `t`:
  - `t = 0`: `R 0 w v := (w.val < N ∧ v.val < N) ∨ (w.val = N ∧ v.val = N)`.
  - `t ≥ 1`: `R t w v := (w.val < t.val ∧ v = w) ∨ (t.val ≤ w.val ∧ t.val ≤ v.val ∧ ((w.val < N ∧ v.val < N) ∨ (w.val = N ∧ v.val = N)))`.
- **Testigo objetivo (`C8`):** `m_F2Qplus_C8 : Modelo2A (Fin 3)` con `P1 := {0}`, `P2 := {1}`, `Ra w v := (w = 2 ↔ v = 2)` y `Rb w v := w = v`.
- **Control teórico a comprobar en Lean:** en `N = 1` con `K` factivo (`T_w0_t0`), ¿saber `E_exacto` implica `K_0 E_0` e impide `S`?

### 1.3 `F6-DZ+`
- **Base en `v2`:** `F6-DZ` (`M4a`, Dietzfelbinger 2026).
- **Procedencia:** **`reconstrucción propia`** sobre Dietzfelbinger (2026, §§4.3 y 6, `[DIRECTA]`, análogo modal de `A_d` en el Teorema 4.1(d)).
- **Definición operativa (una sola vara):** lectura existencial reforzada con conocimiento de la existencia del examen: `◇σ ∧ □E` (es decir, `Dia M (sigma_S5 M) ∧ Box M (fun v => isDay (M.run v))`) en `S5`.
- **Testigo objetivo:** familia parametrizada `m_S5_DZ_plus N` sobre `Run N`, con `R w v := (w.val < N ∧ v.val < N) ∨ (w.val = N ∧ v.val = N)` y `run r := r`.
- **Control teórico a comprobar en Lean:** en `N = 1`, ¿ocurre el mismo intercambio que en `F2-Q+` (es decir, `□isDay → ¬◇σ`)?

### 1.4 `F7-RAM+`
- **Base en `v2`:** `F7-RAM` (`M4b`, Ramezanian 2013).
- **Procedencia:** **`reconstrucción propia`** sobre Ramezanian (2013, §3, `[DIRECTA]`).
- **Definición operativa (una sola vara):** semántica `CEPAL` restringida exclusivamente a la subclase de **posets/árboles de Beth finitos** (`esPosetFinito (M.beth s)` con relación de Kripke reflexiva `M.rel s s`).
- **Testigo objetivo:** toda la clase de modelos Beth–Kripke finitos y reflexivos (incluidos `M_SEP3` vía `beth3_esPosetFinito`, `M_antes_RAM`, `M_SEP1` y `M_SEP3_cond`).
- **Control teórico a comprobar en Lean:** si en todo poset de Beth finito y reflexivo se satisfacen la instancia objeto `φ ∨ ¬φ` (para **toda** fórmula `φ : FormCEPAL`, incluidas `.know`, `.boxA` y `.diaA`), la factividad `T` y el cierre deductivo `K`, preservando o no la bivalencia semántica en la raíz.

### 1.5 `F6-KR+`
- **Base en `v2`:** `F6-KR` (`M2`, Kritchman y Raz 2010).
- **Procedencia:** **`reconstrucción propia`** sobre Kritchman y Raz (2010, pp. 4 y 7–8, `[DIRECTA]`).
- **Declaración explícita de cambio de vara:** esta variante **cambia la vara de `C4` respecto a `v2`**. En lugar de exigir factividad `T` como esquema interno `Pr φ → φ` dentro de `GL`, evalúa lógica clásica y factividad `T` en la **metateoría clásica** (corrección externa respecto a `evalHM`), manteniendo `Pr_{T,S}` en `GL + diag_KR` para el resto de las pruebas.
- **Lo que se pierde al cambiar la vara (a documentar explícitamente):** `GL + T ⊢ ⊥` (`Bateria_GL_con_T_inconsistente`) sigue intacto como resultado interno, y `Con(T,S)` sigue sin ser internamente derivable en `T + S`.

### 1.6 `F2-C+`
- **Base en `v2`:** `F2-C` (`M1-2A`, Chow 1998).
- **Procedencia:** **`reconstrucción propia`** sobre Chow (1998, §3, pp. 8–9, `[DIRECTA]`). No existe cita primaria donde Chow renuncie explícitamente a `K_a (‡)`.
- **Definición operativa (una sola vara):** lectura sincrónica debilitada que conserva únicamente **`K_b (‡)`** (y el conocimiento de `b` del condicional en `C9`), abandonando el requisito de `K_a (‡)`.
- **Testigo objetivo único (`C1–C4, C7–C9`):** `m_chow_baraja_Kb : Modelo2A (Fin 2)` con `P1 w := w = 0`, `P2 w := w = 1`, `Ra _ _ := True` y `Rb w v := w = v` (`S5`, sin mundo "ninguno").

### 1.7 `F1-HM+`
- **Base en `v2`:** `F1-HM` (`M2`, Halpern y Moses 1986 — propuesta `I4'`).
- **Procedencia:** **`DIRECTA`**, Halpern y Moses (1986, pp. 292–293), propuesta alternativa **`I3' := Con(I1' ∧ I2') → I2'`**.
- **Definición operativa (una sola vara):** se sustituye `I4'` por `I3'` evaluada en la misma semántica `S5` universal `evalHM` sobre todo `N ≥ 1`.
- **Testigo objetivo:** valoraciones puntuales `vd := fun k => decide (k = d.val)` (y `fun _ => false` para el antecedente falso en `C9`) en `evalHM`.

---

## 2. Los 5 candidatos restantes (verificación de imposibilidad en Lean o `"no encontré"`)

Para cada uno de estos cinco candidatos se comprobará en Lean si existe un bloqueo estructural dentro de su vara o formalismo; donde no haya prueba de imposibilidad fuera de la vara, **se escribirá `"no encontré"`, no `"es imposible"`**:

1. **`F4-PAL+` (Gerbrandy 2007 / Baltag et al. 2022 §4):** anuncio persistente *"seguirá siendo sorpresa después de decirlo"*, formulado como `∀ w : Fin N, A w → SURPRISE_PAL A w`. Se comprobará en Lean si existe algún subconjunto no vacío `A : Fin N → Prop` que lo satisfaga en `N` días.
2. **`F5-KK+` (McLelland–Chihara 1975 / Williamson 1992, 2000 — `INDIRECTA`):** se comprobará si algún refuerzo dentro de `T + Cierre + K_0(Anuncio) + Obs + Ret` puede evitar los bloqueos conocidos en `C6` (`N = 1`, `F5KK_coste_N1_general`) o `C8` (2 agentes en `KT`, `F2BC_chow_KT`).
3. **`F2-B+` (Binkley 1968, `A5c`):** se comprobará si algún refuerzo dentro de `T + D + KK + Obs + K_0(Anuncio)` puede evitar los bloqueos conocidos en `C6` (`F2BC_binkley_A5c_falla_n1`), `C8` (`F2BC_chow_KT`) o `C10a` (`F3WS_coste_chihara_C10a`).
4. **`F3-WS+` (Wright–Sudbury 1977):** se comprobará si algún refuerzo dentro de `T + D + KK + Obs + K_0(Anuncio)` puede evitar los bloqueos conocidos en `C6` (`F3WS_coste_n1_C6`), `C8` (`F2BC_chow_KT`) o `C10a` (`F3WS_coste_chihara_C10a`).
5. **`F4-TOP+` (Baltag–Bezhanishvili–Fernández-Duque KR 2022):** se comprobará si algún espacio topológico dentro de `BaseFuerte` puede evitar los bloqueos conocidos en `C6` (`Fin 1`) y `C7` (espacios finitos `T_0`), o el vacío del núcleo perfecto sobre la topología discreta de `N` días (`baseDias N hN`), y si `baseMixto3'` unifica testigos sin alterar el perfil.

---

## 3. Protocolo de comparación posterior (`matriz_v3`)

Una vez confirmadas (*commit* y *push*) estas definiciones y formalizados los teoremas en `lean/SurpriseExam/Abogado.lean`:
- Se generará `resultados/matriz_v3.{json,md}` (`22 × 11` = las `15` filas de `v2` intactas + las `7` filas `+`), usando únicamente los **4 veredictos congelados** (y conservando aparte la columna `PASA CONDICIONADO` para `(F6-KR, C3)` y `(F6-KR+, C3)`).
- Se recalcularán: `v3` completo, `v3` sin `INDIRECTA`, `SOLO las 7 filas '+'` y **`CARTERA SOLO '+'`** (`15` filas sustituyendo cada una de las 7 variantes mejoradas en `v2` por su fila `+`), con *leave-one-criterion-out* y *leave-one-variant-out*.
- **No** se emitirá clasificación `(a)/(b)/(c)` en F6 (esa interpretación corresponde a F8).

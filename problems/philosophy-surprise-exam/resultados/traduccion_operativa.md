# F5 — Paso 1: Traducción operativa de `C1–C10b` por formalismo (congelada antes de veredictos)

- **Fecha y hora de congelación (Ecuador, UTC−5):** `2026-12-22 08:06`.
- **Rama:** `antigravity/examen-sorpresa`.
- **Alcance:** las **13 variantes** del cuerpo principal (`F5-NC` queda fuera, solo en apéndice conforme a §11 congelado del diario).
- **Regla anti-sesgo:** este documento se confirma en un *commit* propio **antes** de escribir `Bateria.lean` o asignar ningún veredicto de cumplimiento/fallo en `matriz.{json,md}`. Todo cambio posterior a esta tabla se registrará aquí y en el diario §17 con fecha y motivo.

---

## 1. Mapeo de las 13 variantes a los 7 formalismos Lean 4

| Formalismo | Tipos / definiciones principales en Lean 4 | Variantes asignadas | Etiqueta de fidelidad |
|---|---|---|---|
| **M1** | `Nucleo.Modelo W N` y `Familia2.Modelo2A W` | `F2-Q`, `F2-BC` (Binkley `A5c` + Chow `Modelo2A`), `F3-WS`, `F5-KK` | `F2-Q`, `F2-BC`, `F3-WS`: `DIRECTA` (o mixta con clásico de pago); `F5-KK`: `INDIRECTA` — reconstrucción propia |
| **M1-Plaus** | `Familia3.ModeloPlaus W N` (`R_K` en `S5`, `R_B` en `KD45`) | `F3-KB` | `INDIRECTA` — reconstrucción propia |
| **M2** | `Familia1.Form ι`, `Prov Γ R Δ φ`, `evalK`, `evalHM` | `F1-KM`, `F1-FB`, `F1-HM` (evaluada sobre su propuesta consistente `I4'`, anotando `I2'`, `I3'`, `I5'`), `F6-KR` | `DIRECTA` (o mixta con clásico de pago) |
| **M3a** | `Familia4PAL`: `X_inicial`, `paso_PAL`, `iter_PAL`, `m_PAL` | `F4-PAL` | `DIRECTA` (vía Baltag et al. KR 2022 §4) / `INDIRECTA` (Gerbrandy 2007) |
| **M3b** | `Familia4TOP`: `BaseFuerte X`, `deriv`, `dIter`, `dInf` | `F4-TOP` | `DIRECTA` |
| **M4a** | `Familia6DZ`: `AxSys N`, `ModeloS5DZ W N`, `sigma_S5`, `Box`, `Dia` | `F6-DZ` | `DIRECTA` |
| **M4b** | `Familia7RAM`: `BethKripkeModel`, `FormCEPAL`, `forces`, `keepAlive`, `satM` | `F7-RAM` | `DIRECTA` |

---

## 2. Tabla de traducción operativa: 7 formalismos × 11 pruebas (`C1–C9`, `C10a`, `C10b`)

En cada celda se especifica la **fórmula exacta en Lean 4** que se evaluará, o **`FUERA DE ALCANCE`** con el motivo estructural exacto.

### `C1` — Satisfacibilidad del anuncio (`Sat(Anuncio)`)

| Formalismo | Fórmula exacta a evaluar / motivo si está fuera de alcance |
|---|---|
| **M1** | `∃ W N (hN : 0 < N) (M : Modelo W N) (w0 : W), (propiedades de la variante) ∧ M.Anuncio w0 ∧ M.K_Anuncio hN w0` (salvo `F2-Q`, que evalúa `∃ M w0, M.Anuncio w0` en `S5` junto con `¬M.K_Anuncio`). |
| **M1-Plaus** | `∃ W N (hN : 0 < N) (M : ModeloPlaus W N) (w0 : W), M.aModeloK.Anuncio w0 ∧ M.aModeloB.K ⟨0, hN⟩ M.aModeloK.Anuncio w0`. |
| **M2** | `F1-KM`: consistencia de `diag_D3` + `B1–B4` o de `diag_D5` + `{S1, S2, S3}` (en `rSoloR1` / `rKM_all`). `F1-FB`: consistencia de `diag_FB N S` + `S` en `rSoloR1`. `F1-HM`: consistencia de `diag_HM_I2 N I2` + `I1_HM N ∧ I4_HM N I2` en `evalHM` (y registro de `I2'`, `I3'`, `I5'`). `F6-KR`: `∃ V, (∀ w, evalK Rel_GL2 V (diag_KR N S) w) ∧ evalK Rel_GL2 V S 0 ∧ evalK Rel_GL2 V (Con_TS S) 0`. |
| **M3a** | `∃ w : Fin N, paso_PAL (X_inicial N) w` (para `N ≥ 2`). |
| **M3b** | `∃ (X : Type) (T : BaseFuerte X) (x : X), dInf T (fun _ => True) x` (no vacuidad de `⊙⊤` en una topología evidencial permitida). |
| **M4a** | `∃ w : Run N, Dia (m_S5_R N) (sigma_S5 (m_S5_R N)) w` (y contraste con `¬Box M (sigma_S5 M) w0`). |
| **M4b** | `satM M_SEP3 () anuncio_RAM`. |

### `C2` — Ejecutabilidad post-anuncio (`Sat([Anuncio]E)`)

| Formalismo | Fórmula exacta a evaluar / motivo si está fuera de alcance |
|---|---|
| **M1** | `∃ d : Fin N, M.E d w0 ∧ M.E_exacto w0 ∧ M.S w0` en el modelo de la variante compatible con el anuncio (y con `K_Anuncio` salvo en `F2-Q`). |
| **M1-Plaus** | `∃ d : Fin N, M.aModeloK.E d w0 ∧ M.aModeloK.E_exacto w0 ∧ M.aModeloK.S w0 ∧ M.aModeloB.K ⟨0, hN⟩ M.aModeloK.Anuncio w0`. |
| **M2** | `F1-KM`: existencia de modelo de `diag_D3 ∧ D3 ∧ (M ⊻ T)` o `diag_D5 ∧ D5` con los axiomas de la variante. `F1-FB`: derivabilidad o satisfacibilidad de `S ∧ E_unico_f N` bajo `diag_FB N S`. `F1-HM`: `∃ d < N - 1, evalHM ((I1_HM N).and (I4_HM N (I2_sem N))) vd ∧ evalHM (E_f d) vd` (y nota de `I2'`, `I3'`, `I5'`). `F6-KR`: `∃ d : Fin N, d.val < N - 1 ∧ evalK Rel_GL2 V (diag_KR N S) w ∧ evalK Rel_GL2 V (S.and (E_f d)) 0`. |
| **M3a** | `∃ w : Fin N, paso_PAL (X_inicial N) w ∧ (m_PAL (paso_PAL (X_inicial N))).E w w` (día ejecutable sobreviviente tras una actualización). |
| **M3b** | `∃ (X : Type) (T : BaseFuerte X) (x : X), dInf T (fun _ => True) x` (punto ejecutable que sobrevive a `⊙⊤`). |
| **M4a** | `∃ d : Fin N, sigma_S5 (m_S5_R N) ⟨d.val, _⟩ ∧ Dia (m_S5_R N) (sigma_S5 (m_S5_R N)) ⟨d.val, _⟩`. |
| **M4b** | `satM M_SEP3 () exec_SEP` (ejecutabilidad de la secuencia de anuncios `⟨p_1⟩⊤ ∧ ⟨¬p_1⟩⊤ ∧ ⟨¬p_1⟩⟨p_2⟩⊤ ∧ ⟨¬p_1⟩⟨¬p_2⟩⊤ ∧ ⟨¬p_1⟩⟨¬p_2⟩⟨p_3⟩⊤`). |

### `C3` — Contenido informativo no trivial (reducción estricta **consistente** del espacio de posibilidades)

Definición común: existe un mundo sobreviviente (`∃ v_in, K_después v_in`) **y** un mundo previamente posible que queda excluido (`∃ v_out, K_antes v_out ∧ ¬K_después v_out`).

| Formalismo | Fórmula exacta a evaluar / motivo si está fuera de alcance |
|---|---|
| **M1** | En el modelo principal de la variante (`F2-Q`: `m_F2Q N`; `F2-BC` y `F3-WS`: `m_semana N`; `F5-KK`: `m_margen N`): `∃ v_in v_out, M.R 0 w0 v_in ∧ ¬M.R 0 w0 v_out` respecto al universo de estados previos (evaluando si `R 0` descarta al menos un mundo como `wnone` o `d_last` mientras mantiene al menos uno). |
| **M1-Plaus** | Evaluada sobre la actitud **`B_0`** que recibe el anuncio en `m_F3KB_dos_niveles N`: `∃ v_in v_out, M.R_B 0 w0 v_in ∧ M.R_K 0 w0 v_out ∧ ¬M.R_B 0 w0 v_out` (registrando explícitamente que `K_0` por sí solo no reduce `R_K 0`). |
| **M2** | `F1-KM`, `F1-FB`: si la variante refuta su propio anuncio (`⊢ ¬S` / `⊢ ¬D3` / `⊥`), no hay conjunto consistente sobreviviente. `F1-HM` (`I4'`): descarta `E_{N-1}` (`Prov {Con(I1')} rSoloR1 [] (I4' → ¬E_{N-1})`) y conserva `{0..N−2}` (`F1HM_I4_consistente_salvo_ultimo`). `F6-KR`: con refuerzo explícito descarta `E_{N-1}` y conserva `E_d` para `d < N - 1` (`F6KR_ultimo_dia_con_noPr_neq`, `F6KR_ultimo_dia_con_obs_y_Con`, `F6KR_bloqueo_penultimo`; anotar dependencia de la hipótesis adicional de F4b). |
| **M3a** | `N ≥ 2`: `(∃ w, paso_PAL (X_inicial N) w) ∧ (X_inicial N ⟨N-1,_⟩ ∧ ¬paso_PAL (X_inicial N) ⟨N-1,_⟩)`. |
| **M3b** | `∃ (X : Type) (T : BaseFuerte X) (x_in x_out : X), dInf T (fun _ => True) x_in ∧ ¬ dInf T (fun _ => True) x_out` (núcleo propio no vacío). |
| **M4a** | `∀ u, M.R w0 u → Dia M (sigma_S5 M) u ∧ Box M (Dia M (sigma_S5 M)) u` (verifica si `◇σ` elimina algún mundo accesible desde `w0` en `S5`). |
| **M4b** | En `M_antes_RAM` (con un mundo `true = beth3` y un mundo clásico vacío sin examen `false`): `keepAlive M_antes_RAM (todoVivo M_antes_RAM) anuncio_RAM true _ ∧ ¬ keepAlive M_antes_RAM (todoVivo M_antes_RAM) anuncio_RAM false _`. |

### `C4` — Validez simultánea de lógica clásica (`φ ∨ ¬φ`), factividad `T` (`Kφ → φ`) y cierre deductivo `K` (`(K(φ → ψ) ∧ Kφ) → Kψ`)

| Formalismo | Fórmula exacta a evaluar / motivo si está fuera de alcance |
|---|---|
| **M1** | En todo `M : Modelo W N` con `T_global`: `(∀ P : Prop, P ∨ ¬P) ∧ (∀ t w P, M.K t P w → P w) ∧ (∀ t w P Q, M.K t (fun v => P v → Q v) w → M.K t P w → M.K t Q w)`. |
| **M1-Plaus** | Evaluada sobre el operador epistémico **`K`** (`M.aModeloK`: `S5`, satisface `LEM`, `T`, `Cierre`), anotando expresamente que el operador doxástico **`B`** (`M.aModeloB`: `KD45`) rechaza `T` (duda documentada en §17). |
| **M2** | Evaluada sobre la lógica/semántica propia de cada variante: `F1-KM` y `F1-FB` sobre `rR1KT := { usarR1 := true, usarK := true, usarT := true }` (LEM vía `dne`, `T` vía `tAx`, `Cierre` vía `kPr`, consistencia vía `evalHM`); `F1-HM` sobre `evalHM` (`S5` universal: LEM, `T`, `Cierre`); `F6-KR` sobre `GL` interno (`rGL` + `usarT`, donde `R1 + Löb + T ⊢ ⊥` — falla factividad interna `T` en `GL`, aunque la metateoría aritmética es clásica). |
| **M3a** | Sobre `m_PAL A` (marco `S5` para cada `A` no vacío): `T_global`, `Cierre` y `LEM` clásico. |
| **M3b** | Sobre el operador interior topológico `intT T A x := ∃ U, T.B U ∧ U x ∧ ∀ y, U y → A y`: `LEM` clásico, `intT T A x → A x` (`T`) y `intT T (A → B) x → intT T A x → intT T B x` (`Cierre`) en toda `BaseFuerte X`. |
| **M4a** | Sobre `ModeloS5DZ W N` con operador `Box`: `LEM` clásico, `Box M P w → P w` (`T`) y `Box M (P → Q) w → Box M P w → Box M Q w` (`Cierre`). |
| **M4b** | Se evaluarán **separadamente 3 niveles**: (1) modelo de 3 días `M_SEP3` (bivalencia semántica vs. fórmula objeto `p_3 ∨ ¬p_3`, más `T`/`Cierre` de `F7RAM_T_y_Cierre_S5`); (2) todo poset/árbol de Beth finito (`F7RAM_beth_finito_tautologias_clasicas`); (3) clase general `IS6`/`CEPAL` incluyendo árboles infinitos (`F7RAM_beth_infinito_refuta_LEM_objeto`, más `F7RAM_T_y_Cierre_S5`). |

### `C5` — Vigencia post-anuncio de "sorpresa" (`[Anuncio]Sorpresa` o punto fijo `⊙⊤`)

| Formalismo | Fórmula exacta a evaluar / motivo si está fuera de alcance |
|---|---|
| **M1** | `M.K_Anuncio hN w0 ∧ M.S w0` en el modelo principal de la variante (nota: `F2-Q` niega `K_Anuncio`). |
| **M1-Plaus** | `M.aModeloB.K ⟨0, hN⟩ M.aModeloK.Anuncio w0 ∧ M.aModeloK.S w0` en `m_F3KB_dos_niveles N` (y contraste con `M.aModeloK.K_Anuncio` falso). |
| **M2** | Consistencia de la sorpresa autorreferencial respecto al propio anuncio: `F1-KM` (`diag_D3`/`diag_D5` inconsistentes); `F1-FB` (`diag_FB N S ⊢ ¬S`); `F1-HM` (`I4'`: prueba `Pr(((I1' ∧ I4') ∧ no_antes (N-2)) → E_{N-2})` en `rSoloR1` con `Con(I1')`, y `I5'` sin solución); `F6-KR` (`V_KR_bloqueo`: `¬Pr_{T,S}(m≥d → m=d)` compatible con `S`, `Con(T,S)` y `E_d` para `d < N - 1`). |
| **M3a** | `∀ w ∈ A1, SURPRISE_PAL A1 w` con `A1 := paso_PAL (X_inicial N)` (para `N ≥ 2`: `[SURPRISE]SURPRISE`). |
| **M3b** | Idempotencia y no vacuidad del punto fijo: `(∀ x, dInf T (dInf T A) x ↔ dInf T A x) ∧ (∃ x, dInf T univ x)` (realizado en `baseMixto3`, `baseIndiscreto2`, `baseCofinitaNat`, `ℚ`). |
| **M4a** | `Box (m_S5_R N) (Dia (m_S5_R N) (sigma_S5 (m_S5_R N))) w ∧ ∃ d : Fin N, sigma_S5 (m_S5_R N) ⟨d.val, _⟩`. |
| **M4b** | `satM M_SEP3 () (.boxA anuncio_RAM anuncio_RAM) ∧ satM M_SEP3 () (.diaA anuncio_RAM anuncio_RAM)`. |

### `C6` — Variante de 1 día (forma mooreana `N = 1`: `E_1 ∧ ¬K_0 E_1`, sin `Obs`, `Ret` ni `KK`)

| Formalismo | Fórmula exacta a evaluar / motivo si está fuera de alcance |
|---|---|
| **M1** | Instanciación `N = 1` (`Modelo W 1`): `M.Anuncio w0 ∧ M.K_Anuncio (by omega) w0` bajo las propiedades de la variante (`T_w0_t0` o `D_w0_t0 + KK_w0_t0`). |
| **M1-Plaus** | Instanciación `N = 1` (`ModeloPlaus W 1`): `M.aModeloK.Anuncio w0 ∧ M.aModeloB.K ⟨0, _⟩ M.aModeloK.Anuncio w0` (nota: `F3KB_modelo_dos_niveles 1` satisface `B_0 Anuncio_K`, mientras `K_0 Anuncio_K` cae por `choque_n1_T`). |
| **M2** | `N = 1`: `F1-KM` (`D5` inconsistente con `S1–S3`); `F1-FB` (`F1FB_H1b_minimo 1 S`: `⊢ ¬S`); `F1-HM` (`Prov {Con(I1_HM 1)} rSoloR1 [] ((I1_HM 1).and (I4_HM 1 I2)).neg`); `F6-KR` (`Prov {diag_KR 1 S} rSoloR1 [] S.neg`). |
| **M3a** | `∀ w : Fin 1, ¬ paso_PAL (X_inicial 1) w` (`F4PAL_fallo_n1_C6`). |
| **M3b** | `∀ T : BaseFuerte (Fin 1), ∀ x : Fin 1, ¬ dInf T (fun _ => True) x`. |
| **M4a** | `F6DZ_S5_Box_sigma_inconsistente` (`N = 1`) frente a `F6DZ_S5_existencial_H5 1` (`◇σ` consistente en `m_S5_R 1`). |
| **M4b** | En todo modelo Beth–Kripke reflexivo: `¬ satM M s (.know (.and p1 (.neg (.know p1))))`; y en `M_SEP1` (1 día con 1 hoja): `¬ satM M_SEP1 () (.and p1 (.neg (.know p1)))`. |

### `C7` — Baraja de Ayer / sobre sellado (`E` fijado físicamente de antemano: `L = D`, sin mundo "sin examen")

| Formalismo | Fórmula exacta a evaluar / motivo si está fuera de alcance |
|---|---|
| **M1** | `Modelo (Fin N) N` con `∀ w : Fin N, M.E_exacto w` (sin mundo `wnone`), evaluando las propiedades propias de cada variante (`F2-Q`: `S5+Obs+Ret`; `F2-BC`/`F3-WS`: `T,D,KK,Obs,A5c`; `F5-KK`: `m_margen N` para `N ≥ 3`). |
| **M1-Plaus** | `ModeloPlaus (Fin N) N` con `∀ w, M.aModeloK.E_exacto w`, `M.aModeloK.Anuncio d ∧ M.aModeloB.K ⟨0,_⟩ M.aModeloK.Anuncio d` para `d < N - 1`. |
| **M2** | `E_unico_f N` fijado sobre una valuación booleana o mundo concreto (`F1-KM`: `D3`/`D5` independientes de `wnone`; `F1-FB`: `F1FB_H1b_minimo`; `F1-HM`: `I1_HM N` es parte de `I1_HM ∧ I4_HM`, consistente con `0..N−2`; `F6-KR`: `V_KR_bloqueo` solo asigna días en `0..N−1`). |
| **M3a** | `m_PAL` sobre `Fin N` (ya carece de `wnone`): `F4PAL_consistente_e_informativo_ge2` y `F4PAL_una_actualizacion`. |
| **M3b** | Espacios finitos `T_0` sobre `Fin N` (cartas distinguibles por la base fuerte): `esT0 T → ∀ x, ¬ dInf T (fun _ => True) x`. |
| **M4a** | `m_S5_D N` sobre `W = Fin N` (sin `none_run`, `L = D`): consistencia de `◇σ` (`Dia` / `Box Dia`) para `N ≥ 2` vs. inconsistencia de `□σ`. |
| **M4b** | Modelos clásicos predeterminados (`esClasico M`): `F7RAM_clasico_ejecutabilidad_imposible` y `F7RAM_clasico_retroceso_K_colapso`. |

### `C8` — Estudiante designado sincrónico (multiagente `K_a, K_b` en `KT`, sin paso del tiempo, ni `Ret`, ni `KK`)

| Formalismo | Fórmula exacta a evaluar / motivo si está fuera de alcance |
|---|---|
| **M1** | `Modelo2A W`: `M.Ra w0 w0 ∧ (∀ v, M.Ra w0 v → M.Rb v v) ∧ M.AnuncioChow w0 ∧ M.Ka (M.Kb M.AnuncioChow) w0` (vs. `¬ M.Ka (M.Kb M.AnuncioChow)` en `F2BC_chow_KT` y `m_chow_sin_KaKb`). |
| **M1-Plaus** | Modelo sincrónico de 2 agentes con `Ka, Kb` en `S5` y `Ba, Bb` en `KD45`: `p2 → Kb (¬p1)`, `AnuncioChow_K 0 ∧ Bb AnuncioChow_K 0 ∧ Ba (Bb AnuncioChow_K) 0`. |
| **M2** | **`FUERA DE ALCANCE`**: el lenguaje de `F1-KM`, `F1-FB`, `F1-HM` y `F6-KR` carece de dos agentes sincrónicos independientes `K_a ≠ K_b` (en `D3` los índices `ks, km` representan dos instantes de un único estudiante con puente intertemporal `B4`). |
| **M3a** | **`FUERA DE ALCANCE`**: `Familia4PAL` formaliza un único agente sobre `Fin N` (`K_PAL`), sin estructura multiagente sincrónica `K_a, K_b`. |
| **M3b** | **`FUERA DE ALCANCE`**: `Familia4TOP` formaliza una única base topológica monoagente `(X, T)`, sin operadores multiagente `K_a, K_b`. |
| **M4a** | **`FUERA DE ALCANCE`**: `Familia6DZ` formaliza un único espacio/sistema de axiomas `A` (`AxSys N` / `ModeloS5DZ`), sin estructura multiagente sincrónica `K_a, K_b`. |
| **M4b** | **`FUERA DE ALCANCE`**: `Familia7RAM` formaliza `BethKripkeModel` monoagente (`rel : World → World → Prop`), sin operadores multiagente `K_a, K_b`. |

### `C9` — Examen sorpresa condicional (`E → S_cond`, sin exigir `E`)

Definición común: `S_cond := ∀ d, E_d → ¬K_d(E → E_d)` (donde `E` es existencia única del examen) y `AnuncioCond := E → S_cond` (análogo a Marcoci 2010, p. 10 Ej. 2; Sorensen 1988, p. 337; Williamson 2000, p. 144), comprobando compatibilidad con que ocurra un examen (`E`) salvo en los sistemas que refutan `E` desde `AnuncioCond`.

| Formalismo | Fórmula exacta a evaluar / motivo si está fuera de alcance |
|---|---|
| **M1** | `E_exacto w0 ∧ AnuncioCond w0 ∧ K_0 AnuncioCond w0` (y choque general `Bateria_C9_choque_nucleo`: `K_0 AnuncioCond + Obs + Ret + KK + T → ¬E_exacto`). Evaluado sobre `m_F2Q N`, `m_semana N` (`F2-BC`/`F3-WS`) y `m_margen N` (`F5-KK`). |
| **M1-Plaus** | `E_exacto 0 ∧ AnuncioCond_K 0 ∧ B_0 AnuncioCond_K 0` en `m_F3KB_dos_niveles N` (`N ≥ 2`). |
| **M2** | `F1-FB`: `diag_FB_cond N S ⊢ S → ¬E_unico_f N`. `F1-KM`: `diag_D3_cond ⊢ D3 → ¬(M ⊻ T)`. `F1-HM`: en `evalHM`, `I4_HM` consistente tanto con `¬I1_HM` como con `I1_HM ∧ E_f d` (`d < N - 1`). `F6-KR`: `diag_KR_cond` (antecedente `E_unico_f N`) satisfecho en `V_KR_bloqueo` junto con `S`, `Con_TS S` y `E_f d` (`d < N - 1`). |
| **M3a** | `paso_PAL_cond` sobre `Fin (N + 1)` (`N` = sin examen): conserva `{0..N−2, N}` y elimina `N − 1` (`E` compatible con la actualización). |
| **M3b** | Núcleo perfecto condicional `dInf baseMixto3 E` con `E := fun x => x.val < 2` (`E ⊊ Fin 3`): `∀ x, dInf baseMixto3 E x ↔ E x`. |
| **M4a** | `m_S5_R N` con `sigma_cond r := isDay r → sigma_S5 (m_S5_R N) r`: `Dia (sigma_cond) w ∧ ∀ d < N - 1, sigma_cond d`. |
| **M4b** | `M_SEP3_cond` (árbol con 4 hojas `d1, d2, d3, d_none`): satisfacibilidad de `anuncio_RAM_cond ∧ ⟨p_1⟩⊤` (sin `Classical.choice`). |

### `C10a` — Garantía externa de retención de Chihara (`Ret_global: r < t → K_r φ → K_t φ`)

| Formalismo | Fórmula exacta a evaluar / motivo si está fuera de alcance |
|---|---|
| **M1** | Consistencia de `K_0 Anuncio` junto con `Ret_global` (además de `Obs_global`, `T_global`/`D_global`, `KK_global`) bajo las propiedades propias de la variante (`F2-Q`: `¬K_0 Anuncio` ya sin perder `Ret`; `F2-BC`/`F3-WS`: `F3WS_coste_chihara_C10a`; `F5-KK`: `F5KK_modelo_N_ge_3` tiene `Ret_global` y `T_global` sin `KK_global`). |
| **M1-Plaus** | `(m_F3KB_dos_niveles N).aModeloK.Ret_global ∧ (m_F3KB_dos_niveles N).aModeloB.Ret_global ∧ (m_F3KB_dos_niveles N).aModeloB.K ⟨N-1,_⟩ (E ⟨N-1,_⟩) ⟨N-1,_⟩` (contraste con `m_F3KB_derrota N`, donde `Ret_global` sobre `B` falla y aparece pérdida/derrota de creencia). |
| **M3a** | `m_PAL` tiene `Ret_global` en el puente `F4PAL_puente_Nucleo`; evaluar si el anuncio sobrevive bajo `Ret_global` + `Obs_global` + `T_global` + `KK_global` (colapsa por `F3WS_coste_chihara_C10a` / `choque_general_T`). |
| **M2** | **`FUERA DE ALCANCE`**: el predicado único `Pr` (y los índices `ks, km` de `D3` sin axioma de retención general sobre `φ`) no incluye operadores epistémicos temporalmente indexados `K_r, K_t` para formular `Ret_global`. |
| **M3b** | **`FUERA DE ALCANCE`**: `Familia4TOP` usa una única topología estática `(X, T)` sin índices temporales `K_r, K_t` ni relación de retención. |
| **M4a** | **`FUERA DE ALCANCE`**: `Familia6DZ` es estático/sincrónico (`AxSys N` / `ModeloS5DZ`), sin operadores temporales `K_r, K_t` para formular `Ret_global`. |
| **M4b** | **`FUERA DE ALCANCE`**: `Familia7RAM` formaliza `CEPAL` monoagente con un único operador `K` (sin índices temporales `K_r, K_t` para formular `Ret_global`). |

### `C10b` — Topología evidencial infinita (`Infinite Surprise` rango 3 + espacio infinito sin puntos aislados `d_∞ = X`)

| Formalismo | Fórmula exacta a evaluar / motivo si está fuera de alcance |
|---|---|
| **M3b** | Conjunción de `F4TOP_infinite_surprise_rango3` (`PtInf`: rango 3 y `d_∞ = ∅`, con nota de posible errata de la fórmula impresa p. 39 en `F4TOP_A_KR_literal_rango2`) y `F4TOP_sin_aislados_nucleo_total` (instanciado en `baseCofinitaNat` y `ℚ`, `d_∞ = X ≠ ∅`). |
| **M1** | **`FUERA DE ALCANCE`**: horizonte temporal finito `Fin N` sin base topológica evidencial ni derivada de Cantor `d_∞`. |
| **M1-Plaus** | **`FUERA DE ALCANCE`**: horizonte temporal finito `Fin N` y plausibilidad sobre `Nat`, sin base topológica evidencial ni `d_∞`. |
| **M2** | **`FUERA DE ALCANCE`**: sintaxis modal finitaria (`Form ι`) sin espacios topológicos evidenciales infinitos ni derivada de Cantor `d_∞`. |
| **M3a** | **`FUERA DE ALCANCE`**: modelos `S5` discretos finitos `Fin N` sin base topológica infinita ni `d_∞` (la extensión infinita corresponde a `F4-TOP`). |
| **M4a** | **`FUERA DE ALCANCE`**: universo finito `Run N = Fin (N + 1)` sin base topológica evidencial ni `d_∞`. |
| **M4b** | **`FUERA DE ALCANCE`**: aunque `M_inf` usa un árbol de Beth infinito, `Familia7RAM` carece de base topológica evidencial y derivada de Cantor `d_∞` para formular `Infinite Surprise` y espacios sin puntos aislados. |

---

## 3. Enmiendas fechadas posteriores a la congelación (Paso 1 → Paso 2)

- **`2026-12-22` — Modelos testigo de `C9` en `M1` y `M1-Plaus`:** en `m_semana N` y `m_F3KB_dos_niveles N`, la fórmula condicional `AnuncioCond` resulta **falsa** en el último día `N − 1` porque el mundo sin examen (`wnone`) refuta `E_exacto` y por ello `K_{N−1}(E_exacto → E_{N−1})` se vuelve verdadero en la víspera del último día. Por tanto, en `Bateria.lean` se sustituyen únicamente los modelos testigo de `C9` por `m_semana_cond N` (`N ≥ 3`, donde `R 0` visita `{0..N−2, N}`) y `m_F3KB_derrota N` (`N ≥ 2`, donde `rank 0 = {0..N−2}`), manteniendo **intacta** la definición común `S_cond` / `AnuncioCond` (`Marcoci 2010, p. 10 Ej. 2`).
- **`2026-12-22` — Alcance de `C10a` en `M3a` (`F4-PAL`):** en simetría con `F2-Q`, `C10a` evalúa si el propio mecanismo de actualización única `m_PAL (paso_PAL (X_inicial N))` (`N ≥ 2`) conserva `Ret_global` (`F4PAL_puente_Nucleo` + `F4PAL_consistente_e_informativo_ge2`), evitando duplicar el fallo de `C5` ya declarado (`¬[SURPRISE]SURPRISE`).

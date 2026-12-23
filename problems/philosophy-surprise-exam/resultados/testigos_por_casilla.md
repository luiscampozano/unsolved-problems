# F9b — Modelos testigo por casilla (`16 × 11`, hallazgo `H7`)

- **Fecha (Ecuador, UTC−5):** `2026-12-22`.
- **Fuente:** `resultados/matriz_principal.json` (`16 × 11 = 176` casillas, `88 P / 25 FD / 26 F! / 37 FA`) y `lean/SurpriseExam/DiagnosticoF9b.lean` (`DiagF9b_F3MIX_derrota_C1_a_C5`, `177/177` teoremas verificados en Lean 4).
- **Propósito:** responder al hallazgo `H7` de `review/claude_review.md` declarando exactamente **qué modelo testigo** respalda cada casilla `PASA`, si una misma familia paramétrica cubre `C1–C5` y `C1–C9`, y qué ocurre al probar `m_F3KB_derrota N` en `C1–C5`.

## 1. Tabla `16 × 11` de modelos testigo

*(Convención: `FD` = fallo por diseño, `F!` = fallo descubierto, `FA` = fuera de alcance. Para las casillas `PASA` se nombra el testigo exacto de Lean 4.)*

| Variante | `C1` | `C2` | `C3` | `C4` | `C5` | `C6` (`N=1`) | `C7` (baraja) | `C8` (2 agentes) | `C9` (cond.) | `C10a` (`Ret`) | `C10b` (`d_∞`) | ¿Mismo testigo `C1–C5`? | ¿Mismo testigo `C1–C9`? |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `F1-KM-D3` | FD | FD | FD | `rR1KT + diag_D3` | FD | FA | F! | FA | F! | FA | FA | No aplica (incons.) | No aplica |
| `F1-KM-D5` | FD | FD | FD | FD | FD | FD | FA | FA | FA | FA | FA | No aplica (incons.) | No aplica |
| `F1-FB` | FD | FD | FD | `rR1KT + diag_FB` | FD | FD | F! | FA | F! | FA | FA | No aplica (incons.) | No aplica |
| `F1-HM` | `I4'` (`∀ N ≥ 2`) | `I4'` (`∀ N ≥ 2`) | `I4'` (`∀ N ≥ 2`) | `evalHM` (`S5` univ.) | F! | F! | `I4'` (`∀ N ≥ 2`) | FA | `I4'` cond. (`∀ N ≥ 2`) | FA | FA | Sí (`I4'` / `evalHM`) | No (`C5, C6` F!; `C8` FA) |
| `F2-Q` | `m_F2Q N` | `m_F2Q N` | F! *(ver nota)* | `m_F2Q N` | FD | `m_F2Q 1` | baraja `Fin N` | `Modelo2A` (`KT`) | `m_F2Q N` | `m_F2Q N` | FA | No (`C3` F!, `C5` FD) | No (`C7` baraja, `C8` `Modelo2A`) |
| `F2-B` | `m_semana N` | `m_semana N` | `m_semana N` | `m_semana N` | `m_semana N` | F! | baraja `Fin N` (`N ≥ 3`) | F! | `m_semana_cond N` (`N ≥ 3`) | F! | FA | **Sí** (`m_semana N`, `N ≥ 2`) | No (`C7` baraja, `C9` `m_semana_cond`) |
| `F2-C` | `m_chow_fuerte` (`Fin 3`) | `m_chow_fuerte` | `m_chow_fuerte` | `m_chow_fuerte` | `m_chow_fuerte` | F! | F! | `m_chow_fuerte` | F! | FA | FA | **Sí** (`m_chow_fuerte`) | No (`C6, C7, C9` F!) |
| `F3-WS` | `m_semana N` | `m_semana N` | `m_semana N` | `m_semana N` | `m_semana N` | F! | baraja `Fin N` (`N ≥ 3`) | F! | `m_semana_cond N` (`N ≥ 3`) | FD | FA | **Sí** (`m_semana N`, `N ≥ 2`) | No (`C7` baraja, `C9` `m_semana_cond`) |
| `F3-BS` | FD | FD | `m_BS_lineal N` (`B_0`) | `ModeloPlaus` (`K`) | FD | FD | FD | F! | F! | FA | FA | No aplica (incons.) | No aplica |
| `F3-MIX` | `m_F3KB_dos_niveles N` | `m_F3KB_dos_niveles N` | `m_F3KB_dos_niveles N` | `ModeloPlaus` (`K`) | `m_F3KB_dos_niveles N` | `m_F3KB_dos_niveles 1` | plaus. `Fin N` (`N ≥ 2`) | `ModeloPlaus` 2 ag. | `m_F3KB_derrota N` (`N ≥ 2`) | `m_F3KB_dos_niveles N` | FA | **Sí** (`dos_niveles N` y también `derrota N` para `N ≥ 2`) | **No** (`C7` `Fin N`, `C8` 2 ag., `C9` `derrota N`) |
| `F4-PAL` | `X_inicial/paso_PAL` (`N ≥ 2`) | `X_inicial/paso_PAL` | `X_inicial/paso_PAL` | `m_PAL A` (`S5`) | FD | F! | `X_inicial/paso_PAL` (`N ≥ 2`) | FA | `paso_PAL_cond` (`Fin (N+1)`) | `paso_PAL (X_inicial N)` | FA | No (`C5` FD) | No (`C9` `paso_PAL_cond`) |
| `F4-TOP` | `baseIndiscreto2` / `baseCofinitaNat` | ídem (`sin aislados`) | `baseMixto3'` (`Fin 3`) | `intT` sobre `BaseFuerte X` | `baseMixto3'` / `BaseFuerte X` | F! | F! | FA | `E={0,1}` en `baseMixto3'` | FA | `PtInf`, `cofinita`, `ℚ` | **No** (`C1–C2` sin aislados; `C3/C5` `baseMixto3'`) | **No** (múltiples espacios; en `baseDias N`, `d_∞ = ∅`) |
| `F5-KK` | `m_margen N` (`N ≥ 3`) | `m_margen N` | `m_margen N` | `m_margen N` (`N ≥ 1`) | `m_margen N` | F! | `m_margen N` (`Fin N`) | F! | `m_margen N` (`N ≥ 3`) | `m_margen N` (`N ≥ 3`) | FA | **Sí** (`m_margen N`, `N ≥ 3`) | **Sí en `C1–C5, C7, C9, C10a`** (`C6, C8` F!) |
| `F6-KR` | `diag_KR` (`Rel_GL2`) | `V_KR_bloqueo N d` | Deriv. `GL` + hip. extra (`P*`) | FD | `V_KR_bloqueo N d` | F! | `V_KR_bloqueo N d` | FA | `V_KR_bloqueo N d` | FA | FA | **No** (`C3` derivación sintáctica condicionada) | **No** (`C3` sintáctico; `C6` F!) |
| `F6-DZ` | `m_S5_R N` (`◇σ`) | `m_S5_R N` | F! | `ModeloS5DZ` (`Box`) | `m_S5_R N` | `m_S5_R 1` (`◇σ`) | `m_S5_D N` (`Fin N`) | FA | `m_S5_R N` (`sigma_cond`) | FA | FA | No (`C3` F!) | No (`C7` `m_S5_D N`) |
| `F7-RAM` | `M_SEP3` (3 hojas) | `M_SEP3` | `M_antes_RAM` | FD | `M_SEP3` | F! | F! | FA | `M_SEP3_cond` (4 hojas) | FA | FA | No (`C3` `M_antes_RAM`, `C4` FD) | No (`C3`, `C9` distintos) |

*(Nota sobre `F2-Q / C3`: el testigo de `F!` es `m_F2Q N` por regla congelada `traduccion_operativa.md` l. 58; `mQ2_F9b` en `DiagF9b_F2Q_mQ2_reduce` muestra un modelo distinto donde `R 0` descarta `1` manteniendo `R 0 0 2`.)*

## 2. Resultado de `H7`: ¿un solo testigo `m_F3KB_derrota N` pasa `C1–C5` y `C9`?

El teorema **`SurpriseExam.DiagnosticoF9b.DiagF9b_F3MIX_derrota_C1_a_C5`** (`∀ N ≥ 2`, `177/177` teoremas, solo axiomas estándar `[propext, Classical.choice, Quot.sound]`) comprueba en Lean 4:

- **SÍ pasa `C1–C5` (además de `C9`) para todo `N ≥ 2`:**
  - `C1` y `C2`: en todo día `d < N`, `E_exacto wd ∧ S_K wd ∧ B_0 Anuncio_K wd`.
  - `C3`: `R_B 0` conserva el día `0` y descarta `wnone = N` (y `N − 1`).
  - `C4` (sobre `K`): `T_global ∧ KK_global ∧ Obs_global ∧ Ret_global` (`F3KB_K_es_S5_Obs_Ret`).
  - `C5`: en todo día `d < N`, `B_0 (B_0 Anuncio_K) wd` (y además en la víspera del último día pierde `B_{N−1} E_{N−1}`, evitando el coste de `m_F3KB_dos_niveles N`).
- **NO resuelve `H7` por completo ni salva a `F3-MIX`:**
  - **Falla `C6` (`N = 1`):** en `m_F3KB_derrota 1`, `rank` es constante `= 1`, así que `wnone = 1` sigue accesible y **`¬B_0 Anuncio_K`**.
  - **Falla `Ret_B`:** `¬(m_F3KB_derrota N).aModeloB.Ret_global` para todo `N ≥ 2` (por `Bateria_F3KB_C10a_retencion_y_derrota`).
  - **Mantiene `S_K` trivial (`H1`):** por `DiagF9b_F3MIX_anuncioK_es_E_exacto`, también en `m_F3KB_derrota N` vale `Anuncio_K w ↔ E_exacto w`.

**Conclusión de `H7`:** en `matriz_principal`, `F3-MIX` sí mezcla modelos testigo (`dos_niveles` para `C1–C6, C10a`, `derrota` para `C9`, `Fin N` para `C7`, 2 agentes para `C8`); aunque `derrota` sí unifica `C1–C5` y `C9` para `N ≥ 2`, **no** unifica `C6` (`N = 1`) ni `Ret_B` ni elimina la trivialidad de `S_K`. Asimismo, `F4-TOP`, `F2-B`, `F3-WS`, `F6-KR`, `F6-DZ` y `F7-RAM` también cambian de testigo entre distintas pruebas `C`.

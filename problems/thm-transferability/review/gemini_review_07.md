# Revisión independiente: Fórmula general + factor de corrección por planta (`07_general_plus_correction`)

- **Repositorio:** `https://github.com/luiscampozano/unsolved-problems` (`problems/thm-transferability/`)
- **Archivos revisados:** `CORRECTION.md`, `scripts/07_general_plus_correction.py`, `results/07_general_plus_correction.json`
- **Fecha de auditoría:** 2 dic. 2026
- **Veredicto:** **CORRECTO CON OBSERVACIONES**

---

## Resumen ejecutivo

El resultado principal se sostiene: no existen fugas de información entre la empresa evaluada (ni su muestra de prueba) y la fórmula general, los componentes de varianza o el factor de corrección. El estimador contraído (BLUP) y su varianza predictiva `v_sh` son matemáticamente correctos, y la reducción del error (~20–32 % al azar; ~20–23 % en la variante cronológica con $k=4$) sobrevive al cambio de semilla, a `NMIN = 4` y `6`, y a la exclusión del valor atípico `F ≈ 0,03`.

No obstante, se identificaron **tres observaciones relevantes** (una de gravedad alta y dos medias) y tres detalles menores que deben corregirse o matizarse en `CORRECTION.md` y en el script:
1. **Error de signo en `v_nv`** (`scripts/07_general_plus_correction.py:108`), que infla artificialmente el sesgo y el RMSE del comparador ingenuo en $k=1$.
2. **Mezcla de niveles empresa vs. planta**: el código agrupa por empresa (`ICRPWSID`), no por planta (`ICRWTPID`), pese a denominar el factor `F_planta`. Esto genera empates de `SAMP_PER` en 35 de las 60 empresas evaluadas.
3. **Sobreestimación leve en `CORRECTION.md`** sobre $k=3$: al excluir el valor atípico `F ≈ 0,03` o usar `NMIN = 6`, la variante cronológica en $k=3$ pierde significancia estadística (su IC 95 % cruza cero).

---

## 1. Reproducción desde cero

Se ejecutó el flujo completo desde cero sobre la base pública **EPA DBP ICR Auxiliary 1** (`scripts/00_download_and_export.sh` → `scripts/01_ingest_icr.py` → `scripts/07_general_plus_correction.py`).

### Coincidencia exacta (métricas deterministas)
- `n_samples_total`: `597`
- `n_utilities_total`: `108`
- `n_utilities_eval`: `60`
- `n_test_samples`: `476` (azar) y `236` (cronológico)
- `general_formula_all_data`: `c0 = 0.985507`, `s2_within = 0.078120`, `s2_between = 0.217963`, `lambda = 0.358410`
- `lambda_range_louo`: `[0.320760, 0.780234]`
- `utility_factor_F_shrunk_all_samples`: `p10 = 0.6852`, `median = 1.0502`, `p90 = 1.6419`, `min = 0.03286`, `max = 2.0482`
- `by_k["0"].rmse_shrunk`: `21.6667` µg/L (`bias_shrunk = +2.3250` µg/L)
- `chronological_first_k_predict_later.rmse_by_k`: `20.3654`, `18.3594`, `17.2702`, `16.5355`, `15.5908` µg/L ($k=0..4$)

### Diferencias menores (componentes estocásticos)
Aunque `SEED = 20261202` es fijo, `counts[counts >= NMIN]` presenta múltiples empates (22 empresas con 6 muestras, 14 con 5, etc.). El orden de desempate de `value_counts()` / `mdb-export` cambia el orden de `eval_utils` y, con ello, las extracciones del generador aleatorio `rng`:

| $k$ | RMSE contraído (JSON repo) | RMSE contraído (reproducido) | Cambio % (JSON repo) | Cambio % (reproducido) |
| --- | --- | --- | --- | --- |
| 0 | 21,67 | 21,67 | — | — |
| 1 | 16,81 | 16,56 | −21,29 % | −22,86 % |
| 2 | 15,46 | 15,47 | −27,68 % | −27,97 % |
| 3 | 14,86 | 14,90 | −30,49 % | −30,65 % |
| 4 | 14,61 | 14,60 | −31,68 % | −32,07 % |

---

## 2. Auditoría de fugas de información

Revisión línea por línea de `scripts/07_general_plus_correction.py`:
- **Fórmula general, $s^2$ y $\lambda$ (`líneas 80–83`)**: `m = (s["ICRPWSID"] == u).to_numpy()` excluye todas las muestras de la empresa `u` antes de ajustar `LinearRegression` (`X[~m], y[~m]`) y antes de estimar `s2e`, `s2u` y `lam`. Sin fuga.
- **Calibración al azar (`líneas 98–104`)**: `others = np.delete(np.arange(len(idx)), jpos)` garantiza que la muestra de prueba `jpos` nunca forma parte de `cal`. Sin fuga.
- **Variante cronológica (`líneas 89–95`)**: `test_c = order[KMAX:]` evalúa únicamente las muestras de la posición 5.ª en adelante, mientras que `rk = r_u[order[:k]]` usa a lo sumo las primeras 4 ($k \le 4$). Conjuntos disjuntos.
- **Factor descriptivo (`líneas 88, 97`)**: `b_all` usa todas las muestras de `u`, pero se almacena exclusivamente en `factors` para reportar percentiles en el resumen final, nunca para predecir.

---

## 3. Revisión estadística

- **ANOVA de componentes de varianza (`líneas 56–68`)**: las sumas de cuadrados (`ssw`, `ssb`), grados de libertad y `n0` implementan exactamente el estimador ANOVA desbalanceado de efectos aleatorios. Al filtrar `sizes >= 2` descarta 12 empresas con una sola muestra; incluyéndolas, $\lambda$ cambia de forma despreciable (`0.3622` vs. `0.3584`).
- **Varianza predictiva del estimador contraído `v_sh` (`líneas 94, 106`)**: $s_e^2 + s_e^2 / (k + \lambda)$ es exacta como varianza predictiva posterior bajo normalidad en escala logarítmica.
- **Error de signo en `v_nv` (`línea 108`)**:
  - El código usa `v_nv = s2e + (s2e / k if k else s2u)`.
  - Al ser $\bar{r}_k \sim \mathcal{N}(u_j, s_e^2/k)$ un estimador frecuentista insesgado de $u_j$ (no una media posterior), su exponencial cumple $\mathbb{E}[\exp(\bar{r}_k)] = \exp(u_j + s_e^2/(2k))$. Para obtener una predicción insesgada en µg/L debe **restarse** $s_e^2/k$: `v_nv = s2e - s2e / k`.
  - Con la fórmula actual, el promedio simple en $k=1$ queda inflado artificialmente: RMSE `19,57` µg/L y sesgo `+3,46` µg/L. Corrigiendo el signo, el sesgo cae a `-0,06` µg/L y el RMSE a **`18,41` µg/L** (aunque el estimador contraído de `16,56–16,81` µg/L sigue superándolo).
- **Sesgo de `pred_shrunk`**: `+2,32` µg/L en $k=0$ y `+0,37` µg/L en $k=4$ es razonable. Más del 60 % del sesgo inicial proviene de la empresa atípica `IL0195300960916082928` (`F = 0,0329`, 5 muestras con `TTHM_SDS` entre `1,1` y `2,3` µg/L pese a `TOC = 1,1–2,0` mg/L y `Cl2 = 5,0–5,3` mg/L); al excluirla, el sesgo en $k=0$ baja a `+0,87` µg/L.
- **Bootstrap por empresa (`líneas 128–146`)**: remuestrea empresas completas (`ICRPWSID`) con reemplazo y recalcula $\sqrt{\sum \text{SSE} / \sum n}$, preservando la correlación intra-empresa y el tamaño desigual de conglomerados. Detalle menor: `change_vs_k0_shrunk_pct` (`línea 144`) reporta la media del bootstrap (`-21,29 %` en $k=1$) en lugar del cambio puntual de la muestra (`-22,42 %`).

---

## 4. Revisión de la variante cronológica

- **Consistencia del conjunto de prueba (`línea 90`)**: `test_c = order[KMAX:]` asegura exactamente las mismas 236 muestras de prueba para todo $k = 0..4$.
- **Ordenación por `SAMP_PER` (`línea 89`)**: `SAMP_PER` es `int64` (`1..18`), por lo que la ordenación numérica es correcta.
- **Empates por múltiples plantas**: de las 60 empresas evaluadas (`NMIN >= 5`), **35 tienen más de una planta** (`ICRWTPID`, hasta 5 plantas) y presentan valores de `SAMP_PER` duplicados. En esos casos, `order[:k]` y `order[4:]` pueden separar muestras del **mismo período** entre distintas plantas según el orden de filas del CSV, en lugar de representar una separación estrictamente temporal dentro de una misma planta.

---

## 5. Pruebas de robustez

| Escenario | Empresas / Test (azar / crono) | k=0 RMSE | k=1 RMSE (cambio, IC 95 %) | k=3 RMSE (cambio, IC 95 %) | k=4 RMSE (cambio, IC 95 %) |
| --- | --- | --- | --- | --- | --- |
| **Base (reproducción)** | 60 / 476 / 236 | 21,67 | 16,56 (−22,9 %) | 14,90 (−30,7 %) | 14,60 (−32,1 %) |
| **(a) Sin outlier `F=0,03` (azar)** | 59 / 471 | 19,79 | 16,00 (−19,2 %; −30,1 a −6,6) | 14,40 (−27,2 %; −39,3 a −13,5) | 14,15 (−28,5 %; −40,6 a −15,1) |
| **(a) Sin outlier `F=0,03` (crono)** | 59 / 235 | 18,73 | 17,28 (−7,8 %; −22,0 a +7,9) | 15,91 (−15,1 %; −29,5 a +1,1) | 14,96 (−20,1 %; −33,8 a −3,7) |
| **(b) Semilla `12345` (azar)** | 60 / 476 | 21,67 | 16,74 | 14,98 | 14,59 |
| **(b) Semilla `99999` (azar)** | 60 / 476 | 21,67 | 16,67 | 14,97 | 14,65 |
| **(c) `NMIN = 4`, `KMAX = 3` (azar)** | 71 / 520 | 21,47 | 16,66 (−22,4 %; −36,2 a −6,9) | 14,87 (−30,8 %; −43,7 a −16,2) | — |
| **(c) `NMIN = 4`, `KMAX = 3` (crono)** | 71 / 307 | 21,99 | 19,18 (−12,8 %; −28,4 a +3,9) | 16,82 (−23,5 %; −37,2 a −7,0) | — |
| **(c) `NMIN = 6`, `KMAX = 4` (azar)** | 46 / 406 | 19,74 | 16,98 (−14,0 %; −26,6 a +2,1) | 15,23 (−22,9 %; −34,9 a −7,6) | 14,93 (−24,4 %; −36,3 a −9,3) |
| **(c) `NMIN = 6`, `KMAX = 4` (crono)** | 46 / 222 | 19,76 | 18,71 (−5,3 %; −20,3 a +13,3) | 16,72 (−15,4 %; −29,3 a +1,5) | 15,77 (−20,2 %; −32,9 a −3,4) |

*(Nota: con `NMIN = 4` y `KMAX = 4`, el script original falla con `ValueError` en `rng.choice(others, 4)` porque solo hay 3 muestras restantes; se probó con `KMAX = 3`.)*

---

## 6. Lista de problemas encontrados

| Archivo | Línea | Gravedad | Descripción |
| --- | --- | --- | --- |
| `scripts/07_general_plus_correction.py` | 108 | **Alta** | `v_nv = s2e + s2e / k` tiene signo invertido; debe ser `s2e - s2e / k`. Infla el RMSE del promedio simple en $k=1$ (`19,57` vs. `18,41` µg/L) y su sesgo (`+3,46` vs. `-0,06`). |
| `scripts/07_general_plus_correction.py` y `CORRECTION.md` | 80, 89 (`py`) / 1, 24 (`md`) | **Media** | Agrupa por empresa (`ICRPWSID`) y no por planta (`ICRWTPID`), pese a llamarlo `F_planta`. 35/60 empresas tienen varias plantas, generando empates de `SAMP_PER` en la variante cronológica. |
| `CORRECTION.md` | 58, 61 | **Media** | Sobrestima levemente la robustez de $k=3$: al excluir `F ≈ 0,03` o usar `NMIN = 6`, la mejora cronológica en $k=3$ cae a ~15 % y su IC 95 % cruza 0 (`[-29,5 %, +1,1 %]` y `[-29,3 %, +1,5 %]`). Solo $k=4$ mantiene significancia clara (~20 %). |
| `scripts/07_general_plus_correction.py` | 37, 102 | **Baja** | Cambiar `NMIN = 4` sin ajustar `KMAX = 3` provoca `ValueError` en `rng.choice(others, k, replace=False)`. |
| `scripts/07_general_plus_correction.py` | 75, 144 | **Baja** | `value_counts()` sin desempate determinista impide la reproducibilidad bit a bit entre entornos; `change_vs_k0_shrunk_pct` reporta la media bootstrap en lugar del cambio puntual. |
| `CORRECTION.md` | 19 | **Baja** | La leyenda de unidades omite aclarar el desplazamiento `+0,01` en `Br` (presente en la fórmula) y no especifica que la agrupación real es por empresa (`ICRPWSID`). |

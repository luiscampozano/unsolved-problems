# Revisión independiente v2: corrección por planta (07_general_plus_correction)

- **Repositorio:** `https://github.com/luiscampozano/unsolved-problems` (`problems/thm-transferability/`)
- **Commit revisado:** `55142e566f1bc43cec543868db58bb61629f4127` (`main`)
- **Archivos revisados:** `CORRECTION.md`, `scripts/07_general_plus_correction.py`, `results/07_general_plus_correction.json`, `review/gemini_review_07.md`
- **Fecha de auditoría:** 2 dic. 2026
- **Veredicto:** **CORRECTO**

## Resumen ejecutivo

Todas las observaciones críticas y medias de la v1 quedaron resueltas correctamente en la v2. La ejecución desde cero (`00_download_and_export.sh` → `01_ingest_icr.py` → `07_general_plus_correction.py`) reproduce **bit a bit** el archivo `results/07_general_plus_correction.json` en todas sus métricas y variantes.

No se detectaron fugas de información entre plantas hermanas de la misma empresa ni entre calibración y prueba. La separación por planta (`ICRPWSID|ICRWTPID`) elimina por completo los empates de `SAMP_PER` en las 61 plantas evaluadas y confirma que la corrección con 3 muestras propias reduce el RMSE en ~28 % (calibración al azar) y ~42 % (calibración cronológica), manteniéndose estadísticamente significativa en todas las variantes por planta, con otras semillas y restringiendo el análisis solo a agua superficial (`SW`). Solo se detectaron 4 diferencias mínimas de redondeo (±1 punto porcentual) en `CORRECTION.md`.

## 1. Reproducción

| Cifra | JSON (`main`) | Reproducida | Coincide |
| --- | --- | --- | --- |
| `n_samples_total` / `n_utilities_total` / `n_plants_total` | `597` / `108` / `162` | `597` / `108` / `162` | Sí |
| `general_formula_all_data` (`c0`, 7 exponentes) | `0.9855067286869188`, `0.3766856...` | Idéntica (16 decimales) | Sí |
| `s2_within_plant` / `s2_between_plant` / `lambda` | `0.06994242` / `0.22563455` / `0.30998099` | `0.06994242` / `0.22563455` / `0.30998099` | Sí |
| `main_plant_nmin5` (`n_units_eval` / `n_utilities_eval`) | `61` / `43` | `61` / `43` | Sí |
| `main_plant_nmin5` azar `k=0..4` (`rmse_sh`) | `18.6242, 14.5283, 13.8276, 13.3939, 13.0260` | `18.6242, 14.5283, 13.8276, 13.3939, 13.0260` | Sí |
| `main_plant_nmin5` azar `k=1` (`rmse_nv` / `bias_nv`) | `15.9707` / `0.2475` | `15.9707` / `0.2475` | Sí |
| `main_plant_nmin5` crono `k=0..4` (`rmse_sh`) | `18.9309, 12.6766, 11.6442, 10.9919, 10.9517` | `18.9309, 12.6766, 11.6442, 10.9919, 10.9517` | Sí |
| Resto de variantes (`plant_no_outlier`, `plant_nmin4`, `plant_nmin6`, `utility_nmin5`, `utility_no_outlier`) | 834 líneas JSON | Idénticas (solo difiere salto de línea final) | Sí |

## 2. Estado de las observaciones de la v1

| Observación v1 | Estado | Comentario |
| --- | --- | --- |
| 1. Signo invertido en `v_nv` (`scripts/07_general_plus_correction.py:108`) | **RESUELTA** | Corregido en la línea 116: `v_nv = s2e - s2e / k`. El sesgo del promedio simple en $k=1$ baja de `+3,46` a `+0,25` µg/L (planta) y `-0,04` µg/L (empresa). |
| 2. Factor por empresa aunque se llame "por planta" | **RESUELTA** | `unit` usa `ICRPWSID\|ICRWTPID` (`línea 80`), excluyendo toda la empresa `ICRPWSID` al ajustar (`línea 90`). Las 61 plantas evaluadas tienen `0` duplicados de `SAMP_PER`. |
| 3. Sobreestimación de `k=3` cronológico en `CORRECTION.md` | **RESUELTA** | `CORRECTION.md` ahora distingue ambos niveles: reporta que a nivel empresa sin el atípico $k=3$ cruza cero (`-15 %`, IC `-30 a +1`), mientras que a nivel planta $k=3$ es significativo en las 4 variantes. |
| 4. `NMIN = 4` fallaba con `KMAX = 4` | **RESUELTA** | `run()` recibe `kmax` explícito (`línea 77`); `plant_nmin4` usa `kmax = 3` (`línea 173`). |
| 5. Orden no determinista y cambio reportado como media bootstrap | **RESUELTA** | `eval_units = sorted(...)` (`línea 83`), `sort_values(["SAMP_PER", "EVENT_ID"], kind="stable")` (`línea 95`), y cambio porcentual puntual `(rk - r0) / r0 * 100` (`línea 147`). |
| 6. Leyenda incompleta (`Br + 0,01` y nivel de agrupación) | **RESUELTA** | Aclarado explícitamente en `CORRECTION.md` (`líneas 20–21` y `39`). |

## 3. Auditoría de fugas

- **Exclusión de plantas hermanas (`líneas 88–92`)**: para cada planta evaluada `u`, se identifica su empresa `pws = s.loc[mu, "ICRPWSID"].iloc[0]` y se define `m = (s["ICRPWSID"] == pws).to_numpy()`. Tanto `LinearRegression().fit(X[~m], y[~m])` como `var_components(..., s.loc[~m, "UNIT"].to_numpy())` excluyen **todas** las plantas de `pws`. Ninguna planta hermana entra en la fórmula general, en $s^2$ ni en $\lambda$.
- **Calibración al azar (`líneas 106–112`)**: `others = np.delete(np.arange(len(idx)), jpos)` garantiza que la muestra de prueba `jpos` nunca forma parte de `cal`.
- **Variante cronológica (`líneas 95–105`)**: `sub = s[mu].sort_values(["SAMP_PER", "EVENT_ID"], kind="stable")`. Verificamos en los datos que **0 de las 61 plantas evaluadas** tienen `SAMP_PER` duplicados, por lo que `r_u[:k]` ($k \le 4$) y `range(kmax, len(idx))` (posición 5.ª en adelante) están estrictamente separados en el tiempo dentro de cada planta.

## 4. Revisión estadística

- **Agrupación de $\lambda$ y $s^2$ (`líneas 92, 168–169`)**: cuando `level == "plant"`, `var_components` agrupa por `UNIT` (`ICRPWSID|ICRWTPID`) tanto en el entrenamiento LOUO (`~m`) como en el cálculo global (`s2e_all = 0.06994`, `s2u_all = 0.22563`, `lambda = 0.30998`).
- **Retransformación log-normal (`líneas 114, 116`)**: `v_sh = s2e + s2e / (k + lam)` (varianza predictiva posterior) y `v_nv = s2e - s2e / k` (corrección frecuentista del promedio simple) son exactas. En `main_plant_nmin5`, `bias_nv` se mantiene cercano a cero (`+0,25` a `+0,34` µg/L) y `bias_sh` converge de `+2,79` ($k=0$) a `+0,64` µg/L ($k=4$).
- **Bootstrap por planta (`líneas 135–140`)**: remuestrea las 61 plantas con reemplazo (`43` empresas). Aunque plantas de una misma empresa podrían compartir cierta correlación residual, los residuos de la fórmula general ya son fuera de empresa y la unidad de inferencia declarada es la planta.

## 5. Verificación de CORRECTION.md

Todas las cifras de la fórmula (`2,68 = e^0,986`, 7 exponentes, `s²_dentro = 0,070`, `s²_entre = 0,226`, `λ = 0,31`, rangos de `λ` `[0,27..0,32]` y `[0,58..0,85]`, `F` `0,69..1,54`) coinciden con `results/07_general_plus_correction.json`. En las tablas A, B y C hay 4 diferencias menores de redondeo (1 punto porcentual):

| Sección en `CORRECTION.md` | Valor en `CORRECTION.md` | Valor exacto en JSON | Coincide (redondeo estándar) |
| --- | --- | --- | --- |
| Tabla A, `k=2` cambio promedio simple IC sup. | `−6` | `−5,4655 %` | No (debería ser `−5`) |
| Tabla B, `k=2` cambio cronológico | `−39 %` | `−38,4914 %` | No (debería ser `−38 %`) |
| Tabla B, `k=4` cambio cronológico IC sup. | `−26` | `−25,4820 %` | No (debería ser `−25`) |
| Tabla C, `Planta, NMIN 4` al azar IC sup. | `−16` | `−15,4784 %` | No (debería ser `−15`) |
| Resto de cifras (Tablas A, B, C y `Lectura`) | Todas las demás | Coinciden al redondear | Sí |

Las conclusiones de **"Lectura"** son prudentes y fieles a los datos: el rango `26 % a 46 %` coincide con la Tabla C, la recomendación de `3 muestras por planta` se apoya en que la curva cronológica se estabiliza en `k=3` (`11,0` µg/L frente a `11,0` en `k=4`), y se reconoce explícitamente la limitación de `89` muestras en la prueba cronológica.

## 6. Pruebas adicionales

Se ejecutaron tres variantes nuevas sobre el código v2 para intentar romper el resultado:
1. **Cambio de semilla (`SEED = 12345` y `SEED = 99999`) en `main_plant_nmin5`**:
   - Azar $k=1$: `14,51` µg/L (`-22,1 %`) y `14,64` µg/L (`-21,4 %`) frente a `14,53` (`-22,0 %`).
   - Azar $k=3$: `13,37` (`-28,2 %`, IC `[-44,9; -11,0]`) y `13,39` (`-28,1 %`, IC `[-45,6; -11,9]`).
   - Cronológico $k=3$: `10,99` µg/L (`-41,9 %`) en ambas. Resultado estable frente a la semilla.
2. **Solo agua superficial (`MSRC_CAT == "SW"`, `525` muestras, `55` plantas evaluadas, `301` prueba azar / `81` prueba crono)**:
   - $k=0$: RMSE `16,50` (azar) / `15,80` (crono).
   - $k=1$: `14,08` (`-14,7 %`, IC `[-23,7; -6,8]`) azar; `12,12` (`-23,3 %`, IC `[-36,4; -9,1]`) crono.
   - $k=3$: `13,30` (`-19,4 %`, IC `[-32,4; -8,0]`) azar; `10,13` (`-35,9 %`, IC `[-46,7; -22,2]`) crono.
   - Incluso restringiendo a agua superficial homogénea, la corrección con 3 muestras sigue siendo claramente significativa.
3. **Plantas de un solo trimestre (`SAMP_QTR`)**: se verificó que **0 de las 61 plantas** evaluadas provienen de un solo trimestre; todas tienen cobertura multitemporal.

## 7. Problemas encontrados

| Archivo | Línea | Gravedad | Descripción |
| --- | --- | --- | --- |
| `CORRECTION.md` | 48 | **Baja** | En Tabla A (`k=2`), el extremo superior del IC 95 % del promedio simple dice `−6`; el valor exacto es `−5,4655 %` (`−5`). |
| `CORRECTION.md` | 58 | **Baja** | En Tabla B (`k=2`), el cambio porcentual dice `−39 %`; el valor exacto es `−38,4914 %` (`−38 %`). |
| `CORRECTION.md` | 60 | **Baja** | En Tabla B (`k=4`), el extremo superior del IC 95 % dice `−26`; el valor exacto es `−25,4820 %` (`−25`). |
| `CORRECTION.md` | 68 | **Baja** | En Tabla C (`Planta, NMIN 4`), el extremo superior del IC 95 % al azar dice `−16`; el valor exacto es `−15,4784 %` (`−15`). |

Veredicto final: **CORRECTO**

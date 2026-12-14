# Auditoría independiente — Nivel del mar en el Golfo de Guayaquil y el estuario del Guayas

**Auditor:** Gemini Hydrogen (revisión independiente)  
**Repositorio auditado:** `https://github.com/luiscampozano/unsolved-problems` (`problems/sea-level-gulf-guayaquil/`)  
**Autor del trabajo:** Ing. Luis Campozano, MBA (asistencia técnica: Claude, Anthropic)  
**Fecha de auditoría:** 14 de diciembre de 2026  

---

## 1. Alcance y verificación de reproducibilidad (`./reproducir.sh`)

Se revisaron `README.md`, `GUIA-AUDITORIA.md`, `REVIEW.md`, `paper/main_es.tex`, `paper/main.tex`, `journal/2026-12-12-nivel-mar-guayaquil.md` (pre-registro v1 en sección 8 y desviaciones v2–v13), los scripts en `scripts/`, los resultados en `results/` y las referencias bibliográficas.

### Ejecución de `./reproducir.sh` en el entorno de auditoría
- **Condiciones del entorno:** el entorno sandbox no tenía instaladas `xarray`, `netCDF4`, `statsmodels`, `utide` ni `remotezip`, y disponía de `pandas==3.1.2` (frente a `pandas==3.0.5` en `requirements.txt`). Se instalaron las dependencias faltantes en un directorio temporal (`/tmp/py_env`) y se descargaron los ~779 MB de recortes InSAR del Release `datos-insar` (`cache/recortes_*.npz`) y ~370 MB de proyecciones AR6 desde Zenodo (`cache/*.nc`). Debido al límite de tiempo de ejecución por comando en un único núcleo (590 s), la corrida completa de `scripts/reproducir_todo.sh` se completó ejecutando por bloques tras cachear las descargas, manteniendo intacta la comparación con `scripts/verificar_reproduccion.py`.
- **Resultado (`verificar_reproduccion.py`):** **37 de 39 archivos** recalculados coincidieron dentro de la tolerancia (`|a − b| ≤ 0,01 + 0,5 % |b|`, igualdad exacta en texto). Se observaron **2 diferencias menores atribuibles al entorno** (no a errores de lógica):
  1. `results/f2b_series_mensuales.csv`: en `pandas 3.1.2`, la intersección de índices conserva el nombre `"fecha"` en la columna de índice, mientras que el archivo del repositorio (`pandas 3.0.5`) tiene encabezado vacío (`""`).
  2. `results/f2b_cierre.csv` (fila 17, `Santa Cruz (con Baltra-B)`, tramo corto `GLPS 2003-01-07..2008-02-19`, solo 24 meses): `alt_ic95` resultó en `30,94` frente a `29,92` mm/año (diferencia numérica en el error estándar del ajuste ARMA(1,1) sobre 24 puntos; la tendencia `33,51`, el suelo estimado `4,27` y la conclusión de cierre `True` no cambian).
- **Observación menor de código en `scripts/f1_tendencias.py`:** la función `escalones()` escribe `results/f1_escalones.txt` con `write_text` (línea 166) y posteriormente la línea 217 abre el mismo archivo en modo append (`"a"`) para añadir la línea de empalme con UHSLC. En una corrida limpia funciona bien, pero si `main()` se interrumpe tras la línea 166 o se reescribe parcialmente, el archivo queda incompleto.

---

## 2. Calificación de afirmaciones numéricas y conclusiones del paper

Criterio de calificación:
- **Correcta:** la cifra y la conclusión coinciden con los scripts, resultados y supuestos declarados.
- **Dudosa:** la cifra aritmética es reproducible, pero existe una discrepancia menor entre documentos, una limitación metodológica relevante no reflejada del todo en la redacción o un supuesto fuerte que debilita la conclusión.
- **Incorrecta:** contradice los datos, el código o la evidencia matemática.

| ID | Afirmación / Conclusión en el paper (`main_es.tex` / `main.tex`) | Calificación | Respaldo (archivo y línea) y justificación |
|---|---|---|---|
| **A1** | Tendencia relativa en La Libertad 1993–2024: `+2,8 mm/año` (`IC 95 % ±0,9`) con M2a (Niño 1+2 ERSST lag 0); otros métodos `2,8–3,5 mm/año`; separar El Niño reduce la incertidumbre a la mitad (`±2,2` → `±0,9`). | **Correcta** | `paper/main_es.tex` L29, L109, Tabla 1; `results/f1_tendencias.csv` (M1: `3,028 ± 2,157`; M2a ERSST lag0: `2,811 ± 0,925`; M2a CPC: `2,940 ± 1,056`; M2a ONI: `2,879 ± 1,440`; M2b: `3,465 ± 1,660`). Cifras de Tabla 1 para 1982–2024, Baltra-B y Santa Cruz también exactas. |
| **A2** | PSMSL 544 y 2348 difieren en escalones de hasta `~29 cm` (206, 151, 11, −80 mm entre 1949 y 1994); la 2348 tiene un salto de `~+12 cm` en 1981 frente a vecinos; la tendencia 1949–2024 va de `−1,1` a `+5,3 mm/año` y los datos públicos no la determinan. | **Correcta** | `paper/main_es.tex` L29, L121; `results/f1_escalones.txt`; `results/f1b_vecinos.csv` (`2348-1472` pasa de −12 mm en 1980 a +70 mm en 1981 y +142 mm en 1985); `results/f1b_sensibilidad_escalones.csv` (`544` M1: `−1,091`; `2348+escalones` M1: `3,122`, salto 1981: `+123,7 mm`); `results/f1_tendencias.csv` (`2348` completa M1: `5,300`). |
| **A3** | Sensibilidad del nivel del mar a Niño 1+2 (lag 0, todas las estaciones y ventanas): `31–46 mm/°C`. | **Correcta** | `paper/main_es.tex` L109; `results/f1_tendencias.csv` (mínimo `31,478` en La Libertad completa ERSST lag0; máximo `45,569` en Santa Cruz 1982–2024 ERSST lag0). |
| **A4** | Huella de El Niño en La Libertad: 1982–83 `34 cm` (11 meses); 1997–98 `36–37 cm` (11–14 meses; Resumen dice `34–39 cm`); 2015–16 y 2023–24 `12–17 cm` (`22–25 cm` en Galápagos); 2026 `33–38 cm` en oct (`11, 15, 25, 33 cm` en may, ago, sep, oct). | **Correcta** *(matiz menor)* | `paper/main_es.tex` L29, L123–129; `results/f1_eventos.csv` y `results/f1c_eventos_base1993.csv`. En 1997–98 La Libertad da `36,6 cm` (base completa) y `34,3 cm` (base 1993), por lo que en L126 conviene escribir `34–37 cm` (como en `GUIA-AUDITORIA.md`) en lugar de `36–37 cm`, y aclarar en el Resumen que `39 cm` incluye Galápagos (Santa Cruz `39,1 cm`). |
| **A5** | Prueba de cierre 1993–2023: La Libertad océano `+2,4 mm/año`, mareógrafo `+3,3 mm/año`, suelo `−0,9 ± 0,5 mm/año`. Cierra dentro de `2σ` en todas las ventanas con GNSS (Tabla 2); en 2016–2022 cierra en el límite (`−0,5 ± 1,2` vs SEEC `+2,9 ± 1,4`). | **Correcta** | `paper/main_es.tex` L29, L137–139, Tabla 2; `results/f2b_cierre.csv` (`2,39 ± 2,08`, `3,30 ± 2,32`, `−0,90 ± 0,52`; 2016–2022 `|diff|=3,37 ≤ 3,63`). El efecto de no corregir DAC se discute en la sección 3.3. |
| **A6** | Escalón descriptivo en (altimetría − mareógrafo) tras el sismo de abril 2016: `+7 a +14 mm` en La Libertad y `≈ 0` en Santa Cruz (control). | **Correcta** | `paper/main_es.tex` L139; `results/f2c_escalon_sismo.csv` (`13,5 ± 5,9` con 12 m; `7,3 ± 4,0` con 24 m; Santa Cruz `+2,9 ± 6,6` y `−1,0 ± 4,5`). Bien calificado como descriptivo y no concluyente. |
| **A7** | GNSS SIRGAS2022: SEEC `−1,5 ± 1,1` → `+2,9 ± 1,4`; GLPS `−1,1 ± 0,3`; GYEC `−1,8 ± 0,9` (en el paper L171) frente a `−1,8 ± 0,7` (en `GUIA-AUDITORIA.md` y diario). | **Dudosa** *(discrepancia menor de sigma)* | `data/raw/sirgas/SIRGAS2022_NEH.VEL.gz` L423–424 tiene dos tramos para GYEC: `2008–2013` (`−1,79 ± 0,72`) y `2013–2014` (`−1,79 ± 0,87`). `f5_ar6.py` toma el tramo 1 (`±0,72`) y `f3g_absoluto_guec.py` sobrescribe en bucle y toma el tramo 2 (`±0,87`). Conviene unificar o explicitar el tramo en el texto. |
| **A8a** | InSAR M7b (con filtro): Samborondón `−9,1`, Estero Salado `~−7`, Sur/Centro/Norte `−1,0 a +0,4 mm/año`; Durán no confiable (discrepancia `35 mm/año`). | **Correcta** | `paper/main_es.tex` L153–159; `results/f3f_zonas.csv` (`−9,13`, `−1,05`, `+0,42`, `−0,04`, Durán `discrep = −34,89`). |
| **A8b** | Robustez v11 (`< −3 mm/año` con y sin filtro): único hundimiento robusto en suroeste de Guayaquil (Estero Salado), `10,0 km²` (`−5,3 / −7,1`) y `1,9 km²` (`−4,5 / −7,1`). Centro y norte estables (`|v|<1`). Samborondón indeterminado (`−9,1` vs `+3,2`). Sur indeterminado (`−1,0` vs `−4,0`). | **Dudosa** *(matiz técnico en máscara `su <= 5`)* | `paper/main_es.tex` L161–167; `results/f3i_zonas.csv`, `f3i_focos_robustos.csv`. Los números son exactos, pero en `scripts/f3f_vertical.py` con `F3_SIN_FILTRO=1`, el error estándar `se_comun` sigue proviniendo de la red **filtrada** (`f3e_sbas.py` L108), lo que influye en la máscara `su <= 5` y en la selección entre marcos descendentes. Además, no se corrige el sesgo de fase de interferogramas cortos en ninguna de las dos versiones. |
| **A8c** | Diagnóstico v12: en Samborondón (coherencia `0,25–0,28`) el filtro descarta `14–26 %` (`32–67 %` en ene–mar, `2–22 %` en jul–nov), con tasa `+33/+34 mm/año` en descartadas y `−23 a −26` en conservadas en 2 de 3 marcos. En el foco robusto suroeste (coherencia `0,53–0,67`) descarta `< 2 %` sin patrón estacional. | **Correcta** | `paper/main_es.tex` L169; `results/f3j_diagnostico.csv` y `results/f3j_por_mes.csv`. Todos los rangos coinciden exactamente (en `040D_09102` la tasa descartada es `−20,07`, por lo que especificar "en dos de los tres marcos" es preciso). |
| **A8d** | Validación GUEC: GNSS `−2,1 ± 0,8 mm/año` (`2014–2020`), radar con filtro `−1,9`, sin filtro `−4,6`; ancla `−0,2 ± 0,8 mm/año`. Concluir que "por eso las cifras de arriba se pueden leer, con esa incertidumbre, como absolutas" y preferir la versión con filtro en ese punto. | **Dudosa** | `paper/main_es.tex` L171; `results/f3i_guec.json`, `results/f3g_absoluto.json`. Los números son exactos (`7` píxeles en ~550 m), pero: (1) GUEC cubre `2014–2020` (no `2021–2026`); (2) extrapolar una sola antena de 7 píxeles a toda la conurbación asume estabilidad espacial de la deformación en la referencia y homogeneidad atmosférica; (3) no resuelve la disyuntiva global del filtro tras v12. |
| **A9** | Enlace de dátum UHSLC → MLWS en La Libertad: `−1,167 m`, dispersión `2 cm`. | **Correcta** | `paper/main_es.tex` L179; `results/f4b_datum.csv` (`−1,167 m`, `dif_sd = 0,021 m` en pleamares y `0,028 m` en bajamares). |
| **A10** | Transferencia `H_GYE = 1,52 + 1,225·H_LL`, retraso `3,5 h`, validación fuera de muestra RMSE `18 cm`, máx `35 cm`. | **Dudosa** *(calibrada con predicciones)* | `paper/main_es.tex` L179; `results/f4b_transferencia.csv` (`a=1,521`, `b=1,225`, `retraso=3,517 h`, `rmse=0,183 m`, `max=0,355 m`). La aritmética es exacta, pero se calibra y valida contra 7 semanas de **predicciones astronómicas** del INOCAR, sin mediciones reales en el río ni caudal de los ríos Daule/Babahoyo. |
| **A11** | Días/año con pleamar estimada `≥ 4,5 m` en Guayaquil: `30–60` en años normales, `66–97` en El Niño, `89` en 2026 hasta oct (frente a `42` astronómica). | **Dudosa** *(rango impreciso)* | `paper/main_es.tex` L29, L182–185; `results/f4b_dias_umbral.csv`. Los valores de El Niño (`66` en 2023 a `97` en 1997) y 2026 (`89` vs `42`) son exactos, pero en años no-Niño hay varios por debajo de 30 (1996: `26`, 2000: `28`, 2001: `28`, 2004: `19` con cob. 0,80, 2007: `29`) y 2018 da `63` (2014 da `71`). Conviene decir `~25–60 días (típico 30–60)`. |
| **A12** | Proyecciones AR6 en La Libertad (mediana, resp. 1995–2014): SSP2-4.5 `17 cm` (2050) y `49 cm` (2100); SSP1-2.6 `16 / 39 cm`; SSP5-8.5 `21 / 71 cm`. | **Correcta** | `GUIA-AUDITORIA.md` A12; `results/f5_ar6_proyecciones.csv` (`psmsl=544`: SSP1-2.6 `162/388 mm`, SSP2-4.5 `174/494 mm`, SSP5-8.5 `206/709 mm`). |
| **A13** | Días/año `≥ 4,5 m` hacia 2050/2100: `~60` (nivel 2024), `~98` (SSP2-4.5 2050), `~111` (SSP5-8.5 2050), `~249` y `~322` (2100); `~129` en 2050 SSP2-4.5 con hundimiento GYEC constante (hipotético). | **Correcta** | `paper/main_es.tex` L187; `results/f4b_futuro.csv` (`59,7`, `97,6`, `110,8`, `248,9`, `322,2`, `129,0`). El carácter hipotético está claramente declarado. |
| **A14** | La transferencia armónica (solo extremos) da `33 cm` de error frente a `18 cm` de la lineal; los `40 cm` del ERFEN (ago-2026) no se reproducen (`20–33 cm`). | **Correcta** | `paper/main_es.tex` L210–211; `results/f4c_validacion.csv` (`0,332 m` vs `0,183 m`); `results/f1d_erfen.csv` (`19,6` a `32,8 cm`). |
| **Ref. ERSST** | El texto y la bibliografía citan `Huang et al. (2017)` (ERSSTv5) para los datos de Niño 1+2 desde 1948. | **Dudosa** | `paper/main_es.tex` L70, L251; `scripts/f1_tendencias.py` L74 lee `nina12_ersstv6_psl.data` (ERSST **v6**, no v5). Debe actualizarse la cita o aclararse la versión v6. *(Detalle menor en L229 de `main_es.tex` / L224 de `main.tex`: se menciona "Claude Opus 5.5").* |

---

## 3. Revisión técnica detallada de los puntos críticos

### 3.1 Modelo de tendencia ARMA(1,1) y separación de El Niño (`f1_tendencias.py`)
- **Adecuación de `ajustar`:** El modelo $y_t = a + b t + \text{ciclos anuales/semestrales} + \varepsilon_t$ con $\varepsilon_t \sim \text{ARMA}(1,1)$ por máxima verosimilitud es estándar en nivel del mar (equivalente a considerar autocorrelación de corto y mediano alcance en los residuos). El refinamiento `refinar()` añadido en v13 (Newton + BFGS estricto) resuelve adecuadamente la dependencia de núcleos BLAS entre procesadores.
- **Sensibilidad verificada por el auditor:** Se comparó directamente sobre La Libertad 1993–2024:
  - **M1 (sin ENSO):** ARMA(1,1) `3,028 ± 2,157` vs AR(1) `3,023 ± 2,167` vs OLS+Newey-West (12 rezagos) `3,122 ± 1,971` mm/año.
  - **M2a (Niño 1+2 ERSST lag 0):** ARMA(1,1) `2,811 ± 0,925` vs AR(1) `2,811 ± 0,924` vs OLS+Newey-West `2,798 ± 1,011` mm/año.
  En la práctica, el parámetro `ma1` estimado es cercano a cero (`0,016` en M1 y `-0,001` en M2a), por lo que AR(1) tiene AIC ligeramente mejor (-2 puntos) y produce exactamente las mismas tendencias e intervalos.
- **¿M2a y M2b separan bien El Niño?** Sí, de forma complementaria y conservadora: M2a absorbe linealmente la variabilidad ENSO contemporánea (reduciendo el IC a la mitad sin sesgar la pendiente), y M2b verifica que excluir los eventos fuertes (`ONI ≥ 1,5 °C` ≥ 3 temporadas + 6 meses) da tendencias compatibles (`3,5 ± 1,7`). Un único matiz: M2a asume respuesta lineal y simétrica entre El Niño y La Niña, lo cual es razonable como modelo de primer orden para estimar la pendiente de fondo, aunque los picos extremos puedan tener cierta no linealidad.

### 3.2 Escalones de dátum de La Libertad (544 vs 2348) y tendencia desde 1949
- La lectura de `results/f1b_vecinos.csv` confirma el problema de dátum en la serie larga:
  - La diferencia `544 − 2348` muestra escalones sostenidos de hasta ~29 cm entre 1949 y 1994 (`+206`, `+151`, `+11`, `−80 mm`).
  - Frente a Santa Cruz (`1472`), la diferencia `2348 − 1472` pasa de `-12 mm` en 1980 a `+70 mm` en 1981 y `+142 mm` en 1985 (un salto positivo acumulado de ~8–15 cm en 2348), mientras que `544 − 1472` desciende de `135 mm` (1980) a `79 mm` (1981) y `62 mm` (1985). Frente a Puerto Bolívar (`1277`), en 1982–1984 hay gran dispersión por El Niño 1982–83, pero antes (1978–1980) `2348 − 1277` está en torno a `-220 mm` y tras 1985 pasa a `-18 mm`.
- **Conclusión:** Es **totalmente correcto** afirmar que la tendencia larga desde 1949 (`−1,1` a `+5,3 mm/año`) no está determinada con los datos públicos y restringir las conclusiones principales a 1993–2024.

### 3.3 Prueba de cierre (`f2b_cierre_c3s.py`) y efecto de DAC
- El código calcula correctamente la diferencia mes a mes (`alt − tg`) en meses comunes válidos (`≥ 20` días en altimetría y `≥ 9` meses/año en PSMSL) y ajusta la tendencia con el mismo modelo ARMA(1,1).
- **Efecto de DAC (Dynamic Atmospheric Correction):** DUACS (C3S vDT2021) aplica corrección barométrica inversa y de viento (DAC), mientras que el mareógrafo PSMSL RLR no. En bajas latitudes ecuatoriales (La Libertad ~2,2° S, Galápagos ~0,7° S), la variabilidad sinóptica de presión atmosférica es muy baja (~1–2 hPa de amplitud estacional/interanual), lo que equivale a ~1–2 cm de nivel del mar con tendencia secular prácticamente nula (< 0,1–0,2 mm/año en 30 años). Por tanto, no afecta la conclusión de cierre en la ventana de 30 años (1993–2023), aunque en ventanas cortas (4–6 años, como `2012–2016` o `2016–2022`) sí puede añadir ruido residual de algunos décimos de mm/año. Está correctamente declarado como limitación en v6.

### 3.4 InSAR: cierre de triángulos, referencia común y descomposición con norte = 0
- **Cierre de triángulos (`f3e_sbas.py`):** El umbral $|r| > \lambda/4 \approx 13{,}9\text{ mm}$ es estándar para detectar errores de desenvolvimiento de un ciclo ($2\pi \leftrightarrow \lambda/2 \approx 27{,}7\text{ mm}$), y descartar un interferograma en un píxel si falla en $\ge 50\%$ de sus triángulos es un criterio razonable tipo LiCSBAS.
- **Referencia común:** Usar la mediana de los 14.147 píxeles con coherencia media $\ge 0{,}5$ en ambas geometrías (núcleo urbano consolidado) evita el sesgo de la mediana global de la escena (dominada por manglar/agua). Es una mejora sólida respecto a M7 v2.
- **Descomposición con norte = 0 (`f3f_vertical.py`):** Con una geometría ascendente y una descendente de órbita casi polar, Sentinel-1 es casi insensible al movimiento norte-sur; fijar $v_N = 0$ es el supuesto estándar para resolver $(v_U, v_E)$ a partir de dos ecuaciones LOS.

### 3.5 Corrección v11 (`f3i_robustez.py`): Samborondón y foco robusto del suroeste
- **Regla `< −3 mm/año` en ambas versiones:** Es una regla **conservadora y razonable** como criterio de robustez frente a la incertidumbre de procesamiento, dado que el error mediano por píxel en zonas urbanas es de `~1,5–2,5 mm/año` (`f3f_zonas.csv`), por lo que `−3 mm/año` exige superar el ruido típico en ambos flujos. Pasar a Samborondón de `−9,1 mm/año` a **"indeterminado"** es una corrección científica ejemplar.
- **¿Es correcto preferir la versión con filtro por GUEC?** **No de forma concluyente (calificación: Dudosa).** Aunque en los 7 píxeles alrededor de GUEC la versión con filtro (`−1,89`) coincide con el GNSS `2014–2020` (`−2,09 ± 0,78`) y la sin filtro no (`−4,60`), GUEC es un único monumento puntual cuyo registro termina en 2020. Preferir globalmente la versión con filtro basándose en un solo punto contradice la evidencia de v12 en zonas de baja coherencia. El paper acierta al no usar GUEC para rescatar Samborondón y al exigir robustez en ambas versiones, pero debería matizar la frase que sugiere que GUEC valida la versión con filtro de forma general.

### 3.6 Diagnóstico v12 (`f3j_diagnostico_filtro.py`) y sesgo de fase (Maghsoudi et al. 2022)
- **¿Es convincente la explicación?** **Sí, para explicar por qué el filtro fabrica hundimiento en Samborondón.** Los datos de `f3j_diagnostico.csv` y `f3j_por_mes.csv` son elocuentes: en Samborondón (coherencia `0,25–0,28`), el filtro descarta el `32–67 %` de las observaciones en época lluviosa (ene–mar) con tasa media positiva (`+33/+34 mm/año` en 2 de 3 marcos) y conserva la época seca (`2–22 %` de descarte, tasa `−23 a −26 mm/año`). Al eliminar selectivamente la recuperación húmeda/vegetativa, la regresión sobre los pares restantes produce un hundimiento artificial.
- **¿Puede el sesgo de fase de interferogramas cortos (Maghsoudi et al. 2022) afectar también al foco robusto del suroeste o a la versión sin filtro?**
  - **Versión sin filtro:** Sí puede afectarla, porque `f3e_sbas.py` incluye interferogramas cortos ($\Delta t \le 48$ días) multivista sin corrección de *fading/loop-closure phase bias*. En zonas húmedas/vegetadas, los interferogramas cortos acumulan sesgo sistemático en la misma dirección al integrarse en la red.
  - **Foco robusto suroeste (Estero Salado):** Su coherencia media es moderada-alta (`0,53–0,67`) y el filtro descarta `< 2 %` sin patrón estacional, por lo que no sufre el artefacto de selección estacional de Samborondón. Aunque un sesgo residual de interferogramas cortos podría modificar ligeramente la magnitud (`−5,3` a `−7,1 mm/año`), es poco probable que cree de cero una señal consistente de `10 km²` alineada con antiguos rellenos de manglar y confirmada por Envisat 2003–05. La limitación ya está correctamente declarada en el paper.

### 3.7 Pre-registro, desviaciones post-hoc y transparencia
- Todas las desviaciones relevantes (v2 ERSST largo, v3 marco descendente sur, v4 M7b, v5 transferencia, v6 C3S, v7b filtro de fiabilidad tras ver el foco de −60 mm/año, corrección de cerros en `f3_insar.py`, v8–v10, v11 repetición sin filtro, v12 diagnóstico y v13 refinamiento ARMA) están **fechadas, justificadas y declaradas** tanto en el diario como en el paper.
- **No se detectaron decisiones ocultas** tomadas después de ver resultados sin declarar. El único detalle menor de implementación ya señalado es que en `f3f_vertical.py` (`F3_SIN_FILTRO=1`), la máscara `su <= 5` reutiliza `se_comun` del cálculo filtrado, aunque esto no altera la conclusión sobre Samborondón ni el foco suroeste.

### 3.8 Transferencia de pleamares La Libertad → Guayaquil (`f4b_transferencia.py`)
- **Calibración con 7 semanas de predicciones:** Es la debilidad principal de F4b (bien declarada en Limitaciones). El modelo armónico `utide` en La Libertad enlaza bien con MLWS (`−1,167 m`, dispersión `2 cm`), y la regresión lineal `H_GYE = 1,521 + 1,225·H_LL` valida bien contra las predicciones del INOCAR (`RMSE = 18 cm`, máx `35 cm`), superando a `f4c` (`RMSE = 33 cm`). Sin embargo, validar contra predicciones solo mide qué tan bien una recta aproxima el modelo armónico del INOCAR, no la realidad observada en el río.
- **Supuesto `c = 1` y ausencia de caudal:** `c = 1` (la anomalía no mareal de La Libertad llega sin amplificarse ni atenuarse a Guayaquil) es un supuesto neutro razonable; la sensibilidad `c = b = 1,225` sube 2026 de `89` a `97` días (`≥ 4,5 m`), sin cambiar la lectura cualitativa. Omitir el caudal del Daule/Babahoyo implica que las cifras reales durante crecidas invernales pueden ser mayores.
- **Umbrales `4,3–4,9 m`:** Es una familia razonable y honesta ante la falta de un umbral oficial único del INOCAR/Municipio, cubriendo los niveles reportados en prensa con inundaciones (`4,45 m` y `4,9 m`), aunque el propio error de transferencia (`18 cm`) es comparable al espaciado entre umbrales (`20 cm`).

### 3.9 Verificación de DOI y referencias
Se verificaron vía `https://doi.org/api/handles/` los **17 DOI** presentes en `paper/main_es.tex` y `paper/main.tex`: **todos (17/17) resuelven con estado HTTP 200**.  
Única observación bibliográfica: `huang2017` corresponde a ERSSTv5, mientras que `f1_tendencias.py` utiliza el archivo `nina12_ersstv6_psl.data` (ERSSTv6).

---

## 4. Pruebas de sabotaje (`GUIA-AUDITORIA.md`)

Se ejecutaron dos pruebas de sabotaje independientes sobre copias limpias del flujo, verificando la respuesta de `scripts/verificar_reproduccion.py`:

1. **Sabotaje 1 (datos crudos):** Se sumaron `+300 mm` al registro de enero de 2010 (`2010.0417`: `7130` → `7430`) en `data/raw/psmsl/rlr_2348_la_libertad_iii.txt` y se re-ejecutó `scripts/f1_tendencias.py`.
   - **Resultado:** El verificador marcó **`DIFIERE`** en los **4 archivos** afectados: `f1_anomalias.csv` (533 celdas fuera de tolerancia), `f1_escalones.txt`, `f1_eventos.csv` y `f1_tendencias.csv` (La Libertad 1993–2024 M2b pasa de `3,465` a `3,503 mm/año`). **Detectado correctamente.**
2. **Sabotaje 2 (parámetro de algoritmo):** Se cambió `UMBRAL = LAMBDA_MM / 4` a `UMBRAL = LAMBDA_MM / 2` en `scripts/f3e_sbas.py` y se re-ejecutaron `f3e_sbas.py`, `f3f_vertical.py` (con y sin filtro) y `f3i_robustez.py`.
   - **Resultado:** El verificador marcó **`DIFIERE`** en **9 de 10 archivos** recalculados (`f3e_resumen.csv`, `f3f_focos.csv`, `f3f_resumen.json`, `f3f_resumen_sinfiltro.json`, `f3f_zonas.csv`, `f3f_zonas_sinfiltro.csv`, `f3i_focos_robustos.csv`, `f3i_guec.json`, `f3i_zonas.csv`; solo `f3f_focos_sinfiltro.csv` permaneció `OK`). Notablemente, en `f3i_zonas.csv`, Samborondón con filtro saltó de **`−9,13` a `+0,87 mm/año`**, demostrando empíricamente la extrema sensibilidad de esa zona al umbral de cierre de triángulos. **Detectado correctamente.**

---

## 5. Resumen de auditoría y recomendaciones antes de publicar

| Categoría | Cantidad | Detalle |
|---|---:|---|
| **Correctas** | **12** | A1 (incl. Tabla 1), A2, A3, A4 *(matiz menor)*, A5, A6, A8a, A8c, A9, A12, A13, A14 |
| **Dudosas** | **6** | A7 (sigma GYEC `±0,7` vs `±0,9` según tramo), A8b (máscara `su <= 5` compartida en sin-filtro), A8d (sobreinterpretación de GUEC para preferir filtro/ancla absoluta), A10 (calibración con predicciones), A11 (rango `30–60` en años normales), Ref. `huang2017` (ERSSTv5 vs v6) |
| **Incorrectas** | **0** | Ninguna afirmación contradice los datos o el código |

### Qué corregir antes de publicar
1. **Unificar cifras menores entre texto, guía y tablas:**
   - Ajustar en `paper/main_es.tex` (L126) el pico de 1997–98 en La Libertad a `34–37 cm` (y aclarar en el Resumen si `34–39 cm` incluye Galápagos).
   - Unificar el error de GYEC (`±0,7` tramo 1 vs `±0,9` tramo 2 de SIRGAS2022) entre `GUIA-AUDITORIA.md`, `f5_ar6.py` y la sección 4.3 del paper.
   - Ajustar la frase "30–60 días en años normales" para `≥ 4,5 m` a `~25–60 días (típico 30–60)` para reflejar años normales/Niña como 1996 (`26`), 2000–2001 (`28`) y 2007 (`29`).
2. **Matizar la validación con GUEC (`A8d`):** Aclarar que coincidir en un único punto con datos hasta 2020 (`7` píxeles) no justifica preferir globalmente la versión con filtro frente a la sin filtro en zonas de baja coherencia, ni garantiza por sí solo que el marco de referencia sea exactamente cero en toda la conurbación.
3. **Separar `se_sin_filtro` en `f3e_sbas.py` / `f3f_vertical.py`:** Guardar y utilizar el error estándar propio de la inversión sin filtro en la corrida `F3_SIN_FILTRO=1`, en lugar de reutilizar `se_comun` de la red filtrada.
4. **Actualizar la cita de ERSSTv6** (en lugar de citar solo `huang2017` de ERSSTv5) y corregir la mención del modelo en Contribuciones (`Claude Opus 5.5` → versión real utilizada).
5. **Compatibilidad de índice en `f2b_cierre_c3s.py`:** Usar `S.index.name = None` antes de `to_csv` para evitar diferencias cosméticas de encabezado entre versiones de `pandas` (`3.0.5` vs `3.1.2`).

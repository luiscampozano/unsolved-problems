# Auditoría — complementariedad hidrológica (Gemini Hydrogen, 2026-12-13)

## Resumen
El trabajo cumple con las reglas de datos públicos, pre-registro en diarios (verificado en los timestamps de `git log`) y ausencia de rastros de DataLab Ec. Las conclusiones centrales sobre la **ausencia de oposición hidrológica Amazonía–Pacífico** y la **co-ocurrencia de sequías en Amazonía y Pacífico sur** se sostienen en los datos, pero el dimensionamiento de capacidad (F8b, F9b) y algunas métricas puntuales presentan debilidades metodológicas importantes. En particular: (1) los perfiles MSR de Sterl 2026 no tienen variabilidad interanual real (repiten un único año climatológico 14 veces), (2) el "gemelo" de Paute (`f8a`) usa el caudal ya regulado en Amaluza (`24811`) y es altamente sensible a `Qc` (−33 % en firme P90 si `Qc` baja 20 %), (3) el cálculo de sequías en `f4a` usa un umbral normal sobre caudales asimétricos, y (4) `f9b` omite a San Francisco (212 MW) del sistema amazónico.

---

## Reproducción: qué scripts corrí, en qué entorno, qué salió distinto
- **Entorno:** Contenedor Linux remoto (`/home/user/unsolved-problems/problems/hydro-complementarity-ecuador`), `Python 3.13.18` con `numpy`, `pandas`, `openpyxl`, `requests`, `certifi`, `pdfplumber`, `matplotlib`, `scipy` instalados. Sin `pdftotext` (`poppler-utils`), `pyshp` ni `shapely`.
- **Scripts ejecutados:** `f1a`, `f1b`, `f1c`, `f1d`, `f1e`, `f1f`, `f4a`, `f4c`, `f4d`, `f6b`, `f6c`, `f6d`, `f6f`, `f7c`, `f8a`, `f8b`, `f8c`, `f9a` (v1), `f9b`, `f9c`, `f9e`, `f10_robustez`, `f11_demanda_racionamientos`. Todos finalizaron con `EXIT=0`.
- **Diferencias al regenerar (`git diff`):**
  - Idénticos byte a byte todos los archivos de resultados de F1, F4, F6d, F6f, F7c, F8b, F8c, F9b, F9c, F9e, F10 y F11.
  - Diferencias menores de redondeo (`±0,001` en la última cifra decimal) en 4 CSVs: `results/f6c_balance_anual.csv`, `results/f8a_paute_flota_actual_mensual.csv`, `results/f8a_validacion.csv` y `results/f9a_validacion.csv`.
  - Regeneración binaria esperada en `fig06_mw_por_zona.png` y `fig07_deficit_amazonico.png`.

---

## Afirmaciones: verificación contra resultados y scripts

| # | Afirmación (resumen) | Veredicto | Evidencia |
|---|---|---|---|
| A1 | Caudales mensuales Amazonía–Pacífico: r crudo −0,16 a +0,39 (CENACE 2012–2025) | **Confirmada** | `results/f4a_pares.csv`: mín −0,157 (Coca–Daule), máx +0,393 (Delsitanisagua–Minas SF). |
| A2 | Segunda muestra INAMHI 1994–2013: r crudo +0,03 a +0,69 | **Confirmada** | `results/f7c_pares.csv`: mín 0,032 (Zamora–Quevedo), máx 0,691 (Paute–Jubones). |
| B1 | Paute y Jubones se secan juntos: r anom 0,70 (0,60–0,79); P 0,57 vs 0,20 | **Confirmada con reservas** | `results/f7c_pares.csv`: r_anom 0,702 (0,596–0,794), P 0,571. Reserva: usa `z < -0,8416` sin logaritmo sobre caudales asimétricos. |
| B2 | Mazar y Minas SF diario 2018–2026: r 0,83 (0,79–0,86); P 0,66 (0,61–0,73) | **Confirmada** | `results/f6d_mazar_minas.csv`: r 0,832 (0,792–0,859), p 0,662 (0,611–0,728). Método con `log(Q)` y percentil 20 empírico correcto. |
| B3 | Coca Codo y Mazar diario 2016–2026: r 0,57 (0,51–0,62); P 0,53 (0,46–0,59) | **Confirmada** | `results/f6f_pares.csv`: r 0,569 (0,506–0,621), p 0,529 (0,465–0,589). |
| B4 | Coca y Manduriacu casi independientes: r 0,19 (0,11–0,26); P 0,32 | **Confirmada** | `results/f6f_pares.csv`: r 0,187 (0,112–0,257), p 0,317. |
| B5 | Pacífico norte ligado a Niño 1+2 (r ≈ 0,6); Amazonía \|r\| ≤ 0,25 (≤ 0,21 en 2016–2026) | **Confirmada con reservas** | `f7c_enso.csv`: Quevedo × n12a r = 0,629, pero Toachi × n12a = 0,235 y Manduriacu × n12a = 0,066 (`f9e_enso_celec.csv`). En `f9e_enso_celec.csv`, Agoyán × n12a es −0,213 (\|r\| > 0,21 sin redondeo). |
| B6 | Afluentes altos del Coca 1994–2013 también se secaban con Paute: r anom 0,22–0,42 | **Confirmada con reservas** | `results/f9e_pares_inamhi.csv`: r_anom 0,222 a 0,418. Sin embargo, para Cosanga AJ Quijos `p_B_dado_A` es 0,167 (< 0,20). |
| B7 | Jackknife por años no cambia B2–B4 | **Confirmada** | `results/f10b_jackknife.csv`: r y P se mantienen estables al quitar cualquier año. |
| C1 | Meses de déficit fuerte: Pacífico cubre ~6 %; techo 26 %; ago–dic 2024: 0 % | **Confirmada con reservas** | `results/f4c_resumen.csv`: 0,058 es la **media** para `A < 0,7` (la mediana es `0,000` en todos los casos); para `A < 1` la media es 0,430. En 2024, julio también tuvo `FC = 0,00`. |
| C2 | Minas SF cubre 3 % del déficit de Paute; 2024: 5 GWh frente a 2.031 | **Confirmada** | `results/f8c_compensacion_energia.csv` y salida de `f8c`: 3,0 %; 2024: 5 GWh vs 2.031 GWh. |
| C3 | Minas SF + Manduriacu vs sistema amazónico: 4–5 %; 1 % en 2024 (20 GWh) | **Confirmada con reservas** | `results/f9c_compensacion.csv`: 0,043–0,053; 2024: 19,812 GWh (0,007–0,009). Reserva: sistema amazónico incompleto (sin San Francisco) y Pacífico sin Daule-Peripa. |
| D1 | Complejo Paute, gemelo diario: Qc 105 m³/s; validación 6,8 % | **Confirmada con reservas** | `results/f8a_validacion.csv`: Qc 105, mediano 6,8 %. Reserva: usa `24811` (caudal turbinado en Amaluza), no caudal natural. |
| D2 | Agoyán: Qc 90 m³/s; validación 6,2 % | **Confirmada** | `results/f9a_validacion.csv`: Qc 90, mediano 6,19 %. |
| D3 | Coca Codo no pasa: 18,6 % (original) y 14,6 % (F9a-2) | **Confirmada** | `f9a_validacion.csv` (18,57 %) y `f9a_validacion_v2.csv` (14,62 %). |
| D4 | Coca meses secos estable antes/después de 2022: 3,93 vs 3,81 MW por m³/s | **Confirmada** | `results/f10d_coca_meses_secos.csv`: 3,927 (n=6) vs 3,811 (n=9). |
| E1 | Déficit amazónico 2024: 2.304–2.975 GWh | **Confirmada con reservas** | `results/f9b_resumen.csv` / `f9c_compensacion.csv`: 2.304,30–2.974,64 GWh. Reserva: omite San Francisco y usa `k` de `F9a-2` (modelo rechazado) para `obs`. |
| E2 | Verificación sin modelo con energía observada: 2.400 GWh | **Confirmada** | `results/f10c_deficit_observado.csv`: 2.399,83 GWh. |
| E3 | MW para ≥ 90 % / ≥ 95 % de los meses | **Confirmada con reservas** | Cifras coinciden con `results/f9b_resumen.csv`, pero el método ignora variabilidad interanual MSR (ver Hallazgo 1) y asume 100 % de aprovechabilidad mensual sin almacenamiento. |
| E4 | Cobertura de 2024: 500+500 MW (72–82 %); 1.000+1.000 MW (91–100 %) | **Confirmada con reservas** | Coincide con `results/f9b_resumen.csv`, sujeto a la misma limitación de balance mensual y perfiles MSR constantes. |
| E5 | Robustez frente a definición de "normal": cambio máx 16 % en P90 | **Confirmada** | `results/f10a_mw_sensibilidad.csv`: máximo 16,1 % en firme/mezcla. |
| E6 | Solo Paute (fase 8b): 240 / 418 MW firmes; mezcla 612 / 1.083 MW | **Confirmada con reservas** | `results/f8b_resumen.csv` y `f8b_sensibilidad_msr.csv`: 240,1 / 417,6 MW firmes; mezcla 611,5 / 1.082,6 MW. Misma reserva sobre MSR y balance mensual. |
| F1 | Racionamiento oficial CENACE vs déficit amazónico: 2024 65–83 %; 2023 10 % | **Confirmada** | `results/f11_racionamiento.csv`: 2024 `0,646–0,834`; 2023 `0,100–0,101`. |
| F2 | Estimación propia racionamiento 2024: 2.376 GWh (+24 % vs oficial) | **Confirmada** | Salida de `f11_demanda_racionamientos.py`: 2.376 GWh (+24 % frente a 1.923 GWh). |
| F3 | Firme P90 ≈ 9–10 % de la demanda media servida 2024 (3.392 MW) | **Confirmada** | `results/f11_racionamiento.csv`: 3.391,78 MW; 297–331 MW equivalen a 8,7–9,8 %. |

---

## Hallazgos

### 1. [Mayor] Perfiles MSR de Sterl 2026 sin variabilidad interanual real
- **Archivos:** `scripts/f8b_dimensionamiento.py:108-121`, `scripts/f9b_mw_sistema_amazonico.py:66-76`, `scripts/f10_robustez.py:24-35`.
- **Problema:** Al inspeccionar `data/raw/zenodo_revub/data_CF_solar.xlsx` y `data_CF_wind.xlsx` (14 columnas, 2011–2024), la media anual es idéntica en todos los años (`0,1886` solar y `0,5360` eólico en años no bisiestos; `0,1885` y `0,5357` en bisiestos). Las 14 columnas repiten exactamente el mismo año climatológico (las diferencias hora a hora se deben únicamente al corrimiento por el 29 de febrero en 2012, 2016, 2020 y 2024), y 2025 se rellena también con la media climatológica. Adicionalmente, el balance de `capacidad()` es mensual (`MW * cf_mensual * horas`), lo que asume que toda la generación solar diurna es intercambiable dentro del mes sin almacenamiento ni vertimiento horario.
- **Cómo corregir:** Declarar explícitamente en el texto que los MW MSR de `f8b`/`f9b`/`f10a` representan un año renovable climatológico fijo (sin riesgo de sequía eólica/solar simultánea) y un límite inferior sin restricciones horarias; incorporar series horarias/mensuales multianuales (p. ej., Global Wind Atlas escalado por anomalías de ERA5 o datos medidos de Villonaco).

### 2. [Mayor] El gemelo de Paute (`f8a`) modela sobre caudal ya regulado (`24811`) y es frágil a `Qc`
- **Archivo:** `scripts/f8a_gemelo_paute_diario.py:12-40`.
- **Problema:** `f8a` predice la energía conjunta de Mazar + Molino + Sopladora usando `dia_24811` (caudal turbinado en Amaluza, que ya pasó por la regulación de Mazar). Esto explica el buen ajuste (6,8 %), pero `Qc = 105 m³/s` actúa como un tope efectivo de despacho de esa cascada en 2017–2021 y no como límite físico de turbinas (~200 m³/s en Molino). Al perturbar `Qc` en ±20 % (`84` y `126 m³/s` en Paute, `72` y `108 m³/s` en Agoyán), la capacidad firme P90 de `f9b` cae de **296,5 MW a 199,2 MW (−32,8 %, superando el umbral de fragilidad de ±30 % de F10a)** con −20 %, y sube a **350,6 MW (+18,2 %)** con +20 %.
- **Cómo corregir:** Reportar explícitamente que `f8a` es un modelo empírico condicionado a la operación histórica del embalse Mazar (no un gemelo físico desde caudal natural) e incluir la sensibilidad a `Qc ±20 %` en las bandas de incertidumbre de F9b/F10.

### 3. [Mayor] Sesgo en el cálculo de sequías en `f4a` (y `f7c`/`f9e`) por usar `z < −0,8416` sin transformación logarítmica
- **Archivos:** `scripts/f4a_indices_observado.py:31, 40-54`, `scripts/f7c_indices_inamhi.py`, `scripts/f9e_coca_largo_y_enso.py:14, 20-26`.
- **Problema:** Al calcular `z = (Q − media) / desv` sobre caudales crudos (asimétricos positivos), el umbral normal `z < -0,8416` no corresponde al percentil 20 real. En `Daule-Peripa`, la frecuencia marginal de sequía cae a **6 %–11 %** (en lugar de 20 %), reduciendo `p_indep` hasta `0,012` en `f4a_pares.csv`. Si se usa el percentil 20 empírico por mes calendario, `P(P|A)` en `Coca Codo × Daule-Peripa` pasa de `0,00` a `0,25`, y en `Delsitanisagua × Minas SF` de `0,16` a `0,50`. (En `f6d` y `f6f` sí se corrigió usando `log(Q)` y `quantile(0.2)`).
- **Cómo corregir:** Unificar `f4a`, `f7c` y `f9e` con el criterio de `f6d`/`f6f` (`log(Q)` o cuantiles empíricos por mes calendario).

### 4. [Mayor] Omisión de San Francisco (212 MW) en el sistema amazónico de `f9b` y `f10c`
- **Archivos:** `scripts/f9b_mw_sistema_amazonico.py:40-44`, `scripts/f10_robustez.py:109`.
- **Problema:** En `f4c` se pondera `Agoyán` con `386 MW` (`Agoyán + San Francisco`), pero en `f9a`, `f9b` y `f10c` solo se incluye la central **Agoyán** (~156 MW) y se omite **San Francisco** (212 MW, en cascada aguas abajo, que generó `1.126,23 GWh` en 2024 y `1.405,30 GWh` en 2025 según `cenace_energia_anual.csv`).
- **Cómo corregir:** Incluir San Francisco (o declarar explícitamente en E1–E4 y F1–F3 que el "sistema amazónico" analizado excluye San Francisco y Delsitanisagua, estimando el sesgo en el déficit).

### 5. [Menor] Ambigüedad en C1 (`f4c_resumen.csv`) y uso del parámetro de `F9a-2` en `f9b`
- **Archivos:** `GUIA-AUDITORIA.md` (C1), `results/f4c_resumen.csv`, `scripts/f9b_mw_sistema_amazonico.py:37`.
- **Problema:** En C1, `"~6 %"` es la **media** (`0,058`) en meses de déficit *fuerte* (`A < 0,7`), mientras que la **mediana** es `0,000` en todos los subconjuntos y la media en todos los meses con déficit (`A < 1`) es `0,430` (inflada por meses con `A ≈ 1`). Además, en `f9b` se usa `k = 4,5838, Qc = 145` del modelo `F9a-2` (que no pasó su puerta de validación: 14,6 % error).
- **Cómo corregir:** Precisar en C1 que `6 %` es la media para `A < 0,7` (mediana `0 %`) y justificar el uso de `4,5838` como cota inferior observada de Coca Codo en `f9b`.

### 6. [Menor] Referencias de línea desplazadas en `cenace_caudal_mensual.csv` y limpieza en `inamhi_caudal_mensual.csv`
- **Archivos:** `results/cenace_caudal_mensual.csv`, `results/inamhi_caudal_mensual.csv`.
- **Problema:** En 2 de 10 registros muestreados de `cenace_caudal_mensual.csv` (`Sopladora 2021-11` y `Coca Codo 2019-3`), el valor numérico es exacto respecto al `.txt`, pero la columna `linea` apunta ~15–44 líneas después de la tabla real. En `inamhi_caudal_mensual.csv`, la columna `nombre` arrastra texto residual de encabezado (`Area Drenaje:... km2`).
- **Cómo corregir:** Ajustar el registro de `linea` en `f1b` y limpiar el regex de nombres en `f7b`.

---

## Respuesta a las 10 preguntas de la sección 7

1. **Estacionalidad compartida:** No es solo estacionalidad. En `f6d` y `f6f` las anomalías se calculan correctamente como `log(Q) − log(mediana móvil ±15 días)`, eliminando el ciclo estacional, y la correlación sigue siendo alta (`0,83` Mazar–Minas SF; `0,57` Coca–Mazar). Sin embargo, en `f4a`, `f7c` y `f9e` el uso de z-score sin logaritmo distorsiona las probabilidades de sequía conjunta (Hallazgo 3).
2. **Pocos años (bootstrap y jackknife):** Con 8–16 años (y solo 9 años en `f9b`), el bootstrap por años completos respeta la autocorrelación intra-anual, pero tiene poca potencia para cuantiles extremos (`P95` de 108 meses depende de los 5 peores meses, casi todos de 2024). El jackknife de `f10b` confirma estabilidad en `r` y `P` diarios al quitar un año cualquiera, pero no resuelve el tamaño muestral de eventos extremos en `f9b`.
3. **Definición de déficit:** F10a muestra que cambiar mediana por media o acortar a 2017–2023 mueve los MW P90 en ≤ 16,1 % (con mayor variación en solar: hasta 1.792 MW). El orden de magnitud (~300 MW firmes) se mantiene, pero usar demanda real horaria en lugar de desviación respecto a la mediana hidroeléctrica cambiaría el perfil de déficit (sobre todo si la demanda crece año a año, como muestra F11).
4. **Tope efectivo Qc (±20 %):** En `f8a` y `f9a`, `Qc = 105 m³/s` en Paute es un parámetro efectivo que absorbe despacho y regulación de Mazar, no un límite físico de turbinas. Como se probó en el Hallazgo 2, bajar `Qc` en 20 % reduce la capacidad firme P90 en **32,8 %** (de 296,5 a 199,2 MW), lo que vuelve al dimensionamiento sensible a este parámetro.
5. **Coca Codo:** Los dos supuestos (`4,5838` con tope `145` y `6,757` con tope `222`) acotan razonablemente el rango entre la operación efectiva reciente y el diseño nominal. La lectura de "cambio de régimen" desde 2022 es consistente con los datos: en meses secos (`Q < 180 m³/s`, `f10d`) la conversión es estable (`3,93` vs `3,81` MW por m³/s), por lo que la falla del gemelo en validación (18,6 % / 14,6 %) proviene de meses con caudal medio/alto y paradas o restricciones operativas (erosión/sedimentos), no de estiaje.
6. **Identificación de puntos CELEC:** `100037` proviene directamente de los títulos de la página pública de CELEC y coincide con CENACE al `0,2 %` de error mediano mensual (`f6f_validacion_coca.csv`) y en 2024 (`275,1` vs `274,88 m³/s`), por lo que es el caudal del río en captación. `24811` es el caudal turbinado/saliente en Amaluza (varía con el despacho y mantiene relación energía/caudal estable en `f6c_energia_por_caudal.csv`), por lo que no representa caudal natural afluente.
7. **Perfiles MSR:** Confirmado como defecto (Hallazgo 1). Los archivos `data_CF_solar.xlsx` y `data_CF_wind.xlsx` **no tienen variación interanual** entre 2011 y 2024 (son un único año climatológico repetido 14 veces). Por tanto, `f8b` y `f9b` sí subestiman el riesgo de que el viento o el sol caigan simultáneamente en un año seco.
8. **Sistema incompleto:** Sin Daule-Peripa (213 MW, el mayor embalse del país) ni San Francisco (212 MW) ni Toachi-Pilatón (254 MW), no debe llamarse "sistema completo", sino "principales centrales amazónicas (Paute + Coca + Agoyán)". La omisión de Daule-Peripa no invalida la conclusión física de que la escorrentía del Pacífico sur cae con la Amazonía y el Pacífico norte tiene poca potencia instalada, pero sí deja sin cuantificar cuánto margen de almacenamiento estacional podría aportar Daule-Peripa en un año seco como 2024 (donde su caudal estuvo al 108 % de lo normal).
9. **Extracción de PDF:** En una muestra aleatoria de 10 valores de `cenace_caudal_mensual.csv` (`random_state=42`), **10/10** coincidieron exactamente con las tablas en `data/raw/cenace/txt/` (con el detalle menor de `linea` en 2 casos, Hallazgo 6). Los 10 registros muestreados de `inamhi_caudal_mensual.csv` fueron consistentes en formato, aunque no se contrastaron contra los PDF originales (ver sección siguiente).
10. **Privacidad:** Revisados todos los scripts, diarios, `REVIEW.md`, `GUIA-AUDITORIA.md`, `validacion/` y `data/`: **no hay rastros** de DataLab Ec, sus simuladores ni informes privados de auditoría (las únicas ocurrencias de "DataLab" son las notas explícitas de exclusión).

---

## Qué no pude revisar y por qué
- **PDFs originales de CENACE e INAMHI:** No están incluidos en el árbol git clonado (los de CENACE viven en el Release `datos-cenace` y los de INAMHI se descargan con `f7a`) y `pdftotext` (`poppler-utils`) no está instalado en el entorno remoto. La verificación de CENACE se hizo contra los `.txt` ya extraídos en `data/raw/cenace/txt/`, y la de INAMHI solo a nivel de estructura de `results/inamhi_caudal_mensual.csv`.
- **Scripts de descarga (`f0`, `f6a`, `f6e`, `f7a`) y `f3d` (HydroBASINS):** No se ejecutaron descargas externas (los datos crudos ya están en el repositorio) y `f3d` no se corrió por falta de `pyshp`/`shapely` y del shapefile HydroBASINS nivel 10 en el entorno.

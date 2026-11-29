# Transferibilidad entre fuentes de agua potable en modelos de formación de trihalometanos (THM)

**Autores del estudio:** Luis Campozano, Gemini (análisis y código), revisión cruzada pendiente con Claude.  
**Datos públicos:** [US EPA DBP Information Collection Rule (ICR) Auxiliary 1 Database](https://www.epa.gov/dwsixyearreview/supplemental-data-six-year-review-3) (`DBPICR_Aux1.zip`, 16.27 MB, 296 sistemas públicos de agua, julio 1997 – diciembre 1998).

---

## 1. Resumen ejecutivo (lo demostrado cuantitativamente)

1. **Colapso de ecuaciones publicadas sin recalibración (`02_reproduce_amy.py`, n=597 muestras SDS de 108 empresas con cloro libre):**
   - **Amy et al. (1987):** R² = -2.68, RMSE = 51.23 µg/L, sesgo -43.77 µg/L.
   - **Amy et al. (1998) (DOC, Br⁻ en µg/L):** R² = 0.088, RMSE = 25.50 µg/L.
   - **Sohn et al. (2004) (UV254, Br⁻ en µg/L):** R² = 0.200, RMSE = 23.89 µg/L.
2. **Degradación al transferir un modelo recalibrado entre regiones (`02_reproduce_amy.py`):**
   - Ajustado en la Región EPA 4 (agua superficial, n=114, 19 empresas): R² = 0.609, RMSE = 11.35 µg/L (MAPE = 22.7 %).
   - Trasladado al resto de regiones de EE. UU. (agua superficial, n=411): R² = 0.460, RMSE = 18.68 µg/L (**+64.6 % de error**), MAPE = 37.1 %.
3. **Validación estricta fuera de planta y colapso Superficial → Subterránea (`03_cross_source_failure.py`, n=597):**
   - **Leave-One-Utility-Out (LOUO):** R² = 0.371, RMSE = 21.18 µg/L; en 86 empresas con ≥ 3 muestras, el percentil 90 de RMSE alcanza **33.06 µg/L** y el máximo **82.34 µg/L**.
   - **Superficial → Subterránea (n=43):** R² = -3.50, RMSE = 46.90 µg/L, sesgo sistemático de sobrepredicción de **+32.74 µg/L**.
   - Los residuos LOUO correlacionan significativamente con SUVA_RAW (ρ = -0.302, p = 1.3e-13), ΔCl2_SDS (ρ = -0.154, p = 2.4e-4), Br⁻ (ρ = +0.198 en error absoluto, p = 1.1e-6) y alcalinidad (ρ = +0.187, p = 5.1e-6).
4. **Techo cinético y de Machine Learning, y demostración de varianza irreducible (`04_kinetic_model.py`, `05_diagnose_and_plot.py`, n=568, 103 empresas):**
   - **LOUO global:** incluso un `HistGradientBoostingRegressor` con **17 variables** (agua cruda, tratada, operacional y cinética) alcanza solo R² = 0.529 (RMSE = 18.30 µg/L), apenas +0.030 sobre Amy log-lineal (R² = 0.499, RMSE = 18.87 µg/L).
   - **Transferencia Superficial → Subterránea (n=38):** el modelo cinético basado en **cloro total consumido (ΔCl2_tot = Dosis_planta − Cl2_SDS) + SUVA254** reduce el RMSE en **-27.8 %** frente a Amy (25.07 vs. 34.74 µg/L) y supera también al modelo de dos fases (37.30 µg/L) y a HGBR (28.03 µg/L).
   - **Descomposición de varianza irreducible (82 empresas con ≥ 3 muestras, n=537):** el **53.1 % (ICC = 0.531)** de la varianza residual del mejor modelo (HGBR) corresponde a un **sesgo fijo persistente por planta** (rango entre -42.9 y +61.3 µg/L; p10–p90: -9.9 a +19.2 µg/L).
   - **Anclaje con 1 sola muestra local:** calibrar un factor multiplicativo con una única muestra cronológica empeora el error (RMSE sube de 20.93 a 23.69 µg/L) por ruido estacional/operacional.

---

## 2. Tabla comparativa de modelos (fuera de muestra)

| Modelo | LOUO R² (n=568) | LOUO RMSE (µg/L) | LOUO MAE (µg/L) | SW → GW R² (n=38) | SW → GW RMSE (µg/L) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **Amy log-lineal (7 vars)** | 0.499 | 18.87 | 13.24 | -1.851 | 34.74 |
| **Cinético ΔCl2_tot + SUVA** | 0.379 | 21.00 | 15.24 | **-0.484** | **25.07** |
| **Dos fases (rápida/lenta no lineal)** | 0.408 | 20.52 | 14.14 | -2.286 | 37.30 |
| **HGBR (17 vars ICR)** | **0.529** | **18.30** | **12.52** | -0.856 | 28.03 |

---

## 3. Qué significa esto en lenguaje de planta (para el operador)

- **Por qué no basta copiar fórmulas de la literatura:** usar Amy et al. sin calibración local genera errores de 24–51 µg/L sobre un límite regulatorio de 80 µg/L.
- **El riesgo al cambiar de fuente (río ↔ pozo):** un modelo calibrado en agua superficial sobreestima sistemáticamente los THM en agua subterránea (+24.6 a +32.7 µg/L). Incorporar el **cloro realmente consumido** (ΔCl2) corrige parte de ese sesgo porque refleja la menor reactividad del agua subterránea.
- **Por qué no existe aún un modelo universal con datos rutinarios:** más de la mitad (53.1 %) del error restante es una firma propia de cada planta/cuenca que ni TOC, ni UV254, ni SUVA254, ni el bromuro logran capturar.
- **Qué variables faltan en planta para cerrar la brecha:**
  1. **Reactividad espectroscópica diferencial** (ΔUV272 tras cloración o fluorescencia EEMs) que mida *cuánta* MON aromática se destruye efectivamente formando THM.
  2. **Balance exacto de cloro en cada etapa** (separar precloración antes de coagulación de poscloración; en el ICR `DSCFDLVL` está vacío en muestras SDS).
  3. **Calibración multiestacional local** (no basta 1 muestra puntual, que amplifica ruido estacional).

---

## 4. Reproducibilidad

```bash
# 1. Descargar DBPICR_Aux1.zip desde EPA Six-Year Review 3 Supplemental Data
#    https://www.epa.gov/sites/default/files/2017-07/dbpicr_aux1_updated.zip
# 2. Exportar tablas con mdbtools (mdb-export) a thm_work/data/csv/
# 3. Ejecutar en orden:
python3 scripts/01_ingest_icr.py
python3 scripts/02_reproduce_amy.py
python3 scripts/03_cross_source_failure.py
python3 scripts/04_kinetic_model.py
python3 scripts/05_diagnose_and_plot.py
```

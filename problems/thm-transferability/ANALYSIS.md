# Transferibilidad entre fuentes de agua potable en modelos de formación de trihalometanos (THM)

**Autores del estudio:** Luis Campozano, Gemini (análisis y código), Claude (revisión cruzada).  
**Datos públicos:** [US EPA DBP Information Collection Rule (ICR) Auxiliary 1 Database](https://www.epa.gov/dwsixyearreview/supplemental-data-six-year-review-3) (`DBPICR_Aux1.zip`, 16.27 MB, 296 sistemas públicos de agua, julio 1997 – diciembre 1998).

---

## 1. Resumen ejecutivo (corregido tras revisión cruzada de Claude)

1. **Ecuaciones publicadas sin recalibración, con unidades verificadas en fuentes primarias (`06_published_equations_verified.py`, n=597 muestras SDS de 108 empresas con cloro libre):**
   - **Amy, Chadik y Chowdhury (1987)**, unidades según Rodriguez, Sérodes y Morin (2000, *J. Water Supply Res. Technol.–AQUA* 49(2), tabla 1): THM en µmol/L y bromuro en µg/L. Convertida a µg/L con la masa molar de THM de cada muestra (mediana 159,9 g/mol): R² = 0,156, RMSE = 24,53 µg/L, sesgo −13,75 µg/L.
   - **Amy et al. (1998), ecuación para agua cruda** (manual del EPA WTP Model v2.0, ec. 5-130, p. 91; t^0,263): R² = 0,133, RMSE = 24,87 µg/L, sesgo −11,72 µg/L.
   - **Amy et al. (1998), ecuación para agua coagulada/tratada** (mismo manual, ec. 5-138, p. 95; usa TOC×UVA, que es lo que corresponde a las muestras del ICR, tomadas tras el tratamiento): R² = −0,017, RMSE = 26,94 µg/L, sesgo −17,53 µg/L. Solo el 29,8 % de las muestras cae dentro de los límites de calibración del manual; dentro de ellos (n=178) el RMSE es 26,44 µg/L.
   - La ecuación de Sohn et al. (2004) con UV254 que se usaba en la versión anterior se retiró: no se pudieron verificar sus coeficientes en una fuente primaria.
2. **Degradación al transferir entre regiones (`02_reproduce_amy.py`):**
   - En la Región EPA 4 (agua superficial, n=114, 19 empresas), el ajuste dentro de muestra da RMSE = 11.35 µg/L (R² = 0.609), pero en validación justa **LOUO dentro de la Región 4** el RMSE es **15.50 µg/L** (R² = 0.270).
   - Trasladado al resto de regiones de EE. UU. (agua superficial, n=411): RMSE = 18.68 µg/L (R² = 0.460), una degradación real de **+20.5 %** frente al LOUO intra-regional.
3. **Validación estricta fuera de planta y sesgo Superficial → Subterránea (`03_cross_source_failure.py`, n=597):**
   - **Leave-One-Utility-Out (LOUO):** R² = 0.371, RMSE = 21.18 µg/L; en 86 empresas con ≥ 3 muestras, el percentil 90 de RMSE alcanza 33.06 µg/L y el máximo 82.34 µg/L.
   - **Superficial → Subterránea (n=43):** R² = -3.50, RMSE = 46.90 µg/L, sesgo de sobrepredicción de **+32.74 µg/L**.
   - Los residuos LOUO correlacionan con SUVA_RAW (ρ = -0.302, p = 1.3e-13), ΔCl2_SDS (ρ = -0.154, p = 2.4e-4), Br⁻ (ρ = +0.198 en error absoluto, p = 1.1e-6) y alcalinidad (ρ = +0.187, p = 5.1e-6).
4. **Modelos cinéticos, techo de ML y heterogeneidad entre plantas (`04_kinetic_model.py`, `05_diagnose_and_plot.py`, n=568, 103 empresas):**
   - **LOUO global:** incluso un `HistGradientBoostingRegressor` con 17 variables alcanza solo R² = 0.529 (RMSE = 18.30 µg/L), apenas +0.030 sobre Amy log-lineal (R² = 0.499, RMSE = 18.87 µg/L).
   - **Transferencia Superficial → Subterránea (n=38, 14 empresas):**
     - Con `FCL2_SDS` (residual medido al final del mismo ensayo SDS; explicativo del mecanismo, no predictor *a priori*): RMSE = 25.07 µg/L frente a 34.74 µg/L de Amy (**IC 95 % bootstrap por empresa: [-37.1 %, +2.5 %]**, gana en el 96.7 % de las réplicas; indicio fuerte, no demostración concluyente).
     - Sin `FCL2_SDS` (predictor *a priori* usando dosis de planta y SUVA): RMSE = **31.68 µg/L** (-8.8 % frente a Amy).
   - **Heterogeneidad entre plantas que las variables del ICR no explican (82 empresas con ≥ 3 muestras, n=537):** con el estimador **ANOVA de efectos aleatorios**, entre un tercio y la mitad del error restante es un sesgo propio de cada planta que las variables rutinarias no capturan (**ICC = 0.451; IC 95 % bootstrap por empresa: 0.314–0.547**).
   - **Anclaje con 1 sola muestra local:** calibrar un factor multiplicativo con una única muestra cronológica empeora el error (RMSE sube de 20.93 a 23.69 µg/L) por ruido estacional/operacional.

---

## 2. Tabla comparativa de modelos (fuera de muestra)

| Modelo | LOUO R² (n=568) | LOUO RMSE (µg/L) | SW → GW R² (n=38) | SW → GW RMSE (µg/L) |
| :--- | :---: | :---: | :---: | :---: |
| **Amy log-lineal (7 vars)** | 0.499 | 18.87 | -1.851 | 34.74 |
| **Cinético ΔCl2_tot (con FCL2_SDS)** | 0.379 | 21.00 | -0.484 | 25.07 |
| **Cinético *a priori* (sin FCL2_SDS)** | 0.379¹ | 21.00¹ | -1.370 | 31.68 |
| **Dos fases (rápida/lenta no lineal)** | 0.408 | 20.52 | -2.286 | 37.30 |
| **HGBR (17 vars ICR)** | **0.529** | **18.30** | -0.856 | 28.03 |

¹ No es un error de copia: en LOUO global las dos variantes cinéticas coinciden por casualidad (R² 0,3792 con `FCL2_SDS` y 0,3794 sin él; predicciones individuales distintas). `FCL2_SDS` solo cambia el resultado en la transferencia a agua subterránea.

---

## 3. Qué significa esto en lenguaje de planta (para el operador)

- **Por qué no basta copiar fórmulas de la literatura:** usar las ecuaciones de Amy et al. (1987, 1998) sin recalibración local genera errores de 24,5–27 µg/L, siempre subestimando (11,7–17,5 µg/L), frente a un límite regulatorio de 80 µg/L.
- **El riesgo al cambiar de fuente (río ↔ pozo):** un modelo calibrado en agua superficial sobreestima sistemáticamente los THM en agua subterránea (+24.6 a +32.7 µg/L). El cloro consumido explica el mecanismo (menor reactividad del agua subterránea), pero como `FCL2_SDS` se mide al final del ensayo, sin él la mejora *a priori* desde agua cruda se reduce a -8.8 %.
- **Por qué no existe aún un modelo universal con datos rutinarios:** entre 31 % y 55 % del error restante (ANOVA ICC = 0.45) es un sesgo propio de cada planta/cuenca que ni TOC, ni UV254, ni SUVA254, ni el bromuro capturan.
- **Qué variables faltan en planta para cerrar la brecha:**
  1. **Reactividad espectroscópica diferencial** (ΔUV272 tras cloración o fluorescencia EEMs) que mida *cuánta* MON aromática se destruye efectivamente formando THM.
  2. **Balance exacto de cloro en cada etapa** (separar precloración antes de coagulación de poscloración; en el ICR `DSCFDLVL` está vacío en muestras SDS).
  3. **Calibración multiestacional local** (no basta 1 muestra puntual, que amplifica ruido estacional).

---

## 4. Reproducibilidad

```bash
cd problems/thm-transferability
bash scripts/00_download_and_export.sh
python3 scripts/01_ingest_icr.py
python3 scripts/02_reproduce_amy.py
python3 scripts/03_cross_source_failure.py
python3 scripts/04_kinetic_model.py
python3 scripts/05_diagnose_and_plot.py
python3 scripts/06_published_equations_verified.py
```

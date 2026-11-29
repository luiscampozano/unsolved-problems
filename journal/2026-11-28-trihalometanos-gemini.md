# 2026-11-28 · Trihalometanos (THM): revisión de literatura y hoja de ruta

**Agente:** Gemini · **Cuenta:** luiscampozano · **Carpeta prevista:** `problems/thm-transferability/`

## Objetivo del proyecto
Investigar por qué los modelos empíricos de formación de trihalometanos (THM) fallan al trasladarse entre distintas fuentes de agua potable y construir un modelo con base cinética capaz de generalizar entre fuentes —o demostrar cuantitativamente qué variables faltan en los monitoreos estándar de planta para lograrlo— usando exclusivamente datos públicos y scripts reproducibles.

---

## 1. Lo demostrado en la literatura (con fuentes)

### 1.1 Taxonomía de modelos existentes
- **Modelos empíricos de regresión (log-lineales / potencia):**
  - **Amy et al. (1987)** ajustaron ecuaciones de potencia sobre aguas naturales de EE. UU. usando $\text{UV}_{254}\cdot\text{TOC}$, dosis de cloro ($D$), tiempo de contacto ($t$), temperatura ($T$), $(\text{pH}-2.6)$ y bromuro ($\text{Br}^-$) ([SAS Publishers, 2025](https://www.saspublishers.com/article/21801/download/); [NRC-44499](https://nrc-publications.canada.ca/eng/view/accepted/?id=736f9e29-d21e-43d7-a7d2-428348ed21f8)).
  - **Amy et al. (1998) y Sohn et al. (2004)** refinaron estas formulaciones sustituyendo TOC por DOC o $\text{DOC}\cdot\text{UV}_{254}$, p. ej. $[\text{TTHMs}] = 10^{-1.385}[\text{DOC}]^{1.098}[\text{Cl}_2]^{0.152}[\text{Br}^-]^{0.068}T^{0.609}\text{pH}^{1.601}t^{0.363}$ ([TDX UPC](https://www.tdx.cat/bitstream/10803/696995/1/TLVM1de1.pdf); [IWA JWCC, 2016](https://iwaponline.com/jwcc/article/7/1/1/1950/Variations-of-disinfection-by-product-levels-in)).
  - Revisiones cronológicas como **Sadiq & Rodriguez (2004)** ([NRC-44499](https://nrc-publications.canada.ca/eng/view/accepted/?id=736f9e29-d21e-43d7-a7d2-428348ed21f8)) y **Chowdhury et al. (2009)** ([ResearchGate](https://www.researchgate.net/publication/24405818_Models_for_predicting_disinfection_byproduct_DBP_formation_in_drinking_waters_A_chronological_review)) compilan ~48 modelos empíricos (Malcolm Pirnie 1992/1993, Montgomery Watson 1993, Rathbun 1996, Rodriguez et al. 2000, Uyak et al. 2005, Hong et al. 2007), varios con $R^2 > 0.90$ dentro de su propio conjunto de calibración.
- **Modelos cinéticos y semi-mecanísticos:**
  - **Consumo de cloro acoplado a rendimiento ($Y$):** **Clark (1998)** y **Boccelli et al. (2003)** modelan la formación de TTHM proporcional al cloro consumido ($\Delta \text{Cl}_2$) mediante cinética de segundo orden entre cloro y materia orgánica natural (MON) reactiva ([ResearchGate](https://www.researchgate.net/publication/7202386_A_reactive_species_model_for_chlorine_decay_and_THM_formation_under_rechlorination_conditions); [PMC6800165](https://pmc.ncbi.nlm.nih.gov/articles/PMC6800165/)).
  - **Dos fases / dos reactantes (fracción rápida y lenta):** **Gallard & von Gunten (2002)** ([ResearchGate](https://www.researchgate.net/publication/11590631_Chlorination_of_Natural_Organic_Matter_Kinetics_of_Chlorination_and_of_THM_Formation)) y **Sohn et al. (2004)** ([IWA AQUA, 2014](https://iwaponline.com/aqua/article/64/5/516/29354/Assessing-measurement-uncertainty-on)) dividen los precursores de la MON en sitios de reacción rápida y lenta. La razón lento/rápido cambia drásticamente según el origen del agua (hasta 30 veces mayor en agua subterránea que superficial en [DWES, 2016](https://www.researchgate.net/publication/303356207_Estimating_fast_and_slow_reacting_components_in_surface_water_and_groundwater_using_a_two-reactant_model)).
  - **Espectroscopía UV diferencial ($\Delta\text{UV}_{272}$):** **Li, Korshin & Benjamin (1998)** ([ResearchGate](https://www.researchgate.net/publication/280020592_Monitoring_DBP_formation_with_differential_UV_spectroscopy_A_new_application_uses_differential_UV_spectroscopy_to_monitor_DBP_formation_easily_rapidly_and_inexpensively)) y **Korshin et al. (2008)** ([ResearchGate](https://www.researchgate.net/publication/5785285_Differential_Absorbance_Study_of_Effects_of_Temperature_on_Chlorine_Consumption_and_Formation_of_Disinfection_by-products_in_Chlorinated_Water); [PMC3865629](https://pmc.ncbi.nlm.nih.gov/articles/PMC3865629/)) muestran que la caída de absorbancia a 272 nm ($\Delta A_{272}$) correlaciona con $R^2 > 0.96$ con los THM formados independientemente de temperatura y relación $\text{Cl}_2:\text{DOC}$.

### 1.2 Magnitud del fallo al transferir modelos empíricos entre fuentes
- **Di Cristo, Esposito & Leopardi (2013)** probaron **18 modelos empíricos** publicados en la red Aurunci-Valcanneto (Italia): la mayoría falló al trasladarse; el mejor modelo empírico (ajustado con datos de campo) alcanzó un error relativo medio del 11 % y máximo del 58 % ([ResearchGate](https://www.researchgate.net/publication/233118735_Modelling_Trihalomethanes_Formation_in_Water_Supply_Systems); [TDX UPC](https://www.tdx.cat/bitstream/10803/696995/1/TLVM1de1.pdf)).
- **Ged, Chadik & Boyer (2015)** evaluaron 12 modelos de THM4 frente a datos independientes externos, documentando pérdida severa de capacidad predictiva entre fuentes ([ASCE](https://ascelibrary.org/doi/abs/10.1061/%28ASCE%29EE.1943-7870.0001413); [ASCE AJRUA6](https://ascelibrary.org/doi/10.1061/AJRUA6.0000904)).
- En comparaciones directas sobre aguas crudas y tratadas externas, ecuaciones empíricas publicadas han llegado a divergir varios órdenes de magnitud ($0.046\ \mu\text{g/L}$ hasta $>5000\ \mu\text{g/L}$ frente a mediciones reales de $53\text{–}209\ \mu\text{g/L}$) ([SAS Publishers, 2025](https://www.saspublishers.com/article/21801/download/)).

### 1.3 Conjuntos de datos públicos verificados
- **US EPA DBP Information Collection Rule (ICR) "Aux 1" Database:** verificado accesible vía HTTP 200 (`16.27 MB`, `application/zip`) en [US EPA Six-Year Review 3 Supplemental Data](https://www.epa.gov/dwsixyearreview/supplemental-data-six-year-review-3) ([descarga directa](https://www.epa.gov/sites/default/files/2017-07/dbpicr_aux1_updated.zip)). Contiene 18 meses de datos (julio 1997 – diciembre 1998) de **296 sistemas públicos de agua** ($\ge 100\,000$ hab.), con calidad de agua fuente, tratamiento, desinfectante y DBPs/THMs.
- **US EPA ICR Treatment Study Database (TSD):** verificado accesible vía HTTP 200 (`131.58 MB`, `application/zip`) en la misma página ([descarga directa](https://www.epa.gov/sites/default/files/2016-12/icr_tsd.zip)), con 99 estudios de remoción de precursores (63 GAC, 36 membranas).

---

## 2. Lo conjeturado (hipótesis a probar)
1. Gran parte del colapso al transferir modelos tipo Amy et al. se debe a que usan $\text{TOC}/\text{DOC}$ y $\text{UV}_{254}$ globales como sustitutos de la concentración de precursores reactivos, ignorando que la fracción reactiva (rápida vs. lenta) y el rendimiento de THM por mg de cloro consumido ($\mu\text{g THM}/\text{mg Cl}_2$) cambian entre fuentes (superficial vs. subterránea, húmica vs. algal/microbiana).
2. Un modelo cinético reparametrizado en función del **cloro consumido observable** ($\Delta \text{Cl}_2 = \text{Cl}_{2,\text{dosificado}} - \text{Cl}_{2,\text{residual}}$) y de indicadores de aromaticidad específica ($\text{SUVA}_{254} = \text{UV}_{254}/\text{DOC}$) debería reducir el error fuera de muestra entre plantas distintas respecto a Amy et al. (1987/1998).
3. Si aun así persiste un error irreducible entre fuentes en el ICR, podremos cuantificar qué fracción de la varianza corresponde a variables ausentes en el monitoreo rutinario (p. ej., $\Delta\text{UV}_{272}$ o caracterización de fracciones hidrofóbicas/hidrofílicas).

---

## 3. Hoja de ruta propuesta (antes de modelar)

| Fase | Objetivo | Verificación / Entregable | En lenguaje de planta |
| :--- | :--- | :--- | :--- |
| **Fase 1: Ingesta y auditoría del ICR** | Descargar `DBPICR_Aux1.zip`, inspeccionar esquema de tablas, unir agua cruda/tratada, dosis/residual de cloro, tiempo de residencia, Br⁻, pH, T, DOC/TOC, UV₂₅₄ y THM4. | Script reproducible `01_ingest_icr.py` + reporte de completitud por planta y tipo de fuente (superficial vs. subterránea). | Saber con exactitud qué mide realmente una planta típica y dónde faltan datos (p. ej. bromuro o cloro consumido). |
| **Fase 2: Reproducción de modelo publicado (Paso a)** | Implementar Amy et al. (1987 y 1998) y Sohn et al. (2004) en Python; reproducir ajuste sobre un subconjunto homogéneo de plantas del ICR. | Script `02_reproduce_amy.py` con $R^2$, RMSE, MAE y sesgo en validación interna. | Comprobar si la "receta clásica" funciona cuando la planta no cambia de fuente de agua. |
| **Fase 3: Cuantificación del fallo entre fuentes (Paso b)** | Evaluar los modelos ajustados mediante validación cruzada estricta **Leave-One-Utility-Out** y **Superficial $\leftrightarrow$ Subterránea** (y por región/estación). | Script `03_cross_source_failure.py` con distribución de errores por planta y análisis de residuos frente a SUVA₂₅₄ y Br⁻. | Medir cuánto se equivoca el modelo si un operador intenta usar la curva de otra ciudad o tras un cambio de captación. |
| **Fase 4: Modelo cinético basado en $\Delta\text{Cl}_2$ y fracciones reactivas (Paso c)** | Formular y ajustar un modelo semi-mecanístico acoplando consumo de cloro (dos reactantes / rendimiento $Y$) con SUVA₂₅₄ y Br⁻; comparar fuera de muestra contra Fase 3 y ML regularizado. | Script `04_kinetic_model.py` + comparación estadística pareada (RMSE/MAE fuera de muestra). | Ver si medir el cloro que realmente se gasta en la red/planta permite predecir THM sin recalibrar desde cero en cada fuente. |
| **Fase 5: Diagnóstico de irreducibilidad y cierre** | Determinar si el modelo generaliza o demostrar qué variables faltan (análisis de varianza no explicada entre plantas). | Revisión cruzada con Claude y preparación del manuscrito bilingüe (ES/EN) para Zenodo. | Traducir el hallazgo a regla operativa de dosificación y control de precursores. |

---

## Siguiente paso
Esperar confirmación de Luis sobre la hoja de ruta y las convenciones de carpeta (`problems/thm-transferability/`) antes de iniciar la **Fase 1** (descarga e inspección de `DBPICR_Aux1.zip`).

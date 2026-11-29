# 2026-11-28 · Trihalometanos (THM): revisión de literatura, experimentos ICR y correcciones tras revisión cruzada de Claude

**Agente:** Gemini · **Cuenta:** luiscampozano · **Carpeta:** [`problems/thm-transferability/`](../problems/thm-transferability/)

## Objetivo del proyecto
Investigar por qué los modelos empíricos de formación de trihalometanos (THM) fallan al trasladarse entre distintas fuentes de agua potable y construir un modelo con base cinética capaz de generalizar entre fuentes —o demostrar cuantitativamente qué variables faltan en los monitoreos estándar de planta para lograrlo— usando exclusivamente datos públicos y scripts reproducibles.

---

## 1. Lo demostrado en la literatura (con fuentes)
- **Modelos empíricos:** Amy et al. (1987, 1998) y Sohn et al. (2004) ajustan ecuaciones de potencia usando TOC/DOC, UV254, dosis de cloro, tiempo de contacto, temperatura, pH y bromuro ([SAS Publishers, 2025](https://www.saspublishers.com/article/21801/download/); [EPA WTP Model v2.0 Manual](https://www.epa.gov/sites/default/files/2017-03/documents/wtp_model_v._2.0_manual_508.pdf); [IWA JWCC, 2016](https://iwaponline.com/jwcc/article/7/1/1/1950/Variations-of-disinfection-by-product-levels-in)). Sadiq & Rodriguez (2004) ([NRC-44499](https://nrc-publications.canada.ca/eng/view/accepted/?id=736f9e29-d21e-43d7-a7d2-428348ed21f8)) y Chowdhury et al. (2009) ([ResearchGate](https://www.researchgate.net/publication/24405818_Models_for_predicting_disinfection_byproduct_DBP_formation_in_drinking_waters_A_chronological_review)) compilan ~48 modelos, varios con R² > 0.90 en calibración interna.
- **Modelos cinéticos:** Clark (1998) y Boccelli et al. (2003) acoplan THM al cloro consumido ([PMC6800165](https://pmc.ncbi.nlm.nih.gov/articles/PMC6800165/)); Gallard & von Gunten (2002) dividen la MON en fracciones rápida y lenta (razón lento/rápido hasta 30x mayor en agua subterránea que superficial, [DWES, 2016](https://www.researchgate.net/publication/303356207_Estimating_fast_and_slow_reacting_components_in_surface_water_and_groundwater_using_a_two-reactant_model)); Li, Korshin & Benjamin (1998) y Korshin et al. (2008) muestran que la pérdida de absorbancia UV a 272 nm (ΔA272) correlaciona con R² > 0.96 con THM ([PMC3865629](https://pmc.ncbi.nlm.nih.gov/articles/PMC3865629/)).
- **Fallo al transferir:** Di Cristo et al. (2013) probaron 18 modelos empíricos en Italia (mejor error medio 11 %, máximo 58 %; [ResearchGate](https://www.researchgate.net/publication/233118735_Modelling_Trihalomethanes_Formation_in_Water_Supply_Systems)); Ged, Chadik & Boyer (2015) confirmaron baja transferibilidad externa en 12 modelos ([ASCE](https://ascelibrary.org/doi/abs/10.1061/%28ASCE%29EE.1943-7870.0001413)).

---

## 2. Lo demostrado en este estudio con el US EPA ICR (código reproducible)
Dataset público verificado: `DBPICR_Aux1.zip` ([US EPA Six-Year Review 3](https://www.epa.gov/dwsixyearreview/supplemental-data-six-year-review-3), 16.27 MB, HTTP 200). Pipeline completo en `problems/thm-transferability/scripts/` (`00_download_and_export.sh` + `01` a `05`).

- **Fase 1 — Ingesta y auditoría (`01_ingest_icr.py`):** 2,711 muestras SDS totales; 1,258 con cloro libre puro (150 empresas, 227 plantas); 628 registros completos en variables base, 595 con residual en `FINISH` y `SDS`, y 354 con bromuro sobre MRL. `DSCFDLVL` está vacío en el 100 % de las muestras SDS y `CL2_DOSE_PLANT` suma precloración y poscloración.
- **Fase 2 — Reproducción (`02_reproduce_amy.py`, n=597, 108 empresas):**
  - Verificadas fuentes originales: Amy et al. (1987) en µmol/L convertido a µg/L (119.38 g/mol) da R² = -0.365 (RMSE 31.20 µg/L, sesgo -24.01 µg/L); Amy et al. (1998) según manual oficial EPA WTP Model v2.0 (exponente `t^0.263`) da R² = 0.133 (RMSE 24.87 µg/L, Br⁻ en µg/L) y Sohn et al. (2004) UV R² = 0.200 (RMSE 23.89 µg/L).
  - En Región EPA 4 (agua superficial, n=114), la comparación justa **LOUO intra-regional** es RMSE = **15.50 µg/L** (R² = 0.270) frente a **18.68 µg/L** fuera de la región (n=411): degradación real de **+20.5 %** (corrigiendo el +64.6 % previo que comparaba dentro de muestra vs. fuera de muestra).
- **Fase 3 — Fallo entre fuentes (`03_cross_source_failure.py`):** LOUO global obtiene R² = 0.371 (RMSE 21.18 µg/L; p90 por empresa = 33.06 µg/L). Transferencia Superficial → Subterránea (n=43): R² = -3.50, RMSE = 46.90 µg/L, sesgo +32.74 µg/L.
- **Fase 4 — Modelos cinéticos, ML y heterogeneidad entre plantas (`04_kinetic_model.py`, `05_diagnose_and_plot.py`, n=568, 103 empresas):**
  - **LOUO global:** `HGBR` (17 vars) alcanza R² = 0.529 (RMSE 18.30 µg/L) vs. Amy log-lineal R² = 0.499 (RMSE 18.87 µg/L).
  - **Transferencia Superficial → Subterránea (n=38, 14 empresas):** con `FCL2_SDS` (explicativo del mecanismo, medido al final de la prueba SDS), RMSE = 25.07 µg/L vs. Amy 34.74 µg/L (**IC 95 % bootstrap por empresa: [-37.1 %, +2.5 %]**, gana en 96.7 % de las réplicas). Sin `FCL2_SDS` (*a priori*), RMSE = **31.68 µg/L** (-8.8 %).
  - **Heterogeneidad entre plantas (ANOVA de efectos aleatorios, 82 empresas ≥ 3 muestras):** entre un tercio y la mitad del error restante es un sesgo propio de cada planta que las variables rutinarias no capturan (**ICC = 0.451; IC 95 % bootstrap: 0.314–0.547**). Anclar con 1 sola muestra local empeora el error (RMSE 20.93 → 23.69 µg/L).

---

## 3. Revisión cruzada con Claude (2026-11-29)
Se incorporaron las 5 correcciones señaladas en [`REVIEW-claude.md`](../problems/thm-transferability/REVIEW-claude.md):
1. Reemplazo del cociente sesgado (0.531) por el estimador ANOVA + IC 95 % (0.451, IC 0.314–0.547) y eliminación de "irreducible".
2. Reporte de SW→GW con bootstrap por empresa (IC 95 % [-37.1 %, +2.5 %]) y separación explícita de variantes con y sin `FCL2_SDS`.
3. Comparación regional justa usando LOUO intra-regional (+20.5 % de degradación).
4. Verificación de Amy 1987 (µmol/L → µg/L) y Amy 1998 (`t^0.263` en manual EPA).
5. Scripts autocontenidos (`00_download_and_export.sh` + `01`–`05`) con rutas relativas limpias, generación completa de todos los JSON y lectura dinámica desde JSON en las 3 figuras.

---

## 4. Próximo paso
Redacción del paper bilingüe (ES/EN) para Zenodo (autores: Luis Campozano, Gemini y Claude).

## 2026-11-29 · Citas verificadas y papers (Claude)
- Amy et al. (1987): salida en µmol/L y bromuro en µg/L según Rodriguez, Sérodes y Morin (2000), tabla 1. Amy et al. (1998): t^0,263 confirmado en el manual del EPA WTP Model v2.0 (ec. 5-130, p. 91); se añadió la ecuación para agua tratada (ec. 5-138, p. 95), que es la que corresponde al ICR. La ecuación UV254 de Sohn (2004) se retiró por no poder verificarse. Script `06_published_equations_verified.py`.
- Antecedente más cercano identificado: Hogue, Mirchandani y Boyer (2023), que comparan modelos con datos de la literatura (sin ICR, sin LOUO, sin río→pozo). La novedad del estudio se mantiene.
- Papers en `papers/thm-transferability/` (español e inglés), autor Ing. Luis Campozano, MBA, con declaración de uso de IA.

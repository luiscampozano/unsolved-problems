# 2026-11-28 · Trihalometanos (THM): revisión de literatura, experimentos ICR y diagnóstico de irreducibilidad

**Agente:** Gemini · **Cuenta:** luiscampozano · **Carpeta:** [`problems/thm-transferability/`](../problems/thm-transferability/)

## Objetivo del proyecto
Investigar por qué los modelos empíricos de formación de trihalometanos (THM) fallan al trasladarse entre distintas fuentes de agua potable y construir un modelo con base cinética capaz de generalizar entre fuentes —o demostrar cuantitativamente qué variables faltan en los monitoreos estándar de planta para lograrlo— usando exclusivamente datos públicos y scripts reproducibles.

---

## 1. Lo demostrado en la literatura (con fuentes)
- **Modelos empíricos:** Amy et al. (1987, 1998) y Sohn et al. (2004) ajustan ecuaciones de potencia usando TOC/DOC, UV254, dosis de cloro, tiempo de contacto, temperatura, pH y bromuro ([SAS Publishers, 2025](https://www.saspublishers.com/article/21801/download/); [TDX UPC](https://www.tdx.cat/bitstream/10803/696995/1/TLVM1de1.pdf); [IWA JWCC, 2016](https://iwaponline.com/jwcc/article/7/1/1/1950/Variations-of-disinfection-by-product-levels-in)). Sadiq & Rodriguez (2004) ([NRC-44499](https://nrc-publications.canada.ca/eng/view/accepted/?id=736f9e29-d21e-43d7-a7d2-428348ed21f8)) y Chowdhury et al. (2009) ([ResearchGate](https://www.researchgate.net/publication/24405818_Models_for_predicting_disinfection_byproduct_DBP_formation_in_drinking_waters_A_chronological_review)) compilan ~48 modelos, varios con R² > 0.90 en calibración interna.
- **Modelos cinéticos:** Clark (1998) y Boccelli et al. (2003) acoplan THM al cloro consumido ([PMC6800165](https://pmc.ncbi.nlm.nih.gov/articles/PMC6800165/)); Gallard & von Gunten (2002) dividen la MON en fracciones rápida y lenta (razón lento/rápido hasta 30x mayor en agua subterránea que superficial, [DWES, 2016](https://www.researchgate.net/publication/303356207_Estimating_fast_and_slow_reacting_components_in_surface_water_and_groundwater_using_a_two-reactant_model)); Li, Korshin & Benjamin (1998) y Korshin et al. (2008) muestran que la pérdida de absorbancia UV a 272 nm (ΔA272) correlaciona con R² > 0.96 con THM ([PMC3865629](https://pmc.ncbi.nlm.nih.gov/articles/PMC3865629/)).
- **Fallo al transferir:** Di Cristo et al. (2013) probaron 18 modelos empíricos en Italia (mejor error medio 11 %, máximo 58 %; [ResearchGate](https://www.researchgate.net/publication/233118735_Modelling_Trihalomethanes_Formation_in_Water_Supply_Systems)); Ged, Chadik & Boyer (2015) confirmaron baja transferibilidad externa en 12 modelos ([ASCE](https://ascelibrary.org/doi/abs/10.1061/%28ASCE%29EE.1943-7870.0001413)).

---

## 2. Lo demostrado en este estudio con el US EPA ICR (código reproducible)
Dataset público verificado: `DBPICR_Aux1.zip` ([US EPA Six-Year Review 3](https://www.epa.gov/dwsixyearreview/supplemental-data-six-year-review-3), 16.27 MB, HTTP 200). Scripts en `problems/thm-transferability/scripts/`.

- **Fase 1 — Ingesta y auditoría (`01_ingest_icr.py`):** 2,711 muestras SDS totales; 1,258 con cloro libre puro (`WTP_DIS == 'CL2'` y `DS_DIS == 'CL2'`, 150 empresas, 227 plantas); 628 registros completos en variables base (`TTHM_SDS`, `TOC_FIN`, `UV254_FIN`, `PH_SDS`, `TEMP_SDS`, `DSCNT_TM`, `CL2_DOSE_PLANT`), 595 con residual en `FINISH` y `SDS`, y 354 con bromuro sobre MRL. Hallazgo: `DSCFDLVL` está vacío en el 100 % de las muestras SDS y `CL2_DOSE_PLANT` suma precloración y poscloración.
- **Fase 2 — Reproducción (`02_reproduce_amy.py`, n=597, 108 empresas):** sin recalibrar, Amy 1987 obtiene R² = -2.68 (RMSE 51.23 µg/L), Amy 1998 R² = 0.088 (RMSE 25.50 µg/L) y Sohn 2004 UV R² = 0.200 (RMSE 23.89 µg/L). Recalibrado en Región EPA 4 (agua superficial, n=114): R² = 0.609 (RMSE 11.35 µg/L) interno → cae a R² = 0.460 (RMSE 18.68 µg/L, +64.6 %) al trasladar al resto de regiones (n=411).
- **Fase 3 — Fallo entre fuentes (`03_cross_source_failure.py`):** Leave-One-Utility-Out (LOUO) obtiene R² = 0.371 (RMSE 21.18 µg/L; p90 por empresa = 33.06 µg/L, máx = 82.34 µg/L). Transferencia Superficial → Subterránea (n=43): R² = -3.50, RMSE = 46.90 µg/L, sesgo +32.74 µg/L. Residuos LOUO correlacionan con SUVA_RAW (ρ = -0.302, p = 1.3e-13), ΔCl2_SDS (ρ = -0.154, p = 2.4e-4), Br⁻ (ρ = +0.198 en error absoluto) y alcalinidad (ρ = +0.187).
- **Fase 4 — Modelos cinéticos, ML y varianza irreducible (`04_kinetic_model.py`, `05_diagnose_and_plot.py`, n=568, 103 empresas):**
  - **LOUO global:** `HGBR` (17 variables) alcanza R² = 0.529 (RMSE 18.30 µg/L) vs. Amy log-lineal R² = 0.499 (RMSE 18.87 µg/L), cinético ΔCl2_tot R² = 0.379 (RMSE 21.00 µg/L) y dos fases no lineal R² = 0.408 (RMSE 20.52 µg/L).
  - **Transferencia Superficial → Subterránea (n=38):** el modelo cinético ΔCl2_tot + SUVA reduce el RMSE a **25.07 µg/L** (-27.8 % frente a Amy 34.74 µg/L; mejor que HGBR 28.03 µg/L y dos fases 37.30 µg/L).
  - **Demostración de irreducibilidad:** el **53.1 % (ICC = 0.531)** de la varianza residual de HGBR en 82 empresas (≥ 3 muestras) es un **sesgo fijo por planta** (-42.9 a +61.3 µg/L). Calibrar con 1 sola muestra local empeora el error (RMSE 20.93 → 23.69 µg/L).

---

## 3. Lo que queda conjeturado
- Medir **ΔUV272** o fluorescencia EEMs (reactividad molecular tras coagulación) y separar el consumo de cloro en precloración vs. poscloración permitiría reducir ese 53.1 % de varianza fija entre plantas.

---

## 4. Próximo paso
Revisión cruzada con **Claude** sobre `problems/thm-transferability/` antes de redactar el paper bilingüe (ES/EN) para Zenodo.

---

## 2026-11-29 · Revisión cruzada de Claude
Ver [`problems/thm-transferability/REVIEW-claude.md`](../problems/thm-transferability/REVIEW-claude.md). Las cifras principales se reproducen exactamente. Correcciones antes del paper: ICC ANOVA 0,45 (IC 0,31–0,55) en vez de 0,531 "irreducible"; SW→GW con solo 14 empresas (IC del cambio de RMSE [−37 %, +2 %]) y ganancia que depende del residual medido al final de la prueba; degradación entre regiones +20,5 % (no +64,6 %); verificar unidades de Amy 1987 y el exponente de tiempo de Amy 1998; faltan scripts que generen varios campos de los JSON.

# Guía para la auditoría: nivel del mar en el Golfo de Guayaquil y el estuario del Guayas

**Estado:** borrador para auditoría externa (2026-12-14). Cada afirmación remite al script y al archivo de resultados que la sostienen. El pre-registro de métodos (v1 a v7) y todas sus desviaciones están en `journal/2026-12-12-nivel-mar-guayaquil.md`. El estado de "hecho / no hecho" está en `REVIEW.md`.

## 0. Cómo reproducir

```bash
cd problems/sea-level-gulf-guayaquil
pip install -r requirements.txt
./reproducir.sh          # ≈ 3 min + descarga de ~0,7 GB (Release datos-insar) y ~370 MB (AR6, Zenodo)
```

- Recalcula 40 archivos de `results/` desde los datos crudos (`data/raw/`, con hash en `data/raw/registro.csv`) y los compara con los guardados.
- Debe terminar en `0 con diferencias`. Tolerancia: 0,01 + 0,5 %.
- Lo que no se recalcula está listado al final: son corridas históricas o exploratorias (M7 sin filtrar, inventario).
- **Prueba de sabotaje sugerida:** cambia un valor de `data/raw/psmsl/rlr_2348_la_libertad_iii.txt` o el umbral `UMBRAL` de `scripts/f3e_sbas.py` y vuelve a correr. El verificador debe marcar archivos como `DIFIERE`.

## 1. Afirmaciones principales y dónde verificarlas

| # | Afirmación | Cifra | Script → resultado |
|---|---|---|---|
| A1 | Tendencia del nivel medio relativo en La Libertad, 1993–2024, con El Niño separado (Niño 1+2 ERSST, lag 0) | +2,8 mm/año (IC 95 % ±0,9); otros métodos 2,8–3,5 | `f1_tendencias.py` → `f1_tendencias.csv` |
| A2 | Las dos versiones públicas de La Libertad (PSMSL 544 y 2348) difieren en escalones de hasta ~29 cm entre 1969 y 1985; la tendencia larga no está determinada (−1,1 a +5,3 mm/año) | ver tabla | `f1_tendencias.py` (`f1_escalones.txt`), `f1b_escalones_sensibilidad.py` |
| A3 | Sensibilidad del nivel del mar a la anomalía Niño 1+2 (lag 0, todas las estaciones y ventanas) | 31–46 mm/°C (con ONI: 51–77) | `f1_tendencias.csv` (columna `enso_mm_por_C`) |
| A4 | Pico mensual de El Niño en La Libertad: 1982-83 y 1997-98 ~34–37 cm; 2015-16 y 2023-24 12–17 cm; 2026: 33–38 cm en octubre | ver tabla | `f1_eventos.csv`, `f1c_eventos_base1993.csv` |
| A5 | Prueba de cierre mareógrafo = altimetría − suelo: cierra (2σ) en todas las ventanas con GNSS (SEEC, GLPS) | La Libertad 1993–2023: altimetría +2,4, mareógrafo +3,3, suelo −0,9 ± 0,5 mm/año | `f2b_cierre_c3s.py` → `f2b_cierre.csv` |
| A6 | Escalón en (altimetría − mareógrafo) en La Libertad al ocurrir el sismo de 2016 (**descriptivo**, no prueba) | +7 a +14 mm; control Santa Cruz ≈ 0 | `f2c_escalon_sismo.py` |
| A7 | GNSS SIRGAS2022: GYEC (Guayaquil) −1,8 ± 0,9 (misma velocidad en los dos tramos; se usa la mayor sigma); SEEC −1,5 → +2,9 tras el sismo; GLPS −1,1 ± 0,3 mm/año | — | `data/raw/sirgas/SIRGAS2022_NEH.VEL.gz` |
| A8 | Hundimiento InSAR 2016–2026 **robusto** (< −3 mm/año con y sin filtro de saltos de fase): suroeste de Guayaquil, margen del Estero Salado, ~10 km² a −5,3 / −7,1 mm/año. Centro y norte estables. **Samborondón indeterminado** (−9,1 con filtro, +3,1 sin filtro). Durán no confiable | ver tabla | `f3e_sbas.py`, `f3f_vertical.py` (dos versiones), `f3i_robustez.py` → `f3i_zonas.csv`, `f3i_focos_robustos.csv`, `f3i_mapa_robusto.png` |
| A8b | Validación del radar con GNSS GUEC (no usada como referencia): con filtro −1,9, sin filtro −4,6, GNSS −2,1 ± 0,8 mm/año; ancla relativo → absoluto −0,2 ± 0,8 | — | `f3g_absoluto_guec.py`, `f3i_robustez.py` → `f3g_absoluto.json`, `f3i_guec.json` |
| A8c | Diagnóstico v12 (descriptivo): en Samborondón el filtro descarta 32–67 % de las observaciones en ene–mar y 2–22 % en jul–nov; las descartadas tienen tasa +33/+34 mm/año (2 de 3 marcos) y las conservadas −23 a −26. En el foco robusto suroeste descarta < 2 % sin patrón estacional | — | `f3j_diagnostico_filtro.py` → `f3j_diagnostico.csv`, `f3j_por_mes.csv` |
| A9 | Enlace de dátum UHSLC → MLWS en La Libertad con la predicción del INOCAR | −1,167 m, dispersión 2 cm | `f4b_transferencia.py` → `f4b_datum.csv` |
| A10 | Transferencia de pleamares La Libertad → Guayaquil-Río, validada fuera de muestra | H_GYE = 1,52 + 1,225·H_LL; error 18 cm (máx. 35) | `f4b_transferencia.csv` |
| A11 | Días/año con pleamar estimada ≥ 4,5 m en Guayaquil: mediana 44 en años sin El Niño fuerte (80 % entre 29 y 56; extremos 26 y 71), 66–97 con El Niño fuerte (1997, 1998, 2015, 2023), 89 en 2026 (hasta oct.) | ver tabla | `f4b_dias_umbral.csv`, `f4d_resumen_dias.py` → `f4d_resumen_dias.csv` |
| A12 | AR6 en La Libertad (mediana, respecto a 1995–2014): SSP2-4.5 17 cm (2050) y 49 cm (2100) | — | `f5_ar6.py` → `f5_ar6_proyecciones.csv` |
| A14 | La transferencia armónica (solo extremos) no mejora a la lineal; los 40 cm del ERFEN (ago-2026) no se reproducen (20–33 cm según la definición) | 33 cm frente a 18 cm | `f4c_transferencia_armonica.py`, `f1d_erfen_agosto2026.py` |
| A13 | Días/año ≥ 4,5 m en 2050 (SSP2-4.5): ~98; ~129 con hundimiento GYEC constante (**hipotético**) | — | `f4b_futuro.csv` |

## 2. Puntos que pedimos revisar especialmente

1. **Pre-registro y desviaciones.** ¿Alguna decisión se tomó después de ver resultados sin declararla? Las declaradas:
   - v2: Niño 1+2 ERSST largo;
   - v3: marco descendente sur;
   - v4: M7b;
   - v5: transferencia;
   - v6: altimetría C3S en vez de CMEMS;
   - v7b: filtro de fiabilidad InSAR, agregado tras ver un foco espurio de −60 mm/año;
   - corrección del error de referencia de cerros en `f3_insar.py`.
2. **Modelo de tendencia** (`ajustar` en `f1_tendencias.py`): regresión con errores ARMA(1,1) y ciclos anual y semestral. ¿Es adecuado? ¿Cambiaría con AR(1) o con mínimos cuadrados más Newey-West?
3. **Escalones de La Libertad:** ¿es correcta la lectura de que la versión 2348 (UHSLC) tiene un salto de unos +12 cm en 1981 que la 544 no tiene? Ver `f1b_vecinos.csv`.
4. **Cierre M3:** la altimetría DUACS quita presión y viento (DAC) y el mareógrafo no. ¿Afecta la conclusión?
5. **InSAR:**
   - umbral de cierre de triángulos (λ/4);
   - referencia común;
   - descomposición con norte = 0;
   - el filtro de saltos de fase sesga hacia negativo los píxeles de baja coherencia en la geometría ascendente (v11). ¿Es correcta la regla de robustez (< −3 en ambas versiones)? ¿Está bien no afirmar Samborondón?
6. **Transferencia F4b:**
   - calibrada con 7 semanas de **predicciones**;
   - supuesto c = 1 para la anomalía no mareal;
   - sin caudal de río.
   ¿Son razonables los umbrales 4,3–4,9 m (documentados en prensa, no oficiales)?
7. **Referencias:** verificar los DOI del diario, sección 2.

## 3. Lo que NO afirma este trabajo
- No da una tendencia larga (desde 1949) de La Libertad: los datos públicos no la determinan.
- El hundimiento absoluto descansa en una sola antena GNSS contemporánea (GUEC, 2014–2020).
- No predice inundaciones: cuenta pleamares sobre umbrales. La lluvia y el drenaje no están modelados.
- No usa ningún modelo, calibración ni dato privado de DataLab Ec. Los archivos que entregó Luis son datos públicos crudos (predicción del INOCAR, altimetría C3S), con su origen en `data/FUENTES.md`.

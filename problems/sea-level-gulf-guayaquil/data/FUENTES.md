# Fuentes de datos

Cada descarga se registra con URL, fecha (UTC) y SHA-256 del archivo. Solo fuentes públicas.

| Archivo | URL | Fecha (UTC) | SHA-256 (16) | Uso |
|---|---|---|---|---|
| (listado en línea, no guardado) | https://psmsl.org/data/obtaining/rlr.monthly.data/filelist.txt | 2026-12-13 01:15 | a0266c0a00ad226c | inventario F0 |
| (listado en línea, no guardado) | https://geodesy.unr.edu/NGLStationPages/DataHoldings.txt | 2026-12-13 01:15 | — | inventario F0 |

Pendiente para F0: PSMSL 2348, 1645 y 1472 (RLR mensual), UHSLC 091 (horario y diario), NOAA CPC ONI y Niño 1+2.
Pendiente de terceros: serie horaria Guayaquil-Río (INOCAR, por solicitud) y CMEMS L4 (cuenta Copernicus Marine de Luis).

## Predicciones de marea del INOCAR (entregadas por Luis, 2026-12-12)
- `data/raw/inocar/prediccion_mareas_2026-10-26_2026-12-13.csv`: **predicción** oficial del INOCAR de pleamares y bajamares (no mediciones). Período 26-oct a 13-dic-2026. Hora de Ecuador. Metros sobre MLWS. Puertos: Guayaquil-Río (cp 374), La Libertad (71), Manta, Esmeraldas, Puerto Bolívar, Bahía de Caráquez y Santa Cruz.
- Origen: servicio público de predicción de mareas del INOCAR. Lo guardaron los robots de DataLab Ec. Es solo el dato crudo público: no se usa ningún modelo ni cálculo de DataLab.

## Altimetría satelital C3S (entregada por Luis, 2026-12-14)
- `data/raw/c3s/sla_c3s_vDT2021_la_libertad_santa_cruz_1993_2023.csv`: Copernicus Climate Change Service (C3S), Climate Data Store, conjunto `satellite-sea-level-global` (vDT2021, DUACS "two-satellite"). Anomalía diaria del nivel del mar, 1993-01-01 a 2023-09-08.
  - La Libertad: celda 2,125° S, 81,125° O, a unos 15 km del mareógrafo.
  - Santa Cruz: celda 0,875° S, 90,375° O.
  - También trae la media de unos 1° (5 × 5 celdas de mar).
- Lo descargaron los robots de DataLab Ec (script público `nivel_mar_sat.py`, rama `nivel-mar-sat` de `simulador-mazar`). Es dato público crudo; no se usa ningún modelo de DataLab.

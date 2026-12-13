# Revisión honesta — qué está hecho y qué no

Estado al final de la sesión 2 (2026-12-12). Diario: `journal/2026-12-12-nivel-mar-guayaquil.md`.

## Hecho (calculado, con script y datos públicos en el repo)

| Paso | Resultado principal | Script → salida |
|---|---|---|
| F0 inventario y descargas | PSMSL, UHSLC, NOAA, SIRGAS2022 con hash | `f0_inventario.py`, `f0_descargar.py` → `data/raw/registro.csv` |
| F1 tendencia (M1, M2a, M2b) | La Libertad 1993–2024: 2,8–3,5 mm/año según el método; con El Niño separado, 2,8 ± 0,9 | `f1_tendencias.py` → `results/f1_tendencias.csv` |
| F1 escalones de dátum | Las dos versiones públicas de La Libertad difieren en escalones de hasta 29 cm (1969–1985); la tendencia larga no está determinada | `f1_tendencias.py`, `f1b_escalones_sensibilidad.py` |
| M4 huella de El Niño | Pico 34–39 cm en 1982-83 y 1997-98; 12–25 cm en 2015-16 y 2023-24; **2026: 33–38 cm en octubre y subiendo** | `f1_tendencias.py`, `f1c_eventos_base1993.py` |
| GNSS (parte de F2) | SEEC (La Libertad) −1,5 → +2,9 mm/año tras el sismo de 2016; GYEC (Guayaquil) −1,8 ± 0,7 | SIRGAS2022 en `data/raw/sirgas/` |
| F5 proyecciones AR6 | La Libertad, SSP2-4.5: 17 cm a 2050, 49 cm a 2100 (respecto a 1995–2014) | `f5_ar6.py` → `results/f5_ar6_*.csv` |
| F4b pleamares sobre umbral en Guayaquil | Transferencia validada (error 18 cm). Años normales: 30–60 días/año con pleamar ≥ 4,5 m; El Niño los duplica; 2026 ya tiene 89 días (hasta oct). 2050 SSP2-4.5: ~98 días/año (129 con hundimiento GYEC, hipotético) | `f4b_transferencia.py` → `results/f4b_*` |
| F4a pleamares La Libertad | Las pleamares no suben más rápido que el nivel medio; la marea es estable | `f4a_pleamares_la_libertad.py` |

## En curso
- **F3 InSAR Guayaquil (preliminar):** ascendente y descendente norte terminados; descendente sur en curso.
  - En la ascendente, el sur de la ciudad se aleja del satélite unos 4,5 mm/año más que el centro y el norte.
  - Las cifras de Durán y Samborondón no son consistentes entre geometrías (probables saltos de fase entre zonas separadas por el río).
  - **Todavía no hay una cifra de hundimiento de Guayaquil que se pueda afirmar.**
  - Se corrigió un error en la variante de referencia de cerros (ver diario).

## No hecho y por qué
- **Prueba de cierre (F2):** el script `f2_altimetria.py` está listo, pero el repo no tiene las credenciales de Copernicus Marine con los nombres esperados (la prueba del 2026-12-13 01:58 UTC lo confirmó).
- **Validación de F4 con medición directa en Guayaquil:** la serie medida del mareógrafo del río no es pública. F4b usa la predicción del INOCAR más la transferencia desde La Libertad.
- **Tendencia larga de La Libertad:** requiere el historial de nivelaciones y dátum del INOCAR.
- **Discrepancia con el ERFEN** (40 cm en agosto de 2026 frente a nuestra media mensual de 15 cm): sin aclarar.
- **Auditoría de Gemini Hydrogen y paper:** solo al final.

## Supuestos e hipótesis a la vista
- Proyección de Guayaquil con el hundimiento de GYEC constante hasta 2100: **hipotética**.
- GYEC mide un edificio de 3 pisos, no necesariamente los rellenos de la ciudad.
- InSAR sin corrección atmosférica; descomposición vertical/este suponiendo movimiento norte despreciable.

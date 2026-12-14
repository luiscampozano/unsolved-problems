# Respuesta a la auditoría de Gemini Hydrogen (14-dic-2026)

**Informe auditado:** [`2026-12-14-gemini-hydrogen.md`](2026-12-14-gemini-hydrogen.md)

**Resultado del auditor:**
- 12 afirmaciones correctas, 6 dudosas y 0 incorrectas.
- 2 de 2 sabotajes detectados.
- 37 de 39 archivos reproducidos con otra versión de pandas.

Todos los cambios están registrados como **v14** en el diario (`journal/2026-12-12-nivel-mar-guayaquil.md`) y se hicieron **después** de leer la auditoría.

## Afirmaciones calificadas como dudosas

| ID | Observación del auditor | Respuesta | Cambio |
|---|---|---|---|
| A7 | La sigma de GYEC sale ±0,7 o ±0,9 según el tramo de SIRGAS2022, y no es la misma en todos los documentos. | Aceptada. SIRGAS2022 da la misma velocidad (−1,79 mm/año) en los dos tramos; solo cambia la sigma. Regla única y declarada: se usa la mayor sigma (conservador). | `f5_ar6.py` y `f3g_absoluto_guec.py` aplican la regla. GYEC queda en ±0,9 en paper, guía y REVIEW; GUEC sigue en ±0,78. Los días con hundimiento hipotético (129) no cambian, porque usan la velocidad y no la sigma. |
| A8b | En la versión sin filtro, el error por píxel (y por tanto la máscara `su <= 5`) venía de la red filtrada. | Aceptada; era un error de implementación. | `f3e_sbas.py` calcula `se_sin_filtro` con los residuos propios de la versión sin filtro, y `f3f_vertical.py` lo usa con `F3_SIN_FILTRO=1`. Efecto: Samborondón sin filtro pasa de +3,20 a +3,14 mm/año, y desaparece un foco robusto pequeño (0,27 km²). El foco del suroeste (10 km², −5,3 / −7,1) y la clasificación de las zonas **no cambian**. |
| A8d | Un solo punto GNSS (GUEC, hasta 2020) no justifica preferir la versión con filtro en general ni leer todas las cifras como absolutas. | Aceptada. | Se reescribió el párrafo de validación (ES y EN): el contraste es de un punto, solo se afirma lo robusto a ambas versiones, y la lectura absoluta supone que el ancla vale para toda la conurbación. En el resumen, "validado con" pasa a "contrastado en un punto con". |
| A10 | La transferencia se calibró y validó con predicciones, no con mediciones, y no incluye el caudal. | Coincidimos; ya estaba declarado en Limitaciones. | Sin cambio de método: no hay serie medida pública en Guayaquil. Sigue siendo la validación pendiente más importante. |
| A11 | El rango "30–60 días en años normales" era impreciso (hay años con 26–29 y con 63–71). | Aceptada. | Nuevo script `f4d_resumen_dias.py` → `f4d_resumen_dias.csv`. Años sin El Niño fuerte (25, cobertura ≥ 90 %): mediana 44 días, 80 % entre 29 y 56, extremos 26 (1996) y 71 (2014). Años de El Niño fuerte (1997, 1998, 2015, 2023): 66–97, mediana 79. Se usa en el resumen, los resultados, la guía y el REVIEW. |
| Ref. ERSST | Se citaba ERSSTv5 pero se usa ERSSTv6. | Aceptada. | Cita cambiada a Huang et al. (2025), *J. Climate* 38, 1105–1121, doi:10.1175/JCLI-D-23-0707.1 (verificado en Crossref). |

## Otras observaciones

| Observación | Respuesta |
|---|---|
| A4: 1997–98 en La Libertad es 34–37 cm, no 36–37; el 39 del resumen es Galápagos. | Aceptada. El texto dice ahora 34–37 cm en La Libertad y 38–39 cm en Galápagos, y el resumen lo aclara. |
| "Claude Opus 5.5" en Contribuciones debería cambiarse por la versión real. | No se cambia: Claude Opus 5.5 es el modelo que hizo este trabajo. |
| `f2b_series_mensuales.csv` cambia de encabezado entre pandas 3.0.5 y 3.1.2. | Aceptada. `f2b` escribe el índice sin nombre. |
| `alt_ic95` difiere (29,92 frente a 30,94) en el tramo de 24 meses de Santa Cruz con Baltra-B. | Es sensibilidad numérica de un tramo muy corto. La tendencia, el suelo estimado y el veredicto de cierre no cambian. Queda registrada en el diario. |
| `f1_escalones.txt` se escribe en dos pasos (`write_text` y luego append). | No se cambia. En una corrida interrumpida, el verificador detectaría el archivo incompleto. |
| Sugerencia sobre AR(1) frente a ARMA(1,1). | Gracias por la comprobación: las tendencias e intervalos coinciden. Se mantiene ARMA(1,1), que es el modelo pre-registrado. |

## Estado tras la respuesta
- Reproducción: **40 de 40 archivos idénticos**, en local y en GitHub Actions (corrida 49369122893). Hay un archivo nuevo: `f4d_resumen_dias.csv`.
- Paper: 10 páginas en español y 9 en inglés, recompilados.
- Ninguna conclusión principal cambia. El único hallazgo firme de hundimiento sigue siendo el suroeste de Guayaquil (margen del Estero Salado).

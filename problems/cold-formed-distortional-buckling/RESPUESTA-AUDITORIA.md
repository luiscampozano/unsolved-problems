# Respuesta a la auditoría de Gemini (2026-12-08)

Auditoría: `AUDITORIA-GEMINI.md`. Resultado: 14 correctas, 7 dudosas y 1 incorrecta, de 22.

Cambios: `REVIEW.md`, `paper/borrador-es.md`, `paper/fig_esquina.py` y `scripts/f5_montecarlo_lineal.py` (solo el comentario). Script nuevo: `scripts/resumen_estadisticas.py` → `results/resumen.json`, la única fuente de las cifras resumen, con un solo criterio: el distorsional controla si Pnd < Py.

| # | Veredicto de Gemini | Qué hicimos |
|---|---|---|
| A4 | dudoso | **Aceptado.** Los cuatro defectos de pyCUFSM quedan listados uno por uno. El cuarto (resortes) tiene parte del formato corregida (`parche_resortes`) y un error en el código compilado sin corregir: no se usan resortes. |
| A6 | dudoso | **Aceptado.** Se aclara que el cociente 1,0015 es sobre los 65 perfiles con mínimo nítido, y que los otros 23 son la razón de usar Lcr_mano. |
| B1 | **incorrecto** | **Aceptado.** Son **69/88**, no 68. El filtro Pnd/Py < 0,999 dejaba fuera G150x50x20x4 (0,9991). Se unificó el criterio en Pnd < Py y se recalcularon todas las cifras. Cambios: B3 queda en 0,841–0,920 con media 0,873, sin cambio; 67/69 pierden más del 10 %; el Monte Carlo no cambia. |
| B2 | dudoso | **Aceptado.** (1) R = 3e llega a 0,960 con n = 69. (2) Se declara como limitación que **no** se modelaron el paralelismo asimétrico (§6.1.9) ni las flechas y el torcimiento (§6.1.11–6.1.13). (3) Para e > 5 mm, el uso de ±2 mm es correcto: la norma impresa (§6.1.6) dice "para espesores mayores la tolerancia debe ser de ± 2 mm". |
| B4 | dudoso | **Aceptado.** Se declara la convención: error = (lineal − real)/real, de −1,5 % a +0,5 %. Con la de Gemini (real − lineal) son −0,4 a +1,4 puntos. Las dos describen los mismos datos. |
| B6 | dudoso | **Aceptado.** Los resúmenes filtran n = 69 en `resumen_estadisticas.py` (CV 0,019–0,042, igual que antes) y se enfatiza el carácter exploratorio y los supuestos no medidos. |
| B7 | dudoso | **Aceptado.** Queda formulada solo como hipótesis prioritaria para muestreo y ensayos en Ecuador, sin generalizar los resultados de dos secciones de EE. UU. |
| C4 | dudoso | **Aceptado.** Queda como nota exploratoria de cotas, no como resultado del catálogo. |
| Referencias | — | **Aceptado.** Se agregan al borrador: AISI S100, AISI S240/ASTM C955, EN 1090-2, Zeinoddini & Schafer, Sadovský & Kriváček 2017, Aktepe & Guldur Erkal 2023 y los datos completos de Zhao & Schafer 2017. |
| Novedad y privacidad | confirmadas | Sin cambios. |

Las afirmaciones correctas (A1–A3, A5, A7, B3, B5, B8, B9, C1–C3, D1, D2) no se tocaron.

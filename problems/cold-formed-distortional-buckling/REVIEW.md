# Afirmaciones y nivel de evidencia (para revisión externa)

Estado al 2026-12-08, revisado tras la auditoría de Gemini (`AUDITORIA-GEMINI.md`; respuesta en `RESPUESTA-AUDITORIA.md`). Todo número sale de un script del repo. Las cifras resumen se recalculan con `scripts/resumen_estadisticas.py` → `results/resumen.json`, con una sola definición: **el distorsional controla si Pnd < Py (estricto)**.
Tipos: **V** = verificado contra una fuente publicada o una solución analítica independiente; **C** = calculado con un modelo validado (reproducible); **X** = exploratorio, depende de supuestos no medidos; **H** = conjetura.

## A. Herramientas y validación
| # | Afirmación | Tipo | Evidencia |
|---|---|---|---|
| A1 | Las curvas DSM distorsionales (columna y viga) reproducen los ejemplos de la AISI DSM Design Guide CF06-1 (Pnd 19,6 kip; Mnd 93 y 103 kip-in) | V | `validacion/v01`, `v06` |
| A2 | La solución a mano de Schafer (columna y viga) reproduce los 21 valores intermedios publicados (9CS2.5x059) | V | `v02`, `v06` |
| A3 | El FSM (pyCUFSM 0.2.0 con dos parches) reproduce Pcrl/Py = 0,12, Pcrd/Py = 0,27 (en Lcr_mano), Mcrd/My = 0,85, Mcrl/My = 0,67 y Euler global (error ≤ 0,13 % para L ≥ 400 in) | V | `v01`, `v02`, `v06` |
| A4 | pyCUFSM 0.2.0 tiene cuatro defectos, documentados: (1) no funciona con NumPy 2 (se fija numpy<2); (2) `c_section` deja el labio superior más corto en t (se usa `nodos_g`); (3) `strip` falla con varios términos m (`parche_modos_multiples_m`); (4) los resortes fallan, por un formato de 9 columnas, corregido por `parche_resortes`, y por un error en el código compilado `spring_assemble` que sigue sin corregir: no se usan resortes | V | `src/fsm_core.py` (comentarios) |
| A5 | Malla: con el doble de nodos, Pcrd cambia ≤ 0,1 % | C | `v03` |
| A6 | En L = Lcr_mano, el modo FSM es distorsional en 88/88 perfiles (compresión). En los 65 perfiles con mínimo distorsional nítido en compresión, Pcrd(Lcr_mano) / Pcrd(mínimo) = 1,0015 de media (0,998 a 1,012). Los otros 23 no tienen mínimo nítido, y por eso se usa Lcr_mano (DSM Design Guide, §3.3.2) | C | `v03`, `results/f2` |
| A7 | Propiedades de sección: el método de pared delgada y el polígono real coinciden (Sx con diferencia ≤ 0,4 %; el cociente entre esquina y nominal coincide en 4 cifras) | V | `v07` |

## B. Resultados sobre la NTE INEN 1623 (compresión pura, apoyos simples, fy = 250 MPa)
| # | Afirmación | Tipo | Evidencia |
|---|---|---|---|
| B1 | El distorsional controla (Pnd < Py, estricto) en 69/88 perfiles G del Anexo A. Antes se informó 68 por un filtro Pnd/Py < 0,999 que dejaba fuera G150x50x20x4 (0,9991) | C | `results/resumen.json` |
| B2 | Con una tolerancia a la vez (n = 69), el espesor −5 % es la más influyente (Pnd 0,920–0,950), seguida de la pestaña −1,5 mm (0,951–0,989) y R = 3e (hasta 0,960). Los ángulos ala-alma ±2° simétricos son despreciables (≤ 0,2 %). Para e > 5 mm, ala y pestaña usan ±2 mm (INEN §6.1.6). **No se modeló** el paralelismo asimétrico entre alas (§6.1.9) ni las flechas o el torcimiento (§6.1.11–6.1.13) | C | `results/resumen.json` |
| B3 | La peor esquina de la caja de tolerancias reduce Pnd a 0,841–0,920 (media 0,873) en esos 69 perfiles; 67/69 pierden más del 10 % | C | `results/resumen.json` |
| B4 | La superposición lineal predice la esquina con error (lineal − real)/real de −1,5 % a +0,5 %; con la convención real − lineal, son −0,4 a +1,4 puntos | C | `results/resumen.json` |
| B5 | La fórmula a mano sobrestima la sensibilidad al labio en 1,53× de media (1,13 a 4,3); no sirve para auditar | C | `v03` |
| B6 | Exploratorio, con supuestos fuertes no medidos (normales, centradas en el nominal, independientes y truncadas; σ = tol/2 o tol/3): en los 69 perfiles, el CV de Pnd es 0,019–0,042, dentro del CV 0,05 que supone la AISI | X | `scripts/f5_montecarlo_lineal.py`, `results/resumen.json` |
| B8 | Con Grado 340, el distorsional controla en 79/88 y la peor esquina (por superposición lineal) queda en 0,839–0,907: las conclusiones no dependen del grado | C | `results/f2_fy340`, `scripts/f3_lineal_fy340.py` |
| B7 | Hipótesis prioritaria para muestreo y ensayos en Ecuador: el riesgo práctico estaría en un sesgo sistemático del ESPESOR. Los sesgos geométricos medidos en dos secciones de EE. UU. (B9) no fueron dañinos, pero eso no se generaliza a otras plantas ni países | H | B3 + B6 + B9 |
| B9 | Los sesgos de geometría medidos en C reales de EE. UU. (Zhao & Schafer 2016/2017), aplicados al catálogo INEN, cambian Pnd entre -2,6 % y +6,1 %. El labio cerrado unos 10° sube Pcrd (mediana de 3 a 9 %, hasta 21 %) | C (datos publicados) | `results/f7/actions` |

## C. Flexión, eje fuerte (correas sin restricción del panel)
| # | Afirmación | Tipo | Evidencia |
|---|---|---|---|
| C1 | El distorsional controla en 17/88 perfiles (series ×89×20, almas de 254–305 mm) | C | `results/f2m/actions` |
| C2 | La peor esquina reduce Mnd a 0,850–0,870 en esos 17 | C | `results/f3m/actions` |
| C3 | En perfiles pequeños y gruesos, la misma esquina reduce My hasta 23 % (G100x50x25x5: 0,773) por las tolerancias absolutas de altura y ala y por R = 3e | V (sección) | `v07`, `results/f3m` |

| C4 | Nota exploratoria: 4 perfiles, solo succión, solo las cotas k_φ = 0 e ∞, sin rigidez finita. La plancha unida al ala traccionada cambia Mcrd del ala libre comprimida solo 1–5 %, y la pérdida relativa por tolerancias casi nada. No es un resultado general del catálogo | X | `scripts/f6x_restriccion_panel.py` |

## D. Contraste con ensayos (Santos 2017, COPPE/UFRJ; 23 columnas, falla D, extremos empernados)
| # | Afirmación | Tipo | Evidencia |
|---|---|---|---|
| D1 | Pcr.D de ANSYS queda entre nuestro FSM con apoyos simples (0,76×) y con empotramiento (1,43×) | C | `v04`, `v05` |
| D2 | El DSM sobrestima esas columnas (Pu/Pnd = 0,79 con apoyos simples). Por eso B y C se presentan como cambios relativos | C | `v05` |

## Puntos débiles conocidos
- Solo hay compresión pura y flexión pura, con apoyos simples y sin restricción de paneles (k_φ).
- Las distribuciones de B6 son supuestas: los datos de lotes reales son privados y no están en el repo.
- La clasificación geométrica de modos falla en flexión; ahí solo se usa la definición Lcr_mano.
- No hay ensayos de perfiles fabricados en Ecuador.
- Novedad: el antecedente más cercano es Fischer & Schafer (2016, SSRC): Monte Carlo con tolerancias de EE. UU., 3 secciones, sin criterio de auditoría. Ver los diarios.

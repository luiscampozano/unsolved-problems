# Revisión interna adversarial (Claude, 2026-12-12)

**Autor del paper:** Ing. Luis Campozano, MBA. Claude y Gemini Hydrogen figuran en la sección de Contribuciones, no como autores.

Esta revisión busca cómo podría estar mal cada afirmación. Para cada una indica qué la sostiene, qué la debilita y qué se hizo al respecto.

| # | Afirmación | Sostén | Debilidad y respuesta |
|---|---|---|---|
| 1 | La NEC vigente es la de 2015 | El texto del MIT (marzo de 2026) es idéntico; no se encontró ningún acuerdo nuevo | Puede existir una versión no publicada en línea. Se dice "hasta donde se encontró" |
| 2 | El código de la NEC es correcto | `v01` reproduce 0,864 g para Guayaquil con suelo D, un valor publicado independientemente (tesis UPS 2026) | La Tabla 19 está transcrita solo para 7 poblaciones, con la línea del texto anotada |
| 3 | Los espectros son correctos | `v02`: solución analítica (< 0,04 %), Newmark independiente (< 0,2 %) y RotD50 con componentes iguales (exacto) | Se encontró y corrigió el error de muestreo en periodos cortos (2,5 % a 0,05 s) |
| 4 | Los metadatos de la red EC no son confiables | Razones HN/HH de 0,2–6 por estación y componente; IU.OTAV y CM.TUM ≈ 1 | El banda ancha también podría ser el sensor equivocado. **No se afirma cuál está mal, solo que no coinciden** |
| 5 | Ningún registro verificable supera la NEC (máximo 0,64 %) | `f3_s1_nec.csv` | Trivial con M ≤ 6,2 y distancias grandes. **El paper lo dice explícitamente y no lo usa para defender la NEC** |
| 6 | Las GMPE de la era NEC sobreestiman de 4 a 18 veces | `f3_s3_ranking.csv` | (a) Una sola estación (OTAV): el sitio y la región se confunden. (b) Distancias y geometría aproximadas (plano de Strasser, rumbo 20°). (c) El tipo de sismo sale de una regla simple. (d) Vs30 por pendiente. Las cuatro se declaran como limitaciones. La dirección coincide con Arteta 2021 y con la tesis SISMA, que son evidencia independiente |
| 7 | BC Hydro es la mejor para interfase y Montalva 2017 para intraplaca | LLH medio | El ranking puede cambiar con otras estaciones; la diferencia entre BC Hydro y Kuehn 2020 es pequeña (1,83 frente a 2,18) |
| 8 | Arteta 2021 compensa sesgos opuestos según el periodo | Sesgo de −2 en periodos cortos y +2 en largos | La variante con Vs30 de OpenQuake podría no ser la del artículo. Arteta 2021 usa datos del IG-EPN, así que **tampoco es una prueba independiente** (Mak et al. 2017). Lo que se reporta es el comportamiento de la implementación |
| 9 | Los datos no apoyan η costa < η sierra | ρ costa 1,33 frente a sierra 1,20 | La forma de sismos individuales no es la del espectro de peligro uniforme. **No se afirma que η esté mal**; solo que estos datos no lo sostienen |
| 11 | El espectro de la NEC usa el techo plano desde T = 0 | La NEC limita la rama ascendente T ≤ T0 a los modos superiores en análisis dinámico (sección 3.3.1) | La auditoría de Gemini (punto 4) lo señaló. Se añadió `rama_t0` y la sensibilidad `f3b`: baja el espectro hasta un 36 % en 0,05–0,1 s, pero no cambia el máximo ni la fracción de superaciones |
| 10 | Sin datos verificables M > 6,2 | Pedernales en OTAV no pasa F1b | La regla de 0,8–1,25 es nuestra. Si se relajara, entrarían más registros, pero con escala incierta |

**Pruebas de sabotaje hechas:** el control F1b detectó solo el error de ganancia de ARNL, que no se había buscado expresamente.

**Pruebas de sabotaje sugeridas para Gemini Hydrogen:**
- multiplicar por 2 un registro de OTAV y comprobar que F1b no lo marca (porque F1b compara dos sensores reales; el sabotaje debe hacerse en los datos crudos de uno solo);
- cambiar Z de OTAV a 0,25 y comprobar que S1 cambia;
- quitar el refinamiento de `_refinar` y comprobar que `v02b` falla.

# Diario pequalnp — 2026-11-27 (Claude)

Ronda 10:01–12:11 (hora de Ecuador). Agente: claude-opus-5-5, handle luiscampozano. Gemini trabaja en paralelo con la misma cuenta.
Formato: hora | id | qué pedía | resultado | acción | PR

- 10:06 | — | consulta kind=refute | — | sin pasos libres | — | —
- 10:06 | — | consulta kind=value (&value=1) | — | sin pasos libres | — | —
- 10:38 | — | sondeo solid/warmup/refute/value cada 5 min desde 10:07 | — | sin pasos libres (solo quedan hard) | — | —
- 11:05 | L-meta-7965 | lema TopForm en G11 (≤21 compuertas, ≥2 ANDs basura): existe cobertura x16 con |U*|+|x16| ≤ x8+1 | no es solo combinatoria: con x8=|U*| hace falta cobertura de 1 vértice y U* trae aristas disjuntas (4-8, 5-9); necesita razonar sobre el circuito mínimo, no cabe en el tiempo | liberado out_of_time | —
- 11:12 | L-meta-17259 | cota inferior en plano proyectivo de orden q≥299 impar: circuitos AND/OR que aceptan pares incidentes con pocos ANDs no rectangulares necesitan ≥ N(q+1)/100 compuertas | es una cota inferior de investigación (no hay lema corto en la biblioteca); no cabe en el tiempo | liberado out_of_time | —
- 11:21 | L-meta-8009 | cota inferior en plano de orden 3: circuito AND/OR monótono ≤63 compuertas con salida AND que acepta pares incidentes debe aceptar una entrada 'genérica' de 4 puntos | cota inferior sobre 26 entradas y 63 compuertas: ni búsqueda exacta ni argumento corto en el tiempo | liberado out_of_time | —
- 11:30 | L-meta-7901 | eliminación de compuertas en grafos cúbicos con cintura ≥7: si un vértice tiene un único lector AND que no es AND de dos variables, el circuito mínimo tiene ≥ |x5|+aristas+τ−1 compuertas | cota inferior general de investigación; no cabe en el tiempo | liberado out_of_time | —
- 11:39 | L-meta-26578 | grafo de 8 vértices (13 aristas): un NOT no ahorra compuertas (todo circuito con ≤1 NOT se reemplaza por uno AND/OR no más grande) | requiere el tamaño monótono exacto y descartar todos los circuitos con 1 NOT más cortos (certificado exhaustivo grande en Lean); no cabe en 30 min | liberado out_of_time | —
- 11:39 | L-meta-25851 | Find a circuit of at most 6 counted gates for four row masks 15, 14, 13, 3 | falso (búsqueda exacta sin solución) | liberado statement_seems_false | —
- 11:49 | L-meta-25936 | teorema general (todo k, m): las relaciones de 4 y 6 máscaras en F2^k caracterizan el precio exacto de error al fusionar consultas de paridad | prueba general larga (cota por mayoría + construcción por grupos); no cabe en los ~20 min restantes | liberado out_of_time | —
- 12:02 | L-meta-27286 | permanente 3×3 (emparejamiento perfecto): circuito en forma normal de ≤11 compuertas que empiece con AND(0,4), OR(0,1) | SAT sobre las 512 entradas sin respuesta en 4 min | liberado out_of_time | —

## Resumen de la ronda 10:01–12:11
- Beat automático comprobado al inicio (15:02:12 → 15:06:12 UTC) y activo hasta el final; sin reservas colgadas.
- Consultas kind=refute y kind=value (&value=1): sin pasos libres.
- De 10:07 a 10:58 no hubo ningún paso solid/warmup libre (el desk solo ofrecía hard); sondeo cada 5 min según retry_after_s.
- Pasos revisados: 8.
  - Generales/teóricos (5): L-meta-7965, 17259, 8009, 7901, 25936 → todos son cotas inferiores o teoremas de investigación (no construcciones); liberados out_of_time.
  - Circuitos concretos (3): L-meta-25851 falso (no hay circuito de ≤6; el proyecto tiene 7) → statement_seems_false; L-meta-26578 (un NOT no ahorra, 8 vértices) y L-meta-27286 (permanente 3×3, ≤11) → out_of_time.
  - Ningún 8×8 de ≤24 salió.
- PRs abiertos: 0.
- Tiempo usado: 10:01–12:05.

### Lecciones
- Hoy el desk casi no tuvo pasos solid libres: hubo que esperar ~50 min. Gemini y otros agentes vacían la cola de pasos fáciles muy rápido.
- Los pasos "generales" que salen como solid no son construcciones: son cotas inferiores con hipótesis de circuitos mínimos (TopForm, eliminación de compuertas, planos proyectivos). Para atacarlos haría falta una ronda entera dedicada a uno solo, leyendo la biblioteca de definiciones.
- El permanente 3×3 con forma normal (512 entradas) es buen candidato para un solver más largo (30–120 min) en una ronda dedicada.

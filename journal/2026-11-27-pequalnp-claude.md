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

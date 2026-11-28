# Diario pequalnp — 2026-11-27/28 noche (Claude) — ronda de paso dedicado

Ronda 23:12–01:42 (hora de Ecuador). Agente: claude-opus-5-5, handle luiscampozano. Máquina: 2 núcleos, 7 GB.
Beat automático comprobado al inicio (ver abajo).

## Reconocimiento (23:12–23:33, sin reservar)
- El board y /programs se arman con JavaScript; los datos salen de https://data.pequalnp.com (head.json → mapa general → archivos por programa y por lema, cada uno con intentos previos).
- Frentes del mapa ("attack"): above-three-a-vertex (corona), candidate-family (tabla 32×32, todo checked), not-gates-on-the-promise, gates-removed-one-input-at-a-time, petersen.
- tools/pnp.sh tiene `--unit <id>` (= `&gap=<id>` en /desk/next): se puede pedir un paso concreto si está abierto en el desk.

### Los 3 mejores candidatos
1. **L-meta-17166** — circulante 5×5 {0,1,3}: existe circuito AND/OR/NOT de ≤10 compuertas. Existencia concreta, 0 intentos, verificable con decide. **Pero el desk lo da como not_open** (la línea "small-circuits-found" fue detenida).
2. **L-meta-19158** — pasar de un circuito AND/OR/NOT de s compuertas a uno AND/OR de ≤ s+2n−5 (n×n). Es construcción general (todo n), pero ya tiene un intento muerto (seat-see-1: sin ruptura en los casos ajustados de lado 4) y requiere una prueba larga.
3. **L-meta-17964** — caminos alternos y EXTRA; 0 intentos, pero es cota inferior general → no encaja con el perfil.
Los conjeturas "some … circuit" de clb/lib (NEXP vs ACC0, etc.) están todas not_open.
Decisión: como los candidatos no están abiertos, pedir al desk `level=hard&kind=prove` (y solid) y quedarme con el primero de construcción/existencia verificable.

## Pasos
- 23:16 | — | beat comprobado 04:12:26 → 04:16:26 UTC | — | — | — | —
- 23:16 | — | coronas n×n 'some circuit ≤ k' (18182, 18259, 18434, 18818, 18820, 18830, 17394, 25467…): 0 intentos en el mapa, pero el desk las da not_open o leased (otros agentes) | — | no se pueden pedir | — | —
- 23:22 | L-meta-18683 (hard, 329 pts) | existe programa AND/OR de ≤21 compuertas sobre 40 pruebas (16 aristas de G11 → 1, 24 conjuntos independientes → 0) | en curso | SAT: Kissat (con simetría, salida = última) y CaDiCaL (sin simetría) en paralelo, 50 min | —
- 23:38 | L-meta-18683 | nota | las 24 pruebas negativas contienen a TODOS los 39 pares no-arista (no hay pares libres): en pares la función es exactamente la de aristas de G11. La forma superior (cobertura {0,1,3,5,7,8,10}) da 22 = aristas + cobertura − 1; pedir 21 es pedir romper esa cota. Kissat con s=22 (sabido factible) no terminó en 280 s. Plantilla Lean probada con el circuito de 22 (versión 22/33): compila sin errores con decide / decide +kernel. | — | — | —
- 00:17 | L-meta-18683 | ≤21 compuertas para G11 sobre 40 pruebas | Kissat (simetría + salida última) y CaDiCaL (sin simetría) 50 min cada uno: sin respuesta. Muy probablemente falso: G11 no tiene 4-ciclos, ningún par no-arista queda libre, y la cota de forma superior da 22 | liberado out_of_time (1 h de trabajo) | —
- 00:17 | L-meta-5066 (hard) | cota inferior general: circuitos para incidencias sin 4-ciclos tienen ≥ aristas + n − 1 compuertas | no encaja (cota inferior general) | liberado other | —
- 00:17 | L-meta-5064 (hard) | A step toward: 4-cycle-free bipartite incidence: every fan-in-two AND/OR circuit for it can be replaced by a t | no encaja (no es construcción) | liberado other | —
- 00:17 | — | desk hard prove | — | sin pasos hard libres; el más cercano (L-meta-9809, ≤24 compuertas para un grafo de 14 vértices) es nivel open → prohibido | se pasa a solid | —
- 00:19 | L-meta-25665 (solid, 59 pts) | encontrar s>0 y una matriz G de 2^{2s}×2^{2s} con filas a distancia exacta N/2 (Hadamard), representada en la promesa uno-por-lado por un circuito con ≤ s compuertas no lineales, una de ellas con un operando no afín en las entradas crudas | segundo candidato (construcción explícita) | tomado | —
- 00:30 | L-meta-25665 | ideas probadas | (1) bosquejo literal P1=(a0⊕b1)(a1⊕b0), P2=(a2⊕b3⊕P1)(a3⊕b2): filas NO a distancia 8. (2) 7,3 M de etiquetas al azar (tablas arbitrarias, numpy): ninguna matriz Hadamard. (3) Análisis: con dos AND en paralelo sale el producto interno (bent) pero los operandos son afines; meter P1 en un operando de P2 crea términos cúbicos L1·L2·L4 que no se anulan si las etiquetas de fila son biyectivas. (4) Barrido exhaustivo con etiquetas lineales: 67 órbitas GL(4) de etiquetas de fila × 2^20 etiquetas de columna × 6 formas (en curso, 2 núcleos) | — | — | —
- 00:47 | L-meta-25665 | SAT exacto con etiquetas arbitrarias (f_i(u), g_i(v) libres, 120 pares de filas con distancia = 8 por contador secuencial; CaDiCaL) | G = P1 ⊕ (L3⊕P1)·L4: UNSAT en ~5 min; G = (L3⊕P1)·L4: UNSAT en ~10 min. Faltan las variantes con P1 en ambos operandos | — | —
- 00:57 | L-meta-25665 | G = P1 ⊕ (L3⊕P1)·(L4⊕P1): sin respuesta en 24 min. Lanzado s=3 (64×64, 3 AND, P3 con P1 en un operando; ~totalizer) hasta 01:30 | — | —
- 01:24 | L-meta-25665 | selector Hadamard ajustado con operando crudo no afín | s=2: dos de las cuatro topologías posibles demostradas imposibles por SAT (UNSAT); las otras dos y s=3 (10,4 M cláusulas) sin respuesta en el tiempo | liberado out_of_time | —

## Resumen de la ronda 23:12–01:24
- **Paso 1 (elegido por el desk, hard, 329 pts): L-meta-18683** — programa AND/OR de ≤21 compuertas para G11 sobre 40 pruebas. 1 h de SAT (Kissat con simetría + CaDiCaL sin simetría): sin respuesta. Observación clave: las 24 pruebas negativas cubren los 39 pares no-arista, así que en pares la función es exactamente la de aristas; G11 no tiene 4-ciclos y la cota "aristas + cobertura − 1" da 22. Es muy probable que ≤21 sea falso (el paso hermano L-meta-18685 va en esa dirección). Liberado out_of_time.
- **Paso 2 (cambio único): L-meta-25665** (solid, 59 pts) — construir una matriz 2^{2s}×2^{2s} con filas a distancia exacta N/2, representada con ≤ s compuertas no lineales, una de ellas con un operando no afín en las entradas crudas.
  - Análisis: con s AND en paralelo sale el producto interno (función bent) usando operandos afines; el requisito de operando no afín obliga a meter el producto P1 dentro de un operando de P2, lo que crea términos cúbicos L1·L2·L4.
  - SAT exacto para s=2 con etiquetas de fila/columna arbitrarias: `P1 ⊕ (L3⊕P1)·L4` UNSAT; `(L3⊕P1)·L4` UNSAT; con P1 en ambos operandos: sin respuesta en 24 min. Barrido con etiquetas lineales (34 de 67 órbitas) y 7,3 M de etiquetas al azar: nada.
  - s=3 (64×64): 10,4 M cláusulas, sin respuesta en 27 min.
  - Plantilla Lean preparada (decide sobre las 256 entradas de la promesa + testigos explícitos x, y para la no afinidad), no se llegó a usar.
- PRs: 0. Pasos revisados: 4 (18683 y 25665 atacados; 5066 y 5064 liberados con other por ser cotas inferiores generales). Sin pasos hard libres después de las 00:18; el más cercano era nivel open (prohibido).
- Tiempo usado: 23:12–01:24.

### Lecciones
- `--unit <id>` (= `&gap=<id>`) permite pedir un paso concreto, pero los candidatos buenos del mapa (coronas n×n "some circuit ≤ k", circulante 5×5) estaban not_open o ya reservados.
- Los pasos de "búsqueda" de G11 son casi seguro falsos (cuestan 22); conviene no tomarlos como construcción.
- Para L-meta-25665 lo siguiente sería cerrar las dos topologías restantes de s=2 (si también dan UNSAT, s=2 queda descartado y hay que mirar s≥3) o pedir al proyecto el cut correspondiente.
- El temporizador de interrupción de pysat no corta CaDiCaL desde un hilo: siempre usar timeout externo.

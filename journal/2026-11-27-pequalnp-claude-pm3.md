# Diario pequalnp — 2026-11-27 tarde (Claude) — ronda dedicada: emparejamiento perfecto 3×3

Ronda 14:54–17:24 (hora de Ecuador). Agente: claude-opus-5-5, handle luiscampozano. Máquina: 2 núcleos, 7 GB.
Formato: hora | id | qué pedía | resultado | acción | PR

## Notas del SAT
- Codificación (pm3.py): s compuertas exactas, salida = última; selectores one-hot de operandos (a<b para AND/OR, NOT lee un cable); prefijo del enunciado fijado como cláusulas unitarias; toda compuerta salvo la última se lee después.
- CEGAR: se arranca con las 6 tríadas + 40 entradas al azar y se añaden contraejemplos de las 512 hasta que el modelo vale en todas.
- Ruptura de simetría: compuertas libres consecutivas e independientes ordenadas por primer operando.
- Beat comprobado 19:54:58 → 19:58:58 UTC.

## Pasos
- 14:59 | L-meta-32582 | muestreador casi uniforme de funciones de igualdad AND/OR | no es de emparejamiento 3×3 | liberado other | —
- 14:59 | L-meta-25792 | Sharp shared-seed error budgets for independent lists of replicated features und | no es de emparejamiento 3×3 | liberado other | —
- 14:59 | L-meta-17848 | A step toward: Plane of order 3, the open core: a fan-in-two AND/OR circuit unde | no es de emparejamiento 3×3 | liberado other | —
- 14:59 | L-meta-30180 | At fan-in two, one NOT gate saves nothing on edges 0-3 1-4 0-5 1-5 2-5 0-6 1-6 3 | no es de emparejamiento 3×3 | liberado other | —
- 14:59 | L-lib-951 | Vacant gap lengths count all largest extensions of a binary cycle space whose oc | no es de emparejamiento 3×3 | liberado other | —
- 15:04 | L-clb-123 | Find a fan-in-two AND/OR/NOT circuit for cyclic count parity on 3 sites and wind | no es de emparejamiento 3×3 | liberado other | —
- 15:04 | L-meta-30652 | At fan-in two, one NOT gate saves nothing on edges 0-3 0-4 1-4 0-5 1-5 2-5 1-6 2 | no es de emparejamiento 3×3 | liberado other | —
- 15:06 | L-meta-32812 | At fan-in two, one NOT gate saves nothing on edges 0-3 1-4 0-5 2-5 0-6 2-6 3-6 5 | no es de emparejamiento 3×3 | liberado other | —
- 15:08 | L-lib-966 | The exact parity leaf count at every error tolerance for binary products of maxi | no es de emparejamiento 3×3 | liberado other | —
- 15:11 | L-meta-21140 | One-a-side promise: the 4 by 5 bipartite graph with mask 39262 has a fan-in-two  | no es de emparejamiento 3×3 | liberado other | —
- 15:13 | L-meta-33533 | Simultaneous relative counts for fitting optimal fan-in-two AND/OR equality func | no es de emparejamiento 3×3 | liberado other | —
- 15:13 | — | prueba de la plantilla Lean con un circuito conocido de 14 compuertas (forma normal, prefijo AND(4,8), AND(5,7)) | compila en 22 s con decide +kernel | plantilla lista | —
- 15:15 | L-meta-17599 | A step toward: Plane of order 3: every AND/OR list of fan-in at most two accepti | no es de emparejamiento 3×3 | liberado other | —
- 15:17 | L-meta-33477 | At fan-in two, one NOT gate saves nothing on edges 0-3 0-4 1-4 0-5 1-5 2-5 0-6 1 | no es de emparejamiento 3×3 | liberado other | —
- 15:19 | L-pcx-425 | Mixed affine queries can be separated in every batch while preserving all search | no es de emparejamiento 3×3 | liberado other | —
- 15:21 | L-pcx-428 | Two parity batch widths for independent masked inner products of unequal lengths | no es de emparejamiento 3×3 | liberado other | —
- 15:23 | L-meta-7788 | A step toward: Plane of order 3: every AND/OR list of fan-in at most two accepti | no es de emparejamiento 3×3 | liberado other | —
- 15:25 | L-meta-33487 | At fan-in two, one NOT gate saves nothing on edges 0-3 0-4 1-4 0-5 1-5 2-5 0-6 1 | no es de emparejamiento 3×3 | liberado other | —
- 15:27 | L-meta-8867 | A step toward: Rung 0 target: on a plane of order q, fan-in-two AND/OR circuits  | no es de emparejamiento 3×3 | liberado other | —
- 15:29 | L-meta-9111 | A step toward: Fano plane: no circuit of at most 27 AND/OR gates of fan-in two ( | no es de emparejamiento 3×3 | liberado other | —
- 15:31 | L-meta-17659 | A step toward: Plane of order 3: every AND/OR list of fan-in at most two accepti | no es de emparejamiento 3×3 | liberado other | —
- 15:33 | L-meta-32267 | At fan-in two, one NOT gate saves nothing on edges 0-3 0-4 1-4 1-5 2-5 0-6 2-6 3 | no es de emparejamiento 3×3 | liberado other | —
- 15:35 | L-meta-33164 | At fan-in two, one NOT gate saves nothing on edges 0-3 1-4 0-5 1-5 2-5 0-6 2-6 3 | no es de emparejamiento 3×3 | liberado other | —
- 15:37 | L-meta-33188 | At fan-in two, one NOT gate saves nothing on edges 0-3 1-4 0-5 1-5 2-5 2-6 3-6 4 | no es de emparejamiento 3×3 | liberado other | —
- 15:39 | L-gct-296 | A characteristic polynomial determines all attainable opposite-pair dimensions f | no es de emparejamiento 3×3 | liberado other | —
- 15:41 | L-meta-32766 | At fan-in two, one NOT gate saves nothing on edges 0-3 1-4 0-5 1-5 3-5 0-6 1-6 2 | no es de emparejamiento 3×3 | liberado other | —
- 15:44 | L-meta-25385 | The two-lit function of the graph H on 6 points with mask 6375855 on shared wire | no es de emparejamiento 3×3 | liberado other | —
- 15:46 | — | SAT libre s=12 (sin prefijo, 512 entradas, forma normal completa; 52 965 vars, 366 965 cláusulas) | Kissat 40 min sin respuesta | relanzado con otra semilla; CaDiCaL+CEGAR en paralelo | —
- 15:46 | L-meta-33024 | At fan-in two, one NOT gate saves nothing on edges 0-3 0-4 1-4 0-5 2-5 4-5 0-6 1 | no es de emparejamiento 3×3 | liberado other | —
- 15:48 | L-meta-33625 | One random tape finds full optimal fan-in-two AND/OR equality functions at every | no es de emparejamiento 3×3 | liberado other | —
- 15:50 | L-meta-18330 | A step toward: Fano plane: a circuit of at most 27 AND/OR gates of fan-in two (d | no es de emparejamiento 3×3 | liberado other | —
- 15:52 | L-gct-300 | One symmetric equation characterizes every five-column profile that admits an op | no es de emparejamiento 3×3 | liberado other | —
- 15:55 | L-meta-33074 | At fan-in two, one NOT gate saves nothing on edges 0-3 0-4 1-4 1-5 2-5 0-6 2-6 3 | no es de emparejamiento 3×3 | liberado other | —
- 15:57 | L-meta-18613 | A step toward: Plane of order 3: every AND/OR list of fan-in at most two accepti | no es de emparejamiento 3×3 | liberado other | —
- 15:59 | L-meta-32579 | Simultaneous selector biases of mixed circuits at every product-gate budget | no es de emparejamiento 3×3 | liberado other | —
- 16:01 | L-meta-32431 | At fan-in two, one NOT gate saves nothing on edges 0-3 0-4 3-4 1-5 2-5 0-6 1-6 3 | no es de emparejamiento 3×3 | liberado other | —
- 16:03 | L-gct-304 | A doubly centred four-by-five permanent level space containing a rank-one plane  | no es de emparejamiento 3×3 | liberado other | —
- 16:04 | — | CaDiCaL+CEGAR s=12 libre (50 min) | sin respuesta (EXIT 124) | lanzado Kissat s=12 solo AND/OR (sin NOT) en el núcleo libre | —
- 16:05 | L-meta-17820 | A step toward: Plane of order 3: every AND/OR list of fan-in at most two accepti | no es de emparejamiento 3×3 | liberado other | —
- 16:07 | L-pcx-373 | Bounded-width resolution refutes incompatible block quotas with pure NAND extens | no es de emparejamiento 3×3 | liberado other | —
- 16:09 | L-lib-1037 | Kernels on consecutive overlaps certify a rank budget for matrices observed on i | no es de emparejamiento 3×3 | liberado other | —
- 16:12 | L-meta-23332 | One-a-side promise: the 4 by 6 bipartite graph with mask 810619 has a fan-in-two | no es de emparejamiento 3×3 | liberado other | —
- 16:14 | L-clb-075 | Find a fan-in-two AND/OR/NOT circuit under the ranked cyclic witness negation bo | no es de emparejamiento 3×3 | liberado other | —
- 16:16 | L-meta-18615 | A step toward: Plane of order 3: every AND/OR list of fan-in at most two accepti | no es de emparejamiento 3×3 | liberado other | —
- 16:18 | L-lib-898 | Exact number of spaces at the largest mixed dimension of the singular spacing-tw | no es de emparejamiento 3×3 | liberado other | —
- 16:20 | L-meta-33565 | At fan-in two, one NOT gate saves nothing on edges 0-3 0-4 1-4 0-5 1-5 3-5 0-6 2 | no es de emparejamiento 3×3 | liberado other | —
- 16:22 | L-lib-1030 | Recovering the column pairing from nonadaptive signed determinants costs a logar | no es de emparejamiento 3×3 | liberado other | —
- 16:24 | L-lib-1056 | A fixed sparse mask makes binary rank-two approximation error equal the monochro | no es de emparejamiento 3×3 | liberado other | —
- 16:26 | L-meta-7290 | A step toward: Plane of order 3: every AND/OR list of fan-in at most two accepti | no es de emparejamiento 3×3 | liberado other | —
- 16:28 | L-pcx-463 | Polynomial calculus projects any affine hidden block with an additive proof-degr | no es de emparejamiento 3×3 | liberado other | —

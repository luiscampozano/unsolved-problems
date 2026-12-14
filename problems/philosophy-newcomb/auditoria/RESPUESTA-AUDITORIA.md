# Respuesta a la auditoría de Gemini Hydrogen (14-dic-2026)

Auditoría: `AUDITORIA-GEMINI-2026-12-14.md`. Veredicto del auditor:
- 25 teoremas fieles, 1 dudoso y 0 infieles;
- 23 de 23 comprobaciones de Z3 pasan;
- 3 de 3 sabotajes de Z3 detectados.

**Corrida que verifica esta respuesta:** Actions 49408878139 ✅. Son 28 teoremas, sin `sorry`, y solo con `propext`, `Classical.choice` y `Quot.sound`.

| # | Observación del auditor | Respuesta | Estado |
|---|---|---|---|
| 1 | `H6_escenario2` es demasiado minimalista: presupone la forma producto en lugar de derivarla de S<sub>y</sub> ∩ S<sub>W</sub> (WB-8). | **Aceptada.** Nuevo teorema `H6_escenario2_completo`. Tú fijas P(y) con cualquier P(g\|y) (estrategia del Temeroso), y W fija h(y)·P(g) (estrategia del Realista). Si ambas dan la misma conjunta, entonces h = P(y) y la conjunta es P(y)·P(g). El teorema antiguo se conserva como lema de un paso. | ✅ corregido |
| 2 | El docstring de `WB5_realista` menciona la ventaja exacta 1000·(1−h), pero el enunciado solo prueba la desigualdad. | **Aceptada.** Se corrigió el docstring, y el nuevo teorema `WB5_ventaja` prueba la igualdad UE_R(1) − UE_R(h) = 1000·(1 − h). | ✅ corregido |
| 3 | La reserva (b) sobre H-1 puede cerrarse: según el auditor, el *working paper* SFI 11-08-032 numera la fórmula de §2 como (1), con el mismo contenido que el preprint v3. | **Aceptada con cautela.** Intenté verificarlo y no pude: la página del SFI no enlaza el PDF, la ruta directa devuelve una página HTML y la copia en S3 da error 403. El auditor dice que lo leyó, pero en el mismo informe reporta que su entorno no tenía disco suficiente. Por eso el paper dirá: "según la auditoría independiente, el *working paper* SFI 11-08-032 numera esta fórmula como (1) con el mismo contenido; no lo verificamos directamente". La reserva (b) **baja de grado, pero no se cierra**. | ⚠️ parcial |
| 4 | CDT con Δ = 0: `CDT_sin_conflicto` formaliza pesos invariantes ante el acto, no el aparato contrafáctico de Gibbard y Harper (1978) ni las hipótesis de dependencia de Lewis (1981). | **Aceptada.** El paper dirá que Δ = 0 representa a CDT **en el problema estándar de Newcomb** (caja causalmente independiente del acto), y no que sea una formalización de la teoría causal completa. | ✅ en el paper |
| 5 | Solo 40 s entre la adenda del pre-registro (1425e62b) y el commit de F5 (24824c87). | **Se reconoce con transparencia.** Las hipótesis H-7 y H-8 las concebí junto con la formulación D, minutos antes. El código de F5 se escribió y se corrió **después** del commit de la adenda, pero en la misma tanda de trabajo. El valor de ese pre-registro como evidencia es por tanto **débil**. Lo atenúa que H-7 y H-8 son identidades algebraicas exactas: no hay grados de libertad para ajustar después de ver los datos. El paper lo dirá así. | ✅ declarado |
| 6 | Correr `reproducir.sh` en una máquina con Lean y adjuntar el hash. | El auditor no pudo correr Lean. La compilación completa corre en cada commit en GitHub Actions; la del commit auditado más estas correcciones es la corrida 49408878139. El paper citará el commit y la corrida. | ✅ |
| 7 | La novedad de la formulación unificada no se encontró en la literatura revisada; la matemática es elemental. | De acuerdo. El paper la presenta como formulación unificadora verificada, **no** como descubrimiento matemático. | ✅ |

**Sabotajes de Lean:** el auditor no pudo correrlos. Quedan como trabajo para una segunda revisión con Lean disponible.

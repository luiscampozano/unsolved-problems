# Respuesta a la auditoría de Gemini Hydrogen (14-dic-2026)

**Informe auditado:** [`2026-12-14-gemini-hydrogen.md`](2026-12-14-gemini-hydrogen.md), sobre el commit `ea9e5123`.

**Resultado del auditor:**
- 15 afirmaciones correctas, 3 dudosas y 0 incorrectas;
- 2 sabotajes nuevos, ambos detectados;
- 1 fallo de reproducibilidad bit a bit.

Todos los cambios se hicieron **después** de leer la auditoría y están registrados en el diario (§26).

| Punto | Observación del auditor | Respuesta | Cambio |
|---|---|---|---|
| Reproducibilidad (§1.1) | `resultados/tennant_z3.json` cambia entre corridas: Z3 devuelve otro modelo intermedio y agrega otras conjunciones antes de llegar a "insatisfacible". El veredicto es el mismo | Aceptada | `tennant_z3.json` guarda ahora solo el veredicto por número de mundos, que es determinista. El detalle va a `resultados/no_deterministas/`, que `reproducir.sh` no compara |
| Script omitido (§1.1) | `tennant_nucleo_insat.py` no estaba en `reproducir.sh` | Aceptada | Agregado. Su veredicto (insatisfacible) se compara; los núcleos, que dependen de Z3, van a `no_deterministas/`. El paper dice ahora "en nuestras corridas" y aclara que Z3 no garantiza núcleos mínimos ni únicos |
| F2 / §3.3 "sin lógica clásica" | La ausencia de `Classical.choice` da constructividad en teoría de tipos, no validez automática en semántica de Kripke intuicionista | Aceptada | Precisión agregada en el Método (ES/EN) |
| F5 / §3.2 (C)+(D) | La reducción a ◇⊥ = ⊥ usa la extensionalidad de S2 (`propext` + `funext`) | Aceptada | Frase agregada en §3.1 (ES/EN): en una lógica hiperintensional, la necesitación general sería más fuerte |
| F8 paraconsistente | Exacto en cadenas involutivas con implicación como orden; no es una caracterización general de Beall | Aceptada | Precisado en §3.2 (ES/EN): cadenas de De Morgan con implicación vía orden. Con implicación material cambian los valores intermedios, aunque para verdades no contradictorias el resultado se mantiene si ◇⊥ = ⊥ |
| F9 réplica de Tennant | `tennant_replica` usa lógica clásica y la aproximación semántica | Aceptada | Advertencia agregada en §3.3 (ES/EN): es una reconstrucción del contraste entre consistencia lógica y necesaria, no la noción demostrativa de Tennant |
| C2 clasificación | La (c) tiene dos bordes: Tennant sintáctico abierto y el descarte de LP | Aceptada | Párrafo nuevo en §4 del paper y en `textos/clasificacion.md` (§3b) |
| §1.2 Isabelle | Los registros del workflow no fueron observables desde el entorno del auditor | Tomada en cuenta | Los registros siguen públicos en las corridas del workflow `filosofia-fitch` (por ejemplo, la 49430565592, que muestra los dos "Nitpick found a counterexample") |
| F16 lectura dinámica | Que (2) rija también después de un anuncio es una lectura fuerte | Coincidimos | Ya estaba presentada como condicional; se mantiene |
| Nota 2 de la matriz | S2 podría extenderse a varios agentes | Coincidimos | Queda como trabajo futuro |

**Estado tras la respuesta:**
- `reproducir.sh` termina en "OK: todo reproduce idéntico" (69 teoremas, sin `sorry`).
- El paper final ES/EN tiene 7 páginas cada uno.
- Ninguna conclusión principal cambia.

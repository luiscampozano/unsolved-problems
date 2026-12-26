# CSTR completamente abierto, tres especies, reacciones dirigidas: diario

Autor: Ing. Luis Campozano, MBA. Rama `claude/cstr-tres-especies`. Carpeta `problems/cstr-three-species-directed/`.

**Inicio: 25-dic-2026, 08:28 (Ecuador, UTC-5). Tope: 3 horas (11:28). Cierre reservado desde las 10:52.**

## Fase 0. Antecedentes (08:28 – 08:31)

Búsqueda: listados de arXiv (multistationarity; bimolecular networks; bistability in small networks; atoms of multistationarity) y buscador web.

- Joshi (2013), una reacción no de flujo: ninguna bimolecular es multiestacionaria. Joshi y Shiu (2013): dos reacciones reversibles, 11 átomos. Campozano (2026): tres reversibles; y dos especies con cualquier número de reacciones (16 átomos).
- Peng (arXiv:2610.32739): dos especies. Banaji (arXiv:2609.07265): método para pliegues y cúspides, no es una clasificación de esta clase. Lixiviant (2026): su título dice "planar", o sea, dos especies; el manuscrito no está en su sitio web y sigue SIN LEER.
- **No apareció ninguna clasificación de redes abiertas bimoleculares de tres especies con reacciones dirigidas.** Eso no prueba que no exista. De casi todos estos trabajos solo se vio título o resumen.

## Definiciones (escritas antes de calcular)

- **Complejos:** 0, A, B, C, 2A, 2B, 2C, A+B, A+C, B+C. **Reacciones:** pares ordenados de complejos distintos, sin las 6 de flujo (0→X, X→0): 90 − 6 = 84.
- **Red:** conjunto N de esas 84. El flujo 0→X y X→0 de las tres especies siempre está, con constantes positivas.
- **Multiestacionaria:** hay constantes positivas con dos estados estacionarios positivos distintos (x ≠ y; pueden coincidir en una o dos concentraciones).
- **Contener (noción principal, R):** quitar reacciones: N₀ ⊆ N.
- **Contener (noción secundaria, E):** quitar reacciones y también especies (red incrustada, Joshi–Shiu): se borra la especie de todos los complejos y se descartan las reacciones que quedan triviales o de flujo.
- **Átomo (R):** red multiestacionaria cuyos subconjuntos propios no lo son. Se cuentan salvo las 6 permutaciones de A, B, C. Los átomos de dos especies también cuentan aquí (usan solo dos de las tres) y se informan aparte.

## Planteamiento

Con x = (1,1,1) (cambio de unidades) e y = λ. Para cada especie con λᵢ ≠ 1, entrada y salida se despejan y son positivas si y solo si
  sᵢ Σ k_r dᵢ (λ^a − 1) > 0   y   sᵢ Σ k_r dᵢ (λ^a − λᵢ) > 0,   con sᵢ = signo(λᵢ − 1), d = b − a.
Son desigualdades lineales en k. Dual (Gordan): no hay solución para ese λ si y solo si hay pesos Pᵢ ≥ 0 no todos nulos y umbrales θᵢ entre 1 y λᵢ con Σᵢ sᵢ Pᵢ (λ^a − θᵢ) dᵢ ≤ 0 para toda reacción.

**Hipótesis de trabajo (por demostrar):**
1. Un átomo tiene a lo sumo 6 reacciones (Carathéodory: 6 desigualdades). Si es cierto, la pregunta "con cualquier número" es finita.
2. Si λᵢ = 1, la especie i se puede despejar con una salida muy rápida; entonces sus condiciones sobran. Eso daría la herencia sin excepción.

## Qué contaría como resultado (fijado antes de calcular)

- **Éxito:** meta C: lista de átomos con testigo exacto, más prueba de que toda red sin átomo tiene a lo sumo un estado.
- **Éxito parcial:** meta A o B cerradas (hasta 3 o 4 reacciones), o la C con una lista explícita de redes no decididas.
- **Fracaso:** una lista de átomos sin control sobre lo que falta, o un control de la fase 1 que no coincide y no se explica.

## Fase 1. Control (08:32 – 08:47)

- Dos especies, enumeración directa (`src/ctl2.cpp`, tamaños 1 a 5): 8 átomos de tamaño 2 y 8 de tamaño 3, los 16 conocidos.
- **Falla encontrada y corregida:** la primera versión daba además 12 "átomos" de tamaño 4 y 5, contra el teorema en Lean. Era error de redondeo del símplex; ahora el valor se vuelve a calcular por sustitución.
- Tres reversibles con tres especies: 1 022 multiestacionarias y 841 no, **0 discrepancias red por red** (`scripts/control.py`).
- Los 394 átomos anteriores salen exactos con la noción E. Con la noción R hay 55 más, que al borrar una especie dejan uno más pequeño. El trabajo anterior usaba la noción E.

## Fases 3, 4 y 5. Búsqueda, pesos y cobertura (08:33 – 09:00, en paralelo)

- **1 292 átomos (noción R), salvo permutar especies:** 22 de 2 reacciones, 397 de 3, 515 de 4 y 358 de 5. Ninguno de 1 ni de 6 o más. Con todas las permutaciones, 7 707. Cada uno con testigo racional exacto.
- De ellos, 16 usan solo dos especies. Con la noción E quedan 1 237.
- **Unicidad:** el espacio de cocientes λ se parte en 240 conos donde el orden de los 10 monomios es fijo; salvo simetría son 20, y los 20 son simpliciales. En cada uno, λ se escribe con tres variables ≥ 1. En una primera versión, 577 pesos cubrían los 20 conos abiertos. Algunos pesos se anulan en los bordes, así que la versión final trata aparte caras y aristas: **69 estratos (20 + 34 + 15) y 1 499 pesos**, que cubren toda red sin átomo, con cualquier número de reacciones.
- **Lección:** la búsqueda numérica se detuvo dos veces antes de tiempo. El último átomo (A → B ; B → 2B ; A+C → 2B ; 2B → A+C ; 2C → A) estaba oculto detrás de un peso que las muestras aceptaban y la aritmética exacta rechazó. Por eso solo cuentan los pesos comprobados como polinomios.
- Concentraciones iguales: los 516 levantamientos de los 16 átomos de dos especies contienen todos un átomo de la lista.

## Fase 2. Herencia y concentraciones iguales (escrita en Lean a las 09:08; compila a las 09:20)

- La herencia de dos especies fija los dos estados y despeja entrada y salida. Si los dos estados coinciden en la especie e, ese despeje no funciona al agregar reacciones: haría falta que el aporte nuevo fuera igual en los dos estados.
- **Arreglo:** no se fijan las dos concentraciones de e. Se da a e una salida muy grande M y se busca λ_e = 1 + t con M·t = A_e(t). Por el teorema del valor intermedio hay solución con t tan pequeño como se quiera, y las desigualdades estrictas de las otras especies no cambian. No hace falta pedir que e difiera ni que el estado sea no degenerado.
- Consecuencia: la herencia vale **siempre** en esta clase (`Feas.mono`, `ms_of_feas`, `MS.mono`).
- La hipótesis 1 (a lo sumo 6 reacciones) resultó innecesaria: los pesos cubren redes de cualquier tamaño.

## Fase 6. Lean (09:02 – 09:46)

- Cada peso es un polinomio de coeficientes con signo; comprobarlo término a término en el núcleo tardaba más de 115 s por estrato. Se cambió a empaquetar cada polinomio en un entero (sustitución de Kronecker, base 2^64) y leer los signos con un solo `land`: de 2 a 56 s por estrato.
- La caché de Mathlib está bloqueada en esta máquina; se compiló aquí solo la parte necesaria, y la compilación limpia se hace en GitHub Actions.
- 09:27: `classification` compila. **09:34: corrida 51799686371 de Actions, compilación limpia desde cero con éxito**, solo axiomas `propext`, `Classical.choice`, `Quot.sound`.
- Después se agregó la minimalidad (`Min.lean`): cada átomo es mínimo, no hay dos equivalentes y las redes mínimas son exactamente esas.

## Pregunta secundaria: biestabilidad (09:40 – 10:35) — parcial

- **325 átomos biestables**, cada uno con testigo racional y Routh–Hurwitz exacto, demostrado en Lean (`bistable_atoms`). La búsqueda (`src/biest.cpp`) se probó antes con las 162 redes biestables mínimas de dos especies: las encuentra todas.
- La lista creció por pasadas: 279, 288, 302 con `src/biest.cpp`; a las 10:27 un segundo buscador (`scripts/busca_biest.py`) encontró los que el primero no veía, y se llegó a 325 a las 10:35. La última pasada todavía agregó uno: pueden faltar otros.
- **Criterio nuevo en el proyecto (10:00):** con un solo reactivo de dos moléculas no hay biestabilidad. Es corto: el campo es cuadrático, así que el jacobiano del punto medio es singular, y si solo cambia en rango uno los dos determinantes suman cero. En Lean (`not_bistable_of_one_source`); descarta 416 átomos.
- **Cierra el caso de dos reacciones:** exactamente 10 redes biestables (`bistable_two_reactions`). Con dos especies hacían falta tres.
- Otros 297 átomos descartados con polinomios exactos, fuera de Lean: 120 con `scripts/no_biestables.py` y 177 con `scripts/no_biestables_lp.py`, que usa además que entradas y salidas son positivas. Una versión con pesos distintos en cada estado solo decidía uno más: se abandonó.
- La segunda vía falló tres veces antes de servir (10:08–10:13): faltaba factorizar el polinomio y agregar productos de dos balances.
- Átomo 113 a mano: se reduce a una variable. Con él, **los átomos de hasta tres reacciones quedan todos decididos** (10 y 78 biestables).
- **Sin decidir: 253 átomos** (10 de cuatro reacciones y 243 de cinco). Tampoco se buscó la lista de redes biestables mínimas que no son átomos.

## Fase 7. Paper, documentos y revisión propia (09:50 – 10:39)

- Paper en español e inglés (borrador, sin DOI), README, LITERATURA, GUIA-AUDITORIA, REVIEW, TABLERO y `reproducir.sh`.
- Consecuencias calculadas: 404 redes reversibles mínimas (26, 283 y 95 con 2, 3 y 4 pares); sin átomos hay a lo sumo 48 reacciones o 15 pares. Esto último con dos métodos: HiGHS y CaDiCaL.
- **Control adicional:** los 11 átomos de Joshi y Shiu (2013) salen idénticos con la noción E.
- Pruebas de rechazo: un árbol, un peso, una cobertura y un testigo alterados a propósito; Lean rechaza los cuatro.
- Los testigos de 21 átomos tenían jacobiano singular en un estado; se buscaron otros (`catalog/nodegenerados.json`).
- 09:44: corrida 51801759183 fallida por un descuido mío (la revisión de axiomas nombraba teoremas de `Min.lean`, que aún no se importaba). Corregida en el commit siguiente.

## Fase 8. Cerrar lo secundario (12:33 – 14:45; tope 15:33)

Encargo de Luis: terminar lo secundario antes de la auditoría, con tres horas más.

- **12:33 – 13:11. Buscador nuevo** (`scripts/busca_cono.py`): 27 átomos biestables más; de 325 a **352**.
- **13:11 – 13:39. Certificados por conos** (`scripts/no_biestables_conos.py`): con los cocientes fijos, las constantes posibles forman un cono; basta mirar el determinante en sus aristas. Descarta 523 átomos. Con los 416 de un solo reactivo y el 113 suman 940: **ningún átomo sin decidir**. Los programas anteriores (`no_biestables_lp.py`) quedaron superados y se retiraron.
- **13:20 – 13:50. Paso a Lean.** Módulos nuevos `KronB` … `Region`, `Atom113` y 283 archivos de certificados. Teorema final: `bistable_iff`, un átomo es biestable si y solo si está en la lista de 352. Tropiezos: coeficientes de 101 bits (se pasó a 112), un comprobador lento por reevaluación, y el reparto final de átomos, que hubo que escribir para el núcleo.
- **13:50 – 14:02. Redes de tres reacciones** (calculado): **251 biestables mínimas**, 78 átomos y 173 más. Ninguna sin decidir.
- **13:52. Error propio encontrado con la prueba negativa.** El verificador aceptaba certificados con conos de menos, y también certificados vacíos en redes donde una especie no participa. Con tres reacciones había 75 redes así, que se daban por no biestables: 44 sí lo eran. Se rehicieron (`scripts/redes3_planas.py`). Los átomos no cambiaron.
- **Controles después del error:** las 44 son, una por una, las del trabajo de dos especies (`scripts/control_dos_especies.py`); una búsqueda al azar en las 892 redes halla 170 de las 173 biestables y ninguna de las descartadas (`scripts/contraste3.py`); seis certificados alterados se rechazan (`scripts/rechazo_conos.py`); Lean rechaza otros cuatro.
- **14:02. Actions:** los certificados compilan en unos 8 minutos, pero la segunda pasada del núcleo se quedó sin memoria con ocho módulos a la vez (51831942217). Cada módulo grande usa unos 5 GB: ahora van de dos en dos. La corrida 51834090823 cayó por un error 503 de GitHub al bajar el instalador; se agregaron reintentos.
- Lixiviant: se revisó `lixiviant.ai`; no tiene el manuscrito. Sigue SIN LEER.
- **14:42. Corrida limpia 51834249758 (commit d67bf6a0), con éxito: compilación desde cero, solo axiomas estándar y segunda pasada del núcleo en los 412 módulos (14:09 – 14:42).** Es la primera vez que `NoBistAll` se compila con todos los certificados reales; antes se había probado con piezas provisionales.

## Fase 9. Auditoría de Gemini y respuesta (desde las 15:15)

- Gemini revisó 0f024612. Ningún error en los resultados; veredicto "listo después de corregir". Un hallazgo mayor y cinco menores.
- **Mayor, correcto:** en las 243 redes de tres reacciones descartadas con conos faltaba justificar el caso en que los dos estados coinciden en una especie. Se cerró con el Lema 14 (demostración a mano). La lista de 251 no cambia.
- Menores: corregidos, salvo medio hallazgo que no era un fallo (la hoja repetida ya se rechazaba). En Lean se agregaron `Bistable.perm` y `bistable_two_iff`.
- Detalle: `problems/cstr-three-species-directed/review/respuesta_gemini.md`.
- **15:52. Corrida limpia 51842680725 (commit 61574aa9), con éxito: compilación desde cero, solo axiomas estándar y segunda pasada del núcleo en los 413 módulos (15:20 – 15:52). Los archivos de Lean no cambiaron después.** Es posterior al tope de las 15:33: a esa hora todo estaba subido y solo quedaba Actions.

## Fase 10. Segunda ronda de Gemini (16:00 – 16:05)

- Gemini revisó 61574aa9: el Lema 14 es correcto y cierra el hallazgo 1; retiró su hallazgo de la hoja repetida. Dos precisiones de redacción, correctas y ya aplicadas en los dos idiomas.
- Comprobación propia nueva, `scripts/lema14.py`: 153 pares con suma exactamente 0; control 44 de 44.
- Lean no cambió: vale la corrida 51842680725. Sin horas nuevas de Actions.

## Lixiviant: dónde está (después de la fase 10)

- La dirección que da Peng, `https://lixiviant.ai/publications/reaction-minimal-cusps-planar-bimolecular/`, responde 404.
- Según el buscador, el título exacto aparece como **P040** en la lista del repositorio público `https://github.com/michael-mislan/Reaction_Networks`, que podría ser del mismo autor (sin confirmar). Luis autorizó leerlo, pero esta sesión no lo pudo conectar.
- **Sigue SIN LEER.** Luis decidió dejarlo así. El paper ya dice que no se pudo leer.

## Fase 11. Preparación para publicar (a pedido de Luis)

- **No se publicó nada, no se reservó DOI y no se tocó `main`.**
- Revisión final con un programa nuevo que lee las redes del propio paper: 1 292 con dos estados, 352 biestables, ninguna contiene a otra (`review/revision_final/`).
- Antecedentes: dos búsquedas más. Se agregó la cita de Tang y Zhang (arXiv:2608.01116), tres especies pero otra clase de redes.
- Paquete en `problems/cstr-three-species-directed/publicacion/`: ficha para Zenodo, pasos y `poner_doi.py`, ensayado en una copia con un DOI ficticio.
- Lean no cambió. Sin horas nuevas de Actions.

## Horas de máquina

- **GitHub Actions:** diez corridas, una máquina cada una: seis limpias y cuatro fallidas de depuración (51797293526, 51797968504, 51799178901, 51801759183). Las que llevan segunda pasada del núcleo tardan de 17 a 25 minutos; las demás, de 2 a 8. En total, 1,7 horas de máquina; nunca más de dos a la vez.
- **Actions, segunda parte (desde las 12:33):** seis corridas, 4,8 horas de máquina: una limpia (51834249758, 2,7 horas repartidas), dos fallidas (51827251994 y 51829642250: la segunda pasada pedía `Bad.lean`, que aún no se importaba y no estaba compilado) y tres canceladas por mí (51831793457, para poner una versión más rápida; 51831942217, por falta de memoria; 51834090823, por el error 503). Nunca más de ocho máquinas a la vez.
- **Actions, tras la auditoría:** una corrida limpia (51842680725), 2,8 horas de máquina repartidas en ocho.
- **Máquina local (4 núcleos):** unas 5,6 horas de procesador entre las 08:28 y las 10:40, y unas 3,5 más desde las 12:33.

## Cómo retomar

1. **Auditoría hecha en dos rondas** (`problems/cstr-three-species-directed/review/`). Para publicar, seguir `publicacion/PASOS.md`: falta que Luis reserve el DOI.
2. Si se puede, leer a Lixiviant (2026), quizá en el repositorio indicado arriba (P040), y cotejar la figura 3 de Joshi y Shiu con el artículo original; se usó una transcripción.
3. Comprobar todo: `./reproducir.sh rapido` (unos dos minutos) y `./reproducir.sh lean`; en Actions se reparte en ocho máquinas (`.github/workflows/cstr-tres-especies.yml`).
4. Lo que queda abierto: las redes biestables mínimas con cuatro reacciones o más que no son átomos. El camino es el mismo: `scripts/busca_cono.py` para encontrar, `scripts/no_biestables_conos.py` con `REDES=` para descartar. **Cuidado con las redes en que una especie no participa:** los conos no sirven para ellas (`frontera` en `scripts/verifica_conos.py`).
5. Pasar a Lean las 251 redes de tres reacciones.
6. El README de la raíz no se tocó: agregar allí la fila de este problema cuando se apruebe.

## Resumen

1. **Meta C cumplida y demostrada en Lean:** con tres especies y cualquier número de reacciones, una red es multiestacionaria si y solo si contiene uno de 1 292 átomos.
2. Son 22, 397, 515 y 358 con 2, 3, 4 y 5 reacciones; son las redes mínimas exactas y no hay dos equivalentes. En Lean.
3. Agregar reacciones conserva la multiestacionariedad, incluso con concentraciones iguales. En Lean.
4. **Biestabilidad de los átomos, cerrada en Lean:** 352 sí (10, 78, 154 y 110) y 940 no. Ninguno sin decidir.
5. Con dos reacciones hay exactamente 10 redes biestables. En Lean.
6. Calculado, no en Lean: 251 redes biestables mínimas de tres reacciones; 404 redes reversibles mínimas; sin átomos hay a lo sumo 48 reacciones o 15 pares.
7. **Sin decidir:** la lista de redes biestables mínimas con cuatro reacciones o más.
8. Corrida limpia final: 51842680725 (commit 61574aa9), con éxito: compilación desde cero, solo axiomas estándar y segunda pasada del núcleo en los 413 módulos (15:20 – 15:52). Los archivos de Lean no cambiaron después.
9. **Un revisor externo debe mirar primero:** las definiciones en Lean, la noción de "contener" y las 251 redes de tres reacciones, que no están en Lean.
10. **Novedad:** no se encontró una clasificación anterior, pero la búsqueda fue corta y Lixiviant sigue sin leer.

**Fin de la primera parte: 11:04 (tope 11:28). Fin de la segunda: 25-dic-2026, 14:45 (Ecuador), antes del tope de las 15:33.**

## Publicación (25-dic-2026)

Luis pidió subirlos. DOI 10.5281/zenodo.25643868. Revisión previa en `review/revision_coordinador/`.

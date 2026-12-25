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

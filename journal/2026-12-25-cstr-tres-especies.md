# CSTR completamente abierto, tres especies, reacciones dirigidas: diario

Autor: Ing. Luis Campozano, MBA. Rama `claude/cstr-tres-especies`. Carpeta `problems/cstr-three-species-directed/`.

**Inicio: 25-dic-2026, 08:28 (Ecuador, UTC-5). Tope: 3 horas (11:28). Cierre reservado desde las 10:52.**

## Fase 0. Antecedentes (08:28 – 08:45)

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

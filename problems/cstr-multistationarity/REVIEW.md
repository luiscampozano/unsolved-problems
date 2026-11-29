# Paquete de revisión externa (para Gemini u otro revisor)

Repositorio: `luiscampozano/unsolved-problems`, carpeta `problems/cstr-multistationarity/`.
Autor: Ing. Luis Campozano, MBA (con asistencia de Claude).

## Instrucciones para el revisor

Actúa como revisor escéptico de un artículo de teoría de redes de reacciones químicas (CRNT). Tu trabajo es **encontrar errores**, no confirmar. Para cada afirmación de la lista: (1) di si el método usado la respalda de verdad, (2) señala supuestos ocultos, (3) propone una prueba concreta que podría refutarla. Revisa el código en `scripts/` y las definiciones en `lean/CSTR/Basic.lean`, `lean/CSTR/Nondeg.lean` y `lean/CSTR/Injective.lean`.

## Marco

Reactores de flujo continuo totalmente abiertos (CFSTR): cada especie tiene entrada `0 → X` y salida `X → 0`; cinética de acción de masas; complejos a lo más bimoleculares; reacciones no de flujo reversibles. Una red es **multiestacionaria** si para algunos parámetros positivos tiene dos estados estacionarios positivos distintos; **no degenerada** si además el jacobiano es invertible en ambos.

## Afirmaciones y nivel de verificación

| # | Afirmación | Cómo está verificada |
|---|---|---|
| 1 | Las redes bimoleculares reversibles de 2 reacciones son 385, no 386; el paper de Joshi y Shiu (2013) cuenta 7 en la partición (2,1,1,1,1,1) con m = 7 y existen 6 | Enumeración exhaustiva en Python (`scripts/enumerate.py`); las otras 14 particiones de m = 7 coinciden con el paper |
| 2 | De esas 385 (contando las desacopladas, como la Tabla 2 del paper): 35 multiestacionarias, 243 inyectivas, 107 con a lo sumo un estado | 35: Lean (no degeneradas). 243: Lean (teorema general de inyectividad de Craciun–Feinberg demostrado en Lean, `Injective.lean`). 107: Z3 |
| 3 | 3 reacciones, 2 especies: 151 redes; 81 multiestacionarias, 70 con a lo sumo un estado estacionario positivo. **Clasificación completa** | 81: Lean (no degeneradas). 13: Lean. 57: Z3 (todas), cvc5 (42), álgebra exacta con Descartes (27) |
| 4 | 3 reacciones, 3 especies: 1.863 redes; 1.022 multiestacionarias, 841 con a lo sumo un estado, **0 abiertas** | Multiestacionarias: Lean (no degeneradas) para 1.020; las otras 2 solo por herencia (Joshi–Shiu). Únicas: 279 Lean, 562 por procedimientos de decisión (Z3; Yices; las 5 más difíciles con la codificación de flujos + Fourier–Motzkin de `scripts/flux_combo.py`, revisada hoja por hoja con Z3) |
| 5 | 3 redes multiestacionarias no heredadas que el muestreo no encontró: 724, 772, 845 | Modelo de Z3 verificado en racionales exactos; Lean |
| 6 | 272 átomos de multiestacionariedad (lista no necesariamente completa: solo se buscaron a partir de redes no heredadas) (4 de 2 especies; 247 de 3 especies con 3 reacciones; 21 con 4) | Multiestacionariedad: Lean (no degenerada). Minimalidad: Z3 (quitar cualquier reacción o especie da *unsat*) |

## Puntos débiles que conviene atacar

1. **Z3, cvc5 y Yices no entregan certificados.** Revisa en especial `scripts/flux_combo.py`, `scripts/flux_fm.py` y `scripts/flux_fm2.py`: el cambio a flujos netos (φ, ψ), la eliminación de Fourier–Motzkin con división en casos por signo, y la combinación de formulaciones por regiones de y. Las afirmaciones de unicidad que dependen de ellos (107 + 57 + 556) y la minimalidad de los átomos confían en que el solucionador no tiene errores y en que la codificación es correcta. Revisa `scripts/z3_unique3.py` y `scripts/z3_aux.py`: la eliminación exacta de entradas y salidas (fijar x = (1,…,1) por escalamiento de especies, k₀ = 1 por escalamiento del tiempo), la simetría p → −p que reduce 26 casos a 13, y las identidades de conservación agregadas.
2. **Controles usados:** las codificaciones responden *sat* en todas las redes multiestacionarias conocidas y *unsat* en las que tienen demostración independiente. ¿Son suficientes?
3. **El muestreo falló dos veces:** no vio las redes 724/772/845, y llamó "átomos" a 201 núcleos que no lo eran. Ninguna afirmación final se apoya solo en muestreo, pero conviene verificar que así sea.
4. **"Herencia":** se usa que si una red contiene, como red incrustada, otra multiestacionaria, entonces es multiestacionaria (Joshi y Shiu, 2013). Revisa que la noción de incrustación usada (`scripts/classify_r.py`, `inherited`) coincida con la del teorema.
5. **Átomos:** la definición usada es "quitar una reacción dirigida o una especie destruye la multiestacionariedad". Compara con la definición de "átomo de CFSTR" del paper.
6. **Novedad:** no encontramos en la literatura una clasificación de redes totalmente abiertas con tres reacciones (se revisó Joshi–Shiu 2013, Tang–Xu 2021, Yao–Sadeghimanesh–England 2024 y las listas de Banaji). Busca trabajos que ya lo hayan hecho.

## Cómo reproducir

- Lean 4 v4.33.1 + Mathlib (rev en `lean/lakefile.toml`): `lake build` en `lean/`; cada archivo imprime los axiomas usados (solo `propext`, `Classical.choice`, `Quot.sound`).
- Python 3 con `sympy`, `scipy`, `z3-solver`, `cvc5`: los scripts están en `scripts/`; los resultados, en `catalog/*.json`.

## Revisión de Gemini (28 nov 2026) y respuesta

| # | Punto de Gemini | Estado |
|---|---|---|
| 1 | `flux_fm.py` daría unsat falso con patrones que contienen yᵢ = 1 | Correcto como bug; no afectaba a las 5 redes (sus patrones no tienen ceros). Corregido: aserción que prohíbe esos patrones |
| 2 | La sustitución de igualdades podía perder la región A = 0 ∧ B = 0; además el bucle no actualizaba las igualdades restantes | Correcto. Corregido con `subst_branches` (dos ramas exactas, recursiva). Las 5 redes se volvieron a demostrar: todas unsat; Z3 coincide en 56 hojas, 1 desconocida, 0 desacuerdos |
| 3 | Los 272 átomos pueden no ser todos | Correcto, y se confirmó: buscando en las 1.138 redes multiestacionarias aparecen más átomos (ver `catalog/atoms_complete.json`). La lista nueva depende de unas pocas subredes que ningún solucionador decidió |
| 4 | "Un solo estado" debe ser "a lo sumo uno" | Correcto. Corregido en todo el texto |
| 5 | `zsign` podía dar resultados distintos en dos llamadas | Correcto. Corregido: el signo se calcula una vez y se guarda |
| 6 | Los solucionadores no dan certificados | Resuelto para 2 especies: las 57 redes tienen prueba en Lean con certificados explícitos (sin SMT). En 3 especies, 123 de 562 redes ya tienen certificados exactos (verificados en Python); el resto, pendiente |
| 7 | 385 incluye redes desacopladas, aunque el texto del paper dice quitarlas | Aclarado en el README |
| 8 | `detL`/`jac` de Lean no están ligados a `Matrix.det` ni a la derivada | Correcto; anotado como pendiente |
| 9 | Contradicciones en el README (red 384, no degeneración) | Corregidas |

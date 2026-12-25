# Diario: biestabilidad en redes bimoleculares completamente abiertas de dos especies

- **Proyecto:** Ing. Luis Campozano, MBA. **Constructor:** Claude (Claude Code). **Rama:** `claude/cstr-biestabilidad`. **Carpeta:** `problems/cstr-bistability-two-species/`.
- **Etiquetas:** [DEMOSTRADO] prueba escrita o de Lean; [CALCULADO] salida de un programa; [CONJETURADO] sin prueba.
- Las horas son de Ecuador (UTC−5).

---

# Fase 0 — Antecedentes y registro previo (inicio 2026-12-24 16:55)

## 0.1 Pregunta

¿Qué redes bimoleculares completamente abiertas con dos especies, con cualquier número de reacciones, admiten dos estados estacionarios positivos y estables? Se busca la lista completa de redes mínimas.

## 0.2 Antecedentes: no encontré que esté resuelta

| Trabajo | Qué cubre | ¿Resuelve la pregunta? |
|---|---|---|
| Peng, arXiv:2610.32739 (oct. 2026). **Leído completo**, con sus archivos auxiliares | Complejos X, Y, 2X, X+Y, 2Y (sin el 0); hasta 3 reacciones dirigidas; 681 redes, 27 biestables | No: faltan el complejo 0 y las redes de 4 o más reacciones |
| Campozano, `problems/cstr-four-reactions-two-species` (dic. 2026) | 26 reacciones dirigidas, cualquier número; 16 átomos de multiestacionariedad | No: decide si hay dos estados, no si son estables |
| Joshi y Shiu, arXiv:1108.5238; Joshi, arXiv:1207.6018 | Multiestacionariedad con 1 o 2 reacciones | No |
| Banaji y Pantea, arXiv:1608.08400 | Herencia de la multiestacionariedad no degenerada | Da la idea de la fase 2, no la lista |
| *Addition of flow reactions preserving multistationarity and bistability*, arXiv:1909.11940 | Agregar flujos | No (visto solo el resumen) |
| Banaji, Boros y Hofbauer, arXiv:2406.13451 | Bifurcaciones de redes planas con pocas reacciones | No (resumen) |
| Ramakrishnan y Bhalla, *PLoS Comput. Biol.* 2008 (PMC2440819) | Muestreo numérico de interruptores con pocas moléculas y reacciones | No: es muestreo, sin prueba (resumen) |
| Lixiviant, *Reaction-minimal cusps in planar bimolecular mass-action networks* (sep. 2026) | Cúspides mínimas en redes planas | **NO LEÍDO**: el sitio lixiviant.ai no se puede abrir desde aquí. Es el riesgo principal de antecedente. Lo citan Peng y otros |

- Búsqueda hecha el 24-dic-2026 en el buscador web y en el listado de arXiv (cuatro consultas). **Una búsqueda sin resultados no prueba que nadie lo haya hecho.**

## 0.3 Definiciones (fijadas antes de calcular)

- **Complejos:** 0, A, B, 2A, A+B, 2B. **Reacciones:** las 26 dirigidas entre complejos distintos que no son entrada ni salida (0→A, 0→B, A→0, B→0).
- **Completamente abierta:** además hay entrada u₁, u₂ > 0 y salida d₁x, d₂y con d₁, d₂ > 0. Las dos salidas pueden ser distintas (modelo F de Peng). Aparte se anota si basta con d₁ = d₂ (modelo E).
- **Red:** un conjunto de las 26 reacciones, todas con constante k > 0, cinética de acción de masas.
- **Estable:** los dos autovalores del jacobiano tienen parte real negativa; en 2×2, traza < 0 y determinante > 0 (estricto).
- **Biestable:** hay constantes positivas con dos estados estacionarios positivos distintos, los dos estables.
- **Mínima:** biestable, y deja de serlo al quitar cualquier reacción (no de flujo). Se cuenta salvo intercambio A↔B.
- El caso límite "estable pero con determinante cero" no cuenta como estable. Queda fuera por definición.

## 0.4 Hipótesis

- **H1 (herencia).** Agregar reacciones conserva la biestabilidad. *Se refuta* con una red biestable y una red más grande que no lo sea.
- **H2 (traza).** En todo estado positivo de esta clase la traza es negativa; "estable" equivale a determinante > 0. *Se refuta* con un estado de traza ≥ 0.
- **H3 (tres estados).** Dos estados estables obligan a un tercer estado positivo entre ellos.
- **H4 (Peng).** Mi código da las mismas 27 redes en su clase.
- **H5 (lista).** Hay redes mínimas nuevas: unas con el complejo 0 y, tal vez, otras con 4 o más reacciones. No sé cuántas.

## 0.5 Criterios

| | Éxito | Fracaso o parcial |
|---|---|---|
| Fase 1 | Las 27 de Peng, una por una, y las otras 654 sin testigo | Cualquier diferencia sin explicar: no se sigue |
| Fase 2 | Teorema de herencia, o contraejemplo exacto | Ninguno de los dos |
| Fase 3 | Cada red mínima con testigo racional exacto comprobado por un programa aparte | Testigos solo numéricos |
| Fase 4 | Todo conjunto que no contiene una mínima queda probado como no biestable | Los que no salgan van a la lista "no decidido"; el resultado se anuncia como parcial |
| Fase 5 | Teorema "biestable si y solo si contiene una mínima" sin sorry ni native_decide, axiomas estándar | Partes sin Lean se marcan [NO VERIFICADO] |

- No encontrar un testigo **no** es prueba de que no exista. Solo una demostración pasa una red a "no biestable".

## 0.6 Plan de método (antes de calcular)

- Con los estados fijos, las ecuaciones son lineales en las constantes. Tres estados p₁, p₂, p₃ dan un sistema lineal: la búsqueda es programación lineal para cada trío de puntos.
- Si H1 vale, basta con las redes mínimas y con los conjuntos **maximales** que no contienen ninguna.
- Para los maximales se buscarán pesos (certificados de Farkas) como en el paper anterior, pero con tres puntos.

**Fin de la fase 0:** 2026-12-24 16:57. **Máquina:** 0 h de GitHub Actions. **Veredicto:** no está resuelta según lo que encontré; se sigue.

---

# Fase 1 — Las 27 redes de Peng con código propio (16:57 a aprox. 17:16)

- **Resultado [CALCULADO]:** 681 redes (1, 10, 100 y 570 por tamaño), 27 biestables con testigo racional exacto, **la misma lista que la Tabla 1 de Peng, red por red**. En las otras 654 no apareció testigo (`scripts/f1_peng.py`, 13 s). H4 se cumple. Que las 654 no son biestables queda demostrado después, en la fase 4.
- **Qué falló primero y por qué.** La primera búsqueda fijaba tres estados al azar y resolvía un problema lineal. Dio **22 de 27**. Las 5 que faltaban (N0474, N0476, N0477, N0548 y N0549) tienen un solo término no lineal en el balance de A; eso obliga a los tres estados a caer sobre una curva exacta, y un punto al azar nunca cae ahí.
- **Vía que sí sirvió:** fijar solo los **dos** estados estables, elegir las constantes de reacción y despejar entradas y salidas de forma exacta. Así todas las condiciones son desigualdades estrictas.
- También hubo falsos positivos por redondeo. Desde entonces **solo cuenta un testigo si se comprueba con fracciones exactas**.
- El código auxiliar de Peng no se ejecutó; solo se leyó.

# Fase 2 — Herencia (aprox. 17:16; cerrada con el commit de las 17:22)

- **H1 se cumple [DEMOSTRADO, `PRUEBA.md` §3; Lean en la fase 5].** Se dejan quietos los dos estados y se corrigen entrada y salida de cada especie. No hace falta el teorema de la función implícita.
- El paso delicado es que los dos estados deben diferir **en las dos especies**. Es cierto en toda la clase (§2).
- **H2 se cumple [DEMOSTRADO, §1]:** la traza siempre es negativa. Estable equivale a determinante > 0.
- **Salidas iguales (d₁ = d₂).** Al cerrar esta fase escribí que haría falta la función implícita. **Era un error:** basta con ajustar además la constante de una reacción vieja. Corregido en la fase 5; está en `PRUEBA.md` §3 y en Lean.

# Fase 3 — Redes mínimas (aprox. 17:05 a 17:20)

- **Resultado [CALCULADO, testigos exactos]:** **162 redes mínimas**, salvo A↔B:

| Reacciones | Sin el complejo 0 | Con el complejo 0 | Total |
|---|---|---|---|
| 3 | 27 (las de Peng) | 17 | 44 |
| 4 | 68 | 32 | 100 |
| 5 | 10 | 8 | 18 |
| 1, 2, 6 o más | 0 | 0 | 0 |

- H5 se cumple: sí hay redes mínimas de 4 y de 5 reacciones.
- Las 162 tienen también un testigo con **salidas iguales** (d₁ = d₂), `catalog/equal.json`.
- `scripts/f3_check.py`, que no comparte código con la búsqueda, comprobó los 324 testigos, que ninguna mínima contiene a otra y que la lista de máximos cubre todos los conjuntos.

# Fase 4 — Las demás no son biestables (aprox. 17:08; cerrada con el commit de las 17:22)

- Los conjuntos sin ninguna mínima caben en **33 máximos** (salvo A↔B). 20 no contienen ningún átomo de multiestacionariedad y ya los cubre el teorema anterior.
- Los otros 13 están **[DEMOSTRADO a mano]** en `PRUEBA.md` §4 a §6: los estados son raíces de un cúbico y el signo del determinante obliga a un patrón de signos imposible. Siete familias, K1 a K7. `scripts/f4_cases.py` comprueba reacción por reacción que cada máximo cumple las hipótesis de su familia.
- **No decididos: ninguno.**
- La idea inicial (certificados de Farkas con tres puntos) no hizo falta.
- H3 (el tercer estado) queda como consecuencia del lema del cúbico; la prueba no lo usa.

**Máquina hasta aquí:** 0 h de GitHub Actions; unos 10 minutos de cálculo local con 4 núcleos.

**Sobre las horas de las fases 1 a 4:** las horas seguras son 16:55 (inicio), 16:57:35 (commit de la fase 0), 17:18 (lectura del reloj) y 17:22:42 (commit de las fases 1 a 4). Los límites entre esas fases son aproximados y se traslaparon. Antes decía que la fase 4 terminó a las 17:35; era un error y se corrigió con la hora del commit.

# Fase 5 — Lean 4 (17:22 a 17:44)

- **Resultado [DEMOSTRADO]:** `Bistab.classification`: una red es biestable si y solo si contiene una de las 162. También `classification_eq` (salidas iguales), `minimal_iff` (la lista es exactamente esa), `minimal_sizes`, `jacobian` y `stable_iff`.
- 13 módulos, 2.663 líneas, 171 teoremas con nombre. Sin `sorry` ni `native_decide`. Axiomas: `propext`, `Classical.choice`, `Quot.sound`.
- **Corrida limpia:** GitHub Actions 51679754257, commit c965c4b1, éxito. Lean: 17:38:34 a 17:44:16 (5 min 42 s). Datos: 19 s.
- **Sabotajes:** un testigo alterado, una hoja del árbol cambiada y una red biestable metida en una familia. Lean rechazó los tres.
- **Qué falló:** faltaban módulos de tácticas de Mathlib, una igualdad del lema del cúbico tenía el signo cambiado y 5 conjuntos quedaron mal enlazados al intercambiar A y B. Ninguna falla tocó un enunciado.
- La caché de Mathlib no se puede bajar desde esta sesión; aquí se compiló desde fuente lo necesario, y la prueba completa corre en Actions.

# Fase 6 — Paper y guía de auditoría (17:39 a 17:53; se traslapó con la corrida de Lean)

- Paper en español y en inglés, 15 páginas cada uno. `README.md`, `LITERATURA.md`, `GUIA-AUDITORIA.md`, `REVIEW.md` y `reproducir.sh`. Sin DOI y sin publicar.
- **Resumen de la lista [CALCULADO, exacto]:** 15 patrones dan justo las 162 redes (`scripts/f6_boxes.py`).
- **Conteo [CALCULADO]:** de 33.562.623 redes no vacías, salvo A↔B, 32.398.728 son multiestacionarias y 32.159.642 biestables (`scripts/f6_counts.py`). Desde 21 reacciones todas son biestables.
- La búsqueda completa se repitió desde cero (`./reproducir.sh busqueda`, 86 s): las mismas 162 y los mismos 33.
- **Antecedentes, segunda vuelta:** el manuscrito de Lixiviant sigue **sin leer**. Luis autorizó abrir lixiviant.ai, pero la página ya no existe (404). El buscador lo ubica también en un repositorio público ajeno, y no hubo permiso para abrirlo. Se agregó al paper la cita de Wilhelm (2009) y del Lema 27 de Banaji, Boros y Hofbauer, que son cercanos pero responden otra pregunta.

# Balance

| | |
|---|---|
| Demostrado (Lean) | La clasificación, la lista completa de 162 mínimas, la herencia y el caso de salidas iguales |
| Calculado | Conteos por tamaño y los 15 patrones |
| No decidido | Ninguna red de la clase |
| Abierto | Conseguir y leer el manuscrito de Lixiviant; auditoría de Gemini Helium; tres especies |

**Máquina:** corrida 51679754257: 0,10 h (Lean 5 min 42 s, datos 19 s). Corrida 51681031993 (commit 1c8dd1d0, con la búsqueda completa): 0,11 h, éxito. Total: 0,21 h, dos máquinas a la vez como máximo. Cálculo local: menos de una hora con 4 núcleos, casi todo compilando Mathlib.

## Cómo retomar

1. Rama `claude/cstr-biestabilidad`, carpeta `problems/cstr-bistability-two-species/`. Leer `README.md`.
2. Leer el manuscrito de Lixiviant y actualizar `LITERATURA.md` y la sección 8 del paper. Si ya contiene esta clasificación, decirlo en el título y el resumen.
3. Pasar `GUIA-AUDITORIA.md` a Gemini Helium; guardar su informe en `review/gemini_review.md` y responder en `review/respuesta.md`.
4. Con la auditoría cerrada: fecha y estado del paper, y después Luis decide si se publica.

# Fase 7 — Respuesta a la auditoría (18:20 a 18:25)

- Gemini Helium auditó el commit df037294: **correcto con observaciones**, sin errores matemáticos. Informe en `review/gemini_review.md` (subido a las 18:02), sin cambios. Respuesta en `review/respuesta.md`.
- **Cerrado [CALCULADO]:** las 27 redes coinciden con la Tabla 1 de Peng, reacción por reacción. El conteo por tamaños sale igual por un segundo camino.
- **Corregido:** el borrador daba poco crédito a Peng. Su Lema 3 ya tiene la traza negativa, que dos estados difieren en las dos especies y la reducción a una variable; y ya usa la herencia para la biestabilidad. No lo vio la auditoría.
- **Sigue abierto:** el manuscrito de Lixiviant. Nadie lo ha leído.
- Lean no cambió. Los cambios del paper son posteriores a la auditoría.
- **Para retomar:** los pasos 1 a 3 de "Cómo retomar" están hechos, salvo leer a Lixiviant. Falta que Luis decida si se publica con esa salvedad.

# Publicación (25-dic-2026)

- Luis pidió revisar y publicar. Revisión previa en `review/revision_coordinador/`, sin errores. DOI 10.5281/zenodo.25630696. El manuscrito de Lixiviant sigue sin leer; el paper lo dice.

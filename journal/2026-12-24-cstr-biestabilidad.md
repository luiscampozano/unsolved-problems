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

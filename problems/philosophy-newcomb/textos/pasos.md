# F1 — Pasos de cada argumento, con su cita y su "forma prevista"

Este archivo lista, paso por paso, lo que dice cada texto que vamos a formalizar. Para cada paso: de dónde sale (autor, obra, página), la cita corta, qué tipo de paso es y cómo pensamos escribirlo en el demostrador ("forma prevista").

Nada de esto está verificado todavía: es el **plano** antes de construir. Las verificaciones vienen en F3 (Z3) y F4 (Lean), después de que Luis apruebe el pre-registro.

**Analogía de planta.** Es como el diagrama de proceso antes de montar la línea: cada equipo con su ficha técnica (la cita) y la conexión que tendrá con el siguiente (la forma prevista). Si una ficha no cuadra con la conexión, se ve aquí y no después de soldar.

## Fuentes y cómo se citan las páginas

| Clave | Texto | Versión que leímos | Páginas que usamos |
|---|---|---|---|
| **N69** | Nozick, R. (1969). *Newcomb's Problem and Two Principles of Choice*. En Rescher (ed.), *Essays in Honor of Carl G. Hempel*, pp. 114–146. DOI 10.1007/978-94-017-1466-2_7 | escaneo de la edición original | las del libro |
| **WB** | Wolpert, D. H. y Benford, G. (2013). *The lesson of Newcomb's paradox*. Synthese 190: 1637–1646. DOI 10.1007/s11229-011-9899-3 | **preprint arXiv 0904.2540v3** (archivo fuente "newcomb.arxiv.for.synthese.tex"), 22 pp. | las del **preprint v3** |
| **LZ** | Li, Z. y Zenker, F. (2021). *A probabilistic approach to Newcomb's problem* (título según la revista). Synthese 199: 5125–5143. DOI 10.1007/s11229-020-03018-y | versión publicada, acceso abierto | las de la revista |

**Sobre WB.** La versión publicada en Synthese es de pago, y no la compramos (decisión de Luis del 14-12-2026: no hay presupuesto y no es imprescindible). Usamos el preprint v3, que es el texto preparado para Synthese. Hay una consecuencia que dejamos escrita desde ya: LZ critican la "fórmula (1)" de la sección 2 de la versión publicada. En el preprint v3, la fórmula de la sección 2 **no lleva número**, y la ecuación (1) del preprint (p. 9) es otra: la factorización general de una red bayesiana. Por eso todo lo que digamos sobre esa crítica (hipótesis H-1) se dirá "según el preprint v3". [SUPUESTO] Damos por hecho que la fórmula de la sección 2 no cambió de contenido entre el preprint y la versión publicada.

## Vocabulario mínimo para leer la tabla

- **y**: tu elección. AB = tomar las dos cajas; B = tomar solo la caja opaca.
- **g**: la predicción del predictor (W en WB; F, de *forecast*, en LZ). En LZ la elección se llama C.
- **P(y, g)**: la probabilidad **conjunta**, es decir, la tabla 2×2 con la probabilidad de cada combinación de elección y predicción.
- **P(g | y)**: probabilidad **condicional**, "qué tan probable es la predicción g si eliges y". Se calcula como P(y, g) / P(y).
- **Delta de Kronecker** δ<sub>a,b</sub>: vale 1 si a = b y 0 si no.
- **Exactitud α**: probabilidad de que el predictor acierte, con α entre 1/2 y 1.
- **Peligro de Lean** (Lean es el demostrador): en Lean, dividir entre cero da 0 y no un error. Por eso cada condicional llevará **escrita la hipótesis de que el denominador es positivo**. Si la olvidáramos, Lean podría "probar" cosas falsas sin avisar.

**Tipos de paso:**
- **[DEF]**: definición.
- **[PREM]**: premisa, lo que el autor da por cierto.
- **[INF]**: inferencia, lo que el autor dice que se deduce.
- **[CONCL]**: conclusión.

---

## 1. Nozick 1969 — los dos principios

| Id | Cita (N69) | Tipo | Forma prevista |
|---|---|---|---|
| N-1 | "Among those actions available to a person, he should perform an action with maximal expected utility." (p. 118) | [DEF] principio de utilidad esperada (MEU) | Predicado `eligeMEU (pesos : Opcion → Opcion → ℚ) (u) (a)`: a maximiza Σ<sub>s</sub> peso(s\|a)·u(a,s). Los pesos son un **parámetro**, porque el texto no dice si son condicionales o no. |
| N-2 | "If there is a partition of states of the world such that relative to it, action A weakly dominates action B, then A should be performed rather than B." (p. 118) | [DEF] principio de dominancia | Predicado `domina (u) (A B)`: para todo estado s, u(A,s) ≥ u(B,s), y existe un s con desigualdad estricta. |
| N-3 | "(B1) contains $1000. (B2) contains [$M or nothing]" (p. 114); pagos "$M + $1000" y "$1000" (p. 115). Con $M = 1 000 000 queda la tabla 1000 / 0 / 1 001 000 / 1 000 000 de WB (Tabla 1, p. 19) | [PREM] | `def pago : Opcion → Opcion → ℚ`. Lo hecho en F0 ya usa estos números. |
| N-4 | "relative to one partition of the states of the world, one action A dominates another, whereas relative to another partition [...] it does not" (p. 119) | [PREM] la dominancia depende de cómo se parten los estados | Se registra solamente: el mapa de principios (F5) lo usará. |
| N-5 | "I believe that one should take what is in both boxes" (p. 135) | [CONCL] Nozick se inclina por dos cajas | Solo se cita; no se formaliza (es una opinión, no un paso lógico). |

## 2. Wolpert y Benford — preprint v3

| Id | Cita (WB) | Tipo | Forma prevista |
|---|---|---|---|
| WB-1 | Fearful: "P(y, g) = P(g \| y)P(y) where P(g \| y) is pre-fixed, by W's prediction algorithm." (§2, p. 4; ec. (2), §4.1, p. 11) | [DEF] red del "Temeroso": tú fijas P(y) y W fija P(g\|y) | `estructura Fearful`: tú escoges `py : Opcion → ℚ` (distribución) y W escoge `pgy : Opcion → Opcion → ℚ`; la conjunta es `pgy y g * py y`. Convención del texto: vale 0 cuando P(y) = 0 (p. 11). |
| WB-2 | Utilidad esperada del Temeroso: 1000[P(ab\|AB)P(AB)] + 1001000[P(b\|AB)P(AB)] + 0[…] + 1000000[P(b\|B)P(B)] (§2, p. 4) | [DEF] la UE suma las **cuatro** celdas, cada una pesada por la conjunta | `UE (P : conjunta) = Σ_{y,g} P(y,g)·pago(g,y)`. Es la UE de una **estrategia mixta** P(y), no de una acción suelta. **Esta es la fórmula que LZ critican** (ver LZ-N6). |
| WB-3 | "Provided that [...] W's prediction algorithm is accurate enough [...] you should set P(B) = 1." (§2, p. 4) | [INF] | Teorema: si α > α\*, entonces el máximo de UE sobre P(B) ∈ [0,1] se alcanza en P(B) = 1. Lo que esperamos es α\* = 0,5005 (H-5). |
| WB-4 | Realist: "P(y, g) = P(y \| g)P(g) = P(y)P(g)" (§2, pp. 4–5; ec. (3), §4.2, p. 12) | [DEF] red del "Realista": W fija P(g) y tú fijas h(y) = P(y\|g) | `estructura Realist`: conjunta `h y * pg g`. |
| WB-5 | "achieved by setting P(B) = 0, no matter what P(g) is" (§2, p. 5) | [INF] dominancia dentro de la red del Realista | Teorema: para todo pg, UE(h = δ<sub>AB</sub>) ≥ UE(h) para todo h. |
| WB-6 | "The simple fact that those two decompositions differ is what underlies the resolution of the paradox" (§2, p. 5; LZ lo citan como p. 1642 de la versión publicada) | [CONCL] tesis central | No es un teorema. Es lo que F7 debe clasificar como (a), (b) o (c). |
| WB-7 | Escenario [1]: tu conjunto de estrategias es la unión de los dos, y el de W también; "your choice of h fully specifies P(g) [...] scenario [1] is impossible; it is over-played" (§4.3, p. 14, y nota 6) | [INF] | Teorema: si P(g\|y) = δ<sub>g,y</sub> en el soporte, entonces P(g) queda determinada por h. Así, W no puede fijar P(g) libremente. |
| WB-8 | Escenario [2]: "there is a unique joint distribution in S<sub>y</sub> ∩ S<sub>W</sub>: the product distribution P(y)P(g) [...] this is just Realist's extended game" (§4.3, p. 14) | [INF] | Teorema: la intersección de esas estrategias es exactamente el producto. |
| WB-9 | Escenario [3]: con P(g\|y) = αδ + (1−α)(1−δ), "the only way that P(y \| g) can be g-independent [...] is if it is one of the two delta functions" (§4.3, p. 15) | [INF] remite al apéndice | Corolario del lema WB-A. |
| WB-A1 | Tabla 2 (apéndice, p. 20): P(g, y) = αz<sub>AB</sub>, (1−α)z<sub>B</sub>, (1−α)z<sub>AB</sub>, αz<sub>B</sub>, con z<sub>AB</sub> + z<sub>B</sub> = 1 | [DEF] | Construcción de la tabla desde α y z. |
| WB-A2 | Hipótesis: α ∈ (1/2, 1]; P(y\|g) no depende de g para todo g con P(g) ≠ 0 (apéndice, p. 20) | [PREM] | Hipótesis explícitas `hα : 1/2 < α ∧ α ≤ 1`, más independencia escrita **sin dividir**, en producto cruzado, con P(g) > 0 explícito. |
| WB-A3 | "If both z<sub>AB</sub> ≠ 0 and z<sub>B</sub> ≠ 0 [...] αz<sub>AB</sub>/((1−α)z<sub>B</sub>) = (1−α)z<sub>AB</sub>/(αz<sub>B</sub>) (4) which is impossible given our bounds on α. Accordingly, either z<sub>AB</sub> or z<sub>B</sub> equals zero. QED" (apéndice, p. 20) | [INF] + [CONCL] | **Lema WB**: bajo WB-A2, z<sub>AB</sub> = 0 ∨ z<sub>B</sub> = 0. Prueba prevista: de la ec. (4) sale α² = (1−α)², luego α = 1/2, que está excluido. Z3 ya lo confirmó para α = 3/4 en F0; en F3 se hará para α simbólico, y en F4 en Lean. |

## 3. Li y Zenker 2021

**Errata [HIPÓTESIS H-3, NO VERIFICADO].** LZ asocian los principios a los bandos de forma distinta en distintas secciones:
- En §2 (p. 5127) y §3.2.1 (p. 5130): ADS-P, la dominancia, lleva a dos cajas, y MEU-P a una caja.
- En §4.2 (p. 5136) dicen que "Nozick takes ADS-P to dictate this choice" (una caja), y en §4.3 (p. 5138) que los de dos cajas "base the decision on MEU-P".
- En §5 (p. 5140) vuelven a decir que "two-boxing is consistent with ADS-P".

Lo tratamos como una errata y no como un argumento.

| Id | Cita (LZ) | Tipo | Forma prevista |
|---|---|---|---|
| LZ-0 | eu(C) = Σ [P(C, F) × u(C, F)] (§4.1, p. 5135) | [DEF] | Igual que WB-2: **los mismos pesos conjuntos** (base de H-1). |
| LZ-1 | eu(A1) = 1 000 000 [P(B2, b2)] + 0 [P(B2, b1b2)] (1); eu(A2) = 1 001 000 [P(B1B2, b2)] + 1000 [P(B1B2, b1b2)] (1′) (§4.1, p. 5136) | [DEF] | Una fila de WB-2 por acción. Sumadas, dan exactamente WB-2. |
| LZ-N6 | Nota 6: la fórmula (1) de WB "states only the sum of the actions' eu-values" (p. 5136). Ejemplo de desarme de Jeffrey: −10 + (−30) = −40 | [INF] crítica a WB | **H-1 [NO VERIFICADO]**: en WB, la suma pondera por la conjunta P(y,g) = P(y)·P(g\|y). Por eso es la UE de la estrategia mixta y no una suma de UE de acciones. El ejemplo de −40 suma con peso 1 cada acción, lo que equivale a P(y) = 1 para ambas, que no es una distribución. Forma prevista: teorema UE(P) = P(AB)·eu(AB) + P(B)·eu(B), con eu condicionales y P(y) > 0. Y contraejemplo: la "suma" del ejemplo de Jeffrey no es UE(P) para ninguna P(y) válida. |
| LZ-2 | P(C, F) = P(C)P(F\|C), "If P(C) = 0, then P(C)P(F\|C) = 0" (2) (§4.2, p. 5136) | [DEF] red de una caja | Igual que WB-1. |
| LZ-3 | P(F\|C) = δ<sub>F,C</sub> (3) (§4.2, p. 5137) | [PREM] predictor perfecto | `pgy = δ`. |
| LZ-4 | eu(A1) = 1 000 000 P(B2) (4); eu(A2) = 1000 P(B1B2) (4′) (p. 5137) | [INF] | Teorema: con LZ-3, LZ-1 se reduce a (4) y (4′). Fácil. |
| LZ-5 | "she ought to choose A1, i.e., 'one-box' in all cases" (p. 5137) | [CONCL] | Igual que WB-3 con α = 1. |
| LZ-6 | P(C, F) = P(F)P(C\|F) (5); P(C\|F) = h(C) (§4.3, p. 5138) | [DEF] red de dos cajas | Igual que WB-4. |
| LZ-§5.1–2 | (1) P(C,F) = P(C)×P(F\|C) "one-boxer"; (2) P(C,F) = P(F)×P(C\|F) "two-boxer" (§5, p. 5139) | [PREM] | Las dos factorizaciones sobre la **misma** conjunta. |
| LZ-§5.3 | "P(C) × P(F\|C) = P(F) × P(C\|F) from (1) & (2), by identity" (3) (p. 5139) | [INF] | Cierto **siempre** (regla del producto). En Lean: lema con P(C) > 0 y P(F) > 0 explícitos. |
| LZ-§5.4 | "P(F\|C) = P(F) iff P(C\|F) = P(C)" (4) (p. 5139) | [INF] | Cierto con denominadores positivos (simetría de la independencia). **Falla** si P(C) = 0 o P(F) = 0, por la convención de Lean y por la convención de LZ-2. |
| LZ-§5.5 | "P(C\|F) = P(C) [the choice is causally independent of the forecast]" (5) (p. 5139) | [PREM] supuesto del bando de dos cajas | Hipótesis. |
| LZ-§5.6 | "P(F\|C) ≠ P(F) [the forecast is very accurate]" (6) (p. 5139) | [PREM] supuesto del bando de una caja | Hipótesis. **H-2 [NO VERIFICADO]**: con una elección pura (P(C) es una delta, que es justo la estrategia óptima de los dos bandos), P(F\|C) = P(F) en todo el soporte aunque el predictor sea perfecto. Entonces (6) es falsa en ese caso, y la prueba de LZ **no** cubre las estrategias puras. Es el caso que el lema WB-A3 sí trata. Para que (6) valga hace falta la premisa oculta 0 < P(C) < 1. |
| LZ-§5.7–8′ | "(7) P(C\|F) = P(C) implies P(F\|C) = P(F) [...] by modus tollens [...] (8) P(C\|F) ≠ P(C) [...] (5) and (8′) are contradictory. QED" (pp. 5139–5140) | [INF] + [CONCL] | Teorema LZ: (5) ∧ (6) ⊢ ⊥, con denominadores positivos. Esperamos que sea válido **dado** 0 < P(C) < 1 y 0 < P(F) < 1 (H-2b), y que sin esa premisa la estrategia pura sea un caso que la prueba no cubre (H-2a). |
| LZ-C | "Newcomb's problem is meaningful either as a 'one-boxer' or as a 'two-boxer' understands it" (§5, p. 5140) | [CONCL] tesis central | Igual que WB-6: a clasificar en F7. |

## 4. Qué se formaliza y qué no

- **Se formaliza** (F3 en Z3, F4 en Lean):
  - N-1 a N-3;
  - WB-2 a WB-5, WB-7, WB-8, WB-A1 a WB-A3;
  - LZ-0, LZ-1, LZ-N6 (como un teorema y un contraejemplo), LZ-3, LZ-4, LZ-§5.1 a LZ-§5.8′.
- **No se formaliza**, solo se cita: N-4, N-5, WB-6, LZ-C. Son tesis interpretativas; se argumentan en la clasificación (F7), separadas de lo probado.
- **Pendiente de texto publicado:** la numeración "(1)" de WB que critica LZ-N6. Ruta gratuita si hace falta: pedir la versión publicada a D. Wolpert por correo (Santa Fe Institute). No bloquea nada.

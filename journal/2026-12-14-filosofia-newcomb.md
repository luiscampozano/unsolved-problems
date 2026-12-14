# Diario: el problema de Newcomb con el método "formalizar para resolver" (segundo problema de filosofía)

- **Fecha:** 2026-12-14 (hora de Ecuador, UTC−5).
- **Autor del proyecto:** Ing. Luis Campozano, MBA (ORCID 0009-0008-4424-9090).
- **Sesión 1:** Claude (Opus 5.5), de 15:12 a 19:12 como máximo (4 h autorizadas por Luis). Disección, revisión de literatura, recomendación y hoja de ruta. **No se ha formalizado nada todavía.**
- **Carpeta:** `problems/philosophy-newcomb/`.
- **Método y vocabulario:** los del diario de la Bella Durmiente (`journal/2026-12-14-filosofia-bella-durmiente.md`). Lo leí y no toqué sus archivos.

> Marcas usadas en este diario (las mismas de la Bella Durmiente):
> - **[PUBLICADO]**: sale de una fuente leída en esta sesión, con su enlace o DOI (los DOI se comprobaron en Crossref);
> - **[SUPUESTO]**: es una decisión nuestra;
> - **[HIPÓTESIS]**: es lo que se espera encontrar;
> - **[NO VERIFICADO]**: es una afirmación lógica que todavía no compiló en ningún demostrador.
> - **[NO LEÍDO COMPLETO]**: la fuente existe (DOI comprobado) pero no pude leer su texto en esta sesión (es de pago o el servidor falló).

---

## 0. Vocabulario adicional (con analogías de planta)

| Término | Qué es | Analogía |
|---|---|---|
| **Utilidad esperada** | Promedio de lo que ganas, ponderado por la probabilidad de cada resultado | El rendimiento esperado de un lote: cada resultado posible por su probabilidad |
| **Dominancia** | Una acción A domina a B si, pase lo que pase en el mundo, A da igual o más que B (y más en algún caso) | Un catalizador que da más conversión que otro a cualquier temperatura de operación |
| **Teoría de la decisión evidencial** (EDT, de Jeffrey) | Elige la acción con mayor utilidad esperada calculada con la probabilidad del estado *dado que eliges esa acción*. Tu elección cuenta como evidencia | Si los lotes que pasan por el operador A suelen salir bien, prefieres que lo opere A aunque no sepas por qué |
| **Teoría de la decisión causal** (CDT; Gibbard y Harper, Lewis) | Solo cuenta lo que tu acción *causa*. Lo que ya está fijado (el contenido de la caja) no cambia por lo que elijas | Ajustar la válvula no cambia la materia prima que ya entró al tanque |
| **Contrafáctico** | Una frase del tipo "si yo hiciera A, pasaría C", aunque no hagas A | "Si hubiéramos subido la temperatura, el lote habría salido bien" |
| **Red bayesiana** | Un dibujo con flechas que dice qué variable depende de cuál, más las probabilidades de cada nodo dadas sus "variables padre" | El diagrama de flujo de la planta con la tabla de rendimiento de cada equipo según lo que le entra |
| **Probabilidad condicional** P(A \| B) | Probabilidad de A sabiendo que ocurrió B. Solo tiene sentido si P(B) > 0 | El porcentaje de lotes fuera de especificación *entre los que usaron la materia prima del proveedor X* |
| **Independencia** | P(A \| B) = P(A): saber B no cambia la probabilidad de A | La humedad del ambiente no cambia el pH del producto |
| **Estrategia mixta** | Elegir al azar con ciertas probabilidades (por ejemplo, 70 % una caja, 30 % dos). Una **pura** es elegir una opción con probabilidad 1 | Mezclar dos recetas en proporción, frente a usar solo una |
| **Teoría de la decisión funcional** (FDT; Yudkowsky y Soares) | Elige como si eligieras el resultado de *la función de decisión* que tú y el predictor comparten, no solo tu acto | Diseñar el procedimiento estándar sabiendo que el auditor lo va a simular antes |

---

## 1. Disección

### 1.1 La pregunta

**[PUBLICADO]** Nozick (1969, pp. 114–115) plantea así el problema:
- Hay dos cajas. La primera tiene $1.000 a la vista. La segunda tiene $1 millón o nada.
- Un ser que predice tus elecciones con enorme acierto puso el millón **solo si predijo que tomarías únicamente la segunda caja**. Si predijo que tomarías las dos, la dejó vacía.
- Tú eliges después de la predicción, y no la conoces.
- **¿Tomas una caja o las dos?**

Nozick lo presenta como un choque entre dos principios de elección (p. 118):
- **Principio de utilidad esperada:** entre las acciones disponibles, hacer la de máxima utilidad esperada.
- **Principio de dominancia:** si, respecto de una partición de los estados del mundo, A domina débilmente a B, hacer A.

Con un predictor muy acertado, la utilidad esperada condicional favorece una caja y la dominancia favorece dos.

**[PUBLICADO]** Nozick mismo concluye (p. 135): *"I believe that one should take what is in both boxes"* (dos cajas), y admite que sus razones no convencerán a los de una caja.

### 1.2 Las posiciones

| Posición | Qué recomienda | Por qué | Precio que paga |
|---|---|---|---|
| **Evidencialista** (Jeffrey; Ahmed 2014) | Una caja | Elegir una caja es fuerte evidencia de que el millón está | Viola la dominancia; "elegir por la noticia" en casos como el de la lesión que fuma (*smoking lesion*) |
| **Causalista** (Gibbard y Harper 1978; Lewis 1981) | Dos cajas | Tu elección no causa lo que ya está en la caja | Los de dos cajas terminan, en promedio, más pobres ("si eres tan listo, ¿por qué no eres rico?") |
| **"Está mal planteado"** (Wolpert y Benford 2013; Li y Zenker 2021) | Depende de qué red bayesiana se fije | El enunciado mezcla dos estructuras de probabilidad incompatibles | Hay que aceptar que el problema, tal como se cuenta, no tiene respuesta única |
| **Funcional** (Yudkowsky y Soares 2017) | Una caja en el caso estándar | Eliges la salida de la función que el predictor también calcula | Reescribe qué se entiende por "acto" y por "contrafáctico" |

### 1.3 Por qué sigue abierto **[PUBLICADO]**

- **Encuesta PhilPapers 2020** (Bourget y Chalmers 2023, *Philosophers' Imprint*, DOI [10.3998/phimp.2109](https://doi.org/10.3998/phimp.2109); resultados en <https://survey2020.philpeople.org/survey/results/4886>, leídos hoy):
  - **todos los encuestados** (N = 1.071): 31,19 % una caja, 39,03 % dos cajas, 22,41 % agnóstico o indeciso, 3,08 % "la pregunta es demasiado confusa", 2,80 % "no hay un hecho al respecto";
  - **teóricos de la decisión** (área de especialidad): 10 de 48 aceptan una caja (≈ 21 %).
  - **Corrección al prompt:** el 31 % frente a 39 % corresponde a "todos los encuestados", no al "grupo objetivo". El "73 % dos cajas entre teóricos de la decisión" **no aparece en la página de resultados**; queda [NO VERIFICADO] hasta ver la tabla del grupo objetivo o el artículo.
- **La estructura del desacuerdo:** los dos bandos no discrepan en un dato, sino en *qué depende de qué*. Ese es justo el tipo de discusión que un asistente de pruebas puede ordenar: fijar premisas, ver qué se sigue y qué choca.

### 1.4 Tipo de salida probable en cada nivel [HIPÓTESIS]

| Nivel | Pregunta | Salida probable |
|---|---|---|
| Filosófico de fondo | ¿Una caja o dos? | **(c)**: elección entre principios igual de coherentes (EDT frente a CDT). La versión "está mal planteado" ya la publicaron Wolpert y Benford |
| Técnico | ¿Es correcta la prueba de imposibilidad de Wolpert y Benford? ¿Es necesaria y correcta la "corrección" de Li y Zenker? | **(a)**: se puede decidir por máquina |
| Mapa de principios | ¿Qué conjunto de principios es inconsistente y cuál abandona cada teoría? | (c) en el fondo, pero con un mapa verificado que no existe |
| Empírico | ¿Existen predictores tan buenos? (Neal 2026 lo discute con casos concretos) | (b), fuera de nuestro alcance |

---

## 2. Revisión de literatura (fuentes abiertas y leídas)

### 2.1 Las dos pruebas en disputa (leídas completas)

**Wolpert y Benford**, "The lesson of Newcomb's paradox", *Synthese* 190(9):1637–1646 (en línea desde 2011), DOI [10.1007/s11229-011-9899-3](https://doi.org/10.1007/s11229-011-9899-3).
- **Versión leída:** arXiv [0904.2540v3](https://arxiv.org/abs/0904.2540) (30-sep-2010, 22 páginas), cuyo archivo fuente se llama `newcomb.arxiv.for.synthese.tex`. Contiene la frase que Li y Zenker citan como "Wolpert and Benford 2013, p. 1642". **[SUPUESTO]** Es la versión enviada a *Synthese*; la versión publicada es de pago y **no la pude leer** (OpenAlex: acceso cerrado). La versión corta arXiv 1003.1343 (26-feb-2010) también se leyó.
- **Qué dicen** (citas del preprint v3; pp. del preprint):
  1. §2, pp. 4–5: la razón del "Temeroso" (una caja) usa P(y,g) = P(g|y)P(y), con P(g|y) fijado por el predictor; la del "Realista" (dos cajas) usa P(y,g) = P(y|g)P(g) = P(y)P(g). Escriben la utilidad esperada como **suma sobre las cuatro combinaciones de pago × P(y,g)**, y maximizan sobre P(y).
  2. §4.3, pp. 14–15: tres maneras de combinar los dos juegos; todas son "sobre-jugadas" (no existe una distribución conjunta que cumpla las estrategias de ambos) o se reducen al juego del Realista.
  3. **Apéndice, p. 20 (el núcleo formal):** si el predictor acierta con probabilidad α ∈ (1/2, 1] (para cada y con P(y) ≠ 0) **y** P(y|g) no depende de g (para cada g con P(g) ≠ 0), entonces P(y) es una de las dos deltas: "siempre dos cajas" o "siempre una caja". Prueba por la tabla 2×2 y la ecuación (4).
  4. §4.4, p. 16: la exactitud del predictor "es una pista falsa": la imposibilidad aparece para casi cualquier α.

**Li y Zenker**, "Newcomb's problem isn't a choice dilemma", *Synthese* 199:5125–5143 (2021), DOI [10.1007/s11229-020-03018-y](https://doi.org/10.1007/s11229-020-03018-y), acceso abierto; PDF leído completo (19 pp.).
- **Corrección al prompt:** son **dos** autores, Zhanglyu Li y Frank Zenker, no "Li y otros".
- **Qué dicen:**
  1. Resumen, p. 5125: "we supply additional details and offer a crucial correction to their formal proof".
  2. **La "corrección" está en la nota 6, p. 5136.** Critica que la "fórmula (1)" de Wolpert y Benford para la utilidad esperada solo da "la suma de los valores de eu de las acciones" y no el eu de cada acción. Lo ilustra con el ejemplo de desarme nuclear de Jeffrey: −10 + (−30) = −40.
  3. §4.2–4.3, pp. 5136–5138: rehacen las dos redes y calculan el eu de cada estructura.
  4. **§5, pp. 5139–5140, su prueba:** de P(C)P(F|C) = P(F)P(C|F) deducen "P(F|C) = P(F) si y solo si P(C|F) = P(C)" (4). El de dos cajas supone P(C|F) = P(C) (5); el de una caja supone "el pronóstico es muy acertado", que escriben P(F|C) ≠ P(F) (6). Por *modus tollens*, (5) y (6) se contradicen.

### 2.2 Lo que encontré al leerlas [HIPÓTESIS, NO VERIFICADO]

Ninguna de estas observaciones está verificada por máquina. Son el material del pre-registro (§6).

- **H-1. La "corrección" de la nota 6 parece descansar en una mala lectura.**
  - La expresión de Wolpert y Benford (preprint p. 4) pondera cada pago por la probabilidad **conjunta** P(y,g) = P(g|y)P(y). Es la utilidad esperada de la estrategia mixta P(y), es decir P(AB)·eu(AB) + P(B)·eu(B).
  - No es la suma sin pesos eu(AB) + eu(B) que Li y Zenker calculan en el ejemplo de Jeffrey.
  - **Además**, la propia ecuación (4) de Li y Zenker (p. 5137), eu(A1) = 1.000.000·P(B2), usa esa misma ponderación por la probabilidad de elegir. Si esto se confirma, la crítica de la nota 6 contradice su propio cálculo.
  - **Salvedad:** la "fórmula (1)" que citan es de la versión publicada, que no leí; en el preprint la ecuación (1) es la factorización de la red. **Hay que ver el texto publicado** antes de afirmar nada.
- **H-2. La prueba de §5 de Li y Zenker tiene un hueco en las estrategias puras.**
  - Si eliges "una caja" con probabilidad 1 y el predictor es perfecto, entonces P(F|C) = P(F) = 1 para la única C posible.
  - En ese caso la premisa (6), "acertado ⇒ P(F|C) ≠ P(F)", es **falsa**, y la contradicción desaparece.
  - Ese es justamente el caso que los dos bandos recomiendan, y el que el apéndice de Wolpert y Benford **sí** trata: deja las deltas como únicas soluciones compatibles.
  - Si se confirma, la prueba de Li y Zenker es **más débil** que la que dicen corregir y necesita una premisa no declarada: 0 < P(C) < 1.
- **H-3. Errata en Li y Zenker.**
  - En §2, pp. 5127 y 5130, la utilidad esperada (MEU-P) recomienda una caja y la dominancia (ADS-P) dos.
  - En §4.2, p. 5136, escriben que para una caja "Nozick takes ADS-P to dictate this choice"; en §4.3, p. 5138, que los de dos cajas "base the decision on MEU-P".
  - En §5, p. 5140, vuelven a la asignación de §2.
  - Es una observación de lectura, no lógica; se reporta tal cual.
- **H-4. El lema de Wolpert y Benford es correcto tal como está.** Con las dos celdas positivas, la independencia exige α² = (1 − α)², es decir α = 1/2, que está excluido.

### 2.3 Los clásicos

| Fuente | DOI / enlace | Estado | Lo que se usará |
|---|---|---|---|
| Nozick 1969, en *Essays in Honor of Carl G. Hempel*, pp. 114–146 | [10.1007/978-94-017-1466-2_7](https://doi.org/10.1007/978-94-017-1466-2_7) | **Leído completo** (copia en <https://pdf.stafforini.com/nozick-1969-newcomb-problem-two.pdf>) | Definición de los dos principios (p. 118); su conclusión de dos cajas (p. 135) |
| Gibbard y Harper 1978, "Counterfactuals and two kinds of expected utility", en *Foundations and Applications of Decision Theory*, pp. 125–162 | [10.1007/978-94-015-1121-6_5](https://doi.org/10.1007/978-94-015-1121-6_5) | **[NO LEÍDO COMPLETO]**: el preprint de 1976 (Northwestern, documento 194) dio error 500 | Utilidad U (contrafáctica) frente a V (evidencial); el "lema de colapso" que analiza Fusco (2023, <https://platform.openjournals.nl/PAC/article/download/22153/23803/54523>) |
| Lewis 1981, "Causal decision theory", *Australasian J. Philos.* 59(1):5–30 | [10.1080/00048408112340011](https://doi.org/10.1080/00048408112340011) | **[NO LEÍDO COMPLETO]** (de pago) | "Hipótesis de dependencia" K: "a maximally specific proposition about how the things [the agent] cares about do and do not depend causally on [their] present actions" (p. 11, citado por Williamson, <https://philpapers.org/archive/WILLCD-8.pdf>) |
| Ahmed 2014, *Evidence, Decision and Causality* (Cambridge UP) | [10.1017/CBO9781139107990](https://doi.org/10.1017/CBO9781139107990) | **[NO LEÍDO COMPLETO]** (de pago). Según OpenAlex, **cita a Wolpert y Benford** | La mejor defensa evidencialista (para la fase del abogado del diablo) y lo que dice de Wolpert y Benford |
| Yudkowsky y Soares 2017, "Functional Decision Theory" | [arXiv 1710.05060](https://arxiv.org/abs/1710.05060) | Existencia comprobada | Posición funcional |
| Everitt, Leike y Hutter 2015, "Sequential extensions of causal and evidential decision theory" | [arXiv 1506.07359](https://arxiv.org/abs/1506.07359) | Existencia comprobada | Marco formal en papel |
| Neal 2026, "When to take one box, when to take two" | [arXiv 2608.28825](https://arxiv.org/abs/2608.28825) | Resumen leído | Versión concreta, sin predictores fantásticos; defiende CDT |
| Easwaran, Levinstein y Shear 2025, "Tickles, iteration, and habits", *Theory and Decision* | [10.1007/s11238-025-10080-w](https://doi.org/10.1007/s11238-025-10080-w) | Resumen leído | Único trabajo que cita a Li y Zenker (OpenAlex); su tema es otro (iteración, FDT). **No discute la prueba** |

### 2.4 Formalizaciones verificadas por máquina (búsqueda del 14-dic-2026)

- **AFP de Isabelle:** la búsqueda "newcomb" no da entradas. **[PUBLICADO]**
- **Búsqueda de repositorios en GitHub:** "newcomb" con Lean, Lean4, Isabelle, Coq o Agda: **0 resultados**.
- **Búsqueda de código en GitHub** (más fina): **sí aparecieron dos rastros**, lo que **corrige lo que decía el prompt**.
  - **`irreducible-mystery/julia3claude`**, archivo `paradoxes/lean/Paradoxes/DecisionGames.lean`, sección 7: dos teoremas en Lean probados con `decide`:
    - en cada estado de la caja, dos cajas da exactamente $1.000 más (dominancia);
    - con un predictor de 99 %, la utilidad esperada de una caja (×100) es 99.000.000 frente a 1.100.000.

    Es aritmética de pagos que hace explícito el choque. **No formaliza redes bayesianas, ni independencia, ni la disputa Wolpert–Benford–Li–Zenker.**
  - **`Horsocrates/theory-of-systems-coq`**, archivo `ParadoxDissolution.v`: clasifica a Newcomb como "Hidden Contradiction / HiddenDeterminism" en una taxonomía de 46 paradojas. **Es una etiqueta, sin prueba.**
  - Los otros resultados con "Newcomb" son de física: la condición de estabilidad de Newcomb en plasmas, por Simon Newcomb.
- **Conclusión:** existe una verificación trivial de la aritmética de pagos. **No existe**, hasta donde encontramos, ninguna formalización verificada de:
  - la prueba de Wolpert y Benford;
  - la de Li y Zenker;
  - un mapa de principios de la decisión en Newcomb.

---

## 3. Recomendación: qué formalizar primero

**Primero: arbitrar por máquina la disputa Wolpert y Benford (2013) frente a Li y Zenker (2021).**

| Criterio | Arbitrar la disputa | Mapa de principios | Formalizar EDT/CDT completas |
|---|---|---|---|
| Aporte nuevo | **Alto y concreto**: nadie ha comprobado ninguna de las dos pruebas, y ya hay tres observaciones (H-1 a H-3) que la máquina puede confirmar o tumbar | Medio-alto: existe en prosa (Ahmed, Lewis), no verificado | Bajo frente al costo: son teorías grandes con contrafácticos |
| Tamaño | Pequeño: una tabla 2×2 de probabilidades | Medio | Grande |
| Salida esperada | **(a)** sobre la disputa técnica | (c) | (c) |
| Riesgo de hombre de paja | Bajo: cada paso tiene página | Medio: hay que elegir formulaciones | Alto |

**Por qué primero la disputa:**
1. Se puede decir en una frase: *"comprobamos por máquina la prueba de Wolpert y Benford y la 'corrección' de Li y Zenker; esto compila, esto no, y por esta premisa"*.
2. Es pequeña y cerrada, como la Bella Durmiente: dos variables binarias y una tabla de cuatro probabilidades.
3. Ya tiene hipótesis precisas y falsables (H-1 a H-4).

**Segundo nivel (después):** el mapa verificado de qué principio abandona cada teoría. Los principios son la dominancia, la utilidad esperada condicional, la independencia causal, la exactitud del predictor y las dos "libertades" (fijar P(y) o fijar P(y|g)).

**Lo que NO prometemos:** decir si se debe tomar una caja o dos. Eso es (c).

---

## 4. Hoja de ruta (con tiempos)

Tope de cómputo: **2 máquinas a la vez** para este problema, con workflow propio (`filosofia-newcomb.yml`) que no comparte archivos con el de la Bella Durmiente.

| Fase | Qué se hace | Criterio de "terminado" | Sesión de Claude | GitHub Actions |
|---|---|---|---|---|
| **F0. Herramientas** | Proyecto Lean 4 + Mathlib en `problems/philosophy-newcomb/lean/` (misma versión de Mathlib que la Bella Durmiente). Workflow `filosofia-newcomb.yml` con `max-parallel: 2` y rechazo de `sorry`. Z3 en Python | Un archivo trivial compila en Actions | 1–2 h | ~0,5 máq-h |
| **F1. Textos** | Extraer cada paso formal de ambas pruebas con cita y página: W&B §2, §4.3 y apéndice; L&Z §4.2–4.3 ecs. (2)–(8′), §5 ecs. (1)–(8′) y nota 6. **Conseguir el texto publicado de W&B** para cotejar la "fórmula (1)" | `textos/pasos.md`: paso → texto → página → forma prevista | 2–3 h | 0 |
| **F2. Pre-registro** | Congelar el borrador del §6 con lo que diga el texto publicado | Commit con fecha anterior a F3 | 1 h | 0 |
| **F3. Exploración con Z3** | Codificar las premisas de cada prueba sobre la tabla 2×2 P(y,g), **incluidos los casos borde** (probabilidad 0 o 1). Buscar modelos y contraejemplos | Script, salida y semilla reproducibles | 2–3 h | < 0,5 máq-h |
| **F4. Certificación en Lean 4** | (i) Lema de W&B; (ii) modelo explícito con estrategia pura que cumple las premisas de L&Z menos la contradicción (H-2); (iii) versión de L&Z con la premisa añadida 0 < P(C) < 1; (iv) identidad de la utilidad esperada de la estrategia mixta (H-1); (v) umbral de exactitud a partir del cual la utilidad esperada condicional recomienda una caja. Sin `sorry`, solo axiomas estándar | `lake build` verde en Actions; `#print axioms` | 6–10 h | 2–4 máq-h |
| **F5. Mapa de principios** (segundo nivel) | Principios con cita (Nozick p. 118; Lewis; Gibbard y Harper; W&B; FDT). Z3 enumera subconjuntos inconsistentes mínimos; Lean certifica | Tabla principio → posición que lo abandona, con prueba | 6–10 h | 1–3 máq-h |
| **F6. Abogado del diablo** | La **lectura más caritativa** de Li y Zenker: quizá su "contradicción" se refiere solo a estrategias mixtas, o la fórmula (1) publicada es distinta. La mejor defensa de cada bando (Ahmed para EDT; Lewis o Joyce para CDT). Volver a correr F3–F4 | Cada lectura caritativa formalizada y comparada | 4–6 h | 0,5–1 máq-h |
| **F7. Clasificación** (aparte) | Argumentar (a), (b) o (c) en prosa, separado de lo probado | Documento que distingue "teorema" de "lectura" | 2 h | 0 |
| **F8. Revisión y auditoría** | `REVIEW.md` adversarial; `GUIA-AUDITORIA.md` con sabotajes (borrar una premisa, cambiar una cita); `reproducir.sh` | Todo corre desde cero | 3 h | ~0,5 máq-h |
| **F9. Paper ES/EN** | Para público culto no especialista, con anexo técnico. Autor único: Luis | PDF compilado; auditoría de Gemini Hydrogen; Zenodo lo sube otra sesión | 6–8 h | 0 |
| **Total** | | | **≈ 33–48 h** | **≈ 5–10 máq-h** (nunca más de 2 a la vez) |

**Atajo posible:** si solo se quiere el aporte (a), F0–F4 más F7–F9 suman ≈ 21–30 h.

---

## 5. Recursos y qué necesito de Luis

- **Herramientas:** Lean 4 + Mathlib (como en el CSTR y la Bella Durmiente), Z3 (`pip install z3-solver`), Python. Isabelle no se prevé. Oracle no hace falta.
- **Qué necesito de Luis:**
  1. **Aprobar** el candidato (arbitrar la disputa) y la hoja de ruta.
  2. **El texto publicado de Wolpert y Benford** (*Synthese* 190:1637–1646, 2013). Es de pago. Opciones: la biblioteca de la ESPOL, o escribir a Wolpert (Santa Fe Institute), que suele compartir sus artículos. **Es importante para H-1.**
  3. **Opcional:** el capítulo de Ahmed 2014 que discute a Wolpert y Benford, y Lewis 1981 (biblioteca). No bloquean F0–F4.
  4. Aprobar el pre-registro de F2 antes de formalizar.

---

## 6. Riesgos y plan alternativo

| Riesgo | Señal | Plan |
|---|---|---|
| **Hombre de paja:** formalizar una versión que los autores no dijeron | Un paso sin página | Regla: **ningún paso sin cita y página**. Lectura caritativa en F6 |
| **La versión publicada de W&B difiere del preprint** | La "fórmula (1)" publicada no coincide | Conseguir el texto publicado (§5). Si no se consigue, H-1 se reporta **solo** como "sobre el preprint v3" |
| **Resultado trivial:** "una estrategia pura hace independientes a dos variables" es elemental | El aporte se ve pequeño | El aporte no es el lema, sino **arbitrar una disputa publicada en *Synthese*** con pruebas verificadas. Además, el mapa de principios (F5) da el segundo nivel |
| **Que ya exista la formalización** | Aparece otra en F1 | Hoy solo existe la aritmética trivial de `julia3claude`; se cita y se reenfoca si aparece algo más |
| **Artefacto de codificación**, como Oppenheimer y Zalta en 2011 | Un resultado sorprendente que depende de cómo se escribió | **Riesgo concreto aquí:** en Lean, x/0 = 0. Si P(F\|C) se define como P(F,C)/P(C), con P(C) = 0 el cociente "vale 0" en silencio y puede crear o borrar contradicciones. Las condicionales se escribirán siempre con la hipótesis explícita P(C) > 0, como hacen W&B ("for all y such that P(y) ≠ 0"). Doble codificación Z3 y Lean. Sabotajes en la guía |
| **Confundir lo probado con lo interpretado** | "Demostramos que hay que tomar una caja" | La clasificación (a/b/c) va aparte (F7) |
| **Que H-1 a H-3 resulten falsas** | La máquina confirma a L&Z | Se reporta igual. Sería también un resultado (a): "la corrección de L&Z es correcta y necesaria" |

**Plan alternativo:** si la disputa se resuelve en pocas horas y deja poco que decir, se pasa directo al mapa de principios (F5), que es el segundo aporte.

---

## 7. Borrador de pre-registro (se congela en F2, después de leer el texto publicado de W&B)

**Marco formal previsto:**
- y ∈ {AB, B} (tu elección) y g ∈ {AB, B} (la predicción). Una distribución conjunta P es una tabla de cuatro números racionales no negativos que suman 1.
- Toda probabilidad condicional se escribe con su hipótesis de denominador positivo (riesgo de x/0 = 0 en Lean).
- La exactitud del predictor es α ∈ (1/2, 1].

**Hipótesis [NO VERIFICADO]:**

| # | Hipótesis | Qué la confirmaría |
|---|---|---|
| H-4 | El lema del apéndice de W&B (p. 20 del preprint) es válido: exactitud α ∈ (1/2, 1] en el soporte y P(y\|g) independiente de g en el soporte ⇒ P(y) es una delta | Teorema en Lean sin `sorry` |
| H-2a | Las premisas de §5 de L&Z (ecs. 3–6), leídas para toda la tabla, **son satisfacibles** con una estrategia pura y un predictor perfecto si (6) se escribe como "P(F\|C) = δ" en vez de "P(F\|C) ≠ P(F)" | Un modelo explícito en Z3 y en Lean |
| H-2b | Con la premisa añadida 0 < P(C) < 1, la contradicción de L&Z **sí** se sigue | Teorema en Lean |
| H-1 | La utilidad esperada que escriben W&B (preprint p. 4) es igual a P(AB)·eu(AB) + P(B)·eu(B) con eu condicional, y por tanto **no** es la suma sin pesos que critica la nota 6 de L&Z | Identidad en Lean; cotejo con el texto publicado |
| H-5 | Con el predictor α-exacto, la utilidad esperada condicional recomienda una caja si y solo si α > 0,5005 (con los pagos de Nozick) | Teorema en Lean |

**Qué contará como cada salida** (la clasificación se argumentará aparte):
- **(a) Resuelto, sobre la disputa:** que se confirmen o se refuten H-2 y H-1 con prueba verificada y cita de página.
- **(b) Queda un hecho:** que la decisión dependa del texto publicado que no se consiga. Se reporta como pendiente.
- **(c) Elección:** el fondo (una caja o dos) depende de qué red bayesiana se fije. Ya lo dicen W&B y L&Z; nosotros solo lo certificamos.

**Qué detendría el trabajo:** si Z3 y Lean no coinciden en algún caso, me detengo a buscar el error de codificación. **Todos los resultados se reportan**, confirmen o no las hipótesis.

---

## 8. Estado al cierre de la sesión 1

- **Hecho:**
  - vocabulario;
  - disección;
  - lectura completa de W&B (preprints v3 y corto), de L&Z (PDF publicado) y de Nozick 1969;
  - verificación de los demás DOI en Crossref;
  - encuesta PhilPapers comprobada en su fuente;
  - búsqueda de formalizaciones (AFP, repositorios y código de GitHub);
  - recomendación, hoja de ruta, riesgos y borrador de pre-registro.
- **Correcciones a lo que traía el prompt:**
  1. "Li y otros" son dos autores: Li y Zenker.
  2. El 31 % frente a 39 % es de "todos los encuestados", no del grupo objetivo; el 73 % entre teóricos de la decisión no está confirmado.
  3. Sí existe en Lean una verificación trivial de la aritmética de pagos (`julia3claude`), aunque no de la disputa.
  4. La "corrección crucial" de L&Z está en una nota al pie y trata de la fórmula de la utilidad esperada, no del lema de imposibilidad.
- **Sin formalizar nada.** Sin uso de Actions ni de Oracle.
- **Siguiente paso:** Luis aprueba → F0 a F2 (y consigue, si puede, el texto publicado de W&B).

---

# Sesión 2 — 14-dic-2026, 16:13 a 20:13 (hora de Ecuador, UTC−5)

**Objetivo de la sesión:** F0 (herramientas), F1 (pasos con su página) y F2 (pre-registro congelado). Me detengo **antes** de formalizar para que Luis apruebe el pre-registro, igual que en la Bella Durmiente.

## 9. El texto publicado de Wolpert y Benford: no se compra

Luis (16:13): "no tenemos dinero para pedir ese paper, es necesario?". **Respuesta: no es imprescindible.**
- Trabajamos con el preprint arXiv 0904.2540v3, que es el texto preparado para Synthese (archivo fuente "newcomb.arxiv.for.synthese.tex").
- Busqué una copia gratuita de la versión publicada:
  - existe el *working paper* del Santa Fe Institute 11-08-032 (agosto de 2011), cuyo resumen coincide con el publicado;
  - su página no enlaza el PDF, y la ruta directa devuelve una página HTML, no el archivo.
  No se consiguió.
- **Consecuencia:** solo H-1 depende del texto publicado. En el preprint v3, la fórmula de utilidad esperada de la §2 **no lleva número**; la "(1)" del preprint es otra ecuación (p. 9). Por eso H-1 se enunciará "según el preprint v3", con el supuesto [SUPUESTO] de que la fórmula no cambió de contenido.
- **Ruta gratuita si algún día hace falta:** pedírsela por correo a David Wolpert (Santa Fe Institute).

## 10. F0 — Herramientas (hecho)

- **Proyecto Lean** propio en `problems/philosophy-newcomb/lean/`:
  - misma versión de Lean (v4.33.1) y de Mathlib que la Bella Durmiente, con archivos copiados, no compartidos;
  - contiene solo una comprobación trivial (`Newcomb.prueba_entorno`: con α = 3/4, la UE condicional de una caja supera a la de dos).
- **Z3:** `z3/f0_prueba_entorno.py` comprueba que, con α = 3/4 y elección no degenerada, la independencia es imposible (`unsat`). Corrió bien aquí y en Actions.
- **Workflow propio** `.github/workflows/filosofia-newcomb.yml`:
  - 2 trabajos (Lean y Z3) con `max-parallel: 2`;
  - concurrencia propia;
  - rechaza `sorry`;
  - no comparte archivos con `filosofia-sb.yml`.
- **Corrida 49394784424** (commit ba3afe75): ver el resultado en la §13.

**Analogía:** es la prueba en vacío de la línea. Se enciende y se ve que las bandas giran, sin meter producto todavía.

## 11. F1 — Pasos con cita y página (hecho)

`problems/philosophy-newcomb/textos/pasos.md` lista 32 pasos (N-1…N-5, WB-1…WB-A3, LZ-0…LZ-C). Cada paso tiene su cita corta, autor y página, el tipo de paso y la forma prevista en el demostrador. Hallazgos al hacerlo:

1. **Nozick escribe "$M", no 1 000 000** (pp. 114–115). La tabla numérica es la de WB (Tabla 1, p. 19). No cambia nada, pero queda citada correctamente.
2. **La "(1)" que critica la nota 6 de LZ no está numerada en el preprint v3** (ver §9).
3. **LZ-0 (p. 5135) define la UE con la conjunta P(C, F), igual que WB-2.** Es decir: LZ usan la misma ponderación que critican. Sigue siendo H-1 [NO VERIFICADO].
4. **Se confirma la errata H-3:** LZ asignan ADS-P y MEU-P a bandos distintos en §2/§3.2.1 (pp. 5127, 5130), en §4.2/§4.3 (pp. 5136, 5138) y en §5 (p. 5140).
5. **Se formalizarán 28 pasos.** Otros 4 (N-4, N-5, WB-6, LZ-C) son tesis interpretativas y solo se citan. Se argumentarán aparte, en la clasificación.

## 12. F2 — PRE-REGISTRO CONGELADO (14-dic-2026, antes de cualquier formalización de fondo)

Este bloque **no se edita después**. Cualquier cambio irá en una sección nueva con fecha y motivo.

**Marco formal:**
- y, g ∈ {AB, B}. La conjunta P es una tabla de 4 racionales ≥ 0 que suman 1.
- Toda probabilidad condicional se escribe en producto cruzado o con su denominador > 0 como hipótesis explícita.
- La exactitud del predictor es α ∈ (1/2, 1]: P(g | y) = α si g = y, y 1 − α si no, para todo y con P(y) > 0.
- Herramientas: Z3 para explorar y buscar contraejemplos; Lean 4 + Mathlib para certificar. Un resultado cuenta como verificado solo si Lean compila sin `sorry` en Actions **y** Z3 está de acuerdo.

**Lo que espero encontrar [NO VERIFICADO]:**

| # | Hipótesis (lo que espero) | Confirmación | Refutación |
|---|---|---|---|
| H-4 | **Lema de WB** (apéndice, p. 20): con α ∈ (1/2, 1] y P(y\|g) independiente de g en el soporte, P(y) es una delta. Espero que **sea válido**. | Teorema en Lean sin `sorry` | Contraejemplo en Z3 con α > 1/2 |
| H-6 | **Escenarios [1] y [2] de WB** (§4.3, p. 14): con P(g\|y) = δ en el soporte, h fija P(g); y la intersección del escenario [2] es la distribución producto. Espero que **ambos sean válidos**. | Teoremas en Lean | Contraejemplo en Z3 |
| H-2a | **Hueco en la prueba de LZ** (§5, pp. 5139–5140): si la elección es pura (P(C) = δ<sub>B</sub>) y el predictor es perfecto, la premisa (5) es verdadera y la (6), "P(F\|C) ≠ P(F)", es **falsa**. Por tanto, la prueba de LZ no cubre las estrategias puras, que son justo las óptimas en ambos bandos. Espero que **esto se confirme**. | Modelo explícito (Z3 y Lean) donde (5) vale y (6) falla con predictor perfecto | Que (6) resulte verdadera en ese caso, o que haya una lectura textual de LZ que excluya ese caso |
| H-2b | **La prueba de LZ es válida con una premisa añadida:** con 0 < P(C) < 1 y exactitud α > 1/2, (5) y la exactitud se contradicen. Espero que **sea válida**. | Teorema en Lean | Contraejemplo en Z3 |
| H-1 | **La crítica de la nota 6 de LZ** (p. 5136): la UE de WB (preprint v3, §2, p. 4) es igual a P(AB)·eu(AB) + P(B)·eu(B), con eu condicional. Es la UE de una estrategia mixta, no la "suma sin pesos" del ejemplo −40. Espero que **la crítica no se sostenga**, según el preprint v3. | Identidad en Lean, más la prueba de que el −40 no es la UE de ninguna P(y) válida | Que la identidad falle |
| H-5 | **Umbral:** con los pagos de WB (Tabla 1, p. 19), la UE condicional recomienda una caja si y solo si α > 0,5005; con α = 0,5005 hay empate. | Teorema en Lean | Otro umbral |
| H-3 | **Errata de LZ:** la asignación ADS-P/MEU-P cambia entre secciones. | Cotejo textual (ya hecho en §11, punto 4); no requiere demostrador | — |

**Qué contará como cada salida** (la clasificación se argumenta aparte, en F7):
- **(a) Resuelto, en el nivel de la disputa WB contra LZ:**
  - si H-4, H-6, H-2a y H-2b se confirman, la conclusión sería que WB y LZ prueban **lo mismo** con dos coberturas distintas. WB cubre las estrategias puras y LZ solo las mixtas, con una premisa oculta;
  - y que la "corrección crucial" de LZ (H-1) es un malentendido, según el preprint v3.
  - Si alguna se refuta, se reporta tal cual, y la disputa queda resuelta en el otro sentido para ese punto.
- **(b) Queda un hecho:** si H-1 resulta depender de diferencias entre el preprint y la versión publicada, ese punto queda "pendiente del texto publicado".
- **(c) Elección entre axiomas igual de coherentes:** el fondo, una caja o dos. Espero que la formalización **certifique** que, una vez fijada la red bayesiana, la respuesta es única en cada red (WB-3 y WB-5), y que la elección de red no la decide la lógica. Eso sería una salida (c) para el problema de fondo. **No** espero resolver si se debe tomar una caja o dos.

**Qué detendría el trabajo:** un desacuerdo entre Z3 y Lean. Me detengo a buscar el error de codificación antes de seguir. **Todo resultado se reporta**, confirme o refute.

**Cómputo previsto para F3 y F4:** menos de 5 horas-máquina, con máximo 2 máquinas a la vez, solo en este workflow.

## 13. Estado al cierre del bloque F0–F2 (16:20 hora de Ecuador)

- **Corrida 49394784424 de Actions:** ✅ Lean compiló en 2 min 38 s, con `prueba_entorno` sin `sorryAx`. ✅ Z3 terminó en 13 s y dio `unsat`, como se esperaba. Uso: 2 máquinas a la vez, unos 3 minutos-máquina. Oracle no se usó.
- **Hecho:** F0, F1 y F2. El pre-registro (§12) quedó congelado en este commit, **antes** de cualquier formalización de fondo.
- **Pendiente de Luis:** aprobar el pre-registro (§12). Después: F3 (Z3) y F4 (Lean).

---

# Sesión 2, parte B — F3 y F4 (Luis aprobó el pre-registro a las 16:23)

Luis (16:23): "Si dale, hazlo y si no te convence haz uno tú, crea tú la fórmula". Por eso, además de verificar las pruebas de los autores, armé una formulación propia: la **fórmula D**.

## 14. La fórmula D (formulación propia)

En una tabla 2×2 de probabilidades conjuntas usamos estos nombres:
- a = P(AB, ab), b = P(AB, b), c = P(B, ab), d = P(B, b);
- **D = a·d − b·c**, el "determinante" de la tabla.

Así se lee D:
- **Cada celda se aparta de "elección y predicción independientes" exactamente en +D o −D.** No hay otro modo de que la predicción dependa de la elección: toda la dependencia cabe en un solo número.
- Con un predictor de exactitud α y tu elección (z_AB, z_B), **D = (2α − 1)·z_AB·z_B**.
- D vale cero en tres casos, y solo en ellos:
  - el predictor adivina al azar (α = 1/2);
  - tú eliges con certeza solo AB (z_B = 0);
  - tú eliges con certeza solo B (z_AB = 0).

**Analogía de planta.** D es como la correlación entre dos sensores de una línea. Si D = 0, un sensor no dice nada del otro. El predictor "lee" tu elección solo si D ≠ 0. Pero si tu elección es fija, no hay variación que leer, aunque el sensor sea perfecto. Es como un sensor perfecto midiendo una variable que nunca cambia: su correlación con ella sale cero, y no por culpa del sensor.

Con esta fórmula, el lema de Wolpert y Benford y la prueba de Li y Zenker se vuelven **la misma cuenta**:
- independencia ⇔ D = 0 ⇔ (α = 1/2 o elección pura).

## 15. Resultados de F3 (Z3)

18 comprobaciones en `z3/f3_*.py`, todas con el resultado esperado. Corrieron aquí y en Actions.

| Script | Qué comprueba | Resultado |
|---|---|---|
| `f3_formula_D.py` | celdas = producto ± D; D = (2α−1)·z_AB·z_B | ✅ unsat (sin contraejemplo) |
| `f3_h4_lema_wb.py` | H-4 con α simbólico; controles con elección pura y con α = 1/2 | ✅ unsat; ✅ sat, sat (los controles encuentran modelo, como debe ser) |
| `f3_h2_lz.py` | H-2a (con elección pura, (5) es verdadera y (6) falsa, para todo α); H-2b; validez de LZ con marginales positivas | ✅ |
| `f3_h1_h5_h6.py` | H-1 (identidad y el −40), H-5 (umbral y empate), WB-3, WB-5, H-6 [1] y [2] | ✅ |

## 16. Resultados de F4 (Lean 4 + Mathlib) — VERIFICADO POR MÁQUINA

Archivo `lean/Newcomb/Tabla.lean`, con 18 teoremas (lista en `lean/teoremas.txt`).
- **Corrida 49397660113** (16:30–16:32): ✅ compila sin `sorry`. Todos los teoremas dependen solo de los tres axiomas estándar de Lean y Mathlib (`propext`, `Classical.choice`, `Quot.sound`).
- La corrida anterior (49397110507) falló por dos tácticas mal escritas, no por un error lógico. Se corrigió y se reporta igual.

| Hipótesis | Teorema Lean | Veredicto |
|---|---|---|
| H-4 (lema WB, p. 20) | `lema_WB` (+ `control_pura`, `control_azar`) | ✅ **Confirmada.** Además, basta la independencia de **una** sola fila, P(AB\|ab) = P(AB\|b): el lema es algo más fuerte de lo que WB enuncian. |
| H-6 (escenarios [1] y [2], p. 14) | `H6_escenario1`, `H6_escenario2` | ✅ Confirmada |
| H-2a (hueco de LZ) | `H2a` | ✅ **Confirmada.** Con elección pura y predictor perfecto, el predictor acierta siempre (P(g\|B) = δ), la premisa (5) es verdadera y la (6) es **falsa**. |
| H-2b (LZ válida en el caso mixto) | `H2b`, `LZ_valida` | ✅ **Confirmada.** Con todas las P(F) > 0, (5) y (6) son contradictorias; con elección mixta y α > 1/2, (5) es falsa. |
| H-1 (nota 6 de LZ) | `H1_identidad`, `H1_jeffrey` | ✅ **Confirmada, según el preprint v3.** La UE de WB es la UE de la estrategia mixta, y el −40 no es la UE de ninguna estrategia. |
| H-5 (umbral 0,5005) | `H5_umbral`, `H5_empate`, `WB3_temeroso` | ✅ Confirmada |
| (WB-5) | `WB5_realista` | ✅ En la red del Realista, AB gana por 1000·(1 − h), sea cual sea P(g). |

**Lo probado, en palabras sencillas** (la interpretación va aparte, en §18):
1. El lema de Wolpert y Benford es correcto.
2. La prueba de Li y Zenker es correcta **solo** cuando tu elección es mixta (no del todo decidida). Cuando ya estás decidido, que es justo la estrategia óptima de los dos bandos, su premisa (6), "el pronóstico es muy exacto", resulta falsa **aunque el predictor sea perfecto**. Por eso su prueba no cubre ese caso.
3. El lema de Wolpert y Benford sí cubre ese caso: es justo su conclusión.
4. La "corrección crucial" que Li y Zenker hacen a la fórmula de Wolpert y Benford no se sostiene, al menos sobre el preprint v3. Su propia ecuación (p. 5135) usa la misma ponderación que critican.

## 17. Lectura alternativa revisada (abogado del diablo, versión corta)

- **¿Y si la (6) de LZ se lee "para todo C y F" en vez de "existe"?** Con elección pura, la (6) universal también es falsa, porque es todavía más exigente que la existencial. H-2a se mantiene. [Razonamiento; la versión universal implica la existencial.]
- **¿Y si LZ entienden "muy exacto" como P(F\|C) = δ y no como P(F\|C) ≠ P(F)?** Entonces su premisa ya no sería la (6), y su paso (7)–(8) (modus tollens) no se aplica. Es justo la corrección que propone H-2a: la exactitud debe escribirse como δ, y con δ más una elección pura **no hay contradicción** (teorema `H2a`, primera parte).

## 18. ADENDA AL PRE-REGISTRO para F5 (16:40, antes de formalizar F5)

Estas hipótesis **no** estaban en el pre-registro de §12. Las agrego aquí, con hora y antes de probarlas. Así se distingue lo previsto de lo exploratorio.

**Marco:** una teoría de la decisión aplica el principio de utilidad esperada de Nozick (N-1, p. 118) con unos **pesos** w(g | y), es decir, cuánto cree que el predictor predijo g si ella elige y.
- **EDT** (decisión evidencial) usa como pesos la probabilidad condicional P(g | y).
- **CDT** (decisión causal) usa pesos que no dependen del acto: w(g | y) = P(g).
- **Δ** = w(b | B) − w(b | AB): cuánto sube, según esos pesos, la probabilidad de que la caja opaca esté llena si eliges solo B.

| # | Hipótesis [NO VERIFICADO] | Confirmación | Refutación |
|---|---|---|---|
| H-7 | **Teorema del conflicto:** para cualesquiera pesos (filas que suman 1), la utilidad esperada prefiere B sobre AB si y solo si Δ > 1/1000, y empata si Δ = 1/1000. La dominancia (N-2) prefiere siempre AB. **El conflicto de Nozick existe si y solo si Δ > 0,001.** | Teorema en Lean | Contraejemplo en Z3 |
| H-7b | CDT (Δ = 0) nunca entra en conflicto con la dominancia. EDT con la tabla α tiene Δ = 2α − 1, así que entra en conflicto si y solo si α > 0,5005, lo que coincide con H-5. | Teoremas en Lean | — |
| H-8 | **Puente con la fórmula D:** en una tabla conjunta con P(AB) > 0 y P(B) > 0, el Δ de EDT vale exactamente D / (P(AB)·P(B)). Por tanto, EDT y la dominancia chocan si y solo si D > P(AB)·P(B)/1000. | Teorema en Lean | Contraejemplo |

**Qué contaría como salida:** si se confirman, todo el desacuerdo entre una caja y dos queda reducido a un solo número: la dependencia Δ que la teoría le **permite** a la predicción respecto del acto. Que se deba permitir esa dependencia es la elección de axiomas, la salida (c). La lógica sola no la decide.

## 19. Resultados de F5 — teorema del conflicto (VERIFICADO POR MÁQUINA)

**Corrida 49398503945:** ✅ los 25 teoremas compilan sin `sorry` y solo usan los 3 axiomas estándar. Los 7 nuevos están en `lean/Newcomb/Conflicto.lean`. Z3 coincide (`z3/f5_conflicto.py`, 5 comprobaciones ✅).

| Hipótesis | Teorema Lean | Veredicto |
|---|---|---|
| Dominancia (N-2) | `dominancia_AB` | ✅ AB domina estrictamente a B en cada predicción |
| H-7 | `UE_diferencia`, `conflicto` | ✅ **Confirmada:** **UE(B) − UE(AB) = 1 000 000·Δ − 1000**. La utilidad esperada prefiere B si y solo si Δ > 1/1000. Detalle: basta que la fila AB de los pesos sume 1; la fila B no hace falta, porque el pago de B con predicción AB es 0. |
| H-7b | `CDT_sin_conflicto`, `Delta_alfa` | ✅ Confirmada: con pesos causales (Δ = 0) gana AB. Con EDT y la tabla α, Δ = 2α − 1, que da el umbral 0,5005 de H-5. |
| H-8 | `Delta_EDT`, `EDT_conflicto_iff_D` | ✅ **Confirmada:** Δ_EDT·P(AB)·P(B) = D. EDT choca con la dominancia si y solo si D > P(AB)·P(B)/1000. |

**La cadena completa, en una línea:**
- la dependencia en la tabla es D;
- D se convierte en el Δ de la teoría;
- Δ se compara con 1/1000;
- de ahí sale una caja o dos.

**Analogía de planta.** Es una válvula con un punto de disparo. Δ es la señal: cuánto cree la teoría que tu acto mueve el contenido de la caja. 1/1000 es el punto de disparo, la razón entre los $1000 seguros y el $1 000 000 en juego. Si la señal pasa el punto de disparo, la válvula se abre y gana una caja; si no, ganan dos. La lógica fija el punto de disparo. **Qué señal se le permite medir a la teoría no lo fija la lógica:** eso es la elección de axiomas.

## 20. F7 — Clasificación [INTERPRETACIÓN; se argumenta aparte de lo probado]

**Nivel 1, la disputa Wolpert y Benford contra Li y Zenker: salida (a), RESUELTA.** Sobre el preprint v3 de WB y el texto publicado de LZ:
1. El lema de WB es correcto (`lema_WB`).
2. La prueba de LZ es correcta, pero solo cubre elecciones mixtas (`LZ_valida`, `H2b`). Con elecciones puras, que son el óptimo de ambos bandos, su premisa (6) es falsa aunque el predictor sea perfecto (`H2a`). Su resultado es un **caso particular** del de WB, no una corrección.
3. La "corrección crucial" de la nota 6 de LZ descansa en una mala lectura: la fórmula de WB es la UE de la estrategia mixta (`H1_identidad`), y LZ usan la misma ponderación en su p. 5135.
4. Las dos pruebas son **la misma cuenta**: D = (2α − 1)·z_AB·z_B (`D_alfa`), y D = 0 si y solo si hay independencia (`independencia_iff_D`).

**Única reserva (b):** el punto 3 depende de que la fórmula de la §2 no haya cambiado entre el preprint v3 y la versión publicada. Se resuelve gratis pidiéndole el PDF a Wolpert.

**Nivel 2, una caja o dos: salida (c), ELECCIÓN ENTRE AXIOMAS IGUAL DE COHERENTES, ahora con una frontera exacta.**
- El teorema del conflicto (`conflicto`) muestra que **todo** el desacuerdo se reduce a un solo número: el Δ que una teoría permite.
- Las teorías que leen la predicción como **evidencia** de tu acto (EDT y, en este problema, el razonamiento del "Temeroso") tienen Δ > 0,001 cuando α > 0,5005 y eligen una caja.
- Las que la tratan como **ya fijada e independiente del acto** (CDT, el "Realista") tienen Δ = 0 y eligen dos.
- Ninguna de las dos lleva a contradicción por sí sola: hay modelos de cada una (`WB3_temeroso`, `WB5_realista`). Solo es contradictorio **combinarlas sobre la misma tabla** con una elección mixta (`H2b`, `lema_WB`).
- Elegir entre ellas es elegir un axioma sobre qué cuenta como "influencia" de un acto, y eso no lo decide la lógica.

**Qué NO afirmamos:**
- No resolvemos si se debe tomar una caja o dos.
- No formalizamos FDT por separado. Que FDT caiga del lado Δ > 0 en este problema es [INTERPRETACIÓN, NO VERIFICADO]: FDT modela la predicción como función de tu política, y eso equivale a la red del Temeroso.
- La literatura posterior (por ejemplo, Ahmed 2014) quedó [NO LEÍDO COMPLETO].

**Novedad [INTERPRETACIÓN; a confirmar por la auditoría]:**
- No encontramos en la literatura revisada, que es acotada (ver §2), la identidad UE(B) − UE(AB) = 10⁶·Δ − 1000 escrita con la Δ de una teoría arbitraria, ni el puente Δ_EDT = D/(P(AB)·P(B)).
- La cuenta es elemental. **No** la presentamos como un descubrimiento matemático, sino como la formulación que hace verificable la disputa.
- Lo nuevo es la verificación por máquina y el arbitraje de la disputa WB contra LZ.

## 21. F6 (fidelidad) y estado al cierre (16:50 hora de Ecuador)

- **Fidelidad, teorema `representacion_alfa`** (corrida 49399177414 ✅): toda tabla con entradas no negativas cuyo predictor acierta con exactitud α en el soporte **es** la tabla α, con z_AB = P(AB) y z_B = P(B). Por tanto, `lema_WB` no supone nada más que lo que dice el texto de WB (p. 20).
- **Total verificado:**
  - 26 teoremas en Lean, sin `sorry` y solo con los 3 axiomas estándar;
  - 23 comprobaciones en Z3;
  - 6 corridas de Actions (1 fallida por tácticas mal escritas), con 2 máquinas cada una y en total unos 25 minutos-máquina. Oracle no se usó.
- **Para auditar:** `GUIA-AUDITORIA.md` (mapa, puntos débiles y 4 pruebas de sabotaje) y `reproducir.sh` (debe terminar en `TODO OK`).
- **Siguiente:**
  1. Luis le pasa a Gemini Hydrogen el prompt de auditoría, con entrega en Markdown;
  2. respondo la auditoría;
  3. paper ES/EN (F9);
  4. otra sesión lo sube a Zenodo.
- **Opcional y gratis:** pedirle a D. Wolpert el PDF publicado, para cerrar la reserva (b) de H-1.

---

# Sesión 2, parte C — Auditoría de Gemini Hydrogen (17:27) y respuesta

## 22. Auditoría y respuesta

- **Auditoría:** `problems/philosophy-newcomb/auditoria/AUDITORIA-GEMINI-2026-12-14.md`.
  - 25 teoremas fieles, 1 dudoso (`H6_escenario2`) y 0 infieles.
  - 23 de 23 comprobaciones en Z3 pasan; 3 de 3 sabotajes en Z3 detectados.
  - El auditor no pudo correr Lean.
- **Respuesta:** `auditoria/RESPUESTA-AUDITORIA.md`.
  - **Correcciones en Lean:**
    - `H6_escenario2_completo` deriva la forma producto a partir de la intersección de estrategias;
    - `WB5_ventaja` prueba la igualdad 1000·(1 − h).
    - Corrida 49408878139 ✅: **28 teoremas**, sin `sorry` y con los axiomas estándar.
  - **Reserva (b) de H-1:** el auditor dice que el *working paper* SFI 11-08-032 numera la fórmula como (1) con el mismo contenido. **No pude verificarlo** (sin PDF accesible). Queda como "según la auditoría" [NO VERIFICADO POR NOSOTROS].
  - **Pre-registro de F5:** se reconoce que pasaron solo 40 s entre la adenda y el código. Su valor como evidencia es débil, y lo atenúa que H-7 y H-8 son identidades exactas.
  - **CDT con Δ = 0:** se precisa que vale para el problema estándar, no para el aparato contrafáctico completo de Gibbard y Harper o de Lewis.
- **Siguiente:** F9, el paper en español e inglés.

## 23. F9 — Paper en español e inglés (hecho)

- **Carpeta:** `papers/newcomb-formalizacion/`.
  - Fuentes: `paper.es.tex` y `paper.tex`.
  - PDFs: `Campozano_2026_Newcomb_formalizado_ES.pdf` y `Campozano_2026_Newcomb_formalized_EN.pdf`, de 8 páginas cada uno.
  - Figura: `make_figures.py`, que dibuja las curvas exactas de `D_alfa` y `UE_diferencia`.
- **Corrección al hacerlo:** el título real de Li y Zenker (verificado en Crossref) es *"Newcomb's problem isn't a choice dilemma"*. Se corrigió en el paper y en `textos/pasos.md`.
- **DOI verificados en Crossref:** Lean 4 (10.1007/978-3-030-79876-5_37), Mathlib (10.1145/3372885.3373824) y Z3 (10.1007/978-3-540-78800-3_24).
- **Pendiente (otra sesión):** subirlo a Zenodo y poner el DOI en la portada. No toqué `papers/README.md`.

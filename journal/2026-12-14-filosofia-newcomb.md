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

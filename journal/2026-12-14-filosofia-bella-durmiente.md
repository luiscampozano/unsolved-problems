# Diario: filosofía con el método "formalizar para resolver". Primer problema

- **Fecha:** 2026-12-14 (hora de Ecuador, UTC−5)
- **Autor del proyecto:** Ing. Luis Campozano, MBA (ORCID 0009-0008-4424-9090)
- **Sesión 1:** Claude (Opus 5.5). Disección de 5 candidatos, revisión de literatura, recomendación y hoja de ruta. **No se ha formalizado nada todavía.**
- **Carpeta propuesta:** `problems/philosophy-sleeping-beauty/`. Se creará con contenido cuando Luis apruebe la recomendación.

> Marcas usadas en este diario:
> - **[PUBLICADO]**: sale de una fuente leída en esta sesión, con su enlace o DOI (los DOI se comprobaron en Crossref);
> - **[SUPUESTO]**: es una decisión nuestra;
> - **[HIPÓTESIS]**: es lo que se espera encontrar;
> - **[NO VERIFICADO]**: es una afirmación lógica que todavía no compiló en ningún demostrador.
>
> En esta sesión **toda** afirmación lógica sobre los candidatos está en estado [NO VERIFICADO]. Es el punto de partida.

---

## 0. Vocabulario mínimo (con analogías de planta)

| Término | Qué es | Analogía |
|---|---|---|
| **Formalizar** | Escribir un argumento con símbolos y reglas exactas, sin palabras ambiguas | Pasar una receta de cocina a un procedimiento operativo estándar (POE) con cantidades, tiempos y tolerancias |
| **Premisa** | Lo que se acepta como punto de partida | Los datos de entrada de un balance de masa |
| **Axioma** | Una premisa que se declara verdadera sin demostrarla, como regla del juego | Las leyes de conservación: no se demuestran dentro del balance, se usan |
| **Válido** | Si las premisas son ciertas, la conclusión tiene que serlo. No dice que las premisas sean ciertas | Un balance bien cerrado: si los caudales medidos son correctos, el resultado también |
| **Modelo** | Un "mundo de prueba" concreto, con números o elementos, donde se revisa si las premisas se cumplen a la vez | Correr el simulador de proceso con un conjunto concreto de condiciones |
| **Consistente** | Existe al menos un modelo donde todas las premisas se cumplen a la vez | Las especificaciones de un producto se pueden cumplir todas juntas |
| **Inconsistente** | No existe ningún modelo así: las premisas se contradicen | Pedir un acero con más dureza, más ductilidad y menos carbono a la vez, cuando la física no lo permite |
| **Contraejemplo** | Un modelo donde las premisas se cumplen y la conclusión no; prueba que el argumento no es válido | Una corrida de planta que cumple las condiciones del manual y aun así da producto fuera de especificación |
| **Asistente de pruebas** (Lean 4, Isabelle) | Programa que revisa cada paso de una demostración y no acepta nada sin justificar. Si el archivo compila, la prueba es correcta | Un auditor que revisa cada línea del balance y no firma si falta un decimal |
| **Buscador de modelos y SAT/SMT** (Z3, Nitpick) | Programa que busca automáticamente un modelo, o confirma que no existe ninguno | Un optimizador que prueba todas las combinaciones de condiciones de operación |
| **Lógica modal** | Lógica con "es necesario que" (□) y "es posible que" (◇) | Distinguir "siempre ocurre en toda corrida posible" de "ocurre en al menos una" |
| **Credibilidad** (*credence*) | Grado de confianza de una persona en algo, de 0 a 1, tratado como probabilidad | El porcentaje de confianza que le das a un análisis de laboratorio antes de repetirlo |
| **Condicionalización** | La regla de actualizar la credibilidad con información nueva: P_nueva(A) = P(A \| evidencia) | Recalcular el rendimiento esperado cuando llega el análisis de la materia prima |

---

## 1. El modelo de referencia: Gödel en el computador

**[PUBLICADO, verificado]** Benzmüller y Woltzenlogel Paleo formalizaron el argumento ontológico de Gödel y lo automatizaron con demostradores de orden superior:
- ECAI 2014, *Frontiers in AI and Applications* 263, pp. 93–98, DOI [10.3233/978-1-61499-419-0-93](https://doi.org/10.3233/978-1-61499-419-0-93);
- entrada de 2013 en el *Archive of Formal Proofs* (AFP) de Isabelle, "Gödel's God in Isabelle/HOL".

Lo que mostró el computador:
1. **La prueba es válida:** de las premisas de Gödel (versión de Scott) se sigue "necesariamente existe Dios".
2. **Los axiomas son tan fuertes que implican el colapso modal:** las verdades contingentes y las necesarias coinciden. Todo lo que es verdad lo sería necesariamente.
3. **La versión original de Gödel es inconsistente.** Lo detectó el demostrador LEO-II en 2013 y se reconstruyó en Isabelle (IJCAI 2016, <https://ijcai.org/proceedings/2016/137>). Nadie lo había notado en las cuatro décadas que circulaba el manuscrito.

**Por qué es salida (c):** no prueba ni refuta a Dios. Muestra con exactitud cuál es la elección escondida: aceptar axiomas que implican el colapso modal, o debilitarlos y perder la conclusión.

**Lección de precaución [PUBLICADO]:** Oppenheimer y Zalta anunciaron en 2011 que el demostrador Prover9 había encontrado una versión más simple del argumento de Anselmo, con una sola premisa (*Australasian J. of Philosophy* 89(2):333–349). En 2017 corrigieron su propia página: la simplificación era un **artefacto de cómo habían codificado las descripciones definidas**. Codificadas correctamente, Prover9 necesitaba las tres premisas (<https://mally.stanford.edu/cm/ontological-argument/>).

**Moraleja para nosotros:** el demostrador verifica lo que se le escribe, no lo que el filósofo quiso decir. La fidelidad al texto es la parte frágil y tiene que poder auditarse.

---

## 2. Disección de los cinco candidatos

### 2.1 La Bella Durmiente (*Sleeping Beauty*)

**La pregunta** (Elga 2000, *Analysis* 60(2):143–147, DOI [10.1093/analys/60.2.143](https://doi.org/10.1093/analys/60.2.143)):
1. El domingo duermen a Bella y lanzan una moneda justa.
2. Si sale **cara**, la despiertan solo el lunes.
3. Si sale **sello**, la despiertan el lunes y el martes. Entre las dos veces le borran la memoria, así que cada despertar le parece el primero.
4. Al despertar le preguntan: **¿qué credibilidad le das a que salió cara?**

**Posiciones:**
- **"Terceristas" (1/3)** **[PUBLICADO]**. Elga (p. 143) defiende 1/3. Su argumento:
  - si el experimento se repite muchas veces, un tercio de los despertares ocurren tras una cara;
  - formalmente, P(Sello-lunes) = P(Sello-martes) y P(Cara-lunes) = P(Sello-lunes), apoyándose en el principio principal y en la indiferencia.
- **"Mitadistas" (1/2)** **[PUBLICADO]**. Lewis (2001, *Analysis* 61(3):171–176, DOI [10.1093/analys/61.3.171](https://doi.org/10.1093/analys/61.3.171)) responde que Bella **no recibe información nueva** que no sea "de ubicación". Por eso debe seguir en 1/2.
  - **El precio:** si luego le dicen "es lunes", su credibilidad en cara debe **subir a 2/3**, aunque la moneda puede lanzarse el lunes por la noche, después del despertar.
- **"Doble mitadistas"** **[PUBLICADO]**. Por ejemplo, Bostrom (2007, *Synthese* 157:59–78, DOI [10.1007/s11229-006-9010-7](https://doi.org/10.1007/s11229-006-9010-7)) da 1/2 al despertar **y** 1/2 tras saber que es lunes.
  - **El precio:** renuncian a la condicionalización estándar en este caso.
- **"Es ambigua"** **[PUBLICADO]**. Groisman (2008, *BJPS* 59:409–416, DOI [10.1093/bjps/axn015](https://doi.org/10.1093/bjps/axn015)) sostiene que 1/2 y 1/3 son credibilidades en **dos proposiciones distintas**, por ejemplo "esta corrida del experimento fue cara" frente a "este despertar es de una cara". Si es así, no hay contradicción. Esta lectura se popularizó en Quanta Magazine (2016).
  - **Hay objeción:** Luna (2020, *BJPS* 71(3):1069–1092, DOI [10.1093/bjps/axy045](https://doi.org/10.1093/bjps/axy045)) argumenta que esos espacios de probabilidad pueden **no combinarse en uno solo**. Por eso "cada vez que despierta" puede no estar bien definido.
- **Halpern** (2004/2005, <https://arxiv.org/abs/cs/0410050>) lo analiza con su modelo de conocimiento y probabilidad en sistemas asíncronos. Su conclusión: la respuesta depende de qué protocolo se use para condicionar.

**Por qué sigue abierto** **[PUBLICADO]**: Titelbaum (2013, *Philosophy Compass* 8(11):1003–1017, DOI [10.1111/phc3.12080](https://doi.org/10.1111/phc3.12080)) da diez razones por las que el problema toca cuestiones no resueltas de la epistemología formal, la teoría de la decisión y la filosofía de la ciencia. El problema se ha usado para atacar la regla de condicionalización y el principio de reflexión de van Fraassen. Ese principio dice que si sabes que mañana creerás X, deberías creer X hoy.

**Tipo de salida probable [HIPÓTESIS]:** (c). Pero **la tesis "es una elección" ya la publicó Groisman en 2008**. Por tanto, el aporte nuevo no puede ser "decir que es una elección". Tiene que ser:
1. **el mapa exacto y verificado por máquina** de qué principio abandona cada posición. Ningún conjunto de principios intuitivos se puede cumplir a la vez, y cada bando renuncia a uno distinto;
2. **la prueba formal de si la disolución de Groisman funciona** o si falla por lo que señala Luna. Esa parte podría terminar en salida (a).

### 2.2 El argumento de McTaggart sobre la irrealidad del tiempo

**La pregunta** (McTaggart 1908, *Mind* XVII(4):457–474, DOI [10.1093/mind/XVII.4.457](https://doi.org/10.1093/mind/XVII.4.457)). Hay dos formas de ordenar los sucesos:
- la **serie B**: antes y después, fija como un calendario impreso;
- la **serie A**: pasado, presente y futuro, que cambia.

McTaggart argumenta que el tiempo exige la serie A, y que la serie A es contradictoria porque cada suceso es pasado, presente y futuro. Concluye que el tiempo no es real.

**Por qué sigue abierto:** el argumento se reconstruye de muchas formas incompatibles.
- **Nakayama** (<https://wab.uib.no/ojs/index.php/agora-alws/article/view/2562/2848>) da reconstrucciones lógicas de A y B, muestra que se puede construir una teoría A consistente y que ambas se pueden traducir una a la otra.
- **Una tesis de la Universidad de Virginia** (<https://libraetd.lib.virginia.edu/public_view/qf85nb79n>) concluye que el argumento "en un sentido establece una contradicción y en otro no", y ofrece dos reconstrucciones. **[PUBLICADO]**

**Formalizaciones por máquina:** ninguna encontrada. El AFP no tiene entradas y GitHub tampoco tiene repositorios en Lean ni Isabelle.

**Salida probable:** (c), pero con un riesgo alto de "hombre de paja". No hay acuerdo sobre qué dice exactamente el argumento, y la discusión es sobre la *interpretación* del texto más que sobre su lógica.

### 2.3 La paradoja sorites (el montón de arena)

**La pregunta.** Un millón de granos forman un montón, y quitar un grano no convierte un montón en un no-montón. Aplicando eso un millón de veces, se llega a que un grano es un montón. ¿Dónde falla el razonamiento?
- **Teorías:**
  - epistemicismo: hay un límite exacto, pero no podemos conocerlo;
  - supervaluacionismo: "es montón" no tiene valor de verdad en los casos frontera;
  - lógica difusa (grados de verdad);
  - otras.
- **Situación** **[PUBLICADO]**: la Stanford Encyclopedia (revisión de agosto de 2025, <https://plato.stanford.edu/entries/sorites-paradox/>) indica que la mayoría de teóricos cree que la paradoja tiene solución, pero no se ponen de acuerdo en cuál.
- **Trabajo matemático reciente** **[PUBLICADO]**: Dean y Sanders (2025, <https://arxiv.org/abs/2502.06596>) hacen un análisis de "matemática inversa" de varias formas del sorites, incluidas una "continua" y una nueva "de recubrimiento".
- **Formalizaciones por máquina:** ninguna encontrada en el AFP ni en GitHub.
- **Salida probable:** (c), elegir lógica. Pero cada teoría *ya es* un sistema formal. Formalizarlas en Lean sería sobre todo **contabilidad**, con un aporte nuevo pequeño.

### 2.4 El problema de Newcomb

**La pregunta** (Nozick 1969):
- Hay una caja A con $1.000 y una caja B con $1 millón o nada.
- Un predictor casi infalible puso el millón **solo si predijo que tomarías únicamente B**.
- ¿Tomas una caja o las dos?

**Posiciones:**
- La **teoría de la decisión evidencial** (EDT) dice "una caja": tomar una sola es evidencia de que el millón está.
- La **causal** (CDT) dice "dos cajas": tu elección no puede cambiar lo que ya está en la caja.

**Situación** **[PUBLICADO]**:
- En la encuesta PhilPapers 2020, entre los filósofos del grupo objetivo, 31 % elige una caja y 39 % dos; entre los teóricos de la decisión, 21 % frente a 73 % (resumen de los resultados de Bourget y Chalmers en <https://forum.effectivealtruism.org/posts/zgchBqo9tKNqqvbqH/2020-philpapers-survey-results>).
- **Wolpert y Benford** (2013, *Synthese* 190(9):1637–1646, DOI [10.1007/s11229-011-9899-3](https://doi.org/10.1007/s11229-011-9899-3)) ya proponen la salida (c): las dos recomendaciones suponen **dos redes bayesianas incompatibles**.
- **Li y otros** (2021, *Synthese* 199:5125–5143, DOI [10.1007/s11229-020-03018-y](https://doi.org/10.1007/s11229-020-03018-y)) dicen dar "una corrección crucial a su prueba formal".

**Formalizaciones por máquina:** ninguna en el AFP ni en GitHub. Hay marcos formales en papel: Everitt, Leike y Hutter 2015 (<https://arxiv.org/abs/1506.07359>), y otros en la comunidad de IA.

**Salida probable:** (c), ya publicada. Pero aquí hay un **aporte posible muy concreto**: verificar por máquina la prueba de Wolpert y Benford y la corrección de Li y otros, y decidir quién tiene razón. Sería una salida (a) sobre una disputa técnica.

### 2.5 ¿Las matemáticas se descubren o se inventan?

Es el debate entre el platonismo y sus alternativas: formalismo, ficcionalismo, estructuralismo, etc. No hay un argumento concreto con premisas cerradas que formalizar. Los asistentes de pruebas presuponen una lógica, así que tomarían partido sin querer.

**Salida probable:** (c), pero hoy no es formalizable de un modo que un filósofo acepte como fiel. **Queda como meta final**, de acuerdo con Luis.

### 2.6 Qué está hecho por máquina en filosofía (para no repetir)

El AFP de Isabelle tiene 16 entradas en "Logic / Philosophical aspects" **[PUBLICADO]** (<https://www.isa-afp.org/topics/logic/philosophical-aspects/>):
- **Ontológicos:** Gödel en 2013, 2017, 2021 y 2025; Anselmo; Lowe; un argumento de "orden causal" en 2026.
- **Otros:**
  - la prueba de Gewirth del Principio de Consistencia Genérica;
  - la silogística de Aristóteles;
  - la mereología;
  - la "inferencia curiosa" de Boolos;
  - los *Principia Logico-Metaphysica* de Zalta (Kirchner);
  - el razonamiento normativo condicional.
- **Fuera del AFP:**
  - la "hermenéutica computacional" de Fuenmayor y Benzmüller (<https://arxiv.org/abs/1906.06582>);
  - la "metafísica computacional" de Fitelson y Zalta (2007, *J. Philos. Logic* 36:227–247, DOI [10.1007/s10992-006-9038-7](https://doi.org/10.1007/s10992-006-9038-7));
  - **PrSAT**, el procedimiento de decisión de Fitelson para el cálculo de probabilidades (*Review of Symbolic Logic*, 2008; versión 3.0 de código abierto en <https://fitelson.org/PrSAT/>). PrSAT es **la herramienta más cercana a lo que proponemos para la Bella Durmiente**, pero no encontré que se haya publicado un análisis de la Bella Durmiente con ella.

**Lo que no existe en el AFP:** nada sobre la Bella Durmiente, Newcomb, McTaggart ni el sorites.

**En GitHub** (búsqueda de repositorios el 14-dic-2026): "sleeping beauty" con Lean, Isabelle o Coq; "newcomb" con Lean4 o Isabelle; "mctaggart" con Lean; "sorites" con Lean o Isabelle. **Cero resultados relevantes.**

**Conclusión:** los cuatro primeros candidatos **no tienen una formalización verificada por máquina, hasta donde encontramos**.

---

## 3. Recomendación: la Bella Durmiente primero

| Criterio | Bella Durmiente | Newcomb | McTaggart | Sorites |
|---|---|---|---|---|
| Debate abierto y documentado | Sí (desde 2000; Titelbaum 2013) | Sí (desde 1969) | Sí (desde 1908) | Sí (desde la Antigüedad) |
| Se puede formalizar sin elegir un "hombre de paja" | **Alto**: el problema es una probabilidad finita (3 despertares posibles) | Alto | **Bajo**: hay muchas lecturas del texto | Medio |
| Verificable por máquina en semanas | **Sí**: aritmética de racionales y conjuntos finitos | Sí | Sí, pero ¿de cuál versión? | Sí |
| Aporte nuevo claro | **Mapa verificado de qué principio abandona cada posición, y prueba formal de si la disolución de Groisman funciona** | Arbitrar formalmente la disputa Wolpert-Benford frente a Li y otros | Débil | Débil (sería contabilidad) |
| Comunicable a un público no especialista | **Muy alto** (moneda, dormir, despertar) | Alto | Medio | Alto |

**Por qué la Bella Durmiente:**
1. Su "física" es pequeña y cerrada: una moneda y tres despertares posibles. **Lo que se discute no son los datos, sino las reglas para razonar**, y eso es justo lo que un asistente de pruebas puede auditar.
2. El aporte se puede decir en una frase: *"demostramos por máquina que no se pueden cumplir a la vez los principios A, B, C y D; cada bando renuncia exactamente a uno, y esta tabla dice a cuál"*. Eso todavía no existe verificado.
3. Tiene una parte donde la respuesta podría ser (a), ganar o perder: si el argumento de Luna contra Groisman se sostiene formalmente.

**Segundo candidato, si Luis lo prefiere: Newcomb**, con el objetivo de arbitrar con una prueba verificada la corrección de Li y otros (2021) a Wolpert y Benford (2013).

**Lo que NO prometemos:** "resolver" la Bella Durmiente en el sentido de decir quién gana. Lo honesto es mostrar con exactitud **qué elección hay que hacer** y **qué implica cada opción**, como hizo Benzmüller con Gödel.

---

## 4. Hoja de ruta (Bella Durmiente)

| Fase | Qué se hace | Criterio de "terminado" | Sesión de Claude | GitHub Actions |
|---|---|---|---|---|
| **F0. Herramientas** | Proyecto Lean 4 + Mathlib con caché en Actions; Z3 (Python); estructura de carpeta; workflow `filosofia-sb.yml` con `max-parallel` ≤ 2 | Un archivo Lean trivial compila en Actions; Z3 corre | 1–2 h | ~0,5 máq-h |
| **F1. Textos y principios** | Leer completos Elga 2000, Lewis 2001, Bostrom 2007, Groisman 2008, Luna 2020, Halpern 2004/05, Titelbaum 2013 y una defensa tercerista fuerte (p. ej. Dorr 2002 o Arntzenius). Extraer **cada principio** con cita textual corta y página: principio principal, indiferencia restringida, condicionalización, reflexión, "sin información nueva" de Lewis, etc. Catálogo de posiciones → principios que aceptan | Tabla principio → texto → página → posición. Cada fila revisable por un filósofo | 3–4 h | 0 |
| **F2. Pre-registro** | Escribir **antes de formalizar**: qué se espera, qué contaría como (a), (b) o (c), y qué resultado falsaría la hipótesis | Commit con fecha anterior a F3 | 1 h | 0 |
| **F3. Exploración con Z3** | Codificar los principios como restricciones sobre una distribución en el espacio de mundos centrados {Cara-lunes, Sello-lunes, Sello-martes} (más los estados del domingo). Enumerar **todos** los subconjuntos de principios: hallar los inconsistentes mínimos y los consistentes máximos | Lista completa y reproducible (script, salida y semilla) | 3–5 h | < 0,5 máq-h |
| **F4. Certificación en Lean 4** | Para cada conjunto consistente, un **modelo explícito** verificado; para cada inconsistente mínimo, una **prueba** de contradicción. Sin `sorry` y solo con los axiomas estándar (`#print axioms`) | `lake build` verde en Actions; lista de teoremas con su texto fuente | 6–10 h | 2–5 máq-h |
| **F5. Simulación** | Python: frecuencias por corrida frente a por despertar; pagos de apuestas según se liquiden por corrida o por despertar | Números reproducibles que coinciden con los teoremas de F4 | 2–3 h | < 0,5 máq-h |
| **F6. Abogado del diablo** | Formalizar la **mejor** versión de cada bando: tercerista ("Technicolor Beauty" de Titelbaum, argumentos de apuestas) y mitadista y doble mitadista (Lewis, Bostrom, Pust), más las reglas alternativas de actualización (Halpern, Meacham). Probar el argumento de Luna contra Groisman. Volver a correr F3 y F4 | Cada posición queda en su versión más fuerte, con su cita; el mapa se actualiza | 5–8 h | 1–2 máq-h |
| **F7. Clasificación (interpretación, aparte)** | Argumentar en prosa, separado de lo probado, si el resultado es (a), (b) o (c) en cada parte | Documento que distingue "teorema" de "lectura" | 2–3 h | 0 |
| **F8. Revisión y auditoría** | `REVIEW.md` adversarial, `GUIA-AUDITORIA.md` con pruebas de sabotaje (borrar un principio, alterar una cita) y `reproducir.sh` | Todo corre desde cero: TODO OK | 3 h | ~0,5 máq-h |
| **F9. Paper ES/EN** | Escrito para un público culto no especialista, con un anexo técnico. Autor único: Luis | PDF compilado. Lo audita Gemini Hydrogen; Zenodo lo sube otra sesión | 6–8 h | 0 |
| **Total** | | | **≈ 32–47 h** | **≈ 5–10 máq-h** (nunca más de 2–4 a la vez) |

**Por qué el cómputo es bajo:** el espacio de mundos es finito y pequeño, y las pruebas son de aritmética racional (`norm_num`, `linarith`). Lo más caro es descargar el caché de Mathlib en cada corrida.

---

## 5. Recursos

- **Lean 4 + Mathlib:** la certificación final, igual que en el problema del CSTR.
- **Z3:** con `pip install z3-solver`, para explorar los subconjuntos.
- **PrSAT 3.0 (Fitelson):** opcional, como chequeo independiente de satisfacibilidad. Exporta SMT-LIB.
- **Python:** simulación.
- **Isabelle/Nitpick:** solo si hace falta lógica modal o de orden superior. Para la Bella Durmiente no se prevé.
- **Cómputo:** GitHub Actions con un tope de 4 máquinas mientras corra el problema del nivel del mar. Se prevén 1 o 2. Oracle no hace falta.
- **Qué necesito de Luis:**
  1. aprobar el candidato;
  2. aprobar el pre-registro de F2 antes de formalizar;
  3. si conoce a algún filósofo de la ESPOL o de otra universidad, que revise en F1 si la tabla de principios es fiel. Es opcional y no bloquea.

## 6. Riesgos y plan alternativo

| Riesgo | Señal | Plan |
|---|---|---|
| **Hombre de paja:** formalizar una versión que ningún filósofo defiende | Un principio sin cita textual | Regla: **ningún principio sin cita y página**. Fase del abogado del diablo (F6). Auditoría de Gemini dirigida a la fidelidad |
| **Resultado trivial:** "1/2 y 1/3 responden a preguntas distintas" ya está en Groisman | El mapa solo repite lo conocido | El aporte es el **mapa completo verificado** y la **prueba de la objeción de Luna**. Si el mapa sale idéntico a lo que ya dice Titelbaum, se reporta así y se pasa a Newcomb |
| **Que la formalización ya exista** (en papel con PrSAT, o en otra lengua) | Aparece en F1 | Citarla y reenfocar a lo que falte. Pivote a Newcomb si no queda aporte |
| **Artefacto de codificación**, como Oppenheimer y Zalta en 2011 | Un resultado "sorprendente" que depende de cómo se codificó | Doble codificación independiente: Z3 y Lean, más simulación. Sabotajes en la guía de auditoría |
| **Que los principios no quepan en probabilidad finita**, por ejemplo la reflexión con información de ubicación | F3 no los puede expresar | Ampliar el espacio de estados (mundos centrados con tiempo). Si no alcanza, declararlo como límite |
| **Confundir lo probado con lo interpretado** | Frases como "demostramos que 1/3 es correcto" | Regla: la clasificación (a/b/c) va en un documento aparte (F7) y en una sección marcada del paper |

---

## 7. Estado al cierre de la sesión 1

- **Hecho:** vocabulario, modelo de referencia (Gödel) verificado, disección de 5 candidatos, revisión de literatura con 11 DOI comprobados en Crossref, búsqueda de formalizaciones previas (AFP y GitHub), recomendación, hoja de ruta, recursos y riesgos.
- **Sin formalizar nada.** Sin uso de Actions ni de Oracle.
- **Siguiente paso:** Luis aprueba la Bella Durmiente (o Newcomb) → F0 a F2.

---

## 8. Sesión 1, continuación (14:05–): Luis aprueba la Bella Durmiente. Fases F0–F2

- **14:05:** Luis aprueba la Bella Durmiente. El prompt para una sesión aparte sobre Newcomb quedó en el Project (`claude/prompt-filosofia-newcomb.md`), con un tope de 2 máquinas para cada problema de filosofía.
- **F0 (hecho):**
  - proyecto Lean 4 + Mathlib en `problems/philosophy-sleeping-beauty/lean/`, con la misma versión de Mathlib que en lodos y CSTR;
  - un archivo de comprobación compila en local (5,5 min, reusando los paquetes);
  - workflow `filosofia-sb.yml` con `max-parallel: 2` y una verificación que rechaza cualquier `sorry`;
  - primera corrida con el commit 732a9ea4: **éxito** (Lean 2 min, Z3 16 s, sin `sorry`).
- **F1 (hecho):** `textos/principios.md`, con 16 principios, cada uno con su fuente y página o sección, y 7 posiciones.
- **Hallazgo de F1:** Ackermans (preprint de PhilSci-Archive, 13-jun-2026) da un argumento contra el mitadismo de Lewis que **usa solo principios que, según él, aceptan los propios lewisianos**:
  1. soñando, P\*(H) = 1/2;
  2. soñando, P\*(H2) > 0;
  3. al despertar condiciona en H1 ∨ T1 ∨ T2;
  4. de ahí sale P(H) < 1/2, contra la premisa (L2) de Lewis.

  Si la deducción es válida, y los lewisianos aceptan esas premisas, sería una salida **(a)** contra esa posición. Que lo acepten o no es interpretación.
  **Esto no existe verificado por máquina.** Es un preprint de hace seis meses y nadie lo ha formalizado.

### 8.1 PRE-REGISTRO (se congela con el commit de esta sección, antes de escribir cualquier formalización)

**Marco formal fijado de antemano:**
- Probabilidades racionales sobre el espacio finito de mundos centrados de `principios.md`:
  - {H1, T1, T2} al despertar;
  - {H1, H2, T1, T2} mientras sueña (variante de Ackermans);
  - P⁻ sobre {H, T}.
- Cada principio es una restricción (igualdad o desigualdad) sobre esos números, escrita exactamente como en la columna "Forma prevista".
- **No se añade ningún principio que no esté en la tabla.** Si hace falta uno nuevo, primero entra a la tabla con su fuente y se anota aquí con hora.

**Qué espero encontrar [HIPÓTESIS, NO VERIFICADO]:**

| # | Hipótesis | Qué la confirmaría |
|---|---|---|
| H-A | {E1, COND-L, IND, MITAD} es inconsistente (E1 + COND-L + IND obligan a 1/3) | Z3 dice "insatisfacible" y Lean prueba `False` |
| H-A' | Sin IND, {E1, COND-L, MITAD, T2>0} también es inconsistente (E1 + COND-L dan P(T1) = P(H1) = 1/2 y dejan T2 en 0). Es decir, el tercerista no necesita la indiferencia si se acepta T2>0 | Lo mismo |
| H-B | Cada una de las posiciones tercerista, lewisiana y doble mitadista es **consistente** con los principios que dice aceptar | Un modelo explícito para cada una, verificado en Lean |
| H-C | El argumento de Ackermans es **válido**: {SUEÑO-MITAD, SUEÑO-H2>0, COND-D} ⊢ P(H) < 1/2. Con SUEÑO-IND y SUEÑO-INDEP, ⊢ P(H) = 1/3 | Teorema en Lean sin `sorry` |
| H-D | El argumento de Luna se puede escribir como: no existe un único espacio que cumpla a la vez las dos marginales (1/2 para la moneda y 1/3 para el despertar-cara), PE y la co-implicación | Teorema de imposibilidad en Lean, o un contraejemplo si Luna necesita un supuesto adicional no declarado |
| H-E | La lista completa de conjuntos inconsistentes mínimos (F3) coincide con la lectura habitual: el tercerista abandona NADA-NUEVO y REFLEXIÓN, el lewisiano E1, y el doble mitadista COND-L | La tabla de Z3; cualquier diferencia se reporta como hallazgo |

**Qué contará como cada salida** (la clasificación es interpretación y se argumentará aparte en F7):
- **(a) Resuelto, para una posición:** se prueba que es inconsistente con premisas que sus propios defensores aceptan **por escrito** (con cita). Ejemplo posible: H-C, si se confirma que Lewis acepta NADA-NUEVO aplicado al sueño. Si Lewis no se pronuncia sobre los sueños, **no** se cuenta como (a).
- **(b) Queda un hecho:** la disputa depende de una premisa empírica o matemática concreta que no se sabe. **No espero ninguna**, porque el problema no tiene datos desconocidos. Si aparece, se reporta.
- **(c) Se reveló una elección:** cada posición corresponde a un conjunto **consistente máximo** de principios, y lo que las separa es un principio que unas aceptan y otras rechazan, sin uno que todas acepten y que decida. Es el resultado esperado para el núcleo (H-A, H-B, H-E).

**Qué falsaría mis hipótesis o detendría el trabajo:**
- si Z3 y Lean no coinciden en algún conjunto, me detengo y busco el error de codificación (lección de Oppenheimer y Zalta);
- si H-A o H-A' resultan consistentes, la lectura habitual del debate está mal y lo reporto tal cual;
- si H-C es inválido, el argumento de Ackermans tiene un hueco y lo reporto.

**Comparación fijada:** los resultados se reportan **todos**, confirmen o no las hipótesis. No se elige qué publicar después de ver los resultados.

---

## 9. Fases F3–F6 (16:13–, Luis aprueba el pre-registro: "Sigue con filosofía, 4 horas tope")

**Desviaciones respecto del pre-registro** (fechadas, ninguna cambia un resultado):
- **REFLEXIÓN no se codificó aparte.** En este modelo finito la Bella tiene la misma credibilidad en todos sus despertares, así que Reflexión se reduce a P(H) = P⁻(H), que es la misma restricción que NADA-NUEVO. Codificarla dos veces solo duplicaría filas.
- **MITAD+ (Bostrom) no es un principio nuevo.** Es MITAD + E1 y se trata como una posición, no como un principio.
- **NADA-SUEÑO entra como principio propio.** SUEÑO-MITAD de la tabla = AZAR + NADA-SUEÑO, que es L1 de Lewis aplicado al sueño, como argumenta Ackermans en §2.1. Así se ve cuál de las dos premisas sostiene cada choque. La tabla tiene ahora 12 principios.
- **Se reforzó la batería de chequeos (16:25).** El sabotaje "denominador de COND-D cambiado" pasó inadvertido en la primera corrida, porque bajo las premisas de los chequeos el error resultaba equivalente. Se agregaron 2 chequeos de COND-D aislado; ahora los 8 sabotajes se detectan.

### F3: Z3, mapa completo (`z3/mapa_principios.py` → `resultados/f3_mus_mss.md`)

- **Subconjuntos revisados:** 4096 (2¹²). Consistentes: 3187; inconsistentes: 909. Z3 decidió todos (ningún "desconocido").
- **25 choques mínimos (MUS) y 20 posiciones coherentes máximas (MSS).**
- **Todos los chequeos del pre-registro resultaron SÍ.**

| Hipótesis | Resultado |
|---|---|
| H-A | Confirmada |
| H-A' | Confirmada |
| H-B | Confirmada |
| H-C | Confirmada: el argumento de Ackermans es **válido** |
| H-E | Confirmada, con matices (ver los hallazgos) |

**Hallazgos que no esperaba [VERIFICADOS en Z3 y Lean]:**

1. **En la variante del sueño, la independencia de Ackermans (§3.2) es redundante.**
   - La indiferencia del sueño (§3.1) ya la implica: con P\*(H1) = P\*(H2) y P\*(T1) = P\*(T2), se cumple P\*(H1) = P\*(H)·P\*(M) para cualquier valor (`indep_redundante`).
   - El tercio sale de AZAR + NADA-SUEÑO + SUEÑO-IND + COND-D (`ackermans_tercio`).
   - El supuesto que Ackermans presenta como adicional no agrega nada. Es una simplificación de su argumento, no una objeción.
2. **El choque contra el mitadismo lewisiano no necesita la moneda justa** (MUS 12, `ackermans_sin_azar`).
   - NADA-NUEVO + NADA-SUEÑO + SUEÑO-H2>0 + COND-D obligan a P(T2) = 0, es decir, a negar que pueda despertar el martes.
   - Basta aplicar L1 dos veces (soñando y al despertar) y condicionar.
3. **El lewisiano tiene exactamente tres salidas coherentes.** Son las MSS que conservan NADA-NUEVO, MITAD, COND-L e IND; todas rechazan además E1, como ya hacía Lewis. Las tres tienen modelo-testigo en Lean:
   - **Salida (i): rechazar L1 en el sueño** (MSS 16, `lewis_sin_nada_sueno`). Precio: soñando, antes de cualquier evidencia, P\*(H) = 2/3.
   - **Salida (ii): rechazar la condicionalización al despertar** (MSS 18, `lewis_sin_cond_d`). Precio: abandonar la regla que él mismo usa para "es lunes" (COND-L).
   - **Salida (iii): poner P\*(H2) = 0** (MSS 4, `lewis_h2_cero`). Para eso debe negar también la indiferencia restringida en el sueño, que acepta despierto (Lewis 2001, p. 173, (1)): `escape_lewisiano` obliga a P\*(H2) = 0, mientras que `indiferencia_da_H2` da P\*(H2) = 1/4.
4. **Unicidad de la posición tercerista completa** (MSS 20). Es la única posición máxima que acepta **todos** los principios de la variante del sueño, incluidos los de Ackermans, y rechaza solo los dos que definen el mitadismo (NADA-NUEVO y MITAD).

### F4: Lean 4 + Mathlib (`lean/SleepingBeauty/Principios.lean`)

- **18 teoremas, ninguno con `sorry`.** Solo dependen de los axiomas estándar (propext, Classical.choice, Quot.sound), comprobado con `Axiomas.lean` en local y en Actions.
- **Teoremas:** `elga_paso1`, `elga_tercio`, `choque_A`, `choque_A'`, `lewis_dos_tercios`, `ackermans_menor_mitad`, `ackermans_choque`, `ackermans_sin_azar`, `indep_redundante`, `ackermans_tercio`, `escape_lewisiano`, `indiferencia_da_H2`, 5 modelos `*_coherente` y `luna_nucleo`.
- **H-D (Luna) [PARCIAL].** Solo se verificó el núcleo trivial: si "cara" y "despertar-cara" son el mismo evento de un único espacio, no pueden valer 1/2 y 1/3 a la vez (`luna_nucleo`).
  - **NO VERIFICADO:** el paso sustantivo de Luna, que ambas proposiciones están co-implicadas por la ley fuerte de los grandes números (Luna 2020, Teoremas 2–3).
  - Formalizar ese paso exige un modelo de corridas infinitas y no cabe en esta sesión. Queda abierto.

### F5: simulación (`sim/frecuencias.py`)

- **Montaje:** 10⁶ corridas con semilla fija.
- **Frecuencias medidas:**
  - cara por corrida: 0,500;
  - cara por despertar: 0,334;
  - cara en los despertares de lunes: 0,500;
  - en la variante del sueño, condicionando en "me despiertan": 0,334.
- **Apuesta a cara de +1/−1:** pagada por despertar pierde 0,5 por corrida; pagada por corrida queda en 0.
- **Lectura [INTERPRETACIÓN]:** las dos cifras son frecuencias reales de **unidades de conteo distintas**, corridas o despertares (Groisman 2008; Halpern §4.2–4.3). La simulación no dice cuál debe seguir la credibilidad: eso es justamente la disputa.

### F6: abogado del diablo, parte automática (`z3/cruce_lean_y_sabotaje.py`)

- **Cruce Lean ↔ Z3.** Los 5 modelos-testigo de Lean se evaluaron con las restricciones de Z3. Coinciden principio por principio: 0 diferencias.
- **Sabotaje.** Se sembraron 8 errores típicos: signo, denominador, condicionar en el evento equivocado, vaciar una desigualdad, cambiar un valor. Todos los detecta al menos un chequeo, después del refuerzo anotado arriba.
- **Pendiente para la parte argumentativa de F6:** las objeciones filosóficas a la **fidelidad** de la codificación. Por ejemplo:
  - ¿Acepta Lewis L1 en sueños?
  - ¿Vale la condicionalización con evidencia no particional (Bradley 2003; Schoenfield 2017)?
  - ¿Es la variante del sueño análoga al problema original (Ackermans §4)?

### F6 argumentativa y F7 (16:40)

- **Documento:** `textos/abogado_del_diablo.md`, con 6 objeciones y la clasificación argumentada aparte.
- **Nuevo chequeo en Z3:** "el lewisiano tiene exactamente 3 salidas coherentes, todas rechazan E1" (SÍ).
- **Búsqueda de antecedentes (16:35):**
  - No encontré ninguna formalización por máquina de la Bella Durmiente ni del argumento de Ackermans.
  - La idea de una Bella que sueña aparece antes en Ackermans 2024 (PhilSci 23076, versión anterior del mismo argumento) y en Walleghem 2024 (arXiv 2408.06797). Este último usa un modelo ponderado por horas de vigilia y no aplica L1.
- **Clasificación [INTERPRETACIÓN]:**
  - **Debate central:** (c).
  - **Ackermans contra Lewis:** entre (a) y (c). Es (a) si se acepta la analogía de la variante y ninguna de las tres salidas; si no, es una (c) acotada a tres restricciones con costo.
  - **(b):** ninguna.

### F8: borrador del paper (17:20)

- **Paper:** `paper/main_es.tex` (6 págs.) y `paper/main.tex` (7 págs.), compilados a PDF. Está escrito para un lector culto no especialista, con la analogía de lotes e inspecciones.
- **Referencias:** 15 en total. Los 13 DOI se comprobaron en Crossref; las otras 2 son un preprint de arXiv y otro de PhilSci-Archive. Se añadieron Oppenheimer y Zalta (2011) y Garbacz (2012) como precedente de error de codificación.
- **Material para la auditoría:**
  - `reproducir.sh` (`SIN_LEAN=1`) termina en TODO OK en local;
  - `GUIA-AUDITORIA.md` trae 4 pruebas de sabotaje;
  - el prompt para Gemini Hydrogen está en el Project: `claude/prompt-gemini-auditoria-bella-durmiente.md`.
- **Pendiente:** la auditoría de Gemini Hydrogen. Después vienen la respuesta punto por punto y la publicación, que hace la sesión de Zenodo.

## 10. Auditoría de Gemini Hydrogen y respuesta (17:21–)

- **Informe:** `auditoria/2026-12-14-gemini-hydrogen.md`. Aprobado con observaciones menores: de 26 afirmaciones, 19 correctas, 6 dudosas y 1 incorrecta.
- **Respuesta punto por punto:** `auditoria/RESPUESTA.md`. Comprobé cada observación antes de corregir, y todas resultaron ciertas.
- **Desviaciones que faltaba declarar** (señaladas por la auditoría, I3):
  1. **PE y UN-ESPACIO** (Luna) estaban en la tabla de 16 principios y en H-D, pero **no entraron** al mapa de Z3. No son restricciones sobre las credibilidades de una sola Bella, sino sobre la estructura del espacio de probabilidad. H-D se trató aparte con `luna_nucleo` y quedó parcial.
  2. **Los chequeos agregados después de ver F3 no estaban pre-registrados.** Son: "P5 exactamente 3 salidas" (16:40), "tercerista completo es MSS", "SIN SUEÑO-INDEP", "SIN NADA-SUEÑO", los dos del escape lewisiano y, desde ahora, los dos de la "ruta de simetría simple". `mapa_principios.py` los reporta en una sección aparte, "exploratorios".
- **Cita corregida:** T2>0 pasa a Halpern 2004, §1, p. 3 (antes decía §3.1, por error). Ese mismo pasaje ya observaba en prosa lo que aquí es `choque_A'`, y ahora se le reconoce.
- **Matiz sobre Ackermans:** la independencia del §3.2 sobra solo en la ruta de la indiferencia (Elga 2004), no en la de simetría simple. Lo confirman dos chequeos exploratorios de Z3.
- **Verificación tras los cambios:** Lean recompila con 19 teoremas y 0 `sorry`, incluidas las cotas nuevas de `pp`. Los conteos de Z3 no cambian (4096; 25 MUS; 20 MSS). El cruce y los 8 sabotajes pasan.

---

## 11. Segunda ronda: "resolverlo de verdad" (21:53, Luis: "Haz las 3, usa 8 máquinas")

Luis pide atacar las tres rutas propuestas:
1. un generador automático de variantes ("pruebas de esfuerzo");
2. unir los problemas hermanos;
3. el teorema de exactitud.

El tope es de 8 máquinas. A las 21:55 no corría ningún workflow en el repo.

### 11.1 Antecedentes encontrados antes de calcular (21:55–22:05)

- **Exactitud.** Kierland y Monton (2005, *PPR* 70(2):384–395) mostraron, con la puntuación de Brier, que minimizar la inexactitud **promedio** da 1/2 y la **total** da 1/3. Un texto en Alignment Forum lo generalizó a cualquier regla estrictamente propia; no tiene revisión por pares.
- **Kim (2022, *Synthese* 200:458).** Discrepa: el mitadismo estaría *dominado* en exactitud promedio y el tercerismo no. Solo pude leer el resumen y las notas; el cuerpo del artículo no está disponible para mí.
- **Apuestas.** Briggs (2010) sostiene que tercerista + decisión causal (CDT) y mitadista + decisión evidencial (EDT) evitan los Dutch books. Un Dutch book es un juego de apuestas que el agente acepta una por una pero que, en conjunto, le asegura una pérdida.
  - Hitchcock (2004) armó un Dutch book contra mitadista + CDT.
  - Conitzer (2015, *Synthese* 192:2887) armó uno contra **cualquier** agente EDT, mitadista o tercerista. Usa una variante con dos monedas y cuartos blanco, negro y gris, y supone que la decisión en el cuarto blanco está correlacionada con la del negro por simetría.
- **Doble mitadismo.** Titelbaum (2012) planteó una "vergüenza"; Pust y Ackermans (2025) siguen discutiéndola.
- **No encontré** ninguna búsqueda **sistemática y automática** de variantes, ni una clasificación verificada por máquina de qué combinaciones de regla de creencia y regla de decisión resisten **todas** las variantes de una familia.

### 11.2 PRE-REGISTRO de la segunda ronda (se congela con este commit, antes de escribir código)

**Agentes:** 3 reglas de credibilidad × 3 reglas de decisión = 9 agentes.

Notación: chance(w) es la probabilidad objetiva del mundo w; n(w,c) es cuántas veces ocurre la experiencia c en w; N(w) es el número de despertares de w.

| Regla de credibilidad en la experiencia c | Fórmula |
|---|---|
| **tercio** (SIA) | cred_c(w) ∝ chance(w)·n(w,c) |
| **Lewis** (SSA, clase de referencia = despertares) | cred_c(w) ∝ chance(w)·n(w,c)/N(w) |
| **Regla Mitadista** (doble mitadismo; Halpern 2006, Meacham 2008, Briggs 2010) | cred_c(w) ∝ chance(w) si n(w,c) ≥ 1 |

| Regla de decisión | Cómo valora aceptar la apuesta x en c |
|---|---|
| **CDT** | Σ cred_c(w)·x(w) |
| **EDT-celda** | Se correlaciona con sus copias en la misma experiencia: Σ cred_c(w)·n(w,c)·x(w) (Briggs) |
| **EDT-simétrica** | Además se correlaciona con las experiencias que son imagen por una simetría de la variante (Conitzer). El corredor ofrece apuestas equivariantes |

**Familia de variantes:**
- 1 moneda (2 mundos, despertares por mundo de 1 a 3) o 2 monedas (4 mundos, de 1 a 2 despertares).
- Probabilidad de cada moneda: 1/2 o 1/3.
- Cada despertar muestra una etiqueta de {a, b, g}; la simetría es intercambiar a ↔ b.
- Opcionalmente, en el primer despertar de cada mundo le dicen "es el primero" (como "es lunes").
- Siempre hay un domingo, donde la credibilidad es chance(w).
- Se eliminan las variantes repetidas por renombrar mundos o etiquetas.

**Dutch book:** existen apuestas sobre mundos (no centradas), que dependen solo de la experiencia del agente, tales que:
- cada una tiene valor ≥ 0 según el agente;
- la suma da una pérdida ≥ 1 en todos los mundos.

Se decide con programación lineal exacta en Z3 (aritmética racional, sin redondeo).

**Hipótesis [NO VERIFICADAS]:**

| # | Hipótesis |
|---|---|
| R1-a | tercio+CDT **nunca** cae: sus valoraciones son proporcionales a chance·n, lo que da un teorema general, a probar en Lean |
| R1-b | Regla Mitadista + EDT-celda **nunca** cae, porque sus valoraciones son algebraicamente idénticas a las de tercio+CDT |
| R1-c | Los otros 7 agentes caen en alguna variante de la familia: mitad/Lewis + CDT en la original (Hitchcock); tercio+EDT-celda en la original; todo EDT-simétrico en una variante tipo Conitzer; Lewis+EDT-celda en alguna |
| R3-a | Para la credibilidad en "cara" sola y cualquier regla estrictamente propia: la inexactitud total esperada se minimiza en el valor tercerista, y la promedio en chance(w). Teorema a probar en Lean |
| R3-b | Con credibilidades centradas (H1, T1, T2) y Brier, comprobar con Z3 la afirmación del resumen de Kim (2022): "mitad está dominada en promedio, tercio no". Como no leí el cuerpo, se reporta como prueba de **nuestra** definición explícita, no de la suya |
| R2 | En problemas hermanos (Filósofo Presuntuoso, Juicio Final, doble moneda de Titelbaum/Conitzer), cada regla de credibilidad paga al menos un costo contraintuitivo. Son **costos, no contradicciones** |

**Qué contará como cada salida (fijado ahora):**
- **(a) condicional.** Si sobrevive **una sola** clase de valoración a todas las variantes, el problema queda resuelto **bajo la premisa** de que una agente racional no acepta pérdidas seguras en ninguna variante. Esa premisa es la misma que justifica las leyes de la probabilidad.
- **Problema reducido.** Si sobreviven dos (por ejemplo tercio+CDT y mitad+EDT-celda), el problema se **reduce** al debate CDT/EDT. Es una salida (b) en sentido amplio: depende de otro problema abierto, no de un dato.
- **Decisión de Conitzer.** Si la variante tipo Conitzer elimina a EDT-celda **solo** cuando se exige la correlación simétrica, el veredicto depende de si EDT debe ser simétrico. Se reporta como interpretación.
- **(c) reforzada.** Si R2 da costos para todas las reglas, ningún bando queda libre.

**Qué falsaría las hipótesis:**
- un Dutch book contra tercio+CDT, que contradiría R1-a y obligaría a buscar el error;
- que algún agente de R1-c sobreviva a toda la familia;
- que Z3 y la verificación exacta en Lean no coincidan en algún libro hallado.

**Cómputo:** workflow propio `filosofia-sb-variantes.yml`, 8 fragmentos con `max-parallel: 8`, sin pasar de 16 máquinas en total. Todo se reporta, salga como salga.

### 11.3 Adenda al pre-registro (22:15, antes de correr la familia ampliada)

- **Prueba de humo del motor.** Antes de recorrer ninguna familia, el motor reproduce los resultados conocidos en las tres variantes de referencia:
  - **original:** mitad/Lewis + CDT caen (Hitchcock 2004); tercio+EDT cae; mitad+EDT resiste (Briggs 2010);
  - **original + "es lunes":** también cae Lewis+EDT;
  - **Conitzer (2015):** caen los tres agentes EDT-simétricos y resisten los CDT.
- **Tiempo.** La familia A (la pre-registrada en §11.2) tiene 21 146 variantes únicas; un fragmento de 8 tarda unos 50 s.
- **Familia B, ampliada.** Para aprovechar las 8 máquinas se agrega antes de correrla. Los resultados de A y B se reportan por separado.
  - 1 moneda con probabilidad de 1/2, 1/3 o 1/4, y de 1 a 4 despertares por mundo;
  - 2 monedas con probabilidad de 1/2 o 1/3, y de 1 a 3 despertares por mundo;
  - las mismas etiquetas {a, b, g} y la misma opción "es el primero".
- **Lo que se mantiene:** mismos agentes, misma definición de Dutch book y mismas hipótesis R1-a, R1-b y R1-c.

### 11.4 Resultados de la familia A y de las líneas 2 y 3 (22:20–23:00)

**Línea 1: Dutch books, familia A pre-registrada (21 146 variantes; 328 con simetría a↔b).** Archivos: `resultados/r1_resumen.md` y `.json`.

| Agente | Variantes donde cae |
|---|---:|
| tercio+CDT | **0** |
| mitad+EDT-celda | **0** |
| tercio+EDT-celda | 12 470 |
| tercio+EDT-sim | 12 476 |
| Lewis+CDT | 12 116 |
| Lewis+EDT-celda | 17 508 |
| Lewis+EDT-sim | 17 505 |
| mitad+CDT | 12 470 |
| mitad+EDT-sim | 24 |

- **R1-a y R1-b confirmadas.**
  - El teorema general `Ronda2.sin_dutch_book` (Lean) prueba que ninguna agente que valore con μ·n puede caer, en **cualquier** variante finita.
  - `mitad_edt_igual_tercio_cdt` prueba que mitad+EDT-celda valora exactamente igual que tercio+CDT.
- **R1-c confirmada.** Los otros 7 agentes caen. El libro mínimo de cada uno está comprobado de forma exacta en Lean (`Libros.lean`, 7 teoremas, `norm_num`).
- **Hallazgo:** contra mitad+EDT-sim, el libro mínimo de la familia usa 6 despertares (2 monedas y el aviso de "primer despertar"). La variante de Conitzer usa 8. No sé si esa variante más chica ya está publicada.

**Unicidad (exploratorio, no pre-registrado).**
- **Prueba de perturbación:** se tomó la conducta μ·n y se alteró en ±10 % el peso de un mundo en una celda. Hubo 41 692 perturbaciones y **todas** cayeron en un Dutch book (`resultados/r1_unicidad.json`).
- **Lean:** `unicidad_dos_mundos` prueba el caso de dos mundos. Si los pesos de cualquier celda no son proporcionales a μ·n, basta una apuesta el domingo y otra en esa celda para armar el libro.
- **Caso general:** saldría por dualidad lineal (Farkas). **No se formalizó.**

**Línea 3: exactitud.**
- `total_minimo_tercerista` y `promedio_minimo_mitad` (Lean, cualquier regla estrictamente propia) generalizan a Kierland y Monton (2005). `brier_estrictamente_propia` lo cumple para Brier.
- **Dominancia mundo por mundo** (Z3, `resultados/r3_dominancia.json`): ni la credibilidad lewisiana (1/2, 1/4, 1/4) ni la tercerista (1/3, 1/3, 1/3) están dominadas, ni con promedio ni con total. La (1/2, 1/2, 0) sí lo está.
- **Esto NO coincide con lo que se lee en el resumen de Kim (2022).** Kim usa un axioma más fuerte (dominancia "evidencial inmodesta según el azar actual") que no formalizamos. No se arbitra; queda como diferencia de definiciones.

**Línea 2: problemas hermanos** (`resultados/r2_hermanos.json`). Cada regla paga un costo:
- **tercio:** el Filósofo Presuntuoso. Da 10¹²/(10¹²+1) a la teoría grande sin hacer ningún experimento.
- **Lewis:** el Juicio Final (1000/1001 a favor del fin cercano solo por el número de nacimiento) y P⁺(cara) = 2/3.
- **mitad:** en las dos monedas de Conitzer da 1/3 a "iguales" vea lo que vea, aunque el domingo sabía que es 1/2; eso viola Reflexión. Además no condiciona al oír "es lunes".

**Familia B:**
- La primera corrida (22:01) tiene un error mío: el nombre del archivo de salida pisa la variable de la familia. Sus resultados no se podrán recoger.
- **No la cancelé**, porque la regla dice no cancelar sin preguntar; le pregunté a Luis a las 22:45.
- La corrida corregida quedó en cola detrás, con las mismas 8 máquinas.

### 11.5 Estado a las 23:25 (Ecuador)

- **La familia A (la pre-registrada) está completa.** Sus resultados son los de §11.4.
- **Primera corrida de la familia B** (con el error de nombre de archivo): 4 de 8 fragmentos terminados, cada uno de 50 a 80 min. Sus salidas no se podrán recoger.
- **La corrida corregida** (run 49454055530) está en cola. Arrancará sola cuando termine la primera, con las mismas 8 máquinas. Al terminar, su job `consolidar` sube `resultados/variantes/B_frag_*.json` al repo.
- **Pendiente:**
  - integrar las cifras de B en el paper v2 (marcadores `@@FAMB…@@` en `main_es.tex` y `main.tex`);
  - compilar y pasar la v2 a auditoría de Gemini Hydrogen. El prompt está en el Project: `claude/prompt-gemini-auditoria-bella-durmiente-v2.md`.

### 11.6 Seguir cerrando mientras corre B (23:29–; Luis: "si hay forma de seguir atacando… continúa")

Todo lo de esta sección es **exploratorio**: se hizo después de ver los resultados de A.

1. **Unicidad general, probada** (`Unicidad.lean`). Cierra el hueco que había quedado como "NO VERIFICADO".
   - **`proporcional`:** si toda apuesta aceptable con pesos `a` también lo es con pesos `v`, entonces `a` es un múltiplo positivo de `v`. Se prueba con álgebra lineal elemental, sin Farkas.
   - **`caracterizacion`:** una agente inmune a los Dutch books pondera **toda** experiencia posible en proporción positiva a μ·n, con cualquier número finito de mundos y de experiencias. Basta una apuesta el domingo y otra en una sola experiencia.
   - Junto con `sin_dutch_book_normalizado`, esto da un **si y solo si**: la conducta μ·n es la única coherente.
2. **Corolario `factor_constante`.** Cada agente cae **exactamente** cuando su factor g deja de ser constante entre los mundos donde la experiencia es posible:
   - Lewis+CDT cae si la experiencia ocurre en mundos con distinto número de despertares;
   - mitad+CDT y tercio+EDT-celda caen si la experiencia se repite un número distinto de veces;
   - Lewis+EDT-celda cae si n/N varía.
3. **Cruce teorema ↔ búsqueda** (`variantes/prediccion.py`). Se predijo con el teorema cada caída de los 6 agentes CDT y EDT-celda en las 21 146 variantes de A y se comparó con Z3: **126 876 comparaciones, 0 discrepancias**.
4. **Distinguibilidad** (`Ronda2.mitad_igual_tercio_sin_repeticion`, `credibilidad_mitad_igual_tercio`).
   - Si ninguna experiencia se repite dentro de un mundo, la Regla Mitadista da **la misma credibilidad que el tercerista**, y EDT-celda coincide con CDT.
   - Ejemplo: Technicolor de Titelbaum (2008), donde un detalle al azar distingue cada despertar; la Regla Mitadista da 1/3 (`hermanos.py`).
   - **Lectura [INTERPRETACIÓN]:** el "1/2" del doble mitadista solo existe cuando los despertares son *exactamente* idénticos. Con cualquier detalle aleatorio que los distinga, todas las agentes que sobreviven a los Dutch books creen 1/3.

5. **Invariancia ante un detalle irrelevante** (23:50, `invariancia/invariancia.py`; casos Technicolor en Lean: `technicolor_tercio`, `technicolor_lewis`, `technicolor_mitad`).
   - En cada variante de A se agregó a cada despertar un color al azar (1/2), independiente de todo. Hubo 82 665 comparaciones de la credibilidad en los mundos, antes y después de ver rojo.
   - Cambios por regla: **tercio 0**, **Lewis 0**, **mitad 14 264**.
   - La invariancia general se verificó en la familia, no en Lean. El argumento analítico: con tercio y Lewis el peso esperado escala con n·q, por linealidad de la esperanza; con la Regla Mitadista escala con 1 − (1 − q)ⁿ.
   - **Consecuencia [INTERPRETACIÓN].** Quedan dos condiciones:
     - no perder con seguridad, que solo cumplen tercio+CDT y mitad+EDT-celda;
     - no dejarse mover por lo irrelevante, que cumplen tercio y Lewis.

     **Solo tercio cumple las dos.** Es una salida (a) condicional que **no** depende de Conitzer. La premisa II es la misma idea que motiva a los mitadistas (Lewis, L1). El caso particular es el argumento Technicolor de Titelbaum (2008); aquí queda verificado en toda la familia.

### 11.7 Resultados de la familia B (01:05 del 15-dic)

- La corrida corregida (run 49454055530, 8 máquinas) terminó a las 00:56; `consolidar` subió los 8 fragmentos.
- **1 943 956 variantes únicas** (2372 con simetría a↔b).
- **Agentes que nunca caen:** tercio+CDT y mitad+EDT-celda, igual que en A y como exige el teorema.
- **Caídas del resto:**

| Agente | Variantes donde cae |
|---|---:|
| tercio+EDT-celda | 1 831 142 |
| tercio+EDT-sim | 1 830 978 |
| Lewis+CDT | 1 455 724 |
| Lewis+EDT-celda | 1 918 366 |
| Lewis+EDT-sim | 1 918 082 |
| mitad+CDT | 1 831 142 |
| mitad+EDT-sim | 462 |

- Los ejemplos mínimos coinciden en tamaño con los de A. Las conclusiones no cambian.
- **Paper v2:** compilado en ES y EN (10 págs.). Pendiente: la auditoría de Gemini Hydrogen (prompt en el Project, `claude/prompt-gemini-auditoria-bella-durmiente-v2.md`) y luego la publicación como v2 del registro de Zenodo.

## 12. Auditoría v2 de Gemini Hydrogen y respuesta (15-dic, 09:33–)

- **Informe:** `auditoria/2026-12-15-gemini-hydrogen-v2.md`. De 22 afirmaciones: 15 correctas, 6 dudosas y 1 incorrecta.
- **Respuesta punto por punto:** `auditoria/RESPUESTA-v2.md`. Comprobé cada observación por mi cuenta, y todas resultaron ciertas.
- **Corrección fechada a §11.4 y a los comentarios del código:** la frase "el caso general sale por dualidad lineal; no se formalizó" quedó desactualizada a las 23:40 del 14-dic. Desde entonces el caso general está probado en `Unicidad.lean` (§11.6).
- **Sabotaje de equivarianza, repetido aquí:** en el fragmento 0 de A, sin la restricción, los 9 conteos salen idénticos. La restricción solo fija el testigo.
- **Paper v2:** se distinguen los análisis pre-registrados de los exploratorios; se precisan Lewis/SSA, el alcance de EDT-sim, la explicación de Kim, el matiz de la invariancia y las salidas de planificación y no linealidad. Listo para la v2 de Zenodo.

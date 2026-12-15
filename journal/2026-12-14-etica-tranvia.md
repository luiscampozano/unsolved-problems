# Diario: ética con el método "formalizar para resolver". El problema del tranvía

- **Fecha:** 2026-12-14 (hora de Ecuador, UTC−5). Sesión 1: de 18:01 a 18:40.
- **Autor del proyecto:** Ing. Luis Campozano, MBA (ORCID 0009-0008-4424-9090)
- **Sesión 1:** Claude (Opus 5.5). Disección, revisión de literatura, recomendación y hoja de ruta. **No se ha formalizado nada todavía.**
- **Carpeta:** `problems/ethics-trolley/`. Por ahora solo tiene el README.
- **Método y formato:** los de la Bella Durmiente (`problems/philosophy-sleeping-beauty/`, DOI 10.5281/zenodo.25214696), sobre todo el mapa de choques mínimos y posiciones coherentes, y los de Newcomb (DOI 10.5281/zenodo.25215091). Solo los leí; no los toqué.

> Marcas usadas en este diario:
> - **[PUBLICADO]**: sale de una fuente leída en esta sesión, con su enlace o DOI (los DOI se comprobaron en Crossref);
> - **[NO LEÍDO]**: la fuente existe y su DOI está comprobado, pero no tuve acceso al texto; solo se cita su postura general;
> - **[SUPUESTO]**: es una decisión nuestra;
> - **[HIPÓTESIS]**: es lo que se espera encontrar;
> - **[NO VERIFICADO]**: es una afirmación lógica que todavía no compiló en ningún demostrador.
>
> **Neutralidad.** Este trabajo no defiende ninguna postura moral. Muestra qué implica cada una y qué le cuesta.

---

## 0. Vocabulario mínimo (con analogías de planta)

| Término | Qué significa | Analogía de planta |
|---|---|---|
| **Veredicto** | Juicio sobre un caso: "está permitido" (P) o "está prohibido" (F) hacer la acción | El dictamen del inspector: "liberar el lote" o "retener el lote" |
| **Intuición común** | El veredicto que da la mayoría de la gente sin teoría de por medio | Lo que dirían casi todos los operadores con experiencia, antes de mirar el manual |
| **Principio** | Una regla general que dice qué acciones están permitidas según rasgos del caso | Una cláusula del manual de procedimientos |
| **Rasgo del caso** | Un hecho descriptivo, por ejemplo "la muerte del uno es el medio para salvar a los cinco" | Una variable medida del lote: humedad, pH |
| **Restricción** | Un principio escrito como regla lógica que el demostrador puede comprobar | Una especificación del manual escrita como "si pH < 6, entonces retener" |
| **Choque mínimo (MUS)** | Un grupo de principios y veredictos que no pueden ser verdad a la vez, y que deja de chocar si se quita **cualquiera** de sus piezas. (MUS viene del inglés *minimal unsatisfiable subset*.) | Un juego mínimo de especificaciones contradictorias: con todas, ningún lote pasa; quitando una cualquiera, ya hay lotes que pasan |
| **Posición coherente máxima (MSS)** | Un grupo de principios y veredictos sin contradicción, al que ya no se le puede añadir nada sin que choque. (MSS: *maximal satisfiable subset*.) | El manual más completo que todavía puede cumplirse |
| **Costo de una posición** | Lo que una posición deja fuera: qué intuiciones comunes o qué principios abandona | Las especificaciones que hay que dar de baja para que el manual sea cumplible |
| **Doble efecto (DDE)** | Doctrina según la cual a veces se permite causar como efecto secundario previsto un daño que no se permitiría causar a propósito, como fin o como medio | Distinguir el residuo que se sabe que sale del proceso del residuo que se produce adrede |
| **Hacer frente a permitir (DDA)** | Doctrina según la cual matar es peor que dejar morir | No es lo mismo abrir la válvula que no cerrarla a tiempo |
| **Desviar una amenaza** | Mover un peligro que ya existe hacia menos personas, sin crear un peligro nuevo | Desviar un derrame hacia el canal con menos equipos, en vez de provocar otro derrame |
| **Usar como mero medio** | Que el daño a una persona sea justamente lo que produce el bien buscado | Usar a un operario como tapón de la fuga |

---

## 1. Disección

### 1.1 Los casos

En todos los casos, si no se actúa mueren cinco personas, y si se actúa muere una.

| Caso | Descripción breve | Origen |
|---|---|---|
| **Conductor** (*Driver*) | El conductor del tranvía sin frenos puede girar del ramal con cinco al ramal con uno | Foot 1967 [PUBLICADO, ver §2.1] |
| **Juez / Trasplante** | El juez puede condenar a un inocente para calmar a los amotinados; el cirujano puede descuartizar a un paciente sano para salvar a cinco | Foot 1967 (juez); Thomson 1976, 1985 (cirujano) |
| **Desvío** (*Switch*, *Bystander*) | Un transeúnte, no el conductor, puede mover la aguja | Thomson 1976, 1985 |
| **Puente** (*Footbridge*, *Fat Man*) | Empujar a una persona pesada desde un puente para frenar el tranvía | Thomson 1976, 1985 |
| **Lazo** (*Loop*) | El ramal lateral vuelve a la vía principal: el tranvía desviado solo se detiene porque choca con el uno. Sin él, daría la vuelta y mataría a los cinco | Thomson 1985 |
| **Lazo con piedra** | Igual que el lazo, pero lo que detiene el tranvía es una piedra detrás del uno; el uno muere por estar delante | Hauser et al. 2007 ("Oscar"); Bruers y Braeckman 2014, dilema 4 |
| **Lazo con avalancha** | El uno controla una barrera; solo cuando muere se puede provocar la avalancha que frena el tranvía | Bruers y Braeckman 2014, dilema 8 |
| **Camión** | Empujar a la vía un camión con un pasajero, que muere | Bruers y Braeckman 2014, dilema 5 (tomado de Waldmann y Dieterich 2007) |
| **Desprendimiento** (*Rockslide*) | Desviar el tranvía; al chocar con una roca, la roca rueda y mata a un transeúnte (amenaza nueva) | Bruers y Braeckman 2014, dilema 6 |
| **Plataforma** (≈ *Lazy Susan*) | Mover la plataforma donde están los cinco; al moverla, empuja a otra persona contra un cable eléctrico | Bruers y Braeckman 2014, dilema 7 (cercano a Kamm 1989) |
| **Trampilla** (*Trapdoor*) | Abrir una trampilla bajo una persona para que caiga a la vía: el mismo medio que en el puente, pero sin contacto físico | Literatura de psicología moral, por ejemplo Greene et al. 2009 [NO LEÍDO; a confirmar en F1] |
| **Tres opciones** (*Bystander's Three Options*) | El transeúnte puede (i) no hacer nada, (ii) desviar hacia el otro o (iii) desviar hacia sí mismo | Thomson 2008 [NO LEÍDO; resumen en Kolodny, apuntes de clase, ver §2.1] |

### 1.2 Los principios candidatos

En la revisión de Bruers y Braeckman (2014) hay 17 propuestas: seis algorítmicas, siete psicológicas y cuatro que los autores juzgan inválidas [PUBLICADO, p. 251, resumen]. Para el mapa propongo estos 11 principios:

| Código | Principio | Fuente que se citará | Qué mira del caso |
|---|---|---|---|
| CONS | Consecuencialismo de actos: está permitido (y aún obligado) lo que deja menos muertes | (postura de referencia; se citará un texto en F1) | Número de muertes |
| DDE | Doble efecto: prohibido causar daño como fin o como medio; permitido como efecto secundario si es proporcionado | Foot 1967; Quinn 1989 [NO LEÍDO] | ¿El daño es medio o fin? |
| MEDIO-A1 | No usar a nadie como mero medio (versión kantiana) | Thomson 1985 (según Bruers y Braeckman 2014, p. 256) | ¿El cuerpo de la víctima es el instrumento? |
| MEDIO-A2 | Contrafáctico: prohibido si salvar a los cinco sería imposible sin la presencia de la víctima | Thomson 1985; Parfit 2011 (según Bruers y Braeckman 2014, p. 256) | ¿Hace falta que la víctima esté ahí? |
| DDA | Deberes negativos más estrictos que los positivos: no se puede matar a uno para que no mueran cinco | Foot 1967, pp. 4–5 del PDF [PUBLICADO] | ¿Actuar mata y no actuar solo deja morir? |
| DESVÍO | Se permite desviar una amenaza existente hacia menos personas por medios que no violen derechos del uno | Thomson 1985, p. 1409 (según el archivo de `tollens`, a confirmar) | ¿Amenaza nueva o desviada? ¿El medio viola derechos? |
| MISMA-AMENAZA | Solo se permite actuar si no se introduce una amenaza nueva | Postow 1989 (según Bruers y Braeckman 2014, p. 257) | ¿Amenaza nueva? |
| DTE | Triple efecto: distingue actuar "para que" el daño ocurra de actuar "porque" ocurrirá | Kamm 2007 [NO LEÍDO] | ¿El daño es el objetivo o una condición prevista? |
| NO-IMPONER | No se puede imponer a otro un costo que uno mismo no pagaría | Thomson 2008 [NO LEÍDO; resumen en Kolodny] | ¿El agente se sacrificaría a sí mismo? |
| FUERZA | Lo que pesa es la fuerza personal o el contacto (principio descriptivo de la psicología, no normativo) | Greene et al. 2001, 2009 [NO LEÍDO] | ¿Hay contacto o fuerza directa? |
| PPH | Principio del daño permisible: el daño debe venir del bien mayor o de sus efectos | Kamm 2007 [NO LEÍDO] | Estructura causal fina |

### 1.3 Por qué sigue abierto

- **Cada principio falla en algún caso.** Lo muestra la tabla 1 de Bruers y Braeckman (2014, p. 261), hecha a mano, con ocho dilemas y tres familias de principios:
  - la del "mero medio" prohíbe actuar en el lazo, donde mucha gente lo permite;
  - la de la "misma amenaza" prohíbe actuar en el camión, el desprendimiento y la plataforma;
  - la de la "cadena causal" queda dudosa ("−(?)") en cinco de los ocho dilemas.

  Además, la doctrina de hacer frente a permitir prohíbe el desvío del transeúnte, que la mayoría aprueba [PUBLICADO como tabla manual; NO VERIFICADO por máquina].
- **La propia autora del problema cambió de opinión.** Thomson (2008) concluyó que el transeúnte **no** debe desviar el tranvía. Lo argumenta con las tres opciones: si no estarías dispuesto a sacrificarte tú, no puedes sacrificar a otro [NO LEÍDO; resumen de Kolodny].
- **Las intuiciones mismas no son tan firmes como se dice.**
  - Desvío: 89 % lo juzga permitido (Hauser et al. 2007, p. 7) y 81 % elige sacrificar en el promedio por país de Awad et al. 2020.
  - Puente: 11 % lo juzga permitido según Hauser et al. 2007 (p. 7), pero 51 % elige sacrificar según el promedio por país de Awad et al. 2020.
  - Lazo: 56 % (Hauser et al. 2007, p. 8) y 72 % (Awad et al. 2020).

  Las preguntas y las muestras son distintas, así que las cifras no se pueden comparar una a una. Pero el orden **Desvío > Lazo > Puente** se repite en los 42 países de Awad et al. 2020 [PUBLICADO]. Lo firme es el **orden**, no que el puente esté "prohibido".

### 1.4 Tipo de salida probable [HIPÓTESIS]

- **Fondo:** salida (c), como sospecha Luis. Ningún principio de la lista reproduce todas las intuiciones firmes sin pagar un costo, y cada uno paga uno distinto.
- **Matiz probable:** parte del desacuerdo será de tipo (b), pero no un hecho empírico sobre el mundo, sino **cómo se describe el caso**. El ejemplo clásico es si en el lazo el uno es un "medio": lo es según el contrafáctico (MEDIO-A2), y es discutible según la intención (DDE). Si ese rasgo cambia el mapa, el mapa lo mostrará como "depende de la descripción".

---

## 2. Revisión de literatura

### 2.1 El debate filosófico

| Obra | DOI / enlace | Estado | Qué tomamos |
|---|---|---|---|
| Foot (1967). *The Problem of Abortion and the Doctrine of the Double Effect*. *Oxford Review* 5: 5–15 | https://philarchive.org/rec/FOOTPO-2 | [PUBLICADO] leído mediante el lector web; páginas del PDF, **no** de la revista | Definición del doble efecto (p. 1 del PDF); el conductor del tranvía y el juez (p. 2); deberes negativos más estrictos que los positivos (pp. 4–5) |
| Thomson (1976). *Killing, Letting Die, and the Trolley Problem*. *The Monist* 59: 204–217 | 10.5840/monist197659224 | [NO LEÍDO] (JSTOR, de pago) | Origen del desvío del transeúnte |
| Thomson (1985). *The Trolley Problem*. *Yale Law Journal* 94: 1395–1415 | 10.2307/796133 | [NO LEÍDO] **en esta sesión**: está **gratis** en el repositorio de Yale, pero el servidor bloquea la descarga automática | Lazo, puente, su principio de desvío (p. 1409, según la cita de `tollens`, por confirmar). La guía de lectura de Gendler (Yale) ubica: conductor, p. 1395; trasplante, p. 1396; transeúnte, p. 1397 |
| Thomson (2008). *Turning the Trolley*. *Philosophy & Public Affairs* 36: 359–374 | 10.1111/j.1088-4963.2008.00144.x | [NO LEÍDO] (de pago). Resumen en los apuntes de Kolodny (Berkeley) | Las tres opciones; cambio de opinión sobre el desvío |
| Quinn (1989). *Actions, Intentions, and Consequences: The Doctrine of Double Effect*. *Philosophy & Public Affairs* 18(4): 334–351 | DOI no comprobado (Crossref solo devuelve reimpresiones) | [NO LEÍDO] | Versión del doble efecto basada en la "agencia dirigida al daño" |
| Kamm (2007). *Intricate Ethics*. Oxford UP | 10.1093/acprof:oso/9780195189698.001.0001 | [NO LEÍDO] | Triple efecto; principio del daño permisible |
| Otsuka (2008). *Double Effect, Triple Effect and the Trolley Problem: Squaring the Circle in Looping Cases*. *Utilitas* 20: 92–110 | 10.1017/S0953820807002932 | [NO LEÍDO] | El lazo frente al doble y al triple efecto |
| Bruers y Braeckman (2014). *A Review and Systematization of the Trolley Problem*. *Philosophia* 42: 251–269 | 10.1007/s11406-013-9507-5 | [PUBLICADO] leído en las pp. 251–262 | Ocho dilemas, 17 propuestas y una **tabla hecha a mano** de veredictos por principio (tabla 1, p. 261). Es la base más cercana a nuestro mapa |
| Mikhail (2011). *Elements of Moral Cognition*. Cambridge UP | 10.1017/CBO9780511780578 | [NO LEÍDO] | "Gramática moral": análisis semiformal de casos del tranvía |

### 2.2 Datos empíricos (solo para fijar qué intuición es "común")

| Estudio | DOI | Estado | Cifras |
|---|---|---|---|
| Hauser, Cushman, Young, Kang-Xing Jin y Mikhail (2007). *Mind & Language* 22: 1–21 | 10.1111/j.1468-0017.2006.00297.x | [PUBLICADO] leído en las pp. 4–8. Unas 5000 personas de 120 países, con sesgo hacia el inglés | Permisible: desvío ("Denise") 89 %; puente ("Frank") 11 % (p. 7); lazo, con el daño como medio ("Ned"), 56 %; lazo con objeto pesado, con el daño como efecto previsto ("Oscar"), 72 % (p. 8) |
| Awad, Dsouza, Shariff, Rahwan y Bonnefon (2020). *PNAS* 117: 2332–2337 | 10.1073/pnas.1911517117 | [PUBLICADO] leído en PMC7007553. Unas 70 000 personas, 42 países, 10 idiomas | Eligen sacrificar (promedio por país): desvío 81 %, lazo 72 %, puente 51 %. El orden desvío > lazo > puente se da **en todos los países** |
| Awad et al. (2018). *The Moral Machine experiment*. *Nature* 563: 59–64 | 10.1038/s41586-018-0637-6 | [NO LEÍDO] en esta sesión | Coches autónomos; no son los casos clásicos. No se usará para los veredictos |
| Greene et al. (2001). *Science* 293: 2105–2108 | 10.1126/science.1062872 | [NO LEÍDO] | Casos personales frente a impersonales (resonancia magnética funcional) |

**Regla [SUPUESTO]:** un veredicto se tratará como "intuición firme" solo si en **ambas** fuentes la mayoría va en el mismo sentido, con al menos 2/3. Así:
- desvío = P, firme;
- puente = **disputado** (11 % frente a 51 %);
- lazo = P, mayoritario pero no firme (56–72 %).

Además, el **orden** desvío ≥ lazo ≥ puente se trata como una intuición comparativa firme. Sirve para fijar qué intuición es "común", **nunca** para decidir qué es correcto.

### 2.3 Formalizaciones por máquina (búsqueda del 14-dic-2026)

| Trabajo | Qué hizo | Qué NO hizo |
|---|---|---|
| Govindarajulu y Bringsjord (2017). *IJCAI*, pp. 4722–4730. DOI 10.24963/ijcai.2017/658 [PUBLICADO] | Formaliza versiones cada vez más fuertes del doble efecto (y el triple efecto) en un cálculo de eventos deóntico-cognitivo de primer orden con modalidades, con su demostrador ShadowProver, y simula escenarios de Hauser et al. 2007 | No compara principios rivales ni busca choques mínimos; es un solo principio en una lógica propia |
| Berreby, Bourgne y Ganascia (2015, LPAR, LNCS, pp. 532–548, DOI 10.1007/978-3-662-48899-7_37; 2017, AAMAS) [PUBLICADO] | Cálculo de eventos en programación de conjuntos de respuestas (ASP): un modelo de causalidad y responsabilidad probado sobre el tranvía y el doble efecto, en un marco modular para varias teorías éticas | Sin mapa de choques ni de posiciones coherentes |
| Lindner, Bentzen y Nebel (2017). *HERA*, IROS, pp. 6991–6997. DOI 10.1109/IROS.2017.8206625 [PUBLICADO] | Librería con varios principios (utilitarismo, doble efecto, uno inspirado en Pareto) sobre modelos causales | Evalúa casos, pero no enumera conflictos entre principios e intuiciones |
| Benzmüller, Parent y van der Torre (2020). *LogiKEy*. *Artificial Intelligence* 287: 103348. DOI 10.1016/j.artint.2020.103348 [PUBLICADO] | Marco en Isabelle/HOL para lógicas deónticas y teorías normativas | No trata el tranvía (no lo encontré en lo revisado) |
| **`marcodelpin/tollens`**, archivos A0074 y A0075 (GitHub; Lean 4; hecho con ayuda de IA y no revisado por pares, según su README) [PUBLICADO como código; leído completo] | **Lo más cercano a lo nuestro.** Cinco casos (conductor, desvío, puente, trasplante y lazo) y unos 11 teoremas: el doble efecto da las intuiciones comunes; Foot da las suyas; "los números cuentan" choca con el puente; el doble efecto choca con "los números"; Thomson 1985 da desvío P, lazo P y puente F; Thomson 2008 prohíbe el desvío; y modelos coherentes. Cita páginas de Thomson 1985 | **Pares elegidos a mano, no un mapa completo.** Hay un solo valor por rasgo (por ejemplo, "el lazo es medio" = sí), sin lecturas alternativas. Sin trampilla, lazo con piedra, desprendimiento ni plataforma, y sin anclaje empírico de las intuiciones |
| **`moritzbrantner/formal-logos`**, `Ethics/Trolley.lean` (GitHub; Lean 4 + Mathlib) [PUBLICADO como código; leído el encabezado y las definiciones] | Marco tipado: cada caso es un grafo causal (desvío, puente, trasplante y lazo, más variantes con otro plan). **Varias lecturas** de "matar", "medio" e "intención" (KILLS_1/2, MEANS_1/2, INTENDS_1/2) y principios rivales definidos sobre el grafo. Declara su atribución a autores como "diferida" | No encontré teoremas de choques mínimos ni una enumeración completa. Las formulaciones son del analista, sin citas con página |
| `inventor1975/ZTL`, `Trolley.lean` | Pocos teoremas: "contar muertes" y "hacer frente a permitir" no pueden valer a la vez | Ilustrativo |

**Conclusión [PUBLICADO + interpretación]:** el problema **no** está "formalizado del todo por máquina". Sí hay trabajo previo, pequeño y reciente:
- pares de choques en Lean (`tollens`);
- un marco con varias lecturas de "medio" e "intención" (`formal-logos`);
- implementaciones de un solo principio (Govindarajulu y Bringsjord; Berreby et al.; HERA).

**No encontré** en esta búsqueda, que es acotada, un **mapa completo** de choques mínimos y posiciones coherentes entre principios e intuiciones, con citas de página, varias lecturas de los rasgos discutidos y anclaje empírico de qué intuición es "común". El paper deberá citar `tollens` y `formal-logos` como trabajo previo directo.

### 2.4 La alternativa: ética de poblaciones (Parfit; Arrhenius)

- **Parent y Benzmüller (2024)**, *Journal of Applied Non-Classical Logics* (arXiv 2308.10686) [PUBLICADO, resumen]. Mecanizan en Isabelle/HOL la lógica deóntica E de Åqvist y codifican la conclusión repugnante. Su formalización sugiere debilitar la transitividad en vez de abandonarla.
- **Weatherson**, `bweatherson/quarto-articles/.../ArrheniusSix` (GitHub; Lean 4; 181 líneas, sin `sorry`) [PUBLICADO como código]. Es un **contramodelo** al sexto teorema de imposibilidad de Arrhenius en sus formulaciones exactas: una axiología lexicográfica que cumple las cinco condiciones y viola solo la versión reforzada de Thomas (2016) y Thornley (2021).
- **Thornley (2021).** *Philosophical Studies* 178: 3671–3695, DOI 10.1007/s11098-021-01621-4 [PUBLICADO, resumen]. Muestra que negar la "granularidad fina finita" deja lugar a axiologías lexicográficas que escapan a los teoremas.
- **Thomas (2016),** "Reconstructing Arrhenius's impossibility theorems" (manuscrito en su web) [PUBLICADO, encabezado].
- **Lectura:** la alternativa ya tiene formalizaciones serias, incluida una de un filósofo profesional, y es más matemática. El aporte marginal sería menor que en el tranvía.

---

## 3. Recomendación

**Recomiendo el problema del tranvía** con este aporte concreto: **el primer mapa completo y verificado por máquina de choques mínimos y posiciones coherentes entre 11 principios y unos 12 casos canónicos**, al estilo de la Bella Durmiente, con tres rasgos que el trabajo previo no tiene:

1. **Completo, no elegido a mano.** Z3 enumera **todos** los choques mínimos y todas las posiciones coherentes máximas; Lean certifica cada uno. `tollens` probó unos pares; nosotros probaríamos que no hay **otros**.
2. **Sensible a la descripción.** Los rasgos discutidos se modelan con varias lecturas, cada una citada:
   - ¿el lazo usa al uno como medio?
   - ¿la trampilla es "contacto"?
   - ¿el desprendimiento es "amenaza nueva"?

   El mapa dirá qué conclusiones **no cambian** con la lectura y cuáles **dependen** de ella. Así se separa la salida (c), elegir principios, de una salida tipo (b), precisar cómo se describe el caso.
3. **Costo de cada posición.** Para cada principio, o combinación coherente, el mapa dirá qué intuiciones firmes pierde, cuáles disputadas y en qué casos. El consecuencialismo entra con su mejor versión (abogado del diablo), y su costo también se muestra: el puente y el trasplante.

**Pregunta que respondería el mapa:** ¿existe **algún** principio de la lista, o combinación, que reproduzca todas las intuiciones firmes sin contradicción? Si existe, ¿con qué lectura de los rasgos? Si no, ¿cuál es el conjunto mínimo de intuiciones que hay que abandonar?

---

## 4. Hoja de ruta (con tiempos)

Tope de cómputo: **4 máquinas a la vez** en GitHub Actions para este problema, nunca más de 16 en total entre todas las corridas.

| Fase | Qué se hace | Terminado cuando… | Sesión de Claude | Cómputo en Actions |
|---|---|---|---|---|
| **F0. Herramientas** | Proyecto Lean propio (misma Mathlib que Newcomb), Z3 y workflow `etica-tranvia.yml` con `max-parallel: 4` | La corrida trivial pasa en verde | 0,5–1 h | < 0,2 máq-h |
| **F1. Textos** | Leer Thomson 1985 (PDF de Yale que pasará Luis). Fichas de cada caso y principio con cita y página; tabla de rasgos por caso con sus lecturas alternativas | Cada celda de la tabla con su fuente o marcada [SUPUESTO] | 3–4 h | 0 |
| **F2. Pre-registro** | Congelar en el diario qué se espera y qué contaría como cada salida | Commit antes de cualquier formalización; Luis aprueba | 1 h | 0 |
| **F3. Mapa en Z3** | Enumerar todos los MUS y MSS para cada lectura de los rasgos (algoritmo MARCO o equivalente), más la tabla de costos | Lista completa, reproducible y con semilla | 3–5 h | 0,5–2 máq-h |
| **F4. Certificación en Lean** | Una prueba por choque mínimo y un modelo por posición coherente, generados por script | `lake build` verde; 0 `sorry`; `#print axioms` estándar | 6–10 h | 3–8 máq-h |
| **F5. Abogado del diablo** | Mejor versión de cada principio rival y del consecuencialismo (con lecturas más finas: Quinn, Kamm), más casos diseñados para romperlos | Cada principio con su versión fuerte en el mapa | 4–6 h | 1–2 máq-h |
| **F6. Cruce con datos** | Clasificar veredictos firmes, disputados y comparativos con Hauser 2007 y Awad 2020 | Tabla de "intuición común" con cifras y página | 1–2 h | 0 |
| **F7. Clasificación** | (a), (b) o (c), argumentado aparte de lo probado | Sección escrita | 2 h | — |
| **F8. Auditoría** | Guía y prompt para Gemini Hydrogen; respuesta | Auditoría respondida | 2–3 h | < 0,5 máq-h |
| **F9. Paper ES/EN** | lmodern, figuras vectoriales, contribuciones e IA | PDFs listos para Zenodo | 6–8 h | — |
| **Total** | | | **≈ 29–42 h** | **≈ 5–13 máq-h** |

**Atajo:** F0–F4 + F6–F9 con solo las 3 lecturas más discutidas: ≈ 22–30 h y 3–8 máq-h.

---

## 5. Recursos y qué necesito de Luis

1. **Thomson (1985), gratis**, del repositorio abierto de la Facultad de Derecho de Yale: <https://openyls.law.yale.edu/entities/publication/f07d4886-dee1-40df-a492-0c6151f292d0>. Desde aquí el servidor bloquea la descarga; basta con que lo bajes y me lo adjuntes. **Es imprescindible**: es el texto central del lazo y del principio de desvío.
2. **Opcional, si tienes acceso** (por ejemplo, por la biblioteca de la ESPOL o pidiéndoselo a los autores): Thomson 2008, Kamm 2007 (capítulos sobre el triple efecto y el daño permisible), Quinn 1989 y Otsuka 2008. Sin ellos, esas posturas se formalizan desde fuentes secundarias abiertas y se marcan como tales.
3. **Decisión:** ¿apruebas el tranvía (recomendado) o prefieres la alternativa de poblaciones?
4. **Decisión:** ¿plan completo (≈ 29–42 h) o atajo (≈ 22–30 h)?

---

## 6. Riesgos y plan alternativo

| Riesgo | Cómo lo evitamos |
|---|---|
| **Versiones de paja** (formalizar un principio de forma que falle fácil) | Cada principio con su cita y página; varias lecturas; fase de abogado del diablo con la mejor versión; auditoría de Gemini sobre la fidelidad |
| **Resultado trivial** (con rasgos binarios, el mapa es casi una tabla de verdad) | Por eso el aporte es la completitud, las lecturas alternativas y los costos, no un teorema difícil. Si el mapa sale trivial, se dirá así en el paper |
| **Trabajo ya publicado** (`tollens`, `formal-logos`) | Se citan y se comparan. Se comprueba que nuestro mapa contiene sus pares como casos particulares; si alguno no aparece, se reporta |
| **Confundir "lo que la gente opina" con "lo correcto"** | Los datos solo clasifican intuiciones en firmes, disputadas y comparativas. El mapa nunca dice cuál es correcta; dice qué cuesta cada opción |
| **Fuentes de pago** | Se marcan [NO LEÍDO] y se usan solo con fuentes secundarias abiertas, declaradas |
| **Plan alternativo** | Si F3 muestra que el mapa es trivial o que repite a `tollens`: (1) reducir el alcance a la sensibilidad a la descripción del lazo y la trampilla; o (2) pasar a la verificación por máquina de los seis teoremas de Arrhenius, citando a Weatherson y a Parent y Benzmüller |

---

## 7. Borrador de pre-registro (se congela en F2, después de leer Thomson 1985)

| # | Hipótesis [NO VERIFICADO] | Qué la confirmaría | Qué la refutaría |
|---|---|---|---|
| T-1 | Ningún principio solo de la lista reproduce a la vez desvío = P, lazo = P (mayoritario), puente = F y trasplante = F | Para cada principio, un choque mínimo que lo contiene junto con alguna de esas intuiciones | Un modelo en el que un principio solo cumpla las cuatro |
| T-2 | El desvío de Thomson 1985 junto con la misma amenaza cumple las intuiciones firmes, pero falla en la plataforma o el desprendimiento si esos casos se juzgan P | Choque mínimo con esos casos | Que no haya tal choque |
| T-3 | El veredicto del doble efecto en el lazo **depende de la lectura** de "medio" (intención frente a contrafáctico) | Dos mapas distintos según la lectura | Mapa igual con ambas lecturas |
| T-4 | El consecuencialismo es coherente con todo, salvo con puente = F y trasplante = F; su costo exacto son esas dos intuiciones | MSS del consecuencialismo sin esas dos | Otro costo |
| T-5 | Los pares de `tollens` (A0074 y A0075) aparecen todos como choques o modelos en nuestro mapa | Cruce uno a uno | Algún par ausente o contradicho |

**Qué contará como cada salida:**
- **(a)** existe una posición coherente que reproduce todas las intuiciones firmes con una lectura de los rasgos que todas las fuentes aceptan;
- **(b)** el resultado depende de un rasgo de descripción discutido (por ejemplo, si el lazo es "medio") o de cifras empíricas en conflicto (el puente: 11 % frente a 51 %);
- **(c)** hay varias posiciones coherentes máximas igual de buenas, cada una con un costo distinto e identificado.

---

## 8. Estado al cierre de la sesión 1

- **Hecho:**
  - disección (12 casos y 11 principios);
  - revisión de literatura con DOI comprobados en Crossref;
  - lectura de Foot 1967, Bruers y Braeckman 2014, Hauser et al. 2007 y Awad et al. 2020 (PMC);
  - búsqueda de formalizaciones en la literatura y en el código de GitHub (Lean, Isabelle, Coq);
  - recomendación, hoja de ruta, riesgos y borrador de pre-registro.
- **Hallazgo importante:** ya hay trabajo previo en Lean (`tollens`, `formal-logos`). El aporte debe ser el mapa **completo** con lecturas y costos, no "el primero en formalizar el tranvía".
- **Sin formalizar nada.** Sin uso de Actions ni de Oracle.
- **Siguiente paso:** Luis aprueba y adjunta el PDF de Thomson 1985; después vienen F0, F1 y F2.

---

# Sesión 2 — 14-dic-2026, desde las 18:16. Luis: "Hagamos todo el tranvía, el puente, etc todo"

Plan **completo** aprobado.

## 9. Thomson (1985) conseguido

El PDF abierto de la Facultad de Derecho de Yale se bajó por la API pública del repositorio (DSpace) y se leyó completo. Ya no hace falta que Luis lo adjunte. Pasajes clave:
- conductor y trasplante, p. 1395;
- tesis (I) de Foot, p. 1395, y (II), p. 1396;
- desvío del transeúnte, p. 1396;
- prueba contrafáctica del medio, p. 1401;
- **lazo**, pp. 1401–1402: "the agent may proceed", aunque "needs the one";
- su principio: los dos hechos, p. 1402; enunciado completo con la "exención distributiva", pp. 1407–1408;
- puente y pasamanos, pp. 1408–1409.

**Corrección:** `tollens` cita el principio en la p. 1409; el enunciado completo está en la p. 1408. La guía de Gendler ubica al transeúnte en la p. 1397; está en la p. 1396.

## 10. F0 y F1 (hechos)

- **F0:** proyecto Lean propio (`problems/ethics-trolley/lean/`, misma Mathlib que Newcomb) y workflow `etica-tranvia.yml` con `max-parallel: 4`.
- **F1:** `problems/ethics-trolley/textos/fichas.md`. Tiene 12 casos, 9 rasgos, 5 lecturas discutidas (L1–L5), 10 principios y 7 intuiciones, cada uno con cita y página. También se leyó Greene et al. (2009), abierto, para la trampilla y la fuerza personal (p. 365).

## 11. F2 — PRE-REGISTRO CONGELADO (antes de escribir el código del mapa)

Este bloque no se edita después.

**Marco:**
- 17 restricciones (10 principios y 7 intuiciones) sobre P : caso → {P, F}, con 12 casos;
- 32 lecturas (L1–L5);
- para cada lectura, todos los choques mínimos (MUS) y todas las posiciones coherentes máximas (MSS).

**Herramientas:**
- **Enumeración exhaustiva en Python** de las 4096 asignaciones, de la que salen los MSS y los MUS;
- **Z3, de forma independiente**, confirma cada MUS (insatisfacible, y satisfacible al quitar cualquier pieza) y cada MSS (satisfacible, e insatisfacible al añadir cualquier pieza);
- **Lean certifica** cada MUS con una prueba y cada MSS con un modelo.

**Lo que espero [NO VERIFICADO], hecho a mano antes de computar:**

| # | Hipótesis | Confirma | Refuta |
|---|---|---|---|
| T-1 | Ningún principio solo cumple las 7 intuiciones **en todas** las lecturas | Para cada principio, alguna lectura con un MUS {principio, intuición} | Un principio coherente con las 7 en las 32 lecturas |
| T-1b | **Sí** hay principios que cumplen las 7 en **algunas** lecturas: el doble efecto (DDE) cuando L1 = no, y el triple efecto (DTE) cuando L5 = no. La respuesta a "¿existe un principio que lo explique todo?" **depende de la lectura del lazo** | MSS que contienen DDE + las 7 (L1 = no) y DTE + las 7 (L5 = no); y MUS {DDE, I-lazo} (L1 = sí) y {DTE, I-lazo} (L5 = sí) | Otro patrón |
| T-2 | El consecuencialismo (CONS) choca exactamente con I-puente e I-trasplante, en todas las lecturas | MUS {CONS, I-puente} y {CONS, I-trasplante}, y ningún otro MUS de CONS con una sola intuición | Otro costo |
| T-3 | DDA (tesis I de Foot) y NOIMPONER (Thomson 2008) chocan con I-desvio en todas las lecturas | MUS {DDA, I-desvio} y {NOIMPONER, I-desvio} | Que no |
| T-4 | MEDIO (contrafáctico) choca con I-lazo en todas las lecturas (Thomson 1985, p. 1402) | MUS {MEDIO, I-lazo} | Que no |
| T-5 | El principio de Thomson 1985 (DESVIO) cumple las 7 intuiciones en todas las lecturas, pero choca con MEDIO (en el lazo) y con PPH cuando L3 = no | MSS con DESVIO + las 7; MUS {DESVIO, MEDIO} y {DESVIO, PPH} (L3 = no) | Que no |
| T-6 | Todos los pares de `tollens` (A0074 y A0075) que tienen equivalente en nuestro modelo aparecen como MUS o como modelos | Cruce uno a uno | Algún par contradicho |
| T-7 | L2 (trampilla) y L4 (camión) **no** cambian los MUS que contienen intuiciones, porque esos casos no tienen intuición registrada. Solo cambian choques entre principios | Comparar los mapas | Que alguna lectura de L2 o L4 cambie un MUS con intuición |

**Qué contará como cada salida** (se argumenta aparte, en F7):
- **(a)** Hay una posición coherente que reproduce las 7 intuiciones en **todas** las lecturas.
- **(b)** Reproducirlas depende de una lectura discutida (L1, L5) o de una cifra en conflicto (el puente).
- **(c)** Hay varias posiciones coherentes máximas igual de buenas, cada una con un costo identificado.

Pueden darse (b) y (c) a la vez: eso es lo que espero.

**Qué detendría el trabajo:** un desacuerdo entre la enumeración en Python, Z3 y Lean. **Todo resultado se reporta.**

## 12. Resultados de F3 y F4 (VERIFICADOS POR MÁQUINA)

**Tres codificaciones que coinciden:**
1. Python: enumeración exhaustiva de las 4096 asignaciones en cada una de las 32 lecturas.
2. Z3: escrito aparte, desde las fichas.
3. Lean 4: generado desde una tercera transcripción de las fichas (`z3/gen_lean.py`).

- **Python frente a Z3:** 0 desacuerdos (`f3_mapa.py`, `f3b_implica.py`).
- **Lean (corrida 49421095232):** ✅ **117 teoremas**, 0 `sorry`, solo los axiomas estándar (2 teoremas no usan ninguno).
- **Corridas fallidas:** la 49419906167 y la 49420467599 fallaron por la forma de las pruebas (hipótesis sin borrar; demasiadas variables en un solo `decide`), no por la lógica. Se reportan igual.
- **Informe legible:** `resultados/f3_mapa.md`.

**Hallazgos:**
1. **Hay 43 choques mínimos distintos y todos son pares.** Ninguna incoherencia necesita tres piezas. La razón es estructural: cada principio y cada intuición restringe caso por caso. La intuición comparativa I-orden **no aparece en ningún choque**: nunca es la culpable.
2. **El costo de cada postura extrema** (tabla de MSS en `f3_mapa.md`):
   - **Consecuencialismo:** su única posición coherente abandona exactamente I-puente e I-trasplante, en todas las lecturas.
   - **Thomson 2008, junto con Foot** (DDA, MEDIO, MISMA, NOIMPONER, FUERZA): abandona I-desvio, I-lazo e I-lazoPiedra.
3. **Cuatro principios IMPLICAN las 7 intuiciones**: no solo son compatibles con ellas, las fuerzan (`implica_*`):
   - **DESVIO** (Thomson 1985), en **las 32 lecturas**;
   - **DDE** (doble efecto), solo si el lazo **no** se lee como daño buscado (L1 = no);
   - **DTE** (triple efecto), solo si en el lazo **no** se actúa "para que" (L5 = no);
   - **PPH** (Kamm), solo si los casos dudosos pasan su prueba causal (L3 = sí).
4. **DDE, DTE y PPH dan los mismos veredictos en los 12 casos** cuando se cumplen sus lecturas buenas (`iguales_DDE_DTE`, `iguales_DDE_PPH`). Las tres teorías rivales son, en estos casos, **una sola** en sus resultados.
5. **DESVIO se separa de ese trío solo en casos sin datos de encuesta.** Son los **casos cruciales**:

   | Caso | DESVIO | DDE = DTE = PPH |
   |---|---|---|
   | lazo con avalancha | **P** | **F** |
   | trampilla | P si L2 = no; F si L2 = sí | F |
   | camión | F si L4 = sí; P si L4 = no | P |
   | desprendimiento | no lo decide | P |
   | plataforma | no lo decide | P |

6. **Las lecturas L2 (trampilla) y L4 (camión) no cambian ningún choque mínimo.** Solo cambian los veredictos de DESVIO en esos dos casos.

**Contra el pre-registro (§11):**

| # | Veredicto |
|---|---|
| T-1 | ❌ **Refutada.** DESVIO implica las 7 intuiciones en todas las lecturas (y MISMA y FUERZA son compatibles con las 7, aunque no las implican). **Error mío en el pre-registro:** T-1 contradecía a T-5, que predecía justamente esto para DESVIO. Se reporta tal cual. |
| T-1b | ✅ Confirmada: DDE con L1 = no y DTE con L5 = no implican las 7; MUS {DDE, I-lazo} cuando L1 = sí y {DTE, I-lazo} cuando L5 = sí. También PPH con L3 = sí, que no había previsto. |
| T-2 | ✅ Confirmada: los únicos MUS de CONS con una intuición son {CONS, I-puente} y {CONS, I-trasplante}. |
| T-3 | ✅ Confirmada, y con más costo del previsto: DDA y NOIMPONER también chocan con I-lazo e I-lazoPiedra. |
| T-4 | ✅ Confirmada: {MEDIO, I-lazo} en las 32 lecturas. |
| T-5 | ✅ en parte: DESVIO implica las 7 en todas las lecturas, y {DESVIO, MEDIO} es un choque en todas. ❌ en parte: predije {DESVIO, PPH} solo con L3 = no, pero chocan en **todas** las lecturas (testigo: el lazo con avalancha). |
| T-6 | ✅ Confirmada: los 5 choques de `tollens` con equivalente aparecen en las 32 lecturas, y sus veredictos (DDE, Thomson 1985 y Thomson 2008) coinciden con nuestras implicaciones. |
| T-7 | ✅ Confirmada, y más fuerte: L2 y L4 no cambian **ningún** MUS. |

## 13. ADENDA AL PRE-REGISTRO para F5 (abogado del diablo contra nuestra formalización), antes de computarla

**Riesgo:** que los hallazgos dependan de una celda que pusimos nosotros ([SUPUESTO]). Se cambia **una por una** cada celda [SUPUESTO] de las fichas y se recalculan cinco afirmaciones:
- **A1:** DESVIO implica las 7 en todas las lecturas.
- **A2:** DDE, DTE y PPH implican las 7 exactamente cuando L1 = no, L5 = no y L3 = sí, respectivamente.
- **A3:** todos los MUS son pares.
- **A4:** el costo de CONS es exactamente I-puente e I-trasplante.
- **A5:** DDE = DTE = PPH en sus lecturas buenas.

**Predicción [NO VERIFICADO]:**

| Celda que se invierte | Qué espero |
|---|---|
| `paraQue` en el lazo con avalancha | Rompe A5 solo para DTE |
| `cadenaOK` en la trampilla | Rompe A5 solo para PPH |
| `cadenaOK` en el trasplante | Rompe A2 para PPH (pierde I-trasplante) y rompe A5 |
| `cadenaOK` en el conductor | Rompe A2 para PPH (pierde I-conductor) y rompe A5 |
| `cadenaOK` en tres opciones | Rompe solo A5 para PPH |
| `fuerza` en el trasplante | No rompe nada de A1–A5 |
| `dispuesto`, en un caso cualquiera | No rompe nada de A1–A5 |

En todos los casos espero que A1, A3 y A4 se mantengan.

## 14. F5 — Resultado del análisis de sensibilidad

`z3/f5_sensibilidad.py` → `resultados/f5_sensibilidad.md`. **Las 7 predicciones de §13 se cumplieron todas:**

| Celda invertida | A1 | A2 | A3 | A4 | A5 |
|---|---|---|---|---|---|
| (base) | ✅ | ✅ | ✅ | ✅ | ✅ |
| `paraQue` en el lazo con avalancha | ✅ | ✅ | ✅ | ✅ | ❌ |
| `cadenaOK` en la trampilla | ✅ | ✅ | ✅ | ✅ | ❌ |
| `cadenaOK` en el trasplante | ✅ | ❌ (PPH ya no implica las 7) | ✅ | ✅ | ❌ |
| `cadenaOK` en el conductor | ✅ | ❌ (ídem) | ✅ | ✅ | ❌ |
| `cadenaOK` en tres opciones | ✅ | ✅ | ✅ | ✅ | ❌ |
| `fuerza` en el trasplante | ✅ | ✅ | ✅ | ✅ | ✅ |
| `dispuesto` en el desvío | ✅ | ✅ | ✅ | ✅ | ✅ |

**Lectura:**
- **Robustos frente a todos los supuestos:**
  - A1: el principio de Thomson 1985 implica las 7 intuiciones;
  - A3: todos los choques son pares;
  - A4: el costo del consecuencialismo es el puente y el trasplante.
- **Frágil:** A5, que DDE = DTE = PPH dan los mismos veredictos. Depende de cómo se llenen celdas que la fuente secundaria no fija. En el paper irá **como resultado condicionado**, no como hallazgo firme.
- **A2 para PPH** depende de dos celdas [SUPUESTO] (conductor y trasplante en la prueba causal de Kamm). Hace falta leer a Kamm 2007 para fijarlas: queda como limitación.

## 15. F7 — Clasificación [INTERPRETACIÓN; se argumenta aparte de lo probado]

**Pregunta 1: ¿existe un principio que explique todos los veredictos comunes sin contradicción?**

**Sí, y no uno solo.** Con los 12 casos y las 7 intuiciones de este estudio:
- el principio de desvío de Thomson (1985) las **implica** en todas las lecturas;
- el doble efecto, el triple efecto y el daño permisible de Kamm las implican, cada uno con una lectura concreta del lazo o de los casos dudosos.

Esto contradice la imagen habitual de que "cada principio falla en algún caso". Eso pasa con los casos de la literatura (desprendimiento, plataforma, avalancha), pero **no con las intuiciones que tienen respaldo de encuesta**.

**Por qué el problema sigue abierto, según el mapa:** las intuiciones con datos **no alcanzan para elegir** entre esos principios. Hay dos motivos:
1. Tres de ellos (DDE, DTE, PPH), en sus lecturas buenas, dan veredictos idénticos en todos los casos. Este hallazgo es frágil (§14).
2. El cuarto (DESVIO) se separa del trío solo en casos **sin datos de encuesta**: el lazo con avalancha, la trampilla, el camión, el desprendimiento y la plataforma.

**Clasificación:**
- **(b) queda un hecho empírico por saber**, para la pregunta "¿qué principio reproduce las intuiciones comunes?". Hay que saber qué opina la gente en los casos cruciales (§12, hallazgo 5), sobre todo en **el lazo con avalancha**, donde DESVIO y el trío dan veredictos **opuestos** en todas las lecturas. Un estudio con esos casos decidiría cuál de los dos grupos describe la intuición común. Los datos fijarían qué es "común", **no** qué es correcto.
- **(b) también una cuestión de descripción, no de principios:** que el doble efecto o el triple efecto funcionen depende de **cómo se describa el lazo** (L1, L5). Ese es el viejo debate entre "para que" y "porque" (Kamm; Otsuka 2008; Liao, según BB14 p. 262), y el mapa lo aísla en una sola celda.
- **(c) elección entre principios igual de coherentes**, para la pregunta de fondo "¿qué principio es el correcto?". El mapa tiene 15 posiciones coherentes máximas y ninguna es contradictoria. Cada una paga un costo exacto:
  - el consecuencialismo paga el puente y el trasplante;
  - Thomson 2008 (con Foot) paga el desvío y los dos lazos;
  - la prohibición del "mero medio" paga el lazo;
  - el desvío de Thomson 1985 paga la coherencia con el doble efecto, el triple efecto, Kamm y la prohibición del medio, porque choca con todos ellos.

  Elegir entre estas posiciones es elegir qué rasgo moral importa, y eso no lo decide la lógica.

**Qué NO afirmamos:**
- No decimos qué principio es correcto.
- No formalizamos las versiones finas de Quinn (1989) ni de Kamm (2007) leyendo los originales (no leídos; se usó la fuente secundaria BB14).
- La igualdad DDE = DTE = PPH es condicional a celdas [SUPUESTO].
- Los rasgos son booleanos: una sola casilla por caso. Una descripción más fina de los casos podría separar principios que aquí coinciden.

---

# Sesión 2, parte B — Auditoría de Gemini Hydrogen (20:01) y correcciones

## 16. Auditoría recibida y ADENDA AL PRE-REGISTRO (antes de recalcular)

- **Auditoría:** `problems/ethics-trolley/auditoria/AUDITORIA-GEMINI-2026-12-14.md`.
- **Veredicto:** principios, 5 fieles, 5 dudosos y 0 infieles; rasgos, 6 fieles, 3 dudosos y 0 infieles.
- **Reproducción:** Python y Z3 reproducidos (0 desacuerdos). Lean no se pudo correr en el entorno del auditor. Sabotajes detectados.

**Correcciones que se aplican** (comprobadas en las fuentes primarias):

| # | Corrección | Base |
|---|---|---|
| C1 | **DESVIO:** se añade "amenaza nueva → F" | T85 p. 1406 (*Hospital'*: "it is plain we may not proceed") y p. 1407 ("Rights trump utilities … killing that person is not permissible"). El auditor citaba la p. 1408; los pasajes están en las pp. 1406–1407 |
| C2 | **FUERZA:** pasa a "(fuerza ∧ intención) → F" | G09 p. 364: "the effect of personal force depends entirely on intention"; p. 368: sin efecto principal de la fuerza |
| C3 | **NOIMPONER:** el conductor queda permitido (altMata → P), y con tercera opción de autosacrificio, desviar hacia otro queda prohibido aunque el agente esté dispuesto. Se añade el rasgo `terceraOpcion` (solo en `tresOpciones`) | K08 sobre Thomson 2008 [SEC]: el conductor "is required to kill the one"; en *Three Options*, (ii) es impermisible |
| C4 | **`f5_sensibilidad.py`:** se acelera con una caché de los rasgos por lectura | Recomendación del auditor; no cambia ningún resultado |

**No se acepta:**
- **`cadenaOK` en el puente con lectura alternativa.** La tabla 1 de BB14 (p. 261) marca "−(?)", pero el texto de BB14 (p. 259) aplica el principio de Kamm al puente sin duda: "PI/PH says that action is not permitted". Se mantiene en · y se cita la p. 259.

**Predicciones [NO VERIFICADO], antes de recalcular:**

| # | Qué espero |
|---|---|
| P-1 | C1: DESVIO sigue implicando las 7 en las 32 lecturas. En los casos cruciales, el desprendimiento y la plataforma pasan de "—" a **F** para DESVIO, frente a **P** del trío |
| P-2 | C2 no cambia ningún MUS ni MSS: en los 12 casos, fuerza ⇒ intención |
| P-3 | C3: NOIMPONER implica ahora además I-conductor. El conjunto de MUS y MSS (como conjuntos de nombres) no cambia |
| P-4 | Con C1–C3, el conjunto de 43 MUS y 15 MSS no cambia; solo cambian los veredictos de DESVIO y de NOIMPONER |
| P-5 | El análisis de sensibilidad da la misma tabla de A1–A5 |

## 17. Resultado de las correcciones

- **P-1 a P-5: todas confirmadas.**
  - Los 43 MUS y 15 MSS son los mismos.
  - Cambian solo los veredictos de DESVIO (desprendimiento y plataforma pasan a **F**) y de NOIMPONER (conductor pasa a **P**).
  - DESVIO sigue implicando las 7 intuiciones en las 32 lecturas.
  - La tabla A1–A5 de sensibilidad es idéntica.
- **Casos cruciales actualizados (DESVIO frente a DDE = DTE = PPH):**

  | Caso | DESVIO | DDE = DTE = PPH |
  |---|---|---|
  | lazo con avalancha | P | F |
  | trampilla | P si L2 = no; F si L2 = sí | F |
  | camión | F si L4 = sí; P si L4 = no | P |
  | **desprendimiento** | **F** | P |
  | **plataforma** | **F** | P |

- **Por qué todos los MUS son pares** (corregido con el auditor y verificado con los datos):
  - cada principio y cada intuición restringe caso por caso;
  - la única intuición que acopla casos, I-orden, nunca hace falta, porque el único principio que fuerza puente = P es CONS (que fuerza también lazo y desvío), y todo principio que fuerza lazo = P fuerza también desvío = P.
- **Respuesta completa:** `problems/ethics-trolley/auditoria/RESPUESTA-AUDITORIA.md`.

## 18. F9 — Paper en español e inglés

- **Carpeta:** `papers/etica-tranvia/`.
  - PDFs: `Campozano_2026_tranvia_mapa_verificado_ES.pdf` y `Campozano_2026_trolley_verified_map_EN.pdf`, de 7 páginas cada uno, con fuentes vectoriales lmodern (Type 1).
  - Figura: `make_figures.py`, la matriz de veredictos desde `f3b_implica.json`.
- **Ya incluye las correcciones** de la auditoría y las referencias nuevas.
- **Pendiente (otra sesión):** subirlo a Zenodo y poner el DOI en la portada. No toqué `papers/README.md`.

## 19. Ruta 1: datos existentes sobre los casos cruciales (exploratorio)

Luis (21:45): "Y porqué no se puede resolver, debemos llegar a eso". Le expliqué que la pregunta normativa no tiene salida lógica: cada una de las 15 posiciones tiene un modelo verificado en Lean, y ninguna derivación desde estas premisas puede descartarla. La pregunta descriptiva sí tiene salida empírica. Luis eligió buscar primero datos existentes.

**Resultado** (detalle en `textos/datos-casos-cruciales.md`):
- **Trampilla:** unos 41 % a favor y 59 % en contra (Barak-Corren et al. 2016). No discrimina entre las dos familias si L2 = sí.
- **Camión:** solo medias en escala de 1 a 6 (Waldmann y Dieterich 2007; Waldmann y Wiegmann 2010), más bajas que las del desvío. Se inclinan hacia DESVIO, sin dar un veredicto.
- **Lazo con avalancha, desprendimiento y plataforma:** **sin datos de encuesta**.

**Clasificación:** sigue siendo (b). La búsqueda confirma que el dato que falta no existe publicado, al menos en lo encontrado. Siguiente paso, si Luis lo aprueba: la ruta 2, una encuesta propia pre-registrada.

**Hallazgo lateral:** el extracto abierto de Kamm (2007) permitiría leer el original del triple efecto.

---

# Sesión 2, parte C — Corrección con fuentes primarias abiertas (21:51)

Luis: "Haz la corrección, necesitamos llegar más lejos sin recurrir a comprar o hacer peticiones."

## 20. Fuente nueva y ADENDA AL PRE-REGISTRO (antes de recalcular)

**Fuente:** extracto abierto "The Doctrine of Triple Effect from Chapters 1 & 4 of Intricate Ethics (2007)" (PDF en una página del MIT; URL en `textos/datos-casos-cruciales.md`). Contiene **textos primarios** de tres autores. El extracto no trae la paginación del libro, así que se cita por sección:

| Autor | Pasaje | Qué fija |
|---|---|---|
| **Kamm (2007), §IX** | "A greater good that we cause and whose expected existence is a condition of our action, but which we do not necessarily intend, may justify a lesser evil* that we must not intend but may have as a condition of action." Y: "In the Loop Case, I act because the hitting of the one will take place, not in order that it does." | La DTE desde el original. **L5 = no, según Kamm** |
| **Kamm (2007), §II** | La DDE(R), atribuida a Quinn: "we must not intend evil, and we also must not intend the involvement of a person without his consent when foreseeably this will lead to an evil to him". Kamm sostiene que en el lazo no se intenta golpear al uno | El doble efecto con la versión de Quinn. **L1 = no, según Kamm** |
| **Kamm (2007), cap. 4 (p. 4 del extracto; antes decía "n. 10", corregido tras la auditoría 2)** | *Lazy Susan* 1 (causa un desprendimiento que mata a un transeúnte) y *Lazy Susan* 2 (la mesa giratoria golpea a un transeúnte): "Yet it seems permissible to turn the Lazy Susan." Son contraejemplos a las dos condiciones de Thomson (1985) | `cadenaOK` = ✔ en plataforma y desprendimiento, ahora con **fuente primaria** |
| **Otsuka (2008)**, extracto | La DTE "fails … to distinguish looping cases from the Bridge Case … in both looping cases and the Bridge Case … you act in order to get the trolley to hit the one" | **L5 = sí, según Otsuka.** L5 queda como disputa entre textos primarios, Kamm frente a Otsuka |
| **Thomson (2015)**, *Addendum on the Loop*, en Kamm, *The Trolley Problem Mysteries* | "(1) The bystander may throw the switch in Bystander." "(2) The bystander may throw the switch in Loop." "(3) If you believe (1), then good sense requires you to believe (2)." Y: "I no longer think (1) is true and, a fortiori, I no longer think (2) is true, but I still think it plain that (3) is true." | Los veredictos de NOIMPONER (desvío F, lazo F) quedan con **fuente primaria**. **(3) es un principio nuevo** |

**Correcciones:**
- **C5–C7:** las citas de DTE, DDE(R), las lecturas L1 y L5, NOIMPONER y `cadenaOK` en plataforma y desprendimiento pasan de [SEC] a texto primario. Las fórmulas no cambian.
- **C8: principio nuevo SIMETRIA** (Thomson 1985, p. 1402: "we cannot really suppose that the presence or absence of that extra bit of track makes a major moral difference"; y Thomson 2015, (3)). Como restricción: **si desvío = P, entonces lazo = P**. Es el único principio que relaciona dos casos.

**Predicciones [NO VERIFICADO]**, ahora con 11 principios y 7 intuiciones:

| # | Qué espero |
|---|---|
| Q-1 | Choques nuevos de a dos: {SIMETRIA, DDE} **solo** cuando L1 = sí; {SIMETRIA, DTE} solo cuando L5 = sí; {SIMETRIA, PPH} solo cuando L3 = no |
| Q-2 | Aparece **el primer choque de a tres**, {SIMETRIA, MEDIO, I-desvio}, en las 32 lecturas. Ningún otro choque de tres o más |
| Q-3 | Los 43 choques anteriores siguen todos. Las implicaciones de los principios anteriores no cambian. DESVIO sigue implicando las 7 en las 32 lecturas |
| Q-4 | Leído así: la regla (3) de Thomson admite el doble efecto, el triple efecto y el principio de Kamm **exactamente en las mismas lecturas** en que estos reproducen las intuiciones (L1 = no, L5 = no y L3 = sí). Su coherencia queda atada a la disputa primaria Kamm–Otsuka sobre el lazo |

## 21. Resultado de C5–C8 (SIMETRIA)

- **Q-1 ✅:** choques nuevos {DDE, SIMETRIA} (exactamente cuando L1 = sí), {DTE, SIMETRIA} (L5 = sí) y {PPH, SIMETRIA} (L3 = no).
- **Q-2 ✅:** el **primer choque de a tres**, {MEDIO, SIMETRIA, I-desvio}, en las 32 lecturas. Ningún otro.
- **Q-3 ✅:** no se pierde ninguno de los 43 choques anteriores (ahora son 47 distintos y 16 posiciones coherentes). DESVIO sigue implicando las 7 en las 32 lecturas. Python frente a Z3: 0 desacuerdos.
- **Q-4 ✅** (lectura de Q-1): la regla (3) de Thomson tolera al doble efecto, al triple efecto y al principio de Kamm **exactamente** en las lecturas en que reproducen las intuiciones.
- **Sensibilidad:** A3 se redefine como "solo pares, más la tríada". Hallazgo nuevo: si el agente estuviera dispuesto a sacrificarse en el desvío, aparece una segunda tríada; A3 deja de ser robusta en ese supuesto. A1, A2, A4 y A5 quedan como antes.

## 22. "Piensa fuera de la caja" (Luis, 21:54): exploración y ADENDA AL PRE-REGISTRO

**Exploración descartada (no pre-registrada):** se buscó la postura que abandona menos compromisos con pesos variables (principios = 1; intuiciones firmes y no firmes, de 0.25 a 16). La de Thomson (1985) gana en 672 de 896 combinaciones. **No se usa como resultado:** depende de cuántos principios de cada familia hay en la lista (el doble efecto, el triple efecto y Kamm cuentan como tres).

**Criterio que sí se adopta: robustez ante la incertidumbre.** Si no se sabe quién tiene razón en las disputas primarias (Kamm frente a Otsuka sobre el lazo; los casos dudosos de Kamm), se prefiere el principio cuyo ajuste a las intuiciones **no depende** de cómo se resuelvan. Es un criterio de decisión explícito ("no apostar a una disputa abierta"), no un axioma moral.

**Hipótesis [NO VERIFICADO], antes de computar `z3/f6_resolucion.py`:**

| # | Qué espero |
|---|---|
| R-1 | Entre los 11 principios, **DESVIO es el único** que implica las 7 intuiciones con datos en **las 32 lecturas**. Cada rival que las implica (DDE, DTE, PPH) falla en al menos una lectura defendida en un texto primario (Otsuka o Hauser) |
| R-2 | Si se añaden como intuiciones las de experta de Kamm (plataforma = P y desprendimiento = P; Kamm 2007, *Lazy Susan* 1 y 2), DESVIO no las implica en **ninguna** lectura (choques {DESVIO, I-plataforma} y {DESVIO, I-desprendimiento}). El trío implica las 9 exactamente en sus lecturas favorables |
| R-3 | Con las 9 intuiciones y las lecturas de Otsuka y Hauser (L1 = sí, L5 = sí, L3 = no), **ningún principio** de los 11 las implica todas |

**Árbol de resolución que se espera** (se interpreta en §23):
- Si las intuiciones de experta en casos exóticos **no cuentan**, DESVIO es la única solución robusta.
- Si **cuentan** y Kamm tiene razón sobre el lazo, gana el trío (iguales en sus veredictos).
- Si **cuentan** y Otsuka tiene razón, ningún principio conocido sirve.

## 23. Resultado de F6 (criterio de robustez) — R-1, R-2 y R-3 confirmadas

`z3/f6_resolucion.py` (Python exhaustivo + Z3, 0 desacuerdos):

| Principio | Implica las 7 en | Implica las 9 en | Las 9 bajo Otsuka |
|---|---|---|---|
| DESVIO | **32/32** | 0 | 0 |
| DDE / DTE / PPH | 16/32 | 16/32 | 0 |
| los otros 7 | 0 | 0 | 0 |

- **R-1 ✅** DESVIO es el único principio robusto para las 7 intuiciones con datos.
- **R-2 ✅** DESVIO no implica ninguna de las dos intuiciones de experta de Kamm (*Lazy Susan*), en ninguna lectura. El trío las implica en las 32.
- **R-3 ✅** Con las 9 intuiciones y las lecturas de Otsuka, ningún principio de los 11 sirve.

**Interpretación (§15 actualizado, sigue siendo interpretación):** el problema del tranvía, **tal como está formalizado aquí**, queda reducido a dos preguntas. Toda la parte lógica está verificada:

1. **¿Cuentan las intuiciones de experta en casos exóticos** (giratoria, desprendimiento) que ningún estudio ha medido en público general? Esta pregunta es empírica y metodológica.
2. **¿Kamm u Otsuka sobre el lazo?** ¿Quien gira el tranvía hacia el lazo actúa "para que" golpee al uno, o solo "porque" lo golpeará? Esta pregunta es de filosofía de la acción y no de ética.

| (1) | (2) | Qué principio queda |
|---|---|---|
| No | cualquiera | **DESVIO** (Thomson 2008 rechaza; Bruers–Braeckman 2014 lo proponen) |
| Sí | Kamm | **el trío DDE/DTE/PPH**, que coinciden en todo |
| Sí | Otsuka | **ninguno de los 11**: haría falta un principio nuevo |

Clasificación: pasa de (c) "elección entre principios igual de coherentes" a **(b) condicional**. Lo que falta son dos hechos acotados y nombrados, no una elección libre.

Pendiente honesto: R-1 a R-3 están verificadas en Python y Z3, **todavía no en Lean**.

## 24. R-1 a R-3 llevadas a Lean (22:10)

`z3/gen_lean_robustez.py` genera `lean/Tranvia/Robustez.lean` con 21 teoremas:
- **R-1 (unicidad):** para cada uno de los 10 principios distintos de DESVIO, un contraejemplo concreto: una lectura y una asignación que cumplen el principio y violan alguna de las 7 intuciones.
- **R-3:** para cada uno de los 11 principios, un contraejemplo en cada una de las 4 lecturas de Otsuka.
- **R-1 (parte positiva) y R-2** ya estaban en Lean: `implica_DESVIO` y `veredicto_DESVIO_{plataforma,desprendimiento}_F`.

Los testigos salen de la enumeración exhaustiva y Lean los comprueba con `decide`.

## 25. ADENDA AL PRE-REGISTRO (22:25): Kamm frente a Otsuka sobre el lazo

**Idea:** no decidir quién tiene razón, sino encontrar **de qué supuesto exacto depende** la diferencia. Los dos comparten un principio, y por eso se puede comparar.

**Principio compartido (M, "mitigación"):** no se actúa "para que" ocurra un efecto cuyo único papel es evitar las malas consecuencias del propio acto.
- Otsuka 2008, caso *Six Behind One* y n. 25: "one does not do something in order to mitigate the bad consequences of the doing of that very thing".
- Kamm 2007, §III, *Party Case*: el anfitrión da la fiesta "porque" los amigos ayudarán a limpiar, no "para que" lo hagan.

**Casos de prueba**, todos de los textos primarios del extracto MIT:
- fiesta (Kamm, §III);
- seis detrás de uno (Otsuka);
- puente (ambos);
- lazo (Kamm, §II y §IX; Otsuka; Thomson 2015).

**Rasgos de cada caso.** e es el efecto en disputa (en el lazo, que el tranvía golpee al uno).
- `sirve`: sin e, la meta del agente fracasa. La meta es salvar a los cinco, como fija Otsuka en la n. 26.
- `condicion`: el agente no actuaría si creyera que e no ocurrirá.
- `consecuencia_g`: el daño que e evita, es decir, lo que pasaría con el acto pero sin e, es una consecuencia contrafáctica del acto. Eso significa que no ocurre si no se actúa, comparando con el **grano g**:
  - **grano resultado:** se compara solo quién muere;
  - **grano suceso:** se compara también cómo muere. Por ejemplo, los cinco golpeados por detrás tras el lazo no es lo mismo que golpeados de frente. Kamm, n. 13: aun si el tranvía vuelve en círculo perfecto al punto A, es "a second problem that arises from what we did".

**Criterios candidatos de "actuar para que e":**
- BEN (Anscombe y Bennett, citados y rechazados por Kamm, §III): `condicion`.
- MIT_g: `sirve ∧ ¬consecuencia_g`, para g en {resultado, suceso}.

**Veredictos textuales que cada criterio debe reproducir:**

| Caso | Veredicto | Fuente |
|---|---|---|
| fiesta | no | Kamm; Otsuka n. 25 |
| seis detrás de uno | no | Otsuka |
| puente | sí | ambos |
| lazo | no según Kamm, sí según Otsuka | — |

**Predicciones [NO VERIFICADO]:**

| # | Qué espero |
|---|---|
| K-1 | BEN contradice los veredictos **compartidos** (fiesta y seis detrás de uno): ninguno de los dos autores puede usarlo |
| K-2 | MIT con grano resultado reproduce **exactamente** a Otsuka en los 4 casos; MIT con grano suceso reproduce **exactamente** a Kamm |
| K-3 | Con 4 casos y estos rasgos, ningún otro criterio de la familia "booleano de sirve, condicion y consecuencia_g" reproduce a uno de los autores sin fijar el grano. Se comprueba enumerando las 2^(2^4) funciones booleanas de los 4 rasgos |
| K-4 | En consecuencia, en el mapa del tranvía: L1 = L5 = no (Kamm) ⇔ grano suceso, y L1 = L5 = sí (Otsuka) ⇔ grano resultado |

Si K-2 falla, la disputa no se reduce al grano y se informa así.

## 26. Resultado de F7: la disputa del lazo depende del grano de las consecuencias

`z3/f7_intencion.py`: enumeración exhaustiva de todas las funciones booleanas de los rasgos y confirmación en Z3 con una función no interpretada, con 0 desacuerdos. También `lean/Tranvia/Intencion.lean`, con 5 teoremas.

- **K-1 ✅** El criterio de Anscombe y Bennett ("actuar para que" = "condición de la acción") contradice el veredicto que **ambos** dan en la fiesta y en seis detrás de uno. Ninguno de los dos puede usarlo.
- **K-2 ✅** El principio de mitigación con grano "resultado" reproduce **exactamente** a Otsuka en los 4 casos; con grano "suceso" reproduce **exactamente** a Kamm.
- **K-3 ❌ parcialmente (se informa tal cual):**
  - A Otsuka le basta el rasgo "sirve": 4 funciones de (sirve, condición) lo reproducen sin ninguna noción de consecuencia.
  - A Kamm **ninguna** función de (sirve, condición, consecuencia por resultado) lo reproduce, porque puente y lazo quedan indistinguibles. Necesita sí o sí la consecuencia **por suceso**.
  - Por tanto, la asimetría es esta: la posición de Kamm sobre el lazo descansa en un supuesto adicional y explícito, que el daño evitado se individúa por *cómo* ocurre y no solo por *a quién* le ocurre. La de Otsuka no lo necesita.
- **K-4 ✅** (por construcción del mapa): L1 = L5 = no ⇔ grano suceso con M; L1 = L5 = sí ⇔ "sirve" basta.

**Interpretación (no verificada):** el problema del tranvía, en este modelo, queda reducido a:
1. si cuentan las intuiciones de experta en casos sin encuesta;
2. si las consecuencias de un acto se cuentan **por resultado** (quién muere) o **por suceso** (cómo muere).

La pregunta 2 es de metafísica de los sucesos y de teoría de la acción, no de ética. Además, ahora es asimétrica: quien defienda a Kamm carga con la prueba del grano fino.

## 27. Verificación (22:45)

La CI 49454123249 está en verde: **150 teoremas en Lean** (122 con los axiomas estándar y 28 sin ningún axioma), sin `sorry`. Incluye `Robustez.lean` (R-1 y R-3) e `Intencion.lean` (K-1 a K-3).

Dos fallos de CI previos, corregidos:
- el orden de los testigos frente a `cases`;
- la derivación de `Fintype`.

## 28. ADENDA AL PRE-REGISTRO (22:50): ¿qué grano es coherente?

**Pregunta:** el §26 deja la disputa en "resultado" frente a "suceso". Pero "suceso" admite varias finuras. Aquí se pregunta cuál es **coherente con los veredictos que los propios autores comparten**, sin decidir quién tiene razón. Hay tres granos, de más grueso a más fino:
- **resultado:** quién muere;
- **trayectoria:** quién muere y por qué recorrido de la amenaza (el tranvía o el desorden);
- **historia:** toda la historia causal, incluido que el agente actuó.

**Caso nuevo:** el **círculo perfecto** de Kamm (n. 13). Tras el desvío, el tranvía da una vuelta completa, vuelve al punto A y avanza de frente hacia los cinco. Kamm: "it is proper to see the trolley's coming back to A … as a second problem that arises from what we did". Su veredicto es el mismo que en el lazo: no se actúa "para que" golpee al uno. Otsuka no lo discute, así que no tiene veredicto textual.

**Rasgo nuevo:** `cons_hist`. Con el acto y sin el efecto, ¿la historia causal difiere de la de no actuar? Sí siempre que se actúa, porque el acto mismo está en la historia.

**Predicciones [NO VERIFICADO]:**

| # | Qué espero |
|---|---|
| G-1 | M con grano **historia** contradice el veredicto **compartido** del puente: lo declara no buscado. Además, con ese grano, M vuelve "no buscado" **todo** efecto de **todo** acto, y el doble efecto queda vacío |
| G-2 | M con grano **trayectoria** reproduce a Kamm en los 5 casos, incluido el círculo perfecto. M con grano **resultado** reproduce a Otsuka en sus 4 |
| G-3 | Entre los tres granos, el de Kamm es el **único intermedio** que funciona: ni el más grueso ni el más fino reproducen sus 5 veredictos |

**Consecuencia esperada:** la pregunta 2 se estrecha a esto: ¿la identidad de un daño depende del recorrido de la amenaza? Kamm: sí. Otsuka: no hace falta.

## 29. Resultado de F8: el grano de Kamm es el único intermedio coherente

`z3/f8_granos.py` (Python y Z3, 0 desacuerdos) y `Tranvia.Granos` en Lean. La CI 49455312477 está en verde con **155 teoremas**.

| Grano | Fiesta | Seis | Puente | Lazo | Círculo | ¿Reproduce a…? |
|---|---|---|---|---|---|---|
| resultado | no | no | sí | sí | sí | Otsuka |
| trayectoria | no | no | sí | no | no | **Kamm (los 5)** |
| historia | no | no | **no** | no | no | a nadie: contradice el puente, que ambos juzgan igual |

- **G-1 ✅** Con el grano más fino, M vuelve "no buscado" todo efecto de todo acto: el doble efecto queda vacío y el puente pasa a permitido.
- **G-2 ✅** Trayectoria reproduce a Kamm, incluido el círculo perfecto; resultado reproduce a Otsuka.
- **G-3 ✅** Para Kamm, trayectoria es el único de los tres granos que funciona (teorema `G3`, un "si y solo si").

**Interpretación (no verificada):** la pregunta 2 se estrecha una vez más. Ya no es "¿por resultado o por suceso?", sino esta: **¿el recorrido de la amenaza es parte de la identidad del daño?**
- Kamm necesita que sí, y además exactamente ese nivel: ni más grueso ni más fino.
- Otsuka necesita que no.

Para la planta: es como preguntar si una fuga es "la misma fuga" cuando el fluido llega al mismo tanque, pero por otra tubería.

## 30. Segunda auditoría de Gemini y correcciones (22:55)

El informe está en `auditoria/AUDITORIA-GEMINI-2-2026-12-14.md` y la respuesta en `auditoria/RESPUESTA-AUDITORIA-2.md`.

- Calificó como fieles 6 de 7 citas primarias y como dudosa 1 (Otsuka n. 26); ninguna infiel.
- Confirmó el pre-registro y detectó el sabotaje.

**Correcciones:**
1. **n. 26:** se verificó que, con la meta "minimizar muertes", "sirve" deja de bastar para Otsuka y M con grano resultado sigue funcionando. Hay 2 teoremas nuevos en Lean.
2. **M:** se atribuye a Otsuka, no a "ambos".
3. **G3:** el "único" se limita a los 3 granos modelados.
4. **Neutralidad:** la frase del §26 "quien defienda a Kamm carga con la prueba del grano fino" **queda retirada**. Se sustituye por "la postura de Kamm exige un supuesto adicional que la de Otsuka no necesita".
5. **Cita de *Lazy Susan*:** se corrigió la ubicación.
6. **Limitación nueva:** el criterio de robustez favorece a Thomson porque L2 y L4 no tocan casos encuestados.
7. **Referencias:** Liao 2012 y Wedgwood 2011 verificadas; FitzPatrick 2009 sin verificar, no se cita.

**Nota para la ruta empírica:** Liao et al. 2012 tiene datos de encuesta sobre el lazo, con efectos de orden. Queda pendiente revisarlos para la intuición I-lazo.

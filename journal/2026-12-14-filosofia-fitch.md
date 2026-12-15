# Diario: la paradoja de la cognoscibilidad de Fitch con el método "formalizar para resolver" (tercer problema de filosofía)

- **Fecha:** 2026-12-14 (hora de Ecuador, UTC−5).
- **Autor del proyecto:** Ing. Luis Campozano, MBA (ORCID 0009-0008-4424-9090).
- **Sesión 1:** Claude (Opus 5.5), desde las 16:30. Disección, revisión de literatura, recomendación y hoja de ruta. **No se ha formalizado nada todavía.**
- **Carpeta propuesta:** `problems/philosophy-fitch-knowability/`. Se crea cuando Luis apruebe la recomendación.
- **Método, marcas y vocabulario base:** los del diario de la Bella Durmiente (`journal/2026-12-14-filosofia-bella-durmiente.md`). También leí el de Newcomb. No toqué los archivos de ninguno de los dos.

> **Marcas** (las mismas de los otros diarios):
> - **[PUBLICADO]**: sale de una fuente leída en esta sesión, con su enlace o DOI. Todos los DOI se comprobaron hoy en Crossref.
> - **[SUPUESTO]**: es una decisión nuestra.
> - **[HIPÓTESIS]**: es lo que se espera encontrar.
> - **[NO VERIFICADO]**: es una afirmación lógica que todavía no compiló en ningún demostrador. Hoy **todas** las afirmaciones lógicas de este diario están en este estado.
> - **[NO LEÍDO COMPLETO]**: la fuente existe (DOI comprobado), pero solo leí su resumen o lo que dice de ella la *Stanford Encyclopedia of Philosophy* (SEP), porque es de pago.

---

## 0. Vocabulario adicional (con analogías de planta)

| Término | Qué es | Analogía |
|---|---|---|
| **Proposición** | Lo que una oración afirma, que puede ser verdadero o falso. Ejemplo: "el tanque 3 tiene 52 % de nivel" | Una lectura concreta del tablero de control |
| **K** (operador de conocimiento) | Kp se lee "alguien sabe (en algún momento) que p" | Que la lectura quedó registrada en la bitácora |
| **◇** (posibilidad) y **□** (necesidad) | ◇p: "es posible que p"; □p: "necesariamente p" (en toda situación posible) | ◇: "en alguna corrida posible pasa"; □: "en toda corrida posible pasa" |
| **Cognoscibilidad (KP)** | "Toda verdad se puede llegar a saber": para todo p, si p entonces ◇Kp | "Todo lo que ocurre en la planta se *podría* registrar con algún instrumento" |
| **No omnisciencia (NonO)** | "Hay alguna verdad que nadie sabe": existe p tal que p y no Kp | "Hay cosas que ocurren en la planta y que nadie ha medido" |
| **Factividad** | Kp ⊢ p: solo se puede saber lo que es verdad | La bitácora no puede registrar algo que no pasó (si fuera un registro perfecto) |
| **Distribución** | K(p ∧ q) ⊢ Kp ∧ Kq: quien sabe una conjunción sabe cada parte | Si registraste "presión alta *y* temperatura alta", registraste las dos cosas |
| **Necesitación** | Si algo se demuestra sin supuestos, es necesariamente verdad: ⊢ p entonces ⊢ □p | Una ley de conservación vale en toda corrida posible, no solo en la de hoy |
| **Oración de Moore** | "p es verdad y nadie sabe que p" (p ∧ ¬Kp). Puede ser verdadera, pero nadie puede saberla sin volverla falsa | "Hay una fuga que nadie ha detectado": en el momento en que la detectas, la frase deja de ser cierta |
| **Antirrealismo (semántico)** | La tesis de que la verdad está atada a lo que se puede verificar (Dummett, el constructivismo matemático, el positivismo lógico) | "Un valor solo cuenta como dato si existe un método de medición para obtenerlo" |
| **Lógica intuicionista** | Lógica sin el tercero excluido y sin la doble negación: "no es cierto que no-p" no basta para concluir p | Exigir la medición y no aceptar "no puede ser que no haya fuga" como prueba de que hay fuga |
| **Paraconsistente** | Lógica donde una contradicción no hace que todo se siga | Un sistema de control que tolera dos sensores contradictorios sin apagar toda la planta |
| **Anuncio público** (lógica epistémica dinámica) | Modela cómo cambia el conocimiento cuando se anuncia algo verdadero a todos | Publicar un resultado del laboratorio en el tablero: después todos lo saben y el estado de la planta "de conocimiento" cambia |
| **Cuantificar sobre proposiciones** | Decir "para toda proposición p" dentro de la lógica misma | Una regla que vale "para todo instrumento", no solo para uno concreto |

---

## 1. Disección

### 1.1 La pregunta **[PUBLICADO]**

Hay teorías serias según las cuales la verdad no puede estar más allá de todo conocimiento posible. La SEP pone como ejemplos el antirrealismo semántico de Dummett, el constructivismo matemático, el positivismo lógico, Kant y Berkeley (SEP, entrada "Fitch's Paradox of Knowability", Brogaard y Salerno, revisión sustantiva del 7-may-2025, <https://plato.stanford.edu/entries/fitch-paradox/>).

Todas comparten un principio intermedio: no "toda verdad es sabida" (eso sería absurdo), sino "toda verdad es **sabible**":

> **KP:** para toda p, si p es verdad, entonces es posible saber que p: ∀p (p → ◇Kp).

La prueba de Fitch muestra que, con reglas lógicas muy modestas, KP implica "toda verdad **es sabida**": ∀p (p → Kp). La posición intermedia colapsa en la absurda. Según la SEP, la paradoja (en la formulación de Kvanvig 2006 y de Brogaard y Salerno) es que **el antirrealismo moderado parece no poder expresarse** como una tesis más débil que el idealismo ingenuo.

### 1.2 La prueba, paso a paso **[PUBLICADO: reconstrucción de la SEP; NO VERIFICADO por máquina]**

Cuatro reglas, que la SEP llama (A)–(D):
- **(A) distribución:** K(p ∧ q) ⊢ Kp ∧ Kq;
- **(B) factividad:** Kp ⊢ p;
- **(C) necesitación:** si ⊢ p, entonces ⊢ □p;
- **(D)** □¬p ⊢ ¬◇p.

| Paso | Qué se afirma | Por qué |
|---|---|---|
| 1 | Supongamos una verdad desconocida: p ∧ ¬Kp | NonO |
| 2 | (p ∧ ¬Kp) → ◇K(p ∧ ¬Kp) | KP aplicado **a la oración de Moore** (p ∧ ¬Kp), no a p |
| 3 | ◇K(p ∧ ¬Kp) | 1 y 2 |
| 4 | Aparte, supongamos K(p ∧ ¬Kp) | Para reducir al absurdo |
| 5 | Kp ∧ K¬Kp | 4 y (A) |
| 6 | Kp ∧ ¬Kp: contradicción | 5 y (B) aplicada a K¬Kp |
| 7 | ¬K(p ∧ ¬Kp) es un teorema | 4–6, por reducción al absurdo |
| 8 | □¬K(p ∧ ¬Kp) | 7 y (C) |
| 9 | ¬◇K(p ∧ ¬Kp) | 8 y (D) |
| 10 | 3 contradice 9 | Luego KP y NonO no pueden ser verdad juntas |
| 11 | ∀p (p → Kp) | Negar NonO y pasar a la forma universal (aquí se usa lógica **clásica**) |

**Analogía de planta.** Si "todo lo que ocurre se puede registrar" vale para *cualquier* hecho, vale también para el hecho "ocurrió X y nadie lo registró". Pero ese hecho es imposible de registrar: en cuanto lo registras, deja de ser verdad que nadie lo registró. Entonces no puede haber hechos sin registrar, y todo ya está registrado.

**Origen [PUBLICADO, según la SEP]:**
- La prueba aparece como "Teorema 5" en Fitch (1963), "A logical analysis of some value concepts", *J. Symbolic Logic* 28(2):135–142, DOI [10.2307/2271594](https://doi.org/10.2307/2271594). **[NO LEÍDO COMPLETO]**: el número de página exacto del Teorema 5 está pendiente de cotejar con el texto.
- Se la sugirió un árbitro anónimo en 1945, que en 2005 se identificó como Alonzo Church. Sus informes están en Church (2009), "Referee reports on Fitch's 'A Definition of Value'", en Salerno (ed.), *New Essays on the Knowability Paradox*, OUP, pp. 13–20, DOI [10.1093/acprof:oso/9780199285495.003.0002](https://doi.org/10.1093/acprof:oso/9780199285495.003.0002) **[NO LEÍDO COMPLETO]**.
- Fitch mismo no la consideraba paradójica.
- La redescubrieron Hart y McGinn (1976, *J. Philosophical Logic* 5, DOI [10.1007/BF00248729](https://doi.org/10.1007/BF00248729)) y la leyeron como una refutación del verificacionismo.

### 1.3 Las posiciones: qué abandona cada una **[PUBLICADO: SEP, Wójcik 2026, Fan 2026; el "precio" es nuestra lectura, NO VERIFICADO]**

Wójcik (2026) agrupa las respuestas en tres familias. Le agrego una cuarta: reinterpretar los operadores.

| Familia | Salida | Quién | Qué abandona o cambia | Precio que se le reprocha |
|---|---|---|---|---|
| **1. Aceptar el resultado** | KP es falsa; no es paradoja sino "vergüenza" del antirrealismo | Hart (1979), Mackie (1980), Williamson (2000, según la SEP) | KP | El antirrealista pierde su tesis central |
| **2. Revisar la lógica** | Intuicionista: el paso 11 no vale sin la doble negación | Williamson (1982), Percival (1990), DeVidi y Solomon; Artemov y Protopopescu (IEL) | Lógica clásica (doble negación) | Queda ∀p (p → ¬¬Kp), y cuesta expresar "no somos omniscientes" (Percival) |
| | Paraconsistente: la contradicción del paso 6 no lo arrastra todo | Beall (2000), Priest (2009) | Lógica clásica (explosión) | Aceptar contradicciones verdaderas |
| | Relevante constructiva | Wansing (2002) | Lógica clásica | Una lógica mucho más compleja |
| **3. Restringir KP** | Cartesiana: KP solo para p tales que Kp no es inconsistente | Tennant (1997) | Generalidad de KP | "Ad hoc" (Hand y Kvanvig 1999); contraejemplo de Williamson (2000) |
| | Solo enunciados básicos; la verdad de los compuestos se define por inducción | Dummett (2001) | Generalidad de KP | Ídem; réplica de Brogaard y Salerno (2002) |
| | Estable: KP solo para proposiciones que no cambian de valor al descubrirlas | Artemov y Protopopescu (2013); Wójcik (2026, "localmente estable") | Generalidad de KP | Hay que justificar la "estabilidad" |
| | Restringir la **instanciación** del cuantificador proposicional (el dominio de proposiciones no está cerrado bajo conjunción) | Fan (2026) | Que toda combinación de proposiciones sea una proposición | Qué cuenta como proposición "captable" |
| **4. Reinterpretar los operadores** | Actualidad: lo sabible es "que en lo actual p" | Edgington (1985); Rabinowicz y Segerberg (1994) | La lectura simple de ◇K | Exige conocimiento "desde otro mundo" (Williamson 1987) |
| | ◇K no es "posible que se sepa", sino capacidad de saber | Fara (2010); Fuhrmann (2014) | Descomponer "sabible" en ◇ más K | Hay que dar la lógica de la capacidad |
| | Dinámica: sabible es "sabido después de algún anuncio" | van Benthem (2004); Balbiani et al. (2008); van Ditmarsch et al. (2012) | El ◇ estático | Las oraciones de Moore se vuelven falsas al anunciarlas, así que no todo es sabible así |
| | Tipos: K de distinto orden para distintas proposiciones | Linsky (2009); en contra, Paseau (2008) | Un K único | Jerarquía de tipos |
| | Falacia modal: "alguien sabe" no es rígido | Kvanvig (2006) | La sustitución dentro de ◇ | Williamson responde que confunde rigidez con indexicalidad |

### 1.4 Por qué sigue abierto **[PUBLICADO]**

- La SEP dice expresamente que **no hay consenso** sobre si la prueba falla ni dónde.
- Cada salida tiene una respuesta: un contraejemplo, una "paradoja de venganza" (una versión nueva del problema que reaparece dentro de la salida) o la acusación de ser ad hoc. Ejemplos:
  - Brogaard y Salerno (2002) arman un argumento estilo Fitch que esquiva la restricción cartesiana;
  - Florio y Murzi (2009) plantean la paradoja de la idealización contra la salida intuicionista;
  - Humberstone (1985) plantea una variante con varios agentes.
- Sigue publicándose: Wójcik (2026, *Logic and Logical Philosophy*), Fan (2026, arXiv), Heylen (2025, *Synthese*) y San (en prensa, *J. Philosophy*).

### 1.5 Tipo de salida probable **[HIPÓTESIS]**

- **Nivel 1 (la prueba en sí):** salida **(a)**, resuelta. La prueba es válida en cualquier lógica modal normal clásica con K factivo y distributivo; se espera certificarla en minutos.
- **Nivel 2 (qué hacer con ella):** salida **(c)**, como sospecha Luis. Cada salida es una elección coherente que paga un precio distinto.
- **Matiz que el computador puede añadir:** algunas salidas podrían **no** ser coherentes con lo que prometen. Por ejemplo, una restricción que en realidad no bloquea una variante de venganza. En ese caso, para esa salida, el resultado sería (a): queda descartada.

---

## 2. Revisión de literatura (fuentes verificadas)

### 2.1 Textos del debate (DOI comprobados hoy en Crossref)

| Obra | Referencia | Estado |
|---|---|---|
| Fitch 1963 | *JSL* 28:135–142, [10.2307/2271594](https://doi.org/10.2307/2271594) | NO LEÍDO COMPLETO (pago) |
| Church 2009 (informes de 1945) | Salerno (ed.), pp. 13–20, [10.1093/acprof:oso/9780199285495.003.0002](https://doi.org/10.1093/acprof:oso/9780199285495.003.0002) | NO LEÍDO COMPLETO |
| Salerno 2009, "Knowability Noir: 1945–1963" | pp. 29–48, [10.1093/acprof:oso/9780199285495.003.0004](https://doi.org/10.1093/acprof:oso/9780199285495.003.0004) | NO LEÍDO COMPLETO |
| Hart y McGinn 1976 | *J. Phil. Logic* 5, [10.1007/BF00248729](https://doi.org/10.1007/BF00248729) | NO LEÍDO COMPLETO |
| Mackie 1980 | *Analysis* 40:90–92, [10.1093/analys/40.2.90](https://doi.org/10.1093/analys/40.2.90) | NO LEÍDO COMPLETO |
| Williamson 1982, "Intuitionism disproved?" | *Analysis* 42:203–207, [10.1093/analys/42.4.203](https://doi.org/10.1093/analys/42.4.203) | NO LEÍDO COMPLETO |
| Edgington 1985 | *Mind* 94:557–568, [10.1093/mind/XCIV.376.557](https://doi.org/10.1093/mind/XCIV.376.557) | NO LEÍDO COMPLETO |
| Humberstone 1985 | *Phil. Studies* 48:401–423, [10.1007/BF01305399](https://doi.org/10.1007/BF01305399) | NO LEÍDO COMPLETO |
| Williamson 1987 | *Mind* 96:256–261, [10.1093/mind/XCVI.382.256](https://doi.org/10.1093/mind/XCVI.382.256) | NO LEÍDO COMPLETO |
| Percival 1990 | *Analysis* 50:182–187, [10.1093/analys/50.3.182](https://doi.org/10.1093/analys/50.3.182) | NO LEÍDO COMPLETO |
| Rabinowicz y Segerberg 1994 | *Topoi* 13:101–115, [10.1007/BF00763509](https://doi.org/10.1007/BF00763509) | NO LEÍDO COMPLETO |
| Tennant 1997/2002, *The Taming of the True* (cap. 8) | OUP, [10.1093/acprof:oso/9780199251605.001.0001](https://doi.org/10.1093/acprof:oso/9780199251605.001.0001) | NO LEÍDO COMPLETO |
| Williamson 2000, "Tennant on knowable truth" | *Ratio* 13:99–114, [10.1111/1467-9329.00113](https://doi.org/10.1111/1467-9329.00113) | NO LEÍDO COMPLETO |
| Beall 2000 | *AJP* 78:241–247, [10.1080/00048400012349521](https://doi.org/10.1080/00048400012349521) | NO LEÍDO COMPLETO |
| Dummett 2001, "Victor's error" | *Analysis* 61:1–2, [10.1093/analys/61.1.1](https://doi.org/10.1093/analys/61.1.1) | NO LEÍDO COMPLETO |
| Tennant 2001, réplica a Williamson | *Ratio* 14:263–280, [10.1111/1467-9329.00162](https://doi.org/10.1111/1467-9329.00162) | NO LEÍDO COMPLETO |
| Brogaard y Salerno 2002 | *Analysis* 62:143–150, [10.1093/analys/62.2.143](https://doi.org/10.1093/analys/62.2.143) | NO LEÍDO COMPLETO |
| Wansing 2002 | *J. Phil. Logic* 31:591–612, [10.1023/A:1021256513220](https://doi.org/10.1023/A:1021256513220) | NO LEÍDO COMPLETO |
| van Benthem 2004, "What one may come to know" | *Analysis* 64:95–105, [10.1093/analys/64.2.95](https://doi.org/10.1093/analys/64.2.95) | NO LEÍDO COMPLETO |
| Kvanvig 2006, *The Knowability Paradox* | OUP, [10.1093/0199282595.001.0001](https://doi.org/10.1093/0199282595.001.0001) | NO LEÍDO COMPLETO |
| Paseau 2008 | *NDJFL* 49:153–176, [10.1215/00294527-2008-005](https://doi.org/10.1215/00294527-2008-005) | NO LEÍDO COMPLETO |
| Balbiani, Baltag, van Ditmarsch et al. 2008, "'Knowable' as 'known after an announcement'" | *Rev. Symb. Logic* 1:305–334, [10.1017/S1755020308080210](https://doi.org/10.1017/S1755020308080210) | Leída la introducción (copia abierta en pure.uva.nl) |
| Salerno (ed.) 2009, *New Essays on the Knowability Paradox* | OUP, [10.1093/acprof:oso/9780199285495.001.0001](https://doi.org/10.1093/acprof:oso/9780199285495.001.0001) | NO LEÍDO COMPLETO |
| Linsky 2009 | ídem, pp. 163–180, [10.1093/acprof:oso/9780199285495.003.0012](https://doi.org/10.1093/acprof:oso/9780199285495.003.0012) | NO LEÍDO COMPLETO |
| Florio y Murzi 2009, "The paradox of idealization" | *Analysis* 69:461–469, [10.1093/analys/anp069](https://doi.org/10.1093/analys/anp069) | NO LEÍDO COMPLETO |
| Fara 2010 (en línea 2009), "Knowability and the capacity to know" | *Synthese* 173:53–73, [10.1007/s11229-009-9676-8](https://doi.org/10.1007/s11229-009-9676-8) | Leído el resumen |
| van Ditmarsch, van der Hoek e Iliev 2012, "Everything is knowable" | *Theoria* 78:93–114, [10.1111/j.1755-2567.2011.01119.x](https://doi.org/10.1111/j.1755-2567.2011.01119.x) | Leído un fragmento de la copia abierta |
| Artemov y Protopopescu 2013, "Discovering knowability" | *Synthese* 190:3349–3376, [10.1007/s11229-012-0168-x](https://doi.org/10.1007/s11229-012-0168-x) | Leído el resumen |
| Maffezioli, Naibo y Negri 2013 (teoría estructural de la prueba) | *Synthese* 190:2677–2716, [10.1007/s11229-012-0061-7](https://doi.org/10.1007/s11229-012-0061-7) | NO LEÍDO COMPLETO |
| Fuhrmann 2014, "Knowability as potential knowledge" | *Synthese* 191:1627–1648, [10.1007/s11229-013-0340-y](https://doi.org/10.1007/s11229-013-0340-y) | NO LEÍDO COMPLETO |
| Schlöder 2019, "Counterfactual knowability revisited" | *Synthese* 198:1123–1137, [10.1007/s11229-019-02087-y](https://doi.org/10.1007/s11229-019-02087-y) | Leído el resumen (acceso abierto) |
| Xu 2021, "Everything is learnable, once it is settled" | *Synthese* 199:4795–4817, [10.1007/s11229-020-03003-5](https://doi.org/10.1007/s11229-020-03003-5) | Leído el resumen |
| Liu, Fan, van Ditmarsch y Kuijer 2022, "Logics for knowability" | *LLP* 31:385–426, [10.12775/LLP.2021.018](https://doi.org/10.12775/LLP.2021.018) | Leído el resumen (acceso abierto) |
| Heylen 2025, "The dynamic approach to knowability" | *Synthese* 206, [10.1007/s11229-025-05159-4](https://doi.org/10.1007/s11229-025-05159-4) | No se pudo abrir (falló el servidor) |
| **Wójcik 2026, "Fitch's paradox in fusions of epistemic and alethic logics"** | *LLP* 35:461–497, [10.12775/LLP.2025.027](https://doi.org/10.12775/LLP.2025.027) | **Leído** (acceso abierto) |
| **Fan 2026, "Taming Fitch's and Humberstone's paradoxes"** | arXiv [2611.29149](https://arxiv.org/abs/2611.29149) (preprint) | **Leído** |
| SEP, Brogaard y Salerno, revisión 2025 | <https://plato.stanford.edu/entries/fitch-paradox/> | **Leído** |

**Lo que aportan las dos lecturas completas más recientes [PUBLICADO]:**
- **Wójcik (2026)** arma la lógica mínima de Fitch como **fusión** de una lógica epistémica (K factivo) y una alética (□ normal). Da su semántica y prueba corrección y completitud a mano:
  - con KP, cada mundo queda "epistémicamente aislado" y se deriva la omnisciencia por vía semántica, sin la oración de Moore;
  - propone la **cognoscibilidad localmente estable** (LSK), restringida a fórmulas "localmente estables" e inspirada en Artemov y Protopopescu, y da su condición de marco. La fórmula exacta de LSK, con sus operadores, se cotejará en F1: en mi lectura de hoy no la pude transcribir con seguridad.
  - **No usa computador.**
- **Fan (2026)** sostiene que Fitch (y Humberstone) dependen de un supuesto oculto: que el dominio de proposiciones está cerrado bajo conjunción.
  - Da un **contramodelo de 3 estados** donde KP vale y la omnisciencia falla, si solo se instancia el cuantificador con fórmulas "especiales" (hechas con ¬ y K).
  - **No usa computador**: los contramodelos se revisan a mano.

### 2.2 Formalizaciones por máquina (búsqueda del 14-dic-2026)

**Lo que existe [PUBLICADO]:**
1. **Ninguna entrada del Archive of Formal Proofs (Isabelle) sobre cognoscibilidad.** El tema "Logic / Philosophical aspects" del AFP, leído hoy, tiene 16 entradas: argumentos ontológicos (Gödel, Scott, Anselmo, Lowe), Gewirth, la inferencia de Boolos, mereología, la silogística de Aristóteles, metasemántica modal y regresos causales. Ninguna es sobre Fitch.
2. **Hagemeier (2021), tesis de licenciatura "Intuitionistic Epistemic Logic in Coq"** (Saarland, <https://www.ps.uni-saarland.de/~hagemeier/files/thesis.pdf>):
   - mecaniza en Coq la metateoría de la lógica epistémica intuicionista (IEL de Artemov y Protopopescu): eliminación del corte, decidibilidad y completitud;
   - en el capítulo 7 trata la paradoja de Church–Fitch y la de idealización, pero según el propio texto **la derivación de Church–Fitch y la paradoja de idealización son informales**;
   - lo único mecanizado del capítulo es el Lema 7.2: IEL deriva los tres teoremas de Percival.
   Es el antecedente más cercano y hay que citarlo.
3. **Infraestructura reutilizable de Benzmüller y colegas:**
   - la metodología LogiKEy de "inmersión semántica superficial" (*shallow semantical embedding*) de lógicas modales en la lógica de orden superior (HOL), ahora también en Lean 4 (arXiv [2609.26806](https://arxiv.org/abs/2609.26806), Gödel y Scott en Lean 4 y TPTP);
   - la automatización de la lógica de anuncios públicos (Benzmüller y Reiche, *J. Logic Comput.* 33:1243–1269, [10.1093/logcom/exac029](https://doi.org/10.1093/logcom/exac029));
   - el demostrador Leo-III con lógicas modales nativas.
   Ninguno de estos trabajos formaliza Fitch: el capítulo docente de LogiKEy de 2026 (arXiv [2610.08214](https://arxiv.org/abs/2610.08214)), leído hoy, **no** menciona cognoscibilidad.
4. **Trabajos formales hechos a mano:**
   - teoría estructural de la prueba (Maffezioli, Naibo y Negri 2013);
   - semánticas y completitud (Wójcik 2026; Liu et al. 2022; Artemov y Protopopescu 2013);
   - contramodelos (Fan 2026).

**Lo que NO encontré:**
- ninguna formalización por máquina de la prueba de Fitch, salvo como ejercicio trivial;
- ninguna comparación verificada de las salidas;
- ninguna verificación por máquina de las paradojas de venganza (Brogaard y Salerno, Florio y Murzi, Humberstone) ni de los contramodelos recientes (Wójcik, Fan).

**Límite de la búsqueda [SUPUESTO]:** busqué en la web, en el AFP, en arXiv, en Crossref y en GitHub. Podría existir un trabajo no indexado, una tesis o código suelto. Si aparece, cambia el aporte (ver riesgos).

---

## 3. Recomendación: el aporte nuevo concreto

**Propuesta:** el primer **mapa de costos verificado por máquina** de las salidas a la paradoja de Fitch.

En una sola formalización con parámetros, cada salida es una "configuración" de la misma planta:
- qué lógica se usa (clásica, intuicionista o paraconsistente);
- qué propiedades tiene K;
- cómo se lee "sabible";
- qué proposiciones admite KP.

Para cada configuración, el computador responde con un **teorema compilado** o un **contramodelo** a una batería fija de preguntas (los "desiderata"). Es una prueba de banco: todos los equipos se prueban con el mismo protocolo.

| Código | Pregunta de la batería | Por qué importa |
|---|---|---|
| D1 | ¿Se bloquea la prueba de Fitch (KP + NonO consistentes)? | Es el objetivo mínimo |
| D2 | ¿Se puede **expresar** "no somos omniscientes" y que sea verdad? | La objeción de Percival a la salida intuicionista |
| D3 | ¿KP vale para **todas** las proposiciones o solo para algunas? | La acusación de "ad hoc" |
| D4 | ¿Se conservan la factividad y la distribución de K? | El "precio epistémico" |
| D5 | ¿Se conserva la lógica clásica? | El "precio lógico" |
| D6 | ¿Sobrevive al contraejemplo de Williamson (2000) contra Tennant? | Venganza 1 |
| D7 | ¿Sobrevive al argumento de Brogaard y Salerno (2002)? | Venganza 2 |
| D8 | ¿Sobrevive a la paradoja de la idealización (Florio y Murzi 2009)? | Venganza 3 |
| D9 | ¿Sobrevive a la variante de varios agentes de Humberstone (1985)? | Venganza 4 |
| D10 | ¿Qué teoremas **nuevos** e indeseados aparecen? (por ejemplo, el "aislamiento" de Wójcik) | Lo que sí ve el computador y a mano se escapa: análogo al colapso modal de Gödel |

**Además, en el núcleo:** encontrar con el computador los **subconjuntos mínimos** de reglas (A)–(D), KP, NonO y lógica clásica que bastan para la paradoja. Esa lista es el "menú exacto" de lo que hay que abandonar: quitar al menos una pieza de cada subconjunto mínimo. Es la versión formal de la sospecha (c).

**Herramientas [SUPUESTO]:**
- **Lean 4** con una inmersión superficial de la lógica modal (mundos posibles como tipo y proposiciones como funciones a `Prop`), sin Mathlib si no hace falta, para que compile rápido. Certifica los teoremas.
- **Z3** (desde Python) para buscar **contramodelos finitos** (modelos de Kripke de pocos mundos) y los subconjuntos mínimos.
- **Isabelle/HOL con Nitpick**, como **segundo motor independiente** solo para los resultados clave. Es la lección de Oppenheimer y Zalta: un solo codificado puede tener un artefacto.

**Qué NO prometemos:** "resolver" la paradoja en el sentido de elegir la salida correcta. La elección entre salidas es filosofía y se argumenta aparte (fase F8). Lo nuevo es que **el precio de cada salida queda medido y certificado**, no solo afirmado.

---

## 4. Hoja de ruta (con tiempos)

**Tope de cómputo:** 4 máquinas a la vez para este problema (`max-parallel: 4`), con un workflow propio, `filosofia-fitch.yml`, que no comparte archivos con los de la Bella Durmiente ni Newcomb. Nunca más de 16 máquinas en total entre todas las corridas de Luis: antes de lanzar se revisa cuántas corren.

| Fase | Qué se hace | Criterio de "terminado" | Sesión de Claude | GitHub Actions |
|---|---|---|---|---|
| **F0. Herramientas** | Carpeta `problems/philosophy-fitch-knowability/`, proyecto Lean 4, Z3 en Python, workflow con `max-parallel: 4` y rechazo de `sorry`. Isabelle solo si se aprueba el segundo motor | Un archivo trivial compila en Actions | 1–2 h | ~0,5 máq-h |
| **F1. Textos y citas** | Por cada salida, el pasaje exacto que se va a formalizar (autor, obra, página). Prioridad a textos abiertos; los de pago se piden (§5) | `textos/citas.md`: salida → cita → página → fórmula prevista | 3–4 h | 0 |
| **F2. Pre-registro** | Congelar el §7 de este diario con lo de F1 | Commit con fecha anterior a F3 | 1 h | 0 |
| **F3. Núcleo** | (i) La prueba de Fitch y el Teorema 5 en Lean; (ii) Z3 halla los subconjuntos mínimos de {A, B, C, D, KP, NonO, clásica}; (iii) Lean certifica cada uno y un contramodelo para cada pieza quitada | Teoremas sin `sorry` más tabla de mínimos | 4–6 h | 1–2 máq-h |
| **F4. Salidas** | 10–12 configuraciones: Tennant, Dummett, intuicionista (con ¬¬K), paraconsistente (Beall), estable (Artemov y Protopopescu; Wójcik), instanciación restringida (Fan), actualidad (Edgington), dinámica (anuncios), tipos (Linsky) y capacidad (Fara/Fuhrmann, si se deja formalizar). Para cada una, D1 | Cada salida: teorema o contramodelo para D1 | 10–14 h | 3–6 máq-h |
| **F5. Batería D2–D10** | Correr la batería sobre cada salida, incluidas las paradojas de venganza | Matriz salida × desideratum, con cada celda enlazada a su archivo | 6–8 h | 2–4 máq-h |
| **F6. Abogado del diablo** | La **mejor versión** de cada posición rival: la réplica de Tennant (2001) a Williamson, la defensa de Kvanvig, la versión de Fan con dominio semántico y la lectura realista de Williamson ("no es paradoja"). Si una celda de F5 sale mal para una salida, se busca la formulación más caritativa y se vuelve a correr | Cada réplica formalizada y comparada | 5–7 h | 1–2 máq-h |
| **F7. Segundo motor** | Repetir en Isabelle/Nitpick los 10–15 resultados clave | Mismos veredictos en ambos motores | 3–4 h | 1–2 máq-h |
| **F8. Clasificación** (aparte) | Argumentar en prosa (a), (b) o (c), separado de lo probado | Documento que distingue "teorema" de "lectura" | 2 h | 0 |
| **F9. Revisión y auditoría** | `REVIEW.md` adversarial, `GUIA-AUDITORIA.md` con sabotajes (quitar una premisa, cambiar una cita) y `reproducir.sh` | Todo corre desde cero | 3 h | ~0,5 máq-h |
| **F10. Paper ES/EN** | Para público culto no especialista, con anexo técnico. Autor único: Luis. Contribuciones de Claude y Gemini Hydrogen en su párrafo | PDF compilado → auditoría de Gemini Hydrogen → respuesta → Zenodo (otra sesión) | 6–8 h | 0 |
| **Total** | | | **≈ 44–59 h** | **≈ 9–17 máq-h** (nunca más de 4 a la vez) |

**Versión corta posible:** F0–F3, más 5 salidas en F4 (Tennant, intuicionista, paraconsistente, Fan y dinámica), más D1–D5, F8, F9 y F10. Serían unas **28–36 h** de sesión y **4–8 máq-h**. Ya sería la primera comparación verificada.

**Cómo se cuenta el tiempo de máquina:** compilar Lean sin Mathlib toma minutos. Lo que más consume es Z3 buscando contramodelos de hasta 5–6 mundos con varios operadores, e Isabelle, cuya instalación sola son unos 10 minutos por corrida. Por eso las estimaciones son rangos.

---

## 5. Recursos y qué necesito de Luis

**Recursos:**
- GitHub Actions del repo, con 4 máquinas como máximo para este problema.
- Lean 4, Z3 e Isabelle: todos gratuitos.
- Oracle Always Free, solo si Isabelle resulta lento en Actions.
- No hace falta ningún pago.

**Lo que necesito de Luis:**
1. **Aprobar el tema y el alcance:** la versión completa (≈ 44–59 h) o la corta (≈ 28–36 h).
2. **Aprobar el segundo motor (Isabelle).** Recomiendo que sí, por la lección de Oppenheimer y Zalta.
3. **Textos de pago, si tiene acceso** (por ejemplo, por la biblioteca de la ESPOL o la UEES):
   - Fitch 1963;
   - Tennant 1997, cap. 8;
   - Kvanvig 2006;
   - el volumen de Salerno 2009 (incluye los informes de Church);
   - Williamson 1982, 1987 y 2000;
   - Edgington 1985.
   Sin ellos, F1 cita a través de la SEP y de lo que se pueda leer abierto, y lo marca como cita indirecta. Eso **debilita la fidelidad**, que es el punto frágil del método.
4. **Opcional:** si conoce a algún filósofo o lógico (por ejemplo, en la ESPOL), su lectura de `textos/citas.md` en F1 sería la mejor defensa contra formalizar una "versión de paja".

---

## 6. Riesgos y plan alternativo

| Riesgo | Qué tan probable | Qué hacemos |
|---|---|---|
| **Formalizar una versión de paja** de alguna salida | Media: muchos textos son de pago | Cita textual con página en F1; fase de abogado del diablo (F6); marcar las citas indirectas; ofrecer el `citas.md` a un filósofo |
| **Resultado trivial:** la prueba de Fitch son 10 líneas | Alta para el núcleo, baja para el mapa | El valor está en la matriz F5 y en las venganzas, no en la prueba. Si la matriz no muestra nada que no esté ya dicho a mano, se reporta tal cual: un "mapa certificado" sigue siendo nuevo, pero el paper lo dirá con honestidad |
| **Trabajo ya publicado** | Baja según la búsqueda de hoy (§2.2) | Repetir la búsqueda antes de F10; citar a Hagemeier 2021; si aparece una comparación verificada, reenfocar a las salidas que no cubra |
| **Artefacto de codificación** (como Oppenheimer y Zalta) | Media | Dos motores (Lean/Z3 e Isabelle) y sabotajes en la guía de auditoría |
| **Riesgo técnico clave:** la inmersión en HOL toma como proposición **cualquier conjunto de mundos**, y ese dominio está automáticamente cerrado bajo conjunción. La salida de Fan (2026) consiste justamente en negar esa clausura | Seguro que aparece | Para Fan hay que modelar un **dominio de proposiciones explícito** (un "marco general"). Es una decisión de diseño que se pre-registra en F2. Lo mismo vale para los cuantificadores proposicionales en general (Fine 1970, *Theoria* 36:336–346, [10.1111/j.1755-2567.1970.tb00432.x](https://doi.org/10.1111/j.1755-2567.1970.tb00432.x)) |
| **Salidas difíciles de formalizar:** capacidad (Fara) y anuncios arbitrarios (APAL) | Alta | APAL es indecidible (Balbiani et al.), así que se usará la versión con anuncios concretos o acotados. "Capacidad" se formaliza solo si se encuentra una semántica publicada; si no, se deja como "no formalizable con lo publicado" |

**Plan alternativo:**
1. Si el mapa sale trivial o ya está hecho, se reduce el paper al **núcleo y las venganzas**: la primera verificación por máquina de las paradojas de venganza y de los contramodelos de Wójcik y Fan. Es más corto, pero nuevo según la búsqueda de hoy.
2. Si todo el tema estuviera ya cubierto, de los tres temas de reemplazo que propuso Luis recomiendo **la paradoja del examen sorpresa**, por dos razones:
   - tiene la misma estructura epistémica, así que se reutilizan las herramientas;
   - su debate tiene una componente de lógica epistémica dinámica que encaja con la infraestructura existente.
   McTaggart exige primero una lógica temporal metafísica más discutible, y el sorites, elegir entre teorías de la vaguedad que ya tienen mucha formalización. **[HIPÓTESIS: no revisé hoy la literatura de esos tres.]**

---

## 7. Borrador de pre-registro (se congela en F2, después de F1)

**Qué espero [HIPÓTESIS]:**
1. **Núcleo:**
   - Lean certifica que KP + NonO es inconsistente en una lógica modal normal clásica con K factivo (A, B, C, D);
   - Z3 encuentra que **cada** una de las piezas {A, B, C, KP, NonO, doble negación clásica} es necesaria en al menos un subconjunto mínimo;
   - D por sí sola es una definición y no debería poder quitarse sin cambiar ◇.
2. **Salidas:** cada salida de F4 bloquea D1 (tiene un modelo con KP restringida + NonO), salvo quizás alguna formulación simple de la restricción cartesiana frente a Brogaard y Salerno (D7).
3. **Clasificación esperada:** (c) en el nivel de las salidas, con algunas celdas (a) negativas, es decir, alguna salida que cae ante una venganza.

**Qué contaría como cada salida:**
- **(a) resuelto:** solo una configuración pasa toda la batería D1–D9 sin perder nada que sus propios defensores consideren esencial.
- **(b) queda un hecho por saber:** la elección depende de un hecho no lógico; por ejemplo, si el dominio real de proposiciones está cerrado bajo conjunción (Fan), lo cual sería una pregunta de metafísica de las proposiciones.
- **(c) elección entre axiomas:** dos o más configuraciones pasan D1 con precios distintos e incomparables, y el mapa dice exactamente cuáles.

**Lo que no se cambiará después de ver resultados sin declararlo:**
- la lista D1–D10;
- las fórmulas de cada salida fijadas en F1.
Cualquier cambio se registra con fecha como desviación.

---

## 8. Estado al cierre de la sesión 1

- Hecho: disección, revisión de literatura (35 referencias con DOI comprobado en Crossref, más el preprint de Fan y la SEP; 3 fuentes leídas completas y varias por resumen), recomendación, hoja de ruta, riesgos y borrador de pre-registro.
- **No se formalizó nada**, como pidió Luis.
- **Pendiente de Luis:**
  - versión completa o corta;
  - el segundo motor (Isabelle);
  - si puede conseguir los textos de pago.

---

# Sesión 2 — 14-dic-2026, 17:19 a 20:19 (hora de Ecuador)

**Decisiones de Luis (17:19):**
- Versión completa.
- Segundo motor Isabelle aprobado.
- No puede conseguir ningún texto de pago. Por eso todas las citas de textos de pago quedan **[INDIRECTA]**, vía la SEP o vía otra fuente abierta.

## 9. F0 — Herramientas (hecho)

- Carpeta `problems/philosophy-fitch-knowability/`: `lean/`, `z3/`, `isabelle/`, `textos/` y `resultados/`.
- Lean 4 v4.33.1, sin Mathlib. Un archivo trivial compila en 28 s.
- Z3 5.4.1.
- Workflow `.github/workflows/filosofia-fitch.yml`:
  - `max-parallel: 4`;
  - partes lean, z3 e isabelle (la de Isabelle se salta mientras no haya teorías);
  - rechaza `sorry` y revisa los axiomas de cada teorema listado en `lean/teoremas.txt`.

## 10. F1 — Citas (hecho, con limitación)

- `textos/citas.md`: 26 fórmulas, cada una con su fuente y su marca DIRECTA o INDIRECTA.
- Directas: Artemov y Protopopescu (arXiv), Wójcik, Fan, Florio y Murzi (post-print) y Balbiani et al. (introducción).
- El resto es INDIRECTO vía la SEP. Ahí está la debilidad de fidelidad, que se declara en el paper.

## 11. F2 — PRE-REGISTRO CONGELADO (14-dic-2026, antes de cualquier formalización de fondo)

Reemplaza al borrador del §7.

### 11.1 Dos semánticas [SUPUESTO]

**S1. Kripke normal**, en Lean (inmersión superficial):
- un tipo de mundos `W`;
- una relación epistémica `Rk` y una alética `Rm`;
- Kp(w) := p vale en todo v con Rk w v;
- ◇p(w) := p vale en algún v con Rm w v;
- factividad = `Rk` reflexiva;
- KP cuantifica sobre **todas** las proposiciones `W → Prop`, el dominio pleno de HOL.

S1 es la lectura fiel a la SEP y a la fusión de Wójcik (§3).

**S2. Algebraica general**, para el menú de piezas:
- un álgebra de Boole (o de Heyting, para la salida intuicionista) con operaciones K, □ y ◇ **arbitrarias**, sin suponer que son normales;
- cada regla es una restricción:
  - (A) K(x∧y) ≤ Kx ∧ Ky;
  - (B) Kx ≤ x;
  - (C) □1 = 1;
  - (D) □¬x ≤ ¬◇x;
  - (KP) x ≤ ◇Kx para todo x;
  - (CL) el álgebra es de Boole.
- Conclusión: omnisciencia, x ≤ Kx para todo x.

Z3 busca contramodelos en álgebras finitas y Lean certifica cada contramodelo con `decide`.

### 11.2 Qué espero [HIPÓTESIS]

- **H1.** En S1 y en S2, Lean demuestra KP ⊢ omnisciencia usando lógica clásica. `#print axioms` mostrará solo los axiomas estándar de Lean.
- **H2.** **Sin lógica clásica** se demuestra x ≤ ¬¬Kx, sin `Classical.choice`. Es la observación de Williamson (SEP §3.2).
- **H3.** De la parte alética, (C) y (D) solo se usan para obtener ◇⊥ = ⊥ ("lo imposible no es posible"). Si es así, el menú real es {A, B, ◇⊥=⊥, KP, CL}: mucho menos que una lógica modal normal. Lo derivé a mano y no está verificado.
- **H4.** Cada pieza de {A, B, ◇⊥=⊥, KP, CL} es necesaria: Z3 halla un contramodelo (KP y las demás reglas se cumplen, la omnisciencia falla) al quitar cualquiera de ellas.
- **H5.** El Teorema 5 se demuestra en S1.

### 11.3 Qué contaría como cada salida en el núcleo

- **(a)**, si se cumplen H1, H4 y H5.
- Si falla H4 para alguna pieza, es decir, si alguna resulta prescindible, se reporta como **hallazgo**: la paradoja necesita menos de lo que dice la SEP.
- Si falla H1, es un error de codificación y se revisa antes de seguir.

### 11.4 Lo que queda fijo

- La batería D1–D10 del §3.
- Las fórmulas de `textos/citas.md`.

Cualquier cambio se registra con fecha como desviación.

## 12. F3 — Núcleo (hecho; compila localmente, falta confirmar en Actions)

**Archivos:**
- `lean/Fitch/Kripke.lean`: semántica S1.
- `lean/Fitch/General.lean`: semántica S2.
- `z3/menu_piezas.py`: búsqueda de Z3.
- `lean/Fitch/Contramodelos.lean`: generado por Z3 y certificado por Lean.
- `resultados/menu_piezas.json` y `resultados/axiomas.txt`.

**Resultados frente al pre-registro [VERIFICADO: Lean compila sin `sorry`; axiomas en `resultados/axiomas.txt`]:**

| Hipótesis | Resultado | Teorema |
|---|---|---|
| H1: KP ⊢ omnisciencia, con lógica clásica | **Se cumple** en S1 y en S2 (forma de la SEP con A–D) | `Kripke.fitch`, `General.fitch_sep` |
| H2: sin lógica clásica, solo p → ¬¬Kp | **Se cumple.** En S1 la prueba **no usa ningún axioma**; en S2 solo `propext` y `Quot.sound` (extensionalidad), no `Classical.choice` | `Kripke.fitch_intuicionista`, `General.fitch_intuicionista` |
| H3: de la parte alética basta ◇⊥ = ⊥ | **Se cumple.** (C) + (D) ⊢ ◇⊥ = ⊥, y {A, B, ◇⊥=⊥, KP, clásica} ⊢ omnisciencia | `CD_implica_DiaBot`, `fitch_minimo` |
| H4: cada pieza de {A, B, C, D, KP, CL} es necesaria | **Se cumple.** De los 64 subconjuntos, Z3 encuentra contramodelo en todos menos el completo. Lean certifica con `decide` los 6 contramodelos que quitan una pieza: A y B en Boole de 4 elementos; C, D y KP en Boole de 2; CL en la cadena de Heyting de 3 | `Contramodelos.cert_sin_*` |
| H5: Teorema 5 | **Se cumple, sin ningún axioma** y sin ninguna condición sobre la relación alética | `Kripke.teorema5` |

**Hallazgos que no estaban pre-registrados.** Se reportan como tales; ninguno cambia las hipótesis.

1. **KP + NonO, escrita como ∃p (p ∧ ¬Kp), es inconsistente aun sin lógica clásica** (`kp_nono_inconsistentes`, sin axiomas). Es el punto de Williamson y Percival: el intuicionista no puede decir "hay una verdad desconocida" de esa forma y tiene que decir ¬∀p (p → Kp) (SEP §3.2, línea 12). Ahora está verificado por máquina.
2. **La factividad solo se usa en una instancia:** K¬Kp ⊢ ¬Kp. Con esa factividad restringida (B⁻) la paradoja sigue (`fitch_factividad_restringida`). Por eso no sirve una salida que solo debilite la factividad para proposiciones "ordinarias": la que importa es la factividad del no-saber.
3. **Cuidado con la lectura de H4.** Los contramodelos sin C y sin D usan un ◇ "patológico": dicen que lo imposible es posible (◇⊥ = ⊤). Son válidos como prueba de independencia formal, pero no son una salida filosófica seria. La pieza alética que importa es ◇⊥ = ⊥ (H3), que ninguna lógica modal razonable abandona.

**Menú real del núcleo [interpretación, no probado]:**
- Para escapar de Fitch hay que renunciar a una de estas cuatro: distribución (A), factividad del no-saber (B⁻), cognoscibilidad irrestricta (KP) o lógica clásica (CL).
- La quinta pieza, ◇⊥ = ⊥, es prácticamente intocable.
- Las salidas de la literatura (§1.3) caen en ese menú: restringir KP (Tennant, Dummett, Fan, estable), abandonar CL (intuicionista), debilitar la explosión (paraconsistente: ataca el paso 6, que en S2 vive en B⁻ con lógica clásica) o reinterpretar K y ◇ (actualidad, dinámica, capacidad). Eso se verifica en F4.
- **Confirmación en Actions:** la corrida 49408584051 (F3) pasó lean, z3 e isabelle (esta última vacía todavía), con 3 máquinas a la vez. Las dos corridas anteriores fallaron solo en el paso de Isabelle con la carpeta vacía; ya está corregido.

## 13. F4 — Salidas, primera tanda (17:20–17:30)

Archivo: `lean/Fitch/Salidas.lean`. Todo compila sin `sorry`; los axiomas de cada teorema están en `resultados/axiomas.txt`.

| Salida | D1: ¿KP (en su forma) es compatible con NonO? | Otros resultados | Teoremas |
|---|---|---|---|
| **S-INT** (intuicionista) | **Sí**, si la no omnisciencia se escribe ¬∀p (p → Kp): la cadena de Heyting de 3 elementos cumple A, B, C, D y KP, y la omnisciencia falla. **No**, si se escribe ∃p (p ∧ ¬Kp) (§12, hallazgo 1) | **Venganza de Percival verificada:** con KP y sin lógica clásica, ¬(¬Kp ∧ ¬K¬p) (sin `Classical.choice`). **Réplica de Williamson (iv)** ¬∀p (Kp ∨ K¬p): se cumple en el mismo modelo | `percival`, `int_williamson_iv`, `Contramodelos.cert_sin_CL` |
| **S-FAN** (instanciación restringida) | **Sí.** Primera verificación por máquina del contramodelo de 3 estados de Fan (2026, §3), transcrito literalmente: en s vale KP para todo X de P y falla la omnisciencia; la oración de Moore no está en P; P está cerrado bajo complemento y K, y no bajo intersección | **Observación no pre-registrada:** en el modelo de Fan, KP vale **solo en s** y no en t ni en u (desde ellos no hay nada posible). Fan afirma la consecuencia local ("at s"), así que no es un error suyo, pero el modelo no sirve si KP se toma como axioma global. **Z3 encontró otro modelo de 3 estados** (`z3/fan_global.py`) donde KP vale **en todos los estados**, con P cerrado como exige Fan, y la omnisciencia falla. Lean lo certifica. La salida de Fan también resiste con KP global | `fan_*`, `fanG_*` |
| **S-DIN** (dinámica) | **Solo para hechos.** Todo hecho se aprende anunciándolo. Pero la cognoscibilidad dinámica **irrestricta** falla con la oración de Moore, reevaluada después de cualquier anuncio | La lectura dinámica no disuelve la paradoja: la convierte en una restricción de KP a los hechos (proposiciones cuyo valor no depende de lo que se sabe). Es la misma idea que la "estabilidad" de Artemov y Protopopescu [interpretación] | `din_*` |
| **S-EDG** (actualidad) | **Sí**, y barato: en todo marco con K factivo y ◇ serial, EKP vale para **todas** las proposiciones. Modelo con NonO de 2 mundos | El costo es filosófico, no formal: lo que se sabe en v es "lo que pasa en el mundo actual", es decir, conocimiento desde otro mundo (objeción de Williamson 1987). No se formaliza como teorema | `edg_ekp`, `edg_nono` |
| **S-CART** (Tennant), **versión aproximada** | **Sí**, con la aproximación declarada "cartesiana = Kp vale en algún mundo del modelo": si ◇ es total, TKP vale siempre. La oración de Moore nunca es cartesiana | **Pendiente:** la versión fiel ("Kp no es demostrablemente inconsistente") necesita sintaxis y demostrabilidad. Las venganzas D6 (Williamson 2000) y D7 (Brogaard y Salerno 2002) dependen de esa versión | `tennant_*` |

**Desviaciones respecto del pre-registro:**
- `z3/fan_global.py` no estaba previsto. Surgió de la observación sobre el modelo de Fan y se declara como añadido después de ver un resultado.
- La aproximación de S-CART se declara como tal.

## 14. F4 — Salidas, segunda tanda, y primeras venganzas (17:30–17:35)

**Archivos:** `lean/Fitch/Venganzas.lean`, `lean/Fitch/Estable.lean`, `lean/Fitch/Paraconsistente.lean` (generado), `z3/paraconsistente.py` y `resultados/paraconsistente.json`.

**Fórmulas de Wójcik cotejadas sobre la imagen del PDF** (pp. 481–482): (SK) □φ → ◇Kφ y (LSK) (φ ∧ ◇□φ) → ◇Kφ. La extracción de texto perdía el □. Se actualiza `textos/citas.md`.

| Resultado | Qué dice | Teorema |
|---|---|---|
| **D6: el argumento de Williamson (2000) es válido** | Si TKP se aplica a p ∧ (Kp → En) y a p ∧ (Kp → ¬En), con En rígida, no hay verdades desconocidas. Sin lógica clásica | `williamson_valido` |
| **La réplica de Tennant funciona en la versión semántica** | Si En es rígida, una de las dos conjunciones nunca es cartesiana. **Usa el tercero excluido sobre En**: es aceptable para un intuicionista si En es decidible ("n es par" lo es) | `tennant_replica` |
| **Punto de elección (c) en D6 [interpretación]** | El veredicto depende de qué significa "cartesiana": consistencia **lógica** (entonces Williamson gana, porque "n es impar" no es una contradicción lógica) o consistencia **necesaria o metafísica** (entonces gana Tennant). El computador muestra que ambos argumentos son válidos; la disputa es por la definición | — |
| **D7: Brogaard y Salerno (2002) es válido** | Con SKP (p ↔ ◇Kp) para p y para Kp, y KK (K transitivo), no hay verdades desconocidas. Kp es cartesiana si p lo es (con KK), así que la restricción de Tennant **no** bloquea este argumento: lo bloquea rechazar la mitad ◇Kp → p (SKP es más fuerte que TKP). A Dummett lo alcanza si Kp cuenta como "básico" | `brogaard_salerno`, `kp_cartesiana_si_p` |
| **S-TIP (Linsky)** | En una semántica de mundos posibles, si el nivel 0 incluye todos los conjuntos de mundos, la cognoscibilidad de nivel 1 colapsa en la omnisciencia de K₁. La salida por tipos necesita proposiciones hiperintensionales o un nivel 0 restringido, que es la salida de Fan con otro nombre [interpretación] | `tipos_colapso_extensional` |
| **S-KVA (Kvanvig)** | Rigidizar "nadie sabe" al mundo actual vuelve sabible la oración de Moore, pero saberla es trivial (se sabe en todo mundo, sin evidencia), igual que con Edgington | `kvanvig_rigidizada` |
| **S-STA (Wójcik, LSK)** | Corrección de su condición de marco (Prop. 6.1, una dirección): en todo marco que la cumple, LSK vale para toda proposición. Modelo de 2 mundos con LSK, K factivo, ◇ reflexivo y una verdad desconocida (D1). Lo que LSK excluye: una verdad desconocida no puede ser "posiblemente necesariamente desconocida" | `lsk_de_condicion`, `lsk_nono`, `lsk_moore` |
| **S-PAR (Beall), hallazgo** | En la **LP estándar de 3 valores** (y en toda cadena donde solo ⊥ es no designado), con A–D y KP, **no puede haber una verdad no contradictoria que no se sepa**: toda verdad queda al menos designadamente sabida. La causa es general y no usa A, B ni lógica clásica: KP y ◇⊥ = ⊥ implican que si Kp no vale en ningún punto, p tampoco. En cadenas de 5 o más valores con 2 o más valores no designados sí hay verdades desconocidas (Lean certifica el modelo de 5 valores). Es decir: la salida paraconsistente funciona, pero **no en la LP mínima**; necesita una lógica con más de un grado de falsedad | `kp_sin_ignorancia_total`, `cert_paraconsistente`; Z3 para el resto |

**Desviaciones:**
- La búsqueda paraconsistente recorre cadenas de 3 a 9 valores en vez de solo LP. Se decidió después de ver que LP daba "unsat" y se declara.
- Que no exista modelo en LP (para todo N con d = 1) lo dice Z3 y lo explica el teorema general `kp_sin_ignorancia_total`. No hay un certificado de Lean caso por caso.

## 15. F5 — Venganzas con agentes y matriz de costos (17:35–17:45)

**Archivos:** `lean/Fitch/Agentes.lean`, `lean/Fitch/Idealizacion.lean`, `z3/fan_humberstone.py`, `z3/idealizacion.py` y `resultados/matriz.md` (la matriz salida × pregunta).

- **D8, idealización (Florio y Murzi 2009, §3):**
  - el paso (4) y la venganza son válidos **sin lógica clásica** (`idealizacion_insabible` y `idealizacion_venganza`, sin axiomas). La salida intuicionista **no** la evita, como sostienen los autores;
  - Z3 + Lean muestran que **LSK** y **Fan** sí la bloquean: hay modelos de 3 estados con las premisas (2) y (3), q verdadera, desconocida y sabible, y la salida cumplida.
  - **Desviación declarada:** la primera búsqueda dio modelos triviales (nada posible desde 0, o P = {⊥, ⊤}). Después de verlos agregué tres condiciones de no trivialidad: ◇ serial, q desconocida y q sabible.
- **D9, Humberstone (vía Fan):**
  - el argumento es válido con lógica clásica (`humberstone`);
  - Z3 + Lean encuentran un modelo de 3 estados, al estilo de Fan, donde todo lo de P lo sabe uno de los dos agentes y en algún estado ninguno lo sabe todo (`fh_*`). Confirma lo que Fan afirma.
- **Matriz:** `resultados/matriz.md`. Cada celda remite a un teorema verificado o queda marcada NV.

**Isabelle (segundo motor):** la primera corrida falló al **descargar** Isabelle: el servidor de TUM redirige a http, puerto 80, y Actions no conectó. Ahora el workflow prueba https y dos espejos. La teoría `isabelle/Fitch_Kripke.thy` contiene:
- Fitch, el Teorema 5, Brogaard y Salerno y Williamson, demostrados;
- dos búsquedas de Nitpick que deben encontrar contramodelo (sin factividad; y Fan con KP global).

## 16. Tennant con sintaxis, versión acotada (18:05–18:15)

`z3/tennant_sintactico.py` (Python puro):
- **Qué hace:** genera todas las fórmulas con una letra p, ¬, ∧, K y ◇ hasta profundidad 3 (1.317 fórmulas). Llama "cartesiana" a φ si Kφ es satisfacible en algún modelo de ≤ 2 mundos con K reflexivo; salen 759. Después busca un modelo M con una verdad desconocida donde TKP valga para todas las cartesianas.
- **Resultado:** **hay un modelo de 3 mundos** (R_K: 0→{0}, 1→{1}, 2→{1,2}; R_□: 0→{0}, 1→{0,1}, 2→{0,2}; p = {0,2}), y lo mismo pasa con profundidad 1 y 2.
- **Robustez:**
  - Las 14 fórmulas que violan KP en M no se vuelven cartesianas aunque se busquen modelos de hasta 3 mundos.
  - Las 14 tienen la forma "(algo que implica p) ∧ ¬Kp". Lean demuestra en general que esas fórmulas nunca son cartesianas (`moore_variante_no_se_sabe`, sin axiomas).
- **Límite [declarado]:** es evidencia **acotada**, por profundidad ≤ 3, una sola letra y modelos chicos. No es una prueba de que TKP + NonO sea consistente para todas las fórmulas. Esa prueba (por ejemplo, con un modelo canónico) queda como tarea de una sesión posterior.
- **Desviación:** esta búsqueda acotada no estaba en el plan de F4. Se agrega porque la versión semántica de Tennant era solo una aproximación.

## 17. Dummett, reproducción y auditoría (18:15–18:25)

- **S-BAS (Dummett):** `z3/dummett.py` encuentra un modelo de 3 mundos donde p ↔ ◇Kp vale en todos los mundos, ◇ es serial y p es una verdad desconocida. Lean lo certifica (`dummett_basico`). En ese modelo **Kp no cumple** el bicondicional (`dummett_Kp_no_basica`): la salida se sostiene **solo si Kp no cuenta como básica**, que es justo el punto de Brogaard y Salerno. Es otra bifurcación (c).
- **`reproducir.sh`:** regenera todo (7 scripts de Z3 y Lean) y compara con git. Pasa con 66 teoremas revisados.
- **`GUIA-AUDITORIA.md`:** 15 afirmaciones (F1–F15) y **2 sabotajes probados, ambos detectados**:
  - quitar KP de la búsqueda de Z3 → Lean no certifica;
  - romper un paso de la prueba → Lean no compila.
- **`textos/clasificacion.md` (F8, borrador):** la interpretación (a), (b) o (c), separada de lo probado.

## 18. Borradores del paper e Isabelle (18:25–18:45)

- **Paper (F10, borrador):** `paper/main_es.tex` y `paper/main.tex`, 6 páginas cada uno, con PDFs de borrador. Resumen, método, resultados (núcleo, salidas, venganzas, tabla de costos), clasificación (interpretación), limitaciones, contribuciones y 23 referencias con DOI comprobado. Queda pendiente de la auditoría de Gemini.
- **Prompt de auditoría para Gemini:** guardado en el Proyecto como `claude/prompt-gemini-auditoria-fitch.md`.
- **Isabelle:**
  - las dos corridas anteriores fallaron porque `blast` y `metis` se colgaban (pasaban el límite de tiempo) en dos pasos de orden superior;
  - se reemplazaron por pasos explícitos (`rule_format` con instanciación, y `simp`);
  - la descarga desde el espejo de TUM por https ya funciona.

## 19. Corrección: el resultado acotado de Tennant era frágil (18:55–19:10)

- Al pensar en contraejemplos construí a mano la fórmula de profundidad 4 **φ = ¬K¬p ∧ ◇¬Kp**.
  - En el modelo del §16 denota solo el mundo 2, y ◇Kφ es falsa en todos los mundos: **viola TKP**.
  - φ **es cartesiana**: Kφ vale en un modelo de 2 mundos.
  - El modelo del §16 **no sirve**.
- **Búsqueda exhaustiva** (`profundidad4` en `z3/tennant_sintactico.py`):
  - de los 120 modelos de 3 mundos que pasan la profundidad 3, **ninguno** pasa todas las fórmulas de profundidad 4 (unarias de profundidad 3, y conjunciones de dos de profundidad ≤ 3);
  - para las conjunciones se usa K(α∧β) = Kα ∧ Kβ, que vale en Kripke;
  - con un pool más grande habría más fórmulas cartesianas, es decir, más exigencias, así que el resultado negativo es robusto en esa dirección.
- **Nuevo estado:** con sintaxis, D1 para Tennant queda **ABIERTO**. Queda descartado todo modelo de 3 mundos. Faltan modelos mayores, o una prueba general de consistencia o de inconsistencia. Es una pregunta precisa y quizá nueva [hipótesis: no la vi planteada así en lo leído].
- Se corrigieron la matriz, el paper (ES y EN), la guía y la clasificación. El §16 queda como historia; esta sección lo corrige.
- **Lección:** la evidencia acotada por profundidad puede romperse un nivel más arriba. A partir de aquí, toda búsqueda acotada se reporta con la profundidad en la que se probó y sin conclusiones generales.

## 20. Tennant con sintaxis: modelos de hasta 6 mundos (18:45–18:55)

- **`z3/tennant_z3.py`:** una variable de Z3 por fórmula y mundo, con TKP para todas las fórmulas cartesianas de profundidad ≤ 3 y para las unarias de profundidad 4. Las conjunciones de profundidad 4 entran por refinamiento.
  - **Resultado:** **ningún modelo de 3, 4, 5 o 6 mundos** cumple TKP hasta profundidad 4 y tiene una verdad desconocida.
  - En cada tamaño, lo que lo descarta son las conjunciones (p ∧ ¬(Kp ∧ ◇p)) y (¬Kp ∧ ¬K¬p).
- **Error encontrado y corregido en el camino:** la primera versión ponía el mismo nombre de variable a una fórmula y a su subfórmula, y daba "insatisfacible" con cualquier restricción. Lo detectó un control (profundidad ≤ 3 con 3 mundos tenía que ser satisfacible, porque Python halló 120 modelos). Se corrigió con un contador.
- **`z3/tennant_nucleo_insat.py`:** núcleos de choque de 3 instancias de TKP con 2 mundos, 6 con 3 mundos y 12 con 4 mundos.
- **Interpretación (no probada):** que el núcleo crezca con el tamaño sugiere un obstáculo de los modelos chicos, no una inconsistencia general. La pregunta "¿es TKP, leída así, compatible con verdades desconocidas?" queda **abierta**. Además, Tennant razona en una lógica no clásica, y nuestra lectura es clásica.
- Se actualizaron la matriz y el paper (ES y EN); `reproducir.sh` incluye ahora `tennant_z3.py`.

## 21. Isabelle confirma (19:10–19:35)

- La corrida **49427525979** del workflow pasó las tres partes: lean, z3 e isabelle.
- Isabelle/HOL demuestra `fitch`, `teorema5`, `brogaard_salerno` y `williamson_valido`.
- **Nitpick** halla de forma independiente:
  1. un contramodelo de 2 mundos sin factividad (la factividad es necesaria);
  2. un modelo de 3 mundos al estilo de Fan con KP global, distinto del que encontró Z3 (P con 6 de las 8 proposiciones, cerrado bajo complemento y K).
- El workflow ahora imprime los mensajes de Isabelle y **falla si Nitpick no reporta contramodelo**.
- Correcciones que hicieron falta para llegar aquí:
  - `blast` y `metis` se colgaban en pasos de orden superior; se reemplazaron por instanciación explícita;
  - el testigo del ∃ del Teorema 5 se da explícitamente;
  - la descarga de Isabelle2026 usa https con un espejo de respaldo.

## 22. Resumen de la sesión 2 (17:19–20:19, hora de Ecuador)

- **Hecho:**
  - F0–F3 completos;
  - F4: 11 de 12 salidas formalizadas; la de capacidad no, por falta de semántica abierta;
  - F5: matriz con D1–D10, con celdas NV declaradas;
  - F6: parcial, con las mejores versiones de Tennant, Williamson, Fan, la paraconsistente y la dinámica;
  - F7: Isabelle y Nitpick para los resultados clave;
  - F8: borrador de clasificación;
  - F9: `reproducir.sh` y guía con 2 sabotajes;
  - F10: borradores ES/EN.
- **Resultados nuevos:**
  - el menú exacto de 5 piezas;
  - el modelo de Fan con KP global;
  - la salida paraconsistente no funciona en la LP de 3 valores;
  - Williamson contra Tennant es una bifurcación por definición;
  - Dummett depende de que Kp no sea básica;
  - Tennant con sintaxis: abierto, sin modelos de hasta 6 mundos.
- **Cómputo:** GitHub Actions con 3 máquinas por corrida y una corrida a la vez (tope 4). Ninguna corrida cancelada por mí. Las corridas fallidas fueron por Isabelle y quedaron superadas.
- **Pendiente:**
  1. auditoría de Gemini Hydrogen (prompt en el Proyecto: `prompt-gemini-auditoria-fitch.md`) y respuesta;
  2. la pregunta abierta de Tennant (modelos infinitos, o una prueba general);
  3. celdas NV de D8 y D9 para Edgington, Kvanvig, la dinámica y la paraconsistente;
  4. la versión final del paper y su subida a Zenodo (otra sesión).

---

# Sesión 3 — 14-dic-2026, desde las 19:29 (hora de Ecuador): cierre para la auditoría

## 23. Celdas pendientes de la matriz

`lean/Fitch/Cierre.lean`:

- **D8 contra Edgington y Kvanvig: la bloquean** (`edg_idealizacion_bloqueada`). Modelo de 2 mundos:
  - q es verdad en el mundo actual y nunca se sabe;
  - (2) y (3) se cumplen;
  - "A(q ∧ nadie idealizado)" se sabe en un mundo posible **sin saber q**.
  - El primer intento de modelo violaba la premisa (2), porque q se sabía en el mundo actual. Lean lo rechazó y se corrigió el modelo.
- **D8 contra la lectura dinámica: cae**, si la premisa (2) vale también para el conocimiento después de un anuncio (`din_idealizacion`). "q ∧ nadie idealizado" es un hecho, así que se aprende anunciándolo. Es una elección de lectura y queda declarada.
- **D8 contra Tennant: cae.** La conjunción es cartesiana (`tennant_idealizacion_cartesiana`), así que TKP se le aplica, y `idealizacion_venganza` hace el resto.
- **D8 contra Dummett:** la bloquea por definición, porque la conjunción no es básica.
- **D9 (Humberstone):**
  - Se probó una versión algebraica para la salida intuicionista y la paraconsistente (`z3/humberstone_logicas.py`). Encontró "modelos" incluso en álgebras de Boole, donde Lean prueba la paradoja (`Agentes.humberstone`).
  - La razón: la versión algebraica pedía "un agente lo sabe todo **en todo el álgebra**", mientras que el teorema de Lean dice "**en cada mundo**, uno de los dos lo sabe todo". No capturaba la pregunta.
  - **Se descartó y se borró, sin usarla.** La celda se marca "no aplica" con su razón: Humberstone no usa KP y solo prueba la generalidad del diagnóstico de Fan.
- **Matriz final** (`resultados/matriz.md`): ninguna celda queda en "NV". Cada celda es un teorema verificado, un "no aplica" justificado o un "no formalizable" (capacidad).

## 24. F6 — Abogado del diablo: ¿se probó la mejor versión de cada salida que "cae"?

| Salida que cae en algo | Lo que cae | Mejor versión probada | ¿Se salva? |
|---|---|---|---|
| Intuicionista | ∃p (p ∧ ¬Kp); idealización | No omnisciencia como ¬∀ (Williamson, SEP §3.2) y réplica (iv) a Percival | Se salva D1 con ¬∀. La idealización vale **sin** lógica clásica (`idealizacion_venganza`): ninguna versión intuicionista la evita |
| Paraconsistente | No hay ignorancia en LP de 3 valores | Cadenas de 3 a 9 valores con varios grados de falsedad | Sí, desde 5 valores (`cert_paraconsistente`) |
| Cartesiana (Tennant) | Williamson (D6); Brogaard y Salerno (D7); idealización (D8) | D6: la réplica de Tennant (2001), formalizada (`tennant_replica`). D7 y D8: no se encontró en fuentes abiertas una réplica que bloquee el argumento | D6: empate por definición (c). D7 y D8: no |
| Básica (Dummett) | D7 | Kp no cuenta como básica (`dummett_Kp_no_basica`) | Sí, con esa elección (c) |
| Fan | Su propio modelo vale solo en s | Modelo con KP global (`fanG_*`) | Sí |
| Dinámica | KP irrestricta; idealización | Restricción a hechos; (2) solo para conocimiento estático | D1 sí, restringida. D8 depende de cómo se lea (2) (declarado) |
| Tipos | Colapso extensional | Nivel 0 restringido o hiperintensional | Solo convirtiéndose en la salida de Fan [interpretación] |
| Edgington y Kvanvig | Conocimiento trivial | — | El costo es filosófico, no formal (objeción de Williamson 1987, indirecta) |

**Lo que el abogado del diablo NO pudo hacer (declarado):**
- Las réplicas publicadas en textos de pago (Tennant 2010, Williamson 2009, el libro de Kvanvig) no se leyeron.
- Una versión de la salida por capacidad (Fara, Fuhrmann).
- La versión intuicionista o relevante de la restricción de Tennant (Tennant razona en lógica no clásica). Nuestra prueba con sintaxis es clásica.

## 25. Versión congelada para la auditoría (14-dic-2026, ~20:00)

- **Commit de la versión para auditoría:** `ea9e5123`.
- **Corrida del workflow 49430565592: las tres partes pasan.**
  - Lean: 69 teoremas, sin `sorry`.
  - Z3: todos los scripts.
  - Isabelle/HOL: Fitch, Teorema 5, Brogaard y Salerno, Williamson; Nitpick halla los dos contramodelos esperados.
- `reproducir.sh`, en local: "OK: todo reproduce idéntico (69 teoremas revisados, sin sorry)".
- Paper ES/EN: 7 páginas cada uno, versión para auditoría.
- Matriz final sin celdas pendientes. Una sola pregunta queda abierta a propósito: Tennant con sintaxis.
- Prompt de auditoría para Gemini Hydrogen actualizado en el Proyecto: `claude/prompt-gemini-auditoria-fitch.md`.
- **Siguiente paso (Luis):**
  1. enviar a Gemini Hydrogen;
  2. con su informe en Markdown, una sesión corta para la respuesta punto por punto y la versión final;
  3. la subida a Zenodo la hace otra sesión.

## 26. Auditoría de Gemini Hydrogen y respuesta (14-dic-2026, ~22:00)

- **Informe** en `auditoria/2026-12-14-gemini-hydrogen.md`:
  - 15 afirmaciones correctas, 3 dudosas (F8, F9 y C2), 0 incorrectas;
  - 2 sabotajes nuevos, ambos detectados;
  - 1 fallo de reproducibilidad: `tennant_z3.json` dependía del orden en que Z3 devuelve modelos.
- **Respuesta** en `auditoria/RESPUESTA.md`. Todo se corrigió o se matizó:
  - veredictos deterministas, con los detalles en `resultados/no_deterministas/`;
  - `tennant_nucleo_insat.py` agregado a `reproducir.sh`;
  - precisiones en el paper sobre "sin lógica clásica", la extensionalidad de S2, la lectura de LP y la reconstrucción de la réplica de Tennant;
  - los bordes de la clasificación (c).
- **Paper final:** `paper/Campozano_2026_Fitch_formalizada_ES.pdf` y `paper/Campozano_2026_Fitch_formalized_EN.pdf`. Se borraron los PDF de borrador.
- **Verificación:** corrida de Actions 49451561416 (commit `0ad681d5`): lean, z3 e isabelle en verde.
- **Siguiente paso:** subida a Zenodo (otra sesión).

## 27. Pre-registro: atacar los dos bordes abiertos (14-dic-2026, 22:25)

Luis pidió atacar los bordes que dejó abiertos la auditoría (C2). Este registro se escribe **antes** de formalizar en Lean. Declaración honesta: la fórmula candidata de la pregunta T1 se me ocurrió razonando, antes de escribir este registro. Lo que queda pre-registrado es qué se va a probar y qué contaría como cada desenlace.

**Texto nuevo leído (fuente abierta):** Tennant, "Is every truth knowable? Reply to Williamson", *Ratio* 14(3), 2001, p. 263 [DIRECTA]. Ahí ϕ es cartesiana si no se deriva ⊥ de Kϕ "modulo any necessarily true propositions" (teoremas). Tennant **no** dice si su propio principio (◇KC), o sus instancias, cuentan entre esas verdades necesarias. Eso da dos lecturas:
- **Lectura 1:** cartesiana = Kϕ consistente con los teoremas de la lógica base L (sin las instancias de TKP).
- **Lectura 2:** cartesiana = Kϕ consistente con **todas** las verdades necesarias de la interpretación, incluidas las instancias de TKP (definición autorreferente).

**Preguntas:**
- **T1:** ¿TKP en lectura 1, más una verdad desconocida, es inconsistente en **todos** los modelos (de cualquier tamaño, infinitos incluidos)?
- **T2:** ¿TKP en lectura 2, más una verdad desconocida, tiene algún modelo?
- **P3:** en LP y en cadenas de N valores, con la implicación leída como **material** (¬x ∨ ◇Kx designado) en vez de como orden, ¿hay verdades desconocidas, no contradictorias y contradictorias?

**Qué contaría como cada desenlace:**
- T1 sí, con prueba en Lean para modelos arbitrarios y un testigo certificado de que la fórmula es cartesiana → la lectura 1 de Tennant queda refutada: (a) negativa.
- T1 no → se buscará un modelo infinito.
- T2 sí, con modelo certificado en Lean → la lectura 2 sobrevive.
- Si T1 sí y T2 sí, el borde se cierra como una bifurcación entre dos lecturas del texto de Tennant. Se argumentará aparte si eso es (c) o si el texto obliga a una de ellas.
- P3: se reporta lo que salga de Z3 para N = 3..9, con el modelo certificado en Lean.

**Cómputo:** local más una corrida de Actions (máximo 4 máquinas).

## 28. Resultados del pre-registro §27 (14-dic-2026, ~23:00)

**T1 → sí.** `TennantSintactico.tennant_lectura1_colapso`, sin axiomas: con K factivo, TKP para p en todos los mundos y TKP para ψ = (p ∧ ¬Kp) ∨ ◇(p ∧ ¬◇Kp), no hay verdad desconocida, en modelos de cualquier tamaño. También está en Isabelle (corre en Actions).
- **Testigo de que ψ es cartesiana:** `psi_cartesiana`, un modelo de 3 mundos con K y ◇ de equivalencia, así que vale para toda lógica base de KT ⊗ K a S5 ⊗ S5.
- **Control:** `psi_en_moore`; ψ es verdadera en un mundo con una verdad desconocida.
- **Sabotaje:** mover p del mundo 1 al 0 hace fallar `decide`. Detectado.
- **Por qué funciona:** la parte θ = ◇(p ∧ ¬◇Kp) es falsa en todo modelo de TKP, pero saberla es lógicamente consistente. Así, en cualquier modelo de TKP, saber ψ equivale a saber p ∧ ¬Kp, que es imposible. Esto explica las búsquedas acotadas de §19–§20: ψ tiene profundidad 5, y no se encontró ningún modelo.
- **Diferencia con Williamson (2000):** no usa ningún hecho contingente (como En), solo la instancia de TKP para p.

**T2 → sí.** `tennant_lectura2_consistente`: dos mundos, K y ◇ totales, p solo en uno. TKP vale para toda proposición cartesiana en el sentido de la lectura 2 (`cartesiana2_iff`).
- Que "cartesiana módulo verdades del modelo" equivale a "Kq vale en algún mundo" es un argumento de corrección fuera de Lean: está escrito en `textos/clasificacion.md`.

**Clasificación (interpretación, argumentada en `textos/clasificacion.md` §3b):** el borde se cierra. La lectura 1 es (a) negativa. La lectura 2 sobrevive, pero es autorreferente, y juzgar esa circularidad es (c).

**P3.** `z3/paraconsistente_material.py`, para N = 3..9:
- **M1** (verdad no contradictoria no sabida): unsat siempre que d = 1, SAT desde d = 2 (5 valores o más). Es la misma frontera que con la implicación como orden. `LPMaterial.lp_material_sin_verdad_desconocida` lo prueba para d = 1 y cualquier N.
- **M2** (glut no sabido): SAT en todas las cadenas, LP incluida. Coincide con la propuesta de Beall.

**Verificación:** corrida de Actions 49454704957 (commit `337fc51d`): lean, z3 e isabelle en verde; Isabelle confirma `tennant_lectura1_colapso`. `reproducir.sh` local: OK con 80 teoremas.

**Siguiente paso:** segunda auditoría de Gemini, solo de F17–F19 (prompt en el Proyecto: `claude/prompt-gemini-auditoria-fitch-2.md`). La subida a Zenodo espera esa auditoría.

## 29. Pre-registro: versión intuicionista y "semilla disfrazada" contra las otras restricciones (14-dic-2026, 22:35)

Luis aprobó una sesión de ~3 horas. Se escribe antes de formalizar.

**I1. ¿Valen las dos lecturas de Tennant en semántica intuicionista?** Se usará una inmersión profunda: fórmulas con p, ⊥, ∧, ∨, →, K y ◇, forzamiento con un preorden de información (estilo Fischer Servi / Simpson) y K factivo.
- **Lectura 1:** el colapso en todo modelo intuicionista, más la cartesianidad de ψ en algún modelo intuicionista.
- **Lectura 2:** un modelo intuicionista consistente.
- Desenlace "sí" en ambas: se elimina la advertencia del paper. Desenlace "no" en alguna: se reporta como diferencia real entre la lógica clásica y la intuicionista.

**R. Patrón general.** Se escribirá en Lean el lema de la semilla disfrazada para un criterio de admisión cualquiera:
- si el criterio admite q y admite ψ = (p ∧ ¬Kp) ∨ ◇(q ∧ ¬◇Kq), no hay verdad desconocida.

Luego se revisará, salida por salida, si su criterio admite la semilla en sus modelos certificados:
- Dummett (oraciones básicas);
- Fan (dominio de proposiciones);
- Wójcik (LSK);
- la dinámica (anuncios);
- Artemov–Protopopescu (si se encuentra su criterio en una fuente abierta).

**Qué contaría como cada desenlace:**
- Si el criterio admite la semilla → la salida cae (a) negativa ante esta venganza.
- Si no la admite → queda registrado por qué la bloquea, como teorema.

## 30. Resultados del pre-registro §29 (14-dic-2026, ~23:30)

**I1 → sí en ambas lecturas.** Archivo `TennantIntuicionista.lean`: inmersión profunda con preorden de información, al estilo de Fischer Servi y Simpson 1994.
- `colapso_intuicionista`: sin axiomas, en todo modelo intuicionista con `le` y `rk` reflexivas.
- `fuerza_discreto`: el forzamiento con orden discreto coincide con la verdad clásica.
- `discreto_es_IK`: con orden discreto se cumplen la persistencia y las condiciones F1 y F2.
- `psi_cartesiana_int` y `lectura2_intuicionista`: ψ es cartesiana y la lectura 2 es consistente en modelos intuicionistas.
- **Límite:** el paso de lo semántico a "consistente/inconsistente" en una lógica modal intuicionista usa corrección y completitud (Simpson 1994, hdl:1842/407), fuera de Lean.

**R → caracterización.** Archivo `Semilla.lean`:
- `semilla_caracterizacion`: si la base C admite q y la semilla, TKP_C impide toda verdad desconocida.
- `semilla_necesaria`: por tanto, para que haya verdades desconocidas, K◇(q ∧ ¬◇Kq) tiene que ser imposible en C para toda q cartesiana.
- `parche_atomico`: agregar a la base solo p → ◇Kp no basta. El testigo de 2 mundos se halló por búsqueda exhaustiva con q = ¬p.
- **Sabotaje:** hacer p verdadera en el mundo 1 del testigo rompe tres teoremas. Detectado.
- **Salida por salida:**
  - Inmunes: LSK (`lsk_inmune`) y Fan (`fan_inmune`, revisando todas las proposiciones del dominio).
  - Dummett: la semilla no es básica.
  - La dinámica restringida a hechos funciona como la de Dummett.
  - Artemov–Protopopescu (SK) vale en el mismo modelo que LSK.
- **Línea divisoria:** si el criterio se juzga con el principio ya vigente (inmune) o con una lógica más débil (vulnerable). Solo la lectura 1 de Tennant cae.

**Higiene:** `lean/.lake/` (archivos de compilación) estaba en git desde el commit F0. Se sacó del control de versiones y se agregó a `.gitignore`.

**Queda sin estudiar:** la iteración C₀, C₁ = modelos de TKP_{C₀}, C₂, … y si converge a la lectura 2.

**Siguiente paso:** segunda auditoría de Gemini de F17–F22.

## 31. Segunda auditoría de Gemini y versión final (14-dic-2026, ~23:00)

- **Informe** en `auditoria/2026-12-14-gemini-hydrogen-2.md`, sobre el commit `9d1518c0`:
  - F17–F22: 6 de 6 correctas (F18 con un matiz de alcance);
  - reproducción determinista con 96 teoremas;
  - dos sabotajes nuevos (K total en el testigo de F17; ◇ vacía en `testigo1`), ambos detectados.
- **Respuesta** en `auditoria/RESPUESTA-2.md`:
  - se eliminó la línea residual de `textos/clasificacion.md`;
  - se aclaró en el paper (ES/EN) el alcance de `Cartesiana2`;
  - el párrafo de contribuciones menciona las dos auditorías.
- **Novedad:** Gemini no encontró la semilla ni su caracterización en fuentes abiertas; Nunley (2011) y Hand y Kvanvig (1999) son de pago y ninguno de los dos pudo revisarlos.
- **Estado:** listo para Zenodo (otra sesión).

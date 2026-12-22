# Diario: la paradoja del examen sorpresa con el método "formalizar para resolver"

- **Fecha:** 2026-12-21 (hora de Ecuador, UTC−5; sesión 1: 14:26–14:32).
- **Autor del proyecto:** Ing. Luis Campozano, MBA (ORCID 0009-0008-4424-9090).
- **Rama de trabajo:** `antigravity/examen-sorpresa` (nunca se hace *push* a `main` ni se fusionan ramas aquí; la integración la realiza otra sesión).
- **Carpeta del problema:** `problems/philosophy-surprise-exam/` (por ahora solo contiene `TABLERO.md`; la infraestructura de pruebas se creará cuando Luis apruebe F0).
- **Sesión 1:** Gemini (Antigravity Remote, constructor). Disección, revisión de literatura, recomendación, hoja de ruta, riesgos y borrador de pre-registro. **No se ha formalizado nada todavía.** *(Nota: el nombre exacto del modelo Gemini que ejecutó cada fase se confirmará y asentará en el párrafo de "Contribuciones y uso de IA" antes de la publicación final; ningún modelo de IA figura como autor.)*
- **Método, marcas y referencia de formato:** los de los diarios previos de filosofía del repositorio (`journal/2026-12-14-filosofia-bella-durmiente.md`, `journal/2026-12-14-filosofia-newcomb.md`, `journal/2026-12-14-filosofia-fitch.md` y `journal/2026-12-14-etica-tranvia.md`). Se leyeron sus diarios e infraestructura sin modificar ninguna carpeta ajena ni el `README.md` principal.

> **Marcas** (las mismas de los otros diarios):
> - **[PUBLICADO]**: sale de una fuente verificada en esta sesión, con su enlace o DOI comprobado.
> - **[NO LEÍDO COMPLETO]**: la fuente existe (DOI, URL o registro bibliográfico comprobado en esta sesión), pero no pude leer el texto completo (por muro de pago o acceso restringido); solo se leyó su resumen, extractos públicos o la cita en otra fuente abierta.
> - **[SUPUESTO]**: es una decisión de diseño o alcance nuestra.
> - **[HIPÓTESIS]**: es lo que se espera encontrar antes de correr las pruebas por máquina.
> - **[NO VERIFICADO]**: es una afirmación lógica que todavía no compiló en ningún demostrador ni buscador de modelos. **Hoy todas las afirmaciones lógicas de este diario están en este estado.**

---

## 0. Vocabulario mínimo (con analogías de planta)

| Término | Qué es | Analogía de planta |
|---|---|---|
| **Proposición** | Una afirmación concreta que puede ser verdadera o falsa (por ejemplo: "el examen será el miércoles"). | Una lectura puntual del tablero: "la bomba B-102 falló en el turno del miércoles". |
| **Operador de conocimiento** (`K_d p`) | Se lee "en la víspera del día `d`, el alumno **sabe** que `p` es verdad". | Que antes de arrancar el turno del día `d`, el operador ya tiene confirmado el dato en la bitácora oficial. |
| **Factividad (axioma T)** | `Kp → p`: solo se puede saber lo que de hecho es verdad. | Si una lectura está certificada como conocimiento real en la bitácora, ese evento efectivamente ocurrió; un instrumento roto no produce "conocimiento". |
| **Cierre deductivo / Distribución (axioma K)** | Si sabes `p` y sabes que `p` implica `q`, entonces sabes `q`. | Si sabes que el tanque está lleno y sabes la regla "tanque lleno activa la alarma", sabes que la alarma se activará. |
| **Introspección positiva (principio KK)** | `Kp → KKp`: si sabes algo, también sabes que lo sabes. | No solo tienes el dato en pantalla: además estás seguro de que tu sistema de medición realmente lo sabe (y no está en modo duda). |
| **Inducción hacia atrás** | Empezar descartando el último día posible (viernes), usar ese descarte para eliminar el penúltimo (jueves), y así retroceder hasta el primero (lunes). | Revisar una secuencia de lotes desde el último contenedor hacia atrás: si el último no puede tener el defecto, tratar al penúltimo como si fuera el nuevo último. |
| **Retención temporal / memoria epistémica** | Suponer que lo que sabes hoy lo seguirás sabiendo mañana (si no ocurre algo que lo desmienta). | Confiar en que el reporte de laboratorio aprobado el domingo sigue siendo válido el jueves por la noche. |
| **Autorreferencia** (y **gödelización / punto fijo**) | Una frase que habla sobre sí misma (por ejemplo: "no sabrán el día usando *este mismo anuncio*"). En lógica formal se construye sin trucos usando numeración de fórmulas (gödelización) y el teorema del punto fijo. | Un procedimiento operativo estándar (POE) que dice: "esta orden no puede deducirse a partir de las reglas de este mismo POE". |
| **Oración de Moore** | Una frase del tipo "`p` es verdad, pero tú no sabes que `p`" (`p ∧ ¬Kp`). Puede ser cierta, pero nadie puede *saberla* ni creerla consistentemente sin contradecirse. | "La válvula V-3 tiene fuga y el operador no lo sabe": puede ser cierto ahora mismo, pero apenas lo registras en el tablero deja de ser verdad. |
| **Lógica epistémica dinámica (DEL)** y **de anuncios públicos (PAL)** (`[φ]ψ`) | Familias de lógica que modelan cómo cambia lo que alguien sabe *después* de recibir un anuncio público verdadero `φ`. `[φ]ψ` significa "si `φ` es verdad y se anuncia, después valdrá `ψ`". | Una simulación en dos tiempos: antes y después de leer por el altoparlante de la planta un aviso confirmado. |
| **Actualización exitosa vs. no exitosa** | Un anuncio es *exitoso* si sigue siendo verdad después de anunciarse (como "la reunión es el martes"); es *no exitoso* si el solo hecho de anunciarlo lo vuelve falso (como una oración de Moore). | Anunciar "hoy hay fuga sin detectar": antes de decirlo podía ser cierto; al decirlo por radio, ya todos la detectaron y el aviso dejó de ser cierto. |
| **Derivada de Cantor** (`d`) y **Núcleo perfecto** (`d_∞`) | En **topología evidencial** (modelar mediciones posibles como conjuntos abiertos), `d(A)` son los puntos que no puedes aislar con ninguna medición dada la información `A`; `d_∞(A)` es la versión autorreferencial (el mayor subconjunto donde ningún punto queda aislado incluso sabiendo que estás ahí). | Un rango de temperatura que no puedes fijar exactamente con tus sensores disponibles (`d`); el núcleo perfecto (`d_∞`) pregunta si sigue quedando incertidumbre irreducible aun sabiendo que la lectura cae dentro de ese subconjunto. |
| **Choque mínimo (MUS)** y **Posición coherente máxima (MSS)** | Un **MUS** (*minimal unsatisfiable subset*) es el grupo más pequeño de reglas que chocan entre sí: si quitas *cualquiera*, el choque desaparece. Un **MSS** (*maximal satisfiable subset*) es el grupo más grande de reglas compatibles sin choque. | MUS: tres especificaciones de producto imposibles de cumplir juntas, pero que sí cierran de dos en dos. MSS: el manual más completo que la planta sí puede operar. |
| **Variación recalcitrante** | Una versión modificada del acertijo (por ejemplo, sin profesor, o en un solo día, o sin paso del tiempo) pensada para hacer fallar a una solución particular. | Una prueba de estrés de planta (cambiar la materia prima o quitar un lazo de control) para ver si la solución aguanta o solo funcionaba en el caso de libro. |
| **Lógica constructiva / intuicionista** | Lógica que rechaza usar el tercero excluido (`p ∨ ¬p`) o eliminar la doble negación (`¬¬p → p`) cuando no hay un procedimiento o evidencia directa para `p` (por ejemplo, en hechos futuros aún no decididos). | No aceptar "no es imposible que la mezcla cristalice" como equivalente a "ya tenemos prueba de que cristalizó". |
| **Segundo teorema de incompletitud de Gödel** (`Con(T)`) | Ningún sistema lógico consistente lo bastante rico como para hacer aritmética puede demostrar dentro de sí mismo su propia consistencia (`Con(T)`). | Un sistema de control no puede usar únicamente su propio código para certificar que nunca se va a contradecir. |

---

## 1. Disección

### 1.1 El anuncio y su origen **[PUBLICADO]**

**El problema estándar (5 días):** Un viernes (o domingo), un profesor anuncia a sus alumnos:

> *"La próxima semana (de lunes a viernes) habrá exactamente un examen, y será sorpresa: la víspera del examen no podrán saber que será al día siguiente."*

Existe la versión equivalente del **ahorcado inesperado** (un juez condena a un reo a ser ejecutado un día laborable de la semana siguiente, sin que pueda saber qué día será hasta que toquen su puerta).

**Analogía de planta.** El gerente de seguridad anuncia el domingo: *"Esta semana habrá una auditoría de seguridad en la planta (lunes a viernes) y será sorpresa: al cerrar el turno del día anterior nadie podrá saber que la auditoría toca al día siguiente."* Un ingeniero hace la cuenta hacia atrás, concluye que no puede haber auditoría, baja la guardia... y el miércoles a las 8:00 entran los auditores. Nadie los esperaba, así que el anuncio pareció cumplirse al pie de la letra.

**Origen histórico [PUBLICADO, según Marcoci 2010, p. 6; SEP 2022, §1.1]:**
- La historia habría surgido durante la Segunda Guerra Mundial (1943–1944) a partir de una transmisión de la defensa civil sueca que anunciaba un ejercicio sorpresa esa semana; el matemático sueco Lennart Ekbom la recogió y la llevó a sus clases.
- **Primera publicación filosófica:** D. J. O'Connor (1948), *"Pragmatic Paradoxes"*, *Mind* 57(227):358–359.
- Quine (1953) relató haberla oído alrededor de 1943 en Washington (probablemente vía Tarski). Martin Gardner la popularizó en *Scientific American* (marzo de 1963).

### 1.2 El razonamiento hacia atrás paso a paso **[PUBLICADO; validez lógica: NO VERIFICADO]**

| Paso | Qué concluye el alumno | Por qué cree poder concluirlo | Supuesto oculto que entra en juego |
|---|---|---|---|
| **0 (Partida)** | Habrá examen en algún día de `{L, M, X, J, V}` y será sorpresa (`E ∧ S`). | El profesor es confiable y acaba de anunciarlo. | `K-Anuncio`: el alumno **sabe** que el anuncio es verdadero *y lo seguirá sabiendo* toda la semana. |
| **1 (Elimina V)** | El examen **no** puede ser el viernes (`¬V`). | Si llegara el jueves por la noche sin examen (`¬L ∧ ¬M ∧ ¬X ∧ ¬J`), el viernes sería el único día restante; por `E` deduciría `V` y lo sabría (`K_V V`), violando `S`. | `T` (factividad), `Cierre` deductivo, `Obs` (ver que no hubo examen antes), `Ret` (seguir sabiendo `E ∧ S` el jueves) y que la actualización con el anuncio sigue vigente (`Éxito`). |
| **2 (Elimina J)** | El examen **no** puede ser el jueves (`¬J`). | Ya eliminó el viernes. Si llegara el miércoles por la noche sin examen, solo quedaría el jueves; lo deduciría (`K_J J`), violando `S`. | Además de los anteriores, exige saber *ahora* que `¬V` seguirá siendo sabible/deducible el miércoles (**reaplicación de `K_J(E ∧ S)`** o **`KK`**, o tratar `¬V` como premisa fija). |
| **3 (Elimina X)** | No puede ser el miércoles (`¬X`). | Igual que el paso 2, descartando `J` y `V`. | Mismos supuestos iterados. |
| **4 (Elimina M)** | No puede ser el martes (`¬M`). | Igual, descartando `X, J, V`. | Mismos supuestos iterados. |
| **5 (Elimina L)** | No puede ser el lunes (`¬L`). | Solo queda el lunes, así que desde el domingo ya sabría `L`, violando `S`. | Cierre + `K-Anuncio` el domingo. |
| **6 (Contradicción)** | "Entonces **no puede haber examen**" (`¬E`). | Eliminó todos los días de `{L, M, X, J, V}`. | **Salto lógico advertido por varios autores (p. ej. Dietzfelbinger 2026, §1.1):** el alumno partió de `E ∧ S` y derivó `¬E`, lo cual es una *contradicción* (solo refuta alguna premisa inicial), no una prueba libre de que no habrá examen. |
| **7 (Miércoles)** | Llega el miércoles y hay examen; el alumno se sorprende. | Al creerse salvo, dejó de esperarlo. | El hecho empírico (miércoles sorpresa) choca con la supuesta "prueba" del paso 6. |

**La destilación a 1 día y a 2 días (clave para el laboratorio lógico):**
- **Versión de 1 día ("regalo de cumpleaños")** (Quine 1953; Binkley 1968; Marcoci 2010, p. 10): el profesor anuncia el domingo *"mañana lunes habrá examen y hoy domingo no sabrás que habrá examen mañana"*. Tiene la forma exacta de una **oración de Moore**: `L ∧ ¬K_L L`. Aquí **no hace falta** memoria de días pasados (`Obs`), ni retención entre días (`Ret`), ni inducción hacia atrás (`KK`). Por eso esta variante sirve para detectar qué soluciones solo esquivan el caso de 5 días.
- **Versión de 2 días** (Fitch 1964; Chow 1998): lunes o martes (`L ∨ M`). Es el caso más pequeño donde sí aparece la cadena de eliminación del último día (`M`) al penúltimo (`L`), y el paso crítico donde `S` se aplica a sí misma (*autorreferencia*).

**Lista de supuestos candidatos (las "perillas" del modelo para F3):**
1. `E`: Existencia (habrá exactamente un examen en `{1, ..., N}`).
2. `S`: Sorpresa (en la víspera del día `d` en que ocurra, el alumno no sabrá que ocurre en `d`; versión no autorreferencial o versión autorreferencial `S_auto`).
3. `K-Anuncio`: El alumno *sabe* desde el inicio que el anuncio es verdadero.
4. `T`: Factividad del conocimiento (`Kp → p`).
5. `Cierre`: Cierre deductivo / distribución (`K(p → q) → (Kp → Kq)`).
6. `Obs`: El alumno observa correctamente cuando pasa un día sin examen.
7. `Ret`: Retención temporal (el conocimiento del anuncio sobrevive al paso de los días).
8. `KK`: Introspección positiva (`Kp → KKp`).
9. `Éxito`: El anuncio sigue siendo verdadero y utilizable después de anunciarse (actualización exitosa en DEL).
10. `Clásica`: Lógica clásica bivalente (tercero excluido / futuro predeterminado).

### 1.3 Las 7 familias de soluciones **[PUBLICADO; la columna "precio / objeción" es lectura preliminar, NO VERIFICADO]**

| # | Familia | Lectura de "sorpresa" y "saber" | Autores clave | Qué abandona o cambia | Precio / objeción (variación recalcitrante) |
|---|---|---|---|---|---|
| **1** | **Autocontradicción pragmática o lógica (autorreferencia sintáctica)** | "Sorpresa" = no deducible a partir del *propio anuncio* (vía punto fijo / gödelización). | O'Connor (1948), Cohen (1950), Shaw (1958), Kaplan y Montague (1960), Fitch (1964), Halpern y Moses (1986, I1–I4) | Acepta que el anuncio autorreferencial es **falso / inconsistente** (como un pariente del Mentiroso o el Conocedor). | Choca con la intuición de que un profesor *sí* parece poder anunciar y tomar un examen sorpresa en la vida real (criterios C1 y C2 de Marcoci 2010). |
| **2** | **Epistémica estática / Dos reducciones** | "Saber" exige certeza epistémica; el alumno *no sabe* que el profesor cumplirá el anuncio. | Quine (1953), Binkley (1968), Chow (1998), Williams (2007) | **`K-Anuncio`**: distingue la *reducción fuerte* ("no puede ser verdad") de la *reducción débil* ("no puedes saber que es verdad"). | **Baraja de cartas** (Ayer 1973; Sorensen 1988; Marcoci 2010, pp. 12, 14): si en vez de un profesor hay una baraja normal con un as de picas, ¿cómo no vas a saber que el as está ahí al quedar una sola carta? |
| **3** | **Pérdida de conocimiento / Revisión de creencias** | Se puede *empezar* sabiendo el anuncio, pero se pierde el conocimiento al llegar a la víspera del último día (colapso mooreano / evidencia derrotadora). | Wright y Sudbury (1977), Kripke (2011), Baltag y Smets (2010, citado vía Marcoci 2010) | **`Ret`** (retención temporal): el conocimiento inicial es derrotable cuando pasan los días. | **Estudiante designado sincrónico** (Sorensen 1988; Marcoci 2010, pp. 10–11, 14) donde no hay paso del tiempo; y **garantía de retención** de Chihara (1985; Marcoci 2010, pp. 14–15). |
| **4** | **Lógica epistémica dinámica (PAL/DEL) y topológica** | Distingue *antes* y *después* del anuncio público `[φ]` (o la topología de la evidencia observable). | van Ditmarsch y Kooi (2006), Gerbrandy (2007), Marcoci (2010), Holliday (2016/2018), Baltag, Bezhanishvili y Fernández-Duque (KR 2022) | En lectura no autorreferencial (Gerbrandy 2007), abandona **`Éxito`**: el anuncio solo elimina el viernes y puede volverse falso tras anunciarse. En lectura autorreferencial (Baltag et al. 2022), el núcleo perfecto `d_∞` vacía los 5 días, pero **no** otros espacios topológicos (sin puntos aislados). | Gerbrandy deja la pregunta de si el profesor mintió respecto a lo que *ocurrirá* después de anunciar (Baltag et al. 2022, §5, p. 40). Baltag et al. (2022) recuperan el veredicto de Quine para la topología finita de 5 días. |
| **5** | **Epistemología no idealizada (margen de error / falla de cierre)** | "Saber" es una actitud real con límites o márgenes de error (no omnisciencia lógica ni introspección perfecta). | McLelland y Chihara (1975/76), Chihara (1985), Williamson (1992, 2000), Immerman (2017) | **`KK`** (introspección positiva) o **`Cierre`** deductivo (Immerman 2017). | **Caso de 1 día** y agentes lógicamente idealizados: la paradoja de 1 día no usa `KK`; abandonar `Cierre` es un precio epistémico muy alto. |
| **6** | **Límites de demostrabilidad (Gödel) y lectura existencial** | "Saber" = demostrable en una teoría `T` (sin poder probar `Con(T+S)`), o el anuncio solo afirma existencia (`◇σ`), no necesidad (`□σ`). | Kritchman y Raz (2010, aritmética con `Con(T+S)`, cercana a `I_5` de Halpern y Moses 1986); Dietzfelbinger (2026, proposicional / S5) | Kritchman–Raz: abandona que `T+S` pruebe su propia consistencia (`Con(T+S)`). Dietzfelbinger: debilita `□σ` a `◇σ` (el profesor puede elegir libremente, sin atar su conducta como axioma). | Kritchman–Raz exige teorías ricas con aritmética gödelizada (y no impide eliminar el viernes si se asume `Con(T+S)`). Dietzfelbinger parece sacrificar el criterio informativo (C3): según su propio resumen, *los alumnos no aprenden nada del anuncio*. |
| **7** | **Revisión de la lógica clásica (futuros contingentes / constructivismo)** | Las proposiciones sobre el día futuro del examen aún no están predeterminadas; no vale el tercero excluido (`p ∨ ¬p`). | Weiss (1952), Ardeshir y Ramezanian (2012), Ramezanian (2013, modelos Beth–Kripke), Vinogradova (2023, Coq) | **`Clásica`** (bivalencia / predeterminación del futuro). | **Sobre sellado / baraja ya barajada** (Ayer 1973): si el día ya está escrito en un sobre sellado antes del anuncio, el futuro ya está fijado y el problema parece subsistir. |

### 1.4 Por qué sigue abierto **[PUBLICADO]**

1. **La "metaparadoja" de Chow (1998, p. 2):** casi todo lector que ve el acertijo por primera vez siente que el fallo es obvio, y sin embargo hasta 1998 había cerca de cien artículos publicados —y hacia 2011 la bibliografía ampliada de Chow rondaba las doscientas referencias (Dietzfelbinger 2026, §2)— con publicaciones activas hasta 2026, **sin consenso ni siquiera sobre cuál es la formulación correcta**.
2. **Las variaciones recalcitrantes (Sorensen 1982, 1988; Marcoci 2010, pp. 8–15):** cada escuela parece resolver limpiamente la versión de los 5 días, pero otra escuela responde con una variante que conserva el "sabor" paradójico y rompe esa solución concreta (1 día, condicional, baraja de Ayer, estudiante designado sincrónico de Sorensen, garantía de retención de Chihara, examen infinito de Baltag et al.).
3. **Desacuerdo sobre los criterios de éxito:** Marcoci (2010, pp. 17–18) recopila 9 condiciones de adecuación (ampliando las 6 de Wright y Sudbury 1977) y reconoce que no todos los autores aceptan las mismas (por ejemplo, Kaplan y Montague 1960 sostienen que *sí* hay contradicción real, y Baltag y Smets 2010 niegan que todas las variantes sean el mismo problema).

### 1.5 Tipo de salida probable **[HIPÓTESIS]**

- **Nivel 1 (validez del razonamiento hacia atrás bajo premisas fuertes):** salida **(a)**, resuelta por máquina. Bajo las premisas clásicas fuertes, la contradicción se deriva y se certifica sin margen de duda.
- **Nivel 2 (elección entre lecturas de "sorpresa", "saber" y "actualización"):** salida **(c)**, como sospecha Luis. Ninguna familia parece cumplir todos los criterios clásicos y sobrevivir a todas las variaciones recalcitrantes a la vez; cada una elige un paquete coherente pagando un precio distinto.
- **Nivel 3 (pretensiones puntuales de cada solución):** podrían aparecer salidas **(a) negativas** si alguna formulación concreta promete satisfacer un criterio o resistir una variación y el demostrador encuentra un contramodelo.

---

## 2. Revisión de literatura (fuentes verificadas el 21-dic-2026)

### 2.1 Textos del debate

| # | Obra | Referencia / DOI o enlace | Estado en esta sesión |
|---|---|---|---|
| 1 | Sorensen, R. (2022, rev.) | "Epistemic Paradoxes", *Stanford Encyclopedia of Philosophy*, <https://plato.stanford.edu/entries/epistemic-paradoxes/> | Leído parcial (§1–§5.1) |
| 2 | Chow, T. Y. (1998; v4 2011) | "The Surprise Examination or Unexpected Hanging Paradox", *Amer. Math. Monthly* 105(1):41–51, DOI [10.1080/00029890.1998.12004847](https://doi.org/10.1080/00029890.1998.12004847) / [arXiv:math/9903160](https://arxiv.org/abs/math/9903160) / [PDF](https://timothychow.net/unexpected.pdf) | Leído parcial (pp. 1–3 y bibliografía) |
| 3 | Kritchman, S. y Raz, R. (2010) | "The Surprise Examination Paradox and the Second Incompleteness Theorem", *Notices of the AMS* 57(11):1454–1458, [arXiv:1011.4974](https://arxiv.org/abs/1011.4974), DOI [10.48550/arXiv.1011.4974](https://doi.org/10.48550/arXiv.1011.4974) | **Leído completo** (HTML arXiv) |
| 4 | Marcoci, A. (2010) | *The Surprise Examination Paradox in Dynamic Epistemic Logic*, MSc Thesis (MoL-2010-18), ILLC, Univ. of Amsterdam, [PDF](https://eprints.illc.uva.nl/id/document/1979) | Leído parcial (cap. 1, pp. 1–18 del PDF) |
| 5 | Baltag, A., Bezhanishvili, N. y Fernández-Duque, D. (2022) | "The Topology of Surprise", *Proc. KR 2022*, pp. 33–42, DOI [10.24963/kr.2022/4](https://doi.org/10.24963/kr.2022/4), [PDF](https://proceedings.kr.org/2022/4/kr2022-0004-baltag-et-al.pdf) | Leído parcial (§1–§4 y resumen de §5) |
| 6 | Dietzfelbinger, M. (2026) | "Dismantling the Surprise Test 'Paradox'", [arXiv:2601.19418v2](https://arxiv.org/abs/2601.19418), DOI [10.48550/arXiv.2601.19418](https://doi.org/10.48550/arXiv.2601.19418) | Leído parcial (resumen, §1–§4.2 y extractos) |
| 7 | Coquand, T. (2026) | "Auto formalisation of Chaitin and of the surprise incompleteness Theorem", [arXiv:2606.12462v1](https://arxiv.org/abs/2606.12462), DOI [10.48550/arXiv.2606.12462](https://doi.org/10.48550/arXiv.2606.12462) | **Leído completo** (HTML arXiv) |
| 8 | Breitner, J. (2016) | "Surprise Paradox", *Archive of Formal Proofs*, <https://isa-afp.org/entries/Surprise_Paradox.html> (versión de desarrollo: <https://devel.isa-afp.org/entries/Surprise_Paradox.html>) | Ficha y extractos de `document.pdf` leídos |
| 9 | Ramezanian, R. (2013) | "A Constructive Epistemic Logic with Public Announcement (Non-Predetermined Possibilities)", [arXiv:1302.0975v1](https://arxiv.org/abs/1302.0975), DOI [10.48550/arXiv.1302.0975](https://doi.org/10.48550/arXiv.1302.0975) | Leído parcial (resumen y extractos de §1–§3) |
| 10 | Kaplan, D. y Montague, R. (1960) | "A Paradox Regained", *Notre Dame J. Formal Logic* 1(3):79–90, DOI [10.1305/ndjfl/1093956549](https://doi.org/10.1305/ndjfl/1093956549), [PDF](https://andrewmbailey.com/kap/Kaplan1960APR.pdf) | Leído parcial (extractos + Marcoci 2010, p. 15) |
| 11 | Wright, C. y Sudbury, A. (1977) | "The Paradox of the Unexpected Examination", *Australasian J. Philos.* 55:41–58, DOI [10.1080/00048407712341031](https://doi.org/10.1080/00048407712341031), [PDF](http://fitelson.org/piksi/wright_sudbury.pdf) | Leído parcial (extractos + Marcoci 2010, pp. 14–18) |
| 12 | Williams, J. N. (2007) | "The Surprise Exam Paradoxes: Disentangling Two Reductios", *J. Philosophical Research* 32:67–94, DOI [10.5840/jpr20073235](https://doi.org/10.5840/jpr20073235), [PDF](https://ink.library.smu.edu.sg/cgi/viewcontent.cgi?article=1147&context=soss_research) | Leído parcial (extractos §VIII y §X) |
| 13 | O'Connor, D. J. (1948) | "Pragmatic Paradoxes", *Mind* 57(227):358–359, DOI [10.1093/mind/LVII.227.358](https://doi.org/10.1093/mind/LVII.227.358) | **[NO LEÍDO COMPLETO]** (pago; vía SEP §1.1) |
| 14 | Quine, W. V. O. (1953) | "On a So-called Paradox", *Mind* 62(245):65–67, DOI [10.1093/mind/lxii.245.65](https://doi.org/10.1093/mind/lxii.245.65) | **[NO LEÍDO COMPLETO]** (pago; vía SEP §1.3, §2 y Williams 2007) |
| 15 | Shaw, R. (1958) | "The Paradox of the Unexpected Examination", *Mind* 67(267):382–384, DOI [10.1093/mind/LXVII.267.382](https://doi.org/10.1093/mind/LXVII.267.382) | **[NO LEÍDO COMPLETO]** (pago; vía Chow 1998 y Dietzfelbinger 2026) |
| 16 | Fitch, F. B. (1964) | "A Goedelized Formulation of the Prediction Paradox", *Amer. Phil. Quart.* 1(2):161–164 | **[NO LEÍDO COMPLETO]** (reproducido en Breitner AFP 2016) |
| 17 | Binkley, R. (1968) | "The Surprise Examination in Modal Logic", *J. Philosophy* 65(5):127–136, DOI [10.2307/2024556](https://doi.org/10.2307/2024556) | **[NO LEÍDO COMPLETO]** (pago; vía Dietzfelbinger 2026 y Marcoci 2010) |
| 18 | Sorensen, R. A. (1982) | "Recalcitrant Versions of the Prediction Paradox", *Australasian J. Philos.* (pp. 355–362; volumen a cotejar en F1), DOI [10.1080/00048408212340761](https://doi.org/10.1080/00048408212340761) | **[NO LEÍDO COMPLETO]** (pago; cita verificada) |
| 19 | Chihara, C. S. (1985) | "Olin, Quine, and the Surprise Examination", *Philosophical Studies* 47:19–26, DOI [10.1007/bf00354146](https://doi.org/10.1007/bf00354146) | **[NO LEÍDO COMPLETO]** (vía Marcoci 2010, pp. 14–15) |
| 20 | Halpern, J. Y. y Moses, Y. (1986) | "Taken by Surprise: The Paradox of the Surprise Test Revisited", *J. Philosophical Logic* 15(3):281–304, DOI [10.1007/BF00248573](https://doi.org/10.1007/BF00248573) | **[NO LEÍDO COMPLETO]** (resumen leído; vía Kritchman y Raz 2010 n. 3) |
| 21 | Sorensen, R. A. (1988) | *Blindspots*, Oxford: Clarendon Press, ISBN `978-0-19-824981-8` | **[NO LEÍDO COMPLETO]** (vía Marcoci 2010 y SEP 2022) |
| 22 | Williamson, T. (1992) | "Inexact Knowledge", *Mind* 101(402):217–242, DOI [10.1093/mind/101.402.217](https://doi.org/10.1093/mind/101.402.217) | **[NO LEÍDO COMPLETO]** (metadatos Oxford Academic; vía Chow 1998) |
| 23 | Williamson, T. (2000) | *Knowledge and Its Limits*, Oxford University Press | **[NO LEÍDO COMPLETO]** (vía Marcoci 2010, pp. 10, 12, 13, 15) |
| 24 | Franceschi, P. (2005) | "Une analyse dichotomique du paradoxe de l'examen-surprise", *Philosophiques* 32(2):399–421, DOI [10.7202/011875ar](https://doi.org/10.7202/011875ar) | **[NO LEÍDO COMPLETO]** (resumen leído en Érudit) |
| 25 | van Ditmarsch, H. y Kooi, B. (2006) | "The Secret of My Success", *Synthese* 151:201–232 (republ. corr. *Synthese* 153:339) | **[NO LEÍDO COMPLETO]** (extractos en ResearchGate; vía Holliday 2016) |
| 26 | Gerbrandy, J. (2007) | "The Surprise Examination in Dynamic Epistemic Logic", *Synthese* 155(1):21–33, DOI [10.1007/s11229-005-2211-7](https://doi.org/10.1007/s11229-005-2211-7) | **[NO LEÍDO COMPLETO]** (resumen leído; formalización reconstruida en Baltag et al. KR 2022 §4) |
| 27 | Kripke, S. (2011) | "Two Paradoxes of Knowledge", en *Philosophical Troubles*, Oxford University Press | **[NO LEÍDO COMPLETO]** (vía Marcoci 2010 n. 8 y ORA) |
| 28 | Ardeshir, M. y Ramezanian, R. (2012) | "A Solution to the Surprise Exam Paradox in Constructive Mathematics", *Rev. Symb. Logic* 5(4):679–686 | **[NO LEÍDO COMPLETO]** (resumen leído en Cambridge Core) |
| 29 | Holliday, W. H. (2016/2018) | "Knowledge, Time, and Paradox: Introducing Sequential Epistemic Logic", en *Hintikka on Knowledge and Game Theoretical Semantics*, Springer | **[NO LEÍDO COMPLETO]** (extractos vía ResearchGate) |
| 30 | Immerman, D. (2017) | "Question Closure to Solve the Surprise Test", *Synthese* 194(11):4583–4596 | **[NO LEÍDO COMPLETO]** (vía SEP 2022 §1) |
| 31 | Vinogradova, P. (2023) | "Formalizing the Unexpected Hanging Paradox: A Classical Surprise", *CLAR 2023*, LNCS, pp. 44–58, DOI [10.1007/978-3-031-40875-5_4](https://doi.org/10.1007/978-3-031-40875-5_4) | **[NO LEÍDO COMPLETO]** (registro DBLP + nota 4 de Dietzfelbinger 2026) |

*Otras fuentes secundarias citadas en el debate (pendientes de verificar sus datos completos en F1 si se usan):* Cohen (1950), Weiss (1952), Ayer (1973), McLelland y Chihara (1975/1976), Levy (2009), Baltag y Smets (2010).

### 2.2 Formalizaciones por máquina existentes (búsqueda del 21-dic-2026) **[PUBLICADO]**

A diferencia de la Bella Durmiente o Fitch, **aquí sí existen tres trabajos previos verificados por máquina** (todos con objetivos distintos y parciales):

1. **Joachim Breitner (2016), Isabelle/HOL — AFP `Surprise_Paradox`** (<https://isa-afp.org/entries/Surprise_Paradox.html>):
   - Reproduce paso a paso **Fitch (1964)** para **2 días**, construyendo sobre la formalización de Paulson de los teoremas de incompletitud de Gödel y el lema de diagonalización.
   - Demuestra que la proposición autorreferencial del juez es inconsistente.
   - *Qué NO hace:* solo cubre la versión sintáctica gödelizada de Fitch (1964) para 2 días. No modela las soluciones epistémicas, dinámicas, topológicas ni constructivas, ni compara familias rivales.

2. **Polina Vinogradova (2023), Coq — *CLAR 2023*** (DOI [10.1007/978-3-031-40875-5_4](https://doi.org/10.1007/978-3-031-40875-5_4)) **[NO LEÍDO COMPLETO]**:
   - Según el extracto de ResearchGate, mecaniza el ahorcado inesperado en el asistente de pruebas Coq; según Dietzfelbinger (2026, nota 4), subraya la diferencia entre certeza y posibilidad en el marco de la matemática constructiva.
   - *Qué NO hace:* desarrolla un enfoque particular (constructivo), no un mapa comparativo de familias rivales ni una matriz de criterios y variaciones.

3. **Thierry Coquand (2026), Agda — `arXiv:2606.12462`** (<https://github.com/coquand/agda-godel-tree>):
   - Autoformaliza en Agda (con ayuda de Claude, en aritmética recursiva básica sin tácticas ni librerías, `--safe --without-K`) la prueba de Kritchman y Raz (2010) del Segundo Teorema de Incompletitud de Gödel, reformulada como descenso estilo sorites.
   - *Qué NO hace:* verifica el teorema aritmético de incompletitud, no la sentencia del profesor, ni el debate epistémico, ni las soluciones filosóficas rivales.

**Infraestructura adicional en AFP (no resuelve la paradoja por sí sola):** las entradas `Epistemic_Logic` (<https://isa-afp.org/entries/Epistemic_Logic.html>) y `Public_Announcement_Logic` (<https://isa-afp.org/entries/Public_Announcement_Logic.html>) formalizan completitud de lógicas epistémicas y de anuncios públicos.

**Búsqueda en GitHub (21-dic-2026):** no se halló ninguna formalización verificada en Lean 4, Isabelle o Z3 de la paradoja del examen sorpresa (salvo el repositorio de Agda de Coquand ya citado, documentos informales en Markdown como `cafebedouin/deferential_realism`, y la taxonomía sin pruebas `Horsocrates/theory-of-systems-coq` ya identificada en el diario de Newcomb).

**Lo que NO está hecho (el vacío concreto que podemos cubrir):**
- Ninguna formalización en **Lean 4**.
- Ningún análisis exhaustivo por máquina (Z3 + Lean 4) de **choques mínimos (MUS) y posiciones coherentes máximas (MSS)** para una semana de *N* días general.
- Ningún **mapa comparativo verificado por máquina** que enfrente las 7 familias de soluciones bajo el mismo protocolo.
- Ninguna **matriz certificada `Familia × (Criterios de Wright–Sudbury/Marcoci + Variaciones recalcitrantes)`**.
- Ninguna verificación por máquina de los resultados centrales de los dos análisis formales recientes más influyentes: la **topología evidencial del núcleo perfecto** de Baltag, Bezhanishvili y Fernández-Duque (KR 2022) y el **análisis proposicional/S5 de lectura existencial** de Dietzfelbinger (2026).

*Límite de la búsqueda [SUPUESTO]:* se buscó en web abierta, SEP, arXiv, AFP, DBLP y GitHub. Podría existir algún código no indexado o tesis en repositorio local; se repetirá la búsqueda antes de F10.

---

## 3. Recomendación: el aporte nuevo concreto

**Propuesta:** construir el primer **mapa de costos y prueba de banco verificados por máquina** de la paradoja del examen sorpresa, con dos ejes complementarios:

1. **Anatomía del choque (MUS/MSS para *N* días):**
   - Z3 (en Python) enumera exhaustivamente los **choques mínimos (MUS)** y las **posiciones coherentes máximas (MSS)** del conjunto `{E, S, K-Anuncio, T, Cierre, Obs, Ret, KK, Éxito, Clásica}` para `N = 1, 2, 3, 5`.
   - Lean 4 certifica por inducción los teoremas generales para todo `N ≥ 1` (sin `sorry` ni axiomas extra) y exhibe un **contramodelo explícito** cada vez que se retira una pieza necesaria.

2. **Matriz de banco `7 Familias × 10 Pruebas (C1–C10)`:**
   Probamos cada una de las 7 familias con el mismo protocolo fijo (combinando los criterios de Wright–Sudbury 1977 y Marcoci 2010 con las variaciones recalcitrantes clásicas), más la verificación directa de los teoremas centrales de **Gerbrandy (2007)**, **Baltag et al. (KR 2022)** y **Dietzfelbinger (2026)**.

| Código | Prueba (criterio o variación recalcitrante) | Fuente del requisito | Qué mide |
|---|---|---|---|
| **C1** | ¿El anuncio resulta satisfacible (existe un modelo consistente)? | Marcoci 2010, p. 17 (1) | Si evita el colapso lógico inmediato. |
| **C2** | ¿El profesor puede cumplir el anuncio *después* de anunciarlo? | Marcoci 2010, p. 17 (2) | Si sobrevive al acto de anunciar. |
| **C3** | ¿El alumno aprende *algo* no trivial del anuncio (reduce sus posibilidades)? | Marcoci 2010, p. 17 (5) | Si la información sirve para algo o queda vacía. |
| **C4** | ¿Conserva lógica clásica, factividad `T` y cierre deductivo `K`? | Estándar epistémico | El precio lógico/epistémico de la solución. |
| **C5** | ¿"Sorpresa" sigue valiendo *después* de anunciar (no solo antes)? | Baltag et al. 2022, §5 | Si el profesor dice verdad sobre el futuro real. |
| **C6** | ¿Resuelve la variante de **1 día** ("regalo de cumpleaños")? | Quine 1953 / Marcoci 2010, p. 10 | Detecta soluciones que dependen de `N ≥ 2`. |
| **C7** | ¿Resuelve la **baraja de Ayer / sobre sellado** (sin profesor ni futuro abierto)? | Ayer 1973 / Marcoci 2010, pp. 12, 14 | Pone a prueba a Quine (familia 2) y a los no predeterministas (familia 7). |
| **C8** | ¿Resuelve el **estudiante designado sincrónico** (sin paso del tiempo)? | Sorensen 1988 / Marcoci 2010, pp. 10–11, 14 | Pone a prueba las salidas de pérdida de memoria/retención (familia 3). |
| **C9** | ¿Resuelve la versión **condicional** ("si hay examen, será sorpresa")? | Sorensen 1988 / Marcoci 2010, p. 10 | Elimina soluciones que dependen de `E` (seguridad de que habrá examen). |
| **C10** | ¿Resuelve la **garantía de retención** de Chihara y/o la **topología infinita**? | Chihara 1985 / Baltag et al. 2022, §4 | Evalúa si el mecanismo escala fuera de los 5 días discretos. |

**Infraestructura (reutilizando `problems/philosophy-fitch-knowability/`):**
- **Lean 4 `v4.33.1` sin Mathlib** (inmersión semántica superficial: compilación en decenas de segundos, sin descargas pesadas).
- **Z3 (`z3-solver==5.4.1.0`) en Python** para enumerar MUS/MSS y buscar contramodelos finitos.
- **Isabelle/HOL (`Isabelle2026`) + Nitpick**, como segundo motor independiente para los 10–15 teoremas y contramodelos críticos (recomendado, siguiendo la lección de Oppenheimer y Zalta ya documentada en el diario de la Bella Durmiente).

**Qué NO prometemos:** no elegimos por decreto qué definición de "saber" o "sorpresa" es la "única correcta". Separamos estrictamente los teoremas certificados por máquina de la interpretación filosófica `(a)/(b)/(c)` (que se argumenta aparte en F8).

---

## 4. Hoja de ruta por fases (con paradas obligatorias)

- **Regla de parada:** al terminar cada fase nos detenemos a esperar la aprobación de Luis. No se avanza de fase automáticamente.
- **Tope de cómputo:** si se usa GitHub Actions, máximo **4 máquinas** en paralelo (`max-parallel: 4`) en un workflow propio (`filosofia-examen-sorpresa.yml`), sin tocar workflows de otros problemas y sin cancelar corridas sin consultar a Luis.
- **Uso eficiente:** compilar solo los archivos cambiados durante el desarrollo; la compilación completa desde cero se hace una sola vez al final (F9). Sin `/swarm` ni agentes en paralelo.

| Fase | Qué se hace | Criterio de "terminado" |
|---|---|---|
| **F0. Herramientas** | Crear estructura de `problems/philosophy-surprise-exam/` (`lean/`, `z3/`, `isabelle/` si se aprueba, `textos/`, `resultados/`), Lean 4 `v4.33.1` sin Mathlib, Z3 en Python y workflow `filosofia-examen-sorpresa.yml` con `max-parallel: 4`, rechazo de `sorry` y revisión de `#print axioms`. | Un archivo Lean trivial compila limpio (sin `sorry`) y Z3 corre una prueba de humo. **Parada.** |
| **F1. Textos y citas** | Extraer en `textos/citas.md` el pasaje exacto (autor, obra, página o sección) de cada premisa, familia y prueba C1–C10, marcando `[DIRECTA]` (textos abiertos) o `[INDIRECTA]` (textos de pago). | Tabla `ítem → autor/obra/página → marca → fórmula prevista` revisable por un filósofo. **Parada.** |
| **F2. Pre-registro** | Congelar el §7 de este diario con las fórmulas exactas fijadas en F1 (incluida la batería C1–C10 y las predicciones H1–H6). | Commit fechado antes de iniciar F3. **Parada.** |
| **F3. Núcleo y MUS/MSS** | (i) Z3 enumera MUS/MSS para `N = 1, 2, 3, 5`; (ii) Lean 4 certifica los teoremas generales para todo `N ≥ 1` (incluyendo la distinción `N = 1` vs. `N ≥ 2`) y exhibe contramodelos al quitar cada pieza. | Salidas JSON/MD reproducibles de Z3 + teoremas Lean sin `sorry` ni axiomas extra. **Parada.** |
| **F4. Las 7 familias** | Formalizar cada familia en Lean 4 / Z3: (1) autorreferencia vía lógica de demostrabilidad abstracta GL/HBL; (2) Quine/Binkley/Chow/Williams; (3) Wright–Sudbury/revisión; (4) Gerbrandy PAL + Baltag et al. topología finita/infinita; (5) no-KK / cierre; (6) Kritchman–Raz abstracto + Dietzfelbinger proposicional/S5; (7) Beth–Kripke / constructivo (Ramezanian 2013). | Cada familia tiene archivo compilable con teorema de consistencia/inconsistencia de su anuncio. **Parada.** |
| **F5. Batería C1–C10** | Evaluar cada familia contra las 10 pruebas C1–C10; generar `resultados/matriz.md` donde cada celda enlace a su teorema o contramodelo. | Matriz completa 7 × 10 con cada celda certificada (teorema o contramodelo) o marcada explícitamente como fuera de alcance semántico. **Parada.** |
| **F6. Abogado del diablo** | Para cada celda en que una solución rival pierda una prueba en F5, construir la **mejor versión caritativa** posible de esa solución (por ejemplo: versión de Quine con confianza parcial, versión de Gerbrandy con anuncios secuenciales o condicionados, lectura de Dietzfelbinger restringida a juegos estratégicos, versión constructiva con futuros abiertos vs. cerrados, lectura de Wright–Sudbury con creencia en vez de conocimiento) y volver a correr la batería. | Cada réplica caritativa formalizada, citada y comparada en `resultados/abogado_del_diablo.md`. **Parada.** |
| **F7. Segundo motor** *(si Luis aprueba Isabelle)* | Replicar en Isabelle/HOL + Nitpick los 10–15 teoremas y contramodelos clave (núcleo `N = 1, 2`, PAL de Gerbrandy, núcleo perfecto finito vs. infinito, lectura existencial de Dietzfelbinger). | Coincidencia total de veredictos entre Lean/Z3 e Isabelle/Nitpick. **Parada.** |
| **F8. Clasificación (aparte)** | Argumentar en `textos/clasificacion.md` si el resultado es `(a)`, `(b)` o `(c)` en cada nivel, separado estrictamente de los teoremas. | Documento que distingue "qué probó la máquina" de "qué interpretamos". **Parada.** |
| **F9. Revisión y auditoría** | Redactar `REVIEW.md` adversarial, `GUIA-AUDITORIA.md` con pruebas de sabotaje (quitar una premisa, cambiar una regla de actualización, alterar una cita) y `reproducir.sh`. Hacer la única compilación completa desde cero. | Todo compila desde cero sin `sorry` y listo para la auditoría independiente de Claude. **Parada.** |
| **F10. Paper ES/EN** *(solo tras auditoría)* | Redactar papers en español e inglés (LaTeX con `lmodern`) para público culto no especialista, con anexo técnico. Único autor: Ing. Luis Campozano, MBA (ORCID 0009-0008-4424-9090). Un solo párrafo de "Contribuciones y uso de IA" con el nombre exacto del modelo Gemini y de la sesión auditora de Claude, terminando con *"Ningún modelo de IA figura como autor"*. | PDFs compilados tras atender la auditoría de Claude; integración y publicación a cargo de otra sesión. |

---

## 5. Recursos y decisiones que necesito de Luis

1. **Alcance del proyecto:** ¿apruebas la **versión completa** (las 7 familias, F0–F10) o prefieres una **versión enfocada** (Plan B: 5 familias con fuentes abiertas directas: autorreferencia abstracta, Quine/Williams, Gerbrandy PAL + Baltag et al. topología, Dietzfelbinger 2026 + Kritchman–Raz abstracto, y constructiva de Ramezanian 2013)?
2. **Segundo motor independiente (F7):** ¿apruebas incluir Isabelle/HOL (`Isabelle2026`) + Nitpick para re-verificar los 10–15 resultados clave (como se hizo en Fitch)?
3. **Acceso a textos de pago (opcional):** si tienes acceso institucional (por ejemplo, ESPOL) a alguno de los textos cerrados clave —en especial **Gerbrandy (2007)**, **Binkley (1968)**, **Quine (1953)**, **Halpern y Moses (1986)**, **Sorensen (1988)**, **Williamson (2000)** o **Vinogradova (2023)**—, nos permitiría pasar esas citas de `[INDIRECTA]` a `[DIRECTA]`. Si no tienes acceso, seguiremos el mismo criterio honesto que en Fitch: citas `[DIRECTA]` de los 12 textos abiertos y citas `[INDIRECTA]` declaradas explícitamente para el resto.

---

## 6. Riesgos y plan alternativo

| Riesgo | Probabilidad | Mitigación |
|---|---|---|
| **1. Versión de paja** (formalizar una caricatura que ningún filósofo defiende) | Media (algunos clásicos son de pago) | Regla estricta: ninguna premisa sin autor, obra y página en F1 (`textos/citas.md`); priorizar fuentes abiertas directas; fase **F6 Abogado del diablo** obligatoria; auditoría independiente de Claude enfocada en fidelidad textual. |
| **2. Trabajo ya publicado** | Media (ya hallamos 3 trabajos mecanizados: Breitner 2016, Vinogradova 2023, Coquand 2026) | Citar los tres desde el primer día y delimitar con precisión el vacío: ninguno hace mapa comparativo multi-familia ni MUS/MSS ni matriz C1–C10 ni verifica Baltag et al. (2022) / Dietzfelbinger (2026). Repetir la búsqueda antes de F10. |
| **3. Resultado trivial** ("solo muestra que hay varias lecturas") | Media-baja | El aporte técnico no es decir "depende de cómo definas sorpresa", sino certificar (i) los MUS/MSS para todo `N ≥ 1`, (ii) la asimetría `N = 1` vs. `N ≥ 2`, (iii) los teoremas de imposibilidad sobre C1–C10 y (iv) las propiedades exactas de Baltag et al. (2022) y Dietzfelbinger (2026). |
| **4. Artefacto de codificación** (como Oppenheimer y Zalta 2011) | Media | Doble/triple verificación independiente (Z3 + Lean 4 + Isabelle/Nitpick) y pruebas de sabotaje en `GUIA-AUDITORIA.md` (F9). |
| **5. Sobrecosto de gödelización completa en Lean 4** | Alta si se intenta codificar aritmética completa | No re-mecanizar la codificación de Gödel en Lean 4 (eso ya lo hicieron Breitner 2016 en Isabelle y Coquand 2026 en Agda). Para Fitch y Kritchman–Raz usar **lógica de demostrabilidad abstracta** (axiomas de Hilbert–Bernays–Löb / GL) con el lema diagonal como hipótesis explícita declarada y referenciada a esos dos trabajos. |

**Planes alternativos:**
- **Plan B (alcance enfocado):** reducir F4 a las **5 familias con fuentes abiertas directas** (autorreferencia vía GL/HBL, Quine/Williams, PAL + topología de Baltag et al. 2022, Dietzfelbinger 2026 + Kritchman–Raz 2010, y constructiva de Ramezanian 2013), manteniendo F3, F5, F6, F8 y F9 completos.
- **Plan C (pivote a salida (a) técnica):** si antes o durante F1 apareciera un mapa comparativo ya verificado por máquina, pivotar el aporte a **arbitrar por máquina un choque técnico puntual** entre **Baltag et al. (KR 2022)** y **Dietzfelbinger (2026)** —en concreto, comprobar formalmente en qué condiciones la lectura existencial `◇σ` conserva o pierde todo contenido informativo (criterio C3) y si ambos enfoques coinciden o discrepan sobre el mismo modelo de *N* días.

---

## 7. Borrador de pre-registro (antes de formalizar nada; se congela en F2)

**Hipótesis pre-registradas `[HIPÓTESIS, todas NO VERIFICADO]`:**

- **H1 (Núcleo general para todo `N ≥ 1`):** El conjunto completo `{E, S_auto, K-Anuncio, T, Cierre, Ret, Obs, KK}` es inconsistente para todo `N ≥ 1`; retirar al menos una pieza de cada MUS abre un modelo explícito certificable en Lean 4.
- **H2 (Asimetría `N = 1` vs. `N ≥ 2`):** Para `N = 1` basta un subconjunto tipo Moore (`E + S + K-Anuncio + T + Cierre`), sin usar `Obs`, `Ret` ni `KK`; a partir de `N ≥ 2` aparecen MUS que necesariamente involucran `Obs` y `Ret` (o la persistencia dinámica del anuncio).
- **H3 (PAL no autorreferencial — Gerbrandy 2007):** Una única actualización pública `[SURPRISE]` sobre el modelo S5 de `N` días elimina únicamente el último día `N` y mantiene los días `1, ..., N − 1` posibles; iterar la actualización elimina un día adicional por paso hasta vaciar el modelo tras `N` iteraciones (*extinción*).
- **H4 (Topología del núcleo perfecto — Baltag et al. KR 2022):** En la topología evidencial finita de `N` días, el núcleo perfecto `d_∞(X)` es vacío (inconsistencia autorreferencial). En cambio, en un espacio sin puntos aislados (por ejemplo, intervalos abiertos sobre los racionales o una estructura densa apropiada), `d_∞(X)` puede ser no vacío: luego la autorreferencia por sí sola **no** es la única causa de la contradicción.
- **H5 (Lectura existencial — Dietzfelbinger 2026):** Debilitar el anuncio de `□σ` a `◇σ` preserva simultáneamente lógica clásica, poder deductivo completo y autorreferencia sin contradicción, pero paga el costo demostrable de violar **C3** (no reduce el conjunto de mundos posibles respecto a `K_{A_R} = R`).
- **H6 (Teorema de mapa de costos sobre C1–C10):** Ninguna de las 7 familias satisface simultáneamente C1–C10 sin renunciar a alguna propiedad clásica o criterio de adecuación; al menos dos familias resultan formalmente consistentes pero pagan costos distintos e incomparables.

**Qué contaría como cada salida (interpretación, se argumentará aparte en F8):**
- **(a) Se resolvió:** una única familia satisface toda la batería C1–C10 sin violar sus propias premisas declaradas (o todas las rivales resultan internamente inconsistentes).
- **(b) Queda un hecho empírico o matemático por saber:** la elección entre las soluciones sobrevivientes depende de una cuestión externa a la lógica misma (por ejemplo, si el futuro está físicamente predeterminado o qué topología de observaciones/memoria posee un agente real).
- **(c) Elección entre axiomas o definiciones igualmente coherentes:** dos o más familias son consistentes y satisfacen subconjuntos distintos e incomparables de C1–C10, de modo que adoptar una exige renunciar explícitamente a un criterio o axioma que otra sí conserva.

**Regla anti-sesgo:** una vez congelado en F2, no se cambiará la lista C1–C10 ni las fórmulas de F1 tras ver salidas de Z3 o Lean 4 sin registrar la modificación con fecha y motivo como desviación explícita en este diario.

---

## 8. Estado al cierre de la sesión 1 (Primera Entrega)

- **Hecho:**
  - Rama `antigravity/examen-sorpresa` creada desde `main` (sin tocar `main`, otras carpetas ni el `README.md`).
  - Tablero `problems/philosophy-surprise-exam/TABLERO.md` creado y actualizado (horas de Ecuador, UTC−5).
  - Este diario con vocabulario y analogías de planta, disección completa (anuncio, tabla hacia atrás, `N = 1` y `N = 2`, 7 familias, metaparadoja de Chow y variaciones recalcitrantes), revisión de literatura (31 referencias verificadas, 12 leídas total o parcialmente, 3 formalizaciones por máquina identificadas), recomendación, hoja de ruta F0–F10 con paradas, riesgos, planes alternativos B/C y borrador de pre-registro (H1–H6).
- **No hecho (a propósito, según lo pedido):** cero código Lean, cero scripts Z3, cero teorías Isabelle, cero workflows de GitHub Actions y cero corridas de cómputo.
- **Pendiente de Luis (parada obligatoria):**
  1. Aprobar alcance completo (7 familias) o enfocado (Plan B, 5 familias abiertas).
  2. Aprobar o no el segundo motor independiente (Isabelle/HOL + Nitpick en F7).
  3. Indicar si tiene acceso a alguno de los textos clave de pago listados en §5.

---

## 9. Sesión 2 — Fase F0: Herramientas e infraestructura

- **Fecha y hora (Ecuador, UTC−5):** `2026-12-21 14:47–14:48`.
- **Decisiones aprobadas por Luis antes de iniciar F0:**
  1. **Alcance completo:** las **7 familias** y las fases **F0–F10** completas. En las familias sin texto abierto, usar marca `[INDIRECTA]` declarada explícitamente y señalarlo tanto en la matriz como en el paper.
  2. **Segundo motor independiente (F7):** aprobado **Isabelle/HOL (`Isabelle2026`) + Nitpick** para los 10–15 resultados críticos. Contingencia acordada: si la instalación se complica o consume demasiado, anotarlo en `TABLERO.md` y seguir sin él.
  3. **Acceso a fuentes:** Luis no cuenta con acceso institucional. En F1 se buscarán primero versiones abiertas de los autores (preprints, PhilPapers, repositorios universitarios); si no existen, se usará `[INDIRECTA]` declarada como en Fitch.
- **Archivos e infraestructura creados (sin formalizar la paradoja todavía):**
  - `problems/philosophy-surprise-exam/.gitignore` (ignora `__pycache__/` y `lean/.lake/`).
  - `problems/philosophy-surprise-exam/lean/lean-toolchain` (`leanprover/lean4:v4.33.1`, sin Mathlib).
  - `problems/philosophy-surprise-exam/lean/lakefile.toml` y `lean/lake-manifest.json` (generado por `lake build`).
  - `problems/philosophy-surprise-exam/lean/SurpriseExam.lean` y `lean/SurpriseExam/Basico.lean` (teorema trivial `SurpriseExam.prueba_trivial : True := trivial`).
  - `problems/philosophy-surprise-exam/lean/teoremas.txt` (lista inicial con `SurpriseExam.prueba_trivial`).
  - `problems/philosophy-surprise-exam/z3/humo.py` (prueba determinista `sat`/`unsat`).
  - Carpetas rastreadas con `.gitkeep`: `isabelle/`, `textos/` y `resultados/`.
  - `.github/workflows/filosofia-examen-sorpresa.yml` (modelado sobre `filosofia-fitch.yml`, `max-parallel: 4`, filtrado a `problems/philosophy-surprise-exam/**` y al propio workflow; revisa `sorry`, `sorryAx`, que la cantidad de salidas de `#print axioms` coincida con `teoremas.txt` y que solo se usen axiomas estándar; el trabajo `isabelle` sale en limpio mientras no haya archivos `*.thy`).
- **Verificación local ejecutada en la VM:**
  - **Z3:** `pip3 install z3-solver==5.4.1.0` y `python3 -I z3/humo.py` → `Z3 version: 5.4.1`, `OK: Z3 operativo` (código `0`).
  - **Lean 4:** `elan` instalado en `~/.elan/bin`; `lake build` descargó `leanprover/lean4:v4.33.1` y compiló `SurpriseExam.Basico` (246 ms) y `SurpriseExam` (197 ms) (`Build completed successfully (4 jobs)`).
  - **Auditoría de axiomas y ausencia de `sorry`:** `'SurpriseExam.prueba_trivial' does not depend on any axioms`; sin `sorryAx` ni palabra `sorry` en `*.lean`; `OK: todos los teoremas usan solo axiomas estándar de Lean (o ninguno).`
- **No hecho (a propósito en F0):** ninguna formalización de la paradoja, ningún archivo `isabelle/*.thy` ni descarga de `Isabelle2026` hasta F7.
- **Parada obligatoria:** F0 completada; esperando aprobación de Luis para iniciar **F1 (Textos y citas exactas en `textos/citas.md`)**.

---

## 10. Sesión 3 — Fase F1: Textos y citas exactas

- **Fecha y hora (Ecuador, UTC−5):** `2026-12-21 15:04`.
- **Cierre de F0 en CI (aprobado por Luis):** corrida de GitHub Actions **`50884496610`** (workflow `filosofia-examen-sorpresa`, push `140f638c`) completada con **3/3 trabajos en verde**: `verificar (lean)` (`31 s`), `verificar (z3)` (`12 s`) y `verificar (isabelle)` (`10 s`, omitido automáticamente mientras no existan archivos `*.thy`).
- **Política aplicada en F1:** siguiendo la indicación de Luis (sin acceso institucional), se buscaron primero versiones abiertas de los autores (preprints, arXiv, repositorios universitarios, archivos docentes y enciclopedias abiertas) y se utilizó la marca **`INDIRECTA`** declarada donde no se localizó copia abierta del original (mismo criterio honesto que en `problems/philosophy-fitch-knowability/textos/citas.md`).
- **Fuentes abiertas leídas directamente (`DIRECTA`):** se consolidaron **15 fuentes abiertas** en la sección 0 de `problems/philosophy-surprise-exam/textos/citas.md` (entre ellas, 8 textos ascendidos desde `[NO LEÍDO COMPLETO]`: Kaplan y Montague 1960, Binkley 1968, Wright y Sudbury 1977, Sorensen 1982, Halpern y Moses 1986, Chow 1998/v4 2011, Ramezanian 2013 y Breitner 2016; además del artículo *"KK Principle"* de la IEP para reconstruir la Familia 5). Con ello, **6 de las 7 familias** cuentan con al menos una formalización primaria `DIRECTA`; únicamente la **Familia 5** y los clásicos tras muro de pago permanecen bajo `INDIRECTA` declarada.
- **Entregable creado:** `problems/philosophy-surprise-exam/textos/citas.md` (y se retiró `textos/.gitkeep`).
- **Conteos verificados sobre `textos/citas.md` (38 entradas totales):**
  - **§1 Núcleo (14 entradas):** `6` `DIRECTA` puras, `8` mixtas (`DIRECTA / INDIRECTA`), `0` `INDIRECTA` puras.
  - **§2 Las 7 familias (14 variantes):** `6` `DIRECTA` puras, `5` mixtas (`DIRECTA / INDIRECTA`), `3` `INDIRECTA` puras (`F3-KB`, `F5-KK`, `F5-NC`).
  - **§3 Batería C1–C10 (10 pruebas):** `5` `DIRECTA` puras, `4` mixtas (`DIRECTA / INDIRECTA`), `1` `INDIRECTA` pura (`C9`).
  - **Total general (38 entradas):** **`17` `DIRECTA` puras**, **`17` mixtas (`DIRECTA / INDIRECTA`)** y **`4` `INDIRECTA` puras**.
- **Correcciones y datos bibliográficos completados en F1 (respecto a §2.1):**
  - **Sorensen (1982):** el volumen correcto es **60(4):355–362** (*"Recalcitrant Variations of the Prediction Paradox"*, DOI `10.1080/00048408212340761`); el PDF escaneado trae una errata de imprenta ("Vol. 69, No. 4") que se propagó a Chow (1998) y Wikipedia.
  - **Chihara (1985):** el rango correcto es **47(2):191–199** (DOI `10.1007/BF00354146`, confirmado por Chow 2011 y PhilSci-Archive 19303; corrige el `19–26` procedente de Wikipedia que quedó anotado en §2.1).
  - **Datos completados de fuentes secundarias:** Cohen (1950, *Mind* 59(233):85–87), Weiss (1952, *Mind* 61(242):265–269), Ayer (1973, *Mind* 82(325):125–126, DOI `10.1093/mind/LXXXII.325.125`), McLelland y Chihara (1975, *JPL* 4(1):71–89), Levy (2009, *SJP* 47(2):131–158, DOI `10.1111/j.2041-6962.2009.tb00088.x`) y Baltag y Smets (2010, NASSLLI, citado vía Marcoci 2010).
- **No hecho (a propósito en F1):** no se escribió código Lean, Z3 ni Isabelle, ni se modificó el borrador de pre-registro (§7); todas las afirmaciones lógicas siguen **`[NO VERIFICADO]`**.
- **Parada obligatoria:** F1 completada; esperando aprobación de Luis para avanzar a **F2 (Pre-registro congelado en el diario)**.

---

## 11. Sesión 4 — Fase F2: PRE-REGISTRO CONGELADO (21-dic-2026, antes de cualquier formalización de fondo)

- **Fecha y hora (Ecuador, UTC−5):** `2026-12-21 15:17`.
- **Cierre de F1 en CI (aprobado por Luis):** corrida de GitHub Actions **`50887552037`** (commit `36099471`, workflow `filosofia-examen-sorpresa`) completada con **3/3 trabajos en verde**: `verificar (lean)` (`26 s`), `verificar (isabelle)` (`15 s`, omitido automáticamente sin `*.thy`) y `verificar (z3)` (`11 s`).
- **Alcance de esta congelación:** esta sección **reemplaza y congela** el borrador del §7 tras incorporar los textos exactos de F1 (`problems/philosophy-surprise-exam/textos/citas.md`) y las **4 correcciones indicadas por Luis** antes de congelar. **Todas las afirmaciones lógicas e hipótesis siguen `[NO VERIFICADO]`** hasta F3–F7.

### 11.1 Marcos formales previstos para F3–F4 `[SUPUESTO]`

- **M1 (Epistémico temporal / multiagente y operadores generalizados para MUS/MSS):** tipo de mundos `W`, proposiciones de día `E_d` (`1 ≤ d ≤ N`) y operadores indexados `K_d` (en inmersión superficial de Kripke normal en Lean 4, y en álgebras/vecindades finitas en Z3 para poder activar o desactivar independientemente `T`, `D`, `Cierre`, `Obs`, `Ret`, `KK` y `Éxito`). Cubre `H1a`, `H2`, Familias 2, 3 y 5 (`F5-KK`, más `F5-NC` en apéndice).
- **M2 (Demostrabilidad abstracta HBL/GL + lema diagonal como hipótesis explícita):** predicado abstracto `Pr` con condiciones/reglas de Hilbert–Bernays–Löb (`R1`, `K`, `4`) y `Con(T,S) := ¬Pr(⊥)`, sin re-gödelizar aritmética completa en Lean 4 (referenciando a Breitner 2016 en Isabelle y Coquand 2026 en Agda). Cubre `H1b`, Familia 1 (`F1-KM`, `F1-FB`, `F1-HM`) y `F6-KR`.
- **M3 (Dinámica PAL y topología evidencial):** modelos S5 con operador de anuncio público `[φ]ψ` (`F4-PAL`, Gerbrandy 2007) y espacios topológicos evidenciales `(X, T)` con base fuerte `B`, derivada de Cantor `d(A)` y núcleo perfecto `d_∞(A) = νP.(A ∩ d(P))` (`F4-TOP`, Baltag et al. KR 2022, tanto en `N` días discretos como en espacios infinitos y sin puntos aislados). Cubre `H3`, `H4` y `C10b`.
- **M4 (Proposicional/S5 existencial y constructivo Beth–Kripke):**
  - **M4a** (`F6-DZ`, Dietzfelbinger 2026): universo `R = D ∪ {none}`, `Ax_=1`, `K_𝒜`, `D^𝒜_surpr` y versión modal S5 (`□σ` frente a `◇σ`/`□◇σ`). Cubre `H5`.
  - **M4b** (`F7-RAM`, Ramezanian 2013): modelos Beth–Kripke con lógica epistémica constructiva `IS6` y actualización `CEPAL`, sin `Clásica`.

### 11.2 Hipótesis pre-registradas congeladas `[HIPÓTESIS; todas NO VERIFICADO]`

- **H1a (Núcleo epistémico temporal con `S` no autorreferencial y `K_d`, para todo `N ≥ 1`):** En lógica epistémica temporal clásica (`Clásica`), `E ∧ S` por sí solo es **satisfacible** (si falta `K-Anuncio`), pero el conjunto suficiente `{E, S, K-Anuncio, T, Cierre, Obs, Ret, KK}` —donde `K-Anuncio := K_0(E ∧ S)`— y su variante doxástica con `D` en lugar de `T` son **inconsistentes** para todo `N ≥ 1`. En `H1a`, **`K-Anuncio` es necesario** en los MUS epistémicos; retirar al menos una pieza de cada MUS abre un modelo explícito certificable en Lean 4.
- **H1b (Núcleo sintáctico autorreferencial con `S_auto` y `Pr`, para todo `N ≥ 1`):** Bajo el lema diagonal (hipótesis explícita) y las reglas HBL (`R1`, `K`, `4` sobre `Pr`, más `Clásica`), `S_auto` refuta su propia verdad (`⊢ ¬S_auto`, como en `F1-FB` y en `I2'` de `F1-HM`) para todo `N ≥ 1`. **En `H1b`, `K-Anuncio` NO es necesario** (tampoco se requiere factividad `T` sobre `Pr`): la inconsistencia ya reside en la propia definición autorreferencial de `S_auto` con `Pr`, por lo que añadir `K-Anuncio` sería estrictamente redundante para derivar `⊥`. Retirar la autorreferencia o debilitar la demostrabilidad (`I3'`/`I4'` en `F1-HM`, `Con(T,S)` en `F6-KR`) abre modelos consistentes.
- **H2 (Asimetría `N = 1` vs. `N ≥ 2` y distinción *conjunto suficiente* vs. *MUS*):**
  - *Redundancia bajo `T`:* con `K-Anuncio := K_0(E ∧ S)` y factividad `T`, las premisas separadas `E` y `S` se deducen de `K-Anuncio + T` (vía distribución sobre conjunción) y resultan **redundantes**. Por tanto, `{E, S, K-Anuncio, T, Cierre}` es un **conjunto suficiente** para derivar `⊥` en `N = 1`, pero **no es un MUS**.
  - *Para `N = 1`:* existen **MUS** de tipo Moore que no usan `Obs`, `Ret` ni `E`/`S` como premisas independientes —en concreto `{K-Anuncio, T, Cierre}` (sin `KK`) y `{K-Anuncio, D, Cierre, KK}` (Binkley 1968, p. 130)—. Si además se desdobla `K-Anuncio` en `K_0(E)` y `K_0(S)`, aparece también el MUS `{E, S, K_0(E)}` sin `T` ni `Cierre`.
  - *Para `N ≥ 2`:* con `K-Anuncio := K_0(E ∧ S)` y `S` no autorreferencial, ningún subconjunto puramente estático evaluado en `t = 0` basta; todo **MUS** involucra necesariamente acoplamiento entre días (`Obs` y `Ret` —o anticipación `A5b` / persistencia `Éxito`—), mientras `E` y `S` siguen siendo redundantes siempre que `K-Anuncio` y `T` estén presentes. En F3, Z3 enumerará exhaustivamente todos los MUS y MSS exactos para `N = 1, 2, 3, 5`.
- **H3 (PAL no autorreferencial — `F4-PAL`, Gerbrandy 2007):** Una única actualización `[SURPRISE]` sobre el modelo S5 de `N` días elimina exactamente el último día `N` y deja posibles `{1, …, N−1}`; iterar `N` actualizaciones vacía el modelo (*extinción*).
- **H4 (Topología evidencial y núcleo perfecto — `F4-TOP`, Baltag et al. KR 2022):** En la topología evidencial finita de `N` días (`B = {O_1, …, O_N}` con `O_i = {x_j : i ≤ j}`), `‖0⊤‖ = X \ {x_N}` y `‖⊙⊤‖ = d_∞(X) = ∅` (y en `Infinite Surprise`, `d_∞(A) = ∅` en rango 3). En cambio, en espacios sin puntos aislados (p. ej., intervalos abiertos racionales en `ℝ`/`ℚ` o un bloque indiscreto no-`T_0` con al menos 2 mundos), `d_∞(X) = X ≠ ∅`: la autorreferencia por sí sola **no** produce contradicción sin una topología dispersa.
- **H5 (Lectura existencial — `F6-DZ`, Dietzfelbinger 2026):** Debilitar el anuncio de `□σ` a `◇σ` (o `□◇σ` en S5) conserva simultáneamente lógica clásica, cierre deductivo completo y autorreferencia sin contradicción, pero incurre en un **`FALLO DESCUBIERTO`** en **`C3`** (no reduce `K_{𝒜_R} = R`).
- **H6 (Mapa de costes sobre `C1–C10`, separando fallos por diseño de fallos descubiertos):** Ninguna de las 7 familias logra `PASA` simultáneamente en las 11 pruebas congeladas (`C1–C9`, `C10a`, `C10b`). Al distinguir explícitamente los **`FALLO POR DISEÑO`** (costes declarados por la propia familia al rechazar esa regla o criterio —p. ej., `F1` en `C1–C2`, `F4-PAL` en `C5`, `F7-RAM` en `C4`, y `F5-NC` [apéndice] en `C4`—) de los **`FALLO DESCUBIERTO`** (costes o límites no declarados certificados por máquina ante `C3` o las variaciones recalcitrantes `C6–C10b`), al menos dos familias consistentes del cuerpo principal pagan perfiles de costes distintos e incomparables.

### 11.3 Batería congelada `C1–C10` (11 pruebas sin `"y/o"`) y rúbrica de veredictos

| Código | Prueba | Regla operativa congelada para F5 | Marca en `citas.md` |
|---|---|---|---|
| `C1` | Satisfacibilidad del anuncio | `Sat(Anuncio)` | `DIRECTA` |
| `C2` | Ejecutabilidad post-anuncio | `Sat([Anuncio]E)` (o ejecución compatible con la emisión del anuncio) | `DIRECTA` |
| `C3` | Contenido informativo no trivial | Reducción estricta del espacio de posibilidades (`K_después ⊊ K_antes`) | `DIRECTA` |
| `C4` | Clásica + factividad `T` + cierre `K` | Validez simultánea de `φ ∨ ¬φ`, `Kφ → φ` y `(K(φ → ψ) ∧ Kφ) → Kψ`. Los fallos de familias que rechazan explícitamente alguna de estas reglas se marcan **`FALLO POR DISEÑO`** | `DIRECTA` |
| `C5` | Vigencia post-anuncio de "sorpresa" | `[Anuncio]Sorpresa` o punto fijo autorreferencial `⊙⊤` (no mera verdad pre-anuncio) | `DIRECTA` |
| `C6` | Variante de 1 día (Moore) | `N = 1`: `E_1 ∧ ¬K_0 E_1`, sin `Obs`, `Ret` ni `KK` | `DIRECTA / INDIRECTA` |
| `C7` | Baraja de Ayer / sobre sellado | `E` fijado físicamente de antemano (`L = D`), sin futuro abierto ni falibilidad del profesor | `DIRECTA / INDIRECTA` |
| `C8` | Estudiante designado sincrónico | Multiagente sin paso del tiempo, ni `Ret`, ni `KK`; fórmula `(2)` en `KT` | `DIRECTA / INDIRECTA` |
| `C9` | Examen sorpresa condicional | `"Si hay examen, será sorpresa"` (`E → S`), sin exigir `E` | `INDIRECTA` |
| `C10a` | Garantía de retención de Chihara | `Ret` garantizado externamente por el escenario (bloquea pérdida de conocimiento previo) | `INDIRECTA` |
| `C10b` | Topología evidencial infinita | Escalabilidad a espacios infinitos: *(i)* `Infinite Surprise` (`d_∞(A) = ∅`, rango 3) y *(ii)* espacio sin puntos aislados (`d_∞(X) = X ≠ ∅`) | `DIRECTA` |

**Rúbrica congelada de 4 veredictos:**
- **`PASA`**: existe prueba o testigo formal que certifica el cumplimiento.
- **`FALLO POR DISEÑO`**: la variante rechaza *explícitamente* esa regla o criterio como parte de su mecanismo declarado (precio asumido, no fallo oculto).
- **`FALLO DESCUBIERTO`**: contramodelo o teorema de imposibilidad certificado por máquina que refuta una propiedad que la variante *no* declaró renunciar.
- **`FUERA DE ALCANCE`**: el formalismo carece de la estructura semántica mínima para decidir la prueba sin añadir supuestos ajenos.

### 11.4 Reconstrucciones secundarias y decisión de apéndice

- **Etiqueta obligatoria:** en `textos/citas.md` (y en F4, F5, matriz y paper F10), **`F3-KB`**, **`F5-KK`** y **`F5-NC`** quedan marcadas como **`INDIRECTA — reconstrucción propia a partir de fuente secundaria`**.
- **Relegación de `F5-NC` a apéndice:** tras verificar nuevamente `http://danielimmerman.com/research.html` (menciona "Preprint" sin enlace PDF indexado), PhilPapers y PhilArchive el 21-dic-2026, no se localizó copia abierta de Immerman (2017) más allá de la mención de una oración en SEP §1. Por ello **`F5-NC` sale del cuerpo principal** y se documentará únicamente en un apéndice (salvo aparición posterior de fuente primaria, registrada como desviación fechada).
- **Conteo verificado en `problems/philosophy-surprise-exam/textos/citas.md` tras las correcciones de F2 (39 entradas):**
  - **§1 Núcleo (14):** `6` `DIRECTA`, `8` mixtas (`DIRECTA / INDIRECTA`), `0` `INDIRECTA` puras.
  - **§2 Las 7 familias (14 variantes; 13 en cuerpo principal + `F5-NC` en apéndice):** `6` `DIRECTA`, `5` mixtas, `3` `INDIRECTA` puras (`F3-KB`, `F5-KK`, `F5-NC`).
  - **§3 Batería `C1–C10` (11 pruebas: `C1–C9`, `C10a`, `C10b`):** `6` `DIRECTA`, `3` mixtas, `2` `INDIRECTA` puras (`C9`, `C10a`).
  - **Total general (39 entradas):** **`18` `DIRECTA` puras**, **`16` mixtas** y **`5` `INDIRECTA` puras**.

### 11.5 Criterio congelado de clasificación `(a)/(b)/(c)` (interpretación aparte en F8)

- **Nivel 1 (núcleo: `H1a`, `H1b`, `H2`):**
  - **(a)** si `H1a`, `H1b` y `H2` quedan decididas por máquina sin axiomas extra ni `sorry`, delimitando con precisión los MUS/MSS para todo `N ≥ 1` (y si alguna hipótesis falla, se reporta el resultado real como hallazgo).
- **Nivel 2 (comparación de las familias del cuerpo principal sobre las 11 pruebas congeladas):**
  - **(a)** si una única familia consistente obtiene `PASA` en las 11 pruebas (o sin ningún `FALLO POR DISEÑO` ni `FALLO DESCUBIERTO`), o si todas las rivales resultan internamente inconsistentes.
  - **(b)** si distinguir entre las familias sobrevivientes depende de un hecho empírico o matemático externo a la lógica misma (p. ej., si el futuro está físicamente fijado o qué topología de observaciones/memoria posee un agente real).
  - **(c)** si dos o más familias consistentes del cuerpo principal obtienen subconjuntos distintos e incomparables de `PASA` (separando sus `FALLO POR DISEÑO` de sus `FALLO DESCUBIERTO`), de modo que elegir una obliga a pagar un coste que otra evita.

### 11.6 Congelación y regla anti-sesgo

- **Artefactos congelados antes de F3:** `problems/philosophy-surprise-exam/textos/citas.md` y este **§11**.
- **Regla anti-sesgo:** cualquier modificación posterior a `H1a–H6`, a las 11 pruebas `C1–C9 / C10a / C10b`, a la rúbrica de 4 veredictos o a las fórmulas de `textos/citas.md` tras ver salidas de Z3, Lean 4 o Isabelle deberá registrarse con fecha y motivo como **desviación explícita** en este diario.
- **No hecho (a propósito en F2):** no se escribió código Lean, Z3 ni Isabelle de F3–F7.
- **Parada obligatoria:** F2 congelada en un commit fechado; esperando aprobación de Luis para iniciar **F3 (Núcleo y MUS/MSS en Z3 y Lean 4)**.

---

## 12. Sesión 5 — Fase F3a: Núcleo y MUS/MSS en Z3 (`N = 1, 2, 3`)

- **Fecha y hora (Ecuador, UTC−5):** `2026-12-21 15:30`.
- **Cierre de F2 en CI (aprobado por Luis):** commit congelado **`003bd2ad`**, corrida de GitHub Actions **`50889925943`** (workflow `filosofia-examen-sorpresa`) completada con **3/3 trabajos en verde**: `verificar (z3)` (`12 s`), `verificar (lean)` (`26 s`) y `verificar (isabelle)` (`9 s`, omitido automáticamente sin `*.thy`).
- **Archivos entregados (cero cambios en Lean 4):**
  - `problems/philosophy-surprise-exam/z3/nucleo_mus.py` (`z3-solver==5.4.1.0`, semilla fija `0`, tiempo total `11.691 s`, con verificador independiente en Python puro para cada testigo `SAT` y verificación de dualidad MUS/MSS).
  - `problems/philosophy-surprise-exam/resultados/nucleo_mus.json` y `problems/philosophy-surprise-exam/resultados/nucleo_mus.md` (se retiró `resultados/.gitkeep`).
- **Alcance declarado de cada pieza (Global vs. Local):**
  - Hechos contingentes (`E`, `S`, `K_Anuncio`): siempre **locales** en el mundo real `w0 = 0`.
  - Reglas epistémicas (`T`, `D`, `Obs`, `Ret`/`Ret_ant`, `KK`): evaluadas en **Régimen G** (globales: `∀w ∈ W`), **Régimen L** (locales en `w0`) y **Régimen M** (una sola regla debilitada a local por corrida). `Cierre` se mantiene global (ley de marco Kripke) cuando está activo; cuando falta `Cierre`, Capa 2 usa operadores booleanos arbitrarios sobre `P(W)`.
- **Advertencia de rigor (`UNSAT acotado`):** todo **`UNSAT`** reportado en F3a es **`acotado`** (`M = 1..5` en Capa 1 Kripke; `M = 2..3` en Capa 2 `P(W)` y `H1b`): **no** es prueba general para cardinalidad arbitraria ni para todo `N ≥ 1` (esa certificación corresponde a Lean 4 en **F3b**).
- **Controles obligatorios verificados:**
  - **Prueba cruzada interna Capa 1 vs. Capa 2 (`Cierre` activo):** `14/14` coincidencias exactas.
  - **Control de Luis en `N = 1`:** `{Cierre, E, K_Anuncio, S}` (sin `T`, `D` ni `KK`) **sí** aparece como MUS exacto tanto en Régimen G como en Régimen L, junto a `{Cierre, K_Anuncio, T}` y `{Cierre, D, KK, K_Anuncio}`.
  - **Demostración explícita de `UNSAT acotado`:** en `N = 1`, `{Cierre, D, E, K_Anuncio}` da **`UNSAT` acotado para `M ≤ 2`**, pero **`SAT` para `M = 3`** (testigo real verificado en `nucleo_mus.json`: `E_0 = {0, 2}`, `¬E_0 = {1}`, `R_0 = {0 → 2, 1 → 2, 2 → 1}`).

### 12.1 Resultados exactos de `H1a` / `H2` (Regímenes G y L, `N = 1, 2, 3`)

| Régimen | `N` | Llamadas Z3 | MUS (`UNSAT acotado`) | MSS (`SAT` verificado) |
|---|---|---|---|---|
| G (global) | `1` | `98` | `{Cierre, K_Anuncio, T}`; `{Cierre, D, KK, K_Anuncio}`; `{Cierre, E, K_Anuncio, S}` | `6` MSS (máx. `8` piezas) |
| G (global) | `2` | `20` | `{Cierre, D, KK, K_Anuncio, Obs, Ret}`; `{Cierre, KK, K_Anuncio, Obs, Ret, T}`; `{Cierre, E, KK, K_Anuncio, Obs, Ret, S}` | `7` MSS (máx. `8` piezas) |
| G (global) | `3` | `20` | `{Cierre, D, KK, K_Anuncio, Obs, Ret}`; `{Cierre, KK, K_Anuncio, Obs, Ret, T}`; `{Cierre, E, KK, K_Anuncio, Obs, Ret, S}` | `7` MSS (máx. `8` piezas) |
| L (local `w0`) | `1` | `98` | `{Cierre, K_Anuncio, T}`; `{Cierre, D, KK, K_Anuncio}`; `{Cierre, E, K_Anuncio, S}` | `6` MSS (máx. `8` piezas) |
| L (local `w0`) | `2` | `1` | *ninguno (conjunto completo SAT)* | `1` MSS (las `9` piezas, `M = 2`) |
| L (local `w0`) | `3` | `1` | *ninguno (conjunto completo SAT)* | `1` MSS (las `9` piezas, `M = 2`) |

### 12.2 Sensibilidad mixta (Régimen M) y `Ret` (`A5a`) vs. `Ret_ant` (`A5b`)

- **Régimen M (`N = 2` y `N = 3`, partiendo de las 9 piezas globales):**
  - Solo `T` local → `UNSAT acotado (M ≤ 5)`.
  - Solo `D` local → `UNSAT acotado (M ≤ 5)`.
  - Solo **`KK`** local → `UNSAT acotado (M ≤ 5)`.
  - Solo **`Obs`** local → **`SAT`** (`M = 2`).
  - Solo **`Ret`** local → **`SAT`** (`M = 3`).
- **`Ret_ant` (Binkley `A5b`: `K_r φ → K_r K_t φ`) en Régimen G (`N = 2` y `N = 3`, `26` llamadas Z3 c/u):**
  - **2 MUS** (`6` MSS): `{Cierre, K_Anuncio, Obs, Ret, T}` y `{Cierre, D, KK, K_Anuncio, Obs, Ret}`.
  - `{Cierre, E, KK, K_Anuncio, Obs, Ret_ant, S}` (sin `T` ni `D`) pasa a ser **`SAT`**.

### 12.3 Resultados exactos de `H1b` (`S_auto` con `Pr` extensional, `M = 2..3`)

- Para **`N = 1, 2, 3`** (`92` llamadas Z3 c/u, `4` MSS):
  - `{Diag_global, R1_Pr, S_true}` (**sin `K_Anuncio_Pr`**, ni `K_Pr`, ni `4_Pr`, ni `T_Pr`, ni `Con_Pr`).
  - `{Con_Pr, Diag_global, K_Anuncio_Pr, R1_Pr}` (secundario: al omitir `S_true`, `Diag_global + R1_Pr` fuerza `S = ⊥` y `Pr(S)` choca con `Con_Pr`).
  - `{Diag_global, K_Anuncio_Pr, R1_Pr, T_Pr}` (secundario: ídem, chocando con `T_Pr`).

### 12.4 Cotejo honesto frente al pre-registro congelado (§11) y desviaciones/hallazgos fechados

- **Diferimiento aprobado (`2026-12-21`):** `N = 5` se difiere en F3a según lo autorizado por Luis; Lean 4 certificará el caso general `N ≥ 1` en **F3b**.
- **Hallazgo/ampliación en `H2` (`2026-12-21`):** además de `{Cierre, K_Anuncio, T}` y `{Cierre, D, KK, K_Anuncio}`, aparece el MUS **`{Cierre, E, K_Anuncio, S}`** (sin `T`, `D` ni `KK`) en `N = 1`, y su equivalente **`{Cierre, E, KK, K_Anuncio, Obs, Ret, S}`** en `N = 2, 3` (con `Ret` simple). No figuraba en la lista preliminar de §11.2, y se incorpora como hallazgo verificado en Z3 (pendiente de prueba general en F3b).
- **Hallazgo en Régimen M (`2026-12-21`):** bajo `Ret` simple (`A5a`), **solo `Obs` y `Ret`** necesitan validez global (saberse en otros mundos); debilitar individualmente `T`, `D` o incluso **`KK`** a alcance local (`w0`) mantiene el conjunto completo en `UNSAT acotado` incluso en `N = 3`.
- **Hallazgo en `Ret_ant` (`2026-12-21`):** sustituir `A5a` por `A5b` absorbe `KK` en el MUS con `T`, lo conserva en el MUS con `D` y elimina el MUS `{E, S, ...}` (sin `T` ni `D`, `R_0 ∘ R_1 ⊆ R_0` no implica `R_1(w0, u) → R_0(w0, u)`).
- **Hallazgo en `H1b` (`2026-12-21`):** confirma en semántica extensional que **`K_Anuncio_Pr` no es necesario para refutar `S_true`** (`{Diag_global, R1_Pr, S_true}` es MUS), pero documenta dos precisiones que no estaban en la aserción preliminar: *(i)* al no fijar `S_true`, `K_Anuncio_Pr` entra en dos MUS secundarios con `Con_Pr` y `T_Pr`; *(ii)* en `P(W)` extensional basta `R1_Pr` (sin `K_Pr` ni `4_Pr`), a diferencia de la derivabilidad sintáctica (Fitch/Breitner, F4).
- **Parada obligatoria:** F3a completada; cero archivos Lean modificados; esperando aprobación de Luis para iniciar **F3b (Lean 4: teoremas generales para todo `N ≥ 1` y certificación de contramodelos)**.

---

## 13. Sesión 6 — Fase F3b: Núcleo general (`N ≥ 1`) y contramodelos en Lean 4

- **Fecha y hora (Ecuador, UTC−5):** `2026-12-21 20:01`.
- **Cierre de F3a en CI (aprobado por Luis):** commit **`02215cd6`**, corrida de GitHub Actions **`50892468390`** (workflow `filosofia-examen-sorpresa`) completada con **3/3 trabajos en verde**: `verificar (z3)` (`26 s`), `verificar (lean)` (`22 s`) y `verificar (isabelle)` (`9 s`, omitido automáticamente sin `*.thy`).
- **Recursos de la máquina virtual (Punto 7 de Luis, salida literal):**
  - `nproc`:
    ```text
    4
    ```
  - `free -h`:
    ```text
                   total        used        free      shared  buff/cache   available
    Mem:            15Gi       589Mi        15Gi        14Mi       149Mi        15Gi
    Swap:          8.0Gi          0B       8.0Gi
    ```
  - `df -h`:
    ```text
    Filesystem      Size  Used Avail Use% Mounted on
    tmpfs           7.9G  296K  7.9G   1% /run
    /dev/vda         98G   12G   82G  13% /overlay
    overlay          98G   12G   82G  13% /
    tmpfs           7.9G   15M  7.9G   1% /.vm
    tmpfs           7.9G     0  7.9G   0% /dev/shm
    tmpfs           5.0M     0  5.0M   0% /run/lock
    tmpfs           7.9G  4.0K  7.9G   1% /var/lib/systemd
    julesfs        1004G   44G  961G   5% /.vm/virtiofs
    /dev/loop0      258M  258M     0 100% /mnt/disks/antigravity_plugins
    /dev/loop1      375M  375M     0 100% /mnt/disks/gcloud
    ```

### 13.1 Corrección en el generador Z3 (`Ret_ant` en §4.2 y aclaración `H1b`, Puntos 4 y 5)

- En `problems/philosophy-surprise-exam/z3/nucleo_mus.py` (no a mano en los resultados):
  - Se añadió `PIEZAS_H1A_ANT = ["E", "S", "K_Anuncio", "T", "D", "Cierre", "Obs", "Ret_ant", "KK"]` y se manejó `Ret_ant` explícitamente en los resolvedores y verificadores, de modo que la tabla **§4.2** de `resultados/nucleo_mus.md` muestra `{Cierre, K_Anuncio, Obs, Ret_ant, T}` y `{Cierre, D, KK, K_Anuncio, Obs, Ret_ant}` (corrigiendo el rótulo previo `Ret`).
  - Se ajustó la nota metodológica de **§5 (`H1b`)** para dejar explícito que la versión extensional sobre `P(W)` es **solo exploratoria** (no resultado principal) y que la prueba sintáctica con `K_Pr` y `4_Pr` corresponde a **F4**.
- Regenerado `resultados/nucleo_mus.json` y `resultados/nucleo_mus.md` mediante `python3 -I z3/nucleo_mus.py` (`Z3 5.4.1`, semilla `0`, **`15.270 s`**, código de salida `0`, todas las aserciones y el control `14/14` Capa 1 vs. Capa 2 en verde).

### 13.2 Núcleo general `N ≥ 1` en Lean 4 (`SurpriseExam/Nucleo.lean`)

`[VERIFICADO: Lean 4 v4.33.1, 26/26 teoremas en teoremas.txt, sin sorry, sin native_decide, solo axiomas estándar]`

- **Hipótesis mínimas comprobadas (Punto 1):** para todo `N ≥ 1` (`hN : 0 < N`, mundo real `w0`), bastan **`Obs_global`** y **`Ret_global`**, junto con **`T_w0_t0`**, **`D_w0_t0`** y **`KK_w0_t0`** restringidos **únicamente a `w0` y a `t = 0`**. Ninguna de estas hipótesis requirió fortalecerse.
- **Inducción general y los 3 choques mínimos de F3a (Puntos 1 y 2):**
  - `eliminacion_hacia_atras` y `R0_vacia`: prueban que `K_Anuncio`, `Obs_global`, `Ret_global` y `KK_w0_t0` vacían por completo la relación epistémica inicial `R_0 w0`.
  - `choque_general_T` (con `T_w0_t0`), `choque_general_D` (con `D_w0_t0`) y `choque_general_ES` (con `E_exacto w0` y `S w0`, sin `T` ni `D`).
- **Anticipación de Binkley `Ret_ant` (`A5b`):**
  - `eliminacion_RetAnt` y `solo_dia0_RetAnt`: bajo `Ret_ant_w0_r0` (solo en `w0`, `r = 0`), todo mundo accesible en `t = 0` solo puede tener examen en `d = 0`.
  - `choque_general_RetAnt_T` (**sin `KK`**) y `choque_general_RetAnt_D_KK` (con `D_w0_t0` y `KK_w0_t0`).
- **Caso `N = 1` aparte (Punto 2):**
  - `choque_n1_T` (`{Cierre, K_Anuncio, T_w0_t0}`) y `choque_n1_ES` (control de Luis `{Cierre, E, S, K_Anuncio}`), ambos **sin `Obs`, sin `Ret` y sin `KK`**.
  - `choque_n1_D_KK` (`{Cierre, D_w0_t0, KK_w0_t0, K_Anuncio}`, Binkley 1968, p. 130), **sin `Obs` ni `Ret`**.

### 13.3 Contramodelos certificados en Lean 4 (`SurpriseExam/Contramodelos.lean`)

`[VERIFICADO: Lean 4 v4.33.1, sin sorry, sin native_decide, solo axiomas estándar]`

- **Una pieza retirada por contramodelo (Punto 3):**
  - `cm_sin_K_Anuncio` (`∀ N ≥ 2`, `W = Fin N`).
  - `cm_sin_Obs` (`∀ N ≥ 2`, `W = Fin 2`).
  - `cm_sin_Ret` (`∀ N ≥ 2`, `W = Fin 3`).
  - `cm_sin_KK` (`∀ N ≥ 2`, `W = Fin 3`, refuta incluso `KK_w0_t0`).
  - `cm_sin_T_D_S` (`∀ N ≥ 1`, `W = Fin 1`).
  - `cm_sin_T_D_E` (`∀ N ≥ 1`, `W = Fin 1`).
  - `cm_sin_Cierre` (`∀ N ≥ 1`, `W = Fin 2`, `ModeloAlg` con operador `k_no_cierre` no normal): nota explícita de rigor — `Obs` se enuncia para `0 < t.val`, coincidiendo exactamente con `z3/nucleo_mus.py` línea 249 (`for t in range(1, N):`), ya que en `t = 0` no hay días previos que observar y `k_no_cierre` no satisface `K_0(⊤)`.
- **Regímenes local / mixto y `Ret_ant`:**
  - `cm_regimen_local` (`∀ N ≥ 2`, `W = Fin 2`): coincide con `cm_sin_Obs`; satisface `Obs_local 0` y además `T`, `D`, `Ret` y `KK` **globales** (más fuerte aún, pues implican sus versiones locales en `w0`).
  - `cm_solo_Ret_local` (`∀ N ≥ 2`, `W = Fin 3`): coincide con `cm_sin_Ret`; satisface `Ret_local 0` con `Obs`, `T`, `D` y `KK` globales.
  - `cm_RetAnt_ES` (`∀ N ≥ 2`, `W = Fin 2`): certifica que con `Ret_ant_global` (`A5b`), `{Cierre, E, S, K_Anuncio, Obs, Ret_ant, KK}` es satisfacible sin `T` ni `D`.
- **Artefacto acotado `N = 1` (Punto 3):**
  - `cm_n1_M3_Cierre_D_E_KAnuncio` (`W = Fin 3`, `E_0 = {0, 2}`, `R_0 = {0→2, 1→2, 2→1}`): testigo certificado en Lean de `{Cierre, D, E, K_Anuncio}` en `M = 3`.
  - `imposible_n1_M2_Cierre_D_E_KAnuncio` (`W = Fin 2`): prueba que el mismo conjunto es imposible en `M = 2`.
  - `cm_n1_M2_Cierre_D_S_KAnuncio` (`W = Fin 2`, `E_0 = {1}`, `R_0 = {0→1, 1→0}`): testigo del 6.º MSS (`{Cierre, D, S, K_Anuncio}`) en `M = 2`.

### 13.4 Auditoría de axiomas y endurecimiento del CI (Punto 6)

- **`lake build`:** `Build completed successfully (6 jobs)`, `0` errores, `0` advertencias.
- **Guardias de limpieza:** `grep -rn --include='*.lean' -w sorry` → `0` coincidencias; `grep -rn --include='*.lean' -w native_decide` → `0` coincidencias (se sustituyó la mención literal en comentarios de cabecera por "sin tácticas de decisión nativa").
- **Resumen `#print axioms` (`26/26` teoremas de `teoremas.txt`):**
  - Sin axiomas (`1`): `SurpriseExam.prueba_trivial`.
  - `[propext]` (`2`): `cm_sin_T_D_S`, `cm_sin_T_D_E`.
  - `[propext, Quot.sound]` (`6`): `choque_n1_T`, `cm_sin_Obs`, `cm_regimen_local`, `cm_sin_KK`, `cm_n1_M3_Cierre_D_E_KAnuncio`, `cm_n1_M2_Cierre_D_S_KAnuncio`.
  - `[propext, Classical.choice, Quot.sound]` (`17`): `eliminacion_hacia_atras`, `R0_vacia`, `choque_general_T`, `choque_general_D`, `choque_general_ES`, `eliminacion_RetAnt`, `solo_dia0_RetAnt`, `choque_general_RetAnt_T`, `choque_general_RetAnt_D_KK`, `choque_n1_ES`, `choque_n1_D_KK`, `cm_sin_K_Anuncio`, `cm_sin_Ret`, `cm_solo_Ret_local`, `cm_sin_Cierre`, `cm_RetAnt_ES`, `imposible_n1_M2_Cierre_D_E_KAnuncio`.
- **Hallazgo y mejora en `.github/workflows/filosofia-examen-sorpresa.yml`:** Lean 4 parte en 3 líneas el `#print axioms` de `imposible_n1_M2_Cierre_D_E_KAnuncio`, lo que habría omitido la verificación de su lista de axiomas con el parser de una sola línea. Se reemplazó por un regex multilínea (`re.S`) que además comprueba el orden y los nombres exactos de `teoremas.txt`, y se añadió la guardia `! grep -rn --include='*.lean' -w native_decide`. Validado localmente (`OK: 26/26`).

### 13.5 Aclaración sobre `H1b` (Punto 4) y parada obligatoria

- **No presentado como resultado principal:** la formalización extensional de `H1b` sobre `P(W)` realizada en F3a tiene carácter estrictamente exploratorio (en `P(W)` basta `R1_Pr`). La demostración sintáctica general con `K_Pr` y `4_Pr` (Fitch 1964 / Breitner 2016) se realizará en **F4**.
- **Parada obligatoria:** F3b completada (commit y corrida CI registrados en `TABLERO.md`); esperando aprobación de Luis para iniciar **F4 (Formalización de las 7 familias de soluciones)**.

---

## 14. Sesión 7 — Fase F4a: Familias 2, 3 y 4-PAL en Lean 4

- **Fecha y hora (Ecuador, UTC−5):** `2026-12-21 21:57`.
- **Cierre de F3b en CI (aprobado por Luis):** commit **`a19a35ac`**, corrida de GitHub Actions **`50940798918`** (workflow `filosofia-examen-sorpresa`) completada con **3/3 trabajos en verde**: `verificar (lean)` (`29 s`), `verificar (z3)` (`29 s`) y `verificar (isabelle)` (`9 s`, omitido automáticamente sin `*.thy`).
- **Archivos nuevos en Lean 4 (reutilizando `SurpriseExam.Nucleo` y `SurpriseExam.Contramodelos`):**
  - `problems/philosophy-surprise-exam/lean/SurpriseExam/Familia2.lean` (`11` teoremas: `F2-Q` y `F2-BC`).
  - `problems/philosophy-surprise-exam/lean/SurpriseExam/Familia3.lean` (`9` teoremas: `F3-WS` y `F3-KB`).
  - `problems/philosophy-surprise-exam/lean/SurpriseExam/Familia4PAL.lean` (`9` teoremas: `F4-PAL`).
  - Actualizados `SurpriseExam.lean` y `teoremas.txt` (`26 + 29 = 55` teoremas).

### 14.1 Resumen verificado por variante (`[VERIFICADO: Lean 4 v4.33.1, 55/55 teoremas, sin sorry, sin native_decide, solo axiomas estándar]`)

| Variante | Texto citado (autor, obra, pág./secc.) | Marca de fidelidad | Premisa / regla que abandona | Modelo explícito verificado | Qué se pierde / coste certificado en Lean 4 |
|---|---|---|---|---|---|
| **`F2-Q`** (Quine / Williams) | Williams 2007 (§§II, VIII, X); K&M 1960 (pp. 80–82); W&S 1977 (pp. 48–49); Quine 1953 (pp. 65–66) | `DIRECTA` (Williams, K&M, W&S) / `INDIRECTA` (Quine 1953) | Solo `K_Anuncio` (`K_0(E ∧ S)`) | `m_F2Q N` (`F2Q_modelo_S5`, `∀ N ≥ 1`): marco `S5` completo (`T, D, B, KK`), `Obs` y `Ret` globales, sorpresa en todo día incluido `N − 1` | Si el alumno sabe aunque sea `E_exacto` (`K_E`, p. ej. baraja de Ayer / sobre sellado `C7`), el último día deja de ser sorpresa (`F2Q_coste_KE_ultimo_dia`, `F2Q_coste_KE_n1`); incluso reteniendo `K_E`, `¬K_0 S` (`F2Q_coste_KE_sin_KS`) |
| **`F2-BC`** (Binkley `A5b`/`A5c` y Chow `(‡)`) | Binkley 1968 (pp. 129–135: `A1–A4, A5a–c`, pp. 130, 134–135); Chow 1998 (§3, pp. 7–9, `(‡)`); Sorensen 1982 (pp. 359–360) | `DIRECTA` | `A5a` (`Ret`) y `A5b` (`Ret_ant`), sustituidas por `A5c` (`J_r P → ¬J_r ¬J_t P`, correspondencia `F2BC_A5c_correspondencia`); en Chow `(‡)`, `K_a K_b (‡)` | `m_sin_Ret N` (`F2BC_binkley_A5c_modelo`, `∀ N ≥ 2`: `T, D, Obs, KK, A5c_global, K_Anuncio`); `m_chow_sin_KaKb` (`F2BC_chow_modelo_sin_KaKb`: `(‡)` y `K_b (‡)` verdaderos) | En `N = 1` (`C6`), `A5c_global` es vacua pero `K_Anuncio` sigue cayendo con `D + KK` (`F2BC_binkley_A5c_falla_n1`). En `Modelo2A` sincrónico (`C8`), `K_a K_b (‡)` es imposible en `KT` sin `Ret` ni `KK` (`F2BC_chow_KT`). Con `A5b`, `¬K_Anuncio` (`F2BC_binkley_A5b_niega_KAnuncio`) |
| **`F3-WS`** (Wright & Sudbury) | Wright & Sudbury 1977 (§III pp. 43–49, §V pp. 53–57, pp. 53–54); Chihara 1985 (vía Marcoci 2010, pp. 14–15) | `DIRECTA` (W&S) / `INDIRECTA` (Chihara) | `d(iv)` (`Ret`) y `d(vii)` (`Ret_ant`) | `m_sin_Ret N` en `w = 1` (`F3WS_modelo_perdida`, `∀ N ≥ 2`): cumple `d(i), d(ii), d(iii), d(v), d(vi)` y pierde `K_1(Anuncio)` al pasar de `t = 0` a `t = 1` | Pérdida forzada del conocimiento de `S` y `Anuncio` en la víspera del último día (`F3WS_perdida_conocimiento_ultimo_dia`). Si se repone `Ret` (garantía de Chihara `C10a`), vuelve `False` (`F3WS_coste_chihara_C10a`); en `N = 1` (`C6`) también cae (`F3WS_coste_n1_C6`) |
| **`F3-KB`** (Kripke / Baltag–Smets) | Marcoci 2010 (pp. 13–15, 18, citando Kripke 2011 n. 8 y Baltag & Smets 2010 cap. 3); resumen OUP de Kripke 2011 | **`INDIRECTA — reconstrucción propia a partir de fuente secundaria`** | Factividad de la creencia inicial (`B_0` en vez de `K_0`; `¬T_B`) y `K_0(E ∧ S_K)` | `m_F3KB_dos_niveles N` (`F3KB_modelo_dos_niveles`, `∀ N ≥ 1`: `K` es `S5+Obs+Ret` y `B` es `KD45+Obs+RM` por `F3KB_K_es_S5_Obs_Ret` y `F3KB_B_es_K45_Obs_RM`); `m_F3KB_derrota N` (`F3KB_modelo_derrota`, `∀ N ≥ 2`: evidencia derrota `B_{N−1} E`) | `B` no es factiva (`¬T_B`) y falla `K_0(E ∧ S_K)`. Además, si la sorpresa se lee doxásticamente (`S_B`) sobre cualquier modelo con orden fijo `rank` (monotonía racional AGM), `B_0(E ∧ S_B)` vuelve a colapsar para todo `N ≥ 1` (`F3KB_colapso_RM_doxastico`) |
| **`F4-PAL`** (Gerbrandy) | Baltag et al. KR 2022 (§4, pp. 38–39, reconstrucción de Gerbrandy 2007); Marcoci 2010 (cap. 3, p. 37); Gerbrandy 2007 | `DIRECTA` (Baltag et al., Marcoci) / `INDIRECTA` (Gerbrandy 2007) | `Éxito` (persistencia post-anuncio `[SURPRISE]SURPRISE`) | `paso_PAL (X_inicial N)` (`F4PAL_una_actualizacion`, `∀ N ≥ 1`: sobreviven `w < N − 1`; puente a `Nucleo.Modelo` en `F4PAL_puente_Nucleo`). Para `N ≥ 2` cumple consistencia e informatividad en 1 paso (`F4PAL_consistente_e_informativo_ge2`) | Falla `Éxito` / `C5` en el nuevo último día `N − 2` (`F4PAL_fallo_exito_C5`); en `N = 2` todo sobreviviente refuta `SURPRISE` (`F4PAL_n2_mooreano`); iterar `N` veces vacía el modelo (`F4PAL_iteracion_exacta`, `F4PAL_extincion` — **certifica `H3`**); en `N = 1` (`C6`) una sola actualización vacía el modelo (`F4PAL_fallo_n1_C6`) |

### 14.2 Cotejo frente a F2 y desviación fechada

- **Hipótesis `H3` (`F4-PAL`):** confirmada por máquina en Lean 4 para todo `N ≥ 1` (`F4PAL_una_actualizacion`, `F4PAL_iteracion_exacta`, `F4PAL_extincion`).
- **Desviación fechada (`2026-12-21`):** en `textos/citas.md` línea 71, la equivalencia abreviada de Gerbrandy omitía repetir el antecedente `(∧_{j<i} ¬p_j) →` al aplicar el axioma de reducción PAL `[φ]¬Kψ ↔ (φ → ¬K(φ → ψ))`. En `Familia4PAL.lean` se formaliza la forma exacta `SURPRISE_PAL_reducida` conservando `no_antes i w` y se demuestra `F4PAL_equivalencia_reduccion`. No se edita `textos/citas.md` para preservar la versión congelada en F2.

### 14.3 Auditoría de limpieza y axiomas

- **`lake build`:** `Build completed successfully (9 jobs)`, `0` errores, `0` advertencias.
- **Guardias:** `grep -rn --include='*.lean' -w sorry` → `0` coincidencias; `grep -rn --include='*.lean' -w native_decide` → `0` coincidencias.
- **`#print axioms` (`55/55` teoremas de `teoremas.txt`):**
  - Sin axiomas (`4`): `prueba_trivial`, `F2BC_chow_KT`, `F3KB_K_es_S5_Obs_Ret`, `F3KB_B_es_K45_Obs_RM`.
  - `[propext]` (`3`): `cm_sin_T_D_S`, `cm_sin_T_D_E`, `F2BC_chow_modelo_sin_KaKb`.
  - `[propext, Quot.sound]` (`11`): `choque_n1_T`, `cm_sin_Obs`, `cm_regimen_local`, `cm_sin_KK`, `cm_n1_M3_Cierre_D_E_KAnuncio`, `cm_n1_M2_Cierre_D_S_KAnuncio`, `F2Q_modelo_S5`, `F2Q_coste_KE_ultimo_dia`, `F2Q_coste_KE_n1`, `F3WS_perdida_conocimiento_ultimo_dia`, `F3WS_coste_n1_C6`.
  - `[propext, Classical.choice, Quot.sound]` (`37`): los `37` teoremas restantes.
- **Parada obligatoria:** F4a completada (commit y corrida CI en `TABLERO.md`); esperando aprobación de Luis para iniciar **F4b (Familia 1 y `F6-KR`, con la prueba sintáctica de `H1b` con `K_Pr` y `4_Pr`)**.


---

## 15. Sesión 8 — Fase F4b: Refuerzos de F4a, Familia 1 (`H1b` mínimo, `F1-KM`, `F1-HM`) y `F6-KR` en Lean 4

- **Fecha y hora (Ecuador, UTC−5):** `2026-12-21 23:12`.
- **Cierre de F4a en CI (aprobado por Luis):** commit **`d783561e`**, corrida de GitHub Actions **`50958762390`** (workflow `filosofia-examen-sorpresa`) completada con **3/3 trabajos en verde**: `verificar (lean)` (`30 s`), `verificar (z3)` (`20 s`) y `verificar (isabelle)` (`12 s`, omitido automáticamente sin `*.thy`).
- **Archivos nuevos / actualizados en F4b:**
  - Refuerzos de F4a: `problems/philosophy-surprise-exam/lean/SurpriseExam/Familia2.lean` (`m_semana`, `F2BC_semana_modelo`) y `problems/philosophy-surprise-exam/lean/SurpriseExam/Familia3.lean` (`F3WS_modelo_semana`, `existe_min_nat`, `F3KB_D_global_auto`, y eliminación de `hD` en `F3KB_colapso_RM_doxastico`).
  - Nuevos módulos Lean 4: `problems/philosophy-surprise-exam/lean/SurpriseExam/Familia1.lean` (`15` teoremas) y `problems/philosophy-surprise-exam/lean/SurpriseExam/F6KR.lean` (`4` teoremas).
  - Cableado: `SurpriseExam.lean` (imports `Familia1`, `F6KR`) y `teoremas.txt` (`55 + 22 = 77` teoremas).
  - Corrección fechada de `H1b`: `z3/nucleo_mus.py` (regenerados `resultados/nucleo_mus.json` y `resultados/nucleo_mus.md` en `13.531 s`, `14/14` cross-check OK; ningún número MUS/MSS cambió).
  - Sin cambios en `§§1–14` (en especial `§11` congelado) ni en `textos/citas.md`.

### 15.1 Paso 0 — Dos refuerzos a F4a (`2026-12-21`)

- **0(a) `m_semana N` (`∀ N ≥ 2`) sobre `Fin (N + 1)`** *(propuesto por la sesión coordinadora (Claude) y aprobado por Luis; corrección de atribución `2026-12-21`)* (`N` = sin examen; `E d w := w.val = d.val`; `t = 0`: `R w v := v.val < N ∨ w.val = N`; `t ≥ 1`: igual que `m_F2Q`):
  - En **`F2BC_semana_modelo`** (`Familia2.lean`) y **`F3WS_modelo_semana`** (`Familia3.lean`) se prueba que `m_semana N` satisface `T`, `D`, `KK`, `Obs` y `A5c` globales; refuta `Ret_global` y `Ret_ant_global` (y `Ret_ant_w0_r0` en `0`); cumple `E_exacto`, `S` y `K_Anuncio` en **todo** día `d < N` (superando la limitación de `m_sin_Ret N`, que solo permitía examen en días `0` y `1`); y pierde `K(Anuncio)` en la víspera del último día `N − 1`.
  - Se convierte en el modelo principal de `F2-BC (A5c)` y `F3-WS`, conservando intactos todos los teoremas previos de F4a.
- **0(b) Eliminación de `hD` en `F3KB_colapso_RM_doxastico` (`Familia3.lean`)** *(propuesto por la sesión coordinadora (Claude) y aprobado por Luis; corrección de atribución `2026-12-21`)*:
  - Se prueba `existe_min_nat` (buen orden en `Nat` por inducción fuerte, sin Mathlib) y **`F3KB_D_global_auto`**: como `R_K` es reflexiva y `rank : W → Nat` toma valores naturales, todo mundo alcanza un mundo accesible de rango mínimo, por lo que `M.aModeloB.D_global` vale automáticamente para todo `ModeloPlaus`.
  - Se eliminó la hipótesis redundante `hD` de `F3KB_colapso_RM_doxastico`.

### 15.2 Paso 1 — Base sintáctica inductiva modular (`Familia1.lean`)

- **Sintaxis y derivabilidad puras:** fórmulas modales parametrizadas `Form ι` (`bot`, `atom`, `imp`, `box`) y derivabilidad inductiva `Prov Γ R Δ φ` (deducción natural clásica; **no** se usa `Pr` extensional sobre conjuntos de mundos).
- **Interruptores separados (`Reglas`):** `usarR1`, `usarK`, `usar4`, `usarLob`, `usarT`, `usarS2`, `usarS3`. `R` es índice de `Prov` para que `rS3` (Kaplan–Montague `S3`) invoque únicamente el cálculo proposicional puro `{}` sobre `Γ`.
- **Semántica y corrección:** `evalK` multi-modal, `sound_base` (para `{}`), `sound_GL` (para cualquier marco transitivo y conversamente bien fundado), y el marco finito canónico `Rel_GL2` (`Fin 2`, `0 → 1`, transitivo, irreflexivo y bien fundado).
- **No vacuidad del lema diagonal (hipótesis explícita):**
  - Sintáctica: **`F1_diagonal_instancia_sintactica`** demuestra `Prov (fun _ => False) rSoloR1 [] (diag_FB N .bot)` (la instancia `S = ⊥` es derivable en `rSoloR1` sin axiomas extra).
  - Semántica en marco `GL` finito: **`F1_diagonal_modelo_GL_finito`** (`∀ N ≥ 1`) exhibe en `Rel_GL2` (`0 → 1`) un átomo distinto de `⊥` (`S = atom (N + 10)`) que satisface `E_unico_f N` en `0` y `diag_FB N S` en ambos mundos.

### 15.3 Paso 2 — `H1b` y `F1-FB` mínimos, refinamiento fechado y cotejo con Breitner (2016)

- **Conjetura propuesta por la sesión coordinadora (Claude) y aprobada por Luis, CONFIRMADA (`∀ N ≥ 1`, incluso `∀ N : Nat`; corrección de atribución `2026-12-21`):** **`F1FB_H1b_minimo`** prueba `Prov (fun φ => φ = diag_FB N S) rSoloR1 [] S.neg` usando **únicamente** lógica proposicional clásica, el lema diagonal `diag_FB N S` y la regla **`R1`** (`usarK = false`, `usar4 = false`, `usarLob = false`, `usarT = false`, `usarS2 = false`, `usarS3 = false`, y sin `K_Anuncio`). **Alcance de la novedad (`2026-12-21`):** Breitner (2016) ya usa solo `R1` (`proved-imp-proved-PfP`) con 2 días; lo que se agrega en F4b es la prueba para todo `N ≥ 1` y los contramodelos de minimalidad.
- **Refinamiento fechado de `H1b` (`2026-12-21`) y corrección en `nucleo_mus`:** en F3a/F3b se conjeturó que la prueba sintáctica de `H1b` requeriría `K_Pr` y `4_Pr` además de `R1`. En F4b queda demostrado que `K_Pr` y `4_Pr` **no** hacen falta. Se actualizó con fecha `2026-12-21` la nota metodológica de `z3/nucleo_mus.py` (línea 924) y se regeneró `resultados/nucleo_mus.md` (línea 82) y `resultados/nucleo_mus.json` (`13.531 s`), sin tocar el `§11` congelado.
- **Contramodelos de minimalidad:**
  - Sin diagonal: **`F1FB_contramodelo_sin_diagonal`** (`∀ N ≥ 1`) prueba en `Rel_GL2` que ni siquiera `GL` completo (`rGL`) deriva `¬S`.
  - Sin `R1`: **`F1FB_contramodelo_sin_R1`** (`∀ N ≥ 1`) define `eval_sin_R1` (toda `Pr φ` falsa) y prueba que incluso con `diag_FB N S`, `K_Pr`, `4_Pr`, `Löb` y `T` (`rSinR1`), no se deriva `¬S`.
- **Comparación exacta con Breitner (2016, AFP `Surprise_Paradox`, pp. 4–5):**
  - `lemma 7`: definición diagonal (`P 0` desplegada).
  - `lemma 8`: `{} ⊢ (P AND Neg Q1) IMP Q2` (`propositional-calculus 7-E`).
  - `lemma 10`: `{} ⊢ PfP «(P AND Neg Q1) IMP Q2»` (`using 8 by (rule proved-imp-proved-PfP)` — regla **`R1`**).
  - `lemma 11`: `{} ⊢ P IMP Q1` (`propositional-calculus 7-E 10-I`).
  - `lemma 12`: `{} ⊢ PfP «P IMP Q1»` (`using 11 by (rule proved-imp-proved-PfP)` — regla **`R1`**).
  - `lemma 13`: `{} ⊢ Neg P` (`propositional-calculus 7-E 10-I 12-I`).
  - **Cero** usos de `K_Pr` o `4_Pr` (Breitner ya logra la derivación de 2 días solo con `R1`; aquí se extiende a todo `N ≥ 1` y se añaden los contramodelos de minimalidad).

### 15.4 Paso 3 — `F1-KM` (Kaplan y Montague 1960, pp. 83–89)

- **`D3` (pp. 83–84, ecuación `(12)`):** **`F1KM_refuta_D3`** prueba `B1 ∧ B2 ∧ B3 ∧ B4 ⊢ ¬D3` en el lenguaje tri-modal (`pr`, `ks`, `km`) usando únicamente `diag_D3`, lógica proposicional clásica y `R1` sobre `pr` (`rSoloR1`, **sin axiomas de Lean**).
- **El Conocedor `D5` (pp. 87–88):** **`F1KM_D5_inconsistente`** prueba que `diag_D5` (`D5 ↔ K(¬D5)`) junto con `S1` (`T`), `S2` (`K(Kφ → φ)`) y `S3` (cierre bajo implicación derivable en `{}`) deriva `⊥` (`rKM_all`, **sin axiomas de Lean**).
- **Independencia por pares (pp. 88–89):**
  - **`F1KM_D5_modelo_S2_S3`** (sin `S1`): 1 mundo irreflexivo (`V = True`), satisface `diag_D5`, `S2`, `S3`; refuta `S1` en `⊥`; no deriva `⊥`.
  - **`F1KM_D5_modelo_S1_S3`** (sin `S2`): 2 mundos (`0 → 0`, `0 → 1`, `V(D5) = {1}`), satisface `diag_D5` en ambos, `S1` y `S3` en `0`; refuta `S2` en `0` para `¬D5`; no deriva `⊥`.
  - **`F1KM_D5_modelo_S1_S2`** (sin `S3`): interpretación sintáctica `eval_S1_S2` (`Pr φ` vale iff `isS1 φ = true`), satisface `diag_D5`, `S1` y `S2`; refuta `S3`; no deriva `⊥`.

### 15.5 Paso 4 — `F1-HM` (Halpern y Moses 1986, pp. 290–295)

Cotejo fórmula a fórmula con `surprise-test.pdf` (pp. 290–295):

- **`I1'`** (`E_unico_f N`, p. 290): exactamente un día de examen en `{0, …, N − 1}`.
- **`I2'`** (ecuación `(*)`, p. 291): **`F1HM_I2_inconsistente`** prueba `⊢ ¬(I1' ∧ I2')` solo desde `diag_HM_I2` y `R1` (`rSoloR1`). Semánticamente, `I2_sem N := no_antes_f N` realiza el punto fijo bajo la semántica universal `S5` de §4 (p. 295, `evalHM`, probada equivalente a `evalK` universal en `evalHM_eq_evalK`).
- **`I3'`** (pp. 292–293, condicionada a `Con(I1' ∧ I2')`): **`F1HM_I3_consistente_todos_dias`** (`∀ N ≥ 1`) prueba que `I1' ∧ I3'` es consistente con **todo** día `d ∈ {0, …, N − 1}`.
- **`I4'`** (p. 293, `I3'` más la condición bajo `Con(I1')`): **`F1HM_I4_descarta_ultimo`** (`∀ N ≥ 1`) deriva `I4' → ¬E_{N−1}` solo con `Con(I1')` (`A3`) y `R1`; **`F1HM_I4_consistente_salvo_ultimo`** (`∀ N ≥ 2`) prueba que `I1' ∧ I4'` es consistente con `{0, …, N − 2}` y descarta `N − 1`.
- **`I5'`** (ecuación `(**)`, pp. 293–294): **`F1HM_I5_sin_solucion`** prueba `⊢ ⊥` desde `diag_HM_I5`, `Con(I1')` (`A3`), `R1` y `T` (dual de `A1`). **Ajuste F4b:** se estrechó `rHM_I5` a `{ usarR1 := true, usarT := true }`, ya que `K_Pr` tampoco se usa en la derivación.

### 15.6 Paso 5 — `F6-KR` (Kritchman y Raz 2010, `arXiv:1011.4974`, pp. 6–8): hipótesis adicional y marca para auditoría

- **Citas textuales verificadas de `arXiv:1011.4974`:**
  - **p. 6 (ítem 2):** *"2. On Tuesday night, the students are able to prove that the exam will be held on Wednesday, but they are also able to prove for some other day that the exam will be held on that day. (Note that this possibility can only occur if the system is inconsistent, and is in fact equivalent to the inconsistency of the system)."*
  - **p. 7 (paso `Con(T, S) → m ≠ 5`):** *"As before, m ≥ 5 together with m ∈ {1,...,5} imply m = 5. Hence, PrT,S (pm ≥ 5 → m = 5q). However, this time one cannot use S to conclude m ≠ 5, since it is possible that for some j ≠ 5 we also have PrT,S (pm ≥ 5 → m = jq). This happens iff the system T + S is inconsistent. Formally, this time one cannot use S to deduce m ≠ 5, but rather the formula Con(T, S) → (m ≠ 5), where Con(T, S) ≡ ¬PrT,S(p0 = 1q) expresses the consistency of T + S."*
  - **p. 7 (bloqueo hacia `N − 1`):** *"More precisely, since S doesn't imply m ∈ {1,...,4}, but rather Con(T,S) → m ∈ {1,...,4}, when we try to work our way down we do not get the desired formula PrT,S(pm ≥ 4 → m = 4q), but rather the formula PrT,S(pCon(T,S) ∧ (m ≥ 4) → m = 4q), which is not enough to continue the argument."*
- **Decisión `(ii)` para todo `N ≥ 2` (en `N = 1` no existe `j ≠ 0`):**
  - En nuestra formalización de `diag_KR N S`, las premisas `Pr_{T,S}(m ≥ N → m = N)` y `Pr_{T,S}(m ≥ N → m = j)` (`j ≠ N`) implican conjuntamente `Pr_{T,S}(m ≠ N)`, **no** directamente `Pr_{T,S}(⊥)`.
  - **`F6KR_contramodelo_sin_hipotesis_extra`** (`∀ N ≥ 2`, `V_KR_gap` sobre `Rel_GL2`: `0 → 1`, `m = N − 1` en `0`, `m = 0` en `1`; *contramodelo candidato propuesto por la sesión coordinadora (Claude) y aprobado por Luis; corrección de atribución `2026-12-21`*) certifica en `GL` completo que `diag_KR N S` vale en ambos mundos, y `S`, `Con(T, S)` y `E_{N−1}` valen en `0`; por tanto `Con(T, S) → ¬E_{N−1}` **no** es derivable en `GL` solo desde `diag_KR N S`.
  - **Conclusión con redacción exacta y marca de auditoría:** **la derivación necesita esta hipótesis adicional en nuestra formalización** — queda marcado explícitamente para revisión humana (además de la auditoría de Claude, que **no** es independiente en esta pieza) (posible lectura aritmética: en `PA`, cuando `m = N` es decidible / `Σ_1`, vale `m = N → Pr_{T,S}(m ≥ N)` por completitud `Σ_1`, lo cual no está disponible automáticamente para átomos opacos en `GL` proposicional).
- **Dos refuerzos positivos verificados (`∀ N ≥ 1`, solo `rR1K` = `R1 + K_Pr`):**
  1. **`F6KR_ultimo_dia_con_noPr_neq`:** añade `¬Pr_{T,S}(m ≠ N)` y deriva `S → (¬Pr_{T,S}(m ≠ N) → ¬E_{N−1})`.
  2. **`F6KR_ultimo_dia_con_obs_y_Con`:** añade `m = N → Pr_{T,S}(m ≥ N)` junto con `Con(T, S)` y deriva `S → (Con(T, S) → ((E_{N−1} → Pr_{T,S}(no_antes_{N−1})) → ¬E_{N−1}))`.
- **Bloqueo del penúltimo día (`∀ N ≥ 2`, `d < N − 1`):**
  - **`F6KR_bloqueo_penultimo`** (`V_KR_bloqueo` sobre `Rel_GL2`: `m = d` en `0`, `m = N − 1` en `1`) prueba que incluso satisfaciéndose `diag_KR N S` globalmente, `S`, `Con(T, S)` y **ambas** hipótesis adicionales en `0`, no vale `Pr_{T,S}(Con(T, S))`, vale `E_d` en `0`, y en `GL` completo **no** se deriva ni `¬E_d` (bajo cualquiera de los dos refuerzos) ni `Pr_{T,S}(m ≥ d → m = d)`.

### 15.7 Tabla consolidada F4b (texto y página, reglas usadas, modelo, coste)

| Variante | Texto citado (autor, obra, pág.) | Reglas usadas (`Reglas`) | Modelo / contramodelo certificado | Coste / qué se pierde |
|---|---|---|---|---|
| **`F2-BC (A5c)`** (refuerzo Paso 0a) | Binkley 1968 (pp. 129–135) | `T, D, KK, Obs, A5c` globales | `m_semana N` (`F2BC_semana_modelo`, `∀ N ≥ 2`) | Pierde `Ret_global`, `Ret_ant` y `K(Anuncio)` en víspera de `N − 1`; falla `N = 1` (`F2BC_binkley_A5c_falla_n1`) |
| **`F3-WS`** (refuerzo Paso 0a) | W&S 1977 (pp. 43–57) | `T, D, KK, Obs` globales | `m_semana N` (`F3WS_modelo_semana`, `∀ N ≥ 2`) | Pierde `Ret_global`, `Ret_ant_global` y `K(Anuncio)` en víspera de `N − 1`; en `C10a`/`C6` cae |
| **`F3-KB`** (refuerzo Paso 0b) | Marcoci 2010 (pp. 13–15, 18) `[INDIRECTA]` | `F3KB_D_global_auto` sin `hD` | Todo `ModeloPlaus` (`F3KB_colapso_RM_doxastico` sin `hD`) | Reafirma que con `rank : W → Nat` y `S_B` doxástica el anuncio colapsa sin hipótesis extra `D` |
| **`F1-FB` / `H1b`** | Chow 1998 (p. 6); Breitner 2016 (pp. 4–5); Fitch 1964 `[INDIRECTA]` | `rSoloR1` (clásica + diagonal + `R1`) | `F1_diagonal_instancia_sintactica`, `F1_diagonal_modelo_GL_finito`, `F1FB_contramodelo_sin_diagonal`, `F1FB_contramodelo_sin_R1` | Refuta `S` sin `K_Pr`, `4_Pr`, `Löb` ni `K_Anuncio`; requiere `diag` y `R1` (sin cualquiera de las dos falla) |
| **`F1-KM (D3)`** | K&M 1960 (pp. 83–84, ec. `(12)`) | `rSoloR1` (`R1` sobre `pr`, sin axiomas Lean) | `F1KM_refuta_D3` | `B1 ∧ B2 ∧ B3 ∧ B4 ⊢ ¬D3`; abandona al menos uno de `B1–B4` o la diagonal |
| **`F1-KM (D5)`** | K&M 1960 (pp. 87–89) | `rKM_all` (`T/S1, S2, S3`, sin axiomas Lean) | `F1KM_D5_modelo_S2_S3`, `F1KM_D5_modelo_S1_S3`, `F1KM_D5_modelo_S1_S2` | Los tres juntos derivan `⊥`; cada par es consistente y pierde el tercer principio |
| **`F1-HM (I2'–I5')`** | H&M 1986 (pp. 290–295) | `I2'`: `rSoloR1`; `I4'`: `rSoloR1+Con(I1')`; `I5'`: `rHM_I5` (`R1+T`) | `evalHM` (`F1HM_I3_consistente_todos_dias`, `F1HM_I4_consistente_salvo_ultimo`) | `I2'` inconsistente; `I3'` no descarta `N − 1`; `I4'` descarta `N − 1` pero permite `0..N−2`; `I5'` sin solución |
| **`F6-KR`** | K&R 2010 (`arXiv:1011.4974`, pp. 4–8) | `rR1K` (refuerzos positivos); `rGL` (contramodelos) | `V_KR_gap` (`F6KR_contramodelo_sin_hipotesis_extra`); `V_KR_bloqueo` (`F6KR_bloqueo_penultimo`) | **La derivación necesita esta hipótesis adicional en nuestra formalización** (`¬Pr_{T,S}(m ≠ N)` o `m = N → Pr_{T,S}(m ≥ N)` + `Con`); el paso a `d < N − 1` queda bloqueado incluso con ambas |

### 15.8 Separación estricta: lo probado por máquina vs. lo interpretado

- **Probado por máquina (`[VERIFICADO: Lean 4 v4.33.1, 77/77 teoremas]` y `Z3 5.4.1`):** todos los enunciados de `m_semana`, `F3KB_D_global_auto`, `F1FB_H1b_minimo`, ambos contramodelos de minimalidad, `F1KM_refuta_D3`, `F1KM_D5_inconsistente` y los 3 modelos de pares, `F1HM_I2/I3/I4/I5`, `F6KR_contramodelo_sin_hipotesis_extra`, ambos refuerzos positivos de `F6-KR`, `F6KR_bloqueo_penultimo`, y la regeneración `14/14` de `z3/nucleo_mus.py`.
- **Interpretado (no formalizado ni decidido aquí; se argumenta en F8 y se audita por Claude):** (1) si las hipótesis adicionales de `F6-KR` se entienden como implícitas por completitud `Σ_1` en `PA` o como supuesto faltante en la presentación informal de K&R (2010); (2) qué variante de la Familia 1 o `F6-KR` resulta filosóficamente más fiel al anuncio cotidiano en lenguaje natural; (3) la clasificación global `(a)/(b)/(c)` del problema.

### 15.9 Auditoría de limpieza y axiomas (`77/77`)

- **`lake build`:** `Build completed successfully (11 jobs)`, `0` errores, `0` advertencias.
- **Guardias:** `grep -rn --include='*.lean' -w sorry SurpriseExam SurpriseExam.lean` → `0` coincidencias; `grep -rn --include='*.lean' -w native_decide SurpriseExam SurpriseExam.lean` → `0` coincidencias; `grep -q sorryAx /tmp/ax.out` → `0` coincidencias.
- **`#print axioms` (`77/77` teoremas en orden exacto de `teoremas.txt`):**
  - Sin axiomas (`6`): `prueba_trivial`, `F2BC_chow_KT`, `F3KB_K_es_S5_Obs_Ret`, `F3KB_B_es_K45_Obs_RM`, `F1KM_refuta_D3`, `F1KM_D5_inconsistente`.
  - `[propext]` (`3`): `cm_sin_T_D_S`, `cm_sin_T_D_E`, `F2BC_chow_modelo_sin_KaKb`.
  - `[propext, Quot.sound]` (`12`): `choque_n1_T`, `cm_sin_Obs`, `cm_regimen_local`, `cm_sin_KK`, `cm_n1_M3_Cierre_D_E_KAnuncio`, `cm_n1_M2_Cierre_D_S_KAnuncio`, `F2Q_modelo_S5`, `F2Q_coste_KE_ultimo_dia`, `F2Q_coste_KE_n1`, `F3WS_perdida_conocimiento_ultimo_dia`, `F3WS_coste_n1_C6`, `F1_diagonal_instancia_sintactica`.
  - `[propext, Classical.choice, Quot.sound]` (`56`): los `56` teoremas restantes.
- **Parada obligatoria:** F4b completada; esperando aprobación de Luis para iniciar **F4c (`F4-TOP`, `F5-KK`, `F6-DZ` y `F7-RAM`; `F5-NC` solo en apéndice)**.

---

## 16. Sesión 9 — Fase F4c: `F6-DZ`, `F5-KK`, `F4-TOP`, `F7-RAM` y apéndice `F5-NC`

- **Fecha y hora de cierre local (Ecuador, UTC−5):** `2026-12-21 23:41`.
- **Rama:** `antigravity/examen-sorpresa` (sin tocar `main`, otras carpetas ni `README.md`; sin `/swarm`).
- **Alcance:** cierre CI de F4b + Paso 0 (correcciones fechadas de atribución y novedad de `H1b`) + Pasos 1–4 en Lean 4 sin Mathlib (`Familia6DZ.lean`, `Familia5KK.lean`, `Familia4TOP.lean`, `Familia7RAM.lean`) + Paso 5 (nota de apéndice para `F5-NC`).

### 16.1 Cierre CI de F4b

- Commit `262c691d` (`F4b`), corrida GitHub Actions **`#50969988364`** (`3/3` jobs en verde):
  - `verificar (lean)`: `28 s`
  - `verificar (z3)`: `23 s`
  - `verificar (isabelle)`: `9 s`

### 16.2 Paso 0 — Correcciones de atribución y novedad de `H1b` (commit `86c797a4`)

- Correcciones fechadas (`2026-12-21`) en `Familia1.lean`, `Familia2.lean`, `Familia3.lean`, `F6KR.lean`, `z3/nucleo_mus.py` y §§15.1, 15.3 y 15.6 de este diario (sin alterar §§1–14): donde decía *"conjetura de Luis"* se sustituyó por *"propuesta por la sesión coordinadora (Claude) y aprobada por Luis"* para `m_semana`, la eliminación de `hD`, la conjetura `R1` de `H1b` y el contramodelo candidato de `F6-KR`.
- Nota de independencia añadida en cabecera de `problems/philosophy-surprise-exam/TABLERO.md`: *"Claude propuso estas piezas; su auditoría por Claude no es independiente en ellas. Declararlo en el paper y buscar revisión humana de `F6-KR`"*.
- **Precisión sobre la novedad de `H1b`:** Breitner (2016) ya usa únicamente `R1` en el caso de 2 días; lo que agrega esta formalización es la generalización a todo `N ≥ 1` y los contramodelos de minimalidad (`F1FB_contramodelo_sin_diagonal`, `F1FB_contramodelo_sin_R1`).
- Regeneración de `resultados/nucleo_mus.{json,md}` desde `z3/nucleo_mus.py`: `13.600 s`, `14/14` *cross-check* OK.

### 16.3 Paso 1 — `F6-DZ`: Dietzfelbinger (2026) (`Familia6DZ.lean`, commit `b479efc6`, 9 teoremas)

- **Fuente:** Dietzfelbinger, M. (2026), `arXiv:2601.19418v2`, §§3–6 (`DIRECTA`).
- **Resultados verificados en Lean 4:**
  - `F6DZ_obs_deduccion` (`[propext, Quot.sound]`): regla de observación sobre la deducción.
  - `F6DZ_lema_3_7` (**sin axiomas**): Lema 3.7 para todo `N ≥ 1` (`K_min A r ↔ sat A r`).
  - `F6DZ_obs_singleton` (**sin axiomas**): observación sobre conjunto unitario.
  - `F6DZ_estudiantes_inconsistente` (3 estándar): inconsistencia de la lectura de los estudiantes (`Cor. 4.0`; se conserva `_hD` para coincidir con el enunciado del texto aunque la prueba no la necesita).
  - `F6DZ_teorema_4_1` (`[propext, Quot.sound]`): Teorema 4.1 generalizado a todo `N ≥ 1`.
  - Versión modal `S5` (`ModeloS5DZ`): `F6DZ_S5_Box_sigma_inconsistente` (3 estándar) demuestra que `□σ` es inconsistente para todo `N ≥ 1`, mientras que `F6DZ_S5_Dia_iff_BoxDia` (**sin axiomas**) prueba `◇σ ↔ □◇σ`, `F6DZ_S5_existencial_H5` (`[propext, Quot.sound]`) construye un modelo consistente para todo `N ≥ 1`, y `F6DZ_S5_C3_no_reduce` (**sin axiomas**) certifica que la lectura existencial no elimina ningún mundo posible respecto a `K_{𝒜_R} = R` (`FALLO DESCUBIERTO` en `C3`).

### 16.4 Paso 2 — `F5-KK`: Rechazo de `KK` (`Familia5KK.lean`, commit `a3027c4c`, 5 teoremas)

- **Fuente:** **`INDIRECTA — reconstrucción propia a partir de fuente secundaria`** (conforme a §11 congelado; no existe copia abierta del texto primario de Williamson 2000).
- **Modelo de margen `m_margen N` sobre `Fin N`:** `E d w := w = d` y `R t w v := (w < t ∧ v = w) ∨ (t ≤ w ∧ t ≤ v ∧ |w − v| ≤ 1)`.
- **Resultados verificados en Lean 4:**
  - `F5KK_propiedades_marco` (3 estándar): `T`, `D`, simetría, `Obs` y `Ret` globales para todo `N ≥ 1`, y fallo de `KK` cuando `N ≥ 3`.
  - `F5KK_iteracion_exacta` (`[propext, Quot.sound]`, sin `Classical.choice`): conteo exacto general para todo `N ≥ 1`, `k : Nat` y `w : Fin N`: `K_0^k(Anuncio) w ↔ w + k < N − 1` (`k = 0` corresponde al propio `Anuncio`).
  - `F5KK_modelo_N_ge_3` (`[propext, Quot.sound]`): para `N ≥ 3`, `m_margen N` satisface `T`, `Obs`, `Ret` globales y conocimiento del anuncio en los días tempranos sin `KK`.
  - `F5KK_coste_N1_general` (`[propext, Quot.sound]`): en `N = 1`, cualquier modelo reflexivo cae incluso sin `KK` (reutilizando `choque_n1_T`).
  - `F5KK_N2_especifico_del_modelo` (`[propext, Quot.sound]`): en `m_margen 2` el `Anuncio` no se puede saber (`K_0 Anuncio` falso en todo día), aclarando expresamente que este coste es **propio de `m_margen 2`** y no de toda solución sin `KK`, en contraste con `Contramodelos.cm_sin_KK 2` (que sí satisface `K_Anuncio` sin `KK`).

### 16.5 Paso 3 — `F4-TOP`: Topología evidencial (`Familia4TOP.lean`, commit `3dddc6e3`, 10 teoremas, sin `Classical.choice`)

- **Fuente:** Baltag, A., Bezhanishvili, N. y Fernández-Duque, D. (2022), *"The Topology of Surprise"*, *Proc. KR 2022* 19(1):33–42, DOI `10.24963/kr.2022/4`, §§2–5, pp. 34–41 (`DIRECTA`).
- **Resultados verificados en Lean 4 (sin Mathlib; 2 sin axiomas y 8 con `[propext, Quot.sound]`):**
  - `F4TOP_dInf_punto_fijo_maximo` (**sin axiomas**): `deriv`, `dIter` y núcleo perfecto `dInf` caracterizado como mayor punto fijo de `P ↦ A ∩ d(P)` e incluido en toda etapa finita `d^k(A)`.
  - `N` días discretos (`baseDias N`): `F4TOP_N_dias_derivada` (`‖0⊤‖ = X \ {N − 1}`), `F4TOP_N_dias_iterada` (`d^k(X) = {x : x + k < N}`) y `F4TOP_N_dias_nucleo_vacio` (`‖⊙⊤‖ = d_∞(X) = ∅` para todo `N ≥ 1`).
  - Teorema general `F4TOP_sin_aislados_nucleo_total` (**sin axiomas**): si `X` no tiene puntos aislados, `d_∞(X) = X`. Ejemplos verificados: `F4TOP_indiscreto_2_nucleo_total` (bloque indiscreto de 2 puntos, no-`T_0`), `F4TOP_cofinita_Nat_nucleo_total` (topología cofinita en `Nat`) y el ejemplo opcional `F4TOP_racionales_nucleo_total` (`ℚ` construido sin Mathlib con intervalos abiertos racionales).
  - **`Infinite Surprise` (pp. 39–40):** `F4TOP_infinite_surprise_rango3` realiza el subconjunto de `ℚ` homeomorfo a `ω² + 1` (`PtInf`: `{0} ∪ {1/(n+1)} ∪ {1/(n+1) − 1/((n+1)(n+2)(m+2))}`) con `d_1 = {0} ∪ {1/(n+1)}`, `d_2 = {0}`, `d_3 = ∅` (rango 3 exacto y `d_∞ = ∅`).
  - **Nota neutra sobre la fórmula literal impresa en KR 2022, p. 39:** `F4TOP_A_KR_literal_rango2` registra sin juicio valorativo que la expresión literal `{0} ∪ {1/n : n ∈ ℕ} ∪ {1/(n(n+1)) : n ∈ ℕ}` coincide como conjunto con `PtLit = {0} ∪ {1/k : k ∈ ℕ⁺}` (pues `n(n+1) ∈ ℕ⁺`), por lo que tiene `d_1 = {0}`, `d_2 = ∅` (rango 2 y `d_∞ = ∅`).

### 16.6 Paso 4 — `F7-RAM`: Lógica epistémica constructiva `CEPAL` (`Familia7RAM.lean`, commit `45bf81a2`, 6 teoremas)

- **Fuente:** Ramezanian, R. (2013), *"A Constructive Epistemic Logic with Public Announcement (Non-Predetermined Possibilities)"*, `arXiv:1302.0975v1` [cs.LO], §§1–3 (versión HTML pública sin paginación PDF; se cita por sección, definición y teorema) (`DIRECTA`).
- **Inmersión genuinamente intuicionista:** la disyunción `or` se define mediante **barra de Beth** (`isBarOn`, usando caminos decidibles `C : Node → Bool`), **no** mediante el `∨` clásico de Lean en el nodo actual. Para evitar tipos `Subtype` anidados que causaban recursión profunda en el kernel de Lean 4, la actualización pública `M|φ` (§2.2) se representa mediante una máscara `alive` sobre un marco fijo (`keepAlive`), equivalente a restringir `Θ_s` a `{α ∈ Θ_s | α ⊮_M ¬φ}` y `S` a los mundos con raíz viva.
- **3 teoremas constructivos (dependen SOLO de `[propext]`, sin `Classical.choice`):**
  1. `F7RAM_modelo_3dias_satisfacible`: en `M_SEP3` (`r ≤ d1, d2, d3`), se satisfacen `φ_0`, `φ_1`, `φ_2`, el anuncio `φ_0 ∧ (φ_1 ∨ φ_2 ∨ φ_3)` y la ejecutabilidad `exec_SEP`, junto con `¬φ_3`.
  2. `F7RAM_no_bivalencia_p3_y_LEM_finito`: falla la **bivalencia semántica** para `p_1`, `p_2` y `p_3` (ni `⊨ p_i` ni `⊨ ¬p_i` en `r`), mientras que la **fórmula objeto `p_3 ∨ ¬p_3` SÍ es forzada** en `r` del árbol finito de 4 nodos (mediante la barra `{d1, d2, d3}`, donde `d1, d2 ⊩ ¬p_3` y `d3 ⊩ p_3`).
  3. `F7RAM_beth_infinito_refuta_LEM_objeto`: en el árbol de Beth infinito `M_inf` (tronco `stem n` con hojas `leaf n` que fuerzan `p_3`, y cadena decidible infinita `stemChain`), falla incluso la fórmula objeto `p_3 ∨ ¬p_3`.
- **3 teoremas de colapso clásico (dependen de `[propext, Classical.choice, Quot.sound]`):**
  4. `F7RAM_clasico_1mundo_inconsistente`: en todo modelo clásico (`∀ x, x = root`) reflexivo de 1 mundo, `anuncio_RAM` es inconsistente.
  5. `F7RAM_clasico_ejecutabilidad_imposible`: en todo modelo clásico, `⟨p_1⟩⊤ ∧ ⟨¬p_1⟩⊤` (y por tanto `exec_SEP`) es imposible.
  6. `F7RAM_clasico_retroceso_K_colapso`: en todo modelo clásico reflexivo y transitivo (`S4`/`S5`), `K(anuncio_RAM)` dispara el retroceso `¬p_3 → ¬p_2 → ¬p_1`, contradiciendo `φ_0`.
- **Partes de `CEPAL` NO formalizadas en esta fase:**
  - Axiomatización de Hilbert `IS6` (`A1–A6`, `R1–R2`, §1.1).
  - `Teorema 1.10` (corrección y completitud de `IS6` respecto a modelos Beth–Kripke `S5`, §1.1).
  - `Proposición 2.2` (no reducibilidad de `⟨p⟩⊤` a fórmulas proposicionales, §2.2).
  - `Teorema 2.3` (`[φ]ψ ↔ (φ → ψ)` en modelos Beth–Kripke `S5` finitos, §2.2).

### 16.7 Paso 5 — Nota de apéndice para `F5-NC` (Immerman 2017)

- **Estado y fuente:** **`INDIRECTA — reconstrucción propia a partir de fuente secundaria (SEP 2022 §1)`**. Conforme a §11 congelado, `F5-NC` queda **fuera del cuerpo principal** y se consigna únicamente como nota de apéndice porque no se dispone de copia abierta de Immerman (2017).
- **Apunte contextual:** el único testigo relacionado ya verificado en Lean 4 es `Contramodelos.cm_sin_Cierre` (F3b), que muestra que retirar `Cierre` en el marco general permite satisfacer simultáneamente las demás piezas; no se reclama fidelidad textual directa al artículo no consultado ni se incluye `F5-NC` en la comparación principal entre variantes.

### 16.8 Tabla consolidada por variante (F4c)

| Variante | Texto y sección/página | Etiqueta | Premisa o regla abandonada / debilitada | Modelo / teoremas en Lean 4 | Coste certificado |
|---|---|---|---|---|---|
| `F6-DZ` | Dietzfelbinger (2026), `arXiv:2601.19418v2`, §§3–6 | `DIRECTA` | Debilitar el anuncio de `□σ` a `◇σ` (o `□◇σ` en `S5`) | `Familia6DZ.lean`: `F6DZ_lema_3_7`, `F6DZ_teorema_4_1`, `F6DZ_S5_Box_sigma_inconsistente`, `F6DZ_S5_Dia_iff_BoxDia`, `F6DZ_S5_existencial_H5`, `F6DZ_S5_C3_no_reduce` | Consistente en `S5`, pero no elimina ningún mundo posible (`C3`, `FALLO DESCUBIERTO`) |
| `F5-KK` | Reconstrucción propia (vía fuente secundaria, SEP / Williamson 2000) | `INDIRECTA` — reconstrucción propia | Rechaza introspección positiva `KK` | `Familia5KK.lean`: `m_margen N`, `F5KK_propiedades_marco`, `F5KK_iteracion_exacta`, `F5KK_modelo_N_ge_3`, `F5KK_coste_N1_general`, `F5KK_N2_especifico_del_modelo` | `N = 1` cae en todo marco reflexivo; en `m_margen 2` (específico del modelo) no se sabe el anuncio; `K_0^k` acotado por `w + k < N − 1` |
| `F4-TOP` | Baltag, Bezhanishvili & Fernández-Duque (KR 2022), §§2–5, pp. 34–41 | `DIRECTA` | Topología no dispersa (elimina puntos aislados frente a `N` días discretos) | `Familia4TOP.lean`: `F4TOP_dInf_punto_fijo_maximo`, `F4TOP_N_dias_*`, `F4TOP_sin_aislados_nucleo_total`, `F4TOP_indiscreto_2_nucleo_total`, `F4TOP_cofinita_Nat_nucleo_total`, `F4TOP_racionales_nucleo_total`, `F4TOP_infinite_surprise_rango3`, `F4TOP_A_KR_literal_rango2` | En `N` días discretos e `Infinite Surprise` (`ω² + 1`, rango 3) `d_∞ = ∅`; en espacios sin puntos aislados `d_∞ = X` (requiere abandonar dispersión / `T_0` finito) |
| `F7-RAM` | Ramezanian (2013), `arXiv:1302.0975v1`, §§1–3 (HTML sin págs. PDF) | `DIRECTA` | Bivalencia semántica clásica (lógica constructiva con mundos no predeterminados, `CEPAL`) | `Familia7RAM.lean`: `M_SEP3`, `F7RAM_modelo_3dias_satisfacible`, `F7RAM_no_bivalencia_p3_y_LEM_finito`, `F7RAM_beth_infinito_refuta_LEM_objeto`, `F7RAM_clasico_*` | Renuncia a lógica clásica / predeterminación (`C4`); reponer mundos clásicos colapsa el anuncio, `exec_SEP` y dispara el retroceso; `IS6`, Thm 1.10, Prop. 2.2 y Thm 2.3 quedan sin formalizar |
| `F5-NC` *(apéndice)* | Immerman (2017) vía SEP (2022), §1 | `INDIRECTA` — reconstrucción propia | Rechaza `Cierre` epistémico (solo nota de apéndice) | Sin archivo propio; referencia contextual a `Contramodelos.cm_sin_Cierre` (F3b) | Fuera del cuerpo principal; sin fidelidad textual directa verificable |

### 16.9 Contraste de `H4` y `H5` frente al pre-registro congelado (§11)

- **`H4` (Baltag et al. KR 2022) — CONFIRMADA por máquina dentro del alcance probado:** en `N` días discretos `‖0⊤‖ = X \ {N − 1}` y `d_∞(X) = ∅` (`F4TOP_N_dias_derivada`, `F4TOP_N_dias_nucleo_vacio`), y en `Infinite Surprise` (`PtInf ≅ ω² + 1`) `d_∞ = ∅` con rango exacto 3 (`F4TOP_infinite_surprise_rango3`). En sentido opuesto, todo espacio sin puntos aislados tiene `d_∞(X) = X` (`F4TOP_sin_aislados_nucleo_total`), ejemplificado en `baseIndiscreto2`, `baseCofinitaNat` y `ℚ` (`F4TOP_racionales_nucleo_total`). Nota: la fórmula literal impresa en p. 39 (`PtLit`) queda registrada aparte en rango 2 (`F4TOP_A_KR_literal_rango2`).
- **`H5` (Dietzfelbinger 2026) — CONFIRMADA por máquina dentro del alcance probado:** `□σ` es inconsistente para todo `N ≥ 1` (`F6DZ_S5_Box_sigma_inconsistente`), mientras que debilitarlo a `◇σ` (equivalente a `□◇σ` en `S5`, `F6DZ_S5_Dia_iff_BoxDia`) es consistente para todo `N ≥ 1` (`F6DZ_S5_existencial_H5`), pero no reduce el conjunto de mundos posibles respecto a `K_{𝒜_R} = R` (`F6DZ_S5_C3_no_reduce`, `FALLO DESCUBIERTO` en `C3`).

### 16.10 Separación estricta: lo probado por máquina vs. lo interpretado

- **Probado por máquina (`[VERIFICADO: Lean 4 v4.33.1, 107/107 teoremas]` y `Z3 5.4.1`):** todos los enunciados de `Familia6DZ.lean` (9), `Familia5KK.lean` (5), `Familia4TOP.lean` (10) y `Familia7RAM.lean` (6), además de los 77 teoremas previos y la regeneración `14/14` de `z3/nucleo_mus.py`.
- **Interpretado (no formalizado ni decidido por máquina; reservado para F8 y auditoría):** (1) si la pérdida de `C3` en `F6-DZ` o la pérdida de bivalencia clásica en `F7-RAM` resultan costes aceptables para el uso cotidiano de "sorpresa" y "saber"; (2) si `m_margen N` capta fielmente la epistemología del margen de error de Williamson (2000) dado el carácter `INDIRECTA` de `F5-KK`; (3) qué lectura de `Infinite Surprise` (`PtInf` rango 3 frente a `PtLit` rango 2) recoge la intención autoral de KR 2022 p. 39; (4) la clasificación global `(a)/(b)/(c)` del problema.

### 16.11 Auditoría de limpieza y axiomas (`107/107`)

- **`lake build`:** `Build completed successfully (15 jobs)`, `0` errores, `0` advertencias.
- **Guardias:** `grep -rnw -E 'sorry|native_decide' SurpriseExam/ SurpriseExam.lean` → `0` coincidencias; `grep -q sorryAx /tmp/ax.out` → `0` coincidencias.
- **Validador multilínea de `#print axioms` (`107/107` en orden exacto de `teoremas.txt`):**
  - **Sin axiomas (`12`):** `prueba_trivial`, `F2BC_chow_KT`, `F3KB_K_es_S5_Obs_Ret`, `F3KB_B_es_K45_Obs_RM`, `F1KM_refuta_D3`, `F1KM_D5_inconsistente`, `F6DZ_lema_3_7`, `F6DZ_obs_singleton`, `F6DZ_S5_Dia_iff_BoxDia`, `F6DZ_S5_C3_no_reduce`, `F4TOP_dInf_punto_fijo_maximo`, `F4TOP_sin_aislados_nucleo_total`.
  - **`[propext]` (`6`):** `cm_sin_T_D_S`, `cm_sin_T_D_E`, `F2BC_chow_modelo_sin_KaKb`, `F7RAM_modelo_3dias_satisfacible`, `F7RAM_no_bivalencia_p3_y_LEM_finito`, `F7RAM_beth_infinito_refuta_LEM_objeto` *(los 3 constructivos de `F7-RAM`, sin `Classical.choice`)*.
  - **`[propext, Quot.sound]` (`27`):** `choque_n1_T`, `cm_sin_Obs`, `cm_regimen_local`, `cm_sin_KK`, `cm_n1_M3_Cierre_D_E_KAnuncio`, `cm_n1_M2_Cierre_D_S_KAnuncio`, `F2Q_modelo_S5`, `F2Q_coste_KE_ultimo_dia`, `F2Q_coste_KE_n1`, `F3WS_perdida_conocimiento_ultimo_dia`, `F3WS_coste_n1_C6`, `F1_diagonal_instancia_sintactica`, `F6DZ_obs_deduccion`, `F6DZ_teorema_4_1`, `F6DZ_S5_existencial_H5`, `F5KK_iteracion_exacta`, `F5KK_modelo_N_ge_3`, `F5KK_coste_N1_general`, `F5KK_N2_especifico_del_modelo`, `F4TOP_N_dias_derivada`, `F4TOP_N_dias_iterada`, `F4TOP_N_dias_nucleo_vacio`, `F4TOP_indiscreto_2_nucleo_total`, `F4TOP_cofinita_Nat_nucleo_total`, `F4TOP_racionales_nucleo_total`, `F4TOP_infinite_surprise_rango3`, `F4TOP_A_KR_literal_rango2`.
  - **`[propext, Classical.choice, Quot.sound]` (`62`):** los `62` teoremas restantes (incluidos los 3 de colapso clásico de `F7-RAM`, `F6DZ_estudiantes_inconsistente`, `F6DZ_S5_Box_sigma_inconsistente` y `F5KK_propiedades_marco`).
- **Parada obligatoria:** F4c completada (Pasos 0–5); esperando aprobación de Luis para iniciar **F5 (batería `C1–C10` y matriz certificada)**.

---

## 17. Sesión 10 — Fase F5: Batería `C1–C10b` y matriz certificada (`13 × 11`)

- **Fecha y hora de apertura (Ecuador, UTC−5):** `2026-12-22 08:06`.
- **Cierre CI de F4c (aprobado por Luis):** commit `5654b27d`, corrida GitHub Actions **`50974306796`** (`3/3` jobs en verde: `verificar (lean)` `33 s`, `verificar (z3)` `25 s`, `verificar (isabelle)` `9 s`).
- **Rama:** `antigravity/examen-sorpresa` (sin tocar `main`, `README.md`, otras carpetas, `textos/citas.md` ni §§1–16 de este diario; sin `/swarm`).

### 17.1 Paso 0 — Precisiones fechadas (`2026-12-22`) y tautologías clásicas en Beth finito

1. **Posible errata en KR 2022, p. 39 (`Familia4TOP.lean`):** comentario superior actualizado con fecha `2026-12-22` con la redacción acordada: *"la fórmula impresa da rango 2; una variante da el rango 3 que enuncia el texto; la conclusión `d_∞ = ∅` no cambia"*. Se trata como posible errata sin modificar los enunciados ni nombres de `F4TOP_infinite_surprise_rango3` ni `F4TOP_A_KR_literal_rango2`.
2. **Desviación fechada (`2026-12-22`) respecto a `textos/citas.md` (sin editar `citas.md`):** en el modelo de 3 días `M_SEP3` de Ramezanian (2013, §3), la fórmula objeto `p_3 ∨ ¬p_3` **sí vale** (`F7RAM_no_bivalencia_p3_y_LEM_finito`); lo que falla es la **bivalencia semántica** (`⊭ p_3` y `⊭ ¬p_3`). Por tanto, la nota congelada de `textos/citas.md` línea 77 (*"falla tercero excluido futuro"*) no describe a `M_SEP3`. Se registra aquí como desviación fechada dejando `citas.md` intacto.
3. **Tautologías clásicas en todo poset/árbol de Beth finito (`Familia7RAM.lean`, `+2` → `109` teoremas):**
   - `F7RAM_beth_finito_tautologias_clasicas` (`[propext, Classical.choice, Quot.sound]`): **en todo poset (y en particular todo árbol) de Beth finito**, toda tautología clásica proposicional es forzada en todos los nodos y en la raíz (para `M_SEP3` se acredita mediante `beth3_esPosetFinito`). Por contraste, `F7RAM_beth_infinito_refuta_LEM_objeto` prueba que un árbol infinito (`M_inf`) sí refuta `p_3 ∨ ¬p_3`.
   - `F7RAM_T_y_Cierre_S5` (**sin axiomas**): en todo modelo Beth–Kripke reflexivo, el operador `K` satisface factividad `T` y `Cierre` deductivo.

### 17.2 Paso 1 — Traducción operativa previa a veredictos (`cbd2ee68`) y enmiendas fechadas (`2026-12-22`)

- **Tabla congelada antes de veredictos:** `problems/philosophy-surprise-exam/resultados/traduccion_operativa.md` mapea las **13 variantes** del cuerpo principal (`F5-NC` excluida, solo en apéndice) a los **7 formalismos Lean 4** (`M1`, `M1-Plaus`, `M2`, `M3a`, `M3b`, `M4a`, `M4b`) en las **11 pruebas** (`C1–C9`, `C10a`, `C10b`), fijando la fórmula exacta o `FUERA DE ALCANCE` con su motivo estructural. Se confirmó en el commit `cbd2ee68` (verificada libre de veredictos) antes de escribir `Bateria.lean` (CI `#51065604804`, verde).
- **Dos enmiendas fechadas (`2026-12-22`) registradas en §3 de `traduccion_operativa.md` (sin borrar la tabla original):**
  1. **`C9` en `M1` y `M1-Plaus`:** se sustituyen los modelos testigo por `m_semana_cond N` (`N ≥ 3`, donde `R 0` visita `{0..N−2, N}`) y `m_F3KB_derrota N` (`N ≥ 2`, donde `rank 0 = {0..N−2}`), porque en `m_semana N` y `m_F3KB_dos_niveles N` la fórmula `AnuncioCond` resulta falsa en `N − 1` cuando el mundo sin examen (`wnone`) refuta `E_exacto`. La definición común `S_cond` / `AnuncioCond` (`Marcoci 2010, p. 10 Ej. 2`) no cambia.
  2. **`C10a` en `M3a` (`F4-PAL`):** en simetría con `F2-Q`, se aclara que `C10a` evalúa si el propio mecanismo de actualización única `m_PAL (paso_PAL (X_inicial N))` (`N ≥ 2`) preserva `Ret_global` (`F4PAL_puente_Nucleo` + `F4PAL_consistente_e_informativo_ge2`), sin duplicar el fallo de `C5` ya declarado (`¬[SURPRISE]SURPRISE`).

### 17.3 Paso 2 — `Bateria.lean` y auditoría de axiomas (`d04e67ff`, CI `#51068539866`)

- **37 teoremas nuevos** en `problems/philosophy-surprise-exam/lean/SurpriseExam/Bateria.lean` (reutilizando los 109 previos) → **`146/146` teoremas** registrados en `lean/teoremas.txt`.
- **Compilación y guardias:** `lake build SurpriseExam.Bateria SurpriseExam` (`16 jobs`, `0` errores, `0` advertencias); `grep -rnw -E 'sorry|native_decide' SurpriseExam/ SurpriseExam.lean` → `0` coincidencias; corrida CI `#51068539866` en verde.
- **Desglose exacto de `#print axioms` (`146/146`, solo axiomas estándar):**
  - Sin axiomas (`[]`): **`18`** teoremas.
  - Solo `[propext]`: **`10`** teoremas.
  - `[Quot.sound, propext]`: **`39`** teoremas.
  - `[Classical.choice, Quot.sound, propext]`: **`79`** teoremas.
- **Verificación constructiva de los 4 teoremas de `F7-RAM` en `Bateria.lean` (sin `Classical.choice`):**
  - `Bateria_F7RAM_C3_elimina_mundo_sin_examen`: `[propext]`.
  - `Bateria_F7RAM_C5_post_anuncio`: `[propext]`.
  - `Bateria_F7RAM_C6_fallo_n1`: sin axiomas (`[]`).
  - `Bateria_F7RAM_C9_condicional`: `[propext]`.
  - *(Los únicos 4 teoremas de `F7-RAM` con `Classical.choice` en todo el repo son los 3 de colapso clásico y `F7RAM_beth_finito_tautologias_clasicas`.)*

### 17.4 Paso 3 — Script verificador y matriz certificada `13 × 11` (`f6d6f7d0`)

- **Artefactos generados por `scripts/generar_matriz.py` (`python3 -I`, código de salida `0`):** `resultados/matriz.json` (`315 KB`) y `resultados/matriz.md` (`46 KB`).
- **Controles automáticos superados:** exactamente `13 × 11 = 143` casillas (`F5-NC` excluida); solo los 4 veredictos congelados (`P` = `PASA`, `FD` = `FALLO POR DISEÑO`, `F!` = `FALLO DESCUBIERTO`, `FA` = `FUERA DE ALCANCE`); todos los teoremas citados existen literalmente en `lean/teoremas.txt` (`146`); todo `FD` incluye cita con página o sección; todo `P` y `F!` tiene respaldo `LEAN` o `LEAN+TEXTO` y `≥ 1` teorema; **`0` casillas solo `ARGUMENTO`**.

| Variante | Fam. | Fidelidad | C1 | C2 | C3 | C4 | C5 | C6 | C7 | C8 | C9 | C10a | C10b | P / FD / F! / FA |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `F1-KM` | F1 | DIRECTA / INDIRECTA | FD | FD | FD | P | FD | FD | F! | FA | F! | FA | FA | 1 / 5 / 2 / 3 |
| `F1-FB` | F1 | DIRECTA / INDIRECTA | FD | FD | FD | P | FD | FD | F! | FA | F! | FA | FA | 1 / 5 / 2 / 3 |
| `F1-HM` | F1 | DIRECTA | P | P | P | P | F! | F! | P | FA | P | FA | FA | 6 / 0 / 2 / 3 |
| `F2-Q` | F2 | DIRECTA / INDIRECTA | P | P | F! | P | FD | P | P | P | P | P | FA | 8 / 1 / 1 / 1 |
| `F2-BC` | F2 | DIRECTA | P | P | P | P | P | F! | P | P | P | F! | FA | 8 / 0 / 2 / 1 |
| `F3-WS` | F3 | DIRECTA | P | P | P | P | P | F! | P | F! | P | F! | FA | 7 / 0 / 3 / 1 |
| `F3-KB` | F3 | INDIRECTA* | P | P | P | P | P | P | P | P | P | P | FA | 10 / 0 / 0 / 1 |
| `F4-PAL` | F4 | DIRECTA / INDIRECTA | P | P | P | P | FD | F! | P | FA | P | P | FA | 7 / 1 / 1 / 2 |
| `F4-TOP` | F4 | DIRECTA | P | P | P | P | P | F! | F! | FA | P | FA | P | 7 / 0 / 2 / 2 |
| `F5-KK` | F5 | INDIRECTA* | P | P | P | P | P | F! | P | F! | P | P | FA | 8 / 0 / 2 / 1 |
| `F6-KR` | F6 | DIRECTA | P | P | P | FD | P | F! | P | FA | P | FA | FA | 6 / 1 / 1 / 3 |
| `F6-DZ` | F6 | DIRECTA | P | P | F! | P | P | P | P | FA | P | FA | FA | 7 / 0 / 1 / 3 |
| `F7-RAM` | F7 | DIRECTA / INDIRECTA | P | P | P | FD | P | F! | F! | FA | P | FA | FA | 5 / 1 / 2 / 3 |
| **Totales (`P/FD/F!/FA`)** | — | — | 11/2/0/0 | 11/2/0/0 | 9/2/2/0 | 11/2/0/0 | 8/4/1/0 | 3/2/8/0 | 9/0/4/0 | 3/0/2/8 | 11/0/2/0 | 4/0/2/7 | 1/0/0/12 | **81 / 14 / 21 / 27** |

- **Respaldos (`143` casillas):** `LEAN` = `102`, `LEAN+TEXTO` = `14`, `TEXTO` = `27` (exactamente las `27` casillas `FA`), `ARGUMENTO` = `0`.
- **Desglose explícito en 3 niveles de `(F7-RAM, C4)`:**
  1. `M_SEP3` (3 días): valen `p_3 ∨ ¬p_3`, `T` y `Cierre`, pero falla la bivalencia semántica (`F7RAM_no_bivalencia_p3_y_LEM_finito`, `F7RAM_T_y_Cierre_S5`).
  2. Todo poset/árbol de Beth **finito**: valen todas las tautologías clásicas proposicionales (`F7RAM_beth_finito_tautologias_clasicas`).
  3. Clase general `IS6`/`CEPAL` (incl. árboles infinitos `M_inf`): falla incluso `p_3 ∨ ¬p_3` objeto (`FALLO POR DISEÑO`, Ramezanian 2013 §1.1 `A1`, §3; `F7RAM_beth_infinito_refuta_LEM_objeto`, `F7RAM_T_y_Cierre_S5`).

### 17.5 Paso 4 — Veredicto `H6` y robustez (`a`, `b`, `c`)

- **Base (`13 × 11`):** **`0` de `13`** variantes pasan las 11 pruebas (`H6` no produce ganadora única; máximo **`10/11`** por `F3-KB`, que es `INDIRECTA`). Variantes consistentes (`C1 = PASA`): `11` de `13`. Frontera de Pareto: `{F3-KB, F4-TOP}`. Pares consistentes incomparables: **`31`** (`16` entre familias distintas).
- **Robustez `(a)` — sin `INDIRECTA` (`F3-KB`, `F5-KK`):** sobre `11` variantes (`9` consistentes), **`0` de `11`** pasan las 11; máximo **`8/11`** (`F2-Q`, `F2-BC`); frontera de Pareto `{F2-Q, F2-BC, F4-PAL, F4-TOP, F6-DZ}`; **`26`** pares consistentes incomparables.
- **Robustez `(b)` — solo casillas `LEAN`/`LEAN+TEXTO`:** **idéntica a la base** (`True`), porque el 100 % de las `116` casillas `PASA`, `FD` y `F!` tiene respaldo en Lean 4.
- **Robustez `(c)` — *leave-one-out* (quitando una prueba `C` cada vez):**
  - **Lo que sobrevive a TODAS las eliminaciones de 1 prueba:**
    - Sobre las `13` variantes: **`9`** pares incomparables (`F2-Q vs F2-BC`, `F2-Q vs F3-WS`, `F2-Q vs F4-TOP`, `F2-Q vs F5-KK`, `F2-Q vs F6-KR`, `F2-Q vs F7-RAM`, `F4-PAL vs F4-TOP`, `F4-PAL vs F6-DZ`, `F4-TOP vs F6-DZ`).
    - Sobre las `11` no-`INDIRECTA`: **`8`** pares incomparables (los mismos quitando `F2-Q vs F5-KK`), y **`0` variantes alcanzan `10/10`** en ninguna de las 11 eliminaciones.
  - **Lo que depende de una sola prueba (o de `INDIRECTA`):**
    - `F3-KB` alcanza **`10/10`** únicamente cuando se omite `C10b` (sobre las `13` variantes), combinando: (i) incluir una variante `INDIRECTA`, (ii) omitir `C10b`, y (iii) mantener las lecturas divididas `K`/`B` de `(F3-KB, C4)` y `(F3-KB, C10a)`.
    - Pares frágiles en *leave-one-out* (sobre `13`): `F1-HM vs F6-DZ` (`C3`), `F1-HM vs F2-Q` (`C3`), `F1-HM vs F4-TOP` (`C7`), `F1-HM vs F7-RAM` (`C5`), `F2-BC vs F4-PAL` (`C10a`), `F2-BC vs F4-TOP` (`C10b`), `F2-BC vs F6-DZ` (`C6`), `F2-Q vs F4-PAL` (`C3`), `F2-Q vs F6-DZ` (`C5`), `F3-KB vs F4-TOP` (`C10b`), `F4-PAL vs F6-KR` (`C5`), `F4-PAL vs F7-RAM` (`C5`), `F4-TOP vs F6-KR` (`C7`), `F5-KK vs F6-DZ` (`C6`), `F6-DZ vs F7-RAM` (`C3`), `F6-KR vs F6-DZ` (`C3`), además de 6 pares que caen con cualquiera de dos pruebas (detalle completo en `resultados/matriz.md` §3.3).
- **Sin clasificación `(a)/(b)/(c)` todavía:** conforme al plan, la clasificación final del problema queda reservada para **F8**.

### 17.6 Las 5 casillas más dudosas (y precaución sobre `(F6-KR, C3)`)

1. **`(F3-KB, C4)` → `PASA`:** evalúa `C4` sobre conocimiento duro `K` (`S5`), no sobre creencia revisable `B` (`KD45`), que rechaza `T`. Evaluar sobre `B` cambiaría la casilla a `FALLO POR DISEÑO`.
2. **`(F3-KB, C10a)` → `PASA`:** variante `INDIRECTA` (reconstrucción propia). Pasa en `m_F3KB_dos_niveles` (`Ret_B` se cumple), pero `Ret_B` falla en `m_F3KB_derrota` (el modelo de evidencia derrotadora).
3. **`(F6-KR, C4)` → `FALLO POR DISEÑO`:** distingue la factividad interna de `Pr` en `GL` (`GL + T ⊢ ⊥`, `Bateria_GL_con_T_inconsistente`) frente a la metateoría aritmética clásica de Kritchman y Raz (donde no pretenden que `Pr` sea `T`). Evaluar `T` sobre la metateoría cambiaría a `PASA`.
4. **`(F2-Q, C3)` → `FALLO DESCUBIERTO`:** demostrado sobre nuestro modelo testigo `m_F2Q N` (`R 0` universal); no refuta necesariamente toda lectura filosófica posible de Quine (1953) o Williams (2007).
5. **`(F2-BC, C8)` → `PASA`:** `F2-BC` agrupa dos sub-variantes (Binkley `A5c` temporal y Chow `(‡)` sincrónico). El `PASA` proviene de Chow (`F2BC_chow_modelo_sin_KaKb`); Binkley `A5c` por separado no resuelve `C8` (`F2BC_chow_KT`).

- **Precaución adicional en `(F6-KR, C3)`:** el `PASA` depende de la hipótesis adicional explícita de F4b (`¬Pr_{T,S}(m≠N)` o `(m=N → Pr_{T,S}(m≥N))` + `Con(T,S)`), porque sin ella existe el contramodelo `0 → 1` (`F6KR_contramodelo_sin_hipotesis_extra`); pieza propuesta por Claude que requiere revisión humana independiente.

### 17.7 Separación estricta: probado por máquina vs. interpretado

- **Probado por máquina (`[VERIFICADO: Lean 4 v4.33.1, 146/146 teoremas]` + `scripts/generar_matriz.py`):** cada una de las `116` casillas `PASA`, `FALLO POR DISEÑO` y `FALLO DESCUBIERTO` enlaza con teoremas existentes en `lean/teoremas.txt` sin `sorry`, sin `native_decide` y solo con axiomas estándar; el script comprueba `143` casillas, citas en todos los `FD`, totales `81/14/21/27` y los cálculos exactos de `H6` y robustez `(a)`, `(b)`, `(c)`.
- **Interpretado (no decidido por máquina; sujeto a F6, auditoría y F8):** (1) la fidelidad filosófica de las formalizaciones (`m_F2Q N` para Quine/Williams, `m_margen N` para Williamson, `m_F3KB_*` para Kripke/Baltag–Smets); (2) la decisión de evaluar `C4` sobre `K` en `F3-KB` y sobre `Pr` interno en `F6-KR`, así como agrupar Binkley y Chow en `F2-BC`; (3) el peso relativo de los criterios `C1–C10b` y la clasificación global `(a)/(b)/(c)` (reservada para F8).

### 17.8 Parada obligatoria antes de F6

- **Hora de cierre F5 (Ecuador, UTC−5):** `2026-12-22 08:26`.
- **Commits de F5:** `b77603a1` (Paso 0), `cbd2ee68` (Paso 1), `d04e67ff` (Paso 2), `f6d6f7d0` (Paso 3) y commit de cierre (Paso 4 / diario §17 / tablero).
- **Estado:** F5 completada; **detenido esperando aprobación de Luis** para iniciar **F6 (Abogado del diablo)**.

---

## 18. Sesión 11 — Fase F5b: Correcciones metodológicas (matriz `v2` frente a `v1`)

- **Fecha y hora de apertura (Ecuador, UTC−5):** `2026-12-22 08:37`.
- **Estado de F5 v1:** **`EN REVISIÓN` (no aprobada)**; corrida GitHub Actions de cierre de F5 v1: **`51069269267`** (`3/3` jobs en verde: `verificar (lean)` `33 s`, `verificar (z3)` `22 s`, `verificar (isabelle)` `8 s`; commit `3496a39f`).
- **Declaración explícita de origen y momento (regla anti-sesgo e independencia):** **estas correcciones de F5b se deciden DESPUÉS de ver los veredictos de `v1` y fueron propuestas por la sesión coordinadora (Claude)** (aprobadas por Luis). Por ello:
  - `§11` y `textos/citas.md` permanecen intactos (no se editan).
  - La matriz original queda archivada sin cambios en `problems/philosophy-surprise-exam/resultados/matriz_v1.json` y `problems/philosophy-surprise-exam/resultados/matriz_v1.md` (copias exactas del commit `f6d6f7d0`).
  - La matriz corregida se publica como `resultados/matriz_v2.json` y `resultados/matriz_v2.md` (y se refleja en `resultados/matriz.{json,md}` mostrando **ambas** conclusiones, `v1` y `v2`).
  - Su auditoría por Claude no es independiente en estas correcciones; debe declararse en el paper y revisarse por humano junto con las piezas de F4b.
- **Rama:** `antigravity/examen-sorpresa` (sin `/swarm`, sin tocar `main`, `README.md`, otras carpetas ni §§1–17 de este diario).

### 18.1 Paso 1 — Criterio congelado `§11.5 (a)` sobre `v1` y preservación de `v1`

- **Texto congelado literal de `§11.5 (a)` (Nivel 2):** *"si una única familia consistente obtiene `PASA` en las 11 pruebas (o sin ningún `FALLO POR DISEÑO` ni `FALLO DESCUBIERTO`), o si todas las rivales resultan internamente inconsistentes."*
- **Lectura estricta sobre `v1` (`13 × 11`):** en `matriz_v1.{json,md}`, la variante **`F3-KB`** (`INDIRECTA — reconstrucción propia`) obtiene **`10 PASA, 0 FALLO POR DISEÑO, 0 FALLO DESCUBIERTO, 1 FUERA DE ALCANCE`**. Por tanto, **`F3-KB` cumple la cláusula `"(o sin ningún FALLO POR DISEÑO ni FALLO DESCUBIERTO)"` de `§11.5 (a)` a nivel de variante** *(precisión: a nivel de familia, `F3` incluye también a `F3-WS`, que acumula `3 F!`, por lo que `F3` completa no queda libre de fallos)*.
- **Sin clasificación todavía:** conforme al mandato de F5b, no se clasifica aún en `(a)/(b)/(c)` (eso corresponde a F8).

### 18.2 Paso 2 — Una sola vara, separación de filas fusionadas, `C4` con diagonal y 8 teoremas nuevos (`b160b1ff`)

- **Una sola vara (`F3-KB`):** en `v2` todas las pruebas de `F3-KB` se evalúan con la actitud `B` (`KD45`) que recibe el anuncio; `(F3-KB, C4)` pasa de `PASA` (`v1`) a **`FALLO POR DISEÑO`** (`F3KB_modelo_dos_niveles`, `F3KB_B_es_K45_Obs_RM`; Marcoci 2010 pp. 13–15, 18 citando Baltag & Smets 2010 cap. 3 y Kripke 2011 n. 8, `INDIRECTA`). La lectura alternativa **`solo K`** se muestra aparte (no sumada a los totales `15 × 11`): (i) exigiendo `K_0(Anuncio_K)` colapsa (`1 P / 0 FD / 9 F! / 1 FA`, `Bateria_F3KB_soloK_colapso`); (ii) sin exigir `K_0(Anuncio_K)` reproduce exactamente a `F2-Q` (`8 P / 1 FD / 1 F! / 1 FA`).
- **Filas separadas:**
  - `F1-KM` → **`F1-KM-D3`** (2 días, `C6 = FA`, `C4 = PASA` con `diag_D3` vía `Bateria_F1KM_D3_C4_consistente`) y **`F1-KM-D5`** (El Conocedor, `C7 = FA`, `C9 = FA`, **`C4 = FALLO POR DISEÑO`** porque `diag_D5 + R1 + T ⊢ ⊥` en `Bateria_F1KM_D5_C4_inconsistente`).
  - `F2-BC` → **`F2-B`** (Binkley `A5c`, `C8 = FALLO DESCUBIERTO` vía `F2BC_chow_KT`) y **`F2-C`** (Chow `(‡)`, vara `K_a ∧ K_b` sin `K_a K_b`, con `m_chow_fuerte` único en `S5` para `C1–C5, C8`, `C6 = F!`, `C7 = F!` vía `Bateria_F2C_C7_baraja_imposible` y `C9 = F!` vía `Bateria_F2C_C9_condicional_imposible`).
- **`C4` revisada con diagonal en `F1-FB`:** `Bateria_F1FB_C4_consistente` prueba en un modelo `S5` de 1 mundo (`E_0 = True, S = False`) que `rR1KT + diag_FB + E_unico_f` es consistente (`C4` sigue `PASA`; solo se refuta `S`).
- **Columna aparte `PASA CONDICIONADO` (sin crear quinto veredicto):** `(F6-KR, C3)` conserva el veredicto congelado `PASA` y lleva la columna aparte **`Condición: PASA CONDICIONADO`** por requerir la hipótesis adicional explícita de F4b (`¬Pr_{T,S}(m≠N)` o `(m=N → Pr_{T,S}(m≥N))` + `Con(T,S)`).
- **Auditoría de los `154/154` teoremas (`Bateria.lean`, `+8`, `0` errores, `0` advertencias, `0` `sorry`, `0` `native_decide`):**
  - Sin axiomas (`[]`): **`21`** (nuevos sin axiomas: `Bateria_F1KM_D5_C4_inconsistente`, `Bateria_F2C_C7_baraja_imposible`, `Bateria_F2C_C9_condicional_imposible`).
  - Solo `[propext]`: **`11`** (nuevo: `Bateria_F2C_chow_fuerte`).
  - `[Quot.sound, propext]`: **`40`** (nuevo: `Bateria_F4TOP_soloNdias_C9_vacio`).
  - `[Classical.choice, Quot.sound, propext]`: **`82`** (nuevos: `Bateria_F1KM_D3_C4_consistente`, `Bateria_F1FB_C4_consistente`, `Bateria_F3KB_soloK_colapso`).
  - Los 4 teoremas constructivos de `F7-RAM` en `Bateria.lean` siguen sin `Classical.choice` (`C3, C5, C9`: `[propext]`; `C6`: `[]`).

### 18.3 Paso 3 — Coherencia de testigos en `C1–C5` y lectura `F4-TOP (solo N días)`

- **Coherencia de testigos (`resultados/matriz_v2.md` §3):** `F2-C` usa **un único modelo** (`m_chow_fuerte`) para `C1–C5` y `C8`; `F2-Q`, `F2-B`, `F3-WS`, `F4-PAL`, `F5-KK`, `F6-DZ` y `F1-HM` (`C1–C4`) usan **una misma familia parametrizada en `N`**; `F3-KB` usa `m_F3KB_dos_niveles N` en `C1–C5` (y cambia a `m_F3KB_derrota N` en `C9`); `F6-KR` usa `V_KR_bloqueo` en `C1, C2, C5` (`C3` sintáctico condicionado, `C4` es `GL + T ⊢ ⊥`). **No** comparten un solo modelo `F4-TOP` (múltiples espacios, ninguno es `N` días) ni `F7-RAM` (`M_SEP3`, `M_antes_RAM`, `M_inf` y `M_SEP3_cond`).
- **Lectura `F4-TOP (solo N días)` (`baseDias N hN`):** `Bateria_F4TOP_soloNdias_C9_vacio` prueba `d_∞(E) = ∅` para todo `E ⊆ Fin N`. En esa lectura aparte, `F4-TOP` cae de **`7 P / 0 FD / 2 F! / 2 FA`** a **`1 P / 0 FD / 7 F! / 3 FA`** (solo pasa `C4`) y sale de las variantes consistentes (`11` consistentes en `v2`, `9` sin `INDIRECTA`).

### 18.4 Paso 4 — Comparación estricta (`FA` no es fallo) y `C10b` estructural (`36d28f83`)

- **Verificación del recálculo de Claude sobre `v1` (`13 × 11`):** **COINCIDE EXACTAMENTE (`True`)**:
  - `26` pares estrictos incomparables (`P` frente a `FD`/`F!`, sin contar `FA`).
  - `6` sobreviven a quitar cualquier 1 prueba `C`: `F2-Q` con `F2-BC`, `F3-WS`, `F4-TOP`, `F5-KK`, `F6-KR` y `F7-RAM`.
  - Sin `INDIRECTA` en `v1`: `0` sin fallos (`§11.5a`), `23` pares, `5` sobreviven LOO.
- **Matriz principal `v2` (`15 × 11 = 165` casillas; `85 P / 20 FD / 25 F! / 35 FA`; `LEAN` = `110`, `LEAN+TEXTO` = `20`, `TEXTO` = `35`, `ARGUMENTO` = `0`):**

| Escenario (`v2`) | Variantes | Consistentes | `0 FD, 0 F!` (`§11.5a`) | Pares incomp. | Sobreviven LOO criterios |
|---|---|---|---|---|---|
| Base `v2` (`F3-KB` vara `B`, `F4-TOP` general) | 15 | 12 | ninguna | **43** | **7** (`F2-Q` con `F2-B, F2-C, F3-WS, F4-TOP, F5-KK, F6-KR, F7-RAM`) |
| Sin `INDIRECTA` (`F3-KB`, `F5-KK`) | 13 | 10 | ninguna | **31** | **6** (los mismos sin `F5-KK`) |
| Sin casilla `(F6-KR, C3)` (`PASA CONDICIONADO` → `FA`) | 15 | 12 | ninguna | **42** | **6** (los mismos sin `F6-KR`) |
| Sin `(F6-KR, C3)` y sin `INDIRECTA` | 13 | 10 | ninguna | **30** | **5** |
| Con `F4-TOP (solo N días)` | 15 | 11 | ninguna | **37** | **6** (los mismos sin `F4-TOP`) |
| Con `F4-TOP (solo N días)` y sin `INDIRECTA` | 13 | 9 | ninguna | **26** | **5** |
| Sin `F2-Q` y sin `INDIRECTA` | 12 | 9 | ninguna | **23** | **0** |

- ***Leave-one-criterion-out* en `v2`:** solo dos eliminaciones dejan una variante sin fallos en `v2` (`sin C3` → `F6-DZ`, incluso sin `INDIRECTA`; `sin C4` → `F3-KB`, solo con `INDIRECTA`). En `sin C10b`, nadie queda sin fallos y siguen los `43` pares (`31` sin `INDIRECTA`).
- ***Leave-one-variant-out* en `v2` (detalle en `resultados/matriz_v2.md` §4.4):** al quitar cualquier variante distinta de `F2-Q` quedan `33–39` pares base y `6–7` pares fijos que sobreviven a todo LOO. **Al quitar `F2-Q`** siguen quedando **`33`** pares base (`23` sin `INDIRECTA`) y al menos **`20`** bajo cualquier eliminación de 1 criterio, pero **`0`** pares concretos sobreviven simultáneamente a las 11 eliminaciones.
- **Declaración estructural sobre `"ninguna pasa las 11"`:** `C10b` (topología evidencial infinita) solo es expresable en `F4-TOP`, que a su vez es `FA` en `C8` y `C10a`. Por tanto, `"0 pasan las 11"` es **en parte estructural**; la cláusula no trivial es `§11.5 (a)` (`0 FD` y `0 F!`).

### 18.5 Paso 5 — Decisión de `H6` en `v1` y en `v2` por separado, y qué cambia vs. qué se mantiene

- **`H6` en `v1` (`13 × 11`):** ninguna variante pasa las 11 (artefacto estructural de `C10b`); `26` pares estrictos incomparables (`6` sobreviven LOO). **Salvedad de `§11.5 (a)`:** `F3-KB` (`INDIRECTA`) obtiene `10 P / 0 FD / 0 F! / 1 FA` y cumple esa cláusula a nivel de variante (no como familia completa `F3`, ni sin `INDIRECTA`).
- **`H6` en `v2` (`15 × 11`):** **CONFIRMADA** en la cláusula sustantiva (`0` variantes pasan las 11 **y** `0` variantes quedan con `0 FD, 0 F!`, tanto con `INDIRECTA` como sin `INDIRECTA`, y también sin `(F6-KR, C3)` o con `F4-TOP solo N días`); `43` pares estrictos incomparables (`31` sin `INDIRECTA`), `7` sobreviven a todo LOO (`6` sin `INDIRECTA`, `5` además sin `(F6-KR, C3)`).
- **Qué cambia entre `v1` y `v2`:** (1) `13 × 11 = 143` → `15 × 11 = 165` al separar `D3`/`D5` y `F2-B`/`F2-C`; (2) `§11.5 (a)`: `['F3-KB']` en `v1` → `[]` en `v2` (vara `B` en `C4`); (3) `(F1-KM-D5, C4)`: `P` → `FD`; (4) `(F2-B, C8)`: `P` → `F!` mientras `F2-C` pasa `C1–C5, C8` y falla `C7, C9`; (5) pares estrictos: `26` (`6` LOO) → `43` (`7` LOO); (6) `F4-TOP (solo N días)` explicitado (`1 P / 0 FD / 7 F! / 3 FA`); (7) `(F6-KR, C3)` marcado aparte `PASA CONDICIONADO`.
- **Qué se mantiene entre `v1` y `v2`:** (1) `0` variantes pasan las 11 (en parte por `C10b`); (2) sin `INDIRECTA`, `0` variantes quedan con `0 FD, 0 F!` y `0` alcanzan `10/10` en LOO; (3) `100 %` de `P`, `FD` y `F!` con respaldo Lean (`0` solo `ARGUMENTO`); (4) los pares que resisten todo LOO se anclan por entero en `F2-Q`; (5) fallos `C6` y asimetría `F4-TOP` (`C10b` vs. `C6–C7`); (6) los 3 niveles de `(F7-RAM, C4)` y el contraste `GL + T ⊢ ⊥` de `F6-KR`.
- **Sin clasificación `(a)/(b)/(c)` todavía:** reservada para F8.

### 18.6 Separación estricta: probado por máquina vs. interpretado

- **Probado por máquina (`[VERIFICADO: Lean 4 v4.33.1, 154/154 teoremas]` + `scripts/generar_matriz.py`):** los 8 teoremas nuevos de F5b (incluidos `diag_D5 + R1 + T ⊢ ⊥` sin axiomas, consistencia de `diag_D3`/`diag_FB` con `rR1KT`, `Bateria_F3KB_soloK_colapso`, `m_chow_fuerte`, imposibilidades `C7`/`C9` en `F2-C` y `Bateria_F4TOP_soloNdias_C9_vacio`), las `165` casillas (`130` con respaldo Lean + `35` `FA`), la identidad byte a byte de `matriz_v1.{json,md}`, el recálculo exacto `26/6` en `v1` y los conteos `43/7`, `31/6`, `42/6`, `37/6`, `33/0` en `v2`.
- **Interpretado (no decidido por máquina; sujeto a F6, auditoría y F8):** las decisiones metodológicas post-hoc propuestas por Claude (evaluar `F3-KB` con vara `B`, incluir `diag_D5` en `C4`, separar `F2-B`/`F2-C` y `D3`/`D5`, marcar `PASA CONDICIONADO`), la fidelidad filosófica de las reconstrucciones `INDIRECTA` (`F3-KB`, `F5-KK`) y la clasificación global `(a)/(b)/(c)`.

### 18.7 Parada obligatoria antes de F6

- **Hora de cierre F5b (Ecuador, UTC−5):** `2026-12-22 08:40`.
- **Commits de F5b:** `09759630` (Paso 1), `b160b1ff` (Paso 2), `36d28f83` (Pasos 2–5: generador y `matriz_v2`) y commit de cierre (diario §18 y tablero).
- **Estado:** F5b completada; **detenido esperando aprobación de Luis** (no se inicia **F6**).

## 19. Sesión 12 — Fase F6: Abogado del diablo

- **Fecha y hora de inicio (Ecuador, UTC−5):** `2026-12-22 08:49`
- **Aprobación de F5b por Luis y cierre CI de F5b:** F5b fue aprobada por Luis; corrida de GitHub Actions **`#51072340927`** sobre `219d9088` (**`3/3` jobs en verde**: `lean`, `z3`, `isabelle`).
- **Rama:** `antigravity/examen-sorpresa` (sin `/swarm`, sin tocar `main`, `README.md`, otras carpetas, `textos/citas.md`, `§§1–18` ni `resultados/matriz_v1.{json,md}`, `resultados/matriz_v2.{json,md}` o `resultados/matriz.{json,md}`).
- **Reglas de F6:** defender lo mejor posible cada solución que falló (no confirmar nuestra conclusión); máximo una versión reforzada por variante en fila aparte con sufijo `+` (sin reemplazar filas de `v2`); declarar procedencia (`texto + pág.` o `reconstrucción propia`) y si cambia la vara; *commit* con *push* por paso; **no** añadir el coste exploratorio de `F3-KB+` como prueba nueva; **no** clasificar en `(a)/(b)/(c)` (eso es F8); detenerse antes de F7.
- **Atribución `[Claude]` (nota de independencia):** en esta fase la sesión coordinadora (**Claude**) propuso **`F3-KB+`** (actitud mixta declarada desde el inicio) y **`F2-Q+`** (`K_0 E` sin `K_0 S` en dos clases aisladas), aprobadas por Luis. Su auditoría por Claude no es independiente en esas piezas y debe declararse en el paper.

### 19.1 Definiciones congeladas de las versiones `+` (previas a veredictos)

- **Regla anti-sesgo:** antes de formalizar veredictos ni generar `matriz_v3`, se congelan las definiciones operativas, procedencias, varas y testigos objetivo de las **7 variantes `+`** (`F3-KB+` `[Claude]`, `F2-Q+` `[Claude]`, `F6-DZ+`, `F7-RAM+`, `F6-KR+`, `F2-C+`, `F1-HM+`) y de los **5 candidatos a verificación de imposibilidad** (`F4-PAL+`, `F5-KK+`, `F2-B+`, `F3-WS+`, `F4-TOP+`) en [`resultados/definiciones_f6.md`](../problems/philosophy-surprise-exam/resultados/definiciones_f6.md), **sin** incluir tablas de veredictos.
- **Declaración previa de cambio de vara:** `F6-KR+` cambia explícitamente la vara de `C4` respecto a `v2` (evaluando lógica clásica y `T` en la metateoría clásica en lugar de `Pr φ → φ` interno en `GL`); se detallará lo que se pierde al hacerlo.

### 19.2 Paso 1 — `F3-KB+` (`[Claude]`, `INDIRECTA — reconstrucción propia`)

- **Resultado en las 11 pruebas (`matriz_v3`):** **`10 P / 0 FD / 0 F! / 1 FA`** (`C1–C10a = P`, `C10b = FA`), respaldado por `Abogado_F3KBplus_exploratorio_cree_ultimo`, `F3KB_K_es_S5_Obs_Ret` y `F3KB_modelo_dos_niveles` (vía Marcoci 2010, pp. 13–15 y 18, sobre Baltag & Smets 2010 cap. 3 y Kripke 2011 n. 8).
- **Cláusula `§11.5 (a)`:** **`F3-KB+` cumple `0 FD` y `0 F!` a nivel de variante**, con su etiqueta **`INDIRECTA`**. *(Precisiones: no es fuente primaria directa, ni cierra la familia `F3` completa porque `F3-WS` acumula `3 F!`.)*
- **¿Es legítimo exigir factividad `T` (`C4`) a una solución basada en creencia?**
  - *A favor de exigir `T` (vara uniforme de `v2`):* el enunciado clásico dice *"no podrán **saber** de antemano"* y el anuncio funciona como entrada fáctica de la deducción; si se permite rebajar la actitud receptora a creencia no factiva `B` (`KD45`) sin penalización en `C4`, el choque se evita precisamente relajando una de las piezas de los MUS de F3a/F3b (la factividad de la recepción).
  - *En contra de exigir `T` a `B` (defensa de `F3-KB+`):* en la epistemología formal de revisión de creencias (Baltag–Smets / Kripke), recibir un testimonio verbal nunca garantiza verdad infalible; la actitud racional ante un anuncio es creencia revisable `B`, mientras el conocimiento duro `K` sigue siendo plenamente clásico y factivo (`S5`). Exigir `T` sobre `B` equivale a descartar por definición el marco de plausibilidad entero.
- **Coste exploratorio fuera de la batería (NO añadido como prueba nueva):** `Abogado_F3KBplus_exploratorio_cree_ultimo` confirma que en `m_F3KB_dos_niveles N`, en la víspera del último día, el alumno **ya cree** que el examen es mañana (`B_{N-1} E_{N-1}`), y que si la sorpresa se midiera con `B` en lugar de `K`, **todo** `ModeloPlaus` colapsa (`F3KB_colapso_RM_doxastico`, sin hipótesis `hD`).

### 19.3 Paso 2 — `F2-Q+` (`[Claude]`) y el intercambio general `C3 ↔ C6`

- **`F2-Q+` (`m_F2Q_plus N`, `Abogado_F2Qplus_modelo_N_ge_2`, `Abogado_F2Qplus_C8_modelo`):** para `N ≥ 2` mantiene `S5 + Obs + Ret`, sabe `E` (`K_0 E_exacto`), **pasa `C3`** (excluye estrictamente `wnone = N`) y conserva `C1, C2, C4, C7, C8, C9, C10a` (mantiene `C5 = FD` por `¬K_0 S`), pero **ahora falla `C6` (`N = 1`, `F!`)** y pierde la sorpresa el último día (`¬S (N − 1)`). Perfil: **`8 P / 1 FD / 1 F! / 1 FA`** (intercambio exacto `C3 ↔ C6`).
- **Teorema general de intercambio en `N = 1` (`Abogado_intercambio_N1_KE_impide_S`):** en **todo** `Modelo W 1` con factividad local `T_w0_t0`, `K_0 E_exacto → K_0 E_0 ∧ ¬S`. Es lógicamente imposible tener contenido sobre `E` y sorpresa a la vez cuando solo hay un día.
- **Mismo intercambio en `F6-DZ+` (`Abogado_F6DZplus_N1_imposible`):** añadir `□E` (`Box isDay`) a `◇σ` en `m_S5_DZ_plus N` (`N ≥ 2`) pasa `C3`, pero en `N = 1` prueba generalmente `□isDay → ¬◇σ`. Perfil: **`7 P / 0 FD / 1 F! / 3 FA`** (intercambio exacto `C3 ↔ C6`).
- **Tercera instancia independiente (`F1-HM+`, `I3'`):** en sentido inverso, cambiar `I4'` por `I3'` salva `C6` (`N = 1`) pero hace perder `C3` (`Abogado_F1HMplus_I3_C3_no_reduce`).

### 19.4 Paso 3 — Las demás versiones `+`, imposibilidades probadas y axiomas Lean (`165/165`)

- **7 filas `+` añadidas en `v3` (`15 + 7 = 22`, sin reemplazar `v2`):** ver tabla completa en [`resultados/matriz_v3.md`](../problems/philosophy-surprise-exam/resultados/matriz_v3.md) §2:
  - `F3-KB+` (`[Claude]`, `INDIRECTA — reconstrucción propia`): `10/0/0/1` (`C4: FD→P`).
  - `F2-Q+` (`[Claude]`, `reconstrucción propia`): `8/1/1/1` (`C3: F!→P`, `C6: P→F!`).
  - `F6-DZ+` (`reconstrucción propia`): `7/0/1/3` (`C3: F!→P`, `C6: P→F!`).
  - `F7-RAM+` (`reconstrucción propia`): `6/0/2/3` (`C4: FD→P` — `Abogado_F7RAMplus_C4_completa` prueba `φ ∨ ¬φ` objeto para **toda** `FormCEPAL`, `T` y `Cierre` en todo poset de Beth finito y reflexivo; *salvedad:* usa `Classical.choice` en la metateoría para inspeccionar hojas, y la bivalencia semántica en la raíz sigue fallando).
  - `F6-KR+` (`reconstrucción propia`, **`CAMBIA VARA`**): `7/0/1/3` (`C4: FD→P` con `Abogado_F6KRplus_C4_metateoria`, evaluando clásica y `T` en la metateoría `evalHM`; *lo perdido:* `GL + T ⊢ ⊥` sigue intacto internamente y `Con(T,S)` permanece externa; `C3` sigue **`PASA CONDICIONADO`**).
  - `F2-C+` (`reconstrucción propia`, testigo único `m_chow_baraja_Kb`): `7/0/2/2` (`C7, C9: F!→P`; `C5: P→F!`, no `FD`, porque Chow 1998 no declara renunciar a `K_a (‡)`).
  - `F1-HM+` (`DIRECTA`, Halpern & Moses 1986 pp. 292–293, `I3'`): `6/0/2/3` (`C6: F!→P`, `C3: P→F!`).
- **5 candidatos sin fila `+`:**
  - `F4-PAL+`: **imposible en `N` días** (`Abogado_F4PALplus_imposible_Ndias`: ningún subconjunto no vacío `A : Fin N → Prop` satisface `∀ w, A w → SURPRISE_PAL A w`). Fuera de este esquema en `N` días: `"no encontré"`.
  - `F5-KK+`: bloqueos `C6` (`F5KK_coste_N1_general`) y `C8` (`F2BC_chow_KT`) probados en Lean; fuera de su vara: `"no encontré"`.
  - `F2-B+`: bloqueos `C6` (`F2BC_binkley_A5c_falla_n1`), `C8` (`F2BC_chow_KT`) y `C10a` (`F3WS_coste_chihara_C10a`) probados en Lean; fuera de su vara: `"no encontré"`.
  - `F3-WS+`: bloqueos `C6` (`F3WS_coste_n1_C6`), `C8` (`F2BC_chow_KT`) y `C10a` (`F3WS_coste_chihara_C10a`) probados en Lean; fuera de su vara: `"no encontré"`.
  - `F4-TOP+`: bloqueos `C6`, `C7` (`Bateria_F4TOP_C6_C7_finito_T0_vacio`) y `N` días (`F4TOP_N_dias_nucleo_vacio`) probados en Lean; `baseMixto3'` unifica testigos de `C1–C5, C9` sin cambiar veredictos; fuera de `BaseFuerte`: `"no encontré"`.
- **Auditoría Lean de `165/165` teoremas (`Abogado.lean` +11, commit `6e27504f`, `0` errores, `0` advertencias, `0` `sorry`, `0` `native_decide`):**
  - Sin axiomas (`[]`): **`21`**.
  - Solo `[propext]`: **`13`** (nuevos: `Abogado_F2Qplus_C8_modelo`, `Abogado_F2Cplus_solo_Kb`).
  - `[Quot.sound, propext]`: **`42`** (nuevos: `Abogado_intercambio_N1_KE_impide_S`, `Abogado_F6DZplus_N1_imposible`).
  - `[Classical.choice, Quot.sound, propext]`: **`89`** (los 7 restantes de `Abogado.lean`).
  - Los 8 teoremas constructivos de `F7-RAM` en `Familia7RAM.lean` (4) y `Bateria.lean` (4) siguen estrictamente libres de `Classical.choice`.

### 19.5 Paso 4 — Recálculo en `matriz_v3` y pregunta clave (`SOLO "+"`, commit `dac69445`)

- **Totales `v3` (`22 × 11 = 242` casillas):** `136 P / 21 FD / 34 F! / 51 FA` (`LEAN`: `170`, `LEAN+TEXTO`: `21`, `TEXTO`: `51`, `ARGUMENTO`: `0`). Las `15` filas de `v2` coinciden íntegramente con `resultados/matriz_v2.json`.

| Escenario (`v3`) | Var. | Consist. | `0 FD, 0 F!` (`§11.5a`) | Pares incomp. | Sobreviven LOO criterios |
|---|---|---|---|---|---|
| `v3` completo | 22 | 19 | `F3-KB+` | **92** | **13** |
| `v3` sin `INDIRECTA` | 19 | 16 | ninguna | **71** | **12** |
| `v3` sin `PASA CONDICIONADO` | 22 | 19 | `F3-KB+` | **90** | **11** |
| `SOLO las 7 filas '+'` | 7 | 7 | `F3-KB+` | **7** | **1** (`F7-RAM+ vs F1-HM+`) |
| `SOLO filas '+'` sin `INDIRECTA` | 6 | 6 | ninguna | **7** | **1** (`F7-RAM+ vs F1-HM+`) |
| `CARTERA SOLO '+'` (`15` filas) | 15 | 12 | `F3-KB+` | **24** | **2** (`F1-HM+ vs F4-TOP`, `F1-HM+ vs F7-RAM+`) |
| `CARTERA SOLO '+'` sin `INDIRECTA` (`13` filas) | 13 | 10 | ninguna | **21** | **2** (`F1-HM+ vs F4-TOP`, `F1-HM+ vs F7-RAM+`) |
| `CARTERA SOLO '+'` sin `INDIRECTA` ni `F6-KR+` (`12` filas) | 12 | 9 | ninguna | **20** | **2** (`F1-HM+ vs F4-TOP`, `F1-HM+ vs F7-RAM+`) |
| `CARTERA SOLO '+'` con `F4-TOP (solo N días)` sin `INDIRECTA` | 13 | 9 | ninguna | **17** | **1** (`F1-HM+ vs F7-RAM+`) |

- **Hallazgo crítico en `CARTERA SOLO '+'` (`sin C6`):** al retirar **`C6` (`N = 1`)** sin `INDIRECTA`, **tanto `F6-DZ+` como `F6-KR+` quedan con `0 FD, 0 F!`** (`14` pares restantes). Con `INDIRECTA`, `F3-KB+` ya tiene `0 FD, 0 F!` en los 11 escenarios LOO.
- **Hallazgo crítico en *leave-one-variant-out* (`CARTERA SOLO '+'`):** al retirar **`F1-HM+`**, los pares base bajan a `14`, pero al retirar además **`C5`** caen a **`0` pares** (`min_pares_loo_c = 0`).
- **Respuesta a la pregunta clave (*¿sobrevive la conclusión si se usan SOLO las versiones `+`?*):** **NO sobrevive intacta.** Con `INDIRECTA` admitida, **`F3-KB+`** gana `§11.5 (a)` (`10/0/0/1`); sin `INDIRECTA`, aunque nadie logra `0 FD, 0 F!` en las 11 pruebas completas, el número de pares LOO fijos se desploma de `7` (`v2`) a `2` (`1` en las 6 filas `+` sin `INDIRECTA` o con `F4-TOP solo N días`), desaparecen al quitar `F1-HM+` y `C5`, y quitar `C6` deja **dos** variantes sin fallos (`F6-DZ+` y `F6-KR+`).

### 19.6 Paso 5 — Informe del abogado del diablo (sin clasificación `(a)/(b)/(c)`)

**El mejor argumento contra nuestra conclusión (en un solo párrafo, sin suavizarlo):**

> La aparente ausencia de una solución ganadora en `v2` depende de haber juzgado a las mejores soluciones rivales con una vara innecesariamente hostil —y en varios puntos fijada *después* de ver los resultados de `v1`—: si se declara explícitamente desde el inicio la arquitectura estándar de la epistemología doxástica (`K` factivo para hechos y sorpresa, `B` revisable para recibir un anuncio verbal), **`F3-KB+`** obtiene `10 PASA, 0 FALLO POR DISEÑO, 0 FALLO DESCUBIERTO` y satisface la propia cláusula `§11.5 (a)` sin perder ninguna prueba de la batería; e incluso si un escéptico descarta `F3-KB+` por su etiqueta `INDIRECTA`, el resto del mapa tampoco conserva la robustez proclamada en `v2` cuando cada rival se reemplaza por su versión reforzada (`CARTERA SOLO '+'`), porque los pares incomparables fijos bajo *leave-one-criterion-out* se derrumban de `7` a solo `2` (y a `0` si se retiran `F1-HM+` y `C5`), mientras que si se discute que el caso degenerado de 1 día (`C6`, la paradoja mooreana) sea un requisito exigible al examen semanal, **tanto `F6-DZ+` como `F6-KR+` quedan simultáneamente libres de todo fallo** incluso sin ninguna fuente indirecta.

- **Conclusiones que cayeron en F6:**
  1. Que ninguna variante reforzada cumpla `§11.5 (a)` cuando se admite `INDIRECTA`: **`F3-KB+`** la cumple (`10/0/0/1`).
  2. Que el argumento contra `F7-RAM` en `C4` fuera el fallo del tercero excluido objeto en árboles finitos: **`Abogado_F7RAMplus_C4_completa`** prueba `φ ∨ ¬φ` objeto para **toda** `FormCEPAL`, `T` y `Cierre` en todo poset de Beth finito reflexivo.
  3. Que el núcleo de `7` pares fijos LOO en `v2` (anclados en `F2-Q`) permanezca robusto al sustituir por versiones `+`: en `CARTERA SOLO '+'` cae a `2` (`1` en `solo_7_plus` o con `F4-TOP solo N días`).
- **Conclusiones que se debilitaron:**
  1. La invariancia frente a eliminar una sola prueba `C`: en `CARTERA SOLO '+'` sin `INDIRECTA`, quitar `C6` deja **dos** variantes sin fallos (`F6-DZ+`, `F6-KR+`), y quitar `F1-HM+` junto con `C5` deja `0` pares incomparables.
  2. El alcance de `F2-Q` y `F6-DZ` como variantes "sin contenido (`C3 = F!`)" y de `F2-C` como "incapaz de `C7/C9`": las tres son reparables a cambio de pagar `C6` o `C5`.
- **Conclusiones que resistieron:**
  1. **El intercambio estructural `C3 ↔ C6`**, ahora probado en tres formalismos independientes (`F2-Q+` vía `Abogado_intercambio_N1_KE_impide_S`, `F6-DZ+` vía `Abogado_F6DZplus_N1_imposible` y `F1-HM+` vía `Abogado_F1HMplus_I3_C3_no_reduce`).
  2. **La imposibilidad del anuncio persistente en `PAL` sobre `N` días** (`Abogado_F4PALplus_imposible_Ndias`), y la persistencia de los bloqueos Lean en `F5-KK+`, `F2-B+`, `F3-WS+` y `F4-TOP+`.
  3. **Ausencia de ganador sin `INDIRECTA` y con las 11 pruebas completas:** ni siquiera en `v3` (`22` filas, `16` consistentes no indirectas) ninguna variante directa queda con `0 FD, 0 F!` sobre las 11 pruebas a la vez.
  4. **Trazabilidad total:** `165/165` teoremas verificados en Lean (`0` `ARGUMENTO`), preservación intacta de `v1` y `v2`, y separación explícita del cambio de vara en `F6-KR+`.
- **Sin clasificación `(a)/(b)/(c)` todavía:** reservada exclusivamente para F8.

### 19.7 Separación estricta (probado por máquina vs. interpretado) y parada antes de F7

- **Probado por máquina (`[VERIFICADO: Lean 4 v4.33.1, 165/165 teoremas]` + `scripts/generar_matriz_v3.py`):** los 11 teoremas nuevos de `Abogado.lean`, el desglose exacto de axiomas (`21 / 13 / 42 / 89`), los `8` constructivos de `F7-RAM` sin `Classical.choice`, las `242` casillas de `matriz_v3` (`191` con respaldo Lean, `51` `FA`, `0` `ARGUMENTO`), la identidad de las 15 filas de `v2`, todos los conteos `v3` y `CARTERA SOLO '+'`, y el hallazgo `sin F1-HM+ y sin C5 = 0 pares`.
- **Interpretado (sujeto a auditoría humana/externa y a F8):** la legitimidad de la actitud mixta de `F3-KB+` (exigir o no `T` a `B`), la legitimidad del cambio de vara en `F6-KR+`, si `C6` (`N = 1`) debe pesar igual que el examen de varios días, la fidelidad filosófica de las reconstrucciones `INDIRECTA` y cualquier clasificación global `(a)/(b)/(c)`.
- **Hora de cierre F6 (Ecuador, UTC−5):** `2026-12-22 08:56`.
- **Commits de F6:** `784a06c5` (Paso 0: `definiciones_f6.md` + apertura §19), `6e27504f` (Pasos 1–3: `Abogado.lean`, `165` teoremas), `dac69445` (Paso 4: `generar_matriz_v3.py` y `matriz_v3.{json,md}`) y commit de cierre (diario §19 y `TABLERO.md`).
- **Estado:** F6 completada; **detenido esperando aprobación de Luis** (no se inicia **F7**).

---

## 20. Sesión 13 — Fase F6b: Fidelidad textual y análisis principal

- **Fecha y hora de apertura (Ecuador, UTC−5):** `2026-12-22 09:19`.
- **Aprobación formal de F6 y corrida CI:** F6 aprobada en lo formal por Luis; corrida de GitHub Actions de cierre de F6 **`#51075692159`** (commit `29b735c7`, **`3/3` jobs en verde**: `verificar (isabelle)` `10 s`, `verificar (z3)` `27 s`, `verificar (lean)` `37 s`).
- **Rama y preservación:** `antigravity/examen-sorpresa` (sin `/swarm`, sin tocar `main`, `README.md`, otras carpetas). **No se editan** el pre-registro congelado `§11` (ni `§§1–19`), `textos/citas.md` ni las matrices archivadas `resultados/matriz_v1.{json,md}`, `resultados/matriz_v2.{json,md}`, `resultados/matriz.{json,md}` y `resultados/matriz_v3.{json,md}`.
- **Alcance:** auditar la atribución real de `F3-KB`, formalizar en Lean 4 la propuesta efectiva de Baltag & Smets (`F3-BS`), renombrar la variante híbrida a `F3-MIX` (`reconstrucción propia`), construir `resultados/matriz_principal.{json,md}` respetando la regla congelada *antes* de los veredictos (`resultados/traduccion_operativa.md` l. 71), y listar qué puede y qué no puede decir el paper. **Sin clasificación `(a)/(b)/(c)`** (reservada para F8). **Parada obligatoria antes de F7.**

### 20.1 Paso 1 — ¿De quién es `F3-KB`? (auditoría de fuentes primarias)

1. **Marcoci (2010), cap. 3 completo (pp. 37–45 impreso; PDF recuperado vía Wayback Machine de `https://eprints.illc.uva.nl/id/document/1979`, archivo `MoL-2010-18.text.pdf`, offset PDF `+1`; acceso abierto `DIRECTA`):**
   - **Definición de `Surprise` de Baltag y Smets (§3.3, p. 42 y nota 5):** usan **creencia `B`** (mundos maximales en un orden de plausibilidad), **no** conocimiento `K`.
     - Cita literal (p. 42): *"To begin with, Baltag and Smets construe the fact that the exam will be a surprise as 'the evening before the exam day, the students will not believe that the exam is tomorrow':"*
     - Fórmula impresa (p. 42): `Surprise = ⋀_{we ≤ i ≤ fr} (i → [!(⋀_{we ≤ j < fr} ¬j)]¬Bi)` *(nota: errata tipográfica literal `j < fr` en el impreso de Marcoci en lugar de `j < i`; Baltag 2009 slide 47 imprime `j ≤ i − 1`).*
     - Nota 5 (p. 42): *"Remark that here believe is not a regular Kripke modality, but a modality defined in terms of the maximal worlds in a plausibility ordering. Compare to Gerbrandy who takes 'surprise' to be a K45 (Kripke) modality."*
   - **Anuncio autorreferencial, política `T` y qué termina creyendo/sabiendo el alumno (pp. 41–43):** el anuncio es `*(NEXT surprise)` (p. 42, n. 6), evaluado frente a `!, ⇑, ↑, MAGM` (`MAGM`, p. 41, n. 4: `[*φ]¬K¬(BEFORE φ) ⇒ [*φ]B(BEFORE φ)`). La política única `T` respetuosa de `MAGM` (p. 43) impone `[T]¬K¬surprise ⇒ [T]Bsurprise`, **pero** se demuestra `K(⋁_{1 ≤ i ≤ 5} i) ⇒ ¬Bsurprise` (p. 43 — **contraparte exacta de nuestro teorema `F3KB_colapso_RM_doxastico`**). Ello fuerza `[T]¬K¬surprise ⇒ [T]FALSE`, es decir **`K¬surprise`**, y produce el orden lineal de plausibilidad **`we ← th ← fr`** (el día más temprano remanente es siempre el más plausible).
     - Cita literal (p. 43): *"So the student will know the teacher lied, and the exam will not be a surprise, whenever it comes (even on Monday!)."*
   - **¿Es satisfacible el anuncio? NO (§3.4(1), p. 43):**
     - Cita literal (p. 43): *"Baltag and Smets' solution imply that after the announcement not only that the students do not believe what the teacher announced, but they actually believe the opposite. Therefore, their solution does not make the announcement satisfiable (they even refer to it as a Moore sentence)."*
   - **Resumen de evaluación §3.4(1)–(9) (pp. 43–45):** falla `(1)` satisfacibilidad (p. 43), `(2)` ejecutabilidad (p. 43), `(4)` razonamiento de los alumnos (pp. 43–44), `(5)` bajo la lectura de confianza de Sorensen (p. 44: los alumnos aprenden lo opuesto, `K¬surprise`, como en Quine), `(8)` motivación contraintuitiva del profesor (pp. 44–45) y `(9)` variaciones (p. 45: genera una paradoja del mentiroso si los alumnos siempre confían). Cumple `(3)` significado autorreferencial (p. 43) y `(6)` rol de la audiencia (p. 44); `(7)` resulta parcial/remediable (p. 44).

2. **Baltag (2009), *"Surprise! Or How to Avoid Unexpected Exams"* (70 diapositivas abiertas en `https://rmi.tsu.ge/tolo5/Abstracts/Surprise.pdf`, enlazado desde `https://archive.illc.uva.nl/lgc/del/r17-philre.html`; fuente primaria `DIRECTA`):**
   - **Slide 47:** `surprise = ⋀_{1 ≤ i ≤ 5} (i ⇒ [!¬1] … [!¬(i - 1)] ¬Bi)` (*"the student will still not BELIEVE that the exam is tomorrow"*, con `B` maximal en plausibilidad, slides 10 y 27).
   - **Slide 48 (*`"surprise is a Moore sentence"`*):** `K(⋁_{1 ≤ i ≤ 5} i) ⇒ ¬Bsurprise`, por inducción hacia atrás desde el viernes.
   - **Slides 60–65 y 70:** la actualización radical iterada `⇑(surprise)` (o conservadora `↑(surprise)`) converge desde cualquier orden inicial de plausibilidad al **punto fijo negativo lineal único `1 ← 2 ← 3 ← 4 ← 5`**, donde vale `K¬surprise`; aun así, el anuncio altera las creencias (*"Even if known to be false, the announcement can still change one's beliefs"*, slide 70).

3. **Baltag & Smets (2025), *"How to Avoid Unexpected Exams"*, LORI 2025, LNCS 16010, pp. 34–50, DOI `10.1007/978-981-95-2481-5_3`:**
   - **No se encontró copia abierta y legal.** Verificado directamente en DBLP (`https://dblp.org/rec/conf/lori/BaltagS25.html`: entrada cerrada `[c39]`, sin enlace *unpaywalled*; la cadena `"unpaywalled version"` vista en resúmenes previos correspondía a plantilla genérica oculta de DBLP en registros cerrados) y en OpenAlex API (`https://api.openalex.org/works/doi:10.1007%2F978-981-95-2481-5_3`: `is_oa: false`, `oa_status: "closed"`, `oa_url: null`, `any_repository_has_fulltext: false`). Tanto Springer DOI como `pure.uva.nl` mostraron bloqueos anti-bot/CAPTCHA y **no se eludieron**. En consecuencia, LORI 2025 permanece `[INDIRECTA]`, mientras que Baltag (2009, 70 slides) y Marcoci (2010, cap. 3) quedan como fuentes abiertas **`DIRECTA`**.

4. **Kripke (2011), *"On Two Paradoxes of Knowledge"*, *Philosophical Troubles*, Vol. 1, pp. 27–40+ (PDF abierto leído directamente en `https://ugphilclub.wordpress.com/wp-content/uploads/2013/11/kripke-on-two-paradoxes-of-knowledge.pdf`; lectura `DIRECTA`):**
   - **Kripke NO propone la mezcla `K/B`.**
   - Formaliza todo el argumento con conocimiento factivo uniforme `K_i(p)` (`(1)–(8)`, `(1')–(3')`, pp. 30–33; nota 12, p. 40: el conocimiento implica verdad `T`, a diferencia de la creencia).
   - Defiende explícitamente el principio `KK` (premisa `(10)`, pp. 34–35: *"the fallacy does not lie here at all"*).
   - Diagnostica la **premisa `(9)` (`K_i(p) → K_j(p)` para `0 ≤ i ≤ j ≤ N`, retención del conocimiento entre días)** como **"the basic fallacy in the argument"** (pp. 35–38): el alumno puede saber el día 0 que habrá examen sorpresa y **perder ese conocimiento** la víspera del último día (o antes si operan reglas institucionales, explicando la acumulación tipo *"heap"*, pp. 37–38).
   - **Conclusión de atribución:** Kripke (2011) pertenece al mecanismo de **`F3-WS`** (Wright & Sudbury 1977: pérdida de conocimiento / rechazo de `Ret`), **no** a `F3-BS` ni a `F3-MIX`.

5. **Búsqueda de autores que defiendan `F3-MIX` (`B` para recibir el anuncio, `K` para la sorpresa):**
   - **Ningún autor encontrado.** Marcoci (2010, cap. 4, p. 51) rechaza explícitamente la sorpresa basada en `K` de `S5` (*"surprise cannot be a (S5) knowledge-based phenomenon, but it has to be a belief based one"*); Baltag (2009) usa `B` puro; Kripke (2011) usa `K` factivo puro perdiendo `Ret`; Wright & Sudbury (1977) usan `D^s_t` uniforme; Binkley (1968) usa `J_t` uniforme; Williams (2007) separa la paradoja de creencia justificada (§§III–VI) de la de conocimiento (§§VII–IX); Holliday y Olin tampoco defienden ese híbrido. Por tanto, **`F3-MIX` es estrictamente `reconstrucción propia` (sin autor publicado atribuido)**.

### 20.2 Paso 2 — Desviación fechada de atribución (`2026-12-22`, sin editar `textos/citas.md`)

- Respecto a `F1–F6` y `textos/citas.md` (que **permanece intacto** como registro histórico), se registra la siguiente corrección de atribución:
  1. **Kripke (2011)** pasa de `F3-KB` a **`F3-WS`** (mismo mecanismo: pérdida de conocimiento / rechazo de `Ret`; lectura `DIRECTA` registrada en este §20 sin editar `textos/citas.md`).
  2. La propuesta efectiva de **Baltag & Smets** (sorpresa medida con `B`) se crea como fila propia **`F3-BS`** (`DIRECTA` vía Baltag 2009 slides + Marcoci 2010 cap. 3 / `INDIRECTA` respecto a Baltag & Smets LORI 2025).
  3. La antigua fila **`F3-KB`** (`B` para recibir el anuncio, `K` para la sorpresa) pasa a llamarse **`F3-MIX`**, etiquetada exclusivamente como **`reconstrucción propia` (sin autor publicado)**, retirando toda atribución a Baltag–Smets o Kripke.

### 20.3 Resultados de Lean 4 (`FidelidadF6b.lean`, `168/168` teoremas, commit `1dce98fd`)

- **3 teoremas nuevos en `SurpriseExam.FidelidadF6b` (reutilizando `Familia3.F3KB_colapso_RM_doxastico` sin hipótesis `hD`):**
  1. `F3BS_punto_fijo_lineal` (`∀ N ≥ 1`, modelo canónico `m_BS_lineal N` con `rank w := w.val`, i.e., `0 ← 1 ← … ← N − 1`): prueba que `K` es `S5 + Obs + Ret`, que `B` es `KD45 + Obs` (con `¬T_B` y `¬Ret_B` si `N ≥ 2`), que **`∀ w, ¬S_B w`** (`K ¬S_B` en todo tiempo y mundo), que el orden lineal es **punto fijo de la actualización radical `upgradeRadicalBS` (`⇑(S_B)`)**, y que si `N ≥ 2`, `R_B 0` restringe estrictamente `R_K 0` (aprende `B_0 E_0 ∧ K ¬S_B`, contraparte exacta de Baltag 2009 slides 48, 60–65, 70 y Marcoci 2010 §3.3 p. 43).
  2. `F3BS_C8_colapso_doxastico` (**`0` axiomas `[]`**): en todo modelo `Modelo2A W` con serialidad `D_a` y transitividad `4_a` (sin `T` ni `D_b`), `Ba(‡_B) ∧ Ba(Bb(‡_B))` deriva `False` (`C8 = F!`).
  3. `F3BS_C9_condicional_colapso` (`∀ N ≥ 1`): en todo `ModeloPlaus W N` con a lo sumo un examen por mundo (`hAtMost`), creer el anuncio condicional `B_0(E → S_cond_B)` obliga a creer que no habrá examen (`∀ v, R_B 0 w0 v → ¬E_exacto v`) e impide `E_exacto w0 ∧ AnuncioCond_B w0` (`C9 = F!`).
- **Verificación `lake build SurpriseExam.FidelidadF6b SurpriseExam`:** `0` errores, `0` advertencias, `0` `sorry`, `0` `native_decide`, `168` teoremas únicos en `lean/teoremas.txt`.
- **Auditoría `#print axioms` (parser multilínea sobre `168/168` teoremas; solo axiomas estándar):**
  - Ninguno (`[]`): **`22`** (`+1`: `F3BS_C8_colapso_doxastico`).
  - Solo `[propext]`: **`13`**.
  - `[Quot.sound, propext]`: **`42`**.
  - `[Classical.choice, Quot.sound, propext]`: **`91`** (`+2`: `F3BS_punto_fijo_lineal`, `F3BS_C9_condicional_colapso`).
  - Los **`8` teoremas constructivos de `F7-RAM`** (`Familia7RAM.lean` 4, `Bateria.lean` 4) siguen estrictamente libres de `Classical.choice`.

### 20.4 Paso 3 — Análisis principal (`matriz_principal.{json,md}`) vs. sensibilidad (`v2`, `v3`) y lectura literal de `§11.5 (a)` (commit `12b4b0c0`)

- **Por qué `matriz_principal` es el análisis principal:** `resultados/traduccion_operativa.md` (congelada *antes* de los veredictos, línea 71) evalúa `C4` de `M1-Plaus` sobre `K` (`S5`). El cambio a `B` en `v2` se decidió *después* de ver `v1` y fue propuesto por Claude. Control del script `scripts/generar_matriz_principal.py`: **`0` diferencias** entre `matriz_v1.json` y `matriz_v2.json` en todas las filas compartidas fuera de `F3-KB`.
- **Matriz principal (`16 × 11 = 176` casillas, `0` `ARGUMENTO`, `168/168` teoremas):** **`88 P / 24 FD / 28 F! / 36 FA`** (`LEAN`: `116`, `LEAN+TEXTO`: `24`, `TEXTO`: `36`).
  - **`F3-BS`:** `2 P / 5 FD / 3 F! / 1 FA` (`C1, C2, C5, C6, C7 = FD`; `C3 = P`, `C4 = P` sobre `K`; `C8, C9, C10a = F!`; `C10b = FA`; inconsistente). *Sensibilidad interna de `F3-BS`:* con `C4` bajo vara `B` → `1/6/3/1`; además con `C3` exigiendo supervivencia del anuncio → `0/7/3/1`; sin efecto en pares (`34/7`) ni en `§11.5 (a)`.
  - **`F3-MIX`** *(ex `F3-KB`, `reconstrucción propia` sin autor publicado)*: `10 P / 0 FD / 0 F! / 1 FA` (consistente).
  - **`F3-WS`** *(Wright & Sudbury 1977 + Kripke 2011, `DIRECTA`)*: `7 P / 0 FD / 3 F! / 1 FA` (consistente).
- **Aplicación literal de `§11.5 (a)` (presentando ambos niveles y ambas agregaciones de familia, sin elegir la conveniente):**
  - **Nivel de variante:**
    - `16` filas (con `F3-MIX`): `11/11 = []` (artefacto estructural de `C10b`); `0 FD, 0 F! = ['F3-MIX']` *(cumple literalmente la cláusula `"(o sin ningún FALLO POR DISEÑO ni FALLO DESCUBIERTO)"`, pero es reconstrucción propia sin autor publicado)*.
    - `15` filas (**solo literatura publicada atribuida**, sin `F3-MIX`): `11/11 = []`; **`0 FD, 0 F! = []`**.
    - `14` filas (solo literatura atribuida directa, sin `F3-MIX` ni `F5-KK`): **`0 FD, 0 F! = []`**.
  - **Nivel de familia** (*el texto congelado dice literalmente `"una única familia consistente"` y no define cómo agregar variantes*):
    - **Agregación A — Existencial** (*alguna variante consistente con `0 FD, 0 F!`*): con `F3-MIX` → **`F3`** (única, solo gracias a `F3-MIX`); sin `F3-MIX` → **`ninguna`**; sin `F3-MIX` ni `F5-KK` → **`ninguna`**.
    - **Agregación B — Conjuntiva** (*todas las variantes consistentes —y todas las variantes— con `0 FD, 0 F!`*): **`ninguna / ninguna`** en los cuatro cortes *(incluso con `F3-MIX`, porque `F3-WS` es consistente con `3 F!` y `F3-BS` es inconsistente con `5 FD, 3 F!`)*.
  - **Segunda cláusula (*"todas las rivales resultan internamente inconsistentes"*):** **`False`** en todos los cortes (`10–12` consistentes en `6–7` familias).
- **Pares estrictos incomparables y comparación frente a sensibilidad secundaria (`v2`, `v3`):**
  - `matriz_principal` con `F3-MIX` (`16` filas): **`34` pares / `7` LOO** (`F2-Q` con `F2-B, F2-C, F3-WS, F4-TOP, F5-KK, F6-KR, F7-RAM`; `sin F2-Q` → `25` pares / `0` LOO; `sin C3` → `F3-MIX, F6-DZ`).
  - `matriz_principal` sin `F3-MIX` (`15` filas, solo literatura publicada): **`34` pares / `7` LOO** (`sin F2-Q` → `25` / `0` LOO; `sin C3` → `F6-DZ`). *(Nota: los `9` pares de diferencia frente a los `43` de `v2` provienen exclusivamente de que `F3-MIX` tiene `0 FD, 0 F!` con `C4` sobre `K`.)*
  - `matriz_v1` (histórica, `13 × 11`): `F3-KB` sin fallos; `26` pares / `6` LOO.
  - `matriz_v2` (sensibilidad secundaria, vara `B` post-hoc en `C4`, `15 × 11`): `0` sin fallos; `43` pares / `7` LOO.
  - `matriz_v3` (sensibilidad secundaria, abogado del diablo `+`, `22 × 11`): `F3-KB+` sin fallos; `92` pares / `13` LOO. En **`CARTERA SOLO '+'`**: `F3-KB+` sin fallos (`24` pares / `2` LOO); sin `INDIRECTA`: `0` sin fallos (`21` pares / `2` LOO; `sin F1-HM+ y sin C5` = `0` pares).

### 20.5 Paso 4 — Qué puede y qué no puede decir el paper (sin clasificación `(a)/(b)/(c)`)

1. **Afirmaciones PROBADAS por máquina (Lean 4 / Z3 / script; independientes de la vara de `C4`):**
   - El núcleo `H1a` (`∀ N ≥ 1`: 3 choques mínimos, `Obs` y `Ret` globales, `T`/`D`/`KK` locales en `w0, t = 0`; `N = 1` sin `Obs`, `Ret` ni `KK`) y `H1b` sintáctico mínimo (`R1` + lema diagonal para todo `N ≥ 1`, con contramodelos de minimalidad).
   - Imposibilidades verificadas por familia: **`F3-BS`** colapsa en `C1, C2, C5–C10a` (`F3KB_colapso_RM_doxastico`, `F3BS_punto_fijo_lineal`, `F3BS_C8_colapso_doxastico`, `F3BS_C9_condicional_colapso`); **intercambio estructural `C3 ↔ C6`** en tres formalismos (`F2-Q+`, `F6-DZ+`, `F1-HM+`); imposibilidad de anuncio persistente `PAL` en `N` días (`Abogado_F4PALplus_imposible_Ndias`); `F4-TOP` vacío en `N` días finitos y `T_0` frente a núcleo no vacío sin puntos aislados (`H4`); `F6-DZ` `◇σ` consistente pero sin reducción (`H5`); `F7-RAM` cumple `φ ∨ ¬φ` objeto en todo poset de Beth finito reflexivo y refuta `LEM` objeto solo en `M_inf`; `F6-KR` requiere hipótesis adicional explícita en nuestra formalización (`V_KR_gap`, pendiente de revisión humana).
   - **Coste central de `F3-MIX`:** `F3-MIX` (`B` para recibir el anuncio, `K` para la sorpresa) supera `10/10` pruebas expresables (`C1–C10a`, `0 FD, 0 F!`) cuando `C4` se evalúa sobre `K`, **pero** (i) la víspera del último día el alumno ya cree el examen (`B_{N−1} E_{N−1}`, `Abogado_F3KBplus_exploratorio_cree_ultimo`), y (ii) **si la sorpresa se mide con `B` en lugar de `K`, colapsa en todo `ModeloPlaus`** (`F3KB_colapso_RM_doxastico` + `F3BS_punto_fijo_lineal`), cayendo al perfil de `F3-BS` (`2 P / 5 FD / 3 F! / 1 FA`).
   - **Ausencia de ganador en la literatura publicada:** entre las **`15` variantes atribuidas a autores publicados** (`matriz_principal` sin `F3-MIX`, y también en `v2`), ninguna obtiene `0 FD, 0 F!` sobre las `11` pruebas completas.
   - **Pregunta filosófica central destilada por la formalización:** **¿"sorpresa" significa *no saber* (`¬K`) o *no creer* (`¬B`)?** Si significa `¬K` (con anuncio recibido por `B`), existe una construcción híbrida coherente (`F3-MIX`, sin autor publicado) que pasa `C1–C10a` pero deja al alumno creyendo el examen en la víspera; si significa `¬B` (como definen explícitamente Baltag & Smets y Marcoci), todo modelo de plausibilidad colapsa al punto fijo lineal donde el alumno sabe que el profesor mintió (`K ¬S_B`).

2. **Afirmaciones DEPENDIENTES de la vara o de la lectura (solo enunciables condicionadas):**
   - Si se cumple o no la cláusula `§11.5 (a)` (`0 FD, 0 F!`): depende simultáneamente de **(i) la vara de `C4`** (`K` congelada en `traduccion_operativa.md` l. 71 vs. `B` post-hoc en `v2`), **(ii) incluir o no `F3-MIX`** (`reconstrucción propia` sin autor publicado), y **(iii) la regla de agregación de familia** (existencial vs. conjuntiva).
   - El número de pares incomparables que sobreviven a todo *leave-one-criterion-out* (`7` en `matriz_principal`/`v2`, todos anclados en `F2-Q`, frente a `2` en `CARTERA SOLO '+'`, y `0` al quitar `F2-Q` en `principal`/`v2` o al quitar `F1-HM+` y `C5` en `CARTERA SOLO '+'`).
   - Si `C6` (`N = 1`, caso mooreano degenerado) es exigible al examen semanal: sin `C6` y sin `INDIRECTA` en `CARTERA SOLO '+'`, tanto `F6-DZ+` como `F6-KR+` quedan sin fallos.
   - Si `F4-TOP` se evalúa en espacios evidenciales generales (`7 P`) o restringida a la semana discreta de `N` días (`1 P`, inconsistente).
   - El alcance de `C3` en `F6-KR` (`PASA CONDICIONADO` a hipótesis adicional) y de `C4` en `F6-KR+` (cambio de vara a metateoría clásica).

3. **Afirmaciones RETIRADAS (no pueden figurar en el paper):**
   - *Retirada:* "Baltag & Smets (2010/2025) o Kripke (2011) proponen la mezcla `B` para el anuncio + `K` para la sorpresa (`F3-KB`)." **Corregido:** Baltag & Smets miden la sorpresa con `B` (`F3-BS`, insatisfacible); Kripke (2011) usa `K` factivo puro rechazando la retención `(9)` (`F3-WS`).
   - *Retirada:* "Kripke (2011) es únicamente fuente `INDIRECTA`." **Corregido:** leído directamente (`DIRECTA`) en §20.1; pertenece a `F3-WS`.
   - *Retirada:* "Existe copia abierta de Baltag & Smets (LORI 2025)." **Corregido:** acceso cerrado verificado en DBLP y OpenAlex; las fuentes abiertas `DIRECTA` son Baltag (2009, 70 slides) y Marcoci (2010, cap. 3).
   - *Retirada:* "En `M_SEP3` falla el tercero excluido objeto `p_3 ∨ ¬p_3`" (ya corregida en F5) y "en todo árbol de Beth finito falla `C4`" (refutada en F6 por `Abogado_F7RAMplus_C4_completa`).
   - *Retirada:* "Los `7` pares LOO de `v2` son incondicionalmente robustos frente al abogado del diablo" (refutada en F6: `CARTERA SOLO '+'` cae a `2` pares LOO y a `0` sin `F1-HM+` y `C5`).
   - *Retirada:* "`v2` es el análisis pre-registrado principal." **Corregido:** la regla congelada antes de veredictos (`traduccion_operativa.md` l. 71) produce `matriz_principal`; `v2` y `v3` son análisis de sensibilidad post-hoc.

### 20.6 Separación estricta (probado por máquina vs. interpretado) y parada obligatoria antes de F7

- **Probado por máquina (`[VERIFICADO: Lean 4 v4.33.1, 168/168 teoremas]` + `scripts/generar_matriz_principal.py`):** los `3` nuevos teoremas de `FidelidadF6b.lean`, el desglose exacto de axiomas (`22 / 13 / 42 / 91`), los `8` constructivos de `F7-RAM` sin `Classical.choice`, las `176` casillas de `matriz_principal` (`140` con respaldo Lean, `36` `FA`, `0` `ARGUMENTO`), la identidad de las filas compartidas `v1`/`v2` fuera de `F3-KB`, los conteos `§11.5 (a)` por variante y por familia (existencial y conjuntiva), y los cruces numéricos exactos con `v1`, `v2` y `v3`.
- **Interpretado (no decidido por máquina; sujeto a auditoría humana/externa y a F8):** la decisión sobre si "sorpresa" debe formalizarse como `¬K` o `¬B`, si debe admitirse `F3-MIX` (reconstrucción sin autor publicado) dentro de `F3`, qué regla de agregación de familia debe prevalecer en `§11.5 (a)`, la fidelidad filosófica de las reconstrucciones y cualquier clasificación global `(a)/(b)/(c)` (reservada exclusivamente para F8).
- **Nota de independencia:** los resultados de `F6b` (auditoría textual de Marcoci/Baltag/Kripke, `FidelidadF6b.lean` y `matriz_principal`) corrigen desviaciones previas, pero siguen vigentes las marcas previas de independencia para F4b (`m_semana`, eliminación de `hD`, conjetura `R1` de `H1b`, contramodelo `F6-KR`), F5b (`v2`) y F6 (`F3-KB+`, `F2-Q+`), todas a declarar en el paper.
- **Hora de cierre F6b (Ecuador, UTC−5):** `2026-12-22 09:22`.
- **Commits de F6b:** `7450006e` (Pasos 1–2 textuales en §20.1–20.2), `1dce98fd` (Paso 2: `FidelidadF6b.lean`, `168` teoremas), `12b4b0c0` (Paso 3: `generar_matriz_principal.py` y `matriz_principal.{json,md}`) y commit de cierre (Pasos 4, diario §20.3–20.6 y `TABLERO.md`).
- **Estado:** F6b completada; **detenido esperando aprobación de Luis** (no se inicia **F7**).

---

## 21. Sesión 14 — Integración de F7 (Isabelle/HOL) y Fase F8: Clasificación `(a)/(b)/(c)`

- **Fecha y hora de apertura (Ecuador, UTC−5):** `2026-12-22 14:49`.
- **Aprobación de F6b y cierre CI:** F6b aprobada por Luis; corrida de GitHub Actions **`#51081309479`** sobre `92566d96` (**`3/3` jobs en verde**: `verificar (lean)` `40 s`, `verificar (z3)` `31 s`, `verificar (isabelle)` `10 s`).
- **Rama y preservación:** `antigravity/examen-sorpresa` (sin `/swarm`, sin tocar `main`, `README.md`, otras carpetas, `§§1–20` ni `§11`, `textos/citas.md`, ni ninguna de las matrices `matriz_v1`, `matriz_v2`, `matriz`, `matriz_v3` y `matriz_principal`). **No se empieza el paper (F10).**

### 21.1 Paso 0 — Integración de F7 (`#51109207129`) y auditoría del aviso de `KK` y `T`

- **Integración limpia desde `origin/claude-code/examen-sorpresa-f7` (`d93cd39b`, sin conflictos):** `merge --no-ff` agregó **únicamente 11 archivos nuevos** bajo `problems/philosophy-surprise-exam/isabelle/` (`Nucleo.thy`, `Busqueda_Nitpick.thy`, `Semana.thy`, `Plausibilidad.thy`, `PAL.thy`, `Demostrabilidad.thy`, `Resumen.thy`, `ROOT`, `nitpick_salida.txt`, `resumen_salida.txt`) y `problems/philosophy-surprise-exam/review/f7_replica.md`.
- **Corrida CI de F7:** GitHub Actions **`#51109207129`** (commit `02161f12`, Isabelle2026, **`3/3` jobs en verde**: `verificar (isabelle)`, `verificar (lean)`, `verificar (z3)`).
- **Resultado replicado (`review/f7_replica.md`):** **`12/12` piezas coinciden con Lean 4** (`19` teoremas finales sin oráculos, `12` búsquedas Nitpick; sin `sorry` ni `axiomatization`). Alcances explícitos: en la pieza 9 (`F3-MIX`) se replicó el modelo y la creencia en la víspera, no las 10 pruebas `C1–C10a` una por una; en la pieza 10 (`F3-BS`) se replicó `F3KB_colapso_RM_doxastico`, no el punto fijo lineal ni `C8`/`C9` de `FidelidadF6b.lean`.
- **Nota de independencia de F7:** ejecutada por **Claude Code**, por lo que en las piezas `4, 6, 8, 9 y 11` propuestas por Claude comprueba la lógica en otro motor, pero **no** es auditoría independiente de la idea (sigue haciendo falta revisión humana, sobre todo en `F6-KR`, pieza 8).
- **Auditoría del aviso de F7 (`KK` en `choque_general_T` y `T` en `Abogado_intercambio_N1_KE_impide_S`):**
  1. **Pieza 1 (`Nucleo.choque_general_T`):** *"anuncio sabido + `T` + `Obs` + `Ret` es contradictorio"* requiere además **`KK` en `w0, t = 0`** (`C1_sin_KK_no_hay_choque` en Isabelle, `NP1` 3 mundos, y `cm_sin_KK` en Lean). **Revisión de nuestros textos:** los teoremas de Lean (`Nucleo.lean:167`, `Familia2.lean:153,210`, `Familia3.lean:126`, `Bateria.lean:853,1053,1963`), `§13.2` (l. 521–524), `matriz_v1/v2` y `traduccion_operativa.md` (l. 132, 146) **sí incluyen `KK`**. Ningún texto técnico principal omite `KK`.
  2. **Pieza 11 (`Abogado.Abogado_intercambio_N1_KE_impide_S`):** *"en `N = 1`, saber que habrá examen impide la sorpresa"* requiere además **factividad `T` en `w0, t = 0`** (`NP8`, 1 mundo, en Isabelle). **Revisión de nuestros textos:** el teorema de Lean (`Abogado.lean:136–139`), su docstring (`Abogado.lean:133–134`), la primera oración de `§19.3` (l. 1034) y la nota de `(F2-Q+, C6)` en `matriz_v3.json:2435` **sí incluyen `T`**. **Frases abreviadas detectadas donde `T` quedaba implícita (no se reescriben secciones congeladas `§§1–20`):**
     - `§19.3` l. 1034, segunda oración: *"Es lógicamente imposible tener contenido sobre `E` y sorpresa a la vez cuando solo hay un día."* (la primera oración ya decía `con factividad local T_w0_t0`, pero la frase resumida aislada la omite).
     - `§19.6` l. 1095 y `§20.5` l. 1195: al mencionar en una línea *"el intercambio estructural `C3 ↔ C6`"*, no repiten la condición `T_w0_t0`.
     - **Regla fijada para F8 (`textos/clasificacion.md`), F9 (`GUIA-AUDITORIA.md`), `§21–22` y el futuro paper F10:** enunciar **siempre** `KK` (en `w0, t = 0`) junto al choque general y factividad `T` (en `w0, t = 0`) junto al intercambio `N = 1`. *(También señalar que `F2Q_coste_KE_n1` en `Familia2.lean:194` recibe `hE : M.E_exacto w0` como hipótesis explícita, la cual se obtiene de `hKE` gracias a `T_w0_t0`.)*

### 21.2 Paso 1 (F8) — Clasificación `(a)/(b)/(c)` (**INTERPRETACIÓN**, ver `textos/clasificacion.md`)

- **Nivel 1 (núcleo `H1a`, `H1b`, `H2`) → `(a)` resuelto por máquina:** Lean 4 (`Nucleo.lean`, `Contramodelos.lean`, `Familia1.lean`), Z3 (`N = 1, 2, 3`) e Isabelle/HOL (`P1–P3`, `P6`, `C1_sin_KK_no_hay_choque`, `C6_H1b_no_trivial`, `NP1–NP5`, `NP7`) deciden el núcleo para todo `N ≥ 1`. El choque general exige `Obs` y `Ret` globales más `T` (o `D`) y **`KK` locales en `w0, t = 0`**; `H1b` solo exige clásica, diagonal y `R1` (sin `K_Pr`, `4_Pr` ni `K-Anuncio`).
- **Nivel 2 — Hallazgo metodológico: `§11.5 (a)` y `§11.5 (c)` se cumplen A LA VEZ (el criterio congelado no era excluyente):**
  - Con `F3-MIX` incluida en `F3` (`16` filas en `matriz_principal`, `C4` sobre `K`) y agregación **existencial** de familia, **`(a)` se cumple** (`F3`, vía `F3-MIX`: `10 P / 0 FD / 0 F! / 1 FA`) **y `(c)` se cumple simultáneamente**: `15/21` pares de familias consistentes distintas contienen pares de variantes estrictamente incomparables (`34` pares en total; `7` sobreviven a todo LOO, anclados en `F2-Q`); `3` pares (`F1 vs F6`, `F1 vs F7`, `F4 vs F6`) lo son en **todos** sus representantes consistentes; y `F1 vs F7` lo sigue siendo incluso bajo unión de `P` contra fallos unánimes.
  - **No se elige en silencio la lectura conveniente:** ambos cortes y ambas agregaciones se publican lado a lado.

### 21.3 Los dos cortes de `matriz_principal`

- **Corte 1 — Solo soluciones publicadas (`15` filas, sin `F3-MIX`):** `(a)` **no** se cumple en ninguna lectura (ni variante, ni familia existencial, ni conjuntiva, ni sin `F5-KK`); `(b)` es parcial (importan el futuro fijado `C7`, la retención `C10a` y la topología `C10b`, pero fijado el escenario subsisten elecciones conceptuales); **`(c)` sí se cumple** (`34` pares / `7` LOO; `15/21` pares de familias; `3` en todo representante; `1` bajo unión). Salvedad de F6 (`CARTERA SOLO '+'` sin `INDIRECTA`): LOO cae de `7` a `2` (`0` sin `F1-HM+` y `C5`) y quitar `C6` deja sin fallos a `F6-DZ+` y `F6-KR+`.
- **Corte 2 — Con `F3-MIX` incluida (`16` filas):** bajo agregación existencial hay **colisión literal `(a) + (c)`**; bajo agregación conjuntiva **`(a)` falla** (`F3-WS` `3 F!`, `F3-BS` `5 FD, 3 F!`) y queda solo **`(c)`**. En la sensibilidad `v2` (`C4` sobre `B`, post-hoc Claude), `(a)` también desaparece (`43` pares / `7` LOO). Costes probados de `F3-MIX`: en la víspera del último día ya cree `E_{N−1}` (`B_{N−1} E_{N−1}`, Isabelle `P9_F3MIX_vispera`), y si la sorpresa se mide con `B`, colapsa todo `ModeloPlaus` (`F3KB_colapso_RM_doxastico` / Isabelle `P10_F3BS_colapso`).
- **Resultados `(a)` negativos:** `F1-KM-D3`, `F1-KM-D5` (`D5 + T + R1 ⊢ ⊥`, Isabelle `P7_D5_T_R1`), `F1-FB` (`⊢ ¬S_auto`), `F3-BS` (`K ¬S_B` + `C8`/`C9`), `PAL` persistente en `N` días (Isabelle `P12_PAL_no_persistente`), `F4-TOP` en `N` días / `T_0` finito, y el intercambio en `N = 1` **con factividad `T` local (`T_w0_t0`)** (`Abogado_intercambio_N1_KE_impide_S`, Isabelle `P11_intercambio_n1`, `NP8`).

### 21.4 ¿"Sorpresa" es *no saber* (`¬K`) o *no creer* (`¬B`)?

- **Mejor caso de `¬K`:** literalidad (*"no podrán saber"*), distinción real entre apostar/creer y saber con certeza factiva mientras `wnone` sea posible, y coherencia de `F3-MIX` (`10/10` en `C1–C10a`).
- **Mejor caso de `¬B`:** intuición cotidiana (creer firmemente que el examen es mañana elimina la sorpresa), una sola vara (`B` para recibir y evaluar) y respaldo explícito en Baltag (2009, slide 47) y Marcoci (2010, p. 42 n. 5 y p. 51).
- **Tipo de pregunta:** **primariamente de significado (elección definicional/conceptual)** — no de matemática (ambas ramas ya están demostradas) ni puramente empírica.

### 21.5 Redacción sobre `F3-MIX` ("no encontramos") y conclusión en 5 líneas

- **Atribución exacta:** *"En la literatura que pudimos consultar, **no encontramos** ningún autor publicado que proponga `F3-MIX`."* En `textos/clasificacion.md` §4 figuran completas la **Lista A** (`17` fuentes abiertas leídas directamente) y la **Lista B** (`23` fuentes relevantes no leídas directamente tras muro de pago).
- **Conclusión en 5 líneas y punto más débil:** transcritas íntegramente en `textos/clasificacion.md` §5 (resumen: choque real bajo certeza + retención + **`KK` en `w0, t = 0`**; ninguna de las 15 publicadas pasa las 11; solo `F3-MIX` evita fallos pero ya cree el examen en la víspera y colapsa si "sorpresa" es `¬B`; por tanto **`(c)`** en soluciones publicadas y colisión `(a)+(c)` bajo existencial con `F3-MIX`; punto más débil: exclusión/coste de `F3-MIX`, exigibilidad de `C6` y `23` obras cerradas).

### 21.6 Separación estricta (probado vs. interpretado)

- **Probado por máquina:** los `168/168` teoremas de Lean 4, Z3 (`N = 1..3`), las `12/12` piezas replicadas en Isabelle2026 (`#51109207129`, `19` teoremas sin oráculos, `12` búsquedas Nitpick) y todos los conteos de `matriz_principal` (`15/21`, `3`, `1`, `34/7`).
- **Interpretado (en `textos/clasificacion.md`):** la asignación `(a)/(b)/(c)`, el juicio sobre `¬K` vs. `¬B`, si `F3-MIX` entra en `F3` y qué regla de agregación de familia debe prevalecer.

---

## 22. Sesión 14 — Fase F9: Revisión adversarial, reproducibilidad y guía de auditoría

- **Fecha y hora de cierre (Ecuador, UTC−5):** `2026-12-22 14:53`.
- **Rama y preservación:** `antigravity/examen-sorpresa` (sin `/swarm`, sin tocar `main`, `README.md`, `§§1–20` ni `§11`, `textos/citas.md` ni ninguna matriz). **No se empieza el paper (F10).**

### 22.1 Batería de `10` sabotajes deliberados (`S1–S10`, uno por vez, revertidos, ninguno subido)

| ID | Sabotaje | Detectado por |
|---|---|---|
| `S1` | Quitar `hKK` de `Nucleo.choque_general_T` | **Sí — Lean 4** (`rc = 1`, `Unknown identifier hKK`; además Isabelle `C1_sin_KK_no_hay_choque`/`NP1`) |
| `S2` | Quitar `hT` de `Abogado_intercambio_N1_KE_impide_S` | **Sí — Lean 4** (`rc = 1`, `Unknown identifier hT`; además Isabelle `NP8`) |
| `S3` | Introducir `sorry` en `F3BS_C8_colapso_doxastico` | **Sí — Warning Lean + `#print axioms` (`[sorryAx]`) + `grep -rnw sorry`** *(solo `lake build` da `rc = 0`)* |
| `S4` | Alterar `m_BS_lineal` (`rank _ := 0`) | **Sí — Lean 4** (`rc = 1`, `Type mismatch`) |
| `S5` | Citar teorema inexistente `F3BS_teorema_inventado` en `(F3-BS, C8)` | **Sí — `generar_matriz_principal.py`** (`rc = 1`, `AssertionError`) |
| `S6` | Borrar `cita_diseno` de `(F3-BS, C1)` (`FD`) | **Sí — `generar_matriz_principal.py`** (`rc = 1`, `AssertionError`) |
| `S7` | Comentar cláusula `Obs` en `z3/nucleo_mus.py` | **Sí — verificador Python puro de Z3** (`rc = 1`, `AssertionError: falla Obs(t=1, w=1, v=0)`) |
| `S8` | Cambiar `(F3-BS, C8)` de `F!` a `P` conservando `F3BS_C8_colapso_doxastico` | **NO detectado** (`rc = 0`; cambio silencioso `2/5/3/1 → 3/5/2/1`) |
| `S9` | Cita inventada con formato válido (`"Autor Inventado (1999), p. 42."`) en `FD` | **NO detectado** (`rc = 0`; regex solo revisa formato) |
| `S10` | Omitir mención de `KK` en prosa de Nivel 1 (`textos/clasificacion.md`) | **NO detectado** (`lake build` y script `rc = 0`; mismo punto ciego que el aviso F7) |

- **Estado tras los `10` sabotajes:** cada archivo fue restaurado con `git checkout --` inmediatamente después de observar el resultado; `git diff` quedó vacío antes de continuar.

### 22.2 `reproducir.sh` probado desde cero (una sola compilación completa)

- **Ejecución real (`./reproducir.sh`, `rc = 0`, ~`30 s` totales):**
  1. **Z3 (`13.332 s`):** `humo.py` OK + `nucleo_mus.py` OK (`14/14` cross-check, control Luis `N = 1`, artefacto `M = 3`); `nucleo_mus.json` **matemáticamente idéntico a `HEAD`** (solo varía `meta.tiempo_total_s`, restaurado luego para no dejar diff espurio).
  2. **Lean 4 (`lake clean && lake build`):** `Build completed successfully (18 jobs)`, `0` `sorry`, `0` `native_decide`, `0` `sorryAx`, **`168/168`** teoremas solo con axiomas estándar (`{propext, Classical.choice, Quot.sound}`), **`8` constructivos de `F7-RAM` sin `Classical.choice`**.
  3. **Matrices:** `generar_matriz_principal.py` regenera `matriz_principal.{json,md}` sin diferencias byte a byte frente a `HEAD`; `v1`, `v2`, `matriz`, `v3` y `principal` intactas y con `100 %` de teoremas existentes en `lean/teoremas.txt`.
  4. **Isabelle/HOL:** no instalado localmente (opcional); verificado en `.github/workflows/filosofia-examen-sorpresa.yml` (corrida **`#51109207129`**, `12/12` réplicas).

### 22.3 `GUIA-AUDITORIA.md`, piezas de Claude y fuentes no leídas directamente

- Creado [`problems/philosophy-surprise-exam/GUIA-AUDITORIA.md`](../problems/philosophy-surprise-exam/GUIA-AUDITORIA.md) para una sesión auditora de Claude que no participó: reproducción, orden en 6 pasos, tabla de las **10 afirmaciones más importantes** (con archivo, teorema Lean, réplica Isabelle F7 e independencia), lista completa de **piezas propuestas por Claude** no auditables como independientes por Claude (con prioridad #1 humana en **`F6-KR`**), resultados exactos de los `10` sabotajes (`S1–S10`, incluidos los `3` no detectados `S8–S10`), y tabla completa de las **`23` fuentes no leídas directamente (`INDIRECTA`)** indicando qué afirmación exacta depende de cada una.

### 22.4 Separación probado vs. interpretado y parada obligatoria antes de Auditoría / F10

- **Probado por máquina:** integración limpia de F7 (`11` archivos, `#51109207129`), resultados exactos `S1–S10`, ejecución desde cero de `./reproducir.sh` (`168/168` teoremas, Z3 idéntico, matrices intactas).
- **Interpretado / pendiente de revisión humana:** clasificación `(a)/(b)/(c)` de `textos/clasificacion.md`, fidelidad de las `23` fuentes `INDIRECTA`, auditoría semántica humana (`S8–S10`) y revisión humana externa de las piezas propuestas por Claude (especialmente `F6-KR`).
- **Commits de la Sesión 14:** merge F7 + `11e66a34` (Paso 0: tablero F6b/F7 y auditoría aviso `KK`/`T`), `fd8d0914` (Paso 1/F8: `textos/clasificacion.md` y `§21.2–21.6`), `3a7197a6` (Paso 2/F9: `reproducir.sh` y `GUIA-AUDITORIA.md`) y commit de cierre (`§22` y `TABLERO.md`).
- **Estado:** F8 y F9 completadas; **detenido esperando aprobación de Luis antes de la auditoría independiente y F10 (no se empieza el paper)**.

---

## 23. Sesión 15 — Fase F9b: Correcciones tras la auditoría independiente (`2026-12-22 15:37`, Ecuador, UTC−5)

- **Auditoría recibida:** Claude Opus 5.5 (`claude/correcciones-examen-sorpresa`, commit `3da2803a`, integrado en `395f6dae`). Veredicto: **`CORRECTO CON OBSERVACIONES`** (`review/claude_review.md` y `review/F9b-correcciones.md`, `7` archivos nuevos bajo `review/`).
- **Reglas respetadas:** `§§1–22` (incluido `§11`), `textos/citas.md`, `main`, `README.md`, carpetas de otros problemas y `resultados/matriz_{v1,v2,v3}.{json,md}` / `resultados/matriz.{json,md}` **no fueron modificados**. No se inició el paper (`F10`).

### 23.1 Commits realizados (uno por tarea, con *push* inmediato)

- **Merge inicial:** `395f6dae` (`3da2803a` → `antigravity/examen-sorpresa`).
- **Tarea A (`3fdd3083`) — Diagnóstico de sorpresa trivial (`H1`):** creado `lean/SurpriseExam/DiagnosticoF9b.lean` (`+8` teoremas: `DiagF9b_F3MIX_S_K_trivial`, `DiagF9b_F3MIX_anuncioK_es_E_exacto`, `DiagF9b_F2Q_S_trivial`, `DiagF9b_F2Q_mQ2_reduce`, `DiagF9b_m_semana_S_trivial`, `DiagF9b_m_chow_fuerte_S_trivial`, `DiagF9b_F5KK_m_margen_S_puede_fallar`, `DiagF9b_F6DZ_mS5R_S_trivial_en_dias`) y `resultados/diagnostico_sorpresa_trivial.md` (`16` variantes). Diagnóstico **posterior** (no es prueba `C` nueva). Hallazgo común: la accesibilidad persistente de un mundo sin examen (`wnone` / `none_run`) vuelve automáticamente verdadera la sorpresa epistémica en los testigos de `F3-MIX`, `F2-Q`, `F2-B`, `F3-WS` y `F6-DZ` (más `m_chow_fuerte` en `F2-C`).
- **Tarea B (`b78c1723`) — Requalificación de `F3-MIX` (`H1`):** en `textos/clasificacion.md` (`§2.1`, `§2.3`, `§3.1(3)`, `§5.3–5.4` y punto más débil) y `GUIA-AUDITORIA.md` (afirmación 8), se conserva la fila literal pero se declara que `F3-MIX` cumple solo la **letra** de `§11.5 (a)` y **no cuenta como solución sustantiva ni como `"(a)"` real**.
- **Tarea C (`eeaf901d`) — Alcance de `(F2-Q, C3)` (`H6`) y `mQ2_F9b`:** mantenido `F!` (regla congelada `traduccion_operativa.md`, l. 58, que nombra `m_F2Q N`). Junto a cada mención de los `7` (`5` interfam.) pares LOO se advierte que **bajan a `0`** si esa casilla pasa a `FA` o `PASA`. La conclusión `(c)` se apoya en los `29` pares entre familias distintas (`34` totales) y `15/21` familias, **no** en los `7` LOO. Documentado qué prueba `DiagF9b_F2Q_mQ2_reduce` (descarta el día `1` con `¬S 1` bajo `S5 + Obs + Ret` sin `K_0 Anuncio`) y qué **no** prueba (mantiene `R 0 0 2` y falla `K_0 E`).
- **Tarea D (`5c13a2ef`) — Desviación fechada en `matriz_principal` (`2026-12-22`, `H2–H6, H8`):**
  - **`H2` (`F3-WS / C10a`):** `F! → FD` (`LEAN+TEXTO`), con citas verificadas de Wright & Sudbury (1977, pp. 53, 56 sobre `d(iv)`) y Kripke (2011, pp. 35–38 sobre premisa `(9)`).
  - **`H3` (`F2-B / C10a`):** mantiene `F!`, sustituye la cita con `T` por `SurpriseExam.Nucleo.choque_general_D` (acorde con `KD4` de Binkley).
  - **`H4` (`F3-BS / C10a`):** `F! → FA` (`TEXTO`), misma regla de no duplicación que `F4-PAL / C10a` (`traduccion_operativa.md` l. 169: evita duplicar `C1 = FD`).
  - **`H5` (`F3-BS / C3`):** mantiene `P`, declara explícitamente que `F3-BS` es posterior al congelamiento de `traduccion_operativa.md` y añade sensibilidad `C3 = FD`.
  - **`H6` (`F2-Q / C3`):** mantiene `F!` acotado a `m_F2Q N` con `DiagF9b_F2Q_mQ2_reduce`.
  - **`H8`:** sin cambios de casillas; añadida `§7. Sensibilidad a hallazgos de auditoría (H2–H8)` en `scripts/generar_matriz_principal.py` → `resultados/matriz_principal.{json,md}`, idéntica a `review/claude_checks/sensibilidad_hallazgos.py` (`H5+H8` → `34/7/15`, `+ F6-KR/C4=FA` → `30/6/15`, `F2-Q/C3=FA` → `32/0/15`, `F2-Q/C3=PASA` → `33/0/15`).
  - Nuevos totales globales de `matriz_principal` (`16 × 11 = 176`): **`88 P / 25 FD / 26 F! / 37 FA`** (`LEAN`: `114`, `LEAN+TEXTO`: `25`, `TEXTO`: `37`, `ARGUMENTO`: `0`).
- **Tarea E (`02e8e05a`) — Modelos testigo (`H7`):** añadido `DiagnosticoF9b.DiagF9b_F3MIX_derrota_C1_a_C5` (`∀ N ≥ 2`, elevando `lean/teoremas.txt` de `176` a **`177`** teoremas; solo axiomas estándar `[propext, Classical.choice, Quot.sound]`), y creada la tabla `16 × 11` en `resultados/testigos_por_casilla.md`. Resultado: `m_F3KB_derrota N` **sí** pasa `C1–C5` y `C9` para todo `N ≥ 2` (sin `B_{N−1} E_{N−1}`), pero **falla `C6` (`N = 1`)**, **falla `Ret_B`** y mantiene `S_K` trivial.
- **Tarea F (`91426df7`) — Desglose de pares:** `scripts/generar_matriz_principal.py` y `textos/clasificacion.md §2.1–2.3` ahora reportan ambos conteos: `34` pares totales = **`29` entre familias distintas + `5` intra-familia** (`F2-Q vs F2-B`, `F2-Q vs F2-C`, `F2-B vs F2-C`, `F4-PAL vs F4-TOP`, `F6-KR vs F6-DZ`); `7` LOO totales = **`5` entre familias distintas + `2` intra-familia** (`F2-Q vs F2-B`, `F2-Q vs F2-C`). Contraste exacto con `review/claude_checks/recalculo_pares.py`. Corregidos además los conteos `F3-WS` (`1 FD, 2 F!`) y `F3-BS` (`5 FD, 2 F!`) en `§4` de `matriz_principal.md`.
- **Tarea G (`307ed5ca`) — Textos (`H9` y `F6-KR`):**
  - Suavizada la frase sobre Breitner (2016) en `clasificacion.md §1` y `GUIA-AUDITORIA.md` (afirmación 3): teoría `HF` de Paulson (`Gödel I`), no `HBL` abstracto, demostraciones ocultas (`hproof`) en `outline.pdf` (lemas 7–13 solo muestran `PfP` sobre teoremas).
  - **Re-verificada la nota 5 de Marcoci (2010), p. 42 impresa = p. 43 del PDF** vía Wayback Machine (`MoL-2010-18.text.pdf#page=43`, confirmada visualmente): *"Remark that here believe is not a regular Kripke modality, but a modality defined in terms of the maximal worlds in a plausibility ordering. Compare to Gerbrandy who takes 'surprise' to be a K45 (Kripke) modality."* Coincide literalmente con `§20.1` (y p. 51 = p. 52 del PDF fue verificada también por Opus 5.5).
  - Reformulada `F6-KR` en `clasificacion.md §2.4` y `GUIA-AUDITORIA.md` (afirmación 5, `§4(1)`) como **premisa implícita en Kritchman y Raz (2010, p. 7) hecha explícita en nuestra formalización GL**, nunca como error suyo.
- **Tarea H (`a24a336a`) — Huella `#check` cerrando el sabotaje `B`:** creado `scripts/generar_enunciados.py` (`--write`/`--check` vía `lake env lean --stdin`), generada `lean/enunciados.txt` (`177` líneas) e integrada en `reproducir.sh`. Repetido el sabotaje `B` localmente (sin subirlo): al añadir `(hFalso : False)` a `Bateria_F2Q_C3_mF2Q_no_reduce`, `generar_enunciados.py --check` falló con **`rc = 1`** y diff exacto (`False →`); tras revertir y recompilar, volvió a `OK: 177/177` (`rc = 0`).

### 23.2 Reproducción desde cero (`./reproducir.sh`) y cierre

- **Ejecución de `./reproducir.sh` desde cero (commit `a24a336a`, `rc = 0`, `30.591 s`):**
  - Z3: `14/14` cross-check OK, `nucleo_mus.json` matemáticamente idéntico a `HEAD` (`14.149 s`).
  - Lean 4: `lake clean && lake build` (`19 jobs`), **`177/177`** teoremas sin `sorry`/`native_decide`, solo axiomas estándar (`8` `F7-RAM` sin `Classical.choice`).
  - Huella `#check`: **`177/177`** enunciados coinciden exactamente con `lean/enunciados.txt`.
  - Matrices: `matriz_principal` (`88 P / 25 FD / 26 F! / 37 FA`) y `v1/v2/matriz/v3` intactas, `100 %` teoremas presentes en `teoremas.txt`.
  - Isabelle/HOL: omitido localmente (verificado en GitHub Actions CI).
- **Cierre:** creados `review/respuesta_auditoria.md` (una línea por `H1–H9`, más desglose `29/5` y sabotaje `B`), actualizados `GUIA-AUDITORIA.md`, `TABLERO.md` y este `§23`. Se hace *commit* y *push* para verificar la corrida CI en verde (`3/3` jobs). **Parada obligatoria antes de `F10` (no se inicia el paper).**

---

## 24. Sesión 16 — Fase F10: Paper ES/EN y verificación (`2026-12-22 16:26`, Ecuador, UTC−5)

- **Encargo integrado:** merge *fast-forward* de `claude/encargo-paper-examen` (commit `4e86c8c9`), incorporando `review/F10-paper.md` y `review/claude_checks/sensibilidad_trivialidad.py`.
- **Rol y límites:** Gemini (Google, en Antigravity, modo Orchestrator) coordinó, integró y ejecutó los *commits* con máximo 3 subagentes en paralelo (`A–C` en Ronda 1; `D–E` en Ronda 2; `F–G` en Ronda 3), sin `/swarm` y sin que dos subagentes editaran el mismo archivo simultáneamente. **No se publicó nada, no se reservó DOI (`DOI: pendiente` / `DOI: pending`) y no se tocó `main`, `README.md`, carpetas de otros problemas, `textos/citas.md`, `§§1–23` ni las matrices congeladas `resultados/matriz_{v1,v2,v3,principal}.{json,md}` / `matriz.{json,md}`.**
- **Entorno LaTeX:** TeX Live 2023 + `lmodern` + `texlive-lang-spanish` + `texlive-lang-english` + `texlive-fonts-recommended` + `texlive-latex-extra` + `poppler-utils`.

### 24.1 Ronda 1 — Insumos en paralelo (`139ed8ff`)

- **Subagente A (`textos/clasificacion.md`):** aplicó las 4 correcciones de equidad en la discusión de sorpresa trivial (misma regla para las 6 variantes `F3-MIX, F2-Q, F2-B, F2-C, F3-WS, F6-DZ`, tabla completa de `sensibilidad_trivialidad.py`: base `12/34/7/15`, sin 6 triviales `6/7/0/5`, también sin `F4-TOP` `5/4/0/4`, también sin `F6-KR` `4/2/0/2`, encuadre estructural + réplica pro-Quine, alcance acotado a los testigos `mQ2_F9b` y `m_chow_fuerte`).
- **Subagente B (`scripts/generar_tabla_latex.py`, `review/f10_insumos/tabla_matriz_{es,en}.tex`):** generó las tablas `16 × 11` desde `matriz_principal.json` (`88 P / 25 FD / 26 F! / 37 FA`; `P*` solo en `(F6-KR, C3)`). El coordinador detectó e hizo corregir antes del *commit* un intercambio `FD`/`F!` en el primer borrador.
- **Subagente C (`review/f10_insumos/referencias_{es,en}.tex`, `referencias_verificacion.md`):** `33` claves `\bibitem` idénticas ES/EN (`17` fuentes directas, `15` indirectas marcadas *"Citada por medio de ..."* / *"Cited via ..."*, `1` precedente `benzmuller2014`), `27` DOIs únicos verificados, `19` URLs activas verificadas y `4` URLs muertas o con bloqueo anti-bot excluidas.

### 24.2 Ronda 2 — Paper en español (`b1b028dd`)

- **Subagente D:** redactó en una sola voz `problems/philosophy-surprise-exam/paper/main_es.tex` y compiló `main_es.pdf` (A4, `lmodern`, único autor: Ing. Luis Campozano, MBA, ORCID `0009-0008-4424-9090`).
- **Subagente E:** creó el verificador reutilizable `scripts/verificar_paper.py` (`--lang es|en`, `--parity`), revisó las `10` páginas renderizadas en PNG (fuera del repo) y emitió `review/f10_revision_es.md` (*aprobado con correcciones*: `2` hallazgos `MEDIA` — cita de analogía de planta de `15` palabras y cuenta `8 → 9` obras de la Lista B omitidas en bibliografía — y `8` `BAJA`).
- **Cierre ES (coordinador):** aplicadas todas las correcciones en `main_es.tex` (y `8 → 9` en `referencias_verificacion.md` l. 73), recompilado `main_es.pdf` (2 pasadas), copiado byte a byte a `Campozano_2026_Examen_Sorpresa_formalizado_ES.pdf` (**`10` pp. A4**, `0` errores/advertencias/Overfull/Underfull, `35` fuentes, `0` Type 3). `verificar_paper.py --lang es`: **`8/8 PASS`** (`66` teoremas Lean únicos válidos, `176/176` casillas `88/25/26/37`, `33` `\bibitem` `0` indefinidas/`0` sin citar, `13` citas `< 15` palabras). Páginas modificadas (`1, 4, 6, 8`) inspeccionadas visualmente.

### 24.3 Ronda 3 — Paper en inglés y paridad ES↔EN

- **Subagente F:** redactó `problems/philosophy-surprise-exam/paper/main.tex` y compiló `main.pdf`.
- **Subagente G:** revisó las páginas PNG renderizadas y la paridad semántica/numérica ES↔EN, emitiendo `review/f10_revision_en.md` (*approved with minor observations*: `0` errores bloqueantes, factuales o de paridad; `4` ajustes menores y pulidos de prosa/espaciado).
- **Cierre EN (coordinador):** aplicados los ajustes de `main.tex` (resumen, notas de tabla, `\pagebreak` para mantener `F1–F7` juntas, alineación `L{7.3cm}...L{1.7cm}` en Tabla 3, redacción en §§7–10 y espaciado bibliográfico `\itemsep 1.5pt` / `\baselineskip 10.8pt`), recompilado `main.pdf` (2 pasadas), copiado byte a byte a `Campozano_2026_Surprise_Exam_formalized_EN.pdf` (**`11` pp. A4**, `596827` bytes, `0` errores/advertencias/Overfull/Underfull, `35` fuentes, `0` Type 3).
- **Verificación automática:** `verificar_paper.py --lang es` (`8/8 PASS`) y `verificar_paper.py --lang en --parity` (`8/8 PASS`, `11` citas `< 15` palabras) + **paridad exacta ES↔EN** (`66` teoremas Lean, `33` `\bibitem`, matriz `16 × 11` y `14` marcadores numéricos clave).
- **Revisión visual:** inspeccionadas las **`11` páginas** renderizadas de `main.pdf` en PNG (fuera del repo, en `scratch/pdf_en/`): páginas equilibradas (`F1–F7` juntas en p. 6; Tabla 2 en p. 5; Tabla 3 en p. 7; Tabla 4 en p. 8; bibliografía en pp. 9–11 con p. 11 ~55 % llena, sin líneas huérfanas).
- **Nota sobre etiqueta de modelo en §9:** el texto indica `Gemini (Google, en Antigravity, modo Orchestrator)` / `Gemini (Google, in Antigravity, Orchestrator mode)` por si Luis desea precisar una versión comercial de la interfaz antes de publicar.
- **Estado:** F10 completada; **detenido esperando revisión y aprobación de Luis** (no se publica, no se reserva DOI y no se toca `main`).

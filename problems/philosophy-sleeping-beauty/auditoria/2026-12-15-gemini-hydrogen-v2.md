# Auditoría independiente — Versión 2 ("Segunda ronda") de *La Bella Durmiente, formalizada*

- **Fecha de auditoría:** 15 de diciembre de 2026
- **Auditor:** Gemini Hydrogen (Google)
- **Objeto auditado:** Únicamente lo nuevo de la versión 2 (segunda ronda) en `problems/philosophy-sleeping-beauty/` del repositorio `luiscampozano/unsolved-problems` (estado al 15-dic-2026, incluyendo resultados de Familia A y Familia B).
- **Autor del trabajo:** Ing. Luis Campozano, MBA (código, formalización y borrador asistidos por Claude Opus 5.5, Anthropic).

---

## 1. Resumen ejecutivo

La segunda ronda de *La Bella Durmiente, formalizada* es **sólida en su núcleo matemático y computacional**. Las reproducciones de los scripts de Python/Z3 coinciden bit a bit con los resultados publicados en el repositorio, las demostraciones en Lean (`Ronda2.lean`, `Unicidad.lean`, `Libros.lean`) carecen de `sorry` y son matemáticamente válidas tras revisión línea por línea, y los 5 DOIs nuevos incluidos en la bibliografía resuelven correctamente en Crossref.

No obstante, la auditoría detectó **1 afirmación/estado incorrecto (desactualización documental)** y **6 puntos dudosos o matizables** que conviene corregir antes de publicar la versión 2 en Zenodo:

1. **Error documental en código y diario temprano:** Tanto `Ronda2.lean` (líneas 132–133) como `variantes/unicidad.py` (líneas 6–7) siguen afirmando que el caso general de unicidad *"no se formalizó"* y requeriría el lema de Farkas, cuando de hecho **ya fue formalizado** en `Unicidad.lean` (§11.6 del diario) mediante álgebra lineal elemental.
2. **Transparencia de pre-registro en el paper:** El diario (§11.6) declara honestamente que `Unicidad.lean`, `prediccion.py`, la distinguibilidad y `invariancia.py` fueron análisis **exploratorios** realizados *después* de ver los resultados de la familia A. Sin embargo, el paper (`main_es.tex` §5 y `main.tex` §5) presenta todo bajo el encabezado del pre-registro (§11.2–11.3) sin distinguir qué resultados fueron exploratorios.
3. **Sabotaje revelador en `EDT-sim`:** Al eliminar la restricción explícita de equivarianza (`x[cs][sigma[w]] == x[c][w]`) en `motor.py`, **ningún resultado cambia** ni en `prueba_rapida.py` ni en el fragmento 0 de la familia A. Se demuestra por qué: el conjunto de Dutch books es un cono convexo invariante bajo la simetría $\sigma$, por lo que si existe un libro no equivariante, su promedio simétrico es equivariante. La restricción de equivarianza es, por tanto, redundante en la formulación actual del LP (aunque útil para que el modelo devuelto por Z3 sea explícitamente equivariante).
4. **Matiz en la "salida (a) condicional sin Conitzer" (invariancia):** Concluir una salida (a) condicional contra el doble mitadismo por violar invariancia ante detalles irrelevantes (Technicolor) es algo optimista sin aclarar que la *Halfer Rule* viola la condicionalización por definición cuando se refina la partición de experiencias.
5. **Explicación escueta sobre Kim (2022):** El paper menciona que Kim usa "un axioma más fuerte que no formalizamos", sin explicar brevemente al lector en qué difiere ese axioma (*current chance evidential immodest dominance*) de la dominancia pura mundo por mundo evaluada en `exactitud/dominancia.py`.

---

## 2. Reproducción computacional y verificación formal

Se clonó el repositorio en un entorno limpio y se ejecutaron los módulos de la segunda ronda con `z3-solver` (v5.5.0.0) y Python 3.

| Prueba / Script | Resultado obtenido | Comparación con el repo | Estado |
|---|---|---|---|
| `variantes/prueba_rapida.py` | Reproduce `original` (0.013 s), `original+lunes` (0.009 s) y `Conitzer` (0.014 s); todos los `verificar_libro` pasan | Coincide 100 % con §11.3 del diario | **Reproducido** |
| `variantes/generar.py 0 8 A` | 2 627 variantes en 26 s. Caídas: `tercio+CDT`: 0, `tercio+EDT-celda`: 1 556, `tercio+EDT-sim`: 1 555, `lewis+CDT`: 1 508, `lewis+EDT-celda`: 2 160, `lewis+EDT-sim`: 2 157, `mitad+CDT`: 1 556, `mitad+EDT-celda`: 0, `mitad+EDT-sim`: 1 | Comparación JSON exacta contra `resultados/variantes/A_frag_0.json` (excluyendo campo `segundos`): `True` (0 diferencias) | **Reproducido** |
| `variantes/resumir.py` | Genera `resultados/r1_resumen.md` (Familia A: 21 146 variantes, 328 simétricas; Familia B: 1 943 956 variantes, 2 372 simétricas) y `Libros.lean` | `diff -u` contra `r1_resumen.md` y `git diff` contra `Libros.lean`: **0 líneas de diferencia** | **Reproducido** |
| `exactitud/dominancia.py` | `(1/2, 1/4, 1/4)` y `(1/3, 1/3, 1/3)` no dominadas (ni en promedio ni en total); `(1/2, 1/2, 0)` dominada por `(1/2, 1/4, 1/4)`; solo cara `x=1/2` y `x=1/3` no dominadas | Coincide exactamente con `resultados/r3_dominancia.json` y §11.4 | **Reproducido** |
| `hermanos/hermanos.py` | Filósofo Presuntuoso (`tercio`: $10^{12}/(10^{12}+1)$), Juicio Final (`lewis`: $1000/1001$), Dos monedas (`mitad`: $1/3$), Technicolor (`mitad`: $1/3$) | Coincide exactamente con `resultados/r2_hermanos.json` y §11.4 | **Reproducido** |
| Compilación Lean 4 (`lake build`) | **No ejecutada** en el sandbox (espacio libre insuficiente en `/working_dir` para descargar/compilar Mathlib, además de toolchain local `v4.36.0` frente a `v4.33.1` en `lean-toolchain`) | `grep -rn "sorry" lean/SleepingBeauty/` devuelve **0 coincidencias**. Auditoría manual completa de `Ronda2.lean`, `Unicidad.lean` y `Libros.lean`: pruebas válidas | **Verificado por lectura (no compilado)** |

---

## 3. Revisión técnica detallada

### 3.1 Reglas de credibilidad y teorías de la decisión (`variantes/motor.py`)

- **Reglas de credibilidad:**
  - `tercio`: $\propto \text{chance}(w) \cdot n(w, c)$. Corresponde fielmente al tercerismo / SIA (Elga 2000; Briggs 2010).
  - `lewis`: $\propto \text{chance}(w) \cdot n(w, c) / N(w)$. Corresponde a la generalización SSA (clase de referencia = despertares del mundo $w$) descrita en §11.2 del diario. Conviene notar explícitamente en el paper que Lewis (2001) solo formuló el caso estándar donde $n/N = 1/1$ (cara) o $2/2$ (sello), y que extenderlo a experiencias heterogéneas mediante $n(w,c)/N(w)$ es adoptar esa clase de referencia SSA.
  - `mitad` (Regla Mitadista / *Halfer Rule*): $\propto \text{chance}(w)$ si $n(w,c) \ge 1$, y $0$ si $n(w,c) = 0$. Coincide exactamente con Meacham (2008), Halpern (2006) y Conitzer (2015, *Phil. Stud.*).
- **Teorías de la decisión:**
  - `CDT`: $\sum_w \text{cred}_c(w) \cdot x_c(w)$. Fiel a Briggs (2010).
  - `EDT-celda`: $\sum_w \text{cred}_c(w) \cdot n(w,c) \cdot x_c(w)$. Fiel a Briggs (2010): la agente trata su aceptación en la celda $c$ como evidencia de que acepta en todas las $n(w,c)$ ocurrencias de $c$ en el mundo $w$.
  - `EDT-sim` (**Conitzer 2015, *Synthese***):
    - En `motor.py` (líneas 55–64 y 75–90), cuando existe una permutación $\sigma$ de mundos inducida por el intercambio $a \leftrightarrow b$, la valoración en $c$ suma $\sum_{w} \sum_{cc \in \text{orb}(c)} \text{cred}_c(w) \cdot n(w, cc) \cdot x_{cc}(w)$, manteniendo la credibilidad $\text{cred}_c(w)$ de la celda actual $c$ y acumulando los pagos en $c$ y en su celda simétrica $\bar{c}$ en aquellos mundos compatibles con $c$ donde $\bar{c}$ también ocurre.
    - Comprobado sobre `M.CONITZER`: en el cuarto blanco `('a',)`, $\text{cred}$ solo da peso a los mundos $(a,g)$ y $(a,b)$; en $(a,b)$ ocurre también `('b',)`, por lo que la agente incluye el pago de la apuesta en `('b',)` en ese mundo. Esto reproduce **fielmente** el argumento de Conitzer (2015, *Synthese*).
    - **Limitación menor del motor:** `simetria(variante)` solo detecta la simetría fija $a \leftrightarrow b$, no simetrías generales entre etiquetas (p. ej. $a \leftrightarrow g$ o permutaciones de $\{a,b,g\}$). Para las familias A y B (diseñadas con $a \leftrightarrow b$ y $g$ como neutro, análogo al cuarto gris de Conitzer) es adecuado, pero conviene indicarlo como alcance de la implementación.

### 3.2 Definición de Dutch book (`motor.py`)

- **Definición implementada:** Apuestas no centradas $x_c(w)$ sobre mundos, una por celda $c$ (pagada $n(w,c)$ veces en el mundo $w$), incluyendo el domingo `'S'` con $n(w,\text{'S'}) = 1$. Aceptación débil ($\text{valor} \ge 0$ en cada celda) y pérdida garantizada ($\sum_c n(w,c) x_c(w) \le -1$ en todo $w$).
- **¿Hay Dutch books "falsos"?** No. Todo libro mínimo hallado por Z3 pasa `verificar_libro` en aritmética exacta (`fractions.Fraction`) y está certificado en `Libros.lean` con `norm_num`. (En `libro_lewis_EDT_celda` aparece una apuesta nula $(0,0)$ en la celda `b`, lo cual es válido bajo aceptación débil $\ge 0$ y no altera la pérdida en los mundos).
- **¿Hay Dutch books que el motor no pueda encontrar?**
  1. Apuestas sobre **proposiciones centradas** (excluidas intencionalmente, conforme a Hitchcock 2004, Briggs 2010 y Conitzer 2015).
  2. Libros para `EDT-sim` basados en **simetrías distintas de $a \leftrightarrow b$**.
  3. Estrategias donde las apuestas no sean independientes por celda o donde el agente valore de forma **no lineal** (p. ej., aversión al riesgo o credibilidades imprecisas).

### 3.3 Teoremas `sin_dutch_book` y `unicidad_dos_mundos` (`Ronda2.lean` y `Unicidad.lean`)

- **`sin_dutch_book` y `sin_dutch_book_normalizado`:**
  - Prueba impecable por intercambio de sumas finitas: $0 \le \sum_c \sum_w \mu(w) n(c,w) x(c,w) = \sum_w \mu(w) \sum_c n(c,w) x(c,w) \le -\sum_w \mu(w) < 0$ (usando `[Nonempty W]` y $\mu(w) > 0$).
  - La aplicación a `tercio+CDT` y `mitad+EDT-celda` es algebraicamente exacta mediante `mitad_edt_igual_tercio_cdt`: $([1 \le n] \cdot \mu) \cdot n = \mu \cdot n$ para $n \in \mathbb{N}$.
- **`unicidad_dos_mundos` y el caso general:**
  - `unicidad_dos_mundos` (`Ronda2.lean`, líneas 134–150) prueba correctamente el caso de 2 mundos usando una apuesta en la celda $c$ y una compensación el domingo.
  - **Inconsistencia documental detectada:** Tanto en `Ronda2.lean` (líneas 132–133) como en `variantes/unicidad.py` (líneas 6–7) y en el diario §11.4, se afirma que *"el caso general sale por dualidad lineal (Farkas); no se formalizó"*. Sin embargo, en §11.6 del diario se añadió **`lean/SleepingBeauty/Unicidad.lean`**, que **sí formaliza y demuestra el caso general** (`proporcional`, `caracterizacion`, `factor_constante`) para cualquier número finito de mundos y experiencias usando álgebra lineal elemental (contención de hiperplanos), sin necesitar el lema de Farkas. Revisada línea por línea, la prueba en `Unicidad.lean` es correcta. Deben actualizarse los comentarios obsoletos en `Ronda2.lean` y `variantes/unicidad.py`.

### 3.4 Exactitud y problemas hermanos (`exactitud/dominancia.py`, `hermanos/hermanos.py`, `Ronda2.lean`)

- **Atribución a Kierland y Monton (2005):** Correcta. Kierland y Monton (2005, *PPR* 70(2):384–395) demostraron con la puntuación de Brier que minimizar la inexactitud esperada *total* produce $1/3$ y minimizar la *promedio* produce $1/2$. `Ronda2.lean` (`total_minimo_tercerista`, `promedio_minimo_mitad`) lo generaliza limpiamente a cualquier regla `EstrictamentePropia`, asumiendo (como Kierland y Monton) que la Bella asigna una única credibilidad $x$ a "cara" en todos sus despertares.
- **Diferencia con Kim (2022):** El diario (§11.1, §11.2 R3-b, §11.4) es muy honesto al declarar que solo se leyó el resumen de Kim (2022, *Synthese* 200:458) y que `dominancia.py` prueba **nuestra definición explícita** (dominancia mundo por mundo con Brier), no el axioma de Kim (*current chance evidential immodest dominance*). Sin embargo, en el paper (`main_es.tex` línea 181, `main.tex` línea 178) la frase *"usa un axioma más fuerte que no formalizamos"* es demasiado escueta: conviene explicar en una oración que la dominancia evaluada en este trabajo es puramente mundo por mundo (sin exigir inmodestia evidencial respecto al azar actual), para que el lector entienda por qué no hay contradicción con Kim (2022).
- **Problemas hermanos (`hermanos.py`):** Los cálculos de credibilidad para el Filósofo Presuntuoso, Juicio Final, las dos monedas de Conitzer (2015, *Phil. Stud.*) y Technicolor (Titelbaum 2008) son exactos.

### 3.5 Clasificación, salidas del mitadista y pre-registro

- **¿Exagera la clasificación `"(a) para la conducta y contra Lewis; reducción a la teoría de la decisión para tercio contra doble mitad"`?**
  - Para la **conducta** y contra **Lewis**, bajo las premisas explícitas del marco (inmunidad a Dutch books diacrónicos sobre apuestas de mundo con valoración lineal), **no exagera**: `sin_dutch_book` + `caracterizacion` cierran el teorema en ambas direcciones.
  - En cambio, la afirmación adicional de una **"(a) condicional sin Conitzer"** basada en invariancia ante detalles irrelevantes (`ronda2_abogado_y_clasificacion.md` §3 y `main_es.tex` §7) es **ligeramente optimista**: aunque es cierto que `invariancia.py` muestra 14 264 cambios de credibilidad para la Regla Mitadista frente a 0 para tercio y Lewis, un doble mitadista puede objetar que su regla es por construcción sensible a la individuación de experiencias (como señala la literatura sobre la *Halfer Rule*), de modo que la exigencia de invariancia bajo refinamientos arbitrarios de celdas es una premisa adicional fuerte, no algo que el doble mitadista acepte sin más.
- **¿Falta alguna salida para el mitadista?**
  - Las principales salidas están cubiertas en el Abogado del Diablo y Limitaciones (rechazar Dutch books diacrónicos, negar que credibilidad = disposición a apostar, usar EDT-celda, o planificar desde el domingo). Sin embargo, conviene destacar mejor dos salidas adicionales:
    1. **Planificación desde el domingo (*resolute choice*):** aparece solo en una línea de *Limitaciones*, pero merece figurar junto a las salidas del mitadista porque permite a un lewisiano o doble mitadista **no perder dinero nunca** manteniendo su credibilidad al despertar (a costa de disociar creencia al despertar y acción).
    2. **Valoración no lineal o credibilidades imprecisas:** el teorema `Unicidad.caracterizacion` presupone que en cada celda la agente acepta apuestas según un funcional lineal $\sum_w a(c,w) x(w) \ge 0$. Reglas de decisión no lineales (como maximin o aversión al riesgo) quedan fuera del teorema.
- **Pre-registro frente a análisis exploratorios:**
  - En el diario (§11.2, §11.3, §11.6) la separación cronológica es ejemplar: §11.6 declara explícitamente qué análisis se hicieron después de ver los resultados de la familia A (`Unicidad.lean`, `prediccion.py`, distinguibilidad e `invariancia.py`).
  - **Falta en el paper:** En `main_es.tex` (§5, línea 129) y `main.tex` (§5, línea 126) se afirma *"Todo se pre-registró antes de escribir código (diario, §11.2--11.3)"* y luego se reportan los resultados exploratorios de §11.6 (unicidad general, 126 876 comparaciones de `prediccion.py` y 82 665 de `invariancia.py`) sin indicar al lector cuáles fueron pre-registrados y cuáles exploratorios post-hoc.

### 3.6 Verificación de los DOIs nuevos (Crossref API)

Todos los DOIs nuevos añadidos en la versión 2 se consultaron directamente en `api.crossref.org` y resuelven al artículo exacto citado:

| Clave BibTeX | DOI | Resultado Crossref | Estado |
|---|---|---|---|
| `kierland2005` | `10.1111/j.1933-1592.2005.tb00533.x` | Kierland & Monton, *Minimizing Inaccuracy for Self-Locating Beliefs*, *PPR* 70(2):384–395 | **Correcto** |
| `hitchcock2004` | `10.1023/b:synt.0000024889.29125.c0` | Hitchcock, *Beauty and the Bets*, *Synthese* 139(3):405–420 | **Correcto** |
| `conitzer2015` | `10.1007/s11229-015-0691-7` | Conitzer, *A Dutch book against sleeping beauties who are evidential decision theorists*, *Synthese* 192(9):2887–2899 | **Correcto** |
| `conitzer2015b` | `10.1007/s11098-014-0384-y` | Conitzer, *A devastating example for the Halfer Rule*, *Philos. Stud.* 172(8):1985–1992 | **Correcto** |
| `kim2022` | `10.1007/s11229-022-03926-1` | Kim, *Sleeping beauty and the current chance evidential immodest dominance axiom*, *Synthese* 200(6):458 | **Correcto** |
| `briggs2010` | *(sin DOI en el paper)* | *Oxford Studies in Epistemology*, 3, 3–34 | **Sin DOI (normal para capítulo)** |
| `conitzer2017` | `arXiv:1705.06332` | *Can rational choice guide us to correct de se beliefs?* | **Correcto (arXiv)** |

---

## 4. Pruebas de sabotaje sobre `variantes/motor.py`

Se ejecutaron ambos sabotajes propuestos sobre `variantes/motor.py` (restaurando el archivo original inmediatamente después), evaluando tanto `prueba_rapida.py` como el fragmento 0 de la familia A (`generar.py 0 8 A`, 2 627 variantes):

### Sabotaje 1: cambiar `lewis` para que use `n` en vez de `F(n, N)`

- **`prueba_rapida.py`:**
  - `original`: `lewis+CDT` pasa de `CAE` a `resiste`; `lewis+EDT-celda` y `lewis+EDT-sim` pasan de `resiste` a `CAE`.
  - `original+lunes`: `lewis+CDT` pasa de `CAE` a `resiste`.
  - `Conitzer`: sin cambios (`lewis+EDT-sim` sigue en `CAE`).
- **Fragmento 0 de Familia A (2 627 variantes):**
  - `lewis+CDT`: pasa de **1 508** caídas a **0** (idéntico a `tercio+CDT`).
  - `lewis+EDT-celda`: pasa de **2 160** caídas a **1 556** (idéntico a `tercio+EDT-celda`).
  - `lewis+EDT-sim`: pasa de **2 157** caídas a **1 555** (idéntico a `tercio+EDT-sim`).
- **Diagnóstico:** El sabotaje es detectado de inmediato porque colapsa la regla de Lewis en la regla tercerista.

### Sabotaje 2: borrar la restricción de equivarianza (`x[cs][sigma[w]] == x[c][w]`) en `EDT-sim`

- **`prueba_rapida.py`:** **0 cambios** en todas las variantes (`original`, `original+lunes`, `Conitzer`).
- **Fragmento 0 de Familia A (2 627 variantes):** **0 cambios** (`tercio+EDT-sim`: 1 555, `lewis+EDT-sim`: 2 157, `mitad+EDT-sim`: 1 — exactamente igual que sin sabotaje).
- **Explicación matemática del fenómeno:**
  En `motor.py` (línea 89), la valoración de la celda $c$ bajo `EDT-sim` ya suma sobre toda la órbita $\text{orb}(c) = \{c, \bar{c}\}$. Por simetría de la variante, si $x$ es un Dutch book cualquiera (no necesariamente equivariante), su promedio simétrico $\tilde{x}_c(w) = \frac{1}{2}\bigl(x_c(w) + x_{\bar{c}}(\sigma(w))\bigr)$ cumple:
  1. $\text{pérdida}_w(\tilde{x}) = \frac{1}{2}(\text{pérdida}_w(x) + \text{pérdida}_{\sigma(w)}(x)) \le -1$ en todo mundo $w$;
  2. $\text{val}_c(\tilde{x}) = \frac{1}{2}(\text{val}_c(x) + \text{val}_{\bar{c}}(x)) \ge 0$ en toda celda $c$ (usando $\text{cred}_{\bar{c}}(\sigma(w)) = \text{cred}_c(w)$ y $n(\sigma(w), \bar{c}) = n(w, c)$).
  Por lo tanto, el conjunto de Dutch books es un cono convexo $\sigma$-invariante: existe un libro general **si y solo si** existe un libro equivariante. La restricción `x[cs][sigma[w]] == x[c][w]` no altera la factibilidad (`sat`/`unsat`), aunque sigue siendo útil para garantizar que el testigo devuelto por Z3 sea explícitamente equivariante (como en `libro_mitad_EDT_sim`).

---

## 5. Tabla resumen de afirmaciones auditadas y correcciones recomendadas

Se evaluaron **22 afirmaciones clave** de la versión 2 (código, Lean, diario §11 y secciones nuevas de `main_es.tex`/`main.tex`):

| # | Afirmación auditada (v2) | Calificación | Observación |
|---|---|---|---|
| 1 | `tercio+CDT` y `mitad+EDT-celda` nunca caen en ningún Dutch book en ninguna variante finita (`sin_dutch_book`) | **Correcta** | Teorema probado en `Ronda2.lean`, sin `sorry` |
| 2 | `mitad+EDT-celda` valora exactamente igual que `tercio+CDT` (`mitad_edt_igual_tercio_cdt`) | **Correcta** | Identidad exacta para conteos naturales `n : ℕ` |
| 3 | En `Unicidad.lean`, la conducta $\mu \cdot n$ es la única inmune en cualquier variante finita (`caracterizacion`, `factor_constante`) | **Correcta** | Prueba válida por álgebra lineal elemental; aplica a valoraciones lineales |
| 4 | Los comentarios de `Ronda2.lean` y `unicidad.py` afirman que el caso general de unicidad *"no se formalizó"* | **Incorrecta** | Desactualizado: ya está formalizado en `Unicidad.lean` |
| 5 | Cruce `Unicidad` ↔ Z3 en Familia A: 126 876 comparaciones, 0 discrepancias | **Correcta** | Verificado con `prediccion.py` y conteos de Familia A (6 × 21 146) |
| 6 | Los otros 7 agentes caen; sus libros mínimos están verificados en `Libros.lean` | **Correcta** | `Libros.lean` reproducido exactamente por `resumir.py` |
| 7 | Conteos de Familia A (21 146 variantes, 328 simétricas) y Familia B (1 943 956 variantes, 2 372 simétricas) | **Correcta** | Fragmento 0 de A y consolidación `r1_resumen.md` reproducidos con 0 diferencias |
| 8 | Libro mínimo contra `mitad+EDT-sim` usa 6 despertares (frente a 8 en Conitzer) | **Correcta** | Verificado en `libro_mitad_EDT_sim` (`Libros.lean`) |
| 9 | `EDT-sim` en `motor.py` reproduce fielmente el argumento de Conitzer (2015, *Synthese*) | **Dudosa** | Fiel para la simetría $a \leftrightarrow b$, pero solo detecta esa permutación fija y no simetrías generales entre etiquetas |
| 10 | La regla `lewis` ($\text{chance} \cdot n / N$) representa fielmente a Lewis (2001) | **Dudosa** | Es fiel a la generalización SSA sobre despertares; Lewis (2001) solo trató el caso uniforme |
| 11 | Si ninguna experiencia se repite dentro de un mundo, `mitad` da credibilidad tercerista y `EDT-celda` = `CDT` | **Correcta** | Probado en `Ronda2.lean` (`credibilidad_mitad_igual_tercio`) |
| 12 | Al agregar un color aleatorio independiente, `tercio` y `lewis` tienen 0 cambios en 82 665 comparaciones y `mitad` tiene 14 264 | **Correcta** | Consistente con `invariancia/invariancia.py` y `r4_invariancia.json` |
| 13 | Para cualquier regla estrictamente propia, la inexactitud total esperada se minimiza en el valor tercerista y la promedio en el mitadista | **Correcta** | Probado en `Ronda2.lean`, asumiendo una única credibilidad $x$ por despertar |
| 14 | Atribución de generalización a Kierland y Monton (2005) | **Correcta** | Bien atribuido; Kierland y Monton usaron Brier |
| 15 | Bajo dominancia mundo por mundo (Brier), ni `(1/2, 1/4, 1/4)` ni `(1/3, 1/3, 1/3)` están dominadas | **Correcta** | Reproducido en `exactitud/dominancia.py` |
| 16 | Explicación de la diferencia con Kim (2022) en el paper | **Dudosa** | Honesta sobre no haber formalizado su axioma, pero demasiado escueta para el lector |
| 17 | Problemas hermanos: Filósofo Presuntuoso ($10^{12}/(10^{12}+1)$), Juicio Final ($1000/1001$), Dos monedas ($1/3$) | **Correcta** | Reproducido exactamente en `hermanos/hermanos.py` |
| 18 | Clasificación: `(a)` para la conducta y contra Lewis (bajo rechazo a pérdida segura); reducción a teoría de la decisión para tercio vs. doble mitad | **Correcta** | Sólida dentro de las premisas declaradas |
| 19 | Clasificación: `(a)` condicional sin Conitzer vía invariancia ante detalles irrelevantes | **Dudosa** | Optimista: la *Halfer Rule* viola por diseño la invariancia bajo particiones refinadas |
| 20 | Declaración de pre-registro en el paper (§5: *"Todo se pre-registró..."*) | **Dudosa** | El diario (§11.6) separa los análisis exploratorios post-hoc, pero el paper no los distingue |
| 21 | Cobertura de salidas del mitadista (Abogado del diablo / Limitaciones) | **Dudosa** | Cubre las principales, pero la planificación desde el domingo y las valoraciones no lineales quedan subexpuestas |
| 22 | Los 5 DOIs nuevos de la bibliografía de v2 | **Correcta** | Todos verificados en Crossref API |

**Totales:** **15 correctas**, **6 dudosas**, **1 incorrecta**.

### Qué corregir antes de publicar la versión 2

1. **Actualizar comentarios obsoletos:** Corregir las cabeceras de `lean/SleepingBeauty/Ronda2.lean` (líneas 132–133) y `variantes/unicidad.py` (líneas 6–7) para indicar que el caso general ya está formalizado en `Unicidad.lean` (y no quedó pendiente por Farkas).
2. **Separar pre-registrado vs. exploratorio en el paper (`main_es.tex` y `main.tex`):** En §5, indicar explícitamente que la familia A y B y las hipótesis R1–R3 fueron pre-registradas (§11.2–11.3), mientras que el teorema general de unicidad (`Unicidad.lean`), el cruce `prediccion.py` (126 876 comparaciones) y el análisis de invariancia (`invariancia.py`, 82 665 comparaciones) fueron **exploratorios** tras ver la familia A (§11.6).
3. **Aclarar alcances técnicos en §5.1 y §7:**
   - Indicar que `EDT-sim` modela específicamente la simetría $a \leftrightarrow b$ (y que por convexidad la restricción de equivarianza no cambia la existencia de Dutch book, solo el testigo).
   - Aclarar que `lewis` usa la generalización SSA $n(w,c)/N(w)$ y que el teorema de unicidad asume valoraciones lineales por celda.
4. **Matizar Kim (2022) y la invariancia:** Añadir una frase explicando que `dominancia.py` evalúa dominancia pura mundo por mundo (sin el axioma evidencial de Kim), y matizar que la "(a) condicional sin Conitzer" depende de exigir invariancia ante particiones refinadas, principio que el doble mitadista suele rechazar.
5. **Compilar Lean en CI (GitHub Actions):** Asegurar que el workflow verde en Actions incluya `Unicidad.lean` y `Libros.lean` actualizados antes de acuñar el DOI de Zenodo.

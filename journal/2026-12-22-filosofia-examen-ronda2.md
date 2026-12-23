# Diario — Examen sorpresa, ronda 2 (R0 y R1)

- **Autor del proyecto:** Ing. Luis Campozano, MBA.
- **Sesión:** Claude Opus 5.5 (`claude-opus-5-5`) en el chat. Por el reparto del 22-dic-2026, hace solo R0 (literatura) y R1 (pre-registro).
- **Rama:** `claude/examen-ronda2-trabajo`, creada desde `claude/ronda2-examen` (commit `d19ecb75`).
- **Inicio:** 2026-12-22, 21:40 (Ecuador, UTC−5).
- **Cuota al empezar:** esta sesión no puede ver el porcentaje de cuota. Queda como "no disponible".
- **Independencia:**
  - La semilla (`ronda2/Semilla.lean`) la propuso otra sesión de Claude. La reviso como trabajo ajeno, pero soy de la misma familia de modelos.
  - En la primera ronda yo audité el trabajo de Antigravity (`review/claude_review.md`). El hallazgo H1 de esa auditoría (la sorpresa de F3-MIX es trivial) es mío, y la semilla intenta responder a él. Lo declaro.
- **No hice:** pruebas nuevas en Lean, cambios en `main`, en el §11, en las matrices ni en la semilla. Tampoco publiqué nada.

---

## R0. Literatura

### R0.1 Murzi, Eichhorn y Mayr (2021), leído completo

- **Ficha:** "Surprise, surprise: KK is innocent", *Thought* 10(1): 4–18, DOI `10.1002/tht3.473`. Texto completo de PMC7986836 (vía NCBI `efetch`), CC BY.
- **Qué hacen:**
  - Formalizan con conocimiento, siguiendo a Kripke 2011, p. 30.
  - Anuncio: `K1–K3`, `E_i ∧ ¬K_{i−1}E_i`.
  - Principios: observación `K4–K5`, factividad `F`, cierre `EC`, distribución `D`, omnisciencia lógica `LO`, retención `KR` y `KK`.
- **Resultado formal (§2):**
  - **Lema 1:** anuncio conocido el día 0 + `K4` + `EC` + `LO` + `KR` ⟹ `K_4(E_5 ∧ ¬K_4E_5)`.
  - **Teorema 2** (Church/Fitch): con `F` y `D`, eso da `⊥`.
  - **Corolario 3:** el conjunto es inconsistente **sin `KK`**.
  - *Lectura mía (para un humano):* el Lema 1 aplica `K4` con el antecedente `¬E_{1−4}`. El "⊥" vale bajo el supuesto "no hubo examen hasta el jueves", no en absoluto. El enunciado del Corolario 3 omite ese supuesto.
- **Diagnóstico:**
  - La culpable es la retención `KR`. `KK` es "of no use and of no need" (§3).
  - El anuncio es un *blindspot* (Sorensen 1988, cap. 9).
  - El examen puede ser sorpresa **también el último día** (§3).
- **Objeción `D0′` (§3):**
  - El jueves el alumno conserva el conjunto "habrá examen" y suelta el de "será sorpresa".
  - Los autores responden que es arbitrario privilegiar una mitad del anuncio sin razones.
  - La nota 7 remite a Wright y Sudbury (1977, pp. 54–55), que estudian escenarios donde sí hay razones para privilegiar una de las mitades.
- **Nota 2:** Wright y Sudbury formulan la sorpresa con "creencia razonable" (una sola actitud) y no necesitan factividad.
- **Relación con nuestro paper v1:**
  - No hay contradicción con `cm_sin_KK`, nuestro contramodelo sin `KK`.
  - Nosotros probamos que sin `KK` en `w0, t = 0` el choque **completo** (de `K_0 Anuncio` a `False`) es falso para `N ≥ 2`. Ellos muestran que el paso del **último día** no necesita `KK`.
  - Las dos cosas son compatibles: `KK` es necesaria para el choque completo, no para descartar el último día. El paper debe citarlos y decirlo con esas palabras.
  - **Hay que citarlo.**

### R0.2 Levy (2009), leído completo

- **Ficha:** "The Solution to the Surprise Exam Paradox", *Southern Journal of Philosophy* 47(2): 131–158, DOI `10.1111/j.2041-6962.2009.tb00088.x`. Copia abierta del repositorio de LSU Law (29 pp.). Páginas impresas = página del PDF + 129.
- **Tesis (p. 132):** la sorpresa es ausencia de *conocimiento* (creencia justificada y verdadera). "Neither mere expectation nor (psychological) certainty is sufficient for knowledge."
- **§2.7 (pp. 136–137):**
  - Rechaza formular la sorpresa con mera creencia: el anuncio sería absurdo y la intuición desaparecería.
  - La nota 8 (p. 152) dice que Clever, al ser máximamente racional, cree algo si y solo si está justificada en creerlo. **Para Clever, creer y creer justificadamente coinciden.**
- **§4, "Misleading Intuitions Argument" (pp. 140–142):**
  - El jueves por la noche Clever puede esperar el examen, o incluso estar segura, y aun así el examen sería sorpresa, porque esa creencia no estaría justificada.
  - Es la idea "aceptar con una actitud, medir la sorpresa con otra".
  - Levy mismo dice que este argumento **no refuta** el "No Friday Argument"; solo explica por qué nos convence (p. 141 y p. 150).
- **Su solución (§5, pp. 142–149):**
  - **Anuncio no proyectable (§5.1):** el anuncio aplicado al jueves es mooreano.
  - **Argumento de Wright y Sudbury (§5.2):** se pierde la justificación del anuncio.
  - **"Renewed No Friday" (§5.3):** círculo tipo mentiroso.
  - **Blindspot (§5.4):** Clever debe quedar neutral. "She is not justified in believing on Thursday night that an exam will take place on Friday" (p. 149).
- **Veredicto sobre el aviso del plan:**
  - **Es cierto que Levy es un antecedente informal de la idea de F3-MIX**, en el §4 (pp. 140–142) y la p. 132. La frase del paper v1 "no encontramos ningún autor" debe matizarse.
  - **Pero Levy no propone F3-MIX como solución.** Su salida final es que Clever pierde la creencia justificada de que habrá examen el viernes (p. 149). En el trilema, eso es renunciar a la **confianza**, no a la **misma vara**.
  - Su nota 8 junta las dos actitudes para el alumno ideal.

### R0.3 ¿Está publicado el trilema o algo equivalente?

**Respuesta corta:** en lo esencial, **sí**. No encontré la formulación esquemática de tres cuernos con operadores arbitrarios, pero cada pieza está publicada.

1. **"Confianza" y "último día sorpresa" son incompatibles si la sorpresa se mide con la misma actitud que acepta el anuncio.** Es el núcleo del blindspot:
   - Williamson 2000, *Knowledge and Its Limits*, p. 138. Citado literalmente por Murzi et al. §2: saber el último día que habrá examen sorpresa es saber "There will be an examination tomorrow and we do not know that there will be an examination tomorrow".
   - Murzi et al. 2021, §2 (Lema 1 y Teorema 2), con conocimiento.
   - Wright y Sudbury 1977, p. 53 (`d(iv)`) y pp. 54–55, con creencia razonable.
   - Levy 2009, §5.2–5.4, pp. 145–149, con creencia justificada.
   - Sorensen 1988, cap. 9 (no lo leí: libro de pago).
2. **Las tres salidas aparecen nombradas:**
   - **Soltar la confianza:** Quine 1953; Kripke 2011; Wright y Sudbury; Levy p. 149; Murzi et al.
   - **Aceptar que el último día no es sorpresa:** la "solución pragmática" (Levy p. 145); la objeción `D0′` (Murzi et al. §3); Halpern y Moses 1986, `I4'` (p. 292).
   - **Medir la sorpresa con otra vara:** Levy §4 (pp. 140–142), como explicación de una intuición. También la tradición de "dos sentidos de sorpresa":
     - Meltzer y Good 1965, Ferguson 1991 y Guiasu 1987, citados por Levy en la n. 5 (pp. 152–153), que no leí;
     - Nowik 2014, arXiv:1412.0955, §2;
     - Kim y Vasudevan 2017, *Synthese* 194: 3101–3133, DOI `10.1007/s11229-016-1096-y`, con umbrales distintos para aceptar (β) y para sorpresa (α), pp. 5 y 8–9 del preprint de PhilArchive.
3. **La prueba del trilema** son cinco líneas: cierre de `Cr` + modus ponens con "misma vara". No aporta una técnica nueva.

**Consecuencia:**
- El trilema, como teorema, **no es un aporte nuevo**. Se debe citar a Williamson 2000 (p. 138), a Murzi et al. 2021 (§2) y a Levy 2009 (§4 y §5).
- Lo que puede ser nuevo es lo que el plan pone en R2–R5:
  - que **ningún cuerno sobra con modelos no triviales** para todo `N`;
  - la **clasificación verificada** de las 16 variantes;
  - los **límites de la clase** (dónde se escapa).
- Esto coincide con la regla del plan: "si lo está, se cita y el aporte pasa a ser la versión general verificada".

**Publicaciones fuera de la clase**, que importan para R5:
- **Kim y Vasudevan 2017 y Hall 1999** (*Mind* 108: 647–703): aceptación por grados o umbrales de probabilidad. La aceptación por umbral **no** es cerrada bajo conjunción, así que no cumple la hipótesis `cierre` de la semilla.
- **Sober 1998** (*Synthese* 115: 355–373): teoría de juegos, con estrategias mixtas.
- No leí ninguno completo. Kim y Vasudevan solo en resumen.

### R0.4 Cambios que esto pide al paper publicado (`10.5281/zenodo.25548122`)

Los anoto aquí; no los hago yo.
- Citar a Murzi et al. 2021 y aclarar la relación con `cm_sin_KK`: `KK` hace falta para el choque completo, no para descartar el último día.
- Matizar "no encontramos ningún autor publicado que proponga F3-MIX":
  - Levy 2009, §4 (pp. 140–142) y p. 132, es un antecedente informal de la idea;
  - la tradición de dos sentidos de sorpresa (Nowik 2014) y Kim y Vasudevan 2017 separan las dos actitudes.
  - Ninguno de ellos propone la combinación exacta "creencia KD45 para aceptar, conocimiento S5 para medir".

---

## R0.5 Revisión crítica de `ronda2/Semilla.lean`

**Comprobación mecánica:**
- Compila contra `SurpriseExam` (`lake build` + `lake env lean ../ronda2/Semilla.lean`).
- Los seis teoremas usan solo `propext` y `Quot.sound`. No hay `sorry`.
- Lo mecánico es correcto. Los problemas están en lo que los enunciados significan.

### S1 — ALTA: el trilema es casi una tautología

- **Dónde:** `trilema`, l. 8–21.
- **Qué pasa:**
  - La hipótesis `misma` (l. 14) es justo el puente `Cr(E_{N−1}) → Sa(E_{N−1})`.
  - Con `cierre`, `observa` y `confia` se obtiene `Cr(E_{N−1})`, y `misma` da `Sa(E_{N−1})`, que contradice `sorpresa`. Toda la fuerza está en las hipótesis.
- **Por qué importa:**
  - No aporta información sobre la paradoja más allá de la definición de los tres cuernos.
  - "Ningún precio sobra" (R2) también es fácil de cumplir si no se exige nada más a los modelos: basta un modelo que viole cada hipótesis por separado.
  - El valor de R2 depende de los requisitos de no trivialidad que fija el pre-registro (ver R1.3).

### S2 — ALTA: el trilema no tiene tiempo ni varios días

- **Dónde:** `trilema`.
- **Qué pasa:**
  - `Cr` y `Sa` son operadores sin índice de día, evaluados en un solo mundo `w`. La "víspera del último día" solo la codifica `observa`.
  - El teorema no dice nada de los días anteriores, de la inducción hacia atrás, de `K_0 Anuncio`, de la retención ni de `KK`.
- **Por qué importa:**
  - "Toda salida paga uno de tres precios" es, como mucho, una afirmación sobre **el paso del último día**.
  - Una solución puede pagar su precio en ese paso y aun así fallar en otro lugar (por ejemplo, la batería C1–C10b).
  - El texto no debe presentar el trilema como clasificación de soluciones completas.

### S3 — MEDIA: `cierre` es una hipótesis fuerte y deja fuera soluciones publicadas

- **Dónde:** l. 10. Cierre bajo consecuencia de **dos** premisas en el mundo `w`, lo que incluye la conjunción.
- **Qué deja fuera:**
  - aceptación por umbral de probabilidad (Kim y Vasudevan 2017; Hall 1999);
  - alumnos con razonamiento acotado;
  - estrategias mixtas (Sober 1998).
- **Lo correcto:** declararlas fuera de la clase y llevarlas a R5, no decir "vale para cualquier actitud".
- **Matiz:** el plan dice "cualquier actitud cerrada bajo consecuencia", que es correcto. El riesgo está en cómo se resuma.

### S4 — MEDIA: "último día" es una afirmación sobre la actitud, no sobre el examen

- **Dónde:** l. 13, `sorpresa : ¬ Sa (E_{N−1}) w`.
- **Qué pasa:** no exige que `E_{N−1}` sea verdadero en `w`, ni que en `w` no haya habido examen (`observa` habla de `Cr`, no de los hechos).
- **Es aceptable** como lectura contrafáctica ("si fuera mañana, sería sorpresa"). Pero el nombre "un examen ese día sería sorpresa" sugiere más de lo que se formaliza.
- Si `Sa` tiene un mundo sin examen accesible, `¬Sa(E_{N−1})` es gratis. Ese es el problema de S5.

### S5 — ALTA: en `mFil`, la sorpresa solo puede fallar por una filtración externa

- **Dónde:** `mFil`, `info`, `S_sin_filtracion` (l. 80) y `S_falla_con_filtracion` (l. 87).
- **Qué pasa:**
  - `S_sin_filtracion` vale **para todo día `d`, incluido el último, sin ninguna hipótesis**. La razón es la misma de mi hallazgo H1 de la primera ronda: el mundo `none` es siempre accesible para `K` sin filtración, así que `¬K_d E_d` es gratis.
  - La sorpresa falla solo en los mundos `some (d, true)`, donde por definición se le **dice** al alumno el día.
- **Por qué importa:**
  - `mFil` cumple la letra del criterio de no trivialidad que propuse en la auditoría ("que exista algún mundo donde la sorpresa falle"), pero no su espíritu.
  - La sorpresa nunca falla por el razonamiento del alumno, solo por una señal externa añadida al modelo.
  - La cláusula de sorpresa del anuncio sigue sin restringir qué día puede elegir el profesor.
  - Esto muestra que **mi criterio era demasiado débil**. Hay que endurecerlo (ver R1.3).

### S6 — MEDIA: "el anuncio informa" no modela ningún anuncio

- **Dónde:** `rango` (l. 32–34), `RB` (l. 35) e `informa` (l. 129).
- **Qué pasa:**
  - No hay estado previo al anuncio ni actualización. La plausibilidad se elige a mano: los mundos sin examen y los de filtración tienen rango 1.
  - "El alumno cree que no habrá filtración" está estipulado, no se deriva del anuncio.
  - Además, `informa` solo afecta a la creencia `RB`. Su primera parte prueba que el conocimiento `R_0` sigue admitiendo `none`, y por tanto `K_0 Anuncio` es **falso** en `mFil`.
- **Por qué importa:**
  - Las pruebas de la batería que exigen `K_0 Anuncio` no se cumplen en su forma literal; hay que reinterpretarlas con `B`, como en F3-MIX.
  - El nombre `informa` exagera. Mejor algo como `creencia_excluye`.

### S7 — BAJA: `precio` y `cree_anuncio` repiten F3-MIX

- `precio` (l. 141) es el mismo coste que `Abogado.Abogado_F3KBplus_exploratorio_cree_ultimo` de la primera ronda: la víspera del último día cree que el examen es mañana.
- `cree_anuncio` cree un anuncio cuya parte de sorpresa (medida con `K`) es trivialmente verdadera en todos los mundos creídos (S5).
- **En conjunto, `mFil` es F3-MIX con filtraciones añadidas para pasar un criterio débil.** No es una salida nueva.

### S8 — BAJA: casos límite

- `N = 1`: `observa` queda vacía (no hay días anteriores). El trilema sigue valiendo. Bien.
- `RB` es veraz solo en mundos sin filtración (`creencia_veraz`). En los mundos con filtración, la creencia "no habrá filtración" es falsa. Es coherente, pero conviene declararlo.

### Conclusión de R0.5

**No hay errores de prueba**, pero sí dos problemas de fondo:
1. el trilema está, en lo esencial, publicado y es casi tautológico (S1 y S2, más R0.3);
2. el modelo con filtraciones no resuelve la trivialidad de la sorpresa medida con `K`: la disfraza (S5 y S6).

La ronda solo vale la pena si R1 fija requisitos de no trivialidad más fuertes, y si R2–R5 se presentan como "versión general verificada y sus límites", no como hallazgo del trilema.

---

## R1. Pre-registro (congelado al hacer commit; solo se cambia con enmiendas fechadas al final)

### R1.1 Clase general de "solución" (clase 𝒞)

Una solución de la clase 𝒞 consta de:
- un conjunto de mundos `W` y, para cada día `d < N`, la proposición `E_d`;
- **dos actitudes por víspera:** `Cr_t` (con la que se acepta el anuncio) y `Sa_t` (con la que se mide la sorpresa), para `t < N`.

**Condiciones de la clase:**
- **(A1) Cierre de `Cr_t`:** si `P ∧ Q ⟹ R` en todo mundo, entonces `Cr_t P ∧ Cr_t Q → Cr_t R`. Es la hipótesis `cierre` de la semilla, por víspera.
- **(A2) Observación sobre `Cr`:** en todo mundo sin examen antes de `t`, `Cr_t(no hubo examen antes de t)`.
- **(A3)** No se exige nada a `Sa_t`. La cláusula de sorpresa del anuncio es `E_d → ¬Sa_d(E_d)`.

**Los tres precios**, evaluados en la víspera del último día (`t = N−1`), en los mundos sin examen antes de `N−1`:
- **(P1) Confianza:** `Cr_{N−1}(∃d E_d)`.
- **(P2) Último día sorpresa:** `¬Sa_{N−1}(E_{N−1})`.
- **(P3) Misma vara:** `Cr_{N−1}(E_{N−1}) → Sa_{N−1}(E_{N−1})`.

El trilema de la semilla dice que (A1) + (A2) ⟹ ¬(P1 ∧ P2 ∧ P3). Según R0.3, eso **ya está publicado en lo esencial** y se citará así.

**Fuera de 𝒞 por declaración** (no se fuerzan; van a R5 o se declaran):
- aceptación por grados o umbrales: Kim y Vasudevan 2017; Hall 1999;
- estrategias mixtas: Sober 1998;
- razonamiento acotado o cierre debilitado;
- memoria imperfecta (no cumple A2).

**Encaje previsto de las 16 variantes** (es una predicción; R3 la confirma o la refuta):
- Encajan sin dudas: F2-Q, F2-B, F2-C, F3-WS, F3-MIX (con `Cr = B` y `Sa = K`), F3-BS, F4-PAL, F5-KK y F6-DZ.
- **Dudosas:**
  - F1 (FB, KM, HM) y F6-KR: `Cr = Sa = Pr`, ¿cuenta la demostrabilidad como actitud?
  - F7-RAM: lógica intuicionista. El trilema usa casos sobre `d.val < N−1`, que es decidible, así que probablemente encaja.
  - **F4-TOP:** la sorpresa es un punto fijo con derivada de Cantor, no un operador normal. La añado a las dudosas del plan.

### R1.2 Qué cuenta como testigo de que "un precio no sobra" (R2)

Para cada precio `Pi` hace falta un modelo que cumpla los otros dos y no `Pi`. **El modelo solo cuenta si cumple las cuatro condiciones de no trivialidad NT** (§R1.3), para todo `N ≥ 2`. `N = 1` se informa aparte.

### R1.3 Condiciones de no trivialidad (NT), decididas ANTES de ver resultados

- **NT-Obs (sin señales externas).** La información del alumno en la víspera `t` depende solo de los días ya observados y de lo que aceptó en `t = 0`. Si `Sa = K`, la relación de `K_t` debe ser la partición por historia observada: `R_t w v ↔ ∀ j < t, (E_j w ↔ E_j v)`. **Se prohíben las filtraciones u oráculos añadidos al modelo.** Por S5, `mFil` tal como está no cumple NT-Obs.
- **NT-Sorpresa (la sorpresa puede fallar por razonamiento).** Bajo NT-Obs, la cláusula `E_d → ¬Sa_d(E_d)` **no** es válida en el modelo: existe un mundo y un día `d` con examen ese día y `Sa_d(E_d)`.
- **NT-Anuncio.** `Cr_0(Anuncio)` en el mundo real, y el anuncio es verdadero en al menos un mundo con examen en un día `d < N−1`.
- **NT-Uniforme.** Un mismo tipo de modelo, definido para todo `N`, sin elegir un modelo distinto según la prueba.

### R1.4 Hipótesis pre-registradas (con lo que espero, para que se vea si acierto o no)

- **H-P1 (soltar la confianza):** existe un testigo NT. *Espero: sí*, al estilo de Wright y Sudbury o Kripke.
- **H-P2 (último día sin sorpresa):** existe un testigo NT. *Espero: sí*, al estilo de Halpern y Moses `I4'`.
- **H-P3 (otra vara):** existe un testigo NT.
  - *Espero: **no**, cuando `Sa = K` con la partición de NT-Obs.*
  - Esbozo informal, **NO VERIFICADO**, a demostrar o refutar en R2:
    - con la partición por historia, el mundo sin examen es `K_t`-accesible desde todo mundo sin examen previo, o desde ninguno;
    - si lo es, `¬K_d E_d` vale siempre y falla NT-Sorpresa;
    - si no lo es, en la víspera del último día `K_{N−1}E_{N−1}`, así que falla P2.
  - **Conjetura C1 de R2:** con `Sa = K` de observación, el tercer precio no es independiente: o es trivial o se reduce al segundo.
  - Si C1 se confirma, el trilema queda como **dilema** para esa subclase, y el tercer cuerno exige una `Sa` distinta del conocimiento de observación. Eso hay que decirlo, no esconderlo.
- **H-R4 (un solo modelo para las 11 pruebas):** *espero que `mFil` actual no sirva*, porque falla NT-Obs. Cuenta solo un reemplazo que cumpla NT.
- **H-R5 (escapes):** *espero escapes* con umbrales de probabilidad, sin (A1), y con memoria imperfecta, sin (A2). Cada escape se informa como límite de la clase.

### R1.5 Criterios de éxito y fracaso

- **Éxito pleno.** Las tres cosas siguientes:
  - testigos NT para los tres precios, para todo `N ≥ 2`, en Lean;
  - clasificación por teorema de las 16 variantes, con las que quedan fuera declaradas;
  - catálogo de escapes de R5.
  - Solo entonces se permite la frase "toda salida de esta clase paga uno de tres precios", siempre con la clase 𝒞 y NT explícitas.
- **Éxito parcial, que es un resultado válido y publicable:**
  - si C1 se confirma: "con conocimiento de observación, el tercer precio es trivial o se reduce al segundo";
  - o si alguna variante no encaja en 𝒞 y se declara.
- **Fracaso, que se informa igual:**
  - algún testigo necesita señales externas;
  - una variante solo se clasifica cambiando su definición;
  - el modelo de R4 falla alguna de las 11 pruebas con un solo modelo.
- **Prohibido:**
  - escribir "cerramos el debate";
  - presentar el trilema como resultado propio sin citar a Williamson 2000 (p. 138), Murzi et al. 2021 (§2) y Levy 2009 (§4–5);
  - relajar NT después de ver resultados, salvo con una enmienda fechada que el paper mencione.

### R1.6 Parada

**R1 termina aquí. Claude Code no empieza R2 hasta que Luis apruebe este pre-registro.**

- **Cierre de la sesión:** 2026-12-22 (Ecuador, UTC−5). Cuota al cerrar: no disponible para esta sesión.

---

## Enmienda 1 (22-dic-2026, sesión coordinadora de Claude, antes de R2)

**Por qué hay enmienda.** Al revisar el pre-registro demostré en Lean una parte de lo que estaba previsto para R2. Lo anoto como resultado visto antes de aprobar, para que nadie lo tome por predicción. **No cambio la clase 𝒞, los precios, NT ni los criterios de éxito.**

**Acepto la revisión de R0.5.** El trilema está publicado en lo esencial y no se presentará como propio. `mFil` disfraza la trivialidad con una señal externa. Los dos errores de enfoque son de la semilla que propuse.

**Lo demostrado** (`ronda2/Dicotomia.lean`, sin `sorry`, para todo N ≥ 1, en `ModeloPlaus`, donde el saber es solo lo observado):
- `ultimo_dia_sorpresa_implica_gratis`: si en un solo caso el examen del último día es sorpresa medida con saber, todo examen único, cualquier día, es sorpresa.
- `si_puede_fallar_el_ultimo_no_sorprende`: si la sorpresa puede fallar en algún caso de examen único, el último día nunca sorprende.

**Lo que ya estaba demostrado** en la ronda 1: `F3KB_colapso_RM_doxastico`. Con la sorpresa medida con creencia, en esos mismos modelos el alumno no puede creer el anuncio completo.

**Consecuencias:**
1. Confirma la parte principal de C1 y la amplía: con saber de observación, P2 y NT-Sorpresa son incompatibles **sea cual sea la actitud de aceptación**. No afecta solo a H-P3.
2. **Afecta a H-P1, que esperaba "sí".** Su testigo también necesita P2. Con `Sa = K` de observación no puede existir. Con `Cr = Sa = B` en `ModeloPlaus`, falla NT-Anuncio por el colapso. Si hay testigo de H-P1, tiene que venir de otra clase de actitudes, y hay que decir cuál.
3. La pregunta central pasa a ser esta: **en el marco estándar (saber = lo observado; creencia = lo más plausible), ¿queda alguna salida sin precio?** Lo anterior apunta a que no: el último día no sorprende, o la sorpresa es gratis, o el anuncio no se puede creer.

**Orden propuesto para R2:** (i) juntar las dos piezas en un solo teorema para el marco estándar; (ii) resolver H-P1 y H-P2; (iii) buscar escapes fuera del marco. Las tres condiciones del teorema, y si alguna sobra, se deciden por prueba.

**Novedad: sin comprobar.** La idea informal ("si dudas de que haya examen, todo te sorprende") viene de Quine. Falta buscar si la equivalencia está publicada, en especial en Marcoci 2010 y en Baltag y Smets 2025. Hasta entonces no se llama nueva.

**Independencia:** la idea y la prueba son de Claude; las debe auditar Gemini Helium.


---

## R2 (sesión de Claude Code)

- **Aprobación:** Luis aprobó el pre-registro con la Enmienda 1. Esta sesión hace solo R2.
- **Primera anotación:** 2026-12-22, 22:04 (Ecuador, UTC−5). **Cuota:** no disponible para esta sesión.
- **Independencia:** la idea y las pruebas de R2 son de Claude, de la misma familia que la semilla y la Enmienda 1. Faltan la auditoría externa (R7) y la réplica (R6).

### R2.1 ¿Está publicada la dicotomía de `Dicotomia.lean`?

**Respuesta: sí en lo esencial, pero no en Marcoci (2010). No se debe llamar nueva.**

**1. Dietzfelbinger (2026), "Dismantling the Surprise Test 'Paradox'", arXiv:2601.19418v2 (preprint). Es el antecedente directo.**
- Las opciones se ordenan `Mo < … < Fr < none`, donde `none` es "sin examen". `K_A` es el conjunto de opciones que el alumno no puede descartar.
- **Lema 3.7, (iii)⇔(iv), p. 15:** un examen el día `d` es sorpresa si y solo si `d ∈ K_A` y `d ≠ max K_A`.
- De ahí sale la dicotomía en una línea. Si el último día sorprende, el máximo tiene que ser `none`, y entonces sorprenden todos los días posibles. Si el máximo es un día, ese día no sorprende. *Esta deducción es mía; el texto no la enuncia como dicotomía.*
- **Los dos casos sí están escritos, uno junto al otro, en §5.4, p. 28:** con `none` posible, "D^A_surpr = D" (todos los días); con el examen seguro, "D^A_surpr = … = {Mo,…,Th}", es decir, todos menos el viernes.
- **Teorema 5.4, p. 26:** la versión general, `D ∩ L − {max L}`. El §6 (pp. 29–46) lo pasa a lógica modal S5.
- Diferencias con lo nuestro: él mide el saber como demostrabilidad proposicional y supone como máximo un examen. Nosotros usamos modelos con mundos arbitrarios y la prueba está verificada en Lean. Es una diferencia de formato, no de idea.

**2. Quine (1953), *Mind* 62: 65–67. Es la mitad "gratis", en palabras.**
- No pude leer el original. La *Stanford Encyclopedia of Philosophy* ("Epistemic Paradoxes", sección "Intellectual suicide") lo resume así: "Given the student's ignorance of the announcement, Quine concludes that a test on any day would be unforeseen."

**3. Marcoci (2010), MoL-2010-18. No contiene la dicotomía en las páginas leídas.**
- Páginas impresas leídas: 10, 13–15, 37–44 y 47–63. En el resto solo busqué por palabras.
- **P. 14:** resume a Quine: si el alumno duda del profesor, no puede eliminar el viernes. Es la mitad informal, sin teorema.
- **P. 43:** `K(⋁ i) ⇒ ¬B surprise`, de Baltag y Smets. **Es el antecedente de la pieza de creencia** (`F3KB_colapso_RM_doxastico`), que tampoco es nueva.
- **P. 51:** dice que la fórmula estándar `φ ∧ []¬□φ` es demasiado amplia y que "Having the negation outside the scope of the □ operator would make surprise trivial". Es otra trivialidad: vale para cualquier cosa que se aprenda y no depende del último día.
- **Corrección a la ronda 1.** Allí se citó la p. 51 ("surprise cannot be a (S5) knowledge-based phenomenon…") como rechazo de la sorpresa medida con saber. En contexto, esa frase concluye algo más estrecho: que `φ ∧ []□¬φ` ("sabe que NO es φ, y φ es cierto") es imposible en S5. Su preferencia general por la creencia está en la p. 53. Hay que corregir la cita en el paper.

**4. Sin poder comprobar:**
- **Baltag y Smets (2025),** LORI, DOI `10.1007/978-981-95-2481-5_3`: de pago. Solo vi el resumen.
- **Franceschi, "A Dichotomic Analysis of the Surprise Examination Paradox"** (*Philosophiques* 32(2), 2005, pp. 399–421; preprint de 2002). Por el resumen, separa dos nociones de sorpresa, una "conjoint" y otra "disjoint", y aplica Quine solo a la primera. **Puede ser otro antecedente, y más antiguo.** El sitio bloqueó la descarga automática y no lo eludí. **Alguien debe leerlo antes de publicar.**

**Consecuencia:** se cita a Dietzfelbinger (Lema 3.7 y §5.4) y a Quine. El aporte posible queda reducido a la versión unificada y verificada, y a saber qué hipótesis son necesarias.

### R2.2 Un solo teorema para el marco estándar (`ronda2/MarcoEstandar.lean`)

**Teorema `marco_estandar`, para todo `N ≥ 1`.** En todo `ModeloPlaus`, tanto si el alumno acepta con saber o con creencia, y tanto si la sorpresa se mide con saber o con creencia, pasa al menos una de estas tres cosas:
1. **no creíble:** el alumno no acepta el anuncio en ningún mundo;
2. **el último día no sorprende:** en toda víspera del último día sin examen previo, ya lo espera;
3. **sorpresa gratis:** la sorpresa no puede fallar en ningún mundo.

**Lo que hay debajo:**
- **Con saber** (`ultimo_sorprende_iff`): el último día puede sorprender **si y solo si** el modelo tiene un mundo sin examen. Ese mundo basta para que la sorpresa sea gratis. La aceptación no interviene.
- **Con creencia** (`creencia_no_creible`): siempre se paga el precio 1.

**¿Sobra algún precio? No.** Tres modelos, para todo `N ≥ 2`, pagan exactamente uno: `solo_ultimo`, `solo_gratis` (es F3-MIX) y `solo_no_creible`.

**¿Sobra alguna hipótesis?**

| Hipótesis | ¿Sobra? | Prueba |
|---|---|---|
| Hay examen el último día en `w` | **Sí** | `dicotomia_sin_examen_en_w` |
| Examen único en `w` | **Se debilita:** basta que no haya habido examen antes del último día. Eso no se puede quitar | `limpio_no_sobra` |
| Examen único en `u` | **No**, si la sorpresa cuenta también un segundo examen. Sí sobra si solo cuenta el primero | `unico_en_u_no_sobra`, `gratis_de_mundo_vacio` |
| Examen único dentro del anuncio, en el colapso con creencia | **Sí** | `creencia_no_creible` |

### R2.3 H-P1 y H-P2 (`ronda2/Hipotesis.lean`)

`Sol` traduce (A1), (A2), P1–P3 y las NT. Lectura de NT-Obs: las actitudes dependen solo de los días observados, y lo aceptado en `t = 0` es fijo, porque el modelo describe a un solo alumno.

**H-P2 (el último día no sorprende): SÍ, como se esperaba.**
- `HP2_testigo`, para todo `N ≥ 2`: P1, P3, no P2 y todas las NT.
- Es un marco estándar sin mundo vacío, con `Cr` = creencia y `Sa` = saber. El último día es menos plausible.
- **Matiz:** usa dos varas distintas al inicio. P3 solo compara las varas en la última víspera. Con `N = 2` y una sola vara en todas las vísperas es imposible cumplir las NT, se pague el precio que se pague (`N2_una_vara_imposible`).

**H-P1 (soltar la confianza): NO, en contra de lo esperado.** El pre-registro pide testigo para todo `N ≥ 2`, y con `N = 2` no existe:
- `N2_P2_sin_NTSorpresa`: con dos días, si vale P2 y el anuncio se puede cumplir, la sorpresa no puede fallar. **Vale para cualquier `Cr` y cualquier `Sa`** que dependan solo de lo observado, no solo saber o creencia. Pide examen único o que `Sa` sea veraz.
- **El mismo teorema descarta H-P3 con `N = 2`**, porque su testigo también necesita P2. Por tanto, **el "éxito pleno" de R1.5 es inalcanzable tal como está escrito.** No cambio las NT; lo decide Luis.

**Desde qué `N` aparecen testigos de H-P1, y con qué actitudes** (un solo alumno, una sola vara, examen único):

| N | Resultado | Actitud |
|---|---|---|
| 2 | Imposible | Cualquiera |
| 3 | Imposible (`N3_parcial_imposible`) | Creencia por plausibilidad parcial, sin creencias contradictorias |
| ≥ 3 | Existe (`HP1_salto`) | Creencia que cambia sin razón: al pasar el día 0 cree en un día que antes descartaba |
| ≥ 4 | **Existe (`HP1_parcial`)** | **Creencia por plausibilidad parcial:** hay días que el alumno no sabe comparar |

La última fila responde a la Enmienda 1 ("hay que decir cuál"): la clase es la plausibilidad **parcial**. El modelo se construyó a propósito y no se ha buscado si alguien la defiende para esta paradoja.

### R2.4 Intentos de refutar (`ronda2/Refutacion.lean`)

**El teorema no cayó dentro de su marco, pero es más estrecho de lo que parece.**

1. **Hipótesis escondida: orden total.** `ModeloPlaus` da a cada mundo un número, así que todos se pueden comparar. Sin eso, el teorema es **falso** para `N ≥ 4` (`HP1_parcial` no paga ninguno de los tres precios).
2. **Hipótesis escondida: siempre hay un mundo más plausible.** Con rangos enteros sin mínimo, el alumno "cree" cualquier cosa, incluido el anuncio (`colapso_falla_sin_minimo`).
3. **Solo cubre dos formas de aceptar.** Con otra actitud de aceptación y sorpresa medida con creencia, hay escape para `N ≥ 3` (`otra_aceptacion_escapa`): se cumplen P1 y P2, falla P3, la sorpresa puede fallar y el anuncio se acepta. El alumno acepta que no será el día 0 aunque lo ve como lo más plausible. **Es un testigo de H-P3 para `N ≥ 3` con `Sa` distinta del saber.** No comprobé en Lean A1, A2 y NT-Obs como enunciados aparte para él.
4. **Riesgo de trivialidad: alto en la mitad de saber.** Una vez escrito `ultimo_sorprende_iff`, la dicotomía es casi la definición de saber como lo observado. No debe presentarse como un resultado profundo. La mitad de creencia sí necesita inducción, pero su idea está en Baltag y Smets.
5. **Caso vacío.** El precio 2 se paga sin contenido si en el modelo nunca se llega a la última víspera (`ultimo_vacuo`). Conviene exigir que exista esa víspera.
6. **`N = 1`:** el teorema vale (`caso_N1`), pero NT-Anuncio es imposible por definición (`N1_sin_NTAnuncio`). `N = 0` queda excluido.

**Dos huecos en la letra de las NT.** No los uso para dar por buena H-P1:
- **Segundo examen** (`doble_examen`, `N ≥ 3`): si se admiten mundos con dos exámenes, la sorpresa falla en el segundo y H-P1 tiene testigo incluso con `Sa` = saber. Por eso la frase de la Enmienda 1 "con `Sa = K` de observación no puede existir" **necesita la condición de examen único**.
- **Dos alumnos** (`dos_alumnos`, todo `N ≥ 2`): si "lo que aceptó en `t = 0`" puede cambiar de un mundo a otro, hay testigo de H-P1. Pero la sorpresa nunca falla para el alumno que oye el anuncio, solo para otro que aceptó un día sin motivo.
- **Propuesta para Luis:** una Enmienda 2 que diga "examen único" y "un solo alumno", y que decida qué hacer con `N = 2`.

### R2.5 Balance

- **Resultado: éxito parcial.** El tercer precio es trivial o se reduce al segundo cuando la sorpresa se mide con saber de observación. H-P2 se confirma. H-P1 se refuta tal como se pre-registró.
- **La frase "toda salida de esta clase paga uno de tres precios" sigue sin permiso**, porque exigía el éxito pleno.
- **Novedad:** las dos mitades están publicadas en lo esencial. No busqué si están publicados el resultado de `N = 2` ni el papel del orden total. **No se deben llamar nuevos.**
- **Verificación:** los tres archivos compilan en local con Lean 4.33.1, sin `sorry` y solo con axiomas estándar. **El CI no compila `ronda2/`**, así que un CI en verde no los comprueba. Orden, desde `lean/`: `lake build && lake env lean ../ronda2/MarcoEstandar.lean`, y lo mismo con `Hipotesis.lean` y `Refutacion.lean`.
- **Uso de herramientas:** una parte de Marcoci (pp. 47–56) se leyó primero con Composio, hasta que Luis pidió no usarlo. Después todo fue con conexión directa.
- **Cierre:** 2026-12-22, 22:07 (Ecuador). Cuota: no disponible. R3–R8 no se han empezado.

---

## Enmienda 2 (aprobada por Luis el 2026-12-22, 22:31, Ecuador)

Texto aprobado, de `ronda2/PLAN-JUEGO.md`: **examen único y un solo alumno. El caso `N = 2` se informa como límite. No se declara éxito pleno.** Afecta a la vía lógica (R0–R2), que queda cerrada como éxito parcial.

---

# Vía del juego

- **Sesión:** Claude Opus en el chat (la misma que hizo R0 y R1). Hace solo J0 y J1. Partida: commit `7f25d8cb`.
- **Inicio:** 2026-12-22, 22:32 (Ecuador). **Cuota:** no disponible para esta sesión.
- **Independencia:** el planteamiento es de otra sesión de Claude. Lo reviso como ajeno, pero soy de la misma familia.
- **Sin Composio.** Todo se leyó por conexión directa. No se cambió `PLAN-JUEGO.md`, `Juego.lean` ni `juego_valor.py`.

## J0. Literatura

### J0.1 Sober (1998), leído completo

**Ficha:** "To Give a Surprise Exam, Use Game Theory", *Synthese* 115: 355–373, DOI `10.1023/A:1005012607804`. Copia del autor, enlazada en su página de artículos, con un **anexo de una página que corrige un error**. Es un escaneo: lo leí con OCR y comprobé en imagen las fórmulas de las pp. 362–364 y 372.

**Su juego (p. 358).** Cada día el alumno predice o no. Gana `x` si acierta, **también cuando acierta que no hay examen**, y pierde `x` si falla. El profesor es su espejo.

| Pregunta de Luis | Respuesta | Dónde |
|---|---|---|
| **¿Tiene la fórmula `(1+c)^-(N−1)`?** | **No la fórmula general. Sí dos casos numéricos y un caso particular exacto de nuestro juego** | pp. 362–363 y nota 6 |
| **¿Tiene el resultado para toda regla?** | **No lo enuncia. Sí da la mitad fácil, y su equilibrio lo implica** | pp. 357–358 |
| **¿Tiene el puente con la lógica?** | **No.** Solo se compara con Quine y con la paradoja de la lotería | p. 369 y nota 10 |

**Detalle de la fórmula:**
- Con 2 días el alumno gana `0,5x`; con 3 días, `0,25x`. Coincide con `(1+c)^-(N−1)` para `c = 1`. Sober no escribe una fórmula para `N` días; solo describe tendencias (p. 364).
- Su juego principal **no es el nuestro**, porque premia el "no" correcto. Vale lo mismo que el nuestro con `c = 1`, pero con otras probabilidades de alarma (3/4 en vez de 1/2 el primero de dos días).
- **La nota 6 (p. 372) sí es nuestro juego.** Quita el premio al "no" correcto y resuelve dos días: `p = 0,33` y `q = 0,67`. Es exactamente el juego del plan con `c = 1/2`, salvo escala. Comprobado.
- **Conclusión:** la fórmula es una generalización directa de Sober a `N` días y costo `c`. Se presenta así, no como un juego nuevo.

**Detalle de "toda regla":**
- P. 357: un alumno que cada noche da probabilidad 0,99 a "es mañana" no puede ser sorprendido. Es una dirección de `insorprendible_iff`. Añade que los alumnos reales no lo hacen porque predecir en falso les cuesta (p. 358). **La idea central del plan, que lo decisivo es el costo de la falsa alarma, ya es suya.**
- Un equilibrio de suma cero protege contra cualquier estrategia del rival, así que la cobertura de "toda regla" está implícita. No la dice.

**Qué concluye:** el profesor no debe descartar el último día (p. 366); el error del alumno es pasar de "poco probable" a "imposible" (p. 369); y el profesor solo puede hacer la sorpresa **muy probable**, no segura (p. 370).

**Error corregido por él mismo:** la versión "evidencial" (pp. 365–366) daba una distribución plana. En el anexo reconoce, por una carta de Ned Hall del 16-nov-1998, que con dos días es 5/8 y 3/8. El anexo tiene además una errata: la constante debe ser −2, no −4. No cambia el resultado.

### J0.2 Otras fuentes de teoría de juegos

**Geanakoplos (1996), "The Hangman's Paradox and Newcomb's Paradox as Psychological Games",** Cowles Discussion Paper 1128, 20 pp. **Solo pude leer el resumen oficial:** el sitio de Cowles no permite descargar el texto de forma automática y no lo eludí.
- Un verdugo que quiere sorprender lo más posible "cannot surprise him at all because he cannot commit in advance to a random schedule" (resumen).
- **Es el antecedente más importante que falta en el plan.** Hay que leerlo completo antes de J2.

**Mourmans (2017), EPICENTER Working Paper 12.** Leí la introducción, §2, §3 y §5.5–6; el resto no.
- §3.2 (pp. 11–12) y §5.5 (pp. 24–26): si el profesor **solo** gana sorprendiendo al dar el examen, el único equilibrio psicológico **no tiene ninguna sorpresa**. Lo llama la versión que mejor capta la paradoja.
- Recupera la sorpresa total solo si se renuncia a que las creencias de los jugadores sean correctas.

**Ferreira y Zamora Bonilla (2008),** *Journal of Economic Methodology* 15(3): 285–299. Leído completo en el postprint de la UC3M (páginas del postprint).
- Generalizan los pagos de Sober con desigualdades, solo para dos días (pp. 5–7). Dicen que se extiende a más. No dan fórmula de valor.
- El §4 (pp. 9–14) comenta en palabras la autorreferencia, el saber, la memoria y los *blindspots*. Es lo más parecido a un puente, pero no traduce soluciones concretas ni prueba nada sobre ellas.
- **Posible error suyo (lectura mía, para un experto en juegos):** la Proposición 1 dice que en la forma 3 solo hay equilibrio con azar el primer día. Con los pagos que definen (solo cuenta el resultado final, y la falsa alarma del primer día no cuesta nada) alarmar siempre es al menos igual de bueno, y en todo equilibrio la sorpresa es 0. El juego de Sober sí cobra la falsa alarma, así que no es su forma 3.

**Kim y Vasudevan (2017) y Borwein, Borwein y Maréchal (2000):** no leídos completos. El segundo maximiza una medida de sorpresa tipo entropía (según el resumen y Eshragh, arXiv:2012.14933). Es otro problema: no hay alumno que decida.

### J0.3 Franceschi (2005): no pude leer el artículo

- *Philosophiques* 32(2): 399–421, DOI `10.7202/011875ar`. Está abierto en Érudit, pero con control antibots. Cogprints también bloquea la descarga. No los eludí. **Luis puede abrirlo en su navegador y pasar el PDF.**
- Consulté lo que él mismo resume en "Elements of Dialectical Contextualism" (PhilArchive `FRAEOD-5`, §6.2, pp. 8–10), **a través de un resumen automático de la página, no del texto directo:**
  - separa dos estructuras: una donde cada día, **incluido el último**, puede sorprender o no, y otra donde el último día no puede sorprender;
  - aplica Quine solo a la primera.
- **Consecuencia:** parece un antecedente informal de la dicotomía de R2.1, anterior a Dietzfelbinger. No usa teoría de juegos en esa sección. Hay que confirmarlo con el artículo.

### J0.4 Objeciones a Sober, y por qué no cerró el debate

1. **Ned Hall (1998):** la versión evidencial estaba mal resuelta. Aceptada en el anexo.
2. **Revisor anónimo (nota 10, p. 372):** sería Quine en versión probabilística. Sober responde que la razón es otra.
3. **Ferreira y Zamora (pp. 4 y 12–13):** distinguir predicción prudencial y evidencial confunde. La evidencial no toca la paradoja.
4. **Mourmans (p. 3):** separa lo que el alumno cree de lo que decide anticipar, y al profesor solo le importa lo que cree. **Es la objeción de "cambiaste de tema" que el plan esperaba en J4, y ya está publicada.**
5. **Dietzfelbinger (2026, p. 6 nota 3 y p. 24):** usar "el profesor es racional" como un hecho demostrable lleva a la contradicción de siempre.

**Mi lectura de por qué no cerró:** cambia el anuncio ("será sorpresa") por otro más débil ("es muy probable que lo sea") y cambia saber por actuar. Quien defienda el anuncio original no tiene por qué aceptarlo. La vía del plan hereda los dos problemas.

## J0.5 Revisión crítica del planteamiento

**Lo que está bien:**
- `Juego.lean` compila y no usa `sorry`.
- `juego_valor.py` pasa.
- **La fórmula es correcta.** La comprobé aparte con fracciones exactas para `N = 1..8` y cinco valores de `c`. Script: `ronda2/j0_comprobaciones.py`.

### G1 — ALTA: la sorpresa sale de suponer que el profesor gana con las falsas alarmas

- El juego es de suma cero: cada falsa alarma le da `c` al profesor. El anuncio no dice eso. Dice que quiere dar un examen sorpresa.
- **Con un profesor que solo gana si sorprende, la sorpresa es 0 en todo equilibrio, para todo `N` y todo `c ≥ 0`.** Prueba en papel, sin formalizar:
  - sea `m` el último día que el profesor usa con probabilidad positiva;
  - si se llega a `m`, el examen es seguro, así que el alumno alarma en `m`, y el profesor gana 0 ese día;
  - si algún otro día el alumno no alarmara siempre, el profesor se cambiaría a ese día. Luego el alumno alarma todas las noches.
- **Es el argumento de los alumnos, y vuelve entero.** Lo tienen Geanakoplos (1996, resumen) y Mourmans (2017, §3.2 y §5.5) con otro tipo de juego.
- El plan no lo dice. Sober afirma que su simplificación de los pagos no afecta a lo importante (p. 358); en este punto sí afecta.

### G2 — ALTA: sí hay que elegir una noción, solo que más tarde

- El plan dice que cualquier noción de saber o creer produce una regla, "así que no hay que elegir una".
- **Pero una misma variante puede producir dos reglas,** porque usa dos actitudes. En F3-MIX, la regla guiada por creencia alarma solo la última noche; la guiada por saber no alarma nunca. Una se libra el último día y la otra no.
- Decidir cuál guía la respuesta es la vieja pregunta de "la misma vara". El juego la traslada, no la elimina.

### G3 — MEDIA: "no lo esperaba" mezcla dos cosas

- `f t = false` vale para "cree que mañana no hay examen" y para "no sabe".
- Kim y Vasudevan (2017) solo llaman sorpresa a lo primero. Para ellos, `sorprende` está mal definida.
- Además, un alumno con creencias contradictorias "espera" todo, y aquí sale como **insorprendible**. Habría que excluirlo o marcarlo.

### G4 — MEDIA: el valor no responde a la pregunta de la paradoja

El plan ya avisa de que el valor no es la probabilidad de sorpresa. Faltaba decir cuál es:
- **En el equilibrio del plan,** la probabilidad de sorpresa es `1 − (1+c)^-(N−1) · (1 + (N−1)c/(1+c))`. Con cinco días y `c = 1`: 81 %. Con `c = 1/2`: 54 %.
- **La misma fórmula sí mide la sorpresa en otro juego.** Si el profesor solo quiere sorprender y **sortea el día con probabilidades públicas a las que se compromete**, la mínima probabilidad de NO sorprender a un alumno racional es exactamente `(1+c)^-(N−1)`, para `c > 0`. Prueba en papel, sin formalizar:
  - llamo cola de `t` a la probabilidad de que el examen sea `t` o después;
  - el alumno calla el día `t` solo si la probabilidad de `t` no pasa de `c` por la cola siguiente, así que cada noche callada reduce la cola como mucho por un factor `1+c`;
  - cada noche con alarma resta a la cola lo que suma a la no sorpresa;
  - la cola empieza en 1 y el último día posible siempre hay alarma. De ahí sale la cota, y el sorteo óptimo del plan la alcanza (con los empates a favor del profesor).
- Junto con G1, da un enunciado más limpio que el del plan: **sin compromiso, sorpresa 0; con sorteo público, sorpresa `1 − (1+c)^-(N−1)`.** La idea cualitativa es de Geanakoplos. No sé si la fórmula con `c` está en su texto.

### G5 — MEDIA: `Juego.lean` solo despliega definiciones

- `se_puede_cumplir` y `esceptico_siempre` son la hipótesis repetida (`:= h`). El plan ya admite que son casi inmediatos.
- El comentario "el profesor puede cumplir su palabra" dice de más. Solo prueba que hay un día no esperado, y supone que el profesor conoce la regla. No dice que el anuncio sea creíble.
- No contiene el juego: ni costo, ni azar, ni valor.

### G6 — BAJA

- **La prueba por inducción del plan** es correcta pero incompleta: falta comprobar que las probabilidades están entre 0 y 1 y que la continuación óptima no cambia. Hay una prueba directa más corta. El pago depende solo de la probabilidad de alarma de cada noche. Con el sorteo óptimo, todas las noches salvo la última suman 0, así que **cualquier regla gana como mucho `(1+c)^-(N−1)`**.
- **Unicidad:** falla para el profesor si `c = 0` (todo sorteo es óptimo). Para el alumno solo puede valer en las probabilidades por noche, no en la mezcla de reglas.
- **Significado de `c`:** si ser sorprendido cuesta `m` y la falsa alarma `k`, entonces `c = k/(1+m)`. Es un costo relativo.
- **Variante "alumno que no conoce `c`":** es raro que alguien no conozca su propio costo. Tiene más sentido que no lo conozca **el profesor**. La cambio en J1.

---

## J1. Pre-registro de la vía del juego (congelado al hacer commit; solo cambia con enmiendas fechadas)

**Aviso:** al revisar el plan ya vi parte de los resultados. Los marco **[visto]**: tienen prueba en papel o comprobación numérica, pero no Lean. **No cuentan como predicciones acertadas.**

### J1.1 Juego exacto

- `N ≥ 1` días y un solo examen, seguro. Un solo alumno. Costo `c ≥ 0`, conocido por ambos.
- **Regla del alumno:** `f : Fin N → Bool`. `f t = true` es "alarma": actúa como si el examen fuera mañana. Puede usar azar.
- **Estrategia del profesor:** un día, elegido con azar si quiere.
- **Pago del alumno** si el examen es el día `d`: 1 si `f d` es alarma, menos `c` por cada alarma anterior.
- **Sorpresa:** no hay alarma la víspera del examen. Es una sorpresa **de acción**, no de saber, y hay que decirlo cada vez.

### J1.2 Los tres profesores. Hay que informar de los tres

| Juego | Qué quiere el profesor | ¿Se compromete en público? | Resultado esperado |
|---|---|---|---|
| **A** (el del plan) | Lo contrario que el alumno (suma cero) | Da igual | Valor `(1+c)^-(N−1)` **[visto]** |
| **B** | Solo sorprender | No | Sorpresa 0 en todo equilibrio **[visto]** |
| **C** | Solo sorprender | Sí: sorteo con probabilidades públicas | No sorpresa mínima `(1+c)^-(N−1)`, con `c > 0` **[visto]** |

**Regla:** no se puede citar el resultado de A o de C sin decir el de B en el mismo párrafo.

### J1.3 Variantes

- **V1, una sola alarma:** valor `c/((1+c)^N − 1)`, y `1/N` si `c = 0` **[visto, numérico]**.
- **V2, puede no haber examen, sin castigo para el profesor:** valor 0 **[visto]**. Muestra que todo depende de que el examen sea seguro: es la "confianza" de la vía lógica.
- **V3, el profesor no conoce `c`, solo que `c ≥ c₀ > 0`:** *espero* que en el juego C baste sortear como si `c = c₀`, y que garantice una no sorpresa de `(1+c₀)^-(N−1)` como mucho.

### J1.4 J2: qué hay que probar en Lean, para todo `N` y todo `c ≥ 0`

1. **Cota para toda regla:** contra el sorteo óptimo, ninguna regla, con azar o sin él, gana más de `(1+c)^-(N−1)`.
2. **Garantía del alumno:** alarmar la noche `t` con probabilidad `(1+c)^-(N−1−t)` da ese valor sea cual sea el día.
3. **Unicidad,** solo con `c > 0` y en probabilidades por noche.
4. **Juego B y juego C.** Si no entran, se declara y no se usan en el paper como probados.
5. **Sin azar,** la mejor regla garantiza `max(0, 1 − (N−1)c)` **[visto, numérico]**.

### J1.5 J3: cómo se traduce una variante a regla, decidido ahora

- Para cada variante y cada actitud `X` que use (aceptar y medir): `f_X(t) = true` si y solo si, en una víspera `t` sin examen previo, `X_t(E_t)` es verdadero en el modelo testigo de la primera ronda. **Se informan las dos reglas.**
- Si la respuesta cambia entre mundos con la misma historia, la variante **no da una regla**, y se declara.
- Si la actitud es contradictoria en esa víspera, se marca **degenerada** y no cuenta como insorprendible.
- Si hay varios modelos testigo, se usa el de `C1` y se nombra. No se elige otro después de ver el resultado.
- **Predicciones:**
  - F3-MIX: con creencia, alarma solo la última noche; con saber, nunca. **[visto en la definición del modelo]**
  - F3-BS lineal: alarma todas las noches. **[visto en la definición]**
  - F2-Q (`m_F2Q`): nunca alarma. **[visto en la definición]**
  - F1, F4-TOP, F6-KR y F7-RAM: *espero* que alguna no dé regla. No predigo cuál.
  - Resto: sin predicción.
- **Hipótesis principal del puente (H-J3).** *Espero: sí.* Toda variante que da una regla sin azar garantiza como mucho `max(0, 1 − (N−1)c)`, que es menos que el valor del juego A cuando `N ≥ 2` y `c > 0`. **Ninguna noción de saber o creer de tipo sí/no juega de forma óptima; hace falta azar.** Sale casi directa del punto 5 de J1.4, así que no se presenta como profunda.

### J1.6 Éxito y fracaso

- **Éxito:**
  - puntos 1 y 2 de J1.4 en Lean, más los juegos B y C en Lean;
  - y la tabla de las 16 variantes con las dos reglas, incluidas las que no encajan.
- **Éxito parcial:** el juego A en Lean y la tabla con huecos declarados, pero B o C sin probar.
- **Fracaso, que se publica igual:**
  - alguna de las fórmulas falla para algún `N` o `c`;
  - más de la mitad de las variantes no da una regla. Entonces el puente no sirve y se dice;
  - Geanakoplos (1996) u otra fuente ya tiene la fórmula con `c` y el puente. Entonces se cita y queda solo la verificación en Lean.
- **J4, objeción de Levy:** se responde con esta posición, fijada ahora. **Se concede:** el juego no dice qué es saber ni si el anuncio es verdadero en el sentido de Levy. Dice qué puede conseguir el profesor frente a un alumno que actúa. Si J4 encuentra algo mejor, se añade como enmienda.

### J1.7 Prohibido

- Llamar nuevo al juego, a la fórmula o al papel del costo sin citar a Sober (1998), con su nota 6 y su anexo.
- Decir "no hay que elegir una noción de creencia" (ver G2).
- Llamar "probabilidad de sorpresa" al valor del juego A.
- Decir que la paradoja está resuelta o el debate cerrado.

### J1.8 Pendiente antes de J2

1. **Leer completo a Geanakoplos (1996).** Luis puede descargarlo en el navegador: `https://elischolar.library.yale.edu/cowles-discussion-paper-series/1374/`. **Bloquea cualquier afirmación de novedad sobre B y C.**
2. **Leer a Franceschi (2005):** `https://www.erudit.org/fr/revues/philoso/2005-v32-n2-philoso987/011875ar/`. Afecta a la vía lógica (R2.1).
3. **No busqué** en la literatura de juegos de inspección, donde la fórmula podría estar con otro nombre.

### J1.9 Parada

**J1 termina aquí. J2 no empieza hasta que Luis apruebe este pre-registro.**

- **Cierre:** 2026-12-22 (Ecuador). Cuota: no disponible para esta sesión.

---

## J0.6 Los dos artículos pendientes, leídos completos (2026-12-22, después de J1)

Luis pasó los dos PDF. Esto se escribe **después** de congelar J1. No cambio J1; al final propongo una enmienda. Los PDF no se suben al repositorio.

### Geanakoplos (1996): **la fórmula del plan ya está publicada**

Cowles Discussion Paper 1128, 19 pp. numeradas. Comprobé las fórmulas en la imagen de las páginas.

| Lo nuestro | Lo suyo | Dónde |
|---|---|---|
| **Juego A:** valor `(1+c)^-(N−1)` | **Es la misma fórmula.** El verdugo gana además un `ε` cuando no ahorca a quien lo esperaba. La probabilidad de ahorcar a falta de `t` días es `((A−B)/(A−B+ε))^(t−1)` | Prop. 2, pp. 14–16 |
| **Juego B:** sin compromiso, sorpresa 0 | **Está,** con equilibrio único. Y también con un juego corriente donde el examinado hace un esfuerzo que le cuesta | Prop. 1, p. 13; Prop. 3, p. 18 |
| **Juego C:** el sorteo público devuelve la sorpresa | **La idea está,** con el sorteo óptimo para su medida y el consejo práctico de sacar bolas de una urna a la vista de todos | §5.1, p. 12; §7, pp. 18–19 |

**Por qué el juego A es el mismo cálculo:**
- Con `c = ε/(A−B)`, su probabilidad es `(1+c)^-(t−1)` y su pago normalizado es `1 − (1+c)^-(N−1)`.
- En el juego A, "1 menos el pago del alumno" es "sorpresa más `c` por cada falsa alarma". Son sus pagos con `A = 1` y `B = 0`.
- Su probabilidad de ahorcar coincide con la probabilidad de **alarma** óptima de nuestro alumno.
- Comprobado con fracciones exactas en `ronda2/j0_geanakoplos.py`.

**Diferencias reales:**
- Él exige `0 < ε < min(A−B, B)`, o sea `c < 1`. El plan incluye `c ≥ 1` y `c = 0`.
- En su juego el prisionero no actúa: tiene creencias, y son correctas. En el nuestro el alumno elige y el resultado cubre toda regla.
- Por eso el sorteo del profesor es otro: en nuestro juego A la probabilidad de examen cada día es siempre `c/(1+c)`.
- En su §5.1 la sorpresa es gradual (1 menos la probabilidad que el prisionero le daba). La fórmula de nuestro juego C, con un alumno que alarma o no alarma, **no está en su texto**. No he buscado si está en otro sitio.

**Confirma G1.** Él mismo dice que la sorpresa vuelve si el verdugo disfruta un poco de las falsas alarmas (§5.3, p. 14). Es justo el supuesto que el plan no declaraba.

**No tiene puente con la lógica.** Dice que lo suyo no depende de la ambigüedad ni de la autorreferencia de la sentencia (pp. 2–3).

### Franceschi (2005)

*Philosophiques* 32(2): 399–421. Leído completo, en francés. No usa teoría de juegos ni probabilidades de un sorteo.

**Es un antecedente de la dicotomía de R2.1, anterior a Dietzfelbinger:**
- **Si se puede dudar de que haya examen,** todos los días, incluido el último, pueden sorprender (matriz D7, p. 407). Ahí aplica a Quine.
- **Si el examen es seguro,** el último día no puede sorprender y los demás sí (matriz D10, pp. 409–410).
- **Lo que no hace:** no lo demuestra ni lo enuncia como dicotomía. Además, en su primer caso la sorpresa también puede **fallar** cualquier día, así que no es la "sorpresa gratis" de R2.

**Y hay un antecedente todavía más viejo: Hall (1999, pp. 659–660),** citado por Franceschi en la p. 411. Si el examen es seguro, el problema de `n` días se convierte en el de `n−1`. No leí a Hall directamente.

### Correcciones a lo que escribí antes

1. **J0.3:** dije que la pareja relevante era "conjunta contra disjunta". **Está mal.** Los dos casos parecidos a R2.1 están **dentro** de la estructura conjunta (rectangular y triangular). "Conjunta" solo pide que haya al menos un día en que quepan sorpresa y no sorpresa (p. 405). El error venía de usar un resumen automático.
2. **J0.1:** dije que la fórmula "es una generalización directa de Sober". **Se queda corto:** la fórmula general está en Geanakoplos, dos años antes que Sober.
3. **R2.1:** a la lista de antecedentes hay que añadir a Franceschi (pp. 407–410) y, a través de él, a Hall.

### Qué cambia en J1

- El criterio de fracaso de J1.6 pedía "la fórmula con `c` **y** el puente". Se cumple **la primera mitad**. No fuerzo la lectura: lo decide Luis.
- **Ya no se puede presentar como propio** nada de los juegos A y B, ni la idea del C.
- **Lo que queda por aportar:**
  1. el puente con las 16 variantes (J3);
  2. la verificación en Lean, para toda regla del alumno;
  3. quizá la fórmula del juego C con alumno que alarma o no alarma, si no aparece en otra parte.

### Enmienda 3 (propuesta; la decide Luis)

1. Citar a Geanakoplos (1996, Prop. 1–3) como fuente de los juegos A y B y de la idea del C, y añadirlo a J1.7.
2. J2 se presenta como **verificación en Lean de resultados conocidos**, no como hallazgo.
3. El peso pasa a J3. **Si J3 fracasa según J1.6, la vía del juego se cierra** y queda como una sección corta del paper, sin paper propio.
4. Antes de J2, una búsqueda corta en juegos de inspección para la fórmula del juego C.

**Hora:** 2026-12-22, noche (Ecuador). Cuota: no disponible. **J2 sigue sin empezar.**

### Aprobación de Luis (2026-12-22, 22:45, Ecuador)

**Luis aprueba el pre-registro J1 con la Enmienda 3 y un cambio de orden: J3 va antes que J2.** J2 no se empieza en esta sesión. Las reglas de J1.5 y J1.6 quedan como están.

---

## J3. El puente con la lógica

### J3.0 Cómo aplico J1.5 (escrito antes de probar nada en Lean)

J1.5 no cambia. Esto solo dice qué es `X_t(E_t)` en cada formalización de la primera ronda. **Aviso:** ya había leído las definiciones de los modelos al escribirlo, así que en los casos fáciles intuyo el resultado. Lo fijo igual para que no se pueda ajustar después.

1. **Medir** es la actitud que aparece dentro de la cláusula de sorpresa del anuncio, tal como está en Lean. **Aceptar** es la actitud del alumno una vez aceptado el anuncio. Si son el mismo operador en el mismo modelo, las dos reglas coinciden y se dice.
2. **Modelos con vísperas** (F2-Q, F2-B, F3-WS, F3-BS, F3-MIX, F5-KK): `X_t(E_t)` es `K_t(E_t)` o `B_t(E_t)`, sin más.
3. **Formalizaciones sin vísperas:** se usa la fórmula de víspera que la propia variante escribe en su anuncio. No invento ninguna.
   - F1-HM. Medir: `Pr((I1' ∧ no antes de t) → E_t)`. Aceptar: `Pr(((I1' ∧ I4') ∧ no antes de t) → E_t)`.
   - F1-FB: `Pr((S ∧ no antes de t) → E_t)`, o como la escriba `rhs_FB`.
   - F1-KM-D3, dos días: `K_dom(D3 → M)` y `K_lun(D3 → T)`.
   - F6-KR. Aceptar: `Pr_{T,S}(no antes de t → E_t)`. Medir: esa misma fórmula **y** no demostrar otro día, que es la cláusula revisada.
   - F6-DZ: `□(el examen es, como tarde, el día t)`, que es lo que niega `σ`.
   - F4-PAL. Medir: `K` antes de actualizar. Aceptar: `K` después de actualizar.
   - F2-C, dos días: `K_a(P1)` y `K_b(P2)`.
   - F7-RAM, tres días: `K p_t` después de anunciar que no fue antes.
4. **Sin días o sin vísperas en absoluto:** si el testigo de C1 no tiene ninguna fórmula `E_t` ni actitud de víspera, la variante **no da regla**.
5. **C1 sin modelo** (F1-KM y F1-FB, donde el anuncio se refuta): si la teoría demuestra `X_t(E_t)`, la respuesta vale en todos sus modelos y se usa. Si demuestra también que la actitud es contradictoria, se marca **degenerada**.
6. **"Mundos con la misma historia"** son **todos** los del modelo en los que no hubo examen antes de `t`, no solo los accesibles.
7. **Recuento para J1.6:** una variante cuenta como "no da regla" si falla **cualquiera** de sus dos actitudes. Las degeneradas se cuentan aparte, y también digo qué pasaría si se sumaran.

#### Corrección a J3.0 (2026-12-22, 22:53, Ecuador, antes de probar esas celdas)

El punto 5 de J3.0 iba más allá de J1.5. J1.5 pide que `X_t(E_t)` sea verdadero **en el modelo testigo**. F1-KM-D3, F1-KM-D5 y F1-FB no tienen modelo testigo en C1: el anuncio se refuta. Al pie de la letra, **no dan regla**, y así van en la tabla principal. Lo que la teoría demuestra sin modelo se informa aparte, como dato, y no cuenta como regla.

F3-BS también tiene C1 = "FALLO POR DISEÑO", pero su celda C1 sí nombra un modelo (`m_BS_lineal`), y J1.5 lo fija por su nombre en las predicciones. Se usa ese.

### J3.1 ¿Existe ya la fórmula del juego C? (2026-12-22, 22:54, Ecuador)

**No la encontramos.** Fueron 6 búsquedas web, así que esto no prueba que no exista.

| Fuente | Qué hay | Por qué no es C | Lectura |
|---|---|---|---|
| Geanakoplos (1996), §5.1 y §7 | La idea del compromiso del profesor, y la fórmula A en otra forma (Prop. 2) | No da el valor de C para un alumno que alarma o no | Leído |
| von Stengel, *Recursive Inspection Games* (arXiv:1412.0129) | Inspector que se compromete en público con una lotería (idea de Maschler, 1966) | Quien es inspeccionado actúa como mucho una vez, sin costo por noche de alarma. Con una inspección el valor es −(n−1)/(n+b), que no es geométrico | Leído §2 y §5 |
| Avenhaus, von Stengel y Zamir, *Inspection Games*, §4.2 (teorema 4.3, sobre Diamond, 1982) | Juego de tiempo continuo con valor 1/e | El pago es el tiempo hasta detectar. Coincide con el límite de (1+c)^-(N−1) cuando c = 1/(N−1), pero el juego es otro | Leído §4.2; el resto, por palabras clave |
| Derman (1961), vía la misma reseña | Costo por inspección | Calendario determinista, no una lotería | Solo por la reseña |
| Ball y Knoepfle (arXiv:2304.01385); Lazear (2006); *Midterm Review* (arXiv:2609.07871, §6.3) | Compromiso con fechas al azar | Se maximiza el esfuerzo del agente, no la sorpresa | Solo resúmenes de búsqueda |

No leímos los originales de Maschler (1966), Diamond (1982) ni Derman (1961). La **familia** (compromiso público con una lotería de inspección) es conocida desde Maschler y hay que citarla.

### J3.2 Tabla de las 16 variantes

Reglas: J1.5, con J3.0 y su corrección. **P** = `ronda2/Puente.lean`, **P2** = `ronda2/Puente2.lean`. "Última" = alarma solo la víspera del último día.

| Variante | Modelo testigo (C1) | Aceptar | Medir | Teorema de Lean |
|---|---|---|---|---|
| F1-KM-D3 | ninguno | **no da regla** | **no da regla** | `Familia1.F1KM_refuta_D3` |
| F1-KM-D5 | ninguno | **no da regla** | **no da regla** | `Familia1.F1KM_D5_inconsistente` |
| F1-FB | ninguno | **no da regla** | **no da regla** | `Familia1.F1FB_H1b_minimo` |
| F1-HM (N ≥ 2) | `evalHM` con I4' | dos últimas; la última, **degenerada** | última | P2 `F1HM_aceptar`, `F1HM_medir_ultima` |
| F2-Q | `m_F2Q` | nunca | nunca | P `F2Q_nunca` |
| F2-B (N ≥ 2) | `m_semana` | nunca | nunca | P `semana_nunca` |
| F2-C (N = 2) | `m_chow_fuerte` | nunca | nunca | P2 `F2C_nunca` |
| F3-WS (N ≥ 2) | `m_semana` | nunca | nunca | P `semana_nunca` |
| F3-BS | `m_BS_lineal` | todas | todas | P `F3BS_siempre` |
| F3-MIX | `m_F3KB_dos_niveles` | última (creer) | nunca (saber) | P `F3MIX_aceptar_ultima`, `F3MIX_medir_nunca` |
| F4-PAL (N ≥ 2) | `X_inicial` y su actualización | dos últimas; la última, **degenerada** | última | P `F4PAL_aceptar`, `F4PAL_medir_ultima` |
| F4-TOP | espacios sin días | **no da regla** | **no da regla** | sin teorema: el testigo no tiene días ni vísperas |
| F5-KK (N ≥ 3) | `m_margen` | última | última | P `F5KK_ultima` |
| F6-KR (N ≥ 2) | `V_KR_bloqueo` | **no da regla** | nunca | P2 `F6KR_aceptar_sin_regla`, `F6KR_medir_nunca` |
| F6-DZ | `m_S5_R` | nunca | nunca | P2 `F6DZ_nunca`, `F6DZ_nunca'` |
| F7-RAM (N = 3) | `M_SEP3` | última | última | P2 `F7RAM_aceptar_ultima`, `F7RAM_medir_ultima` |

**Notas.**

- Donde aceptar y medir usan el mismo operador en el mismo modelo, las dos reglas coinciden por construcción. Eso no es un hallazgo.
- F6-KR: en la víspera 0 hay dos mundos con la misma historia, y uno da la alarma y el otro no. Además, la actitud es contradictoria en uno de los dos (`F6KR_absurda_mixta`).
- F7-RAM: el anuncio no elimina ningún nodo del modelo (`F7RAM_anuncio_no_elimina`), por eso aceptar no cambia nada.
- F3-BS: su C1 es "FALLO POR DISEÑO". Se usa el modelo que J1.5 nombra, pero en él el anuncio no se puede aceptar.
- La tabla describe **un modelo por variante**, no la variante entera. Otro modelo de la misma variante podría dar otra regla.

**Dato aparte: qué demuestra la teoría donde no hay modelo.** No cuenta como regla.

- F1-KM-D3: con B1–B4 demuestra la actitud en las dos vísperas (`F1KMD3_teoria`).
- F1-FB: la demuestra todas las noches, y también que es contradictoria (`F1FB_teoria`).
- F1-KM-D5: es inconsistente y lo demuestra todo (`F1KMD5_teoria`).

**Predicciones de J1.5:** las tres marcadas como vistas (F3-MIX, F3-BS, F2-Q) se cumplen, pero ya se habían visto. También se cumple que alguna de F1, F4-TOP, F6-KR y F7-RAM no diera regla: fallan tres de F1, F4-TOP y F6-KR. F7-RAM sí da regla.

### J3.3 Hipótesis H-J3: se cumple

`ronda2/HJ3.lean`, para todo N y en todo cuerpo ordenado (incluye los reales):

- `garantia_regla_fija`: con c ≥ 0, toda regla sin azar tiene algún día en que gana como mucho 0 o como mucho 1 − (N−1)c.
- `HJ3`: con N ≥ 2 y c > 0, toda regla sin azar tiene algún día en que gana **menos** que (1+c)^-(N−1).

Comprobación independiente por fuerza bruta (`j3_reglas_fijas.py`): 70 casos, N de 1 a 10 y siete valores de c, con todas las reglas posibles. El máximo es exactamente max(0, 1 − (N−1)c).

**Límites, sin adornos.**

1. H-J3 vale para **cualquier** regla sin azar. No usa nada propio de las 16 variantes, así que es un hecho sencillo sobre el juego y no sobre la lógica epistémica.
2. Que (1+c)^-(N−1) sea **el valor del juego A** no está probado en Lean. Es J2. En otra forma ya está en Geanakoplos (1996, Prop. 2), y el papel del costo, en Sober (1998). En el juego B, donde el profesor solo quiere sorprender y no se compromete, la sorpresa en equilibrio es 0 (también en Geanakoplos, Prop. 1 y 3).
3. Con N = 1 o c = 0 la desigualdad no es estricta: avisar siempre es óptimo.
4. Las noches degeneradas no afectan: la cota vale se cuenten o no como alarma.

### J3.4 Veredicto según J1.6

**Criterios de fracaso: no se cumple ninguno.**

- *Más de la mitad sin regla:* no. Son **5 de 16**. En la cuenta más adversa, que suma F3-BS (anuncio inaceptable) y las dos variantes con una noche degenerada, son **8 de 16**: justo la mitad, sin pasarla. El margen en ese caso es cero, y se dice.
- *Alguna fórmula falla:* no ha fallado ninguna, pero las de A, B y C aún no se han probado en Lean.
- *Otra fuente ya tiene la fórmula con c y el puente:* la fórmula A sí existe (Geanakoplos). El puente con la lógica no lo encontramos en lo que leímos.

**Etiqueta: todavía ninguna.** "Éxito" y "éxito parcial" exigen el juego A en Lean, que es J2 y no se ha empezado. La parte de J3 está completa: la tabla tiene las 16 filas, con sus huecos declarados. Llamarlo ya "éxito parcial" sería estirar la regla.

---

## Aprobación de Luis (2026-12-22, 23:09, Ecuador)

Luis aprueba J3 (commit `ae230d92`) y pide seguir sin parar entre fases: 1 (J2 en Lean), 2 (J4, objeciones), 3 (GitHub y sabotajes), 4 (etiqueta según J1.6), 5 (paper v2 en español e inglés) y 6 (guía para Gemini). El pre-registro no cambia. Sin Composio, sin tocar main, sin publicar y sin reservar DOI.

**Fase 1, inicio:** 23:09.

## J2. Los juegos en Lean, para todo N

Archivo `ronda2/JuegoValor.lean`: sin `sorry`, solo `propext`, `Classical.choice` y `Quot.sound`. Vale en todo cuerpo ordenado, así que incluye los reales. **Salieron los cinco puntos de J1.4.**

| J1.4 | Teorema | Qué dice |
|---|---|---|
| azar | `mezcla_por_noche`, `mezcla_es_regla` | Toda mezcla finita de reglas sin azar equivale a una probabilidad por noche |
| 1 | `punto1` | Contra el sorteo óptimo ninguna regla gana más de (1+c)^-(N−1) |
| 2 | `punto2` | La regla (1+c)^-(N−1−t) gana eso sea cual sea el día |
| 1 y 2 | `valor_juego_A` | Valor del juego A, N ≥ 1 y c ≥ 0 |
| 3 | `punto3_alumno`, `punto3_profesor` | Con c > 0, las dos estrategias óptimas son únicas |
| 4, B | `juegoB`, `juegoB_existe` | En todo equilibrio de Nash el alumno avisa siempre y la sorpresa es 0. El equilibrio existe |
| 4, C | `juegoC_cota`, `juegoC_alcanza`, `juegoC_infimo` | Con compromiso público la no sorpresa no baja de (1+c)^-(N−1); se alcanza si el alumno calla cuando le da igual, y con c > 0 nos acercamos cuanto queramos sin depender de empates |
| 5 | `punto5_alcanza`, `punto5_cota` | Sin azar, lo mejor es max(0, 1 − (N−1)c) |
| V3 | `juegoC_sin_empates` | Sorteando como si el costo fuera c₀, la no sorpresa es exactamente (1+c₀)^-(N−1) si el costo real es mayor |
| V2 | `variante_V2` | Si puede no haber examen, el valor es 0 |

**Matices que J1 no decía:**

- En C, el valor es un **ínfimo**. Con el sorteo óptimo exacto el alumno queda indiferente, y si en los empates avisa, la no sorpresa sube a 1. Hay que sortear como si el costo fuera un poco menor.
- La predicción de V3 (c ≥ c₀) se cumple con c > c₀. Con c = c₀ exacto depende de los empates.
- V1 (una sola alarma) sigue siendo solo numérica.

Comprobación independiente con fracciones exactas: `j2_comprobaciones.py`.

**Fase 1, cierre:** 2026-12-22, 23:23.

## J4. Objeciones y contraejemplos a lo nuestro

**Fase 2, inicio:** 23:30 aprox. (Ecuador). Los teoremas de esta sección **no estaban pre-registrados**: son exploratorios.

### J4.1 Qué se pierde al cambiar "saber" por "actuar"

1. **La justificación.** En F3-MIX, la última noche el alumno avisa y sin embargo no sabe (`avisa_sin_saber`). El juego dice "no lo sorprendió". Quien mide con saber dice "sí".
2. **Si aceptó el anuncio o no.** Dos modelos dan la misma regla, "nunca avisa". En uno el alumno sabe el anuncio al empezar y en el otro no (`misma_regla_distinta_aceptacion`). El juego no los distingue, y esa diferencia es media paradoja.
3. **La coherencia.** Un alumno con creencias contradictorias "avisa" siempre y sale como insorprendible. Por eso J1.5 marca las noches degeneradas.
4. **Si el anuncio es verdadero.** El juego supone un examen seguro. No dice por qué el alumno debería creerlo.

**Lo que se conserva, en una sola dirección:** si el alumno avisa cuando *cree*, toda sorpresa de acción es también sorpresa de saber (`accion_implica_saber`). Al revés no.

### J4.2 Qué diría Levy (2009)

- **Su objeción:** la sorpresa es falta de *conocimiento*, es decir, de creencia justificada y verdadera (p. 132). "Neither mere expectation nor (psychological) certainty" basta. Un alumno que avisa todas las noches por prudencia no sabe nada, y para Levy el examen lo sorprende igual.
- **Se concede.** Con la posición fijada en J1.6: el juego no dice qué es saber.
- **Y afecta a nuestros teoremas:** si solo cuentan los avisos justificados, la no sorpresa baja (`levy_baja`). Si la última noche no hay justificación, que es justo lo que Levy sostiene (p. 149), un alumno que avisa siempre es sorprendido con seguridad por un examen el último día (`levy_ultimo_dia`). **Ni la sorpresa 0 del juego B ni la cota del C valen para la sorpresa de Levy.**
- **Lo que queda en pie:** los resultados valen para la sorpresa de acción. Mourmans (2017, p. 3) ya había publicado la misma objeción contra Sober.

### J4.3 Contraejemplos buscados

| Teorema | Hipótesis que se quita | Qué pasa | Prueba |
|---|---|---|---|
| Valor de A | c ≥ 0 | **Falso.** Con c = −1/2 y 2 días nadie garantiza el valor | `costo_negativo_falla` |
| Valor de A | el mismo costo cada noche | La fórmula cambia: es el producto de 1/(1+c_t). La estructura se mantiene | numérico, 200 casos |
| Valor de A | examen seguro | Valor 0 | `variante_V2` |
| Unicidad del profesor | c > 0 | **Falsa** con c = 0: todo sorteo es óptimo | `costo_cero_no_unico` |
| Juego B | **que haya un último día** | **Falso.** Con días sin fin, hay un sorteo con el que avisar siempre hace perder: el alumno no avisa y la sorpresa es total | `sin_ultimo_dia` |
| Juego C | empates a favor | Con el sorteo óptimo exacto, la no sorpresa puede ser 1. Hay que apartarse un poco | `juegoC_infimo`, numérico |
| H-J3 | respuesta sí/no | **La lectura "hace falta azar" era demasiado fuerte.** Un alumno que responde con *grados* fijos, sin sortear nada, gana el valor entero: su pago es el mismo que el de `punto2` | `punto2` leído con grados |
| Puente (J3) | un modelo por variante | Otro modelo S5 da otra regla: `X_inicial` avisa la última noche y `m_F2Q` nunca | `F4PAL_medir_ultima`, `F2Q_nunca` |

**Corrección a J1.5.** Allí decía: "Ninguna noción de saber o creer de tipo sí/no juega de forma óptima; hace falta azar". Queda así: *ninguna actitud de tipo sí/no, usada como regla fija, es óptima; hace falta azar **o grados de confianza***. La hipótesis H-J3 en sí no cambia.

**El valor de A no es la probabilidad de sorpresa.** Ahora está en Lean (`noSorpresa_en_A`): con las estrategias óptimas la no sorpresa es (1+c)^-N·(1+Nc). Con 5 días y c = 1, la sorpresa es 81 %; "1 menos el valor" daría 94 %, y sería un error.

### J4.4 Balance

- Ningún teorema cayó dentro de sus hipótesis.
- Cayó una **frase** (la del azar) y se acotaron dos lecturas: B depende de que haya un último día, y nada de esto responde a Levy.
- El último día finito es la misma pieza que hace funcionar el argumento de los alumnos. **El juego B no disuelve la paradoja: la reproduce.**

**Fase 2, cierre:** 2026-12-22, 23:25.

**Fase 3, inicio:** 23:25.

## Fase 3. GitHub verifica la ronda 2

- **Qué se añadió:** una cuarta parte, `ronda2`, al trabajo `filosofia-examen-sorpresa.yml` (4 máquinas como mucho). Usa `scripts/verificar_ronda2.py`, que:
  - compila los 10 archivos de `ronda2/`;
  - pide los axiomas de **todos** los teoremas y solo admite `propext`, `Classical.choice` y `Quot.sound`;
  - prohíbe `sorry`, `axiom`, `native_decide` y otros atajos;
  - compara cada enunciado **y cada definición** con `ronda2/enunciados.txt`.
- También corre las seis comprobaciones numéricas y los sabotajes.
- **Resultado:** corrida `51247112290`, 4 de 4 en verde. **143 teoremas en 10 archivos.**

**Cinco sabotajes** (`scripts/sabotajes_ronda2.py`, en local y en GitHub):

| Sabotaje | ¿Se detecta? | Con qué |
|---|---|---|
| S1. Prueba de `punto1` cambiada por `sorry` | Sí | palabra prohibida y `sorryAx` |
| S2. Axioma falso usado en `HJ3` | Sí | palabra prohibida y lista de axiomas |
| S3. `juegoB` debilitado ("= 1" pasa a "≤ 1"); compila | Sí | huella de enunciados |
| S4. Definición de `deDZ` cambiada; todas las pruebas siguen compilando | Sí | huella de definiciones |
| S5. Casilla falsa en la tabla del diario | **No** | nada: la máquina no lee la prosa |

**Lo que el verificador no cubre:** el texto del diario y del paper, y que un enunciado diga lo que creemos. Además, quien cambie un enunciado puede regenerar `enunciados.txt`; eso solo se ve en el historial de git.

**Aviso ajeno a esta fase:** la parte de Isabelle falló una vez (corrida `51239463415`, "Nitpick no reportó contramodelo") y pasó en las siguientes sin cambios. Parece depender del tiempo de la máquina. No lo he investigado.

**Fase 3, cierre:** 2026-12-22, 23:29.

## Fase 4. Etiqueta final según J1.6

| Condición de J1.6 para "éxito" | ¿Se cumple? |
|---|---|
| Puntos 1 y 2 de J1.4 en Lean | **Sí:** `punto1`, `punto2`, `valor_juego_A` |
| Juegos B y C en Lean | **Sí:** `juegoB`, `juegoB_existe`, `juegoC_cota`, `juegoC_alcanza`, `juegoC_infimo` |
| Tabla de las 16 variantes con las dos reglas, incluidas las que no encajan | **Sí:** J3.2 |

| Condición de fracaso | ¿Se cumple? |
|---|---|
| Alguna fórmula falla para algún N o c | **No** dentro de lo pre-registrado (N ≥ 1, c ≥ 0). La del C es un ínfimo, y depende de los empates si se exige alcanzarla |
| Más de la mitad de las variantes no da regla | **No:** 5 de 16. En la cuenta más adversa, 8 de 16, justo la mitad |
| Otra fuente ya tiene la fórmula con c **y** el puente | **No encontrado.** La primera mitad sí se cumple: Geanakoplos (1996) tiene la fórmula de A |

### **Etiqueta: ÉXITO, según la letra de J1.6.**

**Lo que esa etiqueta NO significa**, para no estirarla:

1. **No es un descubrimiento.** Los juegos A y B son de Geanakoplos; el papel del costo, de Sober. La Enmienda 3 ya decía que J2 es verificación de resultados conocidos.
2. **El puente es débil.** H-J3 vale para cualquier regla sí/no y no usa las 16 variantes. La tabla describe un modelo por variante.
3. **Una frase de J1.5 cayó** en J4: no hace falta azar si se admiten grados de confianza.
4. **No toca a Levy** ni resuelve la paradoja. La sorpresa medida es de acción.
5. **Falta la auditoría externa.** Todo esto lo hizo la misma familia de modelos.
6. **La vía lógica sigue como estaba:** éxito parcial (R2.5 y Enmienda 2). Esta etiqueta es solo de la vía del juego.

**Fase 4, cierre:** 2026-12-22, 23:29.

**Fase 5, inicio:** 23:29.

## Fase 5. Versión 2 del paper

- **Archivos:** `paper/main_v2_es.tex` y `paper/main_v2.tex`. PDF: `Campozano_2026_Examen_Sorpresa_v2_ES.pdf` y `Campozano_2026_Surprise_Exam_v2_EN.pdf`. **14 páginas cada uno.** Los de la v1 no se tocaron.
- **Añadido:** §3.5 marco estándar, §3.6 juego, §3.7 puente, §3.8 objeciones, §5 cambios respecto a la v1, y los límites de lo añadido.
- **Corregido:** la cita de Marcoci (releí la p. 51 y la p. 53: la frase de la p. 51 habla de una fórmula concreta y él mismo la llama conclusión débil), "no encontramos ningún autor" y el papel de KK.
- **Recortado para caber en 14 páginas,** sin tocar letra ni márgenes: la tabla de sensibilidad de los pares incomparables, el detalle de las siete desviaciones y unas frases menores. Todo sigue en la v1.
- **DOI:** pendiente. **Auditoría externa de esta ronda:** pendiente.
- **Revisión:** todas las páginas miradas como imagen, en los dos idiomas. `scripts/verificar_paper_v2.py` comprueba que existan los 162 códigos citados, las 46 referencias, que la matriz sea la de la v1, la paridad entre idiomas y las páginas. **No comprueba que la prosa sea cierta.**
- **Sin leer directamente:** Hall (1999), Maschler (1966) y Quine (1953). Leídos en parte: Kim y Vasudevan, Mourmans y Nowik. El paper lo dice.

**Fase 5, cierre:** 2026-12-22, 23:36.

**Fase 6, inicio:** 23:36.

Sin último día, el papel del teorema (corrige J4.3): `sin_ultimo_dia` prueba que existe un sorteo contra el que avisar cualquier noche pierde. Que eso forme un equilibrio con sorpresa total es un argumento **en papel**: el alumno calla porque todo aviso pierde, y el profesor ya sorprende siempre y no puede mejorar. El paper ahora lo dice.

## Fase 6. Guía para la auditoría externa

`ronda2/GUIA-AUDITORIA-GEMINI.md`: 13 afirmaciones con su teorema, cómo reproducir, 12 puntos débiles, de quién es cada idea y 15 preguntas.

**Fase 6, cierre:** 2026-12-22, 23:37.

## Estado al cerrar la ronda 2

- **Vía lógica:** éxito parcial (R2.5, Enmienda 2). **Vía del juego:** éxito según la letra de J1.6, con los seis avisos de la fase 4.
- **Pendiente:** auditoría de Gemini Helium, decisión de Luis, DOI de la v2 y V1 (una sola alarma) en Lean.
- No se tocó main, no se publicó nada, no se reservó DOI y no se usó Composio.

## Publicación (2026-12-23)

Auditoría de Gemini Helium recibida (`review/gemini_ronda2.md`) y respondida (`review/respuesta_gemini_ronda2.md`). Luis Campozano aprobó publicar. Versión 2 con DOI 10.5281/zenodo.25568583, 15 páginas por idioma. CI 51345653102, 4/4 en verde.

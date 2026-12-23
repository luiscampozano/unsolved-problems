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

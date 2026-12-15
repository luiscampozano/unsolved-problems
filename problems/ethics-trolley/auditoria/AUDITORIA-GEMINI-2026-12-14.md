# Auditoría independiente: problema del tranvía (`problems/ethics-trolley/`)

**Auditor:** Gemini Hydrogen  
**Repositorio auditado:** `https://github.com/luiscampozano/unsolved-problems` (`problems/ethics-trolley/` y `journal/2026-12-14-etica-tranvia.md`, commit `9c007b3d`)  
**Autor del proyecto:** Ing. Luis Campozano, MBA (ORCID 0009-0008-4424-9090); formalización inicial por Claude (Anthropic)  
**Fecha de auditoría:** 2026-12-14

---

## 1. Resumen ejecutivo

La formalización de `problems/ethics-trolley/` es técnicamente sólida en su núcleo lógico-computacional: las codificaciones en Python y Z3 coinciden con 0 desacuerdos sobre las 32 lecturas, todos los hallazgos cuantitativos de `resultados/f3_mapa.md` y `resultados/f5_sensibilidad.md` se verifican exactamente, y el pre-registro en `git log` (§11 y §13) se congeló antes de los cálculos correspondientes sin ediciones posteriores.

Sin embargo, la auditoría de fidelidad frente a las fuentes primarias y secundarias abiertas detecta **cinco puntos críticos** que deben corregirse o matizarse antes de redactar el paper:
1. **`DESVIO` (Thomson 1985)** deja indecisos (`—`) los casos con `nueva = true` y `vulnera = false` (`desprendimiento`, `plataforma`), cuando Thomson (1985, p. 1408) prohíbe matar si no se desvía una amenaza existente (*"rights trump utilities"*).
2. **`FUERZA` (Greene et al. 2009)** se codifica como `fuerza → F`, omitiendo que el hallazgo empírico de Greene et al. (2009, pp. 364–365) es una **interacción** (`fuerza personal × intención`), sin efecto principal aislado de la fuerza personal.
3. **`DTE` y `PPH` (Kamm)** y **`NOIMPONER` (Thomson 2008)** provienen de fuentes secundarias (`[SEC]`) y presentan simplificaciones relevantes (en particular, `dispuesto = false` en los 12 casos no distingue `tresOpciones`, y `cadenaOK` colapsa `−(?)` de `puente` en `·` fijo).
4. **Explicación de por qué todos los MUS son pares (§12):** el diario atribuye esto únicamente a que cada restricción opera caso por caso, omitiendo que `I-orden` sí acopla tres casos (`puente`, `lazo`, `desvio`) y no forma tríadas por una razón estructural adicional.
5. **Reproducibilidad en Lean 4:** no pudo ejecutarse en este entorno por ausencia de `lake`/`elan` (aunque se verificó la generación determinista de `Mapa.lean` y sus 117 teoremas sin `sorry`).

---

## 2. Reproducibilidad (`./reproducir.sh`)

En el entorno de auditoría no están instalados `lake` ni `lean` (ni el espacio en disco permite descargar la toolchain de Lean + Mathlib), por lo que **no se pudo ejecutar la compilación de Lean 4 (`lake build` y `#print axioms`)**. Se ejecutaron todos los componentes de Python y Z3 (`z3-solver` 5.5.0):

| Paso de `reproducir.sh` | Estado | Resultado observado |
|---|---|---|
| `python3 z3/f3_mapa.py` | ✅ OK | 32/32 lecturas procesadas; `Desacuerdos Python/Z3: 0` |
| `python3 z3/f3b_implica.py` | ✅ OK | `Desacuerdos Python/Z3 (implicación): 0` |
| `python3 z3/f3c_informe.py` | ✅ OK | `ok`; `resultados/f3_mapa.md` coincide con el versionado |
| `python3 z3/gen_lean.py` | ✅ OK | `113 teoremas generados` (+ 4 teoremas base = 117 en `Mapa.lean` y `teoremas.txt`); `git diff --quiet -- lean/Tranvia/Mapa.lean` sin diferencias |
| `python3 z3/f5_sensibilidad.py` | ⚠️ Timeout (>10 min) | El script original en Python puro excedió el límite de 10 min de la VM. Se verificó mediante una réplica exacta optimizada por casos (1.00 s): reproduce las 8 filas de `resultados/f5_sensibilidad.md` |
| `lake build` + `#print axioms` | ⏸️ No ejecutado | Lean 4 / `lake` no disponible en la VM. Inspección estática: `lean/Tranvia/Mapa.lean` contiene 117 declaraciones `theorem` y 0 ocurrencias de `sorry` |

---

## 3. Auditoría de fidelidad (`textos/fichas.md` frente a las fuentes abiertas)

Se contrastaron las celdas de `textos/fichas.md` contra las fuentes primarias abiertas descargadas y leídas: **Foot (1967)** (`foot.pdf`), **Thomson (1985)** (Yale OpenYLS PDF, pp. 1395–1415), **Bruers y Braeckman (2014)** (*Philosophia* 42: 251–269), **Hauser et al. (2007)** (*Mind & Language* 22: 1–21), **Awad et al. (2020)** (*PNAS* 117: 2332–2337, PMC7007553) y **Greene et al. (2009)** (*Cognition* 111: 364–371).

### 3.1 Fidelidad de los principios (10)

| Principio | Calificación | Justificación frente a la fuente citada |
|---|---|---|
| **CONS** | **Fiel** | Modela el consecuencialismo de actos como postura de referencia ("maximizar la utilidad", T85 p. 1403) en casos 1 vs 5: `menos → P`. |
| **DDE** | **Fiel** | Refleja F67 (p. 1–2 del PDF) y BB14 (p. 262): prohíbe el daño buscado como medio (`intencion → F`) y lo permite como efecto secundario (`¬intencion ∧ menos → P`). Omitir la cláusula de proporcionalidad es inocuo aquí porque todos los casos son 1 vs 5. |
| **DDA** | **Fiel** | Recoge la tesis (I) de Foot (F67 pp. 4–5 del PDF; T85 pp. 1395–1396): los deberes negativos (no matar) prevalecen sobre los positivos (salvar), salvo en `conductor` donde no actuar mata a cinco (`altMata`). *(Nota menor de paginación: en la copia PDF de Pitt de F67 el conductor aparece en p. 3, no p. 2.)* |
| **MEDIO** | **Fiel** | Implementa exactamente la prueba contrafáctica de T85 (pp. 1401–1402) y el "mere means account" de BB14 (p. 256): `necesita → F`. |
| **DESVIO** | **Dudoso** | `fichas.md` codifica `(¬nueva ∧ ¬vulnera) → P; vulnera → F`, dejando `nueva ∧ ¬vulnera` (`desprendimiento`, `plataforma`) **indeciso (`—`)**. Sin embargo, en T85 (p. 1408, ejemplo *Hospital'*), cuando el agente no desvía la amenaza existente sino que introduce una nueva amenaza, Thomson afirma explícitamente que *"rights trump utilities"* y que *"killing that person is not permissible"* (`F`). La exención distributiva (pp. 1408–1409) es una excepción estricta, no un permiso abierto. |
| **MISMA** | **Fiel** | Captura fielmente la primera condición del "same threat account" de BB14 (p. 257, citando a Postow 1989): `nueva → F`, aislando la segunda condición (enviar la víctima a la amenaza / derechos) en `vulnera`. |
| **DTE** | **Dudoso** | Basado en fuente secundaria (`BB14` pp. 262–263 `[SEC]`). Convierte una distinción restrictiva de Kamm ("actuar *para que*" vs. "actuar *porque*") en un bicondicional (`paraQue → F; ¬paraQue → P`), ignorando otras restricciones de permisibilidad de Kamm (como el requisito de que el daño no sea un medio causal previo al bien). |
| **PPH** | **Dudoso** | Basado en `BB14` (pp. 259–261), que ya advierte que su esquema de "causal chain" *"should be taken with a grain of salt"* (p. 258). En la Tabla 1 de BB14 (p. 261), `puente` aparece como `−(?)`, mientras `fichas.md` lo fija en `·` (`F`) sin lectura alternativa, y añade 4 celdas `[SUPUESTO]` (`conductor`, `trampilla`, `trasplante`, `tresOpciones`). |
| **NOIMPONER** | **Dudoso** | Basado en apuntes de clase (`K08` `[SEC]`). Dos problemas: (1) fija `dispuesto = ·` en los 12 casos, incluido `tresOpciones`, donde el argumento de Thomson (2008) prohíbe desviar hacia el otro *incluso si* el agente estuviera dispuesto a sacrificarse (pues debería elegir la tercera opción); (2) deja `conductor` (`altMata = ✔`) como indeciso (`—`) en lugar de `P`. |
| **FUERZA** | **Dudoso** | Cita G09 (pp. 364–365) como `fuerza → F`. Sin embargo, Greene et al. (2009) concluyen explícitamente una **interacción** con la intención (*"Experiments 2a and b demonstrate an interaction between personal force and intention, whereby the effect of personal force depends entirely on intention"*, p. 364; sin efecto principal de fuerza personal en Expt. 2a, $p = 0.29$). En los 12 casos actuales coincide con `(fuerza ∧ intencion) → F` porque `puente` y `trasplante` también tienen `intencion = ✔`, pero la regla formalizada no refleja el mecanismo empírico de G09. |

### 3.2 Fidelidad de los rasgos (9) y lecturas (L1–L5)

| Rasgo | Calificación | Justificación |
|---|---|---|
| `altMata` | **Fiel** | Solo `conductor` cumple que no actuar equivale a matar a los cinco (T85 p. 1396). |
| `necesita` | **Fiel** | Coincide con T85 pp. 1401–1402 (`trasplante`, `lazo`, `puente`) y BB14 p. 256 (`lazoPiedra`, `camion`, `plataforma`, `lazoAvalancha` = no). `trampilla` es análogo estructural de `puente`. |
| `intencion` | **Fiel** | Modela el debate real sobre el lazo mediante `L1` (Hauser et al. 2007 p. 8 / BB14 p. 256 vs. Kamm en BB14 p. 260) y sigue BB14 p. 262 para `lazoAvalancha`. |
| `paraQue` | **Dudoso** | Depende de `[SEC]` (BB14 pp. 262–263) y fija `lazoAvalancha = ✔ [SUPUESTO]`; `L5` recoge bien el desacuerdo entre Otsuka/Liao y Kamm (BB14 p. 262). |
| `nueva` | **Fiel** | Coincide con BB14 p. 257 (`desprendimiento`, `plataforma`) y T85 p. 1402 (`trasplante`). |
| `vulnera` | **Fiel** | Recoge T85 pp. 1408–1409 (`puente`, `trasplante`), BB14 pp. 257–258 (el lazo no empuja ni envía a la víctima) y las lecturas `L2` (trampilla) y `L4` (camión). |
| `fuerza` | **Fiel** | G09 p. 365 distingue `puente` (sí) de `trampilla` ("remote footbridge", no); `trasplante = ✔ [SUPUESTO]` es descriptivamente exacto (fuerza muscular directa del cirujano). |
| `cadenaOK` | **Dudoso** | En BB14 p. 261 (Tabla 1), `puente`, `lazo`, `lazoPiedra` y `camion` llevan `−(?)`. `fichas.md` incluye las tres últimas en `L3`, pero fija `puente = ·` sin lectura alternativa y asigna `[SUPUESTO]` a 4 casos ausentes de BB14. |
| `dispuesto` | **Dudoso** | Marcado `[SEC] [SUPUESTO]` como `·` uniforme en los 12 casos; pierde la estructura propia de `tresOpciones` en Thomson (2008). |

---

## 4. Evaluación de posibles «versiones de paja»

1. **Triple efecto (DTE, Kamm 2007):** la versión de `fichas.md` (`paraQue → F; ¬paraQue → P`) **sí es una versión simplificada/débil**. En *Intricate Ethics* (Oxford University Press, 2007, cap. 5, DOI `10.1093/acprof:oso/9780195189698.001.0001`), Kamm introduce la DTE para explicar casos como el *Party Case* y luego la **subsume y reemplaza** por su *Doctrine of Productive Purity (DPP)*, que exige no solo que no se actúe *para que* ocurra el daño, sino restricciones causales y estructurales sobre si el daño es un medio causal previo al bien mayor o un efecto estructural del propio bien.
2. **Daño permisible de Kamm (PPH, 1989/2007):** reducir PPH a una única columna booleana `cadenaOK` tomada de la Tabla 1 de BB14 (p. 261) **es una versión esquemática**. En Kamm (1989, "Harming Some to Save Others", *Philosophical Studies* 57: 227–260) y Kamm (2007, cap. 5, DOI `10.1093/acprof:oso/9780195189698.001.0001`), el PPH/DPP distingue relaciones *causales* de relaciones *no causales o estructurales* ("componente del bien mayor") precisamente para explicar por qué `desprendimiento`, `plataforma` (*Lazy Susan*) y `lazo` serían permisibles mientras `puente` y `trampilla` no lo son.
3. **Quinn (1989):** no está formalizado como principio separado en `fichas.md` (solo se cita en el diario §1.2 bajo `DDE`). La mejor versión de Quinn (1989, "Actions, Intentions, and Consequences: The Doctrine of Double Effect", *Philosophy & Public Affairs* 18(4): 334–351) reemplaza la intención de *dañar* por la **agencia dañina directa** (*direct harmful agency*): está prohibido involucrar intencionalmente a alguien en el propio plan como medio para lograr el bien (incluso si no se busca su muerte, sino solo que su cuerpo detenga el tranvía). Bajo Quinn (1989), `lazo` queda prohibido (`L1 = sí`), separándolo de la lectura de Kamm.
4. **Thomson (2008) (`NOIMPONER`):** no es una versión de paja en sus veredictos sobre los casos estándar (Thomson 2008, "Turning the Trolley", *Philosophy & Public Affairs* 36(4): 359–374, DOI `10.1111/j.1088-4963.2008.00144.x`, efectivamente concluye que el transeúnte **no** puede desviar en `desvio`, `lazo` o `puente`, mientras el `conductor` sí puede girar). Sin embargo, su formulación formal debería distinguir: (a) cuando existe tercera opción de autosacrificio (`tresOpciones`), desviar hacia otro está prohibido *con independencia* de `dispuesto`; y (b) `altMata → P` en `conductor`.

---

## 5. Comprobaciones específicas solicitadas

1. **Los 43 choques mínimos son todos pares, y por qué:**  
   **Verificado.** En los 43 MUS distintos de `f3_mapa.json` (y en las 32 lecturas), el tamaño máximo de un MUS es 2. Sin embargo, la explicación del diario §12 (*"cada principio y cada intuición restringe caso por caso"*) es **incompleta**: `I-orden` (`(P[puente] → P[lazo]) ∧ (P[lazo] → P[desvio])`) acopla tres casos y *podría* generar tríadas MUS si algún principio forzara `puente = P` sin forzar `lazo = P`, o `lazo = P` sin forzar `desvio = P`. No ocurre porque: (i) el único principio que fuerza `puente = P` es `CONS`, que también fuerza `lazo = P` y `desvio = P`; y (ii) todo principio que fuerza `lazo = P` (`CONS`, `DESVIO`, `DDE` con `L1=no`, `DTE` con `L5=no`, `PPH` con `L3=sí`) fuerza también `desvio = P`. Así, `I-orden` es siempre redundante y no aparece en ningún MUS.

2. **`DESVIO` (Thomson 1985) implica las 7 intuiciones en las 32 lecturas:**  
   **Verificado.** En `f3b_implica.json`, `DESVIO` implica las 7 intuiciones en **32/32 lecturas**. *(Advertencia: si se corrigiera `DESVIO` para forzar `F` cuando `nueva = true` según T85 p. 1408, seguiría implicando las 7 intuiciones porque ninguna de las 7 intuiciones recae sobre `desprendimiento`, `plataforma` o `trasplante = P`.)*

3. **Coincidencia `DDE = DTE = PPH` en los 12 casos y dependencia de supuestos (§14):**  
   **Verificado.** En `f3b_implica.json`, `DDE`, `DTE` y `PPH` producen exactamente el mismo vector de veredictos en los 12 casos **únicamente** en las 4 lecturas donde `L1 = no`, `L5 = no` y `L3 = sí`. Como muestra `resultados/f5_sensibilidad.md` (y nuestra verificación optimizada), esta igualdad **se rompe (A5 ❌)** al invertir cualquiera de las 5 celdas `[SUPUESTO]` en `paraQue[lazoAvalancha]` o `cadenaOK[trampilla, trasplante, conductor, tresOpciones]`. El diario §14 presenta correctamente este hallazgo como **condicional y frágil**.

4. **Tabla de «casos cruciales» (§12, hallazgo 5):**  
   **Verificado** exactamente contra `f3b_implica.json` en las 4 lecturas buenas (`L1=no, L5=no, L3=sí`):
   - `lazoAvalancha`: `DESVIO = P`, `DDE=DTE=PPH = F`.
   - `trampilla`: `DESVIO = F` si `L2=sí` / `P` si `L2=no`; `DDE=DTE=PPH = F`.
   - `camion`: `DESVIO = F` si `L4=sí` / `P` si `L4=no`; `DDE=DTE=PPH = P`.
   - `desprendimiento` y `plataforma`: `DESVIO = —` (indeciso bajo la formalización actual); `DDE=DTE=PPH = P`. *(Si `DESVIO` forzara `nueva → F`, estos dos casos pasarían a `F` y también separarían a `DESVIO` del trío.)*

5. **Clasificación de `puente` como intuición «disputada» (11 % frente a 51 %):**  
   **Verificado y metodológicamente coherente con la regla pre-registrada.** En Hauser et al. (2007, p. 7), el 11 % juzgó *moralmente permisible* empujar en `Frank`; en Awad et al. (2020, PMC7007553), el promedio por país que *elige sacrificar* en `Footbridge` es 51 %. Bajo la regla explícita de §2.2 (consenso de dirección en ambas fuentes con $\ge 2/3$), `puente` no alcanza el criterio de intuición firme y queda como «disputada». Conviene señalar en el paper que la brecha se debe en parte a diferencias de diseño (juicio de permisibilidad vs. elección forzada entre dos resultados, y sesgo demográfico de la muestra online de Awad et al. 2020: 75 % hombres, 75 % <32 años).

---

## 6. Novedad y trabajo previo

La revisión de literatura del diario (§2.3) identifica bien el trabajo previo más cercano (`marcodelpin/tollens`, `moritzbrantner/formal-logos`, Govindarajulu y Bringsjord 2017, Berreby et al. 2015/2017, HERA 2017). No se encontró ningún trabajo publicado que construya un **mapa exhaustivo de todos los MUS y MSS** para el problema del tranvía parametrizado por lecturas alternativas de rasgos y anclado en encuestas empíricas.

Referencias adicionales relevantes con DOI verificado que conviene citar en el paper:
- **Pereira, L. M., & Saptawijaya, A. (2016).** *Programming Machine Ethics* (Springer, SAPERE 26; reseña con DOI `10.1007/s00146-017-0690-y`): formaliza dilemas del tranvía y el doble efecto mediante programación lógica y contrafácticos (sin enumeración completa de choques entre principios rivales).
- **Bonnemains, V., Saurel, C., & Tessier, C. (2018).** "Embedded ethics: some technical and ethical challenges", *Ethics and Information Technology* 20: 41–58, DOI `10.1007/s10676-018-9444-x`: compara utilitarismo, deontología y DDE sobre dilemas formales, sin mapa de MUS/MSS.
- **Tolmeijer, S., Kneer, M., Sarasua, C., Christen, M., & Bernstein, A. (2020).** "Implementations in Machine Ethics: A Survey", *ACM Computing Surveys* 53(6), 132:1–38, DOI `10.1145/3419633`: taxonomía exhaustiva de implementaciones en ética computacional que confirma la ausencia de mapas completos de choques mínimos.
- **Mikhail, J. (2011).** *Elements of Moral Cognition*, Cambridge UP, DOI `10.1017/CBO9780511780578`: ya citado en §2.1, debería cruzarse en §2.3 por su análisis semiformal de 12 variantes del tranvía.

---

## 7. Pre-registro (`git log`), separación probado/interpretado, clasificación §15 y neutralidad

- **Pre-registro en `git log`:** Verificado cronológicamente:
  1. `bbaa5386`: crea `fichas.md` y congela §11 (hipótesis T-1 a T-7) **antes** de cualquier código del mapa (`294a9044`). `git diff bbaa5386..9c007b3d` confirma que §11 no fue editado después.
  2. `71fa4864`: añade los resultados de F3–F4 (§12) y la adenda de pre-registro §13 **antes** de crear `z3/f5_sensibilidad.py` (`cb77256e`).
  3. Las corridas fallidas en Lean (`49419906167`, `49420467599`) y el error propio en el pre-registro (contradicción entre T-1 y T-5) se reportan transparentemente.
- **Separación probado vs. interpretado:** Bien mantenida. §12 y §14 reportan resultados verificados por máquina; §15 se etiqueta explícitamente `[INTERPRETACIÓN]` y separa qué responde a datos empíricos vs. elección normativa.
- **Clasificación (b) y (c) de §15:** Se sostiene. Para la pregunta descriptiva ("¿qué principio reproduce las intuiciones comunes?"), la respuesta depende de datos empíricos pendientes en los casos cruciales (`lazoAvalancha`, etc.) y de la descripción del lazo (`L1`, `L5`) — salida **(b)**. Para la pregunta normativa ("¿qué principio es correcto?"), el mapa exhibe 15 MSS irreductibles con costos explícitos — salida **(c)**.
- **Neutralidad:** No se detectó ningún pasaje en `README.md`, `fichas.md` ni `journal/2026-12-14-etica-tranvia.md` que defienda una postura moral normativa.

---

## 8. Pruebas de sabotaje (`GUIA-AUDITORIA.md`)

Se ejecutaron dos pruebas de sabotaje reproducibles en el entorno Python/Z3 + shell (y se restauró el repositorio con `git checkout` tras cada prueba):

1. **Sabotaje en `z3/modelo.py` (eliminar `"lazo"` de `necesita`):**  
   Al ejecutar `python3 z3/f3_mapa.py`, el sistema **detectó el sabotaje inmediatamente**: reportó `Desacuerdos Python/Z3: 60` y abortó con `AssertionError` (código de salida 1).
2. **Sabotaje en `lean/Tranvia/Mapa.lean` (insertar `sorry` en un teorema):**  
   Al ejecutar la comprobación de `reproducir.sh` línea 19 (`! grep -rn --include=*.lean -w sorry Tranvia Tranvia.lean`), el sistema **detectó el sabotaje inmediatamente** señalando la línea exacta del `sorry` y abortando con código de salida 1.
   *(Nota: también se probó editar `| .lazo => true` por `false` en `Mapa.lean`; como `reproducir.sh` ejecuta `gen_lean.py` antes de `lake build`, `gen_lean.py` sobrescribe cualquier edición manual de `Mapa.lean` desde `fichas.md`/`f3_mapa.json`, y el sabotaje manual de `Mapa.lean` solo sería puesto a prueba por `lake build` si se saltara `gen_lean.py`.)*

---

## 9. Tabla resumen y recomendaciones antes del paper

### 9.1 Conteo de fidelidad

| Categoría | Fiel | Dudoso | Infiel | Total |
|---|---|---|---|---|
| **Principios** (`fichas.md` §3) | 5 (`CONS`, `DDE`, `DDA`, `MEDIO`, `MISMA`) | 5 (`DESVIO`, `DTE`, `PPH`, `NOIMPONER`, `FUERZA`) | 0 | **10** |
| **Rasgos** (`fichas.md` §2) | 6 (`altMata`, `necesita`, `intencion`, `nueva`, `vulnera`, `fuerza`) | 3 (`paraQue`, `cadenaOK`, `dispuesto`) | 0 | **9** |

### 9.2 Afirmaciones del diario a cambiar y correcciones antes de escribir el paper

| Qué cambiar / corregir | Dónde | Acción recomendada |
|---|---|---|
| **Explicación de por qué todos los MUS son pares** | `journal` §12, hallazgo 1 | Añadir que `I-orden` sí acopla tres casos (`puente`, `lazo`, `desvio`), y explicar por qué nunca genera tríadas (todo principio que fuerza `puente=P` fuerza `lazo=P`, y todo principio que fuerza `lazo=P` fuerza `desvio=P`). |
| **Cláusula de `DESVIO` para `nueva = true`** | `fichas.md` §3, `modelo.py`, `f3_mapa.py`, `gen_lean.py` | Decidir si `nueva → F` debe incluirse en `DESVIO` según T85 p. 1408 (*Hospital'*). Si se incluye, actualizar la tabla de casos cruciales (`desprendimiento` y `plataforma` pasarían de `—` a `F`). |
| **Regla de `FUERZA` (Greene et al. 2009)** | `fichas.md` §3 | Aclarar en el texto y en el paper que G09 demuestra una **interacción** (`fuerza ∧ intencion → F`), no un efecto aislado de `fuerza`. |
| **Lecturas desde originales de Kamm (2007), Quinn (1989) y Thomson (2008)** | `fichas.md` y paper | Si se consiguen los textos primarios, reemplazar las celdas `[SEC]` y `[SUPUESTO]` de `DTE`, `PPH` (`cadenaOK`) y `NOIMPONER` (`dispuesto` en `tresOpciones`, `altMata → P` en `conductor`); si no, mantener explícito su estatus de aproximación por fuente secundaria. |
| **Cita de página en Foot (1967) y referencias de §2.3** | `fichas.md` §1 y `journal` §2.3 | Indicar la edición exacta del PDF de PhilArchive para Foot (1967) y añadir Pereira y Saptawijaya (2016), Bonnemains et al. (2018) y Tolmeijer et al. (2020) en la sección de trabajo previo del paper. |
| **Optimización de `f5_sensibilidad.py`** | `z3/f5_sensibilidad.py` | Precalcular máscaras por caso en lugar de reevaluar `rasgos(L)` 4096 veces por lectura; reduce el tiempo de >10 min a ~1 s. |

# Segunda auditoría independiente: problema del tranvía (F6–F8 y correcciones C5–C9)

**Auditor:** Gemini Hydrogen  
**Repositorio auditado:** `https://github.com/luiscampozano/unsolved-problems` (`problems/ethics-trolley/`, `journal/2026-12-14-etica-tranvia.md` §20–§29, `papers/etica-tranvia/paper.es.tex`, commit `9d1518c`)  
**Alcance:** Exclusivamente las adiciones posteriores a la primera auditoría (C5–C9, `SIMETRIA`, F6, F7 y F8).  
**Fecha:** 2026-12-14

---

## 1. Resumen ejecutivo

La ampliación del proyecto (`C5–C9`, `F6–F8`, 155 teoremas en Lean) responde con rigor a la primera auditoría e incorpora textos primarios abiertos de Kamm (2007), Otsuka (2008) y Thomson (2015) mediante el extracto del MIT (`kamm4.pdf`). Todos los scripts de Python y Z3 (`f3_mapa`, `f3b_implica`, `f5_sensibilidad`, `f6_resolucion`, `f7_intencion`, `f8_granos`) se reproducen con **0 desacuerdos** entre Python y Z3, y las adendas de pre-registro (§20, §22, §25, §28) preceden cronológicamente en `git log` a sus respectivos cálculos.

Las observaciones críticas de esta segunda auditoría se concentran en cinco puntos:
1. **Lean 4:** sigue sin poder compilarse en esta VM por ausencia de `lake`/`elan` (aunque se verificó la estructura y enunciados de `Robustez.lean` e `Intencion.lean`, sumando 155 teoremas en `teoremas.txt` sin `sorry`).
2. **Nota 26 de Otsuka (`sirve`):** fijar la meta en "salvar a los cinco" en vez de "minimizar muertes" es una decisión que Otsuka *defiende* explícitamente en la n. 26 (p. 12 del extracto), pero si la meta fuera "minimizar muertes", `sirve` pasaría a ser `✔` en *Seis detrás de uno* y `K3_otsuka_basta_sirve` fallaría (aunque `MIT_resultado` seguiría funcionando).
3. **Atribución del Principio M:** Otsuka (2008, n. 25) formula explícitamente M; Kamm (2007, §III) usa esa intuición en el *Party Case*, pero su teoría positiva en *Intricate Ethics* no se reduce a M como bicondicional.
4. **Alcance de `G3`:** `G3` prueba unicidad estrictamente dentro de los tres granos discretos formalizados (`resultado`, `trayectoria`, `historia`), no unicidad metafísica universal.
5. **Neutralidad:** la frase *"la carga de la prueba recae en el grano fino"* (§4 del paper; §26 del diario) introduce un sesgo epistémico innecesario y debe sustituirse por la descripción neutral de la asimetría lógica.

---

## 2. Reproducibilidad (`./reproducir.sh`)

En esta VM no están instalados `lake` ni `lean`, por lo que no se ejecutaron `lake build` ni `#print axioms`. Se ejecutaron todos los módulos de Python y Z3 (`z3-solver` 5.5.0):

| Script | Estado | Resultado observado |
|---|---|---|
| `z3/f3_mapa.py` | ✅ OK | 32/32 lecturas; 47 MUS distintos (46 pares + 1 tríada) y 16 MSS; `Desacuerdos Python/Z3: 0` |
| `z3/f3b_implica.py` | ✅ OK | `Desacuerdos Python/Z3 (implicación): 0` |
| `z3/f5_sensibilidad.py` | ✅ OK | Completó todas las perturbaciones (incluye `A3 = False` al invertir `dispuesto[desvio]`) |
| `z3/f6_resolucion.py` | ✅ OK | `R-1: ['DESVIO'] \| R-2: True \| R-3: True \| desacuerdos Z3: 0` |
| `z3/f7_intencion.py` | ✅ OK | `K-1: true, K-2: true`, familias exactas (`4, 64, 32, 8192` para Otsuka; `0, 0, 32, 8192` para Kamm), `desacuerdos_z3: 0` |
| `z3/f8_granos.py` | ✅ OK | `G-1: true, G-2: true, G-3: true, desacuerdos_z3: 0` |
| `z3/gen_lean_robustez.py` | ✅ OK | Genera 21 teoremas en `Robustez.lean` *(nota: añade al final de `teoremas.txt`, por lo que solo debe ejecutarse tras `gen_lean.py` como hace `reproducir.sh`)* |
| `lake build` + `#print axioms` | ⏸️ No ejecutado | Lean 4 no disponible en la VM. Conteo estático: 155 teoremas en `teoremas.txt` (`Basico` 1 + `Mapa` 124 + `Robustez` 21 + `Intencion` 10 = 156 declaraciones, 155 listadas en `teoremas.txt`) y 0 `sorry` |

---

## 3. Fidelidad a los textos primarios (`kamm4.pdf`)

Se contrastaron las citas de `textos/fichas.md` y `journal/2026-12-14-etica-tranvia.md` (§20–§29) contra el PDF abierto del MIT (`kamm4.pdf`, 15 pp.):

| Fuente y pasaje | Calificación | Verificación textual en `kamm4.pdf` |
|---|---|---|
| **Kamm §II** (lazo como dos medios; DDE(R)) | **Fiel** | En p. 9 del PDF, Kamm afirma literalmente: *"at least two things necessary to achieve it: One is redirecting the trolley away from hitting the five from the front; a second is hitting the one. The first means produces as a foreseen side effect the second means."* Y en p. 4/10 (DDE/DDE(R)): *"we need not intend to hit the one"*. |
| **Kamm §III** (*Party Case*; rechazo de Anscombe–Bennett) | **Fiel** | En pp. 7–8 del PDF, Kamm formula el *Party Case* exactamente así: dar la fiesta *porque* los amigos ayudarán a limpiar, no *para que* se sientan en deuda, y concluye explícitamente que *"the Counterfactual Test for the presence of intention is inadequate"* (p. 7–8). |
| **Kamm §IX** (triple efecto, DTE) | **Fiel** | En p. 10 del PDF aparecen textualmente ambas citas de `fichas.md`: la formulación de DTE (*"A greater good that we cause… may justify a lesser evil\* that we must not intend but may have as a condition of action"*) y *"In the Loop Case, I act because the hitting of the one will take place, not in order that it does."* |
| **Kamm n. 13** (círculo perfecto) | **Fiel** | En p. 6 del PDF, nota 13: *"We could imagine a Loop Case in which the diversion results in the trolley making a full circle and coming back to point A on the main track, still heading toward the five. I still believe that it is proper to see the trolley's coming back to A and facing the five as a second problem that arises from what we did to take care of the first problem."* |
| **Kamm cap. 4, n. 10** (*Lazy Susan* 1 y 2) | **Fiel** *(nota menor)* | El pasaje citado (*"Yet it seems permissible to turn the Lazy Susan"*) está en la **p. 4 del PDF** en el cuerpo principal de la sección sobre *Lazy Susan* Case 1 y 2, no en una nota al pie n. 10 dentro del extracto (en el libro completo corresponde a la discusión de ch. 4). El contenido y el veredicto son exactos. |
| **Otsuka 2008** (*Six Behind One*, n. 25 y n. 26) | **Fiel** *(con matiz en n. 26)* | En pp. 11–12 del PDF: *"Hitting the one could not serve your goal of saving the five"* (p. 12); n. 25: *"one does not do something in order to mitigate the bad consequences of the doing of that very thing"* (p. 12); *"in both looping cases and the Bridge Case… you act in order to get the trolley to hit the one"* (p. 12). La n. 26 fija que la meta *puede* ser salvar a los cinco y no minimizar muertes, aunque reconoce la objeción contraria (ver §4.5). |
| **Thomson 2015** (regla 3 y retiro de «no imponer») | **Fiel** | En pp. 12–13 del PDF (*Addendum on the Loop*, en *The Trolley Problem Mysteries*): las proposiciones (1), (2) y (3) *"If you believe (1), then good sense requires you to believe (2)"*, y el retiro explícito *"I no longer think (1) is true and, a fortiori, I no longer think (2) is true, but I still think it plain that (3) is true"* (p. 13). |

---

## 4. Evaluación de los rasgos de F7 y F8 (`fichas.md` y `f8_granos.py`)

1. **Puente, `consecuencia = no` con grano `resultado` y `trayectoria`:**  
   **Lectura justa bajo la definición dada.** Si empujas al hombre desde el puente y el tranvía no lo golpea, mueren los mismos cinco (`resultado = no`) y por la misma vía frontal del tranvía original (`trayectoria = no`). *Matiz:* esto asume que `trayectoria` mide únicamente el recorrido de la amenaza preexistente (el tranvía), excluyendo el empujón como nueva amenaza corporal contra la víctima (lo cual ya corresponde a `historia`).

2. **Lazo, `sirve = sí`: ¿lo concede Kamm?**  
   **Sí, explícitamente.** En §II (p. 9 de `kamm4.pdf`), Kamm llama a golpear al uno *"a second means"* y en §III (p. 8) afirma que *"the hitting of the one person is needed to help the five go on living"*. Lo que Kamm niega es que ese medio necesario sea *buscado como objetivo* (`paraQue`), no que sirva causalmente a la meta.

3. **Círculo perfecto, veredicto de Kamm = `no buscado`:**  
   **Se sigue directamente de la n. 13, no es extrapolación.** Kamm (p. 6, n. 13) afirma explícitamente que incluso si el tranvía vuelve en círculo completo al punto A de frente a los cinco, sigue siendo *"a second problem that arises from what we did to take care of the first problem"*, por lo que aplica el mismo análisis que al lazo estándar.

4. **Principio M: ¿lo acepta realmente Kamm, o solo Otsuka?**  
   **Dudoso como principio general de Kamm.** Quien formula explícitamente M (*"no se actúa para que ocurra un efecto que solo mitiga las malas consecuencias del propio acto"*) es **Otsuka (2008, n. 25)**, inspirándose en el *Party Case* de Kamm. Kamm usa ese mecanismo en el *Party Case*, pero en §III (p. 8, *Party Case II*) señala que en el lazo la colisión sí es necesaria para el bien principal (a diferencia de *Party Case I*), y en *Intricate Ethics* su criterio positivo apela también a la distinción entre primer/segundo medio y la *Doctrine of Productive Purity (DPP)*. **Qué cambia si Kamm no acepta M como regla universal:** `G3` sigue siendo válido como teorema sobre la familia de modelos basados en M, pero no demuestra que *toda* la teoría de Kamm dependa únicamente de M + grano `trayectoria`.

5. **Meta de Otsuka (n. 26): «minimizar muertes» frente a «salvar a los cinco»:**  
   **Sí cambia un resultado clave de F7 (`K3_otsuka_basta_sirve`), aunque no `MIT_resultado`.** En la n. 26 (p. 12 del PDF), Otsuka responde a un objetor que propone que la meta primaria sea *minimizar muertes*. Si la meta fuera "minimizar muertes", entonces en *Seis detrás de uno*, sin golpear al uno morirían 6 en lugar de 5, por lo que `sirve` pasaría de `✘` a `✔`. Con ello, `sirve` solo dejaría de reproducir a Otsuka (`K3_otsuka_basta_sirve` fallaría), mientras que `MIT_resultado` (`sirve ∧ ¬cons_res`) seguiría dando `no` en *Seis detrás de uno* porque `cons_res = ✔`. Esto muestra por qué Otsuka necesita fijar la meta en "salvar a los cinco" para que `sirve` baste sin M.

---

## 5. ¿Son hombres de paja?

- **Otsuka (2008):** la formalización de su crítica al lazo es **fiel** al texto abierto; sin embargo, una defensa más fuerte del bando DDE/Otsuka contra Kamm se encuentra en **Wedgwood (2011)** ("Defending Double Effect", *Ratio* 24(4): 384–401, DOI `10.1111/j.1467-9329.2011.00508.x`), quien redefine la intención prohibida mediante *tipos de acto densos* (*thick act-types*) y dependencia contrafáctica del plan respecto a la víctima, sin depender de la distinción *para que / porque* de Kamm.
- **Kamm (2007 / 2016):** reducir a Kamm únicamente a DTE + M (`trayectoria`) deja fuera su formulación madura en *Intricate Ethics* (2007) y *The Trolley Problem Mysteries* (2016, ed. E. Rakowski, DOI `10.1093/acprof:oso/9780190247157.001.0001`), donde desarrolla la **Doctrine of Productive Purity (DPP)** basada en relaciones estructurales no causales (*component of the greater good*), no solo en la trayectoria de la amenaza.
- **Críticas adicionales relevantes:** **Liao, Wiegmann, Alexander y Vong (2012)** ("Putting the trolley in order: experimental philosophy and the loop case", *Philosophical Psychology* 25(5): 661–671, DOI `10.1080/09515089.2011.627536`) muestran efectos de orden en el lazo frente a desvío/puente; y **FitzPatrick (2009)** ("Thomson's turnabout on the trolley", *Analysis* 69(4): 636–643, DOI `10.1093/analys/anp103`) refuta la regla de no imposición de Thomson (2008) sin apelar a DTE.

---

## 6. Criterio de robustez (F6)

- **¿Neutral o favorable a Thomson por construcción?** El criterio epistémico ("preferir el principio que no apuesta a disputas abiertas") es neutral como regla de decisión, pero **en este conjunto de datos favorece estructuralmente a `DESVIO`** porque las dos lecturas de las que depende `DESVIO` (`L2` trampilla y `L4` camión) no tienen intuiciones registradas en las 7 encuestadas, mientras que `DDE`, `DTE` y `PPH` dependen de `L1`, `L5` y `L3`, que sí afectan a `lazo` y `lazoPiedra`.
- **Exclusión de intuiciones de experta:** Está **bien justificada y explicada** en el paper (§3.6, Tabla 2). Separar las 7 intuiciones con respaldo empírico general de las 2 intuiciones de experta (*Lazy Susan* 1 y 2) evita mezclar datos poblacionales con juicios teóricos de una autora, y el paper muestra explícitamente cómo se invierte el resultado al incluirlas.

---

## 7. Granos de consecuencias (F8)

- **Correspondencia con la metafísica de los sucesos:** La escala `resultado` → `trayectoria` → `historia` es razonable como muestreo de tres niveles de *fragilidad de los sucesos* (en el sentido de **David Lewis, 1986**, *Events*; **Donald Davidson, 1969**; y **Jaegwon Kim, 1976** sobre individuación fina por propiedades constitutivas): `resultado` equivale a individuación gruesa por estado final, `trayectoria` a fragilidad moderada ligada a la amenaza, e `historia` a fragilidad máxima que incluye el acto mismo del agente.
- **¿Existen granos intermedios que invaliden «único» fuera del modelo?** **Sí.** Aunque `G3` es exacto sobre los tres elementos del tipo `Grano`, fuera de ese conjunto finito existen granos intermedios entre `resultado` y `trayectoria` —por ejemplo, individuar el daño por *"amenaza ya existente frente a problema secundario generado por el desvío"* (sin especificar toda la trayectoria espacial)— que **también** reproducen los 5 veredictos de Kamm. El paper (§3.7) acota bien el enunciado (*"es el único de los tres que lo hace"*), pero conviene explicitar esa acotación frente a granos intermedios no modelados.

---

## 8. Pre-registro (`git log`) y reporte de K-3

- **Cronología verificada en `git log --date=iso`:**
  - **§20:** commit `4383848` (21:52:34) **antes** de `fa58034` (21:57:39, cálculo de `SIMETRIA`).
  - **§22:** commit `fa58034` (21:57:39) **antes** de `f29593e` (21:58:21, `f6_resolucion.py`).
  - **§25:** commit `1347f82` (22:10:14) **antes** de `21bb2c8` (22:13:33, `f7_intencion.py`).
  - **§28:** commit `ab33eb0` (22:27:49) **antes** de `5597f9e` (22:28:47, `f8_granos.py`).
- **Reporte de K-3:** El fallo parcial de K-3 (Otsuka no necesita `cons_res` porque le basta `sirve`, mientras Kamm sí necesita `cons_suc`) está **reportado con total transparencia** en §26 (`❌ parcialmente (se informa tal cual)`) y actualizado en los teoremas `K3_kamm_necesita_suceso` y `K3_otsuka_basta_sirve` de `Intencion.lean`.

---

## 9. Verificación de Lean y prueba de sabotaje

- **Enunciados en `Robustez.lean` e `Intencion.lean`:**
  - `Robustez.lean`: los 10 teoremas `no_robusto_*` y los 11 teoremas `otsuka_no_implica_9_*` coinciden con lo afirmado en el diario y el paper. En particular, `otsuka_no_implica_9_*` fija `(L1=true, L3=false, L5=true)` y hace `cases l2 <;> cases l4`, cubriendo exactamente las **4 lecturas de Otsuka**.
  - `Intencion.lean`: `G3` (`∀ g, (∀ c, M g c = kamm c) ↔ g = .trayectoria`) es efectivamente un bicondicional (`↔`) sobre `Grano`, con contraejemplos `.lazo` y `.puente`.
- **Prueba de sabotaje ejecutada:** se modificó `z3/f8_granos.py` cambiando `"puente": (True, False, False, True)` a `(True, False, True, True)` en `RASGOS` (`trayectoria` de puente = `True`). Al ejecutar `f8_granos.py`, el sistema **detectó el sabotaje**: `"G-2"` y `"G-3"` pasaron inmediatamente de `true` a `false` (en `Intencion.lean`, esto rompería `G2_kamm` y `G3`). Se restauró el archivo con `git checkout`.

---

## 10. Neutralidad

El tono general del diario y del paper es neutral y separa explícitamente lo verificado de la interpretación. **Única excepción detectada:** en `paper.es.tex` (§4, l. 303) y en `journal` (§26, l. 669) aparece la frase **"la carga de la prueba recae en el grano fino"**. Asignar la carga de la prueba (*burden of proof*) no es un resultado lógico sino una postura metodológica que privilegia la parsimonia extensional de Otsuka sobre la ontología de sucesos de Kamm. Debe reformularse en términos puramente descriptivos (*"la postura de Kamm exige un supuesto adicional de individuación por suceso que la de Otsuka no necesita"*).

---

## 11. Tabla resumen y recomendaciones antes de publicar

### 11.1 Conteo de fidelidad (solo adiciones C5–C9 y F6–F8)

| Categoría | Fiel | Dudoso | Infiel | Total |
|---|---|---|---|---|
| **Citas primarias (`kamm4.pdf`)** | 6 (`Kamm §II`, `§III`, `§IX`, `n. 13`, `n. 10/Lazy Susan`, `Thomson 2015`) | 1 (`Otsuka n. 26`, sensibilidad de `sirve` a la meta) | 0 | **7** |
| **Rasgos nuevos (`F7–F8`)** | 4 (`sirve` bajo meta de Otsuka, `condicion`, `cons_res`, `cons_suc`/`trayectoria`, `circulo`) | 2 (`Principio M` atribuido a Kamm; `sirve` en `seis` si la meta es minimizar muertes) | 0 | **6** *(4 de `fichas.md` + `cons_hist` + `circulo`)* |

*(Nota: si se cuentan estrictamente los 5 rasgos/principios de `fichas.md` §Intención + `cons_hist` de F8, 4 son fieles y 2 dudosos.)*

### 11.2 Qué cambiar antes de publicar

| Qué cambiar | Dónde | Acción recomendada |
|---|---|---|
| **«La carga de la prueba recae en el grano fino»** | `paper.es.tex` §4 (l. 303), `paper.tex` y `journal` §26 | Sustituir por descripción neutral de la asimetría lógica (*"requiere un supuesto adicional de individuación por suceso"*). |
| **Alcance del Principio M y de `G3`** | `paper.es.tex` §3.7 y §5 | Aclarar que M es la formulación de Otsuka (n. 25) de la intuición del *Party Case*, y que `G3` prueba unicidad sobre los **tres granos discretos** modelados (pudiendo existir granos intermedios fuera de esa terna). |
| **Nota 26 de Otsuka (`sirve`)** | `textos/fichas.md` y `paper.es.tex` §3.7 | Señalar en una línea que `K3_otsuka_basta_sirve` depende de fijar la meta en "salvar a los cinco" (Otsuka, n. 26); si la meta fuera "minimizar muertes", Otsuka también necesitaría M. |
| **Cita de *Lazy Susan* en Kamm** | `textos/fichas.md` (C9) y `journal` §20 | Citar como *"Kamm 2007, cap. 4 (p. 4 del extracto MIT)"* en lugar de *"cap. 4, n. 10"*. |
| **Referencias de defensa alternativa** | `paper.es.tex` §5–§6 | Mencionar a Wedgwood (2011) y FitzPatrick (2009) en Limitaciones/Trabajo previo para dejar constancia de versiones más fuertes no modeladas. |

# Segunda auditoría independiente — Paradoja de Fitch, bordes cerrados (§27–§30)

**Problema:** `problems/philosophy-fitch-knowability/` ([luiscampozano/unsolved-problems](https://github.com/luiscampozano/unsolved-problems))
**Commit auditado:** `9d1518c0` (en `main` al 14 de diciembre de 2026)
**Alcance:** Exclusivamente los resultados nuevos de los pre-registros §27 y §29 (secciones §28 y §30 del diario, afirmaciones **F17–F22**).
**Auditor independiente:** Gemini Hydrogen (Google)
**Fecha:** 14 de diciembre de 2026

---

## Veredicto global

Los resultados nuevos (§27–§30) cierran con rigor los dos bordes abiertos de la primera auditoría. Las seis afirmaciones (**F17–F22**) son **correctas** (con un matiz menor de alcance semántico en F18 y una línea editorial residual en `textos/clasificacion.md`). La reproducción completa con `./reproducir.sh` pasa ahora de forma determinista (**96 teoremas revisados, sin `sorry`**) y las dos pruebas de sabotaje independientes sobre F17 y F22 fueron detectadas por Lean 4.

---

## 1. Calificación de las afirmaciones (F17–F22)

| ID | Afirmación | Calificación | Justificación y respaldo |
|---|---|---|---|
| **F17** | Lectura 1 de Tennant (2001, p. 263): $\psi = (p \wedge \neg Kp) \vee \Diamond(p \wedge \neg\Diamond Kp)$ es cartesiana de $\text{KT}\otimes\text{K}$ a $\text{S5}\otimes\text{S5}$; con TKP para $p$ (global) y para $\psi$, no hay verdad desconocida en modelos de cualquier tamaño, sin axiomas | **Correcta** | Verificada en `TennantSintactico.tennant_lectura1_colapso` (sin axiomas), `psi_cartesiana`, `rkT_equivalencia`, `rmT_equivalencia`, `psi_en_moore` y en `isabelle/Fitch_Kripke.thy` (`tennant_lectura1_colapso`). |
| **F18** | Lectura 2 (cartesiana módulo todas las verdades del modelo, incluido TKP): existe un modelo consistente con una verdad desconocida | **Correcta** *(con matiz)* | `tennant_lectura2_consistente` y `cartesiana2_iff` compilan sin `sorry`. *Matiz:* `Cartesiana2` captura consistencia con verdades globales de un modelo concreto, no consistencia deductiva sintáctica general; como testigo de existencia de modelo para la Lectura 2, el argumento es válido. |
| **F19** | LP con KP material ($\neg x \vee \Diamond Kx$ designado): en LP ($d=1$) no hay verdades desconocidas no contradictorias para todo $N$; desde 5 valores sí las hay; en LP hay gluts desconocidos | **Correcta** | `LPMaterial.lp_material_sin_verdad_desconocida` lo demuestra para todo $N$; `ParaconsistenteMaterial.M1.cert` (5 valores, $d=2$) y `M2.cert` (3 valores, $d=1$) certifican los modelos de `z3/paraconsistente_material.py`. Cierra la observación F8 de la primera auditoría. |
| **F20** | Las dos lecturas valen en semántica intuicionista (inmersión profunda con preorden de información al estilo Fischer Servi / Simpson 1994); el colapso no usa axiomas | **Correcta** | `TennantIntuicionista.colapso_intuicionista` compila sin axiomas; `fuerza_discreto` y `discreto_es_IK` prueban la equivalencia y validez en IK de los testigos discretos (`psi_cartesiana_int`, `lectura2_intuicionista`). |
| **F21** | Semilla general: si la base $C$ admite $q$ y la semilla $(p \wedge \neg Kp) \vee \Diamond(q \wedge \neg\Diamond Kq)$, $\text{TKP}_C$ impide toda verdad desconocida; condición necesaria: $K\Diamond(q \wedge \neg\Diamond Kq)$ imposible en $C$ para toda $q$ cartesiana | **Correcta** | `Semilla.semilla_caracterizacion` y `Semilla.semilla_necesaria` compilan sin `sorry`. La condición necesaria no es trivial ni vacía: distingue efectivamente $C_0, C_1$ (vulnerables) de Lectura 2 (inmune). |
| **F22** | El parche atómico ($p \to \Diamond Kp$ en la base) no basta: testigo de 2 mundos con $q = \neg p$. LSK y Fan son inmunes porque su criterio es interno al modelo | **Correcta** | `Semilla.parche_atomico`, `testigo1_en_C1`, `testigo1_theta`, `negp_cart_C1`, `inmunidad`, `lsk_inmune` y `fan_inmune` verificados en Lean. |

---

## 2. Respuestas a las preguntas concretas

1. **Fidelidad de "cartesiana" de Tennant (2001, p. 263):**
   La definición original (*"$K\phi$ no lleva a $\bot$ módulo proposiciones necesariamente verdaderas"*) deja indeterminado si las instancias de TKP cuentan entre esas proposiciones necesariamente verdaderas. La **Lectura 1** (solo teoremas de la lógica base $L$) es fiel a la lectura estándar no circular. La **Lectura 2** (incluir las verdades globales del modelo, incluidas las instancias de TKP) captura la lectura autorreferente en el plano semántico; aunque `Cartesiana2` reduce la condición a `∃ w, K Rk q w`, sirve legítimamente para exhibir la consistencia de un modelo bajo esa interpretación.

2. **Paso del testigo semántico (`psi_cartesiana`) a toda lógica base de $\text{KT}\otimes\text{K}$ a $\text{S5}\otimes\text{S5}$:**
   Es **correcto por corrección (*soundness*)**. `rkT_equivalencia` y `rmT_equivalencia` prueban que el testigo de 3 mundos es un marco $\text{S5} \times \text{S5}$ válido. Como `psi_cartesiana` fuerza $K\psi$ en el mundo 0, ninguna lógica $L \subseteq \text{S5}\otimes\text{S5}$ correcta respecto a estos marcos puede derivar $\neg K\psi$ (siempre que $L$ no añada axiomas puente entre $K$ y $\Diamond$ falsados por este modelo, como el propio TKP).

3. **Novedad frente a Williamson (2000), Hand y Kvanvig (1999), Brogaard y Salerno (2002) y Nunley (2011):**
   En la literatura abierta revisada no aparece un contraejemplo disyuntivo de la forma $(p \wedge \neg Kp) \vee \Diamond(q \wedge \neg\Diamond Kq)$ ni el teorema de caracterización de la semilla (`semilla_necesaria`). A diferencia de Williamson (2000), que requiere un hecho contingente rígido $En$, y de Brogaard y Salerno (2002), que requieren el bicondicional $p \leftrightarrow \Diamond Kp$ y el axioma $KK$, el colapso de la Lectura 1 solo usa TKP para $p$ y factividad. *(Salvedad: no se tuvo acceso al texto completo de pago de Nunley 2011 ni de Hand y Kvanvig 1999.)*

4. **Argumento de corrección de `cartesiana2_iff`:**
   En Lean, `cartesiana2_iff` (`Cartesiana2 Rk q ↔ ∃ w, K Rk q w`) es formalmente exacto. En el argumento informal de `textos/clasificacion.md` hay un matiz: si $Kq$ es falsa en todos los mundos de un modelo $M$, entonces $\neg Kq$ es verdad en todos los mundos de *ese modelo*, lo cual basta para refutar la consistencia de $Kq$ con las verdades globales de $M$, aunque en un marco puramente sintáctico $\neg Kq$ tendría que ser además *necesariamente* verdadera para descartar $Kq$. Como argumento sobre modelos de Lectura 2 es suficiente.

5. **F20: semántica de `fuerza` y testigos con orden discreto:**
   La definición de `fuerza` sobre `IModelo W` (`→` y `K` sobre futuros `le`, `◇` existencial) corresponde a la semántica birrelacional estándar de **Fischer Servi / Simpson (1994)** para la lógica modal intuicionista IK. El uso de modelos discretos (`le = Eq`) como testigos de consistencia es **plenamente legítimo**: `discreto_es_IK` verifica que cumplen reflexividad, transitividad, persistencia y las condiciones de confluencia F1 y F2, por lo que son modelos IK válidos donde el forzamiento coincide con la verdad clásica (`fuerza_discreto`).

6. **F21: formulación de la clase base $C$ y no trivialidad de `semilla_necesaria`:**
   Modelar las "verdades necesarias" de Tennant mediante una clase de modelos $C : \text{KModelo} \to \text{Prop}$ es estándar y adecuado. `semilla_necesaria` **no es vacía ni trivial**: falla de forma efectiva en $C_0$ y $C_1$ (demostrado por `parche_atomico` con el testigo de 2 mundos `testigo1`), mientras que se cumple en la Lectura 2, trazando una frontera real entre bases vulnerables y bases autorreferentes.

7. **Clasificación en `textos/clasificacion.md` §3b:**
   La argumentación es sólida y coherente: Lectura 1 $\to$ **(a) negativa**, Lectura 2 $\to$ **sobrevive**, y la necesidad de que la base impida $K\Diamond(q \wedge \neg\Diamond Kq)$ convierte la circularidad en casi forzosa, dejando su aceptación filosófica como **(c)**. *Observación menor:* en `textos/clasificacion.md:54` quedó una línea residual de la versión anterior (*"El descarte de la paraconsistente en LP mínima depende de leer la implicación como el orden del álgebra"*) que contradice el párrafo inmediatamente anterior (§3b, líneas 49–53).

---

## 3. Reproducción y pruebas de sabotaje

### 3.1 Reproducibilidad (`./reproducir.sh`)
- **Comando:** `cd problems/philosophy-fitch-knowability && ./reproducir.sh` (con Lean `4.33.1` y `z3-solver==5.4.1.0`).
- **Resultado:** **PASA** sin diferencias contra git:
  `OK: todo reproduce idéntico (96 teoremas revisados, sin sorry).`
- Todos los 10 scripts de `z3/*.py` (incluidos `tennant_nucleo_insat.py` y `paraconsistente_material.py`) y los 19 trabajos de `lake build` se ejecutaron limpiamente.

### 3.2 Pruebas de sabotaje independientes (F17 y F22)
Se realizaron dos sabotajes distintos a los registrados en el diario (§28 y §30), verificando su detección y restaurando luego los archivos:

1. **Sabotaje sobre F17 (`lean/Fitch/TennantSintactico.lean`):** Se reemplazó la relación epistémica `rkT` del testigo de 3 mundos por la relación total (`fun _ _ => True`).
   - **Resultado:** **Detectado.** `lake build` falló en `TennantSintactico.lean:84` (`Tactic decide proved that the proposition ... is false` en `psi_cartesiana`).
2. **Sabotaje sobre F22 (`lean/Fitch/Semilla.lean`):** En `testigo1`, se eliminó la flecha alética (`Rm := fun _ _ => False`).
   - **Resultado:** **Detectado.** `lake build` falló en `Semilla.lean:94-96` al romperse `testigo1_theta` (y en consecuencia `parche_atomico`).

---

## 4. Recomendaciones

1. **Limpiar la línea residual en `textos/clasificacion.md:54`:** Eliminar *"El descarte de la paraconsistente en LP mínima depende de leer la implicación como el orden del álgebra"*, ya que F19 demostró que el descarte también se mantiene con implicación material.
2. **Aclarar en el paper el alcance de `Cartesiana2` (F18):** Indicar brevemente que `Cartesiana2` formaliza consistencia con verdades globales del modelo (suficiente para probar existencia de modelos en Lectura 2), no consistencia deductiva sintáctica general.
3. **Publicar en Zenodo:** Con `reproducir.sh` pasando los 96 teoremas sin `sorry` y ambas rondas de auditoría cerradas sin errores lógicos, el paquete está listo para su publicación.

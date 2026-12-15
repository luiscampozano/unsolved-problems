# Respuesta a la auditoría de Gemini Hydrogen (14-dic-2026)

**Auditoría:** `AUDITORIA-GEMINI-2026-12-14.md`.
- Principios: 5 fieles, 5 dudosos y 0 infieles.
- Rasgos: 6 fieles, 3 dudosos y 0 infieles.
- Python y Z3 reproducidos; Lean no se pudo correr en su entorno.

**Adenda al pre-registro antes de recalcular:** diario §16, commit 692aa2c5. Las cinco predicciones (P-1 a P-5) se cumplieron.

| # | Observación | Respuesta | Estado |
|---|---|---|---|
| 1 | DESVIO deja indecisos los casos de amenaza nueva, pero Thomson los prohíbe | **Aceptada (C1), con corrección de página.** Los pasajes están en T85 p. 1406 (*Hospital'*: "it is plain we may not proceed") y p. 1407 ("Rights trump utilities … killing that person is not permissible"), no en la p. 1408. DESVIO ahora prohíbe el desprendimiento y la plataforma. Sigue implicando las 7 intuiciones en las 32 lecturas; los MUS y MSS no cambian | ✅ |
| 2 | FUERZA debería ser una interacción con la intención (G09) | **Aceptada (C2).** G09 p. 364: "the effect of personal force depends entirely on intention"; p. 368: sin efecto principal. Ahora es (fuerza ∧ intención) → F. En los 12 casos no cambia nada, porque fuerza ⇒ intención | ✅ |
| 3a | NOIMPONER: el conductor debería quedar P, y en tres opciones F aunque el agente esté dispuesto | **Aceptada (C3).** Nuevo rasgo `terceraOpcion`. NOIMPONER implica ahora también I-conductor. Los MUS y MSS no cambian | ✅ |
| 3b | `cadenaOK` en el puente debería tener lectura alternativa ("−(?)" en BB14, p. 261) | **No aceptada.** El texto de BB14 (p. 259) aplica el principio de Kamm al puente sin duda: "PI/PH says that action is not permitted". La "(?)" de la tabla no la sostiene el texto. Queda anotado en las fichas | ⚠️ |
| 3c | DTE y PPH son versiones esquemáticas; Kamm (2007) los reemplaza por la *Doctrine of Productive Purity* | **Aceptada como limitación.** No tenemos el original de Kamm (2007) (de pago) y no verificamos lo que el auditor atribuye al cap. 5. El paper dirá que DTE y PPH son **aproximaciones** desde BB14, y que la versión fina de Kamm no está formalizada | ✅ en el paper |
| 3d | Quinn (1989): la "agencia dañina directa" prohíbe el lazo | **Aceptada como lectura.** En el modelo, Quinn equivale a L1 = sí (el lazo como medio buscado). El paper lo dice así, marcado como "según el auditor; no leído" | ✅ en el paper |
| 4 | La explicación de "todos los MUS son pares" omite que I-orden acopla tres casos | **Aceptada y verificada.** Con los datos de `f3b_implica.json`: (i) el único principio que fuerza puente = P es CONS, que también fuerza lazo = P y desvío = P; (ii) todo principio que fuerza lazo = P fuerza también desvío = P. Por eso I-orden nunca es necesaria en un choque | ✅ |
| 5 | Lean no reproducido por el auditor | GitHub Actions compila en cada cambio: es la corrida del commit 118ed61f, con **119 teoremas** tras las correcciones | ✅ |
| 6 | Optimizar `f5_sensibilidad.py` | **Aceptada (C4):** caché de rasgos por lectura. Pasa de 9 min a 1 min 12 s, con la misma tabla A1–A5 | ✅ |
| 7 | Citar a Pereira y Saptawijaya (2016), Bonnemains et al. (2018) y Tolmeijer et al. (2020) | **Aceptada.** DOI verificados en Crossref: 10.1007/978-3-319-29354-7 (el libro, en lugar de la reseña que propuso el auditor), 10.1007/s10676-018-9444-x y 10.1145/3419633 | ✅ en el paper |
| 8 | Paginación de Foot (1967) | Se declara la copia: PDF de PhilArchive (FOOTPO-2), con páginas del PDF. El auditor usó otra copia (Pitt) | ✅ |
| 9 | Contexto del puente (11 % frente a 51 %): diseño de la pregunta y sesgo de la muestra de Awad | **Aceptada** para el paper. El sesgo demográfico que menciona el auditor (75 % hombres) no lo verificamos y se citará como "según el auditor" | ✅ en el paper |

# F8 — Clasificación (a), (b) o (c): **INTERPRETACIÓN**, separada de lo probado

Borrador del 14-dic-2026, sesión 2. Lo que está **probado** está en `lean/` y en `resultados/matriz.md`.
Este documento **argumenta**: ninguna frase de aquí es un teorema. Cada afirmación remite al teorema en que se apoya.

## 1. Nivel 1: la prueba de Fitch → (a), resuelto

- La prueba es válida en la lectura de la SEP (`Kripke.fitch`, `General.fitch_sep`) y lo confirma un segundo motor (Isabelle, `isabelle/Fitch_Kripke.thy`, cuando compile).
- Queda resuelto, además, **qué usa exactamente**:
  - distribución de K;
  - factividad, solo en la forma K¬Kp ⊢ ¬Kp;
  - "lo imposible no es posible" (◇⊥ = ⊥);
  - KP sin restricciones;
  - lógica clásica, solo en el último paso.
- Cada pieza es necesaria (`Contramodelos.cert_sin_*`).
- Ninguna salida puede decir que la prueba "tiene un error": todas tienen que negar una de esas piezas o cambiar su significado.

## 2. Nivel 2: qué hacer con la prueba → (c), elección entre definiciones igual de coherentes

Argumento:
1. Varias salidas **pasan D1** con modelos certificados: intuicionista (con ¬∀), paraconsistente (con al menos 5 valores), estable (LSK), dominio restringido (Fan), actualidad (Edgington), no rigidez (Kvanvig), dinámica para hechos y Tennant en la aproximación semántica. Ninguna es incoherente. La versión sintáctica de Tennant se resolvió en §27: depende de la lectura de "cartesiana".
2. Cada una paga un precio distinto, y la matriz lo hace visible (`resultados/matriz.md`):
   - la intuicionista no puede decir ∃p (p ∧ ¬Kp) y cae ante la idealización;
   - las restricciones (Tennant, Dummett, LSK, Fan, dinámica) pierden la generalidad de KP;
   - Edgington y Kvanvig vuelven trivial el conocimiento de lo actual;
   - la paraconsistente necesita más de dos grados de falsedad.
3. Los precios son **incomparables** sin un criterio externo: ¿qué vale más, la lógica clásica o la generalidad de KP? El computador no puede decidir eso.
4. En al menos un punto la disputa se reduce **literalmente** a una definición: Williamson contra Tennant. Los dos argumentos son válidos (`williamson_valido`, `tennant_replica`), y el veredicto depende de si "cartesiana" significa consistencia lógica o consistencia necesaria. Es el análogo exacto del "colapso modal" de Gödel/Scott: el computador no elige, pero señala con precisión la bifurcación.

## 3. Lo que se cae (resultados (a) negativos dentro del mapa)

- **La salida por tipos en una semántica extensional** colapsa (`tipos_colapso_extensional`). Para funcionar necesita proposiciones hiperintensionales o un dominio restringido, y entonces es la salida de Fan con otro nombre.
- **La lectura dinámica irrestricta** no salva KP (`din_kp_irrestricta_falla`). Solo sobrevive restringida a hechos.
- **La salida paraconsistente en la LP mínima** no da ignorancia de verdades ordinarias (Z3 más `kp_sin_ignorancia_total`).
- **La intuicionista no escapa de la idealización** (`idealizacion_venganza`, sin lógica clásica), como sostienen Florio y Murzi.
- **La cartesiana (Tennant) cae ante Brogaard y Salerno y ante la idealización** (`brogaard_salerno`, `tennant_idealizacion_cartesiana`).
- **La dinámica cae ante la idealización** si la premisa (2) rige también para lo aprendido por anuncio (`din_idealizacion`).

## 3b. Bordes señalados por la auditoría de Gemini (C2), cerrados en §27

- Si la versión sintáctica de Tennant resultara inconsistente con verdades desconocidas, esa salida pasaría a (a) negativa. Si dependiera de un hecho aún no conocido sobre modelos infinitos, pasaría a (b).
- **Cierre (§27).** Tennant (2001, p. 263) [DIRECTA] define "cartesiana" como "Kϕ no lleva a ⊥ módulo verdades necesarias", sin decir si su propio principio cuenta entre ellas. Hay dos lecturas:
  - **Lectura 1:** la fórmula ψ = (p ∧ ¬Kp) ∨ ◇(p ∧ ¬◇Kp) es cartesiana, y TKP aplicado a ella y a p impide toda verdad desconocida, en modelos de cualquier tamaño y sin lógica clásica. Esta lectura queda refutada: (a) negativo. A diferencia del argumento de Williamson, no usa ningún hecho contingente como "n es par": solo usa la instancia de TKP para p.
  - **Lectura 2:** hay un modelo consistente con verdades desconocidas, así que la restricción sobrevive.
  - Por eso el borde no queda abierto: se cierra en una bifurcación precisa. Para salvar su restricción, Tennant **tiene que** contar las instancias de su propio principio entre las "verdades necesarias". Esa lectura es autorreferente: qué es cartesiana depende del principio que se restringe. Juzgar si esa circularidad es aceptable es filosofía (c), no lógica.
  - **Lógica intuicionista (§29):** las dos lecturas valen igual en semántica intuicionista (`TennantIntuicionista.*`), así que el resultado no depende de la lógica clásica, que Tennant rechaza.
  - **Patrón general (§29):** `semilla_necesaria` muestra que, para que la restricción sea consistente con verdades desconocidas, la base tiene que hacer imposible K◇(q ∧ ¬◇Kq) para toda q cartesiana. Es decir, la base ya tiene que contener, en forma débil, la cognoscibilidad de cada q cartesiana. Parchar solo con las instancias atómicas no basta (`parche_atomico`). La autorreferencia de la lectura 2 no es un capricho: según esta condición, es casi forzosa.
  - **Inmunidad:** las restricciones cuyo criterio se evalúa dentro del modelo (LSK de Wójcik, dominio de Fan) no son vulnerables (`inmunidad`, `lsk_inmune`, `fan_inmune`). La de Dummett tampoco, porque la semilla no es una oración básica. La línea divisoria es si el criterio se juzga con el principio ya vigente o con una lógica más débil.
- **Cierre (§27), paraconsistente.** Con la implicación leída como material (¬x ∨ ◇Kx designado), el resultado es el mismo que con la lectura como orden:
  - en LP no hay verdades desconocidas no contradictorias (`lp_material_sin_verdad_desconocida`, para cadenas de cualquier largo);
  - sí las hay desde 5 valores (`ParaconsistenteMaterial.M1.cert`);
  - en LP sí hay verdades desconocidas contradictorias (gluts) (`ParaconsistenteMaterial.M2.cert`), lo que coincide con la propuesta de Beall de tratar la oración de Fitch como un glut.
  - El descarte ya no depende de la lectura de la implicación.
- El descarte de la paraconsistente en LP mínima depende de leer la implicación como el orden del álgebra.

## 4. ¿Hay algo de (b)?

Sí, en un punto: si la elección entre la salida de Fan (dominio de proposiciones no cerrado bajo ∧) y las demás depende de **qué son las proposiciones**, eso es una pregunta de metafísica de las proposiciones. No se resuelve con lógica.

## 5. Advertencias

- Las citas de textos de pago son indirectas (SEP).
- La versión sintáctica de Tennant ya no está abierta (§27): cae en la lectura 1 y sobrevive en la lectura 2.
- Capacidad (Fara, Fuhrmann) y la versión sintáctica de Dummett no están formalizadas.

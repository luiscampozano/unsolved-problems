# F5 — Matriz de costos: salida × pregunta de la batería (versión final para auditoría, 14-dic-2026)

**Cómo leer una celda:**
- **V**: el teorema o el contramodelo compila en Lean sin `sorry` (nombre entre paréntesis, dentro de `lean/Fitch/`). Los de Isabelle/Nitpick se marcan **Isa**.
- **V-Z3**: lo halló Z3, sin certificado de Lean caso por caso.
- **—**: la pregunta no aplica a esa salida, con la razón en la nota.
- **NF**: no formalizable con las fuentes abiertas.
- ✓ = la salida pasa la prueba; ✗ = no la pasa.

**Preguntas (diario, §3):**
- D1: ¿se bloquea Fitch, es decir, KP (en la forma de la salida) es compatible con verdades desconocidas?
- D2: ¿se puede decir ∃p (p ∧ ¬Kp)?
- D3: ¿KP vale para todas las proposiciones?
- D4: ¿se conservan la factividad y la distribución?
- D5: ¿se conserva la lógica clásica?
- Venganzas: D6, Williamson (2000), y D7, Brogaard y Salerno (2002), solo aplican a restricciones sintácticas (Tennant y Dummett); D8, idealización (Florio y Murzi 2009); D9, Humberstone (1985).
- D10: teoremas inesperados.

| Salida | D1 | D2 | D3 | D4 | D5 | D6–D7 | D8 idealización | D9 Humberstone | D10 (lo inesperado) |
|---|---|---|---|---|---|---|---|---|---|
| **Núcleo (sin salida)** | ✗ V (`Kripke.fitch`, `General.fitch_sep`; Isa `fitch`) | — | ✓ | ✓ | ✓ | — | — | — | Solo se usa ◇⊥ = ⊥ (`CD_implica_DiaBot`); la factividad solo como K¬Kp ⊢ ¬Kp (`fitch_factividad_restringida`); cada pieza es necesaria (`Contramodelos.cert_sin_*`; Isa Nitpick sin factividad) |
| **Intuicionista** (Williamson) | ✓ V con ¬∀p (p → Kp) (`cert_sin_CL`) | ✗ V (`kp_nono_inconsistentes`, sin lógica clásica) | ✓ | ✓ | ✗ | — | ✗ V (`idealizacion_venganza`, sin lógica clásica) | — ⁽¹⁾ | Solo p → ¬¬Kp (`fitch_intuicionista`); Percival: nada queda indecidido (`percival`); réplica (iv) ✓ (`int_williamson_iv`) |
| **Paraconsistente** (Beall) | ✗ V-Z3 en LP de 3 valores; ✓ V desde 5 valores (`cert_paraconsistente`) | ✓ V (5 valores) | ✓ | ✓ | ✗ | — | — ⁽²⁾ | — ⁽¹⁾ | Ninguna verdad queda del todo fuera del conocimiento (`kp_sin_ignorancia_total`) |
| **Cartesiana** (Tennant) | Aproximación semántica: ✓ V (`tennant_tkp`). **Con sintaxis (§27): lectura 1** (consistencia con la lógica base): ✗ V en modelos de cualquier tamaño, sin lógica clásica (`tennant_lectura1_colapso`, `psi_cartesiana`; Isa). **Lectura 2** (consistencia con todas las verdades necesarias, incluido TKP): ✓ V (`tennant_lectura2_consistente`). Ambas lecturas también en semántica intuicionista (`TennantIntuicionista.*`). Semilla general y parche atómico: `Semilla.*` | ✓ (aprox.) | ✗ | ✓ | ✓ | D6: ambos argumentos válidos (`williamson_valido`, `tennant_replica`; Isa) → **elección (c)**. D7: ✗ V (`brogaard_salerno`, `kp_cartesiana_si_p`; Isa) | ✗ V: la conjunción es cartesiana (`tennant_idealizacion_cartesiana`) y la venganza pasa (`idealizacion_venganza`) | — ⁽¹⁾ | La réplica usa el tercero excluido sobre En |
| **Básica** (Dummett) | ✓ V (`dummett_basico`) | ✓ V | ✗ | ✓ | ✓ | D7: ✗ V si Kp cuenta como básica; en el modelo no lo es (`dummett_Kp_no_basica`) → **elección (c)** | ✓ por definición ⁽³⁾ | — ⁽¹⁾ | — |
| **Estable** (Wójcik, LSK) | ✓ V (`lsk_nono`, `lsk_de_condicion`) | ✓ V | ✗ | ✓ | ✓ | — | ✓ V (`Idealizacion.lsk_*`) | — ⁽¹⁾ | Excluye verdades "posiblemente necesariamente desconocidas" (`lsk_moore`) |
| **Dominio restringido** (Fan) | ✓ V local (`fan_*`) y global (`fanG_*`; Isa Nitpick) | ✓ V | ✗ (solo P) | ✓ | ✓ | — | ✓ V (`Idealizacion.fan_*`) | ✓ V (`fh_*`; sin la restricción, `humberstone` es válido) | El modelo publicado vale solo en s (`fan_kp_no_global`) |
| **Actualidad** (Edgington) | ✓ V (`edg_ekp`, `edg_nono`) | ✓ V | ✓, reinterpretada | ✓ | ✓ | — | ✓ V (`edg_idealizacion_bloqueada`) | — ⁽¹⁾ | Saber "Ap" es trivial: vale en todo mundo factivo y serial |
| **No rigidez** (Kvanvig) | ✓ V (`kvanvig_rigidizada`) | ✓ | ✓, reinterpretada | ✓ | ✓ | — | ✓, mismo modelo que Edgington ⁽⁴⁾ | — ⁽¹⁾ | Igual que Edgington |
| **Dinámica** (van Benthem) | ✓ V solo para hechos (`din_hechos_aprendibles`); ✗ V irrestricta (`din_kp_irrestricta_falla`) | ✓ | ✗ (solo hechos) | ✓ | ✓ | — | ✗ V si (2) vale también después de un anuncio (`din_idealizacion`) | — ⁽¹⁾ | Equivale a restringir KP a hechos [interpretación] |
| **Tipos** (Linsky) | ✗ V en semántica extensional (`tipos_colapso_extensional`) | — | — | ✓ | ✓ | — | — | — | Necesita hiperintensionalidad, o un nivel 0 restringido como Fan |
| **Capacidad** (Fara, Fuhrmann) | NF | NF | NF | NF | NF | NF | NF | NF | Sin semántica en fuentes abiertas |

**Notas:**
1. Humberstone no usa KP. Es una paradoja paralela sobre el conocimiento colectivo y sirve para probar si un **diagnóstico** se generaliza: lo hace el de Fan (el dominio de proposiciones no está cerrado bajo ∧). Para las demás salidas no es una prueba de su propia tesis. Una variante algebraica que se probó en la sesión 3 no capturaba la versión "en cada mundo" del teorema de Lean y se descartó sin usarla (diario §23).
2. La semántica algebraica S2, usada para la salida paraconsistente, no tiene agentes. La idealización necesita un predicado sobre agentes; no se formalizó para esta salida.
3. Dummett restringe KP a las oraciones básicas, y "q ∧ nadie idealizado" es compuesta: KP no se le aplica. Se sigue de la definición; no hace falta teorema.
4. La rigidización de Kvanvig da, para esta pregunta, la misma estructura que el operador de actualidad: se sabe el hecho actual sin saber q.

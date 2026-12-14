# F5 — Matriz de costos: salida × pregunta de la batería (estado al 14-dic-2026, sesión 2)

Cada celda dice qué se sabe y con qué respaldo:
- **V**: verificado. El teorema o el contramodelo compila en Lean sin `sorry`; nombre entre paréntesis, dentro de `lean/Fitch/`.
- **V-Z3**: lo halló Z3; Lean no lo certifica caso por caso.
- **NV**: no verificado todavía.
- **—**: la pregunta no aplica a esa salida.

✓ = la salida pasa esa prueba; ✗ = no la pasa.

Preguntas (diario, §3):
- D1: ¿se bloquea Fitch, es decir, KP (en la forma de la salida) es compatible con verdades desconocidas?
- D2: ¿se puede decir "hay una verdad desconocida" como ∃p (p ∧ ¬Kp)?
- D3: ¿KP vale para todas las proposiciones?
- D4: ¿se conservan la factividad y la distribución de K?
- D5: ¿se conserva la lógica clásica?
- D6: Williamson (2000). D7: Brogaard y Salerno (2002). D8: idealización (Florio y Murzi 2009). D9: Humberstone (1985).
- D10: teoremas inesperados.

| Salida | D1 | D2 | D3 | D4 | D5 | D6–D9 (venganzas) | D10 (lo inesperado) |
|---|---|---|---|---|---|---|---|
| **Núcleo (sin salida)** | ✗ V (`Kripke.fitch`, `General.fitch_sep`) | — | ✓ | ✓ | ✓ | — | La parte alética solo aporta ◇⊥ = ⊥ (`CD_implica_DiaBot`); la factividad solo se usa como K¬Kp ⊢ ¬Kp (`fitch_factividad_restringida`); cada pieza es necesaria (`Contramodelos.cert_sin_*`) |
| **Intuicionista** (Williamson) | ✓ V con no omnisciencia ¬∀p (p → Kp) (`cert_sin_CL`) | ✗ V: ∃p (p ∧ ¬Kp) es inconsistente con KP aun sin lógica clásica (`kp_nono_inconsistentes`) | ✓ | ✓ | ✗ | D8: ✗ V, la idealización vale sin lógica clásica (`idealizacion_venganza`). Percival: ✗ V, nada queda indecidido (`percival`); la réplica (iv) ✓ V (`int_williamson_iv`) | Solo p → ¬¬Kp (`fitch_intuicionista`, sin axiomas) |
| **Paraconsistente** (Beall) | ✗ V-Z3 en la LP de 3 valores; ✓ V en cadena de 5 valores (`cert_paraconsistente`) | ✓ V (5 valores) | ✓ | ✓ | ✗ | NV | Con KP, ninguna verdad queda del todo fuera del conocimiento (`kp_sin_ignorancia_total`): en LP toda verdad queda designadamente sabida |
| **Cartesiana** (Tennant): aproximación semántica, y versión sintáctica acotada | ✓ V aproximación (`tennant_tkp`, `tennant_moore_no_cartesiana`); **con sintaxis: ABIERTO.** Hay un modelo de 3 mundos que pasa todas las fórmulas cartesianas de profundidad ≤ 3 (las 14 que fallan son variantes de Moore, `moore_variante_no_se_sabe`), pero **ningún** modelo de 3 mundos pasa las de profundidad 4 (contraejemplo: ¬K¬p ∧ ◇¬Kp), y Z3 no halla **ninguno de hasta 6 mundos** (`z3/tennant_sintactico.py`, `z3/tennant_z3.py`). Los núcleos de choque crecen con el tamaño del modelo (`z3/tennant_nucleo_insat.py`) | ✓ (combinando `tennant_tkp` con `nono_satisfacible`) | ✗ | ✓ | ✓ | D6: el argumento es válido (`williamson_valido`) y la réplica también (`tennant_replica`); **elección (c)**: depende de si "cartesiana" es consistencia lógica o necesaria. D7: ✗ V, la restricción no lo bloquea (`brogaard_salerno`, `kp_cartesiana_si_p`) | La réplica de Tennant usa el tercero excluido sobre En |
| **Básica** (Dummett) | ✓ V: modelo de 3 mundos con p ↔ ◇Kp, ◇ serial y una verdad desconocida (`dummett_basico`) | ✓ V | ✗ (solo básicas) | ✓ | ✓ | D7: ✗ V si Kp cuenta como básica (`brogaard_salerno`); en el modelo, Kp no cumple el bicondicional (`dummett_Kp_no_basica`) | — |
| **Estable** (Wójcik, LSK) | ✓ V (`lsk_nono`, `lsk_de_condicion`) | ✓ V | ✗ | ✓ | ✓ | D8: ✓ V, la bloquea (`Idealizacion.lsk_*`: modelo de 3 estados con LSK para las 8 proposiciones) | Excluye verdades desconocidas que sean "posiblemente necesariamente desconocidas" (`lsk_moore`) |
| **Dominio restringido** (Fan) | ✓ V local (`fan_*`) y **global** (`fanG_*`) | ✓ V | ✗ (solo para P) | ✓ | ✓ | D8: ✓ V, la bloquea: "q ∧ nadie idealizado" queda fuera de P (`Idealizacion.fan_*`). D9: ✓ V, bloquea a Humberstone (`fh_*`; sin restricción, Humberstone es válido: `humberstone`) | En el modelo publicado por Fan, KP vale solo en s (`fan_kp_no_global`); Z3 encontró uno con KP global |
| **Actualidad** (Edgington) | ✓ V (`edg_ekp`, `edg_nono`) | ✓ V | ✓, reinterpretado | ✓ | ✓ | NV | Saber "Ap" es trivial: vale en todo mundo factivo y serial |
| **Dinámica** (van Benthem) | ✓ V solo para hechos (`din_hechos_aprendibles`); ✗ V irrestricta (`din_kp_irrestricta_falla`) | ✓ | ✗ (solo hechos) | ✓ | ✓ | NV | Equivale a restringir KP a proposiciones que no cambian al aprenderse [interpretación] |
| **Tipos** (Linsky) | ✗ V en semántica extensional (`tipos_colapso_extensional`) | — | — | ✓ | ✓ | NV | Necesita proposiciones hiperintensionales o un nivel 0 restringido, como Fan [interpretación] |
| **No rigidez** (Kvanvig) | ✓ V (`kvanvig_rigidizada`) | ✓ | ✓, reinterpretado | ✓ | ✓ | NV | Igual que Edgington: el conocimiento rigidizado es trivial |
| **Capacidad** (Fara, Fuhrmann) | NV: no formalizada; sin semántica leída en fuentes abiertas | | | | | | |

**Pendiente para las sesiones siguientes:**
- celdas NV, sobre todo D8 y D9 para cada salida;
- la versión sintáctica fiel de Tennant y Dummett;
- el segundo motor (Isabelle) para los resultados clave;
- la fase F6 (abogado del diablo) sobre cada celda ✗.

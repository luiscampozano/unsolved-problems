# CSTR, tres especies: biestabilidad en Lean (tres reacciones) y búsqueda con cuatro. Diario

Autor: Ing. Luis Campozano, MBA. Rama `claude/cstr-tres-especies-biestabilidad`. Carpeta `problems/cstr-three-species-directed/`.

**Inicio: 25-dic-2026, 19:55 (Ecuador, UTC-5).** El encargo dejó el tope en blanco ("___ horas"). Se fija **8 horas: tope 03:55 del 26-dic; cierre reservado desde las 02:19.** Si Luis quería otro número, se ajusta.

## Fase 1a. Enunciado y plan (19:55 – 20:00)

**Enunciado que se quiere en Lean** (definiciones ya publicadas, sin cambios: `Bistable`, `IsRx`, `pmr`):

1. `bistable_three_iff`: si todas las reacciones de `N` son de la clase y `N` tiene a lo sumo 3, entonces
   `Bistable N ↔ ∃ m ∈ min23, ∃ s, (red m).image (pmr s) ⊆ N`, donde `min23` son 261 redes: los 10 átomos de dos reacciones y 251 de tres.
2. `minimal_three_iff`: una red de la clase con 3 reacciones es biestable y ninguna subred propia lo es si y solo si es, salvo permutación, una de las 251.
3. `min3_count`: son 251, ninguna es permutación de otra, y 78 son átomos.

**Plan.**

- **1b.** Testigos: el mismo comprobador `Hur` con fracciones, sobre una lista de reacciones en vez de un átomo.
- **1c.** Herencia: con los dos estados distintos en las tres especies, se fijan los estados, se agregan constantes `t` pequeñas y se despejan `d = A/(l-1)`, `u = B/(l-1)`. Todo es continuo en `t` y las condiciones de Routh–Hurwitz son estrictas.
- **1d.** Una red de 3 reacciones que es multiestacionaria es un átomo de tres (ya decidido) o contiene un átomo de dos. Si este es biestable, 1c. Si no, salvo permutación es (átomo q < 12) + una reacción: 12 × 84 casos que el núcleo reparte por tablas.
- **1e. Punto difícil, vía nueva sin función implícita.** En unidades donde un estado es (1,1,1), sea E el conjunto de especies con razón `l_e = 1`. Se mueve `l(t) = l + t v`, `K(t) = K + t κ` y se despeja `d_e(t) = A_e(t)/(l_e(t) - 1)`. Como `A_e(0) = 0`, el cociente tiende a `A_e'(0)/v_e`; basta escoger `κ`, `v` (un sistema lineal pequeño) para que ese límite sea `d_e`. Así dos estados con determinantes negativos que coinciden en E se cambian por otros que no coinciden, salvo que E sea autónomo. Es el Lema 14 con una curva explícita: solo pide límites en una variable. Además usa solo `det < 0`, no la estabilidad.
- **1d bis.** Las 36 de la cúbica: el argumento del átomo 113 con parámetros. Las 26 de dos especies: `det J(x) + det J(y) = det(ΔJ)/2` en 2 × 2.


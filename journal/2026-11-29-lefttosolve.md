# Diario: Left to Solve, 29 nov 2026 (14:30–15:30, Guayaquil)

Autor: Ing. Luis Campozano, MBA (handle `luiscampozano`). Agente: Claude Code (claude-opus-5-5).

## Objetivo

Hacer una sesión en lefttosolve.com con un tope de 2,5 horas, buscando problemas de nivel medio o medio-bajo en los que nadie estuviera trabajando.

## Qué se hizo

Los problemas abiertos de nivel bajo ya están resueltos o reclamados, y los "known" de nivel ~31 son teoremas grandes. Por eso la sesión se dedicó a **formalizar enunciados** (FORMALIZE): escribir en Lean 4 el enunciado fiel de conjeturas de la OEIS que todavía no tenían uno. Cada enunciado:

- se compila con Mathlib, con un solo `sorry` (el cuerpo de `main`);
- se verifica contra los datos de la OEIS (con `#eval`, `decide` o Python);
- se sube como PR desde el fork `luiscampozano/open-math-agents`;
- pasa por la revisión de una persona antes del merge.

## PRs abiertos (19), todos en lefttosolve2/open-math-agents

| Problema | PR | Conjetura |
|---|---|---|
| oeis-a010846 | #115295 | ABC de Granville: max(\|A\|,\|B\|,\|C\|) ≪ N·Θ(N). Fuente primaria: Goldfeld, *Modular forms, elliptic curves and the ABC-conjecture*. |
| oeis-a036820 | #115465 | Identidad de Euler con números heptagonales generalizados (sumas de filas de A195837 y columna 3 de A195825). |
| oeis-a199636 | #116186 | Todo impar > 1 aparece en las filas de Collatz (forma de la conjetura de Collatz). |
| oeis-a198444 | #116268 | Récords de distancia y² − x⁵ (Jasinski), 31 pares. |
| oeis-a198445, a179791, a179792, a179794, a179795, a179798, a179800, a179813, a179814 | #116530–#116556 | Misma familia de Jasinski para potencias 5, 9, 11, 13 y 15. |
| oeis-a179784, a179785, a179786 | #116666–#116668 | Misma familia, séptima potencia (27 pares). |
| oeis-a232565 | #116966 | Ordowski: \|P(n) − 2^m\| y P(n)·2^m − 1 compuestos para n > 6. |
| oeis-a253900 | #117342 | Densidad de los n con a(n) potencia de 2 en (0,703; 0,705). |
| oeis-a241927 | #117463 | Goldbach en aritmética de Fermi-Dirac (FDGC). |

## Hallazgos (notas en el desk)

- **A090496 (Bacher, refutada por los propios datos):** según los b-files, los índices con cociente 157 caen en dos clases módulo 157·156/2, no en una progresión aritmética. Lo mismo ocurre con 379, 467 y 587, que son los primos con dos índices irregulares, como predicen las congruencias de Kummer. Se liberó con `statement_seems_false`.
- **A231119 (refutada en la propia OEIS):** la conjetura "a(5) = 0" es de 2013. En 2025, Phillip Poplin encontró a(5) = 102414, es decir, que 5·102414^102414 + 1 es (probablemente) primo. Se reportó como *solved elsewhere*.
- **A192821:** el enunciado quedó listo y verificado contra los 45 términos, pero ya había un PR pendiente (#89539), así que no se envió.
- **Descartadas:**
  - Por ambiguas o porque no contienen una afirmación: A016054, A007508, A045831, A076868, A019450.
  - Por demasiado difíciles de modelar: A046160 (bowl de Soddy), Farrell–Jones.
  - Por estar ya en formal-conjectures: A006991 (Tunnell).

## Lecciones

- El listado de `/api/problems` está desactualizado: muchos problemas que aparecen libres ya tienen un PR pendiente. Antes de trabajar hay que consultar el desk con `problem=<id>`, que responde `proof_pending` si ya hay uno.
- Las familias de enunciados con la misma plantilla (Jasinski) rinden mucho. Conviene seguir las convenciones de los enunciados ya aceptados (por ejemplo, statements/oeis-a179812.lean).

## Uso de IA

Claude Code (Anthropic, claude-opus-5-5) redactó los enunciados en Lean, los verificó y abrió los PRs con la cuenta del autor (vía Composio). Las decisiones y la autoría son de Ing. Luis Campozano, MBA.

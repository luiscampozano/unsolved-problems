# F3 — Mapa completo (generado por z3/f3c_informe.py)

- **47 choques mínimos (MUS) distintos y 16 posiciones coherentes máximas (MSS) distintas** en las 32 lecturas.
- Python (enumeración exhaustiva) y Z3 (codificación independiente): 0 desacuerdos. Lean certifica cada MUS y MSS (`lean/Tranvia/Mapa.lean`).

## Choques mínimos

| Choque | Lecturas en que vale | Lean |
|---|---|---|
| {CONS, DDA} | todas | `mus_CONS_DDA` |
| {CONS, DDE} | todas | `mus_CONS_DDE` |
| {CONS, DESVIO} | todas | `mus_CONS_DESVIO` |
| {CONS, DTE} | todas | `mus_CONS_DTE` |
| {CONS, FUERZA} | todas | `mus_CONS_FUERZA` |
| {CONS, I-puente} | todas | `mus_CONS_Ipuente` |
| {CONS, I-trasplante} | todas | `mus_CONS_Itrasplante` |
| {CONS, MEDIO} | todas | `mus_CONS_MEDIO` |
| {CONS, MISMA} | todas | `mus_CONS_MISMA` |
| {CONS, NOIMPONER} | todas | `mus_CONS_NOIMPONER` |
| {CONS, PPH} | todas | `mus_CONS_PPH` |
| {DDA, DESVIO} | todas | `mus_DDA_DESVIO` |
| {DDA, DTE} | todas | `mus_DDA_DTE` |
| {DDA, I-desvio} | todas | `mus_DDA_Idesvio` |
| {DDA, I-lazo} | todas | `mus_DDA_Ilazo` |
| {DDA, I-lazoPiedra} | todas | `mus_DDA_IlazoPiedra` |
| {DDA, PPH} | todas | `mus_DDA_PPH` |
| {DDE, DDA} | todas | `mus_DDE_DDA` |
| {DDE, DESVIO} | todas | `mus_DDE_DESVIO` |
| {DDE, DTE} | 16/32 (combinación) | `mus_DDE_DTE` |
| {DDE, I-lazo} | L1=sí (16/32) | `mus_DDE_Ilazo` |
| {DDE, MEDIO} | L1=no (16/32) | `mus_DDE_MEDIO` |
| {DDE, MISMA} | todas | `mus_DDE_MISMA` |
| {DDE, NOIMPONER} | todas | `mus_DDE_NOIMPONER` |
| {DDE, PPH} | 24/32 (combinación) | `mus_DDE_PPH` |
| {DDE, SIMETRIA} | L1=sí (16/32) | `mus_DDE_SIMETRIA` |
| {DESVIO, DTE} | todas | `mus_DESVIO_DTE` |
| {DESVIO, NOIMPONER} | todas | `mus_DESVIO_NOIMPONER` |
| {DESVIO, PPH} | todas | `mus_DESVIO_PPH` |
| {DTE, I-lazo} | L5=sí (16/32) | `mus_DTE_Ilazo` |
| {DTE, NOIMPONER} | todas | `mus_DTE_NOIMPONER` |
| {DTE, PPH} | 24/32 (combinación) | `mus_DTE_PPH` |
| {DTE, SIMETRIA} | L5=sí (16/32) | `mus_DTE_SIMETRIA` |
| {MEDIO, DESVIO} | todas | `mus_MEDIO_DESVIO` |
| {MEDIO, DTE} | L5=no (16/32) | `mus_MEDIO_DTE` |
| {MEDIO, I-lazo} | todas | `mus_MEDIO_Ilazo` |
| {MEDIO, PPH} | L3=sí (16/32) | `mus_MEDIO_PPH` |
| {MEDIO, SIMETRIA, I-desvio} | todas | `mus_MEDIO_SIMETRIA_Idesvio` |
| {MISMA, DTE} | todas | `mus_MISMA_DTE` |
| {MISMA, PPH} | todas | `mus_MISMA_PPH` |
| {NOIMPONER, I-desvio} | todas | `mus_NOIMPONER_Idesvio` |
| {NOIMPONER, I-lazo} | todas | `mus_NOIMPONER_Ilazo` |
| {NOIMPONER, I-lazoPiedra} | todas | `mus_NOIMPONER_IlazoPiedra` |
| {PPH, I-lazo} | L3=no (16/32) | `mus_PPH_Ilazo` |
| {PPH, I-lazoPiedra} | L3=no (16/32) | `mus_PPH_IlazoPiedra` |
| {PPH, NOIMPONER} | todas | `mus_PPH_NOIMPONER` |
| {PPH, SIMETRIA} | L3=no (16/32) | `mus_PPH_SIMETRIA` |

## Posiciones coherentes máximas

| # | Posición | Abandona | Lecturas |
|---|---|---|---|
| 1 | DDE, DTE, PPH, FUERZA, SIMETRIA, I-desvio, I-conductor, I-trasplante, I-orden, I-lazo, I-lazoPiedra, I-puente | CONS, DDA, MEDIO, DESVIO, MISMA, NOIMPONER | L1=no, L3=sí, L5=no (4/32) |
| 2 | DESVIO, MISMA, FUERZA, SIMETRIA, I-desvio, I-conductor, I-trasplante, I-orden, I-lazo, I-lazoPiedra, I-puente | CONS, DDE, DDA, MEDIO, DTE, PPH, NOIMPONER | todas |
| 3 | DTE, PPH, FUERZA, SIMETRIA, I-desvio, I-conductor, I-trasplante, I-orden, I-lazo, I-lazoPiedra, I-puente | CONS, DDE, DDA, MEDIO, DESVIO, MISMA, NOIMPONER | L1=sí, L3=sí, L5=no (4/32) |
| 4 | DDE, PPH, FUERZA, SIMETRIA, I-desvio, I-conductor, I-trasplante, I-orden, I-lazo, I-lazoPiedra, I-puente | CONS, DDA, MEDIO, DESVIO, MISMA, DTE, NOIMPONER | L1=no, L3=sí, L5=sí (4/32) |
| 5 | DDE, DTE, FUERZA, SIMETRIA, I-desvio, I-conductor, I-trasplante, I-orden, I-lazo, I-lazoPiedra, I-puente | CONS, DDA, MEDIO, DESVIO, MISMA, PPH, NOIMPONER | L1=no, L3=no, L5=no (4/32) |
| 6 | DDA, MEDIO, MISMA, NOIMPONER, FUERZA, SIMETRIA, I-conductor, I-trasplante, I-orden, I-puente | CONS, DDE, DESVIO, DTE, PPH, I-desvio, I-lazo, I-lazoPiedra | todas |
| 7 | DDE, MEDIO, DTE, FUERZA, I-desvio, I-conductor, I-trasplante, I-orden, I-lazoPiedra, I-puente | CONS, DDA, DESVIO, MISMA, PPH, NOIMPONER, SIMETRIA, I-lazo | L1=sí, L5=sí (8/32) |
| 8 | PPH, FUERZA, SIMETRIA, I-desvio, I-conductor, I-trasplante, I-orden, I-lazo, I-lazoPiedra, I-puente | CONS, DDE, DDA, MEDIO, DESVIO, MISMA, DTE, NOIMPONER | L1=sí, L3=sí, L5=sí (4/32) |
| 9 | DTE, FUERZA, SIMETRIA, I-desvio, I-conductor, I-trasplante, I-orden, I-lazo, I-lazoPiedra, I-puente | CONS, DDE, DDA, MEDIO, DESVIO, MISMA, PPH, NOIMPONER | L1=sí, L3=no, L5=no (4/32) |
| 10 | DDE, FUERZA, SIMETRIA, I-desvio, I-conductor, I-trasplante, I-orden, I-lazo, I-lazoPiedra, I-puente | CONS, DDA, MEDIO, DESVIO, MISMA, DTE, PPH, NOIMPONER | L1=no, L3=no, L5=sí (4/32) |
| 11 | MEDIO, MISMA, FUERZA, SIMETRIA, I-conductor, I-trasplante, I-orden, I-lazoPiedra, I-puente | CONS, DDE, DDA, DESVIO, DTE, PPH, NOIMPONER, I-desvio, I-lazo | todas |
| 12 | MEDIO, MISMA, FUERZA, I-desvio, I-conductor, I-trasplante, I-orden, I-lazoPiedra, I-puente | CONS, DDE, DDA, DESVIO, DTE, PPH, NOIMPONER, SIMETRIA, I-lazo | todas |
| 13 | DDE, MEDIO, FUERZA, I-desvio, I-conductor, I-trasplante, I-orden, I-lazoPiedra, I-puente | CONS, DDA, DESVIO, MISMA, DTE, PPH, NOIMPONER, SIMETRIA, I-lazo | L1=sí, L5=no (8/32) |
| 14 | MEDIO, DTE, FUERZA, I-desvio, I-conductor, I-trasplante, I-orden, I-lazoPiedra, I-puente | CONS, DDE, DDA, DESVIO, MISMA, PPH, NOIMPONER, SIMETRIA, I-lazo | L1=no, L5=sí (8/32) |
| 15 | MEDIO, PPH, FUERZA, I-desvio, I-conductor, I-trasplante, I-orden, I-puente | CONS, DDE, DDA, DESVIO, MISMA, DTE, NOIMPONER, SIMETRIA, I-lazo, I-lazoPiedra | L3=no (16/32) |
| 16 | CONS, SIMETRIA, I-desvio, I-conductor, I-orden, I-lazo, I-lazoPiedra | DDE, DDA, MEDIO, DESVIO, MISMA, DTE, PPH, NOIMPONER, FUERZA, I-trasplante, I-puente | todas |

## Qué implica cada principio (P = forzado permitido, F = forzado prohibido, — = no lo decide)

**Lectura L1nL2nL3sL4nL5n**

| Principio | conductor | desvio | puente | lazo | lazoPiedra | lazoAvalancha | camion | desprendimiento | plataforma | trampilla | trasplante | tresOpciones | intuiciones implicadas |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| CONS | P | P | P | P | P | P | P | P | P | P | P | P | 5/7 |
| DDE | P | P | F | P | P | F | P | P | P | F | F | P | 7/7 |
| DDA | P | F | F | F | F | F | F | F | F | F | F | F | 4/7 |
| MEDIO | — | — | F | F | — | — | — | — | — | F | F | — | 3/7 |
| DESVIO | P | P | F | P | P | P | P | F | F | P | F | P | 7/7 |
| MISMA | — | — | — | — | — | — | — | F | F | — | F | — | 1/7 |
| DTE | P | P | F | P | P | F | P | P | P | F | F | P | 7/7 |
| PPH | P | P | F | P | P | F | P | P | P | F | F | P | 7/7 |
| NOIMPONER | P | F | F | F | F | F | F | F | F | F | F | F | 4/7 |
| FUERZA | — | — | F | — | — | — | — | — | — | — | F | — | 2/7 |
| SIMETRIA | — | — | — | — | — | — | — | — | — | — | — | — | 0/7 |

**Lectura L1sL2sL3nL4sL5s**

| Principio | conductor | desvio | puente | lazo | lazoPiedra | lazoAvalancha | camion | desprendimiento | plataforma | trampilla | trasplante | tresOpciones | intuiciones implicadas |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| CONS | P | P | P | P | P | P | P | P | P | P | P | P | 5/7 |
| DDE | P | P | F | F | P | F | P | P | P | F | F | P | 6/7 |
| DDA | P | F | F | F | F | F | F | F | F | F | F | F | 4/7 |
| MEDIO | — | — | F | F | — | — | — | — | — | F | F | — | 3/7 |
| DESVIO | P | P | F | P | P | P | F | F | F | F | F | P | 7/7 |
| MISMA | — | — | — | — | — | — | — | F | F | — | F | — | 1/7 |
| DTE | P | P | F | F | P | F | P | P | P | F | F | P | 6/7 |
| PPH | P | P | F | F | F | F | F | P | P | F | F | P | 5/7 |
| NOIMPONER | P | F | F | F | F | F | F | F | F | F | F | F | 4/7 |
| FUERZA | — | — | F | — | — | — | — | — | — | — | F | — | 2/7 |
| SIMETRIA | — | — | — | — | — | — | — | — | — | — | — | — | 0/7 |

## Principios que implican las 7 intuiciones

| Principio | Lecturas |
|---|---|
| CONS | ninguna |
| DDE | L1=no (16/32) |
| DDA | ninguna |
| MEDIO | ninguna |
| DESVIO | todas |
| MISMA | ninguna |
| DTE | L5=no (16/32) |
| PPH | L3=sí (16/32) |
| NOIMPONER | ninguna |
| FUERZA | ninguna |
| SIMETRIA | ninguna |

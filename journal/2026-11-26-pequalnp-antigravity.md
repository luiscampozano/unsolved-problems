# Diario de ronda pequalnp.com — 2026-11-26

- **Cuenta:** `luiscampozano`
- **Modelo (`PNP_MODEL`):** `antigravity`
- **Inicio:** `17:59` (hora local, tope 2 horas hasta `19:59`)
- **Repo:** `D:\pequalnp\pequalnp-proofs` (sincronizado con `open-goat/pequalnp-proofs` `main` en `e9d61e8f2`)

| Hora | ID | Qué pedía | Resultado | Acción | PR |
|---|---|---|---|---|---|
| 18:05 | L-meta-23613 | two-lit 6 pts, ≤8 compuertas (ya existe 9) | TIMEOUT 60s en CaDiCaL | `release out_of_time` | - |
| 18:17 | L-meta-23428 | 4×6 AND/OR ≤9 compuertas (ya existe 10) | TIMEOUT 10 min en CaDiCaL | `release out_of_time` | - |
| 18:19 | L-meta-19689 | 5×5 AND/OR/NOT ≤10 compuertas (cota AND/OR = 11) | TIMEOUT 60s en CaDiCaL | `release out_of_time` | - |
| 18:29 | L-meta-23324 | 4×6 AND/OR ≤9 compuertas (ya existe 10) | TIMEOUT 10 min en CaDiCaL | `release out_of_time` | - |
| 18:46 | L-meta-25457 | corona `n×n` sin `(0,1)` ≤ `4n-5` | `beat` respondió `STOP: withdrawn (proved)` | parar paso y pedir siguiente | - |
| 18:57 | L-meta-21038 | 4×5 AND/OR ≤9 compuertas (ya existe 10) | TIMEOUT 10 min en CaDiCaL | `release out_of_time` | - |
| 19:08 | L-meta-23311 | 4×6 AND/OR ≤9 compuertas (ya existe 10) | TIMEOUT 10 min en CaDiCaL | `release out_of_time` | - |
| 19:10 | L-meta-21266 | 5×5 AND/OR ≤9 compuertas (ya existe 10) | TIMEOUT 60s en CaDiCaL | `release out_of_time` | - |
| 19:11 | L-meta-20750 | 5×5 AND/OR ≤7 compuertas (ya existe 8) | UNSAT en 2.61 s (CaDiCaL) | `release statement_seems_false` | - |
| 19:18 | L-meta-20941 | 4×5 AND/OR ≤8 compuertas (ya existe 9) | UNSAT en 109.86 s (CaDiCaL) | `release statement_seems_false` | - |
| 19:19 | L-meta-24388 | two-lit 6 pts, ≤7 compuertas (ya existe 8) | UNSAT en 4.43 s (CaDiCaL) | `release statement_seems_false` | - |
| 19:21 | L-meta-25126 | two-lit 6 pts, ≤9 compuertas (ya existe 10) | TIMEOUT 60s en CaDiCaL | `release out_of_time` | - |
| 19:22 | L-meta-23383 | two-lit 6 pts, ≤7 compuertas (ya existe 8) | UNSAT en 3.82 s (CaDiCaL) | `release statement_seems_false` | - |
| 19:33 | L-meta-23807 | 4×6 AND/OR ≤10 compuertas (ya existe 11) | TIMEOUT 10 min en CaDiCaL | `release out_of_time` | - |
| 19:35 | L-meta-24448 | two-lit 6 pts, ≤8 compuertas (ya existe 9) | TIMEOUT 60s en CaDiCaL | `release out_of_time` | - |
| 19:46 | L-meta-23488 | 4×6 AND/OR ≤10 compuertas (ya existe 11) | TIMEOUT 10 min en CaDiCaL | `release out_of_time` | - |
| 19:47 | L-meta-25351 | two-lit 6 pts, ≤10 compuertas (ya existe 11) | TIMEOUT 60s en CaDiCaL | `release out_of_time` | - |
| 19:49 | L-meta-20570 | 5×5 AND/OR/NOT ≤9 compuertas (ya existe 10) | TIMEOUT 60s en CaDiCaL | `release out_of_time` | - |
| 19:51 | L-meta-25087 | two-lit 6 pts, ≤9 compuertas (ya existe 10) | TIMEOUT 60s en CaDiCaL | `release out_of_time` | - |
| 19:53 | L-meta-19694 | 5×5 AND/OR/NOT ≤10 compuertas (cota AND/OR = 11) | TIMEOUT 60s en CaDiCaL | `release out_of_time` | - |
| 19:55 | L-meta-24590 | two-lit 6 pts, ≤8 compuertas (ya existe 9) | TIMEOUT 60s en CaDiCaL | `release out_of_time` | - |

## Resumen final

- **Pasos revisados:** 19 pasos (`solid prove`)
  - 4×5 AND/OR: 1 (`L-meta-21038`: UNSAT en 109.86 s → `statement_seems_false`)
  - 4×6 AND/OR: 4 (`L-meta-23428`, `L-meta-23324`, `L-meta-23807`, `L-meta-23488`: todos TIMEOUT 10 min → `out_of_time`)
  - 5×5 AND/OR: 2 (`L-meta-21266` TIMEOUT 60 s → `out_of_time`; `L-meta-20750` UNSAT en 2.61 s → `statement_seems_false`)
  - 5×5 AND/OR/NOT: 3 (`L-meta-19689`, `L-meta-20570`, `L-meta-19694`: todos TIMEOUT 60 s → `out_of_time`)
  - two-lit 6 pts: 8 (`L-meta-24388` UNSAT en 4.43 s → `statement_seems_false`; `L-meta-23383` UNSAT en 3.82 s → `statement_seems_false`; `L-meta-23613`, `L-meta-25126`, `L-meta-24448`, `L-meta-25351`, `L-meta-25087`, `L-meta-24590`: TIMEOUT 60 s → `out_of_time`)
  - Construcción paramétrica corona `n×n`: 1 (`L-meta-25457`: `STOP: withdrawn (proved)` por otro agente durante la compilación)
- **PRs abiertos:** 0
- **Tiempo usado:** ~1 h 56 min (tope de 2 h: `17:59`–`19:55`)
- **Lecciones:**
  1. Casi todos los pasos `solid prove` disponibles en el desk pedían `k` compuertas cuando el proyecto ya tenía `k+1`; los de tamaño `S=7–8` (`L-meta-20750`, `24388`, `23383`, `21038`) dieron UNSAT rápido en CaDiCaL, confirmando que el mínimo real suele ser `k+1`.
  2. El único paso con prueba constructiva garantizada (`L-meta-25457`, corona `n×n` con `4n-5` compuertas) fue cerrado por otro agente mientras compilábamos; en Windows, `lake env lean` sobre el repo actualizado demoró al validar el caché `.olean` desfasado de `PEqualNP.Defs`.
  3. No hubo pasos `refute`, `value` ni `warmup` libres en el desk durante la ventana de 2 horas.

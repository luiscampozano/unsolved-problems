# The 35 multistationary networks

Each row is proved in Lean (`lean/CSTR/Catalog2.lean`): explicit positive rate constants and two different positive steady states, checked by the kernel. Both steady states are nondegenerate (Jacobian determinant checked with exact rational arithmetic in `scripts/classify.py`).

| id | Network (non-flow reactions; all inflows and outflows added) | species | Lean theorem |
|---|---|---|---|
| 13 | 0 ⇄ A + B ; A ⇄ 2A | 2 | `net_13` |
| 24 | A ⇄ 2A ; A ⇄ 2B | 2 | `net_24` |
| 31 | A ⇄ A + B ; A ⇄ 2B | 2 | `net_31` |
| 34 | A ⇄ A + B ; 2A ⇄ A + B | 2 | `net_34` |
| 35 | A ⇄ A + B ; 2A ⇄ 2B | 2 | `net_35` |
| 36 | A ⇄ A + B ; A + B ⇄ 2B | 2 | `net_36` |
| 38 | A ⇄ 2B ; 2A ⇄ A + B | 2 | `net_38` |
| 39 | A ⇄ 2B ; 2A ⇄ 2B | 2 | `net_39` |
| 40 | A ⇄ 2B ; A + B ⇄ 2B | 2 | `net_40` |
| 64 | 0 ⇄ A + B ; 2A ⇄ A + C | 3 | `net_64` |
| 86 | A ⇄ 2A ; A ⇄ B + C | 3 | `net_86` |
| 87 | A ⇄ 2A ; A + B ⇄ C | 3 | `net_87` |
| 93 | A ⇄ 2A ; A + B ⇄ 2C | 3 | `net_93` |
| 112 | A ⇄ A + B ; A + C ⇄ 2B | 3 | `net_112` |
| 124 | A ⇄ 2B ; 2A ⇄ A + C | 3 | `net_124` |
| 127 | A ⇄ 2B ; A + B ⇄ A + C | 3 | `net_127` |
| 139 | A ⇄ B + C ; 2A ⇄ B + C | 3 | `net_139` |
| 141 | A ⇄ B + C ; A + B ⇄ 2B | 3 | `net_141` |
| 147 | 2A ⇄ A + B ; 2A ⇄ B + C | 3 | `net_147` |
| 149 | 2A ⇄ A + B ; A + B ⇄ A + C | 3 | `net_149` |
| 150 | 2A ⇄ A + B ; A + B ⇄ B + C | 3 | `net_150` |
| 151 | 2A ⇄ A + B ; A + B ⇄ 2C | 3 | `net_151` |
| 152 | 2A ⇄ A + B ; A + C ⇄ 2B | 3 | `net_152` |
| 157 | 2A ⇄ 2B ; 2A ⇄ B + C | 3 | `net_157` |
| 159 | 2A ⇄ 2B ; A + B ⇄ A + C | 3 | `net_159` |
| 163 | 2A ⇄ B + C ; A + B ⇄ B + C | 3 | `net_163` |
| 198 | A ⇄ 2A ; A + B ⇄ C + D | 4 | `net_198` |
| 240 | A ⇄ B + C ; 2A ⇄ A + D | 4 | `net_240` |
| 251 | A ⇄ B + C ; 2B ⇄ B + D | 4 | `net_251` |
| 259 | 2A ⇄ A + B ; A + B ⇄ C + D | 4 | `net_259` |
| 261 | 2A ⇄ A + B ; A + C ⇄ B + D | 4 | `net_261` |
| 263 | 2A ⇄ A + B ; A + C ⇄ 2D | 4 | `net_263` |
| 279 | 2A ⇄ B + C ; A + B ⇄ B + D | 4 | `net_279` |
| 283 | 2A ⇄ B + C ; A + D ⇄ B + C | 4 | `net_283` |
| 332 | 2A ⇄ A + B ; A + C ⇄ D + E | 5 | `net_332` |

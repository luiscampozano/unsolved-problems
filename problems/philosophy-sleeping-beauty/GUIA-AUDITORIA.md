# Guía para auditar "La Bella Durmiente, formalizada"

**Qué se afirma:** un mapa verificado por máquina de 12 principios del debate de la Bella Durmiente, más 18 teoremas en Lean 4 (sin `sorry`). Ver el paper: `paper/main_es.tex` y `paper/main.tex`.

## Archivos

| Qué | Dónde |
|---|---|
| Principios, con su cita y página | `textos/principios.md` |
| Objeciones y clasificación (a/b/c) | `textos/abogado_del_diablo.md` |
| Mapa Z3 (4096 subconjuntos, MUS/MSS, chequeos) | `z3/mapa_principios.py` → `resultados/f3_mus_mss.md`, `resultados/f3_mapa.json` |
| Cruce Lean ↔ Z3 y 8 sabotajes | `z3/cruce_lean_y_sabotaje.py` → `resultados/f6_cruce_sabotaje.json` |
| Teoremas | `lean/SleepingBeauty/Principios.lean`; `lean/Axiomas.lean` imprime sus axiomas |
| Simulación de frecuencias | `sim/frecuencias.py` → `resultados/f5_frecuencias.json` |
| Pre-registro y diario | `journal/2026-12-14-filosofia-bella-durmiente.md` (secciones 8.1 y 9) |

## Reproducir

```bash
bash reproducir.sh               # todo; Lean descarga la caché de Mathlib (~5 GB)
SIN_LEAN=1 bash reproducir.sh    # solo Z3 y la simulación (~30 s)
```

Debe terminar en `TODO OK`.

## Pruebas de sabotaje sugeridas

1. **Cambia una restricción en Z3.** En `z3/mapa_principios.py`, cambia `E1` a `Pp == Q(1, 3)` y corre el script. Algún chequeo debe pasar a NO, y `reproducir.sh` debe fallar por la diferencia en `resultados/`.
2. **Rompe una prueba en Lean.** En `Principios.lean`, cambia la conclusión de `ackermans_tercio` a `c.wh1 = 1/4`. `lake build` debe fallar.
3. **Corrompe un modelo-testigo.** En `Principios.lean`, cambia `dh2 := 1/3` por `dh2 := 1/4` en `lewis_sin_nada_sueno`. Fallan Lean (`norm_num`) y el cruce de Z3.
4. **Prueba de fidelidad (no se puede automatizar).** Compara cada fila de `textos/principios.md` con el texto original de Elga (2000), Lewis (2001) y Ackermans (2026). Pregunta clave: ¿la forma matemática dice lo mismo que el autor?

## Puntos donde más conviene dudar

- **COND-D.** ¿Es legítimo condicionar al despertar con evidencia no particional? Ver Bradley 2003, Schoenfield 2017 y Ackermans §2.3.
- **NADA-SUEÑO.** ¿Aceptaría Lewis aplicar L1 al sueño?
- **Clasificación de Ackermans "entre (a) y (c)".** Es interpretación, no un teorema.
- **H-D (Luna).** Solo se verificó el núcleo trivial; el paso sustantivo está marcado NO VERIFICADO.

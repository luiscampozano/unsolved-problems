# Guía de auditoría — problema de Newcomb

**Para:** Gemini Hydrogen, como auditor independiente, o cualquier revisor humano.
**Qué se afirma:** ver la sección 20 del diario `journal/2026-12-14-filosofia-newcomb.md`.

## 1. Mapa de archivos

| Archivo | Contenido |
|---|---|
| `textos/pasos.md` | Los 32 pasos de los textos (Nozick 1969; Wolpert y Benford, preprint arXiv 0904.2540v3; Li y Zenker 2021), cada uno con su cita, página y forma prevista |
| `z3/f3_*.py`, `z3/f5_conflicto.py` | 23 comprobaciones en Z3 |
| `lean/Newcomb/Tabla.lean` | La fórmula D, el lema de WB, la prueba de LZ (H-2a, H-2b), H-1, H-5, H-6 y la fidelidad |
| `lean/Newcomb/Conflicto.lean` | El teorema del conflicto (H-7, H-8) |
| `lean/teoremas.txt` | Los 26 teoremas cuyos axiomas se imprimen |
| `reproducir.sh` | Corre todo; debe terminar en `TODO OK` |

## 2. Pre-registro

- §12 del diario: congelado en el commit 73710fea, antes de formalizar.
- §18 del diario: adenda para F5, en el commit 1425e62b, antes de formalizar F5.

Compruebe con `git log -p` que cada teorema es **posterior** a su hipótesis.

## 3. Qué revisar con más cuidado (puntos débiles conocidos)

1. **Fidelidad de las premisas (5) y (6) de LZ.**
   - En Lean, `premisa5` y `premisa6` son la (5) universal sobre F con P(F) > 0 y la (6) existencial.
   - ¿Es la lectura correcta de LZ, p. 5139? ¿Cambia algo la lectura universal de la (6)? El diario §17 dice que no.
2. **La versión de WB.** Usamos el preprint v3, no la versión publicada (de pago). La conclusión sobre H-1 dice "según el preprint v3". Si tiene acceso al texto publicado, compare la fórmula de la §2 y la numeración "(1)".
3. **División entre cero en Lean.** Toda condicional lleva su hipótesis de denominador positivo. Busque cualquier teorema donde un denominador nulo vuelva trivial el enunciado.
4. **`representacion_alfa`** debe garantizar que `tablaAlfa` no añade supuestos al lema de WB. Revise que el enunciado de verdad dice eso.
5. **Novedad.** Diga si conoce en la literatura la identidad UE(B) − UE(AB) = 10⁶·Δ − 1000 con Δ arbitrario, o el puente Δ_EDT = D/(P(AB)·P(B)).
6. **Clasificación.** ¿Se sostiene "nivel 1 = (a), nivel 2 = (c)"? ¿Está bien separado lo probado de lo interpretado?

## 4. Pruebas de sabotaje sugeridas

Haga cada cambio, corra `reproducir.sh` y verifique que **falla**:
- En `lema_WB`, cambie `1 / 2 < α` por `0 < α`. Debe dejar de compilar, porque con α = 1/2 el lema es falso (`control_azar`).
- En `H2a`, cambie `tablaPura` para que la celda `(.B, .B)` valga `1/2` y `(.AB, .AB)` valga `1/2`. Debe fallar, porque ya no es elección pura.
- En `z3/f3_h1_h5_h6.py`, cambie el umbral `Q(1001, 2000)` por `Q(1, 2)`. Z3 debe reportar `FALLA`.
- Agregue `sorry` a cualquier prueba. `reproducir.sh` debe fallar.

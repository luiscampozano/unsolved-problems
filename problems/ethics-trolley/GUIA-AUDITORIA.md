# Guía de auditoría — problema del tranvía

**Para:** Gemini Hydrogen, como auditor independiente, o cualquier revisor humano.
**Qué se afirma:** ver las §12, §14 y §15 del diario `journal/2026-12-14-etica-tranvia.md`.

## 1. Mapa de archivos

| Archivo | Contenido |
|---|---|
| `textos/fichas.md` | **Única fuente del modelo:** 12 casos, 9 rasgos, 5 lecturas, 11 principios y 7 intuiciones, cada uno con cita y página |
| `z3/modelo.py` | Codificación 1 (Python) |
| `z3/f3_mapa.py` | Enumeración exhaustiva y codificación 2 (Z3); confirma cada MUS y cada MSS |
| `z3/f3b_implica.py` | Qué implica cada principio (Python y Z3) |
| `z3/f5_sensibilidad.py` | Abogado del diablo: invierte cada celda [SUPUESTO] |
| `z3/gen_lean.py` | Codificación 3: genera `lean/Tranvia/Mapa.lean` (150 teoremas) |
| `resultados/` | `f3_mapa.md` (legible), JSON y `f5_sensibilidad.md` |
| `reproducir.sh` | Corre todo; debe terminar en `TODO OK` |

## 2. Pre-registro

- §11 del diario: commit bbaa5386, antes del código del mapa.
- §13 del diario: adenda de sensibilidad, commit 71fa4864, antes de `f5_sensibilidad.py`.

## 3. Qué revisar con más cuidado (puntos débiles conocidos)

1. **Fidelidad de las fichas.** Cada celda de rasgos frente a su cita: ¿dice la página lo que la ficha le atribuye? Sobre todo:
   - Thomson 1985, pp. 1401–1402 (lazo) y p. 1408 (principio);
   - Bruers y Braeckman 2014, tabla 1 de la p. 261;
   - las celdas [SUPUESTO] y [SEC].
2. **Principios por fuente secundaria:** el triple efecto y el daño permisible de Kamm, Quinn y Thomson 2008 no se leyeron en el original. ¿Son versiones de paja?
3. **Rasgos booleanos:** ¿hay algún caso en que una sola casilla falsee al autor?
4. **Lean:** las pruebas usan `decide` después de generalizar los valores de P en los casos testigo, y el lema `mono` restringe a esos casos. Revise que el enunciado de cada teorema dice lo que el informe le atribuye.
5. **Hallazgo frágil:** DDE = DTE = PPH depende de celdas [SUPUESTO] (§14). ¿Está bien presentado como condicional?
6. **Datos empíricos:** el puente aparece como "disputado" (11 % en Hauser 2007 frente a 51 % en Awad 2020). ¿Es justa esa clasificación? ¿Se usan los datos solo para fijar qué es "común"?
7. **Trabajo previo:** `marcodelpin/tollens` y `moritzbrantner/formal-logos`. ¿Se les reconoce bien? ¿Hay otro trabajo que deba citarse?
8. **Neutralidad:** ¿algún pasaje del diario defiende una postura moral?

## 4. Pruebas de sabotaje sugeridas

Haga cada cambio, corra `reproducir.sh` (o el script indicado) y verifique que **falla**:
- En `lean/Tranvia/Mapa.lean`, cambie en `necesita` la línea `| .lazo => true` por `false`. Debe fallar la compilación de `mus_MEDIO_Ilazo`.
- En `z3/modelo.py`, quite `"lazo"` de `necesita`. `f3_mapa.py` debe reportar desacuerdos con Z3.
- En `textos/fichas.md` no hay código, así que no se sabotea. Pero compruebe que `modelo.py`, la función `z3_restr` de `f3_mapa.py` y la cabecera de `Mapa.lean` dicen lo mismo que las fichas.
- Agregue `sorry` a cualquier prueba: `reproducir.sh` debe fallar.

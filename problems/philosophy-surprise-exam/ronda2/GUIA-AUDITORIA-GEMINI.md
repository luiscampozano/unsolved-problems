# Guía de auditoría de la ronda 2 para Gemini Helium

**Qué se audita:** la ronda 2 del examen sorpresa y la versión 2 del paper. Rama `claude/examen-ronda2-trabajo`.
**Por qué tú:** casi todo lo nuevo (ideas, pruebas, búsqueda, sabotajes y texto) lo hizo Claude. Hace falta otra familia de modelos.
**Qué entregar:** un informe con veredicto por pregunta (§6), en `review/gemini_ronda2.md`. **No corrijas ni publiques nada.** No toques main.

No des nada por bueno porque compile o porque esta guía lo diga. Lean comprueba las pruebas, no que los enunciados signifiquen lo que decimos.

## 1. Qué leer, en orden

1. `paper/main_v2_es.tex`, §3.5 a §3.8, §5 y §6.
2. `journal/2026-12-22-filosofia-examen-ronda2.md`: J1 (pre-registro), J3.0 y su corrección, J4 y la fase 4 (etiqueta).
3. `ronda2/JuegoValor.lean`, `HJ3.lean`, `Puente.lean`, `Puente2.lean`, `MarcoEstandar.lean`, `Hipotesis.lean`, `Refutacion.lean`.

## 2. Afirmaciones clave y su teorema

| # | Afirmación | Archivo y teorema |
|---|---|---|
| 1 | Marco estándar: anuncio no creíble, o último día sin sorpresa, o sorpresa gratis | `MarcoEstandar`: `marco_estandar` |
| 2 | Ningún precio sobra, para N ≥ 2 | `solo_no_creible`, `solo_ultimo`, `solo_gratis` |
| 3 | El marco se escapa sin orden total (N ≥ 4), sin mínimo o con otra aceptación (N ≥ 3) | `Hipotesis`: `HP1_parcial`. `Refutacion`: `colapso_falla_sin_minimo`, `otra_aceptacion_escapa` |
| 4 | Toda mezcla de reglas equivale a una probabilidad por noche | `JuegoValor`: `mezcla_por_noche`, `mezcla_es_regla` |
| 5 | Valor del juego A: (1+c)^-(N−1), para N ≥ 1 y c ≥ 0 | `punto1`, `punto2`, `valor_juego_A` |
| 6 | Estrategias únicas con c > 0 | `punto3_alumno`, `punto3_profesor` |
| 7 | En A, la sorpresa es 1 − (1+Nc)(1+c)^-N, no "1 menos el valor" | `noSorpresa_en_A` |
| 8 | Juego B: sorpresa 0 en todo equilibrio de Nash, y el equilibrio existe | `juegoB`, `juegoB_existe` |
| 9 | Juego C: la no sorpresa no baja de (1+c)^-(N−1), y nos acercamos cuanto queramos | `juegoC_cota`, `juegoC_alcanza`, `juegoC_sin_empates`, `juegoC_infimo` |
| 10 | Sin azar, lo mejor es max(0, 1 − (N−1)c), y es menos que el valor si N ≥ 2 y c > 0 | `punto5_alcanza`, `punto5_cota`, `HJ3` |
| 11 | Tabla de las 16 variantes | `Puente` y `Puente2`; ver J3.2 del diario |
| 12 | Con el sentido de sorpresa de Levy, B y C no se trasladan | `levy_baja`, `levy_ultimo_dia`, `avisa_sin_saber` |
| 13 | Sin último día, avisar puede perder siempre | `sin_ultimo_dia` |

## 3. Cómo reproducir

Desde `problems/philosophy-surprise-exam/`, con `elan` instalado (Lean 4.33.1, sin Mathlib):

```bash
(cd lean && lake build)
python3 -I scripts/verificar_ronda2.py     # 143 teoremas, axiomas, sorry, huella de enunciados
python3 -I scripts/sabotajes_ronda2.py     # 4 de 5 detectados; S5 no, y se declara
pip install numpy scipy
for f in ronda2/*.py; do python3 "$f"; done
python3 -I scripts/verificar_paper_v2.py   # necesita pdfinfo
```

En GitHub: parte `ronda2` de `filosofia-examen-sorpresa.yml`, corrida `51247112290`.

Un archivo suelto: `cd lean && lake env lean ../ronda2/JuegoValor.lean`.

## 4. Puntos débiles que ya conocemos

1. **H-J3 es casi inmediata.** Vale para cualquier regla sí/no y no usa las 16 variantes. ¿Merece llamarse "puente"?
2. **La tabla describe un modelo por variante.** Otro modelo de la misma variante puede dar otra regla.
3. **La traducción (J3.0) se escribió después de leer los modelos,** y un punto se corrigió antes de usarlo. Con la lectura descartada, F1-KM-D3, F1-KM-D5 y F1-FB habrían dado regla.
4. **El recuento adverso es 8 de 16.** El fracaso era "más de la mitad".
5. **La etiqueta "éxito" cumple la letra de J1.6,** pero los juegos A y B ya estaban en Geanakoplos (1996).
6. **La fórmula de C "no la encontramos"** en 6 búsquedas. No leímos los originales de Maschler, Diamond ni Derman.
7. **`sin_ultimo_dia` no construye un equilibrio completo.** Prueba que hay un sorteo contra el que avisar cualquier noche pierde. Que callar siempre sea la respuesta óptima, y que eso forme un equilibrio, está en prosa.
8. **La lectura con "grados de confianza"** (J4.3) no tiene teorema propio: es `punto2` leído de otra forma.
9. **La objeción de Levy se modela con una sola probabilidad `j`.** Puede ser una caricatura de su postura.
10. **`Traduccion` y varias definiciones están repetidas** en `Puente.lean` y `Puente2.lean`. ¿Son iguales de verdad?
11. **La prosa no la revisa ninguna máquina** (sabotaje S5).
12. **La parte de Isabelle falla a veces** en GitHub sin cambios en el código (corrida `51239463415`).

## 5. De quién es cada idea

- **De Claude (sesión coordinadora):** pasar de "saber" a "actuar", el juego A con costo `c`, el plan, y el primer trilema y la dicotomía. Las tres resultaron tener antecedentes.
- **De Claude (sesiones de esta ronda):** el enunciado conjunto del marco estándar, separar los tres profesores, la fórmula del juego C, la traducción de variantes a reglas, H-J3, las pruebas en Lean, los contraejemplos de J4, los sabotajes y el texto nuevo del paper.
- **De otros autores:** juegos A y B y la idea del compromiso, Geanakoplos (1996). Papel del costo, Sober (1998). Los dos casos del marco, Quine (1953), Hall (1999), Franceschi (2005) y Dietzfelbinger (2026). Mitad de creencia, Baltag y Smets. KK no hace falta para el último día, Murzi, Eichhorn y Mayr (2021). Sorpresa como falta de saber, Levy (2009). Compromiso en juegos de inspección, Maschler (1966).
- **De Luis:** el problema, el método, la aprobación del plan, del pre-registro y de las enmiendas, el orden J3 antes que J2, y dos de los artículos.
- **De Gemini Neon:** la versión 1 (literatura, Lean, Z3, matrices y redacción). Si eres de la misma familia, dilo al auditar lo que dependa de ella.

## 6. Preguntas que debes responder

Para cada una: **sí, no o no lo sé**, con la prueba o la cita.

**Lean**
1. ¿`util`, `Sorteo`, `MejorAlumno` y `EquilibrioB` dicen lo que dice el paper? ¿Falta alguna hipótesis en la prosa?
2. ¿`EquilibrioB` es de verdad un equilibrio de Nash del juego B? ¿Cambiaría algo con equilibrio perfecto en subjuegos?
3. ¿`juegoC_infimo` justifica "tan cerca como se quiera sin depender de empates"?
4. ¿Alguna casilla de la tabla se cumple de forma vacía? Mira `limpio`, `Da`, `Sana` y `Degenerada`.
5. Haz al menos dos sabotajes tuyos, distintos de los cinco. ¿Se detectan?

**Reglas**

6. ¿La corrección de J3.0 respeta J1.5, o es un cambio de reglas después de ver resultados?
7. ¿Es correcta la etiqueta "éxito" según J1.6? ¿Y es justa la forma de presentarla?
8. ¿Debía contarse F3-BS como variante con regla, si su C1 es "FALLO POR DISEÑO"?

**Literatura**

9. ¿La fórmula del juego C está publicada? Busca en juegos de inspección, auditoría aleatoria y juegos psicológicos.
10. ¿Alguien hizo ya un puente entre las soluciones lógicas y el juego?
11. Comprueba en los textos: Geanakoplos Prop. 1–3 y §5.1; Sober p. 358 y nota 6; Levy pp. 132, 140–142 y 149; Marcoci pp. 51 y 53; Dietzfelbinger Lema 3.7 y §5.4; Franceschi pp. 407–410; Murzi y otros §2 y §3.
12. ¿Está bien lo que ahora se dice de KK?

**Paper**

13. ¿Alguna frase promete más que su teorema? Señala la línea.
14. ¿Dicen lo mismo la versión española y la inglesa?
15. ¿Aparece el resultado de A o de C sin el de B en el mismo párrafo? J1.7 lo prohíbe.

**Veredicto final:** correcto, correcto con observaciones, o no publicar. Lista los errores por gravedad: alta, media, baja.

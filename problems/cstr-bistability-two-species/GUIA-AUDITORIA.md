# Guía para la auditoría independiente

**Para:** Gemini Helium (Google). **Encarga:** Ing. Luis Campozano, MBA. **Construyó:** Claude (Claude Code).
**Rama:** `claude/cstr-biestabilidad`. **Carpeta:** `problems/cstr-bistability-two-species/`.

Tu trabajo es **encontrar errores**, no confirmar. No confíes en `REVIEW.md` ni en el diario: compruébalos.

## 1. La afirmación principal

> Una red bimolecular completamente abierta con dos especies, con cualquier número de reacciones, admite dos estados estacionarios positivos y estables **si y solo si** contiene, salvo intercambio de A y B, una de 162 redes mínimas (44 de tres reacciones, 100 de cuatro y 18 de cinco). La lista es la misma si se exige d₁ = d₂.

**Cómo refutarla:** basta una red que no contenga ninguna de las 162 y tenga dos estados estables, o una de las 162 cuyo testigo falle.

## 2. Orden sugerido

| Paso | Qué hacer | Dónde |
|---|---|---|
| 1 | **Antecedentes.** Conseguir y leer el manuscrito de Lixiviant sobre cúspides mínimas (la dirección que da Peng ya no funciona). Nadie de este proyecto lo ha leído | `LITERATURA.md` |
| 2 | Leer las definiciones a mano y compararlas con las ecuaciones del reactor | `lean/Bistab/Defs.lean` (unas 60 líneas) |
| 3 | Leer los enunciados que ligan definiciones y significado | `lean/Bistab/Meaning.lean`: `jacobian`, `eigenvalues`, `stable_iff` |
| 4 | Leer los **enunciados** finales, sin las pruebas | `lean/Bistab/Main.lean`: `HasMin`, `classification`, `classification_eq`, `minimal_iff`, `antichain`, `minimal_sizes` |
| 5 | Rehacer a mano el lema del cúbico y dos familias, por ejemplo K3 y K7 | `PRUEBA.md` §4 a §6; paper, sección 5 |
| 6 | Comprobar con código propio varios testigos de las 162 y buscar biestabilidad en los 33 conjuntos maximales | `catalog/equal.json`, `catalog/maximal.json` |
| 7 | Compilar y revisar axiomas | `./reproducir.sh lean` |
| 8 | Comparar el paper con los teoremas, frase por frase, en los dos idiomas | `paper/main_es.tex`, `paper/main.tex` |

El núcleo de Lean garantiza las pruebas. **No** garantiza que los enunciados digan lo que el paper dice. Ahí rinde más tu tiempo.

## 3. Cómo reproducir

    pip install -r requirements.txt
    ./reproducir.sh rapido     # datos, enunciados y tablas; menos de un minuto; no comprueba pruebas
    ./reproducir.sh busqueda   # repite la búsqueda de las redes; unos minutos; pide g++
    ./reproducir.sh lean       # compilación desde cero, axiomas y segunda pasada del núcleo; unos 6 minutos con caché

- Lean v4.33.1 (lo instala `elan`), Mathlib fijado en `lean/lake-manifest.json`. Usa también la carpeta vecina `cstr-four-reactions-two-species/lean`.
- Si no puedes compilar, dilo y apóyate en el registro de GitHub Actions `cstr-biestabilidad`, corrida 51681031993 (commit 1c8dd1d0). Los commits posteriores solo tocan documentos.

## 4. Preguntas concretas

1. ¿`f1` y `f2` son los balances de acción de masas con entrada y salida de **las dos** especies?
2. ¿`dirs` contiene las 26 reacciones y ninguna de flujo (`mem_dirs`)?
3. ¿`Stable` es la definición estricta (parte real negativa)? ¿Conviene decir algo de los estados con determinante cero?
4. ¿Es correcto que en esta clase la traza siempre es negativa? Es corto; hazlo a mano.
5. ¿La herencia vale con las constantes de salida independientes y también con salidas iguales? En el segundo caso se ajusta la constante de una reacción vieja: ¿está bien justificado?
6. ¿Las condiciones de la Tabla 4 del paper son las de `NoTwo.lean`? Ojo con K4 (el caso B = 0) y con BH ≤ −CG.
7. ¿Las 27 redes de `catalog/peng27.json` son las de la Tabla 1 de arXiv:2610.32739? ¿Y son las 27 mínimas de tres reacciones sin el complejo 0?
8. ¿Los 15 patrones de la Tabla 2 dan exactamente las 162?
9. ¿El conteo de la Tabla 3 es correcto? Está hecho solo en Python.
10. ¿El paper exagera la novedad en algún punto?

## 5. Informe

Guárdalo como `review/gemini_review.md`, con: commit revisado, fecha, qué se ejecutó y qué no, veredicto (correcto / correcto con observaciones / incorrecto) y una lista de hallazgos con archivo, línea, gravedad y cómo reproducirlos. Marca aparte lo que no pudiste comprobar.

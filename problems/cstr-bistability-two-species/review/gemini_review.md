# Informe de auditoría independiente — `cstr-bistability-two-species`

- **Auditor:** Gemini Helium (Google), vía GitHub (Composio MCP).
- **Encarga:** Ing. Luis Campozano, MBA.
- **Rama auditada:** `claude/cstr-biestabilidad`
- **Commit revisado:** `df037294` (HEAD al 2026-12-24; el run de CI `51681031993` corresponde a `1c8dd1d0`, con ambos jobs `lean` y `data` en `success`).
- **Fecha:** 2026-12-24.
- **Veredicto:** **Correcto con observaciones.**

No se encontró ningún contraejemplo ni error matemático en los enunciados de Lean, en los 162 testigos racionales, en la asignación de las 13 familias de `NoTwo.lean` ni en los 15 patrones de la Tabla 2. Las observaciones son menores (alcance de la estabilidad no hiperbólica, la comparación pendiente con el manuscrito inaccesible de Lixiviant y la verificación parcial de la Tabla 3 más allá de `k = 4`).

## 1. Qué se ejecutó y qué no

**Ejecutado y verificado independientemente:**
1. Lectura completa de `lean/Bistab/Defs.lean`, `Meaning.lean`, `Main.lean`, `NoTwo.lean`, `Poly.lean`, `LITERATURA.md`, `PRUEBA.md` y revisión de encabezados y lemas de `Inherit.lean`, además de la comparación de enunciados clave entre `paper/main_es.tex` y `paper/main.tex`.
2. Verificación independiente en Python con aritmética racional exacta (`fractions.Fraction`) sobre `catalog/equal.json` (162/162 testigos):
   - Positividad de `u1, u2, d1 = d2, k` y de ambos estados distintos `p != q`.
   - `f1 = f2 = 0`, `tr < 0`, `det > 0` en ambos estados.
   - Existencia de al menos una reacción con `ed != 0` en los 162/162 testigos (necesaria para `BistableEq'.mono`).
   - Conteo por tamaño: `{3: 44, 4: 100, 5: 18}`; sin el complejo `0`: `{3: 27, 4: 68, 5: 10}`.
   - Anticadena: 0 conflictos salvo intercambio `A ↔ B`.
   - `catalog/maximal.json`: 33 conjuntos, ninguno contiene ninguna de las 162 mínimas (ni su imagen bajo `sw`).
3. Comparación exacta de `catalog/peng27.json` contra las 27 mínimas de tres reacciones sin `0`: **27/27** coinciden salvo intercambio `A ↔ B`.
4. Verificación independiente de los **15 patrones** de `catalog/boxes.json`: producen exactamente las **162** mínimas salvo `A ↔ B`, con 0 elecciones inválidas o no mínimas.
5. Verificación independiente reacción por reacción de los **13 conjuntos maximales** de `catalog/families.json` contra las condiciones de `K1`–`K7` en `NoTwo.lean`: **13/13** coinciden (`direct` y `exchanged`).
6. Verificación de `catalog/counts.json`: el total por lema de Burnside para redes módulo `A ↔ B` es `33.562.624` (2 reacciones fijas bajo `sw`), coincidiendo exactamente con `sum(counts['networks'])`; además se verificaron por conteo exacto los valores de `bistable` para `k = 0..4` (`0, 0, 0, 44, 935`).
7. Revisión de GitHub Actions: run `51681031993` (commit `1c8dd1d0`), jobs `lean` (`./reproducir.sh lean`) y `data` (`./reproducir.sh rapido` y `./reproducir.sh busqueda`) ambos en estado `completed / success`.

**No ejecutado:**
1. No se compiló Lean localmente (la verificación de pruebas se apoya en el run `51681031993` de GitHub Actions).
2. No se consiguió ni leyó el manuscrito de **Lixiviant** (*Reaction-minimal cusps in planar bimolecular mass-action networks*, v1.1, 22-sep-2026); la búsqueda web no devolvió copia pública accesible.
3. No se pudo abrir el HTML completo de Peng (`arXiv:2610.32739`) para contrastar la Tabla 1 línea por línea con `catalog/peng27.json` (solo se verificó el resumen/metadatos: 27 de 681 redes con iguales y con independientes).
4. No se recalculó en forma independiente toda la Tabla 3 para `k >= 5` (solo `k = 0..4` exacto y la suma total de redes por Burnside).

## 2. Respuestas a las 10 preguntas concretas

1. **`f1` y `f2` (`Defs.lean:41-43`):** Sí. Son exactamente los balances de acción de masas con entrada (`u1, u2 > 0`) y salida lineal (`d1*x, d2*y` con `d1, d2 > 0`) de ambas especies, más `tot rx k (mo x y) g1/g2`.
2. **`dirs` y `mem_dirs` (`Defs.lean:77-95`):** Sí. `complexes` tiene los 6 complejos; `isFlow` excluye las 4 reacciones de flujo (`0↔A`, `0↔B`); `dirs_length` prueba `26` reacciones sin repeticiones (`6*5 - 4 = 26`).
3. **`Stable` (`Defs.lean:57-58`, `Meaning.lean:32-81`):** Sí. `jacobian`, `eigenvalues` y `stable_iff` prueban que `tr < 0 ∧ 0 < de` equivale a que ambos autovalores complejos de `z² - tr z + det` tengan parte real estrictamente negativa. El paper ya aclara correctamente (línea 70 de `main_es.tex`) que la definición es estricta y excluye estados con determinante cero.
4. **Traza siempre negativa (`Poly.lean` y `PRUEBA.md` §1):** Sí, es correcto y la prueba a mano es exacta: en un estado estacionario positivo, `f = a + Ax + By - Cx² - Sxy + Ey² = 0` con `a > 0` y `B, C, E ≥ 0`, de modo que `x·f_x = x·f_x - f = -a - By - Cx² - Ey² < 0`. Análogamente `g_y < 0`, por lo que `tr = f_x + g_y < 0`. (Nota: esto **no** vale fuera de los estados estacionarios, pero sí en todo estado estacionario positivo.)
5. **Herencia con salidas independientes e iguales (`Inherit.lean`):** Bien justificada en ambos casos. Con salidas independientes, se fijan los dos estados `p, q` y el sistema lineal 2×2 para `(u_i, d_i)` es invertible porque `p` y `q` difieren en ambas especies (`states_ne`). Con salidas iguales, la ecuación adicional `d1 = d2` se escribe como `Σ k_j w_j = 0` con `ed` (`Inherit.lean:159-198`), y se compensa ajustando la constante de una sola reacción original con `ed ≠ 0`; se verificó que los **162/162** testigos tienen al menos una reacción con `ed ≠ 0`.
6. **Tabla 4 del paper vs. `NoTwo.lean`:** Coinciden. En `NoTwo.lean`, `cS = -S` y `cC = -C`, de modo que:
   - `K1a` (`cS + cI = 0, 0 ≤ cI, cH + cC ≤ 0`), `K1b` (`cH = 0, 0 ≤ cI`) y `K1c` (`cH = cC = 0`) coinciden con `K1` de la Tabla 4.
   - `K4` y `K5` con `BHC` (`cG ≤ 0` y `(cB + 2cG ≤ 0 ∧ 2cH + cC ≤ 0) ∨ (cB + cG ≤ 0 ∧ cH + cC ≤ 0)`) implican `BH ≤ -C·cG ≤ -C·(cG - d2) = -CG`.
   - En `K4` con `B = 0`, `c0 = -aG > 0` obliga a `G < 0`, de modo que `BH = 0 ≤ -CG` se cumple automáticamente.
   - En `K7`, si `B + G = 0`, entonces `(A + L)x = -(a + b) < 0` fija `x`, contradiciendo `states_ne`.
7. **`catalog/peng27.json`:** Coincide **27/27** (salvo `A ↔ B`) con las mínimas de 3 reacciones sin el complejo `0`. Queda pendiente la cotejada línea por línea contra la Tabla 1 de `arXiv:2610.32739` por bloqueo de acceso al HTML de arXiv.
8. **15 patrones de la Tabla 2 (`catalog/boxes.json`):** Exactos. Producen las **162** redes mínimas salvo `A ↔ B`, sin ninguna elección inválida o no mínima.
9. **Tabla 3 (`catalog/counts.json`):** Consistente en total de redes (`33.562.624` por Burnside) y exacta para `k = 0..4` (`0, 0, 0, 44, 935`). Como el propio paper advierte, no está formalizada en Lean y `k ≥ 5` no se recalculó en esta auditoría.
10. **Novedad y tono:** El paper es honesto y cuidadoso: reconoce explícitamente que las 27 redes y la coincidencia entre salidas iguales e independientes en esa clase ya eran de Peng, que los 16 átomos y 20 conjuntos maximales vienen del trabajo previo de Campozano, y declara el riesgo abierto de no haber leído a Lixiviant. No exagera la novedad.

## 3. Hallazgos y observaciones

| Severidad | Archivo / ubicación | Observación | Cómo reproducir / verificar |
|---|---|---|---|
| **Informativa (riesgo abierto)** | `LITERATURA.md:17-24`, `paper/main_es.tex:284`, `paper/main.tex:282` | El manuscrito de Lixiviant (v1.1, 22-sep-2026) sigue sin poder leerse públicamente; conviene mantener la salvedad hasta obtener copia. | Búsqueda web de `"Reaction-minimal cusps in planar bimolecular mass-action networks"`. |
| **Informativa (pendiente)** | `catalog/peng27.json` vs `arXiv:2610.32739` Tabla 1 | No se pudo abrir `https://arxiv.org/html/2610.32739` en esta sesión para cotejar la Tabla 1 reacción por reacción. | Abrir el PDF/HTML de `arXiv:2610.32739` y comparar con `peng27.json`. |
| **Menor (alcance)** | `paper/main_es.tex:70`, `Defs.lean:57-58` | `Stable` captura exclusivamente atractores hiperbólicos (`tr < 0, det > 0`). Está bien documentado en el paper; no es un error, solo una precisión de alcance. | Ver `Defs.lean:57-58` y `Meaning.lean:44-81`. |
| **Informativa (reproducibilidad)** | `catalog/counts.json`, Tabla 3 | Se verificaron `k = 0..4` y el total de Burnside (`33.562.624`). Para auditar `k = 5..26` hace falta correr `./reproducir.sh busqueda`. | Ejecutar `./reproducir.sh busqueda` en un entorno con `g++`. |

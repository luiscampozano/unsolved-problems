# F9b: correcciones tras la auditoría

Preparado el 22-dic-2026 por la sesión de Claude que coordina. La auditoría la hizo otra sesión (Claude Opus 5.5): `review/claude_review.md`, veredicto CORRECTO CON OBSERVACIONES. Se movió a esta carpeta sin cambiar su texto; solo se ajustó la ruta de dos scripts.

La coordinación no es independiente: propuso varias piezas, entre ellas la medida mixta de F3-MIX. Si algo de aquí está mal, dilo y no lo apliques.

## Lo que se comprobó después de la auditoría

1. **H1 es cierto.** `TrivialidadF3MIX.lean` compila: en `m_F3KB_dos_niveles` la sorpresa se cumple sola y `Anuncio_K` equivale a `E_exacto`.
2. **El auditor no vio que a F2-Q le pasa lo mismo.** `SorpresaTrivialQuine.lean`, teorema `F2Q_S_trivial`: en `m_F2Q N` la sorpresa vale en todos los mundos. No se puede señalar solo a F3-MIX.
3. **H6 es el hallazgo que mueve los números.** Con `F2-Q/C3` en FUERA DE ALCANCE o PASA, los 7 pares que resisten quitar una prueba bajan a **0** (los 34 pasan a 32 o 33; 15 de 21 familias no cambia). Además, `mQ2_reduce` da un modelo de 2 días sin `K_0 Anuncio`, con T, KK, Obs y Ret, donde `R 0` sí descarta un mundo. Por tanto, el F! no es una imposibilidad de la variante. Sí respeta la regla congelada, que nombra `m_F2Q N`.
4. **H2, H4, H5 y los cambios de F1-HM y F4-TOP en H8 no alteran 34 / 7 / 15.** Cambiar F6-KR/C4 a FA sí: 30 / 6 / 15. Ver `sensibilidad_hallazgos.py`.

## Tareas

Trabaja en `antigravity/examen-sorpresa` y trae primero esta rama con merge. No reescribas la historia ni el §11.

**A. Diagnóstico de sorpresa trivial (H1).**
- Añade a `lean/` los teoremas de los dos archivos, con nombres del proyecto, y actualiza `teoremas.txt`.
- Para las 16 variantes, di si la sorpresa puede fallar en algún mundo de su modelo testigo: SÍ, NO o NO APLICA, con teorema. Si no se puede decidir, escríbelo.
- Es un diagnóstico **posterior**: no es una prueba C nueva y no cambia veredictos. Va en `resultados/diagnostico_sorpresa_trivial.md`.

**B. F3-MIX deja de ser un "(a)" sin más.** En `clasificacion.md` §2.1, §2.3, §3.1(3), §5.3 y §5.4, y en `GUIA-AUDITORIA.md`: cumple la letra de §11.5(a), pero su sorpresa es automática en el modelo usado, así que no cuenta como solución de la paradoja. No borres la fila ni el resultado literal.

**C. F2-Q/C3 (H6).** Mantén el F! de la regla congelada, con alcance "modelo `m_F2Q`". Junto a cada mención de los 7 pares, di que bajan a 0 si esa casilla no cuenta como fallo. La conclusión (c) debe apoyarse en los 34 pares y en los 15 de 21, no en los 7. Explica qué significa y qué no significa `mQ2_reduce`.

**D. Correcciones de la matriz principal, como desviación fechada en el diario:**
- H2, F3-WS/C10a: FD, con la cita de Wright y Sudbury sobre d(iv). Verifica la página en el original.
- H3, F2-B/C10a: cita `Nucleo.choque_general_D` en vez del teorema con T. El veredicto no cambia.
- H4, F3-BS/C10a: aplica la misma regla que a F4-PAL/C10a y explica cuál es.
- H5, F3-BS/C3: no lo cambies; declara que la fila es posterior al congelamiento y muestra la sensibilidad.
- H8: no cambies casillas; añade una tabla de sensibilidad con las cifras de arriba, calculadas por tu script.

**E. Modelos testigo (H7).** Tabla con el modelo usado en cada PASA por variante. Comprueba en Lean si `m_F3KB_derrota` pasa también C1–C5. Si no, dilo.

**F. Conteo.** Aclara que 5 de los 34 pares y 2 de los 7 son de la misma familia (quedan 29 y 5).

**G. Textos (H9 y F6-KR).** Suaviza la frase sobre Breitner. Verifica Marcoci p. 42, n. 5. Presenta F6-KR como "premisa implícita que hacemos explícita", nunca como error de Kritchman y Raz.

**H. Cerrar el sabotaje B.** Guarda el enunciado completo de cada teorema citado (salida de `#check`) y compáralo en `reproducir.sh`. Repite el sabotaje B y muestra que ahora falla.

## Cierre

- `reproducir.sh` y la corrida de GitHub en verde.
- `review/respuesta_auditoria.md`: una línea por hallazgo H1–H9: aceptado, parcial o rechazado, qué cambió y dónde.
- Actualiza diario, tablero y guía. Horas de Ecuador.
- **No escribas el paper (F10).** Haz commit y push, y para.

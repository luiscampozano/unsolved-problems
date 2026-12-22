# F10: el paper

Preparado el 22-dic-2026 por la sesión de Claude que coordina, tras revisar F9b (commit 56e907ee, corrida 51163987841 en verde). F9b queda aprobada.

## Antes de escribir: una corrección de equidad

F9b descarta F3-MIX como solución sustantiva porque su sorpresa no puede fallar en el modelo testigo. Pero tu propia tabla muestra lo mismo en F2-Q, F2-B, F2-C, F3-WS y F6-DZ. **No se puede usar ese motivo solo contra F3-MIX.** El paper debe:

1. Aplicar el mismo criterio a las seis variantes y decirlo.
2. Dar la sensibilidad completa (`review/claude_checks/sensibilidad_trivialidad.py`): sin las seis quedan 6 variantes consistentes, 7 pares incomparables, 0 que resisten quitar una prueba y 5 pares de familias. La lectura (c) se mantiene, pero más débil. Sin F4-TOP, que es mixta, quedan 4 pares.
3. Presentar la trivialidad como resultado, no como defecto automático: **en estos modelos, dejar abierto "tal vez no haya examen" hace que la sorpresa salga gratis.** Un defensor de Quine puede responder que esa es justamente su solución. Recoge esa respuesta.
4. No generalizar a "toda solución": son los modelos testigo de esas variantes. F2-Q tiene otro modelo donde la sorpresa sí puede fallar. En F2-C la causa es distinta.

Ajusta también `clasificacion.md` con estos cuatro puntos.

## Contenido

- **Título (propuesta):** "La paradoja del examen sorpresa, formalizada: un mapa verificado por máquina de lo que cuesta cada salida". En inglés: "The surprise exam paradox, formalized: a machine-verified map of what each way out costs".
- **Extensión:** 8 a 11 páginas por idioma. Lo que no quepa va a un apéndice o se remite al repositorio.
- **Orden:** resumen; la paradoja en lenguaje llano; método (pre-registro, 11 pruebas, 4 veredictos); el núcleo; las 16 variantes y su tabla; la sorpresa gratis; no saber o no creer; discusión y clasificación; límites; contribuciones; datos y código; referencias.
- **Tabla 16 × 11** legible en A4, con leyenda.
- Cada resultado nombra su teorema de Lean. Separa siempre lo probado de lo interpretado.

## Lo que debe decir con exactitud

- El choque general necesita KK en w0, t = 0, además de T o D, Obs y Ret. El intercambio de N = 1 necesita T.
- H1b: para todo N, con lógica clásica, lema diagonal y R1. Breitner (2016) ya había formalizado N = 2. No digas que él usó solo R1.
- F6-KR: premisa implícita que hacemos explícita; no es un error de Kritchman y Raz. Pendiente de revisión por un especialista.
- KR 2022, p. 39: posible errata menor (rango 2 en vez de 3) que no afecta su conclusión. Tono respetuoso, en una nota.
- F3-MIX: reconstrucción propia. "No encontramos" un autor que la proponga; nunca "es nueva".
- Los 7 pares bajan a 0 si cambia F2-Q/C3. La conclusión se apoya en los 34 pares (29 entre familias distintas) y en 15 de 21, con la sensibilidad de arriba.
- (a) y (c) se cumplen a la vez en la letra del criterio congelado: es un defecto de nuestro criterio y se reconoce.
- Desviaciones del pre-registro: todas, en una lista corta, incluidas C4 (cambio posterior a los veredictos, revertido) y las de F9b.
- Límites: 23 fuentes no leídas, F5-KK indirecta, modelos testigo distintos por prueba, C6 discutible, los sabotajes S8, S9 y S10 no los detecta la máquina, y la auditoría la hizo un modelo de la misma familia que propuso varias ideas y replicó en Isabelle.

## Formato

- Plantilla: `problems/philosophy-fitch-knowability/paper/main_es.tex` y `main.tex`. LaTeX, `lmodern`, 11 pt, A4, fuentes vectoriales.
- Autor único: Ing. Luis Campozano, MBA, con su ORCID como en la plantilla. Fecha: 22 de diciembre de 2026. Bajo la fecha: `DOI: pendiente` (lo pone la sesión que publica). No inventes un DOI.
- Bloque inicial. *Formalización, código y redacción:* Gemini (Google), en Antigravity. *Réplica en Isabelle y auditoría:* Claude (Anthropic). *Código:* la carpeta.
- Sección "Contribuciones y uso de IA" en un solo párrafo de prosa: Luis eligió el problema, dirigió, aprobó cada fase y es responsable del contenido; Gemini construyó y redactó; una sesión de Claude coordinó, preparó las instrucciones y propuso varias ideas (nómbralas); otra replicó en Isabelle; otra (Claude Opus 5.5) auditó el commit 5f3a6f87 con veredicto "correcto con observaciones". Usa el nombre exacto del modelo de Gemini que muestra la app. Termina con: "Ningún modelo de IA figura como autor."
- Citas textuales de menos de 15 palabras y una por fuente como máximo; el resto, en tus palabras. Cada referencia con DOI o enlace comprobado. Las no leídas se marcan "citada por medio de".
- Estilo: frases cortas, sin exagerar. No uses "revolucionario", "definitivo" ni "resolvemos la paradoja". El inglés es una versión natural con los mismos números, no una traducción literal.

## Orden de trabajo

1. Corrección de equidad en `clasificacion.md`. Commit y push.
2. `paper/main_es.tex` completo y PDF. Commit y push.
3. `paper/main.tex` en inglés y PDF. Commit y push.
4. Revisión: compila sin avisos de referencias; sin tablas cortadas ni texto fuera del margen (mira las páginas como imagen); un script compara los números y teoremas del paper con `matriz_principal.json` y `lean/teoremas.txt`; ES y EN dicen lo mismo.
5. PDFs: `Campozano_2026_Examen_Sorpresa_formalizado_ES.pdf` y `Campozano_2026_Surprise_Exam_formalized_EN.pdf`.

No toques `main`, no publiques, no reserves DOI. Al terminar, haz commit y push, y para.

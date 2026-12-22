# Respuesta a la auditoría independiente

- **Informe:** `gemini_review.md`, de Gemini Helium (Google), 21 de diciembre de 2026. Se incorporó sin cambios, junto con `audit_independent.py`.
- **Commit auditado:** `c2f6ed0c`. **Veredicto:** correcto con observaciones (20 afirmaciones: 18 correctas, 2 dudosas, 0 incorrectas).
- **Responde:** Claude, constructor, por encargo de Luis Campozano.
- Los cambios se hicieron en `paper/main_es.tex` y `paper/main.tex`. No se tocó ningún archivo de Lean ni ningún script.

## Hallazgos

| # | Hallazgo | Qué se hizo |
|---|---|---|
| 1 | Yao: inicial equivocada y ya hay versión publicada | Corregido: S. Yao, *Bull. Math. Biol.* 87 (2025) 176, doi:10.1007/s11538-025-01537-8. Confirmado en los registros de Springer y PubMed |
| 2 | Falta la inicial de Peng | Corregido: B. Peng (Bo Peng). Confirmado en el registro de arXiv |
| 3 | Pendientes de Peng que ya se pueden cerrar | Quitados los dos pendientes y la frase "No leímos el texto completo". El paper dice que la auditoría cotejó las 27 redes con la Tabla 1. También dice, ya sin condición, que en esa clase todas las especies entran y salen; lo confirman la auditoría y el resumen del artículo ("positive inflows and linear removal of both species", según el buscador) |
| 4 | Datos incompletos de Joshi y de Tang y Xu | Joshi: 219(12) (2013) 6931–6945, doi:10.1016/j.amc.2013.01.027; confirmado en la encuesta de Joshi y Shiu y en DBLP. Tang y Xu: 20(2) (2021) 608–635; confirmado en la lista de referencias de un artículo posterior, no en la página de SIAM |
| 5 | Nombre del auditor y resultado pendiente | Corregido a Gemini Helium (Google), con fecha, commit, veredicto y totales. También en `TABLERO.md` y `GUIA-AUDITORIA.md` |
| 6 | Dos trabajos cercanos sin citar | Banaji, Boros y Hofbauer (2024): citado en la introducción, con la diferencia de alcance; datos confirmados en Springer y PMC. Lixiviant (2026): **no citado**, porque no se pudo abrir (ver abajo) |
| 7 | El Teorema 4 no dice "no degenerada" | Agregado: "En ese caso es multiestacionario no degenerado". Lo respalda `classification_nondeg` |
| 8 | Falta decir λ, μ > 0 | Agregado |
| 9 | La herencia no repite "positivos" | Agregado |
| 10 | `unique_keep`: reacciones que se funden comparten constante | No hay error y no se cambió Lean. La Sección 6 explica ahora por qué no se pierde generalidad: solo cuenta la suma de las dos constantes |

**Numeración.** El informe llama Teorema 1, 3 y 4 a los que en el PDF son 2, 4 y 6, porque la definición, el lema y los teoremas comparten contador. Aquí se usa la del PDF.

## Las dos afirmaciones dudosas

- **18, bibliografía:** resuelta con los hallazgos 1, 2 y 4.
- **20, novedad:** resuelta en parte. Se cita Banaji, Boros y Hofbauer. El paper mantiene "hasta donde encontramos" y declara que se apoya en una búsqueda bibliográfica. Lixiviant queda sin leer, por la auditoría y por el constructor.

## Lixiviant (2026)

La página `lixiviant.ai` no se pudo abrir: este entorno bloquea ese sitio. El buscador solo muestra el título, *Reaction-minimal cusps in planar bimolecular mass-action networks: an exhaustive certified classification*, y que Peng lo cita. Sin leerlo no se puede describir bien, así que no se cita. Por el título trata de cúspides, no de multiestacionariedad; conviene que una persona lo abra antes de publicar.

## Lo que la auditoría no pudo comprobar

| Punto | Estado |
|---|---|
| `leanchecker` en los otros 60 módulos | Pasó en los 71 módulos, en Actions (corrida 50938202945) y en el contenedor del constructor. No es una comprobación independiente del constructor |
| Aspecto de los PDF | El constructor revisó las 11 páginas de cada idioma: sin tablas cortadas ni texto fuera de margen |
| Texto completo de las demás referencias | Sigue sin leerse completo |

## Comprobaciones después de los cambios

- `scripts/f5_check.py`: las tablas de los dos idiomas siguen coincidiendo con Lean.
- `review/audit_independent.py`: todas las comprobaciones del auditor pasan sobre el texto corregido.
- LaTeX sin errores, referencias sin definir ni cajas desbordadas. Solo queda pendiente el DOI.

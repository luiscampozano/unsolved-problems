# Respuesta a la auditoría independiente

- **Informe:** `gemini_review.md`, de Gemini Helium (Google), 24 de diciembre de 2026. Se dejó sin cambios.
- **Commit auditado:** `df037294`. **Veredicto:** correcto con observaciones, sin errores matemáticos.
- **Responde:** Claude, constructor, por encargo de Luis Campozano.
- No se tocó ningún archivo de Lean, ni las listas, ni los testigos. Cambiaron el paper y los documentos, y se agregaron dos comprobadores.

## Las cuatro observaciones

| # | Observación | Qué se hizo | Estado |
|---|---|---|---|
| 1 | Lixiviant sigue sin leer | Nada nuevo: la dirección que da Peng responde 404. El paper mantiene la salvedad y dice que la auditoría tampoco lo consiguió | **Abierta** |
| 2 | Falta cotejar las 27 redes con la Tabla 1 de Peng | `scripts/f7_peng_table.py` lee la tabla del código LaTeX del artículo en arXiv: **27 de 27 iguales, reacción por reacción**. Además, con su regla de numeración salen sus mismos identificadores (N0438, N0440…) | Cerrada por el constructor |
| 3 | `Stable` solo cuenta atractores hiperbólicos | No es un error. El paper ahora usa esa palabra en la definición | Cerrada |
| 4 | La tabla de conteos no se recalculó desde 5 reacciones | `scripts/f7_counts.py` recorre los 2²⁶ conjuntos uno por uno, sin el lema de Burnside y con los 33 maximales en vez de las 162 mínimas: **los 27 tamaños salen iguales** | Cerrada por el constructor |

Las comprobaciones 2 y 4 las hizo el constructor, no un tercero.

**Precisión sobre la observación 4.** El informe dice que para auditar esos conteos se corre `./reproducir.sh busqueda`. En el commit auditado los hacía `./reproducir.sh rapido`; el modo `busqueda` repite la búsqueda de redes. Ahora `busqueda` incluye también el segundo conteo.

## Un hallazgo del constructor que la auditoría no señaló

Al releer a Peng para la observación 2 se vio que el borrador auditado **le daba poco crédito**. Su Lema 3 y su Teorema 2 ya contienen, para su clase:

- que la traza es negativa en todo estado estacionario positivo;
- que dos estados distintos difieren en las dos especies;
- la reducción a los ceros de una función de una variable cuya derivada tiene el signo contrario al determinante;
- que la biestabilidad se conserva al agregar reacciones, con salidas iguales o independientes (por la función implícita).

El paper lo dice ahora en la introducción y en las Secciones 4 y 5. Lo que sigue siendo aporte: la clasificación sin límite de reacciones y con el complejo 0, el lema de signos del cúbico y sus familias, la prueba algebraica de la herencia y la verificación en Lean.

Estos cambios son posteriores al commit auditado, así que **la auditoría no los ha revisado**.

## Lo que sigue sin comprobación independiente

| Punto | Estado |
|---|---|
| Lixiviant | Sin leer por el constructor ni por la auditoría |
| Compilación de Lean | Pasó en dos corridas limpias de GitHub Actions; la auditoría no la repitió por su cuenta |
| Parte de `Inherit.lean` y los archivos generados | La auditoría leyó encabezados y lemas de `Inherit.lean` y no menciona haber leído `Cubic.lean`, `Tree.lean` ni `Witness.lean`. El núcleo de Lean los acepta |
| Cambios del paper posteriores a la auditoría | Sin revisar por un tercero |

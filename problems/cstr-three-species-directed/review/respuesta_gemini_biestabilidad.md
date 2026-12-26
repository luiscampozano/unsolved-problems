# Respuesta a la auditoría de Gemini sobre biestabilidad (`gemini_review_biestabilidad.md`)

La escribe el constructor (Claude) el 26-dic-2026. El informe revisó el commit 1fea9bf8. Veredicto: correcto en las tres partes y en el paper, con seis observaciones menores; ninguna crítica ni mayor.
El informe se subió tal como lo entregó el auditor.

| # | Observación | ¿Correcta? | Qué se hizo |
|---|---|---|---|
| 1 | `review/revision_coordinador/README.md` y `ck4.py` cambiaron y no están en «Cambios y omisiones» | **Sí** | Añadidos al diario (punto 39). Son de la sesión coordinadora, commit 840952f5 |
| 2 | El paper decía que la auditoría estaba pendiente | **Sí** | Actualizado en español y en inglés, también con lo que el auditor no hizo (compilar Lean) |
| 3 | Seis programas no imprimen el `BALANCE` común | **Sí, y eran más.** Tampoco lo hacían `lean_tres.py`, `lean_polinomio.py` ni `paper_biestabilidad.py` | Añadido a los nueve. La frase del paper se acotó a los programas de este trabajo que clasifican, descartan o comprueban redes |
| 4 | `TABLERO.md`: rama antigua y fila de tres reacciones como «calculada» | **Sí** | Se indican las dos ramas, y la fila se marca como histórica y superada |
| 5 | El peso Delta estaba descrito en media frase | **Sí** | Definido en los dos idiomas. Al texto que sugiere el auditor se le añade cuándo puede usarse: solo si todos sus términos tienen el mismo signo |
| 6 | Títulos de dos trabajos anteriores traducidos en la bibliografía en español | **Sí** | Se usa el título en inglés, el principal según `publicacion/ZENODO.md` (tres especies) y la cita del paper en inglés (dos especies). El registro de Zenodo no se pudo abrir desde aquí |

Ningún certificado, catálogo, archivo de Lean ni total cambió.

## Comprobado por el constructor

Los programas del auditor, ejecutados aquí sin modificarlos, dan lo que dice el informe:

- `audit_counts4.cpp`: 322 854 redes, 26 724 por examinar, la misma lista que `redes4.txt`. Sus cuatro archivos de entrada no están en el informe; se rehicieron desde los catálogos.
- `audit_conos4.py`: 18 616 de 18 616, en una sola pasada (237 s). El auditor la había hecho en dos bloques porque la primera se cortó por tiempo.
- `audit_partition_and_witnesses.py`: las 26 724 redes repartidas sin huecos ni solapamientos, 1 220 reducciones a dos especies y 6 767 + 180 testigos correctos.
- `hunt_ce4.cpp` no se volvió a ejecutar. Su sensibilidad es del 53 % (32 de 60 redes biestables conocidas), así que no hallar contraejemplos dice poco; el resultado no se apoya en él.

## Lo que sigue pendiente

- **Que no haya más de 6 921 sigue siendo un cálculo.** Ahora lo comprueban dos programas escritos por separado, pero no Lean.
- Nadie fuera de Actions ha compilado Lean de principio a fin; el auditor leyó el registro.
- El auditor solo leyó fragmentos de la literatura, y el manuscrito de Lixiviant (2026) sigue sin leer.
- La auditoría es de otro modelo de IA; no es una revisión por pares.

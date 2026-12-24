# Antecedentes (búsqueda del 24-dic-2026)

**Conclusión provisional:** no encontré una clasificación de la biestabilidad para cualquier número de reacciones. **Una búsqueda sin resultados no prueba que nadie lo haya hecho.**

| Trabajo | Qué cubre | Qué se leyó | ¿Resuelve la pregunta? |
|---|---|---|---|
| B. Peng, [arXiv:2610.32739](https://arxiv.org/abs/2610.32739) (2026) | Biestabilidad; dos especies, sin el complejo 0, hasta 3 reacciones: 27 de 681 redes. Salidas iguales e independientes | Completo | No, pero **es el antecedente más cercano**. Las 27 redes, la forma cuadrática de los balances y la comparación entre salidas iguales e independientes ya estaban ahí |
| L. Campozano, [doi:10.5281/zenodo.25511463](https://doi.org/10.5281/zenodo.25511463) (2026) | Multiestacionariedad, cualquier número de reacciones: 16 átomos | Completo | No decide estabilidad |
| Joshi y Shiu, [arXiv:1108.5238](https://arxiv.org/abs/1108.5238); Joshi, [arXiv:1207.6018](https://arxiv.org/abs/1207.6018) | Multiestacionariedad con dos y una reacción | Resúmenes | No |
| Banaji y Pantea, [arXiv:1608.08400](https://arxiv.org/abs/1608.08400) | Herencia de la multiestacionariedad no degenerada, en general | Resumen | No; la herencia de aquí es un caso particular con prueba más corta |
| [arXiv:1909.11940](https://arxiv.org/abs/1909.11940) | Agregar flujos conserva multiestacionariedad y biestabilidad | Resumen | No |
| Banaji, Boros y Hofbauer, [arXiv:2406.13451](https://arxiv.org/abs/2406.13451) | Bifurcaciones de redes planas con pocas reacciones. Su Lema 27 da las redes bimoleculares biestables más simples, con un estado estable en el origen | Resumen y ese lema | No: esas redes no son completamente abiertas |
| T. Wilhelm, *The smallest chemical reaction system with bistability*, BMC Syst. Biol. 3:90 (2009) | Un ejemplo mínimo de biestabilidad | No leído; citado por el anterior | No, según esa cita |
| [arXiv:2610.27188](https://arxiv.org/abs/2610.27188) | Puntos canard en redes planas | Solo el título | No parece |
| Ramakrishnan y Bhalla, *PLoS Comput. Biol.* (2008), PMC2440819 | Muestreo de interruptores pequeños | Resumen | No: es muestreo |
| C. Pantea, *Bistability in mass action: inheritance from small subnetworks*, ECMTB 2018 | Herencia de la biestabilidad (charla) | **No leído**; citado por Peng | Podría contener la idea de la herencia |
| **Lixiviant**, *Reaction-minimal cusps in planar bimolecular mass-action networks: an exhaustive certified classification*, v1.1 (22-sep-2026) | Cúspides mínimas en redes planas bimoleculares | **NO LEÍDO** | **Sin confirmar. Es el riesgo principal** |

## El manuscrito que falta leer

- La dirección que da Peng responde "página no encontrada" (404, 24-dic-2026), y el sitio ya no menciona el manuscrito en su índice ni en su mapa. El buscador indica que el título también aparece en el repositorio público `michael-mislan/Reaction_Networks` (entrada P040); no se tuvo permiso para abrirlo.
- **Por qué importa:** cerca de una cúspide hay dos estados estables, así que una lista de cúspides mínimas se parece a una lista de redes biestables mínimas. Peng dice que una de sus redes (N0549) aparece allí como plantilla 02.
- **Por qué puede ser otra cosa:** cuenta el mínimo de reacciones de redes planas en general. Aquí las cuatro reacciones de flujo son obligatorias y no cuentan. Esto es una suposición a partir del título, no una lectura.
- **Qué revisar:** si su lista incluye redes con entrada y salida de las dos especies, y si demuestra que no hay otras redes biestables.

## Qué no se debe presentar como nuevo

1. Las 27 redes de tres reacciones sin el complejo 0 (Peng).
2. Que la lista coincide con salidas iguales e independientes, en esa clase (Peng).
3. Los 16 átomos y los pesos de 20 de los 33 conjuntos maximales (trabajo anterior de Campozano).
4. La herencia. Peng ya la usa para la biestabilidad, con salidas iguales o independientes; aquí solo es nueva la prueba algebraica.
5. La traza siempre negativa, que dos estados difieren en las dos especies, y la reducción a los ceros de una función de una variable (Peng, Lema 3).

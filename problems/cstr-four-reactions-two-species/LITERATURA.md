# Literatura (búsqueda del 21-dic-2026)

**Conclusión provisional:** no apareció ninguna clasificación de redes completamente abiertas de dos especies con cuatro reacciones reversibles.

**Límite de esta búsqueda:** arxiv.org está bloqueado en la red de esta sesión. De los trabajos de abajo solo se vieron los resúmenes y extractos que da el buscador, no el texto completo. [NO LEÍDO COMPLETO]

| Trabajo | Qué cubre | ¿Cubre nuestra clase? |
|---|---|---|
| Bo Peng, *Bistability with equal and independent removal in small bimolecular networks*, [arXiv:2610.32739](https://arxiv.org/abs/2610.32739) (oct. 2026) | Dos especies, hasta **tres** reacciones internas **dirigidas**; 681 redes, 27 biestables | No: cuatro reversibles son ocho dirigidas. Es el más cercano; ver la sección siguiente |
| Joshi & Shiu, [arXiv:1108.5238](https://arxiv.org/abs/1108.5238) | Dos reacciones reversibles | No |
| Joshi, [arXiv:1207.6018](https://arxiv.org/abs/1207.6018) | Una reacción | No |
| S. Yao, Sadeghimanesh & England, *Bull. Math. Biol.* 87 (2025) 176, [arXiv:2407.01760](https://arxiv.org/abs/2407.01760) | Redes abiertas en general; método, no clasificación | No |
| *Positive steady-state varieties of small chemical reaction networks*, [arXiv:2406.09514](https://arxiv.org/abs/2406.09514) | 210 redes de dos especies y dos reacciones | No |
| *Canard points in planar mass-action networks*, [arXiv:2610.27188](https://arxiv.org/abs/2610.27188) | Puntos canard en redes planas | No (otra propiedad) |
| Banaji, Boros & Hofbauer, *Nonlinear Dyn.* 112 (2024) 21425–21448, [arXiv:2406.13451](https://arxiv.org/abs/2406.13451) | Bifurcaciones de redes de dos especies con hasta cuatro reacciones y productos de hasta tres moléculas | No (otra pregunta) |
| Lixiviant (2026), *Reaction-minimal cusps in planar bimolecular mass-action networks* | Citado por Peng. **No se pudo abrir**: solo conocemos el título | No confirmado |

## Peng (arXiv:2610.32739) y nuestra clasificación

**De dónde sale cada dato:**
- Luis indicó el 21-dic-2026 que la clase es: dos especies, hasta 3 reacciones dirigidas, 5 complejos (sin el 0), 27 redes biestables, y que las 27 contienen alguno de los 16 átomos. Yo no he leído el texto completo; la auditoría independiente sí, y confirmó la clase y la entrada y salida de todas las especies.
- El resumen que muestra el buscador dice 681 redes y 27 biestables.
- **Comprobación propia del conteo** (`scripts/f1_crosschecks.py`): con los complejos A, B, 2A, A+B y 2B hay 20 reacciones dirigidas. Los conjuntos de 0 a 3 reacciones, salvo intercambio A↔B, son 1 + 10 + 100 + 570 = **681**. Coincide, y confirma la descripción de la clase (681 incluye la red sin reacciones).
- De esas 681, **129** contienen alguno de los 16 átomos (7 de dos reacciones y 122 de tres). 15 de los 16 átomos caben en su clase; el que falta es `A+B → 0 ; A → 2A`, porque usa el complejo 0.

**Multiestacionaria no es lo mismo que biestable:**

| | Multiestacionaria (nuestra pregunta) | Biestable (la de Peng) |
|---|---|---|
| Qué pide | dos o más estados estacionarios positivos con las mismas constantes | dos estados estacionarios positivos **estables** |
| En la planta | hay dos puntos de operación posibles | el reactor puede quedarse trabajando en cualquiera de los dos |

- Un estado puede ser inestable. Es como una pelota en la cima de una loma: está en equilibrio, pero cualquier perturbación la saca, y el reactor no se queda ahí.
- Toda red biestable es multiestacionaria. La inversa no vale: puede haber dos estados con uno solo estable.
- Por eso 27 es menor que 129, y no hay contradicción. Las 27 deben contener un átomo, porque la lista de 16 está completa (en Lean, `CSTR.Coverage.classification_dir`). **Comprobación propia (21-dic-2026, `scripts/peng_check.py`):** las 27 son distintas entre sí, también al intercambiar A y B, y cada una contiene un átomo de dos reacciones (se usan 7 de los 16). La lista es la Tabla 1 que pasó Luis, leída con una herramienta automática (X = A, Y = B); no la comparé con el PDF. La auditoría la cotejó después con la fuente de arXiv: coincide fila por fila.
- Los dos trabajos se complementan: Peng decide estabilidad con pocas reacciones dirigidas; aquí se decide multiestacionariedad para cualquier número de reacciones reversibles.

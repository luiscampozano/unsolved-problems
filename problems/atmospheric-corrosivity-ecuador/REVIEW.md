# Revisión interna (Claude, 2026-12-09) — antes de la auditoría de Gemini Hydrogen

Este es un ejercicio de abogado del diablo sobre todo lo hecho. Para cada afirmación se indica la evidencia, la debilidad y cómo se mitiga.

Leyenda: **[OK]** se sostiene · **[DÉBIL]** se sostiene con reservas · **[ABIERTO]** falta trabajo.

## A. Fuentes y transcripción

1. **Datos MICAT Ecuador (Quito Toro 1994). [OK]**
   - Transcritos de las Tablas XII–XVI y cotejados contra las imágenes de las páginas.
   - `v01` reproduce la Tabla XVIII de la tesis en las 10 parejas estación-metal.
   - Verificación independiente: el aeropuerto de Guayaquil (NOAA ISD, 1993–94) da 74,95 % de HR media y 3.042 h de TOW, frente a 75,0 % y 2.800 h de la tesis.
   - *Debilidad:* la tesis no da el mes de inicio de la exposición. Además, los valores son de **un solo año** y de una sola serie de probetas.
2. **FDR ISO 9223:2012. [OK]**
   - Transcrita de la pág. 5 de la norma (copia que aportó Luis). `v02` comprueba la implementación contra una reimplementación aparte, más continuidad y monotonía.
   - *Debilidad:* `v02` lo escribió el mismo autor. Conviene que la auditoría externa coteje las 2 ecuaciones contra la norma.
3. **Tabla 6 de Chico et al. 2017. [OK]**
   - `v03` la coteja celda por celda contra el XML de Europe PMC.
4. **Puerto López (Guerra-Mera 2024). [DÉBIL]**
   - El acero (Tabla 5) está cotejado.
   - Los cloruros están **digitalizados de una figura**: error de unos 0,3 mg/m²·d, despreciable frente a la variabilidad entre meses.
   - *Debilidades:*
     - el método de cloruros es **placa seca**, no la candela húmeda de la ISO; la conversión ×2,40 sale de otro estudio (CENIC 2016) y de 3 sitios;
     - el SO₂ **no se midió** (se supone 1,5);
     - la HR de 92 % es la media del área, no de cada sitio.
5. **Estaciones NOAA ISD. [DÉBIL]**
   - Es una base pública de calidad controlada, pero:
     - muchas estaciones observan solo de día;
     - el catálogo tiene al menos una coordenada dudosa (General Rivadeneira);
     - Limoncocha tiene un sesgo de T de +9,9 °C, dato sospechoso.
   - Las dos se excluyeron de F7e por ese motivo, decidido **antes** de ver el resultado del modelo.

## B. Afirmaciones principales

| # | Afirmación | Evidencia | Estado |
|---|---|---|---|
| 1 | La FDR del acero acierta la categoría en 4 de 5 estaciones MICAT del Ecuador | F3, con todo medido | **[OK]**, pero n = 5 |
| 2 | La FDR del zinc duplica en promedio lo medido | F3: razón de 2,08 con n = 5 | **[DÉBIL]**: el MICAT usó probeta de **acero galvanizado**, no zinc puro (ISO 9226). Puede explicar parte del sesgo |
| 3 | La FDR del acero se equivoca hacia ambos lados; acierta 4 de 6 localidades ecuatorianas y el 61 % en el MICAT | F3, F5 (n = 54; mediana del error factor 1,5; 26 % fuera del doble), F10, F11 | **[OK]** tras la auditoría de Gemini: Puerto López cuenta como **una** localidad (antes se decía "4 de 11" y "factor 2", que exageraba) |
| 4 | El Ecuador no difiere del resto del MICAT | F5, permutación p = 0,75 | **[DÉBIL]**: con n = 5 la potencia es muy baja. "No difiere" significa "no se detecta diferencia" |
| 5 | ERA5 y ERA5-Land son más húmedos que las estaciones en la sierra (+6,5 pts) | F7 y F7e: 17 estaciones, a las mismas horas | **[OK]** |
| 6 | La corrección regional solo sirve en la sierra; en la costa el error es de cada sitio | F7e, dejando fuera la celda | **[OK]** con este método. *Debilidad:* el sesgo de las estaciones que solo observan de día puede no ser el de todo el día |
| 7 | El TOW corregido es útil en la sierra y no en la costa seca | F8b: 3 de 4 sitios de sierra dentro de la banda; Guayaquil y Salinas fuera | **[OK]**, con pocos puntos |
| 8 | Lejos del mar y de la industria, el clima deja la costa y la sierra en C2 para el acero; en la Amazonía es extrapolación | F9, F9b, ISO 9223 Tabla C.1 | **[OK]** para costa y sierra: F9b da C2 en 15 de 16 combinaciones de fondo (Pd de 0,7 a 5; Sd de 1 a 5). En la Amazonía no hay mediciones y la Tabla C.1 (informativa) sugiere C3. Para el zinc **no** es robusto. Es coherente con lo medido tierra adentro (Quito, Guayaquil y Riobamba en C2), pero la Amazonía **no tiene ninguna medición** |
| 8b | El error de la FDR es estructural, no de medición | F14: el error de las entradas explica ~6 % de la varianza | **[OK]**, con los supuestos de error de medición declarados |
| 9 | En la costa, la categoría la decide el cloruro | F6, F10, F3 (Salinas, San Cristóbal) | **[OK]** cualitativamente. Los umbrales de F6 heredan el error de la FDR |

## C. Riesgos de sesgo de nuestro lado

- **Selección de estudios:** solo se usaron estudios con datos abiertos. Guerra et al. 2018 (de pago) y el estudio de Manta (CENIC, ref. 13 de Guerra-Mera 2024) no se pudieron leer. Si cambiaran la conclusión, sería sobre la costa.
- **Decisiones tomadas después de ver datos:**
  - umbral de 1.200 m para la sierra (se cambió desde 1.000 m después de ver que Puyo y Macas caían en la sierra; la razón es geográfica, no el resultado);
  - exclusión de 2 estaciones ISD.

  Ambas quedan declaradas en el diario.
- **Comparaciones múltiples:** se probaron 4 modelos de corrección (M0–M3). Se eligió M1 para la sierra en el mapa porque M3 necesita la altura del sitio, no por tener el menor error. La ventaja de M3 sobre M1 es pequeña: 3,81 contra 3,94 puntos.

## D. Lo que NO afirma este trabajo

- No hay un mapa de categorías de corrosividad válido para la costa, porque falta un mapa de cloruros.
- No se predice la vida del galvanizado año por año: F4 es solo un orden de magnitud con pérdida constante.
- No se dice nada sobre interiores, salpicadura marina ni microclimas industriales específicos.

## E. Pendiente antes del paper

1. Leer Guerra et al. 2018 y el estudio de Manta, si Luis los consigue.
2. Probar si la FDR del zinc mejora considerando que la probeta MICAT era acero galvanizado.
3. Anuarios del INAMHI o estaciones horarias de la costa seca, para entender la falla de ERA5 en Guayaquil y Salinas.
4. Auditoría de Gemini Hydrogen sobre: la transcripción de la FDR, la digitalización de la Fig. 3, el criterio de "años horarios", la validación dejando fuera la celda y el uso de n = 5.

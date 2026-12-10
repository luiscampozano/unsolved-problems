# Guía preliminar para auditoría: corrosividad atmosférica en el Ecuador

**Estado:** borrador de trabajo (2026-12-09). Todavía no tiene auditoría externa. No reemplaza a la ISO 9223, la ISO 9224, la ISO 14713 ni a las especificaciones del proyecto. Cada afirmación remite al script o a la fuente que la sostiene (ver `README.md` y el diario).

## 1. Lo que dicen los datos

1. **En la costa y la sierra, lejos del mar y de la industria, el acero al carbono cae en C2** (baja).
   - Medido: Quito 8–18 µm/año (EPN 2014); Guayaquil 13,1 y Riobamba 4,3 µm/año (MICAT 1993–94).
   - Estimado con el clima corregido de todo el continente: C2 en las 373 celdas (F9).
   - **La Amazonía no tiene mediciones.** Allí el C2 es solo una extrapolación de la ecuación, y la tabla informativa C.1 de la propia norma sugiere C3 para zonas tropicales poco contaminadas.
2. **El zinc del galvanizado, en esos mismos sitios, también da C2** (medido: 0,10–0,43 µm/año). La ecuación de la norma lo pone en el límite C2/C3, porque tiende a duplicar la pérdida de zinc (F3).
3. **Lo que sube la categoría es la sal marina o el SO₂, no el clima** (F6, F9, F10).
   - Salinas (base naval, junto al mar): acero C3.
   - Puerto López, de 20 a 1.000 m del mar: acero C3; sobre el mar, C4.
   - San Cristóbal: C3.
   - Esmeraldas, junto a la refinería (1993–94): acero C4.
4. **La estimación de escritorio de la ISO 9223 se equivoca hacia ambos lados** (F11).
   - En las localidades ecuatorianas con todos los datos acertó la categoría del acero en 4 de 6: 4 de 5 estaciones MICAT, y falló en el transecto de Puerto López (6 sitios en 1 km que cuentan como una sola localidad).
   - En Iberoamérica (MICAT) acierta el 61 %; el error mediano es un factor 1,5 y una de cada cuatro mediciones se equivoca por más del doble.
   - Subestimó Esmeraldas (industrial) y sobreestimó la costa húmeda de Manabí.
5. **Los datos climáticos de satélite (reanálisis ERA5) no sirven tal cual para el tiempo de humectación** (F7, F12, F13).
   - En la sierra exageran la humedad de la tarde. Corregidos, son útiles.
   - En la costa seca (Guayaquil, Salinas) cuentan el doble de horas mojadas y **no hay corrección regional** que lo arregle.

## 2. Procedimiento sugerido para auditar la especificación de protección

| Paso | Pregunta | Si la respuesta es sí |
|---|---|---|
| 1 | ¿El sitio está a menos de ~1 km del mar abierto? (En estuarios la evidencia es mixta: Guayaquil, junto al Guayas, midió C2; en el estuario de Bahía de Caráquez, Guerra et al. 2018 reportan C4 predominante. Medir.) | Tratarlo como **costero**. La categoría la decide el cloruro. Esperar C3 o más (medido) y no aceptar una justificación de C2 basada solo en el clima |
| 2 | ¿Hay a menos de unos km una refinería, una termoeléctrica o una industria con emisiones de azufre? | Tratarlo como **industrial**. En Esmeraldas se midió C4 en acero; la ecuación ISO no lo capta (haría falta 17 veces el SO₂ medido) |
| 3 | ¿La categoría declarada en la especificación sale **solo** de la ecuación ISO o de un mapa climático? | Pedir su justificación. En Iberoamérica la ecuación falla la categoría en ~4 de cada 10 casos: una categoría de diferencia es común |
| 4 | ¿La decisión depende de la categoría? Por ejemplo, el espesor de zinc o la elección entre sistemas de pintura C3 y C4 | **Medir**: probetas de acero y zinc durante un año (ISO 9226), cloruros con candela húmeda y SO₂ (ISO 9225). Los cloruros se miden **12 meses seguidos**: en el campus de la ESPOL, 17 días de julio de 1990 dieron 52 mg/m²·d, mientras la media anual MICAT de 1993–94 en el mismo campus fue 1,6 (unas 30 veces menos). Una campaña corta no sirve para clasificar |
| 5 | ¿Sitio tierra adentro, sin industria ni mar? | En la costa y la sierra, C2 es razonable para el **acero**, con lo medido en Quito, Guayaquil y Riobamba como respaldo. Para el **zinc** la ecuación no decide (queda en el límite C2/C3): medir. En la **Amazonía** no hay mediciones y la norma sugiere C3 para zonas tropicales: medir antes de aceptar C2 |

## 3. Referencias rápidas

**Espesor medio mínimo del galvanizado en caliente (ISO 1461, no centrifugado):**

| Espesor del acero | Galvanizado |
|---|---|
| > 6 mm | 85 µm |
| > 3 a 6 mm | 70 µm |
| 1,5 a 3 mm | 55 µm |
| < 1,5 mm | 45 µm |

**Pérdida de zinc medida en el Ecuador (MICAT 1993–94, un año, probeta de acero galvanizado):** de 0,10 µm/año (Riobamba) a 1,12 µm/año (San Cristóbal).
- A ese ritmo, 85 µm durarían muchas décadas incluso en la costa (F4).
- Es **un orden de magnitud**, no una predicción. La pérdida del primer año no se extrapola directamente, y no hay datos de salpicadura ni de zonas industriales severas.

**Cloruros, según la ecuación ISO** (F6; clima costero de 25 °C y 78 % de HR, SO₂ de fondo):

| Categoría del acero | Desde |
|---|---|
| C3 | ~16 mg/m²·d |
| C4 | ~59 mg/m²·d |
| C5 | ~133 mg/m²·d |

Estos umbrales heredan el error de la ecuación (mediana de un factor 1,5; a veces más del doble). En Puerto López, con unos 35–50 mg/m²·d medidos por placa seca, se midió C3, no C4.

## 4. Qué falta para que esta guía sea definitiva

- Un **mapa de depósito de cloruros** del litoral ecuatoriano: hoy solo hay perfiles en Manabí y puntos en Salinas, Esmeraldas y San Cristóbal.
- Mediciones en la **Amazonía** y en más sitios industriales.
- Auditoría externa (Gemini Hydrogen) y publicación.

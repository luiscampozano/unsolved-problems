# Revisión — qué está hecho y qué no (al 2026-12-10, sesión 2b)

Autor: Ing. Luis Campozano, MBA · Asistente: Claude (Anthropic) · Auditoría independiente prevista: Gemini Hydrogen.
Diario completo: `journal/2026-12-10-complementariedad-hidrologica.md`.

## Hecho (con script reproducible)

| Paso | Qué | Resultado clave | Script |
|---|---|---|---|
| F0 | Descarga de datos públicos | 48 informes CENACE 2012–2025 (Release `datos-cenace`); Zenodo de Sterl 2026; NOAA; GloFAS; NASA POWER; CHIRPS; HydroBASINS (polígonos usados) | f0, f3a, f3c, f3d, f5a |
| F1 | Digitalización CENACE | Caudal mensual 2012–2025 (13 series); energía anual por central 2018–2025; energía mensual por unidad de negocio 2012–2013 y 2016–2017; cotas 2017 y 2019–2025 | f1a–f1f |
| V01 | Control de lectura | 533/660 meses coinciden con los insumos de Sterl (≤ 0,5 %). Se detectaron años **sintéticos** en esos insumos (Coca Codo 2018, 2022–2024; Delsitanisagua 2019–2021; Agoyán 2018) | validacion/v01 |
| F2 | Gemelo caudal→energía | **v6 (tope diario, Molino): pasa a escala mensual (7,4 % en validación 2020–2025) y en 4 de 6 años a escala anual.** v5 con energía CELEC: Paute sigue −11 % a −21 % en 2022–2024 (la energía no era el problema); Minas SF −3/−8/+1 %. **No pasa** la puerta anual (< 5 %) en 2023–2025 (error mediano 13–14 %). **Pasa** a escala mensual en Agoyán 2019–2020 (6,9 % mensual; −0,9 y −2,4 % anual). Paute no se reproduce mes a mes | f2, f2v2, f2v3, f2v4, v02 |
| F3 | Series largas | GloFAS: solo 1997–2025, con tendencia al alza y sequías subestimadas; pasan el criterio doble solo Delsitanisagua y Minas San Francisco. CHIRPS (cuencas reales HydroBASINS) no explica los caudales amazónicos; sí Daule-Peripa | f3a–f3d |
| F4 | Complementariedad (caudal observado) | Las vertientes **no son opuestas** (r mensual entre −0,16 y +0,39). Pacífico sur (Jubones) **cae junto** con la Amazonía (r de anomalías 0,42–0,72; confirmado 1997–2025 con GloFAS: 0,70). Pacífico norte (Daule) independiente y ligado a Niño 1+2 (r = 0,62) | f4a, f4b |
| F4c | ¿Cuánto compensa? | En meses de déficit amazónico fuerte, el Pacífico cubre en promedio ~6 % del faltante (agua ponderada por MW); techo teórico ~26 % por su poca potencia; ago–dic 2024: 0 % (el Pacífico estaba más seco) | f4c |
| F6 | CELEC Sur (datos públicos, autorizado por Luis) | Energía diaria por central 2010–2026; coincide con CENACE 0,1–1,1 % (v03) y destapó 3 errores de lectura propios. Caudales y cotas diarios: en descarga | f6a, f6b, f6c |
| F7 | Anuarios Hidrológicos INAMHI | 52 anuarios oficiales (1963–2016) catalogados; 1994–2013 extraídos (183 estaciones). **Segunda muestra independiente confirma**: Paute × Jubones r de anomalías 0,70 (IC 0,60–0,79), P(sequía conjunta) 0,57; Pacífico norte independiente y ligado a Niño 1+2 | f7a, f7b, f7c |
| F5 parcial | Dónde complementan sol y viento | Solar complementa por temporada en casi todo el país (r mediana −0,56); eólico en franja occidental (mín. −0,84); sep–dic 2024: viento +9 % mediana | f5a, f5b |

## Hipótesis abiertas (NO son conclusiones)
1. ~~Caudal publicado del Paute posiblemente bajo en 2022–2024.~~ **Casi descartada (sesión 2b):** con caudal diario de CELEC y tope de turbinas diario, la energía de Molino 2022–2023 se reproduce con ±2,4 % (F2 v6); el exceso aparente venía del vertimiento diario en años húmedos que un modelo mensual no ve. Residuo: 2024 −6 %. Texto original: Tres fuentes independientes (energía, GloFAS, CHIRPS) dicen que 2024 estuvo entre 0,76 y 0,93 del normal, frente al 0,58 publicado; en 2023 dicen normal o húmedo frente a 0,75. En 2012–2013 y 2017–2021 energía y caudal coinciden. Falta un balance de agua mensual de Mazar.
2. **Relación energía/caudal de Agoyán y San Francisco sube 5–19 % desde 2023.** ¿Rehabilitación o cambio de método de medición?

## No hecho todavía
- Dimensionar MW de solar, eólico o generación firme para una confiabilidad dada (F5 completo). **Bloqueado** hasta que el gemelo pase su puerta para las centrales con embalse.
- Anuarios INAMHI 1963–1992: están escaneados (impresión matricial); el OCR directo falla. Requiere preprocesar imagen y validar a ojo.
- Coca Codo 2024–2025 mensual oficial (solo hay cifras de prensa, usadas únicamente para verificar).
- Capítulos 2–4 del Plan Maestro 2023–2032 (descarga bloqueada).
- Auditoría de Gemini Hydrogen y paper ES/EN (solo al final).

## Separación calculado / supuesto / hipotético
- **Calculado:** todo lo de la tabla "Hecho", con su script.
- **Supuestos declarados:**
  - pesos por MW de los índices;
  - coordenadas aproximadas de las tomas;
  - cotas máximas de Mazar (2.153 msnm) y Daule-Peripa (85 msnm);
  - curvas volumen–nivel de Sterl 2026;
  - cajas de cuenca de F3c (reemplazadas por HydroBASINS en F3d).
- **Hipotético:** las dos hipótesis abiertas.

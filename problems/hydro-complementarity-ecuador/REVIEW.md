# Revisión — qué está hecho y qué no (al 2026-12-13, sesión 6: tras la auditoría)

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
| F8 | Gemelo diario del sistema sur y MW (pregunta 3) | Complejo Paute: 6,8 % mensual en validación 2022–2025 (Qc efectivo 105 m³/s). Para cubrir el déficit en ≥ 90 % de los meses (2011–2025): 240 MW firmes, ~420 MW eólicos (mejor sitio, MSR), ~1.130–1.210 MW solares, o ~610 MW de mezcla 50/50. 500 + 500 MW cubrirían ~91 % del déficit de 2024 (MSR; ~55 % con NASA POWER). Minas SF cubre 3 % del déficit de Paute (energía) | f8a, f8b, f8c |
| F6f | Río Coca (Coca Codo), Agoyán y Manduriacu, diario 2016–2026 (CELEC) | Validado contra CENACE (0,2 %). Coca y Mazar se secan juntos: r anomalías diarias 0,57 (0,51–0,62), P = 0,53. Manduriacu (Pacífico norte) casi independiente del Coca (r 0,19; P 0,32) y su excedente 2024 fue 22 GWh. Coca 2024: media normal (0,91), pero ago–nov al 57–76 % | f6e, f6f |
| F9 | Sistema amazónico completo (Paute + Coca + Agoyán) y MW (pregunta 3) | Gemelo Agoyán pasa (6,2 %); Coca Codo no pasa (cambio de régimen desde 2022) → se usa su potencial hidrológico con dos supuestos que acotan. Déficit 2024: 2.300–2.975 GWh. Para ≥ 90 % de los meses (2017–2025): 300–330 MW firmes, 510–635 MW eólicos MSR, 730–890 MW mezcla 50/50, 1.280–1.600 MW solares MSR. 500+500 MW cubren 72–82 % de 2024; 1.000+1.000 MW, 91–100 %. El Pacífico (Minas SF + Manduriacu) cubre 4–5 % (1 % en 2024). Afluentes altos del Coca 1994–2013 también se secaban con el Paute (r anom 0,22–0,42). ENSO: |r| ≤ 0,21 en 2016–2026 | f9a–f9e |
| F10 | Robustez antes de la auditoría | MW P90 cambian ≤ 16 % con otro "normal" (media/mediana, 2017–2023/2025); jackknife por años no mueve las correlaciones diarias; déficit 2024 con energía observada 2.400 GWh (dentro del rango de F9b) | f10 |
| F11 | Demanda y racionamientos (CENACE) | Racionamiento oficial 2024 = 1.923 GWh = 65–83 % del déficit hidroeléctrico amazónico; 2023 = 130 GWh = 10 % (cubierto por térmica e importación). Firme P90 ≈ 9–10 % de la demanda media 2024 | f11 |
| F12 | Correcciones de la auditoría (R1–R5) | Sequía con percentil 20 empírico; ceros pre-operación fuera; San Francisco en cascada; bandas Qc ±20 %. MW ≥ 90 % de los meses: firme 203–419; eólico MSR 369–792 (piso); mezcla 548–1.119 (piso). Déficit 2024: 2.028–3.403 GWh. Daule-Peripa no compensa (P sequía conjunta 0,28–0,54) | f12, f4a, f7c, f9e |
| F5 parcial | Dónde complementan sol y viento | Solar complementa por temporada en casi todo el país (r mediana −0,56); eólico en franja occidental (mín. −0,84); sep–dic 2024: viento +9 % mediana | f5a, f5b |

## Hipótesis abiertas (NO son conclusiones)
1. ~~Caudal publicado del Paute posiblemente bajo en 2022–2024.~~ **Casi descartada (sesión 2b):** con caudal diario de CELEC y tope de turbinas diario, la energía de Molino 2022–2023 se reproduce con ±2,4 % (F2 v6); el exceso aparente venía del vertimiento diario en años húmedos que un modelo mensual no ve. Residuo: 2024 −6 %. Texto original: Tres fuentes independientes (energía, GloFAS, CHIRPS) dicen que 2024 estuvo entre 0,76 y 0,93 del normal, frente al 0,58 publicado; en 2023 dicen normal o húmedo frente a 0,75. En 2012–2013 y 2017–2021 energía y caudal coinciden. Falta un balance de agua mensual de Mazar.
2. **Relación energía/caudal de Agoyán y San Francisco sube 5–19 % desde 2023.** ¿Rehabilitación o cambio de método de medición?

## No hecho todavía
- Sistema completo: hecho para la Amazonía (F9) con 9 años (2017–2025); la meta 95 % depende de pocos meses. Falta Daule-Peripa (sin energía diaria pública) y una serie larga del Coca (pedir al INAMHI). Demanda: hecha a escala mensual (F11).
- Gemelo de Coca Codo: no pasa su puerta por cambio de régimen de la planta; el déficit de Coca se reporta como rango.
- Viento andino: NASA POWER no sirve (Villonaco 0,05 vs 0,51 real); falta Global Wind Atlas con variación interanual.
- Anuarios INAMHI 1963–1992: escaneados (impresión matricial); OCR probado con preprocesamiento y descartado por errores (ver diario F7d). Opción: transcripción manual de ~180 filas o pedir datos digitales al INAMHI.
- Auditoría de Gemini Hydrogen recibida (`AUDITORIA-GEMINI-2026-12-13.md`) y respondida punto por punto (`RESPUESTA-AUDITORIA.md`). Guía actualizada a v2.
- Límites fuertes declarados: perfiles solar/eólico MSR sin variación interanual (MW renovables = piso); gemelo de Paute empírico sobre caudal regulado; sin Daule-Peripa, Toachi-Pilatón ni Delsitanisagua en el déficit.
- Solicitud de datos al INAMHI: borrador entregado a Luis (2026-12-12); pendiente de envío y respuesta.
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

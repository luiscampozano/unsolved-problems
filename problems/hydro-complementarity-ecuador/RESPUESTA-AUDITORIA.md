# Respuesta a la auditoría de Gemini Hydrogen (2026-12-13)

Informe original: `AUDITORIA-GEMINI-2026-12-13.md` (sin cambios). Correcciones pre-registradas en `journal/2026-12-13-complementariedad-hidrologica.md` antes de recalcular. Autor: Ing. Luis Campozano, MBA. Análisis: Claude (Anthropic).

## Resumen
Se aceptan los cuatro hallazgos mayores y los dos menores. Al corregir el hallazgo 3 apareció un problema adicional (R1b: ceros de REVUB en meses previos a la operación), también corregido. Las conclusiones cualitativas se mantienen; los números cambian y los rangos de capacidad se ensanchan.

| Hallazgo | Severidad | Respuesta | Qué cambió |
|---|---|---|---|
| 1. Perfiles MSR sin variación interanual; balance mensual | Mayor | **Aceptado. Se declara.** No hay series públicas multianuales para corregirlo | Todos los MW solares y eólicos se rotulan "piso": año renovable climatológico fijo, sin riesgo de sequía eólica/solar simultánea y sin restricciones horarias |
| 2. Gemelo de Paute sobre caudal regulado (24811) y frágil a Qc | Mayor | **Aceptado.** Se reporta como modelo empírico de la operación histórica de Mazar, no como gemelo físico; se agregan bandas Qc ±20 % y una variante con caudal natural | F12. Paute con Qc 84 / 105 / 126 pasa la validación (8,5 / 6,5 / 7,1 %): Qc está mal identificado, de ahí la banda. Agoyán solo pasa con su Qc base (6,2 %; ±20 % da 12,4 y 10,9 %). La variante con caudal natural de entrada a Mazar no pasa (17,3 %) y queda fuera del rango, como estaba pre-registrado |
| 3. Sequía con z < −0,84 sobre caudales asimétricos (f4a, f7c, f9e) | Mayor | **Aceptado.** Sequía = percentil 20 empírico por mes calendario; se agrega r de anomalías logarítmicas | Ver tabla de cambios abajo |
| 3b (nuevo, R1b). Ceros de REVUB antes de la operación en la serie maestra | — (encontrado al corregir 3) | **Corregido en f1c** | Coca Codo ene–abr 2016 y Minas SF ene–sep 2018 dejan de contar como meses con caudal 0 |
| 4. Falta San Francisco (212 MW) | Mayor | **Aceptado.** Se incluye como cascada de Agoyán: E_SF = 1,292 · E_Agoyán (mediana de la razón anual CENACE 2018, 2021–2025) | F12 |
| 5a. C1: "6 %" es media, no mediana | Menor | **Aceptado** | C1 = media 6,4 % en déficit fuerte (A < 0,7); mediana 0 % |
| 5b. k de F9a-2 (modelo rechazado) en Coca "obs" | Menor | **Aceptado; se justifica.** Los supuestos "obs" (4,58 MW por m³/s, tope 145) y "dis" (6,76, tope 222) no se usan como modelo validado, sino como cotas: el déficit real observado de Coca en 2024 (602 GWh) cae entre ambos (244 y 1.158 GWh). En meses secos la relación observada es 3,8–3,9 MW por m³/s (F10d) | Texto |
| 6. Línea mal registrada en f1b; nombres con residuos en f7b | Menor | **Corregido** | f1b contaba +1 línea por página; muestra al azar 10/10 correcta. Valores de caudal idénticos |

## Cambios en las afirmaciones

| # | Antes | Después |
|---|---|---|
| A1 r crudo CENACE | −0,16 a +0,39 | −0,03 a +0,48 (por R1b: los ceros previos a la operación distorsionaban la correlación; corrección hecha el 2026-12-13 en la sesión 7, al preparar el paper) |
| A2 r crudo INAMHI | +0,03 a +0,69 | sin cambio |
| B1 Paute × Jubones | P = 0,57 | P = 0,50 (0,24–0,77); r anom 0,70; r anom log 0,78 |
| Amazonía × Minas SF (f4a) | r anom 0,42–0,72; P 0,16–0,50 | r anom 0,35–0,84; P 0,42–0,83 |
| Amazonía × Daule-Peripa (f4a) | P 0,00–0,14 ("Daule casi nunca seco cuando la Amazonía lo está") | P 0,28–0,54 (IC inferior 0,14–0,35); r anom −0,04 a 0,08. **Daule no compensa**: casi independiente, en todo caso levemente acompañante |
| Pacífico norte (f7c) | P 0,14–0,29 | P 0,21–0,33, IC incluyen 0,20 (independencia) |
| B6 afluentes altos del Coca | P 0,17–0,50 | P 0,30–0,50 |
| C1 | ~6 % | media 6,4 % (A < 0,7), mediana 0 % |
| C3 Pacífico frente al déficit amazónico | 4–5 %; 2024: 1 % | 4,0–7,0 %; 2024: 0,6–1,0 % |
| E1 déficit 2024 | 2.304–2.975 GWh (sin San Francisco) | **2.028–3.403 GWh** (con San Francisco y Qc ±20 %); control con energía observada: 2.533 GWh |
| E3 firme P90 / P95 | 297–331 / 430–499 MW | **203–419 / 384–595 MW** |
| E3 eólico MSR P90 | 512–635 MW | **369–792 MW (piso)** |
| E3 mezcla 50/50 MSR P90 | 729–892 MW | **548–1.119 MW (piso)** |
| E3 solar MSR P90 | 1.283–1.598 MW | **1.000–2.071 MW (piso)** |
| E4 cobertura 2024, 500+500 / 1.000+1.000 MW | 72–82 % / 91–100 % | 66–82 % / 89–100 % |
| F1 racionamiento / déficit | 2024: 0,65–0,83 | 2024: 0,57–0,95; 2023: 0,09–0,11 |

## Respuesta a las observaciones de las 10 preguntas
- **Pregunta 2 (pocos años):** de acuerdo; el P95 depende de pocos meses, casi todos de 2024. En el paper se presentará el P90 como cifra principal y el P95 como indicativo.
- **Pregunta 8 (sistema incompleto):** de acuerdo; se llamará "principales centrales amazónicas (Paute, Coca Codo, Agoyán–San Francisco)" y no "sistema completo". Daule-Peripa, Toachi-Pilatón y Delsitanisagua quedan como límites declarados.
- **Redondeo en 4 CSV:** diferencias en la última cifra decimal por manejo de zona horaria entre versiones de pandas; no cambian ninguna afirmación.

## Reproducción
Orden actualizado: f1b → f1c → f4a → f4c → f4d → f6c → f7b → f7c → f9e → f12 (además del orden de la guía). Todos los resultados nuevos se regeneran idénticos desde cero (md5, diario sesión 6).

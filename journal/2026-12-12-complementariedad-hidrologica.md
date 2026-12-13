# Diario — complementariedad hidrológica (2026-12-12)

## Sesión 4 (20:05–00:05, 4 h autorizadas por Luis): robustez y guía de auditoría

Reglas pre-registradas ANTES de correr F10 (pruebas de robustez):
- F10a, MW del sistema amazónico (F9b) bajo cambios del "normal": (1) media en vez de mediana; (2) período de referencia 2017–2023 (sin los años secos 2024 y el atípico 2025); (3) ambos. Se considera FRÁGIL si los MW P90 de firme o de mezcla 50/50 cambian más de ±30 % frente al caso base.
- F10b, sequías conjuntas diarias (Coca–Mazar, Mazar–Minas, Coca–Manduriacu): jackknife por años (quitar un año a la vez). FRÁGIL si al quitar algún año r cambia de signo o P cae a ≤ 0,25 (cerca de la independencia, 0,20).
- F10c, verificación sin modelo del déficit amazónico 2024: suma de energía OBSERVADA (CELEC diaria) de Paute (Mazar + Molino + Sopladora), Coca Codo y Agoyán frente a la mediana 2017–2025 de cada mes. Debe caer dentro o cerca del rango de F9b (2.304–2.975 GWh); si sale fuera por más de 25 %, se revisa F9b.
- F10 resultados (scripts/f10_robustez.py):
  - F10a ROBUSTO: cambio máximo de MW P90 en firme o mezcla = 16,1 % (umbral 30 %). Rango de todas las variantes: firme 249–345 MW, mezcla 50/50 MSR 646–913 MW, eólico 458–643 MW, solar 1.145–1.792 MW. Déficit 2024: 2.073–3.128 GWh.
  - F10b ROBUSTO: Coca–Mazar r 0,55–0,59, P 0,49–0,55; Mazar–Minas r 0,82–0,85, P 0,66–0,69; Coca–Manduriacu r 0,15–0,21, P 0,28–0,34.
  - F10c OK: déficit amazónico 2024 con energía observada = 2.400 GWh (12 meses), dentro del rango F9b. Además se ve por qué no se usa energía observada como base: 2021 sale con 2.092 GWh de "déficit" y 2025 con 1.123, años con caudal normal o alto pero paradas de Coca Codo (erosión/sedimentos). El gemelo/potencial separa hidrología de paradas.
- GUIA-AUDITORIA.md reescrita completa (afirmaciones A1–E6 con cifra, archivo y script; revisiones declaradas; 10 preguntas para romper; formato del informe). Al verificarla contra los archivos se corrigió: A2 (r crudo INAMHI es +0,03 a +0,69, no +0,34), F6d ahora guarda results/f6d_mazar_minas.csv (antes solo imprimía), D4 pasó a script (F10d: Coca en meses secos 3,93 MW por m³/s en 2016–2021 y 3,81 en 2022+; el "~3,9" de la sesión 3 era cálculo aproximado con 30,4 días). requirements.txt: + pyshp, shapely.
- Borrador de solicitud al INAMHI entregado a Luis (correo oficial servicio@inamhi.gob.ec según gob.ec; el trámite de reportes de parámetros puede tener proforma y pago — corrige lo dicho el 2026-12-10 de que era gratis).
### Cierre de la sesión 4
- Reproducibilidad: f6d y f10 regenerados desde cero, resultados idénticos (md5). REVIEW actualizado.
- Siguiente: Luis pasa GUIA-AUDITORIA.md a Gemini Hydrogen; con su informe en Markdown se corrige y luego se escribe el paper ES/EN.

## Sesión 5 (23:39–02:39, tope 3 h autorizado por Luis): demanda y racionamientos
Fuente de la demanda y los racionamientos: informes anuales públicos de CENACE ya presentes en data/raw/cenace/txt.
Reglas F11 pre-registradas (antes de calcular):
1. Demanda de energía mensual servida 2016–2024: tablas "Comparación de demanda de energía y en bornes de generación" de los informes anuales CENACE en data/raw/cenace/txt (si un año aparece en dos informes, gana el más reciente).
2. Energía de racionamientos oficial (texto del informe anual): 2023 = 130.012,6 MWh (27 oct–15 dic); 2024 = 1.922,69 GWh (16–30 abr y 22 sep–19 dic).
3. Estimación propia de la energía racionada 2024 = Σ max(0, D2023_mes·(1+g) − D2024_mes) en abr y sep–dic, con g = crecimiento medio ene–mar 2024 frente a 2023. Debe quedar a ≤ 25 % del oficial.
4. Fracción del déficit hidroeléctrico amazónico (F9b y F10c) que terminó en racionamiento, 2023 y 2024.
5. MW de F9b expresados como % de la demanda media 2024.
- F11 resultados (scripts/f11_demanda_racionamientos.py):
  - Demanda servida mensual 2017–2024 extraída (96 meses). Ojo: la definición publicada cambia entre informes (2023–2024 "incluye exportaciones"); por eso solo se compara dentro de una misma tabla.
  - Regla 3: energía racionada estimada 2024 = 2.376 GWh frente a 1.923 oficial (+24 %, dentro del 25 %, justo). Sesgo: el año base 2023 incluye exportaciones altas en may–ago (aparece como "faltante" de 273–407 GWh/mes en may–ago 2024, meses sin racionamiento). Se usa la cifra oficial.
  - Regla 4: racionamiento oficial / déficit hidroeléctrico amazónico: 2024 = 0,65–0,83 (0,80 con energía observada); 2023 = 0,10. En 2023 el faltante se cubrió casi todo con térmica e importación; en 2024 no.
  - Regla 5: demanda media servida 2024 = 3.392 MW (con exportaciones); firme P90 297–331 MW = 8,7–9,8 %; mezcla P90 729–892 MW = 21,5–26,3 %.
- Cierre sesión 5: f11 regenerado desde cero, idéntico (md5). REVIEW y GUIA-AUDITORIA (sección F) actualizados.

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

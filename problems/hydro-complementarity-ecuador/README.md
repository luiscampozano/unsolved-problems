# Complementariedad hidrológica entre vertientes — Ecuador

**Autor:** Ing. Luis Campozano, MBA (ORCID 0009-0008-4424-9090). Asistencia: Claude (Anthropic); auditoría independiente prevista: Gemini Hydrogen.

## Pregunta
¿Cuánto se compensan **de verdad**, con datos, los caudales y la energía hidroeléctrica de la vertiente amazónica (Paute–Mazar–Sopladora, Coca Codo Sinclair, Agoyán, Delsitanisagua) y la del Pacífico (Daule-Peripa/Marcel Laniado, Minas San Francisco, Toachi-Pilatón), mes a mes y en años secos? ¿Qué tan a menudo se secan a la vez y cómo influye ENSO? ¿Cuánta capacidad complementaria haría falta para un año como 2024?

## Estado
- **Sesión 1 (2026-12-10):** disección, revisión de literatura, subproblemas y hoja de ruta. **Sin cálculos.** Ver `journal/2026-12-10-complementariedad-hidrologica.md`.
- Próximo: F0 (descarga de datos públicos) y F1 (digitalización de informes CENACE), previa aprobación.

## Reglas del proyecto
- Solo datos públicos y métodos documentados en esta carpeta. No se usa ningún modelo, calibración ni dato privado (DataLab Ec, simuladores, informes de auditoría).
- Ningún número sin script reproducible; se separa lo calculado, lo supuesto y lo hipotético.
- Cómputo: GitHub Actions, máximo 8 máquinas simultáneas para este problema.

## Estructura prevista
```
data/        descargas crudas públicas + FUENTES.md (URL, fecha, hash)
src/         funciones reutilizables
scripts/     f0_..., f1_..., una por paso, reproducibles
validacion/  comparación contra energía publicada por CENACE
paper/       borradores ES/EN
```

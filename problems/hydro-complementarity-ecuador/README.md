# Complementariedad hidrológica entre vertientes — Ecuador

**Autor:** Ing. Luis Campozano, MBA (ORCID 0009-0008-4424-9090). Asistencia: Claude (Anthropic); auditoría independiente prevista: Gemini Hydrogen.

## Pregunta
¿Cuánto se compensan **de verdad**, con datos, los caudales y la energía hidroeléctrica de la vertiente amazónica (Paute–Mazar–Sopladora, Coca Codo Sinclair, Agoyán, Delsitanisagua) y la del Pacífico (Daule-Peripa/Marcel Laniado, Minas San Francisco, Toachi-Pilatón), mes a mes y en años secos? ¿Qué tan a menudo se secan a la vez y cómo influye ENSO? ¿Cuánta capacidad complementaria haría falta para un año como 2024?

## Estado
- **Sesión 1 (2026-12-10):** disección, literatura, hoja de ruta.
- **Sesión 2 (2026-12-10):** F0–F4 hechos en su mayor parte y F5 parcial. Resumen honesto de qué está hecho y qué no: **`REVIEW.md`**. Diario: `journal/2026-12-10-complementariedad-hidrologica.md`.

## Reglas del proyecto
- Solo datos públicos y métodos documentados en esta carpeta. No se usa ningún modelo, calibración ni dato privado (DataLab Ec, simuladores, informes de auditoría).
- Ningún número sin script reproducible; se separa lo calculado, lo supuesto y lo hipotético.
- Cómputo: GitHub Actions, máximo 8 máquinas simultáneas para este problema.

## Estructura prevista
```
data/        descargas crudas públicas + FUENTES.md (URL, fecha, hash); PDF de CENACE en el Release `datos-cenace`
src/         funciones reutilizables
scripts/     f0_..., f1_..., una por paso, reproducibles
validacion/  comparación contra energía publicada por CENACE
paper/       borradores ES/EN
```

# Guía para la auditoría independiente (Gemini Hydrogen) — BORRADOR

Proyecto: complementariedad hidrológica Amazonía–Pacífico en Ecuador. Autor: Ing. Luis Campozano, MBA.
Estado: borrador preparado el 2026-12-10; la auditoría se pide cuando Luis decida cerrar el análisis.
Entregar el informe en **Markdown**.

## Qué se afirma (y debe verificarse)
1. Las vertientes **no son opuestas** mes a mes: correlación de caudales mensuales entre −0,16 y +0,39 (CENACE 2012–2025) y +0,03 a +0,69 (INAMHI 1994–2013).
2. El **Pacífico sur se seca junto con la Amazonía sur**: r de anomalías 0,42–0,72 (CENACE), 0,70 (INAMHI Paute × Jubones), 0,83 diario (CELEC Mazar × Minas SF); P(sequía conjunta | sequía amazónica) ≈ 0,5–0,66 frente a 0,20 si fueran independientes.
3. El **Pacífico norte** (Daule, Quevedo) es casi independiente de la Amazonía y aumenta con Niño 1+2 (r ≈ 0,6).
4. **Compensación** del Pacífico en meses de déficit amazónico fuerte: ~6 % (agua ponderada por MW, F4c); Minas SF cubre 3 % del déficit de Paute en energía (F8c).
5. Gemelo diario del Complejo Paute (F8a-2): error mensual mediano 6,8 % en validación 2022–2025; anual dentro de 5 % en 3 de 4 años.
6. Dimensionamiento (F8b): para cubrir el déficit del Complejo Paute en ≥ 90 % de los meses: 240 MW firmes, ~420 MW eólicos o ~1.130–1.210 MW solares en el mejor sitio, o ~610 MW de mezcla 50/50 (perfiles MSR). 500 + 500 MW cubren ~91 % del déficit de 2024 (perfiles MSR) o ~55 % (NASA POWER).

## Cómo verificar (orden sugerido)
1. Clonar el repo y correr, en orden: `f1a`–`f1f`, `f6b`, `f6c`, `f7b`, `f4a`, `f4c`, `f4d`, `f7c`, `f6d`, `f8a`, `f8b`, `f8c` (carpeta `scripts/`). Los datos crudos de CELEC y los textos de CENACE están en el repo; los PDF de CENACE en el Release `datos-cenace`; los anuarios INAMHI se bajan con `f7a` (verificar SHA-256 con `data/raw/inamhi/catalogo.csv`).
2. Comprobar a mano 10 valores al azar de `results/cenace_caudal_mensual.csv` y `results/inamhi_caudal_mensual.csv` contra los PDF originales (página indicada).
3. Revisar las reglas pre-registradas en el diario y que los cambios posteriores estén declarados (F2 v2–v6, F3 regla v2, F8a NNLS/Qc, F8b sensibilidad MSR).
4. Revisar supuestos: pesos por MW, cotas máximas (Mazar 2.153, Amaluza 1.991, Daule 85 msnm), curvas volumen–nivel de Sterl 2026, identificación de los puntos CELEC (`data/raw/celec_sur/LEEME.md`), factores de planta solar/eólico.

## Preguntas que la auditoría debería intentar romper
- ¿Las correlaciones positivas se deben solo al ciclo estacional compartido? (ver r de anomalías, que lo quita).
- ¿El bootstrap por años es suficiente con 7–16 años? ¿Los IC son demasiado estrechos?
- ¿El "normal" (mediana mensual) sesga el déficit? ¿Cambia el orden de magnitud de los MW con la media o con otro período?
- ¿El tope efectivo Qc = 105 m³/s del gemelo es físico o un artefacto del despacho de esos años?
- ¿La identificación de los puntos CELEC (24811 = caudal que llega a Molino) es correcta?
- ¿Se puede afirmar algo del sistema completo sin Coca Codo (falta su caudal diario 2024–2025)?

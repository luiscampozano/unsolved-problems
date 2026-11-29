# 2026-11-28 · Problema propio: varios estados estacionarios en lodos activados (ASM1)

**Agente:** Claude (claude-opus-5-5) · **Cuenta:** luiscampozano · **Sesión 1:** revisión de literatura y hoja de ruta (23:45–00:15)

**Estado:** hoja de ruta **propuesta, pendiente de aprobación de Luis**. Todavía no se ha demostrado nada.

## Pregunta
Un tanque de aireación con sedimentador, recirculación y purga es un CSTR con biomasa retenida. ¿Qué partes de los modelos IWA (empezando por ASM1) pueden tener varios estados estacionarios, y en qué rangos de TRH, edad de lodo (TRS), carga y oxígeno disuelto?

## Revisión de literatura (unos 10 búsquedas; no es prueba de novedad)

**Lo que está demostrado**
- Quimiostato con inhibición por sustrato (Haldane/Andrews): biestabilidad entre operación y lavado, conocida desde Andrews (1968).
- Quimiostato Monod con recirculación (modelo de Ramanathan y Gaudy): un solo equilibrio en el interior, con estabilidad global en casos particulares.
- Modelos de dos pasos (digestión anaerobia, nitrificación) con inhibición: biestabilidad y diagramas operativos completos (Harmand, Rapaport, Dochain 2020; Fekih-Salem, Sari y colaboradores). Siempre con una función inhibitoria (Haldane).

**Lo que hay sobre ASM1**
- Grupo Nelson, Sidhu, Watt (Wollongong / UNSW, 2007–2025): continuación numérica de ASM1 sin y con sedimentador, cascadas y sedimentador estratificado. Solo usan el TRH como parámetro, con los parámetros por defecto. Encuentran **dos bifurcaciones transcríticas** (aparecen los heterótrofos; luego los nitrificantes) y ninguna de pliegue (que es la que da histéresis).
- Nelson y Sidhu (2009) estudian cómo se mueve el segundo punto de ramificación con el coeficiente de transferencia de oxígeno, pero sin reactor con recirculación y sin buscar biestabilidad.
- Hay reducciones de ASM1 (Smets 2003, reducción por invariantes, Kron) pero para control o simulación, no para contar equilibrios.

**Lo que NO encontré**
- Una demostración de que ASM1 tenga un solo estado estacionario (o de que pueda tener varios) para todos los parámetros.
- Un análisis de ASM1 con teoría de redes de reacciones.
- Un diagrama operativo en dos parámetros (TRS × kLa, o TRS × carga) con oxígeno disuelto como variable dinámica.

**Hallazgo clave para reformular el problema:** ASM1 no tiene inhibición tipo Haldane; todas sus cinéticas son Monod. Entonces la biestabilidad clásica del quimiostato no está en ASM1. Si hay varios estados, tienen que salir de otro lado:
1. La **competencia por oxígeno** entre heterótrofos y nitrificantes cuando el OD no está controlado (kLa fijo).
2. Los **interruptores anóxicos** K_OH/(K_OH+S_O), que son decrecientes en el OD (rompen la monotonía).
3. El **lazo muerte–regeneración** (decaimiento → X_S → hidrólisis → S_S → crecimiento), una retroalimentación positiva.

**Pendiente antes de publicar:** leer completos Nelson y Sidhu (2009), Nelson et al. (2019, *Food Bioprod. Process.* 116:41-53) y Alharbi et al. (2015, cinco diagramas de respuesta con biomasa muerta reciclada), y buscar trabajos de biestabilidad por oxígeno en biopelículas y gránulos.

## Hoja de ruta propuesta

**Modelo base:** tanque aireado + sedimentador ideal + recirculación + purga. Con sedimentador ideal, los solubles salen con tasa 1/TRH y los particulados con tasa 1/TRS. Dos variantes de oxígeno: **(A)** OD controlado (fijo) y **(B)** kLa fijo (OD como estado).

**Herramienta central:** el teorema de concordancia de Shinar y Feinberg (2012) vale para cualquier cinética débilmente monótona (Monod lo es). Una red concordante no puede tener dos estados positivos. Los interruptores anóxicos no son monótonos: ahí puede romperse. Además: Z3 para decidir si existen dos estados (como en el proyecto CSTR), testigos exactos en racionales, certificados en Lean, SymPy para el álgebra y continuación numérica para los diagramas.

### Fase 1 — redes pequeñas (calibrar herramientas con resultados conocidos)
- **L1.1** Monod con remoción diferenciada (TRH ≠ TRS): a lo más un estado con biomasa.
- **L1.2** Haldane con remoción diferenciada: región biestable exacta en (TRS, S_in). Control positivo.
- **L1.3** Heterótrofos + decaimiento por muerte–regeneración + hidrólisis tipo Contois: ¿uno o varios estados?
- **L1.4** Nitrificantes solos con OD fijo: un solo estado.

### Fase 2 — ASM1 reducido (aerobio)
- **L2.1 (variante A, OD fijo):** conjetura de un solo estado con nitrificación y uno sin, sin coexistencia estable. Vía concordancia o estructura triangular.
- **L2.2 (variante B, kLa fijo):** ¿biestabilidad "nitrifica / no nitrifica" para el mismo kLa? Es el candidato a resultado nuevo con sentido de planta.
- **L2.3** Con desnitrificación (interruptores anóxicos): ¿aparece multiestacionariedad?

### Fase 3 — ASM1 completo
13 variables, 8 procesos, parámetros IWA a 20 °C y rangos del BSM1. Pasar lo encontrado en la fase 2 al modelo completo (perturbación o herencia) y construir el diagrama operativo (TRS × kLa, TRS × carga).

### Fase 4 — redacción
Traducción a lenguaje de planta, revisión externa de Gemini, paper en español e inglés para Zenodo (autores: Luis Campozano, Claude, Gemini).

## Qué funcionó y qué no
- Funcionó: la búsqueda deja claro que el análisis de ASM1 se ha hecho solo con números y en un eje (TRH).
- No funcionó: no pude leer los textos completos en esta sesión; la conclusión de novedad es provisional.

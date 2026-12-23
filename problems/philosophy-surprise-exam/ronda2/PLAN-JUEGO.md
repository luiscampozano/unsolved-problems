# Otra vía: medir lo que el alumno HACE, no lo que "cree"

Preparado el 22-dic-2026 por la sesión coordinadora de Claude. La vía lógica (R0–R2) queda como está: éxito parcial. R3–R6 del plan anterior se suspenden.

## Por qué

R2 mostró que siempre se puede escapar proponiendo otra noción de creencia. Aquí el alumno es **cualquier regla** que cada noche, sin examen aún, dice o no dice "es mañana". Toda noción de saber o creer que guíe esa respuesta produce una regla, así que no hay que elegir una.

## Lo que ya hay

1. `Juego.lean`: un alumno no puede ser sorprendido **si y solo si** espera el examen todas las noches. Si concluye "no habrá examen" y deja de esperarlo, cualquier día lo sorprende. Ningún día fijado de antemano sorprende a todas las reglas. Son enunciados casi inmediatos; su valor está en que valen para toda regla.
2. `juego_valor.py`: el profesor elige el día, con azar si quiere. El alumno gana 1 por acertar y pierde c por cada falsa alarma. **Valor del juego: (1+c)^-(N-1).** Comprobado por programación lineal para N = 1..8 y c = 0, 0.1, 0.5, 1, 3. Prueba por inducción, en papel y **sin formalizar**: si V es el valor con n-1 días y hoy el alumno alarma con probabilidad a, el profesor obtiene a (examen hoy) o V - ca (no hoy); se igualan en a = V/(1+c).
   - c = 0: vale 1. Si equivocarse es gratis, el alumno nunca es sorprendido.
   - c > 0: tiende a 0 al crecer N. Con un solo día vale 1 siempre.
   - Es ganancia neta del alumno, **no** la probabilidad de sorpresa.

## Lo que NO es nuevo

Sober (1998), `To Give a Surprise Exam, Use Game Theory`, Synthese 115: 355–373, ya trata el problema como juego de monedas iguales, con costo por falsa predicción. También: Borwein, Borwein y Maréchal (2000), "Surprise maximization"; el artículo "The surprise exam paradox, rationality, and pragmatics"; Kim y Vasudevan (2017). **Hay que leer Sober completo antes de llamar nueva a la fórmula.**

## Fases

- **J0. Literatura.** ¿Está la fórmula, o la cuantificación sobre toda regla, en esas fuentes? ¿Qué objeciones recibió Sober y por qué no cerró el debate?
- **J1. Pre-registro.** Juego exacto, variantes (una sola alarma permitida; profesor que puede no hacer el examen; anuncio público de la estrategia; alumno que no conoce c) y qué contaría como éxito o fracaso. Parada: Luis.
- **J2. Lean.** Valor del juego para todo N y todo c ≥ 0, estrategias óptimas de ambos y unicidad si vale.
- **J3. Puente con la lógica.** Traducir cada una de las 16 variantes a la regla que produce y decir qué paga. Unirlo con el teorema del marco estándar.
- **J4. Romperlo.** ¿Qué se pierde al cambiar "saber" por "actuar"? Un defensor de Levy (sorpresa = falta de justificación) dirá que se cambió de tema. Responder o conceder.
- **J5. Auditoría de Gemini Helium. J6. Versión 2 del paper.**

## Enmienda 2 al pre-registro de la vía lógica (propuesta; la decide Luis)

Examen único y un solo alumno. El caso N = 2 se informa como límite. No se declara éxito pleno.

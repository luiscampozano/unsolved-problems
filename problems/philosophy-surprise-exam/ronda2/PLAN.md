# Segunda ronda: ¿se puede cerrar el debate del examen sorpresa?

Preparado el 22-dic-2026 por la sesión de Claude que coordina. Continúa el paper 10.5281/zenodo.25548122.

## Qué significa "cerrar"

No se puede demostrar qué quiere decir "sorpresa" en el habla común. Sí se puede intentar demostrar que **toda** salida, publicada o futura, dentro de una clase general y bien definida, paga uno de tres precios, y que ninguno de los tres sobra. Eso cambia la pregunta de "¿cuál es la solución?" a "¿cuál de estos tres precios aceptas?".

## Lo que ya compila (`Semilla.lean`, sin `sorry`, solo axiomas estándar)

1. **`trilema`.** En la víspera del último día no pueden darse a la vez:
   - **Confianza:** el alumno todavía acepta que habrá examen.
   - **Último día:** un examen ese día sería sorpresa.
   - **Misma vara:** la sorpresa no exige más que la actitud con que se aceptó el anuncio.

   Vale para cualquier actitud cerrada bajo consecuencia y con observación de los días pasados. No usa KK, T, D ni retención, ni inducción hacia atrás.
2. **Modelo con filtraciones `mFil N`, para todo N.** Cada examen puede filtrarse o no la víspera. El saber es S5 con Obs y Ret.
   - La sorpresa **sí puede fallar** (`S_falla_con_filtracion`), así que no es gratis en el sentido del paper.
   - El alumno cree el anuncio completo en todas las vísperas hasta el examen (`cree_anuncio`).
   - El anuncio informa (`informa`).
   - Precio: la última víspera ya cree que el examen es mañana (`precio`).

**Límites de la semilla:** la prueba del trilema es corta y puede que alguien ya la haya dicho en palabras. `mFil` no se ha comprobado en C7, C8 ni C9. Las ideas son de Claude, así que Claude no es auditor independiente de ellas.

## Aviso que afecta al paper publicado

Dos artículos abiertos que no habíamos leído:
- **Levy (2009),** `10.1111/j.2041-6962.2009.tb00088.x`, copia abierta en digitalcommons.law.lsu.edu. Defiende que sorpresa es falta de saber y que esperar el examen, o estar seguro de él, no la quita. Es un **antecedente informal de la idea de F3-MIX**. La frase "no encontramos ningún autor" debe matizarse.
- **Murzi, Eichhorn y Mayr (2021),** "Surprise, surprise: KK is innocent", `10.1002/tht3.473`, abierto en PMC7986836. Culpan a la retención, no a KK. Hay que citarlo y comparar con nuestro resultado: KK es necesaria en una de las derivaciones, lo que no significa que sea la culpable.

## Fases

- **R0. Literatura, antes de probar nada.** Leer completos esos dos artículos. Buscar si el trilema, o algo equivalente, ya está publicado (Sorensen 1988, Olin, Chow, Marcoci, Halpern y Moses, el "blindspot"). Si lo está, se cita y el aporte pasa a ser la versión general verificada.
- **R1. Pre-registro.** Definir la clase general de "solución": dos actitudes (aceptar y medir), qué condiciones cumplen y qué queda fuera. Decidir **antes** qué resultado contaría como éxito y cuál como fracaso. Parada: aprobación de Luis.
- **R2. Ningún precio sobra.** Tres modelos en Lean, para todo N, cada uno con dos condiciones y sin la tercera.
- **R3. Exhaustividad.** Para cada una de las 16 variantes, teorema que diga qué condición rechaza. Si alguna no encaja en la clase (F1 y F7 son las dudosas), se declara; no se fuerza.
- **R4. ¿Basta el modelo con filtraciones?** Probarlo en las 11 pruebas congeladas, con **un solo tipo de modelo**. Informar también si falla.
- **R5. Intentar romperlo.** Buscar con Z3 una salida que escape al trilema: memoria imperfecta, creencia por grados (probabilidad), alumno que no saca todas las consecuencias, cierre debilitado. Cada escape es un resultado: o amplía la clase, o marca su límite. **Es la fase más importante.**
- **R6. Réplica en Isabelle** de las piezas centrales.
- **R7. Auditoría con Gemini Helium, desde la app de Gemini.** No es de la familia que construye esta ronda. Gemini sí construyó la primera: se declara, y en lo que venga de ella no es independiente. Recibe solo los archivos y este plan, no los chats. Además, buscar a un lógico humano.
- **R8. Paper.** Versión 2 o paper nuevo, según lo que salga. Lo publica la sesión coordinadora.

## Reglas

- **Reparto (22-dic-2026):** R0 y R1, una sesión de Claude en el chat; R2 a R6, Claude Code; R7, Gemini Helium.
- Una sola rama de trabajo, `claude/examen-ronda2-trabajo`, desde esta rama. Claude Code empieza cuando el chat haya terminado y Luis apruebe el pre-registro. No tocar `main`, el §11 ni las matrices congeladas.
- Diario nuevo: `journal/2026-12-22-filosofia-examen-ronda2.md`. Horas de Ecuador.
- Anotar el porcentaje de cuota al empezar y al cerrar cada fase.
- Máximo 4 máquinas de GitHub a la vez.
- No escribir "cerramos el debate" en ningún texto. La frase permitida es "toda salida de esta clase paga uno de tres precios", si queda demostrado.

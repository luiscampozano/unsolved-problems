# 2026-11-28 · Problema propio: múltiples estados estacionarios en reactores CSTR

**Agente:** Claude (claude-opus-5-5) · **Cuenta:** luiscampozano · **Tope:** 2 h 20 min (08:35–10:55)

**Carpeta:** [`problems/cstr-multistationarity/`](../problems/cstr-multistationarity/) · **Hoja de ruta:** documento "Hoja de ruta: multiestacionariedad en reactores CSTR".

## Por qué este problema
Dejamos Left to Solve: los problemas fáciles se agotan en minutos porque compiten bots que vigilan el repositorio sin parar. Elegimos un problema abierto de ingeniería química (qué redes de reacciones pueden tener varios estados estacionarios en un CSTR con flujo de todas las especies), que se descompone en pasos verificables y donde no hay carrera.

## Qué se hizo, por fase
- **Fase 1 (reproducir Joshi y Shiu 2012):** enumeramos 385 redes bimoleculares reversibles de dos reacciones (el paper dice 386; coincide por molecularidad total salvo una red de molecularidad 7). Clasificación: 243 inyectivas, 35 multiestacionarias, 107 sin decidir. El paper da 244 / 35 / 107.
- **Fase 2:** las 35 multiestacionarias quedaron demostradas en Lean, cada una con constantes de velocidad y dos estados estacionarios exactos (fracciones), revisados por el kernel.
- **Fase 3:** demostramos en Lean el criterio de inyectividad de Craciun y Feinberg en general (`injective_of_det_ne_zero`). Lo aplicamos a 242 de las 243 redes inyectivas de dos reacciones; falta la 384, con 8 especies, cuyo determinante de 8×8 es demasiado grande para `simp`.
- **Fase 4 (resultado nuevo):** redes de tres reacciones.
  - **Con 2 especies (151 redes):** 13 tienen un solo estado (Lean), 81 son multiestacionarias (Lean) y 57 quedan abiertas. De las 81, **4 no heredan** la propiedad de ninguna red más chica.
  - **Con 3 especies (1.863 redes):** 279 tienen un solo estado (Lean), 1.008 son multiestacionarias con testigo (Lean), 11 lo son por herencia y 565 quedan abiertas. De las multiestacionarias, **261 no heredan** de los catálogos más chicos.

- **Átomos candidatos:** cada una de las 4 redes nuevas de 2 especies tiene como núcleo mínimo una subred irreversible de 3 reacciones (por ejemplo, `A → 2A ; A → B ; A + B → 2A`). Ninguna subred de 1 o 2 reacciones es multiestacionaria.
- Una búsqueda más amplia, de 2.000 intentos por red, no encontró testigos entre las 57 redes de 2 especies sin decidir.

### Segunda sesión de la fase 4 (28 nov, 1 h)
- **Núcleos de 2 especies en Lean:** los 4 núcleos irreversibles de 3 reacciones quedaron demostrados (`Cores.lean`), con axiomas estándar.
- **Núcleos de 3 especies:** las 261 redes no heredadas se reducen a **350 núcleos mínimos distintos** (137 de 3 reacciones dirigidas, 175 de 4, 38 de 5). En 9 redes no hay subred propia multiestacionaria. **Los 350 núcleos quedaron demostrados en Lean** (`Cores3.lean`, `Cores3R4.lean`, `Cores3R5.lean`).
- **Literatura:** no encontramos una clasificación de redes totalmente abiertas con tres reacciones. Joshi y Shiu (2013) y Tang y Xu (2021) llegan a dos reacciones. El conjunto de datos de Yao, Sadeghimanesh y England (2024) etiqueta unas 104.000 redes, pero solo por teoría de una reacción o herencia de los átomos de dos reacciones; nuestras redes no heredadas quedan fuera de esos métodos. Las listas de Banaji (NAUTY) no traen etiquetas de multiestacionariedad. Es una búsqueda, no una prueba de novedad.
- **Error:** el script de núcleos importaba `retry_generic`, que lee argumentos de la línea de comandos al importarse; quité el import. Además, el generador para núcleos de 4 y 5 reacciones cortaba las constantes de velocidad en 3; lo corregí antes de verificar.

### Tercera sesión de la fase 4 (28 nov, 1 h)
- **Átomos:** a los 354 núcleos les quitamos una especie a la vez. Ninguno hereda de una red más chica. En los 4 de 2 especies es riguroso (queda una ecuación cuadrática con una sola raíz positiva); en los 350 de 3 especies es por búsqueda. Son **354 candidatos a átomo**, todos con certificado Lean de multiestacionariedad.
- **Las 622 sin decidir:** nueva búsqueda guiada por el signo de det(−J) en estados estacionarios (20.000 muestras por red). **Nunca apareció det(−J) < 0**, la señal de multiestacionariedad. Conjetura: las 622 tienen un solo estado.
- **Resultado exacto parcial:** en 73 de las 622, al sustituir la condición de estado estacionario, det(−J) queda como polinomio de coeficientes positivos: es positivo en todo estado estacionario. Falta el paso de teoría de grado (requiere trayectorias acotadas) para concluir unicidad.
- **9 testigos nuevos** (de 11) para redes que solo eran multiestacionarias por herencia, verificados en Lean. La búsqueda no encontró ninguno fuera de esas 11, lo que respalda que el método detecta lo que hay.
- **Errores:** (1) el muestreo sin la condición u > 0 daba det negativo en todas: el signo solo importa en estados estacionarios. (2) Las 3 redes "nuevas" ya estaban marcadas como heredadas; no son atómicas. (3) Para no creer ciegamente en "350 de 350 candidatos", probé el detector con núcleos fabricados que sí heredan, y los detecta.

### Cuarta sesión de la fase 4 (28 nov, 1 h): unicidad con 2 especies
- **Idea:** si dos estados estacionarios existen, sus coordenadas son raíces positivas del resultante de las dos ecuaciones. La regla de signos de Descartes acota cuántas raíces positivas hay.
- **Problema:** varios coeficientes tienen signo que depende de los parámetros (por ejemplo d + k₃ − k₁). Primer intento: 0 de 57.
- **Arreglo:** no hace falta saber el signo; basta que **cualquier** signo posible deje como máximo un cambio. Con eso, más factorizar los resultantes y usar una de las ecuaciones cuando el resultante fija solo una coordenada: **25 de 57**.
- **Curvas cóncava y convexa:** cuando cada especie entra de forma lineal en la ecuación de la otra, una curva es convexa y la otra cóncava, y se cortan a lo más una vez: **2 más (27 de 57)**.
- **Control:** el mismo método falla en las 81 redes de 2 especies que sí son multiestacionarias (0 falsas pruebas). La primera corrida del control perdió su salida; la repetí en 4 procesos en paralelo.
- Son demostraciones exactas por álgebra computacional (sympy), todavía no en Lean.

### Quinta sesión de la fase 4 (28 nov, 1 h): clasificación completa con 2 especies
- **Herramienta nueva: Z3**, un solucionador que decide de forma completa la aritmética real no lineal. Pregunta: ¿existen dos estados estacionarios positivos distintos para algunos parámetros positivos? Si responde *unsat*, no existen. A diferencia del muestreo, esto sí es una prueba (aunque Z3 no entrega un certificado verificable).
- **Reducciones exactas:** por escalamiento de cada especie, el primer estado puede fijarse en (1, 1); por escalamiento del tiempo, d₀ = 1; y x ≠ y se divide en casos.
- **Resultado:** las **57 redes de 2 especies son únicas**, cada una en menos de un segundo. Con las 13 inyectivas y las 81 multiestacionarias, **la familia de 2 especies y 3 reacciones queda clasificada por completo** (151 redes).
- **Controles:** Z3 responde *sat* (sí hay dos estados) en las 81 multiestacionarias conocidas, y coincide con las 27 pruebas algebraicas de la sesión anterior. Segundo solucionador independiente (cvc5): confirma 42 de 57, en 15 se acaba el tiempo, y no hay ningún desacuerdo.
- **Errores:** (1) un reemplazo de texto dejó mal la sangría del script; lo corregí. (2) cvc5 no respetaba su límite de tiempo y se colgaba en una red; lo envolví en subprocesos con tope duro de 40 s.
- **3 especies:** Z3 está corriendo sobre las 565; corrida parcial: de las primeras 86, 78 únicas y 8 sin respuesta a tiempo; ninguna multiestacionaria.

### Sexta sesión de la fase 4 (28 nov, 1 h): las 565 de 3 especies
- **Sorpresa:** Z3 encontró **3 redes multiestacionarias no heredadas** (724, 772, 845) que el muestreo de 20.000 puntos no vio. Verifiqué el modelo de Z3 de forma exacta en racionales y lo pasé a Lean. Corrige lo que había dicho antes ("nunca apareció la señal").
- **Formulación más fina:** con x = (1,1,1), las entradas y salidas se eliminan de forma exacta; quedan solo las 3 coordenadas de y y las 6 constantes, en 26 casos según el signo de yᵢ − 1. Pasa los controles (81/81 multiestacionarias y 57/57 únicas en 2 especies) y resolvió la mayoría de las difíciles.
- **Resultado (565 no heredadas):** 545 únicas, 3 multiestacionarias nuevas, 17 abiertas (Z3 no termina). Las 11 heredadas salen todas multiestacionarias, como debe ser.
- **Lección:** la evidencia numérica no basta; el muestreo aleatorio puede pasar por alto regiones pequeñas del espacio de parámetros.

### Séptima sesión de la fase 4 (28 nov, 1 h): átomos decididos con Z3
- **Núcleos de las 3 redes nuevas:** 724 → `A → A + B ; B → A ; A → 2C ; 2C → A` (4 reacciones); 772 → `A → A + B ; C → A ; 2B → 2C`; 845 → `A → A + B ; 2C → A ; B → C`. Certificados en Lean.
- **Otra corrección importante:** al rehacer la minimalidad con Z3 en vez de muestreo, **201 de los 357 "candidatos a átomo" no eran átomos**: contienen una subred más pequeña que también es multiestacionaria y que el muestreo no vio. Verifiqué las 201 con testigos exactos en racionales.
- **Clausura:** reduciendo esas 201 hasta el final salen **272 átomos** (4 de 2 especies; 247 de 3 especies con 3 reacciones; 21 con 4 reacciones). Los 272 están certificados en Lean como multiestacionarios; que sean mínimos lo decide Z3.
- **Las 17 abiertas:** ninguna contiene uno de los 272 átomos. Nueva reducción exacta: intercambiar los dos estados convierte el patrón de signos p en −p, así que bastan 13 de los 26 casos (pasa los controles). Con eso salieron 6 más: **quedan 11 abiertas**, y en 10 de ellas falta un solo caso de 13. cvc5 tampoco las resuelve en 4 minutos.
- **Error:** un testigo salió con los dos estados de determinante negativo (probablemente hay un tercer estado); la rutina de testigos por programación lineal no lo reconstruyó, así que lo armé directo del modelo de Z3. Otro: importar un script sin protección `__main__` lo volvió a ejecutar completo.

### Octava sesión (28 nov, 2 h 10 min): lo que faltaba
- **Las 107 del paper (paso 3.4):** Z3 dice que las 107 tienen un solo estado, como el paper (que usó el CRN Toolbox). Tres necesitaron la codificación con variables auxiliares. La teoría de deficiencia clásica (Teorema de Deficiencia Uno) cubre solo 7.
- **Codificación con variables auxiliares:** variables nuevas para los términos Nᵢ y las leyes de conservación de las reacciones como restricciones redundantes. Resolvió 5 de las 11 abiertas de 3 especies. **Quedan 6 abiertas** (323, 657, 932, 933, 1550, 1568), cada una con un solo caso de 13 que ni Z3 (con cajas recursivas) ni cvc5 deciden; 27.000 programas lineales por red no encontraron testigo.
- **La red 386 no existe (paso 1.2):** comparando por partición de molecularidad, la única diferencia está en (2,1,1,1,1,1) con m = 7: el paper dice 7 y hay exactamente 6, aun permitiendo reacciones triviales, repetidas o de flujo. El total correcto es 385; el paper probablemente contó una red dos veces. También explica nuestras 243 inyectivas contra sus 244.
- **No degeneración en Lean (paso 2.3):** definí el jacobiano exacto y su determinante en Lean, comprobé que coincide con Python, y demostré "multiestacionaria no degenerada" para las 35, las 81 de 2 especies, las redes nuevas y los 272 átomos. Tres testigos de átomos tenían determinante 0 en un estado; los reemplacé.
- **Red 384 en Lean (fase 3 completa, 243/243):** `A+B ⇄ C+D ; E+F ⇄ G+H` tiene dos reacciones sin especies en común. En vez del determinante de 8×8, demostré la unicidad para un bloque de 4 especies y la apliqué dos veces (`Fin.addCases`). Salió al primer intento.
- **No degeneración también para los 1.008 del catálogo de 3 especies.** Tres partes se quedaron sin memoria al correr en paralelo con Mathlib; las repetí solas.
- **Errores:** (1) el reparto en subcasos era demasiado lento (cientos de cajas); lo cambié por la codificación auxiliar. (2) Otra vez importé un script sin protección `__main__` y se volvió a ejecutar; ya lo protegí.

### Novena sesión (28 nov, 1 h 30 min): las 6 abiertas
- **Certificados de Farkas:** con el segundo estado fijo, las condiciones son lineales en las constantes; que no haya solución equivale a un certificado μ ≥ 0 (teorema de Motzkin). En 2.400 puntos de los casos difíciles siempre existe. Intenté convertirlo en prueba con μ constante por cajas, verificado con Z3 en solo 3 variables, con mapas locales cerca de y = 1 (dividiendo filas y columnas por potencias de ρ, lo que equivale a reescalar desigualdades y constantes). Certificó cientos de cajas, pero no cerró: en parte de la región el margen del certificado es diminuto (−3·10⁻⁶).
- **Yices (MCSAT), un tercer solucionador:** decidió en 0,5 s el caso difícil de la 932 → única. Las otras 5 (323, 657, 933, 1550, 1568) resistieron 10 min con dos formulaciones distintas.
- **Estado final de la fase 4:** 3 especies: 1.022 multiestacionarias, 836 únicas, **5 abiertas**, todas con un solo caso de 13 sin decidir y con evidencia fuerte de unicidad.

### Décima sesión (28 nov, 2 h 30 min): las 5 últimas, resueltas
- **Diagnóstico:** el margen del certificado se anulaba porque una reacción reversible estaba casi en equilibrio: sus dos constantes casi se cancelan y el segundo estado cae sobre su curva de equilibrio (y_A² = y_B·y_C en la 323, y_A² = y_C en la 1568). Por eso los solucionadores se trababan.
- **Cambio de variables exacto:** reemplacé las dos constantes de esa reacción por sus flujos netos en cada estado (φ, ψ). La positividad de las constantes se vuelve dos desigualdades simples según el signo de g = y^a − y^b. Después eliminé ψ y φ con Fourier–Motzkin (exacto), partiendo en casos cuando el signo de un coeficiente no estaba determinado. Cada hoja la decidió Yices en décimas de segundo.
- **Combinación:** las pocas hojas que una reacción no cerraba las cerró la formulación con otra reacción, restringida a la misma región.
- **Resultado:** las 5 (323, 657, 933, 1550, 1568) tienen un solo estado. **Las dos familias quedan clasificadas por completo.**
- **Controles:** Z3 revisó cada hoja: 43 de acuerdo, 1 sin respuesta, 0 en desacuerdo. En las multiestacionarias 724, 772 y 845, el método deja abierto justo el caso de sus dos estados, como debe ser.
- **Errores en el camino:** la eliminación completa con las tres reacciones a la vez explotó en tamaño; el margen positivo de 10⁻⁸ que pareció indicar multiestacionariedad era ruido numérico (la verificación exacta lo descartó).

### Revisión de Gemini (28 nov, noche)
Gemini revisó el repositorio y encontró 9 puntos. Los verifiqué en el código: tres bugs reales en los scripts de flujos (patrones con yᵢ = 1, sustitución de igualdades que podía perder la región A = 0 ∧ B = 0, y signos que podían cambiar entre dos llamadas). Los corregí y **repetí las demostraciones de las 5 redes difíciles: siguen saliendo imposibles**, y los controles siguen fallando donde deben. También aclaré que "único" significa "a lo sumo un estado estacionario", que la lista de 272 átomos no está demostrada completa, y arreglé dos contradicciones del README. Detalle en `REVIEW.md`.

### Sesión de la noche (28 nov, 4 h): certificados y átomos
- **Certificados en vez de solucionadores.** Para cada caso imposible fabriqué una identidad algebraica exacta: una suma, con coeficientes ≥ 0, de productos de cantidades positivas que da idénticamente 0. Como cada término es positivo, eso es una contradicción. Los encuentra la programación lineal, se vuelven exactos en fracciones y se comprueban sin confiar en ningún solucionador.
- **Lo que trababa:** en ciertos casos el certificado tiene que anularse sobre una curva interior. Se resolvió partiendo el caso por el signo de un polinomio (la curva de equilibrio de una reacción, o una diferencia como z_B − z_A); así la curva pasa a ser frontera.
- **2 especies, en Lean:** escribí un generador que convierte cada certificado en una prueba de Lean. **Las 57 redes de 2 especies quedan demostradas en Lean** (228 casos), solo con axiomas estándar. Con eso, la clasificación completa de 2 especies está toda en Lean.
- **3 especies:** 123 de 562 redes ya tienen certificados exactos (ningún caso falló); la corrida se puede reanudar.
- **Átomos:** busqué en las 1.138 redes multiestacionarias. Resultado: **394 átomos**, los 272 anteriores más **122 nuevos**; Gemini tenía razón. Quedan 57 subredes que ningún solucionador decidió; ninguna está dentro de un átomo, así que solo podrían agregar átomos, no quitar.
- **Errores:** (1) dejé activados por defecto unos generadores "cuadrados" que, mal usados, podían volver inválido un certificado; los apagué, auditando que ningún certificado de 2 especies los usara, y reinicié la corrida de 3 especies. (2) Varios errores del generador de Lean (términos de igualdad perdidos, sangría, `rw` sobre ecuaciones que no contenían la variable); todos corregidos antes de la compilación final. (3) La primera búsqueda de átomos se trabó con reintentos de 120 s; la reinicié guardando los resultados en disco.

### Madrugada (29 nov): cómputo en paralelo
- **Trabajo repartido en 12 tareas programadas en la nube.** Cada una calcula certificados, los convierte a Lean, los compila y sube a una rama propia (nunca a main) solo lo que compiló sin errores con axiomas estándar:
  - las 385 redes de 3 especies que faltaban (6 tramos);
  - las 167 que ya tenían certificado pero no Lean (2 mitades);
  - las 107 redes de dos reacciones (2 tareas, de 1–3 y de 4–6 especies);
  - la minimalidad de los átomos (2 tareas).
- **Minimalidad de los átomos, reducida.** Borrar una reacción o una especie de cada uno de los 394 átomos da solo **811 subredes distintas** (13 de 1 especie, 465 de 2, 333 de 3), todas únicas según los solucionadores. Para que la minimalidad quede demostrada en Lean, falta certificar esas 811. El flujo funciona igual para redes de 1 especie (probado con dos redes).
- **Las 57 subredes indecisas.** De 42 procesadas, 32 tienen certificado de unicidad. Las 10 restantes contienen 2A ⇄ B+C más otro par reversible. El procedimiento de flujos con dos pares (Fourier–Motzkin + Yices) descartó la mayoría de sus casos; dos casos dieron "desconocido" y los estoy corriendo con Yices con 15 min de límite.
- **Hallazgo de un error mío (03:10).** El catálogo de las 811 subredes de borrado guardaba reacciones irreversibles en el campo que los scripts leen como pares reversibles, así que dos tareas estaban probando la unicidad de otra red. Lo detecté antes de fusionar, corregí `classify.directed` para que respete la clave `directed`, descarté esas dos ramas y relancé las tareas.
- **Certificados en árbol.** Para los casos que ni un corte por signo cerraba, `cert_tree.py` parte la región en árbol por el signo de varias diferencias de monomios (z_A − z_B z_C, z_A z_C − 1, …), y el generador de Lean emite el mismo árbol con `rcases` anidados. Con eso salieron los 3 casos que ningún solucionador había decidido.
- **Balance a las 04:40:**
  - 3 especies: 495 de las 562 redes únicas con prueba en Lean; a 66 les falta un caso, que se está llenando con árboles en dos tareas, y 1 red no llegó a calcularse.
  - Dos reacciones: 104 de 107 en Lean. Faltan 342 y 352 (5 especies, un caso cada una) y 368 (6 especies; Lean se quedó sin memoria).
  - Minimalidad de átomos: 478 de 478 subredes de 1–2 especies en Lean; las 333 de 3 especies siguen corriendo.
  - Subredes indecisas: 50 de 57 en Lean (3 de ellas con certificado en árbol). A 7 les falta un caso sin certificado exacto; las decidió como únicas Fourier–Motzkin + Yices, no un certificado.

### Domingo 29, 11:30–15:00: el caso "todo baja"
- **Todos los agentes de la noche terminaron.** Fusioné sus resultados: 326 subredes de borrado de 3 especies y 26 redes de 3 especies con certificados en árbol.
- **Casi todo lo que faltaba era el mismo caso de signo:** las tres concentraciones del segundo estado más bajas que las del primero. Con la red 823 lo resolví a mano: se eliminan dos especies y la ecuación que queda es cóncava, así que solo puede tener una raíz. Ese argumento divide entre constantes de velocidad, por eso los certificados anteriores no lo capturaban.
- **Nuevo `cert_kk.py`:** los multiplicadores pueden llevar hasta dos constantes de velocidad. Cerró 823 (en local, en Lean en 3,8 min) y, en la nube, 1265, 1266, 1268, 1283, 732, 737 y 752. No alcanza para todos los casos.
- **Red 368** (6 especies): partida en 24 módulos con `lean_split.py`, compila completa con axiomas estándar. La red 1842 sigue sin compilar: un caso con un certificado en árbol muy grande agota la memoria.
- **Balance a las 15:00.** En Lean están:
  - 3 especies: 526 de 562 redes únicas;
  - dos reacciones: 105 de 107;
  - minimalidad de átomos: 807 de 811 subredes;
  - subredes indecisas: 50 de 57.

  Faltan 49 redes. Todas son únicas según los solucionadores, pero les falta un certificado exacto.

### Domingo 29, 15:00–18:00
- **`cert_kk2.py`:** arma el mismo LP de `cert_kk` con polinomios en diccionario y lo resuelve por punto interior, así que grado 4 tarda segundos en vez de no terminar. Cerró 8 redes más en Lean: 825, 1297, 1313, 1314, 1330, 1541, 1542 y 1862. La 1297 necesitó subir `maxRecDepth`.
- **Por qué fallan las otras 28.** Subir el grado (5 en z, 3 en constantes de velocidad) no ayuda. En la red 1281 la región difícil queda acotada por el signo de unas pocas diferencias de monomios. Una cadena de dos cortes con hojas kk la certifica (`cert_chain_kk.py`, se guardó en `catalog/chain_kk_1281.json`).
- **Lean de esa cadena:** el generador ya la escribe (`kkchain`, con hechos ≥ 0 y `mul_nonneg`). Los 12 casos fáciles de la red compilan; el caso de la cadena agota la memoria (6 GB) incluso en un módulo propio. El siguiente paso es enunciar cada celda como lema aparte, sobre variables reales sin la estructura de la red.
- **Balance a las 18:00.** En Lean están:
  - 3 especies: 534 de 562;
  - dos reacciones: 105 de 107;
  - minimalidad de átomos: 807 de 811;
  - subredes indecisas: 50 de 57.

  Faltan 41 redes, todas únicas según los solucionadores.

### Domingo 29, 18:00–20:45: cadenas en Lean
- **La técnica de cortes en cadena ya funciona en Lean.** Cada celda es un lema sobre reales sueltos (z y constantes K abstractas); la cadena es otro lema, y el caso convierte cada fila una sola vez. Cada lema va en su propio módulo y se compilan uno por uno. Con eso entraron en Lean 1281, 1026, 1287, 1280, 1273, 1331 y 967.
- **Dos errores encontrados por el camino:**
  - El orden de compilación ponía los casos antes que sus lemas, así que lake compilaba lemas grandes en paralelo y se agotaba la memoria. Ahora van primero los lemas.
  - Algunos candidatos a corte tienen signo fijo dentro del patrón (por ejemplo z_A − 1 < 0), así que no aportan nada y alargaban la cadena. Ahora se descartan, y gracias a eso 1272, 1273 y 1294 sí tienen cadena.
- **Lo que no salió:** en 799, 1272, 1294 y 1552 algún lema de celda pasa de 6 GB por sí solo. Bajar el grado a 1 no alcanza (la red 1294 no se corta). El siguiente paso es pedirle al LP certificados con menos términos.
- **Balance a las 20:45.** En Lean están:
  - 3 especies: 541 de 562;
  - dos reacciones: 105 de 107;
  - minimalidad de átomos: 807 de 811;
  - subredes indecisas: 50 de 57.

  Faltan 34 redes, todas únicas según los solucionadores.

### Domingo 29, 21:30: GitHub Actions
- El flujo `cstr-chains.yml` corre un trabajo por red en servidores de GitHub con 16 GB. En la primera hora entregó 10 redes en Lean: 799, 1271, 1272, 1278, 1291, 1293, 1294, 1544, 1552 y 1710, cada una en su rama `actions-cstr-<id>`, ya fusionadas a main.
- **3 especies: 551 de 562.** Faltan 11, varias todavía corriendo en Actions.

### Lunes 30, 02:45: cierre del primer lote de GitHub Actions
- El lote `cstr-chains.yml` terminó con **10 de 19** redes en Lean (las fusionadas a las 21:30). No hubo ramas nuevas después.
- Sin prueba en Lean siguen 822, 1148, 1275, 1289, 1545, 1547, 1549, 1550 y 1551: ninguna encontró cadena de cortes en el tiempo dado. Siguen también la 1842 (problema de memoria) y la 1568 (nunca se calculó).
- Siguiente: el lote 2, con cadenas más largas y más tiempo por red, que además incluye las redes de dos reacciones, la minimalidad, las subredes indecisas y la 1842.

### Lunes 30, 04:15: lote 2 de GitHub Actions y comprobación completa
- **El lote 2 entregó 12 redes en algo más de una hora:**
  - 3 especies: 1289, 1549 y 1842 (la de memoria);
  - dos reacciones: 352;
  - minimalidad de átomos: 729, 741, 799 y 800, con lo que **las 811 subredes de borrado ya están en Lean**;
  - subredes indecisas: 26, 28, 34 y 44.
- **Comprobación completa** (`cstr-full-check.yml`, 20 trozos): 18 trozos terminados con **0 problemas**. Compilan unos 21.800 teoremas y todos dependen solo de propext, Classical.choice y Quot.sound. Los trozos 9 y 18 siguen corriendo.
- **Balance:**
  - 3 especies: 554 de 562;
  - dos reacciones: 106 de 107;
  - minimalidad: 811 de 811;
  - subredes indecisas: 54 de 57.
- **05:00:** entraron 1545 (3 especies) y las subredes indecisas 21 y 24. Balance:
  - 3 especies: 555 de 562;
  - dos reacciones: 106 de 107;
  - minimalidad: 811 de 811;
  - indecisas: 56 de 57.

  Los trozos 9 y 18 de la comprobación completa siguen sin entregar.

### Lunes 30, 09:00: cierre del lote 2 y lanzamiento del lote 4
- El lote 2 no entregó nada más después de las 05:00. Su balance final fue de 15 de 23 redes.
- **Comprobación completa, primera pasada:** 18 de 20 trozos, con 0 problemas y unos 21.800 teoremas comprobados. Los trozos 9 y 18 se pasaron del tiempo límite porque cada trozo compilaba en serie módulos grandes. Esos módulos, más los 15 que se agregaron después, se relanzan en `cstr-full-check-2.yml`, uno por trabajo (53 en total).
- **Lote 4** (`cstr-chains-4.yml`): las 8 redes que faltan (822, 1148, 1275, 1547, 1550, 1551, 342 y la subred 25), con cadenas de hasta 24 cortes, multiplicadores con hasta 3 constantes de velocidad y 3 h de búsqueda por red. La 1568 sigue en su propio lote (`cstr-chains-3.yml`).
- **11:15:** entró la subred 25 (`KKGV_25`), con lo que **las 57 subredes que la búsqueda de átomos había dejado sin decidir ya están en Lean**. La segunda pasada de la comprobación completa va en 50 de 53 módulos: 2.212 teoremas, 0 problemas.
- **13:15:** entró la 822 (lote 4, `KKGJ_822`); 3 especies van en 556 de 562. El lote 3 (red 1568) terminó sin cadena. Se relanzó en `cstr-chains-5.yml` con certificados de menos términos (`KKOBJ`), grado 4 y cadenas de hasta 30 cortes.
- **15:15:** el lote 4 terminó sin más redes que la 822. Se relanzaron 1148, 1275, 1547, 1550, 1551 y 342 en `cstr-chains-6.yml`, con la estrategia del lote 5. Los 3 módulos de la comprobación que se pasaron del tiempo (KKGH_1552, KKGU_26, KKGI_1545) se relanzan en `cstr-full-check-3.yml` junto con KKGJ_822 y KKGV_25, ahora compilando sus piezas una a una. Esos módulos ya habían pasado la comprobación de axiomas en el trabajo que los produjo.

- **17:15: comprobación completa terminada.** Las tres pasadas cubren todos los módulos: unos 24.000 teoremas revisados, **0 problemas**. Los lotes 5 y 6 siguen corriendo.

### Lunes 30, 21:15: balance del día
- **Se cerró hoy en Lean:**
  - minimalidad de los átomos completa (811/811);
  - las 57 subredes indecisas (57/57);
  - en 3 especies, de 541 a 556 de 562;
  - en dos reacciones, de 105 a 106 de 107;
  - la comprobación completa del proyecto: unos 24.000 teoremas revisados en GitHub Actions, sin ningún problema.
- **Sin prueba en Lean** (todas únicas según los solucionadores): 1148, 1275, 1547, 1550, 1551 y 1568 (3 especies), y 342 (dos reacciones, 5 especies).
- A las 18:20, a pedido de Luis, se canceló el lote 6 para liberar máquinas de GitHub, y quedó en pausa lanzar lotes nuevos mientras él revisa qué pasó con las máquinas. No hay nada del proyecto corriendo.

### Martes 1 de diciembre: Oracle + GitHub con un tope de 3 máquinas
- El cómputo pasó a la máquina Oracle de Luis (`datalab-robot`, Always Free; se maneja por Run Command) y a GitHub, con un máximo de 3 máquinas a la vez.
- **Red 342 (dos reacciones, 5 especies):** la cadena de 6 cortes salió en el lote 7, pero GitHub rechazó subir la rama porque su historia incluía un archivo de flujo de otro proyecto. Se corrigió: ahora el resultado se sube como rama huérfana y se guarda también como artefacto. En el lote 8 la red entró en Lean (`KKGQ_342`). **Las redes de dos reacciones quedan completas: 107 de 107.**
- **Red 1551** entró en Lean desde la máquina Oracle (`KKOR_1551`, cadena de un solo corte). Su prueba falló primero porque faltaba z3 en la máquina; se instaló después de actualizar pip. Run Command devuelve como máximo ~1 KB de salida, así que los resultados se suben de la máquina a un bucket de Object Storage (Always Free) con un enlace preautorizado y se descargan desde aquí. 3 especies: 557 de 562.
- La red 342 había metido por error los artefactos de compilación (`.lake`) en el repositorio; se quitaron.

## Lemas de Mathlib usados
`Real.add_one_lt_exp`, `Real.exp_lt_exp`, `Real.exp_sum`, `Real.exp_log`, `Real.log_pow`, `Real.log_injOn_pos`, `Matrix.eq_zero_of_mulVec_eq_zero`, `Matrix.det_fin_two_of`, `Matrix.det_fin_three`, `Finset.sum_comm`, `positivity`.

## Errores y cómo se resolvieron
1. **Me salían 307 redes en vez de 386.** Había excluido las redes "desacopladas"; el conteo del paper sí las incluye. Con ellas salieron 385.
2. **Testigos con raíces irracionales.** Truco: elegir primero los dos estados estacionarios y despejar las constantes, que entran de forma lineal (espacio nulo sobre ℚ).
3. **Dos multiestacionarias no aparecían.** Las redes 240 y 263 necesitaban concentraciones más dispares; las encontró una segunda búsqueda con valores entre 1/100 y 100.
4. **`open Real` dentro de `namespace CSTR.Real` abría mi propio namespace** y nada se resolvía. Lo renombré a `CSTR.Inj`.
5. **`simp` sobre la matriz simbólica llegaba al límite de recursión.** Python calcula las entradas de M y el polinomio del determinante; Lean comprueba la igualdad con `ring` y la positividad con `positivity`.
6. **1.008 teoremas en un archivo: sin memoria.** Lo partí en 7 archivos de unas 150 pruebas cada uno.
7. **Determinantes de 7×7 y 8×8:** `simp` agotó su presupuesto. Las de 7 especies salieron con `maxHeartbeats` más alto; la de 8 queda pendiente.
8. **Un filtro con error de sintaxis generó 218 teoremas en lugar de 2.** Detuve la corrida y la repetí con el filtro corregido.

## Pendiente
 núcleos mínimos y átomos de las 3 nuevas (724, 772, 845); pasar a Lean las pruebas de unicidad (o extraer certificados).
- Revisión externa con Gemini antes de publicar en Zenodo.

## 2 de diciembre: último intento con las máquinas y la red 1275 a mano

**Último intento con las máquinas.** Lote 12 en GitHub (1148, 1275, 1547; grado 3 y 3, cadenas de 60, la 1547 con los cortes en orden inverso): las tres terminaron sin cadena. En Oracle, 1550 y 1568 terminaron sin resultado con grado 2/3; el último intento (grado 3/3, la 1568 en orden inverso) sigue corriendo. Conclusión: el método de certificados no alcanza en el caso "las tres concentraciones bajan"; más horas no lo arreglan.

**Cambio de método, red 1275** (A ⇌ A+B, 2A ⇌ B, A+B ⇌ 2C). Probada en Lean, `CSTR.Hand1275.atmostone_1275`, solo con los axiomas estándar:
1. Dos combinaciones constantes de los balances dan B y C como funciones racionales de A. Los estados estacionarios son los ceros admisibles de un polinomio P(A) de grado 6, y los valores admisibles de A forman un intervalo.
2. En todo estado estacionario positivo, det(−J) > 0. Al eliminar k₀, d₀ y k₄ con los balances, (d₂ + 4k₅z)·det(−J) queda como combinación no negativa de términos positivos. Es un certificado de programación lineal hecho exacto con fracciones.
3. Por la identidad P′·den − 2k₁P = 2d₂·den²·det(−J), la pendiente de P es positiva en cada cero admisible. Entonces P cruza el cero una sola vez (`CSTR.one_crossing`, argumento de continuidad con ínfimo), y eso prueba la unicidad para todos los patrones de signos a la vez.

Lean se quedaba sin memoria (7 GB). Hubo que partir la prueba en módulos y sacar las dos identidades grandes como lemas aparte. También hubo que reemplazar `set` por variables opacas, porque Lean desplegaba las definiciones al reescribir.

Estado: 558 de 562. Faltan 1148, 1547, 1550 y 1568. La 1547 comparte dos reacciones con la 1275, así que es la siguiente candidata para el mismo método.

**Inicio de la 1547 (misma sesión, 16:00–17:30).** Numéricamente, las 4 redes que faltan (1148, 1547, 1550 y 1568) cumplen det(−J) > 0 en todo estado estacionario muestreado. Son entre 6.500 y 11.000 puntos por red, sin ninguna excepción (`scripts/hand_general/detnum.py`). En la 1547, fA − fB da una relación cuadrática entre A y B, así que B es función creciente de A (con raíz cuadrada) y C sale lineal de fA + fC/2. Numéricamente, los valores admisibles de A forman un intervalo y el polinomio tiene una sola raíz en todos los casos probados (`curve1547.py`). La búsqueda del certificado del determinante (`detlpg.py`, que elimina un parámetro por ecuación y prueba como multiplicadores 1 y la diagonal de −J) recorrió 13 combinaciones sin éxito en 50 minutos. Cada programa lineal tarda entre 4 y 9 minutos y llega a unos 6 GB, al borde de la memoria de esta máquina.

Próxima sesión (1547):
1. Correr la búsqueda del certificado completa en Oracle (10 GB) cuando termine su último intento, empezando por la combinación análoga a la de la 1275: eliminar d₀ y el k de A+B→2C, con multiplicador d₂ + 4k₅z.
2. Probar que el conjunto admisible es un intervalo.
3. Armar la prueba en Lean con la derivada de la raíz cuadrada.

**Sesión 17:30–20:30: red 1550 cerrada (559 de 562).** Luis pidió usar Oracle y dejar GitHub fuera hasta nuevo aviso. Para dejar espacio en Oracle detuve la búsqueda vieja de la 1568 y puse ahí la búsqueda del certificado de la 1547. La 1550 (A ⇌ 2B, 2A ⇌ C, A+C ⇌ B) salió por el mismo camino de la 1275, con una variante:
1. C se despeja de fC.
2. (d₂+k₃+k₄A)·fB + k₄A·fC es una cuadrática en B con los tres coeficientes positivos para todo A > 0. Así B es la raíz positiva y no hace falta demostrar que el conjunto admisible es un intervalo.
3. Las derivadas de B y C salen de derivar las dos relaciones que las definen (por unicidad de la derivada), sin manipular la raíz cuadrada.
4. El certificado del determinante es más simple que el de la 1275: x·z·det(−J) es combinación positiva de los caudales de entrada u₀, u₁ y u₂.

Para la 1547 y la 1568, el certificado con productos de caudales y multiplicadores hasta x·y·z·(diagonal) dio infactible. La 1547 tiene un solo término negativo en el determinante, −3k₀k₃(d₂+4k₅z). Con fA y fB multiplicados se cubre una parte, pero quedan términos de la reacción A+B ⇌ 2C. Para la 1148 también fue infactible.

**Red 1547 cerrada (560 de 562).** Oracle encontró el certificado del determinante: elimina d₀, k₀ y k₄, con multiplicador d₂ + 4k₅z. El LP tardó unos 40 minutos en la VM, con 10 GB. B y C salen como raíces positivas de dos cuadráticas. Las derivadas se obtienen derivando las relaciones, igual que en la 1550, y la identidad de la pendiente no necesita siquiera las relaciones cuadráticas. Faltan 1148 y 1568.

**1568 y 1148 (cierre de la sesión, 19:45).** Oracle ya encontró el certificado exacto del determinante de la 1568: elimina d₀, d₁ y k₄, sin multiplicador, y en el denominador queda 2xy. Está guardado en `scripts/hand1568/`. Lo que falta es otra cosa: la reducción a una variable. En la 1568 ninguna combinación de los balances deja una variable como raíz explícita de una cuadrática.
- Con A fija, fA da C como función decreciente de B, y fB queda estrictamente creciente en B: hay una sola raíz, pero es de grado 4.
- Lo mismo pasa con B o con C como parámetro.

Para cerrarla en Lean hace falta una versión de `one_crossing` sobre una curva definida implícitamente, con la raíz única dada por monotonía y continuidad, en lugar de una fórmula. Es lo siguiente por hacer, y con la misma herramienta saldría la 1148. La búsqueda del certificado de la 1148 sigue corriendo en Oracle.

**Sesión 20:25: red 1568 cerrada (561 de 562).** La pieza nueva es `CSTR.implicit_hasDerivAt`, un lema de función implícita de una variable sobre `implicitFunctionOfBivariate` de Mathlib. Si `Y x` es la única raíz positiva de `F x · = 0` cerca de x₀ y ∂F/∂y ≠ 0, entonces Y es derivable, aunque no tenga fórmula. Con eso la 1568 sigue el esquema de las anteriores:
1. C es la raíz positiva de fC.
2. F(A, B) = fB(A, B, C(A, B)) tiene exactamente un cero positivo para cada A > 0. La existencia sale del teorema del valor intermedio y la unicidad de un argumento algebraico con las dos relaciones.
3. Las derivadas de B y C salen de derivar fB = 0 y fC = 0 a lo largo de la curva.
4. Por la identidad Ψ′·D = −det(−J), con D > 0, Ψ cruza el cero una sola vez.

Solo falta la 1148. Su certificado del determinante sigue buscándose en Oracle.

**Red 1148 cerrada: 562 de 562.** Con B como parámetro, C sale de fB − fC y A de fB + fC, las dos como raíces positivas, y los B admisibles forman un intervalo. Todos los términos negativos del determinante llevan k₀, la constante de la autocatálisis A → 2A. El certificado de un solo bloque no existía, así que separé por los signos de tres cantidades:
- el flujo neto de 2A ⇌ B+C;
- la diferencia k₃W − P entre dos bloques del determinante;
- la diferencia 2k₄B² − 2k₅C².

Cada uno de los 5 casos tiene certificado exacto, con multiplicador A y los caudales de entrada como generadores. Así las 5 redes que la búsqueda de certificados no pudo cerrar (1148, 1275, 1547, 1550 y 1568) quedan probadas en Lean, todas con el mismo método: reducción a una variable, determinante positivo en los estados estacionarios y continuidad. La clasificación de 3 especies está completa y verificada en Lean, sin nada pendiente.

**Búsqueda bibliográfica (2 dic, 21:50).** El resumen está en `LITERATURE.md`. No encontramos una clasificación previa de las redes totalmente abiertas con tres reacciones reversibles sobre tres especies:
- Lo publicado llega a una reacción (Joshi 2013) y a dos reacciones bimoleculares (Joshi y Shiu 2013).
- Yao, Sadeghimanesh y England (2025) todavía usan esos catálogos.
- Peng (octubre de 2026) clasifica solo dos especies, con otro modelo de salida.

Tampoco encontramos verificaciones formales de multiestacionariedad: lo hecho en Lean sobre redes químicas trata de cómputo con CRN (Ripple). Nuestro método de reducción a una variable es una versión verificable en Lean del criterio del signo del determinante de Conradi, Feliu, Mincheva y Wiuf (2017), que ellos prueban con grado de Brouwer.

El prompt para Gemini quedó en el proyecto, en `claude/prompt-gemini-revision-cstr.md`.

**Revisión de Gemini (22:00): CORRECTO CON OBSERVACIONES.** La revisión confirma el modelo, la enumeración (incluida la corrección 385 en vez de 386), la correspondencia entre redes y teoremas y las 5 pruebas por reducción. Encontró dos huecos reales, ya corregidos:
1. `Cert3_1.lean`, con 10 redes únicas, no estaba importado en `CSTR.lean`.
2. Las redes 911 y 1103 seguían siendo multiestacionarias solo por herencia, sin testigo en Lean. Los testigos se encontraron con un LP en (k, u, d) para dos puntos fijos y se dejaron exactos en ℚ.

Ahora cada una de las 1.863 redes tiene su teorema en un módulo importado. La respuesta está en `review/respuesta_gemini_review_cstr.md`.

## 2 de diciembre, noche: puente de `jac`/`detL` a Mathlib (punto 4)

Se cerró la observación de prioridad baja de la revisión de Gemini. `jac` y `detL` eran fórmulas sobre listas; ahora hay pruebas de que son lo que dicen ser:

- `CSTR.detL_eq_det` (`NondegBridge.lean`): `detL n M = Matrix.det (toMat n M)`, por expansión de Laplace (`Matrix.det_succ_row_zero`).
- `CSTR.jac_is_jacobian` (`NondegBridge2.lean`): con los datos racionales llevados a ℝ, la entrada (i, j) de `jac` es la derivada parcial (`HasDerivAt`) de la especie i del campo de acción de masas real respecto a la coordenada j, y el `Matrix.det` real de esa matriz es el `detL` llevado a ℝ.
- `CSTR.NondegMultistationary.real`: cada testigo no degenerado da dos estados estacionarios positivos distintos del campo real con determinante jacobiano (de Mathlib) distinto de cero.

Axiomas: propext, Classical.choice, Quot.sound. Ambos módulos se importan desde `CSTR.lean`.

## 3 de diciembre, noche: los 11 átomos coinciden con Joshi & Shiu

Luis mandó una captura de la Figura 3 de Joshi & Shiu (2013, arXiv:1108.5238). Sus 11 átomos (en rojo) coinciden uno por uno con nuestros átomos 1–9, 90 y 91, salvo el nombre de las especies. Queda reproducido su resultado de dos reacciones; anotado en el README y en el paper.

## 5 de diciembre: comprobación completa terminada en una sola máquina

- Dos módulos de certificados (`KKGI_1549_l4`, 1.575 términos de grado 3, y `KKGU_21_l4`, 1.463 términos de grado 3) necesitaban más de los 11 GB de la máquina de Oracle; antes se habían compilado en GitHub con 16 GB.
- Se rehízo la cola de ambas cadenas con piezas más pequeñas (`scripts/cert_chain_tail.py`): la 1549 con 8 divisiones nuevas de grado 2; la 21 con 34 casos (máximo 1.235 términos de grado 2 y un caso final de grado 3 con 458 términos). Para la 21 hizo falta: agregar divisiones del tipo `y1·y2 − 1`, probar primero todas las divisiones con grado 1, buscar con solo las condiciones que de verdad recortan la región (`scripts/ng_prune.py`, reindexando el certificado a la lista completa) y cortes por valores constantes. Todos los certificados se verificaron con aritmética exacta antes de pasarlos a Lean; los enunciados no cambian.
- **Resultado:** el proyecto completo, incluido el archivo raíz, compiló desde cero en Oracle (2 núcleos, 12 GB): `Build completed successfully (10102 jobs)`, 0 errores, 0 `sorry`.

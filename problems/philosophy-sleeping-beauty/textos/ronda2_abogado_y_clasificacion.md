# Ronda 2: abogado del diablo y clasificación

Aquí se separa lo **probado** de lo **interpretado**. Las cifras de la familia B se agregan cuando termine su corrida.

## 1. Lo probado [VERIFICADO]

- **V1. Inmunidad general.** Una agente cuya valoración de cada apuesta es proporcional a Σ μ(w)·n(w,c)·x(w) nunca cae en un Dutch book, en ninguna variante finita (`Ronda2.sin_dutch_book`, `sin_dutch_book_normalizado`).
  - Así valoran **tercio+CDT** y **mitad+EDT-celda**, que valoran exactamente igual (`mitad_edt_igual_tercio_cdt`).
- **V2. Unicidad en dos mundos.** Cualquier otra ponderación en una celda posible en ambos mundos cae, con solo dos apuestas: una el domingo y otra en esa celda (`unicidad_dos_mundos`).
  - **Evidencia del caso general:** en la familia A, 41 692 de 41 692 perturbaciones cayeron. **El caso general NO se formalizó.**
- **V3. Los otros 7 agentes caen.** Hay libros exactos en Lean (`Libros.lean`).
  - **Lewis cae con las tres reglas de decisión:** CDT, EDT-celda y EDT-simétrica.
  - **mitad+EDT-simétrica cae** en una variante de 6 despertares.
- **V4. Exactitud.** La inexactitud total esperada se minimiza en el valor tercerista y la promedio en el valor mitadista, para cualquier regla estrictamente propia (`total_minimo_tercerista`, `promedio_minimo_mitad`).
  - Con dominancia mundo por mundo y Brier, ni (1/2, 1/4, 1/4) ni (1/3, 1/3, 1/3) están dominadas.
- **V5. Problemas hermanos.** Credibilidades exactas de las tres reglas (`resultados/r2_hermanos.json`):
  - tercio da 10¹²/(10¹²+1) en el Filósofo Presuntuoso;
  - Lewis da 1000/1001 en el Juicio Final;
  - mitad da 1/3 en las dos monedas de Conitzer.

## 2. Abogado del diablo [INTERPRETACIÓN]

**O1. "Los Dutch books no prueban irracionalidad."**
- Hay quienes niegan que una pérdida asegurada en apuestas diacrónicas (hechas en momentos distintos) revele un error de creencia; Christensen es el ejemplo clásico.
- Respuesta: es el mismo criterio que justifica las leyes de la probabilidad, y aquí se aplica a todas las variantes por igual.
- Quien lo rechace no queda refutado por V1–V3: queda fuera de su alcance.

**O2. "La credibilidad no es una disposición a apostar."**
- Es la defensa natural del doble mitadista.
- V1 y V2 dicen que la **conducta** de apuesta racional es única. No dicen qué número merece llamarse "credibilidad".
- Si la credibilidad se define por el precio justo de una apuesta por despertar con CDT, sale 1/3. Si se usa EDT-celda, la misma conducta corresponde a 1/2.

**O3. "EDT no tiene por qué correlacionar el cuarto blanco con el negro."**
- El doble mitadista sobrevive solo con EDT-celda: se correlaciona con sus copias en la misma experiencia, pero no con las experiencias simétricas.
- Conitzer (2015) argumenta que una evidencialista que ve la simetría debe tratar su decisión en el cuarto blanco como evidencia de la del negro.
- **Lo que la máquina dice:** si se acepta, el doble mitadismo cae (V3). Si no, sobrevive.
- **Lo que la máquina no dice:** cuál de las dos versiones de EDT es la correcta.

**O4. "Las tres reglas de decisión no agotan las opciones."**
- Una agente que **planifica** desde el domingo (elige su política de apuestas con la probabilidad del domingo) actúa siempre como μ·n, crea lo que crea al despertar.
- Eso refuerza V2: la conducta queda fijada. Y debilita el uso de las apuestas para fijar la credibilidad.

**O5. "La familia es finita."**
- La inmunidad (V1) es un teorema general.
- Las caídas (V3) solo requieren un ejemplo, y se dan.
- Lo que depende de la familia es solo la **frecuencia** con que cae cada agente.

**O6. "El tercerista también paga un precio."**
- Sí: el Filósofo Presuntuoso (V5).
- Si las apuestas obligan a actuar como tercerista, ese costo hay que asumirlo o explicarlo. No desaparece.

## 3. Clasificación

**(a) La conducta racional queda resuelta.**
- **Lo probado:** existe una forma de apostar que nunca pierde con seguridad (V1). En dos mundos es la única, y en la familia A toda desviación cae (V2).
- **Lo que significa:** la Bella debe apostar en cada despertar como si "cara" valiera 1/3.
- **La premisa:** que una agente racional no acepta pérdidas aseguradas (O1).

**(a) El mitadismo lewisiano queda eliminado** bajo esa misma premisa.
- La postura de Lewis (1/2 al despertar y 2/3 al saber que es lunes) cae con las tres reglas de decisión (V3).
- Se suma a lo de la ronda 1, donde el argumento del sueño de Ackermans resultó válido.

**Reducción (tipo b en sentido amplio): tercio contra doble mitad.**
- Son equivalentes como conducta (V1).
- Su desacuerdo restante depende de la teoría de la decisión: CDT, o EDT-celda frente a EDT-simétrica. Es otro problema abierto, no un dato que falte.
- Briggs (2010) ya había sostenido que la respuesta depende de la teoría de la decisión. Aquí queda probado por máquina, junto con la unicidad de la conducta.

**Condicional (a) a favor de 1/3.** Si se acepta el argumento de simetría de Conitzer (O3), el doble mitadismo también cae y solo queda el tercerismo.

**(c) en exactitud y en los problemas hermanos.**
- En exactitud, la respuesta depende de si se suma o se promedia (V4); es otra cara de la misma elección.
- En los problemas hermanos, cada regla paga un costo (V5).

## 4. En una frase

Ya está resuelto qué debe **hacer** la Bella: apostar como tercerista, y la postura de Lewis queda fuera. El número "1/2" sobrevive solo como doble mitadismo unido a una versión restringida de la decisión evidencial (EDT-celda), y esa versión cae si se acepta el argumento de simetría de Conitzer.

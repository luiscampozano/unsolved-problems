# F6 (parte argumentativa) y F7: objeciones y clasificación

Aquí se separa lo **probado** (Lean y Z3) de lo **interpretado**. Todo lo que no lleva la etiqueta [VERIFICADO] es argumento filosófico y puede discutirse.

## 1. Qué está probado [VERIFICADO]

Todo esto vale dentro del modelo finito de credibilidades sobre mundos centrados de `principios.md`:

- **P1.** {IND, COND-L, E1} ⊢ P(H) = 1/3. Y {COND-L, E1, MITAD, T2>0} es inconsistente, sin usar la indiferencia. Teoremas `elga_tercio` y `choque_A'`.
- **P2.** {MITAD, IND, COND-L} ⊢ P⁺(H) = 2/3. Teorema `lewis_dos_tercios`.
- **P3.** El argumento de Ackermans (2026, §2) es válido: {AZAR, NADA-SUEÑO, SUEÑO-H2>0, COND-D} ⊢ P(H) < 1/2 (`ackermans_menor_mitad`). Para su §3 ofrece dos rutas a P\*(M) = 1/2:
  - por la **indiferencia restringida** (Elga 2004), el tercio sale **sin** la independencia del §3.2, que queda redundante (`indep_redundante`, `ackermans_tercio`);
  - por **simetría simple**, la independencia del §3.2 **sí** hace falta (chequeo exploratorio de Z3).
  Matiz agregado tras la auditoría de Gemini Hydrogen.
- **P4.** El choque no necesita la moneda justa: {NADA-NUEVO, NADA-SUEÑO, SUEÑO-H2>0, COND-D} ⊢ P(T2) = 0. Teorema `ackermans_sin_azar`.
- **P5.** Mapa completo de 12 principios. Todo lo que sigue vale **dentro de ese espacio formalizado**: la objeción de desanalogía y la racionalidad no ideal (RAEA, Ackermans §5) quedan fuera, ver O4. 25 choques mínimos y 20 posiciones coherentes máximas (Z3, los 4096 subconjuntos).
  - Para quien conserva NADA-NUEVO, MITAD, COND-L e IND (el lewisiano) hay exactamente tres salidas coherentes, cada una con su modelo en Lean: rechazar NADA-SUEÑO, rechazar COND-D, o rechazar a la vez SUEÑO-H2>0 y SUEÑO-IND. (SUEÑO-INDEP también queda fuera de esa salida, pero no pesa, por P3.)
  - La posición tercerista que acepta todo salvo NADA-NUEVO y MITAD es coherente.
- **P6.** Las frecuencias 1/2 (por corrida) y 1/3 (por despertar) son ambas reales. Simulación con 10⁶ corridas.

## 2. Objeciones del abogado del diablo [INTERPRETACIÓN]

**O1. "Lewis nunca habló de sueños; NADA-SUEÑO no es suyo."**
- Lewis formula L1 sin restricción de momento: "Only new relevant evidence, centred or uncentred, produces a change in credence" (Lewis 2001, p. 174).
- Soñando, la Bella solo tiene evidencia centrada ("estoy en el experimento, es lunes o martes"), del mismo tipo que la que Lewis declara irrelevante al despertar (p. 173, (6)).
- Aplicar L1 al sueño es usarlo **con la misma generalidad con que Lewis lo enuncia**.
- **Respuesta posible del lewisiano:** soñar sí es evidencia relevante. Pero entonces debe decir cuál, y P5 muestra su costo: soñando, P\*(H) = 2/3 antes de ver nada (modelo `lewis_sin_nada_sueno`).

**O2. "Condicionar al despertar no está justificado: la evidencia no es particional."**
- Es la objeción de Bradley (2003) y Schoenfield (2017), que Ackermans discute en §2.3. Despertar descarta H2, pero no existe la experiencia opuesta de "aprender H2".
- La formalización no decide esta cuestión: **toma COND-D como premisa**, y P5 la identifica como una de las tres salidas.
- **Asimetría a favor de Ackermans:** el mismo lewisiano condiciona en "es lunes" (COND-L, Lewis p. 173, (2)).
- **Asimetría en contra:** "es lunes" llega por testimonio, que podría haber sido "es martes"; despertar no tiene alternativa experimentable. Esta asimetría es real y la formalización no la elimina.

**O3. "P\*(H2) = 0: soñando, la Bella puede estar segura de que, si salió cara, es lunes."**
- P5 muestra que esa salida exige además negar la indiferencia restringida en el sueño. Lewis acepta esa indiferencia despierto (p. 173, (1)), siguiendo a Elga (p. 144).
- **Respuesta posible:** la indiferencia solo vale entre ubicaciones donde uno **puede ser despertado**. Es una restricción nueva y ad hoc, pero coherente (modelo `lewis_h2_cero`).

**O4. "La variante del sueño no es el problema original" (Ackermans §4).**
- Ningún teorema cruza ese puente. Que la credibilidad al despertar sea la misma con o sin sueños lúcidos es una **premisa de analogía**, no formalizable aquí.
- Si se rechaza, todo P3–P5 queda como resultado sobre la variante.

**O5. "El modelo es demasiado estrecho."**
- Se supuso que la Bella tiene credibilidades precisas sobre un espacio finito de mundos centrados.
- Quedan fuera:
  - las credibilidades imprecisas;
  - las teorías que niegan que haya una credibilidad de-se bien definida;
  - las semánticas de "ahora" más finas (Titelbaum 2008, Meacham 2008).
- Los resultados no hablan de esas teorías.

**O6. "Lo verificado es trivial: álgebra de fracciones."**
- La parte matemática **es** simple; esa es la tesis del método.
- Lo no trivial es el **mapa**: qué combinaciones chocan, cuáles no y cuáles premisas sobran. Eso no estaba hecho:
  - en la literatura revisada nadie había listado los 25 choques mínimos;
  - ni señalado que §3.2 de Ackermans sobra;
  - ni que el choque no necesita la moneda justa.

## 3. Clasificación (F7) [INTERPRETACIÓN, argumentada aparte de lo probado]

**Debate central (tercerista contra mitadista, problema original): salida (c), una elección entre axiomas igualmente coherentes.**
- Hay posiciones máximas coherentes de los dos lados (P5).
- Lo que las separa es aceptar E1 ("al saber que es lunes, 1/2") o NADA-NUEVO ("despertar no enseña nada"): ninguna es una contradicción lógica.
- La simulación (P6) muestra por qué: hay dos unidades de conteo legítimas, corridas y despertares, y la matemática no dice cuál debe seguir la credibilidad. Es la misma conclusión de Groisman (2008) y Halpern (2004/05), ahora con un mapa verificado de dónde está la elección.

**Argumento de Ackermans contra el mitadismo lewisiano: entre (a) y (c), según una premisa interpretativa.**
- **Lo probado:** los principios que Lewis usa (L1, indiferencia restringida, condicionalización en evidencia centrada), aplicados a la variante del sueño con la misma generalidad con que él los enuncia, son **inconsistentes** con P(H) = 1/2 (P3, P4).
- **Si** se acepta O4 (la variante es análoga) y se rechazan las tres salidas de P5, es una refutación: salida (a).
- **Si no,** el resultado es una (c) acotada: el lewisiano debe elegir una de **tres** restricciones nuevas, cada una con un costo identificado y un modelo en Lean.
- No hay **(b)**: ningún paso depende de un dato empírico o matemático desconocido.

**Qué falsaría estas conclusiones:**
- un error de codificación. Lo cubren el cruce Lean ↔ Z3 y 8 sabotajes;
- una cita mal atribuida. Por eso pedimos revisión del texto de Lewis 2001 por un especialista;
- un principio que algún autor use y que no esté en la tabla. Habría que añadirlo y recalcular el mapa.

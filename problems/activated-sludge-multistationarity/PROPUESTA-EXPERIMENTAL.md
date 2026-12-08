# Propuesta experimental: poner a prueba la teoría en reactores reales

**Para:** grupos con reactores de laboratorio o piloto, u operadores con datos históricos de planta.
**Autor:** Ing. Luis Campozano, MBA (con Claude y Gemini; ver Contribuciones del paper). Resultados y pruebas en `README.md` y `REVIEW.md`.

Las pruebas de este trabajo dicen qué hace el **modelo** (ASM1/ASM3 con sedimentador ideal). Si una planta real se
comporta igual es una pregunta experimental. Esta propuesta convierte cada resultado en una predicción que un
experimento puede **refutar**.

## Regla de diseño que no se puede saltar

**Aire constante, no OD controlado.** Los teoremas con kLa fijo (L2.2, L2.4, B4–B7) hablan de un soplador con caudal
fijo. Si el OD se controla a un punto fijo, el modelo es otro (OD fijo: L2.1, A5). Cada corrida debe declarar cuál
de los dos usa, y el kLa debe medirse (prueba en agua limpia o balance de gases de salida).

**Reactor recomendado:** biorreactor de membrana (MBR) de 5–20 L. La membrana retiene todos los sólidos, así que se
parece al sedimentador ideal del modelo, y la edad de lodo se fija exactamente con la purga (TRS = V/Q_purga). Con
un sedimentador real, la pérdida de sólidos por el efluente agrega dinámica que el modelo no tiene.

## Predicciones y cómo refutarlas

### P1. Con agua residual normal no hay histéresis de nitrificación (Lean: A5, A7, `L24_no_nitrification_hysteresis`)
- **Predicción:** después de perder la nitrificación bajando el aire, volver al caudal de aire anterior la recupera.
  Puede tardar, pero termina en el mismo estado que antes. La tasa de recuperación esperada es
  μ_A·n(N)·τ_A(O) − b_A − 1/TRS. Cerca del umbral de TRS puede ser de 0,001–0,002 d⁻¹, o sea meses.
- **Protocolo:**
  1. Llevar el reactor a estado estable (≥ 3 TRS) nitrificando.
  2. Bajar el aire en escalones hasta que el NH₄⁺ efluente suba y quede alto ≥ 3 TRS.
  3. Volver al caudal original y medir hasta un nuevo estado estable.
  4. Repetir con resiembra (lodo nitrificante de otra planta) para mostrar que solo cambia la velocidad.
- **Lo que la refutaría:** dos estados estacionarios distintos (≥ 3 TRS cada uno) con el **mismo** caudal de aire,
  el mismo afluente y la misma TRS. Si pasa, la causa está fuera del modelo (inhibición por amonio libre o ácido
  nitroso, difusión en el flóculo, tóxicos), y eso también es un resultado publicable.

### P2. La edad de lodo manda, el TRH no (Lean: A3, `eq_scale_D`)
- **Predicción:** a TRS fija, cambiar el TRH (caudal) no cambia el número de estados ni las concentraciones
  solubles. Solo escala la biomasa, que es proporcional a la carga.
- **Protocolo:** misma TRS, dos o tres TRH (p. ej. 6, 12 y 24 h) con el mismo afluente. Comparar S_S, NH₄⁺ y NO₃⁻
  efluentes y la relación SSV/carga.
- **Lo que la refutaría:** que las concentraciones efluentes cambien de forma sistemática con el TRH a TRS
  constante, más allá del error de medición.

### P3. Arranque con afluente sin biomasa: hace falta inóculo (Lean + intervalos: A2, B1, B2)
- **Predicción:** con afluente casi todo particulado y estéril (sin heterótrofos ni S_S), el reactor tiene dos
  estados estables: lavado y operación normal. El inóculo mínimo es ≈ (Q/V)·S*/(k_h − (b_H + 1/TRS)/Y_H),
  unos 5,7 mg DQO/L con ASM1 por defecto, TRS de 10 d y TRH de 6 h. Con una siembra continua de ≥ 1 mg/L de
  heterótrofos en el afluente desaparece.
- **Protocolo:** afluente sintético particulado (almidón o celulosa en suspensión, esterilizado), inóculos de
  distinto tamaño (por debajo y por encima del mínimo predicho), y luego siembra continua.
- **Lo que la refutaría:** que un inóculo bien por debajo del mínimo arranque igual, o que uno bien por encima no.

### P4. Desnitrificación simultánea con aire muy bajo (intervalos: B4, B5, B7)
- **Predicción:** la multiplicidad del modelo exige heterótrofos casi al límite de viabilidad, kLa muy bajo y
  crecimiento anóxico lento (η_g bajo). Con heterótrofos en el afluente (≥ 0,07 mg/L en el caso conocido) desaparece.
  En condiciones de planta no se espera observarla.
- **Protocolo:** dos reactores gemelos con el mismo kLa bajo y el mismo afluente. Uno arranca nitrificando con mucha
  biomasa, el otro con lodo fresco. Si terminan en estados distintos tras ≥ 3 TRS, se repite con siembra en el afluente.
- **Lo que la refutaría:** biestabilidad con afluente doméstico real y parámetros medidos lejos de los del modelo.

### P5. Afluente muy particulado + aire justo en ASM3 (intervalos: B6)
- **Predicción del modelo:** con el mismo aire hay un estado que nitrifica y otro con OD ≈ 0 sin nitrificantes, pero
  solo con lodo irreal (X_S ≈ 21 g/L). Con sólidos ≤ 8 g/L no apareció (C10). **Predicción falsable:** en un
  reactor con SSLM ≤ 8 g/L no debe aparecer.
- **Protocolo:** afluente con fracción particulada alta (lodo primario diluido), TRS 15–20 d, aire constante cerca
  del mínimo. Arranques desde un estado nitrificando y desde uno con OD ≈ 0.
- **Lo que la refutaría:** el estado "OD ≈ 0 sin nitrificar" persistente con SSLM realista y el mismo aire con el
  que el otro reactor nitrifica. Sería el hallazgo más importante, porque el modelo dice que no debería pasar.

## Mediciones mínimas
- En línea: OD, NH₄⁺, NO₃⁻, caudal de aire, temperatura, pH.
- Diarias: DQO soluble y total del afluente y efluente, SST/SSV del licor, purga (para la TRS real).
- Fraccionamiento del afluente (S_S, X_S, X_H,in) por respirometría (p. ej. protocolo STOWA), porque las
  predicciones dependen de S_S,in y X_H,in.
- kLa: prueba en agua limpia y corrección α para licor mixto, o gases de salida.
- Respirometría (OUR) del lodo para estimar μ_H, b_H, μ_A y b_A del propio reactor. Las predicciones se evalúan
  con esos parámetros, no con los valores por defecto.

## Criterio de "dos estados"
Dos estados se consideran distintos si, con el mismo afluente, aire y TRS, sus medias de NH₄⁺ efluente (o de OD)
difieren más que 3 veces la desviación estándar día a día, y cada uno se mantiene ≥ 3 TRS. Un estado que sigue
derivando no cuenta: puede ser un transitorio lento (ya nos pasó en simulación, ver C8).

## Datos de planta (sin reactor)
Los registros SCADA de plantas a escala real sirven para P1. Hay que buscar episodios de falla de sopladores o de
aire reducido seguidos de recuperación, graficar NH₄⁺ efluente contra caudal de aire y buscar lazos. Un lazo que
se cierra con el tiempo es rebrote lento (compatible con la teoría). Un lazo que no se cierra con el mismo aire,
el mismo afluente y la misma TRS sería evidencia en contra.

## Registro previo
Antes de correr, publicar en el mismo repositorio (o en OSF) el protocolo, los parámetros medidos y la predicción
numérica del modelo para esas condiciones. Así el resultado vale tanto si confirma como si refuta.

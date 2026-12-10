# Propuesta: campaña de medición de cloruros y probetas en el litoral ecuatoriano

**Estado:** propuesta (2026-12-09). Sale de los resultados F6, F9, F10 y F11 y requiere laboratorio y socios, por ejemplo la ESPOL.

## Por qué

Este trabajo muestra que:
- el clima no separa las categorías de corrosividad: la costa y la sierra son C2 lejos del mar y de la industria (F9), y la Amazonía falta medirla;
- la categoría la deciden los cloruros y el SO₂ (F6, F10);
- la estimación de escritorio de la ISO 9223 se equivoca hacia ambos lados: acierta 4 de 6 localidades ecuatorianas y el 61 % en el MICAT (F11, F14).

Hoy solo hay perfiles de cloruros en Manabí y puntos aislados en Salinas, Esmeraldas y San Cristóbal (`data/inventario_cloruros_ecuador.csv`), con métodos distintos: candela húmeda o placa seca. **Sin un mapa de cloruros no puede haber un mapa de corrosividad útil para la costa.**

Socio natural: el grupo de la EPN (F. Cadena, proyecto PIJ-17-02), que tiene estaciones de exposición en nueve ciudades, según el acta de 2021 todavía en funcionamiento.

## Diseño mínimo propuesto

**Transectos perpendiculares a la costa**, en sitios que representen los tipos de costa del país:

| Zona | Tipo de costa | Razón |
|---|---|---|
| Esmeraldas | húmeda, con industria (refinería y termoeléctrica) | la FDR subestimó el sitio 3 veces (F3) |
| Manta | árida, puerto | ERA5 es más seco que la estación en la tarde (F12) |
| Santa Elena y Salinas | desierto costero | referencia MICAT 1993–94 |
| Golfo de Guayaquil (estuario) | estuarina, ciudad grande | ERA5 duplica las horas mojadas (F7) |
| Machala y Puerto Bolívar | estuarina, sur | sin datos |
| San Cristóbal (Galápagos) | insular | ERA5 inutilizable (celda de mar) |

**Distancias al mar por transecto:** 50, 200, 1.000 y 5.000 m. Más un punto de control tierra adentro, a más de 20 km.

**Mediciones en cada punto:**
- **Cloruros:** candela húmeda según la ISO 9225, recambio mensual durante 12 meses. Las exposiciones cortas engañan: Monge (1990) midió con 12–17 días valores entre 12 y 43 veces mayores que las medias anuales MICAT de los mismos lugares. En al menos un punto por transecto, también placa seca, para calibrar la conversión entre métodos (hoy se usa el factor 2,40 de un solo estudio).
- **SO₂:** captador de sulfatación o pasivo según la ISO 9225, mensual, al menos en Esmeraldas y Guayaquil.
- **Probetas de un año según la ISO 9226** (acero al carbono y zinc puro) en los puntos de 200 y 1.000 m, y en el control. Esto resuelve la duda de la probeta galvanizada del MICAT (F3).
- **T y HR horarias:** registrador de bajo costo en cada transecto, para corregir el reanálisis en la costa (F13).

**Tamaño:** 6 transectos × 5 puntos = 30 puntos de cloruros, 18 puntos con probetas y 6 registradores.

## Qué se obtendría

1. Un modelo de depósito de cloruros en función de la distancia, el viento (ERA5) y el tipo de costa, validado dejando fuera un transecto completo.
2. Una prueba de la FDR con 18 sitios nuevos, todos con datos completos, que hoy son solo 11.
3. La corrección del reanálisis en la costa, que hoy no es posible.
4. Un mapa de corrosividad del litoral y una tabla de especificación de galvanizado por zona para auditoría.

## Qué se puede hacer sin laboratorio mientras tanto

- Conseguir los datos de Guerra et al. 2018 y del estudio de Manta (CENIC), que están citados en Guerra-Mera et al. 2024.
- Leer la tesis de Monge (ESPOL, 1990) sobre cloruros en Salinas y en el campus de la ESPOL.
- Explorar el aerosol de sal marina de reanálisis (CAMS) como covariable, sabiendo que su resolución (0,75°, unos 80 km) no resuelve el gradiente de 0 a 1 km.

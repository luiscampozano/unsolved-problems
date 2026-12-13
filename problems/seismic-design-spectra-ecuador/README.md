# Espectros de diseño de la NEC frente a los sismos registrados en el Ecuador

**Estado (2026-12-12, sesión 1):** planificación terminada; **todavía no se ha calculado nada**. Aquí están la disección, la revisión de literatura, los subproblemas, la hoja de ruta y los riesgos:

**Diario:** [`journal/2026-12-12-sismica-nec.md`](../../journal/2026-12-12-sismica-nec.md)

## Problema

¿Los espectros de diseño de la NEC-SE-DS (Peligro Sísmico, 2015) reproducen los movimientos del suelo realmente registrados en el Ecuador, como el terremoto de Pedernales (16-abr-2016, Mw 7,8) y sus réplicas? ¿Y las ecuaciones de atenuación (GMPE) en que se basan los mapas de peligro?

## Qué se va a atacar primero

**S1 + S2 sobre la secuencia de Pedernales:**
- espectros recalculados con código abierto para todas las estaciones;
- comparación con el espectro NEC de cada sitio, con contexto probabilista;
- prueba de la forma espectral (η = 1,80 en la costa frente a 2,48 en la sierra).

Después, si hay datos suficientes:
- **S3:** ranking de GMPE con residuos descompuestos;
- **S4:** coeficientes de sitio Fa/Fd/Fs frente a términos de sitio medidos.

**S5** traduce los resultados a estructuras de acero.

## Datos

Solo fuentes públicas o entregadas formalmente por el IG-EPN. El borrador de la solicitud está en [`SOLICITUD-IGEPN.md`](SOLICITUD-IGEPN.md); la envía Luis.

## Reglas

- Todo número sale de un script de esta carpeta.
- Los criterios de comparación se pre-registran en el diario antes de calcular.
- Cómputo en GitHub Actions: máximo 4 máquinas a la vez para este problema.
- Ningún dato de informes de auditoría a empresas entra aquí, ni agregado ni anónimo.
- La norma NEC no se incluye: solo se transcriben sus fórmulas y tablas, con la cita.

**Autor:** Ing. Luis Campozano, MBA (ORCID 0009-0008-4424-9090). La contribución de Claude y Gemini Hydrogen se declarará en el paper final.

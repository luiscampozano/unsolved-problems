# Revisión antes de publicar, segunda sesión de Claude (25-dic-2026)

Programa propio (`ck3.py`). Es la misma familia de modelos que construyó el trabajo: **no es una auditoría independiente**.

- 1 292 testigos de átomos, 352 biestables y 173 redes biestables de tres reacciones: correctos con fracciones exactas (balances y Routh-Hurwitz).
- El Apéndice A coincide con el catálogo, y ningún átomo contiene a otro salvo permutación.
- Búsqueda de contraejemplos: 85 584 pruebas de programación lineal (red maximal sin átomos y cociente de estados al azar). Ninguna dio dos estados más allá de la tolerancia numérica. Es evidencia numérica, no prueba.
- Teorema 10, Proposición 13 y Lema 14: seguidos a mano, sin errores.
- Lean no se recompiló aquí; vale la corrida 51842680725.
- Los informes de auditoría y el paper dicen solo "Gemini". Luis Campozano confirmó el 25-dic-2026 que fue Gemini Helium, en Antigravity, con esfuerzo alto.

## Cuatro reacciones (26-dic-2026)

Programa propio (`ck4.py`), sin usar los del proyecto salvo sus datos. **No es una auditoría independiente.**

- La cuenta sale igual: 322 854 redes, 235 482 sin átomo, 515 átomos, 47 765 con subred biestable, 12 368 con un solo reactivo de dos moléculas y 26 724 por examinar. La lista es la misma que `redes4.txt`.
- Los 6 767 testigos son correctos con fracciones exactas (balances y Routh-Hurwitz en los dos estados).
- `verifica_conos4.py` (programa del constructor) se volvió a correr sobre una sexta parte de los certificados: 3 103 de 3 103 correctos.
- **Sin comprobar aquí:** el resto de los certificados, el argumento de `polinomio4.py`, `uncoincide` y la compilación de Lean (valen las corridas 51879447646 y 51894699999).

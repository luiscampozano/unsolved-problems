# Revisión antes de publicar (25-dic-2026)

La hizo otra sesión de Claude, con programas propios (`v.py`, `c.c`). Es la misma familia de modelos que construyó el trabajo: **no es una auditoría independiente**.

- **Testigos:** leídos de la tabla del Apéndice A (ES y EN, iguales), no del catálogo. 162 de 162 correctos con fracciones exactas: balances cero, traza negativa y determinante positivo en los dos estados.
- **Minimalidad mutua:** ninguna de las 162 (ni sus espejos) contiene a otra.
- **Cobertura:** los 67.108.864 conjuntos de reacciones, uno por uno. Cada uno contiene una mínima o cabe en un maximal, nunca las dos cosas. Sin casos por decidir.
- **Tabla 3:** la fila de biestables y la de redes salen iguales en todos los tamaños; total 32.159.642 de 33.562.623. La fila de multiestacionarias no se recalculó aquí.
- **Familias K1 a K7:** la prueba escrita se siguió a mano. Sin errores.
- **Lean:** no se recompiló aquí; vale la corrida 51685955259, en verde.
- **Manuscrito de Lixiviant:** una búsqueda más, sin copia accesible.

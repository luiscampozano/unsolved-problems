# A232565: búsqueda de un conjunto de cobertura para P(7)

Pregunta abierta (comentario de Thomas Ordowski, OEIS A232565, 2024): no se sabe si los candidatos
P(n) = 2^(2^n) − 2^a(n) − 1, con n > 6, son números de Riesel con un conjunto de cobertura.

Caso estudiado: P(7) = 2^128 − 2^18 − 1. Se busca un conjunto finito de primos tal que, para todo m ≥ 0,
alguno divida a P·2^m − 1 (lado Riesel, R) o a |P − 2^m| (lado dual, D).

- `cover.py`: primera versión, validada con el número de Riesel 509203: recupera la cobertura {3, 5, 7, 13, 17, 241} con L = 24.
- `cover2.py`: versión para GitHub Actions (factorización de Φ_d(2) más una criba de primos p ≡ 1 mod d hasta B).
- `candidates2.py`: los módulos L = 384·k·2^a, con k impar y 13-liso.
- `.github/workflows/a232565-covering.yml`: 20 trabajos en paralelo y un resumen en `results/SUMMARY.md`.

Resultado preliminar (local, B = 10^7): con L hasta 28 800 siempre quedan sin cubrir unos pocos residuos
(alrededor del 0,5 %), todos en las clases m ≡ 110 (mod 128) para R y m ≡ 18 (mod 128) para D.

Autor: Ing. Luis Campozano, MBA. Uso de IA: Claude Code (claude-opus-5-5) escribió y ejecutó el código.

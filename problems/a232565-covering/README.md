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

## Resultados de la sesión del 30-11-2026 (locales)

1. **No hay contraejemplo hasta m < 30 000.** Para P(7) se hizo una prueba de probable primalidad
   (gmpy2.is_prime, 2 rondas) de P·2^m − 1 y |P − 2^m| para todo 0 ≤ m < 30 000 (`prp_scan.py`,
   salidas en `results_local/`). Ninguno es primo probable.
   Entre m < 18 000 sobreviven a la división por primos < 20 000 unos 204 (R) y 202 (D). Por Mertens
   se esperarían unos 1,5 primos en cada lado; se observó 0 (bajo un modelo de Poisson, probabilidad ≈ 5 %).
2. **Obstrucción estructural (demostrable en dos líneas).** Sea P = 2^(2^n) − 2^K − 1 y sea m ≡ −K (mod 2^n).
   Para todo primo p con ord_p(2) | 2^n (es decir, los divisores de los números de Fermat F_0, …, F_(n−1)) se tiene
   P·2^m − 1 = 2^(2^n+m) − 2^(K+m) − 2^m − 1 ≡ 2^m − 1 − 2^m − 1 = −2 (mod p). Por lo tanto, esa clase
   no la cubre ningún factor de Fermat. Del lado dual ocurre lo mismo con la clase m ≡ K (mod 2^n).
   Esto coincide con el cómputo: los residuos sin cubrir son exactamente m ≡ 110 (mod 128) (R) y
   m ≡ 18 (mod 128) (D) para n = 7, y el mismo patrón aparece en n = 8, 9 y 10 (52, 96 y 105 = −K mod 128).
3. En esa clase, los factores pequeños de P·2^m − 1 vienen de primos con órdenes "no lisos"
   (por ejemplo 59 con orden 58 = 2·29, y 1061 con orden 1060 = 4·5·53), y hay valores sin factor menor que 2·10^6.
   Es evidencia (no prueba) de que **no existe un conjunto de cobertura con un módulo L liso**: si la
   conjetura de Ordowski es cierta para P(7), probablemente no lo es por cobertura.

La búsqueda grande en GitHub Actions (L ≤ 400 000, B = 10^9) deja su resumen en `results/SUMMARY.md`.

## Resultado de GitHub Actions (run 46478218393, 30-11-2026)

Se probaron los 174 módulos candidatos (L = 384·k·2^a ≤ 400 000, k impar y 13-liso), con primos hasta B = 10^9 más
la factorización completa de Φ_d(2) cuando tiene a lo sumo 230 bits.

- **Ningún conjunto de cobertura**, ni del lado R ni del lado D.
- La mejor fracción sin cubrir es 0,426 % (L = 374 400: quedan 1596 de 374 400 residuos).
- Todos los residuos sin cubrir caen en m ≡ 110 (mod 128) para R y m ≡ 18 (mod 128) para D, tal como predice la
  obstrucción estructural de la sección anterior.

Conclusión: no existe un conjunto de cobertura para P(7) con módulo 13-liso hasta 400 000 y primos hasta 10^9.
Si la conjetura de Ordowski es cierta para n = 7, casi seguro no es por cobertura. Detalle completo en `results/`.

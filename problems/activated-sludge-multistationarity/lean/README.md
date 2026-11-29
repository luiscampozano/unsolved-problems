# Índice de teoremas en Lean (para la revisión)

Lean 4 + Mathlib (versión fijada en `lakefile.toml` y `lean-toolchain`). Compilar: `lake exe cache get && lake build`.
Comprobar axiomas: `#print axioms Sludge.<nombre>` (todos dan solo `propext`, `Classical.choice`, `Quot.sound`).

**Convención en todos los modelos:** tanque completamente mezclado con sedimentador ideal; los solubles salen con
`D = 1/TRH`, los particulados con `d = 1/TRS`. Los equilibrios se escriben como ecuaciones algebraicas (lado derecho
de la EDO igual a cero). Lo que **no** está en Lean: la deducción de esas ecuaciones desde ASM1/ASM3 (se revisa a
mano y con SymPy en `scripts/`) y la estabilidad (exacta en racionales o con intervalos en `scripts/`).

## Teoremas principales

| Teorema | Archivo | Qué dice (en planta) | Hipótesis clave |
|---|---|---|---|
| `L13_unique` | L13Unique | Heterótrofos + muerte–regeneración + hidrólisis, OD fijo: un solo estado con biomasa | `μ(S_in) > b + d` |
| `two_equilibria` | L13Witness | Con ASM1 por defecto y afluente sin S_S hay dos estados con biomasa | testigo racional exacto |
| `L13_at_most_two` | L13AtMostTwo | Nunca más de dos estados con biomasa | `Y ≤ 1`, `0 ≤ f_P ≤ 1` |
| `eq_scale_D` | L13Scaling | Cambiar el TRH (misma TRS) solo escala la biomasa | `λ > 0` |
| `L13_seed_unique` | L13Seed | Con heterótrofos en el afluente, un solo estado | `X_H,in > 0`, `μ(S_in) ≥ b + d` |
| `haldane_two_equilibria` | L12Haldane | Control positivo: Haldane con dos estados y lavado estable | testigo |
| `L21_unique` | L21 | OD fijo con nitrificantes y N: una sola coexistencia | `μ_H(S_in) > b_H + d`; amonificación instantánea |
| `L21_seed_unique` | L21Seed | Lo mismo con siembra | `X_H,in > 0`, `μ_H(S_in) ≥ b_H + d`, `S_in ≥ 0` |
| `L22_unique_coexistence` | L22 | kLa fijo (O como estado), decaimiento simple: una sola coexistencia | `γ ≥ 0` |
| `L22_no_nitrification_hysteresis` | L22 | Sin histéresis "nitrifica / no nitrifica" | `γ ≥ 0` |
| `L24_unique` | L24 | kLa fijo + muerte–regeneración + hidrólisis + N: una sola coexistencia | `Γ ≥ 0`, `S < S_in` |
| `L24_no_nitrification_hysteresis` | L24B | Sin histéresis de nitrificación en ese modelo | `Γ ≥ 0`, `X_A > 0` |
| `L24_seed_unique` | L24Seed | **Caso más realista:** lo anterior con siembra | `Γ ≥ 0`, `X_H,in > 0`, `S < S_in` |
| `L24_seed_no_nitrification_hysteresis` | L24SeedB | Con siembra, sin histéresis de nitrificación | ídem |
| `L21_amon_unique` | L21Amon | OD fijo con nitrificantes y la cadena de N **exacta** (X_ND → S_ND → S_NH): una sola coexistencia | condición suficiente explícita (vale con BSM1/ASM1 para TRS 3–100 d) |
| `asm3_unique` | ASM3 | ASM3, OD fijo: un solo estado con biomasa | algún equilibrio con `S < S_in` |
| `asm3_two_equilibria` | ASM3Witness | ASM3 por defecto, afluente sin S_S: dos estados | testigo racional exacto |
| `asm3_at_most_two` | ASM3AtMostTwo | ASM3: nunca más de dos | `b_STO ≥ 0` |
| `asm3_seed_unique` | ASM3Seed | ASM3 con siembra: un solo estado | `X_H,in > 0`, `S < S_in` |

`γ` y `Γ` son combinaciones de rendimientos y contenidos de N (definidas en el README de la carpeta); con valores
ASM1/BSM1 son positivas para toda edad de lodo.

## Lemas reutilizables

- `key_contra` (L13Unique): el núcleo de casi todo. Dos soluciones sobre la recta `A·X + d·X_S = K` con hidrólisis
  tipo Contois y `H·Y = m·X − c·Y` (`c > 0`) no pueden tener `X₁ < X₂`.
- `XH_mono`, `XH_mono_le` (L24, L24B): estática comparativa: si `c` y `K` suben, `X_H` sube.
- `dmonod_strict`, `S_antitone`, `S_strict_anti` (L22): monotonía de la cinética doble Monod.
- `seed_XH_mono` (L24Seed): con siembra, si `(S, O)` sube, `X_H` sube.
- `amon_partB`, `amon_final`, `amon_XA_bound` (L21Amon): cota del salto de amonificación y balance total de N.
- `quad_three` (L13AtMostTwo): un polinomio de grado ≤ 2 no nulo no tiene tres raíces.

## Puntos a revisar con cuidado

1. Que cada sistema de ecuaciones en Lean sea fiel al modelo ASM (estequiometría, unidades, signos).
2. Las simplificaciones: amonificación instantánea (L2.1, L2.4; `L21_amon_unique` la quita en L2.1), decaimiento simple (L2.2), OD fijo absorbido en
   las constantes, sin crecimiento anóxico en L2.1/L2.4.
3. Las hipótesis `S < S_in` en L2.4/ASM3: se incluyen en la definición de equilibrio (son físicamente naturales,
   pero restringen el enunciado).

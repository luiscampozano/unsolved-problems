# Blind statement audit / Auditoría ciega del enunciado

**Status / Estado:** pending / pendiente

## Why / Por qué

The Lean kernel guarantees that the proof proves *the Lean statement*. It does not guarantee
that the Lean statement says the same thing as the original problem. This audit checks
that second point, without looking at the proof.

El núcleo de Lean garantiza que la prueba demuestra *el enunciado en Lean*. No garantiza que
ese enunciado diga lo mismo que el problema original. Esta auditoría revisa ese segundo punto,
sin mirar la prueba.

## Procedure / Procedimiento

1. Open a new session with a different model (for example Gemini) that has not seen this
   work. / Abrir una sesión nueva con un modelo distinto (por ejemplo Gemini) que no haya
   visto este trabajo.
2. Give it only the prompt below. Do not give it the proof or the paper. / Darle solo el
   prompt de abajo, sin la prueba ni el paper.
3. Save its full answer at the end of this file, with the model name and the date, and set
   the status to `passed` or `failed`. / Guardar su respuesta completa al final de este
   archivo, con el modelo y la fecha, y cambiar el estado a `passed` o `failed`.

## Prompt

```
You are auditing whether a formal statement faithfully encodes a mathematical claim.
You will NOT see any proof. Answer only about the statements.

ORIGINAL CLAIM (from the source):
OEIS A085265, "Numbers that can be written as sum of a positive squarefree number and a
positive square". Conjecture (Charles R Greathouse IV, Aug 21 2011): a(n) = n + 2 for n > 11.
That is, only 1 and 13 are missing.

LEAN 4 STATEMENT (with the definitions it uses):
def IsTerm (n : ℕ) : Prop :=
  ∃ s k : ℕ, 1 ≤ s ∧ Squarefree s ∧ 1 ≤ k ∧ s + k ^ 2 = n

theorem main : ∀ n : ℕ, 1 ≤ n → (IsTerm n ↔ (n ≠ 1 ∧ n ≠ 13))

-- Note: the accepted file is a REDUCTION. It proves
--   H1 → H2 → main
-- where H1 : ∀ n, 14 ≤ n → n < 10^6 → IsTerm n  and  H2 : ∀ n, 10^6 ≤ n → IsTerm n.
-- Also audit whether H1 and H2 together are exactly what is missing (no gap, no overlap issue).

Check, and answer each point with "OK" or a concrete problem:
1. Same objects: are all definitions the standard ones (no hidden changes)?
2. Same quantifiers and ranges: no missing cases, no extra hypotheses, no off-by-one.
3. Same conclusion: not weaker, not trivially true, not vacuous.
4. Anything in the Lean statement that makes it easier than the original claim.
Finish with a verdict: FAITHFUL, FAITHFUL WITH REMARKS, or NOT FAITHFUL.
```

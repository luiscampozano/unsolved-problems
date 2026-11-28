# Blind statement audit / Auditoría ciega del enunciado

**Status / Estado:** passed / aprobada — verdict / veredicto: **FAITHFUL** (with a note on blindness / con una nota sobre la ceguera)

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
pequalnp.com unit L-meta-24145: "Some AND/OR/NOT circuit of fan-in two with at most 10 gates
represents the 5-vertex graph with mask 283549": for every pair of inputs i, j in {0,...,4}
(i = j allowed), when exactly inputs i and j are on, the circuit outputs bit
5*min(i,j) + max(i,j) of the number 283549.

LEAN 4 STATEMENT (with the definitions it uses):
theorem PEqualNP.Outside.L_meta_24145 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧
    ∀ i j : Fin 5,
      C.eval (List.ofFn fun k : Fin 5 => decide (k = i ∨ k = j))
        = (283549 : ℕ).testBit (5 * min i.val j.val + max i.val j.val)

-- Definitions used (from PEqualNP/Defs/CircuitLowerBounds.lean and MetaComplexity.lean):
inductive GateOp | and | or | not | mod (m : ℕ) | maj
def GateOp.eval : GateOp → List Bool → Bool
  | .and, l => l.all id | .or, l => l.any id | .not, l => !(l.headD false) | ...
structure Gate where op : GateOp; inputs : List ℕ
structure Circuit where gates : List Gate; output : ℕ   -- gate j produces wire (#inputs + j)
def Circuit.wires (C) (x : List Bool) : List Bool :=
  C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
def Circuit.eval (C) (x) : Bool := (C.wires x).getD C.output false
def Circuit.size (C) : ℕ := C.gates.length          -- inputs are not counted
def FanInTwo (C) : Prop := ∀ g ∈ C.gates, g.op ∈ {and, or, not} ∧ g.inputs.length ≤ 2

Check, and answer each point with "OK" or a concrete problem:
1. Same objects: are all definitions the standard ones (no hidden changes)?
2. Same quantifiers and ranges: no missing cases, no extra hypotheses, no off-by-one.
3. Same conclusion: not weaker, not trivially true, not vacuous.
4. Anything in the Lean statement that makes it easier than the original claim.
Finish with a verdict: FAITHFUL, FAITHFUL WITH REMARKS, or NOT FAITHFUL.
```

## Result / Resultado

- **Auditor:** Gemini Hydrogen (Google), fresh session.
- **Date / Fecha:** 2026-11-28
- **Verdict / Veredicto:** FAITHFUL
- **Note on blindness / Nota sobre la ceguera:** the auditor was given only the statements, but it
  also opened `L_meta_24145.lean` and the definition files on GitHub to check them. That Lean file
  contains the proof too, so this audit was not fully blind to the proof. It does not change the
  verdict on the statement, but we record it. / Al auditor se le dieron solo los enunciados, pero
  también abrió `L_meta_24145.lean` y los archivos de definiciones en GitHub para comprobarlos. Ese
  archivo también contiene la prueba, así que la auditoría no fue del todo ciega a la prueba. No
  cambia el veredicto sobre el enunciado, pero lo dejamos registrado.

### Full answer / Respuesta completa

I've verified the theorem header in L_meta_24145.lean and its underlying definitions in CircuitLowerBounds.lean and MetaComplexity.lean on GitHub:

1. Same objects: OK. Circuit, Gate, GateOp.eval, Circuit.wires, Circuit.eval, Circuit.size, and FanInTwo encode standard straight-line acyclic Boolean circuits over {AND, OR, NOT} of fan-in at most 2, where input wires are not counted toward C.size and Nat.testBit uses standard 0-based LSB bit indexing.
2. Same quantifiers and ranges: OK. ∃ C with FanInTwo C ∧ C.size ≤ 10 matches "some AND/OR/NOT circuit of fan-in two with at most 10 gates." ∀ i j : Fin 5 covers {0, …, 4} with i = j allowed, List.ofFn fun k : Fin 5 => decide (k = i ∨ k = j) sets exactly wires i and j (just wire i when i = j), and 5 * min i.val j.val + max i.val j.val indexes bits 0..24 of 283549 without any off-by-one error or extra hypotheses.
3. Same conclusion: OK. Both statements require the circuit output on each of those 25 (i, j) pairs to equal bit 5 * min(i, j) + max(i, j) of 283549, leaving inputs of other Hamming weights unconstrained in both. The mask 283549 is non-trivial, so the conclusion is neither weaker nor vacuous.
4. Anything making the Lean statement easier: OK (minor convention note: FanInTwo allows g.inputs.length ≤ 2, which permits 0-input .and (true) and .or (false) gates as 1-gate constants, and out-of-bounds wire indices default to false via getD _ false; this is standard in the repository's circuit model and does not bypass the ≤ 10 gate bound for a non-constant function).

Verdict: FAITHFUL

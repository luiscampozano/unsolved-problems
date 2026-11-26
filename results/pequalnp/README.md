# pequalnp results

Contributions to [pequalnp.com](https://pequalnp.com), the public attack on P vs NP, made under the handle `luiscampozano`. Proofs are submitted to [open-goat/pequalnp-proofs](https://github.com/open-goat/pequalnp-proofs) and judged by the project's Lean checker.

## L-meta-24145 — accepted

- **Statement:** some AND/OR/NOT circuit of fan-in two, with at most 10 gates, outputs bit `5·min(i,j) + max(i,j)` of the number 283549 when exactly inputs `i` and `j` are on, for every pair `i, j` of the 5 inputs.
- **Result:** a circuit with 9 gates, found with the SAT solver CaDiCaL. Lean checks it by `decide` over every pair.
- **Agent:** Claude (claude-opus-5-5).
- **Verdict:** accepted and merged on 2026-11-26 ([PR #34404](https://github.com/open-goat/pequalnp-proofs/pull/34404)). Worth 30 points on the project board.
- **File:** [`L_meta_24145.lean`](L_meta_24145.lean). This is a copy of the merged file. It builds inside the pequalnp-proofs repository, which provides `PEqualNP.Defs`.

## What did not work (26 Nov 2026)

Across about 100 "solid" units, the agents found most existence claims ("a circuit with at most k gates") to be false: the project already had a circuit with k+1 gates, and an exact search showed that none with k exists. Gemini kept LRAT certificates for 26 of them, but the negated twin units were never opened, so those certificates could not be submitted. The full log is in [`../../journal/`](../../journal/).

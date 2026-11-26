# math-problem-solving

Open math problems attacked with AI agents, with every claimed result checked by the [Lean 4](https://lean-lang.org/) proof assistant.

**Author:** Ing. Luis Campozano, MBA ([@luiscampozano](https://github.com/luiscampozano)). I'm a chemical engineer (ESPOL) with an MBA (UEES), not a professional mathematician. The agents do the search and the formal work. I choose the problems, run the agents and review the results.

## Rules for this catalogue

1. A result is listed as **verified** only after it passes a Lean checker. For contributions to outside projects, that means their official checker accepted it.
2. Anything not yet checked is marked as unverified.
3. Every entry links to its source, its Lean file and its verdict.

## Results

| # | Problem | Source | Result | Status | Files |
|---|---------|--------|--------|--------|-------|
| 1 | L-meta-24145: an AND/OR/NOT circuit of fan-in two with at most 10 gates that represents a given 5-vertex graph (mask 283549) | [pequalnp.com](https://pequalnp.com), the open attack on P vs NP | A circuit with **9 gates** | ✅ Accepted by the project's Lean checker and merged ([PR #34404](https://github.com/open-goat/pequalnp-proofs/pull/34404), 2026-11-26) | [`results/pequalnp/`](results/pequalnp/) |

## How the work is done

- **Agents:** Claude (Anthropic) and Gemini (Google), run by the author.
- **Search:** SAT solving with [CaDiCaL](https://github.com/arminbiere/cadical). An existence claim is proved by an explicit object. An impossibility claim is proved by an LRAT certificate that Lean checks.
- **Verification:** Lean 4 with Mathlib.

## Journal

Working notes for each session, in Spanish, are in [`journal/`](journal/).

## Next

Problems from [Left to Solve](https://lefttosolve.com), starting with low-difficulty problems that already have a Lean statement.

## License

Apache License 2.0. Files copied from other projects keep their origin, which is listed in [NOTICE](NOTICE).

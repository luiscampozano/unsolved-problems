# unsolved-problems

Unsolved problems from any discipline (mathematics, computer science, physics, chemistry, engineering…), attacked with AI agents. Every result is checked independently before it is listed: math with the [Lean 4](https://lean-lang.org/) proof assistant, and other fields with reproducible code, data or an external review.

**Author:** Ing. Luis Campozano, MBA ([@luiscampozano](https://github.com/luiscampozano), ORCID [0009-0008-4424-9090](https://orcid.org/0009-0008-4424-9090)). I'm a chemical engineer (ESPOL) with an MBA (UEES), not a professional mathematician. The agents do the search and the formal work. I choose the problems, run the agents and review the results.

## Rules for this catalogue

1. A result is listed as **verified** only after it passes an independent check: a Lean checker for math (for outside projects, their official checker), and reproducible code and data for other fields.
2. Anything not yet checked is marked as unverified.
3. Every entry links to its source, its proof or code, and its verdict.

## Results

| # | Field | Problem | Source | Result | Status | Files | Paper |
|---|-------|---------|--------|--------|--------|-------|-------|
| 1 | Computer science (complexity) | L-meta-24145: an AND/OR/NOT circuit of fan-in two with at most 10 gates that represents a given 5-vertex graph (mask 283549) | [pequalnp.com](https://pequalnp.com), the open attack on P vs NP | A circuit with **9 gates** | ✅ Accepted by the project's Lean checker and merged ([PR #34404](https://github.com/open-goat/pequalnp-proofs/pull/34404), 2026-11-26) | [`results/pequalnp/`](results/pequalnp/) | [EN](papers/pequalnp-L-meta-24145/paper.pdf) · [ES](papers/pequalnp-L-meta-24145/paper.es.pdf) · DOI [10.5281/zenodo.24630581](https://doi.org/10.5281/zenodo.24630581) |
| 2 | Mathematics (number theory) | OEIS A085265: every positive integer except 1 and 13 is a positive squarefree number plus a positive square | [Left to Solve](https://lefttosolve.com/p/oeis-a085265) | Reduction R1: 1 and 13 excluded and 2–12 proved; the rest split into H1 (14 ≤ n < 10⁶, finite check) and H2 (n ≥ 10⁶, sieve) | ✅ Accepted by the Lean kernel, axioms audited, merged and credited ([PR #11207](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/11207), 2026-11-27) | [`results/lefttosolve/`](results/lefttosolve/) | [EN](papers/oeis-a085265-R1/paper.pdf) · [ES](papers/oeis-a085265-R1/paper.es.pdf) · DOI [10.5281/zenodo.24630762](https://doi.org/10.5281/zenodo.24630762) |
| 3 | Chemical engineering (reaction networks) | Which reaction networks in a fully open CSTR can have several steady states? | Own problem, after [Joshi & Shiu (2012)](https://arxiv.org/abs/1108.5238) | Fully open bimolecular networks with three reversible reactions classified: 2 species (151: 81 multistationary, 70 at most one steady state) and 3 species (1,863: 1,022 / 841); two-reaction count corrected to 385 (not 386); 394 atoms listed | ✅ Every claim checked by the Lean kernel (standard axioms only; full rebuild 5 Dec 2026); external review by Gemini Hydrogen, all points addressed | [`problems/cstr-multistationarity/`](problems/cstr-multistationarity/) | [EN](problems/cstr-multistationarity/paper/main.pdf) · [ES](problems/cstr-multistationarity/paper/main_es.pdf) · DOI (latest) [10.5281/zenodo.24885362](https://doi.org/10.5281/zenodo.24885362) · v2 [10.5281/zenodo.24974170](https://doi.org/10.5281/zenodo.24974170) · v1 [10.5281/zenodo.24885363](https://doi.org/10.5281/zenodo.24885363) |
| 4 | Environmental engineering (drinking water) | Do trihalomethane (THM) models transfer from one water utility to another? | Own problem, after [Hogue et al. (2023)](https://doi.org/10.1039/d3ew00308f); data: US EPA DBP ICR | Validated outside the fitting utility on 597 samples / 108 utilities: published equations RMSE 24.5–26.9 µg/L; best recalibrated R² = 0.53; 31–55% of the error is utility-specific. **v2:** general formula + per-plant correction factor; with 3 own samples the error falls 28% (random) / 42% (chronological) on 61 plants | ✅ Reproducible from public EPA data; analysis by Gemini Hydrogen, independent reproduction by Claude; v2 correction by Claude, audited twice by Gemini Hydrogen (CORRECT) | [`problems/thm-transferability/`](problems/thm-transferability/) | [EN](papers/thm-transferability/paper.pdf) · [ES](papers/thm-transferability/paper.es.pdf) · DOI (latest) [10.5281/zenodo.24657300](https://doi.org/10.5281/zenodo.24657300) · v2 [10.5281/zenodo.24767257](https://doi.org/10.5281/zenodo.24767257) · v1 [10.5281/zenodo.24657301](https://doi.org/10.5281/zenodo.24657301) |
| 5 | Environmental engineering (wastewater) | Can an activated sludge tank (IWA models ASM1/ASM3) settle in two different steady states with the same influent, air and sludge age? | Own problem; IWA Activated Sludge Models | 19 uniqueness theorems in Lean 4; proved counterexamples (sterile particulate influent, simultaneous denitrification, full ASM3) all needing implausible conditions; computer-assisted proofs (Arb) of at most one nitrifying state and no nitrification hysteresis for published kinetics and realistic operation at every temperature 10–20 °C | ✅ Lean kernel (standard axioms) + rigorous interval/ball arithmetic with independent coverage verifiers; external review by Gemini Hydrogen (29 correct, 1 doubtful fixed, 0 incorrect) | [`problems/activated-sludge-multistationarity/`](problems/activated-sludge-multistationarity/) | [EN](problems/activated-sludge-multistationarity/paper/Campozano_2026_activated_sludge_multistationarity_EN.pdf) · [ES](problems/activated-sludge-multistationarity/paper/Campozano_2026_lodos_activados_multiestacionariedad_ES.pdf) · DOI [10.5281/zenodo.24962768](https://doi.org/10.5281/zenodo.24962768) |
| 6 | Mechanical / structural engineering (cold-formed steel) | Do the dimensional tolerances of the Ecuadorian standard NTE INEN 1623 protect the distortional buckling strength of cold-formed G sections? | Own problem; NTE INEN 1623:2015, AISI S100 (DSM) | Full catalogue (88 G sections): distortional buckling governs in 69 in compression; the worst accepted tolerance corner cuts strength 8–16% (mean 12.7%), 13–15% in bending; thickness dominates, effects add almost linearly; per-section sensitivity table and lot evaluator | ✅ Finite strip method validated against the AISI DSM Design Guide and 23 tests; independent audit by Gemini Hydrogen (22 claims; all doubtful/incorrect points corrected) | [`problems/cold-formed-distortional-buckling/`](problems/cold-formed-distortional-buckling/) | [EN](papers/pandeo-distorsional-inen1623/Campozano_2026_distortional_buckling_INEN1623_EN.pdf) · [ES](papers/pandeo-distorsional-inen1623/Campozano_2026_pandeo_distorsional_INEN1623_ES.pdf) · DOI [10.5281/zenodo.24990340](https://doi.org/10.5281/zenodo.24990340) |
| 7 | Materials engineering (atmospheric corrosion) | Does the ISO 9223 desk estimate of atmospheric corrosivity work in Ecuador, and does reanalysis climate reproduce the variables it needs? | Own problem; ISO 9223:2012, MICAT network | Steel DRF right at 4 of 6 independent Ecuadorian localities, wrong in both directions (Esmeraldas ×3 under, humid Manabí coast ×1.8–2.9 over); 61% in other MICAT countries, error structural; zinc DRF doubles measured loss; ERA5 +6.5 RH points too wet in the Andes, hourly correction cuts time-of-wetness error to ~8%; away from sea and industry steel is C2 — chlorides and SO2 set the category | ✅ Validated against published measurements (MICAT 1993–94, Puerto López 2016–17, 36 NOAA ISD stations); independent audit by Gemini Hydrogen (9 points; all doubtful points addressed) | [`problems/atmospheric-corrosivity-ecuador/`](problems/atmospheric-corrosivity-ecuador/) | [EN](papers/corrosividad-iso9223-ecuador/Campozano_2026_atmospheric_corrosivity_ISO9223_Ecuador_EN.pdf) · [ES](papers/corrosividad-iso9223-ecuador/Campozano_2026_corrosividad_ISO9223_Ecuador_ES.pdf) · DOI [10.5281/zenodo.25069064](https://doi.org/10.5281/zenodo.25069064) |

## How the work is done

- **Agents:** Claude (Anthropic) and Gemini (Google), run by the author.
- **Search:** SAT solving with [CaDiCaL](https://github.com/arminbiere/cadical). An existence claim is proved by an explicit object. An impossibility claim is proved by an LRAT certificate that Lean checks.
- **Verification:** Lean 4 with Mathlib for math; reproducible code and data for other fields.

## Papers

Each verified result has a short paper in English and Spanish, with a blind audit of its statement: see [`papers/`](papers/).

## Journal

Working notes for each session, in Spanish, are in [`journal/`](journal/).

## Next

- Math: problems from [Left to Solve](https://lefttosolve.com), starting with low-difficulty problems that already have a Lean statement.
- Other fields: open problems close to the author's background (chemical engineering, energy, the Ecuadorian power sector).

## License

Apache License 2.0. Files copied from other projects keep their origin, which is listed in [NOTICE](NOTICE).

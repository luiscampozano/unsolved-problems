# Literature and positioning

Search done on 2026-12-02. "Fully open CSTR" = every species has inflow and outflow (CFSTR in the literature). Links checked on that date.

## What was already known

| Work | Class covered | Result | Method |
|---|---|---|---|
| Joshi & Shiu, *Atoms of multistationarity in chemical reaction networks*, J. Math. Chem. 51 (2013) 153–178, doi:10.1007/s10910-012-0072-0, [arXiv:1108.5238](https://arxiv.org/abs/1108.5238) | Fully open, bimolecular, **two** reversible non-flow reactions | 386 networks, 35 multistationary, 11 atoms | Jacobian criterion, CRN Toolbox (deficiency), explicit witnesses |
| Joshi, *Complete characterization by multistationarity of fully open networks with one non-flow reaction*, Appl. Math. Comput. 219 (2013), [arXiv:1207.6018](https://arxiv.org/abs/1207.6018) | Fully open, **one** non-flow reaction, any stoichiometry | Closed-form criterion (autocatalysis) | Deficiency one theory |
| Joshi & Shiu, *Which small reaction networks are multistationary?*, [arXiv:1603.06441](https://arxiv.org/abs/1603.06441) | One species, or up to two reactions (not only fully open) | Complete answer for these classes | Sign conditions, Descartes |
| Joshi & Shiu, *A survey of methods for deciding whether a reaction network is multistationary*, [arXiv:1412.5257](https://arxiv.org/abs/1412.5257) | Survey | The general question is open; cataloging atoms is posed as a program | — |
| Tang & Xu, *Multistability of small reaction networks*, [arXiv:2008.03846](https://arxiv.org/abs/2008.03846) | Two reactions (irreversible/reversible combinations) | Smallest multistable subsets | Sign condition on the Jacobian determinant |
| Conradi, Feliu, Mincheva & Wiuf, *Identifying parameter regions for multistationarity*, PLoS Comput. Biol. 13 (2017) e1005751, doi:10.1371/journal.pcbi.1005751 | Dissipative networks | Sign of det of the Jacobian at all steady states → uniqueness | Brouwer degree |
| Banaji & Boros, *The smallest bimolecular mass action reaction networks admitting Andronov–Hopf bifurcation*, Nonlinearity 36 (2023) 1398, doi:10.1088/1361-6544/acb0a8 | Three species, four irreversible bimolecular reactions | Full classification for Hopf bifurcation (not multistationarity) | Theory plus computation |
| Yao, Sadeghimanesh & England, *Understanding multistationarity of fully open reaction networks*, [arXiv:2407.01760](https://arxiv.org/abs/2407.01760) (2025) | Fully open; uses the one-reaction and two-reaction classifications above | No new classification; a dataset and a graph neural network (72% accuracy) | Inheritance, CAD (ran out of memory), feedback loops |
| Peng, *Bistability with equal and independent removal in small bimolecular networks*, [arXiv:2610.32739](https://arxiv.org/abs/2610.32739) (Oct 2026) | **Two** species, up to three internal **directed** reactions, inflow and linear removal | 681 representatives, 27 bistable | Symbolic sign tests, resultants, flux cones, rational-arithmetic checker (Codex-assisted) |
| Pantea & Voitiuk, *Classification of multistationarity for mass action networks with one-dimensional stoichiometric subspace*, [arXiv:2208.06310](https://arxiv.org/abs/2208.06310) | Networks with one-dimensional stoichiometric subspace (one irreversible + one reversible, or two reversible reactions) | Nondegenerate multistationarity characterized | Sign conditions |
| Jiao, Tang & Zeng, *Multistability of small zero-one reaction networks*, J. Math. Biol. 91 (2025) 82, doi:10.1007/s00285-025-02306-w | Zero-one networks (stoichiometric coefficients 0 or 1) | Smallest multistable ones have 3 species and 5–6 reactions | Real algebraic geometry |
| Tang, Wang & Zhang, *Degeneracy of two-dimensional zero-one reaction networks with up to three species*, J. Syst. Sci. Complex. 39 (2026) 1881–1900, doi:10.1007/s11424-026-5441-z | Two-dimensional zero-one networks, up to 3 species | Degeneracy | Symbolic computation |
| Chen & Huang, *Ripple: an open, AI-formalized Lean 4 framework for computing with CRNs*, [arXiv:2607.13531](https://arxiv.org/abs/2607.13531) | CRN computation (not steady states) | Lean 4 formalization | Lean |

## What this repository adds

1. **Three reversible bimolecular reactions on three species, fully open: complete classification** (1,863 networks: 1,022 multistationary, 841 with at most one positive steady state). We found no earlier classification of this class; the most recent related work (Yao–Sadeghimanesh–England 2025) still relies on the one- and two-reaction catalogs, and Peng (2026) treats two species only.
2. **Every claim checked by the Lean 4 kernel** (standard axioms only): explicit witnesses for each multistationary network, and uniqueness proofs for all 841 unique networks (Craciun–Feinberg injectivity formalized; sign-case certificates; and, for the five hardest networks, the reduction below). As far as we found, multistationarity results for reaction networks have not been machine-checked before; earlier formal work on CRNs in Lean concerns computation (Ripple) or other chemistry (Langmuir/BET).
3. **A Lean-checkable form of the determinant-sign method.** Conradi et al. obtain uniqueness from the sign of det(−J) at all steady states via Brouwer degree, which is not available in Mathlib. Here the steady states are reduced to the zeros of one real function along a curve (explicit roots, or the implicit function theorem through `CSTR.implicit_hasDerivAt`), and an exact Positivstellensatz-type certificate for det(−J) > 0 at steady states gives a fixed sign of the slope at every zero (`CSTR.one_crossing`). This closed the 5 networks (1148, 1275, 1547, 1550, 1568) where certificate search on sign cases failed.
4. **Reproduction of Joshi & Shiu (2013)** with one correction: 385 bimolecular reversible two-reaction networks, not 386 (the extra network in the (2,1,1,1,1,1) partition does not exist), with all 35 multistationary networks and all 243 injective ones in Lean.

## Still to check before submission

- A second web search (2 Dec 2026, theses and journals outside arXiv) found no classification of fully open networks with three reversible bimolecular reactions on three species; the closest recent work treats zero-one networks, one-dimensional stoichiometric subspaces or two species. Google Scholar itself was not queried directly.
- The count convention was confirmed by the outside review (Gemini, `review/gemini_review_cstr.md`): 385 two-reaction networks.
- Contact the authors (Joshi, Shiu) about the 386th network before publishing the correction.

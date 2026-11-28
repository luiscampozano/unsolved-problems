# Multiple steady states in fully open CSTRs

**Question.** Which networks of chemical reactions, run with mass-action kinetics in a continuous-flow stirred-tank reactor (CSTR) where every species flows in and out, can have more than one positive steady state? This is the classical ignition/extinction question of reactor engineering, and there is no complete answer ([Joshi & Shiu, survey](https://arxiv.org/abs/1412.5257)).

**Author:** Ing. Luis Campozano, MBA ([@luiscampozano](https://github.com/luiscampozano)), with Claude (Anthropic) as the agent.

## Plan

| Phase | Goal | Status |
|---|---|---|
| 0 | Repo, Python and Lean set up | ✅ done |
| 1 | Reproduce the catalog of bimolecular reversible two-reaction networks of [Joshi & Shiu (2012)](https://arxiv.org/abs/1108.5238): 386 networks, 35 multistationary | ✅ reproduced (385 found, see below) |
| 2 | Prove each of the 35 multistationary networks in Lean | ✅ 35/35 proved |
| 3 | Formalize the injectivity (Jacobian) criterion of Craciun and Feinberg in Lean, to settle the negative cases | open |
| 4 | Three-reaction networks: literature check, enumeration, certificates | open |
| 5 | Write-up | open |

## Results so far

| Class | This repo | Joshi & Shiu | How it is checked |
|---|---|---|---|
| Networks enumerated | 385 | 386 | `scripts/enumerate.py`; per total molecularity 12, 41, 107, 123, 102 against 12, 41, 107, 124, 102 |
| Pass the Jacobian criterion (at most one steady state) | 243 | 244 | exact symbolic expansion of det(−J) with SymPy (`scripts/classify.py`); not yet in Lean |
| Multistationary | **35** | 35 | **Lean**: explicit witness per network (`lean/CSTR/Catalog2.lean`), list in [`catalog/multistationary.md`](catalog/multistationary.md) |
| Settled in the paper by deficiency theory (not multistationary) | 107 left undecided here | 107 | no witness found in about 1,900 random rational trials each; not yet proved here |

**Open discrepancy:** one network of total molecularity 7 is in the paper's count but not in ours. By the totals it must be one of the networks that pass the Jacobian criterion. Finding it is the first step of phase 3.

## How a result is verified

- **Multistationary** = Lean theorem `CSTR.Multistationary n rx`: there exist positive rate constants (reactions, inflows, outflows) and two different positive concentration vectors that are both steady states of the mass-action vector field. The witness is exact rational arithmetic, checked by the Lean kernel (`decide +kernel`, no `native_decide`); every theorem depends only on `propext`, `Classical.choice`, `Quot.sound`.
- **Nondegenerate**: the Jacobian determinant at both steady states is nonzero, computed in exact rationals (stored in `catalog/classification.json`, fields `detJx`, `detJy`). Not yet in Lean.
- **Witness trick:** pick the two steady states first; the rate constants then enter linearly, so an exact rational solution comes from a nullspace over ℚ.

## Files

- `scripts/enumerate.py` — the 385 networks → `catalog/networks.json`
- `scripts/classify.py`, `scripts/retry_undecided.py` — Jacobian criterion and witness search → `catalog/classification.json`
- `scripts/gen_lean.py` — writes the Lean files from the catalog
- `lean/` — Lake project (Lean v4.33.1, Mathlib pinned): `CSTR/Basic.lean` (definitions), `CSTR/Catalog2.lean` (35 theorems). Build: `cd lean && lake exe cache get && lake build`.

## References

- B. Joshi, A. Shiu, *Atoms of multistationarity in chemical reaction networks*, J. Math. Chem. 51 (2013). [arXiv:1108.5238](https://arxiv.org/abs/1108.5238)
- B. Joshi, A. Shiu, *A survey of methods for deciding whether a reaction network is multistationary* (2015). [arXiv:1412.5257](https://arxiv.org/abs/1412.5257)
- G. Craciun, M. Feinberg, *Multiple equilibria in complex chemical reaction networks I: the injectivity property*, SIAM J. Appl. Math. 65 (2005).

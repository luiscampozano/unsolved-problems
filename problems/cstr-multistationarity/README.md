# Multiple steady states in fully open CSTRs

**Question.** Which networks of chemical reactions, run with mass-action kinetics in a continuous-flow stirred-tank reactor (CSTR) where every species flows in and out, can have more than one positive steady state? This is the classical ignition/extinction question of reactor engineering, and there is no complete answer ([Joshi & Shiu, survey](https://arxiv.org/abs/1412.5257)).

**Author:** Ing. Luis Campozano, MBA ([@luiscampozano](https://github.com/luiscampozano)), with Claude (Anthropic) as the agent.

**Paper:** Campozano, L. (2026). *Multistationarity of fully open bimolecular networks with three reversible reactions, classified and verified in Lean 4* (English and Spanish). Zenodo. [doi:10.5281/zenodo.24974170](https://doi.org/10.5281/zenodo.24974170) (v2; v1: [10.5281/zenodo.24885363](https://doi.org/10.5281/zenodo.24885363)). Continued in [`cstr-four-reactions-two-species/`](../cstr-four-reactions-two-species/): the two-species case, complete

## Plan

| Phase | Goal | Status |
|---|---|---|
| 0 | Repo, Python and Lean set up | ✅ done |
| 1 | Reproduce the catalog of bimolecular reversible two-reaction networks of [Joshi & Shiu (2012)](https://arxiv.org/abs/1108.5238): 386 networks, 35 multistationary | ✅ reproduced (385 found, see below) |
| 2 | Prove each of the 35 multistationary networks in Lean | ✅ 35/35 |
| 3 | Formalize the injectivity criterion of Craciun and Feinberg in Lean and settle the negative cases | ✅ general theorem proved; applied to all 243 injective two-reaction networks (id 384 by splitting into two 4-species blocks); the other 107 unique, first by Z3 and then all in Lean (certificates, see "Status of the Lean proofs") |
| 4 | Three-reaction networks on two and three species | ✅ two species complete (151 networks); three species: all 1,863 decided, every one in Lean; 394 atoms, multistationarity and minimality both in Lean |
| 5 | Write-up and outside review | literature in `LITERATURE.md`; outside review by Gemini Hydrogen done and answered (`review/`); paper drafted (`paper/main.tex`, `paper/main.pdf`, Zenodo metadata in `paper/zenodo.json`); **final full Lean rebuild done 5 Dec 2026: `Build completed successfully (10102 jobs)`, 0 errors, 0 sorry** |

## Results

All counts are networks up to relabeling of species. "Lean" means a theorem checked by the Lean kernel, depending only on `propext`, `Classical.choice`, `Quot.sound`.

### Two reactions (all species counts): reproduction of Joshi & Shiu

| Class | This repo | Joshi & Shiu | Verified by |
|---|---|---|---|
| Networks | 385 | 386 | `scripts/enumerate.py` |
| At most one steady state (injective) | 243 | 244 | **Lean** for all 243 (`Unique2*.lean`; id 384, 8 species, two decoupled reactions, in `Unique384.lean` by splitting into two 4-species blocks) |
| Multistationary | **35** | 35 | **Lean**, explicit witness each (`Catalog2.lean`) |
| Not injective, at most one steady state (deficiency theory in the paper) | 107 | 107 | **Lean** for all 107 (certificates; see "Status of the Lean proofs") |


**The 386th network does not exist.** Comparing counts by total-molecularity partition with Table 2 of Joshi & Shiu, all partitions agree except (2,1,1,1,1,1) at m = 7, where the paper lists 7 networks and we find 6. An exhaustive enumeration of that partition, allowing even trivial, repeated and flow reactions, gives exactly these 6: `A ⇄ A+B ; C+D ⇄ E+F`, `A ⇄ 2B ; C+D ⇄ E+F`, `A ⇄ B+C ; A+D ⇄ E+F`, `A ⇄ B+C ; B+D ⇄ E+F`, `A ⇄ B+C ; 2D ⇄ E+F`, `A ⇄ B+C ; D+E ⇄ D+F`. So the true total is **385** (the paper most likely counted one network twice); since all parts of that partition are ≤ 2, these networks pass the Jacobian criterion, which also explains our 243 injective versus the paper's 244. The per-partition counts also show that the paper's totals include decoupled networks (networks whose two reactions share no species), although its Algorithm 6.4 says they are removed; 385 is therefore the total *including* decoupled networks, as in the paper's Table 2. Of the 6 networks in the disputed partition, 4 are decoupled.

**The 107 networks the paper settles with the CRN Toolbox** have at most one positive steady state by Z3 (`catalog/z3_r2.json`; 104 with the basic encoding, 3 with the auxiliary-variable encoding of `scripts/z3_aux.py`), in agreement with the paper. 7 of them are also covered by Feinberg's Deficiency One Theorem (`scripts/deficiency.py`).
### Three reactions on two species (new)

| Class | Count | Verified by |
|---|---|---|
| Networks | 151 | `scripts/enumerate_r.py` |
| At most one steady state | 13 | **Lean** (`Unique3Two.lean`) |
| Multistationary, inherited from a two-reaction network | 77 | **Lean** witness each (`Catalog3Two.lean`) |
| Multistationary, **not** inherited from any smaller reversible network | **4** | **Lean** witness each (`Catalog3Two.lean`, marked "New") |
| At most one steady state, not injective | 57 | **Lean** (`Cert2_1..8.lean`; first decided by Z3, see below) |

The four: `A ⇄ 2A ; A ⇄ B ; 2A ⇄ A + B` · `A ⇄ 2A ; A ⇄ B ; 2A ⇄ 2B` · `A ⇄ 2A ; A ⇄ B ; A + B ⇄ 2B` · `A ⇄ 2A ; A ⇄ A + B ; A + B ⇄ B`. Their one-species restrictions are reversible and bimolecular, so each has a unique steady state; none of their two-reaction subnetworks is in the multistationary list. In each witness both steady states are nondegenerate.

Minimal multistationary sub-CFSTRs (`scripts/minimal_subcfstr.py`: every subset of the six directed reactions, Jacobian criterion and witness search; no subset of one or two directed reactions is multistationary). These irreversible three-reaction networks are the atom candidates:

| Network | Minimal multistationary sub-CFSTR found |
|---|---|
| `A ⇄ 2A ; A ⇄ B ; 2A ⇄ A + B` | `A → 2A ; A → B ; A + B → 2A` |
| `A ⇄ 2A ; A ⇄ B ; 2A ⇄ 2B` | `A → 2A ; A → B ; 2B → 2A` |
| `A ⇄ 2A ; A ⇄ B ; A + B ⇄ 2B` | `A → 2A ; A → B ; 2B → A + B` |
| `A ⇄ 2A ; A ⇄ A + B ; A + B ⇄ B` | `A → 2A ; A + B → A ; A + B → B` |

A wider witness search (2,000 more trials each, concentrations from 1/1000 to 1000) found no witness among the 57 undecided two-species networks; all 57 were later proved unique (below).

### Three reactions on three species (new)

| Class | Count | Verified by |
|---|---|---|
| Networks | 1,863 | `scripts/enumerate_r.py` |
| At most one steady state | 279 | **Lean** (`Unique3Three.lean`) |
| Multistationary, inherited from a smaller network in the catalogs above | 758 | **Lean** witness each (`Catalog3Three1..7.lean`, `Catalog3ThreeExtra.lean`, `Catalog3ThreeZ3.lean`, and `Catalog3ThreeLast.lean` for 911 and 1103) |
| Multistationary, not inherited from any smaller reversible network in the catalogs | **261** | **Lean** witness each |
| Undecided after the Jacobian criterion and witnesses | 565 | all decided later: 3 multistationary, 562 unique (see below) |

"Not inherited" is relative to the reversible catalogs here: Joshi & Shiu's atoms also use irreversible subnetworks, so these 261 were candidates; the complete list of atoms is under "Complete list of atoms (step 4.9)".

### Minimal cores (step 4.4)

For each non-inherited network we searched the subsets of its directed reactions, smallest first, for a multistationary sub-CFSTR (`scripts/minimal_subcfstr.py`; species are not removed).

- **Two species:** the 4 new networks reduce to 4 irreversible three-reaction cores, all certified in Lean (`Cores.lean`):
  `A → 2A ; A → B ; A + B → 2A` · `A → 2A ; A → B ; 2B → 2A` · `A → 2A ; A → B ; 2B → A + B` · `A → 2A ; A + B → A ; A + B → B`.
- **Three species:** the 261 networks yield **350 distinct minimal cores** up to relabelling of species (137 with 3 directed reactions, 175 with 4, 38 with 5); 9 networks have no proper multistationary sub-CFSTR. **All 350 cores are certified in Lean** (`Cores3.lean`, `Cores3R4.lean`, `Cores3R5.lean`; list in `catalog/cores_r3_n3.json`).
- No core needs fewer than 3 directed reactions, consistent with the two-reaction classification.

### Atoms: removing species (step 4.4b)

Removing a species from a core gives an embedded network; if that one were multistationary, the core would inherit and would not be an atom. It is enough to remove one species at a time (`scripts/atoms_species.py`).

- **Two-species cores (4):** removing either species leaves a one-species network whose steady-state equation is `c0 + c1 x + c2 x² = 0` with `c0 > 0` and `c2 ≤ 0`, which has exactly one positive root. So none of the 4 inherits from a smaller network by removing species.
- **Three-species cores (350):** for every core and every species, the embedded two-species network gave no witness (exact search plus the det-sign search below). The detector was checked on cores built to inherit, and it finds them.
- Together with the reaction-minimality above, the **354 cores are atom candidates**: certified multistationary in Lean, with no smaller multistationary network found by removing reactions or species. "Candidate" because the absence of smaller witnesses is a search result, not a proof.

### Nondegenerate multistationarity in Lean (step 2.3)

`CSTR/Nondeg.lean` defines the Jacobian of the fully open field exactly over ℚ and its determinant (cofactor expansion), and `NondegMultistationary`: two different positive steady states with invertible Jacobian at both, the standard notion. Checked against the Python determinants. Proved for the 35 two-reaction networks, the 81 two-species three-reaction networks, the 3 new Z3 networks and their cores, the 9 inheritance-only witnesses, the 4 two-species cores **all 272 atoms** and **all 1,008 three-species catalog witnesses** (`Nondeg*.lean`): every multistationary network in this project is nondegenerately multistationary, proved in Lean. Three atom witnesses had a degenerate second steady state (det J = 0) and were replaced by nondegenerate ones.

### Atoms decided by Z3 (step 4.4c)

Sampling can miss small multistationary regions (see below), so the minimality checks were redone with Z3 (`scripts/z3_atoms.py`, `scripts/z3_atom_closure.py`): a network is an **atom** if it is multistationary and every network obtained by deleting one directed reaction or one species is monostationary (Z3 *unsat*; one deletion at a time suffices because multistationarity is inherited upward).

- Of the 357 cores found by sampling (4 + 350 + 3 from the Z3 networks), **156 are atoms** and **201 are not**: each of the 201 contains a smaller multistationary sub-network that sampling missed. All 201 sub-networks were confirmed with an exact rational witness (`catalog/nonatoms_witnesses.json`).
- Reducing those 201 down to atoms gives the closed list: **272 atoms** (`catalog/atoms_z3.json`): 4 on two species with 3 reactions, 247 on three species with 3 reactions, 21 on three species with 4 reactions. Every one is **certified multistationary in Lean** (`Atoms1.lean`, `Atoms2.lean`); minimality rests on Z3.
- This supersedes the "354 atom candidates" above, which over-counted.
- **Scope (superseded by step 4.9 below).** The search started from the networks that are *not* multistationary by inheritance (261 + 3 on three species, 4 on two). Networks that do inherit (758 on three species) were not searched, and one of them could contain a minimal multistationary sub-network absent from this list. So the 272 are atoms (multistationary, Lean; minimal, Z3), but *completeness* of the list is not claimed. Also, the closure reduces by deleting reactions; deletion of species is only checked, not used to reduce (no case arose).
- None of the open networks contains any of the 272 atoms.

### The undecided networks (step 4.5)

`scripts/detsign_search.py` samples steady states directly (choose x, k, d; the inflow u is then forced and the sample is kept when u > 0) and looks for one where det(−J) < 0, the signature of multistationarity, then hunts a second steady state and makes it exact.

- 20,000 samples per network: no steady state with det(−J) < 0 was found in the 622 undecided networks (57 on two species, 565 on three). **This turned out to be wrong for 3 of them** (see Z3 below): the region of parameters where they are multistationary is too small for random sampling. The search found exact witnesses for 9 of the 11 networks that were multistationary only by inheritance (and none outside them) (`Catalog3ThreeExtra.lean`), as a check that it works.
- Exact partial result (`scripts/steady_det.py`): substituting the steady-state relation `d_i = (u_i + (S r)_i)/x_i` into det(−J) gives a polynomial with **only positive coefficients for 73 of the 622** (14 two-species, 59 three-species). For those, det(−J) > 0 at every positive steady state, for all parameters. Uniqueness then follows by degree theory when trajectories stay bounded; that step is not formalized and boundedness is not automatic for networks like `A → 2A`.
- **Exact proofs of uniqueness for 27 of the 57 two-species undecided networks** (`scripts/descartes2.py`, `scripts/concave2.py`, results in `catalog/descartes_r3_n2.json`): any positive steady state has its coordinates among the positive roots of the resultants Res(f1, f2); Descartes' rule of signs, applied for every possible sign of the coefficients whose sign depends on the parameters, leaves at most one positive root (25 networks, after factoring the resultants and, when only one coordinate is pinned, using one of the equations for the other); for 2 more, each species enters the other's equation linearly and a convex curve meets a concave one at most once. These are exact computer-algebra proofs (sympy), not yet Lean. Control: the same tests reject all 81 known multistationary two-species networks (0 false proofs).
- **All 57 two-species undecided networks have at most one positive steady state, by a complete decision procedure** (`scripts/z3_unique2.py`). The question "are there two distinct positive steady states for some positive parameters?" is a sentence of nonlinear real arithmetic; after exact symmetry reductions (fix the first steady state at (1, …, 1) by scaling each species, fix d₀ = 1 by scaling time, split x ≠ y lexicographically) Z3's nlsat answers *unsat* for every case of every network, in under a second each. Controls: the same query answers *sat* for all 81 known multistationary two-species networks, and agrees with the 27 exact proofs above. Cross-check with an independent solver (cvc5, same encoding): cvc5 confirms *unique* for 42 of the 57 and times out on 15 (40 s cap), with no disagreement (`catalog/cvc5_r3_n2.json`).
- **So the bimolecular reversible fully open networks with three reactions on two species are completely classified**: 13 injective + 57 decided = 70 with at most one steady state, 81 multistationary (Lean witnesses). The 81 are proved in Lean; the uniqueness side rests on Lean (13), exact computer algebra (27) and SMT decision procedures (all 57). Not yet a Lean proof.
- **Three species (`catalog/z3_r3_n3.json`):** a sharper encoding (`scripts/z3_unique3.py`) eliminates inflows and outflows exactly and splits by the sign of each yᵢ − 1; it passes the same controls (81/81 multistationary, 57/57 unique on two species). Result on the 565 non-inherited undecided networks:
  - **557 unique** (unsat in every case; 5 of them with the auxiliary-variable encoding `scripts/z3_aux.py`, which adds variables for the Nᵢ and the conservation identities of the reactions; for id 932 the last case was decided by Yices, an independent MCSAT solver, `scripts/yices_case.py`);
  - **3 multistationary and not inherited**, missed by all sampling: ids 724 (`A ⇄ A+B ; A ⇄ B ; A ⇄ 2C`), 772 (`A ⇄ A+B ; A ⇄ C ; 2B ⇄ 2C`), 845 (`A ⇄ A+B ; A ⇄ 2C ; B ⇄ C`). Z3's models were checked exactly in rationals and turned into Lean witnesses (`Catalog3ThreeZ3.lean`), each with det J of opposite signs at the two steady states;
  - **The 5 hardest (323, 657, 933, 1550, 1568) are unique too** (`scripts/flux_combo.py`, `catalog/flux_results.json`). Their last sign case is degenerate in the rate-constant variables: near the equilibrium curve of a reversible pair its two constants nearly cancel, which stalls every solver. The fix is an exact change of variables: replace the pair's constants by its net fluxes φ = J(x), ψ = J(y); positivity of the constants becomes ψ − φ y^b > 0, ψ − φ y^a > 0 (or both < 0, or ψ = φ y^b) according to the sign of g = y^a − y^b. ψ and then φ are eliminated exactly by Fourier–Motzkin (their coefficients are constants or monomials in y with signs decided from the case, splitting when needed), and every leaf is decided by Yices. Leaves left open by one pair are decided by the formulation of another pair restricted to the same region of y (each formulation is exact on any region). Checks: every unsat leaf re-run in Z3 (43 agree, 1 unknown, 0 disagree); negative controls: on the multistationary networks 724, 772, 845 the same procedure leaves open exactly the sign case of their two steady states.
  - The 11 networks multistationary only by inheritance all come out *sat*, as they must.
- Status: **both families completely classified.** Three species: 1,022 multistationary, 841 with at most one positive steady state (279 Lean, 562 decision procedures, and these 562 are also proved in Lean), 0 open.

**On "unique".** Throughout, "unique"/"monostationary" means **at most one** positive steady state: all uniqueness arguments here (injectivity, Descartes, decision procedures) show that two distinct positive steady states cannot coexist. Existence of a steady state is *not* claimed: in fully open networks with autocatalysis (e.g. `A → 2A`) there may be none for some parameters.

### Certificates instead of solvers (step 4.8)

To remove the dependence on SMT solvers for the "at most one steady state" claims, every sign case is now closed by an explicit, exactly checkable **certificate of infeasibility** (`scripts/cert_k.py`, `cert_flux.py`, `cert_fluxm.py`, driver `cert_driver.py`, fillers `cert_fill2.py`):

- With y = z·x (z_i = y_i/x_i) and kp_r = k_r x^{a_r}, the steady-state equations give exactly N_i(z,kp) = d_i x_i (z_i − 1) and U_i(z,kp) = u_i (z_i − 1), so in a sign case p the rows p_i N_i and p_i U_i are > 0; they are linear in kp.
- A certificate is a polynomial identity Σ c · m(z) · row + Σ e · m(z) · kp_r (+ multiples of equalities) ≡ 0 with rational c, e ≥ 0 and some row coefficient > 0, where the multipliers m(z) are products of positive quantities (z_i, p_i(z_i − 1)). Every term is > 0 (or = 0), so the case is impossible. Found by linear programming, then made exact over ℚ and checked by exact polynomial arithmetic.
- Where this fails, the case is first split, exactly, by the sign of a polynomial: the equilibrium difference g = z^a − z^b of a reversible pair, with the pair's constants replaced by its net fluxes (`flux`, `fluxm`), or a difference of complex monomials such as z_B − z_A (`split`). The splitting polynomial (times its sign) becomes a positive multiplier, and its zero set is handled with free multiples.

**Two species: all in Lean.** The certificates for the 57 two-species networks (228 sign cases; 182 direct, 46 after a split) are turned into Lean proofs (`scripts/lean_certs2.py` → `lean/CSTR/Cert2_1..8.lean`). Each theorem `atmostone_ID` says: for all positive rate constants, inflows and outflows, two positive steady states x, y of `CSTR.Inj.field` are equal. The proof derives the rows from the equations by `linear_combination`, builds each certificate term with `mul_pos`/`mul_eq_zero_of_right`, and closes with `linarith`; the cases with the inequality reversed follow by swapping x and y. All 57 compile with only `propext`, `Classical.choice`, `Quot.sound`. **So the classification of the 151 two-species three-reaction networks is now entirely proved in Lean** (81 multistationary, nondegenerate; 13 by the injectivity theorem; 57 by certificates).

**Full check of the whole Lean development (30 Nov).** Every module imported by `lean/CSTR.lean` was rebuilt on GitHub Actions and the axioms of every theorem were printed (`scripts/check_all.py`, workflows `cstr-full-check*.yml`, summaries in `catalog/full_check/`). About 24,000 theorems were checked in three passes, with **0 problems**: no build errors and no axiom beyond propext, Classical.choice and Quot.sound.

**Three species and two-reaction networks: certificates and Lean (status 29 Nov, 15:00).** The generator is generic in the number of species (`scripts/lean_certs.py`, field `CSTR.F.field` in `lean/CSTR/Field.lean`, equal by `rfl` to `CSTR.Inj.field`, see `Bridge.lean`). Work was spread over parallel cloud workers. Each pushed to its own branch only the Lean files that compiled with no errors and only the standard axioms; those are merged into `lean/CSTR/`, and each worker's `catalog/lean_report_*.txt` lists the ids.
- 3 species: **all 562** networks with at most one steady state are proved in Lean. 557 by certificates (1551 on the Oracle VM, module `KKOR_1551`; 15 of them on GitHub Actions runners with 16 GB: `.github/workflows/cstr-chains.yml`, `cstr-chains-2.yml`, modules `KKGH_*`, `KKGI_*`, `KKGX_1842`). For the other 5 (1148, 1275, 1547, 1550, 1568) the certificate searches (kk2 up to degree 4, chains of splits with degree 2–4 multipliers, up to 60 splits and ~6 h per network, candidate orders forward and reversed) did not close the case "all three concentrations decrease"; they are proved by a reduction to one variable, described below, which covers all sign cases at once.
- **Network 1275 by a different argument** (A ⇌ A+B, 2A ⇌ B, A+B ⇌ 2C; modules `Hand1275*`, `HandTop`, scripts in `scripts/hand1275/`). Two constant combinations of the balances give B and C as rational functions of A, so the steady states are the admissible zeros of a degree-6 polynomial P(A). The admissible values of A form an interval. At every positive steady state det(−J) > 0: after eliminating k₀, d₀ and k₄ with the balances, (d₂ + 4k₅z)·det(−J) is a nonnegative combination of positive terms (exact LP certificate). By the implicit-function identity P′·den − 2k₁P = 2d₂·den²·det(−J), the slope of P is positive at every admissible zero, so P crosses zero only once (`CSTR.one_crossing`, a continuity argument). This proves uniqueness for every sign pattern at once: `CSTR.Hand1275.atmostone_1275`, axioms `propext`, `Classical.choice`, `Quot.sound`.
- **Network 1550 by the same idea** (A ⇌ 2B, 2A ⇌ C, A+C ⇌ B; modules `Hand1550*`, scripts in `scripts/hand1550/`). `fC = 0` gives C as a rational function of A and B, and (d₂+k₃+k₄A)·fB + k₄A·fC = 0 is a quadratic qa·B² + qb·B = qc with qa, qb, qc > 0 for every A > 0, so B is its positive root. The steady states are the zeros of Ψ(A) = fA(A, B(A), C(A)); the derivatives of B and C are obtained by differentiating the two defining relations (uniqueness of the derivative), and Ψ′·(2qa·B + qb) = −det(−J) on the curve. At a steady state x·z·det(−J) is a positive combination of the inflows (exact LP certificate), so Ψ crosses zero only once: `CSTR.Hand1550.atmostone_1550`, standard axioms only.
- **Network 1547** (A ⇌ 2B, 2A ⇌ B, A+B ⇌ 2C; modules `Hand1547*`, scripts in `scripts/hand1547/`). fA − fB = 0 is 3k₁B² + (d₁+3k₃)B = h(A) with h increasing, and fC = 0 is 2k₅C² + d₂C = u₂ + 2k₄AB; B and C are the positive roots, and the steady states are the zeros of Ψ = fA + fC/2 where h(A) > 0, an interval. On the curve Ψ′·(6k₁B + d₁ + 3k₃)(4k₅C + d₂) = −det(−J); after eliminating d₀, k₀, k₄ with the balances, (d₂ + 4k₅z)·det(−J) is a positive combination (exact certificate, found on the Oracle VM). `CSTR.Hand1547.atmostone_1547`, standard axioms only.
- **Network 1568** (A ⇌ 2B, 2A ⇌ C, B ⇌ 2C; modules `Hand1568*`, `HandImplicit`, scripts in `scripts/hand1568/`). Here B has no closed form along the curve (it solves a quartic), so the reduction uses the implicit function theorem: `CSTR.implicit_hasDerivAt` (built on Mathlib's `implicitFunctionOfBivariate`) gives the derivative of a function defined only as the unique positive root. C is the positive root of fC = 0, and F(A, B) = fB(A, B, C(A, B)) has exactly one positive zero B = Yr(A) for each A > 0 (existence by the intermediate value theorem, uniqueness by an algebraic argument). On the curve Ψ′·D = −det(−J) with D = ∂(fB, fC)/∂(B, C) > 0, and det(−J) > 0 at every steady state (exact certificate after eliminating d₀, d₁, k₄). `CSTR.Hand1568.atmostone_1568`, standard axioms only.
- **Network 1148** (A ⇌ 2A, 2A ⇌ B+C, 2B ⇌ 2C; modules `Hand1148*`, scripts in `scripts/hand1148/`). With B as the parameter: fB − fC = 0 gives C as the positive root of 4k₅C² + d₂C = 4k₄B² + d₁B + u₂ − u₁, and fB + fC = 0 gives 2k₂A² = d₁B + d₂C + 2k₃BC − u₁ − u₂; both right-hand sides increase with B, so the admissible B form an interval. On the curve Ψ′·4k₂A(d₂ + 8k₅C) = −2·det(−J). All negative terms of det(−J) carry the autocatalytic constant k₀; det(−J) > 0 is proved by splitting on the signs of the net flux k₂A² − k₃BC of 2A ⇌ B+C, of k₃W − P (two blocks of the determinant) and of 2k₄B² − 2k₅C², with an exact certificate in each of the 5 cases. `CSTR.Hand1148.atmostone_1148`, standard axioms only.
- Two-reaction networks (Joshi–Shiu catalog): **all 107** in Lean (352 via `KKGR_352`, 342 via `KKGQ_342`, a chain of 6 splits found on GitHub Actions), including network 368 (6 species), split into 24 modules with `scripts/lean_split.py`. Networks 342 and 352 (5 species) each lack one case.
- **Certificates with rate-constant multipliers** (`scripts/cert_kk.py`; fast version `scripts/cert_kk2.py`, sparse LP solved by interior point). For the "all decrease" case the hand proof eliminates species and uses concavity, which divides by rate constants. Multipliers with up to two rate constants capture part of this and closed 13 networks: 823, 825, 1265, 1266, 1268, 1283, 1297, 1313, 1314, 1330, 1541, 1542, 1862.
- **Chains of splits** (`scripts/cert_chain_kk.py`, `scripts/chain_pipeline.sh`). A chain of sign splits gives each cell its own kk certificate; the cell h ≤ 0 enters as a non-strict generator, and splits whose sign the pattern already fixes are skipped. In Lean each cell is a lemma over plain reals (z and abstract rate constants K), the chain is another such lemma, and the case converts each row only once. Every lemma is its own module, built one at a time (`scripts/lean_split.py`). This closed 1281, 1026, 1287, 1280, 1273, 1331 and 967. For 799, 1272, 1294 and 1552 a chain exists (`catalog/chain_KK*_<id>.json`), but one cell lemma still exceeds 6 GB of memory; the next step is to ask the LP for smaller certificates. The other remaining networks have no chain yet.
- **Tree certificates** (`scripts/cert_tree.py`): when one sign split is not enough, the case is split recursively by the signs of several monomial differences (z_A − z_B z_C, z_A z_C − 1, …), up to depth 3. Every leaf is an ordinary certificate, and the cells cover the case exactly (each split has the three branches <, =, >). `lean_certs.py` emits the same tree as nested `rcases lt_trichotomy`. First test: network 27 of the undecided atom sub-networks (15 leaves) compiles in 3.5 min with standard axioms.

### Complete list of atoms (step 4.9)

`scripts/atoms_complete.py` searches **all** 1,138 multistationary networks of the catalogs (35 two-reaction, 81 two-species, 1,022 three-species), not only the non-inherited ones, for minimal multistationary sub-networks (deleting directed reactions or species), with shared memoisation (`catalog/atoms_memo.json`). Result (`catalog/atoms_complete.json`): **394 atoms** (347 on three species with 3 directed reactions, 25 with 4, 5 with 5; 8 on two species with 2 and 8 with 3 directed reactions; 1 on three species with 2). All 272 atoms listed before are among them; **122 are new**, confirming Gemini's point that the earlier list was incomplete.
- Every atom is multistationary, proved in Lean with a nondegenerate witness for all 394 (`AtomsAll1..3`, `NondegAtomsAll1..3`), and minimal: every one-reaction and one-species deletion is unique by Z3 (minimality also proved in Lean, below).
- **The 57 sub-networks the search left undecided (29 Nov).** All 57 have exact certificates in every sign case except 7 cases, and none of them is multistationary as far as checked: 46 by the standard certificates, the rest by flux certificates (`atoms_certify.py`) and, for the hardest 11 cases, by the two-pair flux procedure (Fourier–Motzkin + Yices, `atoms_flux_decide.py`: 8 unsat) or by tree certificates (`cert_tree.py`: 4 so far). A numerical search (200,000 random points in the sign region, each an LP in the rate constants) found no witness in the 3 cases the solvers could not decide; all 3 now have tree certificates. **all 57 are proved in Lean** (`lean/CSTR/AtomsUnd_*.lean`, `KKGU_*`, `KKGV_25`).
- **Minimality of the atoms.** Deleting one directed reaction or one species of the 394 atoms gives only **811 distinct sub-networks** (13 on one species, 465 on two, 333 on three; `catalog/atoms_deletions_class.json`, irreversible reactions under the key `directed`). All are unique by the solvers, and **all 811 are proved in Lean** (`Del2S_*`, `Del23_*`, `KKDel_*`, `KKGD_*`): the minimality of every atom is formally verified. An earlier run stored these irreversible reactions where the scripts read reversible pairs, which would have proved the wrong statement; it was caught before merging, `classify.directed` now honours `directed`, and the earlier branches `cstr-del-small`, `cstr-del-3` are discarded.
- **Cross-check with Joshi & Shiu (2013).** Exactly **11** of the 394 atoms live inside two reversible reactions (their directed reactions use at most two reaction pairs), the same number as the 11 CFSTR atoms of Joshi & Shiu: `A + B → 0 ; A → 2A`, `A → 2B ; 2B → 2A`, `A → 2B ; 2B → A + B`, `A → 2B ; A + B → 2A`, `A → A + B ; 2B → 2A`, `A → A + B ; 2B → A`, `A → A + B ; 2B → A + B`, `A → A + B ; A + B → 2A`, `A → B + C ; B + C → 2A`, `A → 2A ; A → 2B ; 2B → A`, `A → 2A ; A → B + C ; B + C → A`. Compared one by one with Figure 3 of their paper (arXiv:1108.5238, where the 11 atoms are marked in red), all 11 coincide with ours up to renaming the species (checked 3 Dec 2026 from a screenshot of the figure).

### Literature check (step 4.1)

No classification of fully open networks with three non-flow reactions was found. Joshi & Shiu (2013) and Tang & Xu (2021) stop at two reactions; Yao, Sadeghimanesh & England (2024) build a dataset of ~104,000 labelled fully open networks, but their multistationary labels come from one-reaction theory or inheritance from the two-reaction atoms, so networks that do not inherit (like the 4 + 261 here) are outside those methods; Banaji's NAUTY enumeration lists 1,312 fully open two-species three-reaction networks without multistationarity labels. This is a search, not a proof of novelty.

## How a result is verified

- **Multistationary** = `CSTR.Multistationary n rx`: positive rate constants (reactions, inflows, outflows) and two different positive concentration vectors that are both steady states of the mass-action field. Exact rational witness, checked by the kernel (`decide +kernel`, no `native_decide`). Nondegeneracy (nonzero Jacobian determinant at both points) is proved in Lean as `CSTR.NondegMultistationary` (`Nondeg.lean`); `jac`/`detL` there are explicit list-based formulas, and they are proved to be the real thing: `CSTR.detL_eq_det` (`NondegBridge.lean`) shows `detL n M = Matrix.det (toMat n M)`, and `CSTR.jac_is_jacobian` (`NondegBridge2.lean`) shows that entry (i, j) of `jac` is the partial derivative (`HasDerivAt`) along coordinate j of species i of the mass-action field over ℝ at the witness point. `CSTR.NondegMultistationary.real` restates every witness over ℝ: two different positive steady states of the real field where `Matrix.det` of the matrix of partial derivatives is nonzero. Axioms: propext, Classical.choice, Quot.sound.
- **At most one steady state** = `CSTR.Inj.injective_of_det_ne_zero` (`Injective.lean`): if det M(κ, δ) ≠ 0 for all positive κ, δ, the field is injective on the positive orthant. Proof: f(x) − f(y) = M(κ, δ)(log x − log y) with κ, δ > 0, using eˢ − 1 = s·g(s), g > 0. For each network the determinant is expanded into a polynomial with positive coefficients and closed by `positivity`.
- **Full rebuild (5 Dec 2026):** the whole Lean project, root file `CSTR.lean` included, rebuilt from scratch on one 2-core, 12 GB Oracle Cloud machine: `Build completed successfully (10102 jobs)`, 0 errors, 0 `sorry`. To fit in 12 GB, the tails of two chain certificates (`KKGI_1549`, `KKGU_21`) were recomputed with smaller cells (`scripts/cert_chain_tail.py`; same theorem statements). An earlier full check (30 Nov, on 16 GB machines, ~24,000 theorems) found the same.
- **Witness trick:** choose the two steady states first; the rate constants then enter linearly, so an exact rational solution comes from a nullspace over ℚ.

## Files

- `scripts/enumerate.py`, `scripts/enumerate_r.py` — enumeration
- `scripts/classify.py`, `scripts/retry_undecided.py`, `scripts/classify_r.py`, `scripts/inherit_r3.py` — Jacobian criterion, witness search, inheritance
- `scripts/gen_lean.py`, `scripts/gen_lean_inj.py` — write the Lean files
- `catalog/final_classification.json` — **the final result**: all 2,399 networks of the three families (385 + 151 + 1,863), each with its status, method and the Lean theorem that proves it (`scripts/final_catalog.py` builds it and checks that every theorem exists). The other `catalog/` files are pipeline intermediates (there `undecided` means "not settled by the Jacobian criterion or a witness search")
- `catalog/` — every network with its class and witness (JSON); [`multistationary.md`](catalog/multistationary.md) lists the 35
- `lean/` — Lake project (Lean v4.33.1, Mathlib pinned). Build: `cd lean && lake exe cache get && lake build`. Large catalogs are split into files of about 150 theorems so that a 7 GB machine can check them.

## References

- B. Joshi, A. Shiu, *Atoms of multistationarity in chemical reaction networks*, J. Math. Chem. 51 (2013). [arXiv:1108.5238](https://arxiv.org/abs/1108.5238)
- B. Joshi, A. Shiu, *A survey of methods for deciding whether a reaction network is multistationary* (2015). [arXiv:1412.5257](https://arxiv.org/abs/1412.5257)
- G. Craciun, M. Feinberg, *Multiple equilibria in complex chemical reaction networks I: the injectivity property*, SIAM J. Appl. Math. 65 (2005).
- C. Pantea, G. Voitiuk, *Classification of multistationarity for mass action networks with one-dimensional stoichiometric subspace* (2022). [arXiv:2208.06310](https://arxiv.org/abs/2208.06310)

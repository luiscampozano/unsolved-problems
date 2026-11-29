# Steps

Status: ✅ proved in Lean · 🧮 checked by exact computation (not yet in Lean) · ⬜ open

| # | Step | Status | Where |
|---|---|---|---|
| 0.1 | Folder, scripts, Lean project pinned to Lean v4.33.1 + Mathlib | ✅ | `lean/` |
| 1.1 | Enumerate bimolecular reversible two-reaction networks | 🧮 385 of the paper's 386 | `scripts/enumerate.py` |
| 1.2 | Find the missing network (total molecularity 7, injective by the totals) | 🧮 it does not exist: the paper's partition (2,1,1,1,1,1) at m = 7 lists 7, exhaustive enumeration gives 6; true total 385 | `README.md` |
| 1.3 | Classify: Jacobian criterion / witness / undecided | 🧮 243 / 35 / 107 (paper: 244 / 35 / 107) | `scripts/classify.py` |
| 2.1 | Definition of a multistationary fully open CFSTR | ✅ | `CSTR/Basic.lean` |
| 2.2 | The 35 multistationary two-reaction networks | ✅ 35/35 | `CSTR/Catalog2.lean` |
| 2.3 | Nondegeneracy of the witnesses in Lean | ✅ all: the 35, the 81 two-species, the 1,008 three-species, the new networks and cores, and all 272 atoms | `CSTR/Nondeg*.lean` |
| 3.1 | General injectivity theorem (Craciun–Feinberg) | ✅ | `CSTR/Injective.lean` |
| 3.2 | Apply it to the injective two-reaction networks with ≤ 3 species | ✅ 73/73 | `CSTR/Unique2.lean` |
| 3.3 | Apply it to those with 4 to 8 species | ✅ 170/170 (id 384, `A+B ⇄ C+D ; E+F ⇄ G+H`: its two reactions share no species, so uniqueness for one 4-species block, applied twice, gives it; `CSTR/Unique384.lean`) | `CSTR/Unique2Four*.lean`, `CSTR/Unique2N*.lean` |
| 3.4 | The 107 settled by the CRN Toolbox in the paper | 🧮 all 107 unique by Z3 (7 also by the Deficiency One Theorem) | `catalog/z3_r2.json`, `scripts/deficiency.py` |
| 4.1 | Literature check for three-reaction classifications | 🧮 none found: Joshi–Shiu (2013) stop at two reactions; Tang–Xu (2021) at two reactions; Yao–Sadeghimanesh–England (2024) label ~104k fully open networks only by one-reaction theory, inheritance from the 35 two-reaction atoms, or absence of positive feedback (so the 4 + 261 non-inherited ones are not covered by their methods); Banaji's NAUTY lists (1,312 fully open 2-species 3-reaction networks) carry no multistationarity labels | `README.md` §References |
| 4.2 | Three reactions, two species: 151 networks | ✅ 13 unique, 81 multistationary (4 not inherited); 57 open | `CSTR/Catalog3Two.lean`, `CSTR/Unique3Two.lean` |
| 4.3 | Three reactions, three species: 1,863 networks | ✅ 279 unique, 1,008 multistationary with witness (261 not inherited); 11 by inheritance; 565 open | `CSTR/Catalog3Three1..7.lean`, `CSTR/Unique3Three.lean` |
| 4.4 | Minimality of the "not inherited" ones with irreversible subnetworks (true atoms) | ✅ the 4 two-species ones: each has a minimal multistationary sub-CFSTR with 3 irreversible reactions, certified in Lean (`CSTR/Cores.lean`); ✅ the 261 three-species ones: 350 distinct cores (137/175/38 with 3/4/5 directed reactions), all 350 certified in Lean | `CSTR/Cores.lean`, `CSTR/Cores3.lean`, `CSTR/Cores3R4.lean`, `CSTR/Cores3R5.lean`, `catalog/cores_r3_n3.json` | |
| 4.4c | Atoms decided by Z3 (reaction and species deletion) | ✅ **272 atoms** (4 + 247 + 21), all certified multistationary in Lean; minimality by Z3; 201 of the earlier 357 cores were not atoms | `CSTR/Atoms1.lean`, `CSTR/Atoms2.lean`, `catalog/atoms_z3.json` |
| 4.5 | Atoms: remove species from the cores (sampling; superseded by 4.4c) | 🧮 all 354 cores are atom candidates (2-species ones rigorous for species removal; 3-species by search) | `scripts/atoms_species.py`, `catalog/cores_r3_n3_atoms.json` |
| 4.6 | The 622 undecided three-reaction networks | 🧮 evidence only: no steady state with det(−J) < 0 in 20,000 samples each; exact det(−J) > 0 at all steady states for 73; **two species: all 57 unique** (27 by exact algebra; all 57 by Z3, decision procedure, with controls and a cvc5 cross-check) → **two-species classification complete**; three species: **all decided**: 562 unique (Z3, Yices; the 5 hardest by the flux encoding + Fourier–Motzkin, `scripts/flux_combo.py`), **3 new multistationary found by Z3** (Lean: `CSTR/Catalog3ThreeZ3.lean`) | `scripts/detsign_search.py`, `scripts/steady_det.py` |
| 4.7 | Explicit witnesses for networks multistationary only by inheritance | ✅ 9 of 11 | `CSTR/Catalog3ThreeExtra.lean` |
| 4.8 | Certificates of infeasibility instead of solvers | ✅ two species: all 57 networks proved in Lean (`CSTR/Cert2_1..8.lean`), no SMT; 🧮 three species: 123 of 562 networks with exact certificates so far (resumable) | `scripts/cert_*.py`, `scripts/lean_certs2.py` |
| 4.9 | Complete list of atoms (all multistationary networks searched) | 🧮 394 atoms (272 earlier + 122 new); 57 sub-networks undecided, which could only add atoms; Lean witnesses for the 122 new ones pending | `scripts/atoms_complete.py`, `scripts/atoms_resolve.py` |
| 5.1 | Write-up and outside review | ⬜ | |

# Steps

Status: ✅ proved in Lean · 🧮 checked by exact computation (not yet in Lean) · ⬜ open

| # | Step | Status | Where |
|---|---|---|---|
| 0.1 | Folder, scripts, Lean project pinned to Lean v4.33.1 + Mathlib | ✅ | `lean/` |
| 1.1 | Enumerate bimolecular reversible two-reaction networks | 🧮 385 of the paper's 386 | `scripts/enumerate.py` |
| 1.2 | Find the missing network (total molecularity 7, injective by the totals) | ⬜ | |
| 1.3 | Classify: Jacobian criterion / witness / undecided | 🧮 243 / 35 / 107 (paper: 244 / 35 / 107) | `scripts/classify.py` |
| 2.1 | Definition of a multistationary fully open CFSTR | ✅ | `CSTR/Basic.lean` |
| 2.2 | The 35 multistationary two-reaction networks | ✅ 35/35 | `CSTR/Catalog2.lean` |
| 2.3 | Nondegeneracy of the witnesses in Lean | ⬜ (🧮 done) | |
| 3.1 | General injectivity theorem (Craciun–Feinberg) | ✅ | `CSTR/Injective.lean` |
| 3.2 | Apply it to the injective two-reaction networks with ≤ 3 species | ✅ 73/73 | `CSTR/Unique2.lean` |
| 3.3 | Apply it to those with 4 to 8 species | ✅ 169/170 (id 384, 8 species, left: its 8×8 determinant is too large for `simp`; needs a block-diagonal lemma) | `CSTR/Unique2Four*.lean`, `CSTR/Unique2N*.lean` |
| 3.4 | The 107 settled by deficiency theory in the paper | ⬜ | |
| 4.1 | Literature check for three-reaction classifications | ⬜ none found in a first search | |
| 4.2 | Three reactions, two species: 151 networks | ✅ 13 unique, 81 multistationary (4 not inherited); 57 open | `CSTR/Catalog3Two.lean`, `CSTR/Unique3Two.lean` |
| 4.3 | Three reactions, three species: 1,863 networks | ✅ 279 unique, 1,008 multistationary with witness (261 not inherited); 11 by inheritance; 565 open | `CSTR/Catalog3Three1..7.lean`, `CSTR/Unique3Three.lean` |
| 4.4 | Minimality of the "not inherited" ones with irreversible subnetworks (true atoms) | 🧮 done for the 4 two-species ones: each has a minimal multistationary sub-CFSTR with 3 irreversible reactions; ⬜ the 261 three-species ones | |
| 5.1 | Write-up and outside review | ⬜ | |

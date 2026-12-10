# Papers

One short paper per verified result, in English and Spanish. Each folder has the LaTeX source,
the PDF, the scripts it cites and a blind statement audit (`audit.md`).

Un paper corto por cada resultado verificado, en inglés y en español. Cada carpeta tiene el
código LaTeX, el PDF, los scripts que cita y una auditoría ciega del enunciado (`audit.md`).

| Result / Resultado | English | Español | Audit / Auditoría | DOI |
|---|---|---|---|---|
| pequalnp L-meta-24145: a 9-gate fan-in-two circuit | [PDF](pequalnp-L-meta-24145/paper.pdf) | [PDF](pequalnp-L-meta-24145/paper.es.pdf) | [FAITHFUL (Gemini Hydrogen)](pequalnp-L-meta-24145/audit.md) | [10.5281/zenodo.24630581](https://doi.org/10.5281/zenodo.24630581) |
| OEIS A085265: formal reduction R1 | [PDF](oeis-a085265-R1/paper.pdf) | [PDF](oeis-a085265-R1/paper.es.pdf) | [FAITHFUL (Gemini Hydrogen)](oeis-a085265-R1/audit.md) | [10.5281/zenodo.24630762](https://doi.org/10.5281/zenodo.24630762) |
| THM model transferability (EPA ICR), v2 with per-plant correction | [PDF](thm-transferability/paper.pdf) | [PDF](thm-transferability/paper.es.pdf) | [Cross-review (Claude)](../problems/thm-transferability/REVIEW-claude.md) · v2: [Gemini Hydrogen 1](../problems/thm-transferability/review/gemini_review_07.md), [2 — CORRECT](../problems/thm-transferability/review/gemini_review_07_v2.md) | v2 [10.5281/zenodo.24767257](https://doi.org/10.5281/zenodo.24767257) · v1 [10.5281/zenodo.24657301](https://doi.org/10.5281/zenodo.24657301) |
| CSTR multistationarity, three reversible reactions (Lean 4) | [PDF](../problems/cstr-multistationarity/paper/main.pdf) | [PDF](../problems/cstr-multistationarity/paper/main_es.pdf) | [Gemini Hydrogen](../problems/cstr-multistationarity/review/gemini_review_cstr.md) · [response](../problems/cstr-multistationarity/review/respuesta_gemini_review_cstr.md) | v2 [10.5281/zenodo.24974170](https://doi.org/10.5281/zenodo.24974170) · v1 [10.5281/zenodo.24885363](https://doi.org/10.5281/zenodo.24885363) |
| Activated sludge (ASM1/ASM3) multiple steady states: Lean 4 + interval/ball arithmetic | [PDF](../problems/activated-sludge-multistationarity/paper/Campozano_2026_activated_sludge_multistationarity_EN.pdf) | [PDF](../problems/activated-sludge-multistationarity/paper/Campozano_2026_lodos_activados_multiestacionariedad_ES.pdf) | [Gemini Hydrogen, 3 rounds](../problems/activated-sludge-multistationarity/REVISION-GEMINI.md) | [10.5281/zenodo.24962768](https://doi.org/10.5281/zenodo.24962768) |
| NTE INEN 1623 tolerances vs. distortional buckling of cold-formed G sections | [PDF](pandeo-distorsional-inen1623/Campozano_2026_distortional_buckling_INEN1623_EN.pdf) | [PDF](pandeo-distorsional-inen1623/Campozano_2026_pandeo_distorsional_INEN1623_ES.pdf) | [Gemini Hydrogen](../problems/cold-formed-distortional-buckling/AUDITORIA-GEMINI.md) · [response](../problems/cold-formed-distortional-buckling/RESPUESTA-AUDITORIA.md) | [10.5281/zenodo.24990340](https://doi.org/10.5281/zenodo.24990340) |
| Does ISO 9223 work in Ecuador? Dose–response functions and reanalysis climate vs. measured atmospheric corrosion | [PDF](corrosividad-iso9223-ecuador/Campozano_2026_atmospheric_corrosivity_ISO9223_Ecuador_EN.pdf) | [PDF](corrosividad-iso9223-ecuador/Campozano_2026_corrosividad_ISO9223_Ecuador_ES.pdf) | [Gemini Hydrogen](../problems/atmospheric-corrosivity-ecuador/AUDITORIA-GEMINI.md) · [response](../problems/atmospheric-corrosivity-ecuador/RESPUESTA-AUDITORIA.md) | [10.5281/zenodo.25069064](https://doi.org/10.5281/zenodo.25069064) |

Build / Compilar: `latexmk -pdf paper.tex` and `latexmk -pdf paper.es.tex`.

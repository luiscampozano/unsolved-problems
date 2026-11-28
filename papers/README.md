# Papers

One short paper per verified result, in English and Spanish. Each folder has the LaTeX source,
the PDF, the scripts it cites and a blind statement audit (`audit.md`).

Un paper corto por cada resultado verificado, en inglés y en español. Cada carpeta tiene el
código LaTeX, el PDF, los scripts que cita y una auditoría ciega del enunciado (`audit.md`).

| Result / Resultado | English | Español | Audit / Auditoría |
|---|---|---|---|
| pequalnp L-meta-24145: a 9-gate fan-in-two circuit | [PDF](pequalnp-L-meta-24145/paper.pdf) | [PDF](pequalnp-L-meta-24145/paper.es.pdf) | [FAITHFUL (Gemini Hydrogen)](pequalnp-L-meta-24145/audit.md) |
| OEIS A085265: formal reduction R1 | [PDF](oeis-a085265-R1/paper.pdf) | [PDF](oeis-a085265-R1/paper.es.pdf) | [FAITHFUL (Gemini Hydrogen)](oeis-a085265-R1/audit.md) |

Build / Compilar: `latexmk -pdf paper.tex` and `latexmk -pdf paper.es.tex`.

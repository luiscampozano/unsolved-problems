# F10 Round 3 — Independent English & Parity Audit (`paper/main.tex` / `paper/main.pdf`)

- **Reviewer:** Subagente G (Independent English & Parity Reviewer)
- **Date:** 2026-12-22
- **Files audited:** `problems/philosophy-surprise-exam/paper/main.tex`, `problems/philosophy-surprise-exam/paper/main.pdf`, compared against `paper/main_es.tex`, `resultados/matriz_principal.json`, `lean/teoremas.txt`, and `review/F10-paper.md`.
- **Verdict:** **APPROVED WITH MINOR OBSERVATIONS** (0 blocking / 0 factual / 0 parity errors; 4 minor layout/typography fixes + 1 clear calque + light prose polish recommended before closing F10).

---

## 1. Automated Verification (`verificar_paper.py`)

Command executed: `python3 -I problems/philosophy-surprise-exam/scripts/verificar_paper.py --lang en --parity` (exit code `0`):

```text
=== verificar_paper.py --lang en (paper/main.tex) ===
PASS Lean theorems: 66 unique valid theorems verified, 0 unknown.
PASS Matrix 16x11: 176/176 cells, row/col totals, P*=(F6-KR,C3), globals 88/25/26/37 match matriz_principal.json.
PASS Numbers/markers: all 14 required tokens, DOI, closing sentence present; 0 forbidden phrases.
PASS Bibliography: 33 bibitems, 0 duplicates, 0 undefined, 0 uncited.
PASS Quotes (<15 words): 11 quoted string(s) checked, all < 15 words.
PASS pdfinfo: 10 pages, A4 (595.276 x 841.890 pts).
PASS pdffonts: 35 font entries, 0 Type 3.
PASS pdflatex (2 passes in /tmp/chk_paper_en): 0 errors, 0 undefined refs/cites, 0 Overfull/Underfull boxes.
=== verificar_paper.py --parity ===
PASS Parity ES vs EN: 66 Lean theorems, 33 bibitems, 16x11 matrix, and 14 key tokens match.
```

Additional read-only parity checks confirmed:
- `\bibitem` keys and order: 33/33 identical (`17 [DIRECT]`, `15 [INDIRECT]` all marked `"Cited via"`, `1 [PRECEDENT]`).
- Citation sets: identical; `\url`/`\href` targets: 48/48 identical.
- `\file{...}`, `\texttt{...}`, and Isabelle replica IDs: identical multiset counts.
- Body integer counts (post-abstract, ignoring spacing lengths and `30.591` vs. `30,591`): the only token diff is `"both LOO pairs vanish"` (EN, line 242) vs. `"los 2 LOO caen a 0"` (ES, line 245) — semantically identical.
- `matriz_principal.json` metadata cross-check: verdicts `88 P / 25 FD / 26 F! / 37 FA`; backing tags `114 LEAN / 25 LEAN+TEXTO / 37 TEXTO`; only `(F6-KR, C3)` carries `condicion = "PASA CONDICIONADO"`.
- Section 9: 1 prose paragraph ending literally with `No AI model is listed as an author.`.

---

## 2. Findings (Severity, Line, Issue, Recommended Fix)

| # | Severity | Location (`main.tex` / PDF) | Issue | Recommended Fix |
|---|----------|-----------------------------|-------|-----------------|
| 1 | **Minor (Layout)** | Line 168 / pp. 4–6 | Unlike `main_es.tex:170` (which has `\pagebreak` before the family summary), `main.tex` omits `\pagebreak`. As a result, Table 2 floats onto standalone page 5 **mid-list**, splitting F1–F3 (p. 4) from F4–F7 (p. 6). | Add `\pagebreak` (or `\clearpage`) before `\noindent Below we summarize...` on line 168, mirroring `main_es.tex:170`, so Table 2 does not break the bullet list. |
| 2 | **Minor (Typography)** | Lines 276–278 / pp. 9–10 | Bibliography sets `\baselineskip=10pt` and `\itemsep=0.5pt` on `\footnotesize` (9 pt). There are **no glyph collisions or clipping**, so it remains legible, but leading is noticeably tight inside multi-line URL entries (`[3]`, `[5]`, `[18]`, `[20]`, `[29]`, `[32]`), and `0.5pt` `\itemsep` makes consecutive entries almost indistinguishable from wrapped lines except for the `[N]` labels. | Loosen slightly to `\baselineskip=10.8pt` (or `11pt`, default `\footnotesize`) and `\itemsep=2pt`–`2.5pt`. Page 10 currently has ~1.5 cm (~10%) spare bottom space, and the F10 target allows 8–11 pages. |
| 3 | **Minor (Table Polish)** | Line 189 / p. 7 (Table 3) | Rightmost column `L{1.4cm}` is too narrow for `No failures`, wrapping the header onto two lines (`No` / `failures`) while sibling headers (`Consist.`, `Pairs`, `LOO`, `Fam.`) stay single-line. | Change `L{7.6cm}c c c c L{1.4cm}` to `L{7.3cm}c c c c L{1.7cm}` (or `l`) so `No failures` fits on one line. |
| 4 | **Minor (Language / Calque)** | Line 219 / p. 7 (Sec. 7) | `"an own reconstruction"` is a literal calque from Spanish `"una reconstrucción propia"` (`own` is unidiomatic after `an`). | Replace with `"a self-constructed variant"`, `"our own reconstruction"`, or `"an independent reconstruction"`. |
| 5 | **Nit (Caption Wrap)** | Line 117 / p. 5 (Table 2) | Caption wraps a short tail (`37 FA.`) onto a second line. | Tighten phrasing slightly (e.g., remove `and` or trim to `Totals: 88 P, 25 FD, 26 F!, 37 FA.`) so the caption fits cleanly on one line. |
| 6 | **Nit (English Polish)** | Line 32 / p. 1 (Abstract) | `"(or splitting into two equivalence classes, in F2-C)"` leaves the subject of *splitting* implicit. | Prefer `"(or having two equivalence classes, in F2-C)"`. |
| 7 | **Nit (English Polish)** | Line 108 / p. 4 (Sec. 3) | `"Minimality countermodels drop diagonal (...) or drop R1"` omits the article before `diagonal`. | Prefer `"drop the diagonal lemma"` (or `"drop diagonalization"`). |
| 8 | **Nit (English Polish)** | Line 175 / p. 6 (Sec. 4, F6-DZ) | `"checks Theorem 4.1"` mildly calques Spanish `verifica`. | Prefer `"verifies Theorem 4.1"`. |
| 9 | **Nit (English Polish)** | Line 209 / p. 7 (Sec. 6) | `"nor pure empirics"` reads slightly stiffly; also `"still not BELIEVE".` and `"it has to be a belief based one".` use logical punctuation (periods outside quotes) whereas line 41 puts the period inside (acceptable for partial fragments vs. a full sentence, noted for style consistency). | Prefer `"nor a purely empirical matter"` (or `"nor purely empirical"`). Keep logical punctuation or standardize per target venue. |
| 10 | **Nit (English Polish)** | Line 242 / p. 8 (Sec. 7) | `"both LOO pairs vanish without F1-HM+ and C5"` is faithful to ES (`sin F1-HM+ y C5`) but slightly terse. | Clarify as `"both LOO pairs vanish if F1-HM+ and C5 are dropped"` (or `"without F1-HM+ and without C5"`, whichever matches `matriz_v3`). |
| 11 | **Nit (English Polish)** | Lines 252, 259, 112 / pp. 4, 8 | Line 252 `"alongside splitting..., and avoiding duplication"` reads awkwardly after `"reverted"`; lines 112 and 259 (`"sits in"` / `"lives in the repository appendix"`) are slightly informal. | Line 252: `"along with splitting..., and dropping the duplicate on F4-PAL/C10a."`; lines 112/259: `"is relegated to"` or `"appears in"`. |
| 12 | **Nit (Word Repeat)** | Line 268 / p. 9 (Sec. 10) | `"journal journal/2026-12-21-filosofia-examen-sorpresa.md"` repeats `journal`. | Prefer `"research journal"` (or `"log"`) before the path. |
| 13 | **Info (Field Name)** | Line 66 / p. 3 (Sec. 2) | Translates the JSON field value as `(\emph{CONDITIONAL PASS})`, whereas the actual key/value in `matriz_principal.json` is `"condicion": "PASA CONDICIONADO"`. | Optional clarity: keep the translation and note the exact JSON value in quotes if desired. |

---

## 3. Semantic Parity Check (ES `main_es.tex` vs. EN `main.tex`)

| Section / Element | Parity | Notes |
|-------------------|--------|-------|
| Title, author, ORCID, date, `DOI: pending`, metadata block | PASS | Exact match; dates localized (`22 December 2026`). |
| Abstract | PASS | All 6 main findings, counts (`177`, `16`, `7`, `12`, `88/25/26/37`, 6 trivial variants, `F2-C` exception), and `(a)`/`(c)`/`(a)+(c)` summary match. |
| Sec. 1 — Plain language & 7 families | PASS | O'Connor, Mon–Fri, `N=1`, plant analogy (`acta del viernes` → `Friday's checklist`), F1–F7 citations, Benzmüller & Woltzenlogel Paleo (2014), Breitner (2016) `N=2`. |
| Sec. 2 — Method | PASS | Pre-registration (§11), C1–C10b, 4 verdicts (`FD` = failure by design, `F!` = discovered failure), `P*` only on `(F6-KR, C3)` (not a 5th verdict), Lean 4 `v4.33.1` (`177/177`, 8 constructive F7-RAM), Z3 `5.4.1` seed 0 (bounded UNSAT), Isabelle2026 (`12/12`, 19 theorems, 12 Nitpick, CI `#51109207129`). |
| Sec. 3 — Core + Table 1 | PASS | General clash requires **local `KK` and local `T`/`D` at `w0, t=0`** plus global `Obs`/`Ret` (3 cores + countermodels + `Ret_ant`); Table 1 MUS/MSS counts & bounded UNSAT legend match; `N=1` dispenses with `Obs`/`Ret`/`KK` except `D+KK`, trade-off requires **local `T` at `w0, t=0`** (`NP8`); `H1b` uses classical logic + diagonal + `R1` alone (`∀N ≥ 1`), explicitly does **not** claim Breitner used only `R1`. |
| Sec. 4 — 16 variants + Table 2 + footnote 1 | PASS | Backing tags (`114/25/37/0`), 176 cells, `88/25/26/37`, `FD=25`, `F!=26`, `P*` only `(F6-KR, C3)`, `†` on 6 variants, `Pr`→`Own`, F1–F7 theorems/Isabelle IDs/score tuples identical. `F4` fn. 1 on KR 2022 p. 39 polite and identical (`rank 2` vs. `rank 3`, `d_∞ = ∅` unchanged). `F6-KR` framed as *implicit premise* (not error, awaiting specialist review). `F3-MIX` says *"we found no"* (never *"is new"*). |
| Sec. 5 — Free surprise + Table 3 | PASS | Fairness rule covers all 6 variants (`F3-MIX`, `F2-Q`, `F2-B`, `F2-C`, `F3-WS`, `F6-DZ`), structural finding not automatic flaw, Quine defender reply included, witness-only scope (`mQ2_F9b` with `R 0 0 2` and failing `K_0 E`; `m_chow_fuerte` two classes on `Fin 3`), mixed cases (`F4-TOP`, `F6-KR`), sensitivity `6/7/0/5`, `5/4/0/4`, `4/2/0/2` exact match. |
| Sec. 6 — Not knowing or not believing? | PASS | `F3-MIX` (`10/0/0/1`) vs. `F3-BS` (`2/5/2/2`), 3 costs of `F3-MIX` (`m_F3KB_derrota N`, `C6`, `Ret_B`, no author found), `F3-BS` collapse/fixed point/C8/C9, Baltag (2009, slide 47) and Marcoci (2010, p. 42 fn. 5 / PDF p. 43; p. 51 / PDF p. 52) quotes `<15` words exact match. |
| Sec. 7 — Discussion & Table 4 | PASS | Framed as interpretation, Level 1 `(a)`, Level 2 **defect in frozen §11.5** (`(a)+(c)` literal collision, 2 cuts: 15/11 published vs. 16/12 with F3-MIX), Table 4 (all 7 scenarios + legend), `34` (`29` inter-family), `15/21` (3 universal, `F1 vs. F7` union), `7` LOO (`5` inter) → `0` if `F2-Q/C3` changes, devil's advocate v3, triviality sensitivity, negative `(a)` + secondary `(b)`, `"In five lines"`. |
| Sec. 8 — Deviations & Limits | PASS | All 7 deviations `(1)`–`(7)` match (incl. reverted C4 in F3-KB, F9b H2–H4, F10 fairness). Limits: `23` unread sources (9 omitted, Williamson 1992/2000 share 1 row), `F5-KK` indirect, `F5-NC` appendix, mixed witnesses, C6 debatable, S8/S9/S10 undetectable, same-family Claude audit, F6-KR needs human review. |
| Sec. 9 — Contributions & AI use | PASS | Single prose paragraph; exact model/session roles (Luis, Gemini Orchestrator, Claude coordinator + all 7 proposed ideas, Claude Code Isabelle, Claude Opus 5.5 commit `5f3a6f87` `"correct with observations"`); ends literally with `No AI model is listed as an author.`. |
| Sec. 10 — Data & code | PASS | Identical URL, paths, `30.591 s` (localized decimal point), CI runs `51163987841` and `51109207129`. |
| References (33 entries) | PASS | Keys, order, DOIs, URLs (48/48), `17 [DIRECT]`, `15 [INDIRECT]` (`Cited via`), `1 [PRECEDENT]` match identically; natural English labels. |

---

## 4. Page-by-Page Visual Inspection (`pdf_en/page-01.png` – `page-10.png`, 150 dpi)

| Page | Contents | Visual Check |
|------|----------|--------------|
| 1 | Title, author, date/DOI, metadata block, Abstract, Sec. 1 para. 1, ORCID fn. | Clean. Balanced margins, crisp typography, no clipping or overflow. |
| 2 | Plant analogy, F1–F7 overview, Sec. 2 (pre-registration, C1–C10b) | Clean. Natural paragraph break at bottom before verdicts paragraph. |
| 3 | Verdicts, 3 engines, Sec. 3 general clash, Table 1 + legend | Clean. Table 1 crisp, no overflow; row 2 wraps `{C, E, KK, K_A, O, R, S}` neatly. |
| 4 | Table 1 discussion, `N=1` trade-off, `H1b`, Sec. 4 intro, bullets F1–F3 | **Minor layout break:** bullet list stops at F3 because Table 2 floats to p. 5 before resuming F4–F7 on p. 6 (Finding #1). Text itself is crisp. |
| 5 | Table 2 (`16 × 11` main matrix) + legend | Table 2 completely readable, zero clipping, aligned columns, crisp `†` and `P*`. Orphan `37 FA.` on caption line 2 (Finding #5). Large vertical whitespace (~22% top / ~21% bottom) as standalone float page. |
| 6 | Bullets F4–F7, Sec. 5 (all 3 paragraphs), fn. 1 (KR 2022 p. 39) | Clean. Footnote nicely spaced, no widows/orphans. |
| 7 | Table 3, Sec. 6, Sec. 7 (Level 1, Level 2, start of reading (c)) | **Minor Table 3 header wrap:** `No / failures` wraps onto two lines (Finding #3). Rest of page crisp; clean break `"In the devil's"` → p. 8. |
| 8 | Table 4, rest of Sec. 7, `"In five lines"`, Sec. 8 (Deviations + Limits) | Clean. Table 4 crisp and aligned; no overflow or widows/orphans. |
| 9 | Sec. 9, Sec. 10, References `[1]`–`[11]` | Text clean. Bibliography legible with zero collisions, though tight inside multi-line entries (`[3]`, `[5]`) and between entries (`0.5pt` `\itemsep`) (Finding #2). |
| 10 | References `[12]`–`[33]` | No overflow or clipping; ends cleanly ~1.5 cm above page number `10`. Same tight leading/inter-entry spacing on `[18]`, `[20]`, `[29]`, `[32]` (Finding #2). |

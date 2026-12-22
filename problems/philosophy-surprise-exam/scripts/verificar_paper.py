#!/usr/bin/env python3
"""Verify LaTeX papers (ES/EN) against repository ground truth.

Checks performed for ``--lang es|en``:
  1. Lean 4 theorem tokens inside ``\\file{...}`` / ``\\texttt{...}`` exist in
     ``lean/teoremas.txt`` (using an explicit allowlist for Isabelle IDs,
     model names, files, and other non-theorem identifiers).
  2. The ``16 x 11`` ``tab:matriz`` table matches
     ``resultados/matriz_principal.json`` cell-by-cell, including row totals,
     column totals, global totals (88 / 25 / 26 / 37), and ``P*`` only at
     ``(F6-KR, C3)``.
  3. Required numbers, hashes/CI IDs, DOI line, closing AI authorship sentence,
     and absence of forbidden hype/claim phrases.
  4. Bibliography consistency: every ``\\cite{...}`` resolves to a ``\\bibitem``
     and every ``\\bibitem`` is cited (no duplicates, undefined, or uncited).
  5. Direct quotes in body text (before ``\\begin{thebibliography}``) are each
     strictly shorter than 15 words.
  6. PDF checks: ``pdfinfo`` (8--11 pages, A4 ~595x842 pts), ``pdffonts``
     (0 Type 3 fonts), and a clean 2-pass ``pdflatex`` build in ``/tmp``
     reporting 0 errors, 0 undefined refs/citations, and any Overfull/Underfull
     boxes.

With ``--parity``, compares ``paper/main_es.tex`` and ``paper/main.tex`` for
identical Lean theorem sets, ``\\bibitem`` keys, key numbers/totals, and
``16 x 11`` matrix cells.

Usage:
    python3 -I problems/philosophy-surprise-exam/scripts/verificar_paper.py --lang es
    python3 -I problems/philosophy-surprise-exam/scripts/verificar_paper.py --lang en
    python3 -I problems/philosophy-surprise-exam/scripts/verificar_paper.py --parity
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple

ROOT = Path(__file__).resolve().parent.parent

LANG_CONFIG = {
    "es": {
        "tex": ROOT / "paper" / "main_es.tex",
        "pdf": ROOT / "paper" / "main_es.pdf",
        "doi_marker": "DOI: pendiente",
        "closing_sentence": "Ningún modelo de IA figura como autor.",
        "forbidden": [
            "revolucionario",
            "definitivo",
            "resolvemos la paradoja",
            "es nueva",
        ],
    },
    "en": {
        "tex": ROOT / "paper" / "main.tex",
        "pdf": ROOT / "paper" / "main.pdf",
        "doi_marker": "DOI: pending",
        "closing_sentence": "No AI model is listed as an author.",
        "forbidden": [
            "revolutionary",
            "definitive",
            "we solve the paradox",
            "is new",
        ],
    },
}

REQUIRED_TOKENS = [
    "177",
    "34",
    "29",
    "15",
    "21",
    "7",
    "5",
    "6",
    "4",
    "23",
    "12",
    "5f3a6f87",
    "51163987841",
    "51109207129",
]

# Explicitly documented non-theorem identifiers that may appear in \file{...} or
# \texttt{...} and must NOT be flagged as missing Lean theorems.
NON_THEOREM_ALLOWLIST: Set[str] = {
    # Isabelle/HOL theorem and Nitpick identifiers (review/f7_replica.md)
    "P1_choque_general_T",
    "P2_choque_general_D",
    "P3_choque_n1_T",
    "P3_choque_n1_ES",
    "P3_choque_n1_D_KK",
    "P4_semana_modelo",
    "P5_F2Q_modelo",
    "P6_H1b",
    "P7_D5_T_R1",
    "P8_F6KR_contramodelo",
    "P9_F3MIX_modelo",
    "P9_F3MIX_vispera",
    "P10_F3BS_colapso",
    "P11_intercambio_n1",
    "P12_PAL_no_persistente",
    "C1_sin_KK_no_hay_choque",
    "C6_H1b_no_trivial",
    "C7_D5_sin_T_consistente",
    "NP1",
    "NP2",
    "NP3",
    "NP4",
    "NP5",
    "NP6",
    "NP7",
    "NP8",
    "NP9",
    "NP10",
    "NP11",
    "NP12",
    # Formal model / definition / structure names (not theorems)
    "m_F2Q",
    "m_semana",
    "m_semana_cond",
    "m_chow_fuerte",
    "mQ2_F9b",
    "m_margen",
    "m_BS_lineal",
    "m_S5_R",
    "m_S5_D",
    "m_F3KB_dos_niveles",
    "m_F3KB_derrota",
    "M_SEP3",
    "M_SEP3_cond",
    "V_KR_bloqueo",
    "ModeloPlaus",
    "paso_PAL_cond",
    "SURPRISE_PAL_reducida",
    "no_antes",
    "wnone",
    "none_run",
    # Axioms / hypotheses / predicates / Lean keywords
    "Obs_global",
    "Ret_global",
    "T_w0_t0",
    "KK_w0_t0",
    "hD",
    "sorry",
    "sorryAx",
    "native_decide",
    "propext",
    "Classical.choice",
    "Quot.sound",
    "HF",
    "PfP",
    "hproof",
    # Artifact / dataset / file tokens containing underscores
    "matriz_principal",
    "matriz_principal.md",
    "matriz_principal.json",
    "matriz_v1",
    "matriz_v2",
    "matriz_v3",
    "traduccion_operativa.md",
    "sensibilidad_trivialidad.py",
    "generar_enunciados.py",
    "testigos_por_casilla.md",
    "claude_review.md",
    "GUIA-AUDITORIA.md",
}

# Patterns that look like Lean theorem names (full or short)
THEOREM_PREFIX_RE = re.compile(
    r"^(?:SurpriseExam\.)?"
    r"(?:choque_|cm_|imposible_n1_|eliminacion_|R0_vacia|solo_dia0_|prueba_trivial"
    r"|F1(?:FB|KM|HM)?_|F2(?:Q|BC|C)_|F3(?:WS|KB|BS|MIX)_|F4(?:PAL|TOP)_"
    r"|F5KK_|F6(?:KR|DZ)_|F7RAM_|Bateria_|Abogado_|DiagF9b_)"
    r"[A-Za-z0-9_.]*$"
)

VERDICT_CODE = {
    "PASA": "P",
    "FALLO POR DISEÑO": "FD",
    "FALLO DESCUBIERTO": "F!",
    "FUERA DE ALCANCE": "FA",
}

CRITERIA_ORDER = ["C1", "C2", "C3", "C4", "C5", "C6", "C7", "C8", "C9", "C10a", "C10b"]


def strip_comments(tex: str) -> str:
    """Remove unescaped LaTeX % comments line by line."""
    out: List[str] = []
    for line in tex.splitlines():
        i = 0
        cut = len(line)
        while i < len(line):
            if line[i] == "\\":
                i += 2
                continue
            if line[i] == "%":
                cut = i
                break
            i += 1
        out.append(line[:cut])
    return "\n".join(out)


def split_body_bib(tex: str) -> Tuple[str, str]:
    marker = r"\begin{thebibliography}"
    idx = tex.find(marker)
    if idx == -1:
        return tex, ""
    return tex[:idx], tex[idx:]


def load_lean_theorems() -> Tuple[Set[str], Dict[str, str]]:
    """Return (full_names, short_name -> full_name) from lean/teoremas.txt."""
    path = ROOT / "lean" / "teoremas.txt"
    full_names: Set[str] = set()
    short_to_full: Dict[str, str] = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        name = line.strip()
        if not name:
            continue
        full_names.add(name)
        short = name.rsplit(".", 1)[-1]
        short_to_full[short] = name
    return full_names, short_to_full


def normalize_tex_code(raw: str) -> str:
    s = re.sub(r"\\allowbreak\s*", "", raw)
    s = s.replace(r"\_", "_")
    s = s.replace(r"\#", "#")
    s = s.replace("~", " ")
    return s.strip()


def extract_code_tokens(tex_body: str) -> List[Tuple[int, str]]:
    """Extract (line_no, cleaned_content) from \\file{...} and \\texttt{...}."""
    results: List[Tuple[int, str]] = []
    for m in re.finditer(r"\\(?:file|texttt)\{([^{}]*)\}", tex_body):
        ln = tex_body[: m.start()].count("\n") + 1
        results.append((ln, normalize_tex_code(m.group(1))))
    return results


def check_lean_theorems(tex_body: str) -> Tuple[bool, List[str], Set[str]]:
    full_names, short_to_full = load_lean_theorems()
    found_canonical: Set[str] = set()
    unknown: List[str] = []

    for ln, raw in extract_code_tokens(tex_body):
        # Skip obvious paths, filenames, CLI flags, version strings, commit/CI IDs
        if "/" in raw or raw.endswith((".py", ".sh", ".md", ".txt", ".json", ".pdf")):
            continue
        # Split whitespace-separated expressions (e.g., "m_F2Q N", "no_antes i w")
        for tok in raw.split():
            tok_clean = tok.strip(".,;:()[]")
            if not tok_clean or tok_clean in NON_THEOREM_ALLOWLIST:
                continue
            if tok_clean in full_names:
                found_canonical.add(tok_clean)
                continue
            if tok_clean in short_to_full:
                found_canonical.add(short_to_full[tok_clean])
                continue
            if THEOREM_PREFIX_RE.match(tok_clean):
                unknown.append(f"L{ln}: {tok_clean}")

    msgs: List[str] = []
    ok = len(unknown) == 0
    if ok:
        msgs.append(f"PASS Lean theorems: {len(found_canonical)} unique valid theorems verified, 0 unknown.")
    else:
        msgs.append(f"FAIL Lean theorems: {len(unknown)} unknown theorem-like identifier(s): {', '.join(unknown)}")
    return ok, msgs, found_canonical


def parse_matrix_table(tex: str) -> Tuple[Optional[Dict[str, Dict[str, str]]], Dict[str, Dict[str, int]], Dict[str, Dict[str, int]], List[str]]:
    """Parse tab:matriz rows and summary totals from LaTeX source."""
    errors: List[str] = []
    m_label = re.search(r"\\label\{tab:matriz\}", tex)
    if not m_label:
        return None, {}, {}, ["Missing \\label{tab:matriz}"]
    m_tab = re.search(r"\\begin\{tabular\}.*?\\end\{tabular\}", tex[m_label.end():], re.S)
    if not m_tab:
        return None, {}, {}, ["Missing tabular environment after \\label{tab:matriz}"]

    block = m_tab.group(0)
    rows: Dict[str, Dict[str, str]] = {}
    row_totals: Dict[str, Dict[str, int]] = {}
    col_totals: Dict[str, Dict[str, int]] = {}

    for raw_line in block.splitlines():
        line = raw_line.strip()
        if not line or line.startswith((
            r"\begin", r"\end", r"\toprule", r"\midrule", r"\bottomrule",
            r"\cmidrule", r"\addlinespace",
        )):
            continue
        if not line.endswith(r"\\"):
            continue
        cells = [c.strip() for c in line[:-2].split("&")]
        if len(cells) != 18:
            continue
        name_raw = cells[0]
        if name_raw in ("", "Variante", "Variant"):
            continue
        if name_raw.startswith(("Total ", "total ")):
            label = name_raw.split(None, 1)[1].strip()
            vals = {}
            for idx, crit in enumerate(CRITERIA_ORDER):
                v = cells[3 + idx]
                vals[crit] = int(v) if v.isdigit() else -1
            # Global total appears on diagonal in cols 14..17
            diag_idx = {"P": 14, "FD": 15, "F!": 16, "FA": 17}.get(label)
            if diag_idx is not None and cells[diag_idx].isdigit():
                vals["_GLOBAL"] = int(cells[diag_idx])
            col_totals[label] = vals
            continue

        # Strip LaTeX dagger superscripts from variant name
        vid = re.sub(r"\$\^\{?\\dagger\}?\$", "", name_raw).strip()
        crit_map: Dict[str, str] = {}
        for idx, crit in enumerate(CRITERIA_ORDER):
            val = cells[3 + idx].replace(r"$^*$", "*").strip()
            crit_map[crit] = val
        rows[vid] = crit_map
        try:
            row_totals[vid] = {
                "P": int(cells[14]),
                "FD": int(cells[15]),
                "F!": int(cells[16]),
                "FA": int(cells[17]),
            }
        except ValueError:
            errors.append(f"Non-integer row total for {vid}: {cells[14:18]}")

    return rows, row_totals, col_totals, errors


def check_matrix(tex: str) -> Tuple[bool, List[str], Optional[Dict[str, Dict[str, str]]]]:
    data = json.loads((ROOT / "resultados" / "matriz_principal.json").read_text(encoding="utf-8"))
    rows, row_totals, col_totals, errors = parse_matrix_table(tex)
    if rows is None:
        return False, [f"FAIL Matrix: {'; '.join(errors)}"], None

    expected_mat = data["matriz"]
    expected_vids = [v["id"] for v in data["variantes"]]
    if len(rows) != 16:
        errors.append(f"Expected 16 rows, got {len(rows)}")
    if set(rows.keys()) != set(expected_vids):
        missing = sorted(set(expected_vids) - set(rows.keys()))
        extra = sorted(set(rows.keys()) - set(expected_vids))
        errors.append(f"Row mismatch: missing={missing}, extra={extra}")

    pstar_coords: List[Tuple[str, str]] = []
    expected_col_counts: Dict[str, Dict[str, int]] = {
        code: {c: 0 for c in CRITERIA_ORDER} for code in ("P", "FD", "F!", "FA")
    }
    expected_global = {"P": 0, "FD": 0, "F!": 0, "FA": 0}

    for vid in expected_vids:
        if vid not in rows:
            continue
        exp_row_tot = {"P": 0, "FD": 0, "F!": 0, "FA": 0}
        for crit in CRITERIA_ORDER:
            cell_obj = expected_mat[vid][crit]
            base_code = VERDICT_CODE[cell_obj["veredicto"]]
            exp_code = base_code + "*" if cell_obj.get("condicion") == "PASA CONDICIONADO" else base_code
            got_code = rows[vid].get(crit)
            if got_code != exp_code:
                errors.append(f"Cell ({vid}, {crit}): got {got_code!r}, expected {exp_code!r}")
            if got_code and "*" in got_code:
                pstar_coords.append((vid, crit))
            exp_row_tot[base_code] += 1
            expected_col_counts[base_code][crit] += 1
            expected_global[base_code] += 1

        if row_totals.get(vid) != exp_row_tot:
            errors.append(f"Row total {vid}: got {row_totals.get(vid)}, expected {exp_row_tot}")

    if pstar_coords != [("F6-KR", "C3")]:
        errors.append(f"P* locations mismatch: got {pstar_coords}, expected [('F6-KR', 'C3')]")

    expected_summary = {"P": 88, "FD": 25, "F!": 26, "FA": 37}
    if expected_global != expected_summary:
        errors.append(f"JSON global totals unexpected: {expected_global}")

    for code in ("P", "FD", "F!", "FA"):
        got_col = col_totals.get(code)
        if not got_col:
            errors.append(f"Missing summary row Total {code}")
            continue
        for crit in CRITERIA_ORDER:
            if got_col.get(crit) != expected_col_counts[code][crit]:
                errors.append(
                    f"Column total ({code}, {crit}): got {got_col.get(crit)}, "
                    f"expected {expected_col_counts[code][crit]}"
                )
        if got_col.get("_GLOBAL") != expected_summary[code]:
            errors.append(
                f"Global total {code}: got {got_col.get('_GLOBAL')}, "
                f"expected {expected_summary[code]}"
            )

    if errors:
        return False, ["FAIL Matrix 16x11: " + "; ".join(errors[:12]) + (f" (+{len(errors)-12} more)" if len(errors) > 12 else "")], rows
    return True, ["PASS Matrix 16x11: 176/176 cells, row/col totals, P*=(F6-KR,C3), globals 88/25/26/37 match matriz_principal.json."], rows


def check_required_and_forbidden(tex: str, lang: str) -> Tuple[bool, List[str]]:
    cfg = LANG_CONFIG[lang]
    tex_no_comments = strip_comments(tex)
    body, _ = split_body_bib(tex_no_comments)
    errors: List[str] = []

    missing_nums: List[str] = []
    for tok in REQUIRED_TOKENS:
        if not re.search(rf"(?<![A-Za-z0-9]){re.escape(tok)}(?![A-Za-z0-9])", tex_no_comments):
            missing_nums.append(tok)
    if missing_nums:
        errors.append(f"Missing required token(s): {missing_nums}")

    if cfg["doi_marker"] not in tex_no_comments:
        errors.append(f"Missing DOI marker {cfg['doi_marker']!r}")

    if cfg["closing_sentence"] not in body:
        errors.append(f"Missing exact closing sentence {cfg['closing_sentence']!r}")

    found_forbidden: List[str] = []
    for phrase in cfg["forbidden"]:
        pat = re.compile(rf"\b{re.escape(phrase)}\b", re.IGNORECASE)
        if pat.search(body):
            found_forbidden.append(phrase)
    if found_forbidden:
        errors.append(f"Forbidden phrase(s) found: {found_forbidden}")

    if errors:
        return False, ["FAIL Numbers/markers: " + "; ".join(errors)]
    return True, [f"PASS Numbers/markers: all {len(REQUIRED_TOKENS)} required tokens, DOI, closing sentence present; 0 forbidden phrases."]


def extract_citations_and_bibitems(tex: str) -> Tuple[Set[str], List[str], Set[str]]:
    body, bib = split_body_bib(tex)
    cited: Set[str] = set()
    for m in re.finditer(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", body):
        for key in m.group(1).split(","):
            k = key.strip()
            if k:
                cited.add(k)
    bibitem_list = [m.group(1).strip() for m in re.finditer(r"\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}", bib)]
    return cited, bibitem_list, set(bibitem_list)


def check_bibliography(tex: str) -> Tuple[bool, List[str], Set[str]]:
    cited, bib_list, bib_set = extract_citations_and_bibitems(tex)
    dups = sorted({k for k in bib_list if bib_list.count(k) > 1})
    undef = sorted(cited - bib_set)
    uncited = sorted(bib_set - cited)
    errors: List[str] = []
    if dups:
        errors.append(f"duplicate \\bibitem: {dups}")
    if undef:
        errors.append(f"undefined \\cite: {undef}")
    if uncited:
        errors.append(f"uncited \\bibitem: {uncited}")
    if errors:
        return False, ["FAIL Bibliography: " + "; ".join(errors)], bib_set
    return True, [f"PASS Bibliography: {len(bib_set)} bibitems, 0 duplicates, 0 undefined, 0 uncited."], bib_set


def check_direct_quotes(tex_body: str) -> Tuple[bool, List[str]]:
    # Match LaTeX double quotes ``...'' and unescaped straight double quotes "..."
    flagged: List[str] = []
    total_quotes = 0
    pattern = re.compile(r"``(.*?)''|(?<!\\)\"([^\"\n]*?)(?<!\\)\"", re.S)
    for m in pattern.finditer(tex_body):
        q = (m.group(1) if m.group(1) is not None else m.group(2)).strip()
        if not q:
            continue
        total_quotes += 1
        words = q.split()
        if len(words) >= 15:
            ln = tex_body[: m.start()].count("\n") + 1
            flagged.append(f"L{ln} ({len(words)}w): \"{q}\"")
    if flagged:
        return False, ["FAIL Quotes (<15 words): " + "; ".join(flagged)]
    return True, [f"PASS Quotes (<15 words): {total_quotes} quoted string(s) checked, all < 15 words."]


def check_pdf_and_compile(lang: str) -> Tuple[bool, List[str]]:
    cfg = LANG_CONFIG[lang]
    pdf_path: Path = cfg["pdf"]
    tex_path: Path = cfg["tex"]
    msgs: List[str] = []
    ok = True

    if not pdf_path.exists():
        return False, [f"FAIL PDF: missing {pdf_path}"]

    # pdfinfo
    pinfo = subprocess.run(["pdfinfo", str(pdf_path)], capture_output=True, text=True)
    if pinfo.returncode != 0:
        return False, [f"FAIL pdfinfo: {pinfo.stderr.strip()}"]
    m_pages = re.search(r"^Pages:\s*(\d+)", pinfo.stdout, re.M)
    m_size = re.search(r"^Page size:\s*([\d.]+)\s*x\s*([\d.]+)\s*pts", pinfo.stdout, re.M)
    pages = int(m_pages.group(1)) if m_pages else -1
    w_pt, h_pt = (float(m_size.group(1)), float(m_size.group(2))) if m_size else (-1.0, -1.0)
    a4_ok = abs(w_pt - 595.28) <= 2.0 and abs(h_pt - 841.89) <= 2.0
    pages_ok = 8 <= pages <= 11
    if pages_ok and a4_ok:
        msgs.append(f"PASS pdfinfo: {pages} pages, A4 ({w_pt:.3f} x {h_pt:.3f} pts).")
    else:
        ok = False
        msgs.append(f"FAIL pdfinfo: pages={pages} (expect 8..11), size={w_pt:.3f}x{h_pt:.3f} pts (expect A4 ~595x842).")

    # pdffonts
    pfonts = subprocess.run(["pdffonts", str(pdf_path)], capture_output=True, text=True)
    if pfonts.returncode != 0:
        ok = False
        msgs.append(f"FAIL pdffonts: {pfonts.stderr.strip()}")
    else:
        type3 = [ln for ln in pfonts.stdout.splitlines()[2:] if "Type 3" in ln]
        nfonts = len([ln for ln in pfonts.stdout.splitlines()[2:] if ln.strip()])
        if not type3:
            msgs.append(f"PASS pdffonts: {nfonts} font entries, 0 Type 3.")
        else:
            ok = False
            msgs.append(f"FAIL pdffonts: found {len(type3)} Type 3 font(s).")

    # Clean /tmp pdflatex compile (2 passes)
    tmp_dir = Path(f"/tmp/chk_paper_{lang}")
    if tmp_dir.exists():
        shutil.rmtree(tmp_dir)
    tmp_dir.mkdir(parents=True, exist_ok=True)
    cmd = [
        "pdflatex",
        "-interaction=nonstopmode",
        "-halt-on-error",
        f"-output-directory={tmp_dir}",
        str(tex_path),
    ]
    compile_ok = True
    for run_idx in (1, 2):
        res = subprocess.run(cmd, cwd=str(tex_path.parent), capture_output=True, text=True)
        if res.returncode != 0:
            compile_ok = False
            ok = False
            tail = "\n".join(res.stdout.splitlines()[-15:])
            msgs.append(f"FAIL pdflatex pass {run_idx} (rc={res.returncode}): {tail}")
            break

    if compile_ok:
        log_path = tmp_dir / f"{tex_path.stem}.log"
        log_txt = log_path.read_text(encoding="latin-1", errors="replace") if log_path.exists() else ""
        undef_refs = re.findall(r"LaTeX Warning: (?:Reference|Citation) .*?undefined.*", log_txt)
        rerun_warns = re.findall(r"LaTeX Warning: Label\(s\) may have changed.*", log_txt)
        tex_errors = re.findall(r"^! .*", log_txt, re.M)
        overfull = re.findall(r"(?:Overfull|Underfull) \\[hv]box .*", log_txt)
        if undef_refs or tex_errors or rerun_warns:
            ok = False
            msgs.append(
                f"FAIL pdflatex log: errors={len(tex_errors)}, undef={len(undef_refs)}, "
                f"rerun={len(rerun_warns)}, boxes={len(overfull)}."
            )
            for item in (tex_errors + undef_refs + rerun_warns)[:8]:
                msgs.append(f"     {item}")
        else:
            msgs.append(f"PASS pdflatex (2 passes in {tmp_dir}): 0 errors, 0 undefined refs/cites, {len(overfull)} Overfull/Underfull boxes.")
            for box in overfull[:10]:
                msgs.append(f"     INFO {box}")

    return ok, msgs


def check_parity() -> Tuple[bool, List[str]]:
    es_path = LANG_CONFIG["es"]["tex"]
    en_path = LANG_CONFIG["en"]["tex"]
    if not es_path.exists() or not en_path.exists():
        missing = [str(p) for p in (es_path, en_path) if not p.exists()]
        return False, [f"FAIL Parity: missing file(s): {missing}"]

    es_tex = strip_comments(es_path.read_text(encoding="utf-8"))
    en_tex = strip_comments(en_path.read_text(encoding="utf-8"))
    es_body, _ = split_body_bib(es_tex)
    en_body, _ = split_body_bib(en_tex)

    errors: List[str] = []
    # Lean theorems
    _, _, es_thms = check_lean_theorems(es_body)
    _, _, en_thms = check_lean_theorems(en_body)
    if es_thms != en_thms:
        errors.append(
            f"Lean theorem diff: ES-only={sorted(es_thms - en_thms)}, EN-only={sorted(en_thms - es_thms)}"
        )

    # Bibliography keys
    _, _, es_bib = extract_citations_and_bibitems(es_tex)
    _, _, en_bib = extract_citations_and_bibitems(en_tex)
    if es_bib != en_bib:
        errors.append(
            f"Bibitem diff: ES-only={sorted(es_bib - en_bib)}, EN-only={sorted(en_bib - es_bib)}"
        )

    # Matrix cells
    es_rows, es_rtot, es_ctot, _ = parse_matrix_table(es_tex)
    en_rows, en_rtot, en_ctot, _ = parse_matrix_table(en_tex)
    if es_rows != en_rows or es_rtot != en_rtot or es_ctot != en_ctot:
        errors.append("Matrix 16x11 mismatch between main_es.tex and main.tex")

    # Required numbers / IDs presence parity
    for tok in REQUIRED_TOKENS:
        in_es = bool(re.search(rf"(?<![A-Za-z0-9]){re.escape(tok)}(?![A-Za-z0-9])", es_tex))
        in_en = bool(re.search(rf"(?<![A-Za-z0-9]){re.escape(tok)}(?![A-Za-z0-9])", en_tex))
        if in_es != in_en:
            errors.append(f"Token parity mismatch for {tok}: ES={in_es}, EN={in_en}")

    if errors:
        return False, ["FAIL Parity ES vs EN: " + "; ".join(errors)]
    return True, [f"PASS Parity ES vs EN: {len(es_thms)} Lean theorems, {len(es_bib)} bibitems, 16x11 matrix, and {len(REQUIRED_TOKENS)} key tokens match."]


def run_lang_checks(lang: str) -> bool:
    cfg = LANG_CONFIG[lang]
    tex_path: Path = cfg["tex"]
    if not tex_path.exists():
        print(f"FAIL Missing LaTeX source: {tex_path}")
        return False

    print(f"=== verificar_paper.py --lang {lang} ({tex_path.relative_to(ROOT)}) ===")
    raw_tex = tex_path.read_text(encoding="utf-8")
    tex = strip_comments(raw_tex)
    body, _ = split_body_bib(tex)

    all_ok = True
    for fn in (
        lambda: check_lean_theorems(body)[:2],
        lambda: check_matrix(tex)[:2],
        lambda: check_required_and_forbidden(raw_tex, lang),
        lambda: check_bibliography(tex)[:2],
        lambda: check_direct_quotes(body),
        lambda: check_pdf_and_compile(lang),
    ):
        ok, msgs = fn()
        all_ok = all_ok and ok
        for m in msgs:
            print(m)
    return all_ok


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify ES/EN surprise-exam papers.")
    parser.add_argument("--lang", choices=["es", "en"], help="Language to verify (es or en).")
    parser.add_argument("--parity", action="store_true", help="Compare main_es.tex vs main.tex.")
    args = parser.parse_args()

    if not args.lang and not args.parity:
        parser.error("Specify --lang es|en and/or --parity")

    ok = True
    if args.lang:
        ok = run_lang_checks(args.lang) and ok
    if args.parity:
        print("=== verificar_paper.py --parity ===")
        pok, pmsgs = check_parity()
        ok = ok and pok
        for m in pmsgs:
            print(m)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())

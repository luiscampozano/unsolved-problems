#!/usr/bin/env python3
"""Generate drop-in LaTeX matrix tables (ES and EN) from matriz_principal.json.

Reads only:
  - resultados/matriz_principal.json
  - resultados/diagnostico_sorpresa_trivial.md (cross-checks the trivial-surprise flags)

Writes:
  - review/f10_insumos/tabla_matriz_es.tex
  - review/f10_insumos/tabla_matriz_en.tex

Run with:
  python3 -I scripts/generar_tabla_latex.py
"""

from __future__ import annotations

import json
import re
from collections import Counter
from pathlib import Path

BASE_DIR = Path(__file__).resolve().parent.parent
MATRIX_PATH = BASE_DIR / "resultados" / "matriz_principal.json"
DIAG_PATH = BASE_DIR / "resultados" / "diagnostico_sorpresa_trivial.md"
OUT_DIR = BASE_DIR / "review" / "f10_insumos"

VERDICT_ORDER = (
    "PASA",
    "FALLO POR DISEÑO",
    "FALLO DESCUBIERTO",
    "FUERA DE ALCANCE",
)

VERDICT_CODE = {
    "PASA": "P",
    "FALLO POR DISEÑO": "FD",
    "FALLO DESCUBIERTO": "F!",
    "FUERA DE ALCANCE": "FA",
}

# Verified totals in resultados/matriz_principal.json (16 x 11 = 176 cells).
# Repo convention: FD = FALLO POR DISEÑO (25), F! = FALLO DESCUBIERTO (26).
EXPECTED_TOTALS = {
    "PASA": 88,
    "FALLO POR DISEÑO": 25,
    "FALLO DESCUBIERTO": 26,
    "FUERA DE ALCANCE": 37,
}

EXPECTED_CONDITIONED = {("F6-KR", "C3")}

TRIVIAL_WITNESS_IDS = frozenset(
    {"F2-Q", "F2-B", "F2-C", "F3-WS", "F3-MIX", "F6-DZ"}
)
MIXED_WITNESS_IDS = frozenset({"F4-TOP", "F6-KR"})

FIDELITY_CODE = {
    "es": {
        "DIRECTA": "D",
        "DIRECTA / INDIRECTA": "D-I",
        "INDIRECTA": "I",
        "RECONSTRUCCIÓN PROPIA": "Pr",
    },
    "en": {
        "DIRECTA": "D",
        "DIRECTA / INDIRECTA": "D-I",
        "INDIRECTA": "I",
        "RECONSTRUCCIÓN PROPIA": "Own",
    },
}


def load_and_validate() -> tuple[dict, set[str]]:
    """Load matriz_principal.json and validate all internal counts and flags."""
    with MATRIX_PATH.open(encoding="utf-8") as fh:
        data = json.load(fh)

    variants = data["variantes"]
    criteria = data["criterios"]
    matrix = data["matriz"]
    totals_meta = data["totales"]

    assert len(variants) == 16, f"Expected 16 variants, got {len(variants)}"
    assert len(criteria) == 11, f"Expected 11 criteria, got {len(criteria)}"

    crit_ids = [c["id"] for c in criteria]
    expected_crits = [f"C{i}" for i in range(1, 10)] + ["C10a", "C10b"]
    assert crit_ids == expected_crits, f"Unexpected criteria order: {crit_ids}"

    global_counts: Counter[str] = Counter()
    col_counts: dict[str, Counter[str]] = {cid: Counter() for cid in crit_ids}
    row_counts: dict[str, Counter[str]] = {}
    conditioned: set[tuple[str, str]] = set()

    for var in variants:
        vid = var["id"]
        assert vid in matrix, f"Missing variant row in matriz: {vid}"
        row = matrix[vid]
        assert set(row.keys()) == set(crit_ids), f"Criteria mismatch in {vid}"

        fid = var["fidelidad"]
        assert fid in FIDELITY_CODE["es"], f"Unknown fidelity in {vid}: {fid}"
        assert var["indirecta_pura"] == (fid == "INDIRECTA"), (
            f"indirecta_pura mismatch in {vid}"
        )
        assert var["reconstruccion_propia_sin_autor"] == (
            fid == "RECONSTRUCCIÓN PROPIA"
        ), f"reconstruccion_propia_sin_autor mismatch in {vid}"

        rc: Counter[str] = Counter()
        for cid in crit_ids:
            cell = row[cid]
            verdict = cell["veredicto"]
            assert verdict in VERDICT_CODE, (
                f"Unknown verdict at ({vid}, {cid}): {verdict}"
            )
            cond = cell.get("condicion", "")
            if cond:
                assert cond == "PASA CONDICIONADO" and verdict == "PASA", (
                    f"Unexpected condicion at ({vid}, {cid}): {verdict} / {cond}"
                )
                conditioned.add((vid, cid))

            global_counts[verdict] += 1
            col_counts[cid][verdict] += 1
            rc[verdict] += 1

        row_counts[vid] = rc
        assert {k: rc[k] for k in VERDICT_ORDER} == {
            k: totals_meta["por_fila"][vid][k] for k in VERDICT_ORDER
        }, f"Row total mismatch for {vid}"

    assert sum(global_counts.values()) == 176
    assert totals_meta["total_casillas"] == 176
    assert {k: global_counts[k] for k in VERDICT_ORDER} == EXPECTED_TOTALS, (
        f"Global totals mismatch: {dict(global_counts)} != {EXPECTED_TOTALS}"
    )
    assert dict(totals_meta["por_veredicto"]) == EXPECTED_TOTALS, (
        f"Metadata totals mismatch: {totals_meta['por_veredicto']}"
    )
    assert conditioned == EXPECTED_CONDITIONED, (
        f"Conditioned cells mismatch: {conditioned} != {EXPECTED_CONDITIONED}"
    )
    assert totals_meta["casillas_condicionadas"] == [
        f"{v}:{c}" for v, c in sorted(conditioned)
    ]

    for cid in crit_ids:
        assert {k: col_counts[cid][k] for k in VERDICT_ORDER} == {
            k: totals_meta["por_columna"][cid][k] for k in VERDICT_ORDER
        }, f"Column total mismatch for {cid}"

    diag_flags = parse_trivial_surprise_diag(DIAG_PATH, {v["id"] for v in variants})
    trivial_from_diag = {
        vid for vid, status in diag_flags.items() if status == "NO"
    }
    mixed_from_diag = {
        vid for vid, status in diag_flags.items() if status == "MIXED"
    }
    assert trivial_from_diag == TRIVIAL_WITNESS_IDS, (
        f"Trivial-surprise set mismatch: {trivial_from_diag} != {TRIVIAL_WITNESS_IDS}"
    )
    assert mixed_from_diag == MIXED_WITNESS_IDS, (
        f"Mixed-surprise set mismatch: {mixed_from_diag} != {MIXED_WITNESS_IDS}"
    )

    return data, trivial_from_diag


def parse_trivial_surprise_diag(path: Path, expected_ids: set[str]) -> dict[str, str]:
    """Parse diagnostico_sorpresa_trivial.md and classify each variant's status."""
    flags: dict[str, str] = {}
    row_re = re.compile(r"^\|\s*`([^`]+)`\s*\|\s*([^|]+?)\s*\|")
    with path.open(encoding="utf-8") as fh:
        for line in fh:
            m = row_re.match(line.strip())
            if not m:
                continue
            vid, ans = m.group(1), m.group(2)
            if vid not in expected_ids:
                continue
            has_no = bool(re.search(r"`NO`", ans))
            has_si = bool(re.search(r"`SÍ`", ans))
            has_na = bool(re.search(r"`NO APLICA`", ans))
            if has_na:
                flags[vid] = "NA"
            elif has_no and has_si:
                flags[vid] = "MIXED"
            elif has_no:
                flags[vid] = "NO"
            elif has_si:
                flags[vid] = "SI"
            else:
                raise AssertionError(f"Unrecognized status for {vid}: {ans!r}")

    assert set(flags.keys()) == expected_ids, (
        f"Diagnostic missing variants: {expected_ids - set(flags.keys())}"
    )
    return flags


def format_cell(cell: dict) -> str:
    """Format a matrix cell verdict code, marking conditional passes with P$^*$."""
    verdict = cell["veredicto"]
    cond = cell.get("condicion", "")
    if cond == "PASA CONDICIONADO":
        assert verdict == "PASA"
        return r"P$^*$"
    return VERDICT_CODE[verdict]


def render_table(data: dict, trivial_ids: set[str], lang: str) -> str:
    """Render a self-contained booktabs table float for ES or EN."""
    assert lang in ("es", "en")
    variants = data["variantes"]
    crit_ids = [c["id"] for c in data["criterios"]]
    matrix = data["matriz"]
    totals = data["totales"]["por_veredicto"]
    col_totals = data["totales"]["por_columna"]
    row_totals = data["totales"]["por_fila"]

    p_tot = totals["PASA"]
    fd_tot = totals["FALLO POR DISEÑO"]
    fexcl_tot = totals["FALLO DESCUBIERTO"]
    fa_tot = totals["FUERA DE ALCANCE"]

    if lang == "es":
        header_comment = (
            "% Generado automaticamente por scripts/generar_tabla_latex.py "
            "desde resultados/matriz_principal.json. No editar a mano."
        )
        caption = (
            r"\caption{Matriz principal: 16 variantes frente a 11 criterios "
            rf"(176 casillas). Totales: {p_tot}~P, {fd_tot}~FD, "
            rf"{fexcl_tot}~F! y {fa_tot}~FA.}}\label{{tab:matriz}}"
        )
        variant_hdr = "Variante"
        criteria_grp = "Criterios"
        total_grp = "Total"
        legend = (
            r"\emph{Veredictos:} "
            r"\textbf{P} = pasa; "
            r"\textbf{FD} = fallo por dise\~no; "
            r"\textbf{F!} = fallo descubierto; "
            r"\textbf{FA} = fuera de alcance; "
            r"\textbf{P$^*$} = pasa condicionado (no es un quinto veredicto; solo F6-KR/C3: "
            r"requiere la hip\'otesis adicional $\neg\mathrm{Pr}_{T,S}(m\neq N)$ o "
            r"$(m=N\to\mathrm{Pr}_{T,S}(m\ge N))$ y $\mathrm{Con}(T,S)$; "
            r"pieza pendiente de revisi\'on humana).\\[2pt]"
            "\n"
            r"\emph{Fidelidad (Fid.):} "
            r"\textbf{D} = directa; "
            r"\textbf{D-I} = mixta (directa/indirecta); "
            r"\textbf{I} = indirecta; "
            r"\textbf{Pr} = reconstrucci\'on propia sin autor publicado encontrado (F3-MIX).\\[2pt]"
            "\n"
            r"\emph{Sorpresa en el testigo principal:} "
            r"$^{\dagger}$~la cl\'ausula de sorpresa no puede fallar en el modelo testigo "
            r"principal (seis variantes: F2-Q, F2-B, F2-C, F3-WS, F3-MIX y F6-DZ). "
            r"Es una propiedad de esos modelos testigo, no de toda soluci\'on posible "
            r"(p.\,ej., F2-Q admite el modelo alternativo \texttt{mQ2\_F9b}, y en F2-C "
            r"se debe a dos clases de equivalencia y no a un mundo sin examen). "
            r"Casos mixtos: F4-TOP (trivial en C1--C2 sin puntos aislados; no trivial en "
            r"C3/C5 y en $N$ d\'ias) y F6-KR (no falla en los dos mundos de "
            r"\texttt{V\_KR\_bloqueo}; s\'i falla en la clase GL con refuerzo). "
            rf"Totales globales: {p_tot}~P / {fd_tot}~FD / {fexcl_tot}~F! / {fa_tot}~FA "
            r"($16\times 11=176$ casillas)."
        )
    else:
        header_comment = (
            "% Auto-generated by scripts/generar_tabla_latex.py "
            "from resultados/matriz_principal.json. Do not edit by hand."
        )
        caption = (
            r"\caption{Main matrix: 16 variants across 11 criteria "
            rf"(176 cells). Totals: {p_tot}~P, {fd_tot}~FD, "
            rf"{fexcl_tot}~F!, and {fa_tot}~FA.}}\label{{tab:matriz}}"
        )
        variant_hdr = "Variant"
        criteria_grp = "Criteria"
        total_grp = "Total"
        legend = (
            r"\emph{Verdicts:} "
            r"\textbf{P} = pass; "
            r"\textbf{FD} = failure by design; "
            r"\textbf{F!} = discovered failure; "
            r"\textbf{FA} = out of scope; "
            r"\textbf{P$^*$} = conditional pass (not a fifth verdict; only F6-KR/C3: "
            r"requires the extra hypothesis $\neg\mathrm{Pr}_{T,S}(m\neq N)$ or "
            r"$(m=N\to\mathrm{Pr}_{T,S}(m\ge N))$ plus $\mathrm{Con}(T,S)$; "
            r"awaiting human review).\\[2pt]"
            "\n"
            r"\emph{Fidelity (Fid.):} "
            r"\textbf{D} = direct; "
            r"\textbf{D-I} = mixed (direct/indirect); "
            r"\textbf{I} = indirect; "
            r"\textbf{Own} = own reconstruction with no published author found (F3-MIX).\\[2pt]"
            "\n"
            r"\emph{Surprise in the main witness:} "
            r"$^{\dagger}$~the surprise clause cannot fail in that variant's main witness "
            r"model (six variants: F2-Q, F2-B, F2-C, F3-WS, F3-MIX, and F6-DZ). "
            r"This is a property of those witness models, not of every possible solution "
            r"(e.g., F2-Q admits the alternative model \texttt{mQ2\_F9b}, and in F2-C "
            r"it arises from two equivalence classes rather than a no-exam world). "
            r"Mixed cases: F4-TOP (trivial in C1--C2 without isolated points; non-trivial "
            r"in C3/C5 and in $N$-day spaces) and F6-KR (cannot fail on the two worlds of "
            r"\texttt{V\_KR\_bloqueo}; fails in the GL class with reinforcement). "
            rf"Global totals: {p_tot}~P / {fd_tot}~FD / {fexcl_tot}~F! / {fa_tot}~FA "
            r"($16\times 11=176$ cells)."
        )

    crit_hdrs = " & ".join(crit_ids)
    fid_map = FIDELITY_CODE[lang]

    body_lines: list[str] = []
    prev_fam = None
    for var in variants:
        vid = var["id"]
        fam = var["familia"]
        if prev_fam is not None and fam != prev_fam:
            body_lines.append(r"\addlinespace[2pt]")
        prev_fam = fam

        label = rf"{vid}$^{{\dagger}}$" if vid in trivial_ids else vid
        fid_code = fid_map[var["fidelidad"]]
        cells = " & ".join(format_cell(matrix[vid][cid]) for cid in crit_ids)
        rc = row_totals[vid]
        rt = " & ".join(str(rc[k]) for k in VERDICT_ORDER)
        body_lines.append(f"{label} & {fam} & {fid_code} & {cells} & {rt} \\\\")

    summary_lines: list[str] = []
    for idx, verdict in enumerate(VERDICT_ORDER):
        code = VERDICT_CODE[verdict]
        vals = " & ".join(str(col_totals[cid][verdict]) for cid in crit_ids)
        tail = [""] * 4
        tail[idx] = str(totals[verdict])
        summary_lines.append(
            f"Total {code} & & & {vals} & {' & '.join(tail)} \\\\"
        )

    lines = [
        header_comment,
        r"\begin{table}[htbp]",
        r"\centering",
        caption,
        r"\vspace{6pt}",
        r"\begingroup",
        r"\small",
        r"\setlength{\tabcolsep}{3.5pt}",
        r"\renewcommand{\arraystretch}{1.14}",
        r"\begin{tabular}{@{}l@{\hspace{7pt}}c@{\hspace{5pt}}c@{\hspace{8pt}}*{11}{c}@{\hspace{8pt}}*{4}{r}@{}}",
        r"\toprule",
        rf" & & & \multicolumn{{11}}{{c}}{{{criteria_grp}}} & \multicolumn{{4}}{{c}}{{{total_grp}}} \\",
        r"\cmidrule(lr){4-14}\cmidrule(l){15-18}",
        rf"{variant_hdr} & Fam. & Fid. & {crit_hdrs} & P & FD & F! & FA \\",
        r"\midrule",
        *body_lines,
        r"\midrule",
        *summary_lines,
        r"\bottomrule",
        r"\end{tabular}",
        r"\endgroup",
        r"\par\vspace{5pt}",
        r"\noindent\begin{minipage}{\linewidth}",
        r"\scriptsize\raggedright",
        legend,
        r"\end{minipage}",
        r"\end{table}",
        "",
    ]
    return "\n".join(lines)


def main() -> None:
    data, trivial_ids = load_and_validate()
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    for lang in ("es", "en"):
        out_path = OUT_DIR / f"tabla_matriz_{lang}.tex"
        out_path.write_text(render_table(data, trivial_ids, lang), encoding="utf-8")
        print(f"Wrote {out_path}")

    tot = data["totales"]["por_veredicto"]
    print(
        "Verified totals: "
        f"{tot['PASA']} P / "
        f"{tot['FALLO POR DISEÑO']} FD / "
        f"{tot['FALLO DESCUBIERTO']} F! / "
        f"{tot['FUERA DE ALCANCE']} FA "
        "(16 x 11 = 176 cells; P* only at F6-KR/C3)"
    )


if __name__ == "__main__":
    main()

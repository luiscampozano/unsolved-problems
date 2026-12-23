#!/usr/bin/env python3
"""
Generador y verificador de la matriz principal (16 x 11, Fase F6b: fidelidad textual).

Regla metodologica (F6b Paso 3):
  traduccion_operativa.md (congelada ANTES de veredictos, l. 71) evalua C4 de M1-Plaus
  sobre K (S5). El cambio a B (KD45) en v2 se decidio despues de ver v1 y fue propuesto
  por la sesion coordinadora (Claude). Por tanto:
    - matriz_principal.{json,md} = v1 corregida SOLO en errores objetivos:
      (1) D5 en C4 (diag_D5 + R1 + T |- bot),
      (2) separacion de filas fusionadas (F1-KM -> D3/D5, F2-BC -> F2-B/F2-C),
      (3) correccion de atribucion de F6b:
          * Kripke (2011) pasa a F3-WS (mismo mecanismo: rechazo de Ret / premisa (9)),
          * se anade F3-BS (propuesta real de Baltag & Smets: sorpresa con B),
          * F3-KB pasa a llamarse F3-MIX ("reconstruccion propia", sin autor publicado).
    - v2 y v3 son analisis de sensibilidad secundarios y NO se modifican.

Lee (solo lectura):
  - lean/teoremas.txt (168 teoremas verificados en Lean 4)
  - resultados/matriz_v1.json (archivada)
  - resultados/matriz_v2.json (sensibilidad secundaria: vara B post-hoc)
  - resultados/matriz_v3.json (sensibilidad secundaria: abogado del diablo '+')

Escribe:
  - resultados/matriz_principal.json
  - resultados/matriz_principal.md

Ejecutar desde problems/philosophy-surprise-exam/:
    python3 -I scripts/generar_matriz_principal.py
"""

from __future__ import annotations

import copy
import itertools
import json
import re
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TEOREMAS_FILE = ROOT / "lean" / "teoremas.txt"
V1_JSON = ROOT / "resultados" / "matriz_v1.json"
V2_JSON = ROOT / "resultados" / "matriz_v2.json"
V3_JSON = ROOT / "resultados" / "matriz_v3.json"
OUT_JSON = ROOT / "resultados" / "matriz_principal.json"
OUT_MD = ROOT / "resultados" / "matriz_principal.md"

P = "PASA"
FD = "FALLO POR DISEÑO"
F_DISC = "FALLO DESCUBIERTO"
FA = "FUERA DE ALCANCE"

VALID_VERDICTS = {P, FD, F_DISC, FA}
VALID_BACKING = {"LEAN", "LEAN+TEXTO", "TEXTO", "ARGUMENTO"}
FAILS = {FD, F_DISC}
SHORT = {P: "P", FD: "FD", F_DISC: "F!", FA: "FA"}

NUC = "SurpriseExam.Nucleo."
F3 = "SurpriseExam.Familia3."
F4T = "SurpriseExam.Familia4TOP."
BAT = "SurpriseExam.Bateria."
F6B = "SurpriseExam.FidelidadF6b."
DF9B = "SurpriseExam.DiagnosticoF9b."

FAMILIES_ORDER = ["F1", "F2", "F3", "F4", "F5", "F6", "F7"]


def cell(veredicto: str, respaldo: str, teoremas: list[str], alcance: str,
         nota: str, cita_diseno: str = "", condicion: str = "") -> dict:
    return {
        "veredicto": veredicto,
        "condicion": condicion,
        "respaldo": respaldo,
        "teoremas": teoremas,
        "cita_diseno": cita_diseno,
        "alcance": alcance,
        "nota": nota,
    }


def fa_cell(motivo: str, alcance: str) -> dict:
    return cell(FA, "TEXTO", [], alcance, motivo)


def load_teoremas() -> set[str]:
    lines = [ln.strip() for ln in TEOREMAS_FILE.read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert len(lines) >= 168, f"Esperados al menos 168 teoremas en teoremas.txt, leidos {len(lines)}"
    assert len(lines) == len(set(lines)), "Duplicados en teoremas.txt"
    return set(lines)


def build_f3_bs_row() -> dict[str, dict]:
    """Fila F3-BS: propuesta real de Baltag & Smets (sorpresa medida con creencia B)."""
    return {
        "C1": cell(
            FD, "LEAN+TEXTO",
            [F3 + "F3KB_colapso_RM_doxastico", F6B + "F3BS_punto_fijo_lineal"],
            "ModeloPlaus W N (∀ N ≥ 1, sorpresa S_B medida con B) y punto fijo m_BS_lineal N",
            "En todo ModeloPlaus W N se refuta B_0(E ∧ S_B); en m_BS_lineal N vale K ¬S_B (anuncio insatisfacible tipo Moore).",
            "Baltag (2009), slides 48, 61–62, 65; Marcoci (2010), §3.3–3.4 pp. 42–43 (anuncio insatisfacible tipo Moore).",
        ),
        "C2": cell(
            FD, "LEAN+TEXTO",
            [F6B + "F3BS_punto_fijo_lineal"],
            "Modelo canónico m_BS_lineal N (∀ N ≥ 1, 0 ← 1 ← … ← N − 1)",
            "En el punto fijo lineal falla S_B en todo día w : Fin N; el examen nunca sorprende tras la actualización.",
            "Baltag (2009), slides 61–62, 65; Marcoci (2010), §3.4(2) p. 43 (en el punto fijo lineal el examen nunca sorprende).",
        ),
        "C3": cell(
            P, "LEAN",
            [F6B + "F3BS_punto_fijo_lineal"],
            "Operador B_0 en m_BS_lineal N (∀ N ≥ 2; fila añadida en F6b, posterior al congelamiento de traduccion_operativa.md)",
            "En m_BS_lineal N (N ≥ 2), R_B 0 restringe estrictamente {0..N−1} a {0}, aprendiendo B_0 E_0 ∧ K ¬S_B (Baltag 2009 slide 70; traduccion_operativa.md l. 59). Aviso H5 (F9b): F3-BS se creó en F6b (después de congelar traduccion_operativa.md); se mantiene P y se muestra sensibilidad con C3 = FD en la tabla H2–H8 (no altera consistencia ni pares porque F3-BS es inconsistente en C1/C2).",
        ),
        "C4": cell(
            P, "LEAN",
            [F3 + "F3KB_K_es_S5_Obs_Ret", BAT + "Bateria_M1_C4_clasica_y_cierre"],
            "Componente K (S5) de ModeloPlaus W N conforme a traduccion_operativa.md l. 71",
            "Evaluada sobre K (S5) conforme a traduccion_operativa.md l. 71 (congelada antes de veredictos). Sensibilidad bajo vara B de v2: FD porque ¬T_B (F3BS_punto_fijo_lineal; Baltag 2009 slides 10, 27; Marcoci 2010 p. 42 n. 5).",
        ),
        "C5": cell(
            FD, "LEAN+TEXTO",
            [F3 + "F3KB_colapso_RM_doxastico", F6B + "F3BS_punto_fijo_lineal"],
            "ModeloPlaus W N (∀ N ≥ 1) y punto fijo de upgradeRadicalBS",
            "Tras la actualización radical ⇑(S_B), el punto fijo lineal satisface K ¬S_B (sin vigencia de la sorpresa).",
            "Baltag (2009), slides 48, 61–62; Marcoci (2010), §3.3 p. 43 (K¬surprise tras la actualización).",
        ),
        "C6": cell(
            FD, "LEAN+TEXTO",
            [F3 + "F3KB_colapso_RM_doxastico", F6B + "F3BS_punto_fijo_lineal"],
            "Instancia N = 1 de ModeloPlaus W 1 y m_BS_lineal 1",
            "Para N = 1, B_0(E ∧ S_B) colapsa en todo ModeloPlaus y en m_BS_lineal 1 falla S_B en el único día.",
            "Baltag (2009), slide 48; Marcoci (2010), §3.3 p. 43 ('even on Monday!', incluye N = 1).",
        ),
        "C7": cell(
            FD, "LEAN+TEXTO",
            [F3 + "F3KB_colapso_RM_doxastico", F6B + "F3BS_punto_fijo_lineal"],
            "m_BS_lineal N sobre Fin N (sin mundo sin examen, L = D; ∀ N ≥ 1)",
            "Sin mundo sin examen (L = D), B_0(E ∧ S_B) sigue refutado en todo ModeloPlaus y K ¬S_B vale en todo día.",
            "Baltag (2009), slides 47–48 (asume K(⋁ i), i.e., L = D sin mundo sin examen); Marcoci (2010), §3.3 p. 43 y §3.4(7) p. 44.",
        ),
        "C8": cell(
            F_DISC, "LEAN",
            [F6B + "F3BS_C8_colapso_doxastico"],
            "Modelo2A W con creencias doxásticas Ba, Bb (D_a + 4_a, sin T ni D_b)",
            "En todo modelo doxástico de 2 agentes con D_a y 4_a (sin T ni D_b), Ba(‡_B) ∧ Ba(Bb(‡_B)) deriva False (0 axiomas).",
        ),
        "C9": cell(
            F_DISC, "LEAN",
            [F6B + "F3BS_C9_condicional_colapso"],
            "ModeloPlaus W N (∀ N ≥ 1, con a lo sumo un examen por mundo)",
            "En todo ModeloPlaus W N (∀ N ≥ 1, con a lo sumo un examen por mundo), B_0(E → S_cond_B) fuerza B_0(¬E_exacto) e impide E_exacto ∧ AnuncioCond_B.",
        ),
        "C10a": fa_cell(
            "Regla H4 (F9b), análoga a F4-PAL/C10a (traduccion_operativa.md l. 169): evita duplicar el fallo de C1 (FD), ya que B_0(E ∧ S_B) colapsa en todo ModeloPlaus W N (F3KB_colapso_RM_doxastico) aun cuando K cumple Ret_global. Nota: en m_BS_lineal N (N ≥ 2) sí falla Ret_B (F3BS_punto_fijo_lineal).",
            "ModeloPlaus W N (no duplicación de C1 = FD; ver traduccion_operativa.md l. 169)",
        ),
        "C10b": fa_cell(
            "Horizonte temporal finito Fin N y plausibilidad en Nat, sin topología evidencial ni d_∞.",
            "Formalismo M1-Plaus",
        ),
    }


def build_f3_mix_row(v2_f3kb: dict[str, dict]) -> dict[str, dict]:
    """Fila F3-MIX: antigua F3-KB renombrada a 'reconstrucción propia' con C4 sobre K."""
    row = copy.deepcopy(v2_f3kb)
    replacements = [
        ("; INDIRECTA, vara B", "; reconstrucción propia, sin autor publicado"),
        ("; INDIRECTA", "; reconstrucción propia, sin autor publicado"),
        (" (INDIRECTA)", " (reconstrucción propia, sin autor publicado)"),
        ("en F3-KB", "en F3-MIX (reconstrucción propia)"),
    ]
    for cid, c in row.items():
        if cid == "C4":
            continue
        for old, new in replacements:
            c["alcance"] = c["alcance"].replace(old, new)
            c["nota"] = c["nota"].replace(old, new)
        c["alcance"] = c["alcance"].replace("F3-KB", "F3-MIX")
        c["nota"] = c["nota"].replace("F3-KB", "F3-MIX")
    row["C4"] = cell(
        P, "LEAN",
        [BAT + "Bateria_M1_C4_clasica_y_cierre", F3 + "F3KB_K_es_S5_Obs_Ret"],
        "Componente K (S5) de ModeloPlaus W N (reconstrucción propia; traduccion_operativa.md l. 71)",
        "Evaluada sobre K (S5) por la regla congelada antes de veredictos (traduccion_operativa.md l. 71). Sensibilidad en v2 (vara B post-hoc): C4 = FD porque ¬T_B. Coste exploratorio fuera de batería: si la sorpresa se mide con B, colapsa (F3KB_colapso_RM_doxastico).",
    )
    return row


def build_principal(v2_data: dict) -> tuple[list[dict], dict[str, dict[str, dict]]]:
    v2_vars = v2_data["variantes"]
    v2_matrix = v2_data["matriz"]

    vars_out: list[dict] = []
    matrix_out: dict[str, dict[str, dict]] = {}

    for v in v2_vars:
        vid = v["id"]
        if vid == "F3-KB":
            continue
        entry = copy.deepcopy(v)
        entry["reconstruccion_propia_sin_autor"] = False
        if vid == "F3-WS":
            entry["nombre"] = "Wright–Sudbury (1977) / Kripke (2011) — pérdida de conocimiento (sin Ret)"
            entry["fidelidad"] = "DIRECTA"
            entry["indirecta_pura"] = False
            entry["procedencia"] = (
                "DIRECTA: Wright & Sudbury (1977, pp. 49–53) + "
                "Kripke (2011, pp. 30–40, rechazo de premisa (9) / retención)"
            )
        vars_out.append(entry)
        row_copy = copy.deepcopy(v2_matrix[vid])
        if vid == "F3-WS":
            # H2 (F9b): rechazo explícito de Ret / d(iv) / premisa (9) -> FALLO POR DISEÑO
            row_copy["C10a"] = cell(
                FD, "LEAN+TEXTO",
                [F3 + "F3WS_coste_chihara_C10a"],
                "Variante F3-WS bajo Ret_global externo",
                "Corrección H2 (F9b): Wright & Sudbury y Kripke rechazan explícitamente la retención (d(iv) / premisa (9)), por lo que imponer Ret_global produce FALLO POR DISEÑO (no descubierto).",
                "Wright & Sudbury (1977), pp. 53, 56 ('So it appears that the invalid d(iv) is indeed the crux of the puzzle'; 'derivable from what is given only by recourse to a rule, d(iv), which is invalid for this interpretation of the D-operators.'); Kripke (2011), pp. 35–38 (rechazo explícito de la premisa (9) de retención, 'the basic fallacy in the argument').",
            )
        elif vid == "F2-B":
            # H3 (F9b): citar choque_general_D (acorde con KD4 de Binkley), no el teorema con T
            row_copy["C10a"] = cell(
                F_DISC, "LEAN",
                [NUC + "choque_general_D"],
                "Variante F2-B (A5c, marco KD4: D + KK + Obs) con Ret_global impuesto",
                "Corrección H3 (F9b): se cita Nucleo.choque_general_D (acorde con D en KD4 de Binkley, sin requerir T); exigir Ret_global junto con Obs, KK, D y K_0 Anuncio produce contradicción.",
            )
        elif vid == "F2-Q":
            # H6 (F9b): mantener F! por regla congelada (traduccion_operativa.md l. 58), acotado a m_F2Q N
            row_copy["C3"] = cell(
                F_DISC, "LEAN",
                [
                    BAT + "Bateria_F2Q_C3_mF2Q_no_reduce",
                    DF9B + "DiagF9b_F2Q_mQ2_reduce",
                    "SurpriseExam.Familia2.F2Q_coste_KE_ultimo_dia",
                    "SurpriseExam.Familia2.F2Q_coste_KE_n1",
                ],
                "Modelo testigo m_F2Q N (regla congelada traduccion_operativa.md l. 58); NO es imposibilidad general de la variante F2-Q",
                "En m_F2Q N, R 0 es universal sobre Fin (N+1): no elimina ningún mundo (tampoco wnone). Si se añade K_0 E, colapsan el último día y N = 1. Aviso H6 (F9b): mQ2_F9b (DiagF9b_F2Q_mQ2_reduce) sí descarta el día 1 (¬R 0 0 1) con sorpresa no trivial (¬S 1), pero sigue sin descartar wnone = 2 (R 0 0 2) y falla K_0 E. Los 7 pares LOO bajan a 0 si esta casilla pasa a FA o PASA.",
            )
        matrix_out[vid] = row_copy

        if vid == "F3-WS":
            vars_out.append({
                "id": "F3-BS",
                "familia": "F3",
                "formalismo": "M1-Plaus",
                "fidelidad": "DIRECTA / INDIRECTA",
                "indirecta_pura": False,
                "reconstruccion_propia_sin_autor": False,
                "procedencia": (
                    "DIRECTA: Baltag (2009, slides 47–48, 60–70) y Marcoci (2010, cap. 3, pp. 41–45); "
                    "INDIRECTA: Baltag & Smets (LORI 2025, LNCS 16010, pp. 34–50, sin copia abierta)"
                ),
                "vara": (
                    "B_t (KD45 de plausibilidad) tanto para el anuncio como para la sorpresa S_B; "
                    "C4 sobre K (S5) por traduccion_operativa.md l. 71 (sensibilidad C4 sobre B = FD)"
                ),
                "nombre": "Baltag & Smets (2009 / Marcoci 2010 cap. 3 / LORI 2025) — sorpresa con B",
            })
            matrix_out["F3-BS"] = build_f3_bs_row()

            vars_out.append({
                "id": "F3-MIX",
                "familia": "F3",
                "formalismo": "M1-Plaus",
                "fidelidad": "RECONSTRUCCIÓN PROPIA",
                "indirecta_pura": False,
                "reconstruccion_propia_sin_autor": True,
                "procedencia": (
                    "RECONSTRUCCIÓN PROPIA (sin autor publicado encontrado tras revisar Marcoci 2010 "
                    "cap. 3–4, Baltag 2009, Kripke 2011, Wright–Sudbury 1977, Binkley 1968, Williams 2007, "
                    "Holliday y Olin). En v1–v3 figuraba mal atribuida como F3-KB a Kripke / Baltag–Smets."
                ),
                "vara": (
                    "Mixta según traduccion_operativa.md l. 71 (congelada antes de veredictos): "
                    "B_0 (KD45) recibe el anuncio, K (S5) define la sorpresa S_K y evalúa C4"
                ),
                "nombre": "Híbrida K/B (antigua F3-KB) — reconstrucción propia sin autor publicado",
            })
            matrix_out["F3-MIX"] = build_f3_mix_row(v2_matrix["F3-KB"])

    assert len(vars_out) == 16
    return vars_out, matrix_out


def validate_matrix(matrix: dict[str, dict[str, dict]], var_ids: list[str],
                    crit_ids: list[str], teoremas: set[str],
                    expected_cells: int, allow_cond_count: int = 1) -> tuple[dict, dict, dict]:
    errors: list[str] = []
    if set(matrix.keys()) != set(var_ids):
        errors.append(f"Variantes no coinciden: {set(matrix.keys()) ^ set(var_ids)}")
    if "F5-NC" in matrix:
        errors.append("F5-NC no debe estar en la matriz principal.")

    row_totals: dict[str, dict[str, int]] = {}
    col_totals: dict[str, dict[str, int]] = {c: {v: 0 for v in [P, FD, F_DISC, FA]} for c in crit_ids}
    global_totals = {v: 0 for v in [P, FD, F_DISC, FA]}
    backing_totals: Counter[str] = Counter()
    total_cells = 0
    arg_only_cells: list[str] = []
    cond_cells: list[str] = []
    cite_pat = re.compile(r"(p\.|pp\.|§|cap\.|slide|slides)", re.IGNORECASE)

    for vid in var_ids:
        row = matrix[vid]
        if set(row.keys()) != set(crit_ids):
            errors.append(f"Criterios no coinciden en {vid}")
        rt = {v: 0 for v in [P, FD, F_DISC, FA]}
        for cid in crit_ids:
            c = row[cid]
            total_cells += 1
            ver = c["veredicto"]
            resp = c["respaldo"]
            thms = c["teoremas"]
            cita = c["cita_diseno"]
            cond = c.get("condicion", "")
            if ver not in VALID_VERDICTS:
                errors.append(f"({vid},{cid}): veredicto inválido {ver!r}")
            if resp not in VALID_BACKING:
                errors.append(f"({vid},{cid}): respaldo inválido {resp!r}")
            for t in thms:
                if t not in teoremas:
                    errors.append(f"({vid},{cid}): teorema inexistente en teoremas.txt: {t}")
            if ver == FD and (not cita.strip() or not cite_pat.search(cita)):
                errors.append(f"({vid},{cid}): FD sin cita con página/sección/slide: {cita!r}")
            if ver == FD and resp != "LEAN+TEXTO":
                errors.append(f"({vid},{cid}): FD requiere LEAN+TEXTO, obtuvo {resp!r}")
            if ver in {P, F_DISC} and (resp not in {"LEAN", "LEAN+TEXTO"} or not thms):
                errors.append(f"({vid},{cid}): {ver} requiere respaldo LEAN y teoremas")
            if resp == "ARGUMENTO":
                arg_only_cells.append(f"{vid}:{cid}")
            if cond:
                if cond != "PASA CONDICIONADO" or ver != P:
                    errors.append(f"({vid},{cid}): condicion inválida {cond!r} con veredicto {ver!r}")
                cond_cells.append(f"{vid}:{cid}")
            rt[ver] += 1
            col_totals[cid][ver] += 1
            global_totals[ver] += 1
            backing_totals[resp] += 1
        row_totals[vid] = rt

    if total_cells != expected_cells:
        errors.append(f"Total de casillas {total_cells} != {expected_cells}")
    if arg_only_cells:
        errors.append(f"Casillas ARGUMENTO no permitidas: {arg_only_cells}")
    if len(cond_cells) != allow_cond_count:
        errors.append(f"Esperadas {allow_cond_count} casillas PASA CONDICIONADO, hay {cond_cells}")
    if sum(global_totals.values()) != expected_cells:
        errors.append("Suma global de veredictos no cuadra.")
    if sum(backing_totals.values()) != expected_cells:
        errors.append("Suma global de respaldos no cuadra.")
    if errors:
        raise AssertionError("Errores de validación:\n  - " + "\n  - ".join(errors))

    return row_totals, col_totals, {
        "total_casillas": total_cells,
        "por_veredicto": global_totals,
        "por_respaldo": dict(backing_totals),
        "casillas_argumento": arg_only_cells,
        "casillas_condicionadas": cond_cells,
    }


def verdict_of(cell_dict: dict, drop_kr_cond: bool) -> str:
    if drop_kr_cond and cell_dict.get("condicion") == "PASA CONDICIONADO":
        return FA
    return cell_dict["veredicto"]


def is_consistent(matrix: dict[str, dict[str, dict]], vid: str, crit_ids: list[str],
                  drop_kr_cond: bool) -> bool:
    return any(verdict_of(matrix[vid][c], drop_kr_cond) == P for c in ["C1", "C2"] if c in crit_ids)


def has_no_fails(matrix: dict[str, dict[str, dict]], vid: str, crit_ids: list[str],
                 drop_kr_cond: bool) -> bool:
    return all(verdict_of(matrix[vid][c], drop_kr_cond) not in FAILS for c in crit_ids)


def strict_incomparable(matrix: dict[str, dict[str, dict]], a: str, b: str,
                        crit_ids: list[str], drop_kr_cond: bool) -> bool:
    a_beats = any(
        verdict_of(matrix[a][c], drop_kr_cond) == P and verdict_of(matrix[b][c], drop_kr_cond) in FAILS
        for c in crit_ids
    )
    b_beats = any(
        verdict_of(matrix[b][c], drop_kr_cond) == P and verdict_of(matrix[a][c], drop_kr_cond) in FAILS
        for c in crit_ids
    )
    return a_beats and b_beats


def apply_f4top_solo_n_dias(matrix: dict[str, dict[str, dict]]) -> dict[str, dict[str, dict]]:
    m = copy.deepcopy(matrix)
    row = m["F4-TOP"]
    for c in ["C1", "C2", "C3", "C5", "C6", "C7", "C9"]:
        row[c] = cell(
            F_DISC, "LEAN", [F4T + "F4TOP_N_dias_nucleo_vacio"],
            "Lectura solo N días (baseDias N hN)",
            "d_∞ vacío en la topología discreta de N días.",
        )
    row["C10b"] = fa_cell("Solo N días es finito; no incluye espacio infinito.", "baseDias N hN")
    return m


def apply_f3bs_sensitivity(matrix: dict[str, dict[str, dict]], vara_b_c4: bool,
                           c3_exige_anuncio: bool) -> dict[str, dict[str, dict]]:
    m = copy.deepcopy(matrix)
    row = m["F3-BS"]
    if vara_b_c4:
        row["C4"] = cell(
            FD, "LEAN+TEXTO", [F6B + "F3BS_punto_fijo_lineal"],
            "Sensibilidad F3-BS: C4 evaluada sobre B (KD45)",
            "Bajo vara B, ¬T_B da FALLO POR DISEÑO.",
            "Baltag (2009), slides 10, 27; Marcoci (2010), p. 42 n. 5.",
        )
    if c3_exige_anuncio:
        row["C3"] = cell(
            FD, "LEAN+TEXTO", [F3 + "F3KB_colapso_RM_doxastico", F6B + "F3BS_punto_fijo_lineal"],
            "Sensibilidad F3-BS: C3 exige supervivencia del anuncio",
            "Como el punto fijo satisface K ¬S_B, si C3 exige consistencia del anuncio pasa a FD.",
            "Baltag (2009), slides 48, 61–62; Marcoci (2010), p. 43.",
        )
    return m


def eval_11_5_a(matrix: dict[str, dict[str, dict]], vars_list: list[dict],
                crit_ids: list[str], drop_kr_cond: bool = False) -> dict:
    var_ids = [v["id"] for v in vars_list]
    consistent = [v for v in var_ids if is_consistent(matrix, v, crit_ids, drop_kr_cond)]
    pasa_todas = [v for v in var_ids if all(verdict_of(matrix[v][c], drop_kr_cond) == P for c in crit_ids)]
    sin_fallos = [v for v in consistent if has_no_fails(matrix, v, crit_ids, drop_kr_cond)]

    # Agrupación por familias (presentando AMBAS agregaciones sin elegir)
    by_fam: dict[str, list[str]] = {}
    for v in vars_list:
        by_fam.setdefault(v["familia"], []).append(v["id"])
    fams_present = [f for f in FAMILIES_ORDER if f in by_fam]

    fam_detail: dict[str, dict] = {}
    fam_existencial: list[str] = []
    fam_conj_consistentes: list[str] = []
    fam_conj_todas: list[str] = []
    fam_consistentes: list[str] = []

    for f in fams_present:
        f_vars = by_fam[f]
        f_cons = [v for v in f_vars if v in consistent]
        f_sf = [v for v in f_cons if v in sin_fallos]
        if f_cons:
            fam_consistentes.append(f)
        ex_ok = len(f_sf) > 0
        conj_cons_ok = len(f_cons) > 0 and all(v in sin_fallos for v in f_cons)
        conj_all_ok = len(f_vars) > 0 and all((v in consistent and v in sin_fallos) for v in f_vars)
        if ex_ok:
            fam_existencial.append(f)
        if conj_cons_ok:
            fam_conj_consistentes.append(f)
        if conj_all_ok:
            fam_conj_todas.append(f)
        fam_detail[f] = {
            "variantes": f_vars,
            "consistentes": f_cons,
            "sin_fallos": f_sf,
            "existencial": ex_ok,
            "conjuntiva_consistentes": conj_cons_ok,
            "conjuntiva_todas": conj_all_ok,
        }

    return {
        "n_variantes": len(var_ids),
        "n_consistentes": len(consistent),
        "n_familias": len(fams_present),
        "n_familias_consistentes": len(fam_consistentes),
        "familias_consistentes": fam_consistentes,
        "nivel_variante": {
            "pasa_todas_11": pasa_todas,
            "sin_fallos": sin_fallos,
            "cumple_unica_sin_fallos": len(sin_fallos) == 1,
        },
        "nivel_familia": {
            "existencial_sin_fallos": fam_existencial,
            "cumple_unica_existencial": len(fam_existencial) == 1,
            "conjuntiva_consistentes_sin_fallos": fam_conj_consistentes,
            "cumple_unica_conjuntiva_consistentes": len(fam_conj_consistentes) == 1,
            "conjuntiva_todas_sin_fallos": fam_conj_todas,
            "cumple_unica_conjuntiva_todas": len(fam_conj_todas) == 1,
            "detalle": fam_detail,
        },
        "segunda_clausula_todas_rivales_inconsistentes": len(consistent) <= 1,
    }


def analyze_scenario(name: str, matrix: dict[str, dict[str, dict]], var_ids: list[str],
                     crit_ids: list[str], drop_kr_cond: bool = False,
                     fam_map: dict[str, str] | None = None) -> dict:
    consistent = [v for v in var_ids if is_consistent(matrix, v, crit_ids, drop_kr_cond)]
    pasa_todas = [v for v in var_ids if all(verdict_of(matrix[v][c], drop_kr_cond) == P for c in crit_ids)]
    sin_fallos = [v for v in consistent if has_no_fails(matrix, v, crit_ids, drop_kr_cond)]

    pairs = [
        (a, b) for a, b in itertools.combinations(consistent, 2)
        if strict_incomparable(matrix, a, b, crit_ids, drop_kr_cond)
    ]

    loo_crit = {}
    surviving = set(pairs)
    for drop_c in crit_ids:
        sub_c = [c for c in crit_ids if c != drop_c]
        sub_sf = [v for v in consistent if has_no_fails(matrix, v, sub_c, drop_kr_cond)]
        sub_pairs = {
            (a, b) for a, b in itertools.combinations(consistent, 2)
            if strict_incomparable(matrix, a, b, sub_c, drop_kr_cond)
        }
        surviving &= sub_pairs
        loo_crit[drop_c] = {
            "sin_fallos": sub_sf,
            "n_pares": len(sub_pairs),
        }

    loo_var = {}
    for drop_v in var_ids:
        sub_cons = [v for v in consistent if v != drop_v]
        sub_pairs_base = [
            (a, b) for a, b in itertools.combinations(sub_cons, 2)
            if strict_incomparable(matrix, a, b, crit_ids, drop_kr_cond)
        ]
        sub_surv = set(sub_pairs_base)
        min_pares = len(sub_pairs_base)
        for drop_c in crit_ids:
            sub_c = [c for c in crit_ids if c != drop_c]
            sp = {
                (a, b) for a, b in itertools.combinations(sub_cons, 2)
                if strict_incomparable(matrix, a, b, sub_c, drop_kr_cond)
            }
            sub_surv &= sp
            min_pares = min(min_pares, len(sp))
        loo_var[drop_v] = {
            "n_pares_base": len(sub_pairs_base),
            "min_pares_loo_c": min_pares,
            "n_sobreviven_loo_c": len(sub_surv),
        }

    out = {
        "nombre": name,
        "n_variantes": len(var_ids),
        "n_consistentes": len(consistent),
        "consistentes": consistent,
        "pasa_todas": pasa_todas,
        "sin_fallos": sin_fallos,
        "n_pares": len(pairs),
        "pares": [list(p) for p in pairs],
        "n_sobreviven_loo": len(surviving),
        "sobreviven_loo": [list(p) for p in sorted(surviving)],
        "loo_criterios": loo_crit,
        "loo_variantes": loo_var,
    }
    if fam_map is not None:
        interfam = [p for p in pairs if fam_map[p[0]] != fam_map[p[1]]]
        intrafam = [p for p in pairs if fam_map[p[0]] == fam_map[p[1]]]
        surv_sorted = sorted(surviving)
        surv_inter = [p for p in surv_sorted if fam_map[p[0]] != fam_map[p[1]]]
        surv_intra = [p for p in surv_sorted if fam_map[p[0]] == fam_map[p[1]]]
        fams_cons = sorted({fam_map[v] for v in consistent})
        fp = {tuple(sorted((fam_map[a], fam_map[b]))) for a, b in interfam}
        out.update({
            "n_pares_interfamilia": len(interfam),
            "n_pares_misma_familia": len(intrafam),
            "pares_misma_familia": [list(p) for p in intrafam],
            "n_sobreviven_loo_interfamilia": len(surv_inter),
            "n_sobreviven_loo_misma_familia": len(surv_intra),
            "sobreviven_loo_misma_familia": [list(p) for p in surv_intra],
            "n_pares_familias": len(fp),
            "total_pares_familias": len(fams_cons) * (len(fams_cons) - 1) // 2,
        })
    return out


def compute_audit_sensitivity(matrix: dict[str, dict[str, dict]], vars_list: list[dict],
                              crit_ids: list[str]) -> list[dict]:
    fam_map = {v["id"]: v["familia"] for v in vars_list}
    ids_16 = [v["id"] for v in vars_list]
    ids_15 = [v["id"] for v in vars_list if v["id"] != "F3-MIX"]

    def run_case(label: str, changes: list[tuple[str, str, str]]) -> dict:
        m = copy.deepcopy(matrix)
        for vid, cid, ver in changes:
            m[vid][cid] = copy.deepcopy(m[vid][cid])
            m[vid][cid]["veredicto"] = ver

        def summarize(ids: list[str]) -> dict:
            cons = [v for v in ids if is_consistent(m, v, crit_ids, False)]
            fams_cons = sorted({fam_map[v] for v in cons})
            total_fam_pairs = len(fams_cons) * (len(fams_cons) - 1) // 2
            pairs = [
                (a, b) for a, b in itertools.combinations(cons, 2)
                if strict_incomparable(m, a, b, crit_ids, False)
            ]
            interfam_pairs = [(a, b) for a, b in pairs if fam_map[a] != fam_map[b]]
            surviving = set(pairs)
            for drop_c in crit_ids:
                sub_c = [c for c in crit_ids if c != drop_c]
                surviving &= {
                    (a, b) for a, b in itertools.combinations(cons, 2)
                    if strict_incomparable(m, a, b, sub_c, False)
                }
            surv_interfam = [p for p in surviving if fam_map[p[0]] != fam_map[p[1]]]
            fp = {tuple(sorted((fam_map[a], fam_map[b]))) for a, b in interfam_pairs}
            clean = [v for v in cons if has_no_fails(m, v, crit_ids, False)]
            return {
                "n_consistentes": len(cons),
                "n_pares": len(pairs),
                "n_pares_interfamilia": len(interfam_pairs),
                "n_sobreviven_loo": len(surviving),
                "n_sobreviven_loo_interfamilia": len(surv_interfam),
                "n_pares_familias": len(fp),
                "total_pares_familias": total_fam_pairs,
                "sin_fallos": clean,
            }

        return {
            "escenario": label,
            "con_f3mix_16": summarize(ids_16),
            "sin_f3mix_15": summarize(ids_15),
        }

    h5_h8 = [
        ("F3-BS", "C3", FD),
        ("F1-HM", "C5", FD),
        ("F4-TOP", "C6", FD),
        ("F4-TOP", "C7", FD),
    ]
    return [
        run_case("Base corregida F9b (`H2, H3, H4`)", []),
        run_case("`+ H5 (F3-BS/C3=FD) + H8 (F1-HM/C5=FD, F4-TOP/C6–C7=FD)`", h5_h8),
        run_case("`+ H5 + H8 + F6-KR/C4=FA`", h5_h8 + [("F6-KR", "C4", FA)]),
        run_case("`H6: F2-Q/C3=FA` (desde base F9b)", [("F2-Q", "C3", FA)]),
        run_case("`H6: F2-Q/C3=PASA` (desde base F9b)", [("F2-Q", "C3", P)]),
    ]


def fmt_cell(c: dict) -> str:
    s = SHORT[c["veredicto"]]
    if c.get("condicion") == "PASA CONDICIONADO":
        s += "*"
    return s


def fmt_list(xs: list[str]) -> str:
    return ", ".join(f"`{x}`" for x in xs) if xs else "ninguna"


def render_md(data: dict) -> str:
    crit_ids = [c["id"] for c in data["criterios"]]
    vars_list = data["variantes"]
    mat = data["matriz"]
    rt = data["totales"]["por_fila"]
    gt = data["totales"]["por_veredicto"]
    br = data["totales"]["por_respaldo"]
    lines: list[str] = []

    lines.append("# Matriz principal certificada (`16 × 11`, Fase F6b + correcciones F9b)")
    lines.append("")
    lines.append("- **Rama:** `antigravity/examen-sorpresa`.")
    lines.append("- **Regla anti-sesgo (por qué esta es la matriz principal):** `resultados/traduccion_operativa.md` (congelada **antes** de asignar veredictos, línea 71) evalúa `C4` de `M1-Plaus` sobre `K` (`S5`). El cambio a `B` (`KD45`) en `v2` se decidió *después* de ver `v1` y fue propuesto por la sesión coordinadora (Claude). Por tanto:")
    lines.append("  - **`matriz_principal.{json,md}`** es **`v1` corregida solo en errores objetivos**: `(F1-KM-D5, C4) = FD`, separación de filas fusionadas (`F1-KM → D3/D5`, `F2-BC → F2-B/F2-C`), corrección de atribución de F6b y desviación fechada de F9b (`2026-12-22`: `H2`, `H3`, `H4` más notas `H5`, `H6` y tabla `H8`).")
    lines.append("  - **`matriz_v2.{json,md}`** (vara `B` post-hoc en `C4`) y **`matriz_v3.{json,md}`** (abogado del diablo `+` y `CARTERA SOLO '+'`) se conservan intactas como **análisis de sensibilidad secundarios**.")
    lines.append(f"- **Teoremas verificados en Lean 4:** `{data['n_teoremas_leidos']}/{data['n_teoremas_leidos']}` (`lean/teoremas.txt`).")
    lines.append("- **Leyenda:** `P` = `PASA`, `FD` = `FALLO POR DISEÑO`, `F!` = `FALLO DESCUBIERTO`, `FA` = `FUERA DE ALCANCE`, `P*` = `PASA` con columna aparte `Condición: PASA CONDICIONADO` (`(F6-KR, C3)`).")
    lines.append(f"- **Totales globales (`16 × 11 = {data['totales']['total_casillas']}` casillas):** **`{gt[P]} P / {gt[FD]} FD / {gt[F_DISC]} F! / {gt[FA]} FA`** (`LEAN`: `{br.get('LEAN', 0)}`, `LEAN+TEXTO`: `{br.get('LEAN+TEXTO', 0)}`, `TEXTO`: `{br.get('TEXTO', 0)}`, `ARGUMENTO`: `{br.get('ARGUMENTO', 0)}`).")
    lines.append("")

    lines.append("## 1. Correcciones de atribución (F6b) y desviación fechada F9b (sin editar `textos/citas.md`)")
    lines.append("")
    lines.append("| Variante | Cambio en F6b | Procedencia verificada |")
    lines.append("|---|---|---|")
    lines.append("| **`F3-WS`** | Incorpora a **Kripke (2011)** (antes mal ubicado en `F3-KB`) | `DIRECTA`: Wright & Sudbury (1977, pp. 49–53) + Kripke (2011, pp. 30–40, rechazo de premisa `(9)` / retención; nota 12 p. 40). |")
    lines.append("| **`F3-BS`** *(nueva)* | Formaliza la propuesta real de **Baltag & Smets** (sorpresa con `B`) | `DIRECTA`: Baltag (2009, 70 slides abiertas, slides 47–48, 60–70) y Marcoci (2010, cap. 3, pp. 41–45). `INDIRECTA`: LORI 2025, DOI `10.1007/978-981-95-2481-5_3` (sin copia abierta legal en DBLP/OpenAlex). |")
    lines.append("| **`F3-MIX`** *(ex `F3-KB`)* | Renombrada; retirada toda atribución a Kripke o Baltag–Smets | **`RECONSTRUCCIÓN PROPIA`** (ningún autor publicado encontrado tras revisar Marcoci 2010 cap. 3–4, Baltag 2009, Kripke 2011, Wright–Sudbury, Binkley, Williams, Holliday y Olin). |")
    lines.append("")
    lines.append("**Desviación fechada F9b (`2026-12-22`, tras la auditoría `review/claude_review.md`):**")
    lines.append("")
    lines.append("| Hallazgo | Casilla | Cambio | Motivo |")
    lines.append("|---|---|---|---|")
    lines.append("| `H2` | `(F3-WS, C10a)` | `F!` → **`FD`** | Wright & Sudbury (1977, pp. 53, 56: `d(iv)`) y Kripke (2011, pp. 35–38: premisa `(9)`) rechazan explícitamente `Ret`. |")
    lines.append("| `H3` | `(F2-B, C10a)` | `F!` (sin cambio) | Se sustituye la cita con `T` por `Nucleo.choque_general_D` (acorde con `KD4` de Binkley). |")
    lines.append("| `H4` | `(F3-BS, C10a)` | `F!` → **`FA`** | Misma regla de no duplicación que `F4-PAL/C10a` (`traduccion_operativa.md` l. 169): evita duplicar `C1 = FD`. |")
    lines.append("| `H5` | `(F3-BS, C3)` | `P` (sin cambio) | Se declara que `F3-BS` es posterior al congelamiento de `traduccion_operativa.md`; sensibilidad `C3 = FD` en §7. |")
    lines.append("| `H6` | `(F2-Q, C3)` | `F!` (sin cambio) | Regla congelada l. 58 acotada al modelo `m_F2Q N`; `DiagF9b_F2Q_mQ2_reduce` muestra que no es imposibilidad general. |")
    lines.append("")

    lines.append("## 2. Matriz principal (`16 × 11`)")
    lines.append("")
    header = "| Variante | Fam. | Fidelidad | " + " | ".join(crit_ids) + " | P / FD / F! / FA | Consist. |"
    sep = "|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|"
    lines.append(header)
    lines.append(sep)
    for v in vars_list:
        vid = v["id"]
        vals = " | ".join(fmt_cell(mat[vid][c]) for c in crit_ids)
        r = rt[vid]
        cons = "Sí" if is_consistent(mat, vid, crit_ids, False) else "No"
        fid = v["fidelidad"]
        if v.get("reconstruccion_propia_sin_autor"):
            fid = "**RECONSTR. PROPIA**"
        lines.append(f"| `{vid}` | `{v['familia']}` | {fid} | {vals} | {r[P]}/{r[FD]}/{r[F_DISC]}/{r[FA]} | {cons} |")
    lines.append("")
    lines.append("*(Nota: `(F6-KR, C3)` lleva la marca `P*` porque en la columna aparte `Condición` figura `PASA CONDICIONADO` a la hipótesis adicional de F4b. No existe un quinto veredicto.)*")
    lines.append("")

    lines.append("## 3. Detalle certificado de las filas afectadas (`F3-BS` y `F3-MIX`)")
    lines.append("")
    lines.append("### 3.1 `F3-BS` (Baltag & Smets — sorpresa con `B`)")
    lines.append("")
    lines.append("| Prueba | Veredicto | Respaldo | Teoremas Lean 4 | Nota / Cita de diseño |")
    lines.append("|---|---|---|---|---|")
    for cid in crit_ids:
        c = mat["F3-BS"][cid]
        thms = ", ".join(f"`{t.split('.')[-1]}`" for t in c["teoremas"]) if c["teoremas"] else "—"
        extra = c["nota"] + (f" **Cita:** {c['cita_diseno']}" if c["cita_diseno"] else "")
        lines.append(f"| `{cid}` | `{c['veredicto']}` | `{c['respaldo']}` | {thms} | {extra} |")
    lines.append("")
    lines.append("### 3.2 `F3-MIX` (antigua `F3-KB`, `reconstrucción propia` — `C4` sobre `K` por `traduccion_operativa.md` l. 71)")
    lines.append("")
    lines.append("| Prueba | Veredicto | Respaldo | Teoremas Lean 4 | Nota |")
    lines.append("|---|---|---|---|---|")
    for cid in crit_ids:
        c = mat["F3-MIX"][cid]
        thms = ", ".join(f"`{t.split('.')[-1]}`" for t in c["teoremas"]) if c["teoremas"] else "—"
        lines.append(f"| `{cid}` | `{c['veredicto']}` | `{c['respaldo']}` | {thms} | {c['nota']} |")
    lines.append("")
    lines.append("- **Coste exploratorio de `F3-MIX` (fuera de batería):** la víspera del último día el alumno ya cree el examen (`B_{N−1} E_{N−1}`, `Abogado_F3KBplus_exploratorio_cree_ultimo`), y **si la sorpresa se mide con `B` en lugar de `K`, colapsa en todo `ModeloPlaus`** (`F3KB_colapso_RM_doxastico` + `F3BS_punto_fijo_lineal`, cayendo al perfil de `F3-BS`: `2 P / 5 FD / 3 F! / 1 FA`).")
    lines.append("")

    lines.append("## 4. Aplicación literal de `§11.5 (a)`: nivel de variante vs. nivel de familia")
    lines.append("")
    lines.append("El texto congelado de `§11.5 (a)` dice literalmente: *\"si una única **familia** consistente obtiene `PASA` en las 11 pruebas (o sin ningún `FALLO POR DISEÑO` ni `FALLO DESCUBIERTO`), o si todas las rivales resultan internamente inconsistentes.\"* Como no especifica cómo agregar variantes dentro de una familia, **se presentan ambas lecturas sin elegir la que convenga**:")
    lines.append("")
    lines.append("| Corte sobre `matriz_principal` | Var. (consist.) | Fam. consist. | Nivel variante: `11/11` | Nivel variante: `0 FD, 0 F!` | Nivel familia **Existencial** (*alguna* var. consist.) | Nivel familia **Conjuntiva** (*todas* las var. consist. / *todas*) |")
    lines.append("|---|---|---|---|---|---|---|")
    for key, label in [
        ("completa_16", "Completa (`16` filas, con `F3-MIX`)"),
        ("solo_literatura_15", "Solo literatura atribuida (`15` filas, sin `F3-MIX`)"),
        ("sin_indirecta_15", "Sin `INDIRECTA` pura (`15` filas, sin `F5-KK`, con `F3-MIX`)"),
        ("solo_lit_directa_14", "Solo literatura atribuida directa (`14` filas, sin `F3-MIX` ni `F5-KK`)"),
    ]:
        e = data["evaluacion_11_5_a"][key]
        nv = e["nivel_variante"]
        nf = e["nivel_familia"]
        conj = f"{fmt_list(nf['conjuntiva_consistentes_sin_fallos'])} / {fmt_list(nf['conjuntiva_todas_sin_fallos'])}"
        lines.append(
            f"| {label} | {e['n_variantes']} ({e['n_consistentes']}) | {e['n_familias_consistentes']} | "
            f"{fmt_list(nv['pasa_todas_11'])} | {fmt_list(nv['sin_fallos'])} | "
            f"{fmt_list(nf['existencial_sin_fallos'])} | {conj} |"
        )
    lines.append("")
    lines.append("- **Segunda cláusula de `§11.5 (a)` (*\"todas las rivales resultan internamente inconsistentes\"*):** **`False`** en los cuatro cortes (`11–12` variantes consistentes repartidas en `6–7` familias).")
    lines.append("- **Detalle de la familia `F3` en `completa_16`:** `F3-WS` (`DIRECTA`, consistente, `1 FD, 2 F!`), `F3-BS` (`DIRECTA / INDIRECTA`, inconsistente, `5 FD, 2 F!`), `F3-MIX` (`RECONSTRUCCIÓN PROPIA`, consistente, `0 FD, 0 F!`). Por eso:")
    lines.append("  - **Bajo agregación existencial con `F3-MIX`:** `F3` es la única familia que cumple `§11.5 (a)` (exclusivamente por `F3-MIX`, sin autor publicado).")
    lines.append("  - **Bajo agregación conjuntiva (incluso con `F3-MIX`) o excluyendo `F3-MIX` (solo literatura publicada):** **ninguna** familia ni variante cumple `§11.5 (a)`.")
    lines.append("- **Declaración estructural sobre `\"11/11\"`:** `C10b` solo es expresable en `F4-TOP`, que es `FA` en `C8` y `C10a`; por ello `0` pasan `11/11` es en parte estructural.")
    lines.append("")

    lines.append("## 5. Comparación estricta de pares incomparables y robustez (`matriz_principal`)")
    lines.append("")
    lines.append("| Escenario (`matriz_principal`) | Var. | Consist. | `0 FD, 0 F!` | Pares incomp. (tot. / interfam.) | Sobreviven LOO `C` (tot. / interfam.) | Pares fam. |")
    lines.append("|---|---|---|---|---|---|---|")
    for key in [
        "base_16",
        "solo_lit_15",
        "sin_indirecta_15",
        "solo_lit_directa_14",
        "sin_cond_16",
        "sin_cond_solo_lit_15",
        "f4top_ndias_16",
        "f4top_ndias_solo_lit_15",
        "sin_f2q_15",
        "sin_f2q_solo_lit_14",
    ]:
        s = data["escenarios"][key]
        lines.append(
            f"| {s['nombre']} | {s['n_variantes']} | {s['n_consistentes']} | "
            f"{fmt_list(s['sin_fallos'])} | **{s['n_pares']}** ({s['n_pares_interfamilia']} interfam.) | "
            f"**{s['n_sobreviven_loo']}** ({s['n_sobreviven_loo_interfamilia']} interfam.) | "
            f"{s['n_pares_familias']}/{s['total_pares_familias']} |"
        )
    lines.append("")
    s_base = data["escenarios"]["base_16"]
    s_lit = data["escenarios"]["solo_lit_15"]
    lines.append(f"- **Desglose intra-familia vs. familias distintas en `base_16` (y `solo_lit_15`):** `{s_base['n_pares']}` pares totales = **`{s_base['n_pares_interfamilia']}` entre familias distintas** + `{s_base['n_pares_misma_familia']}` intra-familia (" + ", ".join(f"`{a} vs {b}`" for a, b in s_base["pares_misma_familia"]) + f").")
    lines.append(f"- **Pares que sobreviven a todo *leave-one-criterion-out* en `base_16` ({s_base['n_sobreviven_loo']} totales = `{s_base['n_sobreviven_loo_interfamilia']}` entre familias distintas + `{s_base['n_sobreviven_loo_misma_familia']}` intra-familia):** " + ", ".join(f"`{a} vs {b}`" for a, b in s_base["sobreviven_loo"]) + " *(intra-familia: " + ", ".join(f"`{a} vs {b}`" for a, b in s_base["sobreviven_loo_misma_familia"]) + "; todos bajan a `0` si `(F2-Q, C3)` es `FA` o `PASA`)*. ")
    lines.append(f"- **Pares que sobreviven a todo LOO en `solo_lit_15` ({s_lit['n_sobreviven_loo']} totales = `{s_lit['n_sobreviven_loo_interfamilia']}` interfam.):** " + ", ".join(f"`{a} vs {b}`" for a, b in s_lit["sobreviven_loo"]) + ".")
    lines.append("")
    lines.append("### 5.1 *Leave-one-criterion-out* (`base_16` y `solo_lit_15`)")
    lines.append("")
    lines.append("| Criterio omitido | `base_16`: `0 FD, 0 F!` | `base_16`: pares | `solo_lit_15`: `0 FD, 0 F!` | `solo_lit_15`: pares |")
    lines.append("|---|---|---|---|---|")
    for cid in crit_ids:
        b = s_base["loo_criterios"][cid]
        l = s_lit["loo_criterios"][cid]
        lines.append(f"| sin `{cid}` | {fmt_list(b['sin_fallos'])} | {b['n_pares']} | {fmt_list(l['sin_fallos'])} | {l['n_pares']} |")
    lines.append("")
    lines.append("### 5.2 *Leave-one-variant-out* (efecto de quitar `F2-Q` y `F3-MIX`)")
    lines.append("")
    lines.append("| Variante omitida (`base_16`) | Pares base | Mín. pares LOO `C` | Sobreviven LOO `C` |")
    lines.append("|---|---|---|---|")
    for vid in [v["id"] for v in vars_list]:
        lv = s_base["loo_variantes"][vid]
        lines.append(f"| sin `{vid}` | {lv['n_pares_base']} | {lv['min_pares_loo_c']} | {lv['n_sobreviven_loo_c']} |")
    lines.append("")

    lines.append("## 6. Comparación con los análisis de sensibilidad secundarios (`v1`, `v2` y `v3`)")
    lines.append("")
    lines.append("| Análisis | Papel | Var. (consist.) | `0 FD, 0 F!` (nivel variante) | Pares incomp. | Sobreviven LOO `C` |")
    lines.append("|---|---|---|---|---|---|")
    for row in data["comparacion_sensibilidad"]:
        lines.append(
            f"| {row['nombre']} | {row['papel']} | {row['n_variantes']} ({row['n_consistentes']}) | "
            f"{fmt_list(row['sin_fallos'])} | **{row['n_pares']}** | **{row['n_sobreviven_loo']}** |"
        )
    lines.append("")
    lines.append("- **Sensibilidad interna de `F3-BS` (`C4` bajo vara `B` y `C3` exigiendo supervivencia del anuncio):**")
    bs_s = data["sensibilidad_f3_bs"]
    lines.append(f"  - Con `C4` bajo vara `B` (`FD`): perfil `F3-BS` = `{bs_s['vara_b_c4']['perfil_f3_bs']}`; `n_pares` = `{bs_s['vara_b_c4']['n_pares']}`; `n_sobreviven_loo` = `{bs_s['vara_b_c4']['n_sobreviven_loo']}`; `sin_fallos` = {fmt_list(bs_s['vara_b_c4']['sin_fallos'])}.")
    lines.append(f"  - Con `C4` bajo vara `B` y `C3` exigiendo anuncio (`FD`): perfil `F3-BS` = `{bs_s['vara_b_c4_y_c3']['perfil_f3_bs']}`; `n_pares` = `{bs_s['vara_b_c4_y_c3']['n_pares']}`; `n_sobreviven_loo` = `{bs_s['vara_b_c4_y_c3']['n_sobreviven_loo']}`; `sin_fallos` = {fmt_list(bs_s['vara_b_c4_y_c3']['sin_fallos'])}.")
    lines.append("")

    lines.append("## 7. Sensibilidad a hallazgos de auditoría (`H2–H8`, F9b)")
    lines.append("")
    lines.append("Tabla calculada dinámicamente desde `matriz_principal` (contraste con `review/claude_checks/sensibilidad_hallazgos.py`). Las filas `H5` y `H8` (`F1-HM/C5`, `F4-TOP/C6–C7`, `F6-KR/C4`) **no** modifican la matriz principal; solo muestran el efecto de aplicarlas.")
    lines.append("")
    lines.append("| Escenario (`16` filas / `15` sin `F3-MIX`) | Consist. | Pares incomp. (tot. / interfam.) | Sobreviven LOO `C` (tot. / interfam.) | Pares familias | `0 FD, 0 F!` (`16` / `15`) |")
    lines.append("|---|---|---|---|---|---|")
    for row in data["sensibilidad_auditoria_f9b"]:
        a = row["con_f3mix_16"]
        b = row["sin_f3mix_15"]
        lines.append(
            f"| {row['escenario']} | {a['n_consistentes']} / {b['n_consistentes']} | "
            f"**{a['n_pares']}** / {a['n_pares_interfamilia']} | "
            f"**{a['n_sobreviven_loo']}** / {a['n_sobreviven_loo_interfamilia']} | "
            f"{a['n_pares_familias']}/{a['total_pares_familias']} | "
            f"{fmt_list(a['sin_fallos'])} / {fmt_list(b['sin_fallos'])} |"
        )
    lines.append("")
    lines.append("*(Nota: los pares y LOO coinciden exactamente entre `16` filas y `15` filas sin `F3-MIX` porque `F3-MIX` tiene `0` fallos y no entra en ningún par estrictamente incomparable.)*")
    lines.append("")
    lines.append("*Nota final: no se clasifica el problema en `(a)/(b)/(c)` aquí; eso corresponde a la fase F8 (`textos/clasificacion.md`).*")
    lines.append("")
    return "\n".join(lines)


def main() -> int:
    teoremas = load_teoremas()
    v1_data = json.loads(V1_JSON.read_text(encoding="utf-8"))
    v2_data = json.loads(V2_JSON.read_text(encoding="utf-8"))
    v3_data = json.loads(V3_JSON.read_text(encoding="utf-8"))

    crit_ids = [c["id"] for c in v2_data["criterios"]]

    # Control de integridad: v2 no alteró ninguna fila compartida con v1 fuera de F3-KB
    shared_v1_v2 = (set(v1_data["matriz"]) & set(v2_data["matriz"])) - {"F3-KB"}
    for vid in sorted(shared_v1_v2):
        for cid in crit_ids:
            a = v1_data["matriz"][vid][cid]["veredicto"]
            b = v2_data["matriz"][vid][cid]["veredicto"]
            assert a == b, f"Diferencia inesperada v1 vs v2 en ({vid}, {cid}): {a} vs {b}"

    vars_list, matrix = build_principal(v2_data)
    var_ids = [v["id"] for v in vars_list]

    # Validar matriz principal (16 x 11 = 176 casillas)
    row_totals, col_totals, summary = validate_matrix(
        matrix, var_ids, crit_ids, teoremas, expected_cells=176, allow_cond_count=1
    )

    # Cortes de variables
    vars_lit = [v for v in vars_list if not v.get("reconstruccion_propia_sin_autor")]
    vars_no_ind = [v for v in vars_list if not v.get("indirecta_pura")]
    vars_lit_direct = [v for v in vars_lit if not v.get("indirecta_pura")]

    ids_all = [v["id"] for v in vars_list]
    ids_lit = [v["id"] for v in vars_lit]
    ids_no_ind = [v["id"] for v in vars_no_ind]
    ids_lit_direct = [v["id"] for v in vars_lit_direct]
    ids_no_f2q = [vid for vid in ids_all if vid != "F2-Q"]
    ids_lit_no_f2q = [vid for vid in ids_lit if vid != "F2-Q"]

    # Aplicación literal de §11.5 (a)
    eval_a = {
        "completa_16": eval_11_5_a(matrix, vars_list, crit_ids),
        "solo_literatura_15": eval_11_5_a(matrix, vars_lit, crit_ids),
        "sin_indirecta_15": eval_11_5_a(matrix, vars_no_ind, crit_ids),
        "solo_lit_directa_14": eval_11_5_a(matrix, vars_lit_direct, crit_ids),
    }

    # Escenarios de comparación estricta sobre matriz_principal
    fam_map = {v["id"]: v["familia"] for v in vars_list}
    m_ndias = apply_f4top_solo_n_dias(matrix)
    escenarios = {
        "base_16": analyze_scenario("Completa (`16` filas, con `F3-MIX`)", matrix, ids_all, crit_ids, fam_map=fam_map),
        "solo_lit_15": analyze_scenario("Solo literatura atribuida (`15` filas, sin `F3-MIX`)", matrix, ids_lit, crit_ids, fam_map=fam_map),
        "sin_indirecta_15": analyze_scenario("Sin `INDIRECTA` pura (`15` filas, sin `F5-KK`, con `F3-MIX`)", matrix, ids_no_ind, crit_ids, fam_map=fam_map),
        "solo_lit_directa_14": analyze_scenario("Solo literatura atribuida directa (`14` filas, sin `F3-MIX` ni `F5-KK`)", matrix, ids_lit_direct, crit_ids, fam_map=fam_map),
        "sin_cond_16": analyze_scenario("Sin `(F6-KR, C3)` (`PASA CONDICIONADO` → `FA`, `16` filas)", matrix, ids_all, crit_ids, drop_kr_cond=True, fam_map=fam_map),
        "sin_cond_solo_lit_15": analyze_scenario("Sin `(F6-KR, C3)` y sin `F3-MIX` (`15` filas)", matrix, ids_lit, crit_ids, drop_kr_cond=True, fam_map=fam_map),
        "f4top_ndias_16": analyze_scenario("Con `F4-TOP (solo N días)` (`16` filas)", m_ndias, ids_all, crit_ids, fam_map=fam_map),
        "f4top_ndias_solo_lit_15": analyze_scenario("Con `F4-TOP (solo N días)` y sin `F3-MIX` (`15` filas)", m_ndias, ids_lit, crit_ids, fam_map=fam_map),
        "sin_f2q_15": analyze_scenario("Sin `F2-Q` (`15` filas, con `F3-MIX`)", matrix, ids_no_f2q, crit_ids, fam_map=fam_map),
        "sin_f2q_solo_lit_14": analyze_scenario("Sin `F2-Q` y sin `F3-MIX` (`14` filas)", matrix, ids_lit_no_f2q, crit_ids, fam_map=fam_map),
    }

    # Sensibilidad interna de F3-BS
    def row_profile_str(m_dict: dict, vid: str) -> str:
        cnt = Counter(m_dict[vid][c]["veredicto"] for c in crit_ids)
        return f"{cnt[P]} P / {cnt[FD]} FD / {cnt[F_DISC]} F! / {cnt[FA]} FA"

    m_bs_b = apply_f3bs_sensitivity(matrix, vara_b_c4=True, c3_exige_anuncio=False)
    m_bs_bc3 = apply_f3bs_sensitivity(matrix, vara_b_c4=True, c3_exige_anuncio=True)
    s_bs_b = analyze_scenario("F3-BS vara B en C4", m_bs_b, ids_all, crit_ids)
    s_bs_bc3 = analyze_scenario("F3-BS vara B en C4 y C3 exige anuncio", m_bs_bc3, ids_all, crit_ids)
    sens_bs = {
        "vara_b_c4": {
            "perfil_f3_bs": row_profile_str(m_bs_b, "F3-BS"),
            "sin_fallos": s_bs_b["sin_fallos"],
            "n_pares": s_bs_b["n_pares"],
            "n_sobreviven_loo": s_bs_b["n_sobreviven_loo"],
        },
        "vara_b_c4_y_c3": {
            "perfil_f3_bs": row_profile_str(m_bs_bc3, "F3-BS"),
            "sin_fallos": s_bs_bc3["sin_fallos"],
            "n_pares": s_bs_bc3["n_pares"],
            "n_sobreviven_loo": s_bs_bc3["n_sobreviven_loo"],
        },
    }

    # Comparación directa frente a v1 (histórica), v2 (sensibilidad) y v3 (sensibilidad)
    v1_ids = [v["id"] for v in v1_data["variantes"]]
    v2_ids = [v["id"] for v in v2_data["variantes"]]
    v3_ids = [v["id"] for v in v3_data["variantes"]]
    cartera_ids = v3_data["cartera_solo_plus_ids"]

    s_v1 = analyze_scenario("v1", v1_data["matriz"], v1_ids, crit_ids)
    s_v2 = analyze_scenario("v2", v2_data["matriz"], v2_ids, crit_ids)
    s_v3 = analyze_scenario("v3", v3_data["matriz"], v3_ids, crit_ids)
    s_cartera = analyze_scenario("cartera_solo_plus", v3_data["matriz"], cartera_ids, crit_ids)
    s_cartera_noind = analyze_scenario(
        "cartera_solo_plus_sin_ind",
        v3_data["matriz"],
        [vid for vid in cartera_ids if not next(v for v in v3_data["variantes"] if v["id"] == vid)["indirecta_pura"]],
        crit_ids,
    )

    # Cruzar contra métricas almacenadas en v3 para detectar cualquier discrepancia
    assert s_cartera["n_pares"] == v3_data["escenarios"]["cartera_solo_plus"]["n_pares"]
    assert s_cartera["n_sobreviven_loo"] == v3_data["escenarios"]["cartera_solo_plus"]["n_sobreviven_loo"]
    assert s_v3["n_pares"] == v3_data["escenarios"]["v3_completo"]["n_pares"]
    assert s_v3["n_sobreviven_loo"] == v3_data["escenarios"]["v3_completo"]["n_sobreviven_loo"]

    comp_sens = [
        {
            "nombre": "`matriz_principal` (con `F3-MIX`)",
            "papel": "**PRINCIPAL** (regla congelada `traduccion_operativa.md` l. 71)",
            "n_variantes": escenarios["base_16"]["n_variantes"],
            "n_consistentes": escenarios["base_16"]["n_consistentes"],
            "sin_fallos": escenarios["base_16"]["sin_fallos"],
            "n_pares": escenarios["base_16"]["n_pares"],
            "n_sobreviven_loo": escenarios["base_16"]["n_sobreviven_loo"],
        },
        {
            "nombre": "`matriz_principal` (sin `F3-MIX`)",
            "papel": "**PRINCIPAL** (solo literatura publicada atribuida)",
            "n_variantes": escenarios["solo_lit_15"]["n_variantes"],
            "n_consistentes": escenarios["solo_lit_15"]["n_consistentes"],
            "sin_fallos": escenarios["solo_lit_15"]["sin_fallos"],
            "n_pares": escenarios["solo_lit_15"]["n_pares"],
            "n_sobreviven_loo": escenarios["solo_lit_15"]["n_sobreviven_loo"],
        },
        {
            "nombre": "`matriz_v1` (archivada, con `F3-KB`)",
            "papel": "Histórica (`F5`, antes de separar filas y atribución)",
            "n_variantes": s_v1["n_variantes"],
            "n_consistentes": s_v1["n_consistentes"],
            "sin_fallos": s_v1["sin_fallos"],
            "n_pares": s_v1["n_pares"],
            "n_sobreviven_loo": s_v1["n_sobreviven_loo"],
        },
        {
            "nombre": "`matriz_v2` (vara `B` en `C4`)",
            "papel": "Sensibilidad secundaria (decisión post-hoc Claude, `F5b`)",
            "n_variantes": s_v2["n_variantes"],
            "n_consistentes": s_v2["n_consistentes"],
            "sin_fallos": s_v2["sin_fallos"],
            "n_pares": s_v2["n_pares"],
            "n_sobreviven_loo": s_v2["n_sobreviven_loo"],
        },
        {
            "nombre": "`matriz_v3` completa (`22` filas)",
            "papel": "Sensibilidad secundaria (abogado del diablo `+`, `F6`)",
            "n_variantes": s_v3["n_variantes"],
            "n_consistentes": s_v3["n_consistentes"],
            "sin_fallos": s_v3["sin_fallos"],
            "n_pares": s_v3["n_pares"],
            "n_sobreviven_loo": s_v3["n_sobreviven_loo"],
        },
        {
            "nombre": "`v3`: `CARTERA SOLO '+'`",
            "papel": "Sensibilidad secundaria (mejor versión `+` por variante)",
            "n_variantes": s_cartera["n_variantes"],
            "n_consistentes": s_cartera["n_consistentes"],
            "sin_fallos": s_cartera["sin_fallos"],
            "n_pares": s_cartera["n_pares"],
            "n_sobreviven_loo": s_cartera["n_sobreviven_loo"],
        },
        {
            "nombre": "`v3`: `CARTERA SOLO '+'` sin `INDIRECTA`",
            "papel": "Sensibilidad secundaria (sin `F3-KB+` ni `F5-KK`)",
            "n_variantes": s_cartera_noind["n_variantes"],
            "n_consistentes": s_cartera_noind["n_consistentes"],
            "sin_fallos": s_cartera_noind["sin_fallos"],
            "n_pares": s_cartera_noind["n_pares"],
            "n_sobreviven_loo": s_cartera_noind["n_sobreviven_loo"],
        },
    ]

    sens_f9b = compute_audit_sensitivity(matrix, vars_list, crit_ids)

    out_data = {
        "fase": "F6b + F9b",
        "version": "principal (v1 corregida en errores objetivos, atribucion F6b y desviacion fechada F9b 2026-12-22: H2, H3, H4 + notas H5, H6, tabla H8)",
        "regla_c4_m1plaus": "traduccion_operativa.md l. 71 (congelada antes de veredictos): C4 sobre K (S5)",
        "analisis_sensibilidad_secundarios": ["matriz_v2.json", "matriz_v3.json"],
        "excluida_apendice": "F5-NC",
        "n_teoremas_leidos": len(teoremas),
        "variantes": vars_list,
        "criterios": v2_data["criterios"],
        "matriz": matrix,
        "totales": {
            **summary,
            "por_fila": row_totals,
            "por_columna": col_totals,
        },
        "evaluacion_11_5_a": eval_a,
        "escenarios": escenarios,
        "sensibilidad_f3_bs": sens_bs,
        "sensibilidad_auditoria_f9b": sens_f9b,
        "comparacion_sensibilidad": comp_sens,
    }

    OUT_JSON.write_text(json.dumps(out_data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    OUT_MD.write_text(render_md(out_data), encoding="utf-8")

    print(f"OK: {OUT_JSON.relative_to(ROOT)} y {OUT_MD.relative_to(ROOT)} generados.")
    print(f"Teoremas leidos: {len(teoremas)} | Casillas: {summary['total_casillas']}")
    print(f"Totales globales: {summary['por_veredicto']}")
    print(f"Respaldos: {summary['por_respaldo']}")
    print(f"F3-BS: {row_totals['F3-BS']}")
    print(f"F3-MIX: {row_totals['F3-MIX']}")
    print(f"base_16: {escenarios['base_16']['n_pares']} pares / {escenarios['base_16']['n_sobreviven_loo']} LOO | sin_fallos={escenarios['base_16']['sin_fallos']}")
    print(f"solo_lit_15: {escenarios['solo_lit_15']['n_pares']} pares / {escenarios['solo_lit_15']['n_sobreviven_loo']} LOO | sin_fallos={escenarios['solo_lit_15']['sin_fallos']}")
    print(f"§11.5(a) familia completa_16: exist={eval_a['completa_16']['nivel_familia']['existencial_sin_fallos']}, conj_cons={eval_a['completa_16']['nivel_familia']['conjuntiva_consistentes_sin_fallos']}")
    print(f"§11.5(a) familia solo_lit_15: exist={eval_a['solo_literatura_15']['nivel_familia']['existencial_sin_fallos']}, conj_cons={eval_a['solo_literatura_15']['nivel_familia']['conjuntiva_consistentes_sin_fallos']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

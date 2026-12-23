#!/usr/bin/env python3
"""
Generador y verificador de la matriz certificada v2 (15 x 11, Fase F5b)
y comparacion estricta frente a la matriz archivada v1 (13 x 11, Fase F5).

IMPORTANTE (regla anti-sesgo / independencia):
  Las correcciones de F5b se decidieron DESPUES de ver los veredictos de v1
  y fueron propuestas por la sesion coordinadora (Claude), aprobadas por Luis.
  matriz_v1.{json,md} permanecen intactas como registro historico.

Ejecutar desde problems/philosophy-surprise-exam/:
    python3 -I scripts/generar_matriz.py

Lee:
    - lean/teoremas.txt (154 teoremas)
    - resultados/matriz_v1.json (archivada, solo lectura)

Escribe:
    - resultados/matriz_v2.json y resultados/matriz_v2.md
    - resultados/matriz.json    y resultados/matriz.md (espejo de v2 con ambas conclusiones)
"""

from __future__ import annotations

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
V2_MD = ROOT / "resultados" / "matriz_v2.md"
OUT_JSON = ROOT / "resultados" / "matriz.json"
OUT_MD = ROOT / "resultados" / "matriz.md"

P = "PASA"
FD = "FALLO POR DISEÑO"
F_DISC = "FALLO DESCUBIERTO"
FA = "FUERA DE ALCANCE"

VALID_VERDICTS = {P, FD, F_DISC, FA}
VALID_BACKING = {"LEAN", "LEAN+TEXTO", "TEXTO", "ARGUMENTO"}
FAILS = {FD, F_DISC}
SHORT = {P: "P", FD: "FD", F_DISC: "F!", FA: "FA"}

CRITERIA = [
    ("C1", "Satisfacibilidad del anuncio"),
    ("C2", "Ejecutabilidad post-anuncio"),
    ("C3", "Contenido informativo no trivial"),
    ("C4", "Clásica + factividad T + cierre K (axiomas propios incl. diagonal)"),
    ("C5", "Vigencia post-anuncio de sorpresa"),
    ("C6", "Variante de 1 día (N=1, mooreana)"),
    ("C7", "Baraja de Ayer / sobre sellado (L=D)"),
    ("C8", "Estudiante designado sincrónico (multiagente)"),
    ("C9", "Examen sorpresa condicional (E → S_cond)"),
    ("C10a", "Retención externa de Chihara (Ret_global)"),
    ("C10b", "Topología evidencial infinita"),
]
CRIT_IDS = [c for c, _ in CRITERIA]

VARIANTS_V2 = [
    {"id": "F1-KM-D3", "familia": "F1", "formalismo": "M2", "fidelidad": "DIRECTA / INDIRECTA", "indirecta_pura": False,
     "vara": "rSoloR1 / rR1KT con diag_D3",
     "nombre": "Kaplan–Montague (1960) — D3 (2 días)"},
    {"id": "F1-KM-D5", "familia": "F1", "formalismo": "M2", "fidelidad": "DIRECTA / INDIRECTA", "indirecta_pura": False,
     "vara": "rKM_all / {R1, T} con diag_D5",
     "nombre": "Kaplan–Montague (1960) — D5 (El Conocedor)"},
    {"id": "F1-FB", "familia": "F1", "formalismo": "M2", "fidelidad": "DIRECTA / INDIRECTA", "indirecta_pura": False,
     "vara": "rSoloR1 / rR1KT con diag_FB",
     "nombre": "Fitch (1964) / Chow (1998) / Breitner (2016) — gödelizada"},
    {"id": "F1-HM", "familia": "F1", "formalismo": "M2", "fidelidad": "DIRECTA", "indirecta_pura": False,
     "vara": "evalHM (S5 universal, propuesta I4')",
     "nombre": "Halpern–Moses (1986) — punto fijo I4'"},
    {"id": "F2-Q", "familia": "F2", "formalismo": "M1", "fidelidad": "DIRECTA / INDIRECTA", "indirecta_pura": False,
     "vara": "K_d (S5 temporal sin K_0 Anuncio)",
     "nombre": "Quine (1953) / Williams (2007) — dos reducciones"},
    {"id": "F2-B", "familia": "F2", "formalismo": "M1", "fidelidad": "DIRECTA", "indirecta_pura": False,
     "vara": "J_t / K_t (T, D, KK, Obs, A5c sin Ret)",
     "nombre": "Binkley (1968) — A5c temporal"},
    {"id": "F2-C", "familia": "F2", "formalismo": "M1-2A", "fidelidad": "DIRECTA", "indirecta_pura": False,
     "vara": "K_a ∧ K_b (S5 sincrónico, sin K_a K_b)",
     "nombre": "Chow (1998) — (‡) sincrónico"},
    {"id": "F3-WS", "familia": "F3", "formalismo": "M1", "fidelidad": "DIRECTA", "indirecta_pura": False,
     "vara": "D^s_t (T, D, KK, Obs sin Ret)",
     "nombre": "Wright–Sudbury (1977) — sin retención"},
    {"id": "F3-KB", "familia": "F3", "formalismo": "M1-Plaus", "fidelidad": "INDIRECTA", "indirecta_pura": True,
     "vara": "B_t (KD45 revisable, actitud que recibe el anuncio)",
     "nombre": "Kripke (2011) / Baltag–Smets (2010) — plausibilidad (vara B)"},
    {"id": "F4-PAL", "familia": "F4", "formalismo": "M3a", "fidelidad": "DIRECTA / INDIRECTA", "indirecta_pura": False,
     "vara": "K_PAL (S5 con 1 actualización [SURPRISE])",
     "nombre": "Gerbrandy (2007) / Baltag et al. (2022 §4) — PAL"},
    {"id": "F4-TOP", "familia": "F4", "formalismo": "M3b", "fidelidad": "DIRECTA", "indirecta_pura": False,
     "vara": "intT (S4) y d_∞ sobre BaseFuerte general",
     "nombre": "Baltag–Bezhanishvili–Fernández-Duque (KR 2022) — topológica"},
    {"id": "F5-KK", "familia": "F5", "formalismo": "M1", "fidelidad": "INDIRECTA", "indirecta_pura": True,
     "vara": "K_t (T, B, Obs, Ret sin KK)",
     "nombre": "McLelland–Chihara (1975) / Williamson (1992, 2000) — sin KK"},
    {"id": "F6-KR", "familia": "F6", "formalismo": "M2", "fidelidad": "DIRECTA", "indirecta_pura": False,
     "vara": "Pr_{T,S} en GL + diag_KR",
     "nombre": "Kritchman–Raz (2010) — incompletitud / Con(T,S)"},
    {"id": "F6-DZ", "familia": "F6", "formalismo": "M4a", "fidelidad": "DIRECTA", "indirecta_pura": False,
     "vara": "◇σ / □◇σ en S5",
     "nombre": "Dietzfelbinger (2026) — S5 existencial (◇σ)"},
    {"id": "F7-RAM", "familia": "F7", "formalismo": "M4b", "fidelidad": "DIRECTA / INDIRECTA", "indirecta_pura": False,
     "vara": "K constructivo en Beth–Kripke (IS6/CEPAL)",
     "nombre": "Ramezanian (2013) — IS6/CEPAL constructiva"},
]
VAR_IDS_V2 = [v["id"] for v in VARIANTS_V2]

# Prefijos de namespace en SurpriseExam
NUC = "SurpriseExam.Nucleo."
F1 = "SurpriseExam.Familia1."
F2 = "SurpriseExam.Familia2."
F3 = "SurpriseExam.Familia3."
F4P = "SurpriseExam.Familia4PAL."
F4T = "SurpriseExam.Familia4TOP."
F5K = "SurpriseExam.Familia5KK."
KR = "SurpriseExam.F6KR."
F6D = "SurpriseExam.Familia6DZ."
F7R = "SurpriseExam.Familia7RAM."
BAT = "SurpriseExam.Bateria."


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


def build_matrix_v2() -> dict[str, dict[str, dict]]:
    m: dict[str, dict[str, dict]] = {}

    # 1. F1-KM-D3 (separada de D5 en F5b)
    m["F1-KM-D3"] = {
        "C1": cell(FD, "LEAN+TEXTO", [F1 + "F1KM_refuta_D3"],
                   "Variante F1-KM-D3 (D3 de 2 días con B1–B4)",
                   "B1–B4 prueban ¬D3 usando solo R1 y diag_D3.",
                   "Kaplan & Montague (1960), pp. 83–84 (D3, prueba de ¬D3)."),
        "C2": cell(FD, "LEAN+TEXTO", [F1 + "F1KM_refuta_D3"],
                   "Variante F1-KM-D3",
                   "Al derivarse ⊢ ¬D3, no hay ejecución consistente bajo el anuncio D3.",
                   "Kaplan & Montague (1960), pp. 83–84 (D3)."),
        "C3": cell(FD, "LEAN+TEXTO", [F1 + "F1KM_refuta_D3"],
                   "Variante F1-KM-D3",
                   "Sin modelo consistente sobreviviente de D3, no hay reducción informativa consistente.",
                   "Kaplan & Montague (1960), pp. 83–84 (D3)."),
        "C4": cell(P, "LEAN", [BAT + "Bateria_F1KM_D3_C4_consistente"],
                   "Variante F1-KM-D3 bajo rR1KT (clásica + T + cierre + R1) + diag_D3 + B1–B4 + E2_km",
                   "Consistente en modelo S5 de 1 mundo (M=True, T=False, D3=False): las reglas propias más diag_D3 no derivan ⊥ por sí solas (sin imponer D3 como verdadero).",),
        "C5": cell(FD, "LEAN+TEXTO", [F1 + "F1KM_refuta_D3"],
                   "Variante F1-KM-D3",
                   "La sorpresa autorreferencial D3 se autoderriba por diseño con B1–B4.",
                   "Kaplan & Montague (1960), pp. 82–84 (D2–D3)."),
        "C6": fa_cell("D3 formula un anuncio de 2 días (M, T) con dos índices ks y km; el caso de 1 día (N=1) corresponde a F1-KM-D5.",
                      "Variante F1-KM-D3"),
        "C7": cell(F_DISC, "LEAN", [F1 + "F1KM_refuta_D3"],
                   "Variante F1-KM-D3 (2 días sin mundo sin examen)",
                   "La refutación de D3 no usa un mundo sin examen; fijar la fecha de antemano (L=D) no restaura consistencia."),
        "C8": fa_cell("ks y km en D3 representan dos instantes de un único estudiante con puente B4, no dos agentes sincrónicos independientes K_a ≠ K_b.",
                      "Formalismo M2"),
        "C9": cell(F_DISC, "LEAN", [BAT + "Bateria_F1KM_C9_condicional_refuta_E"],
                   "Variante F1-KM-D3 (D3 condicional de 2 días)",
                   "Incluso en forma condicional (E → S_cond), D3_cond con B1c–B4c refuta la existencia del examen (M ⊻ T)."),
        "C10a": fa_cell("M2 (Pr y ks/km) carece de operadores temporales indexados K_r, K_t para formular Ret_global.",
                        "Formalismo M2"),
        "C10b": fa_cell("Sintaxis modal finitaria sin topología evidencial infinita ni derivada de Cantor d_∞.",
                        "Formalismo M2"),
    }

    # 2. F1-KM-D5 (separada de D3 en F5b; C4 corregida a FD!)
    m["F1-KM-D5"] = {
        "C1": cell(FD, "LEAN+TEXTO", [F1 + "F1KM_D5_inconsistente"],
                   "Variante F1-KM-D5 (D5 ↔ Pr(¬D5) con S1–S3)",
                   "El Conocedor es inconsistente con S1, S2 y S3.",
                   "Kaplan & Montague (1960), pp. 87–88 (D5 y S1–S3)."),
        "C2": cell(FD, "LEAN+TEXTO", [F1 + "F1KM_D5_inconsistente"],
                   "Variante F1-KM-D5",
                   "Al derivarse ⊥, no existe ejecución consistente.",
                   "Kaplan & Montague (1960), pp. 87–88 (D5 y S1–S3)."),
        "C3": cell(FD, "LEAN+TEXTO", [F1 + "F1KM_D5_inconsistente"],
                   "Variante F1-KM-D5",
                   "Sin modelo consistente, no hay reducción informativa consistente.",
                   "Kaplan & Montague (1960), pp. 87–88 (D5 y S1–S3)."),
        "C4": cell(FD, "LEAN+TEXTO", [BAT + "Bateria_F1KM_D5_C4_inconsistente"],
                   "Variante F1-KM-D5 con sus axiomas propios (diag_D5 + R1 + T, sin axiomas extra)",
                   "CORREGIDA en F5b: T da ¬D5, R1 da Pr(¬D5) y diag_D5 da D5, derivando ⊥ sin necesitar S2, S3 ni K_Pr.",
                   "Kaplan & Montague (1960), pp. 87–88 (D5 y S1/T; la propia diagonal D5 es incompatible con T y necesitación R1)."),
        "C5": cell(FD, "LEAN+TEXTO", [F1 + "F1KM_D5_inconsistente"],
                   "Variante F1-KM-D5",
                   "D5 se autoderriba por diseño al exigir su propia incognoscibilidad.",
                   "Kaplan & Montague (1960), pp. 87–88 (D5)."),
        "C6": cell(FD, "LEAN+TEXTO", [F1 + "F1KM_D5_inconsistente"],
                   "Variante F1-KM-D5 (forma mooreana sintáctica, 1 proposición)",
                   "D5 es el núcleo inconsistente de 1 día/proposición con S1–S3 (y ya con R1 + T).",
                   "Kaplan & Montague (1960), pp. 87–88 (D5)."),
        "C7": fa_cell("D5 consta de una sola proposición autorreferencial sin días ni estructura de baraja (L=D).",
                      "Variante F1-KM-D5"),
        "C8": fa_cell("M2 carece de dos agentes sincrónicos independientes K_a ≠ K_b.",
                      "Formalismo M2"),
        "C9": fa_cell("D5 no posee antecedente de existencia de examen E para construir E → S_cond.",
                      "Variante F1-KM-D5"),
        "C10a": fa_cell("M2 carece de operadores temporales indexados K_r, K_t para formular Ret_global.",
                        "Formalismo M2"),
        "C10b": fa_cell("Sintaxis modal finitaria sin topología evidencial infinita ni derivada de Cantor d_∞.",
                        "Formalismo M2"),
    }

    # 3. F1-FB (C4 revisada con diagonal + rR1KT)
    m["F1-FB"] = {
        "C1": cell(FD, "LEAN+TEXTO", [F1 + "F1FB_H1b_minimo"],
                   "Variante F1-FB (∀ N ≥ 1, solo R1 + diagonal)",
                   "Prueba ⊢ ¬S_auto para todo N ≥ 1.",
                   "Chow (1998), §2 p. 6 ((†)); Breitner (2016), pp. 4–5 (⊢ Neg P, N=2)."),
        "C2": cell(FD, "LEAN+TEXTO", [F1 + "F1FB_H1b_minimo"],
                   "Variante F1-FB (∀ N ≥ 1)",
                   "Como ⊢ ¬S_auto, no admite ejecución consistente junto con el anuncio.",
                   "Chow (1998), §2 p. 6 ((†)); Breitner (2016), pp. 4–5."),
        "C3": cell(FD, "LEAN+TEXTO", [F1 + "F1FB_H1b_minimo"],
                   "Variante F1-FB (∀ N ≥ 1)",
                   "Sin satisfacibilidad del anuncio, no hay reducción consistente.",
                   "Chow (1998), §2 p. 6 ((†)); Breitner (2016), pp. 4–5."),
        "C4": cell(P, "LEAN", [BAT + "Bateria_F1FB_C4_consistente"],
                   "Variante F1-FB (∀ N ≥ 1) bajo rR1KT + diag_FB N S + E_unico_f N",
                   "Revisada en F5b: consistente en modelo S5 de 1 mundo (E_0=True, S=False); clásica + T + cierre + R1 + diag_FB no derivan ⊥ (solo refutan S).",),
        "C5": cell(FD, "LEAN+TEXTO", [F1 + "F1FB_H1b_minimo"],
                   "Variante F1-FB (∀ N ≥ 1)",
                   "La sorpresa autorreferencial S se autorrefuta ya con R1 y lema diagonal.",
                   "Chow (1998), §2 p. 6 ((†)); Breitner (2016), pp. 4–5."),
        "C6": cell(FD, "LEAN+TEXTO", [F1 + "F1FB_H1b_minimo"],
                   "Variante F1-FB (instancia N=1)",
                   "En N=1, F1FB_H1b_minimo 1 S deriva ⊢ ¬S.",
                   "Chow (1998), §2 p. 6 y §4 p. 9; Breitner (2016), pp. 4–5."),
        "C7": cell(F_DISC, "LEAN", [F1 + "F1FB_H1b_minimo"],
                   "Variante F1-FB (∀ N ≥ 1, sin mundo sin examen)",
                   "La derivación ⊢ ¬S no usa un mundo sin examen; fijar la fecha (L=D) no la evita."),
        "C8": fa_cell("M2 carece de dos agentes sincrónicos independientes K_a ≠ K_b.",
                      "Formalismo M2"),
        "C9": cell(F_DISC, "LEAN", [BAT + "Bateria_F1FB_C9_condicional_refuta_E"],
                   "Variante F1-FB (∀ N ≥ 1, forma condicional)",
                   "diag_FB_cond N S deriva ⊢ S → ¬E_unico_f N solo con R1."),
        "C10a": fa_cell("Pr no posee índices temporales K_r, K_t para formular Ret_global.",
                        "Formalismo M2"),
        "C10b": fa_cell("Sintaxis modal finitaria sin topología evidencial infinita ni derivada de Cantor d_∞.",
                        "Formalismo M2"),
    }

    # 4. F1-HM (I4')
    m["F1-HM"] = {
        "C1": cell(P, "LEAN", [F1 + "F1HM_I4_consistente_salvo_ultimo"],
                   "Propuesta consistente I4' de F1-HM (∀ N ≥ 2)",
                   "diag_HM_I2 y I1' ∧ I4' son satisfacibles en evalHM para todo d < N − 1."),
        "C2": cell(P, "LEAN", [F1 + "F1HM_I4_consistente_salvo_ultimo"],
                   "Propuesta consistente I4' de F1-HM (∀ N ≥ 2)",
                   "Ejecutable en todo día d ∈ {0..N−2} bajo I1' ∧ I4'."),
        "C3": cell(P, "LEAN", [F1 + "F1HM_I4_descarta_ultimo", F1 + "F1HM_I4_consistente_salvo_ultimo"],
                   "Propuesta consistente I4' de F1-HM (∀ N ≥ 2)",
                   "Bajo Con(I1') y R1, I4' descarta estrictamente N − 1 y conserva {0..N−2}."),
        "C4": cell(P, "LEAN", [BAT + "Bateria_F1HM_evalHM_C4"],
                   "Semántica S5 universal evalHM de F1-HM",
                   "Valida lógica clásica (LEM), factividad T y cierre deductivo K."),
        "C5": cell(F_DISC, "LEAN", [BAT + "Bateria_F1HM_I4_fallo_C5", F1 + "F1HM_I5_sin_solucion"],
                   "Propuesta I4' (y nota sobre I5') en F1-HM",
                   "I4' prueba Pr(((I1' ∧ I4') ∧ no_antes(N−2)) → E_{N−2}), rompiendo sorpresa en el nuevo último día; I5' carece de solución."),
        "C6": cell(F_DISC, "LEAN", [BAT + "Bateria_F1HM_I4_fallo_n1_C6"],
                   "Propuesta I4' de F1-HM en N=1",
                   "Para N=1, Con(I1') y R1 derivan ¬(I1' ∧ I4')."),
        "C7": cell(P, "LEAN", [F1 + "F1HM_I4_consistente_salvo_ultimo"],
                   "Propuesta I4' de F1-HM (∀ N ≥ 2)",
                   "I1' fija el examen en {0..N−1} sin mundo sin examen, y I1' ∧ I4' sigue satisfacible en {0..N−2}."),
        "C8": fa_cell("M2 carece de dos agentes sincrónicos independientes K_a ≠ K_b.",
                      "Formalismo M2"),
        "C9": cell(P, "LEAN", [BAT + "Bateria_F1HM_C9_condicional"],
                   "Propuesta I4' de F1-HM (∀ N ≥ 2, forma condicional)",
                   "I4' es consistente tanto con ¬I1' como con I1' ∧ E_d para todo d < N − 1."),
        "C10a": fa_cell("El operador Pr de H&M (1986) no tiene índices temporales K_r, K_t para Ret_global.",
                        "Formalismo M2"),
        "C10b": fa_cell("Sintaxis modal finitaria sin topología evidencial infinita ni d_∞.",
                        "Formalismo M2"),
    }

    # 5. F2-Q
    m["F2-Q"] = {
        "C1": cell(P, "LEAN", [F2 + "F2Q_modelo_S5"],
                   "Modelo m_F2Q N (∀ N ≥ 1, S5 temporal)",
                   "E ∧ S es verdadero en todo día d ∈ {0..N−1} (sin exigir K_0(E ∧ S))."),
        "C2": cell(P, "LEAN", [F2 + "F2Q_modelo_S5"],
                   "Modelo m_F2Q N (∀ N ≥ 1)",
                   "Compatible con examen sorpresa en cualquier día d, incluido N − 1."),
        "C3": cell(F_DISC, "LEAN", [BAT + "Bateria_F2Q_C3_mF2Q_no_reduce", F2 + "F2Q_coste_KE_ultimo_dia", F2 + "F2Q_coste_KE_n1"],
                   "Modelo testigo m_F2Q N (y subvariante con K_0 E); no refuta necesariamente toda lectura filosófica de Quine/Williams",
                   "En m_F2Q N, R 0 es universal sobre Fin (N+1): no elimina ningún mundo (tampoco wnone). Si se añade K_0 E, colapsan el último día y N=1."),
        "C4": cell(P, "LEAN", [BAT + "Bateria_M1_C4_clasica_y_cierre", F2 + "F2Q_modelo_S5"],
                   "Modelo m_F2Q N (S5 temporal)",
                   "Mantiene lógica clásica, factividad T y cierre deductivo K (más B, KK, Obs y Ret)."),
        "C5": cell(FD, "LEAN+TEXTO", [F2 + "F2Q_modelo_S5", F2 + "F2Q_reduccion_debil"],
                   "Variante F2-Q (∀ N ≥ 1)",
                   "Por diseño niega K_0(E ∧ S), distinguiendo la reducción débil ⊢ ¬K_0(E ∧ S) de la fuerte.",
                   "Williams (2007), §§II, VIII, X; Kaplan & Montague (1960), pp. 80–82; Wright & Sudbury (1977), pp. 48–49."),
        "C6": cell(P, "LEAN", [F2 + "F2Q_modelo_S5"],
                   "Modelo m_F2Q 1 (N=1)",
                   "Sobrevive en N=1 porque no adquiere K_0(E_1 ∧ ¬K_0 E_1)."),
        "C7": cell(P, "LEAN", [BAT + "Bateria_F2Q_C7_baraja"],
                   "Modelo baraja de F2-Q sobre Fin N (∀ N ≥ 2, sin wnone)",
                   "Con E fijado en Fin N y S5 + Obs + Ret, E ∧ S vale en d < N − 1 (con ¬K_0 Anuncio)."),
        "C8": cell(P, "LEAN", [F2 + "F2BC_chow_KT", F2 + "F2BC_chow_modelo_sin_KaKb"],
                   "Modelo sincrónico Modelo2A en KT (Chow 1998, (‡))",
                   "Rechazar conocimiento del anuncio (¬K_a K_b (‡)) resuelve el caso sincrónico multiagente."),
        "C9": cell(P, "LEAN", [BAT + "Bateria_F2Q_C9_condicional"],
                   "Modelo m_F2Q N (∀ N ≥ 2, forma condicional)",
                   "E_exacto y AnuncioCond valen en d < N − 1 (con ¬K_0 AnuncioCond)."),
        "C10a": cell(P, "LEAN", [F2 + "F2Q_modelo_S5"],
                     "Modelo m_F2Q N (∀ N ≥ 1)",
                     "Conserva Ret_global de Chihara sin contradicción."),
        "C10b": fa_cell("Horizonte temporal finito Fin N sin base topológica evidencial ni d_∞.",
                        "Formalismo M1"),
    }

    # 6. F2-B (Binkley A5c, separada de Chow en F5b)
    m["F2-B"] = {
        "C1": cell(P, "LEAN", [F2 + "F2BC_semana_modelo"],
                   "Modelo m_semana N (∀ N ≥ 2, Binkley A5c)",
                   "Satisface E, S y K_0 Anuncio en todo día d < N con T, D, KK, Obs y A5c globales."),
        "C2": cell(P, "LEAN", [F2 + "F2BC_semana_modelo"],
                   "Modelo m_semana N (∀ N ≥ 2)",
                   "Permite examen sorpresa ejecutable en todo día d < N."),
        "C3": cell(P, "LEAN", [BAT + "Bateria_F2BC_F3WS_C3_reduce"],
                   "Modelo m_semana N (∀ N ≥ 2)",
                   "R 0 retiene {0..N−1} y excluye wnone."),
        "C4": cell(P, "LEAN", [BAT + "Bateria_M1_C4_clasica_y_cierre", F2 + "F2BC_semana_modelo"],
                   "Modelo m_semana N (∀ N ≥ 2)",
                   "Valida lógica clásica, factividad T y cierre deductivo K globales."),
        "C5": cell(P, "LEAN", [F2 + "F2BC_semana_modelo"],
                   "Modelo m_semana N (∀ N ≥ 2)",
                   "K_0 Anuncio y S valen conjuntamente en todo día d < N."),
        "C6": cell(F_DISC, "LEAN", [F2 + "F2BC_binkley_A5c_falla_n1"],
                   "Variante F2-B (A5c de Binkley, N=1)",
                   "Sustituir A5b por A5c no salva la variante mooreana de 1 día."),
        "C7": cell(P, "LEAN", [BAT + "Bateria_F2BC_F3WS_C7_baraja"],
                   "Modelo baraja sobre Fin N (∀ N ≥ 3, sin wnone)",
                   "Con E fijado en Fin N y T, D, KK, Obs, A5c globales, E ∧ S y K_0 Anuncio valen en todo d < N − 1."),
        "C8": cell(F_DISC, "LEAN", [F2 + "F2BC_chow_KT"],
                   "Variante F2-B frente a caso sincrónico multiagente (sin paso del tiempo ni A5c)",
                   "CORREGIDA en F5b al separar Binkley de Chow: A5c temporal no bloquea ¬K_a K_b (‡) en KT."),
        "C9": cell(P, "LEAN", [BAT + "Bateria_F2BC_F3WS_C9_condicional"],
                   "Modelo testigo m_semana_cond N (∀ N ≥ 3)",
                   "Conserva T, D, KK, Obs y A5c globales junto con E_exacto, AnuncioCond y K_0 AnuncioCond en d < N − 1."),
        "C10a": cell(F_DISC, "LEAN", [F3 + "F3WS_coste_chihara_C10a"],
                     "Variante F2-B (A5c) con Ret_global impuesto",
                     "Exigir externamente Ret_global junto con Obs, KK, T y K_0 Anuncio produce contradicción."),
        "C10b": fa_cell("Horizonte temporal finito Fin N sin base topológica evidencial ni d_∞.",
                        "Formalismo M1"),
    }

    # 7. F2-C (Chow (‡), separada de Binkley en F5b; una sola vara K_a ∧ K_b)
    m["F2-C"] = {
        "C1": cell(P, "LEAN", [BAT + "Bateria_F2C_chow_fuerte"],
                   "Modelo S5 m_chow_fuerte (Fin 3, vara K_a ∧ K_b)",
                   "En un único modelo S5 de 3 mundos valen P1 0, AnuncioChow 0, K_a AnuncioChow 0 y K_b AnuncioChow 0 (con ¬K_a K_b)."),
        "C2": cell(P, "LEAN", [BAT + "Bateria_F2C_chow_fuerte"],
                   "Modelo S5 m_chow_fuerte (Fin 3)",
                   "La situación P1 0 es ejecutable junto con K_a AnuncioChow 0 y K_b AnuncioChow 0."),
        "C3": cell(P, "LEAN", [BAT + "Bateria_F2C_chow_fuerte"],
                   "Modelo S5 m_chow_fuerte (Fin 3)",
                   "Tanto Ra 0 como Rb 0 retienen el mundo 0 y excluyen estrictamente el mundo 2 (sin opción)."),
        "C4": cell(P, "LEAN", [BAT + "Bateria_F2C_chow_fuerte"],
                   "Modelo S5 m_chow_fuerte (Ra y Rb reflexivas, simétricas y transitivas)",
                   "Conserva lógica clásica, factividad T y cierre deductivo K para ambos agentes a y b."),
        "C5": cell(P, "LEAN", [BAT + "Bateria_F2C_chow_fuerte"],
                   "Modelo S5 m_chow_fuerte (Fin 3)",
                   "K_a AnuncioChow 0, K_b AnuncioChow 0 y sorpresa ¬K_a P1 0 persisten simultáneamente (renunciando solo a K_a K_b)."),
        "C6": cell(F_DISC, "LEAN", [NUC + "choque_n1_T"],
                   "Forma de 1 opción / 1 día (choque_n1_T en KT)",
                   "Con un solo agente y 1 día, T y K_0(E_1 ∧ ¬K_0 E_1) derivan contradicción sin requerir K_a K_b."),
        "C7": cell(F_DISC, "LEAN", [BAT + "Bateria_F2C_C7_baraja_imposible"],
                   "Todo Modelo2A con L=D (∀ w, P1 w ∨ P2 w) y Ra reflexiva",
                   "Sin mundo 'ninguno', K_a(AnuncioChow) es imposible en todo marco reflexivo para a."),
        "C8": cell(P, "LEAN", [BAT + "Bateria_F2C_chow_fuerte", F2 + "F2BC_chow_KT"],
                   "Modelo S5 m_chow_fuerte (Fin 3, vara K_a ∧ K_b sin K_a K_b)",
                   "Es el escenario nativo de Chow (1998, p. 8): K_a y K_b valen por separado aunque ¬K_a K_b."),
        "C9": cell(F_DISC, "LEAN", [BAT + "Bateria_F2C_C9_condicional_imposible"],
                   "Todo Modelo2A con Ra reflexiva bajo K_a(AnuncioChowCond)",
                   "Bajo K_a(AnuncioChowCond) y reflexividad de a, se refuta P1 ∨ P2 en w0."),
        "C10a": fa_cell("Modelo2A es estático/sincrónico sin índices temporales r < t para formular Ret_global.",
                        "Formalismo M1-2A"),
        "C10b": fa_cell("Modelo finito de 3 mundos sin base topológica evidencial ni derivada de Cantor d_∞.",
                        "Formalismo M1-2A"),
    }

    # 8. F3-WS
    m["F3-WS"] = {
        "C1": cell(P, "LEAN", [F3 + "F3WS_modelo_semana"],
                   "Modelo m_semana N (∀ N ≥ 2, sin Ret ni Ret_ant)",
                   "Satisface E, S y K_0 Anuncio en todo día d < N con T, D, KK y Obs globales."),
        "C2": cell(P, "LEAN", [F3 + "F3WS_modelo_semana"],
                   "Modelo m_semana N (∀ N ≥ 2)",
                   "Ejecutable en todo día d < N, perdiendo conocimiento del anuncio en la víspera de N − 1."),
        "C3": cell(P, "LEAN", [BAT + "Bateria_F2BC_F3WS_C3_reduce"],
                   "Modelo m_semana N (∀ N ≥ 2)",
                   "R 0 retiene {0..N−1} y excluye wnone."),
        "C4": cell(P, "LEAN", [BAT + "Bateria_M1_C4_clasica_y_cierre", F3 + "F3WS_modelo_semana"],
                   "Modelo m_semana N (∀ N ≥ 2)",
                   "Valida lógica clásica, factividad T y cierre deductivo K globales."),
        "C5": cell(P, "LEAN", [F3 + "F3WS_modelo_semana"],
                   "Modelo m_semana N (∀ N ≥ 2)",
                   "Sostiene K_0 Anuncio y S en todo día d < N."),
        "C6": cell(F_DISC, "LEAN", [F3 + "F3WS_coste_n1_C6"],
                   "Variante F3-WS (N=1)",
                   "Abandonar Ret y Ret_ant no salva N=1."),
        "C7": cell(P, "LEAN", [BAT + "Bateria_F2BC_F3WS_C7_baraja"],
                   "Modelo baraja sobre Fin N (∀ N ≥ 3, sin wnone)",
                   "Sin Ret, el modelo sobre Fin N mantiene T, D, KK, Obs, E ∧ S y K_0 Anuncio para d < N − 1."),
        "C8": cell(F_DISC, "LEAN", [F2 + "F2BC_chow_KT"],
                   "Variante F3-WS frente a caso sincrónico",
                   "El estudiante designado sincrónico no usa Ret; quitar Ret no bloquea Chow en KT."),
        "C9": cell(P, "LEAN", [BAT + "Bateria_F2BC_F3WS_C9_condicional"],
                   "Modelo testigo m_semana_cond N (∀ N ≥ 3)",
                   "Satisface E_exacto, AnuncioCond y K_0 AnuncioCond para d < N − 1."),
        "C10a": cell(F_DISC, "LEAN", [F3 + "F3WS_coste_chihara_C10a"],
                     "Variante F3-WS bajo Ret_global externo",
                     "Al imponer externamente Ret_global sobre Obs, KK, T y K_0 Anuncio, se restablece False."),
        "C10b": fa_cell("Horizonte temporal finito Fin N sin base topológica evidencial ni d_∞.",
                        "Formalismo M1"),
    }

    # 9. F3-KB (INDIRECTA, UNA SOLA VARA B — C4 corregida a FD!)
    m["F3-KB"] = {
        "C1": cell(P, "LEAN", [F3 + "F3KB_modelo_dos_niveles"],
                   "Modelo m_F3KB_dos_niveles N (∀ N ≥ 1; INDIRECTA, vara B)",
                   "Satisface Anuncio_K y creencia inicial B_0(Anuncio_K) en todo día d < N."),
        "C2": cell(P, "LEAN", [F3 + "F3KB_modelo_dos_niveles"],
                   "Modelo m_F3KB_dos_niveles N (∀ N ≥ 1; INDIRECTA, vara B)",
                   "Ejecutable con sorpresa S_K en todo día d ∈ {0..N−1}, incluido el último."),
        "C3": cell(P, "LEAN", [BAT + "Bateria_F3KB_C3_reduce_doxastico"],
                   "Operador B_0 en m_F3KB_dos_niveles N (∀ N ≥ 1; INDIRECTA, vara B)",
                   "R_B 0 excluye wnone mientras retiene {0..N−1}."),
        "C4": cell(FD, "LEAN+TEXTO", [F3 + "F3KB_modelo_dos_niveles", F3 + "F3KB_B_es_K45_Obs_RM"],
                   "Operador B (KD45 revisable), que es la actitud que recibe el anuncio en F3-KB (INDIRECTA)",
                   "CORREGIDA en F5b (una sola vara): B satisface lógica clásica, cierre K y D/4/5, pero rechaza factividad T (¬T_B). Ver lectura aparte 'solo K' en §3.",
                   "Marcoci (2010), pp. 13–15, 18 (reconstruyendo Baltag & Smets 2010 cap. 3 y Kripke 2011 n. 8: actitud revisable/doxástica no factiva; INDIRECTA)."),
        "C5": cell(P, "LEAN", [F3 + "F3KB_modelo_dos_niveles"],
                   "Modelo m_F3KB_dos_niveles N (∀ N ≥ 1; INDIRECTA, vara B)",
                   "B_0(Anuncio_K) y S_K valen en todo día d < N."),
        "C6": cell(P, "LEAN", [F3 + "F3KB_modelo_dos_niveles", NUC + "choque_n1_T", F3 + "F3KB_colapso_RM_doxastico"],
                   "Modelo m_F3KB_dos_niveles 1 (actitud B_0 sobre contenido epistémico Anuncio_K; INDIRECTA)",
                   "En N=1, B_0(E_1 ∧ ¬K_0 E_1) es consistente (en contraste, K_0 cae por choque_n1_T y B_0 sobre S_B cae por F3KB_colapso_RM_doxastico)."),
        "C7": cell(P, "LEAN", [BAT + "Bateria_F3KB_C7_baraja"],
                   "Modelo plausibilidad sobre Fin N (∀ N ≥ 2, sin wnone; INDIRECTA)",
                   "Con E fijado en Fin N, Anuncio_K y B_0(Anuncio_K) valen para todo d < N − 1."),
        "C8": cell(P, "LEAN", [BAT + "Bateria_F3KB_C8_dos_niveles"],
                   "Modelo sincrónico 2 agentes con Ka,Kb (S5) y Ba,Bb (KD45) (INDIRECTA)",
                   "Satisface AnuncioChow_K, Bb(AnuncioChow_K) y Ba(Bb(AnuncioChow_K)) en w = 0."),
        "C9": cell(P, "LEAN", [BAT + "Bateria_F3KB_C9_condicional"],
                   "Modelo testigo m_F3KB_derrota N (∀ N ≥ 2; INDIRECTA)",
                   "Satisface E_exacto, AnuncioCond_K y B_0(AnuncioCond_K) en w = 0 (usa m_F3KB_derrota, distinto del testigo de C1–C5)."),
        "C10a": cell(P, "LEAN", [BAT + "Bateria_F3KB_C10a_retencion_y_derrota", F3 + "F3KB_K_es_S5_Obs_Ret"],
                     "Modelo m_F3KB_dos_niveles N (Ret_K y Ret_B; contraste con m_F3KB_derrota; INDIRECTA)",
                     "En m_F3KB_dos_niveles, Ret_K y Ret_B se cumplen (B_{N−1} cree E_{N−1} sin saberlo). En m_F3KB_derrota falla Ret_B."),
        "C10b": fa_cell("Horizonte temporal finito Fin N y plausibilidad en Nat, sin topología evidencial ni d_∞.",
                        "Formalismo M1-Plaus"),
    }

    # 10. F4-PAL
    m["F4-PAL"] = {
        "C1": cell(P, "LEAN", [F4P + "F4PAL_consistente_e_informativo_ge2"],
                   "Modelo PAL sobre Fin N (∀ N ≥ 2)",
                   "Tras 1 actualización [SURPRISE], el submodelo resultante es no vacío ({0..N−2})."),
        "C2": cell(P, "LEAN", [F4P + "F4PAL_consistente_e_informativo_ge2", F4P + "F4PAL_puente_Nucleo"],
                   "Modelo PAL sobre Fin N (∀ N ≥ 2)",
                   "Sobrevive al menos un día ejecutable con E_exacto tras actualizar."),
        "C3": cell(P, "LEAN", [F4P + "F4PAL_consistente_e_informativo_ge2", F4P + "F4PAL_una_actualizacion"],
                   "Modelo PAL sobre Fin N (∀ N ≥ 2)",
                   "Elimina exactamente N − 1 y retiene {0..N−2}."),
        "C4": cell(P, "LEAN", [BAT + "Bateria_M1_C4_clasica_y_cierre", F4P + "F4PAL_puente_Nucleo"],
                   "Submodelo m_PAL A (S5, ∀ A no vacío)",
                   "En cada etapa no vacía satisface lógica clásica, T y cierre deductivo K."),
        "C5": cell(FD, "LEAN+TEXTO", [F4P + "F4PAL_fallo_exito_C5", F4P + "F4PAL_n2_mooreano"],
                   "Variante F4-PAL (∀ N ≥ 2)",
                   "Falla Éxito ([SURPRISE]SURPRISE): en N − 2 la fórmula SURPRISE pasa a ser falsa tras actualizar.",
                   "Baltag, Bezhanishvili & Fernández-Duque (KR 2022), §4 pp. 38–39 (reconstrucción de Gerbrandy 2007)."),
        "C6": cell(F_DISC, "LEAN", [F4P + "F4PAL_fallo_n1_C6"],
                   "Variante F4-PAL (N=1)",
                   "Para N=1, [SURPRISE] vacía por completo X_inicial 1."),
        "C7": cell(P, "LEAN", [F4P + "F4PAL_consistente_e_informativo_ge2", F4P + "F4PAL_una_actualizacion"],
                   "Modelo PAL sobre Fin N (∀ N ≥ 2, sin wnone)",
                   "Ya fija E sobre Fin N (L=D) y sobrevive con {0..N−2}."),
        "C8": fa_cell("Familia4PAL formaliza un único agente sobre Fin N (K_PAL), sin dos agentes sincrónicos K_a, K_b.",
                      "Formalismo M3a"),
        "C9": cell(P, "LEAN", [BAT + "Bateria_F4PAL_C9_condicional"],
                   "Actualización condicional paso_PAL_cond sobre Fin (N+1) (∀ N ≥ 2)",
                   "Elimina N − 1 y preserva {0..N−2} y N."),
        "C10a": cell(P, "LEAN", [F4P + "F4PAL_puente_Nucleo", F4P + "F4PAL_consistente_e_informativo_ge2"],
                     "Submodelo m_PAL (paso_PAL (X_inicial N)) (∀ N ≥ 2)",
                     "El puente m_PAL ya satisface Ret_global manteniendo {0..N−2}."),
        "C10b": fa_cell("Modelos S5 discretos finitos Fin N sin base topológica infinita ni d_∞.",
                        "Formalismo M3a"),
    }

    # 11. F4-TOP (espacios generales; ver fila aparte 'solo N días')
    m["F4-TOP"] = {
        "C1": cell(P, "LEAN", [F4T + "F4TOP_indiscreto_2_nucleo_total", F4T + "F4TOP_cofinita_Nat_nucleo_total"],
                   "Espacios evidenciales sin puntos aislados (NO la semana de N días; ver lectura aparte)",
                   "d_∞ es no vacío en bases fuertes sin puntos aislados (en N días discretos es vacío)."),
        "C2": cell(P, "LEAN", [F4T + "F4TOP_indiscreto_2_nucleo_total", F4T + "F4TOP_sin_aislados_nucleo_total"],
                   "Espacios evidenciales sin puntos aislados (NO la semana de N días)",
                   "Los puntos de d_∞(X) = X sobreviven ejecutables a la actualización iterada."),
        "C3": cell(P, "LEAN", [BAT + "Bateria_F4TOP_C3_C5_nucleo_propio"],
                   "Base mixta finita baseMixto3' sobre Fin 3 (NO baseDias N)",
                   "d_∞(univ) = {0, 1}: retiene dos puntos y descarta el aislado 2."),
        "C4": cell(P, "LEAN", [BAT + "Bateria_F4TOP_C4_interior_S4"],
                   "Operador interior topológico intT sobre toda BaseFuerte X",
                   "Valida lógica clásica, factividad T y cierre deductivo K (S4)."),
        "C5": cell(P, "LEAN", [BAT + "Bateria_F4TOP_C3_C5_nucleo_propio", F4T + "F4TOP_dInf_punto_fijo_maximo"],
                   "Toda BaseFuerte X (idempotencia) y testigo no vacío baseMixto3'",
                   "d_∞(d_∞(A)) = d_∞(A): la sorpresa persiste tras actualizar (en N días es vacío)."),
        "C6": cell(F_DISC, "LEAN", [BAT + "Bateria_F4TOP_C6_C7_finito_T0_vacio", F4T + "F4TOP_N_dias_nucleo_vacio"],
                   "N=1 y todo espacio finito T_0",
                   "En Fin 1 (y todo finito T_0), d_∞(univ) = ∅."),
        "C7": cell(F_DISC, "LEAN", [BAT + "Bateria_F4TOP_C6_C7_finito_T0_vacio", F4T + "F4TOP_N_dias_nucleo_vacio"],
                   "Todo espacio finito T_0 sobre Fin N",
                   "Cartas distinguibles (T_0 finito) vacían necesariamente d_∞ = ∅."),
        "C8": fa_cell("Familia4TOP usa una única base topológica monoagente (X, T), sin K_a, K_b.",
                      "Formalismo M3b"),
        "C9": cell(P, "LEAN", [BAT + "Bateria_F4TOP_C9_condicional"],
                   "Subconjunto E = {0, 1} ⊊ Fin 3 en baseMixto3' (en baseDias N falla por Bateria_F4TOP_soloNdias_C9_vacio)",
                   "El núcleo perfecto condicional coincide exactamente con E en baseMixto3'."),
        "C10a": fa_cell("Topología estática (X, T) sin operadores temporalmente indexados K_r, K_t.",
                        "Formalismo M3b"),
        "C10b": cell(P, "LEAN", [F4T + "F4TOP_infinite_surprise_rango3", F4T + "F4TOP_A_KR_literal_rango2",
                                 F4T + "F4TOP_cofinita_Nat_nucleo_total", F4T + "F4TOP_racionales_nucleo_total",
                                 F4T + "F4TOP_sin_aislados_nucleo_total"],
                     "Espacios infinitos: PtInf (Infinite Surprise) y cofinita/ℚ",
                     "d_∞(A) = ∅ rango 3 en variante (posible errata KR 2022 p. 39: fórmula literal rango 2) y d_∞ = X ≠ ∅ sin puntos aislados."),
    }

    # 12. F5-KK (INDIRECTA)
    m["F5-KK"] = {
        "C1": cell(P, "LEAN", [F5K + "F5KK_modelo_N_ge_3"],
                   "Modelo m_margen N (∀ N ≥ 3; INDIRECTA)",
                   "Satisface E, S y K_0 Anuncio en w = 0 con T, Obs y Ret globales (sin KK)."),
        "C2": cell(P, "LEAN", [F5K + "F5KK_modelo_N_ge_3"],
                   "Modelo m_margen N (∀ N ≥ 3; INDIRECTA)",
                   "Examen sorpresa ejecutable tras K_0 Anuncio."),
        "C3": cell(P, "LEAN", [BAT + "Bateria_F5KK_C3_reduce"],
                   "Modelo m_margen N (∀ N ≥ 3; INDIRECTA)",
                   "En w = 0, R 0 retiene 0 y excluye N − 1."),
        "C4": cell(P, "LEAN", [BAT + "Bateria_M1_C4_clasica_y_cierre", F5K + "F5KK_propiedades_marco"],
                   "Modelo m_margen N (∀ N ≥ 1; INDIRECTA)",
                   "Conserva lógica clásica, T y cierre K (más B, Obs y Ret), rechazando KK para N ≥ 3."),
        "C5": cell(P, "LEAN", [F5K + "F5KK_modelo_N_ge_3", F5K + "F5KK_iteracion_exacta"],
                   "Modelo m_margen N (∀ N ≥ 3; INDIRECTA)",
                   "Sostiene K_0^k(Anuncio) exactamente mientras w + k < N − 1."),
        "C6": cell(F_DISC, "LEAN", [F5K + "F5KK_coste_N1_general"],
                   "Todo modelo reflexivo con N=1 (no solo m_margen)",
                   "En N=1, choque_n1_T no emplea KK."),
        "C7": cell(P, "LEAN", [F5K + "F5KK_modelo_N_ge_3"],
                   "Modelo m_margen N (∀ N ≥ 3 sobre Fin N sin wnone; INDIRECTA)",
                   "Ya fija E sobre Fin N (L=D); el fallo en N=2 es propio de m_margen 2."),
        "C8": cell(F_DISC, "LEAN", [F2 + "F2BC_chow_KT"],
                   "Caso sincrónico multiagente en KT (sin KK)",
                   "La prueba de Chow en KT no requiere KK."),
        "C9": cell(P, "LEAN", [BAT + "Bateria_F5KK_C9_condicional"],
                   "Modelo m_margen N (∀ N ≥ 3; INDIRECTA)",
                   "E_exacto, AnuncioCond y K_0 AnuncioCond valen en w = 0."),
        "C10a": cell(P, "LEAN", [F5K + "F5KK_propiedades_marco", F5K + "F5KK_modelo_N_ge_3"],
                     "Modelo m_margen N (∀ N ≥ 3; INDIRECTA)",
                     "m_margen N cumple Ret_global junto con T, Obs y K_0 Anuncio."),
        "C10b": fa_cell("Horizonte temporal finito Fin N sin base topológica evidencial ni d_∞.",
                        "Formalismo M1"),
    }

    # 13. F6-KR (con columna aparte condicion="PASA CONDICIONADO" en C3)
    m["F6-KR"] = {
        "C1": cell(P, "LEAN", [KR + "F6KR_bloqueo_penultimo"],
                   "diag_KR N S en modelo GL Rel_GL2 (∀ N ≥ 2)",
                   "Satisfacible en V_KR_bloqueo junto con S y Con(T, S)."),
        "C2": cell(P, "LEAN", [KR + "F6KR_bloqueo_penultimo"],
                   "Modelo V_KR_bloqueo (∀ N ≥ 2, d < N − 1)",
                   "Compatible con E_d para todo d < N − 1 y Con(T, S)."),
        "C3": cell(P, "LEAN", [KR + "F6KR_ultimo_dia_con_noPr_neq", KR + "F6KR_ultimo_dia_con_obs_y_Con",
                               KR + "F6KR_bloqueo_penultimo", KR + "F6KR_contramodelo_sin_hipotesis_extra"],
                   "Derivación sintáctica CON hipótesis adicional de F4b (sin ella existe contramodelo 0→1)",
                   "PASA CONDICIONADO (en columna aparte, sin crear quinto veredicto): requiere ¬Pr_{T,S}(m≠N) o (m=N → Pr_{T,S}(m≥N)) + Con(T,S). Pieza propuesta por Claude; requiere revisión humana.",
                   condicion="PASA CONDICIONADO"),
        "C4": cell(FD, "LEAN+TEXTO", [BAT + "Bateria_GL_con_T_inconsistente"],
                   "Operador interno Pr en GL (no la metateoría aritmética clásica)",
                   "GL + T ⊢ ⊥ (factividad interna refutada; evaluar sobre la metateoría clásica cambiaría a PASA).",
                   "Kritchman & Raz (2010), arXiv:1011.4974, pp. 4 (condiciones HBL) y 7 (Con(T,S) no demostrable en T+S)."),
        "C5": cell(P, "LEAN", [KR + "F6KR_bloqueo_penultimo"],
                   "Modelo V_KR_bloqueo (∀ N ≥ 2, d < N − 1)",
                   "Persiste ¬Pr_{T,S}(m≥d → m=d) junto con S, Con(T,S) y E_d."),
        "C6": cell(F_DISC, "LEAN", [BAT + "Bateria_F6KR_C6_fallo_n1"],
                   "diag_KR 1 S (N=1)",
                   "Para N=1, Prov {diag_KR 1 S} rSoloR1 [] S.neg."),
        "C7": cell(P, "LEAN", [KR + "F6KR_bloqueo_penultimo"],
                   "Modelo V_KR_bloqueo (∀ N ≥ 2, días en 0..N−1 sin wnone)",
                   "El dominio ya fija el examen en {0..N−1} (L=D)."),
        "C8": fa_cell("M2 carece de dos agentes sincrónicos independientes K_a ≠ K_b.",
                      "Formalismo M2"),
        "C9": cell(P, "LEAN", [BAT + "Bateria_F6KR_C9_condicional"],
                   "diag_KR_cond N S en V_KR_bloqueo (∀ N ≥ 2, d < N − 1)",
                   "Satisfacible en ambos mundos de Rel_GL2 junto con S, Con(T,S) y E_d en el mundo 0."),
        "C10a": fa_cell("Pr_{T,S} no posee índices temporales K_r, K_t para Ret_global.",
                        "Formalismo M2"),
        "C10b": fa_cell("Sintaxis modal finitaria sin topología evidencial infinita ni d_∞.",
                        "Formalismo M2"),
    }

    # 14. F6-DZ
    m["F6-DZ"] = {
        "C1": cell(P, "LEAN", [F6D + "F6DZ_S5_existencial_H5", F6D + "F6DZ_teorema_4_1"],
                   "Lectura existencial ◇σ en m_S5_R N (∀ N ≥ 1) y Teorema 4.1",
                   "El anuncio entendido como ◇σ (o □◇σ) es consistente."),
        "C2": cell(P, "LEAN", [F6D + "F6DZ_S5_existencial_H5", F6D + "F6DZ_teorema_4_1"],
                   "Modelo m_S5_R N (∀ N ≥ 1) y Teorema 4.1",
                   "Todos los días de examen siguen ejecutables tras el anuncio existencial."),
        "C3": cell(F_DISC, "LEAN", [F6D + "F6DZ_S5_C3_no_reduce", F6D + "F6DZ_teorema_4_1"],
                   "Lectura existencial ◇σ en m_S5_R N (∀ N ≥ 1) y Teorema 4.1",
                   "◇σ no elimina ninguna posibilidad previa (K_{𝒜_R} = R)."),
        "C4": cell(P, "LEAN", [BAT + "Bateria_F6DZ_C4_S5"],
                   "ModeloS5DZ W N (operador Box en S5)",
                   "Conserva lógica clásica, factividad T y cierre deductivo K."),
        "C5": cell(P, "LEAN", [F6D + "F6DZ_S5_existencial_H5", F6D + "F6DZ_S5_Dia_iff_BoxDia"],
                   "Modelo m_S5_R N (∀ N ≥ 1)",
                   "◇σ ↔ □◇σ vale tras actualizar en S5."),
        "C6": cell(P, "LEAN", [F6D + "F6DZ_S5_existencial_H5"],
                   "Modelo m_S5_R 1 (lectura ◇σ, N=1)",
                   "En N=1, ◇σ es consistente (□σ es inconsistente)."),
        "C7": cell(P, "LEAN", [BAT + "Bateria_F6DZ_C7_baraja"],
                   "Modelo m_S5_D N sobre Fin N (∀ N ≥ 2, L=D)",
                   "◇σ y □◇σ siguen siendo consistentes para N ≥ 2."),
        "C8": fa_cell("Familia6DZ es monoagente, sin dos agentes K_a, K_b.",
                      "Formalismo M4a"),
        "C9": cell(P, "LEAN", [BAT + "Bateria_F6DZ_C9_condicional"],
                   "Modelo m_S5_R N con sigma_cond (∀ N ≥ 2)",
                   "◇sigma_cond y □◇sigma_cond valen en todo mundo."),
        "C10a": fa_cell("Formalismo estático/sincrónico sin índices temporales K_r, K_t.",
                        "Formalismo M4a"),
        "C10b": fa_cell("Universo finito Run N = Fin (N + 1) sin topología evidencial ni d_∞.",
                        "Formalismo M4a"),
    }

    # 15. F7-RAM
    m["F7-RAM"] = {
        "C1": cell(P, "LEAN", [F7R + "F7RAM_modelo_3dias_satisfacible"],
                   "Modelo Beth–Kripke M_SEP3 (constructivo sin Classical.choice)",
                   "anuncio_RAM es satisfacible en la raíz de M_SEP3."),
        "C2": cell(P, "LEAN", [F7R + "F7RAM_modelo_3dias_satisfacible"],
                   "Modelo Beth–Kripke M_SEP3 (constructivo sin Classical.choice)",
                   "Ejecutable en las tres ramas (días 1, 2 y 3)."),
        "C3": cell(P, "LEAN", [BAT + "Bateria_F7RAM_C3_elimina_mundo_sin_examen"],
                   "Modelo M_antes_RAM (constructivo, sin Classical.choice)",
                   "Conserva beth3 y elimina el mundo clásico vacío sin examen."),
        "C4": cell(FD, "LEAN+TEXTO",
                   [F7R + "F7RAM_no_bivalencia_p3_y_LEM_finito",
                    F7R + "F7RAM_beth_finito_tautologias_clasicas",
                    F7R + "F7RAM_beth_infinito_refuta_LEM_objeto",
                    F7R + "F7RAM_T_y_Cierre_S5"],
                   "3 niveles: (1) M_SEP3 (p_3∨¬p_3, T y Cierre valen; falla bivalencia); (2) todo poset/árbol finito (valen todas las tautologías clásicas proposicionales); (3) clase general IS6/CEPAL (M_inf refuta p_3∨¬p_3 objeto)",
                   "El rechazo de lógica clásica en la clase general es por diseño (IS6/CEPAL).",
                   "Ramezanian (2013), arXiv:1302.0975v1, §1.1 (axioma A1, IS6) y §3 (CEPAL sobre Beth–Kripke)."),
        "C5": cell(P, "LEAN", [BAT + "Bateria_F7RAM_C5_post_anuncio"],
                   "Modelo M_SEP3 (constructivo, sin Classical.choice)",
                   "Satisface [anuncio_RAM]anuncio_RAM y ⟨anuncio_RAM⟩anuncio_RAM."),
        "C6": cell(F_DISC, "LEAN", [BAT + "Bateria_F7RAM_C6_fallo_n1"],
                   "Todo modelo Beth–Kripke reflexivo y M_SEP1 (constructivo, sin Classical.choice)",
                   "K(p_1 ∧ ¬K p_1) es insatisfacible en todo modelo reflexivo, y p_1 ∧ ¬K p_1 falla en M_SEP1."),
        "C7": cell(F_DISC, "LEAN", [F7R + "F7RAM_clasico_ejecutabilidad_imposible", F7R + "F7RAM_clasico_retroceso_K_colapso"],
                   "Modelos clásicos predeterminados (esClasico M)",
                   "Al fijar el futuro de antemano (L=D), se recupera lógica clásica y la ejecutabilidad colapsa."),
        "C8": fa_cell("BethKripkeModel es monoagente, sin dos agentes K_a, K_b.",
                      "Formalismo M4b"),
        "C9": cell(P, "LEAN", [BAT + "Bateria_F7RAM_C9_condicional"],
                   "Modelo M_SEP3_cond (4 hojas; constructivo sin Classical.choice)",
                   "anuncio_RAM_cond ∧ ⟨p_1⟩⊤ es satisfacible en la raíz."),
        "C10a": fa_cell("CEPAL formalizado posee un único operador K sin índices temporales K_r, K_t.",
                        "Formalismo M4b"),
        "C10b": fa_cell("Aunque M_inf es un árbol infinito, carece de topología evidencial y derivada de Cantor d_∞.",
                        "Formalismo M4b"),
    }

    return m


# Filas auxiliares / sensibilidad (FUERA de los totales principales 15 x 11)
def build_auxiliary_rows() -> dict[str, dict]:
    return {
        "F3-KB_soloK_con_K0Anuncio": {
            "etiqueta": "F3-KB (lectura solo K, exigiendo K_0 Anuncio_K)",
            "nota": "En todo ModeloPlaus W N, exigir K_0(Anuncio_K) colapsa (choque_general_T) y R_K 0 es universal en m_F3KB_dos_niveles.",
            "celdas": {
                "C1": (F_DISC, [BAT + "Bateria_F3KB_soloK_colapso"]),
                "C2": (F_DISC, [BAT + "Bateria_F3KB_soloK_colapso"]),
                "C3": (F_DISC, [BAT + "Bateria_F3KB_soloK_colapso"]),
                "C4": (P, [BAT + "Bateria_M1_C4_clasica_y_cierre", F3 + "F3KB_K_es_S5_Obs_Ret"]),
                "C5": (F_DISC, [BAT + "Bateria_F3KB_soloK_colapso"]),
                "C6": (F_DISC, [BAT + "Bateria_F3KB_soloK_colapso", NUC + "choque_n1_T"]),
                "C7": (F_DISC, [BAT + "Bateria_F3KB_soloK_colapso"]),
                "C8": (F_DISC, [F2 + "F2BC_chow_KT"]),
                "C9": (F_DISC, [BAT + "Bateria_C9_choque_nucleo"]),
                "C10a": (F_DISC, [BAT + "Bateria_F3KB_soloK_colapso"]),
                "C10b": (FA, []),
            },
        },
        "F3-KB_soloK_sin_K0Anuncio": {
            "etiqueta": "F3-KB (lectura solo K, sin exigir K_0 Anuncio_K — coincide con F2-Q)",
            "nota": "Renunciar a K_0(Anuncio_K) bajo S5+Obs+Ret reproduce exactamente el perfil de F2-Q (m_F2Q N).",
            "celdas": {
                "C1": (P, [F2 + "F2Q_modelo_S5"]),
                "C2": (P, [F2 + "F2Q_modelo_S5"]),
                "C3": (F_DISC, [BAT + "Bateria_F3KB_soloK_colapso", BAT + "Bateria_F2Q_C3_mF2Q_no_reduce"]),
                "C4": (P, [BAT + "Bateria_M1_C4_clasica_y_cierre", F3 + "F3KB_K_es_S5_Obs_Ret"]),
                "C5": (FD, [F2 + "F2Q_modelo_S5", F2 + "F2Q_reduccion_debil"]),
                "C6": (P, [F2 + "F2Q_modelo_S5"]),
                "C7": (P, [BAT + "Bateria_F2Q_C7_baraja"]),
                "C8": (P, [F2 + "F2BC_chow_KT", F2 + "F2BC_chow_modelo_sin_KaKb"]),
                "C9": (P, [BAT + "Bateria_F2Q_C9_condicional"]),
                "C10a": (P, [F2 + "F2Q_modelo_S5"]),
                "C10b": (FA, []),
            },
        },
        "F4-TOP_soloNdias": {
            "etiqueta": "F4-TOP (lectura solo N días discretos, baseDias N hN)",
            "nota": "Restringida a la semana discreta de N días, d_∞(E) = ∅ para todo E ⊆ Fin N; la variante deja de ser consistente en C1–C3, C5–C7 y C9.",
            "celdas": {
                "C1": (F_DISC, [F4T + "F4TOP_N_dias_nucleo_vacio"]),
                "C2": (F_DISC, [F4T + "F4TOP_N_dias_nucleo_vacio"]),
                "C3": (F_DISC, [F4T + "F4TOP_N_dias_nucleo_vacio"]),
                "C4": (P, [BAT + "Bateria_F4TOP_C4_interior_S4"]),
                "C5": (F_DISC, [F4T + "F4TOP_N_dias_nucleo_vacio"]),
                "C6": (F_DISC, [BAT + "Bateria_F4TOP_C6_C7_finito_T0_vacio"]),
                "C7": (F_DISC, [F4T + "F4TOP_N_dias_nucleo_vacio"]),
                "C8": (FA, []),
                "C9": (F_DISC, [BAT + "Bateria_F4TOP_soloNdias_C9_vacio"]),
                "C10a": (FA, []),
                "C10b": (FA, []),
            },
        },
    }


WITNESS_COHERENCE_C1_C5 = [
    ("F1-KM-D3", "N/A (refutación)", "Prueba sintáctica única `F1KM_refuta_D3` para `C1–C3, C5`; `C4` usa modelo `S5` de 1 mundo (`Bateria_F1KM_D3_C4_consistente`)."),
    ("F1-KM-D5", "N/A (refutación)", "Prueba sintáctica única `F1KM_D5_inconsistente` para `C1–C3, C5`; `C4` usa `Bateria_F1KM_D5_C4_inconsistente` (`{R1, T}`)."),
    ("F1-FB", "N/A (refutación)", "Familia sintáctica única `F1FB_H1b_minimo N` (`∀ N ≥ 1`) para `C1–C3, C5`; `C4` usa modelo `S5` de 1 mundo (`Bateria_F1FB_C4_consistente N`)."),
    ("F1-HM", "SÍ (misma familia `N`)", "`evalHM` con `I1' ∧ I4'` (`∀ N ≥ 2`) cubre `C1–C4`; `C5` prueba el fallo sintáctico de `I4'` (y no existencia de `I5'`)."),
    ("F2-Q", "SÍ (misma familia `N`)", "`m_F2Q N` (`∀ N ≥ 1`) sirve para `C1–C5` (además `C6, C9, C10a`); solo `C7` quita `wnone` (`Fin N`) y `C8` usa `Modelo2A`."),
    ("F2-B", "SÍ (misma familia `N`)", "`m_semana N` (`∀ N ≥ 2`) sirve para `C1–C5`; `C7` quita `wnone`, `C9` usa `m_semana_cond N`."),
    ("F2-C", "SÍ (modelo único)", "`m_chow_fuerte` (`Fin 3`, `S5`) sirve para `C1–C5` **y** `C8` simultáneamente (reforzado en F5b)."),
    ("F3-WS", "SÍ (misma familia `N`)", "`m_semana N` (`∀ N ≥ 2`) sirve para `C1–C5`; `C7` quita `wnone`, `C9` usa `m_semana_cond N`."),
    ("F3-KB", "SÍ en `C1–C5` (`C9` cambia)", "`m_F3KB_dos_niveles N` (`∀ N ≥ 1`) cubre `C1–C5` (y `C6, C10a`). En `C9` cambia a `m_F3KB_derrota N` (`N ≥ 2`), donde `Ret_B` falla; `C7` quita `wnone` y `C8` usa 2 agentes."),
    ("F4-PAL", "SÍ (misma familia `N`)", "`X_inicial N` / `paso_PAL` (`∀ N ≥ 2`) cubre `C1–C5` y `C7, C10a`; `C9` añade `wnone` (`Fin (N+1)`)."),
    ("F4-TOP", "NO (múltiples espacios; ninguno es `N` días)", "`C1–C2` usan `baseIndiscreto2`/`baseCofinitaNat` (`d_∞ = X`); `C3, C5` usan `baseMixto3'` (`d_∞ = {0,1}`); `C4` es universal (`intT`); `C10b` usa `PtInf`/`ℚ`/cofinita. En `baseDias N hN` (`solo N días`), `C1–C3, C5–C7, C9` fallan."),
    ("F5-KK", "SÍ (misma familia `N`)", "`m_margen N` (`∀ N ≥ 3`) cubre `C1–C5` **y** `C7, C9, C10a`."),
    ("F6-KR", "SÍ (misma familia `N`, salvo `C4`)", "`V_KR_bloqueo N d` (`∀ N ≥ 2`) cubre `C1, C2, C5` (y `C7, C9`); `C3` usa derivación sintáctica condicionada (`F4b`); `C4` es `GL + T ⊢ ⊥`."),
    ("F6-DZ", "SÍ (misma familia `N`)", "`m_S5_R N` (`∀ N ≥ 1`) cubre `C1–C5` (y `C6, C9`); `C7` usa `m_S5_D N` (`Fin N`)."),
    ("F7-RAM", "NO (3 testigos Beth distintos)", "`C1, C2, C5` usan `M_SEP3` (3 hojas); `C3` usa `M_antes_RAM` (añade mundo vacío); `C4` cruza `M_SEP3`, árboles finitos y `M_inf`; `C9` usa `M_SEP3_cond` (4 hojas)."),
]

# Cambios e invariantes entre v1 y v2 (Paso 5)
V1_VS_V2_SUMMARY = {
    "cambian": [
        "Tamaño de la matriz: `13 × 11 = 143` (`v1`) → `15 × 11 = 165` (`v2`) al separar `F1-KM` en `D3`/`D5` y `F2-BC` en `F2-B`/`F2-C`.",
        "Cláusula `§11.5 (a)` (`0 FD` y `0 F!`): en `v1` la cumple **`F3-KB`** (`10 P / 0 FD / 0 F! / 1 FA`, variante `INDIRECTA`); en `v2` **ninguna** variante la cumple (`F3-KB` pasa a `9 P / 1 FD / 0 F! / 1 FA` al usar la vara `B` en `C4`).",
        "Veredicto `(F1-KM-D5, C4)`: pasa de `PASA` (`v1`, sin diagonal) a **`FALLO POR DISEÑO`** (`v2`, `diag_D5 + R1 + T ⊢ ⊥`, sin axiomas).",
        "Veredicto `(F2-B, C8)`: al separar Binkley de Chow, `F2-B` pasa a **`FALLO DESCUBIERTO`** (`F2BC_chow_KT`) mientras `F2-C` pasa `C1–C5, C8` en un único modelo `S5` (`m_chow_fuerte`) y falla en `C7` y `C9`.",
        "Pares estrictos incomparables (`P` vs `FD`/`F!`, sin contar `FA`): `26` pares (`6` sobreviven LOO) en `v1` → `43` pares (`7` sobreviven LOO) en `v2` (la diferencia proviene de separar `F2-BC` en `F2-B` y `F2-C`, añadiendo `F2-Q vs F2-C`).",
        "Lectura `F4-TOP (solo N días)`: se explicita que si se restringe a `baseDias N hN`, `F4-TOP` cae de `7 P` (`C1–C5, C9, C10b`) a `1 P / 0 FD / 7 F! / 3 FA` y sale de las variantes consistentes.",
        "Condicionalidad de `(F6-KR, C3)`: marcada en columna aparte `PASA CONDICIONADO` (sin crear quinto veredicto) y verificada sin ella (`42` pares, `6` sobreviven LOO).",
    ],
    "se_mantienen": [
        "En ambas (`v1` y `v2`), **ninguna** variante obtiene `PASA` en las 11 pruebas (en parte por el artefacto estructural de `C10b`, solo expresable en `F4-TOP`, que es `FA` en `C8` y `C10a`).",
        "En ambas (`v1` y `v2`), **sin `INDIRECTA`**, ninguna variante queda sin fallos (`0 FD, 0 F!`) ni alcanza `10/10` en ninguna eliminación de 1 criterio.",
        "En ambas (`v1` y `v2`), **`100 %` de las casillas `P`, `FD` y `F!`** tienen respaldo directo en Lean 4 (`0` casillas solo `ARGUMENTO`).",
        "El núcleo de pares incomparables que resiste quitar cualquier criterio individual está anclado en **`F2-Q`** (6 pares en `v1`, 7 en `v2` — al quitar `F2-Q`, `LOO_surv` cae de `7` a `0`, aunque quedan `33` pares base).",
        "Los fallos de `C6` (`N = 1`) en `F1-FB`, `F1-HM`, `F2-B`, `F2-C`, `F3-WS`, `F4-PAL`, `F4-TOP`, `F5-KK`, `F6-KR` y `F7-RAM`, y la asimetría `F4-TOP` (`C10b` vs. `C6–C7`), no cambian.",
        "Los 3 niveles de `(F7-RAM, C4)` y el contraste `F6-KR` (`GL + T ⊢ ⊥`) permanecen idénticos.",
    ],
}


def load_teoremas() -> set[str]:
    lines = [ln.strip() for ln in TEOREMAS_FILE.read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert len(lines) == len(set(lines)), "Duplicados en teoremas.txt"
    return set(lines)


def validate_matrix(matrix: dict[str, dict[str, dict]], var_ids: list[str], teoremas: set[str],
                    expected_cells: int, allow_cond_count: int = 1) -> tuple[dict, dict, dict]:
    errors: list[str] = []
    if set(matrix.keys()) != set(var_ids):
        errors.append(f"Variantes no coinciden: {set(matrix.keys()) ^ set(var_ids)}")
    if "F5-NC" in matrix:
        errors.append("F5-NC no debe estar en la matriz principal.")

    row_totals: dict[str, dict[str, int]] = {}
    col_totals: dict[str, dict[str, int]] = {c: {v: 0 for v in [P, FD, F_DISC, FA]} for c in CRIT_IDS}
    global_totals = {v: 0 for v in [P, FD, F_DISC, FA]}
    backing_totals: Counter[str] = Counter()
    total_cells = 0
    arg_only_cells: list[str] = []
    cond_cells: list[str] = []
    cite_pat = re.compile(r"(p\.|pp\.|§|cap\.)", re.IGNORECASE)

    for vid in var_ids:
        row = matrix[vid]
        if set(row.keys()) != set(CRIT_IDS):
            errors.append(f"Criterios no coinciden en {vid}")
        rt = {v: 0 for v in [P, FD, F_DISC, FA]}
        for cid in CRIT_IDS:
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
                errors.append(f"({vid},{cid}): FD sin cita con página/sección: {cita!r}")
            if ver in {P, F_DISC} and (resp not in {"LEAN", "LEAN+TEXTO"} or len(thms) < 1):
                errors.append(f"({vid},{cid}): {ver} exige respaldo LEAN y >=1 teorema.")
            if resp == "ARGUMENTO":
                arg_only_cells.append(f"({vid},{cid})")
            if cond:
                cond_cells.append(f"({vid},{cid})={cond}")
            rt[ver] += 1
            col_totals[cid][ver] += 1
            global_totals[ver] += 1
            backing_totals[resp] += 1
        if sum(rt.values()) != len(CRIT_IDS):
            errors.append(f"Fila {vid} suma {sum(rt.values())} != {len(CRIT_IDS)}")
        row_totals[vid] = rt

    for cid, ct in col_totals.items():
        if sum(ct.values()) != len(var_ids):
            errors.append(f"Columna {cid} suma {sum(ct.values())} != {len(var_ids)}")

    if total_cells != expected_cells:
        errors.append(f"Total casillas {total_cells} != {expected_cells}")
    if len(cond_cells) != allow_cond_count:
        errors.append(f"Casillas condicionadas esperadas {allow_cond_count}, obtenidas {cond_cells}")

    if errors:
        for e in errors:
            print("ERROR:", e, file=sys.stderr)
        sys.exit(1)

    return row_totals, col_totals, {
        "global": global_totals,
        "respaldos": dict(backing_totals),
        "casillas_solo_argumento": arg_only_cells,
        "casillas_condicionadas": cond_cells,
        "total_casillas": total_cells,
    }


def strict_incomp(matrix: dict[str, dict[str, dict]], v1: str, v2: str, crit_ids: list[str]) -> tuple[list[str], list[str]]:
    d1 = [c for c in crit_ids if matrix[v1][c]["veredicto"] == P and matrix[v2][c]["veredicto"] in FAILS]
    d2 = [c for c in crit_ids if matrix[v2][c]["veredicto"] == P and matrix[v1][c]["veredicto"] in FAILS]
    return d1, d2


def analyze_strict(matrix: dict[str, dict[str, dict]], var_ids: list[str], crit_ids: list[str],
                   fam_of: dict[str, str], check_all_11_on_c1: bool = True) -> dict:
    pasa_all = [v for v in var_ids if all(matrix[v][c]["veredicto"] == P for c in crit_ids)]
    consistent = [
        v for v in var_ids
        if (matrix[v]["C1"]["veredicto"] == P if ("C1" in crit_ids or check_all_11_on_c1) else True)
    ]
    sin_fallos = [
        v for v in consistent
        if not any(matrix[v][c]["veredicto"] in FAILS for c in crit_ids)
    ]
    pasa_counts = {v: sum(1 for c in crit_ids if matrix[v][c]["veredicto"] == P) for v in var_ids}
    max_pasa = max(pasa_counts.values(), default=0)
    top_vars = [v for v in var_ids if pasa_counts[v] == max_pasa]

    pairs = []
    for v1, v2 in itertools.combinations(consistent, 2):
        d1, d2 = strict_incomp(matrix, v1, v2, crit_ids)
        if d1 and d2:
            pairs.append({"par": [v1, v2], "solo_primero": d1, "solo_segundo": d2})

    fam_pairs = sorted({
        tuple(sorted((fam_of[p["par"][0]], fam_of[p["par"][1]])))
        for p in pairs
        if fam_of[p["par"][0]] != fam_of[p["par"][1]]
    })

    # Sobrevivientes a quitar cualquier 1 prueba del conjunto crit_ids
    surv = []
    for p in pairs:
        v1, v2 = p["par"]
        if all(all(strict_incomp(matrix, v1, v2, [c for c in crit_ids if c != drop])) for drop in crit_ids):
            surv.append([v1, v2])

    return {
        "n_variantes": len(var_ids),
        "n_criterios": len(crit_ids),
        "variantes_pasan_todas": pasa_all,
        "consistentes": consistent,
        "n_consistentes": len(consistent),
        "sin_fallos_11_5_a": sin_fallos,
        "max_pasa": max_pasa,
        "variantes_max_pasa": top_vars,
        "pares_incomparables": pairs,
        "n_pares_incomparables": len(pairs),
        "pares_familias_incomparables": [list(fp) for fp in fam_pairs],
        "pares_sobreviven_LOO_criterios": surv,
        "n_sobreviven_LOO_criterios": len(surv),
    }


def clone_matrix(m: dict[str, dict[str, dict]]) -> dict[str, dict[str, dict]]:
    return {v: {c: dict(cell_d) for c, cell_d in row.items()} for v, row in m.items()}


def analyze_v1_strict(v1_data: dict) -> dict:
    m1 = v1_data["matriz"]
    v1_ids = [v["id"] for v in v1_data["variantes"]]
    fam1 = {v["id"]: v["familia"] for v in v1_data["variantes"]}
    res = analyze_strict(m1, v1_ids, CRIT_IDS, fam1)
    no_ind = [v["id"] for v in v1_data["variantes"] if not v["indirecta_pura"]]
    res_no_ind = analyze_strict(m1, no_ind, CRIT_IDS, fam1)
    # Verificar recálculo exacto de Claude sobre v1
    assert res["n_pares_incomparables"] == 26, f"Esperado 26 en v1 estricto, obtenido {res['n_pares_incomparables']}"
    expected_surv = [
        ["F2-Q", "F2-BC"], ["F2-Q", "F3-WS"], ["F2-Q", "F4-TOP"],
        ["F2-Q", "F5-KK"], ["F2-Q", "F6-KR"], ["F2-Q", "F7-RAM"],
    ]
    assert res["pares_sobreviven_LOO_criterios"] == expected_surv, f"Discrepancia LOO v1: {res['pares_sobreviven_LOO_criterios']}"
    assert res["sin_fallos_11_5_a"] == ["F3-KB"], f"Esperado ['F3-KB'] en §11.5(a) v1, obtenido {res['sin_fallos_11_5_a']}"
    return {
        "base": res,
        "sin_indirecta": res_no_ind,
        "coincide_con_recalculo_claude": True,
    }


def analyze_v2_full(m2: dict[str, dict[str, dict]], aux_rows: dict[str, dict]) -> dict:
    fam2 = {v["id"]: v["familia"] for v in VARIANTS_V2}
    no_ind_ids = [v["id"] for v in VARIANTS_V2 if not v["indirecta_pura"]]

    base = analyze_strict(m2, VAR_IDS_V2, CRIT_IDS, fam2)
    sin_ind = analyze_strict(m2, no_ind_ids, CRIT_IDS, fam2)

    # Sin casilla condicionada (F6-KR, C3) -> tratada como FA (excluida de PASA y de fallos)
    m_no_kr3 = clone_matrix(m2)
    m_no_kr3["F6-KR"]["C3"]["veredicto"] = FA
    sin_kr3 = analyze_strict(m_no_kr3, VAR_IDS_V2, CRIT_IDS, fam2)
    sin_kr3_no_ind = analyze_strict(m_no_kr3, no_ind_ids, CRIT_IDS, fam2)

    # Con F4-TOP (solo N días)
    m_ndias = clone_matrix(m2)
    for cid, (ver, thms) in aux_rows["F4-TOP_soloNdias"]["celdas"].items():
        m_ndias["F4-TOP"][cid]["veredicto"] = ver
        m_ndias["F4-TOP"][cid]["teoremas"] = thms
    con_ndias = analyze_strict(m_ndias, VAR_IDS_V2, CRIT_IDS, fam2)
    con_ndias_no_ind = analyze_strict(m_ndias, no_ind_ids, CRIT_IDS, fam2)

    # Leave-one-criterion-out (15 y 13 sin indirecta)
    loo_crit_15 = {}
    loo_crit_13 = {}
    for drop in CRIT_IDS:
        rem = [c for c in CRIT_IDS if c != drop]
        loo_crit_15[drop] = analyze_strict(m2, VAR_IDS_V2, rem, fam2)
        loo_crit_13[drop] = analyze_strict(m2, no_ind_ids, rem, fam2)

    # Leave-one-variant-out (sobre las consistentes de v2 base)
    lovo = {}
    for drop_v in base["consistentes"]:
        vl = [v for v in VAR_IDS_V2 if v != drop_v]
        r = analyze_strict(m2, vl, CRIT_IDS, fam2)
        min_loo_pairs = min(
            analyze_strict(m2, vl, [c for c in CRIT_IDS if c != dc], fam2)["n_pares_incomparables"]
            for dc in CRIT_IDS
        )
        lovo[drop_v] = {
            "n_consistentes": r["n_consistentes"],
            "n_pares_incomparables": r["n_pares_incomparables"],
            "n_sobreviven_LOO_criterios": r["n_sobreviven_LOO_criterios"],
            "pares_sobreviven_LOO_criterios": r["pares_sobreviven_LOO_criterios"],
            "min_pares_al_quitar_1_criterio": min_loo_pairs,
        }

    # También sin F2-Q y sin INDIRECTA
    vl_no_q_no_ind = [v for v in no_ind_ids if v != "F2-Q"]
    sin_f2q_sin_ind = analyze_strict(m2, vl_no_q_no_ind, CRIT_IDS, fam2)

    return {
        "base": base,
        "sin_indirecta": sin_ind,
        "sin_F6KR_C3": sin_kr3,
        "sin_F6KR_C3_y_sin_indirecta": sin_kr3_no_ind,
        "con_F4TOP_soloNdias": con_ndias,
        "con_F4TOP_soloNdias_y_sin_indirecta": con_ndias_no_ind,
        "sin_F2Q_y_sin_indirecta": sin_f2q_sin_ind,
        "loo_criterio_15": loo_crit_15,
        "loo_criterio_13_sin_indirecta": loo_crit_13,
        "loo_variante_15": lovo,
    }


def render_v2_markdown(data: dict) -> str:
    m2 = data["matriz"]
    rt = data["totales"]["por_variante"]
    ct = data["totales"]["por_criterio"]
    glob = data["totales"]["global"]
    resp = data["totales"]["respaldos"]
    v1a = data["comparacion_estricta_v1"]
    v2a = data["comparacion_estricta_v2"]
    b2 = v2a["base"]
    b1 = v1a["base"]
    aux = data["filas_auxiliares"]

    lines: list[str] = []
    lines.append("# F5b — Matriz certificada `v2` (`15 × 11`) y comparación estricta frente a `v1` (`13 × 11`)")
    lines.append("")
    lines.append("- **Generado por:** `scripts/generar_matriz.py` (no editar a mano).")
    lines.append("- **Origen y regla anti-sesgo:** estas correcciones de F5b se decidieron **después de ver los veredictos de `v1`** y fueron **propuestas por la sesión coordinadora (Claude)** (aprobadas por Luis). `matriz_v1.{json,md}` se conservan sin cambios.")
    lines.append(f"- **Fuente de teoremas verificada:** `lean/teoremas.txt` (`{data['n_teoremas_leidos']}` teoremas).")
    lines.append("- **Exclusión:** `F5-NC` queda fuera del cuerpo principal (solo apéndice).")
    lines.append("- **Leyenda (4 veredictos congelados):** `P` = `PASA` · `FD` = `FALLO POR DISEÑO` · `F!` = `FALLO DESCUBIERTO` · `FA` = `FUERA DE ALCANCE`.")
    lines.append("- **Nota de alcance:** *sin* clasificación en `(a)/(b)/(c)` (reservada para F8).")
    lines.append("")

    # 1. Matriz v2 principal 15 x 11 + columna Condición
    lines.append("## 1. Matriz principal `v2` (`15 × 11 = 165` casillas)")
    lines.append("")
    header = "| Variante | Fam. | Fidelidad | " + " | ".join(CRIT_IDS) + " | P / FD / F! / FA | Condición aparte |"
    sep = "|---|---|---|" + "---|" * len(CRIT_IDS) + "---|---|"
    lines.append(header)
    lines.append(sep)
    for v in VARIANTS_V2:
        vid = v["id"]
        fid = "INDIRECTA*" if v["indirecta_pura"] else v["fidelidad"]
        cells = [SHORT[m2[vid][c]["veredicto"]] + ("†" if m2[vid][c]["condicion"] else "") for c in CRIT_IDS]
        r = rt[vid]
        cond_col = "; ".join(f"{c}: {m2[vid][c]['condicion']}" for c in CRIT_IDS if m2[vid][c]["condicion"]) or "—"
        lines.append(f"| `{vid}` | {v['familia']} | {fid} | " + " | ".join(cells) + f" | {r[P]} / {r[FD]} / {r[F_DISC]} / {r[FA]} | {cond_col} |")
    tot_c = [f"{ct[c][P]}/{ct[c][FD]}/{ct[c][F_DISC]}/{ct[c][FA]}" for c in CRIT_IDS]
    lines.append("| **Totales (`P/FD/F!/FA`)** | — | — | " + " | ".join(tot_c) + f" | **{glob[P]} / {glob[FD]} / {glob[F_DISC]} / {glob[FA]}** | `1` casilla† |")
    lines.append("")
    lines.append(f"**Control de integridad:** `15 × 11 = {data['totales']['total_casillas']}` casillas; respaldos: `LEAN` = {resp.get('LEAN', 0)}, `LEAN+TEXTO` = {resp.get('LEAN+TEXTO', 0)}, `TEXTO` = {resp.get('TEXTO', 0)}, `ARGUMENTO` = {resp.get('ARGUMENTO', 0)}; casillas solo `ARGUMENTO` = `0`.  ")
    lines.append("† `(F6-KR, C3)` mantiene el veredicto congelado `PASA` (sin crear un quinto veredicto) y se marca aparte como **`PASA CONDICIONADO`** (requiere hipótesis adicional explícita de F4b; ver §4).")
    lines.append("")

    # 2. Filas auxiliares (NO contadas en los 15 x 11)
    lines.append("## 2. Lecturas auxiliares / sensibilidad (fuera de los totales `15 × 11`)")
    lines.append("")
    lines.append("| Lectura auxiliar | " + " | ".join(CRIT_IDS) + " | P / FD / F! / FA | Nota |")
    lines.append("|---|" + "---|" * len(CRIT_IDS) + "---|---|")
    for key, info in aux.items():
        cs = [SHORT[info["celdas"][c][0]] for c in CRIT_IDS]
        cnt = Counter(info["celdas"][c][0] for c in CRIT_IDS)
        lines.append(f"| `{info['etiqueta']}` | " + " | ".join(cs) + f" | {cnt[P]} / {cnt[FD]} / {cnt[F_DISC]} / {cnt[FA]} | {info['nota']} |")
    lines.append("")

    # 3. Coherencia de testigos C1-C5 (Paso 3)
    lines.append("## 3. Coherencia de testigos en `C1–C5` (Paso 3)")
    lines.append("")
    lines.append("| Variante | ¿Un mismo modelo / familia `N` cubre `C1–C5`? | Detalle |")
    lines.append("|---|---|---|")
    for vid, coherencia, detalle in data["coherencia_testigos_C1_C5"]:
        lines.append(f"| `{vid}` | {coherencia} | {detalle} |")
    lines.append("")

    # 4. Comparación estricta (Paso 4: FA NO es fallo)
    lines.append("## 4. Comparación estricta (`FA` no es fallo) — `v1` vs. `v2`")
    lines.append("")
    lines.append("> **Regla corregida:** dos variantes consistentes son incomparables *solo* si cada una `PASA` al menos una prueba en la que la otra tiene `FALLO POR DISEÑO` o `FALLO DESCUBIERTO`. `FUERA DE ALCANCE` **no** cuenta como fallo.")
    lines.append("")
    lines.append("> **Aviso estructural sobre `\"ninguna pasa las 11\"`:** el criterio `C10b` (topología evidencial infinita) solo es expresable en `F4-TOP`, que a su vez es `FA` en `C8` y `C10a`. Por tanto, `\"0 pasan las 11\"` es **en parte un artefacto estructural de alcance**. El criterio sustantivo no trivial es la cláusula de `§11.5 (a)`: **`0 FD` y `0 F!`**.")
    lines.append("")

    lines.append("### 4.1 Recálculo estricto de `v1` (`13 × 11`, archivada en `matriz_v1.{json,md}`)")
    lines.append("")
    lines.append(f"- **Cláusula `§11.5 (a)` (`0 FD` y `0 F!`):** **`{b1['sin_fallos_11_5_a']}`** (`F3-KB`, variante `INDIRECTA`, con `10 P / 0 FD / 0 F! / 1 FA`; a nivel de familia, `F3` incluye `F3-WS` con `3 F!`).")
    lines.append(f"- **Pares estrictos incomparables en `v1`:** **`{b1['n_pares_incomparables']}`** (coincide con el recálculo de Claude: **`{v1a['coincide_con_recalculo_claude']}`**).")
    lines.append(f"- **Sobreviven a quitar cualquier prueba `C` en `v1`:** **`{b1['n_sobreviven_LOO_criterios']}`** — " +
                 ", ".join(f"`{a} vs {b}`" for a, b in b1["pares_sobreviven_LOO_criterios"]) + ".")
    lines.append(f"- **Sin `INDIRECTA` en `v1` (`11` var., `9` consist.):** `sin_fallos (§11.5a) = {v1a['sin_indirecta']['sin_fallos_11_5_a']}`, `{v1a['sin_indirecta']['n_pares_incomparables']}` pares, `{v1a['sin_indirecta']['n_sobreviven_LOO_criterios']}` sobreviven LOO.")
    lines.append("")

    lines.append("### 4.2 Resultados estrictos de `v2` (`15 × 11`) y sensibilidades")
    lines.append("")
    lines.append("| Escenario (`v2`) | Variantes | Consistentes | `0 FD, 0 F!` (`§11.5a`) | Pares incomp. | Sobreviven LOO criterios |")
    lines.append("|---|---|---|---|---|---|")
    scenarios = [
        ("Base `v2` (`F3-KB` vara `B`, `F4-TOP` general)", v2a["base"]),
        ("Sin `INDIRECTA` (`F3-KB`, `F5-KK`)", v2a["sin_indirecta"]),
        ("Sin casilla `(F6-KR, C3)` (`PASA CONDICIONADO` → `FA`)", v2a["sin_F6KR_C3"]),
        ("Sin `(F6-KR, C3)` y sin `INDIRECTA`", v2a["sin_F6KR_C3_y_sin_indirecta"]),
        ("Con `F4-TOP (solo N días)`", v2a["con_F4TOP_soloNdias"]),
        ("Con `F4-TOP (solo N días)` y sin `INDIRECTA`", v2a["con_F4TOP_soloNdias_y_sin_indirecta"]),
        ("Sin `F2-Q` y sin `INDIRECTA`", v2a["sin_F2Q_y_sin_indirecta"]),
    ]
    for label, s in scenarios:
        sf = ", ".join(f"`{x}`" for x in s["sin_fallos_11_5_a"]) or "ninguna"
        sv = ", ".join(f"`{a}–{b}`" for a, b in s["pares_sobreviven_LOO_criterios"]) or "ninguno"
        lines.append(f"| {label} | {s['n_variantes']} | {s['n_consistentes']} | {sf} | **{s['n_pares_incomparables']}** | **{s['n_sobreviven_LOO_criterios']}** ({sv}) |")
    lines.append("")

    lines.append("### 4.3 *Leave-one-criterion-out* en `v2` (quitando 1 prueba `C` cada vez)")
    lines.append("")
    lines.append("| Prueba omitida | `0 FD, 0 F!` (15 var.) | Pares incomp. (15) | `0 FD, 0 F!` (13 no-ind.) | Pares incomp. (13) |")
    lines.append("|---|---|---|---|---|")
    for drop in CRIT_IDS:
        r15 = v2a["loo_criterio_15"][drop]
        r13 = v2a["loo_criterio_13_sin_indirecta"][drop]
        sf15 = ", ".join(f"`{x}`" for x in r15["sin_fallos_11_5_a"]) or "ninguna"
        sf13 = ", ".join(f"`{x}`" for x in r13["sin_fallos_11_5_a"]) or "ninguna"
        lines.append(f"| sin `{drop}` | {sf15} | {r15['n_pares_incomparables']} | {sf13} | {r13['n_pares_incomparables']} |")
    lines.append("")

    lines.append("### 4.4 *Leave-one-variant-out* en `v2` (quitando 1 variante consistente cada vez)")
    lines.append("")
    lines.append("| Variante omitida | Consist. | Pares base | Mín. pares al quitar 1 criterio | Pares fijos que sobreviven a TODO LOO |")
    lines.append("|---|---|---|---|---|")
    for drop_v, info in v2a["loo_variante_15"].items():
        mark = " **← crítica**" if drop_v == "F2-Q" else ""
        lines.append(f"| sin `{drop_v}`{mark} | {info['n_consistentes']} | {info['n_pares_incomparables']} | {info['min_pares_al_quitar_1_criterio']} | **{info['n_sobreviven_LOO_criterios']}** |")
    lines.append("")
    lines.append("*(Nota clave: al quitar `F2-Q` siguen quedando **`33`** pares incomparables en la base —**`23`** sin `INDIRECTA`— y al menos **`20`** bajo cualquier eliminación de 1 criterio, pero **`0`** pares concretos sobreviven simultáneamente a **las 11** eliminaciones: la doble redundancia de los 7 pares fijos depende por entero de `F2-Q`.)*")
    lines.append("")

    # 5. Decisión de H6 por separado y v1 vs v2 (Paso 5)
    lines.append("## 5. Decisión de `H6` en `v1` y en `v2`, y balance de cambios (Paso 5)")
    lines.append("")
    lines.append("- **`H6` en `v1` (`13 × 11`):** ninguna variante pasa las 11 pruebas (artefacto estructural de `C10b`); hay `26` pares estrictos incomparables (`6` resisten todo LOO). **Salvedad crucial (`§11.5a`):** `F3-KB` (`INDIRECTA`) tiene **`0 FD` y `0 F!`** (`10 P, 1 FA`), cumpliendo esa cláusula a nivel de variante (no a nivel de familia completa `F3`, ni sin `INDIRECTA`).")
    lines.append("- **`H6` en `v2` (`15 × 11`):** **CONFIRMADA** en la cláusula sustantiva (`0` variantes pasan las 11 **y** `0` variantes quedan con `0 FD, 0 F!`, tanto con `INDIRECTA` como sin `INDIRECTA`). Hay `43` pares estrictos incomparables (`31` sin `INDIRECTA`), `7` sobreviven a cualquier eliminación de 1 criterio (`6` sin `INDIRECTA`, `5` además sin `(F6-KR, C3)`).")
    lines.append("- **Sin clasificación `(a)/(b)/(c)`:** reservada para F8.")
    lines.append("")
    lines.append("### Qué cambia entre `v1` y `v2`")
    for item in data["resumen_v1_vs_v2"]["cambian"]:
        lines.append(f"- {item}")
    lines.append("")
    lines.append("### Qué se mantiene entre `v1` y `v2`")
    for item in data["resumen_v1_vs_v2"]["se_mantienen"]:
        lines.append(f"- {item}")
    lines.append("")

    # 6. Detalle certificado de las 165 casillas
    lines.append("## 6. Detalle certificado por casilla (`v2`: `165` entradas)")
    lines.append("")
    for v in VARIANTS_V2:
        vid = v["id"]
        lines.append(f"### `{vid}` — {v['nombre']} (`{v['formalismo']}`, `{v['fidelidad']}`)")
        lines.append(f"- **Vara evaluada:** {v['vara']}.")
        lines.append("")
        lines.append("| Criterio | Veredicto | Condición | Respaldo | Teoremas Lean 4 | Alcance y nota / cita |")
        lines.append("|---|---|---|---|---|---|")
        for cid in CRIT_IDS:
            c = m2[vid][cid]
            cond_s = c["condicion"] or "—"
            thms_s = ", ".join(f"`{t.split('.')[-1]}`" for t in c["teoremas"]) if c["teoremas"] else "—"
            extra = f"**Cita:** {c['cita_diseno']} " if c["cita_diseno"] else ""
            lines.append(f"| `{cid}` | `{c['veredicto']}` | {cond_s} | `{c['respaldo']}` | {thms_s} | {extra}**Alcance:** {c['alcance']}. {c['nota']} |")
        lines.append("")

    return "\n".join(lines) + "\n"


def main() -> None:
    teoremas = load_teoremas()
    v1_data = json.loads(V1_JSON.read_text(encoding="utf-8"))
    v1_strict = analyze_v1_strict(v1_data)

    m2 = build_matrix_v2()
    row_totals, col_totals, summary = validate_matrix(m2, VAR_IDS_V2, teoremas, expected_cells=165, allow_cond_count=1)

    aux = build_auxiliary_rows()
    # Verificar que todos los teoremas de las filas auxiliares existen en teoremas.txt
    for akey, ainfo in aux.items():
        for cid, (ver, thms) in ainfo["celdas"].items():
            assert ver in VALID_VERDICTS
            for t in thms:
                assert t in teoremas, f"Aux {akey}/{cid}: teorema inexistente {t}"

    v2_strict = analyze_v2_full(m2, aux)

    payload = {
        "fase": "F5b",
        "version": "v2",
        "origen_correcciones": "Decididas DESPUÉS de ver v1 y propuestas por la sesión coordinadora (Claude), aprobadas por Luis.",
        "excluida_apendice": ["F5-NC"],
        "n_teoremas_leidos": len(teoremas),
        "variantes": VARIANTS_V2,
        "criterios": [{"id": cid, "descripcion": desc} for cid, desc in CRITERIA],
        "matriz": m2,
        "filas_auxiliares": aux,
        "coherencia_testigos_C1_C5": WITNESS_COHERENCE_C1_C5,
        "totales": {
            "por_variante": row_totals,
            "por_criterio": col_totals,
            **summary,
        },
        "comparacion_estricta_v1": v1_strict,
        "comparacion_estricta_v2": v2_strict,
        "resumen_v1_vs_v2": V1_VS_V2_SUMMARY,
    }

    json_txt = json.dumps(payload, ensure_ascii=False, indent=2) + "\n"
    md_txt = render_v2_markdown(payload)
    V2_JSON.write_text(json_txt, encoding="utf-8")
    V2_MD.write_text(md_txt, encoding="utf-8")
    OUT_JSON.write_text(json_txt, encoding="utf-8")
    OUT_MD.write_text(md_txt, encoding="utf-8")

    g = summary["global"]
    b1 = v1_strict["base"]
    b2 = v2_strict["base"]
    print(f"OK: v2 {summary['total_casillas']} casillas (15x11) verificadas contra {len(teoremas)} teoremas.")
    print(f"Totales v2: PASA={g[P]}, FD={g[FD]}, F!={g[F_DISC]}, FA={g[FA]} | Respaldos={summary['respaldos']} | Solo ARG={len(summary['casillas_solo_argumento'])} | Cond={summary['casillas_condicionadas']}")
    print(f"v1 estricto: sin_fallos={b1['sin_fallos_11_5_a']}, pares={b1['n_pares_incomparables']}, LOO_surv={b1['n_sobreviven_LOO_criterios']} (coincide Claude={v1_strict['coincide_con_recalculo_claude']})")
    print(f"v2 base (15): sin_fallos={b2['sin_fallos_11_5_a']}, pares={b2['n_pares_incomparables']}, LOO_surv={b2['n_sobreviven_LOO_criterios']}")
    print(f"v2 sin INDIRECTA (13): sin_fallos={v2_strict['sin_indirecta']['sin_fallos_11_5_a']}, pares={v2_strict['sin_indirecta']['n_pares_incomparables']}, LOO_surv={v2_strict['sin_indirecta']['n_sobreviven_LOO_criterios']}")
    print(f"v2 sin F6-KR C3: pares={v2_strict['sin_F6KR_C3']['n_pares_incomparables']}, LOO_surv={v2_strict['sin_F6KR_C3']['n_sobreviven_LOO_criterios']}")
    print(f"v2 con F4-TOP solo N dias: consist={v2_strict['con_F4TOP_soloNdias']['n_consistentes']}, pares={v2_strict['con_F4TOP_soloNdias']['n_pares_incomparables']}, LOO_surv={v2_strict['con_F4TOP_soloNdias']['n_sobreviven_LOO_criterios']}")
    print(f"v2 sin F2-Q: pares={v2_strict['loo_variante_15']['F2-Q']['n_pares_incomparables']}, min_LOO={v2_strict['loo_variante_15']['F2-Q']['min_pares_al_quitar_1_criterio']}, LOO_surv={v2_strict['loo_variante_15']['F2-Q']['n_sobreviven_LOO_criterios']}")


if __name__ == "__main__":
    main()

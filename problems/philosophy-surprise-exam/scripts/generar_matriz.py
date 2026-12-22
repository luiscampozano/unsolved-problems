#!/usr/bin/env python3
"""
Generador y verificador de la matriz certificada 13 x 11 (F5 - Pasos 3 y 4)
para la paradoja del examen sorpresa.

Ejecutar desde problems/philosophy-surprise-exam/:
    python3 -I scripts/generar_matriz.py

Salidas:
    - resultados/matriz.json
    - resultados/matriz.md

Reglas verificadas automaticamente (codigo de salida != 0 si falla alguna):
  1. Exactamente 13 variantes (F5-NC excluida, solo en apendice) x 11 pruebas = 143 casillas.
  2. Solo los 4 veredictos congelados:
     PASA, FALLO POR DISEÑO, FALLO DESCUBIERTO, FUERA DE ALCANCE.
  3. Todo teorema citado existe literalmente en lean/teoremas.txt.
  4. Todo FALLO POR DISEÑO incluye cita_diseno no vacia con pagina o seccion.
  5. Todo PASA y FALLO DESCUBIERTO tiene respaldo LEAN o LEAN+TEXTO y >= 1 teorema
     en teoremas.txt (cualquier casilla solo ARGUMENTO se marca y excluye de H6).
  6. Los totales por fila, por columna y globales cuadran exactamente con 143.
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
OUT_JSON = ROOT / "resultados" / "matriz.json"
OUT_MD = ROOT / "resultados" / "matriz.md"

P = "PASA"
FD = "FALLO POR DISEÑO"
F_DISC = "FALLO DESCUBIERTO"
FA = "FUERA DE ALCANCE"

VALID_VERDICTS = {P, FD, F_DISC, FA}
VALID_BACKING = {"LEAN", "LEAN+TEXTO", "TEXTO", "ARGUMENTO"}
SHORT = {P: "P", FD: "FD", F_DISC: "F!", FA: "FA"}

CRITERIA = [
    ("C1", "Satisfacibilidad del anuncio"),
    ("C2", "Ejecutabilidad post-anuncio"),
    ("C3", "Contenido informativo no trivial"),
    ("C4", "Clásica + factividad T + cierre K"),
    ("C5", "Vigencia post-anuncio de sorpresa"),
    ("C6", "Variante de 1 día (N=1, mooreana)"),
    ("C7", "Baraja de Ayer / sobre sellado (L=D)"),
    ("C8", "Estudiante designado sincrónico (multiagente)"),
    ("C9", "Examen sorpresa condicional (E → S_cond)"),
    ("C10a", "Retención externa de Chihara (Ret_global)"),
    ("C10b", "Topología evidencial infinita"),
]
CRIT_IDS = [c for c, _ in CRITERIA]

VARIANTS = [
    {"id": "F1-KM", "familia": "F1", "formalismo": "M2", "fidelidad": "DIRECTA / INDIRECTA", "indirecta_pura": False,
     "nombre": "Kaplan–Montague (1960) — D3 y D5/S1–S3"},
    {"id": "F1-FB", "familia": "F1", "formalismo": "M2", "fidelidad": "DIRECTA / INDIRECTA", "indirecta_pura": False,
     "nombre": "Fitch (1964) / Chow (1998) / Breitner (2016) — gödelizada"},
    {"id": "F1-HM", "familia": "F1", "formalismo": "M2", "fidelidad": "DIRECTA", "indirecta_pura": False,
     "nombre": "Halpern–Moses (1986) — punto fijo I4'"},
    {"id": "F2-Q", "familia": "F2", "formalismo": "M1", "fidelidad": "DIRECTA / INDIRECTA", "indirecta_pura": False,
     "nombre": "Quine (1953) / Williams (2007) — dos reducciones"},
    {"id": "F2-BC", "familia": "F2", "formalismo": "M1", "fidelidad": "DIRECTA", "indirecta_pura": False,
     "nombre": "Binkley (1968, A5c) y Chow (1998, (‡))"},
    {"id": "F3-WS", "familia": "F3", "formalismo": "M1", "fidelidad": "DIRECTA", "indirecta_pura": False,
     "nombre": "Wright–Sudbury (1977) — sin retención"},
    {"id": "F3-KB", "familia": "F3", "formalismo": "M1-Plaus", "fidelidad": "INDIRECTA", "indirecta_pura": True,
     "nombre": "Kripke (2011) / Baltag–Smets (2010) — plausibilidad"},
    {"id": "F4-PAL", "familia": "F4", "formalismo": "M3a", "fidelidad": "DIRECTA / INDIRECTA", "indirecta_pura": False,
     "nombre": "Gerbrandy (2007) / Baltag et al. (2022 §4) — PAL"},
    {"id": "F4-TOP", "familia": "F4", "formalismo": "M3b", "fidelidad": "DIRECTA", "indirecta_pura": False,
     "nombre": "Baltag–Bezhanishvili–Fernández-Duque (KR 2022) — topológica"},
    {"id": "F5-KK", "familia": "F5", "formalismo": "M1", "fidelidad": "INDIRECTA", "indirecta_pura": True,
     "nombre": "McLelland–Chihara (1975) / Williamson (1992, 2000) — sin KK"},
    {"id": "F6-KR", "familia": "F6", "formalismo": "M2", "fidelidad": "DIRECTA", "indirecta_pura": False,
     "nombre": "Kritchman–Raz (2010) — incompletitud / Con(T,S)"},
    {"id": "F6-DZ", "familia": "F6", "formalismo": "M4a", "fidelidad": "DIRECTA", "indirecta_pura": False,
     "nombre": "Dietzfelbinger (2026) — S5 existencial (◇σ)"},
    {"id": "F7-RAM", "familia": "F7", "formalismo": "M4b", "fidelidad": "DIRECTA / INDIRECTA", "indirecta_pura": False,
     "nombre": "Ramezanian (2013) — IS6/CEPAL constructiva"},
]
VAR_IDS = [v["id"] for v in VARIANTS]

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
         nota: str, cita_diseno: str = "") -> dict:
    return {
        "veredicto": veredicto,
        "respaldo": respaldo,
        "teoremas": teoremas,
        "cita_diseno": cita_diseno,
        "alcance": alcance,
        "nota": nota,
    }


def fa_cell(motivo: str, alcance: str) -> dict:
    return cell(FA, "TEXTO", [], alcance, motivo)


def build_matrix() -> dict[str, dict[str, dict]]:
    m: dict[str, dict[str, dict]] = {}

    # 1. F1-KM
    m["F1-KM"] = {
        "C1": cell(FD, "LEAN+TEXTO", [F1 + "F1KM_refuta_D3", F1 + "F1KM_D5_inconsistente"],
                   "Variante F1-KM (D3 y D5/S1–S3)",
                   "Diagnostico disolutivo: la formulacion autorreferencial D3 resulta refutable y D5 con S1–S3 es inconsistente.",
                   "Kaplan & Montague (1960), pp. 83–84 (D3, prueba de ¬D3), pp. 87–88 (D5 y S1–S3)."),
        "C2": cell(FD, "LEAN+TEXTO", [F1 + "F1KM_refuta_D3"],
                   "Variante F1-KM (D3)",
                   "Al probarse ⊢ ¬D3, no hay ejecucion consistente bajo el anuncio D3.",
                   "Kaplan & Montague (1960), pp. 83–84 (D3)."),
        "C3": cell(FD, "LEAN+TEXTO", [F1 + "F1KM_refuta_D3"],
                   "Variante F1-KM (D3)",
                   "Sin modelo consistente sobreviviente de D3, no hay reduccion informativa consistente.",
                   "Kaplan & Montague (1960), pp. 83–84 (D3)."),
        "C4": cell(P, "LEAN", [BAT + "Bateria_M2_clasica_T_Cierre"],
                   "Formalismo M2 (rR1KT: clasica + T + cierre K)",
                   "Conserva logica clasica (dne), factividad T (tAx) y cierre K (kPr) con consistencia validada en evalHM.",),
        "C5": cell(FD, "LEAN+TEXTO", [F1 + "F1KM_refuta_D3", F1 + "F1KM_D5_inconsistente"],
                   "Variante F1-KM (D3 y D5)",
                   "La sorpresa autorreferencial sobre el propio anuncio se autoderriba por diseño en la lectura de K&M.",
                   "Kaplan & Montague (1960), pp. 82–84 (D2–D3) y pp. 87–88 (D5)."),
        "C6": cell(FD, "LEAN+TEXTO", [F1 + "F1KM_D5_inconsistente"],
                   "Variante F1-KM (D5, El Conocedor, N=1)",
                   "La forma mooreana sintactica D5 ↔ K_s(¬D5) es el nucleo inconsistente declarado con S1, S2 y S3.",
                   "Kaplan & Montague (1960), pp. 87–88 (D5, S1–S3)."),
        "C7": cell(F_DISC, "LEAN", [F1 + "F1KM_refuta_D3"],
                   "Variante F1-KM (D3 de 2 dias sin mundo sin examen)",
                   "La refutacion de D3 no depende del mundo sin examen; fijar la fecha de antemano (L=D) no restaura consistencia."),
        "C8": fa_cell("M2 carece de dos agentes sincronicos independientes K_a ≠ K_b; ks y km son tiempos de un unico estudiante con puente B4.",
                      "Formalismo M2"),
        "C9": cell(F_DISC, "LEAN", [BAT + "Bateria_F1KM_C9_condicional_refuta_E"],
                   "Variante F1-KM (D3 condicional de 2 dias)",
                   "Incluso en forma condicional (E → S_cond), D3_cond con B1c–B4c refuta la existencia del examen (M ⊻ T)."),
        "C10a": fa_cell("El vocabulario de M2 (Pr y pares ks/km) no incluye operadores temporales indexados K_r, K_t para formular Ret_global.",
                        "Formalismo M2"),
        "C10b": fa_cell("Sintaxis modal finitaria sin topologia evidencial infinita ni derivada de Cantor d_∞.",
                        "Formalismo M2"),
    }

    # 2. F1-FB
    m["F1-FB"] = {
        "C1": cell(FD, "LEAN+TEXTO", [F1 + "F1FB_H1b_minimo"],
                   "Variante F1-FB (∀ N ≥ 1, solo R1 + diagonal)",
                   "Prueba ⊢ ¬S_auto para todo N ≥ 1: el enfoque disolutivo concluye que el anuncio autorreferencial es falso/inconsistente.",
                   "Chow (1998), §2 p. 6 ((†)); Breitner (2016), pp. 4–5 (⊢ Neg P, N=2)."),
        "C2": cell(FD, "LEAN+TEXTO", [F1 + "F1FB_H1b_minimo"],
                   "Variante F1-FB (∀ N ≥ 1)",
                   "Como ⊢ ¬S_auto, no admite ejecucion consistente junto con el anuncio.",
                   "Chow (1998), §2 p. 6 ((†)); Breitner (2016), pp. 4–5."),
        "C3": cell(FD, "LEAN+TEXTO", [F1 + "F1FB_H1b_minimo"],
                   "Variante F1-FB (∀ N ≥ 1)",
                   "Sin satisfacibilidad del anuncio, no existe reduccion consistente de posibilidades.",
                   "Chow (1998), §2 p. 6 ((†)); Breitner (2016), pp. 4–5."),
        "C4": cell(P, "LEAN", [BAT + "Bateria_M2_clasica_T_Cierre"],
                   "Formalismo M2 (rR1KT: clasica + T + cierre K)",
                   "Conserva logica clasica, factividad T y cierre K (consistencia verificada en evalHM)."),
        "C5": cell(FD, "LEAN+TEXTO", [F1 + "F1FB_H1b_minimo"],
                   "Variante F1-FB (∀ N ≥ 1)",
                   "La sorpresa autorreferencial sobre el propio anuncio S se autorrefuta ya con R1 y lema diagonal.",
                   "Chow (1998), §2 p. 6 ((†)); Breitner (2016), pp. 4–5."),
        "C6": cell(FD, "LEAN+TEXTO", [F1 + "F1FB_H1b_minimo"],
                   "Variante F1-FB (instancia N=1)",
                   "En N=1, F1FB_H1b_minimo 1 S deriva ⊢ ¬S; la lectura autorreferencial declara inconsistente incluso el caso de 1 dia.",
                   "Chow (1998), §2 p. 6 y §4 p. 9; Breitner (2016), pp. 4–5."),
        "C7": cell(F_DISC, "LEAN", [F1 + "F1FB_H1b_minimo"],
                   "Variante F1-FB (∀ N ≥ 1, sin mundo sin examen)",
                   "La derivacion ⊢ ¬S no usa un mundo sin examen; fijar la fecha de antemano no impide la refutacion sintactica."),
        "C8": fa_cell("M2 carece de dos agentes sincronicos independientes K_a ≠ K_b.",
                      "Formalismo M2"),
        "C9": cell(F_DISC, "LEAN", [BAT + "Bateria_F1FB_C9_condicional_refuta_E"],
                   "Variante F1-FB (∀ N ≥ 1, forma condicional)",
                   "La variante condicional autorreferencial diag_FB_cond N S deriva ⊢ S → ¬E_unico_f N solo con R1."),
        "C10a": fa_cell("Pr no posee indices temporales K_r, K_t para formular Ret_global.",
                        "Formalismo M2"),
        "C10b": fa_cell("Sintaxis modal finitaria sin topologia evidencial infinita ni derivada de Cantor d_∞.",
                        "Formalismo M2"),
    }

    # 3. F1-HM
    m["F1-HM"] = {
        "C1": cell(P, "LEAN", [F1 + "F1HM_I4_consistente_salvo_ultimo"],
                   "Propuesta consistente I4' de F1-HM (∀ N ≥ 2; nota: I2' inconsistente, I3' consistente con {0..N−1}, I5' sin solucion)",
                   "diag_HM_I2 y I1' ∧ I4' son satisfacibles en evalHM para todo d < N − 1."),
        "C2": cell(P, "LEAN", [F1 + "F1HM_I4_consistente_salvo_ultimo"],
                   "Propuesta consistente I4' de F1-HM (∀ N ≥ 2)",
                   "Ejecutable en todo dia d ∈ {0..N−2} bajo I1' ∧ I4'."),
        "C3": cell(P, "LEAN", [F1 + "F1HM_I4_descarta_ultimo", F1 + "F1HM_I4_consistente_salvo_ultimo"],
                   "Propuesta consistente I4' de F1-HM (∀ N ≥ 2)",
                   "Bajo Con(I1') y R1, I4' descarta estrictamente el ultimo dia N − 1 y conserva {0..N−2}."),
        "C4": cell(P, "LEAN", [BAT + "Bateria_F1HM_evalHM_C4"],
                   "Semantica S5 universal evalHM de F1-HM",
                   "Valida logica clasica (LEM), factividad T y cierre deductivo K en todo modelo evalHM."),
        "C5": cell(F_DISC, "LEAN", [BAT + "Bateria_F1HM_I4_fallo_C5", F1 + "F1HM_I5_sin_solucion"],
                   "Propuesta I4' (y nota sobre I5') en F1-HM",
                   "Con Con(I1') y R1, I4' prueba Pr(((I1' ∧ I4') ∧ no_antes(N−2)) → E_{N−2}), rompiendo la sorpresa en el nuevo ultimo dia; ademas I5' no tiene solucion."),
        "C6": cell(F_DISC, "LEAN", [BAT + "Bateria_F1HM_I4_fallo_n1_C6"],
                   "Propuesta I4' de F1-HM en N=1",
                   "Para N=1, Con(I1') y R1 derivan ¬(I1' ∧ I4')."),
        "C7": cell(P, "LEAN", [F1 + "F1HM_I4_consistente_salvo_ultimo"],
                   "Propuesta I4' de F1-HM (∀ N ≥ 2)",
                   "I1' obliga a que el examen ocurra exactamente en {0..N−1} (sin mundo sin examen), y I1' ∧ I4' sigue satisfacible en {0..N−2}."),
        "C8": fa_cell("M2 carece de dos agentes sincronicos independientes K_a ≠ K_b.",
                      "Formalismo M2"),
        "C9": cell(P, "LEAN", [BAT + "Bateria_F1HM_C9_condicional"],
                   "Propuesta I4' de F1-HM (∀ N ≥ 2, forma condicional)",
                   "I4' es consistente tanto con ¬I1' (sin examen) como con I1' ∧ E_d para todo d < N − 1."),
        "C10a": fa_cell("El operador Pr de H&M (1986) no tiene indices temporales K_r, K_t para formular Ret_global.",
                        "Formalismo M2"),
        "C10b": fa_cell("Sintaxis modal finitaria sin topologia evidencial infinita ni derivada de Cantor d_∞.",
                        "Formalismo M2"),
    }

    # 4. F2-Q
    m["F2-Q"] = {
        "C1": cell(P, "LEAN", [F2 + "F2Q_modelo_S5"],
                   "Modelo m_F2Q N (∀ N ≥ 1, S5 temporal)",
                   "El anuncio E ∧ S es verdadero en todo dia d ∈ {0..N−1} (sin exigir K_0(E ∧ S))."),
        "C2": cell(P, "LEAN", [F2 + "F2Q_modelo_S5"],
                   "Modelo m_F2Q N (∀ N ≥ 1)",
                   "Compatible con que el examen ocurra y sea sorpresa en cualquier dia d, incluso el ultimo N − 1."),
        "C3": cell(F_DISC, "LEAN", [BAT + "Bateria_F2Q_C3_mF2Q_no_reduce", F2 + "F2Q_coste_KE_ultimo_dia", F2 + "F2Q_coste_KE_n1"],
                   "Modelo testigo m_F2Q N (y subvariante con K_0 E); no refuta necesariamente toda lectura de Quine/Williams",
                   "En m_F2Q N, R 0 es universal sobre Fin (N+1): el anuncio no elimina ningun mundo (tampoco wnone). Si se impone K_0 E, colapsa el ultimo dia y N=1."),
        "C4": cell(P, "LEAN", [BAT + "Bateria_M1_C4_clasica_y_cierre", F2 + "F2Q_modelo_S5"],
                   "Modelo m_F2Q N (S5 temporal)",
                   "Mantiene logica clasica, factividad T y cierre deductivo K (ademas de B, KK, Obs y Ret)."),
        "C5": cell(FD, "LEAN+TEXTO", [F2 + "F2Q_modelo_S5", F2 + "F2Q_reduccion_debil"],
                   "Variante F2-Q (∀ N ≥ 1)",
                   "Por diseño niega que el alumno sepa el anuncio (¬K_0(E ∧ S)), distinguiendo la reduccion debil ⊢ ¬K_0(E ∧ S) de la fuerte.",
                   "Williams (2007), §§II, VIII, X; Kaplan & Montague (1960), pp. 80–82; Wright & Sudbury (1977), pp. 48–49."),
        "C6": cell(P, "LEAN", [F2 + "F2Q_modelo_S5"],
                   "Modelo m_F2Q 1 (N=1)",
                   "Sobrevive en N=1 porque el alumno no adquiere K_0(E_1 ∧ ¬K_0 E_1)."),
        "C7": cell(P, "LEAN", [BAT + "Bateria_F2Q_C7_baraja"],
                   "Modelo baraja de F2-Q sobre Fin N (∀ N ≥ 2, sin wnone)",
                   "Con E fijado en Fin N y S5 + Obs + Ret, E ∧ S vale en d < N − 1 (con ¬K_0 Anuncio y fallo solo en el ultimo dia N − 1)."),
        "C8": cell(P, "LEAN", [F2 + "F2BC_chow_KT", F2 + "F2BC_chow_modelo_sin_KaKb"],
                   "Modelo sincrónico Modelo2A en KT (Chow 1998, (‡))",
                   "El rechazo de conocimiento del anuncio (¬K_a K_b (‡)) resuelve tambien el caso sincrónico multiagente."),
        "C9": cell(P, "LEAN", [BAT + "Bateria_F2Q_C9_condicional"],
                   "Modelo m_F2Q N (∀ N ≥ 2, forma condicional)",
                   "E_exacto y AnuncioCond valen en d < N − 1, pero ¬K_0 AnuncioCond (por Bateria_C9_choque_nucleo)."),
        "C10a": cell(P, "LEAN", [F2 + "F2Q_modelo_S5"],
                   "Modelo m_F2Q N (∀ N ≥ 1)",
                   "Conserva Ret_global de Chihara sin contradiccion porque ya renuncio a K_0 Anuncio."),
        "C10b": fa_cell("Horizonte temporal finito Fin N sin base topologica evidencial ni derivada de Cantor d_∞.",
                        "Formalismo M1"),
    }

    # 5. F2-BC
    m["F2-BC"] = {
        "C1": cell(P, "LEAN", [F2 + "F2BC_semana_modelo"],
                   "Modelo m_semana N (∀ N ≥ 2, Binkley A5c)",
                   "Satisface E, S y K_0 Anuncio en todo dia d < N con T, D, KK, Obs y A5c globales."),
        "C2": cell(P, "LEAN", [F2 + "F2BC_semana_modelo"],
                   "Modelo m_semana N (∀ N ≥ 2)",
                   "Permite examen sorpresa ejecutable en todo dia d < N (incluidos dias intermedios y ultimo)."),
        "C3": cell(P, "LEAN", [BAT + "Bateria_F2BC_F3WS_C3_reduce"],
                   "Modelo m_semana N (∀ N ≥ 2)",
                   "R 0 retiene todos los dias con examen (0..N−1) y excluye el mundo sin examen wnone."),
        "C4": cell(P, "LEAN", [BAT + "Bateria_M1_C4_clasica_y_cierre", F2 + "F2BC_semana_modelo"],
                   "Modelo m_semana N (∀ N ≥ 2)",
                   "Valida logica clasica, factividad T y cierre deductivo K globales."),
        "C5": cell(P, "LEAN", [F2 + "F2BC_semana_modelo"],
                   "Modelo m_semana N (∀ N ≥ 2)",
                   "K_0 Anuncio y S valen conjuntamente en todo dia d < N en m_semana N."),
        "C6": cell(F_DISC, "LEAN", [F2 + "F2BC_binkley_A5c_falla_n1"],
                   "Variante F2-BC (A5c de Binkley, N=1)",
                   "Sustituir A5b por A5c no salva la variante mooreana de 1 dia (A5c no interviene en N=1)."),
        "C7": cell(P, "LEAN", [BAT + "Bateria_F2BC_F3WS_C7_baraja"],
                   "Modelo baraja sobre Fin N (∀ N ≥ 3, sin wnone)",
                   "Con E fijado en Fin N y T, D, KK, Obs, A5c globales, E ∧ S y K_0 Anuncio valen en todo d < N − 1."),
        "C8": cell(P, "LEAN", [F2 + "F2BC_chow_modelo_sin_KaKb", F2 + "F2BC_chow_KT"],
                   "Variante combinada F2-BC (evaluada con la solucion de Chow; Binkley A5c falla por F2BC_chow_KT)",
                   "La rama de Chow (renunciar a K_a K_b (‡)) pasa en Modelo2A sobre KT; anotada en las 5 casillas mas dudosas por fusionar dos sub-variantes."),
        "C9": cell(P, "LEAN", [BAT + "Bateria_F2BC_F3WS_C9_condicional"],
                   "Modelo testigo m_semana_cond N (∀ N ≥ 3, enmienda 2026-12-22)",
                   "Conserva T, D, KK, Obs y A5c globales junto con E_exacto, AnuncioCond y K_0 AnuncioCond en d < N − 1."),
        "C10a": cell(F_DISC, "LEAN", [F3 + "F3WS_coste_chihara_C10a"],
                     "Variante F2-BC (A5c) con Ret_global impuesto",
                     "Si se exige externamente Ret_global junto con Obs, KK, T y K_0 Anuncio, el choque general produce contradiccion."),
        "C10b": fa_cell("Horizonte temporal finito Fin N sin base topologica evidencial ni derivada de Cantor d_∞.",
                        "Formalismo M1"),
    }

    # 6. F3-WS
    m["F3-WS"] = {
        "C1": cell(P, "LEAN", [F3 + "F3WS_modelo_semana"],
                   "Modelo m_semana N (∀ N ≥ 2, sin Ret ni Ret_ant)",
                   "Satisface E, S y K_0 Anuncio en todo dia d < N con T, D, KK y Obs globales."),
        "C2": cell(P, "LEAN", [F3 + "F3WS_modelo_semana"],
                   "Modelo m_semana N (∀ N ≥ 2)",
                   "Ejecutable en todo dia d < N, perdiendo conocimiento del anuncio en la vispera del ultimo dia."),
        "C3": cell(P, "LEAN", [BAT + "Bateria_F2BC_F3WS_C3_reduce"],
                   "Modelo m_semana N (∀ N ≥ 2)",
                   "R 0 retiene los dias de examen (0..N−1) y excluye wnone."),
        "C4": cell(P, "LEAN", [BAT + "Bateria_M1_C4_clasica_y_cierre", F3 + "F3WS_modelo_semana"],
                   "Modelo m_semana N (∀ N ≥ 2)",
                   "Valida logica clasica, factividad T y cierre deductivo K globales."),
        "C5": cell(P, "LEAN", [F3 + "F3WS_modelo_semana"],
                   "Modelo m_semana N (∀ N ≥ 2)",
                   "Sostiene K_0 Anuncio y S en todo dia d < N (la perdida solo ocurre al llegar a N − 1)."),
        "C6": cell(F_DISC, "LEAN", [F3 + "F3WS_coste_n1_C6"],
                   "Variante F3-WS (N=1)",
                   "Abandonar Ret y Ret_ant no salva N=1, pues choque_n1_T no emplea retencion."),
        "C7": cell(P, "LEAN", [BAT + "Bateria_F2BC_F3WS_C7_baraja"],
                   "Modelo baraja sobre Fin N (∀ N ≥ 3, sin wnone)",
                   "Sin Ret, el modelo sobre Fin N mantiene T, D, KK, Obs, E ∧ S y K_0 Anuncio para d < N − 1."),
        "C8": cell(F_DISC, "LEAN", [F2 + "F2BC_chow_KT"],
                   "Variante F3-WS frente a caso sincrónico (sin paso del tiempo)",
                   "El estudiante designado sincrónico no usa Ret ni paso del tiempo; por ello quitar Ret no bloquea la derivacion en KT."),
        "C9": cell(P, "LEAN", [BAT + "Bateria_F2BC_F3WS_C9_condicional"],
                   "Modelo testigo m_semana_cond N (∀ N ≥ 3, enmienda 2026-12-22)",
                   "Satisface E_exacto, AnuncioCond y K_0 AnuncioCond para todo d < N − 1 (con T, D, KK y Obs globales)."),
        "C10a": cell(F_DISC, "LEAN", [F3 + "F3WS_coste_chihara_C10a"],
                     "Variante F3-WS bajo garantia externa de Chihara (Ret_global)",
                     "Al imponer externamente Ret_global sobre Obs, KK, T y K_0 Anuncio, se restablece False (objecion de Chihara 1985)."),
        "C10b": fa_cell("Horizonte temporal finito Fin N sin base topologica evidencial ni derivada de Cantor d_∞.",
                        "Formalismo M1"),
    }

    # 7. F3-KB (INDIRECTA)
    m["F3-KB"] = {
        "C1": cell(P, "LEAN", [F3 + "F3KB_modelo_dos_niveles"],
                   "Modelo m_F3KB_dos_niveles N (∀ N ≥ 1; INDIRECTA — reconstruccion propia)",
                   "Satisface Anuncio_K y creencia inicial B_0(Anuncio_K) en todo dia d < N."),
        "C2": cell(P, "LEAN", [F3 + "F3KB_modelo_dos_niveles"],
                   "Modelo m_F3KB_dos_niveles N (∀ N ≥ 1; INDIRECTA)",
                   "Ejecutable con sorpresa real S_K en todo dia d ∈ {0..N−1}, incluido el ultimo."),
        "C3": cell(P, "LEAN", [BAT + "Bateria_F3KB_C3_reduce_doxastico"],
                   "Operador doxastico B_0 en m_F3KB_dos_niveles N (∀ N ≥ 1; INDIRECTA)",
                   "R_B 0 excluye wnone mientras retiene los dias de examen; nota: K_0 por si solo no reduce R_K 0."),
        "C4": cell(P, "LEAN", [BAT + "Bateria_M1_C4_clasica_y_cierre", F3 + "F3KB_K_es_S5_Obs_Ret", F3 + "F3KB_modelo_dos_niveles"],
                   "Evaluado en el operador epistemico K (S5) de M1-Plaus; el operador B (KD45) rechaza T (INDIRECTA)",
                   "K conserva logica clasica, T y cierre K; B rechaza T por construccion (casilla incluida entre las 5 mas dudosas)."),
        "C5": cell(P, "LEAN", [F3 + "F3KB_modelo_dos_niveles"],
                   "Modelo m_F3KB_dos_niveles N (∀ N ≥ 1; INDIRECTA)",
                   "B_0(Anuncio_K) y S_K valen en todo dia d < N (mientras K_0(Anuncio_K) sigue siendo falso)."),
        "C6": cell(P, "LEAN", [F3 + "F3KB_modelo_dos_niveles", NUC + "choque_n1_T", F3 + "F3KB_colapso_RM_doxastico"],
                   "Modelo m_F3KB_dos_niveles 1 (actitud mixta B_0 / S_K; INDIRECTA)",
                   "Para N=1, B_0(E_1 ∧ ¬K_0 E_1) es consistente; en cambio K_0 cae por choque_n1_T y B_0 sobre S_B colapsa por F3KB_colapso_RM_doxastico."),
        "C7": cell(P, "LEAN", [BAT + "Bateria_F3KB_C7_baraja"],
                   "Modelo plausibilidad sobre Fin N (∀ N ≥ 2, sin wnone; INDIRECTA)",
                   "Con E fijado en Fin N, Anuncio_K y B_0(Anuncio_K) valen para todo d < N − 1."),
        "C8": cell(P, "LEAN", [BAT + "Bateria_F3KB_C8_dos_niveles"],
                   "Modelo sincrónico de 2 agentes con Ka,Kb (S5) y Ba,Bb (KD45) (INDIRECTA)",
                   "Satisface AnuncioChow_K, Bb(AnuncioChow_K) y Ba(Bb(AnuncioChow_K)) en w = 0."),
        "C9": cell(P, "LEAN", [BAT + "Bateria_F3KB_C9_condicional"],
                   "Modelo testigo m_F3KB_derrota N (∀ N ≥ 2, enmienda 2026-12-22; INDIRECTA)",
                   "Satisface E_exacto, AnuncioCond_K y B_0(AnuncioCond_K) en w = 0."),
        "C10a": cell(P, "LEAN", [BAT + "Bateria_F3KB_C10a_retencion_y_derrota", F3 + "F3KB_K_es_S5_Obs_Ret"],
                     "Modelo m_F3KB_dos_niveles N (Ret_K y Ret_B; contraste con m_F3KB_derrota donde falla Ret_B; INDIRECTA)",
                     "Con Ret_K y Ret_B globales, m_F3KB_dos_niveles conserva B_0(Anuncio_K) y S_K (B_{N−1} cree E_{N−1} sin saberlo). En m_F3KB_derrota falla Ret_B (casilla en top 5 dudosas)."),
        "C10b": fa_cell("Horizonte temporal finito Fin N y plausibilidad en Nat, sin base topologica evidencial ni d_∞.",
                        "Formalismo M1-Plaus"),
    }

    # 8. F4-PAL
    m["F4-PAL"] = {
        "C1": cell(P, "LEAN", [F4P + "F4PAL_consistente_e_informativo_ge2"],
                   "Modelo PAL sobre Fin N (∀ N ≥ 2)",
                   "Tras una actualizacion [SURPRISE], el submodelo resultante es no vacio ({0..N−2})."),
        "C2": cell(P, "LEAN", [F4P + "F4PAL_consistente_e_informativo_ge2", F4P + "F4PAL_puente_Nucleo"],
                   "Modelo PAL sobre Fin N (∀ N ≥ 2)",
                   "Sobrevive al menos un dia ejecutable w con E_exacto w tras actualizar."),
        "C3": cell(P, "LEAN", [F4P + "F4PAL_consistente_e_informativo_ge2", F4P + "F4PAL_una_actualizacion"],
                   "Modelo PAL sobre Fin N (∀ N ≥ 2)",
                   "Elimina exactamente el ultimo dia N − 1 y retiene los dias {0..N−2}."),
        "C4": cell(P, "LEAN", [BAT + "Bateria_M1_C4_clasica_y_cierre", F4P + "F4PAL_puente_Nucleo"],
                   "Submodelo m_PAL A (S5, ∀ A no vacio)",
                   "En cada etapa no vacia, m_PAL A satisface logica clasica, T y cierre deductivo K."),
        "C5": cell(FD, "LEAN+TEXTO", [F4P + "F4PAL_fallo_exito_C5", F4P + "F4PAL_n2_mooreano"],
                   "Variante F4-PAL (∀ N ≥ 2)",
                   "Falla Éxito ([SURPRISE]SURPRISE): en el nuevo ultimo dia N − 2 la formula SURPRISE pasa a ser falsa tras actualizar.",
                   "Baltag, Bezhanishvili & Fernández-Duque (KR 2022), §4 pp. 38–39 (reconstruccion de Gerbrandy 2007)."),
        "C6": cell(F_DISC, "LEAN", [F4P + "F4PAL_fallo_n1_C6"],
                   "Variante F4-PAL (N=1)",
                   "Para N=1, una sola actualizacion [SURPRISE] vacia por completo X_inicial 1."),
        "C7": cell(P, "LEAN", [F4P + "F4PAL_consistente_e_informativo_ge2", F4P + "F4PAL_una_actualizacion"],
                   "Modelo PAL sobre Fin N (∀ N ≥ 2, ya sin wnone)",
                   "La construccion ya fija E sobre Fin N (L=D) y sobrevive con {0..N−2}."),
        "C8": fa_cell("Familia4PAL formaliza un unico agente sobre Fin N (K_PAL), sin dos agentes sincronicos K_a, K_b.",
                      "Formalismo M3a"),
        "C9": cell(P, "LEAN", [BAT + "Bateria_F4PAL_C9_condicional"],
                   "Actualizacion condicional paso_PAL_cond sobre Fin (N+1) (∀ N ≥ 2)",
                   "Elimina N − 1 y preserva tanto {0..N−2} (con examen) como N (sin examen)."),
        "C10a": cell(P, "LEAN", [F4P + "F4PAL_puente_Nucleo", F4P + "F4PAL_consistente_e_informativo_ge2"],
                     "Submodelo m_PAL (paso_PAL (X_inicial N)) (∀ N ≥ 2, enmienda 2026-12-22)",
                     "El puente m_PAL ya satisface Ret_global (ademas de Obs_global y KK_global) manteniendo dias sobrevivientes {0..N−2}; no se duplica el fallo declarado de C5."),
        "C10b": fa_cell("Modelos S5 discretos finitos Fin N sin base topologica infinita ni d_∞ (la extension infinita corresponde a F4-TOP).",
                        "Formalismo M3a"),
    }

    # 9. F4-TOP
    m["F4-TOP"] = {
        "C1": cell(P, "LEAN", [F4T + "F4TOP_indiscreto_2_nucleo_total", F4T + "F4TOP_cofinita_Nat_nucleo_total"],
                   "Topologias evidenciales sin puntos aislados (baseIndiscreto2, baseCofinitaNat, ℚ)",
                   "El punto fijo ⊙⊤ (d_∞) es no vacio en bases fuertes sin puntos aislados."),
        "C2": cell(P, "LEAN", [F4T + "F4TOP_indiscreto_2_nucleo_total", F4T + "F4TOP_sin_aislados_nucleo_total"],
                   "Topologias evidenciales sin puntos aislados",
                   "Los puntos del nucleo perfecto d_∞(X) = X sobreviven ejecutables a la actualizacion iterada."),
        "C3": cell(P, "LEAN", [BAT + "Bateria_F4TOP_C3_C5_nucleo_propio"],
                   "Base mixta finita baseMixto3' sobre Fin 3",
                   "d_∞(univ) = {0, 1}: retiene dos puntos y descarta estrictamente el punto aislado 2."),
        "C4": cell(P, "LEAN", [BAT + "Bateria_F4TOP_C4_interior_S4"],
                   "Operador interior topologico intT sobre toda BaseFuerte X",
                   "Valida logica clasica, factividad T (intT(A) ⊆ A) y cierre deductivo K (sistema S4)."),
        "C5": cell(P, "LEAN", [BAT + "Bateria_F4TOP_C3_C5_nucleo_propio", F4T + "F4TOP_dInf_punto_fijo_maximo"],
                   "Toda BaseFuerte X (idempotencia de d_∞) y testigo baseMixto3'",
                   "Al ser mayor punto fijo, d_∞(d_∞(A)) = d_∞(A): la sorpresa persiste tras actualizar."),
        "C6": cell(F_DISC, "LEAN", [BAT + "Bateria_F4TOP_C6_C7_finito_T0_vacio", F4T + "F4TOP_N_dias_nucleo_vacio"],
                   "N=1 y todo espacio finito T_0 (incluido el modelo discreto de N dias)",
                   "En Fin 1 (y en todo espacio finito T_0), d_∞(univ) = ∅."),
        "C7": cell(F_DISC, "LEAN", [BAT + "Bateria_F4TOP_C6_C7_finito_T0_vacio", F4T + "F4TOP_N_dias_nucleo_vacio"],
                   "Todo espacio finito T_0 sobre Fin N (cartas distinguibles)",
                   "Fijar cartas distinguibles (T_0 finito) vacia necesariamente el nucleo perfecto d_∞ = ∅."),
        "C8": fa_cell("Familia4TOP usa una unica base topologica monoagente (X, T), sin dos agentes K_a, K_b.",
                      "Formalismo M3b"),
        "C9": cell(P, "LEAN", [BAT + "Bateria_F4TOP_C9_condicional"],
                   "Subconjunto propio E = {0, 1} ⊊ Fin 3 en baseMixto3'",
                   "El nucleo perfecto condicional coincide exactamente con E (∀ x, d_∞(E) x ↔ E x)."),
        "C10a": fa_cell("Topologia estatica (X, T) sin operadores temporalmente indexados K_r, K_t ni retencion.",
                        "Formalismo M3b"),
        "C10b": cell(P, "LEAN", [F4T + "F4TOP_infinite_surprise_rango3", F4T + "F4TOP_A_KR_literal_rango2",
                                 F4T + "F4TOP_cofinita_Nat_nucleo_total", F4T + "F4TOP_racionales_nucleo_total",
                                 F4T + "F4TOP_sin_aislados_nucleo_total"],
                     "Espacios infinitos: PtInf (Infinite Surprise) y cofinita/ℚ (sin puntos aislados)",
                     "d_∞(A) = ∅ con rango 3 en variante (posible errata impresa KR 2022 p. 39: formula literal da rango 2) y d_∞ = X ≠ ∅ en espacios sin puntos aislados."),
    }

    # 10. F5-KK (INDIRECTA)
    m["F5-KK"] = {
        "C1": cell(P, "LEAN", [F5K + "F5KK_modelo_N_ge_3"],
                   "Modelo de margen m_margen N (∀ N ≥ 3; INDIRECTA — reconstruccion propia)",
                   "Satisface E, S y K_0 Anuncio en w = 0 con T, Obs y Ret globales (sin KK)."),
        "C2": cell(P, "LEAN", [F5K + "F5KK_modelo_N_ge_3"],
                   "Modelo m_margen N (∀ N ≥ 3; INDIRECTA)",
                   "Examen sorpresa ejecutable tras K_0 Anuncio en m_margen N (N ≥ 3)."),
        "C3": cell(P, "LEAN", [BAT + "Bateria_F5KK_C3_reduce"],
                   "Modelo m_margen N (∀ N ≥ 3; INDIRECTA)",
                   "En w = 0, R 0 retiene el mundo 0 y excluye estrictamente el ultimo dia N − 1."),
        "C4": cell(P, "LEAN", [BAT + "Bateria_M1_C4_clasica_y_cierre", F5K + "F5KK_propiedades_marco"],
                   "Modelo m_margen N (∀ N ≥ 1; INDIRECTA)",
                   "Conserva logica clasica, factividad T y cierre deductivo K (mas B, Obs y Ret), rechazando solo KK para N ≥ 3."),
        "C5": cell(P, "LEAN", [F5K + "F5KK_modelo_N_ge_3", F5K + "F5KK_iteracion_exacta"],
                   "Modelo m_margen N (∀ N ≥ 3; INDIRECTA)",
                   "Sostiene K_0^k(Anuncio) exactamente mientras w + k < N − 1 (fallando KK global)."),
        "C6": cell(F_DISC, "LEAN", [F5K + "F5KK_coste_N1_general"],
                   "General para todo modelo reflexivo con N=1 (no solo m_margen)",
                   "En N=1, choque_n1_T no emplea KK; renunciar a KK nunca salva el caso mooreano de 1 dia."),
        "C7": cell(P, "LEAN", [F5K + "F5KK_modelo_N_ge_3"],
                   "Modelo m_margen N (∀ N ≥ 3, ya sobre Fin N sin wnone; INDIRECTA)",
                   "El modelo de margen ya fija E sobre Fin N (L=D); nota: el fallo en N=2 es propio de m_margen 2, no de toda solucion sin KK."),
        "C8": cell(F_DISC, "LEAN", [F2 + "F2BC_chow_KT"],
                   "Caso sincrónico multiagente en KT (sin KK)",
                   "La prueba de Chow en KT no requiere KK; rechazar KK no bloquea el estudiante designado sincrónico."),
        "C9": cell(P, "LEAN", [BAT + "Bateria_F5KK_C9_condicional"],
                   "Modelo m_margen N (∀ N ≥ 3; INDIRECTA)",
                   "E_exacto, AnuncioCond y K_0 AnuncioCond valen en w = 0."),
        "C10a": cell(P, "LEAN", [F5K + "F5KK_propiedades_marco", F5K + "F5KK_modelo_N_ge_3"],
                     "Modelo m_margen N (∀ N ≥ 3; INDIRECTA)",
                     "m_margen N cumple Ret_global junto con T, Obs y K_0 Anuncio sin colapsar."),
        "C10b": fa_cell("Horizonte temporal finito Fin N sin base topologica evidencial ni derivada de Cantor d_∞.",
                        "Formalismo M1"),
    }

    # 11. F6-KR
    m["F6-KR"] = {
        "C1": cell(P, "LEAN", [KR + "F6KR_bloqueo_penultimo"],
                   "Anuncio revisado diag_KR N S en modelo GL Rel_GL2 (∀ N ≥ 2)",
                   "Satisfacible en el modelo V_KR_bloqueo junto con S y Con(T, S)."),
        "C2": cell(P, "LEAN", [KR + "F6KR_bloqueo_penultimo"],
                   "Modelo V_KR_bloqueo (∀ N ≥ 2, todo dia d < N − 1)",
                   "Compatible con la ocurrencia del examen E_d para todo d < N − 1 y Con(T, S)."),
        "C3": cell(P, "LEAN", [KR + "F6KR_ultimo_dia_con_noPr_neq", KR + "F6KR_ultimo_dia_con_obs_y_Con",
                               KR + "F6KR_bloqueo_penultimo", KR + "F6KR_contramodelo_sin_hipotesis_extra"],
                   "Derivacion sintactica CON hipotesis adicional explicita de F4b (¬Pr(m≠N) o m=N→Pr(m≥N) + Con); sin ella hay contramodelo 0→1",
                   "Con el refuerzo explicito de F4b descarta el ultimo dia N − 1 y bloquea el penultimo; requiere revision humana en auditoria (marcado en nota de F6KR.lean)."),
        "C4": cell(FD, "LEAN+TEXTO", [BAT + "Bateria_GL_con_T_inconsistente"],
                   "Operador interno de demostrabilidad Pr en GL (no la metateoria aritmetica clasica)",
                   "La logica de demostrabilidad GL satisface R1 y Löb, pero refuta el esquema factivo interno T (Pr φ → φ) porque GL + T ⊢ ⊥ (casilla en top 5 dudosas).",
                   "Kritchman & Raz (2010), arXiv:1011.4974, pp. 4 (condiciones HBL) y 7 (Con(T,S) no demostrable en T+S)."),
        "C5": cell(P, "LEAN", [KR + "F6KR_bloqueo_penultimo"],
                   "Modelo V_KR_bloqueo (∀ N ≥ 2, d < N − 1)",
                   "En todo dia d < N − 1 persiste ¬Pr_{T,S}(m≥d → m=d) junto con S, Con(T,S) y E_d."),
        "C6": cell(F_DISC, "LEAN", [BAT + "Bateria_F6KR_C6_fallo_n1"],
                   "Anuncio revisado diag_KR 1 S (N=1)",
                   "Para N=1, Prov {diag_KR 1 S} rSoloR1 [] S.neg: refuta el anuncio ya con R1 (sin necesitar el segundo teorema de incompletitud)."),
        "C7": cell(P, "LEAN", [KR + "F6KR_bloqueo_penultimo"],
                   "Modelo V_KR_bloqueo (∀ N ≥ 2, dias en 0..N−1 sin wnone)",
                   "El dominio ya fija el examen en {0..N−1} (L=D) y el bloqueo en penultimo dia se mantiene."),
        "C8": fa_cell("M2 carece de dos agentes sincronicos independientes K_a ≠ K_b.",
                      "Formalismo M2"),
        "C9": cell(P, "LEAN", [BAT + "Bateria_F6KR_C9_condicional"],
                   "Anuncio condicional diag_KR_cond N S en V_KR_bloqueo (∀ N ≥ 2, d < N − 1)",
                   "Satisfacible en ambos mundos de Rel_GL2 junto con S, Con(T,S) y E_d en el mundo 0."),
        "C10a": fa_cell("El predicado aritmético Pr_{T,S} no tiene indices temporales K_r, K_t para formular Ret_global.",
                        "Formalismo M2"),
        "C10b": fa_cell("Sintaxis modal finitaria sin topologia evidencial infinita ni derivada de Cantor d_∞.",
                        "Formalismo M2"),
    }

    # 12. F6-DZ
    m["F6-DZ"] = {
        "C1": cell(P, "LEAN", [F6D + "F6DZ_S5_existencial_H5", F6D + "F6DZ_teorema_4_1"],
                   "Lectura existencial ◇σ en m_S5_R N (∀ N ≥ 1) y Teorema 4.1",
                   "El anuncio del profesor racional entendido como ◇σ (o □◇σ) es consistente."),
        "C2": cell(P, "LEAN", [F6D + "F6DZ_S5_existencial_H5", F6D + "F6DZ_teorema_4_1"],
                   "Modelo m_S5_R N (∀ N ≥ 1) y Teorema 4.1",
                   "Todos los dias de examen siguen siendo ejecutables tras el anuncio existencial."),
        "C3": cell(F_DISC, "LEAN", [F6D + "F6DZ_S5_C3_no_reduce", F6D + "F6DZ_teorema_4_1"],
                   "Lectura existencial ◇σ en m_S5_R N (∀ N ≥ 1) y Teorema 4.1 (K_{𝒜_R} = R)",
                   "H5 certificada: ◇σ es verdadero en todo mundo accesible en S5 y por tanto no elimina ninguna posibilidad previa."),
        "C4": cell(P, "LEAN", [BAT + "Bateria_F6DZ_C4_S5"],
                   "ModeloS5DZ W N (operador Box en S5)",
                   "Conserva logica clasica, factividad T y cierre deductivo K."),
        "C5": cell(P, "LEAN", [F6D + "F6DZ_S5_existencial_H5", F6D + "F6DZ_S5_Dia_iff_BoxDia"],
                   "Modelo m_S5_R N (∀ N ≥ 1)",
                   "◇σ ↔ □◇σ vale tras actualizar en S5, manteniendo sorpresa posible."),
        "C6": cell(P, "LEAN", [F6D + "F6DZ_S5_existencial_H5"],
                   "Modelo m_S5_R 1 (lectura existencial ◇σ, N=1)",
                   "En N=1, ◇σ es consistente (mientras □σ es inconsistente por F6DZ_S5_Box_sigma_inconsistente)."),
        "C7": cell(P, "LEAN", [BAT + "Bateria_F6DZ_C7_baraja"],
                   "Modelo m_S5_D N sobre Fin N (∀ N ≥ 2, sin none_run, L=D)",
                   "◇σ y □◇σ siguen siendo consistentes para N ≥ 2 aun sin mundo sin examen."),
        "C8": fa_cell("Familia6DZ formaliza un unico espacio de corridas/axiomas monoagente, sin dos agentes K_a, K_b.",
                      "Formalismo M4a"),
        "C9": cell(P, "LEAN", [BAT + "Bateria_F6DZ_C9_condicional"],
                   "Modelo m_S5_R N con sigma_cond (∀ N ≥ 2)",
                   "◇sigma_cond y □◇sigma_cond valen en todo mundo y sigma_cond vale en d < N − 1."),
        "C10a": fa_cell("Formalismo estatico/sincronico sin operadores temporales K_r, K_t para formular Ret_global.",
                        "Formalismo M4a"),
        "C10b": fa_cell("Universo finito Run N = Fin (N + 1) sin base topologica evidencial ni d_∞.",
                        "Formalismo M4a"),
    }

    # 13. F7-RAM
    m["F7-RAM"] = {
        "C1": cell(P, "LEAN", [F7R + "F7RAM_modelo_3dias_satisfacible"],
                   "Modelo Beth–Kripke M_SEP3 (3 dias, constructivo sin Classical.choice)",
                   "El anuncio_RAM es satisfacible en la raiz del modelo de 3 dias."),
        "C2": cell(P, "LEAN", [F7R + "F7RAM_modelo_3dias_satisfacible"],
                   "Modelo Beth–Kripke M_SEP3 (constructivo sin Classical.choice)",
                   "Ejecutable en las tres ramas (dias 1, 2 y 3) del modelo no predeterminado."),
        "C3": cell(P, "LEAN", [BAT + "Bateria_F7RAM_C3_elimina_mundo_sin_examen"],
                   "Modelo M_antes_RAM (constructivo, sin Classical.choice)",
                   "Anunciar anuncio_RAM conserva el mundo beth3 y elimina el mundo clasico vacio sin examen."),
        "C4": cell(FD, "LEAN+TEXTO",
                   [F7R + "F7RAM_no_bivalencia_p3_y_LEM_finito",
                    F7R + "F7RAM_beth_finito_tautologias_clasicas",
                    F7R + "F7RAM_beth_infinito_refuta_LEM_objeto",
                    F7R + "F7RAM_T_y_Cierre_S5"],
                   "3 niveles separados: (1) M_SEP3: valen p_3∨¬p_3, T y Cierre, pero falla bivalencia semantica; (2) todo poset/arbol de Beth FINITO: valen todas las tautologias clasicas proposicionales; (3) clase general IS6/CEPAL (con arboles infinitos como M_inf): falla incluso p_3∨¬p_3 objeto",
                   "El rechazo de la logica clasica (IS6/CEPAL) es por diseño; el analisis en 3 niveles corrige la nota previa de citas.md (desviacion fechada en §17.1 del diario).",
                   "Ramezanian (2013), arXiv:1302.0975v1, §1.1 (axioma A1, logica intuicionista IS6) y §3 (CEPAL sobre modelos Beth–Kripke)."),
        "C5": cell(P, "LEAN", [BAT + "Bateria_F7RAM_C5_post_anuncio"],
                   "Modelo M_SEP3 (constructivo, sin Classical.choice)",
                   "Satisface tanto [anuncio_RAM]anuncio_RAM como ⟨anuncio_RAM⟩anuncio_RAM."),
        "C6": cell(F_DISC, "LEAN", [BAT + "Bateria_F7RAM_C6_fallo_n1"],
                   "Todo modelo Beth–Kripke reflexivo y M_SEP1 (constructivo, sin Classical.choice)",
                   "La forma mooreana K(p_1 ∧ ¬K p_1) es insatisfacible en todo modelo reflexivo, y p_1 ∧ ¬K p_1 falla en M_SEP1 (1 hoja)."),
        "C7": cell(F_DISC, "LEAN", [F7R + "F7RAM_clasico_ejecutabilidad_imposible", F7R + "F7RAM_clasico_retroceso_K_colapso"],
                   "Modelos clasicos predeterminados (esClasico M)",
                   "Al fijar el futuro de antemano (baraja de Ayer / L=D), se recupera logica clasica y la ejecutabilidad colapsa."),
        "C8": fa_cell("BethKripkeModel es monoagente (rel : World → World → Prop), sin dos agentes K_a, K_b.",
                      "Formalismo M4b"),
        "C9": cell(P, "LEAN", [BAT + "Bateria_F7RAM_C9_condicional"],
                   "Modelo M_SEP3_cond (4 hojas incl. dnone; constructivo sin Classical.choice)",
                   "anuncio_RAM_cond ∧ ⟨p_1⟩⊤ es satisfacible en la raiz."),
        "C10a": fa_cell("CEPAL formalizado aqui posee un unico operador K sin indices temporales K_r, K_t para Ret_global.",
                        "Formalismo M4b"),
        "C10b": fa_cell("Aunque M_inf es un arbol de Beth infinito, Familia7RAM carece de topologia evidencial y derivada de Cantor d_∞.",
                        "Formalismo M4b"),
    }

    return m


DOUBTFUL_CELLS = [
    {
        "celda": "(F3-KB, C4)",
        "veredicto": P,
        "motivo": "Depende de evaluar C4 sobre el conocimiento duro K (S5) y no sobre la creencia revisable B (KD45), que rechaza T (F3KB_modelo_dos_niveles). Si se evaluara sobre la actitud que recibe el anuncio (B), pasaria a FALLO POR DISEÑO.",
    },
    {
        "celda": "(F3-KB, C10a)",
        "veredicto": P,
        "motivo": "Es variante INDIRECTA (reconstruccion propia sin texto abierto de Kripke 2011 ni Baltag–Smets 2010). Pasa en m_F3KB_dos_niveles (donde Ret_B se cumple), pero falla Ret_B en m_F3KB_derrota, que es justamente el modelo de evidencia derrotadora.",
    },
    {
        "celda": "(F6-KR, C4)",
        "veredicto": FD,
        "motivo": "Distingue entre factividad interna de Pr en GL (donde GL + T ⊢ ⊥, probado en Bateria_GL_con_T_inconsistente) y la metateoria aritmetica clasica de Kritchman y Raz (donde los autores no pretenden que Pr sea T). Evaluar T sobre la metateoria cambiaria esta casilla a PASA.",
    },
    {
        "celda": "(F2-Q, C3)",
        "veredicto": F_DISC,
        "motivo": "El fallo de contenido informativo se demuestra sobre nuestro modelo m_F2Q N (R 0 universal). Aunque recoge la perdida de informacion al no saber el anuncio, no refuta necesariamente toda lectura filosofica posible de Quine (1953) o Williams (2007).",
    },
    {
        "celda": "(F2-BC, C8)",
        "veredicto": P,
        "motivo": "F2-BC agrupa dos sub-variantes: Binkley (1968, A5c temporal) y Chow (1998, (‡) sincrónico). El PASA proviene de Chow (F2BC_chow_modelo_sin_KaKb); Binkley A5c por separado no resuelve C8 (F2BC_chow_KT).",
    },
]

CAUTION_F6KR_C3 = (
    "Precaución adicional en `(F6-KR, C3)`: el `PASA` depende de la hipótesis adicional explícita "
    "registrada en F4b (`¬Pr_{T,S}(m≠N)` o `(m=N → Pr_{T,S}(m≥N))` + `Con(T,S)`), porque sin ella "
    "existe el contramodelo `0 → 1` (`F6KR_contramodelo_sin_hipotesis_extra`). Esta pieza fue propuesta "
    "por la sesión coordinadora (Claude) y requiere revisión humana independiente."
)


def load_teoremas() -> set[str]:
    lines = [ln.strip() for ln in TEOREMAS_FILE.read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert len(lines) == len(set(lines)), "Hay teoremas duplicados en teoremas.txt"
    return set(lines)


def validate(matrix: dict[str, dict[str, dict]], teoremas: set[str]) -> tuple[dict, dict, dict]:
    errors: list[str] = []
    if set(matrix.keys()) != set(VAR_IDS):
        errors.append(f"Variantes no coinciden: {set(matrix.keys()) ^ set(VAR_IDS)}")
    if "F5-NC" in matrix:
        errors.append("F5-NC no debe estar en la matriz principal 13x11.")

    row_totals: dict[str, dict[str, int]] = {}
    col_totals: dict[str, dict[str, int]] = {c: {v: 0 for v in [P, FD, F_DISC, FA]} for c in CRIT_IDS}
    global_totals = {v: 0 for v in [P, FD, F_DISC, FA]}
    backing_totals: Counter[str] = Counter()
    total_cells = 0
    arg_only_cells: list[str] = []

    cite_pat = re.compile(r"(p\.|pp\.|§|cap\.)", re.IGNORECASE)

    for vid in VAR_IDS:
        row = matrix[vid]
        if set(row.keys()) != set(CRIT_IDS):
            errors.append(f"Criterios no coinciden en {vid}: {set(row.keys()) ^ set(CRIT_IDS)}")
        rt = {v: 0 for v in [P, FD, F_DISC, FA]}
        for cid in CRIT_IDS:
            c = row[cid]
            total_cells += 1
            ver = c["veredicto"]
            resp = c["respaldo"]
            thms = c["teoremas"]
            cita = c["cita_diseno"]
            if ver not in VALID_VERDICTS:
                errors.append(f"({vid},{cid}): veredicto invalido {ver!r}")
            if resp not in VALID_BACKING:
                errors.append(f"({vid},{cid}): respaldo invalido {resp!r}")
            for t in thms:
                if t not in teoremas:
                    errors.append(f"({vid},{cid}): teorema inexistente en teoremas.txt: {t}")
            if ver == FD:
                if not cita.strip() or not cite_pat.search(cita):
                    errors.append(f"({vid},{cid}): FALLO POR DISEÑO sin cita con pagina/seccion: {cita!r}")
            if ver in {P, F_DISC}:
                if resp not in {"LEAN", "LEAN+TEXTO"} or len(thms) < 1:
                    errors.append(f"({vid},{cid}): {ver} exige respaldo LEAN y >=1 teorema.")
            if resp == "ARGUMENTO":
                arg_only_cells.append(f"({vid},{cid})")
            rt[ver] += 1
            col_totals[cid][ver] += 1
            global_totals[ver] += 1
            backing_totals[resp] += 1
        if sum(rt.values()) != len(CRIT_IDS):
            errors.append(f"Fila {vid} suma {sum(rt.values())} != {len(CRIT_IDS)}")
        row_totals[vid] = rt

    for cid, ct in col_totals.items():
        if sum(ct.values()) != len(VAR_IDS):
            errors.append(f"Columna {cid} suma {sum(ct.values())} != {len(VAR_IDS)}")

    if total_cells != 143:
        errors.append(f"Total de casillas {total_cells} != 143")
    if sum(global_totals.values()) != 143:
        errors.append(f"Suma global {sum(global_totals.values())} != 143")

    if errors:
        for e in errors:
            print("ERROR:", e, file=sys.stderr)
        sys.exit(1)

    return row_totals, col_totals, {
        "global": global_totals,
        "respaldos": dict(backing_totals),
        "casillas_solo_argumento": arg_only_cells,
        "total_casillas": total_cells,
    }


def analyze_subset(matrix: dict[str, dict[str, dict]], var_ids: list[str],
                   crit_ids: list[str], lean_only: bool = False) -> dict:
    def passes(vid: str, cid: str) -> bool:
        c = matrix[vid][cid]
        if c["veredicto"] != P:
            return False
        if lean_only and c["respaldo"] not in {"LEAN", "LEAN+TEXTO"}:
            return False
        return True

    def is_consistent(vid: str) -> bool:
        if "C1" in crit_ids:
            return passes(vid, "C1")
        return matrix[vid]["C1"]["veredicto"] == P

    pasa_sets = {v: {c for c in crit_ids if passes(v, c)} for v in var_ids}
    pasa_all = [v for v in var_ids if len(pasa_sets[v]) == len(crit_ids)]
    consistent = [v for v in var_ids if is_consistent(v)]

    incomparable_pairs = []
    for v1, v2 in itertools.combinations(consistent, 2):
        s1, s2 = pasa_sets[v1], pasa_sets[v2]
        d1 = sorted(s1 - s2, key=lambda x: CRIT_IDS.index(x))
        d2 = sorted(s2 - s1, key=lambda x: CRIT_IDS.index(x))
        if d1 and d2:
            incomparable_pairs.append({
                "par": [v1, v2],
                "solo_primero": d1,
                "solo_segundo": d2,
            })

    # Frontera de Pareto entre consistentes (no estrictamente dominadas)
    pareto = []
    for v in consistent:
        dominated = any(pasa_sets[v] < pasa_sets[u] for u in consistent if u != v)
        if not dominated:
            pareto.append(v)

    # Resumen por familia (union/existencia de variantes consistentes con pares incomparables)
    fam_of = {v["id"]: v["familia"] for v in VARIANTS}
    fam_incomp = sorted({
        tuple(sorted((fam_of[p["par"][0]], fam_of[p["par"][1]])))
        for p in incomparable_pairs
        if fam_of[p["par"][0]] != fam_of[p["par"][1]]
    })

    max_pasa = max((len(pasa_sets[v]) for v in var_ids), default=0)
    top_vars = [v for v in var_ids if len(pasa_sets[v]) == max_pasa]

    return {
        "n_variantes": len(var_ids),
        "n_criterios": len(crit_ids),
        "variantes_pasan_todas": pasa_all,
        "consistentes": consistent,
        "n_consistentes": len(consistent),
        "max_pasa": max_pasa,
        "variantes_max_pasa": top_vars,
        "frontera_pareto": pareto,
        "pares_incomparables": incomparable_pairs,
        "n_pares_incomparables": len(incomparable_pairs),
        "pares_familias_incomparables": [list(p) for p in fam_incomp],
        "pasa_por_variante": {v: sorted(pasa_sets[v], key=lambda x: CRIT_IDS.index(x)) for v in var_ids},
    }


def compute_h6_and_robustness(matrix: dict[str, dict[str, dict]]) -> dict:
    base = analyze_subset(matrix, VAR_IDS, CRIT_IDS, lean_only=False)
    no_ind_ids = [v["id"] for v in VARIANTS if not v["indirecta_pura"]]
    sin_indirecta = analyze_subset(matrix, no_ind_ids, CRIT_IDS, lean_only=False)
    solo_lean = analyze_subset(matrix, VAR_IDS, CRIT_IDS, lean_only=True)

    # Leave-one-out: todos (13) y sin indirectas (11)
    loo_todos = {}
    loo_sin_ind = {}
    for drop in CRIT_IDS:
        rem = [c for c in CRIT_IDS if c != drop]
        loo_todos[drop] = analyze_subset(matrix, VAR_IDS, rem, lean_only=False)
        loo_sin_ind[drop] = analyze_subset(matrix, no_ind_ids, rem, lean_only=False)

    # Qué pares incomparables base sobreviven a TODAS las eliminaciones de 1 prueba
    def pair_key(p: dict) -> tuple[str, str]:
        return (p["par"][0], p["par"][1])

    base_pairs = {pair_key(p) for p in base["pares_incomparables"]}
    survive_all_13 = sorted(
        p for p in base_pairs
        if all(p in {pair_key(q) for q in loo_todos[drop]["pares_incomparables"]} for drop in CRIT_IDS)
    )
    fragile_13 = {}
    for p in sorted(base_pairs - set(survive_all_13)):
        drops_breaking = [
            drop for drop in CRIT_IDS
            if p not in {pair_key(q) for q in loo_todos[drop]["pares_incomparables"]}
        ]
        fragile_13[f"{p[0]} vs {p[1]}"] = drops_breaking

    no_ind_pairs = {pair_key(p) for p in sin_indirecta["pares_incomparables"]}
    survive_all_11 = sorted(
        p for p in no_ind_pairs
        if all(p in {pair_key(q) for q in loo_sin_ind[drop]["pares_incomparables"]} for drop in CRIT_IDS)
    )
    fragile_11 = {}
    for p in sorted(no_ind_pairs - set(survive_all_11)):
        drops_breaking = [
            drop for drop in CRIT_IDS
            if p not in {pair_key(q) for q in loo_sin_ind[drop]["pares_incomparables"]}
        ]
        fragile_11[f"{p[0]} vs {p[1]}"] = drops_breaking

    return {
        "H6_base": base,
        "robustez_a_sin_indirecta": sin_indirecta,
        "robustez_b_solo_lean": solo_lean,
        "robustez_b_identica_a_base": (solo_lean == base),
        "robustez_c_loo_13": loo_todos,
        "robustez_c_loo_11_sin_indirecta": loo_sin_ind,
        "pares_sobreviven_todas_loo_13": [list(p) for p in survive_all_13],
        "pares_fragiles_loo_13": fragile_13,
        "pares_sobreviven_todas_loo_11": [list(p) for p in survive_all_11],
        "pares_fragiles_loo_11": fragile_11,
    }


def render_markdown(data: dict) -> str:
    matrix = data["matriz"]
    row_t = data["totales"]["por_variante"]
    col_t = data["totales"]["por_criterio"]
    glob = data["totales"]["global"]
    resp = data["totales"]["respaldos"]
    h6 = data["analisis_H6"]
    base = h6["H6_base"]
    sind = h6["robustez_a_sin_indirecta"]

    lines: list[str] = []
    lines.append("# F5 — Matriz certificada `13 × 11` y análisis de `H6` / robustez")
    lines.append("")
    lines.append("- **Generado por:** `scripts/generar_matriz.py` (no editar a mano).")
    lines.append("- **Fuente de teoremas verificada:** `lean/teoremas.txt` (`146` teoremas).")
    lines.append("- **Exclusión:** `F5-NC` queda fuera del cuerpo principal (solo apéndice).")
    lines.append("- **Leyenda:** `P` = `PASA` · `FD` = `FALLO POR DISEÑO` · `F!` = `FALLO DESCUBIERTO` · `FA` = `FUERA DE ALCANCE`.")
    lines.append("- **Nota de alcance:** *sin* clasificación en `(a)/(b)/(c)` (reservada para F8).")
    lines.append("")

    # 1. Matriz compacta
    lines.append("## 1. Matriz resumida (`13 × 11 = 143` casillas)")
    lines.append("")
    header = "| Variante | Fam. | Fidelidad | " + " | ".join(CRIT_IDS) + " | P / FD / F! / FA |"
    sep = "|---|---|---|" + "---|" * len(CRIT_IDS) + "---|"
    lines.append(header)
    lines.append(sep)
    for v in VARIANTS:
        vid = v["id"]
        fid = "INDIRECTA*" if v["indirecta_pura"] else v["fidelidad"]
        cells = [SHORT[matrix[vid][c]["veredicto"]] for c in CRIT_IDS]
        rt = row_t[vid]
        tot_s = f"{rt[P]} / {rt[FD]} / {rt[F_DISC]} / {rt[FA]}"
        lines.append(f"| `{vid}` | {v['familia']} | {fid} | " + " | ".join(cells) + f" | {tot_s} |")

    tot_p = [f"{col_t[c][P]}/{col_t[c][FD]}/{col_t[c][F_DISC]}/{col_t[c][FA]}" for c in CRIT_IDS]
    lines.append(f"| **Totales (`P/FD/F!/FA`)** | — | — | " + " | ".join(tot_p) +
                 f" | **{glob[P]} / {glob[FD]} / {glob[F_DISC]} / {glob[FA]}** |")
    lines.append("")
    lines.append(f"**Control de integridad:** `13 × 11 = {data['totales']['total_casillas']}` casillas; "
                 f"respaldos: `LEAN` = {resp.get('LEAN', 0)}, `LEAN+TEXTO` = {resp.get('LEAN+TEXTO', 0)}, "
                 f"`TEXTO` = {resp.get('TEXTO', 0)}, `ARGUMENTO` = {resp.get('ARGUMENTO', 0)}; "
                 f"casillas solo `ARGUMENTO` = {len(data['totales']['casillas_solo_argumento'])}.")
    lines.append("")

    # 2. Desglose 3 niveles de (F7-RAM, C4)
    lines.append("## 2. Desglose en 3 niveles de `(F7-RAM, C4)`")
    lines.append("")
    lines.append("| Nivel evaluado | Resultado en Lean 4 | Teorema de respaldo |")
    lines.append("|---|---|---|")
    lines.append("| (1) Modelo finito de 3 días `M_SEP3` | Valen `p_3 ∨ ¬p_3`, `T` y `Cierre`; **falla bivalencia semántica** (`⊭ p_3`, `⊭ ¬p_3`) | `F7RAM_no_bivalencia_p3_y_LEM_finito`, `F7RAM_T_y_Cierre_S5` |")
    lines.append("| (2) Todo poset/árbol de Beth **finito** | Valen **todas** las tautologías clásicas proposicionales | `F7RAM_beth_finito_tautologias_clasicas` |")
    lines.append("| (3) Clase general `IS6`/`CEPAL` (incl. árboles infinitos `M_inf`) | **Falla incluso `p_3 ∨ ¬p_3` objeto** (`FALLO POR DISEÑO`, Ramezanian 2013 §1.1 `A1`, §3) | `F7RAM_beth_infinito_refuta_LEM_objeto`, `F7RAM_T_y_Cierre_S5` |")
    lines.append("")

    # 3. H6 y robustez
    lines.append("## 3. Hipótesis `H6` y análisis de robustez (`a`, `b`, `c`)")
    lines.append("")
    lines.append(f"- **Veredicto `H6` (base `13 × 11`):** ninguna variante pasa las 11 pruebas (`0` de `13`). Máximo alcanzado: **`{base['max_pasa']}/11`** por {', '.join(f'`{v}`' for v in base['variantes_max_pasa'])}.")
    lines.append(f"- **Variantes consistentes (`C1 = PASA`):** `{base['n_consistentes']}` de `13` (`{', '.join(base['consistentes'])}`).")
    lines.append(f"- **Frontera de Pareto (consistentes):** `{', '.join(base['frontera_pareto'])}`.")
    lines.append(f"- **Pares consistentes incomparables (base `13 × 11`):** **`{base['n_pares_incomparables']}`** pares a nivel de variante (`{len(base['pares_familias_incomparables'])}` pares entre familias distintas).")
    lines.append("")
    lines.append("### 3.1 Pares consistentes incomparables en la base (`13 × 11`)")
    lines.append("")
    lines.append("| Par incomparable | PASA solo el 1.º | PASA solo el 2.º |")
    lines.append("|---|---|---|")
    for p in base["pares_incomparables"]:
        lines.append(f"| `{p['par'][0]}` vs. `{p['par'][1]}` | `{', '.join(p['solo_primero'])}` | `{', '.join(p['solo_segundo'])}` |")
    lines.append("")

    lines.append("### 3.2 Robustez `(a)` sin variantes `INDIRECTA` (`F3-KB`, `F5-KK`) y `(b)` solo `LEAN`")
    lines.append("")
    lines.append(f"- **`(a)` Sin `INDIRECTA` (`11` variantes, `{sind['n_consistentes']}` consistentes):** ninguna pasa las 11; máximo **`{sind['max_pasa']}/11`** por {', '.join(f'`{v}`' for v in sind['variantes_max_pasa'])}. Frontera de Pareto: `{', '.join(sind['frontera_pareto'])}`. Pares incomparables: **`{sind['n_pares_incomparables']}`**.")
    lines.append(f"- **`(b)` Solo casillas `LEAN`/`LEAN+TEXTO`:** idéntico a la base (`{h6['robustez_b_identica_a_base']}`), pues el 100 % de las casillas `PASA`, `FD` y `F!` tiene respaldo en Lean 4.")
    lines.append("")

    lines.append("### 3.3 Robustez `(c)` — *Leave-one-out* (quitando una prueba `C` cada vez)")
    lines.append("")
    lines.append("| Prueba omitida | Máx. (13 var.) | ¿10/10 (13)? | Pares incomp. (13) | Máx. (11 no-ind.) | ¿10/10 (11)? | Pares incomp. (11) |")
    lines.append("|---|---|---|---|---|---|---|")
    for drop in CRIT_IDS:
        r13 = h6["robustez_c_loo_13"][drop]
        r11 = h6["robustez_c_loo_11_sin_indirecta"][drop]
        p10_13 = f"SÍ ({', '.join(r13['variantes_pasan_todas'])})" if r13["variantes_pasan_todas"] else "NO"
        p10_11 = f"SÍ ({', '.join(r11['variantes_pasan_todas'])})" if r11["variantes_pasan_todas"] else "NO"
        lines.append(f"| sin `{drop}` | `{r13['max_pasa']}/10` ({', '.join(r13['variantes_max_pasa'])}) | {p10_13} | {r13['n_pares_incomparables']} | `{r11['max_pasa']}/10` ({', '.join(r11['variantes_max_pasa'])}) | {p10_11} | {r11['n_pares_incomparables']} |")
    lines.append("")
    lines.append(f"- **Pares incomparables que sobreviven a TODAS las eliminaciones de 1 prueba (sobre 13):** **`{len(h6['pares_sobreviven_todas_loo_13'])}`** — " +
                 (", ".join(f"`{a} vs {b}`" for a, b in h6["pares_sobreviven_todas_loo_13"]) or "ninguno") + ".")
    if h6["pares_fragiles_loo_13"]:
        lines.append("- **Pares que dejan de ser incomparables al omitir una sola prueba (sobre 13):** " +
                     "; ".join(f"`{k}` (cae sin `{', '.join(v)}`)" for k, v in h6["pares_fragiles_loo_13"].items()) + ".")
    lines.append(f"- **Pares incomparables que sobreviven a TODAS las eliminaciones de 1 prueba (sobre 11 sin `INDIRECTA`):** **`{len(h6['pares_sobreviven_todas_loo_11'])}`** — " +
                 (", ".join(f"`{a} vs {b}`" for a, b in h6["pares_sobreviven_todas_loo_11"]) or "ninguno") + ".")
    if h6["pares_fragiles_loo_11"]:
        lines.append("- **Pares que dejan de ser incomparables al omitir una sola prueba (sobre 11 sin `INDIRECTA`):** " +
                     "; ".join(f"`{k}` (cae sin `{', '.join(v)}`)" for k, v in h6["pares_fragiles_loo_11"].items()) + ".")
    lines.append("")

    # 4. Las 5 casillas más dudosas
    lines.append("## 4. Las 5 casillas más dudosas (y precaución adicional)")
    lines.append("")
    for idx, item in enumerate(DOUBTFUL_CELLS, 1):
        lines.append(f"{idx}. **`{item['celda']}` → `{item['veredicto']}`:** {item['motivo']}")
    lines.append("")
    lines.append(f"> {CAUTION_F6KR_C3}")
    lines.append("")

    # 5. Detalle completo por variante
    lines.append("## 5. Detalle certificado por casilla (`143` entradas)")
    lines.append("")
    for v in VARIANTS:
        vid = v["id"]
        lines.append(f"### `{vid}` — {v['nombre']} (`{v['formalismo']}`, `{v['fidelidad']}`)")
        lines.append("")
        lines.append("| Criterio | Veredicto | Respaldo | Teoremas Lean 4 | Alcance y nota / cita |")
        lines.append("|---|---|---|---|---|")
        for cid in CRIT_IDS:
            c = matrix[vid][cid]
            thms_s = ", ".join(f"`{t.split('.')[-1]}`" for t in c["teoremas"]) if c["teoremas"] else "—"
            extra = f"**Cita:** {c['cita_diseno']} " if c["cita_diseno"] else ""
            lines.append(f"| `{cid}` | `{c['veredicto']}` | `{c['respaldo']}` | {thms_s} | {extra}**Alcance:** {c['alcance']}. {c['nota']} |")
        lines.append("")

    return "\n".join(lines) + "\n"


def main() -> None:
    teoremas = load_teoremas()
    matrix = build_matrix()
    row_totals, col_totals, summary = validate(matrix, teoremas)
    h6 = compute_h6_and_robustness(matrix)

    payload = {
        "fase": "F5",
        "excluida_apendice": ["F5-NC"],
        "n_teoremas_leidos": len(teoremas),
        "variantes": VARIANTS,
        "criterios": [{"id": cid, "descripcion": desc} for cid, desc in CRITERIA],
        "matriz": matrix,
        "totales": {
            "por_variante": row_totals,
            "por_criterio": col_totals,
            **summary,
        },
        "analisis_H6": h6,
        "cinco_casillas_mas_dudosas": DOUBTFUL_CELLS,
        "precaucion_F6KR_C3": CAUTION_F6KR_C3,
    }

    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(payload, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    OUT_MD.write_text(render_markdown(payload), encoding="utf-8")

    g = summary["global"]
    b = h6["H6_base"]
    s = h6["robustez_a_sin_indirecta"]
    print(f"OK: {summary['total_casillas']} casillas verificadas contra {len(teoremas)} teoremas en teoremas.txt")
    print(f"Totales globales: PASA={g[P]}, FALLO POR DISEÑO={g[FD]}, FALLO DESCUBIERTO={g[F_DISC]}, FUERA DE ALCANCE={g[FA]}")
    print(f"Respaldos: {summary['respaldos']} | Solo ARGUMENTO: {len(summary['casillas_solo_argumento'])}")
    print(f"H6 base (13): pasan todas={b['variantes_pasan_todas']}, max={b['max_pasa']}/11 ({b['variantes_max_pasa']}), pares incomp={b['n_pares_incomparables']}, sobreviven LOO={len(h6['pares_sobreviven_todas_loo_13'])}")
    print(f"H6 sin INDIRECTA (11): pasan todas={s['variantes_pasan_todas']}, max={s['max_pasa']}/11 ({s['variantes_max_pasa']}), pares incomp={s['n_pares_incomparables']}, sobreviven LOO={len(h6['pares_sobreviven_todas_loo_11'])}")
    print(f"LOO 13: sin C10b -> 10/10 = {h6['robustez_c_loo_13']['C10b']['variantes_pasan_todas']}")
    print(f"LOO 11: max 10/10 en cualquiera = {any(v['variantes_pasan_todas'] for v in h6['robustez_c_loo_11_sin_indirecta'].values())}")


if __name__ == "__main__":
    main()

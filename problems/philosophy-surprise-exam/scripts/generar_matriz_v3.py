#!/usr/bin/env python3
"""
Generador y verificador de la matriz certificada v3 (22 x 11, Fase F6: Abogado del diablo).

Lee (solo lectura):
  - lean/teoremas.txt (165 teoremas verificados en Lean 4)
  - resultados/matriz_v2.json (15 x 11 congelada en F5b; NUNCA se modifica)

Escribe:
  - resultados/matriz_v3.json
  - resultados/matriz_v3.md

NO modifica matriz_v1.{json,md}, matriz_v2.{json,md} ni matriz.{json,md}.

Ejecutar desde problems/philosophy-surprise-exam/:
    python3 -I scripts/generar_matriz_v3.py
"""

from __future__ import annotations

import copy
import itertools
import json
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TEOREMAS_FILE = ROOT / "lean" / "teoremas.txt"
V2_JSON = ROOT / "resultados" / "matriz_v2.json"
OUT_JSON = ROOT / "resultados" / "matriz_v3.json"
OUT_MD = ROOT / "resultados" / "matriz_v3.md"

P = "PASA"
FD = "FALLO POR DISEÑO"
F_DISC = "FALLO DESCUBIERTO"
FA = "FUERA DE ALCANCE"

VALID_VERDICTS = {P, FD, F_DISC, FA}
VALID_BACKING = {"LEAN", "LEAN+TEXTO", "TEXTO", "ARGUMENTO"}
FAILS = {FD, F_DISC}
SHORT = {P: "P", FD: "FD", F_DISC: "F!", FA: "FA"}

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
ABG = "SurpriseExam.Abogado."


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
    lines = [l.strip() for l in TEOREMAS_FILE.read_text(encoding="utf-8").splitlines() if l.strip()]
    assert len(lines) == 165, f"Esperados 165 teoremas en teoremas.txt, leidos {len(lines)}"
    return set(lines)


PLUS_VARIANTS = [
    {
        "id": "F3-KB+",
        "base_id": "F3-KB",
        "familia": "F3",
        "formalismo": "M1-Plaus",
        "fidelidad": "INDIRECTA",
        "indirecta_pura": True,
        "es_plus": True,
        "propuesta_claude": True,
        "cambia_vara": False,
        "procedencia": "INDIRECTA — reconstrucción propia vía Marcoci (2010, pp. 13–15, 18) sobre Baltag & Smets (2010, cap. 3) y Kripke (2011, n. 8)",
        "vara": "Mixta declarada desde el inicio: K (S5) para hechos y sorpresa S_K; B (KD45) para recibir el anuncio",
        "nombre": "Kripke / Baltag–Smets — actitud mixta declarada (K + B) [Claude]",
        "coherencia_testigos": "m_F3KB_dos_niveles N (∀ N ≥ 1) en C1–C5, C10a; reutiliza C6–C9 de v2",
    },
    {
        "id": "F2-Q+",
        "base_id": "F2-Q",
        "familia": "F2",
        "formalismo": "M1",
        "fidelidad": "DIRECTA / INDIRECTA",
        "indirecta_pura": False,
        "es_plus": True,
        "propuesta_claude": True,
        "cambia_vara": False,
        "procedencia": "reconstrucción propia sobre Quine (1953, p. 66, [INDIRECTA]) y Williams (2007, §§II, VIII, X, [DIRECTA])",
        "vara": "K_t (S5 temporal, Obs + Ret) con K_0 E_exacto y sin K_0 S",
        "nombre": "Quine / Williams — K_0 E sin K_0 S en dos clases aisladas [Claude]",
        "coherencia_testigos": "m_F2Q_plus N (∀ N ≥ 2) en C1–C5, C9, C10a; m_F2Qplus_C8 en C8; C7 baraja Fin N",
    },
    {
        "id": "F6-DZ+",
        "base_id": "F6-DZ",
        "familia": "F6",
        "formalismo": "M4a",
        "fidelidad": "DIRECTA",
        "indirecta_pura": False,
        "es_plus": True,
        "propuesta_claude": False,
        "cambia_vara": False,
        "procedencia": "reconstrucción propia sobre Dietzfelbinger (2026, §§4.3, 6, [DIRECTA], cf. A_d en Thm. 4.1(d))",
        "vara": "◇σ ∧ □E (S5 con días < N aislados de none)",
        "nombre": "Dietzfelbinger (2026) — S5 existencial con □E (◇σ ∧ □E)",
        "coherencia_testigos": "m_S5_DZ_plus N (∀ N ≥ 2) en C1–C5, C9; m_S5_D N en C7",
    },
    {
        "id": "F7-RAM+",
        "base_id": "F7-RAM",
        "familia": "F7",
        "formalismo": "M4b",
        "fidelidad": "DIRECTA / INDIRECTA",
        "indirecta_pura": False,
        "es_plus": True,
        "propuesta_claude": False,
        "cambia_vara": False,
        "procedencia": "reconstrucción propia sobre Ramezanian (2013, §3, [DIRECTA])",
        "vara": "CEPAL restringida a posets/árboles de Beth finitos reflexivos",
        "nombre": "Ramezanian (2013) — CEPAL en posets de Beth finitos",
        "coherencia_testigos": "Subclase finita reflexiva (M_SEP3, M_antes_RAM, M_SEP1, M_SEP3_cond)",
    },
    {
        "id": "F6-KR+",
        "base_id": "F6-KR",
        "familia": "F6",
        "formalismo": "M2",
        "fidelidad": "DIRECTA",
        "indirecta_pura": False,
        "es_plus": True,
        "propuesta_claude": False,
        "cambia_vara": True,
        "procedencia": "reconstrucción propia sobre Kritchman & Raz (2010, pp. 4, 7–8, [DIRECTA])",
        "vara": "CAMBIO DE VARA: clásica y T evaluadas en la metateoría clásica (evalHM), Pr_{T,S} en GL",
        "nombre": "Kritchman–Raz (2010) — T metateórica (cambia vara en C4)",
        "coherencia_testigos": "Mismos testigos de F6-KR en C1–C3, C5–C9; evalHM metateórica en C4",
    },
    {
        "id": "F2-C+",
        "base_id": "F2-C",
        "familia": "F2",
        "formalismo": "M1-2A",
        "fidelidad": "DIRECTA",
        "indirecta_pura": False,
        "es_plus": True,
        "propuesta_claude": False,
        "cambia_vara": False,
        "procedencia": "reconstrucción propia sobre Chow (1998, §3, pp. 8–9, [DIRECTA]); sin cita de renuncia a K_a (‡)",
        "vara": "Solo K_b (‡) en S5 sincrónico (sin exigir K_a (‡))",
        "nombre": "Chow (1998) — solo K_b (‡) en baraja sincrónica",
        "coherencia_testigos": "Testigo único m_chow_baraja_Kb (Fin 2, S5, L=D) en C1–C5, C7–C9",
    },
    {
        "id": "F1-HM+",
        "base_id": "F1-HM",
        "familia": "F1",
        "formalismo": "M2",
        "fidelidad": "DIRECTA",
        "indirecta_pura": False,
        "es_plus": True,
        "propuesta_claude": False,
        "cambia_vara": False,
        "procedencia": "DIRECTA: Halpern & Moses (1986, pp. 292–293), fórmula I3' := Con(I1' ∧ I2') → I2'",
        "vara": "evalHM (S5 universal, propuesta I3')",
        "nombre": "Halpern–Moses (1986) — punto fijo I3'",
        "coherencia_testigos": "Familia evalHM sobre {0..N−1} (∀ N ≥ 1) en C1–C7, C9",
    },
]

NO_PLUS_CANDIDATES = [
    {
        "id": "F4-PAL+",
        "base_id": "F4-PAL",
        "estado": "IMPOSIBLE (probado en Lean)",
        "teoremas": [ABG + "Abogado_F4PALplus_imposible_Ndias"],
        "nota": "Ningún subconjunto no vacío A : Fin N → Prop puede satisfacer ∀ w, A w → SURPRISE_PAL A w (anuncio persistente). Fuera de este esquema en N días: no encontré otra mejora dentro de PAL monoagente S5.",
    },
    {
        "id": "F5-KK+",
        "base_id": "F5-KK",
        "estado": "Bloqueos C6 y C8 probados en Lean; resto: no encontré",
        "teoremas": [F5K + "F5KK_coste_N1_general", F2 + "F2BC_chow_KT"],
        "nota": "Dentro de T + Cierre + K_0(Anuncio) + Obs + Ret, C6 (N=1) y C8 (KT 2 agentes) siguen imposibles; fuera de esa vara: no encontré refuerzo.",
    },
    {
        "id": "F2-B+",
        "base_id": "F2-B",
        "estado": "Bloqueos C6, C8 y C10a probados en Lean; resto: no encontré",
        "teoremas": [F2 + "F2BC_binkley_A5c_falla_n1", F2 + "F2BC_chow_KT", F3 + "F3WS_coste_chihara_C10a"],
        "nota": "Con T + D + KK + Obs + K_0(Anuncio), C6, C8 y C10a siguen bloqueadas; fuera de esa vara: no encontré refuerzo.",
    },
    {
        "id": "F3-WS+",
        "base_id": "F3-WS",
        "estado": "Bloqueos C6, C8 y C10a probados en Lean; resto: no encontré",
        "teoremas": [F3 + "F3WS_coste_n1_C6", F2 + "F2BC_chow_KT", F3 + "F3WS_coste_chihara_C10a"],
        "nota": "Con T + D + KK + Obs + K_0(Anuncio), C6, C8 y C10a siguen bloqueadas; fuera de esa vara: no encontré refuerzo.",
    },
    {
        "id": "F4-TOP+",
        "base_id": "F4-TOP",
        "estado": "Bloqueos C6, C7 y N días probados en Lean; resto: no encontré",
        "teoremas": [BAT + "Bateria_F4TOP_C6_C7_finito_T0_vacio", F4T + "F4TOP_N_dias_nucleo_vacio", BAT + "Bateria_F4TOP_C3_C5_nucleo_propio"],
        "nota": "En Fin 1 (C6), en todo espacio finito T_0 (C7) y en la topología discreta de N días, d_∞ es vacío; baseMixto3' unifica testigos de C1–C5 y C9 sin cambiar ningún veredicto. Fuera de BaseFuerte: no encontré.",
    },
]


def build_plus_rows(v2_matrix: dict[str, dict[str, dict]]) -> dict[str, dict[str, dict]]:
    plus: dict[str, dict[str, dict]] = {}

    # 1. F3-KB+ [Claude] (INDIRECTA) — actitud mixta declarada: K (S5) para hechos/S_K y C4, B (KD45) para anuncio
    kb = copy.deepcopy(v2_matrix["F3-KB"])
    kb["C1"] = cell(P, "LEAN", [ABG + "Abogado_F3KBplus_exploratorio_cree_ultimo", F3 + "F3KB_modelo_dos_niveles"],
                    "Modelo m_F3KB_dos_niveles N (∀ N ≥ 1, actitud mixta declarada)",
                    "E_exacto, S_K y B_0(Anuncio_K) valen en todo día d < N.")
    kb["C4"] = cell(P, "LEAN", [ABG + "Abogado_F3KBplus_exploratorio_cree_ultimo", F3 + "F3KB_K_es_S5_Obs_Ret"],
                    "Componente K (S5 + Obs + Ret) bajo actitud mixta declarada K/B",
                    "Clásica, factividad T y cierre K valen en K (S5); B (KD45) recibe el anuncio sin exigirle T. Coste exploratorio fuera de batería: B_{N−1} E_{N−1} y colapso si la sorpresa usa B (F3KB_colapso_RM_doxastico).")
    plus["F3-KB+"] = kb

    # 2. F2-Q+ [Claude] — K_0 E sin K_0 S en dos clases aisladas
    plus["F2-Q+"] = {
        "C1": cell(P, "LEAN", [ABG + "Abogado_F2Qplus_modelo_N_ge_2"],
                   "Modelo m_F2Q_plus N (∀ N ≥ 2)",
                   "E_exacto, S y K_0 E_exacto son satisfacibles para todo día d < N − 1."),
        "C2": cell(P, "LEAN", [ABG + "Abogado_F2Qplus_modelo_N_ge_2"],
                   "Modelo m_F2Q_plus N (∀ N ≥ 2)",
                   "Ejecutable con sorpresa en todo día d < N − 1 (coste: el último día pierde S)."),
        "C3": cell(P, "LEAN", [ABG + "Abogado_F2Qplus_modelo_N_ge_2"],
                   "Modelo m_F2Q_plus N (∀ N ≥ 2)",
                   "MEJORA frente a F2-Q: R 0 retiene los días < N y excluye estrictamente wnone = N."),
        "C4": cell(P, "LEAN", [BAT + "Bateria_M1_C4_clasica_y_cierre", ABG + "Abogado_F2Qplus_modelo_N_ge_2"],
                   "Modelo m_F2Q_plus N (S5 temporal + Obs + Ret)",
                   "Conserva lógica clásica, factividad T y cierre deductivo K."),
        "C5": cell(FD, "LEAN+TEXTO", [ABG + "Abogado_F2Qplus_modelo_N_ge_2", F2 + "F2Q_coste_KE_sin_KS"],
                   "Variante F2-Q+ (∀ N ≥ 2)",
                   "Mantiene por diseño ¬K_0 S (aun sabiendo E_exacto).",
                   "Quine (1953), p. 66 [INDIRECTA]; Williams (2007), §§II, VIII, X [DIRECTA]."),
        "C6": cell(F_DISC, "LEAN", [ABG + "Abogado_intercambio_N1_KE_impide_S", F2 + "F2Q_coste_KE_n1"],
                   "Todo Modelo W 1 con T_w0_t0 local (N = 1)",
                   "INTERCAMBIO C3 ↔ C6: con K factivo en N = 1, saber E_exacto implica K_0 E_0 e impide la sorpresa (¬S w0)."),
        "C7": cell(P, "LEAN", [BAT + "Bateria_F2Q_C7_baraja", ABG + "Abogado_F2Qplus_modelo_N_ge_2"],
                   "Baraja Fin N (∀ N ≥ 2, sin wnone)",
                   "La clase < N de m_F2Q_plus N coincide con la baraja sin wnone y satisface E ∧ S en d < N − 1."),
        "C8": cell(P, "LEAN", [ABG + "Abogado_F2Qplus_C8_modelo"],
                   "Modelo m_F2Qplus_C8 (Fin 3, S5)",
                   "K_a(P1 ∨ P2), K_b(P1 ∨ P2), AnuncioChow 0, ¬K_a AnuncioChow 0 y exclusión estricta de 2."),
        "C9": cell(P, "LEAN", [ABG + "Abogado_F2Qplus_modelo_N_ge_2"],
                   "Modelo m_F2Q_plus N (∀ N ≥ 2, forma condicional)",
                   "E_exacto y AnuncioCond valen en todo día d < N − 1."),
        "C10a": cell(P, "LEAN", [ABG + "Abogado_F2Qplus_modelo_N_ge_2"],
                     "Modelo m_F2Q_plus N (∀ N ≥ 2)",
                     "Conserva Ret_global de Chihara junto con Obs_global y S5."),
        "C10b": fa_cell("Horizonte temporal finito Fin (N + 1) sin topología evidencial ni d_∞.",
                        "Formalismo M1"),
    }

    # 3. F6-DZ+ — ◇σ ∧ □E en m_S5_DZ_plus N
    plus["F6-DZ+"] = {
        "C1": cell(P, "LEAN", [ABG + "Abogado_F6DZplus_modelo_N_ge_2"],
                   "Modelo m_S5_DZ_plus N (∀ N ≥ 2, ◇σ ∧ □E)",
                   "◇σ, □◇σ y □isDay son satisfacibles simultáneamente."),
        "C2": cell(P, "LEAN", [ABG + "Abogado_F6DZplus_modelo_N_ge_2"],
                   "Modelo m_S5_DZ_plus N (∀ N ≥ 2)",
                   "Ejecutable con σ en todo día d < N − 1."),
        "C3": cell(P, "LEAN", [ABG + "Abogado_F6DZplus_modelo_N_ge_2"],
                   "Modelo m_S5_DZ_plus N (∀ N ≥ 2)",
                   "MEJORA frente a F6-DZ: la clase de días < N excluye estrictamente none_run N."),
        "C4": cell(P, "LEAN", [BAT + "Bateria_F6DZ_C4_S5"],
                   "ModeloS5DZ W N (operador Box en S5)",
                   "Conserva lógica clásica, factividad T y cierre deductivo K."),
        "C5": cell(P, "LEAN", [ABG + "Abogado_F6DZplus_modelo_N_ge_2", F6D + "F6DZ_S5_Dia_iff_BoxDia"],
                   "Modelo m_S5_DZ_plus N (∀ N ≥ 2)",
                   "◇σ ↔ □◇σ y □isDay persisten tras actualizar en S5."),
        "C6": cell(F_DISC, "LEAN", [ABG + "Abogado_F6DZplus_N1_imposible"],
                   "Todo ModeloS5DZ W 1 (N = 1)",
                   "MISMO INTERCAMBIO C3 ↔ C6 que en F2-Q+: en N = 1, □isDay implica ¬◇σ."),
        "C7": cell(P, "LEAN", [BAT + "Bateria_F6DZ_C7_baraja"],
                   "Modelo m_S5_D N sobre Fin N (∀ N ≥ 2, L = D)",
                   "Coincide con la clase de días < N de m_S5_DZ_plus N."),
        "C8": fa_cell("Familia6DZ es monoagente, sin dos agentes K_a, K_b.",
                      "Formalismo M4a"),
        "C9": cell(P, "LEAN", [ABG + "Abogado_F6DZplus_modelo_N_ge_2"],
                   "Modelo m_S5_DZ_plus N con sigma_cond (∀ N ≥ 2)",
                   "◇sigma_cond vale en todo día d < N."),
        "C10a": fa_cell("Formalismo estático/sincrónico sin índices temporales K_r, K_t.",
                        "Formalismo M4a"),
        "C10b": fa_cell("Universo finito Run N = Fin (N + 1) sin topología evidencial ni d_∞.",
                        "Formalismo M4a"),
    }

    # 4. F7-RAM+ — CEPAL restringida a posets de Beth finitos reflexivos
    ram = copy.deepcopy(v2_matrix["F7-RAM"])
    ram["C4"] = cell(P, "LEAN", [ABG + "Abogado_F7RAMplus_C4_completa", F7R + "F7RAM_beth_finito_tautologias_clasicas"],
                     "Subclase de modelos Beth–Kripke finitos y reflexivos (incluye beth3 vía beth3_esPosetFinito)",
                     "MEJORA frente a F7-RAM: en todo poset de Beth finito reflexivo valen φ ∨ ¬φ objeto para TODA φ : FormCEPAL (incluidas know, boxA, diaA), T y Cierre. Precio: la bivalencia semántica en la raíz sigue fallando y la demostración inspecciona hojas con Classical.choice en la metateoría.")
    plus["F7-RAM+"] = ram

    # 5. F6-KR+ — T metateórica en evalHM (CAMBIO DE VARA declarado)
    krp = copy.deepcopy(v2_matrix["F6-KR"])
    krp["C4"] = cell(P, "LEAN", [ABG + "Abogado_F6KRplus_C4_metateoria", BAT + "Bateria_GL_con_T_inconsistente"],
                     "CAMBIO DE VARA: clásica y T evaluadas en la metateoría clásica (evalHM), Pr_{T,S} en GL",
                     "MEJORA SOLO POR CAMBIO DE VARA: clásica y factividad T valen metateóricamente y Pr_{T,S} conserva K interno en rGL. Lo perdido: GL + T ⊢ ⊥ sigue intacto internamente y Con(T,S) permanece externa/indemostrable en T + S.")
    plus["F6-KR+"] = krp

    # 6. F2-C+ — solo K_b (‡) en testigo único m_chow_baraja_Kb
    plus["F2-C+"] = {
        "C1": cell(P, "LEAN", [ABG + "Abogado_F2Cplus_solo_Kb"],
                   "Testigo único m_chow_baraja_Kb (Fin 2, S5, L=D)",
                   "P1 0, AnuncioChow 0 y K_b(AnuncioChow) 0 valen simultáneamente."),
        "C2": cell(P, "LEAN", [ABG + "Abogado_F2Cplus_solo_Kb"],
                   "Testigo único m_chow_baraja_Kb (Fin 2, S5, L=D)",
                   "Ejecutable en el mundo 0 con K_b(AnuncioChow) 0."),
        "C3": cell(P, "LEAN", [ABG + "Abogado_F2Cplus_solo_Kb"],
                   "Testigo único m_chow_baraja_Kb (Fin 2, S5, L=D)",
                   "R_b 0 retiene el mundo 0 y excluye estrictamente el mundo 1."),
        "C4": cell(P, "LEAN", [ABG + "Abogado_F2Cplus_solo_Kb"],
                   "Testigo único m_chow_baraja_Kb (Ra y Rb son S5)",
                   "Conserva lógica clásica, factividad T y cierre deductivo K para ambos agentes."),
        "C5": cell(F_DISC, "LEAN", [ABG + "Abogado_F2Cplus_solo_Kb", BAT + "Bateria_F2C_C7_baraja_imposible"],
                   "Testigo único m_chow_baraja_Kb (vara solo K_b)",
                   "COSTE: ¬K_a(AnuncioChow) 0. Se clasifica F! (no FD) porque Chow (1998) no declara renunciar a K_a (‡)."),
        "C6": cell(F_DISC, "LEAN", [NUC + "choque_n1_T"],
                   "Forma de 1 opción / 1 día (choque_n1_T en KT)",
                   "Con un solo agente y 1 día, T y K_0(E_1 ∧ ¬K_0 E_1) derivan contradicción."),
        "C7": cell(P, "LEAN", [ABG + "Abogado_F2Cplus_solo_Kb"],
                   "Testigo único m_chow_baraja_Kb (∀ w, P1 w ∨ P2 w)",
                   "MEJORA frente a F2-C: sin exigir K_a (‡), K_b (‡) sobrevive en la baraja L = D."),
        "C8": cell(P, "LEAN", [ABG + "Abogado_F2Cplus_solo_Kb"],
                   "Testigo único m_chow_baraja_Kb (vara solo K_b)",
                   "K_b(AnuncioChow) 0 vale en el escenario sincrónico (a coste de perder K_a)."),
        "C9": cell(P, "LEAN", [ABG + "Abogado_F2Cplus_solo_Kb"],
                   "Testigo único m_chow_baraja_Kb (forma condicional)",
                   "MEJORA frente a F2-C: AnuncioChowCond 0 y K_b(AnuncioChowCond) 0 son consistentes en L = D."),
        "C10a": fa_cell("Modelo2A es estático/sincrónico sin índices temporales r < t para Ret_global.",
                        "Formalismo M1-2A"),
        "C10b": fa_cell("Modelo finito de 2 mundos sin base topológica evidencial ni d_∞.",
                        "Formalismo M1-2A"),
    }

    # 7. F1-HM+ — I3' := Con(I1' ∧ I2') → I2' (Halpern & Moses 1986, pp. 292–293, DIRECTA)
    plus["F1-HM+"] = {
        "C1": cell(P, "LEAN", [F1 + "F1HM_I3_consistente_todos_dias"],
                   "Propuesta I3' de Halpern–Moses (1986, pp. 292–293, ∀ N ≥ 1)",
                   "diag_HM_I2 y I1' ∧ I3' son satisfacibles en evalHM en todos los días d < N."),
        "C2": cell(P, "LEAN", [F1 + "F1HM_I3_consistente_todos_dias"],
                   "Propuesta I3' (∀ N ≥ 1)",
                   "Ejecutable en todo día d ∈ {0..N−1} bajo I1' ∧ I3'."),
        "C3": cell(F_DISC, "LEAN", [ABG + "Abogado_F1HMplus_I3_C3_no_reduce"],
                   "Propuesta I3' (∀ N ≥ 1)",
                   "COSTE (tercera instancia del intercambio C3 ↔ C6): I3' vale vacuamente por ¬Con(I1' ∧ I2') y no elimina ninguna valoración que satisfaga I1'."),
        "C4": cell(P, "LEAN", [BAT + "Bateria_F1HM_evalHM_C4"],
                   "Semántica S5 universal evalHM de F1-HM",
                   "Valida lógica clásica (LEM), factividad T y cierre deductivo K."),
        "C5": cell(F_DISC, "LEAN", [ABG + "Abogado_F1HMplus_I3_C3_no_reduce"],
                   "Propuesta I3' (∀ N ≥ 1)",
                   "En evalHM se prueba Pr(((I1' ∧ I3') ∧ no_antes(N−1)) → E_{N−1}), rompiendo sorpresa en el último día."),
        "C6": cell(P, "LEAN", [F1 + "F1HM_I3_consistente_todos_dias"],
                   "Propuesta I3' en N = 1",
                   "MEJORA frente a F1-HM (I4'): para N = 1, I1' ∧ I3' es consistente en el día 0."),
        "C7": cell(P, "LEAN", [F1 + "F1HM_I3_consistente_todos_dias"],
                   "Propuesta I3' (∀ N ≥ 1)",
                   "I1' fija el examen en {0..N−1} sin mundo sin examen, y I1' ∧ I3' sigue satisfacible en todos los días."),
        "C8": fa_cell("M2 carece de dos agentes sincrónicos independientes K_a ≠ K_b.",
                      "Formalismo M2"),
        "C9": cell(P, "LEAN", [ABG + "Abogado_F1HMplus_I3_C3_no_reduce"],
                   "Propuesta I3' (∀ N ≥ 1, forma condicional)",
                   "Consistente tanto con ¬I1' como con I1' ∧ E_d para todo d < N."),
        "C10a": fa_cell("El operador Pr de H&M (1986) no tiene índices temporales K_r, K_t para Ret_global.",
                        "Formalismo M2"),
        "C10b": fa_cell("Sintaxis modal finitaria sin topología evidencial infinita ni d_∞.",
                        "Formalismo M2"),
    }

    return plus


def validate_matrix(matrix: dict[str, dict[str, dict]], var_ids: list[str],
                    crit_ids: list[str], teoremas: set[str]) -> Counter:
    backing_counts: Counter = Counter()
    for vid in var_ids:
        assert vid in matrix, f"Falta variante {vid}"
        row = matrix[vid]
        assert list(row.keys()) == crit_ids, f"Criterios desordenados en {vid}"
        for cid in crit_ids:
            c = row[cid]
            v = c["veredicto"]
            b = c["respaldo"]
            assert v in VALID_VERDICTS, f"Veredicto inválido {v} en ({vid}, {cid})"
            assert b in VALID_BACKING, f"Respaldo inválido {b} en ({vid}, {cid})"
            assert b != "ARGUMENTO", f"Respaldo ARGUMENTO encontrado en ({vid}, {cid})"
            for t in c["teoremas"]:
                assert t in teoremas, f"Teorema {t} no existe en teoremas.txt ({vid}, {cid})"
            if v == FD:
                assert c["cita_diseno"].strip(), f"FD sin cita_diseno en ({vid}, {cid})"
            if v in (P, F_DISC):
                assert len(c["teoremas"]) >= 1 and "LEAN" in b, f"{v} sin respaldo Lean en ({vid}, {cid})"
            backing_counts[b] += 1
    return backing_counts


def verdict_of(cell_dict: dict, drop_kr_cond: bool) -> str:
    if drop_kr_cond and cell_dict.get("condicion") == "PASA CONDICIONADO":
        return FA
    return cell_dict["veredicto"]


def is_consistent(matrix: dict[str, dict[str, dict]], vid: str, crit_ids: list[str],
                  drop_kr_cond: bool) -> bool:
    return any(verdict_of(matrix[vid][c], drop_kr_cond) == P for c in ["C1", "C2"] if c in crit_ids)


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


def analyze_scenario(name: str, matrix: dict[str, dict[str, dict]], var_ids: list[str],
                     crit_ids: list[str], drop_kr_cond: bool = False) -> dict:
    consistent = [v for v in var_ids if is_consistent(matrix, v, crit_ids, drop_kr_cond)]
    pasa_todas = [v for v in var_ids if all(verdict_of(matrix[v][c], drop_kr_cond) == P for c in crit_ids)]
    sin_fallos = [v for v in consistent if all(verdict_of(matrix[v][c], drop_kr_cond) not in FAILS for c in crit_ids)]

    pairs = [
        (a, b) for a, b in itertools.combinations(consistent, 2)
        if strict_incomparable(matrix, a, b, crit_ids, drop_kr_cond)
    ]

    # Leave-one-criterion-out
    loo_crit = {}
    surviving = set(pairs)
    for drop_c in crit_ids:
        sub_c = [c for c in crit_ids if c != drop_c]
        sub_sf = [v for v in consistent if all(verdict_of(matrix[v][c], drop_kr_cond) not in FAILS for c in sub_c)]
        sub_pairs = {
            (a, b) for a, b in itertools.combinations(consistent, 2)
            if strict_incomparable(matrix, a, b, sub_c, drop_kr_cond)
        }
        surviving &= sub_pairs
        loo_crit[drop_c] = {
            "sin_fallos": sub_sf,
            "n_pares": len(sub_pairs),
        }

    # Leave-one-variant-out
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

    return {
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


def apply_f4top_solo_n_dias(matrix: dict[str, dict[str, dict]]) -> dict[str, dict[str, dict]]:
    m = copy.deepcopy(matrix)
    row = m["F4-TOP"]
    for c in ["C1", "C2", "C3", "C5", "C6", "C7", "C9"]:
        row[c] = cell(F_DISC, "LEAN", [F4T + "F4TOP_N_dias_nucleo_vacio"],
                      "Lectura solo N días (baseDias N hN)",
                      "d_∞ vacío en la topología discreta de N días.")
    row["C10b"] = fa_cell("Solo N días es finito; no incluye espacio infinito.", "baseDias N hN")
    return m


def counts_of_row(row: dict[str, dict], crit_ids: list[str]) -> tuple[int, int, int, int]:
    c = Counter(row[cid]["veredicto"] for cid in crit_ids)
    return c[P], c[FD], c[F_DISC], c[FA]


def main() -> int:
    teoremas = load_teoremas()
    v2_data = json.loads(V2_JSON.read_text(encoding="utf-8"))
    crit_ids = [c["id"] for c in v2_data["criterios"]]
    v2_vars = v2_data["variantes"]
    v2_matrix = v2_data["matriz"]

    # Construir v3 = v2 (15 intactas) + 7 filas '+' = 22
    v3_vars = copy.deepcopy(v2_vars)
    for v in v3_vars:
        v["es_plus"] = False
        v["propuesta_claude"] = False
        v["cambia_vara"] = False
    v3_vars.extend(PLUS_VARIANTS)
    v3_ids = [v["id"] for v in v3_vars]
    assert len(v3_ids) == 22

    v3_matrix = copy.deepcopy(v2_matrix)
    plus_rows = build_plus_rows(v2_matrix)
    v3_matrix.update(plus_rows)

    # Verificar que las 15 filas de v2 son byte/estructura idénticas
    for vid in [v["id"] for v in v2_vars]:
        assert v3_matrix[vid] == v2_matrix[vid], f"Fila v2 {vid} alterada!"

    # Validar toda la matriz v3 y los teoremas de los 5 candidatos sin fila '+'
    backing_v3 = validate_matrix(v3_matrix, v3_ids, crit_ids, teoremas)
    for cand in NO_PLUS_CANDIDATES:
        for t in cand["teoremas"]:
            assert t in teoremas, f"Teorema de candidato {cand['id']} no existe: {t}"

    # Totales v3
    tot_v3 = Counter(
        v3_matrix[v][c]["veredicto"] for v in v3_ids for c in crit_ids
    )
    assert sum(tot_v3.values()) == 22 * 11

    # Mapas auxiliares
    indirecta_ids = {v["id"] for v in v3_vars if v.get("indirecta_pura")}
    plus_ids = [v["id"] for v in PLUS_VARIANTS]
    plus_no_ind = [v for v in plus_ids if v not in indirecta_ids]

    # Cartera SOLO '+' (15 filas: reemplaza las 7 mejoradas en v2 por su fila '+')
    replaced = {v["base_id"]: v["id"] for v in PLUS_VARIANTS}
    cartera_ids = [replaced.get(v["id"], v["id"]) for v in v2_vars]
    assert len(cartera_ids) == 15
    cartera_no_ind = [v for v in cartera_ids if v not in indirecta_ids]
    cartera_no_krplus = [v for v in cartera_ids if v != "F6-KR+"]
    cartera_no_ind_no_krplus = [v for v in cartera_no_ind if v != "F6-KR+"]

    v3_no_ind = [v for v in v3_ids if v not in indirecta_ids]
    v3_top_ndias = apply_f4top_solo_n_dias(v3_matrix)

    scenarios = {
        "v3_completo": analyze_scenario("v3 completo (22 filas)", v3_matrix, v3_ids, crit_ids),
        "v3_sin_indirecta": analyze_scenario("v3 sin INDIRECTA (19 filas)", v3_matrix, v3_no_ind, crit_ids),
        "v3_sin_pasa_cond": analyze_scenario("v3 sin PASA CONDICIONADO (22 filas)", v3_matrix, v3_ids, crit_ids, drop_kr_cond=True),
        "v3_sin_ind_sin_cond": analyze_scenario("v3 sin INDIRECTA y sin PASA CONDICIONADO (19 filas)", v3_matrix, v3_no_ind, crit_ids, drop_kr_cond=True),
        "solo_7_plus": analyze_scenario("SOLO las 7 filas '+'", v3_matrix, plus_ids, crit_ids),
        "solo_7_plus_sin_indirecta": analyze_scenario("SOLO filas '+' sin INDIRECTA (6 filas)", v3_matrix, plus_no_ind, crit_ids),
        "cartera_solo_plus": analyze_scenario("CARTERA SOLO '+' (15 filas)", v3_matrix, cartera_ids, crit_ids),
        "cartera_solo_plus_sin_indirecta": analyze_scenario("CARTERA SOLO '+' sin INDIRECTA (13 filas)", v3_matrix, cartera_no_ind, crit_ids),
        "cartera_solo_plus_sin_cond": analyze_scenario("CARTERA SOLO '+' sin PASA CONDICIONADO (15 filas)", v3_matrix, cartera_ids, crit_ids, drop_kr_cond=True),
        "cartera_solo_plus_sin_krplus": analyze_scenario("CARTERA SOLO '+' sin F6-KR+ (14 filas)", v3_matrix, cartera_no_krplus, crit_ids),
        "cartera_solo_plus_sin_ind_sin_krplus": analyze_scenario("CARTERA SOLO '+' sin INDIRECTA ni F6-KR+ (12 filas)", v3_matrix, cartera_no_ind_no_krplus, crit_ids),
        "cartera_solo_plus_top_ndias": analyze_scenario("CARTERA SOLO '+' con F4-TOP (solo N días)", v3_top_ndias, cartera_ids, crit_ids),
        "cartera_solo_plus_top_ndias_sin_ind": analyze_scenario("CARTERA SOLO '+' con F4-TOP (solo N días) sin INDIRECTA", v3_top_ndias, cartera_no_ind, crit_ids),
    }

    # Salida JSON
    out = {
        "fase": "F6",
        "version": "v3",
        "pre_registro_definiciones": "resultados/definiciones_f6.md (commit 784a06c5)",
        "nota_independencia": "F3-KB+ y F2-Q+ fueron propuestas por la sesión coordinadora (Claude) y aprobadas por Luis; su auditoría por Claude no es independiente.",
        "n_teoremas_leidos": len(teoremas),
        "variantes": v3_vars,
        "criterios": v2_data["criterios"],
        "cartera_solo_plus_ids": cartera_ids,
        "candidatos_sin_plus": NO_PLUS_CANDIDATES,
        "totales_v3": dict(tot_v3),
        "respaldos_v3": dict(backing_v3),
        "matriz": v3_matrix,
        "escenarios": scenarios,
    }
    OUT_JSON.write_text(json.dumps(out, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

    # Salida Markdown
    md: list[str] = []
    md.append("# Matriz certificada v3 — Fase F6: Abogado del diablo (`22 × 11`)")
    md.append("")
    md.append("> **Regla anti-sesgo:** las definiciones de las 7 filas `+` y los 5 candidatos sin fila `+` se congelaron **antes** de asignar veredictos en [`resultados/definiciones_f6.md`](definiciones_f6.md) (commit `784a06c5`). Ninguna fila de `matriz_v2` fue reemplazada ni alterada; `matriz_v1.{json,md}` y `matriz_v2.{json,md}` permanecen intactas.")
    md.append("> **Independencia:** **`F3-KB+`** y **`F2-Q+`** fueron propuestas por la sesión coordinadora (**Claude**) y aprobadas por Luis; su auditoría por Claude no es independiente.")
    md.append("")
    md.append(f"- **Teoremas leídos y verificados:** `{len(teoremas)}` en `lean/teoremas.txt` (0 `sorry`, 0 `native_decide`, solo axiomas estándar).")
    md.append(f"- **Totales `v3` (`22 × 11 = 242` casillas):** `{tot_v3[P]} P / {tot_v3[FD]} FD / {tot_v3[F_DISC]} F! / {tot_v3[FA]} FA` (`LEAN`: `{backing_v3['LEAN']}`, `LEAN+TEXTO`: `{backing_v3['LEAN+TEXTO']}`, `TEXTO`: `{backing_v3['TEXTO']}`, `ARGUMENTO`: `{backing_v3['ARGUMENTO']}`).")
    md.append("- **4 veredictos congelados exclusivamente:** `P` = `PASA`, `FD` = `FALLO POR DISEÑO`, `F!` = `FALLO DESCUBIERTO`, `FA` = `FUERA DE ALCANCE`. `(F6-KR, C3)` y `(F6-KR+, C3)` conservan `PASA` con columna aparte **`PASA CONDICIONADO`**.")
    md.append("")

    md.append("## 1. Tabla completa `v3` (`22 × 11`)")
    md.append("")
    md.append("| Variante | " + " | ".join(crit_ids) + " | P/FD/F!/FA | Cond. / Notas |")
    md.append("|---|" + "---|" * len(crit_ids) + "---|---|")
    for v in v3_vars:
        vid = v["id"]
        row = v3_matrix[vid]
        cells_s = [SHORT[row[c]["veredicto"]] + ("*" if row[c].get("condicion") == "PASA CONDICIONADO" else "") for c in crit_ids]
        pc = "/".join(str(x) for x in counts_of_row(row, crit_ids))
        tags = []
        if v.get("es_plus"):
            tags.append("`+`")
        if v.get("propuesta_claude"):
            tags.append("`[Claude]`")
        if v.get("indirecta_pura"):
            tags.append("`INDIRECTA`")
        if v.get("cambia_vara"):
            tags.append("`CAMBIA VARA`")
        label = f"**{vid}**" if v.get("es_plus") else vid
        md.append(f"| {label} | " + " | ".join(cells_s) + f" | `{pc}` | {' '.join(tags)} |")
    md.append("")
    md.append("*Nota:* `P*` indica `PASA` con condición aparte **`PASA CONDICIONADO`** (hipótesis adicional de F4b en `F6-KR` y `F6-KR+`).")
    md.append("")

    md.append("## 2. Procedencia, cambios respecto a `v2` y coherencia de testigos de las 7 filas `+`")
    md.append("")
    md.append("| Fila `+` | Base `v2` | Procedencia | Cambios de casilla (`v2 → v3`) | Coste / observación |")
    md.append("|---|---|---|---|---|")
    for v in PLUS_VARIANTS:
        vid = v["id"]
        bid = v["base_id"]
        diffs = []
        for c in crit_ids:
            o = SHORT[v2_matrix[bid][c]["veredicto"]]
            n = SHORT[v3_matrix[vid][c]["veredicto"]]
            if o != n:
                diffs.append(f"{c}: {o}→{n}")
        obs = v["coherencia_testigos"]
        if vid == "F3-KB+":
            obs += "; **cumple §11.5 (a) (`0 FD, 0 F!`)** con etiqueta `INDIRECTA`. Coste exploratorio fuera de batería: `B_{N−1} E_{N−1}` y colapso con sorpresa `B`."
        if vid == "F6-KR+":
            obs += "; **CAMBIA VARA** en `C4` (clásica y `T` metateóricas; `GL + T ⊢ ⊥` sigue intacto)."
        md.append(f"| `{vid}` | `{bid}` | {v['procedencia']} | {', '.join(diffs)} | {obs} |")
    md.append("")

    md.append("## 3. Los 5 candidatos sin fila `+` (imposibilidades probadas en Lean vs. `no encontré`)")
    md.append("")
    md.append("| Candidato | Estado | Teoremas Lean | Detalle |")
    md.append("|---|---|---|---|")
    for cand in NO_PLUS_CANDIDATES:
        ts = ", ".join(f"`{t.split('.')[-1]}`" for t in cand["teoremas"])
        md.append(f"| `{cand['id']}` | {cand['estado']} | {ts} | {cand['nota']} |")
    md.append("")

    md.append("## 4. Comparación estricta de escenarios (`P` frente a `FD`/`F!`; `FA` no es fallo)")
    md.append("")
    md.append("| Escenario | Var. | Consist. | `0 FD, 0 F!` (`§11.5a`) | Pares incomp. | Sobreviven LOO criterios |")
    md.append("|---|---|---|---|---|---|")
    for key in [
        "v3_completo", "v3_sin_indirecta", "v3_sin_pasa_cond", "v3_sin_ind_sin_cond",
        "solo_7_plus", "solo_7_plus_sin_indirecta",
        "cartera_solo_plus", "cartera_solo_plus_sin_indirecta",
        "cartera_solo_plus_sin_cond", "cartera_solo_plus_sin_krplus",
        "cartera_solo_plus_sin_ind_sin_krplus",
        "cartera_solo_plus_top_ndias", "cartera_solo_plus_top_ndias_sin_ind",
    ]:
        s = scenarios[key]
        sf = ", ".join(f"`{x}`" for x in s["sin_fallos"]) if s["sin_fallos"] else "ninguna"
        surv = ", ".join(f"`{a} vs {b}`" for a, b in s["sobreviven_loo"]) if s["sobreviven_loo"] else "—"
        md.append(f"| {s['nombre']} | {s['n_variantes']} | {s['n_consistentes']} | {sf} | **{s['n_pares']}** | **{s['n_sobreviven_loo']}** ({surv}) |")
    md.append("")

    md.append("### 4.1 *Leave-one-criterion-out* en `CARTERA SOLO '+'` (con y sin `INDIRECTA`)")
    md.append("")
    md.append("| Criterio eliminado | Con `INDIRECTA`: `sin_fallos` | Pares | Sin `INDIRECTA`: `sin_fallos` | Pares |")
    md.append("|---|---|---|---|---|")
    sc_ci = scenarios["cartera_solo_plus"]["loo_criterios"]
    sc_si = scenarios["cartera_solo_plus_sin_indirecta"]["loo_criterios"]
    for c in crit_ids:
        sf_ci = ", ".join(f"`{x}`" for x in sc_ci[c]["sin_fallos"]) or "ninguna"
        sf_si = ", ".join(f"`{x}`" for x in sc_si[c]["sin_fallos"]) or "ninguna"
        md.append(f"| `sin {c}` | {sf_ci} | {sc_ci[c]['n_pares']} | {sf_si} | {sc_si[c]['n_pares']} |")
    md.append("")

    md.append("### 4.2 *Leave-one-variant-out* en `CARTERA SOLO '+'` (con `INDIRECTA`)")
    md.append("")
    md.append("| Variante eliminada | Pares base | Mínimo bajo LOO criterios | Sobreviven a todo LOO |")
    md.append("|---|---|---|---|")
    for vid, info in scenarios["cartera_solo_plus"]["loo_variantes"].items():
        md.append(f"| `sin {vid}` | {info['n_pares_base']} | {info['min_pares_loo_c']} | {info['n_sobreviven_loo_c']} |")
    md.append("")

    md.append("## 5. Pregunta clave: ¿sobrevive la conclusión si se usan SOLO las versiones `+`?")
    md.append("")
    s7 = scenarios["solo_7_plus"]
    s7ni = scenarios["solo_7_plus_sin_indirecta"]
    scp = scenarios["cartera_solo_plus"]
    scpni = scenarios["cartera_solo_plus_sin_indirecta"]
    md.append(f"- **Si se admite `INDIRECTA` (`F3-KB+`):** **NO sobrevive** la cláusula de ausencia de ganador (`§11.5a`), porque **`F3-KB+`** obtiene `10 P / 0 FD / 0 F! / 1 FA` tanto en `v3` completo (`22` filas), como en `SOLO las 7 filas '+'`, como en `CARTERA SOLO '+'` (`15` filas), y resiste cualquier eliminación individual de criterio.")
    md.append(f"- **Si se excluye `INDIRECTA`:** en las 11 pruebas completas nadie queda con `0 FD, 0 F!` (`{s7ni['n_pares']}` pares / `{s7ni['n_sobreviven_loo']}` LOO en las 6 filas `+` sin `INDIRECTA`; `{scpni['n_pares']}` pares / `{scpni['n_sobreviven_loo']}` LOO en `CARTERA SOLO '+'` sin `INDIRECTA`, cayendo desde `7` en `v2`!). **Sin embargo**, si se retira **`C6` (`N = 1`)** en `CARTERA SOLO '+'` sin `INDIRECTA`, **tanto `F6-DZ+` como `F6-KR+` quedan con `0 FD, 0 F!`** (mientras en `v2` solo `F6-DZ` quedaba sin fallos al quitar `C3`).")
    md.append("- **Pares fijos que sobreviven a todo LOO:** pasan de **`7`** en `v2` (`6` sin `INDIRECTA`) a **`1`** en `SOLO las 7 filas '+'` (`F7-RAM+ vs F1-HM+`) y **`2`** en `CARTERA SOLO '+'` (`F4-TOP vs F1-HM+`, `F7-RAM+ vs F1-HM+`), aunque el conteo total de pares base sigue siendo alto (`24` / `21`).")
    md.append("- **Sin clasificación `(a)/(b)/(c)` todavía:** reservada exclusivamente para F8.")
    md.append("")

    OUT_MD.write_text("\n".join(md) + "\n", encoding="utf-8")

    print(f"OK: matriz_v3 generada ({len(v3_ids)}x{len(crit_ids)}={len(v3_ids)*len(crit_ids)} casillas, {len(teoremas)} teoremas)")
    print(f"Totales v3: P={tot_v3[P]} FD={tot_v3[FD]} F!={tot_v3[F_DISC]} FA={tot_v3[FA]} | Respaldos={dict(backing_v3)}")
    for key in [
        "v3_completo", "v3_sin_indirecta", "solo_7_plus", "solo_7_plus_sin_indirecta",
        "cartera_solo_plus", "cartera_solo_plus_sin_indirecta",
        "cartera_solo_plus_sin_ind_sin_krplus", "cartera_solo_plus_top_ndias_sin_ind",
    ]:
        s = scenarios[key]
        print(f"  {key}: var={s['n_variantes']} cons={s['n_consistentes']} sf={s['sin_fallos']} pares={s['n_pares']} loo={s['n_sobreviven_loo']} {s['sobreviven_loo']}")
    print("  cartera_solo_plus_sin_indirecta sin C6:", scenarios["cartera_solo_plus_sin_indirecta"]["loo_criterios"]["C6"])
    return 0


if __name__ == "__main__":
    sys.exit(main())

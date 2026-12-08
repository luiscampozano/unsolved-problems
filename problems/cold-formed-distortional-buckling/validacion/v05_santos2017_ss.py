"""F5 (complemento de v04): mismos 23 ensayos de Santos (2017), pero con el método de diseño de
F2 (apoyos simples, primer modo FSM en la media onda Lcr de la solución a mano). Es el cálculo
que haría un diseñador con DSM sin contar la restricción de los extremos.
Compara: Pcrd vs Pcr.D (ANSYS, extremos con pernos) y Pnd vs Pu de ensayo."""
import csv
import json
import os
import sys
import warnings

import numpy as np

warnings.filterwarnings("ignore")
AQUI = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(AQUI, "..", "src"))
import fsm_core as f  # noqa: E402
import mano_distorsional as m  # noqa: E402
from pycufsm.fsm import strip_new  # noqa: E402

MAT = {"G": (205052.6, 350.0), "C": (210009.2, 426.0)}
out = []
for r in csv.DictReader(open(os.path.join(AQUI, "..", "data", "ensayos_santos2017.csv"), encoding="utf-8")):
    E, fy = MAT[r["acero"]]
    h, b, c, t = (float(r[k]) for k in ("bw_mm", "bf_mm", "bl_mm", "t_mm"))
    nodes = f.nodos_g(h, b, c, t, 1.325)
    A = f.props_pared_delgada(nodes, t)["A"]
    Py = A * fy / 1000
    Lm = m.distorsional_columna(h - t, b - t, c - t / 2, t, E, 0.3)["Lcr"]
    sig, *_ = strip_new(props={"a": {"E": E, "nu": 0.3}}, nodes=nodes, elements=[{"nodes": "all", "t": t, "mat": "a"}],
                        lengths=np.array([Lm]),
                        yield_force={"force": "P", "direction": "+", "f_y": fy, "restrain": False, "offset": [0, 0]},
                        analysis_config={"B_C": "S-S", "n_eigs": 1})
    PcrD = float(np.asarray(sig)[0]) * Py
    Pnd = f.dsm_dist(PcrD, Py)
    out.append({"especimen": r["especimen"], "extremo": r["extremo"], "Lcr_mano_mm": Lm, "L0_mm": float(r["L0_mm"]),
                "PcrD_SS_kN": PcrD, "PcrD_ANSYS_kN": float(r["PcrD_ANSYS_kN"]), "Pnd_SS_kN": Pnd,
                "PnD_tesis_kN": float(r["PnD_DSM_tesis_kN"]), "Pu_kN": float(r["Pu_kN"])})


def est(x):
    x = np.asarray(x, float)
    return {"n": int(len(x)), "media": float(x.mean()), "desv": float(x.std(ddof=1)), "min": float(x.min()), "max": float(x.max())}


res = {"detalle": out,
       "PcrD_SS_sobre_ANSYS": est([o["PcrD_SS_kN"] / o["PcrD_ANSYS_kN"] for o in out]),
       "Pu_sobre_Pnd_SS_todos": est([o["Pu_kN"] / o["Pnd_SS_kN"] for o in out]),
       "Pu_sobre_Pnd_SS_friccion": est([o["Pu_kN"] / o["Pnd_SS_kN"] for o in out if not o["extremo"].endswith("B")]),
       "Pu_sobre_Pnd_SS_aplastamiento": est([o["Pu_kN"] / o["Pnd_SS_kN"] for o in out if o["extremo"].endswith("B")]),
       "Pu_sobre_PnD_tesis_todos": est([o["Pu_kN"] / o["PnD_tesis_kN"] for o in out])}
json.dump(res, open(os.path.join(AQUI, "v05_resultados.json"), "w"), indent=1)
print(json.dumps({k: v for k, v in res.items() if k != "detalle"}, indent=1))
for o in out:
    print(o["especimen"], round(o["Lcr_mano_mm"]), o["L0_mm"], round(o["PcrD_SS_kN"], 1), o["PcrD_ANSYS_kN"], round(o["Pnd_SS_kN"], 1), o["Pu_kN"])

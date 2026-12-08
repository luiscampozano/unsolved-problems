"""F5 (validación externa): 23 columnas C con labios ensayadas por Santos (2017), tesis doctoral
COPPE/UFRJ, todas con falla distorsional (fuente abierta:
https://coc.ufrj.br/wp-content/uploads/tainacan-items/41068/53898/SANTOS_WS_TD_17.pdf, tablas 4.1 y 6.1).
Datos copiados a data/ensayos_santos2017.csv (medidas promedio, Pu, Pcr.D de ANSYS y Pn.D DSM de la tesis).

Comprobaciones:
 (1) Elástico: nuestro Pcrd (FSM, extremos empotrados C-C, longitud L0, términos m = 1..12,
     menor modo clasificado D) frente a Pcr.D de ANSYS de la tesis (modelo independiente).
 (2) Resistencia: nuestra Pnd DSM (con nuestro Pcrd) frente a Pu de ensayo y frente a Pn.D de la tesis.
Supuestos: dimensiones exteriores (out-to-out), radio interior 1,325 mm (nominal de la tesis),
E = 205,05 GPa (acero G) / 210,01 GPa (acero C), fy = 350 / 426 MPa, nu = 0,3.
"""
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
from pycufsm.fsm import strip_new  # noqa: E402
f.parche_modos_multiples_m()

MAT = {"G": (205052.6, 350.0), "C": (210009.2, 426.0)}
filas = list(csv.DictReader(open(os.path.join(AQUI, "..", "data", "ensayos_santos2017.csv"), encoding="utf-8")))
out = []
for r in filas:
    E, fy = MAT[r["acero"]]
    h, b, c, t = (float(r[k]) for k in ("bw_mm", "bf_mm", "bl_mm", "t_mm"))
    L0 = float(r["L0_mm"])
    nodes = f.nodos_g(h, b, c, t, 1.325)
    A = f.props_pared_delgada(nodes, t)["A"]
    Py = A * fy / 1000
    sig, curve, shapes, ns, L = strip_new(
        props={"a": {"E": E, "nu": 0.3}}, nodes=nodes, elements=[{"nodes": "all", "t": t, "mat": "a"}],
        lengths={L0: list(range(1, 13))},
        yield_force={"force": "P", "direction": "+", "f_y": fy, "restrain": False, "offset": [0, 0]},
        analysis_config={"B_C": "C-C", "n_eigs": 10})
    lfs = np.atleast_1d(np.asarray(curve[0], float))
    sh = np.asarray(shapes[0])
    idx = f.nodos_principales(nodes)
    nn = len(nodes)
    tipos = []
    for j in range(min(len(lfs), sh.shape[0])):
        # con varios términos m, el vector tiene 4*N*M componentes; clasificamos con el término dominante
        v = np.real(sh[j]).reshape(-1, 4 * nn)
        k = int(np.argmax(np.linalg.norm(v, axis=1)))
        tipos.append(f.tipo_modo(nodes, v[k], idx)[0])
    jD = [j for j, tp in enumerate(tipos) if tp == "D" and lfs[j] > 0]
    PcrD = lfs[jD[0]] * Py if jD else float("nan")
    Pnd = f.dsm_dist(PcrD, Py) if jD else float("nan")
    out.append({"especimen": r["especimen"], "Py_kN": Py, "PcrD_nuestro_kN": PcrD,
                "PcrD_ANSYS_kN": float(r["PcrD_ANSYS_kN"]), "PcrD_nuestro_sobre_ANSYS": PcrD / float(r["PcrD_ANSYS_kN"]),
                "Pnd_nuestro_kN": Pnd, "PnD_tesis_kN": float(r["PnD_DSM_tesis_kN"]), "Pu_kN": float(r["Pu_kN"]),
                "Pu_sobre_Pnd_nuestro": float(r["Pu_kN"]) / Pnd, "primeros_modos": "".join(tipos[:5]),
                "extremo": r["extremo"]})
    print(out[-1]["especimen"], round(PcrD, 1), r["PcrD_ANSYS_kN"], round(Pnd, 1), r["PnD_DSM_tesis_kN"], r["Pu_kN"], "".join(tipos[:5]), flush=True)


def est(x):
    x = np.array([v for v in x if np.isfinite(v)])
    return {"n": len(x), "media": float(x.mean()), "desv": float(x.std(ddof=1)), "min": float(x.min()), "max": float(x.max())}


res = {"detalle": out,
       "PcrD_nuestro_sobre_ANSYS": est([o["PcrD_nuestro_sobre_ANSYS"] for o in out]),
       "Pnd_nuestro_sobre_PnD_tesis": est([o["Pnd_nuestro_kN"] / o["PnD_tesis_kN"] for o in out]),
       "Pu_sobre_Pnd_todos": est([o["Pu_sobre_Pnd_nuestro"] for o in out]),
       "Pu_sobre_Pnd_friccion_F": est([o["Pu_sobre_Pnd_nuestro"] for o in out if not o["extremo"].endswith("B")]),
       "Pu_sobre_Pnd_aplastamiento_B": est([o["Pu_sobre_Pnd_nuestro"] for o in out if o["extremo"].endswith("B")])}
json.dump(res, open(os.path.join(AQUI, "v04_resultados.json"), "w"), indent=1)
print(json.dumps({k: v for k, v in res.items() if k != "detalle"}, indent=1))

"""Validación F0 de pyCUFSM y de las curvas DSM.

Referencia: AISI (2006), Direct Strength Method (DSM) Design Guide CF06-1,
ejemplo 8.1-4 (sección 9CS2.5x059, compresión): Py = 48.42 kip,
Pcrl = 0.12 Py = 5.8 kip, Pcrd = 0.27 Py = 13.1 kip, Pnl = 19.4 kip, Pnd = 19.6 kip.
Fuente abierta: https://core.ac.uk/download/229129358.pdf (Scholars' Mine, AISI).

Comprobaciones:
 (a) DSM: con Pcrd y Py del ejemplo, Pnd calculado debe dar 19.6 kip (redondeo 0.05).
 (b) FSM local: mínimo local de la curva firma vs 0.12 Py (el ejemplo da 2 cifras).
 (c) FSM global: a media onda larga, primer modo vs solución analítica de Euler
     (flexión y flexo-torsión) con propiedades de la misma malla.
Unidades: kip, in, ksi. E = 29500 ksi, nu = 0.3 (valores estándar de CUFSM).
"""
import json
import warnings
import os
import sys

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "src"))
import fsm_core as f  # noqa: E402
from pycufsm.pre.cutwp import prop2_new  # noqa: E402

E, NU, FY = 29500.0, 0.3, 55.0
H, B, C, T = 9.0, 2.5, 0.773, 0.059
res = {}
warnings.filterwarnings("ignore")

# (a) DSM
Pnd = f.dsm_dist(13.1, 48.42)
Pnl = f.dsm_local(5.8, 48.42)
res["a_Pnd_kip"] = round(float(Pnd), 3)
res["a_Pnl_kip"] = round(float(Pnl), 3)
res["a_ok"] = bool(abs(Pnd - 19.6) <= 0.05 and abs(Pnl - 19.4) <= 0.05)

# (b) FSM local (esquinas rectas, línea media)
L, lf = f.firma(H, B, C, T, 0.0, E, NU, FY, n=80, esquinas="rectas")
mins = f.minimos_locales(L, lf)
lfL = float(lf[mins[0]])
res["b_minimos"] = [[round(float(L[i]), 3), round(float(lf[i]), 4)] for i in mins]
res["b_PcrL_sobre_Py"] = round(lfL, 4)
res["b_ok"] = bool(abs(lfL - 0.12) <= 0.005)  # 0.12 publicado con 2 cifras

# (c) Euler analítico con propiedades de la misma malla (cálculo propio, independiente de pyCUFSM)
from pycufsm.fsm import strip_new  # noqa: E402
nodes = f.nodos_c_recto(H, B, C, T)
pr = f.props_pared_delgada(nodes, T)
Py = pr["A"] * FY
res["c_props"] = {k: float(v) for k, v in pr.items()}
comp = []
for Lg in (100.0, 200.0, 400.0, 800.0):
    Pan = f.euler_compresion(pr, E, NU, Lg)
    sig, *_ = strip_new(props={"a": {"E": E, "nu": NU}}, nodes=nodes,
                        elements=[{"nodes": "all", "t": T, "mat": "a"}], lengths=np.array([Lg]),
                        yield_force={"force": "P", "direction": "+", "f_y": FY, "restrain": False, "offset": [0, 0]},
                        analysis_config={"B_C": "S-S", "n_eigs": 3})
    Pfsm = float(np.asarray(sig)[0]) * Py
    comp.append({"L_in": Lg, "P_analitico": Pan, "P_FSM": Pfsm, "error_rel": (Pfsm - Pan) / Pan})
res["c_euler"] = comp
# a media onda corta el modo global interactúa con el distorsional (FSM < analítico, esperado);
# el criterio se aplica a L >= 200 in, donde la sección se comporta como rígida.
res["c_ok"] = bool(all(abs(c["error_rel"]) <= 0.02 for c in comp if c["L_in"] >= 200))

out = os.path.join(os.path.dirname(__file__), "v01_resultados.json")
with open(out, "w") as fh:
    json.dump(res, fh, indent=1)
print(json.dumps(res, indent=1))

"""Verifica src/mano_distorsional.py contra el ejemplo numérico publicado (AISI DSM Design
Guide CF06-1, cap. 9, 9CS2.5x059, línea media; https://core.ac.uk/download/229129358.pdf):
Af=0.188, Jf=2.18e-4, Ixf=6.709e-3, Iyf=0.122, Ixyf=0.015, xof=0.936, |hxf|=1.505,
Lcr=28.52 in, kphife=0.154, kphifg=7.076e-3, kphiwe=0.124, kphiwg=8.528e-3, fcrd=17.83 ksi,
Pcrd=16.1 kip (Ag=0.903).
Luego aplica el método de la guía (sec. 3.3.2) para modo distorsional no nítido:
FSM (primer modo) evaluado en la media onda Lcr de la solución a mano, y lo compara con
Pcrd/Py = 0.27 del ejemplo 8.1-4."""
import json
import os
import sys
import warnings

import numpy as np

warnings.filterwarnings("ignore")
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "src"))
import fsm_core as f  # noqa: E402
import mano_distorsional as m  # noqa: E402
from pycufsm.fsm import strip_new  # noqa: E402

E, NU, FY = 29500.0, 0.3, 55.0
H, B, C, T = 9.0, 2.5, 0.773, 0.059
r = m.distorsional_columna(H - T, B - T, C - T / 2, T, E, NU)
pub = dict(Af=0.188, Jf=2.18e-4, Ixf=6.709e-3, Iyf=0.122, Ixyf=0.015, xof=0.936, hxf=1.505,
           Lcr=28.52, kphife=0.154, kphifg=7.076e-3, kphiwe=0.124, kphiwg=8.528e-3, fcrd=17.83)


def cifras(v):
    """cifras significativas del valor publicado (tal como se escribe arriba)"""
    txt = f"{v:.6g}".replace("-", "")
    man = txt.split("e")[0].replace(".", "").lstrip("0")
    return len(man)


def coincide_redondeo(nuestro, pub):
    n = cifras(pub)
    return float(f"{nuestro:.{n}g}") == float(f"{pub:.{n}g}")


comp = {}
for k, v in pub.items():
    nuestro = abs(r[k]) if k == "hxf" else r[k]
    comp[k] = {"publicado": v, "nuestro": nuestro, "error_rel": (nuestro - v) / v,
               "coincide_al_redondear": coincide_redondeo(nuestro, v)}
Ag = f.props_pared_delgada(f.nodos_c_recto(H, B, C, T), T)["A"]
comp["Pcrd"] = {"publicado": 16.1, "nuestro": r["fcrd"] * Ag, "error_rel": (r["fcrd"] * Ag - 16.1) / 16.1,
                 "coincide_al_redondear": coincide_redondeo(r["fcrd"] * Ag, 16.1)}
ok_mano = all(c["coincide_al_redondear"] for c in comp.values())

nodes = f.nodos_c_recto(H, B, C, T)
Py = Ag * FY
sig, *_ = strip_new(props={"a": {"E": E, "nu": NU}}, nodes=nodes, elements=[{"nodes": "all", "t": T, "mat": "a"}],
                    lengths=np.array([r["Lcr"]]),
                    yield_force={"force": "P", "direction": "+", "f_y": FY, "restrain": False, "offset": [0, 0]},
                    analysis_config={"B_C": "S-S", "n_eigs": 1})
lf = float(np.asarray(sig)[0])
res = {"mano": comp, "mano_ok_todos_al_redondear": ok_mano, "FSM_en_Lcr_mano": {"Lcr_in": r["Lcr"], "PcrD_Py": lf,
       "publicado": 0.27, "coincide_al_redondear": coincide_redondeo(lf, 0.27)}}
out = os.path.join(os.path.dirname(__file__), "v02_resultados.json")
json.dump(res, open(out, "w"), indent=1, default=float)
print(json.dumps(res, indent=1, default=float))

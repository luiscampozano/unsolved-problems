"""Validación de flexión (eje fuerte) con la AISI DSM Design Guide CF06-1
(https://core.ac.uk/download/229129358.pdf):
 (a) curva DSM distorsional de vigas: ej. 8.1-1 (My=126.55, Mcrd=0.85My -> Mnd=93) y
     ej. 8.2-1 (My=133.08, Mcrd=0.98My -> Mnd=103), kip-in.
 (b) solución a mano para vigas, 9CS2.5x059 (cap. 9): Lcr=25.783 in, kphife=0.223, kphifg=8.658e-3,
     kphiwe=0.21, kphiwg=1.783e-3, fcrd=41.41 ksi, Mcrd=94.784 kip-in con Sg=2.289 in3.
 (c) FSM en flexión: Mcrd/My (ej. 8.1-1) = 0.85 y Mcrl/My = 0.67, mínimo de la curva firma y
     FSM en Lcr de la solución a mano.
"""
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


def coincide(n, p):
    k = len(f"{p:.6g}".split("e")[0].replace(".", "").replace("-", "").lstrip("0"))
    return float(f"{n:.{k}g}") == float(f"{p:.{k}g}")


res = {}
res["a"] = {"8.1-1": f.dsm_dist_viga(0.85 * 126.55, 126.55), "8.2-1": f.dsm_dist_viga(0.98 * 133.08, 133.08)}
res["a_ok"] = bool(coincide(res["a"]["8.1-1"], 93) and coincide(res["a"]["8.2-1"], 103))

E, NU, FY = 29500.0, 0.3, 55.0
H, B, C, T = 9.0, 2.5, 0.773, 0.059
r = m.distorsional_viga(H - T, B - T, C - T / 2, T, E, NU)
pub = dict(Lcr=25.783, kphife=0.223, kphifg=8.658e-3, kphiwe=0.21, kphiwg=1.783e-3, fcrd=41.41)
res["b"] = {k: {"publicado": v, "nuestro": float(r[k]), "coincide": coincide(r[k], v)} for k, v in pub.items()}
# Sg se publica redondeado (2.289): se acepta la diferencia que produce ese redondeo (±0.0005 in3)
res["b"]["Mcrd"] = {"publicado": 94.784, "nuestro": float(r["fcrd"] * 2.289),
                    "coincide": bool(abs(r["fcrd"] * 2.289 - 94.784) <= r["fcrd"] * 0.0005)}
res["b_ok"] = all(v["coincide"] for v in res["b"].values())

# modelo con esquinas redondeadas, radio interior 0.1875 in (figura 4 de la guía); A = 0.8808 in2
# (la guía da 0.880 para su modelo FSM)
nodes = f.nodos_g(H, B, C, T, 0.1875)
L = np.logspace(np.log10(0.5), np.log10(200), 70)
yf = {"force": "Mxx", "direction": "+", "f_y": FY, "restrain": False, "offset": [0, 0]}
sig, curve, shapes, ns, L = strip_new(props={"a": {"E": E, "nu": NU}}, nodes=nodes,
                                      elements=[{"nodes": "all", "t": T, "mat": "a"}], lengths=L, yield_force=yf,
                                      analysis_config={"B_C": "S-S", "n_eigs": 1})
L, lf = np.asarray(L), np.asarray(sig, float)
mins = f.minimos_locales(L, lf)
tipos = [f.tipo_modo(nodes, np.asarray(shapes)[i][0], f.nodos_principales(nodes))[0] for i in mins]
sigh, *_ = strip_new(props={"a": {"E": E, "nu": NU}}, nodes=nodes, elements=[{"nodes": "all", "t": T, "mat": "a"}],
                     lengths=np.array([r["Lcr"]]), yield_force=yf, analysis_config={"B_C": "S-S", "n_eigs": 1})
res["c"] = {"minimos": [[float(L[i]), float(lf[i]), tp] for i, tp in zip(mins, tipos)],
            "Mcrd_My_en_Lmano": float(np.asarray(sigh)[0]), "publicado_Mcrd_My": 0.85, "publicado_Mcrl_My": 0.67,
            "A_modelo_in2": float(f.props_pared_delgada(nodes, T)["A"])}
res["c_ok"] = bool(any(tp == "D" and coincide(v, 0.85) for _, v, tp in res["c"]["minimos"]) and
                   any(tp == "L" and coincide(v, 0.67) for _, v, tp in res["c"]["minimos"]))
json.dump(res, open(os.path.join(os.path.dirname(__file__), "v06_resultados.json"), "w"), indent=1, default=str)
print(json.dumps(res, indent=1, default=str))

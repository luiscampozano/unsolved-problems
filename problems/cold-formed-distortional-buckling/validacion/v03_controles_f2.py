"""Controles de F2 (corrida local, barata):
 (1) Clasificación del modo FSM en L = Lcr_mano para los 88 perfiles nominales (¿es D?).
 (2) Convergencia de malla: 6 perfiles con malla 2x más fina (lado/16, esquinas 11,25°).
 (3) Sensibilidad cerrada: derivada simbólica (SymPy) de ln(fcrd) de la solución a mano
     respecto del labio d y del espesor t, comparada con la pendiente FSM de F2 (s_c, s_e).
Salida: validacion/v03_resultados.json
"""
import csv
import glob
import json
import os
import sys
import warnings

import numpy as np
import sympy as sp

warnings.filterwarnings("ignore")
AQUI = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(AQUI, "..", "src"))
sys.path.insert(0, os.path.join(AQUI, "..", "scripts"))
import fsm_core as f  # noqa: E402
import mano_distorsional as m  # noqa: E402
import f2_sensibilidad as f2  # noqa: E402
from pycufsm.pre.geometry import mesh_nodes  # noqa: E402

E, NU = f2.E, f2.NU
cat = list(csv.DictReader(open(os.path.join(AQUI, "..", "data", "catalogo_inen1623_G.csv"), encoding="utf-8")))
res = {}

# (1)
tipos = {}
for r in cat:
    h, b, c, e, R = (float(r[k]) for k in ("h_mm", "b_mm", "c_mm", "e_mm", "R_mm"))
    nodes = f.nodos_g(h, b, c, e, R)
    Lm = m.distorsional_columna(h - e, b - e, c - e / 2, e, E, NU)["Lcr"]
    _, lf, sh = f2.resolver(nodes, e, np.array([Lm]))
    tipos[r["designacion"]] = f.tipo_modo(nodes, sh[0][0], f.nodos_principales(nodes))
res["modo_en_Lmano"] = {k: v[0] for k, v in tipos.items()}
res["modo_en_Lmano_conteo"] = {t: sum(1 for v in tipos.values() if v[0] == t) for t in "LDG"}

# (2)
def nodos_finos(h, b, c, t, R):
    n0 = f.nodos_g(h, b, c, t, R)
    # misma geometría, malla más fina: reconstruimos con mesh_nodes
    hw, bf, dl = h - t, b - t, c - t / 2
    coords = [(bf, dl), (bf, 0), (0, 0), (0, hw), (bf, hw), (bf, hw - dl)]
    return n0, np.asarray(mesh_nodes(np.array(coords, float), R + t / 2, 11.25, min(h, b) / 16))


conv = []
for nombre in ["G203x89x20x2", "G150x50x15x1.8", "G125x50x15x2", "G305x89x20x2", "G60x30x10x1.2", "G100x50x25x5"]:
    r = next(x for x in cat if x["designacion"] == nombre)
    h, b, c, e, R = (float(r[k]) for k in ("h_mm", "b_mm", "c_mm", "e_mm", "R_mm"))
    Lm = m.distorsional_columna(h - e, b - e, c - e / 2, e, E, NU)["Lcr"]
    n0, n1 = nodos_finos(h, b, c, e, R)
    p0 = f2.resolver(n0, e, np.array([Lm]))[1][0] * f.props_pared_delgada(n0, e)["A"]
    p1 = f2.resolver(n1, e, np.array([Lm]))[1][0] * f.props_pared_delgada(n1, e)["A"]
    conv.append({"perfil": nombre, "nodos": [len(n0), len(n1)], "PcrD_Lmano_rel_fino": p1 / p0})
res["convergencia_malla"] = conv

# (3)
ho, b_, d_, t_ = sp.symbols("ho b d t", positive=True)
Es, nus = sp.Float(E), sp.Float(NU)
A = (b_ + d_) * t_
J = b_ * t_ ** 3 / 3 + d_ * t_ ** 3 / 3
Ix = t_ * (t_ ** 2 * b_ ** 2 + 4 * b_ * d_ ** 3 + t_ ** 2 * b_ * d_ + d_ ** 4) / (12 * (b_ + d_))
Iy = t_ * (b_ ** 4 + 4 * d_ * b_ ** 3) / (12 * (b_ + d_))
Ixy = t_ * b_ ** 2 * d_ ** 2 / (4 * (b_ + d_))
xo = b_ ** 2 / (2 * (b_ + d_))
hx = -(b_ ** 2 + 2 * d_ * b_) / (2 * (b_ + d_))
yo = -d_ ** 2 / (2 * (b_ + d_))
dx = xo - hx
term = Ix * dx ** 2 - Ixy ** 2 / Iy * dx ** 2
L = (6 * sp.pi ** 4 * ho * (1 - nus ** 2) / t_ ** 3 * term) ** sp.Rational(1, 4)
G = Es / (2 * (1 + nus))
kfe = (sp.pi / L) ** 4 * Es * term + (sp.pi / L) ** 2 * G * J
rr = Ixy / Iy
kfg = (sp.pi / L) ** 2 * (A * (dx ** 2 * rr ** 2 - 2 * yo * dx * rr + hx ** 2 + yo ** 2) + Ix + Iy)
kwe = Es * t_ ** 3 / (6 * ho * (1 - nus ** 2))
kwg = (sp.pi / L) ** 2 * t_ * ho ** 3 / 60
fcrd = (kfe + kwe) / (kfg + kwg)
dlnf_dd = sp.lambdify((ho, b_, d_, t_), sp.diff(sp.log(fcrd), d_))
dlnf_dt = sp.lambdify((ho, b_, d_, t_), sp.diff(sp.log(fcrd), t_))
fnum = sp.lambdify((ho, b_, d_, t_), fcrd)
# chequeo: la expresión simbólica = implementación numérica
chk = fnum(9.0 - 0.059, 2.5 - 0.059, 0.773 - 0.0295, 0.059) / 1.0
res["sympy_vs_numerico_fcrd_9CS"] = {"sympy_fcrd_con_E200000": float(chk), "esperado_17.83ksi_x_200000/29500": 17.83 * 200000 / 29500}

sens = {}
for fn in sorted(glob.glob(os.path.join(AQUI, "..", "results", "f4", "sensibilidades_auditoria.csv"))):
    for r in csv.DictReader(open(fn, encoding="utf-8")):
        sens[r["designacion"]] = r
comp = []
for r in cat:
    h, b, c, e = (float(r[k]) for k in ("h_mm", "b_mm", "c_mm", "e_mm"))
    s = sens[r["designacion"]]
    if float(s["Pnd_sobre_Py"]) >= 0.999:
        continue
    args = (h - e, b - e, c - e / 2, e)
    # sensibilidad de ln Pcrd a la pestaña (mm); FSM: usamos la de Pcrd de F2 a través de DSM no;
    # comparamos ln fcrd (mano) con ln PcrD_Lmano (FSM) -> leer F2
    comp.append({"perfil": r["designacion"], "dlnfcrd_dd_mano_por_mm": float(dlnf_dd(*args)),
                 "dlnfcrd_dt_mano_por_mm": float(dlnf_dt(*args))})
# pendientes FSM de ln PcrD (no de Pnd) desde F2
f2d = {}
for fn in sorted(glob.glob(os.path.join(AQUI, "..", "results", "f2", "actions", "sens_shard*.csv"))):
    for r in csv.DictReader(open(fn, encoding="utf-8")):
        f2d.setdefault(r["designacion"], {})[r["variante"]] = r
for cc in comp:
    d = f2d[cc["perfil"]]
    P = lambda v, k="PcrD_Lmano_N": float(d[v][k])  # noqa: E731
    Ag = lambda v: float(d[v]["A_mm2"])  # noqa: E731
    # pendiente de ln(fcr) = ln(PcrD/A) respecto de la pestaña (mm)
    cc["dlnfcr_dd_FSM_por_mm"] = (np.log(P("c+") / Ag("c+")) - np.log(P("c-") / Ag("c-"))) / (
        float(d["c+"]["c_mm"]) - float(d["c-"]["c_mm"]))
    cc["cociente_mano_FSM_pestana"] = cc["dlnfcrd_dd_mano_por_mm"] / cc["dlnfcr_dd_FSM_por_mm"]
q = np.array([c["cociente_mano_FSM_pestana"] for c in comp])
res["sensibilidad_pestana_mano_vs_FSM"] = {"n": len(q), "media": float(q.mean()), "min": float(q.min()),
                                          "max": float(q.max())}
res["sensibilidad_detalle"] = comp
json.dump(res, open(os.path.join(AQUI, "v03_resultados.json"), "w"), indent=1)
print(json.dumps({k: v for k, v in res.items() if k not in ("sensibilidad_detalle", "modo_en_Lmano")}, indent=1))

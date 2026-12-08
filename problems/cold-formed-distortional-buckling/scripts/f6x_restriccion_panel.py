"""EXPLORATORIO (tipo X): correa en flexión con succión de viento, con el ala inferior (libre)
comprimida y el ala superior unida a la plancha del techo. La plancha se modela así:
  - impide el desplazamiento lateral (x) del nodo de la esquina alma-ala superior;
  - rotación de ese nodo: libre (k_phi = 0) o impedida (k_phi = infinito). Son las dos cotas;
    un panel real queda entre ellas. (Los resortes de pyCUFSM 0.2.0 fallan en su código compilado,
    ver fsm_core.parche_resortes; por eso no se usan valores intermedios.)
Para cada perfil y k_phi se calcula el primer modo FSM en el rango [0,5; 3]·Lcr_mano (viga, sin
restricción) y se toma el mínimo; luego Mnd con la curva DSM de vigas. Se compara la esquina de
tolerancias de F3m con la nominal para ver si la restricción cambia la sensibilidad relativa.
Salida: results/f6x/panel.csv"""
import csv
import os
import sys
import warnings

import numpy as np

warnings.filterwarnings("ignore")
AQUI = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, AQUI)
sys.path.insert(0, os.path.join(AQUI, "..", "src"))
import fsm_core as f  # noqa: E402
import mano_distorsional as m  # noqa: E402
import f2_sensibilidad as f2  # noqa: E402
from pycufsm.fsm import strip_new  # noqa: E402


E, NU, FY = 200000.0, 0.3, 250.0
PERFILES = {"G305x89x20x2": (305, 89, 20, 2, 3), "G203x89x20x2": (203, 89, 20, 2, 3),
            "G152x89x20x2": (152, 89, 20, 2, 3), "G200x50x15x2": (200, 50, 15, 2, 3)}
KPHI = ["sin_panel", "lateral", "lateral+giro"]
ESQUINA = ["c-", "b-", "h-", "e-5%", "R=3e", "ala-2", "labio+2"]


def mnd(h, b, c, e, R, aa, al, kphi):
    nodes = f.nodos_g(h, b, c, e, R, aa, al)
    pr = f.props_pared_delgada(nodes, e)
    ymax = max(abs(nodes[:, 1] - pr["yc"])) + e / 2
    My = pr["Ixx"] / ymax * FY
    idx = f.nodos_principales(nodes)
    sup = int(idx[3])  # esquina alma-ala superior (ala unida a la plancha)
    Lm = m.distorsional_viga(h - e, b - e, c - e / 2, e, E, NU)["Lcr"]
    L = np.geomspace(0.5 * Lm, 3 * Lm, 25)
    kw = {}
    if kphi != "sin_panel":
        kw["node_props"] = {sup: {"dof_x": False, "dof_y": True, "dof_z": True, "dof_q": kphi != "lateral+giro"}}
    sig, *_ = strip_new(props={"a": {"E": E, "nu": NU}}, nodes=nodes, elements=[{"nodes": "all", "t": e, "mat": "a"}],
                        lengths=L, yield_force={"force": "Mxx", "direction": "-", "f_y": FY, "restrain": False,
                                                "offset": [0, 0]},
                        analysis_config={"B_C": "S-S", "n_eigs": 1}, **kw)
    lf = np.asarray(sig, float)
    i = int(np.argmin(lf))
    return f.dsm_dist_viga(lf[i] * My, My), lf[i], L[i], My


os.makedirs(os.path.join(AQUI, "..", "results", "f6x"), exist_ok=True)
with open(os.path.join(AQUI, "..", "results", "f6x", "panel.csv"), "w", newline="") as fh:
    w = csv.writer(fh)
    w.writerow(["perfil", "restriccion", "Mcrd_My_nom", "L_mm", "Mnd_My_nom", "Mnd_esq_rel"])
    for p, (h, b, c, e, R) in PERFILES.items():
        vd = dict(f2.variantes(h, b, c, e, R))
        g = dict(h=h, b=b, c=c, e=e, R=R, aa=0.0, al=0.0)
        for v in ESQUINA:
            g.update(vd[v])
        for k in KPHI:
            Mn, lf, Lc, My = mnd(h, b, c, e, R, 0, 0, k)
            Me, *_ = mnd(g["h"], g["b"], g["c"], g["e"], g["R"], g["aa"], g["al"], k)
            w.writerow([p, k, f"{lf:.4g}", f"{Lc:.4g}", f"{Mn / My:.4g}", f"{Me / Mn:.4g}"])
            print(p, k, round(lf, 3), round(Lc), round(Mn / My, 3), round(Me / Mn, 4), flush=True)

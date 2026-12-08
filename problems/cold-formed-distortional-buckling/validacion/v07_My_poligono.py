"""Control independiente del hallazgo lateral de F3m (caída de My en perfiles pequeños y gruesos).
Calcula A, Ixx y Sx con un método distinto del de pared delgada: el polígono real de la sección
(línea media desplazada ±t/2 a cada lado) y las fórmulas de Green para polígonos.
Compara nominal frente a esquina de F3m para G60x30x10x2, G100x50x25x5 y G80x40x15x3."""
import csv
import glob
import json
import os
import sys

import numpy as np

AQUI = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(AQUI, "..", "src"))
sys.path.insert(0, os.path.join(AQUI, "..", "scripts"))
import fsm_core as f  # noqa: E402
import f2_sensibilidad as f2  # noqa: E402


def poligono(nodes, t):
    p = np.asarray(nodes, float)
    n = np.zeros_like(p)
    d = np.diff(p, axis=0)
    d /= np.linalg.norm(d, axis=1)[:, None]
    tang = np.vstack([d[0], (d[:-1] + d[1:]) / 2, d[-1]])
    tang /= np.linalg.norm(tang, axis=1)[:, None]
    n[:, 0], n[:, 1] = -tang[:, 1], tang[:, 0]
    # corrección de miter en nodos interiores para conservar el espesor
    esc = np.ones(len(p))
    for i in range(1, len(p) - 1):
        esc[i] = 1 / max(np.dot(n[i], np.array([-d[i][1], d[i][0]])), 0.5)
    a = p + (t / 2) * n * esc[:, None]
    b = p - (t / 2) * n * esc[:, None]
    return np.vstack([a, b[::-1]])


def props_poligono(P):
    x, y = P[:, 0], P[:, 1]
    x1, y1 = np.roll(x, -1), np.roll(y, -1)
    cr = x * y1 - x1 * y
    A = cr.sum() / 2
    cy = ((y + y1) * cr).sum() / (6 * A)
    Ixx0 = ((y ** 2 + y * y1 + y1 ** 2) * cr).sum() / 12
    Ixx = abs(Ixx0) - abs(A) * cy ** 2
    return abs(A), cy, Ixx, max(y.max() - cy, cy - y.min())


res = {}
esq = {}
for fn in glob.glob(os.path.join(AQUI, "..", "results", "f3m", "actions", "esquina_shard*.csv")):
    for r in csv.DictReader(open(fn, encoding="utf-8")):
        esq[r["designacion"]] = r["esquina"].split("|")
cat = {r["designacion"]: r for r in csv.DictReader(open(os.path.join(AQUI, "..", "data", "catalogo_inen1623_G.csv"), encoding="utf-8"))}
for nombre in ["G60x30x10x2", "G100x50x25x5", "G80x40x15x3", "G125x50x15x2"]:
    c = cat[nombre]
    h, b, cc, e, R = (float(c[k]) for k in ("h_mm", "b_mm", "c_mm", "e_mm", "R_mm"))
    g = dict(h=h, b=b, c=cc, e=e, R=R, aa=0.0, al=0.0)
    vd = dict(f2.variantes(h, b, cc, e, R))
    fila = {}
    for etiqueta, cambios in (("nominal", []), ("esquina", esq[nombre])):
        gg = dict(g)
        for v in cambios:
            gg.update(vd[v])
        nodes = f.nodos_g(gg["h"], gg["b"], gg["c"], gg["e"], gg["R"], gg["aa"], gg["al"])
        A, cy, Ixx, ym = props_poligono(poligono(nodes, gg["e"]))
        pw = f.props_pared_delgada(nodes, gg["e"])
        ymw = max(abs(nodes[:, 1] - pw["yc"])) + gg["e"] / 2
        fila[etiqueta] = {"Sx_poligono": Ixx / ym, "Sx_pared_delgada": pw["Ixx"] / ymw, "A_poligono": A, "A_pared": pw["A"]}
    fila["cociente_Sx_poligono"] = fila["esquina"]["Sx_poligono"] / fila["nominal"]["Sx_poligono"]
    fila["cociente_Sx_pared_delgada"] = fila["esquina"]["Sx_pared_delgada"] / fila["nominal"]["Sx_pared_delgada"]
    res[nombre] = fila
json.dump(res, open(os.path.join(AQUI, "v07_resultados.json"), "w"), indent=1)
for k, v in res.items():
    print(k, round(v["cociente_Sx_poligono"], 4), round(v["cociente_Sx_pared_delgada"], 4),
          round(v["nominal"]["Sx_poligono"], 1), round(v["nominal"]["Sx_pared_delgada"], 1))

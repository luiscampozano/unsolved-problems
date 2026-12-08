"""F0: pandeo elástico (FSM, pyCUFSM) y resistencia DSM nominal de los perfiles G
del Anexo A de la NTE INEN 1623:2015 (tablas A.5 y A.6), en compresión pura.

Uso:  python f0_nominal.py --shard i --nshards n   (i = 0..n-1)
Salida: results/f0/nominal_shard{i}.csv

Supuestos (declarados):
 - Dimensiones exteriores del catálogo; radio interior R de la tabla (A.5) o de la nota (A.6).
 - Acero E = 200 000 MPa, nu = 0.3, fy = 250 MPa (Grado 250 de la INEN 1623, tablas 4 y 7).
 - Compresión pura, apoyos simples, curva firma con 70 medias ondas (escala log).
 - Cada mínimo de la curva firma se clasifica por la forma del modo (fsm_core.tipo_modo:
   L si los nodos principales casi no se mueven; G si se mueven como cuerpo rígido; D si no).
   PcrL / PcrD = menor mínimo de cada tipo. Si ningún mínimo es D se marca "sin_minimo_D"
   (no se inventa un valor; ver limitaciones en el diario).
 - DSM AISI S100: Pnd con Py; Pnl con Pne = Py (columna corta, sin global).
"""
import argparse
import csv
import os
import sys
import warnings

import numpy as np

warnings.filterwarnings("ignore")
AQUI = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(AQUI, "..", "src"))
import fsm_core as f  # noqa: E402
from pycufsm.fsm import strip_new  # noqa: E402

E, NU, FY = 200000.0, 0.3, 250.0


def analizar(h, b, c, e, R, n=70):
    nodes = np.asarray(f.nodos_c(h, b, c, e, R))
    pr = f.props_pared_delgada(nodes, e)
    L = np.logspace(np.log10(0.2 * min(b, h)), np.log10(30 * h), n)
    sig, curve, shapes, ns, L = strip_new(
        props={"acero": {"E": E, "nu": NU}}, nodes=nodes,
        elements=[{"nodes": "all", "t": e, "mat": "acero"}], lengths=L,
        yield_force={"force": "P", "direction": "+", "f_y": FY, "restrain": False, "offset": [0, 0]},
        analysis_config={"B_C": "S-S", "n_eigs": 1})
    L = np.asarray(L)
    lf = np.asarray(sig, float)
    shapes = np.asarray(shapes)
    idx = f.nodos_principales(nodes)
    mins = f.minimos_locales(L, lf)
    tipos = [f.tipo_modo(nodes, shapes[i][0], idx) for i in mins]
    Py = pr["A"] * FY
    fila = {"A_mm2": pr["A"], "Py_N": Py, "n_minimos": len(mins),
            "minimos": ";".join(f"{L[i]:.4g}:{lf[i]:.4g}:{t[0]}" for i, t in zip(mins, tipos))}
    iL = [i for i, t in zip(mins, tipos) if t[0] == "L"]
    iD = [i for i, t in zip(mins, tipos) if t[0] == "D"]
    if iL:
        i = min(iL, key=lambda k: lf[k])
        fila.update(LcrL_mm=L[i], PcrL_Py=lf[i], Pnl_Py=f.dsm_local(lf[i] * Py, Py) / Py)
    if iD:
        j = min(iD, key=lambda k: lf[k])
        fila.update(LcrD_mm=L[j], PcrD_Py=lf[j], Pnd_Py=f.dsm_dist(lf[j] * Py, Py) / Py, estado="ok")
    else:
        fila.update(estado="sin_minimo_D")
    return fila, L, lf


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--shard", type=int, default=0)
    ap.add_argument("--nshards", type=int, default=1)
    a = ap.parse_args()
    cat = os.path.join(AQUI, "..", "data", "catalogo_inen1623_G.csv")
    filas = list(csv.DictReader(open(cat, encoding="utf-8")))
    mias = filas[a.shard::a.nshards]
    outdir = os.path.join(AQUI, "..", "results", "f0")
    os.makedirs(outdir, exist_ok=True)
    campos = ["designacion", "h_mm", "b_mm", "c_mm", "e_mm", "R_mm", "A_mm2", "Py_N", "n_minimos",
              "LcrL_mm", "PcrL_Py", "LcrD_mm", "PcrD_Py", "Pnd_Py", "Pnl_Py", "estado", "minimos"]
    out = os.path.join(outdir, f"nominal_shard{a.shard}.csv")
    with open(out, "w", newline="", encoding="utf-8") as fh:
        w = csv.DictWriter(fh, fieldnames=campos)
        w.writeheader()
        for r in mias:
            h, b, c, e, R = (float(r[k]) for k in ("h_mm", "b_mm", "c_mm", "e_mm", "R_mm"))
            fila, *_ = analizar(h, b, c, e, R)
            fila.update({k: r[k] for k in ("designacion", "h_mm", "b_mm", "c_mm", "e_mm", "R_mm")})
            w.writerow({k: (f"{fila[k]:.6g}" if isinstance(fila.get(k), float) else fila.get(k, "")) for k in campos})
            fh.flush()
            print(r["designacion"], fila.get("estado"), fila.get("PcrD_Py"), flush=True)


if __name__ == "__main__":
    main()

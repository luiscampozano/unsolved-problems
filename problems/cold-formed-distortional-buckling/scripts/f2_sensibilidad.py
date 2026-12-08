"""F2: sensibilidad de Pcrd y de la resistencia DSM distorsional Pnd a cada tolerancia de la
NTE INEN 1623:2015, una dimensión a la vez, para los 88 perfiles G del Anexo A.

Uso: python f2_sensibilidad.py --shard i --nshards n  -> results/f2/sens_shard{i}.csv

Variantes (límite de tolerancia, §6.1 de la norma):
  c ±1,5 mm (6.1.6) | b ±1,5 mm (6.1.6) | h ±1,5 mm si h<=125, ±2 mm si mayor (6.1.5)
  e ±5 % (6.1.3; R en mm se mantiene) | R = 1e y 3e (6.1.7)
  ángulo ala-alma ±2° en ambas alas (6.1.10) | ángulo labio-ala ±2° (6.1.10)
Dos definiciones de Pcrd (las dos se guardan):
  PcrD_Lmano: primer modo FSM evaluado en la media onda Lcr de la solución a mano
              (método de la AISI DSM Design Guide, sec. 3.3.2, para modo no nítido;
              validado en validacion/v02_mano.py). Es la definición PRINCIPAL aquí porque es
              continua entre variantes.
  PcrD_min:   mínimo de la curva firma clasificado como D (si existe).
Material: E = 200 000 MPa, nu = 0,3, fy = 250 MPa. Compresión pura, apoyos simples.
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
import mano_distorsional as m  # noqa: E402
from pycufsm.fsm import strip_new  # noqa: E402

E, NU, FY = 200000.0, 0.3, 250.0
CARGA = "P"      # "P" compresión pura; "M" flexión alrededor del eje fuerte (ver f2m_flexion.py)
SALIDA = "f2"


def variantes(h, b, c, e, R):
    th = 1.5 if h <= 125 else 2.0
    tb = 1.5 if e <= 5 else 2.0
    v = [("nominal", {})]
    v += [("c-", {"c": c - tb}), ("c+", {"c": c + tb}), ("b-", {"b": b - tb}), ("b+", {"b": b + tb}),
          ("h-", {"h": h - th}), ("h+", {"h": h + th}), ("e-5%", {"e": 0.95 * e}), ("e+5%", {"e": 1.05 * e}),
          ("R=1e", {"R": 1.0 * e}), ("R=3e", {"R": 3.0 * e}),
          ("ala+2", {"aa": 2.0}), ("ala-2", {"aa": -2.0}), ("labio+2", {"al": 2.0}), ("labio-2", {"al": -2.0})]
    return v


def resolver(nodes, t, L, n_eigs=1):
    sig, curve, shapes, ns, L = strip_new(
        props={"acero": {"E": E, "nu": NU}}, nodes=nodes,
        elements=[{"nodes": "all", "t": t, "mat": "acero"}], lengths=np.atleast_1d(L),
        yield_force={"force": "P" if CARGA == "P" else "Mxx", "direction": "+", "f_y": FY, "restrain": False,
                     "offset": [0, 0]},
        analysis_config={"B_C": "S-S", "n_eigs": n_eigs})
    return np.asarray(L), np.asarray(sig, float), np.asarray(shapes)


def caso(h, b, c, e, R, aa=0.0, al=0.0, n=60):
    nodes = f.nodos_g(h, b, c, e, R, aa, al)
    pr = f.props_pared_delgada(nodes, e)
    if CARGA == "P":
        Py = pr["A"] * FY
        mano = m.distorsional_columna(h - e, b - e, c - e / 2, e, E, NU)
        ref_mano = mano["fcrd"] * pr["A"]
        dsm = f.dsm_dist
    else:  # flexión: Py representa My = Sx * fy (Sx a la fibra extrema de la línea media)
        ymax = max(abs(nodes[:, 1] - pr["yc"])) + e / 2
        Py = pr["Ixx"] / ymax * FY
        mano = m.distorsional_viga(h - e, b - e, c - e / 2, e, E, NU)
        ref_mano = mano["fcrd"] / FY * Py
        dsm = f.dsm_dist_viga
    _, lfh, _ = resolver(nodes, e, np.array([mano["Lcr"]]))
    out = {"A_mm2": pr["A"], "Py_N": Py, "Lcr_mano_mm": mano["Lcr"],
           "PcrD_mano_N": ref_mano, "PcrD_Lmano_N": lfh[0] * Py}
    out["Pnd_Lmano_N"] = dsm(out["PcrD_Lmano_N"], Py)
    L = np.logspace(np.log10(0.2 * min(b, h)), np.log10(30 * h), n)
    L, lf, shapes = resolver(nodes, e, L)
    idx = f.nodos_principales(nodes)
    mins = f.minimos_locales(L, lf)
    tipos = [f.tipo_modo(nodes, shapes[i][0], idx)[0] for i in mins]
    iD = [i for i, tp in zip(mins, tipos) if tp == "D"]
    iL = [i for i, tp in zip(mins, tipos) if tp == "L"]
    out["minimos"] = ";".join(f"{L[i]:.4g}:{lf[i]:.4g}:{tp}" for i, tp in zip(mins, tipos))
    if iD:
        j = min(iD, key=lambda k: lf[k])
        out.update(LcrD_min_mm=L[j], PcrD_min_N=lf[j] * Py, Pnd_min_N=dsm(lf[j] * Py, Py))
    if iL:
        i = min(iL, key=lambda k: lf[k])
        out.update(PcrL_N=lf[i] * Py)
    return out


CAMPOS = ["designacion", "variante", "h_mm", "b_mm", "c_mm", "e_mm", "R_mm", "ang_ala", "ang_labio", "A_mm2", "Py_N",
          "Lcr_mano_mm", "PcrD_mano_N", "PcrD_Lmano_N", "Pnd_Lmano_N", "LcrD_min_mm", "PcrD_min_N", "Pnd_min_N",
          "PcrL_N", "minimos"]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--shard", type=int, default=0)
    ap.add_argument("--nshards", type=int, default=1)
    ap.add_argument("--solo", default=None, help="designación para prueba rápida")
    a = ap.parse_args()
    filas = list(csv.DictReader(open(os.path.join(AQUI, "..", "data", "catalogo_inen1623_G.csv"), encoding="utf-8")))
    if a.solo:
        filas = [r for r in filas if r["designacion"] == a.solo]
    mias = filas[a.shard::a.nshards]
    outdir = os.path.join(AQUI, "..", "results", SALIDA)
    os.makedirs(outdir, exist_ok=True)
    out = os.path.join(outdir, f"sens_shard{a.shard}.csv" if not a.solo else f"prueba_{a.solo}.csv")
    with open(out, "w", newline="", encoding="utf-8") as fh:
        w = csv.DictWriter(fh, fieldnames=CAMPOS)
        w.writeheader()
        for r in mias:
            h, b, c, e, R = (float(r[k]) for k in ("h_mm", "b_mm", "c_mm", "e_mm", "R_mm"))
            for nom, d in variantes(h, b, c, e, R):
                g = dict(h=h, b=b, c=c, e=e, R=R, aa=0.0, al=0.0)
                g.update(d)
                res = caso(g["h"], g["b"], g["c"], g["e"], g["R"], g["aa"], g["al"])
                res.update(designacion=r["designacion"], variante=nom, h_mm=g["h"], b_mm=g["b"], c_mm=g["c"],
                           e_mm=g["e"], R_mm=g["R"], ang_ala=g["aa"], ang_labio=g["al"])
                w.writerow({k: (f"{res[k]:.6g}" if isinstance(res.get(k), float) else res.get(k, "")) for k in CAMPOS})
                fh.flush()
            print(r["designacion"], "listo", flush=True)


if __name__ == "__main__":
    main()

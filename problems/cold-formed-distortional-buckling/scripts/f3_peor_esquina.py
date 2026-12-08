"""F3: peor esquina de la caja de tolerancias NTE INEN 1623 por perfil, y prueba de
superposición lineal.

Para cada perfil G se toma de results/f2 (corrida de Actions) el signo de cada variable que
reduce Pnd (definición principal PcrD_Lmano). Se arma la esquina con todas las variables en su
lado desfavorable y se calcula con el mismo modelo. Se compara con la predicción lineal
(producto de los cocientes individuales).

Uso: python f3_peor_esquina.py --shard i --nshards n  -> results/f3/esquina_shard{i}.csv
"""
import argparse
import csv
import glob
import os
import sys
import warnings

warnings.filterwarnings("ignore")
AQUI = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, AQUI)
sys.path.insert(0, os.path.join(AQUI, "..", "src"))
import f2_sensibilidad as f2mod  # noqa: E402
from f2_sensibilidad import caso, variantes  # noqa: E402

ENTRADA, SALIDA = "f2", "f3"

PARES = [("c-", "c+", "c"), ("b-", "b+", "b"), ("h-", "h+", "h"), ("e-5%", "e+5%", "e"),
         ("R=1e", "R=3e", "R"), ("ala+2", "ala-2", "aa"), ("labio+2", "labio-2", "al")]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--shard", type=int, default=0)
    ap.add_argument("--nshards", type=int, default=1)
    a = ap.parse_args()
    f2 = {}
    for fn in sorted(glob.glob(os.path.join(AQUI, "..", "results", ENTRADA, "actions", "sens_shard*.csv"))):
        for r in csv.DictReader(open(fn, encoding="utf-8")):
            f2.setdefault(r["designacion"], {})[r["variante"]] = r
    cat = list(csv.DictReader(open(os.path.join(AQUI, "..", "data", "catalogo_inen1623_G.csv"), encoding="utf-8")))
    mias = cat[a.shard::a.nshards]
    outdir = os.path.join(AQUI, "..", "results", SALIDA)
    os.makedirs(outdir, exist_ok=True)
    campos = ["designacion", "esquina", "Pnd_nom_N", "Pnd_esq_N", "Pnd_esq_rel", "Pnd_lineal_rel",
              "PcrD_esq_rel", "Py_esq_rel", "minimos_esq"]
    with open(os.path.join(outdir, f"esquina_shard{a.shard}.csv"), "w", newline="", encoding="utf-8") as fh:
        w = csv.DictWriter(fh, fieldnames=campos)
        w.writeheader()
        for r in mias:
            d = f2[r["designacion"]]
            h, b, c, e, R = (float(r[k]) for k in ("h_mm", "b_mm", "c_mm", "e_mm", "R_mm"))
            nom = float(d["nominal"]["Pnd_Lmano_N"])
            vdict = dict(variantes(h, b, c, e, R))
            g = dict(h=h, b=b, c=c, e=e, R=R, aa=0.0, al=0.0)
            elegido, lineal = [], 1.0
            for v1, v2, _ in PARES:
                p1, p2 = float(d[v1]["Pnd_Lmano_N"]), float(d[v2]["Pnd_Lmano_N"])
                peor = v1 if p1 <= p2 else v2
                if min(p1, p2) < nom:
                    g.update(vdict[peor])
                    elegido.append(peor)
                    lineal *= min(p1, p2) / nom
            res = caso(g["h"], g["b"], g["c"], g["e"], g["R"], g["aa"], g["al"])
            nomPcr, nomPy = float(d["nominal"]["PcrD_Lmano_N"]), float(d["nominal"]["Py_N"])
            w.writerow({"designacion": r["designacion"], "esquina": "|".join(elegido),
                        "Pnd_nom_N": f"{nom:.6g}", "Pnd_esq_N": f"{res['Pnd_Lmano_N']:.6g}",
                        "Pnd_esq_rel": f"{res['Pnd_Lmano_N'] / nom:.6g}", "Pnd_lineal_rel": f"{lineal:.6g}",
                        "PcrD_esq_rel": f"{res['PcrD_Lmano_N'] / nomPcr:.6g}",
                        "Py_esq_rel": f"{res['Py_N'] / nomPy:.6g}", "minimos_esq": res["minimos"]})
            fh.flush()
            print(r["designacion"], "listo", flush=True)


if __name__ == "__main__":
    main()

"""Peor esquina con Grado 340 estimada por SUPERPOSICIÓN LINEAL de los efectos individuales de
results/f2_fy340 (el producto de cocientes; con fy = 250 MPa esa estimación tuvo un error de
-1,5 % a +0,5 % frente al cálculo directo, ver F3). Salida: results/f3_fy340/esquina_lineal.csv"""
import csv
import glob
import os

AQUI = os.path.dirname(os.path.abspath(__file__))
PARES = [("c-", "c+"), ("b-", "b+"), ("h-", "h+"), ("e-5%", "e+5%"), ("R=1e", "R=3e"), ("ala+2", "ala-2"),
         ("labio+2", "labio-2")]
d = {}
for fn in sorted(glob.glob(os.path.join(AQUI, "..", "results", "f2_fy340", "actions", "sens_shard*.csv"))):
    for r in csv.DictReader(open(fn, encoding="utf-8")):
        d.setdefault(r["designacion"], {})[r["variante"]] = r
os.makedirs(os.path.join(AQUI, "..", "results", "f3_fy340"), exist_ok=True)
with open(os.path.join(AQUI, "..", "results", "f3_fy340", "esquina_lineal.csv"), "w", newline="") as fh:
    w = csv.writer(fh)
    w.writerow(["designacion", "Pnd_sobre_Py_nom", "Pnd_esq_lineal_rel"])
    for k, v in d.items():
        nom = float(v["nominal"]["Pnd_Lmano_N"])
        prod = 1.0
        for a, b in PARES:
            prod *= min(1.0, min(float(v[a]["Pnd_Lmano_N"]), float(v[b]["Pnd_Lmano_N"])) / nom)
        w.writerow([k, f"{nom / float(v['nominal']['Py_N']):.5g}", f"{prod:.5g}"])

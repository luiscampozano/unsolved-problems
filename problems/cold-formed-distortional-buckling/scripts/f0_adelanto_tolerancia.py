"""Adelanto (NO es la fase F2/F3): efecto de una sola esquina de la caja de tolerancias
INEN 1623 (pestaña -1,5 mm y espesor -5 %) en 4 perfiles G, con el mismo modelo de F0.
Sirve para decidir si vale la pena F2; no es un peor caso demostrado (ángulo, radio y ala no se varían).
Salida: results/f0/adelanto_tolerancia.csv"""
import csv
import os
import sys

AQUI = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, AQUI)
from f0_nominal import analizar  # noqa: E402

CASOS = [("G203x89x20x2", 203, 89, 20, 2, 3), ("G150x50x15x1.8", 150, 50, 15, 1.8, 4.5),
         ("G125x50x15x2", 125, 50, 15, 2, 3), ("G100x50x15x1.8", 100, 50, 15, 1.8, 4.5)]
out = os.path.join(AQUI, "..", "results", "f0", "adelanto_tolerancia.csv")
with open(out, "w", newline="") as fh:
    w = csv.writer(fh)
    w.writerow(["designacion", "caso", "c_mm", "e_mm", "PcrD_N", "Pnd_N", "Pnd_rel_nominal", "minimos"])
    for nom, h, b, c, e, R in CASOS:
        base = None
        for caso, cc, ee in (("nominal", c, e), ("c-1.5mm, e-5%", c - 1.5, 0.95 * e)):
            fila, *_ = analizar(h, b, cc, ee, R)
            PcrD = fila.get("PcrD_Py", float("nan")) * fila["Py_N"]
            Pnd = fila.get("Pnd_Py", float("nan")) * fila["Py_N"]
            base = Pnd if base is None else base
            w.writerow([nom, caso, cc, round(ee, 3), round(PcrD, 1), round(Pnd, 1), round(Pnd / base, 4), fila["minimos"]])
            print(nom, caso, round(Pnd / base, 4), fila["minimos"], flush=True)

"""F5 (exploratorio): variabilidad de Pnd por tolerancias INEN 1623 con Monte Carlo sobre el
modelo LINEAL de F4 (validado por F3: error de superposición entre -1,5 % y +0,5 % en las esquinas).

SUPUESTO CLAVE (no medido): cada dimensión sigue una normal centrada en el nominal y truncada a
la tolerancia INEN, con sigma = tolerancia / k. Se reportan k = 2 (fabricación "floja") y
k = 3 (fabricación "centrada"). Variables independientes. El radio se toma uniforme en [1e, 3e]
alrededor del valor de catálogo (lineal entre R=1e y R=3e). Ángulos: ±2°.
Resultado por perfil: media y coeficiente de variación de Pnd/Pnd_nom, y percentil 5 %.
Comparación de referencia: la AISI S100 usa un factor de fabricación de media 1,00 y CV 0,05.
Salida: results/f5/montecarlo_lineal.csv, con los 88 perfiles. Los resúmenes citados filtran Pnd < Py
(n = 69) en scripts/resumen_estadisticas.py, como pidió la auditoría de Gemini (B6).
"""
import csv
import os

import numpy as np

AQUI = os.path.dirname(os.path.abspath(__file__))
rng = np.random.default_rng(20261208)
N = 200000
sens = list(csv.DictReader(open(os.path.join(AQUI, "..", "results", "f4", "sensibilidades_auditoria.csv"), encoding="utf-8")))
cat = {r["designacion"]: r for r in csv.DictReader(open(os.path.join(AQUI, "..", "data", "catalogo_inen1623_G.csv"), encoding="utf-8"))}


def tnorm(tol, k, n):
    x = rng.normal(0, tol / k, n)
    while True:
        malo = np.abs(x) > tol
        if not malo.any():
            return x
        x[malo] = rng.normal(0, tol / k, malo.sum())


os.makedirs(os.path.join(AQUI, "..", "results", "f5"), exist_ok=True)
out = os.path.join(AQUI, "..", "results", "f5", "montecarlo_lineal.csv")
with open(out, "w", newline="", encoding="utf-8") as fh:
    w = csv.writer(fh)
    w.writerow(["designacion", "Pnd_sobre_Py", "k", "media", "cv", "p05", "p01"])
    for s in sens:
        c = cat[s["designacion"]]
        h, e, R = float(c["h_mm"]), float(c["e_mm"]), float(c["R_mm"])
        th = 1.5 if h <= 125 else 2.0
        tb = 1.5 if e <= 5 else 2.0
        for k in (2, 3):
            dc, db, dh = tnorm(tb, k, N), tnorm(tb, k, N), tnorm(th, k, N)
            de = tnorm(5.0, k, N)  # en %
            da, dl = tnorm(2.0, k, N), tnorm(2.0, k, N)
            Ru = rng.uniform(1.0 * e, 3.0 * e, N)
            dR = float(s["dR_1e_a_3e"]) * (Ru - R) / (2.0 * e)
            rel = (1 + float(s["s_c_por_mm"]) * dc + float(s["s_b_por_mm"]) * db + float(s["s_h_por_mm"]) * dh
                   + float(s["s_e_por_1pct"]) * de + float(s["s_ala_por_grado"]) * da
                   + float(s["s_labio_por_grado"]) * dl + dR)
            w.writerow([s["designacion"], s["Pnd_sobre_Py"], k, f"{rel.mean():.5f}", f"{rel.std() / rel.mean():.5f}",
                        f"{np.percentile(rel, 5):.5f}", f"{np.percentile(rel, 1):.5f}"])
print("escrito", out)

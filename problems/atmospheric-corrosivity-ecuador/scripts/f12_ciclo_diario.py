"""F12: ciclo diario de la HR, ERA5 frente a estaciones NOAA ISD, año 2020.
Para entender por qué ERA5 da más horas mojadas en algunos sitios (F7, F8b): se
promedia la HR por hora local (UTC-5) en la estación y en la celda ERA5, solo en
las horas con observación.
Estaciones: Guayaquil (842030), Salinas (842000), Manta (841170), Quito Tababela
(840725), Cuenca (842390), Latacunga (841230).
Salidas: results/f12/ciclo_diario_2020.csv, results/f12/ciclo_diario_2020.png
"""
import sys, os, gzip
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "src"))
import numpy as np
import pandas as pd
from era5_ncar import leer_mes, LAT, LON
from iso9223 import rh_magnus
from geo import celda

AQUI = os.path.dirname(__file__)
inv = np.load(os.path.join(AQUI, "..", "data", "era5_invariantes.npz"))
est = pd.read_csv(os.path.join(AQUI, "..", "data", "isd", "estaciones_ec.csv"), dtype={"USAF": str, "WBAN": str})
SEL = {"842030": "Guayaquil", "842000": "Salinas", "841170": "Manta", "840725": "Quito (Tababela)",
       "842390": "Cuenca", "841230": "Latacunga"}
Y = 2020
obs, cel = {}, {}
for u, nom in SEL.items():
    s = est[est.USAF == u].iloc[0]
    with gzip.open(os.path.join(AQUI, "..", "data", "isd", f"{u}-{s.WBAN}-{Y}.gz"), "rt") as fh:
        x = pd.read_csv(fh, sep=r"\s+", header=None, usecols=range(6), names=["y", "m", "d", "h", "T", "Td"])
    x = x[(x["T"] != -9999) & (x["Td"] != -9999)].copy()
    x["rh"] = np.minimum(rh_magnus(x["T"] / 10 + 273.15, x["Td"] / 10 + 273.15), 100)
    obs[nom] = x
    cel[nom] = celda(s.LAT, s.LON, LAT, LON, inv["lsm"])
filas = []
for m in range(1, 13):
    T = leer_mes("2t", Y, m); Td = leer_mes("2d", Y, m)
    RH = np.minimum(rh_magnus(T, Td), 100)
    for nom, x in obs.items():
        xm = x[x.m == m]
        t = ((xm.d.values - 1) * 24 + xm.h.values).astype(int)
        ok = t < RH.shape[0]
        i, j = cel[nom]
        for h, ro, re in zip(xm.h.values[ok], xm.rh.values[ok], RH[t[ok], i, j]):
            filas.append((nom, m, (h - 5) % 24, ro, re))
    print("mes", m, flush=True)
d = pd.DataFrame(filas, columns=["sitio", "mes", "hora_local", "hr_isd", "hr_era5"])
c = d.groupby(["sitio", "hora_local"]).agg(n=("hr_isd", "size"), hr_isd=("hr_isd", "mean"), hr_era5=("hr_era5", "mean"),
                                           moj_isd=("hr_isd", lambda s: (s > 80).mean()), moj_era5=("hr_era5", lambda s: (s > 80).mean())).reset_index()
os.makedirs(os.path.join(AQUI, "..", "results", "f12"), exist_ok=True)
c.to_csv(os.path.join(AQUI, "..", "results", "f12", "ciclo_diario_2020.csv"), index=False, float_format="%.4g")
pd.set_option("display.width", 200)
r = c.groupby("sitio").apply(lambda g: pd.Series(dict(
    sesgo_noche_0_6=(g[g.hora_local.isin(range(0, 7))].hr_era5 - g[g.hora_local.isin(range(0, 7))].hr_isd).mean(),
    sesgo_dia_11_16=(g[g.hora_local.isin(range(11, 17))].hr_era5 - g[g.hora_local.isin(range(11, 17))].hr_isd).mean(),
    amplitud_isd=g.hr_isd.max() - g.hr_isd.min(), amplitud_era5=g.hr_era5.max() - g.hr_era5.min())))
print(r.round(1).to_string())
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
fig, axs = plt.subplots(2, 3, figsize=(11, 6), sharex=True, sharey=True)
for ax, nom in zip(axs.ravel(), SEL.values()):
    g = c[(c.sitio == nom) & (c.n >= 30)]
    ax.plot(g.hora_local, g.hr_isd, "-o", ms=3, color="#1f4e8c", label="estación (ISD)")
    ax.plot(g.hora_local, g.hr_era5, "-s", ms=3, color="#c0582b", label="ERA5 0,25°")
    ax.axhline(80, color="#999999", lw=0.7, ls="--")
    ax.set_title(nom, fontsize=9); ax.set_ylim(40, 100); ax.set_xticks(range(0, 24, 3))
axs[0, 0].legend(fontsize=7)
for ax in axs[1]:
    ax.set_xlabel("hora local")
for ax in axs[:, 0]:
    ax.set_ylabel("HR media (%)")
fig.suptitle("Ciclo diario de la humedad relativa, 2020 (línea punteada: 80 %, umbral de humectación ISO 9223)", fontsize=9)
fig.savefig(os.path.join(AQUI, "..", "results", "f12", "ciclo_diario_2020.png"), dpi=150, bbox_inches="tight")

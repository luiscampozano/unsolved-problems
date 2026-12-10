"""F5b — ¿Dónde el sol y el viento complementan mejor a la hidro amazónica?
(Parte "en qué zonas" de la pregunta 3; NO dimensiona MW todavía: eso espera
a que el gemelo F2 pase su puerta.)

Índice hidro amazónico mensual (SUPUESTO de ponderación, declarado):
  A_t = Σ w_i · Q_i,t / Q̄_i  con w ∝ potencia instalada aguas abajo de cada toma:
  Paute natural 1.757 MW (Mazar + Molino + Sopladora), Coca Codo 1.500 MW,
  Agoyán 386 MW (Agoyán + San Francisco). Si falta una central en un mes,
  se re-normalizan los pesos con las presentes.
Para cada celda NASA POWER dentro del Ecuador continental:
  r_clim   correlación entre la climatología mensual (12 valores, 2012–2024) del
           recurso y la del índice A. Negativa = el recurso es mayor justo en los
           meses en que la hidro amazónica es menor (complemento estacional).
  r_anom   correlación de anomalías mensuales 2012–2024. Negativa = en los meses
           más secos de lo normal hay más recurso de lo normal (complemento en años malos).
  anom_2024_sondic  anomalía del recurso en sep–dic 2024 (la crisis), en % del normal.
Recurso: solar = irradiación global horizontal; eólico = (velocidad a 50 m)³
como indicador de potencia (aproximación: cubo de la media mensual).
Salidas: results/f5b_celdas.csv, results/fig03_mapa_complementariedad.png
"""
import json
from pathlib import Path
import numpy as np, pandas as pd
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.path import Path as MPath

BASE = Path(__file__).resolve().parents[1]
R = BASE / "results"
q = pd.read_csv(R / "caudal_mensual_maestra.csv")
W = {"Paute natural": 1757, "Coca Codo Sinclair": 1500, "Agoyán": 386}
qq = q[q.central.isin(W)].copy()
qq["rel"] = qq.q_m3s / qq.groupby("central").q_m3s.transform("mean")
qq["w"] = qq.central.map(W)
A = qq.groupby(["anio", "mes"]).apply(lambda g: (g.rel * g.w).sum() / g.w.sum(), include_groups=False).rename("A")
A = A.loc[2012:2024]

pw = pd.read_csv(R / "power_mensual.csv")
pw = pw[pw.anio.between(2012, 2024)].copy()
pw.loc[pw.parametro == "WS50M", "valor"] = pw.loc[pw.parametro == "WS50M", "valor"] ** 3
geo = json.load(open(BASE / "data/ecuador_ne50m.geojson"))["features"][0]["geometry"]
anillos = [np.array(p[0]) for p in geo["coordinates"]]
continental = max(anillos, key=len)
dentro = lambda lon, lat: MPath(continental).contains_point((lon, lat))

Ac = A.groupby(level="mes").mean()
Aa = A - A.groupby(level="mes").transform("mean")
filas = []
for (par, lat, lon), g in pw.groupby(["parametro", "lat", "lon"]):
    if not dentro(lon, lat):
        continue
    s = g.set_index(["anio", "mes"]).valor
    clim = s.groupby(level="mes").mean()
    an = (s - s.groupby(level="mes").transform("mean"))
    j = pd.concat([an.rename("x"), Aa.rename("a")], axis=1).dropna()
    sd = s[(s.index.get_level_values(0) == 2024) & (s.index.get_level_values(1) >= 9)]
    a24 = 100 * (sd.values / clim.loc[sd.index.get_level_values(1)].values - 1).mean() if len(sd) == 4 else np.nan
    filas.append(dict(recurso="solar" if par.startswith("ALL") else "eolico", lat=lat, lon=lon,
                      media=s.mean(), r_clim=np.corrcoef(clim, Ac)[0, 1],
                      r_anom=np.corrcoef(j.x, j.a)[0, 1], anom_2024_sondic=a24))
df = pd.DataFrame(filas)
df.to_csv(R / "f5b_celdas.csv", index=False, float_format="%.3f")

fig, axs = plt.subplots(2, 3, figsize=(13, 8.2))
cm = plt.get_cmap("RdBu")   # azul = negativo = complementa (divergente, centro neutro)
for i, rec in enumerate(["solar", "eolico"]):
    d = df[df.recurso == rec]
    for j, (k, tit, lim) in enumerate([("r_clim", "r estacional con la hidro amazónica", 1),
                                        ("r_anom", "r de anomalías 2012–2024", 0.5),
                                        ("anom_2024_sondic", "anomalía sep–dic 2024 (%)", None)]):
        ax = axs[i, j]
        ax.plot(continental[:, 0], continental[:, 1], color="#3d3d3d", lw=0.8)
        if lim is None:
            lim = max(5, np.nanmax(np.abs(d[k])))
            sc = ax.scatter(d.lon, d.lat, c=d[k], cmap="RdBu_r", vmin=-lim, vmax=lim, s=110 if rec == "solar" else 45, marker="s")
        else:
            sc = ax.scatter(d.lon, d.lat, c=d[k], cmap="RdBu", vmin=-lim, vmax=lim, s=110 if rec == "solar" else 45, marker="s")
        plt.colorbar(sc, ax=ax, shrink=0.8)
        ax.set_title(f"{'Solar (irradiación)' if rec == 'solar' else 'Eólico (v50³)'}: {tit}", fontsize=9)
        ax.set_aspect("equal"); ax.tick_params(labelsize=7)
fig.suptitle("¿Dónde complementan el sol y el viento a la hidro amazónica? Mapas de r: rojo = complementa (r < 0). Mapa 2024: rojo = más recurso que lo normal",
             fontsize=10)
fig.text(0.01, 0.01, "NASA POWER 2012–2024; índice hidro = Paute+Coca Codo+Agoyán ponderado por MW (supuesto). "
         "Script: scripts/f5b_mapa_complementariedad.py", fontsize=7, color="#9c9c9c")
fig.tight_layout(rect=(0, 0.02, 1, 0.96))
fig.savefig(R / "fig03_mapa_complementariedad.png", dpi=140)
for rec in ["solar", "eolico"]:
    d = df[df.recurso == rec]
    print(rec, "celdas:", len(d), "| r_clim mediana", round(d.r_clim.median(), 2), "min", round(d.r_clim.min(), 2),
          "| r_anom mediana", round(d.r_anom.median(), 2), "| anom sep-dic 2024 mediana %", round(d.anom_2024_sondic.median(), 1))
    print(d.nsmallest(5, "r_clim")[["lat", "lon", "media", "r_clim", "r_anom", "anom_2024_sondic"]].round(2).to_string(index=False))

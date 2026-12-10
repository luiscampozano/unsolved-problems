"""F8b (pre-registrado en el diario): capacidad solar / eólica / firme para cubrir
el déficit mensual del Complejo Paute (flota actual, gemelo F8a-2) con una meta
de confiabilidad. Salidas: results/f8b_por_celda.csv, results/f8b_resumen.csv,
results/fig06_mw_por_zona.png
"""
from pathlib import Path
import json
import numpy as np, pandas as pd
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.path import Path as MPath

BASE = Path(__file__).resolve().parents[1]
R = BASE / "results"
H = pd.read_csv(R / "f8a_paute_flota_actual_mensual.csv").set_index(["anio", "mes"]).gwh_flota_actual
H = H.loc[2011:2025]
normal = H.groupby(level="mes").median()
deficit = (normal.reindex(H.index.get_level_values("mes")).values - H.values).clip(min=0)
deficit = pd.Series(deficit, index=H.index)                       # GWh
horas = pd.Series([24 * pd.Period(f"{a}-{m:02d}").days_in_month for a, m in H.index], index=H.index)

pw = pd.read_csv(R / "power_mensual.csv")
geo = json.load(open(BASE / "data/ecuador_ne50m.geojson"))["features"][0]["geometry"]
cont = MPath(max([np.array(p[0]) for p in geo["coordinates"]], key=len))


def cf_solar(ghi):                     # kWh/m²/día → factor de planta
    return ghi * 0.80 / 24


V = np.linspace(0, 30, 301)
P = np.clip((V ** 3 - 3 ** 3) / (12 ** 3 - 3 ** 3), 0, 1); P[V >= 25] = 0; P[V < 3] = 0


def cf_eolico(v50):                    # Rayleigh con media v100; curva genérica; −15 %
    v = v50 * (100 / 50) ** (1 / 7)
    f = (np.pi * V / (2 * v ** 2)) * np.exp(-np.pi * V ** 2 / (4 * v ** 2))
    return 0.85 * np.trapezoid(P * f, V)


def capacidad(cf, meta):               # MW mínimos para cubrir ≥ meta de los meses
    need = deficit / (cf * horas) * 1000          # MW necesarios en cada mes
    need = need.replace([np.inf], np.nan).fillna(0)
    return float(np.quantile(need, meta))


filas = []
for (par, lat, lon), g in pw.groupby(["parametro", "lat", "lon"]):
    if not cont.contains_point((lon, lat)):
        continue
    s = g.set_index(["anio", "mes"]).valor
    clim = s.groupby(level="mes").mean()
    s = s.reindex(H.index)
    s = s.fillna(pd.Series(clim.reindex(H.index.get_level_values("mes")).values, index=H.index))
    cf = s.apply(cf_solar) if par.startswith("ALL") else s.apply(cf_eolico)
    filas.append(dict(recurso="solar" if par.startswith("ALL") else "eólico", lat=lat, lon=lon,
                      cf_medio=cf.mean(), cf_sep_dic_2024=cf.loc[2024].loc[9:12].mean() if 2024 in cf.index else np.nan,
                      mw_p90=capacidad(cf, 0.90), mw_p95=capacidad(cf, 0.95)))
cel = pd.DataFrame(filas); cel.to_csv(R / "f8b_por_celda.csv", index=False, float_format="%.3f")
firme = {m: capacidad(pd.Series(0.90, index=H.index), m) for m in (0.90, 0.95)}

ref = {"Loja/Villonaco": (-4.0, -79.25), "Manabí costa": (-1.0, -80.6), "Azuay–Cañar": (-2.5, -79.0)}
res = []
for rec in ["solar", "eólico"]:
    c = cel[cel.recurso == rec]
    best = c.loc[c.mw_p90.idxmin()]
    res.append((rec, "mejor celda", best.lat, best.lon, best.cf_medio, best.mw_p90, best.mw_p95))
    res.append((rec, "mediana del país", np.nan, np.nan, c.cf_medio.median(), c.mw_p90.median(), c.mw_p95.median()))
    for nom, (la, lo) in ref.items():
        k = ((c.lat - la) ** 2 + (c.lon - lo) ** 2).idxmin()
        r = c.loc[k]; res.append((rec, nom, r.lat, r.lon, r.cf_medio, r.mw_p90, r.mw_p95))
res.append(("firme (CF 0,90)", "—", np.nan, np.nan, 0.90, firme[0.90], firme[0.95]))
res = pd.DataFrame(res, columns=["recurso", "zona", "lat", "lon", "cf_medio", "MW_meta_90pct", "MW_meta_95pct"])

# 2024: cuánto del déficit cubren 500 MW solar + 500 MW eólico en las mejores celdas
d24 = deficit.loc[2024]
bs = cel[cel.recurso == "solar"].loc[cel[cel.recurso == "solar"].mw_p90.idxmin()]
bw = cel[cel.recurso == "eólico"].loc[cel[cel.recurso == "eólico"].mw_p90.idxmin()]
def cfm(rec, row):
    s = pw[(pw.parametro == ("ALLSKY_SFC_SW_DWN" if rec == "solar" else "WS50M")) & (pw.lat == row.lat) & (pw.lon == row.lon) & (pw.anio == 2024)].set_index("mes").valor
    return s.apply(cf_solar) if rec == "solar" else s.apply(cf_eolico)
gen = (500 * cfm("solar", bs) + 500 * cfm("eólico", bw)) * horas.loc[2024] / 1000
cub = np.minimum(gen, d24).sum() / d24.sum()
res.to_csv(R / "f8b_resumen.csv", index=False, float_format="%.3f")
pd.set_option("display.width", 200)
print(res.round(2).to_string(index=False))
print(f"\nDéficit 2024 del complejo (flota actual, frente al normal): {d24.sum():.0f} GWh; meses con déficit: {(d24 > 0).sum()}")
print(f"500 MW solar + 500 MW eólico (mejores celdas) cubren {100*cub:.0f} % de ese déficit")
print("Déficit anual por año (GWh):", deficit.groupby(level=0).sum().round(0).to_dict())

fig, axs = plt.subplots(1, 2, figsize=(11, 5))
for ax, rec in zip(axs, ["solar", "eólico"]):
    c = cel[cel.recurso == rec]
    ax.plot(*np.array(cont.vertices).T, color="#3d3d3d", lw=0.8)
    from matplotlib.colors import LogNorm
    sc = ax.scatter(c.lon, c.lat, c=c.mw_p90.clip(upper=1e5), cmap="viridis", s=110 if rec == "solar" else 45, marker="s",
                    norm=LogNorm(vmin=c.mw_p90.min(), vmax=min(c.mw_p90.max(), 1e5)))
    plt.colorbar(sc, ax=ax, shrink=0.8, label="MW para cubrir el déficit en ≥ 90 % de los meses")
    ax.set_title(f"{rec.capitalize()}: MW necesarios (más oscuro = menos MW; escala log)" +
                 ("\nNASA POWER subestima el viento andino: solo la costa es creíble" if rec == "eólico" else ""), fontsize=9)
    ax.set_aspect("equal"); ax.tick_params(labelsize=7)
fig.suptitle("Complejo Paute (flota actual, 2011–2025): capacidad complementaria por zona — NASA POWER, supuestos en el diario", fontsize=9)
fig.tight_layout(rect=(0, 0, 1, 0.95)); fig.savefig(R / "fig06_mw_por_zona.png", dpi=140)

# ---- Sensibilidad (declarada en el diario tras detectar que NASA POWER falla en el viento andino):
# perfiles horarios del "mejor sitio" de Ecuador de los insumos de Sterl 2026 (MSR: GSA/GWA + ERA5), 2011–2024
def perfil_msr(archivo, hoja):
    x = pd.read_excel(BASE / f"data/raw/zenodo_revub/{archivo}", sheet_name=hoja, header=None).to_numpy(float)
    filas = []
    for c in range(x.shape[1]):
        anio = 2011 + c
        idx = pd.date_range(f"{anio}-01-01", periods=8784, freq="h")
        s = pd.Series(x[:, c], index=idx)
        s = s[s.index.year == anio]
        for m, v in s.groupby(s.index.month).mean().items():
            filas.append((anio, m, v))
    cf = pd.DataFrame(filas, columns=["anio", "mes", "cf"]).set_index(["anio", "mes"]).cf
    clim = cf.groupby(level="mes").mean()
    cf = cf.reindex(H.index)
    return cf.fillna(pd.Series(clim.reindex(H.index.get_level_values("mes")).values, index=H.index))


sens = []
for nom, (arch, hoja) in {"solar MSR (mejor sitio)": ("data_CF_solar.xlsx", "Ecuador solar"),
                          "eólico MSR (mejor sitio)": ("data_CF_wind.xlsx", "Ecuador wind")}.items():
    cf = perfil_msr(arch, hoja)
    sens.append((nom, cf.mean(), capacidad(cf, 0.90), capacidad(cf, 0.95),
                 float(np.minimum(500 * cf.loc[2024] * horas.loc[2024] / 1000, d24).sum() / d24.sum())))
    if nom.startswith("solar"):
        cf_s = cf
    else:
        cf_w = cf
# mezcla 50/50 solar+eólico MSR
mix = 0.5 * cf_s + 0.5 * cf_w
sens.append(("mezcla 50 % solar + 50 % eólico MSR", mix.mean(), capacidad(mix, 0.90), capacidad(mix, 0.95),
             float(np.minimum(1000 * mix.loc[2024] * horas.loc[2024] / 1000, d24).sum() / d24.sum())))
sens = pd.DataFrame(sens, columns=["recurso", "cf_medio", "MW_meta_90pct", "MW_meta_95pct", "cubre_2024_con_500MW_(mezcla:1000MW)"])
sens.to_csv(R / "f8b_sensibilidad_msr.csv", index=False, float_format="%.3f")
print("\nSensibilidad MSR:\n", sens.round(2).to_string(index=False))

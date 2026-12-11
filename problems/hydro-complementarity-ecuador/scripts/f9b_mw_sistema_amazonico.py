"""F9b (pre-registrado, diario sesión 3, con la decisión declarada para Coca):
MW de generación firme, solar, eólica o mezcla para cubrir el déficit mensual del
SISTEMA AMAZÓNICO = Complejo Paute (gemelo F8a-2) + Coca Codo (potencial hidrológico)
+ Agoyán (gemelo F9a-1), frente a la mediana de cada mes calendario, 2017–2025.
Coca Codo, dos juegos de supuestos (acotan el resultado):
  "observado": 4,5838 GWh por 1000 m³/s·h con tope 145 m³/s (F9a-2)
  "diseño":    1.500 MW / 222 m³/s = 6,757 MW por m³/s con tope 222 m³/s
Capacidad: firme CF 0,90; solar y eólica con perfiles MSR "mejor sitio" de Sterl 2026
(Zenodo 10.5281/zenodo.18268875); solar NASA POWER mejor celda como contraste.
Salidas: results/f9b_deficit_mensual.csv, results/f9b_resumen.csv, results/fig07_deficit_amazonico.png
"""
import json
from pathlib import Path
import numpy as np, pandas as pd
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

BASE = Path(__file__).resolve().parents[1]
R = BASE / "results"; RAW = BASE / "data/raw/celec"
A0, A1 = 2017, 2025


def serie(patron):
    f = []
    for p in sorted(RAW.glob(patron)):
        for it in json.loads(p.read_text()).get("items", []):
            if it.get("valueedit") is not None:
                f.append(((pd.Timestamp(it["loctimestamp"]) - pd.Timedelta(hours=5)).tz_localize(None).normalize(),
                          float(it["valueedit"])))
    return pd.DataFrame(f, columns=["fecha", "v"]).drop_duplicates("fecha").set_index("fecha").v.sort_index()


q = serie("dia_100037_*.json").clip(lower=0)
nq = q.groupby([q.index.year, q.index.month]).size()
coca = {}
for nom, k, qc in [("obs", 4.5838, 145), ("dis", 1500 / 222, 222)]:
    coca[nom] = (k * q.clip(upper=qc) * 24 / 1000).groupby([q.index.year, q.index.month]).sum()[nq >= 28]
paute = pd.read_csv(R / "f8a_paute_flota_actual_mensual.csv").set_index(["anio", "mes"]).gwh_flota_actual
g9 = pd.read_csv(R / "f9a_gemelos_mensual.csv")
ago = g9[g9.central == "Agoyán"].set_index(["anio", "mes"]).gwh_gemelo
idx = pd.MultiIndex.from_product([range(A0, A1 + 1), range(1, 13)], names=["anio", "mes"])
D = pd.DataFrame({"paute": paute.reindex(idx), "agoyan": ago.reindex(idx),
                  "coca_obs": coca["obs"].reindex(idx), "coca_dis": coca["dis"].reindex(idx)})
falt = D[D.isna().any(axis=1)]
if len(falt):
    print("meses con datos faltantes (se rellenan con la mediana del mes):", list(falt.index))
D = D.fillna(D.groupby(level="mes").transform("median"))
for c in list(D.columns):
    D[f"def_{c}"] = (D[c].groupby(level="mes").transform("median") - D[c]).clip(lower=0)
horas = pd.Series([24 * pd.Period(f"{a}-{m:02d}").days_in_month for a, m in idx], index=idx)
out = {}
for v in ["obs", "dis"]:
    # el déficit del sistema se calcula sobre la SUMA (un mes bueno de una central compensa a otra)
    tot = D.paute + D.agoyan + D[f"coca_{v}"]
    out[v] = (tot.groupby(level="mes").transform("median") - tot).clip(lower=0)
    D[f"def_sistema_{v}"] = out[v]
D.to_csv(R / "f9b_deficit_mensual.csv", float_format="%.2f")


def capacidad(deficit, cf, meta):
    need = (deficit / (cf * horas) * 1000).replace([np.inf], np.nan).fillna(0)
    return float(np.quantile(need, meta))


def perfil_msr(archivo, hoja):
    x = pd.read_excel(BASE / f"data/raw/zenodo_revub/{archivo}", sheet_name=hoja, header=None).to_numpy(float)
    filas = []
    for c in range(x.shape[1]):
        anio = 2011 + c
        s = pd.Series(x[:, c], index=pd.date_range(f"{anio}-01-01", periods=8784, freq="h"))
        s = s[s.index.year == anio]
        filas += [(anio, m, val) for m, val in s.groupby(s.index.month).mean().items()]
    cf = pd.DataFrame(filas, columns=["anio", "mes", "cf"]).set_index(["anio", "mes"]).cf
    clim = cf.groupby(level="mes").mean()
    return cf.reindex(idx).fillna(pd.Series(clim.reindex(idx.get_level_values("mes")).values, index=idx))


cf_s = perfil_msr("data_CF_solar.xlsx", "Ecuador solar")
cf_w = perfil_msr("data_CF_wind.xlsx", "Ecuador wind")
cel = pd.read_csv(R / "f8b_por_celda.csv"); bs = cel[cel.recurso == "solar"].sort_values("mw_p90").iloc[0]
pw = pd.read_csv(R / "power_mensual.csv")
s = pw[(pw.parametro == "ALLSKY_SFC_SW_DWN") & (pw.lat == bs.lat) & (pw.lon == bs.lon)].set_index(["anio", "mes"]).valor
cf_np = (s * 0.80 / 24).reindex(idx)
cf_np = cf_np.fillna(pd.Series(cf_np.groupby(level="mes").mean().reindex(idx.get_level_values("mes")).values, index=idx))
recs = {"firme (CF 0,90)": pd.Series(0.90, index=idx), "solar MSR mejor sitio": cf_s, "eólico MSR mejor sitio": cf_w,
        "mezcla 50/50 MSR": 0.5 * cf_s + 0.5 * cf_w, "solar NASA POWER mejor celda": cf_np}
filas = []
for v, dfc in out.items():
    d24 = dfc.loc[2024]
    for nom, cf in recs.items():
        fila = dict(coca=v, recurso=nom, cf_medio=cf.mean(), MW_90=capacidad(dfc, cf, 0.90), MW_95=capacidad(dfc, cf, 0.95))
        for mw in (1000, 2000):
            fila[f"cubre_2024_{mw}MW"] = float(np.minimum(mw * cf.loc[2024] * horas.loc[2024] / 1000, d24).sum() / d24.sum())
        filas.append(fila)
res = pd.DataFrame(filas); res.to_csv(R / "f9b_resumen.csv", index=False, float_format="%.3f")
pd.set_option("display.width", 220)
print(res.round(2).to_string(index=False))
for v in out:
    print(f"\nCoca '{v}': déficit anual del sistema (GWh):", out[v].groupby(level=0).sum().round(0).to_dict())
cols = ["def_paute", "def_coca_obs", "def_coca_dis", "def_agoyan"]
print("\nDéficit por central sumado en el año (cada una frente a su propia mediana), GWh:")
print(D[cols].groupby(level=0).sum().round(0).to_string())

fig, ax = plt.subplots(figsize=(10, 4.2))
x = np.arange(len(idx)); lab = [f"{a}" if m == 1 else "" for a, m in idx]
b1 = D.def_paute.values; b2 = D.def_coca_obs.values; b3 = D.def_agoyan.values
ax.bar(x, b1, color="#2a6f97", width=0.8, label="Complejo Paute (gemelo)")
ax.bar(x, b2, bottom=b1, color="#e09f3e", width=0.8, label="Coca Codo (potencial, supuesto 'observado')")
ax.bar(x, b3, bottom=b1 + b2, color="#7a9e7e", width=0.8, label="Agoyán (gemelo)")
ax.set_xticks(x); ax.set_xticklabels(lab, fontsize=8); ax.set_ylabel("GWh por mes")
ax.set_title("Déficit mensual de las centrales amazónicas frente a un mes normal (mediana 2017–2025)", fontsize=10)
ax.legend(fontsize=8, frameon=False); ax.spines[["top", "right"]].set_visible(False); ax.grid(axis="y", color="#ddd", lw=0.6)
fig.tight_layout(); fig.savefig(R / "fig07_deficit_amazonico.png", dpi=140)

"""F6b — Energía DIARIA por central de CELEC Sur (F6a): Mazar, Paute-Molino,
Sopladora, Minas San Francisco y total CELEC Sur. Unidad del servicio: MWh/día
(se verifica contra la energía anual de CENACE, validación v03).
Salidas: results/celec_energia_diaria.csv (central, fecha, mwh)
         results/celec_energia_mensual.csv (central, anio, mes, gwh, dias)
         validacion/v03_celec_vs_cenace.csv
"""
import json, re
from pathlib import Path
import pandas as pd

BASE = Path(__file__).resolve().parents[1]
RAW = BASE / "data/raw/celec_sur"
NOM = {"maz": "Mazar", "mol": "Paute", "sop": "Sopladora", "msf": "Minas San Francisco", "csr": "Total CELEC Sur"}
filas = []
for f in sorted(RAW.glob("ener_*.json")):
    cen = f.name.split("_")[1]
    for it in json.loads(f.read_text()).get("items", []):
        # la marca de tiempo 05:00Z es la medianoche de Ecuador (UTC−5)
        fecha = (pd.Timestamp(it["loctimestamp"]) - pd.Timedelta(hours=5)).date()
        filas.append((NOM[cen], fecha, it.get("valueedit")))
d = pd.DataFrame(filas, columns=["central", "fecha", "mwh"]).dropna().drop_duplicates(["central", "fecha"])
d["fecha"] = pd.to_datetime(d.fecha)
d.sort_values(["central", "fecha"]).to_csv(BASE / "results/celec_energia_diaria.csv", index=False)
m = d.assign(anio=d.fecha.dt.year, mes=d.fecha.dt.month).groupby(["central", "anio", "mes"]).agg(
    gwh=("mwh", lambda x: x.sum() / 1000), dias=("mwh", "size")).reset_index()
m.to_csv(BASE / "results/celec_energia_mensual.csv", index=False, float_format="%.3f")
an = m[m.dias >= 28].groupby(["central", "anio"]).agg(gwh=("gwh", "sum"), meses=("mes", "size")).reset_index()
an = an[an.meses == 12]
ce = pd.read_csv(BASE / "results/cenace_energia_anual.csv")[["central", "anio", "gwh"]]
v = an.merge(ce, on=["central", "anio"], suffixes=("_celec", "_cenace"))
v["dif_pct"] = 100 * (v.gwh_celec / v.gwh_cenace - 1)
v.to_csv(BASE / "validacion/v03_celec_vs_cenace.csv", index=False, float_format="%.2f")
print(an.pivot(index="central", columns="anio", values="gwh").round(0).to_string())
print(v.round(1).to_string(index=False))

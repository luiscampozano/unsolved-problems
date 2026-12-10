"""F6c — Balance de agua del Complejo Paute con datos diarios de CELEC Sur.
Prueba directa de la hipótesis "el caudal publicado del Paute quedó bajo en
2022–2024" (diario, sesión 2).

Pasos:
  1. Promedios mensuales de cada punto CELEC (dia_<mrid>_*.json).
  2. v04: caudal afluente Mazar de CELEC (30538) frente a "Mazar" de CENACE:
     si coinciden, ambos publican la misma medición (no son testigos independientes).
  3. Relación energía–caudal: energía de Paute-Molino (CELEC) / caudal del punto
     24811. Si 24811 es el turbinado de Molino, el cociente (≈ ρ·g·H·η) debe ser
     estable año a año. Lo mismo para Sopladora (90537).
  4. Balance anual: Σ agua turbinada por Molino (24811, si se confirma en 3)
     frente a Σ afluente natural publicado (Paute natural de CENACE) − ΔV de
     Mazar y Amaluza (cotas CELEC diarias + curvas de Sterl 2026).
     Si el turbinado supera de forma sistemática al afluente disponible en
     2022–2024 (y no antes), la hipótesis gana; si no, cae.
Salidas: results/celec_puntos_mensual.csv, validacion/v04_*.csv, results/f6c_balance_anual.csv
"""
import json
from pathlib import Path
import numpy as np, pandas as pd

BASE = Path(__file__).resolve().parents[1]
RAW = BASE / "data/raw/celec_sur"
R = BASE / "results"
filas = []
for f in sorted(RAW.glob("dia_*.json")):
    _, mrid, y, m = f.stem.split("_")
    for it in json.loads(f.read_text()).get("items", []):
        if it.get("valueedit") is None:
            continue
        fecha = (pd.Timestamp(it["loctimestamp"]) - pd.Timedelta(hours=5)).date()
        filas.append((int(mrid), fecha, float(it["valueedit"])))
for f in sorted(RAW.glob("cuenca_dia_*.json")):
    for it in json.loads(f.read_text()).get("items", []):
        if it.get("valueedit") is not None:
            filas.append((0, (pd.Timestamp(it["loctimestamp"]) - pd.Timedelta(hours=5)).date(), float(it["valueedit"])))
d = pd.DataFrame(filas, columns=["mrid", "fecha", "valor"]).drop_duplicates(["mrid", "fecha"])
d["fecha"] = pd.to_datetime(d.fecha); d["anio"] = d.fecha.dt.year; d["mes"] = d.fecha.dt.month
mm = d.groupby(["mrid", "anio", "mes"]).agg(valor=("valor", "mean"), dias=("valor", "size")).reset_index()
mm.to_csv(R / "celec_puntos_mensual.csv", index=False, float_format="%.4f")
piv = mm[mm.dias >= 25].pivot_table(index=["anio", "mes"], columns="mrid", values="valor")
print("cobertura (meses por punto):", (piv.notna().sum()).to_dict())

# 2) v04: Mazar CELEC vs CENACE
ce = pd.read_csv(R / "cenace_caudal_mensual.csv"); ce = ce[ce.usado & (ce.central == "Mazar")].set_index(["anio", "mes"]).q_m3s
if 30538 in piv:
    v = pd.concat([piv[30538].rename("celec_30538"), ce.rename("cenace_mazar")], axis=1).dropna()
    v["dif_pct"] = 100 * (v.celec_30538 / v.cenace_mazar - 1)
    v.to_csv(BASE / "validacion/v04_mazar_celec_vs_cenace.csv", float_format="%.2f")
    print("v04 Mazar: n =", len(v), "| mediana |dif| % =", round(v.dif_pct.abs().median(), 2),
          "| r =", round(np.corrcoef(v.celec_30538, v.cenace_mazar)[0, 1], 3))
    if 0 in piv:
        c2 = pd.concat([piv[0].rename("cuenca"), piv[30538].rename("mazar")], axis=1).dropna()
        print("serie 'cuenca' / afluente Mazar (mediana):", round((c2.cuenca / c2.mazar).median(), 2))

# 3) relación energía / caudal por punto
em = pd.read_csv(R / "celec_energia_mensual.csv"); em = em[em.dias >= 28]
E = em.pivot_table(index=["anio", "mes"], columns="central", values="gwh")
horas = pd.Series([24 * pd.Period(f"{a}-{m:02d}").days_in_month for a, m in piv.index], index=piv.index)
rel = {}
for mrid, cen in [(24811, "Paute"), (24812, "Paute"), (90537, "Sopladora"), (30538, "Mazar"), (650538, "Minas San Francisco")]:
    if mrid in piv and cen in E:
        x = pd.concat([E[cen].rename("gwh"), (piv[mrid] * horas).rename("qh")], axis=1).dropna()
        x = x[x.qh > 0]
        k = (x.gwh / x.qh * 1e3).groupby(level=0).median()          # MWh por (m3/s·h)
        rel[f"{cen} / {mrid}"] = k.round(3)
rel = pd.DataFrame(rel)
print("\nEnergía por unidad de caudal (MWh por m3/s·h), mediana mensual por año:\n", rel.to_string())
rel.to_csv(R / "f6c_energia_por_caudal.csv", float_format="%.4f")

# 4) balance anual (si 24811 es turbinado de Molino)
ma = pd.read_csv(R / "caudal_mensual_maestra.csv"); pn = ma[ma.central == "Paute natural"].set_index(["anio", "mes"]).q_m3s
if 24811 in piv:
    b = pd.concat([piv[24811].rename("q_24811"), pn.rename("q_paute_natural_cenace")], axis=1).dropna()
    ba = b.groupby(level=0).agg(["mean", "size"])
    ba.columns = ["q_24811", "n1", "q_natural", "n2"]
    ba = ba[(ba.n1 == 12) & (ba.n2 == 12)][["q_24811", "q_natural"]]
    # cambio de almacenamiento (Mazar y Amaluza) con cotas diarias CELEC y curvas de Sterl 2026 (supuesto S1–S2)
    def vol(hoja, cmax, cotas):
        bt = pd.read_excel(BASE / "data/raw/zenodo_revub/data_bathymetry.xlsx", sheet_name=hoja, header=None).to_numpy(float)
        V, h = bt[:, 0], bt[:, 2]; o = np.argsort(h)
        return np.interp(cotas - (cmax - h.max()), h[o], V[o])
    dv = {}
    for mrid, hoja, cmax in [(30031, "Mazar", 2153.0), (24019, "PauteMolino", 1991.0)]:
        cd = d[d.mrid == mrid].set_index("fecha").valor.sort_index()
        if cd.empty:
            continue
        fin = cd.groupby(cd.index.year).last(); ini = cd.groupby(cd.index.year).first()
        dv[hoja] = pd.Series(vol(hoja, cmax, fin.values) - vol(hoja, cmax, ini.values), index=fin.index)
    for k, s in dv.items():
        ba[f"dV_{k}_m3s"] = s.reindex(ba.index) / (365.25 * 86400)
    ba["disponible"] = ba.q_natural - ba.filter(like="dV_").sum(axis=1)
    ba["turbinado_sobre_disponible"] = ba.q_24811 / ba.disponible
    ba.to_csv(R / "f6c_balance_anual.csv", float_format="%.3f")
    print("\nBalance anual (m3/s):\n", ba.round(2).to_string())

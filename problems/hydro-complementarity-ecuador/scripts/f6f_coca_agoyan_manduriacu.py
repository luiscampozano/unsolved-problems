"""F6f — Coca Codo Sinclair, Agoyán y Manduriacu con los datos diarios públicos de CELEC (F6e).
Reglas fijadas ANTES de ver los datos (diario 2026-12-10, sesión 2d):
 1. Validación: media mensual CELEC del caudal de Coca Codo frente a CENACE 2017–2023
    (misma central). Pasa si la mediana de |diferencia| < 10 %.
 2. Sequías conjuntas a escala diaria, igual que F6d: anomalía = log(Q) − log(mediana del
    mismo día del año ±15 d); r de anomalías y P(B en su 20 % más bajo | A en su 20 % más bajo),
    IC 90 % por bootstrap de años (1000, semilla 20261210). Pares: Coca–Mazar (las dos
    amazónicas grandes), Coca–Agoyán, Manduriacu–Mazar, Manduriacu–Coca (Pacífico norte
    frente a Amazonía).
 3. Energía: déficit mensual = mediana del mes calendario − energía del mes (solo si > 0),
    años completos. Se reporta 2024 para Coca, Agoyán y Paute (F6b) y el excedente de
    Manduriacu en esos meses.
Salidas: results/celec_coca_ago_man_diario.csv, results/f6f_validacion_coca.csv,
         results/f6f_pares.csv, results/f6f_energia_2024.csv
"""
import json
from pathlib import Path
import numpy as np, pandas as pd

BASE = Path(__file__).resolve().parents[1]
RAW = BASE / "data/raw/celec"
PTS = {100037: "q_coca", 100540: "cota_coca", 140537: "q_agoyan", 140031: "cota_agoyan",
       110537: "q_manduriacu", 110031: "cota_manduriacu"}


def serie(carpeta, patron):
    f = []
    for p in sorted(carpeta.glob(patron)):
        for it in json.loads(p.read_text()).get("items", []):
            if it.get("valueedit") is not None:
                f.append(((pd.Timestamp(it["loctimestamp"]) - pd.Timedelta(hours=5)).tz_localize(None).normalize(),
                          float(it["valueedit"])))
    s = pd.DataFrame(f, columns=["fecha", "v"]).drop_duplicates("fecha").set_index("fecha").v.sort_index()
    return s


d = pd.concat([serie(RAW, f"dia_{m}_*.json").rename(n) for m, n in PTS.items()], axis=1)
d["q_mazar"] = serie(BASE / "data/raw/celec_sur", "dia_30538_*.json")
d.index.name = "fecha"
d.to_csv(BASE / "results/celec_coca_ago_man_diario.csv", float_format="%.3f")
print("cobertura diaria:")
for c in d.columns:
    s = d[c].dropna(); print(f"  {c:16s} {len(s):5d} días  {s.index.min():%Y-%m-%d} → {s.index.max():%Y-%m-%d}" if len(s) else f"  {c}: vacío")

# 1) validación contra CENACE
m = d.q_coca.dropna(); m = m[m > 0]
cm = m.groupby([m.index.year, m.index.month]).agg(["mean", "size"])
cm.index.names = ["anio", "mes"]; cm = cm[cm["size"] >= 25].reset_index()
ce = pd.read_csv(BASE / "results/cenace_caudal_mensual.csv")
ce = ce[(ce.central == "Coca Codo Sinclair") & ce.usado][["anio", "mes", "q_m3s"]]
v = cm.merge(ce, on=["anio", "mes"]); v["dif_pct"] = 100 * (v["mean"] / v.q_m3s - 1)
v.to_csv(BASE / "results/f6f_validacion_coca.csv", index=False, float_format="%.2f")
print(f"\n1) Coca CELEC vs CENACE: {len(v)} meses, mediana |dif| = {v.dif_pct.abs().median():.1f} % "
      f"(→ {'PASA' if v.dif_pct.abs().median() < 10 else 'NO PASA'}), r = {np.corrcoef(v['mean'], v.q_m3s)[0,1]:.2f}")

# 2) sequías conjuntas diarias
def par(a, b):
    x = pd.concat([d[a].rename("a"), d[b].rename("b")], axis=1).dropna()
    x = x[(x.a > 0) & (x.b > 0)]
    doy = x.index.day_of_year
    def anom(s):
        clim = pd.Series([s[(abs(doy - k) <= 15) | (abs(doy - k) >= 351)].median() for k in range(1, 367)], index=range(1, 367))
        return np.log(s.values) - np.log(clim.reindex(doy).values)
    z = pd.DataFrame({"za": anom(x.a), "zb": anom(x.b), "anio": x.index.year}, index=x.index).dropna()
    def st(z):
        da, db = z.za < z.za.quantile(0.2), z.zb < z.zb.quantile(0.2)
        return np.corrcoef(z.za, z.zb)[0, 1], (da & db).sum() / da.sum()
    r, p = st(z); rng = np.random.default_rng(20261210); an = z.anio.unique()
    bs = np.array([st(pd.concat([z[z.anio == y] for y in rng.choice(an, len(an))])) for _ in range(1000)])
    return dict(par=f"{a}–{b}", dias=len(z), anios=f"{an.min()}–{an.max()}", r=r,
                r_lo=np.quantile(bs[:, 0], .05), r_hi=np.quantile(bs[:, 0], .95),
                p=p, p_lo=np.quantile(bs[:, 1], .05), p_hi=np.quantile(bs[:, 1], .95))
pares = pd.DataFrame([par(*x) for x in [("q_coca", "q_mazar"), ("q_coca", "q_agoyan"),
                                         ("q_mazar", "q_manduriacu"), ("q_coca", "q_manduriacu")]])
pares.to_csv(BASE / "results/f6f_pares.csv", index=False, float_format="%.3f")
print("\n2) sequías conjuntas diarias (independencia: P = 0,20)\n", pares.round(2).to_string(index=False))

# 3) energía 2024
NOM = {"ccs": "Coca Codo Sinclair", "ago": "Agoyán", "man": "Manduriacu"}
ef = []
for p in sorted(RAW.glob("ener_*.json")):
    cen = p.name.split("_")[1]
    for it in json.loads(p.read_text()).get("items", []):
        if it.get("valueedit") is not None:
            ef.append((NOM[cen], (pd.Timestamp(it["loctimestamp"]) - pd.Timedelta(hours=5)).tz_localize(None).normalize(),
                       float(it["valueedit"])))
e = pd.DataFrame(ef, columns=["central", "fecha", "mwh"]).drop_duplicates(["central", "fecha"])
em = e.assign(anio=e.fecha.dt.year, mes=e.fecha.dt.month).groupby(["central", "anio", "mes"]).agg(
    gwh=("mwh", lambda s: s.sum() / 1000), dias=("mwh", "size")).reset_index()
pa = pd.read_csv(BASE / "results/celec_energia_mensual.csv")
em = pd.concat([em, pa[pa.central == "Paute"]], ignore_index=True)
em = em[em.dias >= 28]
em["normal"] = em.groupby(["central", "mes"]).gwh.transform("median")
em["deficit"] = (em.normal - em.gwh).clip(lower=0); em["excedente"] = (em.gwh - em.normal).clip(lower=0)
y = em[em.anio == 2024].pivot_table(index="mes", columns="central", values=["gwh", "deficit", "excedente"])
y.to_csv(BASE / "results/f6f_energia_2024.csv", float_format="%.1f")
print("\n3) 2024, GWh: déficit frente a la mediana mensual")
print(y["deficit"].round(0).to_string()); print("totales déficit:", y["deficit"].sum().round(0).to_dict())
print("excedente Manduriacu 2024:", round(y["excedente"].get("Manduriacu", pd.Series(dtype=float)).sum(), 1))
print("años por central:", em.groupby("central").anio.agg(["min", "max", "nunique"]).to_dict("index"))

# 4) caudal mensual de Coca Codo en 2024 frente a la mediana 2017–2025 (descriptivo, no pre-registrado)
q = d.q_coca.dropna(); q = q[q > 0]
mm = q.resample("MS").mean()
ref = mm[(mm.index.year >= 2017) & (mm.index.year <= 2025)]
clim = ref.groupby(ref.index.month).median()
y4 = mm[mm.index.year == 2024]
t = pd.DataFrame({"q_2024": y4.values, "mediana_2017_2025": clim.reindex(y4.index.month).values}, index=y4.index.month)
t["razon"] = t.q_2024 / t.mediana_2017_2025
t.to_csv(BASE / "results/f6f_coca_2024_mensual.csv", float_format="%.2f")
print("\n4) Coca Codo 2024 (m³/s)\n", t.round(2).to_string())
print(f"media 2024 = {q[q.index.year == 2024].mean():.1f} m³/s; media 2017–2025 = {q[(q.index.year >= 2017) & (q.index.year <= 2025)].mean():.1f}; "
      f"días de 2024 bajo 100 m³/s = {(q[q.index.year == 2024] < 100).sum()}; mínimo 2024 = {q[q.index.year == 2024].min():.1f} "
      f"({q[q.index.year == 2024].idxmin():%Y-%m-%d})")

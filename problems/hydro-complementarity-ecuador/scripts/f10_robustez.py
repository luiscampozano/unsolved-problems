"""F10 — Pruebas de robustez pre-registradas (diario 2026-12-12, sesión 4).
F10a: MW P90/P95 del sistema amazónico (F9b) con otro "normal": media en vez de mediana,
      referencia 2017–2023, y ambos. FRÁGIL si firme o mezcla P90 cambia > ±30 %.
F10b: jackknife por años de las sequías conjuntas diarias (Coca–Mazar, Mazar–Minas SF,
      Coca–Manduriacu). FRÁGIL si r cambia de signo o P ≤ 0,25 al quitar algún año.
F10c: déficit amazónico 2024 con energía OBSERVADA (CELEC) de Mazar + Molino + Sopladora +
      Coca Codo + Agoyán frente a la mediana 2017–2025 del mismo mes. Debe quedar a ≤ 25 %
      del rango de F9b (2.304–2.975 GWh).
Salidas: results/f10a_mw_sensibilidad.csv, results/f10b_jackknife.csv, results/f10c_deficit_observado.csv
"""
import json
from pathlib import Path
import numpy as np, pandas as pd

BASE = Path(__file__).resolve().parents[1]; R = BASE / "results"
pd.set_option("display.width", 220)

# ---------- F10a ----------
D = pd.read_csv(R / "f9b_deficit_mensual.csv").set_index(["anio", "mes"])
idx = D.index
horas = pd.Series([24 * pd.Period(f"{a}-{m:02d}").days_in_month for a, m in idx], index=idx)


def perfil_msr(archivo, hoja):
    x = pd.read_excel(BASE / f"data/raw/zenodo_revub/{archivo}", sheet_name=hoja, header=None).to_numpy(float)
    filas = []
    for c in range(x.shape[1]):
        anio = 2011 + c
        s = pd.Series(x[:, c], index=pd.date_range(f"{anio}-01-01", periods=8784, freq="h"))
        s = s[s.index.year == anio]
        filas += [(anio, m, v) for m, v in s.groupby(s.index.month).mean().items()]
    cf = pd.DataFrame(filas, columns=["anio", "mes", "cf"]).set_index(["anio", "mes"]).cf
    clim = cf.groupby(level="mes").mean()
    return cf.reindex(idx).fillna(pd.Series(clim.reindex(idx.get_level_values("mes")).values, index=idx))


cf_s = perfil_msr("data_CF_solar.xlsx", "Ecuador solar"); cf_w = perfil_msr("data_CF_wind.xlsx", "Ecuador wind")
RECS = {"firme": pd.Series(0.9, index=idx), "eólico MSR": cf_w, "mezcla 50/50 MSR": 0.5 * cf_s + 0.5 * cf_w, "solar MSR": cf_s}
filas = []
for coca in ["obs", "dis"]:
    tot = D.paute + D.agoyan + D[f"coca_{coca}"]
    for estad in ["mediana", "media"]:
        for ref in [(2017, 2025), (2017, 2023)]:
            r = tot[(tot.index.get_level_values(0) >= ref[0]) & (tot.index.get_level_values(0) <= ref[1])]
            g = r.groupby(level="mes")
            normal = (g.median() if estad == "mediana" else g.mean()).reindex(idx.get_level_values("mes"))
            dfc = pd.Series(np.clip(normal.values - tot.values, 0, None), index=idx)
            for nom, cf in RECS.items():
                need = dfc / (cf * horas) * 1000
                filas.append(dict(coca=coca, normal=estad, referencia=f"{ref[0]}–{ref[1]}", recurso=nom,
                                  MW_90=np.quantile(need, 0.9), MW_95=np.quantile(need, 0.95), deficit_2024=dfc.loc[2024].sum()))
a = pd.DataFrame(filas)
base = a[(a.normal == "mediana") & (a.referencia == "2017–2025")].set_index(["coca", "recurso"]).MW_90
a["cambio_P90_pct"] = [100 * (r.MW_90 / base[(r.coca, r.recurso)] - 1) for r in a.itertuples()]
a.to_csv(R / "f10a_mw_sensibilidad.csv", index=False, float_format="%.2f")
print("F10a — MW P90 y cambio frente al caso base (mediana, 2017–2025)")
print(a.pivot_table(index=["coca", "normal", "referencia"], columns="recurso", values="MW_90").round(0).to_string())
crit = a[a.recurso.isin(["firme", "mezcla 50/50 MSR"])].cambio_P90_pct.abs().max()
print(f"cambio máximo |P90| en firme o mezcla: {crit:.1f} % → {'FRÁGIL' if crit > 30 else 'ROBUSTO'}")
print("déficit 2024 (GWh) según normal:", a.groupby(["coca", "normal", "referencia"]).deficit_2024.first().round(0).to_dict())

# ---------- F10b ----------
c = pd.read_csv(R / "celec_coca_ago_man_diario.csv", parse_dates=["fecha"]).set_index("fecha")
RAWS = BASE / "data/raw/celec_sur"


def serie(patron):
    f = []
    for p in sorted(RAWS.glob(patron)):
        for it in json.loads(p.read_text()).get("items", []):
            if it.get("valueedit") is not None:
                f.append(((pd.Timestamp(it["loctimestamp"]) - pd.Timedelta(hours=5)).tz_localize(None).normalize(), float(it["valueedit"])))
    return pd.DataFrame(f, columns=["fecha", "v"]).drop_duplicates("fecha").set_index("fecha").v.sort_index()


c["q_minas"] = serie("dia_650538_*.json")


def anomalias(a, b):
    x = pd.concat([c[a].rename("a"), c[b].rename("b")], axis=1).dropna()
    x = x[(x.a > 0) & (x.b > 0)]; doy = x.index.day_of_year
    def an(s):
        clim = pd.Series([s[(abs(doy - k) <= 15) | (abs(doy - k) >= 351)].median() for k in range(1, 367)], index=range(1, 367))
        return np.log(s.values) - np.log(clim.reindex(doy).values)
    return pd.DataFrame({"za": an(x.a), "zb": an(x.b), "anio": x.index.year}, index=x.index).dropna()


def st(z):
    da, db = z.za < z.za.quantile(0.2), z.zb < z.zb.quantile(0.2)
    return np.corrcoef(z.za, z.zb)[0, 1], (da & db).sum() / da.sum()


filas = []
for a_, b_ in [("q_coca", "q_mazar"), ("q_mazar", "q_minas"), ("q_coca", "q_manduriacu")]:
    z = anomalias(a_, b_); r0, p0 = st(z)
    for y in sorted(z.anio.unique()):
        r, p = st(z[z.anio != y]); filas.append(dict(par=f"{a_}–{b_}", sin_anio=y, r=r, p=p, r_todos=r0, p_todos=p0))
j = pd.DataFrame(filas); j.to_csv(R / "f10b_jackknife.csv", index=False, float_format="%.3f")
print("\nF10b — jackknife por años")
for par, g in j.groupby("par", sort=False):
    fr = (np.sign(g.r) != np.sign(g.r_todos)).any() or (g.p <= 0.25).any()
    print(f"  {par}: r {g.r_todos.iloc[0]:.2f} (rango {g.r.min():.2f}–{g.r.max():.2f}); P {g.p_todos.iloc[0]:.2f} "
          f"(rango {g.p.min():.2f}–{g.p.max():.2f}) → {'FRÁGIL' if fr else 'ROBUSTO'}")

# ---------- F10c ----------
em = pd.read_csv(R / "celec_energia_mensual.csv")
em = em[em.central.isin(["Mazar", "Paute", "Sopladora"]) & (em.dias >= 28)]
pa = em.pivot_table(index=["anio", "mes"], columns="central", values="gwh").dropna().sum(axis=1).rename("paute_obs")
NOM = {"ccs": "coca_obs_energia", "ago": "agoyan_obs_energia"}
partes = [pa]
for cod, nom in NOM.items():
    f = []
    for p in sorted((BASE / "data/raw/celec").glob(f"ener_{cod}_*.json")):
        for it in json.loads(p.read_text()).get("items", []):
            if it.get("valueedit") is not None:
                f.append(((pd.Timestamp(it["loctimestamp"]) - pd.Timedelta(hours=5)).tz_localize(None).normalize(), float(it["valueedit"])))
    e = pd.DataFrame(f, columns=["fecha", "mwh"]).drop_duplicates("fecha").set_index("fecha").mwh
    g = e.groupby([e.index.year, e.index.month]).agg(["sum", "size"]); partes.append(((g["sum"] / 1000)[g["size"] >= 28]).rename(nom))
O = pd.concat(partes, axis=1); O.index.names = ["anio", "mes"]
O = O[(O.index.get_level_values(0) >= 2017) & (O.index.get_level_values(0) <= 2025)].dropna()
O["total"] = O.sum(axis=1)
O["deficit"] = (O.total.groupby(level="mes").transform("median") - O.total).clip(lower=0)
O.to_csv(R / "f10c_deficit_observado.csv", float_format="%.2f")
d24 = O.loc[2024].deficit.sum() if 2024 in O.index.get_level_values(0) else np.nan
n24 = len(O.loc[2024]) if 2024 in O.index.get_level_values(0) else 0
lo, hi = 2304, 2975
dist = 0 if lo <= d24 <= hi else min(abs(d24 - lo) / lo, abs(d24 - hi) / hi)
print(f"\nF10c — déficit 2024 con energía observada: {d24:.0f} GWh ({n24} meses); rango F9b {lo}–{hi} → "
      f"{'DENTRO' if dist == 0 else f'fuera por {100 * dist:.0f} %'} ({'OK' if dist <= 0.25 else 'REVISAR F9b'})")
print("déficit observado por año:", O.groupby(level=0).deficit.sum().round(0).to_dict())

# ---------- F10d (descriptivo, documenta D4 de la guía de auditoría) ----------
v = pd.read_csv(R / "f9a_validacion_v2.csv"); v = v[(v.central == "Coca Codo Sinclair") & (v.q_medio < 180)].copy()
v["dias"] = [pd.Period(f"{a}-{m:02d}").days_in_month for a, m in zip(v.anio, v.mes)]
v["mw_por_m3s"] = v.gwh * 1000 / (24 * v.dias) / v.q_medio
t = v.groupby(np.where(v.anio >= 2022, "2022 en adelante", "2016–2021")).mw_por_m3s.describe()
t.to_csv(R / "f10d_coca_meses_secos.csv", float_format="%.3f")
print("\nF10d — Coca Codo, meses con caudal medio < 180 m³/s: MW por m³/s\n", t.round(2).to_string())

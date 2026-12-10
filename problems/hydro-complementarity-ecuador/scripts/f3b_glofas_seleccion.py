"""F3b — Elegir la celda GloFAS de cada toma, corregir su sesgo y validarla
contra el caudal observado de CENACE. Reglas fijas (decididas antes de ver
la validación):

  Selección (solo años de calibración 2012–2022, meses con dato observado):
    1. caudal medio mensual de cada celda;
    2. candidatas: celdas cuya media esté entre 0,5× y 2× la media observada
       (evita tomar un río vecino mucho mayor o un afluente pequeño);
    3. (regla v2, diario 16:15) se excluyen las celdas del borde de la ventana y
       se elige la de mayor correlación de Pearson mensual (el ritmo del río),
       no la de mayor KGE sin corregir (que premiaba solo la media).
  Corrección de sesgo: factor multiplicativo por mes calendario
    f_m = media_obs_m / media_glofas_m  (calibración 2012–2022).
  Validación: 2023–2025 (incluye la sequía de 2024), nunca usada para elegir
    ni para corregir. Se reportan KGE, r de anomalías (sin ciclo estacional)
    y error de la media anual 2024.
  Criterio de "hecho" (hoja de ruta): KGE mensual ≥ 0,5 en validación.

KGE (Kling–Gupta) = 1 − √((r−1)² + (α−1)² + (β−1)²); 1 = perfecto.

Salidas: results/glofas_mensual_corregido.csv (central, anio, mes, q_glofas_corr, q_glofas_crudo)
         results/f3b_validacion.csv
"""
from pathlib import Path
import numpy as np, pandas as pd

BASE = Path(__file__).resolve().parents[1]
R = BASE / "results"
G = BASE / "data/raw/glofas"
obs = pd.read_csv(R / "caudal_mensual_maestra.csv")


def kge(s, o):
    s, o = np.asarray(s, float), np.asarray(o, float)
    m = ~(np.isnan(s) | np.isnan(o))
    s, o = s[m], o[m]
    if len(s) < 6 or o.std() == 0 or s.std() == 0:
        return np.nan
    r = np.corrcoef(s, o)[0, 1]
    return 1 - np.sqrt((r - 1) ** 2 + (s.std() / o.std() - 1) ** 2 + (s.mean() / o.mean() - 1) ** 2)


def anom_r(df, cs, co):
    a = df[cs] - df.groupby("mes")[cs].transform("mean")
    b = df[co] - df.groupby("mes")[co].transform("mean")
    return np.corrcoef(a, b)[0, 1]


salida, val = [], []
for f in sorted(G.glob("*.csv.gz")):
    c = f.name.replace(".csv.gz", "").replace("_", " ")
    d = pd.read_csv(f, index_col=0, parse_dates=True)
    mens = d.resample("MS").mean()
    mens["anio"], mens["mes"] = mens.index.year, mens.index.month
    o = obs[obs.central == c][["anio", "mes", "q_m3s"]]
    if o.empty:
        print("sin observado para", c); continue
    j = mens.merge(o, on=["anio", "mes"], how="inner")
    cal = j[j.anio.between(2012, 2022)]
    if cal.empty:
        print("sin años de calibración para", c); continue
    def borde(k):
        la, lo = map(float, k.split("_"))
        las = sorted({float(x.split("_")[0]) for x in d.columns}); los = sorted({float(x.split("_")[1]) for x in d.columns})
        return la in (las[0], las[-1]) or lo in (los[0], los[-1])
    celdas = [k for k in d.columns if not borde(k) and 0.5 <= cal[k].mean() / cal.q_m3s.mean() <= 2.0]
    if not celdas:
        print("ninguna celda en rango para", c); continue
    puntaje = {k: np.corrcoef(cal[k], cal.q_m3s)[0, 1] if cal[k].std() > 0 else np.nan for k in celdas}
    best = max(puntaje, key=lambda k: -np.inf if np.isnan(puntaje[k]) else puntaje[k])
    fac = cal.groupby("mes").q_m3s.mean() / cal.groupby("mes")[best].mean()
    serie = mens[["anio", "mes", best]].rename(columns={best: "q_glofas_crudo"})
    serie["q_glofas_corr"] = serie.q_glofas_crudo * serie.mes.map(fac)
    serie["central"], serie["celda"] = c, best
    salida.append(serie.reset_index(drop=True))
    jj = serie.merge(o, on=["anio", "mes"])
    for periodo, sub in [("cal 2012-2022", jj[jj.anio.between(2012, 2022)]),
                         ("val 2023-2025", jj[jj.anio.between(2023, 2025)])]:
        if len(sub) < 6:
            continue
        a24 = sub[sub.anio == 2024]
        e24 = 100 * (a24.q_glofas_corr.mean() / a24.q_m3s.mean() - 1) if len(a24) == 12 else np.nan
        val.append((c, best, len(celdas), periodo, len(sub), kge(sub.q_glofas_crudo, sub.q_m3s),
                    kge(sub.q_glofas_corr, sub.q_m3s), anom_r(sub, "q_glofas_corr", "q_m3s"), e24))
out = pd.concat(salida)
out.to_csv(R / "glofas_mensual_corregido.csv", index=False, float_format="%.3f")
v = pd.DataFrame(val, columns=["central", "celda", "n_candidatas", "periodo", "n_meses", "kge_crudo",
                               "kge_corregido", "r_anomalias", "error_media_2024_pct"])
v.to_csv(R / "f3b_validacion.csv", index=False, float_format="%.3f")
pd.set_option("display.width", 200)
print(v.round(2).to_string(index=False))

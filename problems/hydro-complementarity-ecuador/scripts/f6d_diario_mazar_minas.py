"""F6d — Comprobación a escala DIARIA (CELEC Sur, 2019–2026): afluente a Mazar
(Amazonía sur, punto 30538) frente a caudal en Minas San Francisco (Pacífico
sur, punto 650538). Anomalías diarias = valor − media del mismo día del año
(ventana ±15 días). Se reporta r de anomalías diarias y P(Minas en el 20 % más
bajo | Mazar en el 20 % más bajo). IC 90 % por bootstrap de años.
"""
import json
from pathlib import Path
import numpy as np, pandas as pd

BASE = Path(__file__).resolve().parents[1]
def serie(mrid):
    f = []
    for p in sorted((BASE / "data/raw/celec_sur").glob(f"dia_{mrid}_*.json")):
        for it in json.loads(p.read_text()).get("items", []):
            if it.get("valueedit") is not None:
                f.append(((pd.Timestamp(it["loctimestamp"]) - pd.Timedelta(hours=5)).normalize(), float(it["valueedit"])))
    return pd.DataFrame(f, columns=["fecha", "q"]).drop_duplicates("fecha").set_index("fecha").q.sort_index()
a, b = serie(30538), serie(650538)
d = pd.concat([a.rename("mazar"), b.rename("minas")], axis=1).dropna()
d = d[(d.minas > 0) & (d.mazar > 0)]
doy = d.index.day_of_year
def anom(s):
    clim = pd.Series([s[(abs(doy - k) <= 15) | (abs(doy - k) >= 351)].median() for k in range(1, 367)], index=range(1, 367))
    return np.log(s) - np.log(clim.reindex(doy).values)
za, zb = anom(d.mazar), anom(d.minas)
x = pd.DataFrame({"za": za, "zb": zb, "anio": d.index.year}).dropna()
def st(x):
    ua, ub = x.za.quantile(0.2), x.zb.quantile(0.2)
    da, db = x.za < ua, x.zb < ub
    return np.corrcoef(x.za, x.zb)[0, 1], (da & db).sum() / da.sum()
r, p = st(x)
rng = np.random.default_rng(20261210); an = x.anio.unique()
bs = np.array([st(pd.concat([x[x.anio == y] for y in rng.choice(an, len(an))])) for _ in range(1000)])
print(f"días={len(x)} años={len(an)} ({an.min()}-{an.max()}) | r anomalías diarias = {r:.2f} "
      f"(IC90 {np.quantile(bs[:,0],.05):.2f}–{np.quantile(bs[:,0],.95):.2f}) | P(Minas seco | Mazar seco) = {p:.2f} "
      f"(IC90 {np.quantile(bs[:,1],.05):.2f}–{np.quantile(bs[:,1],.95):.2f}); independencia = 0,20")
pd.DataFrame([dict(par="Mazar–Minas San Francisco", dias=len(x), anios=f"{an.min()}–{an.max()}", r=r,
                   r_ic05=np.quantile(bs[:, 0], .05), r_ic95=np.quantile(bs[:, 0], .95), p=p,
                   p_ic05=np.quantile(bs[:, 1], .05), p_ic95=np.quantile(bs[:, 1], .95))]).to_csv(
    Path(__file__).resolve().parents[1] / "results/f6d_mazar_minas.csv", index=False, float_format="%.3f")

"""F1d — Descriptivo (pre-registro v8 B): ¿qué definición de anomalía se acerca a los 40 cm que reportó el ERFEN
para La Libertad el 20-ago-2026? Usa UHSLC 091 diario (entrega rápida, mm) empalmado con calidad investigación.
Uso: python scripts/f1d_erfen_agosto2026.py   Salida: results/f1d_erfen.csv
"""
import pathlib
import numpy as np, pandas as pd
R = pathlib.Path(__file__).resolve().parents[1]
RAW = R / "data" / "raw" / "uhslc"


def diaria():
    def leer(f):
        d = pd.read_csv(RAW / f, header=None, names=["y", "m", "d", "v"]); d = d[d.v > -32000]
        return pd.Series(d.v.values / 10.0, index=pd.to_datetime(dict(year=d.y, month=d.m, day=d.d)))  # cm
    rq, fa = leer("d091a_rq.csv"), leer("d091_fast.csv")
    comun = rq.index.intersection(fa.index)
    off = float((rq[comun] - fa[comun]).median()) if len(comun) else 0.0
    s = pd.concat([rq, fa[fa.index > rq.index.max()] + off]).sort_index()
    return s[~s.index.duplicated()]


s = diaria()
base = s["1993":"2024"]
clim_m = base.groupby(base.index.month).mean()
clim_d = base.groupby(base.index.dayofyear).mean().rolling(31, center=True, min_periods=1).mean()
ago = s["2026-08"]
dt = (s.index - pd.Timestamp("2000-01-01")).days / 365.25
b, a = np.polyfit(dt[(s.index.year >= 1993) & (s.index.year <= 2024)], base.values, 1)
tend = pd.Series(a + b * dt, index=s.index)
filas = [
    dict(definicion="media de agosto menos climatología 1993-2024 de agosto (sin quitar tendencia)", cm=ago.mean() - clim_m[8]),
    dict(definicion="máximo de la media diaria en agosto menos climatología diaria 1993-2024", cm=(ago - clim_d.reindex(ago.index.dayofyear).values).max()),
    dict(definicion="media diaria del 20-ago menos climatología diaria 1993-2024", cm=float(s.get(pd.Timestamp("2026-08-20"), np.nan) - clim_d[pd.Timestamp("2026-08-20").dayofyear])),
    dict(definicion="media de agosto menos (tendencia lineal 1993-2024 + climatología de agosto sin tendencia)",
         cm=ago.mean() - tend["2026-08"].mean() - (base - tend[base.index]).groupby(base.index.month).mean()[8]),
    dict(definicion="media de agosto menos climatología 1981-2010 de agosto", cm=ago.mean() - s["1981":"2010"].groupby(s["1981":"2010"].index.month).mean()[8]),
]
T = pd.DataFrame(filas); T["cm"] = T.cm.round(1)
T.to_csv(R / "results" / "f1d_erfen.csv", index=False); print(T.to_string(index=False))
print("días con dato en agosto 2026:", ago.size)

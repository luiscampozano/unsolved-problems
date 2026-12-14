"""F4c — Transferencia armónica a Guayaquil-Río (pre-registro v8 A; sensibilidad de F4b, no reemplaza la principal).

Uso:  python scripts/f4c_transferencia_armonica.py
Salidas: results/f4c_validacion.csv, results/f4c_constantes.csv, results/f4c_dias_umbral.csv
"""
import pathlib, sys, warnings
import numpy as np, pandas as pd
import utide

warnings.filterwarnings("ignore")
R = pathlib.Path(__file__).resolve().parents[1]
OUT = R / "results"
sys.path.insert(0, str(pathlib.Path(__file__).parent))
from f4b_transferencia import inocar, extremos, horaria, UMBRALES

CONST = ["M2", "S2", "N2", "K1", "O1", "M4", "MS4", "MN4", "M6"]
CORTE = pd.Timestamp("2026-11-20 05:00")  # UTC, igual que F4b


def main():
    g = inocar("guayas")
    cal, val = g[g.t_utc < CORTE], g[g.t_utc >= CORTE]
    coef = utide.solve(cal.t_utc.dt.to_pydatetime(), cal.h.values, lat=-2.2, method="ols", conf_int="none",
                       constit=CONST, trend=False, nodal=True, verbose=False)
    pd.DataFrame({"componente": coef.name, "amplitud_m": coef.A, "fase_g_grados": coef.g}).to_csv(
        OUT / "f4c_constantes.csv", index=False, float_format="%.4f")

    idx = pd.date_range(val.t_utc.min() - pd.Timedelta(hours=6), val.t_utc.max() + pd.Timedelta(hours=6), freq="1min")
    pred = pd.Series(utide.reconstruct(idx.to_pydatetime(), coef, verbose=False).h, index=idx)
    filas = []
    for tipo in ("pleamar", "bajamar"):
        ex = extremos(pred, tipo)
        for _, r in val[val.tipo == tipo].iterrows():
            d = (ex.t_utc - r.t_utc).abs()
            if d.min() <= pd.Timedelta(hours=2):
                j = d.idxmin()
                filas.append(dict(tipo=tipo, t=r.t_utc, h_inocar=r.h, h_armonica=ex.h[j],
                                  error_m=ex.h[j] - r.h, error_min=(ex.t_utc[j] - r.t_utc).total_seconds() / 60))
    V = pd.DataFrame(filas)
    res = V.groupby("tipo").agg(n=("error_m", "size"), rmse_m=("error_m", lambda e: float(np.sqrt((e ** 2).mean()))),
                                error_max_m=("error_m", lambda e: float(e.abs().max())),
                                rmse_min=("error_min", lambda e: float(np.sqrt((e ** 2).mean())))).reset_index()
    lineal = pd.read_csv(OUT / "f4b_transferencia.csv")
    res["rmse_lineal_pleamar_m"] = float(lineal.rmse_validacion_m.iloc[0])
    res.to_csv(OUT / "f4c_validacion.csv", index=False, float_format="%.3f")
    print(res.to_string(index=False))

    rmse_pl = float(res[res.tipo == "pleamar"].rmse_m.iloc[0])
    if rmse_pl >= float(lineal.rmse_validacion_m.iloc[0]):
        print("La armónica no mejora a la lineal: no se calcula la variante de días (regla v8 A.3).")
        return
    # variante: marea astronómica de Guayaquil + anomalía no mareal de La Libertad desfasada 3,5 h (c = 1)
    s = horaria()["1993-01-01":]
    coef_ll = utide.solve(s["2016":"2025"].index.to_pydatetime(), s["2016":"2025"].values, lat=-2.2, method="ols",
                          conf_int="none", verbose=False)
    anom = s - pd.Series(utide.reconstruct(s.index.to_pydatetime(), coef_ll, verbose=False).h, index=s.index)
    anom = anom.rolling(25, center=True, min_periods=13).mean()  # anomalía no mareal suavizada (~1 día)
    filas = []
    for anio in range(1993, 2027):
        ix = pd.date_range(f"{anio}-01-01 05:00", f"{anio + 1}-01-01 04:59", freq="10min")
        a = anom.reindex(ix - pd.Timedelta(hours=3.5), method="nearest", tolerance=pd.Timedelta("1h")).values
        if np.isfinite(a).mean() < 0.8:
            continue
        h = utide.reconstruct(ix.to_pydatetime(), coef, verbose=False).h + a
        serie = pd.Series(h, index=ix - pd.Timedelta(hours=5))  # hora de Ecuador
        dmax = serie.groupby(serie.index.date).max()
        filas.append(dict(anio=anio, cobertura=round(float(np.isfinite(a).mean()), 2),
                          **{f"ge{u}": int((dmax >= u).sum()) for u in UMBRALES}))
    D = pd.DataFrame(filas); D.to_csv(OUT / "f4c_dias_umbral.csv", index=False)
    print(D.to_string(index=False))


if __name__ == "__main__":
    main()

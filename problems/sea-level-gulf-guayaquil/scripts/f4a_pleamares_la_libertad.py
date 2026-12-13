"""F4a — Pleamares en La Libertad (exploratorio, descriptivo; base para F4 cuando llegue la serie del INOCAR).

Qué hace (sin umbrales de inundación; esos son de Guayaquil, M5):
  1. Por año con ≥ 80 % de horas válidas (UHSLC 091 calidad investigación, 1949–2024, + entrega rápida 2025–2026):
     nivel medio, media de las pleamares diarias más altas (MHHW anual) y percentil 99 horario.
  2. Tendencia 1993–2024 de cada una (mínimos cuadrados, IC 95 % con errores AR(1) por corrección de n efectivo),
     para ver si las pleamares suben más rápido que el nivel medio.
  3. Análisis armónico (utide) por año 1993–2026 → amplitud de M2, S2, N2, K1, O1: muestra el ciclo nodal de 18,6 años.
Uso: python scripts/f4a_pleamares_la_libertad.py
Salidas: results/f4a_anual.csv, results/f4a_tendencias.csv, results/f4a_armonicos.csv
"""
import pathlib, warnings
import numpy as np, pandas as pd

warnings.filterwarnings("ignore")
R = pathlib.Path(__file__).resolve().parents[1]
RAW, OUT = R / "data" / "raw" / "uhslc", R / "results"


def horaria():
    cols = ["y", "m", "d", "h", "v"]
    rq = pd.read_csv(RAW / "h091a_rq.csv.gz", header=None, names=cols)
    fa = pd.read_csv(RAW / "h091_fast.csv.gz", header=None, names=cols)
    def a_serie(df):
        df = df[df.v > -32000]
        t = pd.to_datetime(dict(year=df.y, month=df.m, day=df.d, hour=df.h))
        return pd.Series(df.v.values / 10.0, index=t)  # cm
    s_rq, s_fa = a_serie(rq), a_serie(fa)
    comun = s_rq.index.intersection(s_fa.index)
    off = float((s_rq[comun] - s_fa[comun]).median()) if len(comun) else 0.0
    ext = s_fa[s_fa.index > s_rq.index.max()] + off
    s = pd.concat([s_rq, ext]).sort_index()
    return s[~s.index.duplicated()], off, len(comun)


def tendencia(x, y):
    x, y = np.asarray(x, float), np.asarray(y, float)
    ok = np.isfinite(y); x, y = x[ok], y[ok]
    b, a = np.polyfit(x, y, 1)
    r = y - (a + b * x)
    rho = np.corrcoef(r[:-1], r[1:])[0, 1] if len(r) > 3 else 0
    neff = len(r) * (1 - rho) / (1 + rho) if rho > 0 else len(r)
    se = np.sqrt(np.sum(r ** 2) / (len(r) - 2) / np.sum((x - x.mean()) ** 2)) * np.sqrt(len(r) / max(neff, 3))
    return b, 1.96 * se, len(r)


def main():
    s, off, nc = horaria()
    filas = []
    for anio, g in s.groupby(s.index.year):
        horas = 366 * 24 if pd.Timestamp(anio, 12, 31).dayofyear == 366 else 365 * 24
        if len(g) < 0.8 * horas:
            continue
        diario_max = g.resample("D").max().dropna()
        filas.append(dict(anio=anio, horas=len(g), medio_cm=g.mean(), mhhw_cm=diario_max.mean(),
                          p99_cm=np.percentile(g, 99), max_cm=g.max()))
    A = pd.DataFrame(filas)
    A.to_csv(OUT / "f4a_anual.csv", index=False, float_format="%.2f")
    T = []
    for var in ["medio_cm", "mhhw_cm", "p99_cm"]:
        for ini, fin in [(1993, 2024), (1949, 2024)]:
            g = A[(A.anio >= ini) & (A.anio <= fin)]
            b, ic, n = tendencia(g.anio, g[var])
            T.append(dict(variable=var, ventana=f"{ini}-{fin}", anios=n, tendencia_mm_a=b * 10, ic95_mm_a=ic * 10))
    T = pd.DataFrame(T)
    T.to_csv(OUT / "f4a_tendencias.csv", index=False, float_format="%.2f")

    import utide
    H = []
    for anio in range(1993, 2027):
        g = s[s.index.year == anio]
        if len(g) < 0.8 * 8760:
            continue
        t = g.index.to_pydatetime()
        c = utide.solve(t, g.values, lat=-2.2, method="ols", conf_int="none", verbose=False,
                        constit=["M2", "S2", "N2", "K1", "O1"])
        fila = {"anio": anio}
        for nom, amp in zip(c.name, c.A):
            fila[f"{nom}_cm"] = round(float(amp), 2)
        H.append(fila)
    Hd = pd.DataFrame(H)
    Hd.to_csv(OUT / "f4a_armonicos.csv", index=False)
    print(f"empalme rq/rápida: {nc} horas comunes, desplazamiento {off:.2f} cm")
    print(T.to_string(index=False))
    print(Hd.to_string(index=False))


if __name__ == "__main__":
    main()

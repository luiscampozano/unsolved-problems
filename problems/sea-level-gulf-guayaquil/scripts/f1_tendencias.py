"""F1 — Tendencias del nivel medio del mar y huella de El Niño (métodos M1, M2a, M2b, M4).

Sigue el pre-registro v1 (diario, sección 8) y la nota v2 (Niño 1+2 largo de ERSST).
Uso:  python scripts/f1_tendencias.py
Salidas en results/: f1_tendencias.csv, f1_eventos.csv, f1_escalones.txt, f1_anomalias.csv,
                     f1_anomalia_la_libertad.png
"""
import pathlib, warnings
import numpy as np
import pandas as pd
from statsmodels.tsa.statespace.sarimax import SARIMAX

warnings.filterwarnings("ignore")
R = pathlib.Path(__file__).resolve().parents[1]
RAW, OUT = R / "data" / "raw", R / "results"
OUT.mkdir(exist_ok=True)

ESTACIONES = {2348: "La Libertad III", 1645: "Baltra-B", 1472: "Santa Cruz"}
VENTANAS = {"completa": (None, "2024-12"), "1993-2024": ("1993-01", "2024-12"), "1982-2024": ("1982-01", "2024-12")}
EVENTOS = {"1982-83": ("1982-06", "1983-12"), "1997-98": ("1997-03", "1998-12"),
           "2015-16": ("2015-03", "2016-12"), "2023-24": ("2023-03", "2024-12"), "2026": ("2026-01", "2026-12")}
TEMP = {"DJF": 1, "JFM": 2, "FMA": 3, "MAM": 4, "AMJ": 5, "MJJ": 6, "JJA": 7, "JAS": 8, "ASO": 9, "SON": 10, "OND": 11, "NDJ": 12}


# ---------- lectura ----------
def psmsl(sid):
    f = next((RAW / "psmsl").glob(f"rlr_{sid}_*.txt"))
    filas = []
    for l in f.read_text().splitlines():
        p = l.split(";")
        a = float(p[0]); v = int(p[1])
        anio = int(a); mes = int(round((a - anio) * 12 + 0.5))
        filas.append((pd.Period(year=anio, month=mes, freq="M"), np.nan if v <= -99999 else float(v)))
    s = pd.Series(dict(filas)).sort_index()
    return s.reindex(pd.period_range(s.index.min(), s.index.max(), freq="M"))


def completitud(s, minimo=9):
    """M1.2: un año entra si tiene >= 9 meses válidos."""
    s = s.copy()
    for anio, n in s.groupby(s.index.year).count().items():
        if n < minimo:
            s[s.index.year == anio] = np.nan
    return s


def uhslc_mensual_rapido():
    d = pd.read_csv(RAW / "uhslc" / "d091_fast.csv", header=None, names=["y", "m", "d", "v"])
    d = d[d.v > -32000]
    g = d.groupby(["y", "m"]).v.agg(["mean", "count"])
    g = g[g["count"] >= 20]
    return pd.Series(g["mean"].values, index=[pd.Period(year=y, month=m, freq="M") for y, m in g.index])


def oni():
    filas = []
    for l in (RAW / "noaa" / "oni.ascii.txt").read_text().splitlines()[1:]:
        p = l.split()
        if len(p) == 4:
            filas.append((pd.Period(year=int(p[1]), month=TEMP[p[0]], freq="M"), float(p[3])))
    return pd.Series(dict(filas)).sort_index()


def nino12_cpc():
    filas = []
    for l in (RAW / "noaa" / "sstoi.indices").read_text().splitlines()[1:]:
        p = l.split()
        filas.append((pd.Period(year=int(p[0]), month=int(p[1]), freq="M"), float(p[3])))
    return pd.Series(dict(filas)).sort_index()


def nino12_ersst():
    """Anomalía respecto a la climatología mensual 1991-2020 (misma base que CPC)."""
    lineas = (RAW / "noaa" / "nina12_ersstv6_psl.data").read_text().splitlines()
    a0, a1 = map(int, lineas[0].split())
    filas = []
    for l in lineas[1:]:
        p = l.split()
        if len(p) == 13 and a0 <= int(p[0]) <= a1:
            for m, v in enumerate(p[1:], 1):
                v = float(v)
                if v > -90:
                    filas.append((pd.Period(year=int(p[0]), month=m, freq="M"), v))
    s = pd.Series(dict(filas)).sort_index()
    base = s[(s.index.year >= 1991) & (s.index.year <= 2020)]
    clim = base.groupby(base.index.month).mean()
    return s - clim.reindex(s.index.month).values


# ---------- modelo M1 ----------
def diseno(idx):
    t = idx.year + (idx.month - 0.5) / 12.0
    X = pd.DataFrame({"const": 1.0, "t": t - 2000.0,
                      "c1": np.cos(2 * np.pi * t), "s1": np.sin(2 * np.pi * t),
                      "c2": np.cos(4 * np.pi * t), "s2": np.sin(4 * np.pi * t)}, index=idx)
    return X


def refinar(mod, m):
    """v13: refina hasta el óptimo exacto para que el resultado no dependa del procesador.
    Prueba Newton y luego BFGS estricto; si ambos fallan o empeoran la verosimilitud, conserva el ajuste original."""
    for kw in (dict(method="newton", maxiter=200, tol=1e-12), dict(method="bfgs", maxiter=2000, gtol=1e-10)):
        try:
            r = mod.fit(start_params=m.params, disp=False, **kw)
            if np.isfinite(r.llf) and r.llf >= m.llf - 1e-9 and np.all(np.isfinite(r.bse)):
                return r
        except Exception:
            pass
    return m


def ajustar(y, extra=None):
    """M1.5: nivel = a + b t + armónicos anual/semestral (+ regresor) + ARMA(1,1), máxima verosimilitud."""
    X = diseno(y.index)
    if extra is not None:
        X["enso"] = extra.reindex(y.index).values
        ok = X["enso"].notna()
        y, X = y[ok], X[ok]
    mod = SARIMAX(y.values, exog=X.values, order=(1, 0, 1), trend="n")
    m = mod.fit(disp=False, maxiter=500)
    m = refinar(mod, m)
    nombres = list(X.columns) + ["ar1", "ma1", "sigma2"]
    par = dict(zip(nombres, m.params)); se = dict(zip(nombres, m.bse))
    return par, se, int(np.isfinite(y.values).sum()), m


def recortar(s, ini, fin):
    ini = s.index.min() if ini is None else pd.Period(ini, "M")
    return s[(s.index >= ini) & (s.index <= pd.Period(fin, "M"))]


def meses_nino_fuerte(o, umbral=1.5, minimo=3, cola=6):
    """M2b: ONI >= 1,5 °C al menos 3 temporadas seguidas, más 6 meses después."""
    marca = pd.Series(False, index=o.index)
    arriba = (o >= umbral).values
    i = 0
    while i < len(arriba):
        if arriba[i]:
            j = i
            while j < len(arriba) and arriba[j]:
                j += 1
            if j - i >= minimo:
                fin = min(len(arriba), j + cola)
                marca.iloc[i:fin] = True
            i = j
        else:
            i += 1
    return marca


# ---------- control de escalones (M1.3) ----------
def escalones():
    a, b = psmsl(544), psmsl(2348)
    d = (a - b).dropna()
    rod = d.rolling(12, center=True).median() - d.median()
    sostenido = (rod.abs() >= 30).astype(int)
    racha = sostenido.groupby((sostenido != sostenido.shift()).cumsum()).transform("sum") * sostenido
    lineas = ["# Control de escalones: La Libertad II (544) menos La Libertad III (2348), mm",
              f"meses comunes: {len(d)}  ({d.index.min()} a {d.index.max()})",
              f"mediana de la diferencia: {d.median():.1f} mm   desviación estándar: {d.std():.1f} mm",
              f"meses con mediana móvil de 12 meses desviada >= 30 mm: {int(sostenido.sum())}",
              f"tramos de >= 12 meses seguidos con esa desviación: {int((racha >= 12).sum())} meses"]
    if (racha >= 12).any():
        malos = racha[racha >= 12].index
        lineas.append(f"  primeros/últimos meses afectados: {malos.min()} ... {malos.max()}")
    (OUT / "f1_escalones.txt").write_text("\n".join(lineas) + "\n")
    print("\n".join(lineas))


# ---------- principal ----------
def main():
    escalones()
    O, N_cpc, N_er = oni(), nino12_cpc(), nino12_ersst()
    fuerte = meses_nino_fuerte(O)
    filas = []
    series = {sid: completitud(psmsl(sid)) for sid in ESTACIONES}
    for sid, nom in ESTACIONES.items():
        for vn, (ini, fin) in VENTANAS.items():
            y = recortar(series[sid], ini, fin)
            if y.notna().sum() < 120:
                continue
            casos = [("M1", None, None)]
            for lag in (0, 1, 2, 3):
                casos.append((f"M2a Niño1+2 ERSST lag{lag}", N_er.shift(lag), None))
                casos.append((f"M2a Niño1+2 CPC lag{lag}", N_cpc.shift(lag), None))
            casos.append(("M2a ONI lag0", O, None))
            casos.append(("M2b sin Niño fuerte", None, fuerte))
            for nombre, reg, excl in casos:
                yy = y.copy()
                if excl is not None:
                    yy[excl.reindex(yy.index).fillna(False).values] = np.nan
                if reg is not None and reg.reindex(yy.index).notna().sum() < 0.9 * yy.notna().sum():
                    continue  # el índice no cubre la ventana
                par, se, n, _ = ajustar(yy, reg)
                filas.append(dict(estacion=sid, nombre=nom, ventana=vn, metodo=nombre, meses=n,
                                  tendencia_mm_a=par["t"], ic95_mm_a=1.96 * se["t"],
                                  enso_mm_por_C=par.get("enso", np.nan),
                                  enso_ic95=1.96 * se["enso"] if "enso" in se else np.nan,
                                  ar1=par["ar1"], ma1=par["ma1"]))
    T = pd.DataFrame(filas)
    T.to_csv(OUT / "f1_tendencias.csv", index=False, float_format="%.3f")

    # ---------- M4: huella de cada El Niño ----------
    ev = []
    anoms = {}
    for sid, nom in ESTACIONES.items():
        y = recortar(series[sid], None, "2024-12")
        par, se, n, _ = ajustar(y)
        bruto = psmsl(sid)
        if sid == 2348:  # extender 2025-2026 con UHSLC entrega rápida, alineado por la mediana común
            r = uhslc_mensual_rapido()
            comun = bruto.dropna().index.intersection(r.index)
            off = float((bruto[comun] - r[comun]).median())
            ext = (r + off)[r.index > bruto.dropna().index.max()]
            bruto = pd.concat([bruto.dropna(), ext]).sort_index()
            bruto = bruto.reindex(pd.period_range(bruto.index.min(), bruto.index.max(), freq="M"))
            with open(OUT / "f1_escalones.txt", "a") as f:
                f.write(f"\n# Empalme 2348 + UHSLC entrega rápida (d091): {len(comun)} meses comunes, "
                        f"desplazamiento {off:.1f} mm, dispersión {float((bruto[comun]-r[comun]-off).std()):.1f} mm; "
                        f"meses añadidos: {ext.index.min()} a {ext.index.max()}\n")
        X = diseno(bruto.index)
        det = sum(par[k] * X[k] for k in ["const", "t", "c1", "s1", "c2", "s2"])
        a = (bruto - det) / 10.0  # cm
        anoms[nom] = a
        for e, (i0, i1) in EVENTOS.items():
            w = a[(a.index >= pd.Period(i0, "M")) & (a.index <= pd.Period(i1, "M"))].dropna()
            if len(w) < 3:
                continue
            fila = dict(estacion=sid, nombre=nom, evento=e, meses_con_dato=len(w),
                        pico_cm=round(w.max(), 1), mes_pico=str(w.idxmax()), ultimo_mes=str(w.index.max()))
            for u in (5, 10, 15):
                arriba = (w >= u).astype(int)
                rachas = arriba.groupby((arriba != arriba.shift()).cumsum()).sum()
                fila[f"duracion_meses_ge{u}cm"] = int(rachas.max()) if arriba.any() else 0
            ev.append(fila)
    E = pd.DataFrame(ev)
    E.to_csv(OUT / "f1_eventos.csv", index=False)
    A = pd.DataFrame(anoms)
    A.index = A.index.astype(str)
    A.to_csv(OUT / "f1_anomalias.csv", float_format="%.2f")

    # ---------- figura ----------
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    a = anoms["La Libertad III"]
    fig, ax = plt.subplots(figsize=(11, 4))
    x = a.index.year + (a.index.month - 0.5) / 12
    ax.plot(x, a.values, lw=0.8, color="#1f4e79")
    for e, (i0, i1) in EVENTOS.items():
        p0, p1 = pd.Period(i0, "M"), pd.Period(i1, "M")
        ax.axvspan(p0.year + (p0.month - 1) / 12, p1.year + p1.month / 12, color="#e9a23b", alpha=0.25, lw=0)
    ax.axhline(10, ls="--", lw=0.7, color="gray")
    ax.set_ylabel("anomalía (cm)")
    ax.set_title("La Libertad: nivel medio mensual sin tendencia ni ciclo estacional (M1 completa); franjas = El Niño")
    fig.tight_layout()
    fig.savefig(OUT / "f1_anomalia_la_libertad.png", dpi=130)

    pd.set_option("display.width", 200)
    print(T[T.metodo.isin(["M1", "M2a Niño1+2 ERSST lag0", "M2a Niño1+2 CPC lag0", "M2a ONI lag0", "M2b sin Niño fuerte"])]
          .to_string(index=False))
    print(E.to_string(index=False))


if __name__ == "__main__":
    main()

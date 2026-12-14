"""F2b — Prueba de cierre mareógrafo = altimetría − movimiento del suelo, con altimetría C3S (pre-registro v6).

Uso:  python scripts/f2b_cierre_c3s.py
Salidas: results/f2b_cierre.csv, results/f2b_series_mensuales.csv, results/f2b_cierre.png
"""
import gzip, pathlib, sys
import numpy as np, pandas as pd

R = pathlib.Path(__file__).resolve().parents[1]
RAW, OUT = R / "data" / "raw", R / "results"
sys.path.insert(0, str(pathlib.Path(__file__).parent))
from f1_tendencias import psmsl, completitud, ajustar

SITIOS = [("La Libertad", "la_libertad", 2348, "SEEC"), ("Santa Cruz", "galapagos_santa_cruz", 1472, "GLPS"),
          ("Santa Cruz (con Baltra-B)", "galapagos_santa_cruz", 1645, "GLPS")]


def alt_mensual(punto, col):
    d = pd.read_csv(RAW / "c3s" / "sla_c3s_vDT2021_la_libertad_santa_cruz_1993_2023.csv", parse_dates=["fecha"])
    d = d[d.punto == punto].set_index("fecha")[col] * 1000.0
    g = d.groupby(d.index.to_period("M"))
    m = g.mean()[g.size() >= 20]
    return m[m.index <= pd.Period("2023-08", "M")]


def gnss(nombre):
    out = []
    for l in gzip.open(RAW / "sirgas" / "SIRGAS2022_NEH.VEL.gz", "rt", errors="replace"):
        p = l.split()
        if len(p) >= 12 and p[1] == nombre:
            out.append((float(p[7]) * 1000, float(p[8]) * 1000, p[-2], p[-1]))
    return out


def tendencia(s, ini=None, fin=None):
    s = s.dropna()
    if ini: s = s[s.index >= pd.Period(ini, "M")]
    if fin: s = s[s.index <= pd.Period(fin, "M")]
    s = s.reindex(pd.period_range(s.index.min(), s.index.max(), freq="M"))
    par, se, n, _ = ajustar(s)
    return par["t"], se["t"], n


def main():
    filas, series = [], {}
    for nom, punto, sid, est in SITIOS:
        tg = completitud(psmsl(sid))
        for col in ("sla_m", "sla_media_1grado_m"):
            alt = alt_mensual(punto, col)
            comun = alt.index.intersection(tg.dropna().index)
            a, t = alt[comun], tg[comun]
            dif = a - t  # altimetría − mareógrafo = movimiento del suelo (+ = sube) + constante
            series[f"{nom}|{col}"] = dif
            ventanas = [("1993-2023 completa", None, None, None)]
            tramos = gnss(est)
            for vh, sig, i0, i1 in tramos:
                ventanas.append((f"tramo {est} {i0}..{i1}", i0, i1, (vh, sig)))
            if len(tramos) > 1 and len({round(t[0], 2) for t in tramos}) == 1:  # misma velocidad en todos los tramos
                ventanas.append((f"{est} todos los tramos {tramos[0][2]}..{tramos[-1][3]}", tramos[0][2], tramos[-1][3], tramos[0][:2]))
            for etiqueta, i0, i1, g in ventanas:
                f0 = f1 = None
                if i0:
                    f0 = (pd.Timestamp(i0) + pd.offsets.MonthBegin(1)).to_period("M")
                    f1 = (pd.Timestamp(i1) - pd.offsets.MonthEnd(1)).to_period("M")
                    if (f1 - f0).n < 24:
                        continue
                try:
                    b_a, s_a, n = tendencia(a, f0 and str(f0), f1 and str(f1))
                    b_t, s_t, _ = tendencia(t, f0 and str(f0), f1 and str(f1))
                    b_d, s_d, nd = tendencia(dif, f0 and str(f0), f1 and str(f1))
                except Exception as e:
                    print(nom, etiqueta, e); continue
                fila = dict(sitio=nom, altimetria=col, ventana=etiqueta, meses=nd,
                            alt_mm_a=b_a, alt_ic95=1.96 * s_a, mareografo_mm_a=b_t, mareografo_ic95=1.96 * s_t,
                            suelo_estimado_mm_a=b_d, suelo_estimado_sigma=s_d)
                if g:
                    vh, sig = g
                    lim = 2 * np.hypot(s_d, sig)
                    fila.update(gnss_mm_a=vh, gnss_sigma=sig, diferencia=b_d - vh, limite_2sigma=lim, cierra=bool(abs(b_d - vh) <= lim))
                filas.append(fila)
    T = pd.DataFrame(filas)
    T.to_csv(OUT / "f2b_cierre.csv", index=False, float_format="%.2f")
    S = pd.DataFrame(series); S.index = S.index.astype(str); S.index.name = None; S.to_csv(OUT / "f2b_series_mensuales.csv", float_format="%.1f")
    pd.set_option("display.width", 250); pd.set_option("display.max_columns", 30)
    print(T.to_string(index=False))

    import matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
    fig, ax = plt.subplots(2, 1, figsize=(11, 6), sharex=True)
    for k, nom in enumerate(("La Libertad", "Santa Cruz")):
        d = series[f"{nom}|sla_m"].dropna()
        x = d.index.year + (d.index.month - 0.5) / 12
        ax[k].plot(x, d.values - d.median(), lw=0.8)
        ax[k].plot(x, pd.Series(d.values - d.median()).rolling(13, center=True, min_periods=7).mean(), lw=2)
        ax[k].set_ylabel("altimetría − mareógrafo (mm)"); ax[k].set_title(f"{nom}: si el suelo sube, la curva sube")
        ax[k].grid(alpha=.3)
    ax[0].axvline(2016.29, color="k", ls="--", lw=0.8); ax[0].text(2016.4, ax[0].get_ylim()[1] * 0.8, "sismo 16-abr-2016")
    fig.tight_layout(); fig.savefig(OUT / "f2b_cierre.png", dpi=130)


if __name__ == "__main__":
    main()

"""F4b — Pleamares estimadas en Guayaquil-Río por transferencia desde La Libertad (pre-registro v5).

Uso:  python scripts/f4b_transferencia.py
Salidas: results/f4b_datum.csv, f4b_transferencia.csv, f4b_pleamares_gye.csv.gz, f4b_dias_umbral.csv,
         f4b_futuro.csv, f4b_dias_umbral.png
"""
import pathlib, warnings
import numpy as np, pandas as pd

warnings.filterwarnings("ignore")
R = pathlib.Path(__file__).resolve().parents[1]
RAW, OUT = R / "data" / "raw", R / "results"
UMBRALES = [4.3, 4.5, 4.7, 4.9]


def horaria():
    cols = ["y", "m", "d", "h", "v"]
    def leer(f):
        df = pd.read_csv(RAW / "uhslc" / f, header=None, names=cols)
        df = df[df.v > -32000]
        t = pd.to_datetime(dict(year=df.y, month=df.m, day=df.d, hour=df.h))
        return pd.Series(df.v.values / 1000.0, index=t)  # m, hora UTC
    rq, fa = leer("h091a_rq.csv.gz"), leer("h091_fast.csv.gz")
    s = pd.concat([rq, fa[fa.index > rq.index.max()]]).sort_index()
    return s[~s.index.duplicated()]


def inocar(puerto):
    d = pd.read_csv(RAW / "inocar" / "prediccion_mareas_2026-10-26_2026-12-13.csv")
    d = d[d.puerto == puerto].copy()
    d["t_utc"] = pd.to_datetime(d["fecha_hora_local_EC_UTC-5"]) + pd.Timedelta(hours=5)
    return d.rename(columns={"altura_m_sobre_MLWS": "h"})[["t_utc", "h", "tipo"]].reset_index(drop=True)


def extremos(serie_min, tipo="pleamar"):
    """Extremos locales de una serie a 1 minuto (máximos o mínimos en ventanas de ±3 h)."""
    v = serie_min.values; w = 180
    out = []
    for i in range(w, len(v) - w):
        seg = v[i - w:i + w + 1]
        if (tipo == "pleamar" and v[i] == seg.max()) or (tipo == "bajamar" and v[i] == seg.min()):
            if not out or (serie_min.index[i] - out[-1][0]) > pd.Timedelta(hours=4):
                out.append((serie_min.index[i], v[i]))
    return pd.DataFrame(out, columns=["t_utc", "h"])


def main():
    import utide
    s = horaria()
    cal = s["2016-01-01":"2025-12-31"]
    coef = utide.solve(cal.index.to_pydatetime(), cal.values, lat=-2.2, method="ols", conf_int="none", verbose=False)

    def predecir(idx):
        return pd.Series(utide.reconstruct(idx.to_pydatetime(), coef, verbose=False).h, index=idx)

    # ---- 1. dátum en La Libertad ----
    idx = pd.date_range("2026-10-25", "2026-12-15", freq="1min")
    pred = predecir(idx)
    filas = []
    for tipo in ("pleamar", "bajamar"):
        ex = extremos(pred, tipo); ino = inocar("libertad"); ino = ino[ino.tipo == tipo]
        for _, r in ino.iterrows():
            dtm = (ex.t_utc - r.t_utc).abs()
            if dtm.min() <= pd.Timedelta(hours=2):
                j = dtm.idxmin()
                filas.append(dict(tipo=tipo, t_inocar=r.t_utc, h_inocar=r.h, h_utide=ex.h[j],
                                  desfase_min=(ex.t_utc[j] - r.t_utc).total_seconds() / 60))
    Dt = pd.DataFrame(filas); Dt["dif"] = Dt.h_inocar - Dt.h_utide
    off = Dt[Dt.tipo == "pleamar"].dif.median()
    resumen_dt = Dt.groupby("tipo").agg(n=("dif", "size"), dif_mediana=("dif", "median"), dif_sd=("dif", "std"),
                                        desfase_mediano_min=("desfase_min", "median")).reset_index()
    rango_ino = Dt[Dt.tipo == "pleamar"].h_inocar.mean() - Dt[Dt.tipo == "bajamar"].h_inocar.mean()
    rango_ut = Dt[Dt.tipo == "pleamar"].h_utide.mean() - Dt[Dt.tipo == "bajamar"].h_utide.mean()
    resumen_dt["rango_medio_inocar_m"] = rango_ino; resumen_dt["rango_medio_utide_m"] = rango_ut
    resumen_dt["desplazamiento_UHSLC_a_MLWS_m"] = off
    resumen_dt.to_csv(OUT / "f4b_datum.csv", index=False, float_format="%.3f")
    print(resumen_dt.to_string(index=False))

    # ---- 2. transferencia ----
    g, l = inocar("guayas"), inocar("libertad")
    g, l = g[g.tipo == "pleamar"], l[l.tipo == "pleamar"]
    pares = []
    for _, r in g.iterrows():
        cand = l[(l.t_utc < r.t_utc) & (l.t_utc >= r.t_utc - pd.Timedelta(hours=6)) & (l.t_utc <= r.t_utc - pd.Timedelta(hours=2))]
        if len(cand):
            c = cand.iloc[-1]
            pares.append(dict(t_gye=r.t_utc, h_gye=r.h, t_ll=c.t_utc, h_ll=c.h, retraso_h=(r.t_utc - c.t_utc).total_seconds() / 3600))
    P = pd.DataFrame(pares)
    cal_m = P.t_gye < pd.Timestamp("2026-11-20 05:00")
    b, a = np.polyfit(P.h_ll[cal_m], P.h_gye[cal_m], 1)
    P["h_gye_est"] = a + b * P.h_ll; P["error"] = P.h_gye_est - P.h_gye
    val = P[~cal_m]
    T = pd.DataFrame([dict(a=a, b=b, n_calibracion=int(cal_m.sum()), n_validacion=len(val),
                           rmse_validacion_m=float(np.sqrt((val.error ** 2).mean())), error_max_validacion_m=float(val.error.abs().max()),
                           retraso_mediano_h=float(P.retraso_h.median()))])
    T.to_csv(OUT / "f4b_transferencia.csv", index=False, float_format="%.3f")
    print(T.to_string(index=False))

    # ---- 3. serie estimada de pleamares en Guayaquil ----
    s93 = s["1993-01-01":]
    astro = predecir(s93.index)
    resid = s93 - astro
    ciclo = ((s93.index - pd.Timestamp("1993-01-01")) / pd.Timedelta(hours=12.4206)).astype(int)
    df = pd.DataFrame({"h": s93.values, "astro": astro.values, "resid": resid.values, "ciclo": ciclo}, index=s93.index)
    i_max = df.groupby("ciclo").h.idxmax()
    cuenta = df.groupby("ciclo").h.size()
    i_max = i_max[cuenta[i_max.index] >= 10]
    hw = df.loc[i_max.values].copy()
    hw["astro_hw"] = df.groupby("ciclo").astro.max().loc[hw.ciclo].values
    hw["anom"] = hw.h - hw.astro_hw
    hw["h_ll_mlws"] = hw.astro_hw + off
    hw["gye_c1"] = a + b * hw.h_ll_mlws + 1.0 * hw.anom
    hw["gye_cb"] = a + b * hw.h_ll_mlws + b * hw.anom
    hw["gye_astro"] = a + b * hw.h_ll_mlws
    hw.index = hw.index - pd.Timedelta(hours=5)  # hora de Ecuador, para contar días locales
    hw[["h", "astro_hw", "anom", "gye_astro", "gye_c1", "gye_cb"]].to_csv(OUT / "f4b_pleamares_gye.csv.gz", float_format="%.3f")

    # ---- 4. días por año sobre umbral ----
    filas = []
    horas_anio = s93.groupby(s93.index.year).size()
    for anio, gr in hw.groupby(hw.index.year):
        if anio not in horas_anio.index:
            continue
        horas = int(horas_anio[anio])
        fila = dict(anio=anio, cobertura=round(horas / 8760, 2))
        for col in ("gye_astro", "gye_c1", "gye_cb"):
            dmax = gr[col].groupby(gr.index.date).max()
            for u in UMBRALES:
                fila[f"{col}_ge{u}"] = int((dmax >= u).sum())
        filas.append(fila)
    Dd = pd.DataFrame(filas); Dd.to_csv(OUT / "f4b_dias_umbral.csv", index=False)
    print(Dd[["anio", "cobertura"] + [f"gye_c1_ge{u}" for u in UMBRALES] + ["gye_astro_ge4.5"]].to_string(index=False))

    # ---- 5. futuro ----
    base = hw["2005":"2024"].copy()
    tt = (base.index - pd.Timestamp("2024-12-31")) / pd.Timedelta(days=365.25)
    pend = np.polyfit(tt, base.gye_c1, 1)[0]
    base["det"] = base.gye_c1 - pend * tt
    proj = pd.read_csv(OUT / "f5_ar6_proyecciones.csv")
    vh_gyec = pd.read_csv(OUT / "f5_ar6_variante_suelo.csv").query("suelo.str.startswith('GYEC')").vh_mm_a.iloc[0]

    def ar6(var, anio):  # mediana en mm respecto a 1995-2014, interpolada linealmente entre años del AR6
        g = proj[(proj.psmsl == 544) & (proj.variable == var) & (proj.cuantil == 0.5)].set_index("anio").mm.sort_index()
        return float(np.interp(anio, g.index, g.values))

    fut = []
    n_anios = 20
    for ssp in ("ssp245", "ssp585"):
        for anio in (2050, 2100):
            d_ar6 = ar6(f"total_{ssp}", anio) - ar6(f"total_{ssp}", 2024)
            d_vlm = ar6("vlm", anio) - ar6("vlm", 2024)
            d_gy = d_ar6 - d_vlm - vh_gyec * (anio - 2024)   # suelo AR6 reemplazado por GYEC (hipotético)
            for etiqueta, dmm in (("AR6 La Libertad", d_ar6), ("con hundimiento GYEC (hipotético)", d_gy)):
                fila = dict(ssp=ssp, anio=anio, caso=etiqueta, ascenso_desde_2024_m=round(dmm / 1000, 3))
                for u in UMBRALES:
                    dmax = (base.det + dmm / 1000).groupby(base.index.date).max()
                    fila[f"dias_por_anio_ge{u}"] = round((dmax >= u).sum() / n_anios, 1)
                fut.append(fila)
    hoy = dict(ssp="—", anio=2024, caso="nivel 2024 (base 2005–2024 sin tendencia)", ascenso_desde_2024_m=0.0)
    for u in UMBRALES:
        hoy[f"dias_por_anio_ge{u}"] = round((base.det.groupby(base.index.date).max() >= u).sum() / n_anios, 1)
    F = pd.DataFrame([hoy] + fut); F.to_csv(OUT / "f4b_futuro.csv", index=False)
    print(F.to_string(index=False))

    import matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
    fig, ax = plt.subplots(figsize=(10, 4))
    for u in UMBRALES:
        ax.plot(Dd.anio, Dd[f"gye_c1_ge{u}"], marker="o", ms=3, label=f"≥ {u} m")
    ax.set_ylabel("días por año"); ax.legend(); ax.grid(alpha=.3)
    ax.set_title("Guayaquil-Río: días con pleamar estimada sobre cada umbral (transferencia desde La Libertad, c = 1)")
    fig.tight_layout(); fig.savefig(OUT / "f4b_dias_umbral.png", dpi=130)


if __name__ == "__main__":
    main()

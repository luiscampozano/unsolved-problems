"""F7c — Complementariedad con caudal OBSERVADO del INAMHI 1994–2013 (anuarios
con texto; F7a/F7b). Es una segunda muestra observada, INDEPENDIENTE de
CENACE (otras estaciones, otras fuentes, otros años).

Estaciones (elegidas antes de calcular: régimen natural, cerca de las cuencas
de las centrales):
  Amazonía: H0894 Paute en Paute (aguas arriba de Mazar), H0889 Zamora DJ Sabanilla
            (cuenca de Delsitanisagua)
  Pacífico sur:   H0530 Jubones en Ushcurrumi (aguas abajo de Minas San Francisco)
  Pacífico norte: H0161 Toachi AJ Pilatón (cuenca de Toachi-Pilatón), H0347 Quevedo en Quevedo
  (Daule en La Capilla NO se usa: está regulado por la presa Daule-Peripa desde 1988.)
Mismos índices que F4a (r crudo, r de anomalías, P(sequía Pacífico | sequía Amazonía)
con percentil 20) e IC 90 % por bootstrap de años (2.000; semilla 20261210).
Además: correlación de anomalías con ONI y Niño 1+2 (desfase 0–6 meses).
Salidas: results/f7c_pares.csv, results/f7c_enso.csv
"""
from pathlib import Path
import numpy as np, pandas as pd

BASE = Path(__file__).resolve().parents[1]
R = BASE / "results"
AMAZ = {"H0894": "Paute en Paute", "H0889": "Zamora DJ Sabanilla"}
PACI = {"H0530": "Jubones en Ushcurrumi (sur)", "H0161": "Toachi AJ Pilatón (norte)", "H0347": "Quevedo en Quevedo (norte)"}
SEMILLA, NBOOT, U = 20261210, 2000, -0.8416
d = pd.read_csv(R / "inamhi_caudal_mensual.csv")
d = d[~d.duplicado & d.codigo.isin(list(AMAZ) + list(PACI)) & d.anio.between(1994, 2013)]
w = d.pivot_table(index=["anio", "mes"], columns="codigo", values="q_m3s")
Z = w.apply(lambda s: (s - s.groupby(level="mes").transform("mean")) / s.groupby(level="mes").transform("std"))


def marcar_sequia(df, a, p):
    """R1 (auditoría, hallazgo 3): sequía = caudal < percentil 20 EMPÍRICO de su mes calendario,
    en la muestra común del par; y anomalía logarítmica (log Q − media del log del mes)."""
    m = df.index.get_level_values("mes")
    for c, s in [(a, "sa"), (p, "sp")]:
        q20 = df[c].groupby(m).transform(lambda x: x.quantile(0.2))
        df[s] = df[c] < q20
        lg = np.log(df[c].clip(lower=1e-3))
        df["l" + s[1]] = lg - lg.groupby(m).transform("mean")
    return df


def stats(df, a, p):
    da, dp = df.sa, df.sp   # R1: percentil 20 empírico por mes calendario
    return dict(r_crudo=np.corrcoef(df[a], df[p])[0, 1], r_anom=np.corrcoef(df.za, df.zp)[0, 1],
                r_anom_log=np.corrcoef(df.la, df.lp)[0, 1],
                p_P_dado_A=(da & dp).sum() / max(da.sum(), 1))


rng = np.random.default_rng(SEMILLA)
filas = []
for a in AMAZ:
    for p in PACI:
        df = pd.concat([w[[a, p]], Z[a].rename("za"), Z[p].rename("zp")], axis=1).dropna()
        df = marcar_sequia(df, a, p)
        anios = df.index.get_level_values("anio").unique().to_numpy()
        if len(df) < 48:
            continue
        b = stats(df, a, p)
        por = {y: df.xs(y, level="anio", drop_level=False) for y in anios}
        bs = pd.DataFrame([stats(pd.concat([por[y] for y in rng.choice(anios, len(anios))]), a, p) for _ in range(NBOOT)])
        clim = df.groupby(level="mes")[[a, p]].mean()
        fila = dict(amazonia=AMAZ[a], pacifico=PACI[p], n_meses=len(df), n_anios=len(anios),
                    pico_A=int(clim[a].idxmax()), pico_P=int(clim[p].idxmax()))
        for k, v in b.items():
            fila[k] = v; fila[k + "_ic05"], fila[k + "_ic95"] = bs[k].quantile([0.05, 0.95])
        filas.append(fila)
pares = pd.DataFrame(filas); pares.to_csv(R / "f7c_pares.csv", index=False, float_format="%.3f")

oni = pd.read_csv(BASE / "data/raw/noaa/oni.ascii.txt", sep=r"\s+")
SEAS = ["DJF", "JFM", "FMA", "MAM", "AMJ", "MJJ", "JJA", "JAS", "ASO", "SON", "OND", "NDJ"]
oni["mes"] = oni.SEAS.map({s: i + 1 for i, s in enumerate(SEAS)})
oni = oni.rename(columns={"YR": "anio", "ANOM": "oni"}).set_index(["anio", "mes"]).oni
n12 = pd.read_csv(BASE / "data/raw/noaa/sstoi.indices", sep=r"\s+")
n12.columns = ["anio", "mes", "n12", "n12a", "n3", "n3a", "n4", "n4a", "n34", "n34a"]
n12 = n12.set_index(["anio", "mes"]).n12a
idx = pd.concat([oni, n12], axis=1).sort_index()
filas = []
for c in Z.columns:
    for nom in ["oni", "n12a"]:
        for lag in range(7):
            j = pd.concat([Z[c], idx[nom].shift(lag)], axis=1).dropna()
            if len(j) > 36:
                filas.append(({**AMAZ, **PACI}[c], nom, lag, len(j), np.corrcoef(j.iloc[:, 0], j.iloc[:, 1])[0, 1]))
enso = pd.DataFrame(filas, columns=["estacion", "indice", "desfase", "n", "r"]); enso.to_csv(R / "f7c_enso.csv", index=False, float_format="%.3f")
pd.set_option("display.width", 250)
print(pares[["amazonia", "pacifico", "n_anios", "pico_A", "pico_P", "r_crudo", "r_crudo_ic05", "r_crudo_ic95", "r_anom",
             "r_anom_ic05", "r_anom_ic95", "p_P_dado_A", "p_P_dado_A_ic05", "p_P_dado_A_ic95"]].round(2).to_string(index=False))
print(enso.loc[enso.groupby(["estacion", "indice"]).r.apply(lambda x: x.abs().idxmax())].round(2).to_string(index=False))

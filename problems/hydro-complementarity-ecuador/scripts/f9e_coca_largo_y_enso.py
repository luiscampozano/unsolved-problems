"""F9e (pre-registrado, diario sesión 3):
(a) ¿Los afluentes altos del Coca se secaban junto con el Paute? INAMHI 1994–2013:
    H0731 Cosanga AJ Quijos, H0719 Quijos DJ Oyacachi, H0721 Jatunyacu DJ Iloculín (alto Napo)
    frente a H0894 Paute en Paute. Índices como F7c (r crudo, r de anomalías, P(B seco | A seco)
    con percentil 20 empírico por mes calendario; corregido por la auditoría, R1), IC 90 % por bootstrap de años (2000, semilla 20261210).
(b) Anomalías mensuales estandarizadas de Coca Codo, Agoyán y Mazar (CELEC diario → mensual,
    2016–2026) frente a ONI y Niño 1+2, desfase 0–6 meses.
Salidas: results/f9e_pares_inamhi.csv, results/f9e_enso_celec.csv
"""
from pathlib import Path
import numpy as np, pandas as pd

BASE = Path(__file__).resolve().parents[1]; R = BASE / "results"
SEMILLA, NBOOT, U = 20261210, 2000, -0.8416
NORTE = {"H0731": "Cosanga AJ Quijos (alto Coca)", "H0719": "Quijos DJ Oyacachi (alto Coca)", "H0721": "Jatunyacu DJ Iloculín (alto Napo)"}
SUR = {"H0894": "Paute en Paute"}
d = pd.read_csv(R / "inamhi_caudal_mensual.csv")
d = d[~d.duplicado & d.codigo.isin(list(NORTE) + list(SUR)) & d.anio.between(1994, 2013)]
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


def stats(df, a, b):
    da, db = df.sa, df.sp   # R1: percentil 20 empírico por mes calendario
    return dict(r_crudo=np.corrcoef(df[a], df[b])[0, 1], r_anom=np.corrcoef(df.za, df.zb)[0, 1],
                r_anom_log=np.corrcoef(df.la, df.lp)[0, 1],
                p_B_dado_A=(da & db).sum() / max(da.sum(), 1))


rng = np.random.default_rng(SEMILLA); filas = []
for a in SUR:
    for b in NORTE:
        df = pd.concat([w[[a, b]], Z[a].rename("za"), Z[b].rename("zb")], axis=1).dropna()
        df = marcar_sequia(df, a, b)
        anios = df.index.get_level_values("anio").unique().to_numpy()
        if len(df) < 48:
            print("pocos datos:", b, len(df)); continue
        s = stats(df, a, b)
        por = {y: df.xs(y, level="anio", drop_level=False) for y in anios}
        bs = pd.DataFrame([stats(pd.concat([por[y] for y in rng.choice(anios, len(anios))]), a, b) for _ in range(NBOOT)])
        fila = dict(A=SUR[a], B=NORTE[b], n_meses=len(df), n_anios=len(anios))
        for k, v in s.items():
            fila[k] = v; fila[k + "_ic05"], fila[k + "_ic95"] = bs[k].quantile([0.05, 0.95])
        filas.append(fila)
pares = pd.DataFrame(filas); pares.to_csv(R / "f9e_pares_inamhi.csv", index=False, float_format="%.3f")
pd.set_option("display.width", 250)
print("(a) INAMHI 1994–2013 (independencia: P = 0,20)\n", pares.round(2).to_string(index=False))

oni = pd.read_csv(BASE / "data/raw/noaa/oni.ascii.txt", sep=r"\s+")
SEAS = ["DJF", "JFM", "FMA", "MAM", "AMJ", "MJJ", "JJA", "JAS", "ASO", "SON", "OND", "NDJ"]
oni["mes"] = oni.SEAS.map({s: i + 1 for i, s in enumerate(SEAS)})
oni = oni.rename(columns={"YR": "anio", "ANOM": "oni"}).set_index(["anio", "mes"]).oni
n12 = pd.read_csv(BASE / "data/raw/noaa/sstoi.indices", sep=r"\s+")
n12.columns = ["anio", "mes", "n12", "n12a", "n3", "n3a", "n4", "n4a", "n34", "n34a"]
idx = pd.concat([oni, n12.set_index(["anio", "mes"]).n12a], axis=1).sort_index()
c = pd.read_csv(R / "celec_coca_ago_man_diario.csv", parse_dates=["fecha"]).set_index("fecha")
filas = []
for col, nom in [("q_coca", "Coca Codo"), ("q_agoyan", "Agoyán"), ("q_mazar", "Mazar"), ("q_manduriacu", "Manduriacu")]:
    s = c[col].dropna(); s = s[s > 0]
    n = s.groupby([s.index.year, s.index.month]).size(); m = s.groupby([s.index.year, s.index.month]).mean()[n >= 25]
    m.index.names = ["anio", "mes"]
    z = (m - m.groupby(level="mes").transform("mean")) / m.groupby(level="mes").transform("std")
    for ind in ["oni", "n12a"]:
        for lag in range(7):
            j = pd.concat([z, idx[ind].groupby(level=[0, 1]).first().shift(lag)], axis=1).dropna()
            filas.append((nom, ind, lag, len(j), np.corrcoef(j.iloc[:, 0], j.iloc[:, 1])[0, 1]))
enso = pd.DataFrame(filas, columns=["central", "indice", "desfase", "n", "r"])
enso.to_csv(R / "f9e_enso_celec.csv", index=False, float_format="%.3f")
print("\n(b) r máximo en valor absoluto por central e índice (CELEC 2016–2026):")
print(enso.loc[enso.groupby(["central", "indice"]).r.apply(lambda x: x.abs().idxmax())].round(2).to_string(index=False))

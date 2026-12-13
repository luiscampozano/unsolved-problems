"""F4a — Complementariedad entre vertientes con CAUDAL OBSERVADO (CENACE,
2012–2025; serie maestra F1c). Nivel agua, no energía (el gemelo F2 aún no
pasa su puerta, así que aquí no se habla de GWh).

Para cada par (central amazónica A, central del Pacífico P), con los meses en
que ambas tienen dato:
  r_crudo     correlación de Pearson de los caudales mensuales. Negativa =
              opuestas por temporada (lo que se suele llamar complementariedad).
  r_anom      correlación de las ANOMALÍAS estandarizadas (z = (Q − media del
              mes)/desv. del mes). Positiva = cuando a una le va mal en un mes,
              a la otra también: los años malos coinciden.
  p_ambas     fracción de meses en que AMBAS están en sequía (caudal bajo el percentil
              20 empírico de su mes calendario; corregido por la auditoría, R1).
  p_indep     lo que se esperaría si fueran independientes (pA · pP).
  p_P_dado_A  probabilidad de que el Pacífico esté en sequía dado que la
              Amazonía lo está. Si fuera independiente, ≈ 0,20.
  desfase     diferencia en meses entre el pico estacional de A y el de P.
Intervalos de confianza al 90 %: bootstrap por AÑOS completos (2.000
remuestreos; semilla fija 20261210), que respeta la dependencia entre meses.

ENSO: correlación entre la anomalía z de cada central y el ONI (NOAA) y el
índice Niño 1+2 con desfases de 0 a 6 meses (el índice va antes).

Salidas: results/f4a_pares.csv, results/f4a_enso.csv
"""
from pathlib import Path
import numpy as np, pandas as pd

BASE = Path(__file__).resolve().parents[1]
R = BASE / "results"
SEMILLA, NBOOT, UMBRAL = 20261210, 2000, -0.8416   # z del percentil 20
AMAZ = ["Paute natural", "Coca Codo Sinclair", "Agoyán", "Delsitanisagua"]
PACI = ["Daule-Peripa", "Minas San Francisco"]

q = pd.read_csv(R / "caudal_mensual_maestra.csv")
q = q[q.anio.between(2012, 2025)]
w = q.pivot_table(index=["anio", "mes"], columns="central", values="q_m3s")


def z(s):
    g = s.groupby(level="mes")
    return (s - g.transform("mean")) / g.transform("std")


Z = w.apply(z)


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
    x, y, za, zp = df[a], df[p], df["za"], df["zp"]
    da, dp = df["sa"], df["sp"]
    pa, pp = da.mean(), dp.mean()
    return dict(r_crudo=np.corrcoef(x, y)[0, 1], r_anom=np.corrcoef(za, zp)[0, 1],
                r_anom_log=np.corrcoef(df["la"], df["lp"])[0, 1],
                p_ambas=(da & dp).mean(), p_indep=pa * pp,
                p_P_dado_A=(da & dp).sum() / max(da.sum(), 1))


rng = np.random.default_rng(SEMILLA)
filas = []
for a in AMAZ:
    for p in PACI:
        df = pd.concat([w[[a, p]], Z[a].rename("za"), Z[p].rename("zp")], axis=1).dropna()
        df = df[df.groupby(level="anio")[a].transform("size") == 12]   # solo años completos
        df = marcar_sequia(df, a, p)
        anios = df.index.get_level_values("anio").unique().to_numpy()
        if len(anios) < 4:
            continue
        base = stats(df, a, p)
        clim = df.groupby(level="mes")[[a, p]].mean()
        desfase = (int(clim[p].idxmax()) - int(clim[a].idxmax())) % 12
        boot = []
        for _ in range(NBOOT):
            s = rng.choice(anios, len(anios), replace=True)
            boot.append(stats(pd.concat([df.xs(y, level="anio", drop_level=False) for y in s]), a, p))
        boot = pd.DataFrame(boot)
        fila = dict(amazonia=a, pacifico=p, anios=f"{anios.min()}-{anios.max()}", n_anios=len(anios),
                    pico_A=int(clim[a].idxmax()), pico_P=int(clim[p].idxmax()), desfase_meses=desfase)
        for k, v in base.items():
            fila[k] = v
            fila[k + "_ic05"], fila[k + "_ic95"] = boot[k].quantile([0.05, 0.95])
        filas.append(fila)
pares = pd.DataFrame(filas)
pares.to_csv(R / "f4a_pares.csv", index=False, float_format="%.3f")

# ---- ENSO
oni = pd.read_csv(BASE / "data/raw/noaa/oni.ascii.txt", sep=r"\s+")
SEAS = ["DJF", "JFM", "FMA", "MAM", "AMJ", "MJJ", "JJA", "JAS", "ASO", "SON", "OND", "NDJ"]
# convención CPC: la temporada DJF del año YR está centrada en enero de YR, ..., NDJ en diciembre de YR
oni["mes"] = oni.SEAS.map({s: i + 1 for i, s in enumerate(SEAS)})
oni = oni.rename(columns={"YR": "anio", "ANOM": "oni"}).set_index(["anio", "mes"]).oni
n12 = pd.read_csv(BASE / "data/raw/noaa/sstoi.indices", sep=r"\s+")
n12.columns = ["anio", "mes", "n12", "n12_anom", "n3", "n3_anom", "n4", "n4_anom", "n34", "n34_anom"]
n12 = n12.set_index(["anio", "mes"]).n12_anom
idx = pd.concat([oni, n12], axis=1).sort_index()
filas = []
for c in AMAZ + PACI:
    s = Z[c].dropna()
    for nombre in ["oni", "n12_anom"]:
        for lag in range(0, 7):
            ind = idx[nombre].shift(lag)                  # índice de 'lag' meses antes
            j = pd.concat([s, ind], axis=1).dropna()
            if len(j) > 24:
                filas.append((c, "Amazonía" if c in AMAZ else "Pacífico", nombre, lag, len(j),
                              np.corrcoef(j.iloc[:, 0], j.iloc[:, 1])[0, 1]))
enso = pd.DataFrame(filas, columns=["central", "vertiente", "indice", "desfase_meses", "n", "r"])
enso.to_csv(R / "f4a_enso.csv", index=False, float_format="%.3f")

pd.set_option("display.width", 250)
cols = ["amazonia", "pacifico", "anios", "pico_A", "pico_P", "r_crudo", "r_crudo_ic05", "r_crudo_ic95",
        "r_anom", "r_anom_ic05", "r_anom_ic95", "p_ambas", "p_indep", "p_P_dado_A", "p_P_dado_A_ic05", "p_P_dado_A_ic95"]
print(pares[cols].round(2).to_string(index=False))
print()
print(enso.loc[enso.groupby(["central", "indice"]).r.apply(lambda x: x.abs().idxmax())].round(2).to_string(index=False))

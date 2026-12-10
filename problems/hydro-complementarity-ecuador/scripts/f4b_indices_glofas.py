"""F4b — Complementariedad y sequías con SERIES LARGAS (GloFAS corregido,
1984–2025). Solo se usan centrales cuya validación F3b cumple KGE corregido
≥ 0,5 en 2023–2025 (criterio de la hoja de ruta). Resultados SEPARADOS de los
de caudal observado (F4a): esto es reanálisis, no medición.

Además de los índices de F4a (r_crudo, r_anom, p_ambas, p_P_dado_A):
  - años secos: media anual estandarizada < −0,84 (20 % más seco);
    se listan los años en que ambas vertientes fueron secas a la vez;
  - compuestos ENSO: anomalía estandarizada media de cada central en
    sep–dic (estiaje amazónico) según la fase del ONI de ese período
    (Niño ≥ +0,5; Niña ≤ −0,5; neutro) y en años de "Niño costero"
    (Niño 1+2 medio de sep–dic ≥ +1,0 °C).
Intervalos 90 %: bootstrap por años (2.000; semilla 20261210).
Salidas: results/f4b_pares.csv, results/f4b_anios_secos.csv, results/f4b_enso_compuestos.csv
"""
from pathlib import Path
import numpy as np, pandas as pd

BASE = Path(__file__).resolve().parents[1]
R = BASE / "results"
SEMILLA, NBOOT, UMBRAL = 20261210, 2000, -0.8416
AMAZ = ["Paute natural", "Mazar", "Coca Codo Sinclair", "Agoyán", "Delsitanisagua"]
PACI = ["Daule-Peripa", "Minas San Francisco"]

val = pd.read_csv(R / "f3b_validacion.csv")
# criterio doble (diario): KGE corregido ≥ 0,5 en validación Y r de anomalías ≥ 0,5 en calibración
ok_v = set(val[(val.periodo.str.startswith("val")) & (val.kge_corregido >= 0.5)].central)
ok_c = set(val[(val.periodo.str.startswith("cal")) & (val.r_anomalias >= 0.5)].central)
ok = ok_v & ok_c
g = pd.read_csv(R / "glofas_mensual_corregido.csv")
g = g[g.central.isin(ok) & g.anio.between(1984, 2025)]
w = g.pivot_table(index=["anio", "mes"], columns="central", values="q_glofas_corr")
Z = w.apply(lambda s: (s - s.groupby(level="mes").transform("mean")) / s.groupby(level="mes").transform("std"))
amaz = [c for c in AMAZ if c in w]; paci = [c for c in PACI if c in w]
print("Centrales que pasan F3 (KGE val ≥ 0,5 y r_anom cal ≥ 0,5):", sorted(ok))


def stats(df, a, p):
    da, dp = df["za"] < UMBRAL, df["zp"] < UMBRAL
    return dict(r_crudo=np.corrcoef(df[a], df[p])[0, 1], r_anom=np.corrcoef(df.za, df.zp)[0, 1],
                p_ambas=(da & dp).mean(), p_indep=da.mean() * dp.mean(),
                p_P_dado_A=(da & dp).sum() / max(da.sum(), 1))


rng = np.random.default_rng(SEMILLA)
filas = []
for a in amaz:
    for p in paci:
        df = pd.concat([w[[a, p]], Z[a].rename("za"), Z[p].rename("zp")], axis=1).dropna()
        anios = df.index.get_level_values("anio").unique().to_numpy()
        base = stats(df, a, p)
        por_anio = {y: df.xs(y, level="anio", drop_level=False) for y in anios}
        boot = pd.DataFrame([stats(pd.concat([por_anio[y] for y in rng.choice(anios, len(anios))]), a, p)
                             for _ in range(NBOOT)])
        fila = dict(amazonia=a, pacifico=p, anios=f"{anios.min()}-{anios.max()}", n_anios=len(anios))
        for k, v in base.items():
            fila[k] = v; fila[k + "_ic05"], fila[k + "_ic95"] = boot[k].quantile([0.05, 0.95])
        filas.append(fila)
pares = pd.DataFrame(filas)
pares.to_csv(R / "f4b_pares.csv", index=False, float_format="%.3f")

# años secos (media anual estandarizada)
an = w.groupby(level="anio").mean()
an = an[w.groupby(level="anio").size() == 12]
za = (an - an.mean()) / an.std()
secos = za.apply(lambda s: s < UMBRAL)
secos_am = secos[amaz].any(axis=1) if amaz else pd.Series(dtype=bool)
filas = []
for y in za.index:
    filas.append(dict(anio=y, **{f"z_{c}": round(za.loc[y, c], 2) for c in za.columns},
                      seco_amazonia=[c for c in amaz if secos.loc[y, c]],
                      seco_pacifico=[c for c in paci if secos.loc[y, c]]))
sec = pd.DataFrame(filas)
sec.to_csv(R / "f4b_anios_secos.csv", index=False)

# compuestos ENSO en sep–dic
oni = pd.read_csv(BASE / "data/raw/noaa/oni.ascii.txt", sep=r"\s+")
SEAS = ["DJF", "JFM", "FMA", "MAM", "AMJ", "MJJ", "JJA", "JAS", "ASO", "SON", "OND", "NDJ"]
oni["mes"] = oni.SEAS.map({s: i + 1 for i, s in enumerate(SEAS)})
oni = oni.rename(columns={"YR": "anio", "ANOM": "oni"})
n12 = pd.read_csv(BASE / "data/raw/noaa/sstoi.indices", sep=r"\s+")
n12.columns = ["anio", "mes", "n12", "n12a", "n3", "n3a", "n4", "n4a", "n34", "n34a"]
sd_oni = oni[oni.mes.between(9, 12)].groupby("anio").oni.mean()
sd_n12 = n12[n12.mes.between(9, 12)].groupby("anio").n12a.mean()
zsd = Z[Z.index.get_level_values("mes") >= 9].groupby(level="anio").mean()
fase = pd.Series(np.where(sd_oni >= 0.5, "El Niño", np.where(sd_oni <= -0.5, "La Niña", "Neutro")), index=sd_oni.index)
filas = []
for c in zsd.columns:
    s = zsd[c].dropna()
    for nombre, mask in [("El Niño (ONI)", fase.reindex(s.index) == "El Niño"),
                         ("La Niña (ONI)", fase.reindex(s.index) == "La Niña"),
                         ("Neutro (ONI)", fase.reindex(s.index) == "Neutro"),
                         ("Niño costero (Niño1+2 ≥ 1)", sd_n12.reindex(s.index) >= 1.0)]:
        x = s[mask.fillna(False).to_numpy()]
        if len(x) >= 2:
            bs = [rng.choice(x.to_numpy(), len(x)).mean() for _ in range(NBOOT)]
            filas.append((c, "Amazonía" if c in AMAZ else "Pacífico", nombre, len(x), ",".join(map(str, x.index)),
                          x.mean(), np.quantile(bs, 0.05), np.quantile(bs, 0.95)))
comp = pd.DataFrame(filas, columns=["central", "vertiente", "condicion", "n_anios", "anios", "z_sepdic_medio", "ic05", "ic95"])
comp.to_csv(R / "f4b_enso_compuestos.csv", index=False, float_format="%.3f")

pd.set_option("display.width", 250)
print(pares[["amazonia", "pacifico", "anios", "r_crudo", "r_crudo_ic05", "r_crudo_ic95", "r_anom", "r_anom_ic05",
             "r_anom_ic95", "p_P_dado_A", "p_P_dado_A_ic05", "p_P_dado_A_ic95"]].round(2).to_string(index=False))
print(sec[(sec.seco_amazonia.str.len() > 0) | (sec.seco_pacifico.str.len() > 0)][["anio", "seco_amazonia", "seco_pacifico"]].to_string(index=False))
print(comp.drop(columns="anios").round(2).to_string(index=False))

"""F4d — Sensibilidad de los resultados de F4a (caudal observado):
  (a) umbral de sequía: percentil 10, 20 y 30 de cada mes calendario;
  (b) solo meses de fuente CENACE (sin el relleno con los insumos de Sterl).
Se reporta r de anomalías y P(Pacífico seco | Amazonía seca) para cada par.
Sin bootstrap (es una comprobación de robustez; los IC están en F4a).
Salida: results/f4d_sensibilidad.csv
"""
from pathlib import Path
import numpy as np, pandas as pd
from scipy.stats import norm

BASE = Path(__file__).resolve().parents[1]
R = BASE / "results"
AMAZ = ["Paute natural", "Coca Codo Sinclair", "Agoyán", "Delsitanisagua"]
PACI = ["Daule-Peripa", "Minas San Francisco"]
q0 = pd.read_csv(R / "caudal_mensual_maestra.csv")
q0 = q0[q0.anio.between(2012, 2025)]
filas = []
for fuente in ["todas", "solo CENACE"]:
    q = q0 if fuente == "todas" else q0[q0.fuente == "cenace"]
    w = q.pivot_table(index=["anio", "mes"], columns="central", values="q_m3s")
    Z = w.apply(lambda s: (s - s.groupby(level="mes").transform("mean")) / s.groupby(level="mes").transform("std"))
    for a in AMAZ:
        for p in PACI:
            if a not in Z or p not in Z:
                continue
            df = pd.concat([Z[a].rename("za"), Z[p].rename("zp")], axis=1).dropna()
            if len(df) < 36:
                continue
            for pct in (10, 20, 30):
                u = norm.ppf(pct / 100)
                da, dp = df.za < u, df.zp < u
                filas.append((fuente, a, p, len(df), pct, np.corrcoef(df.za, df.zp)[0, 1],
                              (da & dp).sum() / max(da.sum(), 1), pct / 100))
out = pd.DataFrame(filas, columns=["fuente", "amazonia", "pacifico", "n_meses", "percentil_sequia",
                                   "r_anom", "p_P_dado_A", "p_si_independiente"])
out.to_csv(R / "f4d_sensibilidad.csv", index=False, float_format="%.3f")
pd.set_option("display.width", 200)
print(out.pivot_table(index=["amazonia", "pacifico", "fuente"], columns="percentil_sequia", values="p_P_dado_A").round(2).to_string())
print(out[out.percentil_sequia == 20][["fuente", "amazonia", "pacifico", "n_meses", "r_anom"]].round(2).to_string(index=False))

"""F4c — ¿Cuánto compensa de verdad el Pacífico a la Amazonía? (pregunta 1)
Medido en "agua ponderada por potencia instalada" (indicador, NO energía: el
gemelo F2 no pasa su puerta para centrales con embalse).

Índices mensuales (Q relativo = Q / Q medio 2012–2025 de cada central):
  A = Σ w_i Q_rel,i / Σ w_i   Amazonía: Paute natural 1.757 MW, Coca Codo 1.500,
                              Agoyán 386 (Agoyán + San Francisco), Delsitanisagua 180
  P = ídem Pacífico:          Daule-Peripa 213 (Marcel Laniado), Minas San Francisco 275
  (si falta una central en un mes se re-normalizan los pesos de su vertiente)
Fracción de compensación en un mes con déficit amazónico (A < 1):
  FC = max(0, P − 1) · W_P / ((1 − A) · W_A)
  = qué parte del "faltante" amazónico (en MW-equivalentes de caudal relativo)
    cubre el "sobrante" del Pacífico. 1 = compensación total; 0 = ninguna.
  W_A = 3.823 MW, W_P = 488 MW (PESOS = SUPUESTO declarado; no incluye
  Toachi-Pilatón, 254 MW desde 2025, sin serie de caudal publicada).
Se reporta: FC mediana en meses de déficit, FC en el estiaje (oct–mar), FC en
los meses de 2024, y el máximo teórico si el Pacífico estuviera al 200 %.
Salidas: results/f4c_mensual.csv, results/f4c_resumen.csv
"""
from pathlib import Path
import numpy as np, pandas as pd

BASE = Path(__file__).resolve().parents[1]
R = BASE / "results"
WA = {"Paute natural": 1757, "Coca Codo Sinclair": 1500, "Agoyán": 386, "Delsitanisagua": 180}
WP = {"Daule-Peripa": 213, "Minas San Francisco": 275}
q = pd.read_csv(R / "caudal_mensual_maestra.csv")
q = q[q.anio.between(2012, 2025) & q.central.isin(list(WA) + list(WP))].copy()
q["rel"] = q.q_m3s / q.groupby("central").q_m3s.transform("mean")


def indice(w):
    s = q[q.central.isin(w)].copy(); s["w"] = s.central.map(w)
    return s.groupby(["anio", "mes"]).apply(lambda g: (g.rel * g.w).sum() / g.w.sum(), include_groups=False)


A, P = indice(WA), indice(WP)
sWA, sWP = sum(WA.values()), sum(WP.values())
d = pd.concat([A.rename("A"), P.rename("P")], axis=1).dropna()
d["deficit_A"] = (1 - d.A).clip(lower=0) * sWA          # MW-equivalentes
d["sobrante_P"] = (d.P - 1).clip(lower=0) * sWP
d["FC"] = np.where(d.deficit_A > 0, d.sobrante_P / d.deficit_A, np.nan)
d["S"] = (d.A * sWA + d.P * sWP) / (sWA + sWP)        # índice del sistema hidro (ambas vertientes)
d.to_csv(R / "f4c_mensual.csv", float_format="%.3f")

mes = d.index.get_level_values("mes")
filas = [
    ("meses con déficit amazónico (A<1)", (d.A < 1).sum(), d.loc[d.A < 1, "FC"].median(), d.loc[d.A < 1, "FC"].mean()),
    ("déficit fuerte (A<0,7)", (d.A < 0.7).sum(), d.loc[d.A < 0.7, "FC"].median(), d.loc[d.A < 0.7, "FC"].mean()),
    ("estiaje oct–mar con déficit", ((d.A < 1) & ((mes >= 10) | (mes <= 3))).sum(),
     d.loc[(d.A < 1) & ((mes >= 10) | (mes <= 3)), "FC"].median(), d.loc[(d.A < 1) & ((mes >= 10) | (mes <= 3)), "FC"].mean()),
    ("2024, meses con déficit", ((d.A < 1) & (d.index.get_level_values("anio") == 2024)).sum(),
     d.loc[(d.A < 1) & (d.index.get_level_values("anio") == 2024), "FC"].median(),
     d.loc[(d.A < 1) & (d.index.get_level_values("anio") == 2024), "FC"].mean()),
]
res = pd.DataFrame(filas, columns=["conjunto", "n_meses", "FC_mediana", "FC_media"])
# techo teórico: Pacífico al 200 % de lo normal en un mes con A = 0,5
techo = (2 - 1) * sWP / ((1 - 0.5) * sWA)
res.loc[len(res)] = ["techo teórico (P=200 %, A=50 %)", np.nan, techo, techo]
cv = pd.Series({"CV mensual A (solo Amazonía)": d.A.std() / d.A.mean(), "CV mensual S (Amazonía+Pacífico)": d.S.std() / d.S.mean(),
                "mínimo anual móvil 12 m de A": d.A.rolling(12).mean().min(), "mínimo anual móvil 12 m de S": d.S.rolling(12).mean().min()})
res.to_csv(R / "f4c_resumen.csv", index=False, float_format="%.3f")
print(res.round(3).to_string(index=False)); print(cv.round(3).to_string())
print("\n2024 mes a mes:\n", d.xs(2024, level="anio")[["A", "P", "FC"]].round(2).T.to_string())

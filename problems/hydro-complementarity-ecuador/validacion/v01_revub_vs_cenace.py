"""V01 — ¿Coinciden los caudales mensuales de los insumos de Sterl et al. (2026)
(Zenodo) con los publicados por CENACE en sus informes anuales?

Correspondencias (definidas antes de mirar los resultados):
  REVUB 'Paute'                    = CENACE Mazar + Lateral Amaluza (afluente natural del complejo)
  REVUB 'Agoyán'                   = CENACE Agoyán
  REVUB 'Marcel LdW - Daule Peripa' = CENACE Daule-Peripa
  REVUB 'Delsitanisagua'           = CENACE Delsitanisagua
  REVUB 'Coca Codo Sinclair'       = CENACE Coca Codo Sinclair
  REVUB 'Minas SF'                 = CENACE Minas San Francisco

Criterio de "coinciden": |diferencia| <= 0,5 % o <= 0,05 m3/s (redondeo de la tabla).
Salida: validacion/v01_resultado.csv y resumen en pantalla.
"""
from pathlib import Path
import pandas as pd, numpy as np

BASE = Path(__file__).resolve().parents[1]
rv = pd.read_csv(BASE / "results/revub_caudal_mensual.csv")
ce = pd.read_csv(BASE / "results/cenace_caudal_mensual.csv")
ce = ce[ce.usado & ~ce.duplicado]

piv = ce.pivot_table(index=["anio", "mes"], columns="central", values="q_m3s", aggfunc="first")
cen = pd.DataFrame(index=piv.index)
if {"Mazar", "Lateral Amaluza"} <= set(piv.columns):
    cen["Paute"] = piv["Mazar"] + piv["Lateral Amaluza"]
mapa = {"Agoyán": "Agoyán", "Marcel LdW - Daule Peripa": "Daule-Peripa",
        "Delsitanisagua": "Delsitanisagua", "Coca Codo Sinclair": "Coca Codo Sinclair",
        "Minas SF": "Minas San Francisco"}
for r, c in mapa.items():
    if c in piv.columns:
        cen[r] = piv[c]
cen = cen.stack().rename("q_cenace").reset_index().rename(columns={"level_2": "central"})
m = rv.merge(cen, on=["anio", "mes", "central"], how="inner").dropna()
m["dif"] = m.q_m3s - m.q_cenace
m["coincide"] = (m.dif.abs() <= 0.05) | (m.dif.abs() <= 0.005 * m.q_cenace.abs())
m.to_csv(BASE / "validacion/v01_resultado.csv", index=False, float_format="%.3f")
res = m.groupby(["central", "anio"]).agg(n=("coincide", "size"), coinciden=("coincide", "sum"),
                                          max_dif=("dif", lambda x: x.abs().max()))
print(res.to_string())
print("TOTAL:", int(m.coincide.sum()), "de", len(m), "meses coinciden")

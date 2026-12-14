"""F1b — Sensibilidad a escalones de referencia en La Libertad (análisis v2, NO principal).

Motivo: f1_escalones.txt muestra que 544 (PSMSL RLR) y 2348 (UHSLC) difieren en escalones de
hasta ~29 cm entre 1969 y 1985. La comparación con vecinos (Santa Cruz, Puerto Bolívar, Talara)
está en results/f1b_vecinos.csv. Aquí se reporta, SIN reemplazar la estimación principal:
  (a) tendencia de 544 (1949-1994), serie con control de dátum del PSMSL;
  (b) tendencia de 2348 con escalones libres en 1970-01, 1981-01 y 1985-01.
Uso: python scripts/f1b_escalones_sensibilidad.py
"""
import sys, pathlib
import numpy as np, pandas as pd
sys.path.insert(0, str(pathlib.Path(__file__).parent))
from f1_tendencias import psmsl, completitud, ajustar, recortar, nino12_ersst, OUT, refinar

s = {k: psmsl(k) for k in [544, 2348, 1277, 475, 2186, 1472, 1645]}
v = {}
for ref in [1277, 475, 2186, 1472, 1645]:
    for ll in [544, 2348]:
        d = s[ll] - s[ref]
        v[f"{ll}-{ref}"] = d.groupby(d.index.year).median()
pd.DataFrame(v).dropna(how="all").round(0).to_csv(OUT / "f1b_vecinos.csv")

N = nino12_ersst()
filas = []
y544 = completitud(s[544])
for nom, reg in [("M1", None), ("M2a Niño1+2 ERSST lag0", N)]:
    par, se, n, _ = ajustar(y544, reg)
    filas.append(dict(serie="544 La Libertad II", ventana="1949-1994", metodo=nom, meses=n,
                      tendencia_mm_a=par["t"], ic95_mm_a=1.96 * se["t"]))

y = recortar(completitud(s[2348]), None, "2024-12")
esc = pd.DataFrame({f"e{f}": (y.index >= pd.Period(f, "M")).astype(float) for f in ["1970-01", "1981-01", "1985-01"]}, index=y.index)
from statsmodels.tsa.statespace.sarimax import SARIMAX
from f1_tendencias import diseno
for nom, reg in [("M1+escalones", None), ("M2a ERSST lag0+escalones", N)]:
    X = pd.concat([diseno(y.index), esc], axis=1)
    if reg is not None:
        X["enso"] = reg.reindex(y.index).values
    mod = SARIMAX(y.values, exog=X.values, order=(1, 0, 1), trend="n")
    m = mod.fit(disp=False, maxiter=500)
    m = refinar(mod, m)  # v13
    k = list(X.columns).index("t")
    fila = dict(serie="2348 La Libertad III", ventana="1949-2024", metodo=nom, meses=int(y.notna().sum()),
                tendencia_mm_a=m.params[k], ic95_mm_a=1.96 * m.bse[k])
    for c in esc.columns:
        j = list(X.columns).index(c)
        fila[f"salto_{c}_mm"] = round(m.params[j], 1)
    filas.append(fila)
T = pd.DataFrame(filas)
T.to_csv(OUT / "f1b_sensibilidad_escalones.csv", index=False, float_format="%.3f")
print(T.to_string(index=False))

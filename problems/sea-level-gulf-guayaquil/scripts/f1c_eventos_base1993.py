"""F1c — Sensibilidad de M4 (v2, no principal): huella de El Niño con la línea base ajustada en 1993–2024
en vez de la ventana completa (que en La Libertad III contiene escalones de dátum, ver f1b).
Uso: python scripts/f1c_eventos_base1993.py   Salida: results/f1c_eventos_base1993.csv
"""
import sys, pathlib
import numpy as np, pandas as pd
sys.path.insert(0, str(pathlib.Path(__file__).parent))
from f1_tendencias import psmsl, completitud, ajustar, recortar, diseno, uhslc_mensual_rapido, OUT, ESTACIONES, EVENTOS

filas = []
for sid, nom in ESTACIONES.items():
    par, se, n, _ = ajustar(recortar(completitud(psmsl(sid)), "1993-01", "2024-12"))
    bruto = psmsl(sid)
    if sid == 2348:
        r = uhslc_mensual_rapido()
        comun = bruto.dropna().index.intersection(r.index)
        off = float((bruto[comun] - r[comun]).median())
        ext = (r + off)[r.index > bruto.dropna().index.max()]
        bruto = pd.concat([bruto.dropna(), ext]).sort_index()
        bruto = bruto.reindex(pd.period_range(bruto.index.min(), bruto.index.max(), freq="M"))
    X = diseno(bruto.index)
    a = (bruto - sum(par[k] * X[k] for k in ["const", "t", "c1", "s1", "c2", "s2"])) / 10.0
    for e, (i0, i1) in EVENTOS.items():
        if e == "1982-83":
            continue
        w = a[(a.index >= pd.Period(i0, "M")) & (a.index <= pd.Period(i1, "M"))].dropna()
        if len(w) < 3:
            continue
        fila = dict(estacion=sid, nombre=nom, evento=e, pico_cm=round(w.max(), 1), mes_pico=str(w.idxmax()),
                    ultimo_mes=str(w.index.max()))
        for u in (5, 10, 15):
            arr = (w >= u).astype(int)
            fila[f"duracion_ge{u}cm"] = int(arr.groupby((arr != arr.shift()).cumsum()).sum().max()) if arr.any() else 0
        filas.append(fila)
E = pd.DataFrame(filas)
E.to_csv(OUT / "f1c_eventos_base1993.csv", index=False)
print(E.to_string(index=False))

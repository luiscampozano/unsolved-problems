"""F9c (pre-registrado, diario sesión 3): ¿cuánto del déficit del sistema amazónico (F9b)
cubre el excedente de las centrales del Pacífico con datos diarios públicos de CELEC?
Excedente = energía observada − mediana del mes calendario (2017–2025), solo si > 0, sumado
para Minas San Francisco + Manduriacu. Fracción cubierta = Σ min(excedente, déficit) / Σ déficit.
Daule-Peripa (Marcel Laniado) no tiene energía diaria pública en estas fuentes: queda fuera (límite).
Salida: results/f9c_compensacion.csv
"""
import json
from pathlib import Path
import numpy as np, pandas as pd

BASE = Path(__file__).resolve().parents[1]; R = BASE / "results"
em = pd.read_csv(R / "celec_energia_mensual.csv")
msf = em[(em.central == "Minas San Francisco") & (em.dias >= 28)].set_index(["anio", "mes"]).gwh
f = []
for p in sorted((BASE / "data/raw/celec").glob("ener_man_*.json")):
    for it in json.loads(p.read_text()).get("items", []):
        if it.get("valueedit") is not None:
            f.append(((pd.Timestamp(it["loctimestamp"]) - pd.Timedelta(hours=5)).tz_localize(None).normalize(), float(it["valueedit"])))
e = pd.DataFrame(f, columns=["fecha", "mwh"]).drop_duplicates("fecha").set_index("fecha").mwh
g = e.groupby([e.index.year, e.index.month]).agg(["sum", "size"]); man = (g["sum"] / 1000)[g["size"] >= 28]
D = pd.read_csv(R / "f9b_deficit_mensual.csv").set_index(["anio", "mes"])
X = pd.DataFrame({"msf": msf.reindex(D.index), "man": man.reindex(D.index)})
for c in ["msf", "man"]:
    X[f"exc_{c}"] = (X[c] - X[c].groupby(level="mes").transform("median")).clip(lower=0)
X["exc_pacifico"] = X[["exc_msf", "exc_man"]].sum(axis=1, min_count=1)
filas = []
for v in ["obs", "dis"]:
    d = D[f"def_sistema_{v}"]; ok = X.exc_pacifico.notna() & (d > 0)
    cub = np.minimum(X.exc_pacifico[ok], d[ok])
    y = ok & (D.index.get_level_values(0) == 2024)
    filas.append(dict(coca=v, meses=int(ok.sum()), deficit_gwh=d[ok].sum(), cubierto_gwh=cub.sum(), fraccion=cub.sum() / d[ok].sum(),
                      deficit_2024=d[y].sum(), excedente_2024_en_meses_deficit=X.exc_pacifico[y].sum(),
                      fraccion_2024=np.minimum(X.exc_pacifico[y], d[y]).sum() / d[y].sum(),
                      r_energia_mensual_bruta=np.corrcoef((D.paute + D.agoyan + D[f"coca_{v}"])[X.msf.notna() & X.man.notna()],
                                              (X.msf + X.man)[X.msf.notna() & X.man.notna()])[0, 1]))
res = pd.DataFrame(filas); res.to_csv(R / "f9c_compensacion.csv", index=False, float_format="%.3f")
print(res.round(3).to_string(index=False))
print("meses sin dato de Manduriacu o Minas:", int(X[["msf", "man"]].isna().any(axis=1).sum()))

"""Todas las cifras resumen que se citan en REVIEW.md, el borrador y el diario, calculadas desde los
CSV de results/*/actions con UNA sola definición (respuesta a la auditoría de Gemini, B1):
  el distorsional "controla" si Pnd_Lmano < Py (estricto), en el perfil nominal.
Error de superposición lineal = (lineal - real) / real.  Salida: results/resumen.json"""
import glob
import json
import os

import pandas as pd

AQUI = os.path.dirname(os.path.abspath(__file__))
R = os.path.join(AQUI, "..", "results")


def leer(carpeta, patron):
    return pd.concat([pd.read_csv(f) for f in sorted(glob.glob(os.path.join(R, carpeta, "actions", patron)))])


def rng(s):
    return {"n": int(s.size), "min": round(float(s.min()), 4), "mediana": round(float(s.median()), 4),
            "media": round(float(s.mean()), 4), "max": round(float(s.max()), 4)}


out = {}
for clave, sens, esq in (("compresion", "f2", "f3"), ("flexion", "f2m", "f3m"), ("compresion_fy340", "f2_fy340", None)):
    d = leer(sens, "sens_shard*.csv")
    nom = d[d.variante == "nominal"].set_index("designacion")
    ctrl = nom.index[nom.Pnd_Lmano_N < nom.Py_N]
    d = d.join(nom[["Pnd_Lmano_N"]], on="designacion", rsuffix="_nom")
    d["rel"] = d.Pnd_Lmano_N / d.Pnd_Lmano_N_nom
    o = {"perfiles": int(len(nom)), "controla_D": int(len(ctrl)),
         "una_a_la_vez": {v: rng(g.rel) for v, g in d[d.designacion.isin(ctrl) & (d.variante != "nominal")].groupby("variante")}}
    if esq:
        e = leer(esq, "esquina_shard*.csv")
        e = e[e.designacion.isin(ctrl)]
        o["esquina_rel"] = rng(e.Pnd_esq_rel)
        o["esquina_Py_rel"] = rng(e.Py_esq_rel)
        o["esquina_pandeo_rel"] = rng(e.Pnd_esq_rel / e.Py_esq_rel)
        o["error_lineal_(lineal-real)/real"] = rng(e.Pnd_lineal_rel / e.Pnd_esq_rel - 1)
        o["esquina_peores"] = e.sort_values("Pnd_esq_rel")[["designacion", "Pnd_esq_rel"]].head(5).round(4).values.tolist()
        o["n_pierde_mas_10pct"] = int((e.Pnd_esq_rel < 0.90).sum())
        o["n_pierde_mas_12pct"] = int((e.Pnd_esq_rel < 0.88).sum())
    out[clave] = o
# Monte Carlo lineal (F5), mismo filtro
mc = pd.read_csv(os.path.join(R, "f5", "montecarlo_lineal.csv"))
nomc = leer("f2", "sens_shard*.csv")
nomc = nomc[nomc.variante == "nominal"].set_index("designacion")
ctrl = nomc.index[nomc.Pnd_Lmano_N < nomc.Py_N]
mc = mc[mc.designacion.isin(ctrl)]
out["montecarlo"] = {f"k={k}": {"cv": rng(g.cv), "p05": rng(g.p05)} for k, g in mc.groupby("k")}
# F7 sesgos publicados
f7 = leer("f7", "sesgo_shard*.csv")
n7 = f7[f7.escenario == "nominal"].set_index(["designacion", "carga"])
f7 = f7.join((n7.Pnd_Lmano_N / n7.Py_N).rename("r"), on=["designacion", "carga"])
f7 = f7[(f7.escenario != "nominal") & (f7.r < 1)]
out["sesgo_publicado"] = {f"{c}_{s}": {"Pnd_rel": rng(g.Pnd_rel), "PcrD_rel": rng(g.PcrD_rel)} for (c, s), g in
                          f7.groupby(["carga", "escenario"])}
json.dump(out, open(os.path.join(R, "resumen.json"), "w"), indent=1, ensure_ascii=False)
print(json.dumps(out, indent=1, ensure_ascii=False))

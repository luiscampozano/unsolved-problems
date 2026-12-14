"""Sensibilidad de S1 a la rama ascendente T<=T0 de la NEC (auditoría de Gemini Hydrogen, punto 4).
Recalcula Sa_NEC con rama_t0=True sobre results/f3_s1_nec.csv y compara.  Salida: results/f3b_t0.json"""
import json, os, sys
import numpy as np, pandas as pd
BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(BASE, "src")); import nec
s1 = pd.read_csv(os.path.join(BASE, "results/f3_s1_nec.csv"))
s1["sa_nec_t0"] = [float(nec.espectro_nec15(r["T"], nec.ESTACIONES_NEC[r.estacion]["Z"], r.clase,
                    nec.ESTACIONES_NEC[r.estacion]["region"], rama_t0=True)) for _, r in s1.iterrows()]
s1["R_t0"] = s1.sa_obs / s1.sa_nec_t0
out = {}
for (ver, suelo), g in s1.groupby(["verificable", "suelo"]):
    afect = g[g.sa_nec_t0 < g.sa_nec - 1e-12]
    out[f"{'verificables' if ver else 'no_verificables'}_{suelo}"] = dict(
        n_pares=int(len(g)), pares_afectados=int(len(afect)),
        periodos_afectados=sorted(afect["T"].unique().tolist()),
        max_R=float(g.R.max()), max_R_t0=float(g.R_t0.max()),
        frac_R_mayor_1=float((g.R > 1).mean()), frac_R_t0_mayor_1=float((g.R_t0 > 1).mean()),
        max_cambio_sa_nec=float((1 - g.sa_nec_t0 / g.sa_nec).max()))
json.dump(out, open(os.path.join(BASE, "results/f3b_t0.json"), "w"), indent=1)
print(json.dumps(out, indent=1))

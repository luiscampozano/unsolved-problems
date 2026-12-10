"""F14: ¿cuánto del error de la FDR puede venir solo del error de medición de las
entradas? Monte Carlo sobre 59 sitios: los 54 del MICAT de otros países y los 5 del
MICAT Ecuador (Puerto López no se incluye; corregido tras la auditoría de Gemini).
Supuestos [SUPUESTO, órdenes de magnitud típicos de las mediciones ISO 9225]:
  Pd y Sd con error multiplicativo lognormal de desviación 0,3 en ln (~ +-35 %);
  T +- 0,5 °C y HR +- 3 puntos (normales).
Se compara la dispersión de ln(FDR/medido) que producirían SOLO esos errores
(con la FDR "verdadera") con la dispersión observada.
Salida: results/f14/ruido_entradas.csv
"""
import sys, os, math
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "src"))
import numpy as np
import pandas as pd
from iso9223 import r_acero

AQUI = os.path.dirname(__file__)
R = os.path.join(AQUI, "..", "results")
f5 = pd.read_csv(os.path.join(R, "f5", "contexto_micat.csv"))
f3 = pd.read_csv(os.path.join(R, "f3", "validacion_micat.csv"))
sitios = [(r.T_C, r.HR_pct, r.SO2_mgm2d, r.Cl_mgm2d) for _, r in f5.iterrows()] + \
         [(r["T"], r.HR, r.Pd, r.Sd) for _, r in f3.iterrows()]
rng = np.random.default_rng(20261209)
N = 2000
sd_sim = []
for k in range(N):
    lr = []
    for T, H, P, S in sitios:
        base = r_acero(T, H, P, S)
        Tp = T + rng.normal(0, 0.5); Hp = min(100, H + rng.normal(0, 3))
        Pp = P * math.exp(rng.normal(0, 0.3)); Sp = S * math.exp(rng.normal(0, 0.3))
        lr.append(math.log(r_acero(Tp, Hp, Pp, Sp) / base))
    sd_sim.append(np.std(lr, ddof=1))
sd_sim = np.array(sd_sim)
obs = np.log(np.r_[f5.ratio.values, f3.acero_A_ratio.values]).std(ddof=1)
o = pd.DataFrame(dict(sd_ln_observada=[obs], sd_ln_solo_entradas_mediana=[np.median(sd_sim)],
                      sd_ln_solo_entradas_p95=[np.percentile(sd_sim, 95)],
                      fraccion_varianza_explicable=[np.median(sd_sim) ** 2 / obs ** 2]))
os.makedirs(os.path.join(R, "f14"), exist_ok=True)
o.to_csv(os.path.join(R, "f14", "ruido_entradas.csv"), index=False, float_format="%.3f")
print(o.round(3).to_string(index=False))

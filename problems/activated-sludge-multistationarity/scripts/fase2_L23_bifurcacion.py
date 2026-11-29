"""L2.3: diagrama de bifurcación en kLa para el caso biestable ('caja 2'), con la reducción Ψ/G.
Para cada kLa: equilibrios de coexistencia (raíces de G) y si existe/es invadible el estado sin heterótrofos."""
import os
import json, numpy as np, warnings
warnings.filterwarnings('ignore')
from fase2_L23_psi import G_curve
from fase2_L23_refinada import invasion
p = dict(muHm=3.003, KS=17.31135, KOH=0.19848, KNO=0.3936, etag=0.60275, bH=1.89335, YH=0.73995,
         muAm=0.77333, KNH=0.66332, KOA=0.40369, bA=0.05038, YA=0.20272, iXB=0.08954, Osat=8.0)
op = dict(Sin=250.3232, Nin=12.1357, SRT=59.5494, HRT=0.2769, kla=19.2974)
rows = []
for kla in np.round(np.geomspace(5, 200, 60), 3):
    o = dict(op, kla=float(kla))
    Os, G, _ = G_curve(p, 1 / o['SRT'], kla * o['HRT'], o['Sin'], o['Nin'], nO=6000)
    roots = [round(float(Os[i]), 4) for i in range(len(G) - 1) if np.isfinite(G[i]) and np.isfinite(G[i + 1]) and np.sign(G[i]) != np.sign(G[i + 1])]
    inv = invasion(p, o)
    rows.append((float(kla), roots, inv))
    tag = "sin heterótrofos ESTABLE" if (inv is not None and inv < 0) else ("sin heterótrofos invadible" if inv is not None else "sin estado solo-nitrificantes")
    print(f"kLa={kla:8.3f}: coexistencias O={roots}  | {tag}")
json.dump(rows, open('/tmp/l23_bif.json', 'w'))

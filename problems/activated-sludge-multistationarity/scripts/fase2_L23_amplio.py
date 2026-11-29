"""L2.3: búsqueda con parámetros cinéticos amplios (no solo ASM1 por defecto) para ver si la
desnitrificación simultánea PUEDE dar dos coexistencias. Usa la reducción exacta de fase2_L23_reduced.py."""
import numpy as np, warnings
warnings.filterwarnings('ignore')
from fase2_L23_reduced import count_equilibria
from fase2_L23_anox import ASM1
rng = np.random.default_rng(23)
hits, n = [], 2500
for k in range(n):
    p = dict(ASM1)
    for key in ('muHm', 'KS', 'KOH', 'KNO', 'bH', 'muAm', 'KNH', 'KOA', 'bA'):
        p[key] = ASM1[key] * np.exp(rng.uniform(-1.2, 1.2))
    p['etag'] = rng.uniform(0.3, 1.0)
    Sin, Nin = rng.uniform(50, 800), rng.uniform(10, 100)
    SRT, HRT = np.exp(rng.uniform(np.log(3), np.log(60))), np.exp(rng.uniform(np.log(0.1), np.log(2)))
    kla = np.exp(rng.uniform(np.log(2), np.log(300)))
    nb, eqs = count_equilibria(p, 1 / SRT, kla * HRT, Sin, Nin, nO=250, nN=250)
    if len(eqs) >= 2 or nb >= 2:
        hits.append((k, nb, len(eqs), {kk: round(p[kk], 3) for kk in ('KOH', 'KNO', 'KOA', 'etag', 'muAm')},
                     round(Sin), round(Nin), round(SRT, 1), round(HRT, 2), round(kla, 1), eqs))
print(f"{len(hits)} de {n} casos con >= 2 coexistencias o >= 2 ramas")
for h in hits[:8]:
    print(" ", h)

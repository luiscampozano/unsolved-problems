"""Evidencia numérica (no prueba): ASM3 aerobio + nitrificantes con kLa fijo, cinética ASM3 por defecto (Gujer 1999),
caja operativa TRS 3–30 d, S_S,in 20–400, X_S,in 20–600, N_in 10–60. Mide la menor pendiente log-log de q(O) y de
q_H(O) y si el numerador de X_A cruza cero más de una vez. Uso: python3 fase9_asm3_defecto_muestreo.py [N]"""
import sys, numpy as np, warnings; warnings.filterwarnings('ignore')
from fase6_asm3_kla import P3, core
p = dict(P3); e = p['iNBM'] - p['fXI'] * p['iNXI']
worst = dict(q=9, qH=9); bad = 0; n = 0; rng = np.random.default_rng(1); Os = np.geomspace(1e-3, 7.99, 800)
for k in range(int(sys.argv[1]) if len(sys.argv) > 1 else 3000):
    d = 1 / rng.uniform(3, 30); Sin, Xsin, Nin = rng.uniform(20, 400), rng.uniform(20, 600), rng.uniform(10, 60)
    q, qH, g = [], [], []
    for O in Os:
        c = core(p, O, 1.0, d, Sin, Xsin)
        if c is None: q.append(np.nan); qH.append(np.nan); g.append(np.nan); continue
        tau, XH = c['tau'], c['XH']; dH = XH * (c['kap'] - d * (1 + c['rho']) - p['fXI'] * p['bH'] * tau)
        qH.append(dH / (8 - O)); tA = O / (p['KAO2'] + O); mA = p['bA'] * tA + d
        if p['muA'] * tA <= mA: q.append(np.nan); g.append(np.nan); continue
        N = p['KANH4'] * mA / (p['muA'] * tA - mA)
        num = Nin - N - (p['iNBM'] * (p['bH'] * tau + d) - e * p['bH'] * tau) * XH; g.append(num)
        XA = num / ((p['iNBM'] + 1 / p['YA']) * mA - e * p['bA'] * tA)
        q.append((dH + XA * ((4.57 - p['YA']) / p['YA'] * mA + (1 - p['fXI']) * p['bA'] * tA)) / (8 - O) if XA > 0 else np.nan)
    q, qH, g = map(np.array, (q, qH, g)); lo = np.log(Os)
    for nm, arr in (('q', q), ('qH', qH)):
        i = np.where(np.isfinite(arr))[0]
        if len(i) > 5:
            c2 = np.diff(i) == 1; sl = np.diff(np.log(arr[i])) / np.diff(lo[i])
            if c2.any(): worst[nm] = min(worst[nm], sl[c2].min())
    sg = np.sign(g[np.isfinite(g)]); ch = np.sum(np.diff(sg) != 0)
    if ch > 1 or (ch == 1 and sg[0] > 0): bad += 1
    n += 1
print(f"{n} casos; menor pendiente log-log: q = {worst['q']:.4f}, q_H = {worst['qH']:.4f} (> 0: unicidad y sin histéresis); "
      f"casos con cruce de X_A no ascendente: {bad}")

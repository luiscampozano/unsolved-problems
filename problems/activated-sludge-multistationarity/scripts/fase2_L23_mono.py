"""L2.3: ¿es G(O) monótona a lo largo de la curva Ψ = 0? Se mide en tramos factibles contiguos.
Uso: python3 fase2_L23_mono.py semilla N"""
import sys, numpy as np, warnings
warnings.filterwarnings('ignore')
from fase2_L23_psi import G_curve, n_roots, sample
rng = np.random.default_rng(int(sys.argv[1])); N = int(sys.argv[2])
stats = dict(total=0, feasible=0, inc=0, dec=0, nonmono=0, roots2=0)
worst = []
for k in range(N):
    p, op = sample(rng)
    Os, G, g3 = G_curve(p, 1 / op['SRT'], op['kla'] * op['HRT'], op['Sin'], op['Nin'], nO=300)
    if g3 < 0: continue
    stats['total'] += 1
    f = np.isfinite(G)
    if f.sum() < 5: continue
    stats['feasible'] += 1
    # tramo factible más largo
    segs, cur = [], []
    for i in range(len(G)):
        if f[i]: cur.append(i)
        elif cur: segs.append(cur); cur = []
    if cur: segs.append(cur)
    seg = max(segs, key=len)
    g = G[seg]; dg = np.diff(g)
    scale = np.max(np.abs(g)) + 1e-12
    up, dn = dg[dg > 0].sum() / scale, -dg[dg < 0].sum() / scale
    if dn < 1e-9: stats['inc'] += 1
    elif up < 1e-9: stats['dec'] += 1
    else:
        stats['nonmono'] += 1
        worst.append((min(up, dn), p, op))
    if n_roots(Os, G) >= 2: stats['roots2'] += 1
print(stats)
worst.sort(key=lambda t: -t[0])
for w, p, op in worst[:5]:
    print(round(w, 6), {k: round(v, 4) for k, v in p.items()}, {k: round(v, 3) for k, v in op.items()})

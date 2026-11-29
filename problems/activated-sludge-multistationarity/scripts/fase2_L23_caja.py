"""L2.3: búsqueda de dos coexistencias dentro de una caja de parámetros "de planta":
valores por defecto de ASM1 (Henze et al. 1987) y calibraciones publicadas
(Y_H 0,60–0,75; μ_H 6–8; μ_A 0,31–0,8; b_A 0,15–0,17; K_S 6,4–20).
OJO: este modelo usa decaimiento simple (respiración endógena). Los b_H publicados para ASM1 (0,275–1,82) son
de muerte–regeneración; el b_H endógeno equivalente es ≈ b_H·(1 − Y_H(1 − f_P)) ≈ 0,09–0,56. Por eso la caja
usa b_H ∈ [0,05; 0,6]. (Una primera versión usó por error [0,2; 1,9]: ver diario.)
Uso: python3 fase2_L23_caja.py semilla N"""
import sys, json, numpy as np, warnings
warnings.filterwarnings('ignore')
from fase2_L23_psi import G_curve, n_roots, ASM1
BOX = dict(muHm=(3.0, 8.0), KS=(5.0, 20.0), KOH=(0.1, 0.2), KNO=(0.1, 0.5), etag=(0.6, 1.0), bH=(0.05, 0.6),
           YH=(0.6, 0.75), muAm=(0.3, 0.8), KNH=(0.5, 1.0), KOA=(0.4, 1.0), bA=(0.05, 0.17), YA=(0.2, 0.24), iXB=(0.06, 0.09))
OPS = dict(Sin=(50, 800), Nin=(10, 80), SRT=(3, 60), HRT=(0.1, 3.0), kla=(1, 300))
def draw(rng):
    p = dict(ASM1)
    for k, (a, b) in BOX.items(): p[k] = rng.uniform(a, b)
    op = {k: float(np.exp(rng.uniform(np.log(a), np.log(b)))) for k, (a, b) in OPS.items()}
    return p, op
if __name__ == '__main__':
    rng = np.random.default_rng(int(sys.argv[1])); N = int(sys.argv[2])
    nonmono = hits = feas = 0
    for k in range(N):
        p, op = draw(rng)
        Os, G, g3 = G_curve(p, 1 / op['SRT'], op['kla'] * op['HRT'], op['Sin'], op['Nin'], nO=300)
        if g3 < 0: continue
        f = np.isfinite(G)
        if f.sum() < 5: continue
        feas += 1
        g = G[f]; dg = np.diff(g)
        if (dg > 0).any() and (dg < 0).any() and min(dg[dg > 0].sum(), -dg[dg < 0].sum()) > 1e-6 * np.max(np.abs(g)):
            nonmono += 1
        if n_roots(Os, G) >= 2:
            hits += 1
            print("HIT", json.dumps({kk: round(float(v), 5) for kk, v in p.items()}), json.dumps({kk: round(v, 4) for kk, v in op.items()}), flush=True)
    print(f"N={N} factibles={feas} no_monótonas={nonmono} con_2_raíces={hits}")

"""L2.3 refinada. Conjetura: si los heterótrofos pueden invadir el estado 'solo nitrificantes' (o ese estado
no existe), la coexistencia es única. Búsqueda adversarial en la caja amplia, con penalización cuando el estado
sin heterótrofos es estable. Uso: python3 fase2_L23_refinada.py semilla"""
import sys, json, numpy as np, warnings
warnings.filterwarnings('ignore')
from scipy.optimize import differential_evolution, brentq
from fase2_L23_psi import G_curve, n_roots, ASM1
from fase2_L23_caja import BOX, OPS
WIDE = {k: ((ASM1[k] * np.exp(-1.5)), (ASM1[k] * np.exp(1.5))) if k not in ('etag', 'YH', 'YA', 'iXB') else
        {'etag': (0.2, 1.0), 'YH': (0.45, 0.8), 'YA': (0.1, 0.35), 'iXB': (0.04, 0.1)}[k] for k in BOX}
OPW = dict(Sin=(30, 1500), Nin=(5, 300), SRT=(2, 80), HRT=(0.05, 3), kla=(1, 500))
bounds = list(WIDE.values()) + [(np.log(a), np.log(b)) for a, b in OPW.values()]
def unpack(x):
    p = dict(ASM1); p.update({k: x[i] for i, k in enumerate(WIDE)})
    op = {k: float(np.exp(x[len(WIDE) + j])) for j, k in enumerate(OPW)}
    return p, op
def invasion(p, op):
    """Tasa de invasión de heterótrofos en el estado solo-nitrificantes; None si ese estado no existe."""
    d = 1 / op['SRT']; mA, mH = p['bA'] + d, p['bH'] + d; kap = op['kla'] * op['HRT']
    q = p['iXB'] + 1 / p['YA']; c3 = (4.57 - p['YA']) / p['YA']
    def N_of(O):
        g = p['muAm'] * O / (p['KOA'] + O); return p['KNH'] * mA / (g - mA) if g > mA else np.inf
    def phi(O):
        N = N_of(O); return kap * (p['Osat'] - O) - c3 * (op['Nin'] - N) / q
    if p['muAm'] <= mA: return None
    # O mínimo con el que los nitrificantes solos dejan N = N_in (más O → menos N)
    gNin = mA * (p['KNH'] + op['Nin']) / op['Nin']          # μ_A,máx·O/(K_OA+O) necesario para N = N_in
    if gNin >= p['muAm']: return None
    O_lo = p['KOA'] * gNin / (p['muAm'] - gNin)
    if O_lo >= p['Osat']: return None
    lo, hi = O_lo * (1 + 1e-12), p['Osat'] * (1 - 1e-12)
    if phi(lo) <= 0 or phi(hi) >= 0: return None
    O = brentq(phi, lo, hi)
    N = N_of(O); A = (op['Nin'] - N) / q
    if A <= 0: return None
    NO = A / p['YA']
    gO = O / (p['KOH'] + O); gNO = NO / (p['KNO'] + NO)
    return p['muHm'] * op['Sin'] / (p['KS'] + op['Sin']) * (gO + p['etag'] * (1 - gO) * gNO) - mH
def score(x):
    p, op = unpack(x)
    Os, G, g3 = G_curve(p, 1 / op['SRT'], op['kla'] * op['HRT'], op['Sin'], op['Nin'], nO=200)
    if g3 < 0: return 1.0
    f = np.isfinite(G)
    if f.sum() < 8: return 1.0
    inv = invasion(p, op)
    pen = 0.0 if (inv is None or inv > 0) else 10.0 + (-inv)
    g = G[f] / (np.max(np.abs(G[f])) + 1e-12)
    # segunda raíz: después del primer cruce, ¿cuánto vuelve G hacia su signo inicial?
    sg = np.sign(g); cross = np.where(sg[1:] != sg[:-1])[0]
    if len(cross) == 0:
        back = -1.0 + 0.5 * (1 - np.min(np.abs(g)))          # sin raíces: premiar acercarse a cero
    else:
        s0 = sg[0]; after = g[cross[0] + 1:]
        back = float(np.max(s0 * after))                     # > 0: volvió a cruzar → ≥ 2 raíces
    slope = np.array([-back])
    return float(max(np.min(slope), -1.0)) + pen      # recorte: un caso penalizado (≥ 9) siempre pierde
if __name__ == '__main__':
    res = differential_evolution(score, bounds, seed=int(sys.argv[1]), popsize=25, maxiter=250, tol=1e-12, polish=False)
    p, op = unpack(res.x)
    Os, G, _ = G_curve(p, 1 / op['SRT'], op['kla'] * op['HRT'], op['Sin'], op['Nin'], nO=5000)
    print(f"[refinada {sys.argv[1]}] objetivo = {res.fun:.5f} (< 0: dos o más coexistencias CON heterótrofos invasores; ≥ 9: solo con el estado sin heterótrofos estable); "
          f"raíces = {n_roots(Os, G)}; invasión = {invasion(p, op)}")
    print(json.dumps({k: round(float(v), 5) for k, v in p.items()}), json.dumps({k: round(v, 4) for k, v in op.items()}))

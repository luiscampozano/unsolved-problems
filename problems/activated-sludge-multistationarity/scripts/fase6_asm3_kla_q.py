"""Pendiente 1 (ASM3, kLa fijo): los equilibrios de coexistencia son las soluciones de kLa = q(O),
q(O) = demanda(O)/(O_sat − O). Si q es estrictamente creciente, hay a lo más uno para cada kLa.
q es proporcional a D (todo el estado escala con D), así que el TRH no influye.
Uso: python3 fase6_asm3_kla_q.py muestreo SEMILLA N | adversarial SEMILLA"""
import sys, json, numpy as np, warnings
warnings.filterwarnings('ignore')
from fase6_asm3_kla import P3, demand
KEYS = ('kH', 'KX', 'kSTO', 'KO2', 'KS', 'KSTO', 'muH', 'bH', 'bSTO', 'muA', 'KANH4', 'KAO2', 'bA')

def qcurve(p, d, Sin, Xsin, Nin, n=300):
    Os = np.geomspace(0.005, p['Osat'] * 0.995, n); q = []
    for O in Os:
        v = demand(p, O, 1.0, d, Sin, Xsin, Nin)
        q.append(np.nan if v is None else v['dem'] / (p['Osat'] - O))
    return Os, np.array(q)

def score(Os, q):
    f = np.isfinite(q)
    if f.sum() < 8: return 1.0
    lq = np.log(np.maximum(q[f], 1e-300)); lo = np.log(Os[f])
    return float(np.min(np.diff(lq) / np.diff(lo)))      # < 0: q no monótona

def draw(rng, w=1.0):
    p = dict(P3)
    for k in KEYS: p[k] = P3[k] * np.exp(rng.uniform(-w, w))
    p['YSTO'] = rng.uniform(0.7, 0.9); p['YH'] = rng.uniform(0.5, 0.75); p['YA'] = rng.uniform(0.15, 0.3)
    return p, 1 / np.exp(rng.uniform(np.log(2), np.log(80))), rng.uniform(5, 800), rng.uniform(5, 800), rng.uniform(5, 150)

if __name__ == '__main__':
    mode = sys.argv[1]; seed = int(sys.argv[2])
    if mode == 'muestreo':
        rng = np.random.default_rng(seed); N = int(sys.argv[3]); casos = malos = 0; peor = 1e9
        for k in range(N):
            p, d, Sin, Xsin, Nin = draw(rng)
            Os, q = qcurve(p, d, Sin, Xsin, Nin, n=200)
            s = score(Os, q)
            if s == 1.0: continue
            casos += 1; peor = min(peor, s)
            if s < 0: malos += 1; print("q NO MONÓTONA", json.dumps({kk: round(float(v), 4) for kk, v in p.items()}), d, Sin, Xsin, Nin)
        print(f"muestreo: {casos} casos factibles, {malos} con q no monótona; menor pendiente log-log de q = {peor:.4f}")
    else:
        from scipy.optimize import differential_evolution
        bounds = [(np.log(P3[k]) - 1.2, np.log(P3[k]) + 1.2) for k in KEYS] + [(0.6, 0.92), (0.45, 0.8), (0.1, 0.35),
                  (np.log(1 / 80), np.log(1 / 2)), (np.log(5), np.log(1500)), (np.log(5), np.log(1500)), (np.log(5), np.log(300))]
        def unpack(x):
            p = dict(P3)
            for i, k in enumerate(KEYS): p[k] = float(np.exp(x[i]))
            p['YSTO'], p['YH'], p['YA'] = x[13], x[14], x[15]
            return p, *[float(np.exp(v)) for v in x[16:]]
        def obj(x):
            p, d, Sin, Xsin, Nin = unpack(x); Os, q = qcurve(p, d, Sin, Xsin, Nin, n=120); return score(Os, q)
        res = differential_evolution(obj, bounds, seed=seed, popsize=15, maxiter=120, polish=False, tol=1e-12)
        p, d, Sin, Xsin, Nin = unpack(res.x)
        print(f"[adversarial {seed}] menor pendiente log-log de q = {res.fun:.5f} (< 0 rompería la unicidad)")
        print(json.dumps({k: round(float(v), 5) for k, v in p.items()}), f"d={d:.4f} Sin={Sin:.1f} Xsin={Xsin:.1f} Nin={Nin:.1f}")

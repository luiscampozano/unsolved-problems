"""L2.3: verificación genérica en la EDO completa de 6 estados de un caso (p, op) en JSON.
Reconstruye las coexistencias desde la reducción Ψ/G, las refina con Newton en la EDO, clasifica su
estabilidad y busca los estados de borde (sin heterótrofos, sin nitrificantes) con sus tasas de invasión.
Uso: python3 fase2_L23_verifica.py '<json p>' '<json op>'"""
import sys, json, numpy as np, warnings
warnings.filterwarnings('ignore')
from scipy.optimize import fsolve
from scipy.integrate import solve_ivp
from fase2_L23_psi import G_curve
from fase2_L23_anox import rhs, jac
p = json.loads(sys.argv[1]); op = json.loads(sys.argv[2]); p.setdefault('Osat', 8.0)
D, d, kla, Sin, Nin = 1 / op['HRT'], 1 / op['SRT'], op['kla'], op['Sin'], op['Nin']
args = (p, D, d, kla, Sin, Nin)
mH, mA = p['bH'] + d, p['bA'] + d
Os, G, _ = G_curve(p, d, kla * op['HRT'], Sin, Nin, nO=40000)
idx = [i for i in range(len(G) - 1) if np.isfinite(G[i]) and np.isfinite(G[i + 1]) and np.sign(G[i]) != np.sign(G[i + 1])]
qv = p['iXB'] + 1 / p['YA']; c4 = (1.71 - p['YA']) / p['YA']; g3 = (1 - p['YH']) / p['YH'] - c4 * p['iXB'] / qv
out = []
for i in idx:
    O = Os[i]; gO = O / (p['KOH'] + O); iO = 1 - gO
    N = p['KNH'] * mA / (p['muAm'] * O / (p['KOA'] + O) - mA)
    S_of = lambda NO: p['KS'] * mH / (p['muHm'] * (gO + p['etag'] * iO * NO / (p['KNO'] + NO)) - mH)
    psi = lambda NO: kla * op['HRT'] * (p['Osat'] - O) - 2.86 * NO - g3 * p['YH'] * (Sin - S_of(NO)) - c4 * (Nin - N) / qv
    lo, hi = 0.0, 1000.0
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if psi(mid) > 0 else (lo, mid)
    NO = lo; S = S_of(NO); R = p['YH'] * (Sin - S); A = (Nin - N - p['iXB'] * R) / qv
    y = fsolve(lambda z: rhs(z, *args), np.array([S, R * D / mH, N, NO, A * D / mA, O]), xtol=1e-14)
    ev = np.linalg.eigvals(jac(y, *args))
    out.append(y)
    print(f"coexistencia: S={y[0]:.3f} XH={y[1]:.1f} NH={y[2]:.3f} NO={y[3]:.3f} XA={y[4]:.2f} O={y[5]:.4f} "
          f"residuo={np.max(np.abs(rhs(y, *args))):.1e} λmáx={max(ev.real):+.4f} -> {'ESTABLE' if max(ev.real) < 0 else 'inestable'}")
# borde sin heterótrofos (solo nitrificantes)
try:
    f = lambda w: rhs(np.r_[w[0], 0.0, w[1:]], *args)[[0, 2, 3, 4, 5]]
    w = fsolve(f, [Sin, Nin / 2, Nin / 2, 10.0, 0.05], xtol=1e-14); yA = np.r_[w[0], 0.0, w[1:]]
    if np.max(np.abs(rhs(yA, *args))) < 1e-8 and yA[4] > 0:
        ev = np.linalg.eigvals(jac(yA, *args))
        print(f"solo nitrificantes: NH={yA[2]:.3f} NO={yA[3]:.3f} XA={yA[4]:.2f} O={yA[5]:.4f} λmáx={max(ev.real):+.4f} -> {'ESTABLE' if max(ev.real) < 0 else 'inestable'}")
except Exception as e:
    print("solo nitrificantes: no encontrado", e)
# simulaciones desde arranques variados
rng = np.random.default_rng(0)
finals = []
for t in range(8):
    y0 = np.array([rng.uniform(1, Sin), np.exp(rng.uniform(np.log(1), np.log(3000))), rng.uniform(0.1, Nin),
                   rng.uniform(0.1, 30), np.exp(rng.uniform(np.log(0.1), np.log(300))), rng.uniform(0.01, 8)])
    s = solve_ivp(lambda tt, z: rhs(np.maximum(z, 0), *args), (0, 8000), y0, method='LSODA', rtol=1e-9, atol=1e-10)
    z = s.y[:, -1]; finals.append(z)
    print(f"  arranque {t}: XH={z[1]:.2f} XA={z[4]:.2f} O={z[5]:.4f} NO={z[3]:.3f} NH={z[2]:.3f}")

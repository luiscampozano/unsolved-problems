"""L2.3: verificación del caso con dos coexistencias (semilla 2, caso 5834) en la EDO completa de 6 estados.
Se reconstruyen los equilibrios desde la reducción, se refinan con Newton en la EDO completa, se calculan
autovalores y se simula desde condiciones iniciales distintas."""
import os
import json, numpy as np, warnings
warnings.filterwarnings('ignore')
from scipy.optimize import fsolve
from scipy.integrate import solve_ivp
from fase2_L23_psi import G_curve
from fase2_L23_anox import rhs, jac
c = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'datos', 'l23_caso1.json'))) if __name__ == '__main__' else None
p, op = c['p'], c['op']
D, d, kla, Sin, Nin = 1 / op['HRT'], 1 / op['SRT'], op['kla'], op['Sin'], op['Nin']
args = (p, D, d, kla, Sin, Nin)
Os, G, _ = G_curve(p, d, kla * op['HRT'], Sin, Nin, nO=40000)
idx = [i for i in range(len(G) - 1) if np.isfinite(G[i]) and np.isfinite(G[i + 1]) and np.sign(G[i]) != np.sign(G[i + 1])]
mH, mA = p['bH'] + d, p['bA'] + d
eqs = []
for i in idx:
    O = Os[i]
    # reconstruir con la reducción: NO por Ψ = 0 (bisección), luego S, N, XH, XA
    from fase2_L23_psi import ASM1
    gO = O / (p['KOH'] + O); iO = 1 - gO
    N = p['KNH'] * mA / (p['muAm'] * O / (p['KOA'] + O) - mA)
    qv = p['iXB'] + 1 / p['YA']; c4 = (1.71 - p['YA']) / p['YA']; g3 = (1 - p['YH']) / p['YH'] - c4 * p['iXB'] / qv
    def S_of(NO):
        T = gO + p['etag'] * iO * NO / (p['KNO'] + NO); return p['KS'] * mH / (p['muHm'] * T - mH)
    def psi(NO):
        R = p['YH'] * (Sin - S_of(NO)); return kla * op['HRT'] * (p['Osat'] - O) - 2.86 * NO - g3 * R - c4 * (Nin - N) / qv
    lo, hi = 0.0, 500.0
    for _ in range(200):
        mid = (lo + hi) / 2
        if psi(mid) > 0: lo = mid
        else: hi = mid
    NO = lo; S = S_of(NO); R = p['YH'] * (Sin - S); A = (Nin - N - p['iXB'] * R) / qv
    y0 = np.array([S, R * D / mH, N, NO, A * D / mA, O])
    y = fsolve(lambda z: rhs(z, *args), y0, xtol=1e-13)
    res = np.max(np.abs(rhs(y, *args)))
    ev = np.linalg.eigvals(jac(y, *args))
    eqs.append(y)
    print(f"equilibrio: S={y[0]:.3f} XH={y[1]:.1f} NH={y[2]:.3f} NO={y[3]:.3f} XA={y[4]:.2f} O={y[5]:.4f} | residuo {res:.1e} | "
          f"autovalores {np.round(np.sort(ev.real),4)} -> {'ESTABLE' if max(ev.real) < 0 else 'inestable'}")
# estado sin nitrificantes
y = fsolve(lambda z: rhs(np.r_[z[:4], 0.0, z[4]], *args)[[0, 1, 2, 3, 5]], [S, 3000, Nin, 0.01, 1.0], xtol=1e-13)
yH = np.r_[y[:4], 0.0, y[4]]
ev = np.linalg.eigvals(jac(yH, *args))
print(f"solo heterótrofos: S={yH[0]:.3f} XH={yH[1]:.1f} NH={yH[2]:.2f} O={yH[5]:.4f} | residuo {np.max(np.abs(rhs(yH,*args))):.1e} | "
      f"autovalor máx {max(ev.real):+.5f} -> {'ESTABLE' if max(ev.real) < 0 else 'inestable'}")
print("simulaciones (5000 d):")
for name, y0 in [("lodo nitrificante", eqs[-1] * 1.05), ("pocos nitrificantes", np.r_[eqs[0][:4], 0.01, eqs[0][5]]),
                 ("cerca de eq. bajo-O", eqs[0] * 0.98), ("cerca de eq. alto-O", eqs[-1] * 0.98)]:
    s = solve_ivp(lambda t, z: rhs(np.maximum(z, 0), *args), (0, 5000), y0, method='LSODA', rtol=1e-10, atol=1e-10)
    z = s.y[:, -1]
    print(f"  {name:22s} -> XA={z[4]:.2f} O={z[5]:.4f} NO={z[3]:.3f} NH={z[2]:.3f}")

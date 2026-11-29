"""Control de la reducción de L2.4: se simula la EDO del modelo simplificado (aerobio, muerte–regeneración,
hidrólisis, amonificación instantánea, kLa fijo) y se compara con la raíz de Phi(O)."""
import numpy as np
from scipy.integrate import solve_ivp
from fase2_L24_kla_muerte import BASE as p, phi_roots, solve_given_O
D, d, kla, Sin, Xsin, Nin = 4.0, 1 / 10, 150.0, 70.0, 200.0, 40.0
e = p['iXB'] - p['fP'] * p['iXP']
def rhs(t, y):
    S, XS, XH, XA, N, O = np.maximum(y, 0)
    r1 = p['muH'] * S / (p['KS'] + S) * O / (p['KOH'] + O) * XH
    r3 = p['muA'] * N / (p['KNH'] + N) * O / (p['KOA'] + O) * XA
    dec = p['bH'] * XH + p['bA'] * XA
    hyd = p['kh'] * XS * XH / (p['KX'] * XH + XS) if XH + XS > 0 else 0.0
    return [D * (Sin - S) - r1 / p['YH'] + hyd,
            D * Xsin - d * XS + (1 - p['fP']) * dec - hyd,
            r1 - p['bH'] * XH - d * XH,
            r3 - p['bA'] * XA - d * XA,
            D * (Nin - N) - p['iXB'] * r1 - (p['iXB'] + 1 / p['YA']) * r3 + e * dec,
            kla * (p['Osat'] - O) - (1 - p['YH']) / p['YH'] * r1 - (4.57 - p['YA']) / p['YA'] * r3]
s = solve_ivp(rhs, (0, 3000), [10, 100, 1000, 50, 10, 2], method='LSODA', rtol=1e-10, atol=1e-10)
y = s.y[:, -1]
roots, _ = phi_roots(p, D, d, kla, Sin, Xsin, Nin, n=4000)
O = roots[0]; XH, XA, S, N, r = solve_given_O(p, O, D, d, Sin, Xsin, Nin)
print("simulación: O=%.4f XH=%.1f XA=%.2f S=%.3f N=%.3f" % (y[5], y[2], y[3], y[0], y[4]))
print("reducción : O=%.4f XH=%.1f XA=%.2f S=%.3f N=%.3f (raíces: %d)" % (O, XH, XA, S, N, len(roots)))

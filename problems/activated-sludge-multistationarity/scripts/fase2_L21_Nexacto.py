"""Tarea: L2.1 sin amonificación instantánea. ASM1 aerobio con OD fijo y la cadena de N exacta:
X_ND —(hidrólisis)→ S_ND —(amonificación k_a S_ND X_BH)→ S_NH.

Con OD fijo: μ_H s(S) = m := b_H + d fija S*, μ_A n(N) = m_A fija N*. Parametrizando por r = X_S/X_BH:
  H = k_h g(r) X_BH,   g(r) = r/(K_X + r),   h := H/X_S = k_h/(K_X + r)
  (S)    c − m X_BH/Y_H + H = 0                 → X_BH(r) = c/(m/Y_H − k_h g(r)),  c = D(S_in − S*)
  (X_ND) D X_ND,in − d X_ND + e·dec − h X_ND = 0 → X_ND = (D X_ND,in + e·dec)/(d + h)
  (S_ND) D(S_ND,in − S_ND) − k_a S_ND X_BH + h X_ND = 0
  (S_NH) D(N_in − N*) − i_XB m X_BH − (i_XB + 1/Y_A) m_A X_BA + k_a S_ND X_BH = 0
         dec = b_H X_BH + b_A X_BA,  e = i_XB − f_P i_XP.  Todo es lineal en X_BA → X_BA(r) explícito.
  Queda F(r) = D X_S,in − d r X_BH + (1 − f_P)·dec − k_h g(r) X_BH = 0.
Se valida contra la simulación y se busca (muestreo + evolución diferencial) un F con ≥ 2 raíces.
"""
import sys, json, numpy as np, warnings
warnings.filterwarnings('ignore')

BSM1 = dict(muH=4.0, KS=10.0, bH=0.3, kh=3.0, KX=0.1, muA=0.5, KNH=1.0, bA=0.05, ka=0.05,
            YH=0.67, YA=0.24, fP=0.08, iXB=0.08, iXP=0.06)


def F_curve(p, D, d, Sin, Xsin, Nin, SNDin, XNDin, n=3000):
    m, mA = p['bH'] + d, p['bA'] + d
    if p['muH'] <= m or p['muA'] <= mA:
        return None
    Ss = p['KS'] * m / (p['muH'] - m); Ns = p['KNH'] * mA / (p['muA'] - mA)
    c = D * (Sin - Ss)
    if c <= 0:
        return None
    e = p['iXB'] - p['fP'] * p['iXP']; q = p['iXB'] + 1 / p['YA']
    rmax = np.inf if p['kh'] <= m / p['YH'] else p['KX'] * (m / p['YH']) / (p['kh'] - m / p['YH'])
    r = np.geomspace(1e-6, min(rmax * (1 - 1e-9), 1e7), n)
    g = r / (p['KX'] + r); h = p['kh'] / (p['KX'] + r)
    XH = c / (m / p['YH'] - p['kh'] * g)
    alpha = (D * XNDin + e * p['bH'] * XH) / (d + h); beta = e * p['bA'] / (d + h)
    s0 = (D * SNDin + h * alpha) / (D + p['ka'] * XH); s1 = h * beta / (D + p['ka'] * XH)
    XA = (D * (Nin - Ns) - p['iXB'] * m * XH + p['ka'] * XH * s0) / (q * mA - p['ka'] * XH * s1)
    dec = p['bH'] * XH + p['bA'] * XA
    F = D * Xsin - d * r * XH + (1 - p['fP']) * dec - p['kh'] * g * XH
    feas = (XH > 0) & (XA > 0) & (q * mA - p['ka'] * XH * s1 > 0)
    return r, np.where(feas, F, np.nan), dict(Ss=Ss, Ns=Ns, XH=XH, XA=XA)


def nroots(F):
    return sum(1 for i in range(len(F) - 1) if np.isfinite(F[i]) and np.isfinite(F[i + 1]) and np.sign(F[i]) != np.sign(F[i + 1]))


def validate():
    """Comparación con simulación de la EDO de 8 estados (S, XS, XH, XA, SNH, SND, XND, XP)."""
    from scipy.integrate import solve_ivp
    p = BSM1; D, d = 4.0, 1 / 10; Sin, Xsin, Nin, SNDin, XNDin = 70.0, 200.0, 31.6, 7.0, 10.6
    def rhs(t, y):
        S, XS, XH, XA, NH, SND, XND = np.maximum(y, 0)
        r1 = p['muH'] * S / (p['KS'] + S) * XH; r3 = p['muA'] * NH / (p['KNH'] + NH) * XA
        H = p['kh'] * XS * XH / (p['KX'] * XH + XS) if XH + XS > 0 else 0.0
        r8 = H * XND / XS if XS > 1e-12 else 0.0
        dec = p['bH'] * XH + p['bA'] * XA; e = p['iXB'] - p['fP'] * p['iXP']
        return [D * (Sin - S) - r1 / p['YH'] + H, D * Xsin - d * XS + (1 - p['fP']) * dec - H, r1 - (p['bH'] + d) * XH,
                r3 - (p['bA'] + d) * XA, D * (Nin - NH) - p['iXB'] * r1 - (p['iXB'] + 1 / p['YA']) * r3 + p['ka'] * SND * XH,
                D * (SNDin - SND) - p['ka'] * SND * XH + r8, D * XNDin - d * XND + e * dec - r8]
    s = solve_ivp(rhs, (0, 3000), [10, 100, 1000, 50, 10, 1, 5], method='LSODA', rtol=1e-11, atol=1e-11)
    y = s.y[:, -1]
    r, F, aux = F_curve(p, D, d, Sin, Xsin, Nin, SNDin, XNDin, n=200000)
    i = [k for k in range(len(F) - 1) if np.isfinite(F[k]) and np.isfinite(F[k + 1]) and np.sign(F[k]) != np.sign(F[k + 1])]
    print(f"validación: simulación XH={y[2]:.3f} XA={y[3]:.3f} XS/XH={y[1]/y[2]:.5f} | reducción raíces r={[round(r[k],5) for k in i]} "
          f"XH={[round(aux['XH'][k],3) for k in i]} XA={[round(aux['XA'][k],3) for k in i]}")


def sample(rng):
    p = {k: v * np.exp(rng.uniform(-1.0, 1.0)) for k, v in BSM1.items()}
    p['YH'] = min(p['YH'], 0.8); p['YA'] = min(p['YA'], 0.35); p['fP'] = min(p['fP'], 0.2)
    op = dict(D=1 / np.exp(rng.uniform(np.log(0.05), np.log(3))), d=1 / np.exp(rng.uniform(np.log(2), np.log(80))),
              Sin=np.exp(rng.uniform(np.log(5), np.log(800))), Xsin=np.exp(rng.uniform(np.log(1), np.log(800))),
              Nin=np.exp(rng.uniform(np.log(5), np.log(100))), SNDin=rng.uniform(0, 20), XNDin=rng.uniform(0, 40))
    return p, op


if __name__ == '__main__':
    validate()
    rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
    N = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
    hist = {}; nonmono = 0
    for k in range(N):
        p, op = sample(rng)
        out = F_curve(p, **op, n=600)
        if out is None: continue
        r, F, _ = out
        nr = nroots(F); hist[nr] = hist.get(nr, 0) + 1
        f = np.isfinite(F)
        if f.sum() > 5:
            dF = np.diff(F[f])
            if (dF > 0).any() and (dF < 0).any(): nonmono += 1
        if nr >= 2:
            print("HIT", json.dumps({kk: round(float(v), 5) for kk, v in p.items()}), json.dumps({kk: round(float(v), 5) for kk, v in op.items()}))
    print("histograma de raíces:", dict(sorted(hist.items())), " F no monótona:", nonmono)

"""Pendiente: L2.4 con amonificación exacta (X_ND → S_ND → S_NH), kLa fijo, cinética BSM1 (Alex et al., 15 °C),
afluente con la composición de BSM1 a intensidad s (todas las concentraciones × s), sin siembra. D = 1 (todo escala).

Para cada O: S* y N* salen de las tasas (μ_H(S*,O) = m_H, μ_A(N*,O) = m_A); con ellos, el sistema de L2.1 exacto se
reduce a F(r) = 0 (raíz única si vale la condición de A9, que no depende de O). Coexistencia: X_A(O) > 0.
Estado sin nitrificantes: núcleo L1.3 F0(r0) = 0, con N_h del balance de N (cadena exacta, X_A = 0).
Equilibrios con kLa fijo: kLa = q(O) = [a_H X_H + a_A X_A + O]/(O_sat − O) (el + O es el O del efluente, D = 1);
sin nitrificantes: kLa = q_H(O) = [a_H X_H0 + O]/(O_sat − O).
Uso: python3 fase10_L24amon.py [N casos]"""
import sys, numpy as np, warnings
warnings.filterwarnings('ignore')
from scipy.optimize import brentq
P = dict(muH=4.0, KS=10.0, KOH=0.2, bH=0.3, kh=3.0, KX=0.1, muA=0.5, KNH=1.0, KOA=0.4, bA=0.05, ka=0.05,
         YH=0.67, YA=0.24, fP=0.08, iXB=0.08, iXP=0.06, Osat=8.0)
INF = dict(Sin=69.5, Xsin=202.32, Nin=31.56, SNDin=6.95, XNDin=10.59)

def a9_ratio(p, d, s):
    m, mA = p['bH'] + d, p['bA'] + d; e = p['iXB'] - p['fP'] * p['iXP']
    a = m / p['YH'] - (1 - p['fP']) * p['bH']; Q = (p['iXB'] + 1 / p['YA']) * mA - e * p['bA']
    XAbar = s * (INF['Nin'] + INF['SNDin'] + INF['XNDin']) / Q
    return a * Q / ((1 - p['fP']) * p['bA'] * (p['ka'] * s * (INF['SNDin'] + INF['XNDin']) + e * p['bH'] / 4 + p['ka'] * e * p['bA'] * XAbar))

def state(p, O, d, s, nitr=True):
    m, mA = p['bH'] + d, p['bA'] + d; gO = O / (p['KOH'] + O); gA = O / (p['KOA'] + O)
    if p['muH'] * gO <= m: return None
    S = p['KS'] * m / (p['muH'] * gO - m)
    Sin, Xsin, Nin, Dsn, Dxn = (s * INF[k] for k in ('Sin', 'Xsin', 'Nin', 'SNDin', 'XNDin'))
    if S >= Sin: return None
    c = Sin - S; e = p['iXB'] - p['fP'] * p['iXP']; mY = m / p['YH']; fb = 1 - p['fP']
    if nitr:
        if p['muA'] * gA <= mA: return None
        N = p['KNH'] * mA / (p['muA'] * gA - mA)
    def parts(r):
        h = p['kh'] / (p['KX'] + r); G = h * r
        if G >= mY: return None
        XH = c / (mY - G)
        if not nitr:
            XND = (Dxn + e * p['bH'] * XH) / (d + h); SND = (Dsn + h * XND) / (1 + p['ka'] * XH)
            F = Xsin - d * r * XH + fb * p['bH'] * XH - G * XH
            return F, XH, 0.0, SND, XND, h
        alpha = (Dxn + e * p['bH'] * XH) / (d + h); beta = e * p['bA'] / (d + h)
        s0 = (Dsn + h * alpha) / (1 + p['ka'] * XH); s1 = h * beta / (1 + p['ka'] * XH)
        XA = (Nin - N - p['iXB'] * m * XH + p['ka'] * XH * s0) / ((p['iXB'] + 1 / p['YA']) * mA - p['ka'] * XH * s1)
        F = Xsin - d * r * XH + fb * (p['bH'] * XH + p['bA'] * XA) - G * XH
        return F, XH, XA, s0 + s1 * XA, alpha + beta * XA, h
    rmax = np.inf if p['kh'] <= mY else p['KX'] * mY / (p['kh'] - mY)
    hi = min(rmax * (1 - 1e-12), 1e8); lo = 1e-12
    Flo, Fhi = parts(lo)[0], parts(hi)[0]
    if np.sign(Flo) == np.sign(Fhi): return None
    r = brentq(lambda x: parts(x)[0], lo, hi, xtol=1e-14, rtol=1e-14)
    F, XH, XA, SND, XND, h = parts(r)
    aH = (1 - p['YH']) / p['YH'] * m; aA = (4.57 - p['YA']) / p['YA'] * mA
    out = dict(r=r, XH=XH, XA=XA, S=S, SND=SND, XND=XND)
    if nitr:
        out['q'] = (aH * XH + aA * XA + O) / (p['Osat'] - O); out['N'] = N
    else:
        Nh = Nin + p['ka'] * SND * XH - p['iXB'] * m * XH + e * p['bH'] * XH   # amonio sin nitrificantes
        # (balance de N: D(N_in − N) + amonificación − i_XB μ X_H = 0; el N del decaimiento va a X_ND)
        Nh = Nin + p['ka'] * SND * XH - p['iXB'] * m * XH
        out['Nh'] = Nh; out['qH'] = (aH * XH + O) / (p['Osat'] - O)
        if p['muA'] * gA > mA: out['gH'] = Nh - p['KNH'] * mA / (p['muA'] * gA - mA)
        else: out['gH'] = -np.inf
    return out

if __name__ == '__main__':
    p = P; rng = np.random.default_rng(0); Ncase = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    Os = np.geomspace(0.003, 7.99, 1500); worst = dict(q=9, qH=9); badXA = badgH = 0; a9min = 9
    for k in range(Ncase):
        d = 1 / rng.uniform(3, 30); s = rng.uniform(0.25, 2.5)
        a9min = min(a9min, a9_ratio(p, d, s))
        q, qH, XA, gH = [], [], [], []
        for O in Os:
            v = state(p, O, d, s, True); w = state(p, O, d, s, False)
            q.append(v['q'] if v and v['XA'] > 0 else np.nan); XA.append(v['XA'] if v else np.nan)
            qH.append(w['qH'] if w else np.nan); gH.append(w['gH'] if w else np.nan)
        for nm, arr in (('q', np.array(q)), ('qH', np.array(qH))):
            i = np.where(np.isfinite(arr))[0]
            if len(i) > 5:
                c2 = np.diff(i) == 1; sl = np.diff(np.log(arr[i])) / np.diff(np.log(Os[i]))
                if c2.any(): worst[nm] = min(worst[nm], sl[c2].min())
        for arr, nm in ((np.array(XA), 'XA'), (np.array(gH), 'gH')):
            f = np.isfinite(arr); sg = np.sign(arr[f]); ch = np.sum(np.diff(sg) != 0)
            if ch > 1 or (ch == 1 and sg[0] > 0):
                if nm == 'XA': badXA += 1
                else: badgH += 1
    print(f"{Ncase} casos (TRS 3–30 d, intensidad 0,25–2,5 × BSM1): pendiente log-log mínima q = {worst['q']:.4f}, "
          f"q_H = {worst['qH']:.4f}; cruces raros X_A: {badXA}, g_H: {badgH}; cociente A9 mínimo = {a9min:.3f}")

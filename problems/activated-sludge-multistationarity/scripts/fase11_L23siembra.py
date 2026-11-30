"""Siembra + desnitrificación simultánea (L2.3 con X_H,in > 0), cinética BSM1 (ASM1, 15 °C) con decaimiento simple
(b_H endógeno equivalente = b_H(1 − Y_H(1 − f_P)) = 0,115 d⁻¹, por la conversión de muerte–regeneración), afluente
tipo BSM1 a intensidad s: S_in = 271,8 s (S_S + X_S de BSM1, todo como S porque L2.3 no tiene hidrólisis),
N_in = 49,1 s (NTK), X_H,in = 28,17 s. κ = kLa·TRH; todo por unidad de D (D = 1).

Reducción por S (a O fijo): el balance de X_H con siembra da T(O,S) explícito:
   T = m_H Y_H (S_in − S)/(μ_H s(S) (Y_H (S_in − S) + X_H,in)),  NO = K_NO g/(1 − g),  g = (T − g_O)/(η_g i_O)
y Ψ(O,S) = κ(O_sat − O) − O − 2,86 NO − γ₃ Y_H (S_in − S) − c₄ (N_in − N*)/q  es creciente en S: raíz única S(O).
Coexistencia: G(O) = m_A X_A/Y_A − c₁ R (1 − φ) − NO = 0, X_A = (N_in − N* − i_XB R)/(q m_A) > 0, NO ≥ 0.
Sin nitrificantes: NO = 0, T = g_O; S_H(O) de la ecuación de siembra; κ(O_sat − O) − O = (1 − Y_H)(S_in − S_H).
Uso: python3 fase11_L23siembra.py [N]"""
import sys, numpy as np, warnings
warnings.filterwarnings('ignore')
from scipy.optimize import brentq
bH_end = 0.3 * (1 - 0.67 * (1 - 0.08))
P = dict(muH=4.0, KS=10.0, KOH=0.2, KNO=0.5, etag=0.8, bH=bH_end, muA=0.5, KNH=1.0, KOA=0.4, bA=0.05,
         YH=0.67, YA=0.24, iXB=0.08, Osat=8.0)
INF = dict(Sin=271.82, Nin=49.1, XHin=28.17)

def consts(p):
    YA, YH, ix = p['YA'], p['YH'], p['iXB']
    q = ix + 1 / YA; c4 = (1.71 - YA) / YA; c1 = (1 - YH) / (2.86 * YH); g3 = (1 - YH) / YH - c4 * ix / q
    return q, c4, c1, g3

def at_S(p, O, d, kap, s, S):
    m, mA = p['bH'] + d, p['bA'] + d; Sin, Nin, XHin = (s * INF[k] for k in ('Sin', 'Nin', 'XHin'))
    gO = O / (p['KOH'] + O); iO = 1 - gO; gA = O / (p['KOA'] + O)
    T = m * p['YH'] * (Sin - S) / (p['muH'] * S / (p['KS'] + S) * (p['YH'] * (Sin - S) + XHin))
    g = (T - gO) / (p['etag'] * iO)
    NO = p['KNO'] * g / (1 - g) if g < 1 else np.inf
    q, c4, c1, g3 = consts(p)
    N = p['KNH'] * mA / (p['muA'] * gA - mA) if p['muA'] * gA > mA else np.inf
    R = p['YH'] * (Sin - S)
    Psi = kap * (p['Osat'] - O) - O - 2.86 * NO - g3 * R - c4 * (Nin - N) / q
    XA = (Nin - N - p['iXB'] * R) / (q * mA)
    phi = gO / T
    G = mA * XA / p['YA'] - c1 * R * (1 - phi) - NO
    return dict(T=T, g=g, NO=NO, Psi=Psi, XA=XA, G=G, R=R, N=N)

def coex(p, O, d, kap, s):
    """Raíz S de Ψ (creciente en S) con NO ≥ 0 (T ≥ g_O) y g < 1."""
    m = p['bH'] + d; Sin = s * INF['Sin']
    f = lambda S: at_S(p, O, d, kap, s, S)['Psi']
    lo, hi = 1e-9, Sin * (1 - 1e-12)
    if p['muA'] * O / (p['KOA'] + O) <= p['bA'] + d: return None
    try:
        # recortar al intervalo con 0 ≤ g < 1
        gs = lambda S: at_S(p, O, d, kap, s, S)['g']
        if gs(lo) < 0: return None
        if gs(hi) < 1 and False: pass
        # g decrece con S; buscar S donde g = 1 y g = 0
        Sg1 = brentq(lambda S: gs(S) - (1 - 1e-12), lo, hi) if gs(lo) >= 1 > gs(hi) else lo
        Sg0 = brentq(gs, lo, hi) if gs(hi) < 0 else hi
        a, b = max(Sg1, lo) * (1 + 1e-12), Sg0
        if not (f(a) < 0 < f(b)): return None
        S = brentq(f, a, b, xtol=1e-14)
    except Exception:
        return None
    return dict(at_S(p, O, d, kap, s, S), S=S)

def honly(p, O, d, kap, s):
    m = p['bH'] + d; Sin, Nin, XHin = (s * INF[k] for k in ('Sin', 'Nin', 'XHin')); gO = O / (p['KOH'] + O)
    f = lambda S: p['muH'] * S / (p['KS'] + S) * gO * (p['YH'] * (Sin - S) + XHin) - m * p['YH'] * (Sin - S)
    S = brentq(f, 1e-12, Sin, xtol=1e-14)
    gA = O / (p['KOA'] + O); mA = p['bA'] + d
    N = p['KNH'] * mA / (p['muA'] * gA - mA) if p['muA'] * gA > mA else np.inf
    R = p['YH'] * (Sin - S)
    return dict(S=S, Ores=kap * (p['Osat'] - O) - O - (1 - p['YH']) * (Sin - S), gH=Nin - N - p['iXB'] * R)

if __name__ == '__main__':
    p = P; rng = np.random.default_rng(0); Ncase = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    Os = np.geomspace(0.003, 7.99, 1200); badG = badXA = badgH = multi = 0; n = 0; g3 = consts(p)[3]
    for k in range(Ncase):
        d = 1 / rng.uniform(3, 30); kap = np.exp(rng.uniform(np.log(2), np.log(400))); s = rng.uniform(0.25, 1.75)
        G, XA, gH = [], [], []
        for O in Os:
            v = coex(p, O, d, kap, s); w = honly(p, O, d, kap, s)
            G.append(v['G'] if v and v['XA'] > 0 else np.nan); XA.append(v['XA'] if v else np.nan); gH.append(w['gH'])
        G, XA, gH = map(np.array, (G, XA, gH)); n += 1
        for arr, nm in ((G, 'G'), (XA, 'XA'), (gH, 'gH')):
            f = np.isfinite(arr) & (np.abs(arr) < 1e300); sg = np.sign(arr[f]); ch = np.sum(np.diff(sg) != 0)
            if ch > 1 or (ch == 1 and sg[0] > 0):
                if nm == 'G': badG += 1
                elif nm == 'XA': badXA += 1
                else: badgH += 1
        f = np.isfinite(G); multi += np.sum(np.diff(np.sign(G[f])) != 0) > 1
    print(f"γ₃ = {g3:.4f}; {n} casos: cruces raros G {badG}, X_A {badXA}, g_H {badgH}; casos con ≥ 2 coexistencias {multi}")

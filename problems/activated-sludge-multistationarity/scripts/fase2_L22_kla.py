"""Fase 2, L2.2: ASM1 aerobio reducido con kLa fijo (OD como estado).

Estados: S (S_S), XH, N (S_NH), XA, O (S_O). Sedimentador ideal (solubles D = 1/TRH, particulados d = 1/TRS).
  muH = muHm S/(KS+S) * O/(KOH+O),   muA = muAm N/(KNH+N) * O/(KOA+O)
  S'  = D(Sin - S) - muH XH / YH
  XH' = (muH - bH - d) XH
  N'  = D(Nin - N) - iXB muH XH - (iXB + 1/YA) muA XA
  XA' = (muA - bA - d) XA
  O'  = kLa (Osat - O) - (1-YH)/YH muH XH - (4.57 - YA)/YA muA XA
(Decaimiento simple, sin muerte–regeneración ni hidrólisis: así se aísla el efecto del oxígeno.)

Reducción exacta de los equilibrios con XH, XA > 0 (coexistencia):
  muH = mH := bH + d  ->  S = S(O) = KS mH / (muHm g_H(O) - mH),   g_H(O) = O/(KOH+O)   (decreciente en O)
  muA = mA := bA + d  ->  N = N(O) = KNH mA / (muAm g_A(O) - mA)                      (decreciente en O)
  XH = YH D (Sin - S)/mH ;   (iXB + 1/YA) mA XA = D(Nin - N) - iXB YH D (Sin - S)
  Balance de O:  Phi(O) := kLa (Osat - O) - D [ gamma (Sin - S(O)) + beta (Nin - N(O)) ] = 0
     beta  = (4.57 - YA) / (1 + iXB YA)
     gamma = (1 - YH) - beta iXB YH
Si gamma >= 0, Phi es estrictamente decreciente (S, N decrecen en O) -> a lo más UNA coexistencia.
Si gamma < 0 puede haber varias.
"""
import numpy as np
import sympy as sp

# --- verificación simbólica de la reducción ---
O, D, kLa, Osat, Sin, Nin, YH, YA, iXB, S, N, mH, mA = sp.symbols('O D kLa Osat Sin Nin YH YA iXB S N mH mA', positive=True)
XH = YH * D * (Sin - S) / mH
XA = (D * (Nin - N) - iXB * YH * D * (Sin - S)) / ((iXB + 1 / YA) * mA)
Obal = kLa * (Osat - O) - (1 - YH) / YH * mH * XH - (sp.Rational(457, 100) - YA) / YA * mA * XA
beta = (sp.Rational(457, 100) - YA) / (1 + iXB * YA)
gamma = (1 - YH) - beta * iXB * YH
Phi = kLa * (Osat - O) - D * (gamma * (Sin - S) + beta * (Nin - N))
assert sp.simplify(Obal - Phi) == 0
# y el balance de N se cumple por construcción:
assert sp.simplify(D * (Nin - N) - iXB * mH * XH - (iXB + 1 / YA) * mA * XA) == 0
print("OK: reducción exacta verificada (balance de O = Phi(O))")

ASM1 = dict(muHm=6.0, KS=20.0, KOH=0.2, bH=0.62, YH=0.67, muAm=0.8, KNH=1.0, KOA=0.4, bA=0.05, YA=0.24, iXB=0.086, Osat=8.0)


def gam(p):
    b = (4.57 - p['YA']) / (1 + p['iXB'] * p['YA'])
    return (1 - p['YH']) - b * p['iXB'] * p['YH'], b


def coexist(p, Sin_, Nin_, SRT, HRT, kla, n=20000):
    D, d = 1 / HRT, 1 / SRT
    mH, mA = p['bH'] + d, p['bA'] + d
    g, b = gam(p)
    Os = np.linspace(1e-6, p['Osat'] - 1e-9, n)
    gH, gA = Os / (p['KOH'] + Os), Os / (p['KOA'] + Os)
    ok = (p['muHm'] * gH > mH) & (p['muAm'] * gA > mA)
    S_ = np.where(ok, p['KS'] * mH / np.maximum(p['muHm'] * gH - mH, 1e-300), np.inf)
    N_ = np.where(ok, p['KNH'] * mA / np.maximum(p['muAm'] * gA - mA, 1e-300), np.inf)
    feas = ok & (S_ < Sin_) & (Nin_ - N_ > p['iXB'] * p['YH'] * (Sin_ - S_))
    Phi = kla * (p['Osat'] - Os) - D * (g * (Sin_ - S_) + b * (Nin_ - N_))
    roots = []
    for i in range(n - 1):
        if feas[i] and feas[i + 1] and np.sign(Phi[i]) != np.sign(Phi[i + 1]):
            roots.append(Os[i])
    return roots


def h_only(p, Sin_, Nin_, SRT, HRT, kla, n=20000):
    """Equilibrio solo con heterótrofos (XA = 0) e invasión de nitrificantes."""
    D, d = 1 / HRT, 1 / SRT
    mH, mA = p['bH'] + d, p['bA'] + d
    Os = np.linspace(1e-6, p['Osat'] - 1e-9, n)
    gH = Os / (p['KOH'] + Os)
    ok = p['muHm'] * gH > mH
    S_ = np.where(ok, p['KS'] * mH / np.maximum(p['muHm'] * gH - mH, 1e-300), np.inf)
    feas = ok & (S_ < Sin_)
    Phi = kla * (p['Osat'] - Os) - D * (1 - p['YH']) * (Sin_ - S_)
    out = []
    for i in range(n - 1):
        if feas[i] and feas[i + 1] and np.sign(Phi[i]) != np.sign(Phi[i + 1]):
            O0 = Os[i]; S0 = S_[i]
            N0 = Nin_ - p['iXB'] * p['YH'] * (Sin_ - S0)
            inv = p['muAm'] * N0 / (p['KNH'] + N0) * O0 / (p['KOA'] + O0) - mA if N0 > 0 else -mA
            out.append((O0, inv))
    return out


if __name__ == '__main__':
    g, b = gam(ASM1)
    print(f"Parámetros ASM1 por defecto: beta = {b:.3f}, gamma = {g:.4f}  ->  {'>= 0: a lo más una coexistencia' if g >= 0 else '< 0'}")
    print("iXB crítico (gamma = 0) con YH, YA por defecto:",
          sp.nsimplify(sp.solve(sp.Eq((1 - sp.Rational(67, 100)) * (1 + sp.Symbol('i') * sp.Rational(24, 100)),
                                      (sp.Rational(457, 100) - sp.Rational(24, 100)) * sp.Symbol('i') * sp.Rational(67, 100)), sp.Symbol('i'))[0]).evalf(4))
    rng = np.random.default_rng(1)
    multi, bist, tested = [], [], 0
    for _ in range(4000):
        p = dict(ASM1)
        p['iXB'] = rng.uniform(0.05, 0.25)          # incluye valores fuera de lo típico (0,068-0,086)
        p['YH'] = rng.uniform(0.55, 0.75)
        Sin_, Nin_ = rng.uniform(50, 600), rng.uniform(10, 80)
        SRT, HRT = np.exp(rng.uniform(np.log(2), np.log(40))), np.exp(rng.uniform(np.log(0.1), np.log(1.5)))
        kla = np.exp(rng.uniform(np.log(5), np.log(500)))
        tested += 1
        r = coexist(p, Sin_, Nin_, SRT, HRT, kla, n=4000)
        if len(r) >= 2:
            multi.append((round(p['iXB'], 3), round(p['YH'], 3), round(gam(p)[0], 3), round(Sin_), round(Nin_), round(SRT, 2), round(HRT, 3), round(kla, 1), [round(x, 3) for x in r]))
        h = h_only(p, Sin_, Nin_, SRT, HRT, kla, n=4000)
        if r and any(inv < 0 for _, inv in h):
            bist.append((round(p['iXB'], 3), round(gam(p)[0], 3), round(Sin_), round(Nin_), round(SRT, 2), round(HRT, 3), round(kla, 1), len(r)))
    print(f"\nMuestreo de {tested} casos: {len(multi)} con >= 2 coexistencias; {len(bist)} con coexistencia + estado sin nitrificar no invadible")
    for x in multi[:10]:
        print("  multi:", x)
    for x in bist[:10]:
        print("  bist :", x)
    print("gamma de los casos con multiplicidad:", sorted(set(x[2] for x in multi))[:20])

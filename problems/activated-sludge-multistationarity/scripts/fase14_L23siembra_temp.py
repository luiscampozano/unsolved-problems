"""B10 CON TEMPERATURA: igual que fase11_prueba.py con la temperatura Tc ∈ [T0, T1] °C como variable más (jets).
Corrección de BSM2 desde 15 °C (µ_H, b_H —y con él el b_H endógeno equivalente—, µ_A, b_A exponenciales con sus
valores a 10 °C: 3; 0,2; 0,3; 0,03; las K constantes) y O_sat(Tc) = 8 f(Tc)/f(15) (APHA 4500-O).
Uso: python3 fase14_L23siembra_temp.py prof O0 O1 TRS0 TRS1 κ0 κ1 s0 s1 T0 T1

Prueba asistida por computador (bolas Arb): SIEMBRA + DESNITRIFICACIÓN SIMULTÁNEA (L2.3 con X_H,in > 0), kLa fijo,
cinética BSM1 con decaimiento simple equivalente, afluente tipo BSM1 a intensidad s ∈ [0,25; 1,75] (con su siembra
X_H,in = 28,17 s), TRS 3–30 d, κ = kLa·TRH ∈ [2, 400] (cualquier TRH; D = 1). Modelo: fase11_L23siembra.py
(reducción validada contra la EDO a 10⁻¹³).

A O fijo, Ψ(O, S) es estrictamente creciente en S (T, g y NO decrecen con S; γ₃ > 0): raíz única S_c(O).
Sin nitrificantes: NO = 0, S_H(O) de la ecuación de siembra con T = g_O (raíz única).
Se certifica, en cada celda (O, d, κ, s), con forma centrada y jets de 2.º orden por función implícita:
 (G)  G(O) = m_A X_A/Y_A − c₁ R (1 − φ) − NO: G' > 0 en sus ceros, donde X_A > 0 y NO ≥ 0;
 (GA) X_A(O) a lo largo de la coexistencia: X_A' > 0 en sus ceros (con NO ≥ 0);
 (GN) NO(O): NO' < 0 en sus ceros (así {NO ≥ 0} es un intervalo O ≤ O₀);
 (GH) g_H(O) = N_in − N*(O) − i_XB Y_H (S_in − S_H(O)): g_H' > 0 en sus ceros.
Enunciado para las coexistencias con N* ≤ N_MAX mg N/L (por defecto 10, variable NMAX; el resultado final usa 5,
ver REVIEW B10; la planta nitrifica; BSM1 exige 4): N* decrece con O,
así que {N* ≤ N_MAX} = {O ≥ O_N} es un intervalo; la comparación de histéresis usa O_h > O_c ≥ O_N.
Con (G), (GA), (GN): a lo más una coexistencia. El estado sin nitrificantes es único (monotonía analítica). Sin
histéresis (analítico + (GH)): en la coexistencia, κ(O_sat − O_c) − O_c = 2,86 NO + (1−Y_H)/Y_H R_c + c₄ m_A X_A, y como
NO ≥ 0 ⇔ S_c ≤ S_H(O_c), R_c ≥ R_H(O_c); entonces el estado sin nitrificantes tiene O_h > O_c y
g_H(O_c) ≥ q m_A X_A > 0, así que g_H(O_h) > 0: es invadible.
Con κ ≤ 400 todo equilibrio cumple O ≤ κ O_sat/(κ + 1) ≤ 7,98 (κ(O_sat − O) − O = demanda ≥ 0): basta O ≤ 7,99.
Uso: python3 fase11_prueba.py prof O0 O1 TRS0 TRS1 κ0 κ1 s0 s1"""
import sys, time, signal, numpy as np
from flint import arb
from scipy.optimize import brentq
from fase11_L23siembra import P as P_, INF, consts
NV = 6                      # O, d, κ, s, Tc, NO (raíz)
Z = arb(0)

class J:
    __slots__ = ('v', 'o', 'g', 'go')
    def __init__(s, v, o=Z, g=None, go=None):
        s.v = v; s.o = o; s.g = g if g is not None else [Z] * NV; s.go = go if go is not None else [Z] * NV
    @staticmethod
    def c(x): return J(x if isinstance(x, arb) else arb(x))
    def __add__(s, t):
        t = t if isinstance(t, J) else J.c(t)
        return J(s.v + t.v, s.o + t.o, [a + b for a, b in zip(s.g, t.g)], [a + b for a, b in zip(s.go, t.go)])
    __radd__ = __add__
    def __neg__(s): return J(-s.v, -s.o, [-a for a in s.g], [-a for a in s.go])
    def __sub__(s, t): return s + (-(t if isinstance(t, J) else J.c(t)))
    def __rsub__(s, t): return J.c(t) + (-s)
    def __mul__(s, t):
        if not isinstance(t, J):
            t = t if isinstance(t, arb) else arb(t)
            return J(s.v * t, s.o * t, [a * t for a in s.g], [a * t for a in s.go])
        return J(s.v * t.v, s.o * t.v + s.v * t.o, [a * t.v + s.v * b for a, b in zip(s.g, t.g)],
                 [s.go[i] * t.v + s.o * t.g[i] + s.g[i] * t.o + s.v * t.go[i] for i in range(NV)])
    __rmul__ = __mul__
    def fun(s, f0, f1, f2):
        return J(f0, f1 * s.o, [f1 * a for a in s.g], [f2 * s.g[i] * s.o + f1 * s.go[i] for i in range(NV)])
    def inv(s): x = s.v; ix = 1 / x; return s.fun(ix, -ix * ix, 2 * ix * ix * ix)
    def __truediv__(s, t): return s * (t.inv() if isinstance(t, J) else 1 / (t if isinstance(t, arb) else arb(t)))
    def __rtruediv__(s, t): return s.inv() * t
    def sqrt(s): r = s.v.sqrt(); return s.fun(r, 1 / (2 * r), -1 / (4 * r * s.v))
    def exp(s): e = s.v.exp(); return s.fun(e, e, e)

P = {k: arb(str(v)) for k, v in P_.items()}
IN = {k: arb(str(v)) for k, v in INF.items()}
import os
NMAX = arb(os.environ.get('NMAX', '10'))   # enunciado: coexistencias con NH₄⁺ efluente N* ≤ N_MAX mg N/L (10 por defecto)
q_, c4_, c1_, g3_ = (arb(str(x)) for x in consts(P_))
# constantes exactas como bolas (consts en flotante se recalculan en Arb)
YA, YH, ix = P['YA'], P['YH'], P['iXB']
q_ = ix + 1 / YA; c4_ = (arb('1.71') - YA) / YA; c1_ = (1 - YH) / (arb('2.86') * YH); g3_ = (1 - YH) / YH - c4_ * ix / q_

R10 = dict(muH=3/4, bH=0.2/0.3, muA=0.3/0.5, bA=0.03/0.05)
def _fsat(T): return arb('14.652') - arb('0.41022') * T + arb('0.007991') * T * T - arb('0.000077774') * T * T * T
_F15 = _fsat(arb(15))
def params(Tc):
    p = dict(P)
    for k, r in R10.items(): p[k] = P[k] * ((15 - Tc) * (arb(r).log() / 5)).exp()
    p['Osat'] = P['Osat'] * _fsat(Tc) / _F15
    return p
def params_f(Tc):
    import math
    p = dict(P_)
    for k, r in R10.items(): p[k] = P_[k] * math.exp((15 - Tc) * math.log(r) / 5)
    p['Osat'] = P_['Osat'] * float((_fsat(arb(Tc)) / _F15).mid())
    return p

def S_of_T(T, Sin, XHin, m, sqrt, p):
    """Raíz en (0, S_in) de μ_H T S (Y_H(S_in − S) + X_H,in) = m Y_H (S_in − S)(K_S + S) (cuadrática), sin cancelación:
    S = 2|a0|/(a1 + √(a1² − 4 a2 a0)), a2 = m Y_H − μ_H T Y_H, a1 = μ_H T (Y_H S_in + X_H,in) − m Y_H (S_in − K_S),
    a0 = −m Y_H S_in K_S (es la raíz menor y la única en (0, S_in): f(0) < 0 < f(S_in))."""
    A = p['muH'] * T; B = m * p['YH']
    a2 = B - A * p['YH']; a1 = A * (p['YH'] * Sin + XHin) - B * (Sin - p['KS']); a0n = B * Sin * p['KS']
    disc = a1 * a1 + 4 * a2 * a0n
    # el discriminante verdadero es ≥ 0 (hay raíz real en (0, S_in) porque f(0) < 0 < f(S_in)); recortar a [0, ∞)
    dv = disc.v if isinstance(disc, J) else disc
    if not dv >= 0:
        lo = arb(0); dv2 = arb(max(dv.upper(), 0) / 2, max(dv.upper(), 0) / 2) if dv.upper() > 0 else arb(0)
        if isinstance(disc, J): disc = J(dv2, disc.o, disc.g, disc.go)
        else: disc = dv2
    return 2 * a0n / (a1 + sqrt(disc))

def model(O, d, kap, s, Tc, NO, branch, vmin=None, Nst=None):
    """branch 'H': estado sin nitrificantes (NO = 0, todo explícito); 'C': coexistencia con raíz NO (F = −Ψ, creciente)."""
    p = params(Tc); m = p['bH'] + d; mA = p['bA'] + d
    Sin, Nin, XHin = (s * IN[k] for k in ('Sin', 'Nin', 'XHin'))
    gO = O / (p['KOH'] + O); iO = 1 - gO; gA = O / (p['KOA'] + O)
    viaA = p['muA'] * gA - mA
    sq = (lambda x: x.sqrt())
    if branch == 'H':
        S = S_of_T(gO, Sin, XHin, m, sq, p); R = p['YH'] * (Sin - S)
        N = p['KNH'] * mA / viaA
        Psi0 = kap * (p['Osat'] - O) - O - g3_ * R - c4_ * (Nin - N) / q_
        return dict(hGH=(Nin - ix * R) * viaA - p['KNH'] * mA, viaA=viaA, Psi0=Psi0, NH=Nin - ix * R, KmA=p['KNH'] * mA,
                    hPsi0=(kap * (p['Osat'] - O) - O - g3_ * R - c4_ * Nin / q_) * viaA + c4_ / q_ * p['KNH'] * mA)
    if vmin is not None:                                   # en la coexistencia viaA ≥ vmin > 0 (ver _check)
        vv = viaA.v if isinstance(viaA, J) else viaA
        cut = arb(max(vv.lower(), vmin.lower()) / 2 + vv.upper() / 2, (vv.upper() - max(vv.lower(), vmin.lower())) / 2) \
            if vv.upper() > vmin.lower() else vmin
        viaA = J(cut, viaA.o, viaA.g, viaA.go) if isinstance(viaA, J) else cut
    y = 1 - p['KNO'] / (p['KNO'] + NO)                     # una sola aparición de NO (encierro más ajustado)
    T = gO + p['etag'] * iO * y
    S = S_of_T(T, Sin, XHin, m, sq, p); R = p['YH'] * (Sin - S)
    N = p['KNH'] * mA / viaA if Nst is None else Nst
    Psi = kap * (p['Osat'] - O) - O - arb('2.86') * NO - g3_ * R - c4_ * (Nin - N) / q_
    XA = (Nin - N - ix * R) / (q_ * mA)
    G = mA * XA / YA - c1_ * R * (1 - gO / T) - NO
    return dict(F=-Psi, NO=NO, XA=XA, G=G, hXA=(Nin - ix * R) * viaA - p['KNH'] * mA, viaA=viaA)

def model_f(O, d, kap, s, Tc, NO, vmin=0.0):
    p = params_f(Tc); m = p['bH'] + d; mA = p['bA'] + d
    Sin, Nin, XHin = (s * INF[k] for k in ('Sin', 'Nin', 'XHin'))
    gO = O / (p['KOH'] + O); iO = 1 - gO; gA = O / (p['KOA'] + O)
    T = gO + p['etag'] * iO * NO / (p['KNO'] + NO)
    A = p['muH'] * T; B = m * p['YH']
    a2 = B - A * p['YH']; a1 = A * (p['YH'] * Sin + XHin) - B * (Sin - p['KS']); a0n = B * Sin * p['KS']
    S = 2 * a0n / (a1 + (a1 * a1 + 4 * a2 * a0n) ** 0.5); R = p['YH'] * (Sin - S)
    q, c4, c1, g3 = consts(p)
    N = p['KNH'] * mA / max(p['muA'] * gA - mA, vmin, 1e-300)
    return -(kap * (p['Osat'] - O) - O - 2.86 * NO - g3 * R - c4 * (Nin - N) / q)


def seedJ(vals, odir):
    # odir = −1: ninguna variable lleva la dirección 'o'
    out = []
    for i, x in enumerate(vals):
        g = [Z] * NV; g[i] = arb(1)
        out.append(J(x, arb(1) if i == odir else Z, g, [Z] * NV))
    return out

def bracket(box, vmin=None):
    """Encierra la raíz NO ≥ 0 de F = −Ψ (creciente en NO). Si el extremo bajo llega a 0 basta F(NO_u) > 0: toda raíz
    con NO ≥ 0 cae en [0, NO_u] (donde no hay raíz con NO ≥ 0 no hay coexistencia y nada que certificar)."""
    Om, dm, km, sm, Tm = (float(b.mid()) for b in box)
    vf = float(vmin.lower()) if vmin is not None else 0.0
    f = lambda NO: model_f(Om, dm, km, sm, Tm, NO, vf)
    try:
        if f(0.0) < 0:
            hi = 1.0
            while f(hi) < 0 and hi < 1e7: hi *= 4
            NO0 = brentq(f, 0.0, hi, xtol=1e-15, rtol=1e-15)
        else:
            NO0 = 0.0
    except Exception:
        return None
    eps = 1e-10
    mids = [arb(b.mid()) for b in box]; rads = [arb(b.rad()) for b in box]
    def Fc(NO):                                    # forma centrada de F a NO fijo
        Mm = model(*mids, arb(NO), 'C', vmin)['F']
        Mb = model(*seedJ(list(box) + [arb(NO)], 0), 'C', vmin)['F']
        acc = Mm
        for i in range(5): acc = acc + Mb.g[i] * arb(0, 1) * rads[i]
        nv = Mb.v
        return acc.intersection(nv) if acc.overlaps(nv) else acc
    for _ in range(45):
        w = eps * (NO0 + 1e-3)
        Nl, Nu = max(NO0 - w, 0.0), NO0 + w
        if Fc(Nu) > 0 and (Nl == 0.0 or Fc(Nl) < 0): return (Nl, Nu)
        eps *= 3
        if eps > 1e7: return None
    return None

def rootjet(box, Sb, branch, vmin=None, Nst=None, odir=0):
    a = model(*seedJ(list(box) + [Sb], odir), branch, vmin, Nst)['F']
    Nfz = J(Nst.v) if isinstance(Nst, J) else Nst              # para F_NO, N* sin la dirección 'o'
    b = model(*seedJ(list(box) + [Sb], 5), branch, vmin, Nfz)['F']
    FS = b.o
    if not (FS > 0): return None
    SO = -a.o / FS; Si = [-a.g[i] / FS for i in range(5)]
    FOS = a.go[5]; FSS = b.go[5]
    go = [-(a.go[i] + FOS * Si[i] + b.go[i] * SO + FSS * SO * Si[i]) / FS for i in range(5)]
    return J(Sb, SO, Si + [Z], go + [Z])

def evaluate(box, branch, vmin=None):
    if branch == 'H':
        return model(*seedJ(list(box) + [arb(0)], 0), 'H')
    br = bracket(box, vmin)
    if br is None: return None
    Sb = arb((br[0] + br[1]) / 2, (br[1] - br[0]) / 2)
    SJ = rootjet(box, Sb, branch, vmin)
    if SJ is None: return None
    out = model(*seedJ(list(box), 0)[:5], SJ, branch, vmin); out['_Sb'] = Sb
    return out

def cval(Mm, Mb, key, rads):
    acc = Mm[key].v
    for i in range(5): acc = acc + Mb[key].g[i] * arb(0, 1) * rads[i]
    _ultimo([Mb[key].g[i] * rads[i] for i in range(5)])
    nv = Mb[key].v
    return acc.intersection(nv) if acc.overlaps(nv) else acc

def cder(Mm, Mb, key, rads):
    acc = Mm[key].o
    for i in range(5): acc = acc + Mb[key].go[i] * arb(0, 1) * rads[i]
    _ultimo([Mb[key].go[i] * rads[i] for i in range(5)])
    return acc

# Partición guiada (GUIA=1, por defecto): si la celda falla en (GH), (GA) o (G), se parte el eje que más aporta al
# ancho del encierro de esa derivada (|∂/∂x_i|·r_i). Solo cambia el orden de partición, no el rigor.
GUIA = os.environ.get('GUIA', '1') == '1'
PROG = int(os.environ.get('PROG', '100000'))   # cada cuántas celdas informar el avance
ULT = None; PISTA = None
def _ultimo(terms):
    global ULT
    try: ULT = [float(abs(x).upper()) for x in terms]
    except Exception: ULT = None
def _falla():
    global PISTA
    PISTA = ULT
    return False

class _TO(Exception): pass
def _alarm(*a): raise _TO()
signal.signal(signal.SIGALRM, _alarm)

def check(cell):
    global PISTA, ULT
    PISTA = None; ULT = None
    signal.setitimer(signal.ITIMER_REAL, 3.0)
    try: return _check(cell)
    except _TO: return False
    except (ZeroDivisionError, ValueError): return False
    finally: signal.setitimer(signal.ITIMER_REAL, 0)

def nstar_split(box, Sb, L):
    """Derivadas totales en O de X_A y G separando N*: Q' = Q'|_(N* fijo) + (dQ/dN*)·N*', con
    N*' = −K_NH m_A μ_A g_A'/viaA² (exacto; m_A no depende de O en ASM1). Devuelve (cota inferior de X_A', de G')."""
    O, d, kap, s, Tc = box; p = params(Tc)
    mA = p['bA'] + d; gA = O / (p['KOA'] + O); viaA = p['muA'] * gA - mA
    vlo = max(viaA.lower(), L.lower()); vhi = viaA.upper()
    if not vhi > vlo: return None
    vA = arb(vlo).union(arb(vhi))
    Nb = p['KNH'] * mA / vA
    mNd = p['KNH'] * mA * p['muA'] * (p['KOA'] / ((p['KOA'] + O) * (p['KOA'] + O))) / ((arb(vlo) * arb(vlo)).union(arb(vhi) * arb(vhi)))
    # (1) N* congelado
    Nf = J(Nb)
    SJ = rootjet(box, Sb, 'C', None, Nf, 0)
    if SJ is None: return None
    Mf = model(*seedJ(list(box), 0)[:5], SJ, 'C', None, Nf)
    # (2) dirección N*: N* con o = 1, sin dirección O en las demás
    Nn = J(Nb, arb(1))
    SJn = rootjet(box, Sb, 'C', None, Nn, -1)
    if SJn is None: return None
    Mn = model(*seedJ(list(box), -1)[:5], SJn, 'C', None, Nn)
    XAd = Mf['XA'].o - Mn['XA'].o * mNd
    Gd = Mf['G'].o - Mn['G'].o * mNd
    return XAd, Gd

def _check(cell):
    box = [arb((a + b) / 2, (b - a) / 2 * (1 + 1e-12)) for a, b in cell]
    mids = [arb((a + b) / 2) for a, b in cell]; rads = [arb((b - a) / 2) for a, b in cell]
    pb = params(box[4])
    if box[2] * (pb['Osat'] - box[0]) - box[0] < 0: return True     # κ(O_sat − O) < O: ningún equilibrio
    Hb = evaluate(box, 'H'); Hm = evaluate(mids, 'H')
    viaA = Hb['viaA'].v
    if viaA < 0: return True                                       # nitrificantes no viables
    vN = Hb['KmA'].v / NMAX                                        # N* ≤ N_MAX ⇔ viaA ≥ K_NH m_A/N_MAX
    if viaA < vN: return True                                      # N* > N_MAX en toda la celda: fuera del enunciado
    hGH = cval(Hm, Hb, 'hGH', rads)
    # h_GH < 0 ⇒ g_H < 0 (o viaA ≤ 0) ⇒ X_A < 0 en la coexistencia (h_XA ≤ h_GH porque R_c ≥ R_H): nada que certificar
    if hGH < 0: return True
    if not viaA > 0: return False
    if not (hGH > 0 or hGH < 0):
        if not cder(Hm, Hb, 'hGH', rads) > 0: return _falla()      # (GH): en los ceros de g_H, hGH' = viaA·g_H' > 0
    # coexistencia: NO ≥ 0 ⇔ Ψ(O, NO = 0) ≥ 0; hPsi0 = Ψ0·viaA (sin divisiones)
    hP = cval(Hm, Hb, 'hPsi0', rads)
    if hP < 0: return True                                         # sin coexistencia con NO ≥ 0
    # en la coexistencia X_A ≥ 0 y R_c ≥ R_H dan viaA ≥ L = K_NH m_A/(N_in − i_XB R_H) > 0
    NHu = Hb['NH'].v.upper()
    if not NHu > 0: return True                                    # N_in − i_XB R_H ≤ 0 ⇒ X_A < 0
    L = arb(max(Hb['KmA'].v.lower() / NHu, vN.lower()))
    if viaA.upper() < L.lower(): return True
    Cb = evaluate(box, 'C', L); Cm = evaluate(mids, 'C', L)
    if Cb is None or Cm is None: return False
    hXA = cval(Cm, Cb, 'hXA', rads)
    if hXA < 0: return True                                        # X_A < 0
    split = None
    if not hXA > 0:
        if not cder(Cm, Cb, 'hXA', rads) > 0:                      # (GA); alternativa: separar N*
            pista = ULT
            split = nstar_split(box, Cb['_Sb'], L)
            if split is None or not split[0] > 0:
                globals()['ULT'] = pista; return _falla()
    G = cval(Cm, Cb, 'G', rads)
    if G > 0 or G < 0: return True
    if cder(Cm, Cb, 'G', rads) > 0: return True                    # (G)
    pista = ULT
    if split is None: split = nstar_split(box, Cb['_Sb'], L)
    if split is not None and split[1] > 0: return True
    globals()['ULT'] = pista; return _falla()

def viaA_split(cell, k):
    """Si viaA cruza 0 en la celda o su ancho relativo es grande (N* = K m_A/viaA mal condicionado), parte la dimensión
    (O o d) que más contribuye, mientras esa dimensión no sea ya diminuta. Solo cambia el orden de partición."""
    p = params_f((cell[4][0] + cell[4][1]) / 2); (O0, O1), (d0, d1) = cell[0], cell[1]
    gA = lambda O: O / (p['KOA'] + O)
    v0 = p['muA'] * gA(O0) - p['bA'] - d1; v1 = p['muA'] * gA(O1) - p['bA'] - d0
    if v1 <= 0 or (v0 > 0 and (v1 - v0) < 0.5 * v1): return k
    cO = p['muA'] * (gA(O1) - gA(O0)); cd = d1 - d0
    kk = 0 if cO >= cd else 1
    if np.log(cell[kk][1] / cell[kk][0]) < 3e-4: return k
    return kk

def run(maxdepth, box, verbose=True):
    vol = lambda c: float(np.prod([np.log(b / a) for a, b in c]))   # (solo para el informe de avance)
    V0 = vol(box); done = 0.0; t0 = time.time(); stack = [(box, 0)]; ok = 0; fails = []; it = 0
    while stack:
        cell, dep = stack.pop(); it += 1
        if verbose and it % PROG == 0:
            print(f"  … {it} celdas, {ok} certificadas, {(100*done/V0 if V0 else 0):.3f} % del volumen, {time.time()-t0:.0f} s", flush=True)
        if check(cell): ok += 1; done += vol(cell); continue
        if dep >= maxdepth:
            fails.append(cell if len(fails) < 100 else None)
            if verbose and len(fails) <= 3: print('  SIN CERTIFICAR:', cell, flush=True)
            continue
        widths = [np.log(b / a) for a, b in cell]
        Os = params_f(cell[4][0])['Osat']
        if cell[0][0] > 1 and Os > cell[0][1]: widths[0] = np.log((Os - cell[0][0]) / (Os - cell[0][1]))   # cerca de saturación: log(O_sat − O)
        widths[0] *= 2
        k = int(np.argmax(widths))
        if GUIA and PISTA is not None and max(PISTA) > 0 and np.isfinite(max(PISTA)): k = int(np.argmax(PISTA))
        k = viaA_split(cell, k)
        a, b = cell[k]; mm = (a * b) ** 0.5
        if k == 0 and a > 1 and Os > b: mm = Os - ((Os - a) * (Os - b)) ** 0.5
        stack.append((cell[:k] + [(a, mm)] + cell[k + 1:], dep + 1)); stack.append((cell[:k] + [(mm, b)] + cell[k + 1:], dep + 1))
    return ok, fails, time.time() - t0

if __name__ == '__main__':
    a = sys.argv; md = int(a[1]) if len(a) > 1 else 50
    O0, O1, T0, T1, k0, k1, s0, s1, C0, C1 = (map(float, a[2:12]) if len(a) > 11 else (0.003, 8.97, 3, 30, 2, 400, 0.25, 1.75, 10, 20))
    ok, fails, t = run(md, [(O0, O1), (1 / T1, 1 / T0), (k0, k1), (s0, s1), (C0, C1)])
    print(f"caja: O ∈ [{O0}, {O1}], TRS ∈ [{T0}, {T1}] d, κ ∈ [{k0}, {k1}], intensidad ∈ [{s0}, {s1}]; N_MAX = {os.environ.get('NMAX', '10')} mg N/L; T ∈ [{C0}, {C1}] °C")
    print(f"celdas certificadas: {ok}; sin certificar: {len(fails)}; {t:.0f} s")
    if not fails: print("=> DEMOSTRADO (bolas Arb): a lo más una coexistencia, un estado sin nitrificantes y sin histéresis")

"""B9 CON TEMPERATURA, CAPA DEL UMBRAL DE LOS NITRIFICANTES (coordenada v = viaA en lugar de T).

Cerca del umbral (viaA → 0⁺) N* = K_NH m_A/viaA cambia órdenes de magnitud en un pedacito de T, y con T como
coordenada las celdas no cierran. Aquí la celda es (O, d, s, v) con v = viaA y T se despeja:
µ_A y b_A tienen el mismo factor de temperatura f(T) = (0,5/0,3)^((T − 15)/5) (BSM2), así que
viaA = f(T)·K(O) − d con K(O) = µ_A,15 O/(K_OA + O) − b_A,15, y T = 15 + 5 ln((v + d)/K)/ln(5/3).
v se parte en escala logarítmica, de modo que en cada celda N* varía a lo más un factor acotado.
Las derivadas en O que usan los criterios son a T fijo: la dirección o lleva δO = 1 y δv = ∂v/∂O|_T = (v + d)K'(O)/K(O)
(se comprueba que T no cambia en esa dirección: T.o = 0).
Esta corrida certifica SOLO la parte de coexistencia (hBA, X_A, (GA), (Q)) para los puntos con viaA ∈ [v0, v1] y
T ∈ [T0, T1]; el estado sin nitrificantes lo certifica fase13 en toda la caja, y fase13 con VDELEG=v1 omite la
coexistencia en las celdas con viaA ≤ v1. Para viaA < v0 no hay coexistencia si v0 < K_NH m_A/N_max (se comprueba).
Uso: python3 fase13v_umbral.py prof O0 O1 TRS0 TRS1 s0 s1 v0 v1 T0 T1
B9 CON TEMPERATURA: igual que fase10_prueba.py con T ∈ [T0, T1] °C como variable más (jets). Corrección de BSM2
(Alex et al.; µ_H, b_H, µ_A, b_A, k_h, k_a exponenciales desde 15 °C con sus valores a 10 °C: 3; 0,2; 0,3; 0,03; 2,5; 0,04;
las K constantes) y O_sat(T) = 8 f(T)/f(15) (f: solubilidad, APHA 4500-O). Uso: ... prof O0 O1 TRS0 TRS1 s0 s1 T0 T1

Prueba asistida por computador (bolas Arb): L2.4 con AMONIFICACIÓN EXACTA (X_ND → S_ND → S_NH), kLa fijo,
CINÉTICA BSM1 (ASM1, 15 °C; incluye k_a = 0,05), afluente con la composición de BSM1 a intensidad s ∈ [0,25; 1,75],
TRS 3–30 d, cualquier TRH (D = 1, todo escala) y cualquier kLa. Modelo validado contra la EDO (fase10_L24amon.py).
Enunciado para los equilibrios con S_S efluente ≤ 5 mg DQO/L (S* decrece con O, así que es un intervalo de O).

Variable de la raíz u = m_H/Y_H − G = c/X_H ∈ (0, m_H/Y_H), con G = k_h r/(K_X + r) (así X_H = c/u sin cancelaciones).
En cada celda (O, d, s) se certifica, con forma centrada y jets de 2.º orden (la raíz t(O, d, s) de F = 0 se
encierra por cambio de signo y sus derivadas salen del teorema de la función implícita):
 (Q)  q(O) = [a_H X_H + a_A X_A + O]/(O_sat − O) estrictamente creciente donde X_A ≥ 0;
 (H)  q_H(O) = [a_H X_H0 + O]/(O_sat − O) estrictamente creciente (estado sin nitrificantes, núcleo L1.3);
 (GA) X_A(O) cruza cero a lo más una vez y hacia arriba (X_A' > 0 en sus ceros);
 (GH) g_H(O) = N_h(O) − N*(O) (invasión de nitrificantes al estado sin ellos) idem.
Unicidad de la raíz a O fijo: coexistencia por fase10_monotonia.py (F estrictamente decreciente en t), núcleo L1.3
por el teorema de Lean `L13_unique`. Un cero de X_A es un cero de g_H (en X_A = 0 las ecuaciones de coexistencia
son las del estado sin nitrificantes más N = N*); como ambos cruzan una sola vez y hacia arriba, coinciden, y
{X_A > 0} = {g_H > 0}. Con X_H ≥ X_H0 (XH_mono de Lean: el decaimiento de X_A agrega sustrato) q > q_H en la
coexistencia. Entonces: a lo más una coexistencia, a lo más un estado sin nitrificantes, y si hay coexistencia en
O_c, el estado sin nitrificantes tiene O_h > O_c, g_H(O_h) > 0 y es invadible: sin histéresis.
Uso: python3 fase10_prueba.py prof O0 O1 TRS0 TRS1 s0 s1"""
import os, sys, time, signal, numpy as np
from flint import arb
from scipy.optimize import brentq
from fase10_L24amon import P as P_, INF
NV = 5                       # O, d, s, T, t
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
    def exp(s): e = s.v.exp(); return s.fun(e, e, e)
    def log(s): return s.fun(s.v.log(), 1 / s.v, -1 / (s.v * s.v))

P = {k: arb(str(v)) for k, v in P_.items()}
IN = {k: arb(str(v)) for k, v in INF.items()}
R10 = dict(muH=3/4, bH=0.2/0.3, muA=0.3/0.5, bA=0.03/0.05, kh=2.5/3, ka=0.04/0.05)
def _fsat(T): return arb('14.652') - arb('0.41022') * T + arb('0.007991') * T * T - arb('0.000077774') * T * T * T
_F15 = _fsat(arb(15))
_PCACHE = {}
def params(T):
    """Parámetros a la temperatura T (bola o jet). Memo por identidad (jets) o por valor exacto (bolas): mismo
    resultado, solo evita recalcular las exponenciales; nadie modifica el dict devuelto."""
    key = ('a', T.mid().man_exp(), T.rad().man_exp()) if isinstance(T, arb) else ('id', id(T))   # clave exacta
    hit = _PCACHE.get(key)
    if hit is not None and (key[0] == 'a' or hit[0] is T): return hit[1]
    p = _params(T)
    if len(_PCACHE) > 64: _PCACHE.clear()
    _PCACHE[key] = (T, p)
    return p

def _params(T):
    p = dict(P)
    for k, r in R10.items():
        x = (15 - T) * (arb(r).log() / 5)
        p[k] = P[k] * (x.exp())
    p['Osat'] = P['Osat'] * _fsat(T) / _F15
    return p
def params_f(T):
    import math
    p = dict(P_)
    for k, r in R10.items(): p[k] = P_[k] * math.exp((15 - T) * math.log(r) / 5)
    p['Osat'] = P_['Osat'] * float((_fsat(arb(T)) / _F15).mid())
    return p
TW = float(__import__('os').environ.get('TW', '1'))    # peso del eje 3 (aquí v, en escala log) al partir: 1. (El 20 venía de fase13, donde el eje 3 es T; con v hacía partir v sin fin: 10–200× más lento)
SMAX = arb(5)      # enunciado para los equilibrios con S_S efluente ≤ 5 mg DQO/L (la planta trata)

def common(O, d, s, T):
    p = params(T)
    m = p['bH'] + d; mA = p['bA'] + d
    gO = O / (p['KOH'] + O); gA = O / (p['KOA'] + O)
    viaH = p['muH'] * gO - m; viaA = p['muA'] * gA - mA
    Sin = s * IN['Sin']
    hS = viaH * Sin - p['KS'] * m                         # > 0 ⇔ S* < S_in (si viaH > 0)
    hS5 = viaH * SMAX - p['KS'] * m                       # > 0 ⇔ S* < S_MAX (si viaH > 0)
    return dict(m=m, mA=mA, gO=gO, gA=gA, viaH=viaH, viaA=viaA, hS=hS, hS5=hS5)

NMAXC = float(__import__('os').environ['NMAX']) if __import__('os').environ.get('NMAX') else None

def no_coex(O, d, s, T):
    """True si no puede haber coexistencia (X_A ≥ 0) en la caja: toda raíz de F cumple X_H ≤ X* (cota analítica de
    fase10_monotonia.py) y entonces N_libre ≤ N_max = N_in + S_ND,in + X_ND,in + e b_H X*; X_A ≥ 0 exige N* ≤ N_max,
    o sea N_max·viaA − K_NH m_A ≥ 0 (con viaA > 0). Si eso es < 0 (o viaA ≤ 0), no hay coexistencia."""
    p = params(T); C = common(O, d, s, T); m = C['m']; mA = C['mA']; mY = m / p['YH']; fb = 1 - p['fP']
    e = p['iXB'] - p['fP'] * p['iXP']
    if not C['viaH'] > 0: return False
    S = p['KS'] * m / C['viaH']
    Sin, Xsin, Nin, Dsn, Dxn = (s * IN[k] for k in ('Sin', 'Xsin', 'Nin', 'SNDin', 'XNDin'))
    c = Sin - S; Q = (p['iXB'] + 1 / p['YA']) * mA - e * p['bA']
    a2 = mY - fb * p['bH'] - fb * p['bA'] * e * p['bH'] / Q
    if not a2 > 0: return False
    Xs = (Xsin + c + fb * p['bA'] * (Nin + Dsn + Dxn) / Q) / a2
    Nmax = Nin + Dsn + Dxn + e * p['bH'] * Xs
    if NMAXC is not None and Nmax.lower() > NMAXC: Nmax = arb(NMAXC)   # enunciado acotado a N* ≤ NMAX (opcional)
    return bool(C['viaA'] < 0 or Nmax * C['viaA'] - p['KNH'] * mA < 0)

def vmin_coex(O, d, s, T):
    """Cota inferior de viaA en cualquier raíz con X_A ≥ 0: viaA ≥ K_NH m_A/N_max (ver no_coex). None si no se puede."""
    p = params(T); C = common(O, d, s, T); m = C['m']; mA = C['mA']; mY = m / p['YH']; fb = 1 - p['fP']
    e = p['iXB'] - p['fP'] * p['iXP']
    if not C['viaH'] > 0: return None
    S = p['KS'] * m / C['viaH']
    Sin, Xsin, Nin, Dsn, Dxn = (s * IN[k] for k in ('Sin', 'Xsin', 'Nin', 'SNDin', 'XNDin'))
    c = Sin - S; Q = (p['iXB'] + 1 / p['YA']) * mA - e * p['bA']
    a2 = mY - fb * p['bH'] - fb * p['bA'] * e * p['bH'] / Q
    if not a2 > 0: return None
    Xs = (Xsin + c + fb * p['bA'] * (Nin + Dsn + Dxn) / Q) / a2
    Nmax = Nin + Dsn + Dxn + e * p['bH'] * Xs
    if NMAXC is not None and Nmax.lower() > NMAXC: Nmax = arb(NMAXC)   # enunciado acotado a N* ≤ NMAX (opcional)
    return arb((p['KNH'] * mA).lower() / Nmax.upper())

def Fparts(O, d, s, T, t, nitr, vmin=None):
    """Ecuaciones a O fijo con la variable t. Devuelve F y las cantidades derivadas."""
    p = params(T); C = common(O, d, s, T)
    m, mA, viaH, viaA = C['m'], C['mA'], C['viaH'], C['viaA']
    S = p['KS'] * m / viaH
    Sin, Xsin, Nin, Dsn, Dxn = (s * IN[k] for k in ('Sin', 'Xsin', 'Nin', 'SNDin', 'XNDin'))
    c = Sin - S; e = p['iXB'] - p['fP'] * p['iXP']; mY = m / p['YH']; fb = 1 - p['fP']
    u = t                                                    # variable de la raíz: u = m_H/Y_H − G = c/X_H
    G = mY - u; h = (p['kh'] - mY + u) / p['KX']; r = p['KX'] * (mY - u) / (p['kh'] - mY + u)
    XH = c / u
    aH = (1 - p['YH']) / p['YH'] * m; aA = (arb('4.57') - p['YA']) / p['YA'] * mA
    if not nitr:
        XND = (Dxn + e * p['bH'] * XH) / (d + h); SND = (Dsn + h * XND) / (1 + p['ka'] * XH)
        F = Xsin - d * r * XH + fb * p['bH'] * XH - G * XH
        Nh = Nin + p['ka'] * SND * XH - p['iXB'] * m * XH
        return dict(F=F, XH=XH, Nh=Nh, Osat=p['Osat'], Nq=aH * XH + O, hBH=Nh * viaA - p['KNH'] * mA)
    alpha = (Dxn + e * p['bH'] * XH) / (d + h); beta = e * p['bA'] / (d + h)
    s0 = (Dsn + h * alpha) / (1 + p['ka'] * XH); s1 = h * beta / (1 + p['ka'] * XH)
    den = (p['iXB'] + 1 / p['YA']) * mA - p['ka'] * XH * s1
    Nfree = Nin - p['iXB'] * m * XH + p['ka'] * XH * s0     # X_A = (N_free − N*)/den
    if vmin is not None:          # recorte: en las raíces con X_A ≥ 0, viaA ≥ vmin (los demás puntos no importan)
        vv = viaA.v if isinstance(viaA, J) else viaA
        if vv.upper() > vmin.lower():
            lo = max(vv.lower(), vmin.lower()); cut = arb(lo).union(arb(vv.upper()))
        else:
            cut = vmin
        viaA = J(cut, viaA.o, viaA.g, viaA.go) if isinstance(viaA, J) else cut
    N = p['KNH'] * mA / viaA
    XA = (Nfree - N) / den
    F = Xsin - d * r * XH + fb * (p['bH'] * XH + p['bA'] * XA) - G * XH
    return dict(F=F, XH=XH, XA=XA, Osat=p['Osat'], Nq=aH * XH + aA * XA + O, NqH=aH * XH + O, Nfree=Nfree, hBA=Nfree * viaA - p['KNH'] * mA, den=den)

def Ffloat(O, d, s, T, t, nitr):
    p = params_f(T); m = p['bH'] + d; mA = p['bA'] + d; gO = O / (p['KOH'] + O); gA = O / (p['KOA'] + O)
    S = p['KS'] * m / (p['muH'] * gO - m)
    Sin, Xsin, Nin, Dsn, Dxn = (s * INF[k] for k in ('Sin', 'Xsin', 'Nin', 'SNDin', 'XNDin'))
    c = Sin - S; e = p['iXB'] - p['fP'] * p['iXP']; mY = m / p['YH']; fb = 1 - p['fP']
    u = t; G = mY - u; h = (p['kh'] - mY + u) / p['KX']; r = p['KX'] * (mY - u) / (p['kh'] - mY + u); XH = c / u
    if not nitr: return Xsin - d * r * XH + fb * p['bH'] * XH - G * XH
    alpha = (Dxn + e * p['bH'] * XH) / (d + h); beta = e * p['bA'] / (d + h)
    s0 = (Dsn + h * alpha) / (1 + p['ka'] * XH); s1 = h * beta / (1 + p['ka'] * XH)
    N = p['KNH'] * mA / (p['muA'] * gA - mA)
    XA = (Nin - N - p['iXB'] * m * XH + p['ka'] * XH * s0) / ((p['iXB'] + 1 / p['YA']) * mA - p['ka'] * XH * s1)
    return Xsin - d * r * XH + fb * (p['bH'] * XH + p['bA'] * XA) - G * XH

LN53 = (arb(5) / 3).log()

def Kfun(O):
    return P['muA'] * O / (P['KOA'] + O) - P['bA']

def toT(O, d, v):
    """T(O, d, v) a partir de viaA = f(T) K(O) − d (vale para bolas y jets)."""
    x = (v + d) / Kfun(O)
    return 15 + 5 * x.log() / LN53

LAST_V = None   # la coordenada v de la última celda convertida: common() la usa como viaA (evita la cancelación
                # µ_A(T) g_A − m_A ≈ 0 cerca del umbral, que multiplicaba los anchos ×20)

def VT(box):
    """Celda (O, d, s, v) → (O, d, s, T) en bolas."""
    global LAST_V
    O, d, s, v = box[:4]
    LAST_V = v
    return [O, d, s, toT(O, d, v)] + list(box[4:])

def seedJ(vals, odir):
    """Jets en coordenadas (O, d, s, v[, t]) devolviendo (O, d, s, T[, t]); la dirección o es ∂/∂O a T fijo (odir=0)
    o ∂/∂t (odir=4)."""
    n = len(vals)
    base = []
    for i, x in enumerate(vals):
        g = [Z] * NV; g[i] = arb(1)
        base.append(J(x, Z, g, [Z] * NV))
    O, d, s, v = base[:4]
    if odir == 0:
        Kd = P['muA'] * P['KOA'] / ((P['KOA'] + O) * (P['KOA'] + O))
        ov = (v + d) * Kd / Kfun(O)                      # ∂v/∂O a T fijo, como jet (sin dirección o propia)
        O = J(vals[0], arb(1), O.g, [Z] * NV)
        v = J(vals[3], ov.v, v.g, ov.g)
    rest = base[4:]
    if odir == 4 and rest: rest = [J(vals[4], arb(1), rest[0].g, [Z] * NV)]
    global LAST_V
    LAST_V = v
    return [O, d, s, toT(O, d, v)] + rest

def _seedJ_viejo(vals, odir):
    out = []
    for i, x in enumerate(vals):
        g = [Z] * NV; g[i] = arb(1)
        out.append(J(x, arb(1) if i == odir else Z, g, [Z] * NV))
    return out

CENTRADO = __import__('os').environ.get('CENTRADO', '1') == '1'
BRACKET2 = __import__('os').environ.get('BRACKET2', '1') == '1'   # arranque estimado del encierro de t (solo velocidad)

def Fcen(box, t, nitr):
    """Encierro de F(x, t) para x en la celda, con t fijo: forma de valor medio F(c, t) + Σ ∂F/∂x_i(celda, t)·[−r_i, r_i],
    intersecada con la evaluación directa. Riguroso (teorema del valor medio en x a t fijo)."""
    tb = arb(t)
    direct = Fparts(*VT(box), tb, nitr)['F']
    if all(b.rad() == 0 for b in box): return direct
    mids = [arb(b.mid()) for b in box]; rads = [arb(b.rad()) for b in box]
    try:
        Fm = Fparts(*VT(mids), tb, nitr)['F']
        G = Fparts(*seedJ(list(box) + [tb], 0), nitr)['F']
        acc = Fm
        for i in range(4): acc = acc + G.g[i] * arb(0, 1) * rads[i]
    except Exception:
        return direct
    if not (acc.is_finite() and direct.is_finite()): return acc if acc.is_finite() else direct
    return acc.intersection(direct) if acc.overlaps(direct) else acc.union(direct)

def bracket(O, d, s, T, nitr, box):
    """Encierra la raíz t de F (decreciente en t) para toda la caja: F(tl) > 0 y F(tu) < 0 certificados."""
    Om, dm, sm, Tm = (float(b.mid()) for b in VT(box))
    pf = params_f(Tm); mY = (pf['bH'] + dm) / pf['YH']
    f = lambda u: -Ffloat(Om, dm, sm, Tm, u, nitr)                # F crece con u: −F decrece
    lo, hi = mY * 1e-12, mY * (1 - 1e-15)
    try:
        if not (f(lo) > 0 > f(hi)): return None
        t0 = brentq(f, lo, hi, xtol=1e-16, rtol=1e-15)
    except Exception:
        return None
    eps, fac = 1e-9, 3.0
    if BRACKET2 and CENTRADO and not all(b.rad() == 0 for b in box):
        # punto de partida estimado (no afecta el rigor: el encierro se sigue certificando con Fcen abajo):
        # ancho del encierro de F a t = t0 dividido por |F_t| ≈ semiancho necesario del intervalo en t
        try:
            W = float(Fcen(box, t0, nitr).rad()); h = t0 * 1e-6
            Ft = abs(Ffloat(Om, dm, sm, Tm, t0 + h, nitr) - Ffloat(Om, dm, sm, Tm, t0 - h, nitr)) / (2 * h)
            if Ft > 0 and np.isfinite(W) and W > 0:
                eps, fac = max(1e-9, min(0.4, 1.2 * W / Ft / t0)), 1.6
        except Exception:
            pass
    for _ in range(40):
        tl, tu = max(t0 * (1 - eps), 0.0), t0 * (1 + eps)
        if CENTRADO:
            Fl, Fu = Fcen(box, tl, nitr), Fcen(box, tu, nitr)
        else:
            Fl = Fparts(*VT(box), arb(tl), nitr)['F']; Fu = Fparts(*VT(box), arb(tu), nitr)['F']
        if Fl < 0 and Fu > 0: return (tl, tu)
        eps *= fac
        if eps > 0.5: return None
    return None

def tjet(box, tb, nitr):
    """Jet de t(O, d, s) en el espacio (O, d, s, t), por función implícita."""
    a = Fparts(*seedJ(list(box) + [tb], 0), nitr)['F']      # dirección O
    b = Fparts(*seedJ(list(box) + [tb], 4), nitr)['F']      # dirección t
    Ft = b.o
    if not (Ft > 0): return None
    FO, Fi = a.o, a.g                                       # F_O, ∇F
    tO = -FO / Ft
    ti = [-Fi[i] / Ft for i in range(4)]                    # i = 0 (O), 1 (d), 2 (s), 3 (T)
    FOt = a.go[4]; Ftt = b.go[4]
    go = []
    for i in range(4):
        Fti = b.go[i]; FOi = a.go[i]
        go.append(-(FOi + FOt * ti[i] + Fti * tO + Ftt * tO * ti[i]) / Ft)
    return J(tb, tO, ti + [Z], go + [Z])

CONTRAER = __import__('os').environ.get('CONTRAER', '1') == '1'

def contract(box, tb, nitr, iters=6):
    """Encierro ajustado de la raíz t(x) en la celda (forma de valor medio, riguroso): si tb encierra t(x) para todo x
    de la celda y F_t > 0 en celda × tb, entonces t(x) = t(c) + ∇t(ξ)·(x − c) con ∇t(ξ) = −F_x/F_t evaluado en
    celda × tb; así t(celda) ⊂ t(c) + Σ ∇t(celda × tb)·[−r_i, r_i]. Se itera intersecando con tb."""
    if all(b.rad() == 0 for b in box): return tb
    mids = [arb(b.mid()) for b in box]; rads = [arb(b.rad()) for b in box]
    brc = bracket(*mids, nitr, mids)
    if brc is None: return tb
    tc = arb((brc[0] + brc[1]) / 2, (brc[1] - brc[0]) / 2)
    for _ in range(iters):
        tJ = tjet(box, tb, nitr)
        if tJ is None: return tb
        Y = tc
        for i in range(4): Y = Y + tJ.g[i] * arb(0, 1) * rads[i]
        if not Y.overlaps(tb): return tb
        new = Y.intersection(tb)
        shrink = new.rad() < 0.8 * tb.rad()
        tb = new
        if not shrink: break
    return tb

def evaluate(box, nitr):
    """Para la caja (bolas O, d, s): jets totales de las cantidades en la raíz, en el centro y en la caja."""
    br = bracket(*box, nitr, box)
    if br is None: return None
    tb = arb((br[0] + br[1]) / 2, (br[1] - br[0]) / 2)
    if CONTRAER: tb = contract(box, tb, nitr)
    tJ = tjet(box, tb, nitr)
    if tJ is None: return None
    return Fparts(*seedJ(list(box), 0)[:4], tJ, nitr)

def centered_val(Mm, Mb, key, rads, crit=False, Ob=None, Om=None):
    if crit:
        Fm, Fb = Mm[key], Mb[key]; Osm, Osb = Mm['Osat'], Mb['Osat']
        val = Fm.o * (Osm.v - Om) + Fm.v
        grad = [Fb.go[i] * (Osb.v - Ob) + Fb.g[i] + Fb.o * (Osb.g[i] - (arb(1) if i == 0 else Z)) for i in range(4)]
    else:
        val = Mm[key].v; grad = Mb[key].g
    acc = val
    for i in range(4): acc = acc + grad[i] * arb(0, 1) * rads[i]
    _ultimo([grad[i] * rads[i] for i in range(4)])
    if not crit:
        nv = Mb[key].v
        if acc.overlaps(nv): acc = acc.intersection(nv)
    return acc

def centered_deriv(Mm, Mb, key, rads):
    acc = Mm[key].o
    for i in range(4): acc = acc + Mb[key].go[i] * arb(0, 1) * rads[i]
    _ultimo([Mb[key].go[i] * rads[i] for i in range(4)])
    return acc

# Partición guiada (GUIA=1, por defecto): si la celda falla en un criterio con forma centrada, se parte el eje que más
# aporta al ancho de su encierro (|∂/∂x_i|·r_i). Solo cambia el orden de partición, no el rigor.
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

def XAd_identidad(box, Mm, Mb, rads):
    """Cota de X_A' (∂/∂O a T fijo) sin encerrar la derivada de N*, que es enorme cerca del umbral:
    X_A = (N_libre − N*)/den  ⇒  X_A'·den = N_libre' + (−N*') − X_A·den',
    con −N*' = K_NH m_A viaA_O/viaA² explícito: viaA_O = f(T) µ_A,15 K_OA/(K_OA + O)², f(T) = (v + d)/K(O), v = viaA.
    Devuelve una bola que contiene X_A'·den en la celda (o None)."""
    O, d, v = box[0], box[1], box[3]
    f = (v + d) / Kfun(O); mA = P['bA'] * f + d
    nN = P['KNH'] * mA * f * P['muA'] * P['KOA'] / ((P['KOA'] + O) * (P['KOA'] + O) * v * v)
    Nfd = centered_deriv(Mm, Mb, 'Nfree', rads); dend = centered_deriv(Mm, Mb, 'den', rads)
    XA = centered_val(Mm, Mb, 'XA', rads)
    return Nfd + nN - XA * dend

_common_T = common

def common(O, d, s, T):
    """Como en fase13, pero viaA = v exactamente (la coordenada), sin recalcularla por diferencia."""
    C = _common_T(O, d, s, T)
    if LAST_V is not None: C['viaA'] = LAST_V
    return C

def _check(cell):
    box = [arb((a + b) / 2, (b - a) / 2 * (1 + 1e-12)) for a, b in cell]
    mids = [arb((a + b) / 2) for a, b in cell]; rads = [arb((b - a) / 2) for a, b in cell]
    K = Kfun(box[0])
    if K.upper() <= 0: return True                                # µ_A g_A ≤ b_A: viaA < 0 a toda T, sin coexistencia
    # v = f(T) K − d con f creciente y T ≤ T1 ⇒ K = (v + d)/f(T) ≥ (v0 + d0)/f(T1): si K es menor en toda la celda,
    # ningún punto de la celda corresponde a una T del rango (incluye las celdas donde K cruza 0, con K ≤ 0 sin coexistencia)
    fT1 = (LN53 * (arb(TRANGO[1]) - 15) / 5).exp()
    if K.upper() < ((box[3] + box[1]) / fT1).lower(): return True
    if not K > 0: return False
    Tb = toT(box[0], box[1], box[3])
    if Tb.upper() < TRANGO[0] or Tb.lower() > TRANGO[1]: return True   # fuera del rango de temperatura
    bT = VT(box)
    pb = params(bT[3])
    if pb['Osat'] - box[0] < 0: return True                       # O > O_sat(T): ningún equilibrio
    C = common(*bT)
    if C['viaH'] < 0 or C['hS5'] < 0: return True                # sin heterótrofos o S* > S_MAX: fuera del enunciado
    if not (C['viaH'] > 0 and C['hS'] > 0): return False
    # --- coexistencia (el estado sin nitrificantes lo certifica fase13 en toda la caja)
    if no_coex(*bT): return True
    Mb = evaluate(box, True); Mm = evaluate(mids, True)
    if Mb is None or Mm is None:
        globals()['ULT'] = None
        return _falla()
    hBA = centered_val(Mm, Mb, 'hBA', rads)
    if hBA < 0: return True                                        # X_A < 0: sin coexistencia
    XA = centered_val(Mm, Mb, 'XA', rads)
    den = Mb['den'].v if isinstance(Mb['den'], J) else Mb['den']
    XAden = XAd_identidad(box, Mm, Mb, rads) if den > 0 else None   # X_A'·den, con den > 0
    if not XA > 0:
        XAd = centered_deriv(Mm, Mb, 'XA', rads)
        if not (XAd > 0 or (XAden is not None and XAden > 0)): return _falla()   # (GA)
    critQ = centered_val(Mm, Mb, 'Nq', rads, crit=True, Ob=box[0], Om=mids[0])
    if critQ > 0: return True                                      # (Q)
    pista = ULT
    # (Q) como suma de cotas: crit_Q = crit_QH + a_A (O_sat − O) X_A' + a_A X_A, con X_A' = (X_A'·den)/den por la identidad
    if XAden is not None:
        Os = Mb['Osat'].v
        if box[0].upper() < Os.lower():
            pT = params(bT[3]); aA = (arb('4.57') - pT['YA']) / pT['YA'] * C['mA']
            critQH = centered_val(Mm, Mb, 'NqH', rads, crit=True, Ob=box[0], Om=mids[0])
            XA = centered_val(Mm, Mb, 'XA', rads)
            if critQH + aA * (Os - box[0]) * XAden / den + aA * XA > 0: return True
    if box[0].upper() < (Mb['Osat'].v).lower():
        critQH = centered_val(Mm, Mb, 'NqH', rads, crit=True, Ob=box[0], Om=mids[0])
        if critQH > 0:
            if XAden is not None and XAden >= 0: return True
            XAd = centered_deriv(Mm, Mb, 'XA', rads)
            if XAd >= 0: return True
    globals()['ULT'] = pista
    return _falla()

TRANGO = (10.0, 20.0)

def run(maxdepth, box, verbose=True):
    vol = lambda c: float(np.prod([np.log(b / a) for a, b in c]))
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
        widths = [np.log(b / a) for a, b in cell]; widths[0] *= 2; widths[3] *= TW
        k = int(np.argmax(widths))
        if GUIA and PISTA is not None and max(PISTA) > 0 and np.isfinite(max(PISTA)): k = int(np.argmax(PISTA))
        a, b = cell[k]; mm = (a * b) ** 0.5
        stack.append((cell[:k] + [(a, mm)] + cell[k + 1:], dep + 1)); stack.append((cell[:k] + [(mm, b)] + cell[k + 1:], dep + 1))
    return ok, fails, time.time() - t0

if __name__ == '__main__':
    a = sys.argv
    maxdepth = int(a[1]) if len(a) > 1 else 50
    O0, O1, R0, R1, s0, s1, v0, v1, C0, C1 = map(float, a[2:12])
    TRANGO = (C0, C1)
    box = [(O0, O1), (1 / R1, 1 / R0), (s0, s1), (v0, v1)]
    ok, fails, t = run(maxdepth, box)
    print(f"caja: O ∈ [{O0}, {O1}], TRS ∈ [{R0}, {R1}] d, intensidad ∈ [{s0}, {s1}] × BSM1, viaA ∈ [{v0}, {v1}], T ∈ [{C0}, {C1}] °C")
    print(f"celdas certificadas: {ok}; sin certificar: {len(fails)}; {t:.0f} s")
    if not fails: print("=> DEMOSTRADO (bolas Arb): en la capa del umbral, a lo más una coexistencia y sin histéresis")

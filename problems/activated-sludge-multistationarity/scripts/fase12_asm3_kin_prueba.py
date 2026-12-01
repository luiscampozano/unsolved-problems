"""B8 CON TEMPERATURA (y cinética variable): igual que fase9_asm3_kla_prueba.py, más las variables opcionales
TEMPC="T0:T1" (corrección de temperatura de ASM3 y O_sat(T)) y KIN (factores sobre parámetros). Sin ellas reproduce B8.

Prueba asistida por computador (aritmética de bolas Arb, rigurosa): ASM3 aerobio + nitrificantes + N con kLa
fijo, CINÉTICA ASM3 POR DEFECTO (Gujer et al. 1999, 20 °C; modelo reducido de fase6_asm3_kla.py), operación
realista. Caja: TRS 3–30 d, S_S,in 20–300, X_S,in 20–500 mg DQO/L, N_in = ν (S_S,in + X_S,in) con ν 0,06–0,2;
cualquier TRH y cualquier kLa (q es proporcional a D, se toma D = 1). Enunciado para los equilibrios con heterótrofos
y S_S efluente ≤ 5 mg DQO/L (S_MAX). Corrida completa: fase9_correr_prueba.sh (≈ 4–5 h de CPU); resultado: B8.

Oxígeno que sale con el efluente: el balance exacto es kLa (O_sat − O) − D·O = demanda, o sea
kLa = D [q(O) + O/(O_sat − O)]. El término agregado es estrictamente creciente en O y es el mismo para q y q_H, así
que (Q), (H) y q > q_H implican lo mismo para el modelo exacto (comprobado: la demanda reducida coincide con la suma
de procesos de ASM3 completo sin anóxicos e i_N,SS = i_N,XS = 0 hasta 10⁻⁹; la diferencia era exactamente D·O).

En cada celda (O × parámetros) se certifica, con forma centrada (valor en el centro + gradiente × semiancho; el
gradiente y la derivada en O salen de derivación automática de segundo orden sobre bolas):
 (Q)  q(O) = demanda total/(O_sat − O) estrictamente creciente donde hay coexistencia:  Num'(O_sat−O) + Num > 0;
 (H)  q_H(O) (solo heterótrofos) estrictamente creciente donde el núcleo heterótrofo existe;
 (G)  g(O) = N_in − N*(O) − β X_H (numerador de X_A) cruza cero a lo más una vez y hacia arriba: g' > 0 en los ceros de g;
 (P)  N_h = N_in − β X_H > 0 (el amonio no se agota).
Con (Q),(G): a lo más una coexistencia. Con (H),(G),(P) y q > q_H donde X_A > 0 (el núcleo heterótrofo de ASM3 no
depende de X_A): si hay coexistencia en O_c, todo estado sin nitrificantes tiene O_h > O_c, g(O_h) > 0 y es
invadible (sin histéresis). Celdas descartadas solo si son certificadamente no factibles.
S es decreciente en O (s = κ/(k_STO τ) es suma y producto de factores positivos decrecientes en τ), así que
{S ≤ S_MAX} es un intervalo [O_S, O_sat) y los argumentos de monotonía valen dentro de él.
r = X_S/X_H es explícito: raíz positiva de θ d r² + (k_H − κ(1−θ) + θ d K_X) r − κ K_X (1−θ) = 0, θ = (S_in−S)/K.
Uso: python3 fase9_asm3_kla_prueba.py [profundidad máx] [O_mín] [TRS mín] [TRS máx] [O_máx]"""
import sys, time, signal, numpy as np
from flint import arb
from fase6_asm3_kla import P3
import os
# Parámetros cinéticos que varían: KIN="muA:0.7:1.3,bA:0.7:1.3" (factores sobre el valor ASM3 por defecto)
KIN = []
for _t in filter(None, os.environ.get('KIN', '').split(',')):
    _n, _a, _b = _t.split(':'); KIN.append((_n, float(_a), float(_b)))
# Temperatura: TEMPC="10:20" agrega T (°C) como variable. Corrección de ASM3 (Gujer et al. 1999, valores a 10 y 20 °C),
# interpolación exponencial p(T) = p20 (p10/p20)^((20 − T)/10); K, rendimientos y fracciones no cambian.
# O_sat(T) = 8 f(T)/f(20), f = solubilidad en agua dulce (APHA 4500-O): 8 mg/L a 20 °C, como en B8.
TEMP = tuple(map(float, os.environ['TEMPC'].split(':'))) if os.environ.get('TEMPC') else None
R10 = dict(kH=2/3, kSTO=0.5, muH=0.5, bH=0.5, bSTO=0.5, muA=0.35, bA=1/3)
NV = 5 + len(KIN) + (1 if TEMP else 0)  # variables: O, d, Sin, Xsin, nu, cinética, T (índice 0 = O)
Z = arb(0)

class J:
    """Jet: valor v, derivada en O (o), gradiente g[5], gradiente de la derivada en O (go[5])."""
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

P = {k: arb(str(v)) for k, v in P3.items()}

def _exp(x): return x.exp() if isinstance(x, (J, arb)) else arb(x).exp()
def _fsat(T): return arb('14.652') - arb('0.41022') * T + arb('0.007991') * T * T - arb('0.000077774') * T * T * T
_F20 = _fsat(arb(20))

def params(extra):
    """Parámetros con cinética variable (KIN) y temperatura (TEMP); extra = valores de esas variables (jets o bolas)."""
    p = dict(P)
    for (nm, _, _), v in zip(KIN, extra): p[nm] = v * P[nm]
    if TEMP:
        T = extra[len(KIN)]
        for nm, r in R10.items(): p[nm] = p[nm] * _exp((20 - T) * (arb(r).log() / 10))
        p['Osat'] = 8 * _fsat(T) / _F20
    return p
SMAX = arb(5)     # solo equilibrios con S_S efluente ≤ 5 mg DQO/L (la planta trata)

def model(O, d, Sin, Xsin, nu, *kin):
    p = params(kin)
    tau = O / (p['KO2'] + O)
    viaH = p['muH'] * tau - p['bH'] * tau - d
    # h_S > 0 ⇔ (si viaH > 0) S > S_MAX, sin divisiones: con c = s_MAX k_STO, s_MAX = S_MAX/(K_S + S_MAX),
    # h_S = [(b_H τ + d)/Y_H − c Y_STO τ]·viaH + (b_STO τ + d) K_STO (b_H τ + d) = Y_STO (κ − c τ)·viaH (SymPy)
    cS = SMAX / (p['KS'] + SMAX) * p['kSTO']
    hS = ((p['bH'] * tau + d) / p['YH'] - cS * p['YSTO'] * tau) * viaH + (p['bSTO'] * tau + d) * p['KSTO'] * (p['bH'] * tau + d)
    # ρ = K_STO g/(1 − g) con g = (b_H τ + d)/(μ_H τ), escrito sin la resta 1 − g (pierde precisión cerca del lavado):
    rho = p['KSTO'] * (p['bH'] * tau + d) / ((p['muH'] - p['bH']) * tau - d)
    kap = ((p['bH'] * tau + d) / p['YH'] + (p['bSTO'] * tau + d) * rho) / p['YSTO']
    s = kap / (p['kSTO'] * tau)
    S = p['KS'] * s / (1 - s)
    K = Sin - S + Xsin
    th = (Sin - S) / K
    a2 = th * d; a1 = p['kH'] - kap * (1 - th) + th * d * p['KX']; a0 = -kap * p['KX'] * (1 - th)
    r = -2 * a0 / (a1 + (a1 * a1 - 4 * a2 * a0).sqrt())
    XH = K / (kap + d * r)
    w = kap - d * (1 + rho) - p['fXI'] * p['bH'] * tau
    NumH = XH * w
    eN = p['iNBM'] - p['fXI'] * p['iNXI']
    beta = p['iNBM'] * (p['bH'] * tau + d) - eN * p['bH'] * tau
    Nin = nu * (Sin + Xsin)
    Nh = Nin - beta * XH
    tA = O / (p['KAO2'] + O); mA = p['bA'] * tA + d
    viaA = p['muA'] * tA - mA
    N = p['KANH4'] * mA / viaA
    g = Nin - N - beta * XH
    den = (p['iNBM'] + 1 / p['YA']) * mA - eN * p['bA'] * tA
    alpha = (arb('4.57') - p['YA']) / p['YA'] * mA + (1 - p['fXI']) * p['bA'] * tA
    Num = NumH + alpha / den * g
    hA = Nin * viaA - p['KANH4'] * mA        # < 0 ⇒ N* > N_in (o nitrificantes no viables): sin coexistencia
    return dict(hS=hS, viaH=viaH, one_s=1 - s, SinS=SMAX - S, viaA=viaA, hA=hA, NumH=NumH, Nh=Nh, g=g, Num=Num,
                bXH=beta * XH, Osat=p['Osat'] if isinstance(p['Osat'], J) else J.c(p['Osat']), aod=alpha / den, hB=(Nin - beta * XH) * viaA - p['KANH4'] * mA, KmA=p['KANH4'] * mA)

def model_hS(O, d, Sin, Xsin, nu, *kin):
    """h_S sobre bolas (sin jets), para descartar rápido la zona sin heterótrofos o con S > S_MAX."""
    p = params(kin)
    tau = O / (p['KO2'] + O); viaH = p['muH'] * tau - p['bH'] * tau - d
    cS = SMAX / (p['KS'] + SMAX) * p['kSTO']
    return ((p['bH'] * tau + d) / p['YH'] - cS * p['YSTO'] * tau) * viaH + (p['bSTO'] * tau + d) * p['KSTO'] * (p['bH'] * tau + d)

def crit_jet(F):
    """F jet de una función; devuelve (valor, gradiente) de F'(O)(O_sat − O) + F."""
    return None

def seed(vals):
    out = []
    for i, x in enumerate(vals):
        g = [Z] * NV; g[i] = arb(1)
        out.append(J(x, arb(1) if i == 0 else Z, g, [Z] * NV))
    return out

def centered(cell):
    """Encierros por forma centrada de: viaH, 1−s, S_in−S, viaA, Nh, g, g', critH, critQ."""
    mids = [arb((a + b) / 2) for a, b in cell]
    rads = [arb((b - a) / 2) for a, b in cell]
    box = [arb((a + b) / 2, (b - a) / 2 * (1 + 1e-12)) for a, b in cell]
    Mb0 = model_hS(*box)
    if Mb0 > 0: return {'hS_pos': True}
    Mm = model(*seed(mids)); Mb = model(*seed(box))
    Osm, Osb = Mm['Osat'], Mb['Osat']
    out = {}
    def enclose(val_m, grad_b):
        acc = val_m
        for i in range(NV): acc = acc + grad_b[i] * arb(0, 1) * rads[i]
        return acc
    for k in ('viaH', 'one_s', 'SinS', 'viaA', 'hA', 'hB', 'Nh', 'g'):
        out[k] = enclose(Mm[k].v, Mb[k].g); out[k + '_n'] = Mb[k].v
        out[k] = out[k].intersection(out[k + '_n']) if out[k].overlaps(out[k + '_n']) else out[k]
    out['gd'] = enclose(Mm['g'].o, Mb['g'].go)
    # descomposición con signos conocidos (para la zona donde N* = K_NH m_A/viaA es empinado):
    #   g' = −N*' − (βX_H)',  −N*' = K_NH μ_A d τ_A'/viaA² > 0  (identidad exacta: m_A' viaA − m_A viaA' = −μ_A d τ_A')
    #   critQ = critH + (O_sat − O)[(α/den)' g − (α/den)(βX_H)'] + (α/den) g + (O_sat − O)(α/den)(−N*')
    Ob, db = box[0], box[1]
    pb = params(box[5:])
    tAd = pb['KAO2'] / ((pb['KAO2'] + Ob) * (pb['KAO2'] + Ob))
    out['cN'] = pb['KANH4'] * pb['muA'] * db * tAd           # −N*' = cN / viaA²
    out['KmA'] = Mb['KmA'].v
    out['bXHd'] = enclose(Mm['bXH'].o, Mb['bXH'].go)
    out['aod'] = Mb['aod'].v; out['aodd'] = Mb['aod'].o; out['Osat_O'] = Osb.v - Ob
    for k, nm in (('NumH', 'critH'), ('Num', 'critQ')):
        Fm, Fb = Mm[k], Mb[k]
        val = Fm.o * (Osm.v - mids[0]) + Fm.v
        grad = [Fb.go[i] * (Osb.v - box[0]) + Fb.g[i] + Fb.o * (Osb.g[i] - (arb(1) if i == 0 else Z)) for i in range(NV)]
        out[nm] = enclose(val, grad)
        out[nm + '_t'] = [float(abs(grad[i] * rads[i]).upper()) for i in range(NV)]   # contribución de cada eje
    return out

# Partición guiada (GUIA=1): si la celda falla en (H) o (Q), se parte el eje que más aporta al ancho del encierro
# (|∂crit/∂x_i|·r_i). Solo cambia el orden de partición, no el rigor.
GUIA = os.environ.get('GUIA', '1') == '1'
PISTA = None
def _pista(t):
    global PISTA
    PISTA = t

class _TO(Exception): pass
def _alarm(*a): raise _TO()
signal.signal(signal.SIGALRM, _alarm)

def check(cell):
    """Envoltura con tope de tiempo: una celda que tarda > 2 s no se certifica (se parte). No afecta el rigor."""
    global PISTA
    PISTA = None
    signal.setitimer(signal.ITIMER_REAL, 2.0)
    try:
        return _check(cell)
    except _TO:
        return False
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)

def _check(cell):
    """Certifica la celda. N_in = ν(S_in + X_S,in) entra linealmente en N_h, g, h_A y critQ (y no entra en critH ni
    en g'), así que basta evaluar en los extremos de ν: si una cantidad lineal es > 0 en ambos extremos, lo es en
    todo el intervalo; g y h_A crecen con ν (g) o son < 0 en ambos extremos (h_A). Fuera de la región factible los
    criterios se exigen igual; solo se descarta una celda si es certificadamente no factible."""
    try:
        lo = centered(cell[:4] + [(cell[4][0], cell[4][0])] + cell[5:])
        if lo.get('hS_pos'): return True                                     # sin heterótrofos o S > S_MAX: fuera del enunciado
        hi = centered(cell[:4] + [(cell[4][1], cell[4][1])] + cell[5:])
    except Exception:
        return False
    pos = lambda x: x > 0; neg = lambda x: x < 0
    if neg(lo['Osat_O']): return True                                       # O > O_sat(T): ningún equilibrio
    if neg(lo['viaH']) or neg(lo['one_s']) or neg(lo['SinS']): return True   # S* > S_MAX (o sin heterótrofos): fuera del enunciado
    if not (pos(lo['viaH']) and pos(lo['one_s'])): return False
    if not pos(lo['critH']):                                                  # (H)
        _pista(lo['critH_t']); return False
    if not (pos(lo['Nh']) and pos(hi['Nh'])): return False                    # (P)
    if neg(lo['hA']) and neg(hi['hA']): return True                           # N* > N_in: sin coexistencia
    # h_B = (N_in − βX_H) viaA − K_NH m_A: con viaA > 0, g ≥ 0 ⇔ h_B ≥ 0 (sin divisiones); crece con ν si viaA > 0,
    # y si viaA ≤ 0 no hay nitrificantes viables. Así que h_B(ν_alto) < 0 ⇒ sin coexistencia en toda la celda.
    if neg(hi['hB']): return True
    if neg(hi['g']): return True                                              # g < 0 para todo ν
    # (G): basta g' > 0 en los ceros de g (cada cero es un cruce ascendente ⇒ a lo más uno). Si g > 0 en toda la
    # celda (g crece con ν, basta el extremo bajo), no hay ceros aquí.
    # En la región de coexistencia (g ≥ 0) vale viaA ≥ L := K_NH m_A/(N_in − βX_H) > 0, y 0 ≤ g ≤ N_h.
    L = hi['KmA'].lower() / hi['Nh'].upper()
    vA = lo['viaA']
    if vA.upper() < L: return True                                           # sin coexistencia en la celda
    l = max(vA.lower(), L); u = vA.upper()
    vlo, vhi = arb(l), arb(u)
    mNd = lo['cN'] / ((vlo * vlo).union(vhi * vhi))                           # −N*' > 0 en la coexistencia
    geff = arb(0).union(arb(hi['Nh'].upper()))
    def gd_ok(E):
        return pos(E['gd']) or pos(mNd - E['bXHd'])
    def critQ_ok(E):
        if pos(E['critQ']): return True
        alt = E['critH'] + E['Osat_O'] * (E['aodd'] * geff - E['aod'] * E['bXHd']) + E['aod'] * geff \
            + E['Osat_O'] * E['aod'] * mNd
        return pos(alt)
    if not pos(lo['g']) and not gd_ok(lo): return False                       # (G)
    # (Q): critQ es afín en ν (vía g); la forma alternativa usa g ∈ [0, N_h] y no depende de ν.
    if (critQ_ok(lo) and critQ_ok(hi)): return True
    _pista([max(a, b) for a, b in zip(lo['critQ_t'], hi['critQ_t'])])
    return False

KW = float(os.environ.get('KW', '1'))
BOX = [(None, 8.0), (1 / 30, 1 / 3), (20.0, 300.0), (20.0, 500.0), (0.06, 0.2)]
LOGV = [True, True, True, True, True]

def run(maxdepth, Omin, verbose=True, dlo=1 / 30, dhi=1 / 3, Omax=8.0, Sin=(20.0, 300.0)):
    box = [(Omin, Omax), (dlo, dhi), Sin] + BOX[3:] + [(a, b) for _, a, b in KIN] + ([TEMP] if TEMP else [])
    vol = lambda c: float(np.prod([np.log(b / a) for a, b in c[:4]]))
    V0 = vol(box); done = 0.0
    t0 = time.time(); stack = [(box, 0)]; ok = 0; fails = []; it = 0
    while stack:
        cell, dep = stack.pop(); it += 1
        if verbose and it % 100000 == 0: print(f"  … {it} celdas, {ok} certificadas, {100*done/V0:.3f} % del volumen, {time.time()-t0:.0f} s", flush=True)
        if check(cell): ok += 1; done += vol(cell); continue
        if dep >= maxdepth:
            fails.append(cell)
            if verbose and len(fails) <= 3: print('  SIN CERTIFICAR:', [(round(a, 7), round(b, 7)) for a, b in cell], flush=True)
            continue
        widths = [np.log(b / a) for a, b in cell]; widths[0] *= 2; widths[4] *= 0.05
        for j in range(5, len(widths)): widths[j] *= KW
        k = int(np.argmax(widths))
        if GUIA and PISTA is not None and max(PISTA) > 0:
            k = int(np.argmax(PISTA))
        a, b = cell[k]; m = (a * b) ** 0.5
        stack.append((cell[:k] + [(a, m)] + cell[k + 1:], dep + 1)); stack.append((cell[:k] + [(m, b)] + cell[k + 1:], dep + 1))
    return ok, fails, time.time() - t0

if __name__ == '__main__':
    maxdepth = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    Omin = float(sys.argv[2]) if len(sys.argv) > 2 else 0.01
    dlo = 1 / float(sys.argv[4]) if len(sys.argv) > 4 else 1 / 30      # TRS máx
    dhi = 1 / float(sys.argv[3]) if len(sys.argv) > 3 else 1 / 3       # TRS mín
    Omax = float(sys.argv[5]) if len(sys.argv) > 5 else 8.0
    import os
    Sin = (20.0, 300.0)
    if os.environ.get('CAJA'):          # CAJA="O0,O1,TRS0,TRS1,Sin0,Sin1" (reparto en GitHub Actions)
        Omin, Omax, T0, T1, S0, S1 = map(float, os.environ['CAJA'].split(','))
        dlo, dhi, Sin = 1 / T1, 1 / T0, (S0, S1)
    ok, fails, t = run(maxdepth, Omin, dlo=dlo, dhi=dhi, Omax=Omax, Sin=Sin)
    print(f"caja: O ∈ [{Omin}, {Omax}], TRS ∈ [{1/dhi:.4f}, {1/dlo:.4f}] d, S_S,in ∈ [{Sin[0]}, {Sin[1]}]; cinética: {os.environ.get('KIN', 'por defecto')}; T: {os.environ.get('TEMPC', '20 °C')}")
    print(f"celdas certificadas: {ok}; sin certificar: {len(fails)}; {t:.0f} s")
    for c in fails[:5]: print("  sin certificar:", [(round(a, 5), round(b, 5)) for a, b in c])
    if not fails: print("=> DEMOSTRADO (bolas Arb): en toda la caja, a lo más una coexistencia y sin histéresis de nitrificación")

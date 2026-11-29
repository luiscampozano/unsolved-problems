"""ESTADO: INTENTO NO TERMINADO (sesión 7). No forma parte de las afirmaciones del trabajo. El método es riguroso,
pero con forma centrada de primer orden hay que refinar casi uniformemente: a profundidad 14 aún fallan 15.616 de
15.808 celdas y el avance medido sugiere decenas de millones de celdas (días de CPU con 2 núcleos). Para terminarlo:
modelos de Taylor de orden alto, reparametrizar O por S (S es monótona en O) y cómputo en paralelo.

Prueba asistida por computador (aritmética de bolas Arb, rigurosa): ASM3 aerobio + nitrificantes + N con kLa
fijo, CINÉTICA ASM3 POR DEFECTO (Gujer et al. 1999, 20 °C; modelo reducido de fase6_asm3_kla.py), operación
realista. Caja: TRS 3–30 d, S_S,in 20–300, X_S,in 20–500 mg DQO/L, N_in = ν (S_S,in + X_S,in) con ν 0,06–0,2;
cualquier TRH y cualquier kLa (q es proporcional a D, se toma D = 1).

En cada celda (O × parámetros) se certifica, con forma centrada (valor en el centro + gradiente × semiancho; el
gradiente y la derivada en O salen de derivación automática de segundo orden sobre bolas):
 (Q)  q(O) = demanda total/(O_sat − O) estrictamente creciente donde hay coexistencia:  Num'(O_sat−O) + Num > 0;
 (H)  q_H(O) (solo heterótrofos) estrictamente creciente donde el núcleo heterótrofo existe;
 (G)  g(O) = N_in − N*(O) − β X_H (numerador de X_A) cruza cero a lo más una vez y hacia arriba: g' > 0 donde g ≥ 0;
 (P)  N_h = N_in − β X_H > 0 (el amonio no se agota).
Con (Q),(G): a lo más una coexistencia. Con (H),(G),(P) y q > q_H donde X_A > 0 (el núcleo heterótrofo de ASM3 no
depende de X_A): si hay coexistencia en O_c, todo estado sin nitrificantes tiene O_h > O_c, g(O_h) > 0 y es
invadible (sin histéresis). Celdas descartadas solo si son certificadamente no factibles.
r = X_S/X_H es explícito: raíz positiva de θ d r² + (k_H − κ(1−θ) + θ d K_X) r − κ K_X (1−θ) = 0, θ = (S_in−S)/K.
Uso: python3 fase9_asm3_kla_prueba.py [profundidad máx] [O_mín] [TRS mín] [TRS máx]"""
import sys, time, numpy as np
from flint import arb
from fase6_asm3_kla import P3
NV = 5          # variables: O, d, Sin, Xsin, nu (índice 0 = O)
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

P = {k: arb(str(v)) for k, v in P3.items()}
SMAX = arb(20)    # solo equilibrios con S_S efluente ≤ 20 mg DQO/L (la planta trata; S_S,in ≥ 20)

def model(O, d, Sin, Xsin, nu):
    p = P
    tau = O / (p['KO2'] + O)
    viaH = p['muH'] * tau - p['bH'] * tau - d
    grho = (p['bH'] * tau + d) / (p['muH'] * tau)
    rho = p['KSTO'] * grho / (1 - grho)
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
    return dict(viaH=viaH, one_s=1 - s, SinS=SMAX - S, viaA=viaA, hA=hA, NumH=NumH, Nh=Nh, g=g, Num=Num)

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
    Mm = model(*seed(mids)); Mb = model(*seed(box))
    Osat = P['Osat']
    out = {}
    def enclose(val_m, grad_b):
        acc = val_m
        for i in range(NV): acc = acc + grad_b[i] * arb(0, 1) * rads[i]
        return acc
    for k in ('viaH', 'one_s', 'SinS', 'viaA', 'hA', 'Nh', 'g'):
        out[k] = enclose(Mm[k].v, Mb[k].g); out[k + '_n'] = Mb[k].v
        out[k] = out[k].intersection(out[k + '_n']) if out[k].overlaps(out[k + '_n']) else out[k]
    out['gd'] = enclose(Mm['g'].o, Mb['g'].go)
    for k, nm in (('NumH', 'critH'), ('Num', 'critQ')):
        Fm, Fb = Mm[k], Mb[k]
        val = Fm.o * (Osat - mids[0]) + Fm.v
        grad = [Fb.go[i] * (Osat - box[0]) + Fb.g[i] - (Fb.o if i == 0 else Z) for i in range(NV)]
        out[nm] = enclose(val, grad)
    return out

def check(cell):
    """Certifica la celda. N_in = ν(S_in + X_S,in) entra linealmente en N_h, g, h_A y critQ (y no entra en critH ni
    en g'), así que basta evaluar en los extremos de ν: si una cantidad lineal es > 0 en ambos extremos, lo es en
    todo el intervalo; g y h_A crecen con ν (g) o son < 0 en ambos extremos (h_A). Fuera de la región factible los
    criterios se exigen igual; solo se descarta una celda si es certificadamente no factible."""
    try:
        lo = centered(cell[:4] + [(cell[4][0], cell[4][0])])
        hi = centered(cell[:4] + [(cell[4][1], cell[4][1])])
    except Exception:
        return False
    pos = lambda x: x > 0; neg = lambda x: x < 0
    if neg(lo['viaH']) or neg(lo['one_s']) or neg(lo['SinS']): return True   # S* > 20 mg/L (o sin heterótrofos): fuera del enunciado
    if not (pos(lo['viaH']) and pos(lo['one_s'])): return False
    if not pos(lo['critH']): return False                                     # (H)
    if not (pos(lo['Nh']) and pos(hi['Nh'])): return False                    # (P)
    if neg(lo['hA']) and neg(hi['hA']): return True                           # N* > N_in: sin coexistencia
    if not pos(lo['viaA']): return False
    if neg(hi['g']): return True                                              # g < 0 para todo ν
    if not pos(lo['gd']): return False                                        # (G)
    if not (pos(lo['critQ']) and pos(hi['critQ'])): return False              # (Q)
    return True

BOX = [(None, 8.0), (1 / 30, 1 / 3), (20.0, 300.0), (20.0, 500.0), (0.06, 0.2)]
LOGV = [True, True, True, True, True]

def run(maxdepth, Omin, verbose=True, dlo=1 / 30, dhi=1 / 3):
    box = [(Omin, 8.0), (dlo, dhi)] + BOX[2:]
    vol = lambda c: float(np.prod([np.log(b / a) for a, b in c]))
    V0 = vol(box); done = 0.0
    t0 = time.time(); stack = [(box, 0)]; ok = 0; fails = []; it = 0
    while stack:
        cell, dep = stack.pop(); it += 1
        if check(cell): ok += 1; done += vol(cell); continue
        if dep >= maxdepth: fails.append(cell); continue
        widths = [np.log(b / a) for a, b in cell]; widths[0] *= 2; widths[4] *= 0.05
        k = int(np.argmax(widths)); a, b = cell[k]; m = (a * b) ** 0.5
        stack.append((cell[:k] + [(a, m)] + cell[k + 1:], dep + 1)); stack.append((cell[:k] + [(m, b)] + cell[k + 1:], dep + 1))
        if verbose and it % 20000 == 0: print(f"  … {it} celdas, {ok} certificadas, {100*done/V0:.3f} % del volumen, {time.time()-t0:.0f} s", flush=True)
    return ok, fails, time.time() - t0

if __name__ == '__main__':
    maxdepth = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    Omin = float(sys.argv[2]) if len(sys.argv) > 2 else 0.01
    dlo = 1 / float(sys.argv[4]) if len(sys.argv) > 4 else 1 / 30      # TRS máx
    dhi = 1 / float(sys.argv[3]) if len(sys.argv) > 3 else 1 / 3       # TRS mín
    ok, fails, t = run(maxdepth, Omin, dlo=dlo, dhi=dhi)
    print(f"celdas certificadas: {ok}; sin certificar: {len(fails)}; {t:.0f} s")
    for c in fails[:5]: print("  sin certificar:", [(round(a, 5), round(b, 5)) for a, b in c])
    if not fails: print("=> DEMOSTRADO (bolas Arb): en toda la caja, a lo más una coexistencia y sin histéresis de nitrificación")

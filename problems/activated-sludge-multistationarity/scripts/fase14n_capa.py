"""B10 CON TEMPERATURA, CAPA DE NO (coordenada NO en lugar de κ): para las zonas donde fase14 se traba.

Dónde se traba fase14: con carga alta (s ≈ 1,6–1,75), O bajo y κ ≈ 30–35, la raíz NO de Ψ = 0 es el pequeño
residuo de dos términos grandes (κ(O_sat − O) ≈ g₃R + …), así que NO cambia ≈ 50 por unidad de s y cerca de NO = 0
(borde de la coexistencia) las celdas en (O, d, κ, s, T) solo cierran diminutas.
Aquí la celda es (O, d, NO, s, T): κ aparece LINEAL en Ψ, así que se despeja sin buscar raíces:
    κ = (O + 2,86 NO + g₃ R + c₄ (N_in − N*)/q) / (O_sat − O),
y X_A, G, h_XA (que no dependen de κ) se evalúan directo en la celda. Se descartan las celdas cuyo κ cae fuera de
[κ0, κ1]. NO ≥ 0 por construcción (la coexistencia es exactamente NO ≥ 0).
Las derivadas en O de los criterios son a κ fijo (a lo largo de la rama): δO = 1, δNO = w = −κ_O/κ_NO
(κ_NO = −Ψ_NO/(O_sat − O) > 0: F = −Ψ es creciente en NO, el mismo hecho que usa fase14 para la unicidad de la raíz).
Con dos pasadas de jets (dirección O y dirección NO): D Q = Q_O + w Q_NO, y su gradiente
∂_i(DQ) = Q_Oi + w_i Q_NO + w Q_NOi, w_i = −(κ_Oi κ_NO − κ_O κ_NOi)/κ_NO², para la forma centrada.
Criterios (idénticos a fase14, rama C): (GA) h_XA' > 0 donde h_XA cruza 0; (G) G' > 0 donde G cruza 0. Además, por
celda, el criterio (GH) del estado sin nitrificantes (no depende de κ ni de NO) igual que en fase14.
Enunciado y descartes iguales a fase14 (N* ≤ N_MAX, viaA ≥ L, h_GH < 0 ⇒ nada que certificar).
Cobertura: NO ∈ [0, NO_max] con NO_max = κ1 O_sat/2,86 (Ψ = 0 ⇒ 2,86 NO ≤ κ O_sat); el estado sin nitrificantes
(GH) se certifica sobre todos los (O, d, s, T) de la caja por la pasada GH aparte (ver gh_run), que no depende de κ.
Uso: python3 fase14n_capa.py prof O0 O1 TRS0 TRS1 κ0 κ1 s0 s1 T0 T1"""
import os, sys, time, numpy as np
from flint import arb
import fase14_L23siembra_temp as F
from fase14_L23siembra_temp import J, IN, g3_, c4_, c1_, q_, ix, YA, S_of_T, NMAX
Z = arb(0)

def _osat_rango(T):
    """O_sat(T) es estrictamente decreciente en T ∈ [0, 30] °C (f' = −0,41022 + 0,015982 T − 0,000233322 T² < 0):
    su rango exacto sobre una bola T es [O_sat(T_sup), O_sat(T_inf)] (evita la dependencia del cúbico)."""
    lo = F.params(arb(T.upper()))['Osat']; hi = F.params(arb(T.lower()))['Osat']
    return arb(lo.lower()).union(arb(hi.upper()))

def params(Tc):
    p = F.params(Tc)
    T = Tc.v if isinstance(Tc, J) else Tc
    if 0 <= T.lower() and T.upper() <= 30:
        r = _osat_rango(T); o = p['Osat']
        if isinstance(o, J): p['Osat'] = J(r.intersection(o.v) if r.overlaps(o.v) else r, o.o, o.g, o.go)
        else: p['Osat'] = r.intersection(o) if r.overlaps(o) else r
    return p

def seed(vals, odir):
    out = []
    for i, x in enumerate(vals):
        g = [Z] * F.NV; g[i] = arb(1)
        out.append(J(x, arb(1) if i == odir else Z, g, [Z] * F.NV))
    return out

def modelC(O, d, NO, s, Tc, L):
    p = params(Tc)
    m = p['bH'] + d; mA = p['bA'] + d
    Sin, Nin, XHin = (s * IN[k] for k in ('Sin', 'Nin', 'XHin'))
    gO = O / (p['KOH'] + O); iO = 1 - gO; gA = O / (p['KOA'] + O)
    viaA = p['muA'] * gA - mA
    vv = viaA.v
    cut = arb(max(vv.lower(), L.lower()) / 2 + vv.upper() / 2, (vv.upper() - max(vv.lower(), L.lower())) / 2) \
        if vv.upper() > L.lower() else L
    viaAc = J(cut, viaA.o, viaA.g, viaA.go)
    y = 1 - p['KNO'] / (p['KNO'] + NO)
    T = gO + p['etag'] * iO * y
    S = S_of_T(T, Sin, XHin, m, (lambda x: x.sqrt()), p); R = p['YH'] * (Sin - S)
    N = p['KNH'] * mA / viaAc
    Num = O + arb('2.86') * NO + g3_ * R + c4_ * (Nin - N) / q_; den = p['Osat'] - O
    kap = Num / den
    XA = (Nin - N - ix * R) / (q_ * mA)
    G = mA * XA / YA - c1_ * R * (1 - gO / T) - NO
    return dict(kap=kap, G=G, hXA=(Nin - ix * R) * viaA - p['KNH'] * mA, viaA=viaA,
                E1=Num - arb(K1) * den, E0=Num - arb(K0) * den)    # κ > κ1 ⇔ E1 > 0, κ < κ0 ⇔ E0 < 0 (den > 0)

KEYS = ('kap', 'G', 'hXA')
def jets(pt):
    """Dos pasadas: dirección O (índice 0) y dirección NO (índice 2). pt: lista de 5 arb."""
    L = pt[-1]; x = pt[:-1]
    A = modelC(*seed(x, 0), L); B = modelC(*seed(x, 2), L)
    return A, B

def cenval(Am, Ab, key, rads):
    acc = Am[key].v
    for i in range(5): acc = acc + Ab[key].g[i] * arb(0, 1) * rads[i]
    nv = Ab[key].v
    return acc.intersection(nv) if acc.overlaps(nv) else acc

def dirder(Am, Bm, Ab, Bb, key, rads):
    """Encierro de D Q = Q_O + w Q_NO en la celda (forma centrada ∩ evaluación directa) y pista por eje."""
    def parts(A, B):
        kO, kN = A['kap'].o, B['kap'].o
        w = -kO / kN
        return w, A[key].o + w * B[key].o
    wm, Dm = parts(Am, Bm)
    wb, Db = parts(Ab, Bb)
    kO, kN = Ab['kap'].o, Bb['kap'].o
    acc = Dm; contrib = []
    for i in range(5):
        wi = -(Ab['kap'].go[i] * kN - kO * Bb['kap'].go[i]) / (kN * kN)
        gi = Ab[key].go[i] + wi * Bb[key].o + wb * Bb[key].go[i]
        acc = acc + gi * arb(0, 1) * rads[i]; contrib.append(gi * rads[i])
    try: F.ULT = [float(abs(c).upper()) for c in contrib]
    except Exception: F.ULT = None
    return acc.intersection(Db) if acc.overlaps(Db) else acc

K0 = K1 = None
def check(cell):
    F.PISTA = None; F.ULT = None
    try: return _check(cell)
    except (ZeroDivisionError, ValueError): return False

def _check(cell):
    box = [arb((a + b) / 2, (b - a) / 2 * (1 + 1e-12)) for a, b in cell]
    mids = [arb((a + b) / 2) for a, b in cell]; rads = [arb((b - a) / 2) for a, b in cell]
    O, d, NO, s, Tc = box
    den = params(Tc)['Osat'] - O                                   # κ = Num/den; en la coexistencia (X_A > 0 ⇒ N_in − N* > 0) Num ≥ O, así que κ ≤ κ1 ⇒ den ≥ O/κ1
    if den.upper() < O.lower() / K1: return True                   # sin equilibrio con κ ≤ κ1 (O ≥ O_sat − O/κ1)
    if not den > 0:                                                # la celda toca O = O_sat: partir O o T (no NO)
        F.PISTA = [float(O.rad()), 0.0, 0.0, 0.0, 0.2 * float(Tc.rad())]
        return False
    # estado sin nitrificantes en (O, d, s, T): rama H de fase14 (no depende de κ; κ ficticio)
    Hb = F.evaluate([O, d, arb(K0), s, Tc], 'H')
    viaA = Hb['viaA'].v
    if not viaA.is_finite(): return False                          # encierro inútil (NaN/∞): partir
    if viaA < 0: return True
    vN = Hb['KmA'].v / NMAX
    if viaA < vN: return True
    NH = Hb['NH'].v
    if not NH.is_finite(): return False
    if NH < 0 or NH == 0: return True                              # N_in − i_XB R_H ≤ 0 en toda la celda ⇒ X_A < 0
    if not NH > 0: return False
    NHu = NH.upper()
    L = arb(max(Hb['KmA'].v.lower() / NHu, vN.lower()))
    if viaA.upper() < L.lower(): return True
    Am, Bm = jets(mids + [L]); Ab, Bb = jets(box + [L])
    for Q in (Ab['kap'], Ab['hXA'], Ab['G'], Bb['kap']):
        if not (Q.v.is_finite() and Q.o.is_finite()): return False
    if cenval(Am, Ab, 'E1', rads) > 0 or cenval(Am, Ab, 'E0', rads) < 0: return True   # κ fuera (sin dividir)
    kap = cenval(Am, Ab, 'kap', rads)
    if kap < K0 or kap > K1: return True                           # κ fuera de la caja
    hXA = cenval(Am, Ab, 'hXA', rads)
    if hXA < 0: return True                                        # X_A < 0
    if not Bb['kap'].o > 0: return F._falla()
    if not hXA > 0:
        if not dirder(Am, Bm, Ab, Bb, 'hXA', rads) > 0: return F._falla()      # (GA)
    G = cenval(Am, Ab, 'G', rads)
    if G > 0 or G < 0: return True
    if dirder(Am, Bm, Ab, Bb, 'G', rads) > 0: return True              # (G)
    return F._falla()

def gh_check(cell4):
    """(GH) en (O, d, s, T), igual que fase14: g_H' > 0 en sus ceros (rama H, sin κ)."""
    O, d, s, Tc = cell4
    full = [O, d, (K0, K1), s, Tc]
    box = [arb((a + b) / 2, (b - a) / 2 * (1 + 1e-12)) for a, b in full]
    mids = [arb((a + b) / 2) for a, b in full]; rads = [arb((b - a) / 2) for a, b in full]
    rads[2] = arb(0); box[2] = arb(K0); mids[2] = arb(K0)
    Hb = F.evaluate(box, 'H'); Hm = F.evaluate(mids, 'H')
    viaA = Hb['viaA'].v
    if viaA < 0: return True
    vN = Hb['KmA'].v / NMAX
    if viaA < vN: return True
    hGH = F.cval(Hm, Hb, 'hGH', rads)
    if hGH < 0 or hGH > 0: return True
    return bool(F.cder(Hm, Hb, 'hGH', rads) > 0)

def dfs(box, chk, maxdepth, lin=(), verbose=True, tag=''):
    vol = lambda c: float(np.prod([np.log(b / a) if a > 0 else np.log1p((b - a) / 1e-3) for a, b in c]))
    V0 = vol(box); done = 0.0; t0 = time.time(); stack = [(box, 0)]; ok = 0; fails = []; it = 0
    PROG = int(os.environ.get('PROG', '100000'))
    while stack:
        cell, dep = stack.pop(); it += 1
        if verbose and it % PROG == 0:
            print(f"  {tag}… {it} celdas, {ok} certificadas, {100*done/V0:.3f} % del volumen, {time.time()-t0:.0f} s", flush=True)
        if chk(cell): ok += 1; done += vol(cell); continue
        if dep >= maxdepth:
            fails.append(cell)
            if verbose and len(fails) <= 3: print('  SIN CERTIFICAR:', cell, flush=True)
            continue
        widths = [np.log(b / a) if a > 0 else np.log1p(b / 1e-3) for a, b in cell]
        k = int(np.argmax(widths))
        if F.PISTA is not None and max(F.PISTA) > 0 and np.isfinite(max(F.PISTA)): k = int(np.argmax(F.PISTA))
        a, b = cell[k]
        mm = (a + b) / 2 if a == 0 or k in lin else (a * b) ** 0.5
        stack.append((cell[:k] + [(a, mm)] + cell[k + 1:], dep + 1)); stack.append((cell[:k] + [(mm, b)] + cell[k + 1:], dep + 1))
    return ok, fails, time.time() - t0

if __name__ == '__main__':
    a = sys.argv; md = int(a[1])
    O0, O1, T0, T1, k0, k1, s0, s1, C0, C1 = map(float, a[2:12])
    K0, K1 = k0, k1
    p = F.params_f(C0)
    NOmax = k1 * max(F.params_f(C0)['Osat'], F.params_f(C1)['Osat']) / 2.86 * 1.01
    ok1, f1, t1 = dfs([(O0, O1), (1 / T1, 1 / T0), (s0, s1), (C0, C1)], gh_check, md, lin=(3,), tag='GH ')
    print(f"(GH) estado sin nitrificantes: celdas certificadas {ok1}; sin certificar: {len(f1)}; {t1:.0f} s", flush=True)
    ok2, f2, t2 = dfs([(O0, O1), (1 / T1, 1 / T0), (0.0, NOmax), (s0, s1), (C0, C1)], check, md, lin=(4,), tag='C ')
    print(f"caja: O ∈ [{O0}, {O1}], TRS ∈ [{T0}, {T1}] d, κ ∈ [{k0}, {k1}], intensidad ∈ [{s0}, {s1}]; N_MAX = {os.environ.get('NMAX', '10')} mg N/L; T ∈ [{C0}, {C1}] °C; NO ∈ [0, {NOmax:.4g}]")
    print(f"celdas certificadas: {ok1 + ok2}; sin certificar: {len(f1) + len(f2)}; {t1 + t2:.0f} s")
    if not f1 and not f2: print("=> DEMOSTRADO (bolas Arb, capa de NO): a lo más una coexistencia, un estado sin nitrificantes y sin histéresis")

"""B9 CON TEMPERATURA: unicidad de la raíz a O fijo (como fase10_monotonia.py) con T ∈ [T0, T1] como variable de la
celda (parámetros de fase13_L24amon_temp.params). Uso: ... prof O0 O1 TRS0 TRS1 s0 s1 T0 T1

Unicidad de la raíz de coexistencia a O fijo para fase10_prueba.py (donde puede haber X_A ≥ 0): F(u) estrictamente creciente en
u = m_H/Y_H − G ∈ (0, m_H/Y_H) donde F puede anularse (bolas Arb, subdivisión en (O, d, s, w), u = w·m_H/Y_H).
Para w < W0 = 10⁻⁶: F < 0 por la cota analítica F ≤ X_S,in + c + f b_A (N_in + S_ND,in + X_ND,in)/Q' − (a − f b_A e b_H/Q') X_H
(f = 1 − f_P; se usa X_A ≤ (N_in + S_ND,in + X_ND,in + e b_H X_H)/Q', den ≥ Q' = (i_XB + 1/Y_A) m_A − e b_A), que es < 0
si X_H = c/u > X*. Se certifica X*·W0·m_H/Y_H < c en cada celda. Uso: python3 fase10_monotonia.py [prof] O0 O1 TRS0 TRS1 s0 s1"""
import sys, time, numpy as np
from flint import arb
from fase13_L24amon_temp import P, IN, common, Fparts, seedJ, Z, no_coex, vmin_coex, params
W0 = 1e-6

def check(cell):
    box = [arb((a + b) / 2, (b - a) / 2 * (1 + 1e-12)) for a, b in cell]
    O, d, s, T, w = box
    C = common(O, d, s, T)
    if C['viaH'] < 0 or C['hS5'] < 0 or C['viaA'] < 0: return True      # sin coexistencia (o S* > S_MAX: fuera del enunciado)
    if not (C['viaH'] > 0 and C['hS'] > 0): return False                # (si cruza S* = S_MAX se certifica igual)
    if no_coex(O, d, s, T): return True                                      # ninguna raíz con X_A ≥ 0
    vm = vmin_coex(O, d, s, T)                                               # en raíces con X_A ≥ 0: viaA ≥ vm
    if vm is None: return False
    p = params(T); m = C['m']; mY = m / p['YH']
    u = w * mY
    try:
        F = Fparts(*seedJ([O, d, s, T, u], 4), True, vm)['F']
    except (ZeroDivisionError, ValueError):
        return False
    if F.v < 0 or F.v > 0: return True                                    # sin raíz en la celda
    return bool(F.o > 0)                                                  # F_u > 0

def check_small_u(cell):
    """Para w ∈ (0, W0]: F < 0 por la cota analítica."""
    box = [arb((a + b) / 2, (b - a) / 2 * (1 + 1e-12)) for a, b in cell]
    O, d, s, T = box; p = params(T); C = common(O, d, s, T)
    if C['viaH'] < 0 or C['hS5'] < 0 or C['viaA'] < 0: return True
    if not (C['viaH'] > 0 and C['hS'] > 0): return False
    m = C['m']; mA = C['mA']; mY = m / p['YH']; fb = 1 - p['fP']; e = p['iXB'] - p['fP'] * p['iXP']
    S = p['KS'] * m / C['viaH']
    Sin, Xsin, Nin, Dsn, Dxn = (s * IN[k] for k in ('Sin', 'Xsin', 'Nin', 'SNDin', 'XNDin'))
    c = Sin - S; Q = (p['iXB'] + 1 / p['YA']) * mA - e * p['bA']
    a2 = mY - fb * p['bH'] - fb * p['bA'] * e * p['bH'] / Q
    if not a2 > 0: return False
    Xs = (Xsin + c + fb * p['bA'] * (Nin + Dsn + Dxn) / Q) / a2
    return bool(Xs * arb(W0) * mY < c)

def run(maxdepth, box, chk, wdim):
    vol = lambda c: float(np.prod([np.log(b / a) for a, b in c]))
    t0 = time.time(); stack = [(box, 0)]; ok = 0; fails = []
    while stack:
        cell, dep = stack.pop()
        if chk(cell): ok += 1; continue
        if dep >= maxdepth:
            if len(fails) < 100: fails.append(cell)
            else: fails.append(None)
            continue
        widths = [np.log(b / a) for a, b in cell]; widths[0] *= 2
        k = int(np.argmax(widths)); a, b = cell[k]; mm = (a * b) ** 0.5
        stack.append((cell[:k] + [(a, mm)] + cell[k + 1:], dep + 1)); stack.append((cell[:k] + [(mm, b)] + cell[k + 1:], dep + 1))
    return ok, fails, time.time() - t0

if __name__ == '__main__':
    a = sys.argv; md = int(a[1]) if len(a) > 1 else 50
    O0, O1, T0, T1, s0, s1, C0, C1 = (map(float, a[2:10]) if len(a) > 9 else (0.003, 9.0, 3, 30, 0.25, 1.75, 10, 20))
    base = [(O0, O1), (1 / T1, 1 / T0), (s0, s1), (C0, C1)]
    ok1, f1, t1 = run(md, base, check_small_u, False)
    ok2, f2, t2 = run(md, base + [(W0, 1.0)], check, True)
    print(f"caja: O ∈ [{O0}, {O1}], TRS ∈ [{T0}, {T1}] d, intensidad ∈ [{s0}, {s1}], T ∈ [{C0}, {C1}] °C")
    print(f"u chico (cota analítica): {ok1} celdas, sin certificar {len(f1)}; F_u > 0 o sin raíz: {ok2} celdas, sin certificar {len(f2)}; {t1+t2:.0f} s")
    for c in (f1 + f2)[:3]: print("  SIN CERTIFICAR:", c)
    if not f1 and not f2: print("=> DEMOSTRADO: a O fijo, F tiene a lo más una raíz (coexistencia única a O fijo)")

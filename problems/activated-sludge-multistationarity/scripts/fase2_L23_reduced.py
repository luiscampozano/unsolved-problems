"""L2.3 con reducción exacta a dos incógnitas (O, NO), más robusta que el arranque múltiple.

Con mH = bH + d, mA = bA + d, R = mH XH / D = YH (Sin - S) y A = mA XA / D:
  crecimiento H :  muHm s(S) [gO + etag (1-gO) gNO] = mH    -> S(O, NO)
  crecimiento A :  muAm NH/(KNH+NH) gA(O) = mA              -> NH(O)
  balance NH    :  A = (Nin - NH - iXB R) / (iXB + 1/YA)      (exige A > 0)
  balance NO    :  G1 = -NO + A/YA - (1-YH)/(2.86 YH) R (1-phi) = 0
  balance O     :  G2 = kappa (Osat - O) - (1-YH)/YH R phi - (4.57-YA)/YA A = 0,  kappa = kLa·TRH
  phi = gO / (gO + etag (1-gO) gNO)   (fracción aerobia del crecimiento heterótrofo)
Para cada O se hallan todas las raíces de G1 en NO (malla fina) y se cuentan los cambios de signo
de G2 a lo largo de cada rama.
"""
import numpy as np
from fase2_L23_anox import ASM1


def branches(p, d, kappa, Sin, Nin, nO=1500, nN=1500):
    mH, mA = p['bH'] + d, p['bA'] + d
    Os = np.geomspace(1e-4, p['Osat'] * 0.999, nO)
    NOs = np.geomspace(1e-4, 3 * Nin, nN)
    roots = []  # (O, NO, G2)
    for O in Os:
        gO = O / (p['KOH'] + O); gA = O / (p['KOA'] + O)
        if p['muAm'] * gA <= mA:
            continue
        NH = p['KNH'] * mA / (p['muAm'] * gA - mA)
        gNO = NOs / (p['KNO'] + NOs)
        tot = gO + p['etag'] * (1 - gO) * gNO
        ok = p['muHm'] * tot > mH
        S = np.where(ok, p['KS'] * mH / np.maximum(p['muHm'] * tot - mH, 1e-300), np.inf)
        R = p['YH'] * (Sin - S)
        A = (Nin - NH - p['iXB'] * R) / (p['iXB'] + 1 / p['YA'])
        feas = ok & (S < Sin) & (A > 0)
        phi = gO / tot
        G1 = -NOs + A / p['YA'] - (1 - p['YH']) / (2.86 * p['YH']) * R * (1 - phi)
        G2 = kappa * (p['Osat'] - O) - (1 - p['YH']) / p['YH'] * R * phi - (4.57 - p['YA']) / p['YA'] * A
        for i in range(nN - 1):
            if feas[i] and feas[i + 1] and np.sign(G1[i]) != np.sign(G1[i + 1]):
                t = G1[i] / (G1[i] - G1[i + 1])
                roots.append((O, NOs[i] + t * (NOs[i + 1] - NOs[i]), G2[i] + t * (G2[i + 1] - G2[i])))
    return roots


def count_equilibria(p, d, kappa, Sin, Nin, **kw):
    r = branches(p, d, kappa, Sin, Nin, **kw)
    if not r:
        return 0, []
    # agrupar por O y seguir ramas por continuidad simple (en la práctica hay una rama por O)
    byO = {}
    for O, NO, g in r:
        byO.setdefault(O, []).append((NO, g))
    Ols = sorted(byO)
    nb = max(len(v) for v in byO.values())
    eqs = []
    prev = None
    for O in Ols:
        cur = sorted(byO[O])
        if prev is not None and len(cur) == len(prev[1]):
            for (n0, g0), (n1, g1) in zip(prev[1], cur):
                if np.sign(g0) != np.sign(g1):
                    eqs.append((round(O, 4), round(n1, 3)))
        prev = (O, cur)
    return nb, eqs


if __name__ == '__main__':
    rng = np.random.default_rng(3)
    p = dict(ASM1)
    hits, total = [], 0
    for k in range(1500):
        Sin, Nin = rng.uniform(100, 600), rng.uniform(20, 70)
        SRT, HRT = np.exp(rng.uniform(np.log(5), np.log(40))), np.exp(rng.uniform(np.log(0.15), np.log(1.5)))
        kla = np.exp(rng.uniform(np.log(5), np.log(200)))
        nb, eqs = count_equilibria(p, 1 / SRT, kla * HRT, Sin, Nin, nO=300, nN=300)
        total += 1
        if len(eqs) >= 2 or nb >= 2:
            hits.append((round(Sin), round(Nin, 1), round(SRT, 1), round(HRT, 2), round(kla, 1), nb, eqs))
    print(f"{len(hits)} de {total} casos con >= 2 equilibrios o >= 2 ramas de NO")
    for h in hits[:15]:
        print(" ", h)

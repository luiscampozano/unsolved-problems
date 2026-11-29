"""Pendiente 1: conteo de estados con kLa fijo en ASM3 aerobio (heterótrofos con almacenamiento + nitrificantes + N),
incluyendo el estado sin nitrificantes. Para cada kLa:
  coexistencias: kLa = D q(O), q = demanda total/(O_sat − O), con X_A > 0;
  sin nitrificantes: kLa = D q_H(O), q_H = demanda heterótrofa/(O_sat − O); se marca 'no invadible' si
  μ_A τ_A N/(K_NH + N) < b_A τ_A + d (los nitrificantes no pueden entrar: candidato a histéresis).
Se cuenta 'biestable' si hay ≥ 2 coexistencias, o una coexistencia y un estado sin nitrificantes no invadible.
Uso: python3 fase6_asm3_kla_estados.py plausible|amplia SEMILLA N"""
import sys, numpy as np, warnings
warnings.filterwarnings('ignore')
from fase6_asm3_kla import P3, core
from fase6_asm3_kla_q import KEYS

def curvas(p, D, d, Sin, Xsin, Nin, Os):
    q = np.full(len(Os), np.nan); qH = np.full(len(Os), np.nan); inv = np.zeros(len(Os), bool); sol = np.zeros(len(Os))
    e = p['iNBM'] - p['fXI'] * p['iNXI']
    for i, O in enumerate(Os):
        c = core(p, O, D, d, Sin, Xsin)
        if c is None: continue
        tau, XH = c['tau'], c['XH']
        dH = XH * (c['kap'] - d * (1 + c['rho']) - p['fXI'] * p['bH'] * tau)
        NH = Nin - XH * (p['iNBM'] * (p['bH'] * tau + d) - e * p['bH'] * tau) / D
        if NH > 0:
            qH[i] = dH / (p['Osat'] - O); tA = O / (p['KAO2'] + O)
            inv[i] = p['muA'] * tA * NH / (p['KANH4'] + NH) > p['bA'] * tA + d
        sol[i] = c['Xs'] + XH + c['Xsto']
        tA = O / (p['KAO2'] + O); mA = p['bA'] * tA + d
        if p['muA'] * tA <= mA: continue
        N = p['KANH4'] * mA / (p['muA'] * tA - mA)
        XA = (D * (Nin - N) - p['iNBM'] * (p['bH'] * tau + d) * XH + e * p['bH'] * tau * XH) / \
             ((p['iNBM'] + 1 / p['YA']) * mA - e * p['bA'] * tA)
        if XA <= 0: continue
        q[i] = (dH + XA * ((4.57 - p['YA']) / p['YA'] * mA + (1 - p['fXI']) * p['bA'] * tA)) / (p['Osat'] - O)
        sol[i] += XA
    return q * D, qH * D, inv, sol

def raices(Os, f, kla):
    out = []
    for j in range(len(Os) - 1):
        if np.isfinite(f[j]) and np.isfinite(f[j + 1]) and (f[j] - kla) * (f[j + 1] - kla) <= 0 and f[j] != f[j + 1]:
            out.append(j)
    return out

if __name__ == '__main__':
    box, seed, N = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); rng = np.random.default_rng(seed)
    W = 0.5 if box == 'plausible' else 1.0
    Os = np.geomspace(0.003, 7.98, 500); casos = biest = 0; ejemplos = []
    for k in range(N):
        p = dict(P3)
        for key in KEYS: p[key] = P3[key] * np.exp(rng.uniform(-W, W))
        if box == 'plausible':
            p['YSTO'], p['YH'], p['YA'] = rng.uniform(0.75, 0.9), rng.uniform(0.55, 0.7), rng.uniform(0.2, 0.27)
            d = 1 / rng.uniform(3, 30); D = 24 / rng.uniform(2, 24); Sin, Xsin, Nin = rng.uniform(20, 400), rng.uniform(20, 600), rng.uniform(10, 60)
        else:
            p['YSTO'], p['YH'], p['YA'] = rng.uniform(0.6, 0.92), rng.uniform(0.45, 0.8), rng.uniform(0.1, 0.35)
            d = 1 / np.exp(rng.uniform(np.log(2), np.log(80))); D = 24 / rng.uniform(2, 24)
            Sin, Xsin, Nin = np.exp(rng.uniform(np.log(5), np.log(1500), 3))
        q, qH, inv, sol = curvas(p, D, d, Sin, Xsin, Nin, Os)
        if box == 'plausible': q[sol > 8000] = np.nan; qH[sol > 8000] = np.nan
        if np.isfinite(q).sum() < 5: continue
        casos += 1
        for kla in np.geomspace(5, 400, 60):
            rc = raices(Os, q, kla); rh = [j for j in raices(Os, qH, kla) if not inv[j]]
            if len(rc) >= 2 or (len(rc) >= 1 and len(rh) >= 1):
                biest += 1
                if len(ejemplos) < 3: ejemplos.append((k, round(kla, 1), len(rc), len(rh), round(1 / d, 1), round(Sin), round(Xsin), round(float(np.nanmax(sol)))))
                break
    print(f"[{box} {seed}] casos con coexistencia: {casos}; con biestabilidad para algún kLa (5–400 d⁻¹): {biest}")
    for e in ejemplos: print("   ejemplo (caso, kLa, #coexist., #sin-nitrif. no invadible, TRS, S_in, X_S,in, sólidos máx):", e)

"""Fase 1: L1.1 (Monod), L1.2 (Haldane) y L1.4 (nitrificantes con OD fijo), con sedimentador ideal.

  S' = D (S_in - S) - mu(S) X / Y
  X' = (mu(S) - b - d) X            D = 1/TRH, d = 1/TRS, m = b + d

En equilibrio con X > 0: mu(S) = m. Entonces X = Y D (S_in - S) / m.
"""
import sympy as sp

S, mum, Ks, Ki, m, Sin = sp.symbols('S mu_m K_s K_i m S_in', positive=True)

# L1.1 / L1.4: Monod. mu(S) = m  <=>  (mum - m) S = m Ks: una sola raíz, S* = Ks m/(mum - m).
sol = sp.solve(sp.Eq(mum * S / (Ks + S), m), S)
print("L1.1 Monod: soluciones de mu(S)=m:", sol)
assert len(sol) == 1
# Existe con biomasa sii S* < S_in  <=>  mu(S_in) > m. Lavado estable sii mu(S_in) < m (autovalor mu(S_in) - m).
# L1.4 es el mismo lema con S = S_NH, Y = Y_A, mu = mu_A * O/(K_OA + O) con O fijo.

# L1.2: Haldane. mu(S) = mum S / (Ks + S + S^2/Ki) = m  <=>  (m/Ki) S^2 + (m - mum) S + m Ks = 0
q = sp.expand((m / Ki) * S**2 + (m - mum) * S + m * Ks)
disc = sp.factor(sp.discriminant(q, S))
print("L1.2 Haldane: polinomio", q, " discriminante", disc)
# Dos raíces positivas S1 < S2 sii mum > m y (mum - m)^2 > 4 m^2 Ks/Ki.
# Diagrama operativo exacto (vale para cualquier TRH):
#   S_in < S1           -> solo lavado (estable)
#   S1 < S_in < S2      -> un equilibrio con biomasa (S1, estable); lavado inestable
#   S_in > S2           -> biestable: S1 estable, S2 silla, lavado estable
# Comprobación numérica de estabilidad con parámetros ilustrativos:
import numpy as np
vals = dict(mum=4.0, Ks=20.0, Ki=50.0, Y=0.6, b=0.2)
for SRT, Sin_v in [(5, 300), (5, 60), (1.0, 300)]:
    mv = vals['b'] + 1 / SRT
    roots = sorted(r.real for r in np.roots([mv / vals['Ki'], mv - vals['mum'], mv * vals['Ks']]) if abs(r.imag) < 1e-12 and r.real > 0)
    feas = [r for r in roots if r < Sin_v]
    for HRT in (0.25, 1.0):
        D = 1 / HRT
        out = []
        for s in feas:
            X = vals['Y'] * D * (Sin_v - s) / mv
            mu = lambda z: vals['mum'] * z / (vals['Ks'] + z + z * z / vals['Ki'])
            h = 1e-6; dmu = (mu(s + h) - mu(s - h)) / (2 * h)
            J = np.array([[-D - dmu * X / vals['Y'], -mv / vals['Y']], [dmu * X, 0.0]])
            ev = np.linalg.eigvals(J)
            out.append((round(s, 2), round(X, 1), 'estable' if max(ev.real) < 0 else 'silla'))
        wash = 'estable' if vals['mum'] * Sin_v / (vals['Ks'] + Sin_v + Sin_v**2 / vals['Ki']) < mv else 'inestable'
        print(f"  TRS={SRT} d, TRH={HRT} d, S_in={Sin_v}: equilibrios {out}; lavado {wash}")
print("Conclusión: el número y la estabilidad de los equilibrios dependen de TRS y S_in, no del TRH.")

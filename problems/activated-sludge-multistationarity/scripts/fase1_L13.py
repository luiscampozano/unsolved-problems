"""Fase 1, lema L1.3: heterótrofos + muerte-regeneración + hidrólisis Contois (ASM1 aerobio, OD fijo).

Reactor con sedimentador ideal: solubles salen a D = 1/TRH, particulados a d = 1/TRS.
  S'  = D (S_in - S) - mu(S) X / Y + kh g(r) X          (r = Xs/X, g(r) = r/(KX + r))
  Xs' = D Xs_in - d Xs + (1 - fP) b X - kh g(r) X
  X'  = (mu(S) - b - d) X
(Xp se desacopla.) mu Monod, OD fijo (el factor de oxígeno se absorbe en mu_max y kh).

Reducción exacta: en un equilibrio con X > 0, mu(S*) = b + d fija S*. Sumando las dos primeras
ecuaciones, X = C / (a + d r) con C = D (S_in - S* + Xs_in), a = (b + d)/Y - (1 - fP) b.
Queda F(r) = 0 con
  F(r) = D Xs_in (a + d r) + C ((1 - fP) b - d r) - C kh g(r).
F(r)·(KX + r) es un polinomio cuadrático en r: a lo más dos equilibrios con biomasa.
"""
import sympy as sp

r, D, d, b, Y, fP, kh, KX, Sin, Xsin, Ss = sp.symbols('r D d b Y f_P k_h K_X S_in Xs_in S_star', positive=True)
a = (b + d) / Y - (1 - fP) * b
C = D * (Sin - Ss + Xsin)
F = D * Xsin * (a + d * r) + C * ((1 - fP) * b - d * r) - C * kh * r / (KX + r)
P = sp.expand(sp.cancel(F * (KX + r)))
c2, c1, c0 = [sp.factor(P.coeff(r, k)) for k in (2, 1, 0)]
print("P(r) = c2 r^2 + c1 r + c0")
print("c2 =", c2)
print("c1 =", c1)
print("c0 =", c0)

# Signo de c2: D d (S* - S_in). Si S_in > S*, c2 < 0 y c0 > 0  ->  exactamente una raíz positiva.
assert sp.simplify(c2 - D * d * (Ss - Sin)) == 0
# c0 = KX [D Xs_in a + C (1-fP) b] > 0 siempre que C > 0 (porque a > 0 cuando Y < 1).
assert sp.simplify(c0 - KX * (D * Xsin * a + C * (1 - fP) * b)) == 0
print("OK: c2 = D d (S* - S_in), c0 = KX [D Xs_in a + C (1-fP) b]")

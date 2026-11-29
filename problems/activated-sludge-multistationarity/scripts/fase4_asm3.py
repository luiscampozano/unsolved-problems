"""Fase 4: ASM3 (Gujer et al. 1999), núcleo heterótrofo aerobio con OD fijo y sedimentador ideal.

Procesos (factores de O absorbidos): hidrólisis k_H (X_S/X_H)/(K_X + X_S/X_H) X_H → S_S;
almacenamiento k_STO S/(K_S+S) X_H → X_STO (rendimiento Y_STO); crecimiento sobre lo almacenado
μ_H (X_STO/X_H)/(K_STO + X_STO/X_H) X_H (consume 1/Y_H de X_STO); respiración endógena b_H X_H (a CO₂ y X_I,
NO a X_S); respiración de X_STO b_STO X_STO.
  S'     = D(S_in − S) + H − k_STO s(S) X_H
  X_S'   = D X_S,in − d X_S − H
  X_STO' = Y_STO k_STO s(S) X_H − μ_H g X_H / Y_H − (b_STO + d) X_STO
  X_H'   = (μ_H g − b_H − d) X_H                 g = X_STO/(K_STO X_H + X_STO)
Reducción: μ_H g = m := b_H + d fija ρ = X_STO/X_H = m K_STO/(μ_H − m); el balance de X_STO fija s(S):
  Y_STO k_STO s(S*) = m/Y_H + (b_STO + d) ρ  →  S*.  Queda la estructura de L1.3 (recta + hidrólisis).
Este script: testigo exacto de dos equilibrios con parámetros ASM3 por defecto, S_S,in = 0.
"""
import sympy as sp
R = sp.Rational
kH, KX, kSTO, KS, KSTO, muH, bH, bSTO, YSTO, YH = 3, 1, 5, 2, 1, 2, R(1, 5), R(1, 5), R(85, 100), R(63, 100)
SRT, HRT = 10, R(1, 4)
D, d = 1 / HRT, R(1, SRT)
m = bH + d
rho = m * KSTO / (muH - m)
sstar = (m / YH + (bSTO + d) * rho) / (YSTO * kSTO)
Ss = KS * sstar / (1 - sstar)
kap0 = kSTO * sstar              # consumo de S_S por almacenamiento, por unidad de X_H
print("ρ* =", rho, " S* =", Ss, "≈", float(Ss))
Xsin, r = sp.symbols('Xs_in r', positive=True)
Sin = 0
c = D * (Sin - Ss)
K = D * (Sin - Ss + Xsin)
# X_H = K/(κ0 + d r);  H = κ0 X_H − c;  H = k_H r X_H/(K_X + r)
XH = K / (kap0 + d * r)
F = sp.together(kH * r * XH / (KX + r) - (kap0 * XH - c))
num = sp.numer(F)
r1 = R(21, 80)
sol = [v for v in sp.solve(num.subs(r, r1), Xsin) if v > 0]
Xsin_v = sol[0]
P = sp.Poly(sp.expand(num.subs(Xsin, Xsin_v)), r)
roots = [rt for rt in sp.roots(P, r) if rt.is_real and rt > 0]
print("X_S,in =", Xsin_v, "≈", float(Xsin_v), " raíces r:", roots, [float(x) for x in roots])


def rhs(S, Xs, Xsto, X, Sin_, Xsin_):
    H = kH * Xs * X / (KX * X + Xs)
    s = S / (KS + S)
    g = Xsto / (KSTO * X + Xsto)
    return [D * (Sin_ - S) + H - kSTO * s * X,
            D * Xsin_ - d * Xs - H,
            YSTO * kSTO * s * X - muH * g * X / YH - (bSTO + d) * Xsto,
            (muH * g - bH - d) * X]


for rt in roots:
    Xv = sp.nsimplify(XH.subs({Xsin: Xsin_v, r: rt}))
    st = (Ss, rt * Xv, rho * Xv, Xv)
    res = [sp.simplify(e) for e in rhs(*st, Sin, Xsin_v)]
    print("estado (S, X_S, X_STO, X_H) =", [str(v) for v in st], "≈", [float(v) for v in st], "residuo", res)
    assert all(e == 0 for e in res)
print("OK")

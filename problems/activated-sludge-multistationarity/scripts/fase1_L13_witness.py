"""L1.3: testigo exacto (racionales) de dos equilibrios con biomasa, parámetros ASM1 por defecto a 20 °C.
Con S_in = 0 se fija una raíz racional r1 y se despeja Xs_in; la otra raíz r2 = c0/(c2 r1) sale racional por Vieta.
Luego se verifica en aritmética exacta que el lado derecho de la EDO es cero en los dos estados."""
import sympy as sp
R = sp.Rational
muH, KS, b, Y, fP, kh, KX = 6, 20, R(31,50), R(67,100), R(2,25), 3, R(3,100)
SRT, HRT = 10, R(1,4)
D, d = 1/HRT, R(1,SRT)
m = b + d
Ss = KS*m/(muH - m)
Sin, Xsin, r = sp.symbols('S_in Xs_in r')
a = m/Y - (1-fP)*b
C = D*(Sin - Ss + Xsin)
F = D*Xsin*(a + d*r) + C*((1-fP)*b - d*r) - C*kh*r/(KX + r)
r1 = R(1,59)
sol = {Sin: 0}
sol[Xsin] = [v for v in sp.solve(F.subs(r, r1).subs(sol), Xsin) if v > Ss][0]
Pr = sp.Poly(sp.cancel(F.subs(sol)*(KX + r)), r)
c2, c1, c0 = Pr.all_coeffs()
r2 = c0/(c2*r1)
print("raíces:", r1, r2, " (comprobación P(r2) =", Pr.eval(r2), ")")
print("S* =", Ss, " S_in =", sol[Sin], "≈", float(sol[Sin]), " Xs_in =", sol[Xsin], "≈", float(sol[Xsin]))
def rhs(S, Xs, X, Sin_, Xsin_):
    mu = muH*S/(KS+S)
    hyd = kh*Xs*X/(KX*X + Xs)
    return [D*(Sin_-S) - mu*X/Y + hyd, D*Xsin_ - d*Xs + (1-fP)*b*X - hyd, (mu - b - d)*X]
states = []
for rr in (r1, r2):
    X = (C/(a + d*rr)).subs(sol)
    st = (Ss, rr*X, X)
    states.append(st)
    res = [sp.nsimplify(e) for e in rhs(*st, sol[Sin], sol[Xsin])]
    print("estado", [str(v) for v in st], "≈", [float(v) for v in st], "residuo", res)
    assert all(e == 0 for e in res) and all(v > 0 for v in st)
print("OK: dos equilibrios distintos con biomasa positiva, residuo exactamente 0")

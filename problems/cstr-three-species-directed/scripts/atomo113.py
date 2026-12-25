#!/usr/bin/env python3
"""Átomo 113 (A -> 2A ; A+B -> B+C ; B+C -> 0): no es biestable. Comprueba las dos identidades de la prueba del paper.
A estado estacionario, a = uA/(k1 b - m) y c = (uB/b - dB)/k2 con m = k0 - dA; queda una ecuación G(b) = 0 y det J = -(uA/a) k2 b G'(b)."""
import sympy as sp
a,b,c,k0,k1,k2,dA,dB,dC,uA,uB,uC=sp.symbols("a b c k0 k1 k2 dA dB dC uA uB uC",positive=True)
f=sp.Matrix([uA-dA*a+k0*a-k1*a*b, uB-dB*b-k2*b*c, uC-dC*c+k1*a*b-k2*b*c]); J=f.jacobian([a,b,c]); m=k0-dA
s={a:uA/(k1*b-m), c:(uB/b-dB)/k2}; G=f[2].subs(s)
assert all(sp.simplify(x.subs(s))==0 for x in f[:2,0])
assert sp.simplify(sp.diff(G,b)-(dB+dC*uB/(k2*b**2)-k1*uA*m/(k1*b-m)**2))==0
assert sp.simplify(J.det().subs(s)+(k1*b-m)*k2*b*sp.diff(G,b))==0
print("átomo 113: identidades correctas")

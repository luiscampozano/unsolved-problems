import sympy as sp, pickle
from netlib import *
f,k,d,u=net('1148'); x,y,z=X
k0,k1,k2,k3,k4,k5=k; d0,d1,d2=d; u0,u1,u2=u
xd,zd=sp.symbols('xd zd')
fA,fB,fC=f
G1=sp.expand(fB+fC); G2=sp.expand(fB-fC)
print('G1',G1); print('G2',G2)
gr=lambda g:[sp.diff(g,v) for v in X]
h1=gr(G1)[0]*xd+gr(G1)[1]+gr(G1)[2]*zd
h2=gr(G2)[0]*xd+gr(G2)[1]+gr(G2)[2]*zd
Psid=gr(fA)[0]*xd+gr(fA)[1]+gr(fA)[2]*zd
Dxz=sp.factor(sp.Matrix([G1,G2]).jacobian([x,z]).det()); print('Dxz',Dxz)
J=sp.Matrix(f).jacobian(X); det=sp.expand((-J).det())
a,b,c=sp.symbols('a b c')
T=sp.expand(Psid*sp.expand(Dxz)+c*det)
e=sp.expand(T-(a*h1+b*h2))
sol=sp.solve([e.coeff(xd),e.coeff(zd),e.subs({xd:0,zd:0})],[a,b,c],dict=True); print(sol)

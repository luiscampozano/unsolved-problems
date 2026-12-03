import sympy as sp, pickle
from netlib import *
f,k,d,u=net('1568'); x,y,z=X
for g in f: print(g)
yd,zd=sp.symbols('yd zd')
fA,fB,fC=f
gr=lambda g:[sp.diff(g,v) for v in X]
A_,B_,C_=gr(fA),gr(fB),gr(fC)
hB=B_[0]+B_[1]*yd+B_[2]*zd; hC=C_[0]+C_[1]*yd+C_[2]*zd
Psid=A_[0]+A_[1]*yd+A_[2]*zd
Dm=sp.expand(B_[1]*C_[2]-B_[2]*C_[1]); print('D',sp.factor(Dm))
J=sp.Matrix(f).jacobian(X); detm=sp.expand((-J).det())
T=sp.expand(Psid*Dm+detm)
# T is linear in yd,zd; find a,b with T = a*hB + b*hC (a,b free of yd,zd)
a,b=sp.symbols('a b')
eqs=[sp.expand(T-(a*hB+b*hC)).coeff(yd), sp.expand(T-(a*hB+b*hC)).coeff(zd)]
s=sp.solve(eqs,[a,b]); print(s)
r=sp.expand(T-(s[a]*hB+s[b]*hC)); print('rest',sp.simplify(r))
pickle.dump(dict(f=f,Psid=Psid,D=Dm,det=detm,ca=sp.expand(s[a]),cb=sp.expand(s[b]),hB=hB,hC=hC),open('comb1568.pkl','wb'))

import sympy as sp, pickle
from netlib import *
f,k,d,u=net('1547'); x,y,z=X
k0,k1,k2,k3,k4,k5=k; d0,d1,d2=d; u0,u1,u2=u
Y,W,yd,wd=sp.symbols('Y W yd wd')
be=d1+3*k3; hA=3*k2*x**2+(d0+3*k0)*x+(u1-u0)
H=sp.expand(f[0]+f[2]/2)
Psid=(sp.diff(H,x)+sp.diff(H,y)*yd+sp.diff(H,z)*wd).subs({y:Y,z:W})
J=sp.Matrix(f).jacobian(X); det=sp.expand((-J).det())
S1=6*k1*Y+be; S2=4*k5*W+d2
hQ1=3*k1*Y**2+be*Y-hA
hQ2=2*k5*W**2+d2*W-(u2+2*k4*x*Y)
hyp=S1*yd-sp.diff(hA,x)
hwp=S2*wd-2*k4*(Y+x*yd)
T0=sp.expand(Psid*S1*S2+det.subs({y:Y,z:W}))
# eliminate wd (coefficient c_w), then yd
cw=T0.coeff(wd); A0=sp.expand(T0-cw*wd)
T1=sp.expand(S2*A0+cw*2*k4*(Y+x*yd))       # S2*T0 = T1 + cw*hwp
cy=T1.coeff(yd); B0=sp.expand(T1-cy*yd)
T2=sp.expand(S1*B0+cy*sp.diff(hA,x))       # S1*T1 = T2 + cy*hyp
# reduce T2 by hQ2 (in W, lc 2k5) then hQ1 (in Y, lc 3k1)
q2,r2=sp.pdiv(sp.Poly(T2,W),sp.Poly(hQ2,W)); m2=max(sp.Poly(T2,W).degree()-1,0)
r2=sp.expand(r2.as_expr()); q2=q2.as_expr()
print('deg T2 in W',sp.Poly(T2,W).degree())
q1,r1=sp.pdiv(sp.Poly(r2,Y),sp.Poly(hQ1,Y)); m1=max(sp.Poly(r2,Y).degree()-1,0)
print('r1 zero?',sp.expand(r1.as_expr())==0, 'm2',m2,'m1',m1)
q1=q1.as_expr()
l2=(2*k5)**m2; l1=(3*k1)**m1
M=sp.expand(l1*l2*S1*S2)
coef=(sp.expand(l1*l2*cy), sp.expand(l1*l2*S1*cw), sp.expand(l1*q2), sp.expand(q1))  # hyp, hwp, hQ2, hQ1
chk=sp.expand(M*T0-(coef[0]*hyp+coef[1]*hwp+coef[2]*hQ2+coef[3]*hQ1))
print('check',chk==0)
pickle.dump(dict(M=M,T0=T0,coef=coef,hyp=hyp,hwp=hwp,hQ1=hQ1,hQ2=hQ2,Psid=Psid,det=det,hA=hA),open('comb1547.pkl','wb'))

import sympy as sp, pickle
from netlib import *
f,k,d,u=net('1550'); x,y,z=X
k0,k1,k2,k3,k4,k5=k; d0,d1,d2=d; u0,u1,u2=u
den=d2+k3+k4*x; qa=2*k1*den; qb=(d1+k5)*(d2+k3)+d1*k4*x; qc=(u1+2*k0*x)*den+k4*x*(u2+k2*x**2)
G1=sp.expand(den*f[1]+k4*x*f[2]); print('G1 + (qa y^2+qb y-qc)=',sp.expand(G1+qa*y**2+qb*y-qc))
print('fC check', sp.expand(f[2]-(u2+k2*x**2+k5*y-den*z)))
J=sp.Matrix(f).jacobian(X); det=sp.expand((-J).det())
Y,Z,yp,zp=sp.symbols('Y Z yp zp')
fA=f[0]
Psid=sp.diff(fA,x)+sp.diff(fA,y)*yp+sp.diff(fA,z)*zp
Psid=Psid.subs({x:x,y:Y,z:Z})
hQ=qa*Y**2+qb*Y-qc
hyp=(2*qa*Y+qb)*yp-(sp.diff(qc,x)-sp.diff(qa,x)*Y**2-sp.diff(qb,x)*Y)
hZ=Z*den-(u2+k2*x**2+k5*Y)
hzp=den*zp-(2*k2*x+k5*yp-k4*Z)
target=sp.expand(Psid*(2*qa*Y+qb)+det.subs({y:Y,z:Z}))
q,r=sp.reduced(target,[hyp,hzp,hZ,hQ],yp,zp,Z,Y,x,*k,*d,*u,order='lex')
print('remainder',r)
pickle.dump(dict(q=q,Psid=Psid,det=det,qa=qa,qb=qb,qc=qc,den=den),open('plan1550.pkl','wb'))
print([len(sp.Add.make_args(sp.expand(c))) for c in q])
sol_yp=sp.solve(hyp,yp)[0]; sol_Z=sp.solve(hZ,Z)[0]; sol_zp=sp.solve(hzp,zp)[0]
e=Psid*(2*qa*Y+qb)+det.subs({y:Y,z:Z})
e=e.subs(zp,sol_zp).subs(yp,sol_yp).subs(Z,sol_Z)
num,dn=sp.fraction(sp.together(e)); num=sp.expand(num)
qq,rr=sp.reduced(num,[hQ],Y,order='lex') if False else (None,None)
rem=sp.rem(sp.Poly(num,Y),sp.Poly(hQ,Y))
print('rem zero?', sp.expand(rem.as_expr())==0, 'den',sp.factor(dn))

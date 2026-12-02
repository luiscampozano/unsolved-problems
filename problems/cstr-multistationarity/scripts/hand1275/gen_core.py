import sympy as sp
t,Y,Z,eY,eZ=sp.symbols('t Y Z eY eZ')
k=sp.symbols('k0:6'); d=sp.symbols('d0:3'); u=sp.symbols('u0:3')
k0,k1,k2,k3,k4,k5=k; d0,d1,d2=d; u0,u1,u2=u
def F(x,y,z):
    return (u0-d0*x-2*k2*x**2+2*k3*y-k4*x*y+k5*z**2,
            u1-d1*y+k0*x-k1*x*y+k2*x**2-k3*y-k4*x*y+k5*z**2,
            u2-d2*z+2*k4*x*y-2*k5*z**2)
def L(e): return sp.sstr(sp.expand(e)).replace('**','^')
den=d1+k1*t+3*k3
nY=sp.expand(d0*t+k0*t+3*k2*t**2-u0+u1)
nZ=sp.expand(-(2*d0*d1*t+2*d0*k1*t**2+2*d0*k3*t+4*d1*k2*t**2-2*d1*u0-d1*u2-4*k0*k3*t+4*k1*k2*t**3-2*k1*u0*t-k1*u2*t-2*k3*u0-4*k3*u1-3*k3*u2))
fA,fB,fC=F(t,Y,Z)
P=sp.expand(sp.cancel(fC.subs({Y:nY/den,Z:nZ/(d2*den)})*d2**2*den**2))
Pd=sp.expand(sp.diff(P,t))
x_=sp.Symbol('x');y_=sp.Symbol('y');z_=sp.Symbol('z')
J=sp.Matrix(F(x_,y_,z_)).jacobian([x_,y_,z_]); det=sp.expand(-J.det())
detT=det.subs({x_:t,y_:Y,z_:Z})
def split(expr):
    """expr vanishes when Y*den=nY, Z*d2*den=nZ; return (A,B) with expr = A*(Y*den-nY) + B*(Z*d2*den-nZ)."""
    e=sp.expand(expr.subs({Y:(eY+nY)/den, Z:(eZ+nZ)/(d2*den)}))
    e=sp.together(e); num,dn=sp.fraction(e); num=sp.expand(num)
    assert sp.expand(num.subs({eY:0,eZ:0}))==0
    A=sp.expand(sp.cancel((num - num.subs(eY,0))/eY)); B=sp.expand(sp.cancel(num.subs(eY,0)/eZ))
    # num = A*eY + B*eZ ; expr = num/dn
    back={eY:Y*den-nY, eZ:Z*d2*den-nZ}
    return sp.expand(A.subs(back)), sp.expand(B.subs(back)), dn
# fC*(d2*den^2) - P  ==  A*hY + B*hZ  (after multiplying by dn)
A1,B1,dn1=split(fC*d2**2*den**2-P); print('dn1',sp.factor(dn1))
A2,B2,dn2=split(Pd*den-2*P*k1-2*d2*den**2*detT); print('dn2',sp.factor(dn2))
import pickle; pickle.dump(dict(P=P,Pd=Pd,nY=nY,nZ=nZ,den=den,det=det,A1=A1,B1=B1,dn1=dn1,A2=A2,B2=B2,dn2=dn2),open('core.pkl','wb'))

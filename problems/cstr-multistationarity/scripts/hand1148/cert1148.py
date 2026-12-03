import sympy as sp, pickle
from netlib import *
f,k,d,u=net('1148'); x,y,z=X
k0,k1,k2,k3,k4,k5=k; d0,d1,d2=d; u0,u1,u2=u
J=sp.Matrix(f).jacobian(X); det=sp.expand((-J).det())
M=sp.expand(-det.coeff(k0))   # det = -k0*M + rest
rest=sp.expand(det+k0*M)
print('M',M); print('k0 in rest?', rest.has(k0))
diag0=-J[0,0]; print('diag0',sp.expand(diag0))
# u0 at steady state: u0 = -(f0-u0)
u0expr=sp.expand(u0-f[0])  # equals u0 when f0=0 ... careful: f0 - u0 = rest of f0
# identity: x*det = (k1 x^2 + 2k2 x^2 + 2k3 y z + u0)*M + x*(rest - (d0+2k1x+4k2x)*M)  (mod fA)
R2=sp.expand(rest-(d0+2*k1*x+4*k2*x)*M); print('rest - (d0+...)M =',R2)
cand=sp.expand((k1*x**2+2*k2*x**2+2*k3*y*z+u0)*M + x*R2)
q,r=sp.reduced(sp.expand(x*det-cand),[f[0]],u0,order='lex'); print('remainder',r,'q',q)
neg=[t for t in sp.Add.make_args(R2) if t.as_coeff_Mul()[0]<0]; print('R2 neg',neg)
pickle.dump(dict(M=M,R2=R2,q=q,det=det),open('cert1148.pkl','wb'))

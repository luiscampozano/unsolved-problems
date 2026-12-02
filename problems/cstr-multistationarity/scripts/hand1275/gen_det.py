import sympy as sp, pickle
d=pickle.load(open('detcert.pkl','rb'))
x,y,z=sp.symbols('x y z',positive=True)
K=sp.symbols('k1:7',positive=True); Dd=sp.symbols('d1:4',positive=True); U=sp.symbols('u1:4',positive=True)
k1,k2,k3,k4,k5,k6=K; d1,d2,d3=Dd; u1,u2,u3=U
J=sp.Matrix([[-d1-4*k3*x-k5*y, 2*k4-k5*x, 2*k6*z],[k1-k2*y+2*k3*x-k5*y, -d2-k2*x-k4-k5*x, 2*k6*z],[2*k5*y, 2*k5*x, -d3-4*k6*z]])
det=sp.expand(-J.det())
fA=u1-d1*x-2*k3*x**2+2*k4*y-k5*x*y+k6*z**2
fB=u2-d2*y+k1*x-k2*x*y+k3*x**2-k4*y-k5*x*y+k6*z**2
fC=u3-d3*z+2*k5*x*y-2*k6*z**2
Q=d3+4*k6*z
sol=d['sol']
gv=[2*x*k1, 2*x*d1, 2*x*y*k5]   # g_i equal these at a steady state
# check: G2 numerators equal these after substitution
for g,v,s in zip(d['G'],gv,[k1,d1,k5]):
    print(sp.simplify(g - v.subs(sol)))
lamsum=sum(l*m*gv[i] for (i,m),l in d['lam'])
R=d['R']
lhs=sp.expand(Q*4*x*y*det)
diff=sp.expand(lhs - R - lamsum)
q,r=sp.reduced(diff,[fA,fB,fC],u1,u2,u3,x,y,z,*K,*Dd,order='lex')
print('remainder',r)
pickle.dump({'q':q,'R':R,'lamsum':lamsum,'det':det},open('detlc.pkl','wb'))
print('R positive coeffs', all(c>0 for c in sp.Poly(R,*([x,y,z]+list(K)+list(Dd)+list(U))).coeffs()))

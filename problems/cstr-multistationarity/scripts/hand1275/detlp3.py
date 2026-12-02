import sympy as sp, itertools, numpy as np, sys
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
x,y,z=sp.symbols('x y z',positive=True)
k1,k2,k3,k4,k5,k6,d1,d2,d3,u1,u2,u3=sp.symbols('k1:7 d1:4 u1:4',positive=True)
J=sp.Matrix([[-d1-4*k3*x-k5*y, 2*k4-k5*x, 2*k6*z],
             [k1-k2*y+2*k3*x-k5*y, -d2-k2*x-k4-k5*x, 2*k6*z],
             [2*k5*y, 2*k5*x, -d3-4*k6*z]])
D=sp.expand(-J.det())
fA=u1-d1*x-2*k3*x**2+2*k4*y-k5*x*y+k6*z**2
fB=u2-d2*y+k1*x-k2*x*y+k3*x**2-k4*y-k5*x*y+k6*z**2
fC=u3-d3*z+2*k5*x*y-2*k6*z**2
elim=eval(sys.argv[1]); prods=int(sys.argv[3]) if len(sys.argv)>3 else 0
sol=sp.solve([fA,fB,fC],elim,dict=True)[0]
T=sp.expand(sp.fraction(sp.together(D.subs(sol)))[0])
G=[sp.fraction(sp.together(sol[v]))[0] for v in elim]
G=[sp.expand(g if sp.Poly(g).coeffs()[0]!=0 else g) for g in G]
# make numerators positive-oriented: sign so that g/den>0 with den>0
G2=[]
for v in elim:
    n_,d_=sp.fraction(sp.together(sol[v])); 
    s=1 if sp.Poly(sp.expand(d_)).coeffs()[0]>0 else -1; G2.append(sp.expand(s*n_))
if prods:
    G2+= [sp.expand(a*b) for a,b in itertools.combinations_with_replacement(G2,2)]
V=sorted(T.free_symbols|set().union(*[g.free_symbols for g in G2]),key=str)
P=sp.Poly(sp.expand(sp.sympify(sys.argv[2],locals={str(v):v for v in V})*T),*V); deg=P.total_degree()
cols=[];names=[]
for i,g in enumerate(G2):
    dg=sp.Poly(g,*V).total_degree()
    for e in itertools.product(range(3),repeat=len(V)):
        if sum(e)>deg-dg: continue
        m=sp.Mul(*[v**a for v,a in zip(V,e)]); cols.append(sp.Poly(sp.expand(m*g),*V)); names.append((i,m))
mons=set(P.monoms())
for c in cols: mons|=set(c.monoms())
mons=sorted(mons); idx={m:j for j,m in enumerate(mons)}
A=lil_matrix((len(mons),len(cols)))
for j,c in enumerate(cols):
    for m,co in c.terms(): A[idx[m],j]=float(co)
b=np.zeros(len(mons))
for m,co in P.terms(): b[idx[m]]=float(co)
res=linprog(np.ones(len(cols)),A_ub=A.tocsr(),b_ub=b,bounds=(0,None),method='highs')
print(sys.argv[1:],len(cols),res.status)
if res.status==0:
    print([(names[j],round(res.x[j],5)) for j in range(len(cols)) if res.x[j]>1e-9]); print(G2)
if res.status==0:
    from fractions import Fraction
    lam={j:sp.Rational(Fraction(res.x[j]).limit_denominator(1000)) for j in range(len(cols)) if res.x[j]>1e-9}
    Pexpr=P.as_expr(); R=sp.expand(Pexpr-sum(l*cols[j].as_expr() for j,l in lam.items()))
    neg=[t for t in R.as_ordered_terms() if t.as_coeff_Mul()[0]<0]
    print('EXACT residual terms',len(R.as_ordered_terms()),'neg',neg)
    import pickle; pickle.dump({'T':T,'G':G2,'mult':sys.argv[2],'lam':[(names[j],l) for j,l in lam.items()],'R':R,'sol':sol},open('detcert.pkl','wb'))

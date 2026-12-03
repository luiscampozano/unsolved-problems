import sympy as sp, itertools, numpy as np, sys, pickle, time
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
from netlib import *
i=sys.argv[1]; f,k,d,u=net(i)
J=sp.Matrix(f).jacobian(X); D=sp.expand((-J).det())
def attempt(elim, mult, maxe=2, budget=900):
    sol=sp.solve(f,elim,dict=True)
    if not sol: return None
    sol=sol[0]
    T=sp.expand(sp.fraction(sp.together(D.subs(sol)))[0])
    G=[]
    for v in elim:
        n_,d_=sp.fraction(sp.together(sol[v])); s=1 if sp.Poly(sp.expand(d_)).coeffs()[0]>0 else -1; G.append(sp.expand(s*n_))
    V=sorted(T.free_symbols|set().union(*[g.free_symbols for g in G])|mult.free_symbols,key=str)
    P=sp.Poly(sp.expand(mult*T),*V); deg=P.total_degree()
    # sign of T's denominator
    cols=[];names=[]
    for gi,g in enumerate(G):
        dg=sp.Poly(g,*V).total_degree()
        for e in itertools.product(range(maxe+1),repeat=len(V)):
            if sum(e)>deg-dg: continue
            m=sp.Mul(*[v**a for v,a in zip(V,e)]); cols.append(sp.Poly(sp.expand(m*g),*V)); names.append((gi,m))
    mons=set(P.monoms())
    for c in cols: mons|=set(c.monoms())
    mons=sorted(mons); idx={m:j for j,m in enumerate(mons)}
    A=lil_matrix((len(mons),len(cols)))
    for j,c in enumerate(cols):
        for m,co in c.terms(): A[idx[m],j]=float(co)
    b=np.zeros(len(mons))
    for m,co in P.terms(): b[idx[m]]=float(co)
    res=linprog(np.ones(len(cols)),A_ub=A.tocsr(),b_ub=b,bounds=(0,None),method='highs',options={'time_limit':budget})
    return res.status, (sol,G,T,names,res.x if res.status==0 else None,P,cols)
# candidate params per equation: those appearing linearly with single-monomial coefficient
cand=[]
for s in range(3):
    cs=[]
    for p in list(k)+[d[s]]:
        co=sp.expand(f[s]).coeff(p)
        if co!=0 and sp.degree(f[s],p)==1 and len(sp.Add.make_args(co))==1: cs.append(p)
    cand.append(cs)
diag=[sp.expand(-J[s,s]) for s in range(3)]
mults=[diag[2],sp.Integer(1),diag[0],diag[1]]
t0=time.time()
combos=[e for e in itertools.product(*cand) if len(set(e))==3]
order=sys.argv[2] if len(sys.argv)>2 else 'a'
combos.sort(key=lambda e:(str(e[0])!='d0', str(e[2]) not in ('k4','k5'), str(e)))
if order=='b': combos=combos[1::2]
elif order=='a': combos=combos[0::2]
print('combos',combos,flush=True)
for elim in combos:
    for m in mults:
        r=attempt(list(elim),m)
        if r is None: continue
        print(i,elim,m,r[0],f'{time.time()-t0:.0f}s',flush=True)
        if r[0]==0:
            pickle.dump((list(elim),m,r[1]),open(f'det_{i}.pkl','wb')); sys.exit(0)

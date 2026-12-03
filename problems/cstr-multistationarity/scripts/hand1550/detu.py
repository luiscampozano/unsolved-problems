import sympy as sp, itertools, numpy as np, sys, pickle, time
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
from netlib import *
i=sys.argv[1]; f,k,d,u=net(i)
J=sp.Matrix(f).jacobian(X); D=sp.expand((-J).det())
x,y,z=X
G=[sp.expand(u[s]-f[s]) for s in range(3)]          # = u_s > 0 at a steady state
G+= [sp.expand(a*b) for a,b in itertools.combinations_with_replacement(G[:3],2)]
V=sorted(set(X)|set(k)|set(d),key=str)
Q=sp.expand(-J[2,2])
def run(mult,maxe):
    P=sp.Poly(sp.expand(mult*D),*V); deg=P.total_degree(); pm=set(P.monoms())
    cols=[];names=[]
    for gi,g in enumerate(G):
        gp=sp.Poly(g,*V); dg=gp.total_degree()
        for e in itertools.product(range(maxe+1),repeat=len(V)):
            if sum(e)>deg-dg: continue
            m=sp.Mul(*[v**a for v,a in zip(V,e)]); c=sp.Poly(sp.expand(m*g),*V)
            cols.append(c); names.append((gi,m))
    mons=set(pm)
    for c in cols: mons|=set(c.monoms())
    mons=sorted(mons); idx={m:j for j,m in enumerate(mons)}
    A=lil_matrix((len(mons),len(cols)))
    for j,c in enumerate(cols):
        for m,co in c.terms(): A[idx[m],j]=float(co)
    b=np.zeros(len(mons))
    for m,co in P.terms(): b[idx[m]]=float(co)
    res=linprog(np.ones(len(cols)),A_ub=A.tocsr(),b_ub=b,bounds=(0,None),method='highs',options={'time_limit':1500})
    return res,P,cols,names
k0,k1,k2,k3,k4,k5=k; d0,d1,d2=d
for mult,maxe in [(sp.Integer(1),1),(x*y,1),(x*z,1),(y*z,1),(x*y*z,1)]+[(m,1) for m in [sp.expand(-J[s,s]) for s in range(3)]]+[(m*x*y*z,1) for m in [sp.expand(-J[s,s]) for s in range(3)]]:
    t0=time.time(); res,P,cols,names=run(mult,maxe)
    print(i,mult,maxe,len(cols),res.status,f'{time.time()-t0:.0f}s',flush=True)
    if res.status==0:
        pickle.dump(dict(mult=mult,lam=[(names[j],res.x[j]) for j in range(len(cols)) if res.x[j]>1e-9],G=G,D=D),open(f'detu_{i}.pkl','wb')); break

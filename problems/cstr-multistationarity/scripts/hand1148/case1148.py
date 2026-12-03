import sympy as sp, itertools, numpy as np, sys, time, pickle
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
from netlib import *
f,k,d,u=net('1148'); x,y,z=X
k0,k1,k2,k3,k4,k5=k; d0,d1,d2=d
J=sp.Matrix(f).jacobian(X); D=sp.expand((-J).det())
P=d1*d2+4*d1*k5*z+4*d2*k4*y; W=d1*y+d2*z+8*k4*y**2+8*k5*z**2; Jf=k2*x**2-k3*y*z
G0=[sp.expand(u[s]-f[s]) for s in range(3)]
case=sys.argv[1]
a_=2*k4*y**2-2*k5*z**2
extra={'1':[Jf, sp.expand(k3*W-P)], '1a':[Jf, sp.expand(k3*W-P), a_], '1b':[Jf, sp.expand(k3*W-P), -a_], '2':[Jf, sp.expand(P-k3*W)], '3':[-Jf, sp.expand(k3*W-P)], '4':[-Jf,sp.expand(P-k3*W)]}[case]
G=G0+extra
G+= [sp.expand(a*b) for a,b in itertools.combinations_with_replacement(G,2)]
V=sorted(set(X)|set(k)|set(d),key=str)
for mult,maxe in [(x,2)]:
    Pp=sp.Poly(sp.expand(mult*D),*V); deg=Pp.total_degree()
    cols=[];names=[]
    for gi,g in enumerate(G):
        dg=sp.Poly(g,*V).total_degree()
        for e in itertools.product(range(maxe+1),repeat=len(V)):
            if sum(e)>deg-dg: continue
            m=sp.Mul(*[v**a for v,a in zip(V,e)]); cols.append(sp.Poly(sp.expand(m*g),*V)); names.append((gi,m))
    mons=set(Pp.monoms())
    for c in cols: mons|=set(c.monoms())
    mons=sorted(mons); idx={mm:j for j,mm in enumerate(mons)}
    A=lil_matrix((len(mons),len(cols)))
    for j,c in enumerate(cols):
        for mm,co in c.terms(): A[idx[mm],j]=float(co)
    b=np.zeros(len(mons))
    for mm,co in Pp.terms(): b[idx[mm]]=float(co)
    t0=time.time(); res=linprog(np.ones(len(cols)),A_ub=A.tocsr(),b_ub=b,bounds=(0,None),method='highs',options={'time_limit':900})
    print('case',case,mult,maxe,len(cols),res.status,f'{time.time()-t0:.0f}s',flush=True)
    if res.status==0:
        pickle.dump(dict(case=case,mult=mult,G=G,lam=[(names[j],res.x[j]) for j in range(len(cols)) if res.x[j]>1e-9],D=D),open(f'case1148_{case}.pkl','wb')); break

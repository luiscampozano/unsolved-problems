import numpy as np, sympy as sp, sys
from netlib import *
i=sys.argv[1]; f,k,d,u=net(i)
J=sp.Matrix(f).jacobian(X); det=sp.lambdify([*X,*k,*d],(-J).det())
us=[sp.lambdify([*X,*k,*d], u[s]-f[s]) for s in range(3)]   # u_s value making f_s=0
rng=np.random.default_rng(1); sg=[]
for t in range(300000):
    v=np.exp(rng.uniform(-5,5,3+len(k)+3))
    if min(g(*v) for g in us)<=0: continue
    sg.append(np.sign(det(*v)))
print(i,len(sg),np.unique(sg,return_counts=True))

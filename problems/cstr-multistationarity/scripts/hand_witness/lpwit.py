import numpy as np, json, sys, itertools
from fractions import Fraction as Fr
from scipy.optimize import linprog
sys.path.insert(0,'/home/claude/unsolved-problems/problems/cstr-multistationarity/scripts'); import classify as C
N={e['id']:e for e in json.load(open('/home/claude/unsolved-problems/problems/cstr-multistationarity/catalog/classification_r3_n3.json'))}
nid=int(sys.argv[1]); R=C.directed(N[nid]); n=3
A=[C.counts(r[0],n) for r in R]; B=[C.counts(r[1],n) for r in R]
def mono(x,a): return np.prod([x[i]**a[i] for i in range(n)])
def rows(x):
    # unknowns: k (len R), u (3), d (3); f_i(x) = u_i - d_i x_i + sum k_r x^a (b-a)
    M=np.zeros((n,len(R)+2*n))
    for i in range(n):
        for r in range(len(R)): M[i,r]=mono(x,A[r])*(B[r][i]-A[r][i])
        M[i,len(R)+i]=1; M[i,len(R)+n+i]=-x[i]
    return M
rng=np.random.default_rng(int(sys.argv[2]) if len(sys.argv)>2 else 0)
nv=len(R)+2*n
for t in range(20000):
    x=np.exp(rng.uniform(-3,3,n)); y=x.copy()
    # vary in a random subset of coordinates
    mask=np.ones(n,bool)
    if nid==1103: mask[0]=False
    if not mask.any(): mask[rng.integers(n)]=True
    y[mask]=np.exp(rng.uniform(-3,3,mask.sum()))
    Aeq=np.vstack([rows(x),rows(y)])
    # maximize s with v >= s, normalized sum v = 1 ... use v_i >= s, and scale v_i <= 1e6
    c=np.zeros(nv+1); c[-1]=-1
    Aub=np.hstack([-np.eye(nv),np.ones((nv,1))])
    res=linprog(c,A_ub=Aub,b_ub=np.zeros(nv),A_eq=np.hstack([Aeq,np.zeros((2*n,1))]),b_eq=np.zeros(2*n),
                bounds=[(0,1)]*nv+[(0,1)],method='highs')
    if res.status==0 and res.x[-1]>1e-9:
        print('found',t,res.x[-1]); np.save(f'w{nid}.npy',dict(x=x,y=y,v=res.x[:nv])); break
else: print('none')

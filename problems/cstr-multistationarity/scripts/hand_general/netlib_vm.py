import sympy as sp, json, sys
sys.path.insert(0,'/var/lib/ocarun/unsolved-problems/problems/cstr-multistationarity/scripts')
import classify as C
N={str(e['id']):e for e in json.load(open('/var/lib/ocarun/unsolved-problems/problems/cstr-multistationarity/catalog/classification_r3_n3.json'))}
X=sp.symbols('x y z',positive=True)
def net(i):
    R=C.directed(N[i]); n=3
    k=sp.symbols(f'k0:{len(R)}',positive=True); d=sp.symbols('d0:3',positive=True); u=sp.symbols('u0:3',positive=True)
    f=[u[s]-d[s]*X[s] for s in range(3)]
    for q,(a,b) in enumerate(R):
        A=C.counts(a,3); B=C.counts(b,3); m=k[q]*sp.Mul(*[X[s]**A[s] for s in range(3)])
        for s in range(3): f[s]+=m*(B[s]-A[s])
    return [sp.expand(g) for g in f],k,d,u

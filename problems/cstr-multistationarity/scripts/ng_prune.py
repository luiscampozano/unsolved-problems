import json, sys, random, time
sys.path.insert(0,'scripts')
import sympy as sp
def prune(NG, Y, n=4000, keep_min=0.002, seed=1):
    """Indices of NG worth keeping: dropping g lets in at least keep_min of extra sample points."""
    fn=[sp.lambdify(Y,g) for g in NG]; rnd=random.Random(seed)
    pts=[[10**rnd.uniform(-2,2) for _ in Y] for _ in range(60000)]
    vals=[[f(*p)<=1e-12 for f in fn] for p in pts]
    S=list(range(len(NG)))
    changed=True
    while changed:
        changed=False
        for i in sorted(S, key=lambda i: -sum(1 for v in vals if not v[i])):
            rest=[j for j in S if j!=i]
            base=sum(1 for v in vals if all(v[j] for j in S))
            wo=sum(1 for v in vals if all(v[j] for j in rest))
            if wo-base <= keep_min*len(pts)*0 + 0:  # removing i adds no sampled point
                S=rest; changed=True; break
    return S
if __name__=="__main__":
    d=json.load(open(sys.argv[1])); c=d['cells'][-1]
    Y=sp.symbols('y0:3',positive=True); loc={str(y):y for y in Y}
    NG=[sp.sympify(g,locals=loc) for g in c['NG']]+[-sp.sympify(c['HG'][0],locals=loc)]
    t=time.time(); S=prune(NG,Y); print(len(NG),"->",len(S),[str(NG[i]) for i in S], f"{time.time()-t:.0f}s")

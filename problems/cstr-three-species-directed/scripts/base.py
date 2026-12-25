"""Datos comunes: 10 complejos, 84 reacciones dirigidas (mismo orden que src/core.h), simetrías."""
import itertools
CX=[(0,0,0),(1,0,0),(0,1,0),(0,0,1),(2,0,0),(1,1,0),(1,0,1),(0,2,0),(0,1,1),(0,0,2)]
def cname(c): return "+".join((str(k) if k>1 else "")+"ABC"[i] for i,k in enumerate(c) if k) or "0"
def isflow(a,b): return {sum(a),sum(b)}=={0,1}
RX=[(a,b) for a in CX for b in CX if a!=b and not isflow(a,b)]
IDX={r:i for i,r in enumerate(RX)}
assert len(RX)==84
D=[tuple(y-x for x,y in zip(a,b)) for a,b in RX]
def rname(i): return cname(RX[i][0])+" → "+cname(RX[i][1])
PERMS=list(itertools.permutations(range(3)))
def pc(c,p):
    v=[0,0,0]
    for i in range(3): v[p[i]]=c[i]
    return tuple(v)
PR=[[IDX[(pc(a,p),pc(b,p))] for a,b in RX] for p in PERMS]
def orbit(s): return {frozenset(q[i] for i in s) for q in PR}
def canon(s): return min(tuple(sorted(t)) for t in orbit(s))
def load(path): return [tuple(int(x) for x in l.split()) for l in open(path) if l.strip()]

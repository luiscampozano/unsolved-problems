"""J2: comprobación exacta e independiente de Lean (fracciones, todas las reglas sin azar).
A: valor por maximin contra q* y garantía de p*. B: equilibrios en malla. C: cota para sorteos al azar y empates."""
from fractions import Fraction as F
from itertools import product
import random
random.seed(20261222)
def pago(c,f,d): return f[d]-c*sum(f[:d])
def media(c,f,q): return sum(q[d]*pago(c,f,d) for d in range(len(q)))
def qopt(c,N):
    r=1/(1+c); return [c*r**(t+1) for t in range(N-1)]+[r**(N-1)]
def mejores(c,q):
    R=list(product((0,1),repeat=len(q))); v=[media(c,f,q) for f in R]; m=max(v)
    return m,[f for f,x in zip(R,v) if x==m]
A=B=C=0
for N in range(1,8):
    for c in map(F,("0","1/100","1/3","1","5/2")):
        r=1/(1+c); V=r**(N-1); q=qopt(c,N); assert sum(q)==1 and min(q)>=0
        assert mejores(c,q)[0]==V
        p=[r**(N-1-t) for t in range(N)]; assert all(pago(c,p,d)==V for d in range(N)); A+=1
        for _ in range(40):                       # C: sorteos al azar, todas las respuestas óptimas
            w=[random.randint(0,6) for _ in range(N)]
            if not sum(w): continue
            s=[F(x,sum(w)) for x in w]
            assert min(sum(s[d]*f[d] for d in range(N)) for f in mejores(c,s)[1])>=V; C+=1
        ns=[sum(q[d]*f[d] for d in range(N)) for f in mejores(c,q)[1]]
        assert min(ns)==V and max(ns)==1          # con empates en contra, q* no sirve de nada
        if c>0 and N>1:
            q2=qopt(c*F(9,10),N); ns=[sum(q2[d]*f[d] for d in range(N)) for f in mejores(c,q2)[1]]
            assert set(ns)=={(1/(1+c*F(9,10)))**(N-1)}
# B: equilibrios con p y q en una malla de cuartos (N=2,3)
g=[F(i,4) for i in range(5)]
for N in (2,3):
    for c in (F(0),F(1,3),F(2)):
        for q in product(g,repeat=N):
            if sum(q)!=1: continue
            m,_=mejores(c,q)
            for p in product(g,repeat=N):
                if media(c,p,q)==m and sum(q[d]*p[d] for d in range(N))==min(p):
                    assert set(p)=={1}; B+=1
print("A:",A,"casos; C:",C,"sorteos; B:",B,"equilibrios en malla, todos sin sorpresa")

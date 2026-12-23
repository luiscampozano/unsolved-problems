"""J4: ataques numéricos exactos. 1) sorpresa real en el juego A. 2) costo distinto cada noche.
3) alumno que solo puede avisar una vez (V1). 4) mejor respuesta de un alumno que solo ve empates en contra."""
from fractions import Fraction as F
from itertools import product
import random
random.seed(4)
for N in range(1,9):
    for c in (F(0),F(1,2),F(1),F(3)):
        r=1/(1+c); p=[r**(N-1-t) for t in range(N)]; q=[c*r**(t+1) for t in range(N-1)]+[r**(N-1)]
        assert sum(a*b for a,b in zip(p,q))==r**N*(1+N*c)
print("sorpresa en A, 5 días:",{str(c):round(float(1-(1/(1+c))**5*(1+5*c)),3) for c in (F(1,10),F(1,2),F(1))},
      "| 1-valor:",{str(c):round(float(1-(1/(1+c))**4),3) for c in (F(1,10),F(1,2),F(1))})
# costo c[t] por noche: el valor es el producto de 1/(1+c[t]) para t<N-1 (la fórmula cambia, la estructura no)
for _ in range(200):
    N=random.randint(1,6); c=[F(random.randint(0,9),random.randint(1,5)) for _ in range(N)]
    p=[F(1)]*N
    for t in range(N-2,-1,-1): p[t]=p[t+1]/(1+c[t])
    V=p[0]; assert all(p[d]-sum(c[s]*p[s] for s in range(d))==V for d in range(N))
    T=F(1); q=[]
    for t in range(N-1): q.append(T*c[t]/(1+c[t])); T/=1+c[t]
    q.append(T)
    assert max(sum(q[d]*(f[d]-sum(c[s]*f[s] for s in range(d))) for d in range(N)) for f in product((0,1),repeat=N))==V
print("costo por noche: valor = producto de 1/(1+c_t), 200 casos")
# V1: una sola alarma. Mejor sorteo y mejor regla exactas para el valor c/((1+c)^N-1)
for N in range(1,9):
    for c in (F(1,10),F(1,2),F(1),F(3)):
        V=c/((1+c)**N-1); x=[V*(1+c)**t for t in range(N)]
        assert sum(x)==1 and all(x[d]-c*sum(x[:d])==V for d in range(N))
        # sorteo que iguala q_t - c*cola(t+1) = V
        q=[None]*N; cola=F(0)
        for t in range(N-1,-1,-1): q[t]=V+c*cola; cola+=q[t]
        assert cola==1 and min(q)>=0
print("V1: valor c/((1+c)^N-1), estrategias exactas en 32 casos")

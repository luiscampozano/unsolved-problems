"""J0/J1: comprobaciones de la revision del juego. NO son demostraciones.
Exactas (Fraction) salvo donde se usa programacion lineal (coma flotante, tolerancia 1e-8).
Uso: python3 j0_comprobaciones.py   (necesita numpy y scipy)"""
from fractions import Fraction as F
import itertools as it, numpy as np
from scipy.optimize import linprog
R=lambda N: list(it.product((0,1),repeat=N))
def pago(s,d,c): return s[d]-c*sum(s[:d])              # juego del plan
def sober(s,d): return sum(1-2*x for x in s[:d])+2*s[d]-1   # Sober, pp. 358 y 362-363 (x=1)
def nota6(s,d): return -sum(s[:d])+2*s[d]-1            # Sober, nota 6, p. 372
def valor(A):                                          # filas: alumno (maximiza); columnas: profesor
    A=np.array(A,float); n,m=A.shape
    r=linprog(np.r_[np.zeros(n),-1],A_ub=np.c_[-A.T,np.ones(m)],b_ub=np.zeros(m),
              A_eq=[np.r_[np.ones(n),0]],b_eq=[1],bounds=[(0,None)]*n+[(None,None)]); return -r.fun
C=(F(0),F(1,10),F(1,2),F(1),F(3))

for c in C:                                            # 1. valor, estrategias, sorpresa en equilibrio, valor sin azar
    for N in range(1,9):
        r=1/(1+c); V=r**(N-1); P=[c*r**(t+1) for t in range(N-1)]+[V]; a=[r**(N-1-t) for t in range(N)]
        assert sum(P)==1 and all(pago(a,d,c)==V for d in range(N))
        assert all(sum(P[d]*pago(s,d,c) for d in range(N))==V*s[-1] for s in R(N))
        assert sum(P[d]*(1-a[d]) for d in range(N))==1-V*(1+(N-1)*c/(1+c))
        assert max(min(pago(s,d,c) for d in range(N)) for s in R(N))==max(F(0),1-(N-1)*c)
print("1 OK: valor (1+c)^-(N-1), estrategias, sorpresa en equilibrio y valor sin azar max(0,1-(N-1)c)")

for N,P,a,V in ((2,[F(1,2)]*2,[F(3,4),1],F(1,2)),(3,[F(1,2),F(1,4),F(1,4)],[F(5,8),F(3,4),1],F(1,4))):
    assert all(sober(a,d)==V for d in range(N)) and all(sum(P[d]*sober(s,d) for d in range(N))<=V for s in R(N))
assert all(abs(valor([[sober(s,d) for d in range(N)] for s in R(N)])-2.0**-(N-1))<1e-8 for N in range(1,8))
print("2 OK: las cifras de Sober (N=2,3) son correctas; su juego vale 2^-(N-1) para N=1..7")
assert all(nota6(s,d)==2*pago(s,d,F(1,2))-1 for N in range(1,8) for s in R(N) for d in range(N))
print("3 OK: la nota 6 de Sober es el juego del plan con c=1/2 (salvo escala)")

for c in (.1,.5,1,3):                                  # 4. profesor que solo quiere sorprender, sorteo publico
    for N in range(1,8):
        best=1
        for A in R(N):                                 # A = mejor respuesta del alumno; empates a favor del profesor
            G=np.array([[0]*t+[1]+[-c]*(N-1-t) for t in range(N)],float)*[[-1] if x else [1] for x in A]
            q=linprog(A,A_ub=G,b_ub=np.zeros(N),A_eq=[np.ones(N)],b_eq=[1])
            if q.status==0: best=min(best,q.fun)
        assert abs(best-(1+c)**-(N-1))<1e-8
print("4 OK: con sorteo publico, minima probabilidad de NO sorpresa = (1+c)^-(N-1)")

g=[F(i,4) for i in range(5)]; tot=bad=0                # 5. el mismo profesor sin compromiso: equilibrios en rejilla
for N in (2,3):
    for c in (F(0),F(1,2),F(1)):
        for w in it.product(range(5),repeat=N):
            if not sum(w): continue
            P=[F(x,sum(w)) for x in w]; k=[P[t]-c*sum(P[t+1:]) for t in range(N)]
            for a in it.product(g,repeat=N):
                if any((u>0 and x<1) or (u<0 and x>0) for u,x in zip(k,a)): continue
                if any(P[d]>0 and a[d]>min(a) for d in range(N)): continue
                tot+=1; bad+=sum(P[d]*(1-a[d]) for d in range(N))>0
assert tot>0 and bad==0; print("5 OK:",tot,"equilibrios en la rejilla, ninguno con sorpresa")

for c in C:                                            # 6. variantes de J1
    for N in range(1,8):
        una=[[1 if d==t else (-float(c) if d>t else 0) for d in range(N)] for t in range(N)]+[[0]*N]
        pred=float(c/((1+c)**N-1)) if c else 1/N
        assert abs(valor(una)-pred)<1e-8
        assert abs(valor([[float(pago(s,d,c)) for d in range(N)]+[-float(c)*sum(s)] for s in R(N)]))<1e-8
print("6 OK: una sola alarma vale c/((1+c)^N-1) (1/N si c=0); si puede no haber examen, vale 0")

"""Comprobacion exacta (no es demostracion): la Proposicion 2 de Geanakoplos (1996, pp. 14-16) da la misma
formula que el juego del plan. Pagos por periodo: ahorcar q*B+(1-q)*A; no ahorcar q*eps; creencias correctas (q=p)."""
from fractions import Fraction as F
import itertools as it
for A,B,e in ((F(5),F(2),F(1)),(F(3),F(1),F(1,4)),(F(9),F(8),F(9,10)),(F(1),F(0),F(1,2)),(F(1),F(0),F(3))):
    c=e/(A-B); S=B; p=F(1)                  # c = costo relativo; las dos ultimas ternas salen del rango del articulo
    for t in range(1,10):
        if t>1:
            p=(A-S)/(A-B+e); assert p*B+(1-p)*A==p*e+S; S=p*B+(1-p)*A
        assert p==(1/(1+c))**(t-1)          # = probabilidad de alarma optima del alumno en el juego A
        assert (S-B)/(A-B)==1-(1+c)**-(t-1) # = 1 - valor del juego A
print("OK: Proposicion 2 = formula del juego A con c = eps/(A-B)")
for c in (F(1,2),F(3)):
    for N in range(1,7):
        for s in it.product((0,1),repeat=N):
            for d in range(N): assert 1-(s[d]-c*sum(s[:d]))==(1-s[d])+c*sum(s[:d])
print("OK: en el juego A, 1 - pago del alumno = sorpresa + c * falsas alarmas (los pagos de Geanakoplos con A=1, B=0)")
S=F(0); r=[]
for t in range(1,8):
    p=F(1) if t==1 else (1-S)/2; S=F(0) if t==1 else S+(1-S)**2/4; r.append(round(float(p),3))
print("Sorteo optimo de su sec. 5.1, 7 dias:",r[::-1],"pago",round(float(S),2))

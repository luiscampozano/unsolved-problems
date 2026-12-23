"""J3: comprobación por fuerza bruta de H-J3, independiente de Lean. Fracciones exactas, todas las reglas sin azar."""
from fractions import Fraction as F
from itertools import product
casos=0
for N in range(1,11):
    for c in (F(0),F(1,100),F(1,9),F(1,3),F(1,2),F(1),F(5,2)):
        def pago(f,d): return f[d]-c*sum(f[:d])
        mejor=max(min(pago(f,d) for d in range(N)) for f in product((0,1),repeat=N))
        assert mejor==max(F(0),1-(N-1)*c),(N,c,mejor)
        V=1/(1+c)**(N-1)
        assert (mejor<V)==(N>=2 and c>0),(N,c)
        casos+=1
print(casos,"casos: el máximo de las reglas fijas es max(0,1-(N-1)c), y es menor que V justo cuando N>=2 y c>0")

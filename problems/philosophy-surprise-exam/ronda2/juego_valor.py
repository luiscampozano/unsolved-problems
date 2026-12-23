"""Juego: el profesor elige el dia (0..N-1); cada vispera sin examen el alumno puede dar la alarma 'es manana'.
Acierto +1, falsa alarma -c. Valor exacto por programacion lineal vs formula (1+c)^-(N-1)."""
import itertools, numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F
for c in (0,F(1,10),F(1,2),1,3):
    for N in range(1,9):
        S=list(itertools.product((0,1),repeat=N))
        A=np.array([[ (s[d]) - float(c)*sum(s[:d]) for d in range(N)] for s in S])
        # alumno maximiza v: sum_x x_s A[s,d] >= v
        n=len(S); r=linprog(np.r_[np.zeros(n),-1],A_ub=np.c_[-A.T,np.ones(N)],b_ub=np.zeros(N),A_eq=[np.r_[np.ones(n),0]],b_eq=[1],bounds=[(0,None)]*n+[(None,None)])
        f=float((1+F(c))**-(N-1)); assert abs(-r.fun-f)<1e-7,(c,N,-r.fun,f)
    print('c=',c,'N=1..8 coincide; N=5:',round(float((1+F(c))**-4),4))

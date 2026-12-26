# Lema 14 del paper, parte final, con fracciones exactas: si E es autónomo y x_E=y_E, det J(x)+det J(y) = 0 (243 redes); en las 44 planas biestables no.
import json,random,itertools,sys
sys.path.insert(0,'scripts')
from cuenta import balance
from fractions import Fraction as Q
R=json.load(open('catalog/redes3.json')); random.seed(5)
def lado(s):
    v=[0]*3
    for t in s.strip().split('+'):
        t=t.strip()
        if t!='0': v['ABC'.index(t[-1])]+=int(t[:-1] or 1)
    return v
def red(i): return [(lambda a,b:(a,[q-p for p,q in zip(a,b)]))(*map(lado,r.split('→'))) for r in R[i-1]['red'].split(';')]
def mon(z,a):
    p=Q(1)
    for b,e in zip(z,a): p*=b**e
    return p
def det(M): return sum(s*M[0][i]*M[1][j]*M[2][k] for i,j,k,s in [(0,1,2,1),(1,2,0,1),(2,0,1,1),(0,2,1,-1),(1,0,2,-1),(2,1,0,-1)])
def J(N,K,d,z): return [[sum(k*dl[i]*a[j]*mon(z,a)/z[j] for (a,dl),k in zip(N,K))-(d[i] if i==j else 0) for j in range(3)] for i in range(3)]
def autos(N): return [E for n in (1,2) for E in itertools.combinations(range(3),n) if all(all(a[f]==0 for f in range(3) if f not in E) for a,dl in N if any(dl[e] for e in E))]
def suma(N,E):
    q=lambda:Q(random.randint(1,60),random.randint(1,60))
    K=[q() for _ in N]; x=[q() for _ in range(3)]; y=[x[i] if i in E else x[i]*(1+q()) for i in range(3)]; d=[]
    for i in range(3):  # d_i de restar balances (signo libre: la identidad es algebraica)
        g=sum(k*dl[i]*(mon(y,a)-mon(x,a)) for (a,dl),k in zip(N,K))
        if i in E: assert g==0; d.append(q())
        else: d.append(g/(y[i]-x[i]))
    return det(J(N,K,d,x))+det(J(N,K,d,y))
C=[json.loads(l)[0] for l in open('catalog/conos3.jsonl')]; p=m=0
for i in C:
    N=red(i)
    for E in autos(N):
        p+=1; m+=any(suma(N,E)!=0 for _ in range(8))
P=json.load(open('catalog/planas3.json')); B=[int(i) for i in P if P[i]=='biestable']
sin=sum(not autos(red(i)) for i in C); balance('lema14 (redes de conos -> con alguna especie autónoma, comprobadas)',len(C),len(C)-sin,{'sin especie autónoma, no hay nada que comprobar':sin}); balance('lema14 (pares red-E -> con suma cero)',p,p-m,{'suma distinta de 0':m})
print('redes de conos:',len(C),'| pares red-E autónomo:',p,'| con suma distinta de 0:',m)
print('control, planas biestables con algún E de suma no nula:',sum(any(suma(red(i),E)!=0 for E in autos(red(i)) for _ in range(3)) for i in B),'de',len(B))

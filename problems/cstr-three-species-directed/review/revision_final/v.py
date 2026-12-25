"""Revisión final: lee las redes del Apéndice A del paper (app_atoms.tex), no del catálogo, y las comprueba con fracciones exactas.
Los números de los testigos salen de catalog/. No importa ningún otro programa del proyecto."""
import json,re,itertools,os
from fractions import Fraction as Q
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..'))
def lado(s):
    v=[0]*3
    for t in s.replace(' ','').split('+'):
        if t!='0': v['ABC'.index(t[-1])]+=int(t[:-1] or 1)
    return tuple(v)
T={}; bloque=[]
for l in open('paper/app_atoms.tex'):
    if m:=re.match(r'\\bloque\{(\d)\}\{(\d+)\}',l): bloque.append((int(m[1]),int(m[2])))
    if m:=re.match(r'\\at\{(\d+)\$\^\{(.*?)\}\$\}\{(.*)\}\s*$',l):
        T[int(m[1])]=(m[2]=='*',[tuple(map(lado,r.split(r'\to'))) for r in m[3].replace(r'\allowbreak','').replace('\\ ','').split(';')],bloque[-1][0])
    if '\\at' in l: assert m,l
assert sorted(T)==list(range(1,1293)); print('átomos en el apéndice:',len(T),'| bloques:',bloque)
assert all(sum(t[2]==n for t in T.values())==c and all(len(t[1])==n for t in T.values() if t[2]==n) for n,c in bloque)
def mon(z,a): return z[0]**a[0]*z[1]**a[1]*z[2]**a[2]
def f(N,k,u,d,z): return [u[i]-d[i]*z[i]+sum(c*mon(z,a)*(b[i]-a[i]) for c,(a,b) in zip(k,N)) for i in range(3)]
def J(N,k,d,z): return [[sum(c*(b[i]-a[i])*a[j]*mon(z,a)/z[j] for c,(a,b) in zip(k,N))-(d[i] if i==j else 0) for j in range(3)] for i in range(3)]
def estable(M):
    m2=lambda i,j:M[i][i]*M[j][j]-M[i][j]*M[j][i]
    a=-(M[0][0]+M[1][1]+M[2][2]); b=m2(0,1)+m2(0,2)+m2(1,2)
    c=-(M[0][0]*m2(1,2)-M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])+M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0]))
    return a>0 and c>0 and a*b>c
uno=(Q(1),)*3
def prueba(N,t,red):
    k,u,d,y=([Q(x) for x in t[c]] for c in 'kudy'); R=[tuple(map(lado,r.split('→'))) for r in red.split(';')]
    assert R==N and len(k)==len(N) and min(k+u+d+y)>0 and tuple(y)!=uno; assert f(N,k,u,d,uno)==[0]*3==f(N,k,u,d,y)
    return k,d,y
C=json.load(open('catalog/atomos.json')); B=json.load(open('catalog/biestables.json'))
for c in C: prueba(T[c['id']][1],c['testigo'],c['red'])
print('con dos estados, balances exactos en cero:',len(C))
for b in B:
    N=T[b['id']][1]; k,d,y=prueba(N,b,b['red']); assert estable(J(N,k,d,uno)) and estable(J(N,k,d,y))
assert {b['id'] for b in B}=={i for i in T if T[i][0]}; print('con dos estados estables (Routh-Hurwitz exacto), iguales a los asteriscos:',len(B))
P=list(itertools.permutations(range(3))); S={i:[frozenset(tuple(tuple(c[p[j]] for j in range(3)) for c in r) for r in t[1]) for p in P] for i,t in T.items()}
idx={}
for i in S:
    for s in S[i]: idx.setdefault(s,set()).add(i)
mal=0
for i in S:
    s=S[i][0]
    for n in range(1,len(s)+1):
        for q in itertools.combinations(s,n): mal+=bool(idx.get(frozenset(q),set())-{i})
print('átomos que contienen a otro, salvo permutación:',mal); assert mal==0

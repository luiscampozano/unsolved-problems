import json,itertools,re
from fractions import Fraction as F
from itertools import permutations,combinations
P='/tmp/up/problems/cstr-three-species-directed/'
s=open(P+'review/revision_coordinador/ck3.py').read().split("A=json.load")[0]; exec(s)
T={}
A=json.load(open(P+'catalog/atomos.json'))
import collections
K=[(0,0,0),(1,0,0),(0,1,0),(0,0,1),(2,0,0),(0,2,0),(0,0,2),(1,1,0),(1,0,1),(0,1,1)]
R2=None
# numeración r -> reacción, deducida del catálogo de átomos
for a in A:
    for r,x in zip(a['r'],net(a['red'])): assert T.setdefault(r,x)==x
CX=[(0,0,0),(1,0,0),(0,1,0),(0,0,1),(2,0,0),(1,1,0),(1,0,1),(0,2,0),(0,1,1),(0,0,2)]
Q=[(a,b) for a in CX for b in CX if a!=b and sum(a)+sum(b)!=1]
assert all(Q[i]==x for i,x in T.items()); print('orden confirmado en',len(T),'de 84'); T=dict(enumerate(Q))
assert len(T)==84 and set(T.values())==set(R); N=[T[i] for i in range(84)]; I={x:i for i,x in enumerate(N)}
pm=[[I[(tuple(a[q[i]] for i in range(3)),tuple(b[q[i]] for i in range(3)))] for a,b in N] for q in permutations(range(3))]
img=lambda t:{tuple(sorted(p[r] for r in t)) for p in pm}
at=set(); [at.update(img(a['r'])) for a in A]
bi={b['id'] for b in json.load(open(P+'catalog/biestables.json'))}; bs=set(); [bs.update(img(a['r'])) for a in A if a['id'] in bi and len(a['r'])<4]
for b in json.load(open(P+'catalog/biestables3.json')): bs.update(img([I[x] for x in net(b['red'].replace('; ',' ; '))]))
bim=[N[r][0] if sum(N[r][0])==2 else None for r in range(84)]
c=dict(total=0,sin=0,atomo=0,sub=0,uno=0,ex=0); mine=[]
for t in combinations(range(84),4):
    im=min(tuple(sorted(p[r] for r in t)) for p in pm)
    if im!=t: continue
    c['total']+=1; sb=list(combinations(t,2))+list(combinations(t,3))
    if t in at: c['atomo']+=1
    elif not any(x in at for x in sb): c['sin']+=1
    elif any(x in bs for x in sb): c['sub']+=1
    elif len({bim[r] for r in t}-{None})<2: c['uno']+=1
    else: c['ex']+=1; mine.append(t)
print(c)
L={int(l.split()[0]):tuple(map(int,l.split()[1:])) for l in open(P+'catalog/redes4.txt')}
can=lambda t:min(img(t)); assert sorted(map(can,L.values()))==sorted(mine); print('misma lista que redes4.txt:',len(L))
ok=0
for l in open(P+'catalog/biestables4.txt'):
    a=[x.split() for x in l.split('|')]; i=int(a[0][0]); y,k,d,u=[[F(z) for z in v] for v in a[1:]]; n=[N[r] for r in L[i]]
    g=[]
    for dd,uu in((d,u),(u,d)):
        r=1
        for x in([F(1)]*3,y):
            f,J=ev(n,k,uu,dd,x); r&=f==[0,0,0] and hur(J)
        g.append(bool(r))
    assert any(g) and min(y+k+d+u)>0 and y!=[1,1,1],i
    ok+=1
print('testigos exactos correctos',ok)

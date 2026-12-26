import json,random,time,re
from fractions import Fraction as F
from itertools import permutations
P='/tmp/up/problems/cstr-three-species-directed/'
C={'0':(0,0,0),'A':(1,0,0),'B':(0,1,0),'C':(0,0,1),'2A':(2,0,0),'2B':(0,2,0),'2C':(0,0,2),'A+B':(1,1,0),'A+C':(1,0,1),'B+C':(0,1,1)}
net=lambda s:[tuple(C[x.strip()] for x in p.split('→')) for p in s.split(';')]
L=list(C.values()); R=[(a,b) for a in L for b in L if a!=b and not(sum(a)+sum(b)==1)]; assert len(R)==84; ix={r:i for i,r in enumerate(R)}
def ev(n,k,u,d,x):
    f=[u[i]-d[i]*x[i] for i in range(3)]; J=[[-d[i] if i==j else F(0) for j in range(3)] for i in range(3)]
    for (a,b),kk in zip(n,k):
        m=kk
        for i in range(3): m*=x[i]**a[i]
        for i in range(3):
            g=b[i]-a[i]; f[i]+=m*g
            for j in range(3): J[i][j]+=g*a[j]*m/x[j]
    return f,J
def hur(J):
    t=-(J[0][0]+J[1][1]+J[2][2]); mi=lambda i,j:J[i][i]*J[j][j]-J[i][j]*J[j][i]; a2=mi(0,1)+mi(0,2)+mi(1,2)
    det=J[0][0]*mi(1,2)-J[0][1]*(J[1][0]*J[2][2]-J[1][2]*J[2][0])+J[0][2]*(J[1][0]*J[2][1]-J[1][1]*J[2][0]); return t>0 and -det>0 and t*a2>-det
q=lambda v:[F(z) for z in v]
def chk(e,w,red,st):
    n=net(red); k,u,d,y=map(q,(w['k'],w['u'],w['d'],w['y'])); assert min(k+u+d+y)>0 and y!=[1,1,1] and len(k)==len(n)
    for x in([F(1)]*3,y):
        f,J=ev(n,k,u,d,x); assert f==[0,0,0],(e,red)
        if st: assert hur(J),(e,red)
A=json.load(open(P+'catalog/atomos.json')); 
for a in A: chk(a['id'],a['testigo'],a['red'],0)
tex=re.findall(r'\\at\{(\d+)\$\^\{(.*?)\}\$\}\{(.*)\}',open(P+'paper/app_atoms.tex').read()); assert len(tex)==1292
for (i,s,t),a in zip(tex,A): assert net(t.replace('\\ \\allowbreak','').replace('\\to','→'))==net(a['red'])
bi=json.load(open(P+'catalog/biestables.json'))
for b in bi: chk(b['id'],b,b['red'],1)
assert {b['id'] for b in bi}=={int(i) for i,s,_ in tex if s=='*'}
b3=json.load(open(P+'catalog/biestables3.json'))
for b in b3: chk(b['id'],b,b['red'],1)
pm=lambda r,s:(tuple(r[0][s[i]] for i in range(3)),tuple(r[1][s[i]] for i in range(3)))
mk=lambda n:sum(1<<ix[r] for r in n)
im=[{mk([pm(r,s) for r in net(a['red'])]) for s in permutations(range(3))} for a in A]
allm=set().union(*im); print('testigos 1292, 352 y 173 ok; imagenes',len(allm),'suma',sum(map(len,im)))
assert not any(x!=y and x&y==x for y in allm for x in allm if x.bit_count()<y.bit_count())
import numpy as np
from scipy.optimize import linprog
random.seed(7); by=[[m for m in allm if m>>i&1] for i in range(84)]
D=np.array([[b[i]-a[i] for a,b in R] for i in range(3)],float); E=np.array([a for a,b in R],float)
def lp(S,l):
    mon=np.exp(E@np.log(l)); s=np.sign(l-1); rows=[]
    for i in range(3): rows+= [-s[i]*D[i]*(mon-1)/max(1,l.max()**2), -s[i]*D[i]*(mon-l[i])/max(1,l.max()**2)]
    G=np.array(rows)[:,S]; n=len(S)
    r=linprog(np.r_[np.zeros(n),-1],A_ub=np.c_[G,np.ones(6)],b_ub=np.zeros(6),bounds=[(0,1)]*n+[(None,1)],method='highs'); return -r.fun
t=time.time(); N=0; mx=0; big=0
while time.time()-t<150:
    o=list(range(84)); random.shuffle(o); s=0
    for i in o:
        z=s|1<<i
        if not any(m&z==m for m in by[i]): s=z
    S=[i for i in range(84) if s>>i&1]; big=max(big,len(S))
    for _ in range(12):
        l=np.exp(np.random.normal(0,random.choice([.3,1,2.5]),3)); v=lp(S,l); mx=max(mx,v); N+=1
print('LP: redes maximales sin atomos x lambda =',N,'max margen',mx,'mayor red',big)
h=0
for a in A[:300]:
    y=np.array([float(F(z)) for z in a['testigo']['y']])
    if (abs(y-1)<1e-12).any(): continue
    h+=1; assert lp([ix[r] for r in net(a['red'])],y)>1e-9
print('control: el LP detecta',h,'atomos')

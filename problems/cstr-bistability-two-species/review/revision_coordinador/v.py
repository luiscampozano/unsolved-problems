import json,itertools,re
from fractions import Fraction as F
D='/tmp/up/problems/cstr-bistability-two-species/'
C={'0':(0,0),'A':(1,0),'B':(0,1),'2A':(2,0),'A+B':(1,1),'2B':(0,2)}
flow={((0,0),(1,0)),((1,0),(0,0)),((0,0),(0,1)),((0,1),(0,0))}
R=[(a,b) for a in C.values() for b in C.values() if a!=b and (a,b) not in flow]; assert len(R)==26
ix={r:i for i,r in enumerate(R)}
def net(s): return [tuple(C[x.strip()] for x in p.split('->')) for p in s.split(';')]
sw=lambda r:(r[0][::-1],r[1][::-1])
# testigos leídos del apéndice del paper (LaTeX), no del catálogo
def tex(f):
    out=[]
    for l in open(D+'paper/'+f):
        m=re.match(r'(\d+)(\$\^\{\*\}\$)? & (.*)\\\\',l.strip())
        if not m: continue
        c=m[3].split(' & ')
        cl=lambda s:re.sub(r'\\frac\{(\d+)\}\{(\d+)\}',r'\1/\2',s.replace('$','').replace('\\,','')).strip()
        n=net(c[0].replace('$','').replace('{A{+}B','{A+B').replace('A{+}B','A+B').replace('{','').replace('}','').replace('\\to','->').replace('\\,',''))
        k=[F(x) for x in cl(c[1]).split(',')];u=[F(x) for x in cl(c[2]).split(',')];d=F(cl(c[3]));q=[F(x) for x in cl(c[4]).strip('()').split(',')]
        out.append((n,k,u,d,q,bool(m[2])))
    return out
E=tex('app_minimal.tex'); S=tex('app_minimal_es.tex'); assert E==S and len(E)==162
def ok(n,k,u,d,x,y):
    f=[u[0]-d*x,u[1]-d*y];J=[[-d,F(0)],[F(0),-d]]
    for (a,b),kk in zip(n,k):
        m=kk*x**a[0]*y**a[1]
        for i in(0,1):
            g=b[i]-a[i]; f[i]+=m*g; J[i][0]+=g*a[0]*m/x; J[i][1]+=g*a[1]*m/y
    return f==[0,0] and J[0][0]+J[1][1]<0 and J[0][0]*J[1][1]-J[0][1]*J[1][0]>0
for n,k,u,d,q,s in E:
    assert len(k)==len(n) and min(k+u+[d]+q)>0 and q!=[1,1] and ok(n,k,u,d,F(1),F(1)) and ok(n,k,u,d,*q)
    assert s==any((0,0) in r for r in n)
mk=lambda n:sum(1<<ix[r] for r in n)
M=[mk(e[0]) for e in E]; MS=[mk(map(sw,e[0])) for e in E]
assert len({min(a,b) for a,b in zip(M,MS)})==162
al=sorted(set(M+MS)); print('testigos 162 ok; minimas con espejo',len(al))
assert not any(a!=b and a&b==a for a in al for b in al)
X=json.load(open(D+'catalog/maximal.json')); XX=[]
for e in X: n=net(e['network'])+[((0,0),C[z]) for z in('2A','A+B','2B') ]; n=list(dict.fromkeys(n)); XX+= [mk(n),mk(map(sw,n))]
open('/tmp/ck/d.txt','w').write(f"{len(al)} {len(set(XX))}\n"+' '.join(map(str,al))+'\n'+' '.join(map(str,sorted(set(XX)))))
perm=[ix[sw(r)] for r in R]; open('/tmp/ck/p.txt','w').write(' '.join(map(str,perm)))

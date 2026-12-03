import numpy as np, json, sys
from fractions import Fraction as Fr
sys.path.insert(0,'/home/claude/unsolved-problems/problems/cstr-multistationarity/scripts'); import classify as C
N={e['id']:e for e in json.load(open('/home/claude/unsolved-problems/problems/cstr-multistationarity/catalog/classification_r3_n3.json'))}
nid=int(sys.argv[1]); R=C.directed(N[nid]); n=3
A=[C.counts(r[0],n) for r in R]; B=[C.counts(r[1],n) for r in R]
W=np.load(f'w{nid}.npy',allow_pickle=True).item()
def rat(v,den=4096): return Fr(round(v*den),den) if v*den>=1 else Fr(v).limit_denominator(10**9)
x=[rat(v) for v in W['x']]; y=[rat(v) for v in W['y']]
k=[Fr(v).limit_denominator(10**6) for v in W['v'][:len(R)]]
def mono(p,a):
    r=Fr(1)
    for i in range(n): r*=p[i]**a[i]
    return r
d=[];u=[]
for i in range(n):
    sx=sum(k[r]*mono(x,A[r])*(B[r][i]-A[r][i]) for r in range(len(R)))
    sy=sum(k[r]*mono(y,A[r])*(B[r][i]-A[r][i]) for r in range(len(R)))
    if x[i]!=y[i]: di=(sx-sy)/(x[i]-y[i])
    else:
        assert sx==sy; di=Fr(W['v'][len(R)+n+i]).limit_denominator(10**6)
    ui=di*x[i]-sx
    d.append(di); u.append(ui)
ok=all(v>0 for v in k+u+d) and x!=y
# exact check
for p in (x,y):
    for i in range(n):
        assert u[i]-d[i]*p[i]+sum(k[r]*mono(p,A[r])*(B[r][i]-A[r][i]) for r in range(len(R)))==0
print(nid,'positive',ok)
if ok:
    L=lambda v: '['+', '.join(f'({q.numerator}/{q.denominator} : ℚ)' if q.denominator!=1 else f'({q.numerator} : ℚ)' for q in v)+']'
    rx='['+', '.join(f'([{", ".join(map(str,a))}], [{", ".join(map(str,b))}])' for a,b in zip(A,B))+']'
    names='ABC'
    def cx(c): 
        t=[]
        for i,m in enumerate(c):
            if m==1: t.append(names[i])
            elif m==2: t.append('2'+names[i])
        return ' + '.join(t) if t else '0'
    desc=' ; '.join(f'{cx(C.counts(r[0],n))} ⇄ {cx(C.counts(r[1],n))}' for r in N[nid]['reactions'] and [(a_,b_) for a_,b_ in N[nid]['reactions']]) if False else ''
    print(f"theorem net_{nid} : Multistationary 3 {rx} :=\n  ⟨{L(k)}, {L(u)}, {L(d)},\n   {L(x)}, {L(y)}, by decide +kernel⟩")

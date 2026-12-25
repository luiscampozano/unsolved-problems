#!/usr/bin/env python3
"""Comprobador independiente. No importa ningún otro script del proyecto y no usa los índices del catálogo:
lee las redes por su nombre ("A → 2A ; A+B → C"). Uso, desde la carpeta del problema: python3 scripts/verifica.py [semilla]
Lo que aquí es "exacto" usa fracciones; lo que es "muestra" solo busca contraejemplos y no demuestra nada."""
import json,re,random,itertools,sys
from fractions import Fraction as F
from collections import Counter
import numpy as np
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1); rng=np.random.default_rng(1)
ok=True
def dice(t,c):
    global ok; ok&=bool(c); print(("PASA  " if c else "FALLA ")+t)
CX=[c for c in itertools.product(range(3),repeat=3) if sum(c)<=2]
RX=[(a,b) for a in CX for b in CX if a!=b and not(sum(a)==0 and sum(b)==1) and not(sum(a)==1 and sum(b)==0)]
dice("10 complejos y 84 reacciones",len(CX)==10 and len(RX)==84)
def lee(s):
    if s.strip()=="0": return (0,0,0)
    v=[0,0,0]
    for t in s.strip().split("+"):
        m=re.fullmatch(r"(\d*)([ABC])",t.strip()); v["ABC".index(m[2])]+=int(m[1] or 1)
    return tuple(v)
def red(s): return [tuple(lee(x) for x in r.split("→")) for r in s.split(";")]
AT=json.load(open("catalog/atomos.json")); nets=[red(a["red"]) for a in AT]
dice("1292 redes, todas con reacciones de la clase",len(nets)==1292 and all(r in RX for n in nets for r in n))
print("      tamaños",sorted(Counter(map(len,nets)).items()))
def m(z,a): return z[0]**a[0]*z[1]**a[1]*z[2]**a[2]
def campo(n,k,u,d,z): return [u[i]-d[i]*z[i]+sum(kk*m(z,a)*(b[i]-a[i]) for kk,(a,b) in zip(k,n)) for i in range(3)]
mal=0; iguales=0
for a,n in zip(AT,nets):
    w={x:[F(v) for v in a["testigo"][x]] for x in "ykud"}; x=[F(1)]*3
    iguales+= 1 in w["y"]
    bien=len(w["k"])==len(n) and w["y"]!=x and min(w["y"]+w["k"]+w["u"]+w["d"])>0
    if not(bien and campo(n,w["k"],w["u"],w["d"],x)==[0]*3 and campo(n,w["k"],w["u"],w["d"],w["y"])==[0]*3): mal+=1
dice(f"exacto: dos estados estacionarios en cada átomo ({iguales} con alguna concentración igual)",mal==0)
def jac(n,k,d,z):
    J=[[-d[i] if i==j else F(0) for j in range(3)] for i in range(3)]
    for kk,(a,b) in zip(k,n):
        for j in range(3):
            if a[j]:
                for i in range(3): J[i][j]+=kk*m(z,a)*a[j]/z[j]*(b[i]-a[i])
    return J
def det(J): return J[0][0]*(J[1][1]*J[2][2]-J[1][2]*J[2][1])-J[0][1]*(J[1][0]*J[2][2]-J[1][2]*J[2][0])+J[0][2]*(J[1][0]*J[2][1]-J[1][1]*J[2][0])
def hur(J):
    a1=-(J[0][0]+J[1][1]+J[2][2]); a2=sum(J[i][i]*J[j][j]-J[i][j]*J[j][i] for i,j in ((0,1),(0,2),(1,2))); return a1>0 and -det(J)>0 and a1*a2>-det(J)
ND={b["id"]:b for b in json.load(open("catalog/nodegenerados.json"))}; mal=0
for a,n in zip(AT,nets):
    b=ND.get(a["id"]) or a["testigo"]; w={x:[F(v) for v in b[x]] for x in "ykud"}; x=[F(1)]*3
    mal+= min(w["y"]+w["k"]+w["u"]+w["d"])<=0 or w["y"]==x or any(campo(n,w["k"],w["u"],w["d"],x)+campo(n,w["k"],w["u"],w["d"],w["y"])) or 0 in (det(jac(n,w["k"],w["d"],x)),det(jac(n,w["k"],w["d"],w["y"])))
dice(f"exacto: cada átomo tiene un testigo con jacobiano invertible en los dos estados ({len(ND)} usan un segundo testigo)",mal==0)
BI=json.load(open("catalog/biestables.json")); mal=0
for b in BI:
    n=nets[b["id"]-1]; w={x:[F(v) for v in b[x]] for x in "ykud"}; x=[F(1)]*3
    mal+= b["red"]!=AT[b["id"]-1]["red"] or min(w["y"]+w["k"]+w["u"]+w["d"])<=0 or w["y"]==x or any(campo(n,w["k"],w["u"],w["d"],x)+campo(n,w["k"],w["u"],w["d"],w["y"])) or not hur(jac(n,w["k"],w["d"],x)) or not hur(jac(n,w["k"],w["d"],w["y"]))
dice(f"exacto: {len(BI)} átomos biestables, con dos estados estables (Routh-Hurwitz)",mal==0)
P=list(itertools.permutations(range(3))); pc=lambda c,s:tuple(c[s[i]] for i in range(3))
IM=set(); rep=0
for n in nets:
    o={frozenset((pc(a,s),pc(b,s)) for a,b in n) for s in P}
    rep+=bool(o&IM); IM|=o
dice(f"no hay dos átomos equivalentes; {len(IM)} con permutaciones",rep==0)
dice("ningún átomo contiene a otro",not any(frozenset(q) in IM for n in nets for t in range(1,len(n)) for q in itertools.combinations(n,t)))
usa2=sum(any(all(a[i]==b[i]==0 for a,b in n) for i in range(3)) for n in nets)
dice(f"{usa2} átomos usan solo dos especies",usa2==16)
rev=lambda n:frozenset(frozenset(r) for r in n)
G={rev(n) for n in IM}; M=[g for g in G if not any(h<g for h in G if len(h)<len(g))]
cl={min(tuple(sorted(tuple(sorted((pc(a,s),pc(b,s)))) for a,b in map(tuple,g))) for s in P) for g in M}; t=Counter(map(len,cl))
dice(f"redes reversibles mínimas, segundo conteo: {len(cl)}, por tamaño {sorted(t.items())}",sorted(t.items())==[(2,26),(3,283),(4,95)])
# --- el archivo de Lean dice lo mismo
T=open("lean/CSTR3/Table.lean").read(); T=T[T.index("def rx "):T.index("def srcs")]
LR=[((a,b,c),(d,e,f)) for a,b,c,d,e,f in [tuple(map(int,x)) for x in re.findall(r"\(\((\d),(\d),(\d)\),\((\d),(\d),(\d)\)\)",T)]]
dice("la tabla de Lean es la misma clase",len(LR)==84 and set(LR)==set(RX))
L=open("lean/CSTR3/AtomData.lean").read(); v=int(re.search(r"def atomsP : ℕ := (0x[0-9a-f]+)",L)[1],16)
dice("los átomos de Lean son los del catálogo",[{LR[r] for r in range(84) if v>>(84*q+r)&1} for q in range(1292)]==[set(n) for n in nets] and v>>(84*1292)==0)
# --- pesos: desigualdad en puntos racionales al azar
D=json.load(open("catalog/pesos.json")); mal=0; pts=0
for w in D["pesos"]:
    R=D["estratos"][w["region"]]; c=[compile(s.replace("^","**"),"","eval") for s in w["w"]]
    for _ in range(3):
        X=[1+F(random.randint(1,60),random.choice([1,2,5,20,90])) for _ in range(3)]
        l=[X[0]**R[0][i]*X[1]**R[1][i]*X[2]**R[2][i] for i in range(3)]; s=[(x>1)-(x<1) for x in l]
        W=[eval(k,{"p":X[0],"q":X[1],"r":X[2]}) for k in c]; pts+=1
        if min(W)<0 or not any(s[i] and W[2*i]+W[2*i+1]>0 for i in range(3)): mal+=1
        for r in w["S"]:
            a,b=LR[r]; t=m(l,a)
            if sum(s[i]*(b[i]-a[i])*(W[2*i]*(t-1)+W[2*i+1]*(t-l[i])) for i in range(3))>0: mal+=1
dice(f"muestra exacta: {len(D['pesos'])} pesos en {pts} puntos racionales",mal==0)
# --- cobertura: redes al azar sin átomo, llenadas hasta que no cabe nada más
IL=[frozenset(LR.index(r) for r in n) for n in IM]; por=[[n for n in IL if r in n] for r in range(84)]
S=[[] for _ in D["estratos"]]
for w in D["pesos"]: S[w["region"]].append(set(w["S"]))
mal=0; tam=Counter(); maxi=[]
for _ in range(400):
    N=set()
    for r in random.sample(range(84),84):
        if not any(n<=N|{r} for n in por[r]): N.add(r)
    tam[len(N)]+=1; maxi.append(N)
    mal+=sum(not any(N<=s for s in ss) for ss in S)
dice(f"muestra: 400 redes maximales sin átomo ({min(tam)} a {max(tam)} reacciones) caben en un peso de cada uno de los {len(S)} estratos",mal==0)
# --- fuera del método: Newton desde muchos puntos en redes sin átomo
def newton(n,k,u,d,Z):
    A=np.array([a for a,b in n],float);B=np.array([b for a,b in n],float)-A
    for _ in range(60):
        M=np.prod(Z[:,None,:]**A[None],axis=2)*k; f=u-d*Z+M@B
        J=np.einsum('zr,ri,zrj->zij',M,B,A[None]/Z[:,None,:])-np.diag(d)[None]
        try: s=np.linalg.solve(J,-f[...,None])[...,0]
        except np.linalg.LinAlgError: # una matriz singular no debe estropear los demás arranques
            s=np.zeros_like(Z)
            for q in range(len(Z)):
                try: s[q]=np.linalg.solve(J[q],-f[q])
                except np.linalg.LinAlgError: s[q]=rng.uniform(-.1,.1,3)*Z[q]
        s=np.clip(s,-.5*Z,2*Z); Z=Z+s
    M=np.prod(Z[:,None,:]**A[None],axis=2)*k; f=u-d*Z+M@B
    g=np.abs(f).max(1)<1e-9*(1+np.abs(M).max(1)+(d*Z).max(1)); return Z[g]
def distintos(Z):
    o=[]
    for z in Z:
        if all(np.abs(np.log(z/w)).max()>1e-4 for w in o): o.append(z)
    return o
np.seterr(all="ignore"); dos=0; prob=0
for N in maxi[:200]:
    n=[LR[r] for r in N]
    if rng.random()<.5: n=random.sample(n,random.randint(3,len(n)))
    for _ in range(3):
        k=10**rng.uniform(-2,2,len(n));u=10**rng.uniform(-2,2,3);d=10**rng.uniform(-2,2,3)
        prob+=1; dos+=len(distintos(newton(n,k,u,d,10**rng.uniform(-3,3,(40,3)))))>1
dice(f"muestra numérica: {prob} reactores sin átomo, ninguno con dos estados",dos==0)
c=0
for a,n in zip(AT[::13],nets[::13]):
    w={x:np.array([float(F(v)) for v in a["testigo"][x]]) for x in "ykud"}
    c+=len(distintos(newton(n,w["k"],w["u"],w["d"],np.vstack([10**rng.uniform(-3,3,(40,3)),np.ones((1,3))*1.01,w["y"][None]*1.01]))))>=2
dice(f"control del detector: ve los dos estados en {c} de {len(nets[::13])} átomos",c==len(nets[::13]))
print("RESULTADO:","todo correcto" if ok else "HAY FALLAS"); sys.exit(not ok)

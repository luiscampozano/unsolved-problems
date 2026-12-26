#!/usr/bin/env python3
"""Pasa a Lean los certificados de catalog/conos.jsonl (átomos no biestables). Uso: python3 scripts/lean_conos.py [certificados.jsonl [carpeta]] [-v]   (unos 2 minutos)
Escribe lean/CSTR3/Cnn_mm.lean: para cada cono abierto, los signos de los factores y, por red, el árbol de casos con las identidades que
comprueba lean/CSTR3/Leaf.lean. Antes de escribir repite aquí las mismas cuentas de grados y normas para elegir el tamaño del empaquetado."""
import sys,json,os,glob,itertools
ARG,sys.argv=sys.argv,sys.argv[:1]   # verifica_conos lee sys.argv al cargarse
from verifica_conos import *
from verifica_conos import EST as ES
def cod(items): return sum(((1 if c>0 else 0)+2*abs(c)+(e[0]<<113)+(e[1]<<118)+(e[2]<<123))<<(128*t) for t,(e,c) in enumerate(items))
def chk(items):
    assert items and all(0<abs(c)<2**112 and max(e)<32 for e,c in items) and len(items)<1000,('código',len(items),max((abs(c).bit_length(),max(e)) for e,c in items) if items else 0)
    return cod(items)
def its(f): return tuple(sorted((tuple(map(int,e))[:3],int(c)) for e,c in f.to_dict().items()))
def neg(it): return tuple((e,-c) for e,c in it)
FF={}
def fac(f):
    k=str(f)
    if k not in FF:
        c,fs=f.factor(); FF[k]=(int(c),[(its(g),m) for g,m in fs])
    return FF[k]
class T3:   # cotas de norma y grados, como P3 de Lean
    __slots__=("M","d")
    def __init__(s,M,d): s.M=M; s.d=d
    def __add__(s,o): return T3(s.M+o.M,tuple(map(max,s.d,o.d)))
    def __mul__(s,o): return T3(s.M*o.M,tuple(x+y for x,y in zip(s.d,o.d)))
Z0=T3(0,(0,0,0)); con=lambda z:T3(abs(z),(0,0,0))
def tl(items):
    o=Z0
    for e,c in items: o=o+T3(abs(c),e)
    return o
def suma(xs):
    o=Z0
    for x in xs: o=o+x
    return o
class Chunk:
    def __init__(s,k): s.k=k; s.G=[]; s.ix={}; s.nets=[]; s.nn=1
    def glob(s,it):
        if it not in s.ix: s.ix[it]=len(s.G); s.G.append(it); assert len(s.G)<2048
        return s.ix[it]
    def ve(s,t):
        assert t.M<2**127; s.nn=max(s.nn,max(t.d)+1)
class Hoja:
    def __init__(s,ch,hip,ders,sg):   # hip: [(f,q)] raíz primero; ders: [(f,q,pr)]
        s.ch=ch; s.k=ch.k; s.hip=hip; s.ders=ders; s.loc=[]; s.li={}; s.tl=[]
    def local(s,key,txt,items,cuad=False):
        if key not in s.li: s.li[key]=len(s.loc); s.loc.append(txt); t=tl(items); s.tl.append(t*t if cuad else t)
        return 2048+s.li[key]
    def factor(s,it,q=None):
        """índice del factor it orientado a >=0 y su signo"""
        d=sg_directo(it,s.k)
        if d: return s.ch.glob(it if d>0 else neg(it)),d
        n=len(s.hip)
        for p,(f,q) in enumerate(s.hip):
            if f==it: return s.local(("h",p),f".hyp {n-1-p}",it),q
        for f,q,pr in s.ders:
            if f==it:
                h,*Ms=corta(pr,f,q,s.hip,s.k); o=it if q>0 else neg(it); X=lambda j:tl([(e,c) for e,c in j]); 
                A=X([(tuple(e),c) for e,c in h])*s.tq(o); hy=[(n-1-p,M,s.hip[p][0]) for p,M in enumerate(Ms) if M]
                for _,M,g in hy: A=A+X([(tuple(e),c) for e,c in M])*s.tq(g)
                assert A.M<2**127
                enc=lambda j:chk([(tuple(e),c) for e,c in j])
                return s.local(("d",it),f".der ⟨{enco(o)}, {hex(enc(h))}, {A.d[0]+1}, {A.d[1]+1}, [{', '.join(f'({i}, {hex(enc(M))})' for i,M,_ in hy)}]⟩",it),q
        return None
    def tq(s,it):
        R=ES[s.k]; xs=[tuple(sum(R[h][i]*e[i] for i in range(3)) for h in range(3)) for e,c in it]; mn=[min(x[h] for x in xs) for h in range(3)]; o=Z0
        for x,(e,c) in zip(xs,it): d=tuple(x[h]-mn[h] for h in range(3)); o=o+T3(abs(c)*2**sum(d),d)
        return o
    def fp(s,f):
        """(código, signo, cota) de f = signo * producto de factores >= 0"""
        if f==0: return 0,0,con(0)
        c,fs=fac(f); g=1 if c>0 else -1; ix=[]
        for it,m in fs:
            r=s.factor(it)
            if r is None:
                assert m%2==0,"factor sin signo"; ix+=[s.local(("s",it),f".sq {enco(it)}",it,True)]*(m//2)
            else: ix+=[r[0]]*m; g*=r[1]**m
        assert abs(c)<2**40 and len(ix)<=40; t=con(1)
        for i in reversed(ix): t=(tl(s.ch.G[i]) if i<2048 else s.tl[i-2048])*t
        return abs(c)+sum((i+1)<<(40+12*j) for j,i in enumerate(ix)),g,con(abs(c))*t
def vale(h,Ms,f,q,hip,k):
    if not h: return False
    o={e:q*c for e,c in por(h,pqr(f,k)).items()}
    for M,(t,qt) in zip(Ms,hip):
        for e,c in por(M,pqr(t,k)).items(): o[e]=o.get(e,0)-qt*c
    return min(o.values())>=0
def corta(pr,f,q,hip,k):
    """la misma identidad con enteros pequeños (se redondea y se vuelve a comprobar)"""
    h={tuple(e):c for e,c in pr[0]}; Ms=[{tuple(e):c for e,c in M} for M in pr[1]]; mx=max(c for d in [h]+Ms for c in d.values())
    for b in range(1,64):
        if 2**b>mx: break
        R=[{e:v for e,v in ((e,(c*2**b*2+mx)//(2*mx)) for e,c in d.items()) if v} for d in [h]+Ms]
        if vale(R[0],R[1:],f,q,hip,k): return [list(d.items()) for d in R]
    return [list(d.items()) for d in [h]+Ms]
def enco(it): return hex(chk(it))
def hoja(ch,da,C,hip,ders,sv):
    m,H0,J,_=da; k=ch.k; s=Hoja(ch,hip,ders,sv); sg=[1]*m+list(sv)*2; H=[[x*sg[t] for x in r] for t,r in enumerate(H0)]
    al=[det([H[b] for b in C if b!=a])*(-1)**t for t,a in enumerate(C)]; ga=cte(0)
    for x in al: ga=ga.gcd(x)
    for div in (ga,cte(1)):
        try: return hoja1(ch,s,da,H,C,[x if x==0 else x//div for x in al],sv)
        except (AssertionError,ZeroDivisionError) as e: err=e
        s=Hoja(ch,hip,ders,sv)
    raise err
def exq(a,b):
    q=a//b; assert q*b==a,"no divide"; return q
def hoja1(ch,s,da,H,C,al,sv):
    m,_,J,_=da; f=[s.fp(x) for x in al]; P=[(a,x,c,t) for a,x,(c,g,t) in zip(C,al,f) if g>0]; N=[(a,-x,c,t) for a,x,(c,g,t) in zip(C,al,f) if g<0]; Z=[(a,cte(0),0,con(0)) for a,x in zip(C,al) if x==0]
    if len(P)>len(N): P,N=N,P
    tH=[[tl(its(x)) if x!=0 else Z0 for x in r] for r in H]
    # la cota de Lean para las filas A y B es la de sus términos: igual, porque no hay cancelación entre ellos
    if not P or not N:
        I=P or N; J_=[]; rays=[]
    else:
        I,J_=(P+Z,N) if (len(P)+len(Z))*len(N)<len(P)*(len(N)+len(Z)) else (P,N+Z); rays=[(i,j) for i in I for j in J_]
    row=lambda L,a:suma(t*tH[x][a] for x,_,_,t in L)
    for a in range(m): ch.ve(row(I,a)+row(J_,a))
    ij=[];mu=[];gg=[];cub=[]; tm=[];tg=[];vec=[]
    for (i,ai,_,_),(j,aj,_,_) in rays:
        M=[H[a] for a in C if a not in (i,j)]; g=[det([r[:c]+r[c+1:] for r in M])*(-1)**c for c in range(m)]; h=cte(0)
        for x in g: h=h.gcd(x)
        g=[x if x==0 else x//h for x in g]; hj=sum((x*y for x,y in zip(H[j],g)),cte(0)); hi=sum((x*y for x,y in zip(H[i],g)),cte(0))
        q=exq(ai,hj) if hj!=0 else exq(aj,hi)
        if hj==0: assert ai==0
        else: assert hi*q==aj
        c,sg_,t=s.fp(q)
        if sg_<0: g=[-x for x in g]
        ij.append((i,j)); mu.append(c); tm.append(t); vec.append(g); gg+=[0 if x==0 else chk(its(x)) for x in g]; tg.append([Z0 if x==0 else tl(its(x)) for x in g])
    R=len(rays)
    if R:
        tI=[row(I,a) for a in range(m)]
        for r in range(m):
            for a in range(m):
                for b in range(a+1):
                    q=lambda a,b:(tI[a] if r==b else Z0)+suma((tm[p]*tg[p][r])*(tH[ij[p][0]][a]*tH[ij[p][1]][b]) for p in range(R))
                    ch.ve(q(a,b)+q(b,a))
        tJ=[[[[cotaJ(da[3][a],x,i,j) for a in range(m)] for j in range(3)] for i in range(3)] for x in range(2)]
        tN=[[[[suma(tJ[x][i][j][a]*tg[p][a] for a in range(m)) for j in range(3)] for i in range(3)] for p in range(R)] for x in range(2)]
        X=[cte(0)]*m
        for p in range(R): X=[u+v*Mg[p] for u,v in zip(X,vec[p])]
        F=cte(0)
        for w in range(2): F=F+det([[sum((c*x for c,x in zip(J[w][i][j],X)),cte(0)) for j in range(3)] for i in range(3)])
        co={}
        for e,c in F.to_dict().items(): e=tuple(map(int,e)); co.setdefault(e[3:],{})[e[:3]+(0,)*NM]=int(c)
        si=sv[0]*sv[1]*sv[2]
        def D(x,p,q,r_):
            o=Z0; A,B,C_=tN[x][p][0],tN[x][q][1],tN[x][r_][2]
            for j in range(3): o=o+A[j]*(B[(j+1)%3]*C_[(j+2)%3]+B[(j+2)%3]*C_[(j+1)%3])
            return o
        for s_ in range(R):
            for q in range(s_+1):
                for p in range(q+1):
                    e=[0]*NM
                    for z in (p,q,s_): e[z]+=1
                    mult={3:1,2:2,1:6}[len({p,q,s_})]; f_=Q_.from_dict(co.get(tuple(e),{}))*(si*mult); c,g_,t=s.fp(f_); assert g_>=0,"coeficiente negativo"; cub.append(c)
                    ch.ve(t+suma(D(x,*o) for x in range(2) for o in itertools.permutations((p,q,s_))))
    L=lambda x:"["+", ".join(x)+"]"
    return f".leaf {L(s.loc)} ⟨{L(f'({a}, {hex(c)})' for a,_,c,_ in I)}, {L(f'({a}, {hex(c)})' for a,_,c,_ in J_)}, {R}, {L(f'({a}, {b})' for a,b in ij)}, {L(hex(x) for x in mu)}, {L(hex(x) for x in gg)}, {L(hex(x) for x in cub)}⟩"
def cotaJ(r,x,i,j):
    a=RX[r][0]; z=D[r][i]; low=list(a); low[j]=max(low[j]-1,0); m0=(0,0,0) if x==0 else tuple(low); u=list(m0); u[i]+=1
    o=T3(abs(z*a[j]),tuple(u))+T3(abs(z*a[j]),m0)
    return o+((T3(abs(z),a)+con(z)) if i==j else Z0)
def arbol(hs,pro=0):
    if len(hs)==1 and len(hs[0][0])==pro: return hs[0][1]
    f=hs[0][0][pro][0]; a,b=[[h for h in hs if h[0][pro][1]==q] for q in (1,-1)]
    return f".node {enco(f)} ({arbol(a,pro+1)}) ({arbol(b,pro+1)})"
def signos(k): return [1 if max(ES[k][h][i] for h in range(3))>0 else -1 for i in range(3)]
def red(ch,n,hs):
    da=datos(tuple(n))+(n,); sv=signos(ch.k); tf=lambda it:tuple((tuple(e),c) for e,c in it); o=[]
    for z,C,asu,der in hs:
        hip=[(tf(f),q) for f,q in asu]; o.append((hip,hoja(ch,da,tuple(C),hip,[(tf(f),q,pr) for f,q,pr in der],sv)))
    ch.nets.append((n,arbol(o)))
def modulo(ch,nom):
    L=lambda x:"["+", ".join(map(str,x))+"]"; R=L(ES[ch.k][h][i] for h in range(3) for i in range(3))
    t=f"import CSTR3.ConeChk\n\n/-! # Certificates of non-bistability in the open cone {ch.k} (generated by scripts/lean_conos.py) -/\n\nset_option maxRecDepth 1000000\n\nnamespace CSTR3.{nom}\nopen KB\n\n"
    t+="def G : List ℕ := ["+",\n  ".join(enco(g) for g in ch.G)+"]\n"
    for i,(n,a) in enumerate(ch.nets): t+=f"def n{i} : NetD := ⟨{L(n)},\n  {a}⟩\n"
    t+=f"def nets : List NetD := {L('n%d'%i for i in range(len(ch.nets)))}\ndef Ms : List ℕ := {L(hex(sum(1<<r for r in n)) for n,_ in ch.nets)}\n\ntheorem ok : chkCh {R} {L(signos(ch.k))} {ch.nn} G nets = true := by decide +kernel\ntheorem ms : nets.map (fun x => netM x.rl) = Ms := by decide +kernel\n\nend CSTR3.{nom}\n"
    return t
def region(a):
    k,v,dest=a; j=0; ch=Chunk(k); o=[]
    def cierra():
        nonlocal ch,j
        nom=f"C{k:02d}_{j:02d}"; t=modulo(ch,nom); open(f"{dest}/{nom}.lean","w").write(t); o.append((nom,len(ch.nets),len(ch.G),ch.nn,len(t)//1024)); ch=Chunk(k); j+=1
    for n,hs in v:
        red(ch,n,hs)
        if len(ch.nets)>=12 or sum(len(a) for _,a in ch.nets)>50000: cierra()
    if ch.nets: cierra()
    return o
if __name__=="__main__":
    from multiprocessing import Pool
    ver="-v" in ARG; ARG=[x for x in ARG if x!="-v"]; dest=ARG[2] if len(ARG)>2 else "lean/CSTR3"; todo={}
    for l in open(ARG[1] if len(ARG)>1 else "catalog/conos.jsonl"):
        i,ce=json.loads(l)
        if len(ARG)<2 and i in (110,119,120,121): continue   # átomos con una especie inerte: Atom113.lean
        for n,k,hs in ce: todo.setdefault(k,{}).setdefault(tuple(sorted(n)),(n,hs))
    for f in glob.glob(dest+"/C[0-9][0-9]_*.lean"): os.remove(f)
    with Pool(4) as P: R=P.map(region,[(k,[todo[k][x] for x in sorted(todo[k])],dest) for k in sorted(todo,key=lambda k:-len(todo[k]))],chunksize=1)
    R=sorted(x for r in R for x in r)
    if ver:
        for x in R: print(*x)
    print("archivos:",len(R),"| redes:",sum(x[1] for x in R),"| factores como mucho:",max(x[2] for x in R),"| KB:",sum(x[4] for x in R))

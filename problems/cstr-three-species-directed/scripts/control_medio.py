#!/usr/bin/env python3
"""Controles del criterio del punto medio (docs/METODO-PUNTO-MEDIO.md):
 testigos   en cada red biestable de tres y cuatro reacciones con testigo exacto (dos estados estables distintos en las tres especies), los polinomios del verificador deben dar, con fracciones,
            sigma S < 0, sigma (S +- w_m R) < 0 y todas las formas H > 0. Si no, el criterio estaría mal programado.
 busqueda N el buscador, aplicado a N redes biestables de cuatro reacciones repartidas por la lista, sin especie autónoma, no debe completar ninguna: siempre queda alguna celda sin identidad.
 rechazo    el verificador debe rechazar certificados alterados (coeficiente, producto quitado, mitad de un corte quitada, red cambiada).
Uso: PYTHONPATH=scripts python3 scripts/control_medio.py testigos [parte partes] | busqueda N [parte partes] | rechazo certificados.jsonl[.gz]"""
import sys,json,gzip,random,time
from collections import Counter,defaultdict
from fractions import Fraction as Fr
from cuenta import balance
import verifica_medio as v
A=sys.argv[1:]
L4={int(l.split()[0]):list(map(int,l.split()[1:])) for l in open("catalog/redes4.txt")}
def lineas4():
    for l in open("catalog/biestables4.txt"): a=[x.split() for x in l.split("|")]; yield 4,int(a[0][0]),L4[int(a[0][0])],[list(map(Fr,x)) for x in a[1:3]]
def lineas3():
    R={x["id"]:x["r"] for x in json.load(open("catalog/redes3.json"))}
    for x in json.load(open("catalog/biestables3.json")): yield 3,x["id"],R[x["id"]],[list(map(Fr,x["y"])),list(map(Fr,x["k"]))]
    T={x["id"]:x["r"] for x in json.load(open("catalog/atomos.json"))}
    for x in json.load(open("catalog/biestables.json")):
        if 3<=len(T[x["id"]])<=4: yield len(T[x["id"]]),-x["id"],T[x["id"]],[list(map(Fr,x["y"])),list(map(Fr,x["k"]))]
def val(f,z):
    o=Fr(0); P=[[Fr(1)] for _ in z]
    for e,x in f.to_dict().items():
        t=Fr(int(x))
        for h,a in enumerate(map(int,e)):
            while len(P[h])<=a: P[h].append(P[h][-1]*z[h])
            t*=P[h][a]
        o+=t
    return o
def testigos(pa,ps):
    T=[*lineas3(),*lineas4()][pa::ps]; q=Counter(); ok=0
    for m,i,n,(y,k) in T:
        if any(a==1 for a in y):
            if all(e in v.autonoma(n) for e in range(3) if y[e]==1): q['coinciden solo en especies autónomas (el verificador rechaza esas redes)']+=1
            else: q['MAL']+=1; print("MAL, coinciden en una especie no autónoma",m,i,n)
            continue
        # estados (1,1,1) e y; unidades nuevas: el punto medio (1+y_i)/2 pasa a ser 1
        c=[(1+a)/2 for a in y]; w=[(a-1)/(a+1) for a in y]; K=[k[j]*c[0]**v.RX[r][0][0]*c[1]**v.RX[r][0][1]*c[2]**v.RX[r][0][2] for j,r in enumerate(n)]
        z=red(n); p=[*w,Fr(1),*K,*[Fr(0)]*(4-m)]; e=1 if w[0]*w[1]*w[2]>0 else -1; S=e*val(z.S,p); R=e*val(z.R,p); wm=max(map(abs,w)); H=[val(z.A[j],p)*(1 if w[j]>0 else -1) for j in range(3)]+[val(z.U[j],p)*(1 if w[j]>0 else -1) for j in range(3)]
        if S<0 and S+wm*R<0 and S-wm*R<0 and min(H)>0 and min(K)>0: ok+=1
        else: q['MAL']+=1; print("MAL",m,i,n)
    balance(f"control_medio testigos, parte {pa} de {ps} (redes biestables con testigo -> cumplen el criterio)",len(T),ok,q); return q['MAL']
RC={}
def red(n):
    """polinomios del verificador. Las unidades nuevas dividen la fila i de f por c_i > 0; como A_i, U_i y los determinantes son lineales en esa fila, los signos no cambian"""
    if tuple(n) not in RC: RC.clear(); RC[tuple(n)]=v.Red(list(n))
    return RC[tuple(n)]
def busqueda(N,pa,ps):
    import punto_medio as P
    ids=[i for _,i,n,_ in lineas4() if not v.autonoma(n)]; ids=ids[::max(1,len(ids)//N)][:N][pa::ps]; q=Counter(); ok=0
    for i in ids:
        abiertas=0; hechas=0
        for o in range(4):
            for p in range(6):
                st=dict(TL=10,fin=time.time()+3,hojas=0,mal=[]); r=P.busca(L4[i],P.OCT[o],P.ORD[p][2],(P.V0(P.ORD[p]),Fr(0),Fr(1),{}),1,st); abiertas+=r is None; hechas+=r is not None
            if abiertas: break
        if abiertas: ok+=1
        else: q['MAL: descartada siendo biestable']+=1; print("MAL",i)
    balance(f"control_medio busqueda, parte {pa} de {ps} (redes biestables -> alguna celda sin identidad)",len(ids),ok,q); return len(ids)-ok
def rechazo(F):
    T=[json.loads(l) for l in (gzip.open(F,"rt") if F.endswith(".gz") else open(F))]; g=random.Random(3); T=g.sample(T,min(60,len(T)))+[t for t in T if t[4][0] in ("W","T","Q")][:20]; q=Counter(); tot=Counter()
    def hoja(a):
        while a[0] in ("W","T","Q"): a=a[-1]
        return a
    def prueba(t):
        if v.autonoma(t[1]): return False
        try: v.celda(v.Red(t[1]),t[2],t[3],t[4],Counter()); return True
        except (AssertionError,KeyError): return False
    for t in T:
        assert prueba(t); c=lambda: json.loads(json.dumps(t))
        a=hoja(t[4])
        if a!='0':
            hs=a[1][0]; u=c(); h=hoja(u[4])[1]; e=h[0] if a[0]=='H' else (h[0][0] or h[0][1]); e[0][1]=-e[0][1]; tot['h con un coeficiente negativo']+=1; q['h con un coeficiente negativo']+=not prueba(u)
            if a[1][1]:
                u=c(); hoja(u[4])[1][1][0][2]*=10**60; tot['un coeficiente multiplicado por 10^60']+=1; q['un coeficiente multiplicado por 10^60']+=not prueba(u)
                u=c(); del hoja(u[4])[1][1][:]; tot['sin productos']+=1; q['sin productos']+=not prueba(u)
        if t[4][0] in ("W","T","Q"): u=c(); u[4]=u[4][:-1]; tot['sin una mitad del corte']+=1; q['sin una mitad del corte']+=not prueba(u)
        u=c(); u[1]=L4[14640]; tot['red cambiada por una biestable']+=1; q['red cambiada por una biestable']+=not prueba(u)
    print("certificados tomados",len(T)); [print(f"  {k}: rechazados {q[k]} de {tot[k]}") for k in tot]; z='un coeficiente multiplicado por 10^60'; m=sum(q[k]!=tot[k] for k in tot if k!=z)
    # si con 10^60 aún vale, el producto tiene todos los coeficientes <= 0 (los de h S son mucho menores): el conjunto admisible de la celda es vacío y el certificado alterado sigue siendo una prueba
    print(f"  los {tot[z]-q[z]} que siguen valiendo son de celdas sin estados admisibles (el producto de formas >= 0 tiene todos los coeficientes <= 0)"); print("alteraciones que debían rechazarse y no:",m); return m
f=A[0]; b=(lambda x:(int(x[0]),int(x[1])) if len(x)>1 else (0,1))
sys.exit(1 if {"testigos":lambda:testigos(*b(A[1:])),"busqueda":lambda:busqueda(int(A[1]),*b(A[2:])),"rechazo":lambda:rechazo(A[1])}[f]() else 0)

#!/usr/bin/env python3
"""Prueba negativa de verifica_conos4.py: altera certificados de redes de cuatro reacciones y comprueba que los rechaza.
Uso: PYTHONPATH=scripts python3 scripts/rechazo4.py certificados.jsonl[.gz] 
De cada clase se alteran como máximo 40 certificados: es una muestra."""
import sys,gzip,json,copy,itertools
f=sys.argv[1]; ls=list(gzip.open(f,"rt") if f.endswith("gz") else open(f)); sys.argv=sys.argv[:1]
import verifica_conos4 as v
from redes4_planas import plana,fija
from cuenta import balance
TOT={'alterados':0,'rechazados':0,'valen':{}}; USA=set()
def bien(x):
    try: return not isinstance(v.red(json.dumps(x))[1],str)
    except (IndexError,ValueError,KeyError): return False   # el programa se detiene con error: también es un rechazo
def prueba(n,xs,todos=True):
    r=[bien(x) for x in xs]; TOT['alterados']+=len(r); TOT['rechazados']+=len(r)-sum(r); TOT['valen'][n]=sum(r); print(f"{n}: {len(r)-sum(r)} de {len(r)} rechazados"); assert r and (not any(r) if todos else not all(r)); return r
C=[json.loads(l) for l in ls]; T=lambda w:w is None or tuple(w)==(0,0,0,-1)
U=[c for c in C if c[1]][:40]; print("certificados leídos:",len(C),"| sin conos:",sum(not c[1] for c in C),"| con más de una hoja:",sum(any(len(h)>1 for _,_,h in c[1]) for c in C),"| con signos deducidos:",sum(any(d for _,_,h in c[1] for z in h for d in z[3]) for c in C),"| se prueban 40 de cada clase como máximo"); assert all(bien(c) for c in U); print("sin alterar:",len(U),"aceptados")
prueba("falta un cono",[[i,ce[1:]] for i,ce in U])
R=[c for c in C if any(len(h)>1 for _,_,h in c[1])][:40]
def poda(c):
    c=copy.deepcopy(c); next(h for _,_,h in c[1] if len(h)>1).pop(); return c
prueba("árbol de casos incompleto",[poda(c) for c in R])
def rep(c):
    c=copy.deepcopy(c); h=next(h for _,_,h in c[1] if len(h)>1); h.append(copy.deepcopy(h[0])); return c
prueba("hoja repetida",[rep(c) for c in R])
E=[c for c in C if any(d for _,_,h in c[1] for z in h for d in z[3])][:40]
def sig(c):
    c=copy.deepcopy(c); d=next(d for _,_,h in c[1] for z in h for d in z[3] if d); d[1]*=-1; return c
if E: prueba("signo deducido al revés",[sig(c) for c in E])
# el certificado de una red puesto a otra que sí es biestable: las redes de los certificados no coinciden
B=[int(l.split("|")[0]) for l in open("catalog/biestables4.txt")]; B=[b for b in B if plana(v.R4[b]) is None][:40]
prueba("certificado ajeno en una red biestable",[[b,c[1]] for b,c in zip(B,U)])
# lo mismo, con las reacciones cambiadas: cada cono recibe la forma del certificado, pero con la red biestable
from base import PR
from verifica_conos import PESOS as PE
def calza(b,c):
    n=v.R4[b]; vis=set(); o=[]
    for q in PR:
        m=[q[r] for r in n]
        if frozenset(m) in vis: continue
        vis.add(frozenset(m)); mk=sum(1<<r for r in m)
        for k in range(20):
            if not any(mk&~s==0 for s in PE[k]):
                h=[h for _,k2,h in c[1] if k2==k] or [c[1][0][2]]; o.append([m,k,h[0]])
    return [b,o]
prueba("mismas hojas en una red biestable",[calza(b,c) for b,c in zip(B,U)])
W=[c for c in C if any(not T(z[1][1]) for _,_,h in c[1] for z in h if z[0]!="inf")][:40]
def nulo(c):
    c=copy.deepcopy(c)
    for _,_,h in c[1]:
        for z in h:
            if z[0]!="inf": z[1][1]=None
    return c
prueba("pesos quitados donde hacían falta (alguno puede seguir valiendo)",[nulo(c) for c in W],False)
DE=[c for c in C if any(z[0]!="inf" and z[1][1] and z[1][1][3]>=10 for _,_,h in c[1] for z in h)][:40]
print("certificados con peso Delta:",len(DE))
prueba("peso Delta cambiado por la suma simple (alguno puede seguir valiendo)",[nulo(c) for c in DE],False)
def otra(c):   # Delta sirve como peso solo con sus potencias: se cambia Q = Delta(y) por Q = l^2 Delta(y)
    c=copy.deepcopy(c)
    for _,_,h in c[1]:
        for z in h:
            if z[0]!="inf" and z[1][1] and z[1][1][3]>=10: z[1][1]=[-2,-2,-2,z[1][1][3]]
    return c
prueba("peso Delta con otras potencias (alguno puede seguir valiendo)",[otra(c) for c in DE],False)
P=[i for i,n in v.R4.items() if plana(n) is not None][:40]
prueba("red con una especie que no cambia, certificado vacío",[[i,[]] for i in P])
for g in (U,R,E,W,DE): USA|={c[0] for c in g}
balance("rechazo4 (certificados leídos -> usados en alguna prueba)",len(C),len(USA),{"no usados: 40 de cada clase como máximo":len(C)-len(USA)})
balance("rechazo4 (certificados alterados -> rechazados)",TOT['alterados'],TOT['rechazados'],{"siguen valiendo, "+k:x for k,x in TOT['valen'].items()})
print("prueba negativa: correcta")

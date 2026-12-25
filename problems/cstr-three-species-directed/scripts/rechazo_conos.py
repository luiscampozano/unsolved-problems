#!/usr/bin/env python3
"""Prueba negativa de verifica_conos.py: altera certificados a propósito y comprueba que los rechaza. Uso: python3 scripts/rechazo_conos.py (medio minuto)"""
import json,subprocess,copy,tempfile,os,sys
from concurrent.futures import ThreadPoolExecutor
ls=[json.loads(l) for l in open("catalog/conos.jsonl")]; i,ce=ls[40]; X=[("sin alterar",[i,ce],"catalog/atomos.json",True)]; At="catalog/atomos.json"
a=copy.deepcopy(ce); a.pop(0); X.append(("falta un cono",[i,a],At,False))
a=copy.deepcopy(ce); C=a[0][2][0][1]; C[-1]=next(x for x in range(len(a[0][0])+6) if x not in C); X.append(("otra desigualdad",[i,a],At,False))
X.append(("certificado ajeno en un átomo biestable",[json.load(open("catalog/biestables.json"))[20]["id"],ce],At,False))
q,c,x,y=next((q,c,x,y) for q,c in ls for x,r in enumerate(c) for y,h in enumerate(r[2]) if h[3])
a=copy.deepcopy(c); a[x][2][y][3][0][1]*=-1; X.append(("signo deducido al revés",[q,a],At,False))
a=copy.deepcopy(c); a[x][2].pop(); X.append(("árbol de casos incompleto",[q,a],At,False))
a=copy.deepcopy(c); a[x][2].append(copy.deepcopy(a[x][2][0])); X.append(("hoja repetida",[q,a],At,False))
X.append(("archivo sin certificados","",At,False))
X.append(("red de dos especies, certificado vacío",None,"catalog/redes3.json",False))
def corre(t):
    n,x,redes,bien=t
    if x is None:   # A -> 2A ; 2A -> 0 ; A+B -> 0 : biestable; con la especie C ausente las desigualdades de C son 0 > 0 y todo cono es "imposible"
        from itertools import product
        from verifica_conos import PR,PESOS; from redes3_planas import inerte
        R={r["id"]:r["r"] for r in json.load(open(redes))}; N=R[1]; ce=[]; vis=set()
        for p in PR:
            m=[p[r] for r in N]
            if frozenset(m) in vis: continue
            vis.add(frozenset(m)); e=inerte(m); k_=[k for k in range(20) if not any(sum(1<<r for r in m)&~S==0 for S in PESOS[k])]
            ce+=[[m,k,[["inf",[0,1,2,3+e],[],[]]]] for k in k_]
        x=[1,ce]
    with tempfile.NamedTemporaryFile("w",suffix=".jsonl",delete=False) as f: f.write(json.dumps(x)+"\n" if x else "")
    p=subprocess.run([sys.executable,"scripts/verifica_conos.py","1",f.name,redes],capture_output=True,text=True); os.unlink(f.name)
    return n,p.returncode==0,bien,p.stderr.strip().split("\n")[-1][:70]
argv,sys.argv=sys.argv,sys.argv[:1]
with ThreadPoolExecutor(3) as P: R=list(P.map(corre,X))
for n,ok,b,m in R: print(("aceptado " if ok else "rechazado"),"|",n,"|",m)
assert all(ok==b for _,ok,b,_ in R); print("prueba negativa: correcta,",sum(not b for *_,b,_ in R),"alterados y rechazados")

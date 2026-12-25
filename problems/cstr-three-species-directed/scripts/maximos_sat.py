#!/usr/bin/env python3
"""Segundo método, exacto, para los tamaños máximos sin átomos. Escribe la pregunta "¿hay una red sin átomos con al menos T reacciones?"
como fórmula y la pasa a CaDiCaL. Uso: python3 scripts/maximos_sat.py ruta/a/cadical [segundos]
Debe dar: 48 sí, 49 no; en pares reversibles 15 sí, 16 no."""
import json,sys,subprocess,tempfile,os
from concurrent.futures import ThreadPoolExecutor
from base import *
AT=json.load(open("catalog/atomos.json")); IM=sorted({tuple(sorted(q[r] for r in a["r"])) for a in AT for q in PR})
par={r:min(r,IDX.get((b,a),r)) for r,(a,b) in enumerate(RX)}; PA=sorted(set(par.values()))
G={frozenset(par[r] for r in n) for n in IM}; G=[g for g in G if not any(h<g for h in G)]
def formula(vars_,C,T):
    v={x:i+1 for i,x in enumerate(vars_)}; n=len(v); cl=[[-v[r] for r in c] for c in C]; top=n; F=n-T
    # a lo sumo F ausentes: contador secuencial s[i][j] = entre los primeros i hay al menos j ausentes
    s={}
    for i in range(1,n+1):
        for j in range(1,F+2): top+=1; s[i,j]=top
    for i in range(1,n+1):
        cl.append([i,s[i,1]])
        for j in range(1,F+2):
            if i>1:
                cl.append([-s[i-1,j],s[i,j]])
                if j>1: cl.append([i,-s[i-1,j-1],s[i,j]])
        cl.append([-s[i,F+1]])
    return n,top,cl
def corre(t):
    nom,vars_,C,T=t; n,top,cl=formula(vars_,C,T)
    with tempfile.NamedTemporaryFile("w",suffix=".cnf",delete=False) as f: f.write(f"p cnf {top} {len(cl)}\n"+"".join(" ".join(map(str,c))+" 0\n" for c in cl))
    o=subprocess.run([sys.argv[1],"-q","-t",sys.argv[2] if len(sys.argv)>2 else "55",f.name],capture_output=True,text=True); os.unlink(f.name)
    if o.returncode==10:
        val={int(x) for l in o.stdout.split("\n") if l.startswith("v") for x in l[1:].split()}; N={x for i,x in enumerate(vars_) if i+1 in val}
        assert len(N)>=T and not any(set(c)<=N for c in C); return f"{nom}, {T} o más: SÍ (ejemplo comprobado, {len(N)})"
    return f"{nom}, {T} o más: "+("NO" if o.returncode==20 else "sin decidir")
with ThreadPoolExecutor(2) as ex:
    for r in ex.map(corre,[("pares",PA,G,15),("pares",PA,G,16),("reacciones",list(range(84)),IM,48),("reacciones",list(range(84)),IM,49)]): print(r,flush=True)

#!/usr/bin/env python3
"""Fase 1 (controles) y caso de concentraciones iguales. Solo combinatoria exacta.
1. 1863 redes de tres reversibles con tres especies: contener un átomo debe dar 1022 sí / 841 no, red por red.
2. Los átomos que caben en tres pares reversibles, contra los 394 del trabajo anterior.
3. Los átomos que usan solo dos especies deben ser los 16.
4. Concentraciones iguales: al borrar una especie de una red sin átomo no puede quedar un átomo de dos especies."""
import json,re,itertools
from base import *
AT=[tuple(a["r"]) for a in json.load(open("catalog/atomos.json"))]
ALL=sorted({t for a in AT for t in orbit(a)},key=lambda s:(len(s),sorted(s)))
BY=[[] for _ in range(84)]
for t in ALL: BY[min(t)].append(t)
def has(N): N=frozenset(N); return any(t<=N for r in N for t in BY[r])
print("átomos",len(AT),"imágenes",len(ALL)); assert all(canon(a)==a for a in AT)
assert not any(s<t for s in ALL for t in ALL if len(s)<len(t) and s<t); print("ninguno contiene a otro: sí")
# 1
C="../cstr-multistationarity/catalog/"
def cx(l): v=[0,0,0]; [v.__setitem__(i,v[i]+1) for i in l]; return tuple(v)
nets=json.load(open(C+"networks_r3_n3.json")); final=json.load(open(C+"final_classification.json"))
def dirs(net): return [IDX[p] for a,b in net["reactions"] for p in ((cx(a),cx(b)),(cx(b),cx(a)))]
mine=[has(dirs(n)) for n in nets]; print("1. redes",len(nets),"multiestacionarias",sum(mine),"no",len(nets)-sum(mine))
print("   formato de la clasificación final:",type(final).__name__,str(final)[:200])
# 2
def parse(s):
    out=[]
    for r in s.split(";"):
        a,b=r.split("→"); q=[]
        for t in (a,b):
            v=[0,0,0]
            for w in t.replace(" ","").split("+"):
                m=re.fullmatch(r"(\d*)([A-C])",w)
                if m: v["ABC".index(m[2])]+=int(m[1] or 1)
            q.append(tuple(v))
        out.append(tuple(q))
    return out
old=json.load(open(C+"atoms_complete.json")); O={canon([IDX[r] for r in parse(s)]) for s in old["atoms"]}
pairs=lambda s:len({frozenset(RX[r]) for r in s})
three=lambda s:any(c[2] for r in s for c in RX[r]) and any(c[1] for r in s for c in RX[r]) and any(c[0] for r in s for c in RX[r])
M3={a for a in AT if pairs(a)<=3}
print("2. anteriores",len(O),"| nuestros con a lo sumo 3 pares reversibles",len(M3),"| anteriores que no están",len(O-M3),"| nuestros que no estaban",len(M3-O))
for a in sorted(O-M3)[:5]: print("   solo anterior:"," ; ".join(map(rname,a)), "contiene átomo" if has(a) else "NO contiene")
for a in sorted(M3-O,key=len)[:5]: print("   solo nuestro:"," ; ".join(map(rname,a)))
# 3
two=[a for a in AT if not three(a)]; T16=set()
for l in open("../cstr-four-reactions-two-species/lean/CSTR/DirTables.lean"):
    if re.match(r"\* .*→",l): T16.add(canon([IDX[r] for r in parse(l.strip("* -/\n"))]))
print("3. de dos especies",len(two),"| átomos del trabajo anterior",len(T16),"| iguales:",set(two)==T16,"| con tres especies de verdad",len(AT)-len(two))
# 4
def drop(c,i): return tuple(0 if j==i else x for j,x in enumerate(c))
bad=0;tot=0
for i in range(3):
    lift={}
    for r,(a,b) in enumerate(RX): lift.setdefault((drop(a,i),drop(b,i)),[]).append(r)
    for t in {t for a in T16 for t in orbit(a)}:
        rr=[RX[r] for r in t]
        if any(c[i] for r in rr for c in r): continue
        for ch in itertools.product(*[lift[r] for r in rr]):
            tot+=1
            if not has(ch): bad+=1; print("   levantamiento sin átomo:"," ; ".join(map(rname,ch)))
print("4. levantamientos de los 16 átomos",tot,"| sin átomo dentro:",bad)
# embebidos
print("tamaños",{k:sum(len(a)==k for a in AT) for k in range(1,8)},"| de dos especies",{k:sum(len(a)==k for a in two) for k in range(1,8)})
# 5. noción E (quitar también especies): se borra una especie, se descartan reacciones triviales y de flujo
SETS=set(ALL)
def erase(s,i):
    out=set()
    for r in s:
        a,b=drop(RX[r][0],i),drop(RX[r][1],i)
        if a!=b and not isflow(a,b): out.add(IDX[(a,b)])
    return frozenset(out)
def embeds(a): # ¿al borrar una especie queda una red que contiene un átomo?
    return [i for i in range(3) if any(c[i] for r in a for c in RX[r]) and has(erase(a,i))]
E=[a for a in AT if three(a) and embeds(a)]; keep=[a for a in AT if a not in set(E)]
print("5. átomos R que incrustan uno más pequeño:",len(E),"| átomos E:",len(keep),{k:sum(len(a)==k for a in keep) for k in range(1,8)},"de tres especies",sum(three(a) for a in keep))
K3={a for a in keep if pairs(a)<=3}; print("   átomos E con a lo sumo 3 pares:",len(K3),"| iguales a los 394 anteriores:",K3==O,"| sobran",len(K3-O),"| faltan",len(O-K3))
# 6. red por red
F={}
for x in final:
    if x["family"]!="r2" and x["n"]==3 and len(x["reactions"])==3: F[canon(dirs(x))]=x["status"]
print("6. clasificación final anterior:",len(F),{s:list(F.values()).count(s) for s in set(F.values())},"| discrepancias red por red",sum((F.get(canon(dirs(n)))=="multistationary")!=m for n,m in zip(nets,mine)))
json.dump({"atomos_E":[list(a) for a in keep]},open("catalog/atomos_E.json","w"))

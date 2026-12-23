#!/usr/bin/env python3
"""Comprueba paper/main_v2_es.tex y main_v2.tex: teoremas citados, bibliografía, matriz igual a la v1,
paridad entre idiomas, frases prohibidas y número de páginas. No comprueba que la prosa sea cierta."""
import re, subprocess, sys
from pathlib import Path
R=Path(__file__).resolve().parent.parent; P=R/"paper"; mal=[]
src=(R/"lean/teoremas.txt").read_text()+(R/"ronda2/enunciados.txt").read_text()+(R/"scripts/verificar_paper.py").read_text()
src+="".join(f.read_text() for f in list((R/"lean").glob("SurpriseExam/*.lean"))+list((R/"isabelle").glob("*.thy")))
rutas=" ".join(str(f.relative_to(R.parent.parent)) for f in list(R.rglob("*"))+list((R.parent.parent/"journal").glob("*")) if ".lake" not in f.parts)
prohibido={"es":["cerramos el debate","resolvimos la paradoja","resolvemos la paradoja","definitivo","revolucionario"],"en":["closed the debate","close the debate","solved the paradox","we solve the paradox","definitive","revolutionary"]}
dat={}
for lang,f in (("es","main_v2_es"),("en","main_v2")):
    t=(P/f"{f}.tex").read_text(); cuerpo,bib=t.split(r"\begin{thebibliography}")
    cod={re.sub(r"\\allowbreak ?|\\","",x).strip() for x in re.findall(r"\\file\{((?:[^{}]|\{[^{}]*\})*)\}",cuerpo)}
    for c in cod:
        base=c.split(" ")[0]
        if not (re.search(r"(?<![\w'])"+re.escape(base)+r"(?![\w'])",src) or base in rutas): mal.append(f"{lang}: no existe {c}")
    cit={k.strip() for m in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]*)\}",cuerpo) for k in m.split(",")}; ent=re.findall(r"\\bibitem\{([^}]*)\}",bib)
    if cit!=set(ent) or len(ent)!=len(set(ent)): mal.append(f"{lang}: citas y bibliografía no coinciden: {cit^set(ent)}")
    if [e for e in ent if e]!=ent: mal.append("entrada vacía")
    fila=lambda s:[l.strip() for l in s.splitlines() if re.match(r"F\d-[\w-]+(\$\^\{\\dagger\}\$)? & F\d",l.strip())]
    v1=(P/("main_es.tex" if lang=="es" else "main.tex")).read_text()
    if fila(t)!=fila(v1) or len(fila(t))!=16: mal.append(f"{lang}: la matriz no es la de la v1")
    for x in prohibido[lang]:
        if x in t.lower(): mal.append(f"{lang}: frase prohibida: {x}")
    for x in (("pendiente","25548122") if lang=="es" else ("pending","25548122")):
        if x not in t: mal.append(f"{lang}: falta {x}")
    n=int(re.search(r"Pages:\s+(\d+)",subprocess.run(["pdfinfo",P/f"{f}.pdf"],capture_output=True,text=True).stdout)[1])
    if n>15: mal.append(f"{lang}: {n} páginas")
    dat[lang]=(cod,ent,re.findall(r"\\section\{|\\subsection\{",t),n)
a,b=dat["es"],dat["en"]
if a[0]!=b[0]: mal.append(f"códigos distintos entre idiomas: {sorted(a[0]^b[0])}")
if a[1]!=b[1]: mal.append("bibliografías distintas")
if a[2]!=b[2]: mal.append("secciones distintas")
print("FALLA:\n"+"\n".join(mal) if mal else f"OK paper v2: {len(a[0])} códigos, {len(a[1])} referencias, páginas {a[3]} y {b[3]}"); sys.exit(bool(mal))

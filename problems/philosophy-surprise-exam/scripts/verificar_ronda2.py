#!/usr/bin/env python3
"""Verifica ronda2/: compila cada archivo, revisa los axiomas de TODOS sus teoremas, prohíbe sorry y atajos,
y compara enunciados y definiciones con ronda2/enunciados.txt.
Uso: verificar_ronda2.py [--escribir] [--dir CARPETA] [--solo Archivo ...]"""
import argparse, difflib, re, subprocess, sys, tempfile
from pathlib import Path
RAIZ = Path(__file__).resolve().parent.parent
PERMITIDOS = {"propext", "Classical.choice", "Quot.sound"}
PROHIBIDO = re.compile(r"(?<![\w.])(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|skipKernelTC|run_cmd|run_elab|elab|macro|initialize)(?![\w])")
ap = argparse.ArgumentParser()
ap.add_argument("--escribir", action="store_true"); ap.add_argument("--dir", default=str(RAIZ / "ronda2")); ap.add_argument("--solo", nargs="*")
a = ap.parse_args()
def sin_comentarios(s):
    s = re.sub(r"/-.*?-/", lambda m: "\n" * m.group(0).count("\n"), s, flags=re.S)
    return re.sub(r"--[^\n]*", "", s)
def nombres(s):
    pila, out = [], []
    for l in s.splitlines():
        if m := re.match(r"\s*namespace\s+(\S+)", l): pila.append(("n", m[1]))
        elif re.match(r"\s*(noncomputable\s+)?section\b", l): pila.append(("s", ""))
        elif re.match(r"\s*end\b", l) and pila: pila.pop()
        elif m := re.match(r"\s*(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(theorem|lemma|def|abbrev|structure|inductive)\s+([^\s:({\[]+)", l):
            out.append((m[1], ".".join([x for k, x in pila if k == "n"] + [m[2]])))
    return out
errores, huella, total = [], [], 0
archivos = sorted(Path(a.dir).glob("*.lean"))
for f in archivos:
    if a.solo and f.stem not in a.solo: continue
    src = f.read_text(encoding="utf-8"); limpio = sin_comentarios(src)
    for i, l in enumerate(limpio.splitlines(), 1):
        if (m := PROHIBIDO.search(l)) and not l.lstrip().startswith("#print axioms"): errores.append(f"{f.name}:{i}: palabra prohibida: {m[1]}")
    ns = nombres(limpio); teos = [n for k, n in ns if k in ("theorem", "lemma")]
    extra = "\n".join([f'#eval IO.println "@@AX {n}"\n#print axioms {n}' for n in teos] +
                      [f'#eval IO.println "@@EN {n}"\n' + (f"#check @{n}" if n in teos else f"#print {n}") for _, n in ns])
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as t: t.write(src + "\n" + extra + "\n")
    r = subprocess.run(["lake", "env", "lean", t.name], cwd=RAIZ / "lean", capture_output=True, text=True); Path(t.name).unlink()
    sal = r.stdout.replace(t.name, f.name)
    if r.returncode: errores.append(f"{f.name}: no compila\n" + "\n".join(x for x in sal.splitlines() if "error" in x)[:800])
    bloques = {}
    for b in sal.split("@@")[1:]:
        cab, _, cuerpo = b.partition("\n"); bloques[cab.strip()] = re.sub(r"\n?\S+\.lean:\d+:\d+: \w+: ?", "\n", cuerpo).strip()
    for n in teos:
        b = bloques.get(f"AX {n}", ""); m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", b, re.S)
        if not m and "does not depend on any axioms" not in b: errores.append(f"{n}: sin informe de axiomas"); continue
        malos = ({x.strip() for x in m[1].split(",")} if m else set()) - PERMITIDOS
        if malos: errores.append(f"{n}: axiomas no permitidos: {sorted(malos)}")
        total += 1
    huella += [f"## {f.stem}"] + [re.sub(r"\s+", " ", f"{k} {n} :: " + bloques.get(f"EN {n}", "??")) for k, n in ns]
ref = Path(RAIZ / "ronda2" / "enunciados.txt")
if a.escribir: ref.write_text("\n".join(huella) + "\n", encoding="utf-8")
else:
    viejo = ref.read_text(encoding="utf-8").splitlines()
    if a.solo:
        g, act = [], None
        for l in viejo:
            if l.startswith("## "): act = l[3:]
            if act in a.solo: g.append(l)
        viejo = g
    dif = [l for l in difflib.unified_diff(viejo, huella, lineterm="", n=0) if l[:1] in "+-" and l[:3] not in ("+++", "---")]
    if dif: errores.append("enunciados o definiciones distintos de enunciados.txt:\n" + "\n".join(x[:300] for x in dif[:8]))
if errores: print("FALLA ronda2:\n" + "\n".join(errores)); sys.exit(1)
print(f"OK ronda2: {total} teoremas en {len([h for h in huella if h.startswith('## ')])} archivos; sin sorry, solo axiomas estándar; {len(huella)} líneas de huella")

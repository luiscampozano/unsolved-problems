"""Full check of the Lean development, split into chunks: builds every module imported by
lean/CSTR.lean (chunk k of N), then prints the axioms of every theorem in those modules and fails if
any theorem depends on anything beyond propext, Classical.choice and Quot.sound (sorryAx included).
Usage (from problems/cstr-multistationarity): check_all.py <k> <N>"""
import re, subprocess, sys
k, N = int(sys.argv[1]), int(sys.argv[2])
mods = re.findall(r"^import CSTR\.(\S+)", open("lean/CSTR.lean").read(), re.M)
mine = mods[k::N]
import os
if os.environ.get("MODS"): mine = [m for m in os.environ["MODS"].split() if m in mods][k::N]
OK = "[propext, Classical.choice, Quot.sound]"
bad, total = [], 0
for m in mine:
    import glob   # build the pieces of a split network one at a time (lemmas first) to bound memory
    parts = sorted(glob.glob(f"lean/CSTR/{m}_l*.lean"), key=lambda f: int(re.findall(r"_l(\d+)", f)[-1])) + \
            sorted(glob.glob(f"lean/CSTR/{m}_c*.lean"), key=lambda f: int(re.findall(r"_c(\d+)", f)[-1]))
    for f in parts: subprocess.run(["lake", "build", "CSTR." + f.split("/")[-1][:-5]], cwd="lean", capture_output=True)
    r = subprocess.run(["lake", "build", f"CSTR.{m}"], cwd="lean", capture_output=True, text=True)
    if r.returncode != 0:
        bad.append(f"{m}: BUILD FAILED\n" + r.stdout[-1500:] + r.stderr[-500:]); print(m, "BUILD FAILED", flush=True); continue
    src = open(f"lean/CSTR/{m}.lean").read()
    names, ns = [], []
    for line in src.splitlines():
        t = re.match(r"\s*namespace (\S+)", line)
        if t: ns.append(t.group(1)); continue
        if re.match(r"\s*end (\S+)", line) and ns: ns.pop(); continue
        t = re.match(r"\s*(?:private\s+)?theorem (\S+)", line)
        if t: names.append(".".join(ns + [t.group(1)]))
    if not names: print(m, "no theorems", flush=True); continue
    open("/tmp/ax_check.lean", "w").write(f"import CSTR.{m}\n" + "".join(f"#print axioms {n}\n" for n in names))
    r = subprocess.run(["lake", "env", "lean", "/tmp/ax_check.lean"], cwd="lean", capture_output=True, text=True)
    lines = [l for l in r.stdout.splitlines() if "depends on axioms" in l or "does not depend on any axioms" in l]
    total += len(names)
    off = [l for l in lines if "depends on axioms" in l and OK not in l]
    if r.returncode != 0 or len(lines) != len(names) or off:
        bad.append(f"{m}: axioms problem ({len(lines)}/{len(names)} printed)\n" + "\n".join(off[:5]) + r.stderr[-500:])
    print(m, len(names), "theorems", "OK" if not off and len(lines) == len(names) else "PROBLEM", flush=True)
print(f"chunk {k}/{N}: {len(mine)} modules, {total} theorems, {len(bad)} problems")
for b in bad: print("----\n" + b)
sys.exit(1 if bad else 0)

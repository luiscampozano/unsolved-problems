"""Split a one-network file made by lean_certs.py into small modules, so that Lean never holds a big
network in memory at once: <Base>_l<j> holds one cell lemma, <Base>_c<j> one case theorem (importing
the cell lemmas it uses), and <Base> imports the cases and holds the main theorem. Same namespace.
Usage: lean_split.py <generated.lean> <dir> <Base> [K]   (K: number of case modules; default one per case)"""
import re, sys
src, d, base = sys.argv[1], sys.argv[2], sys.argv[3]
text = open(src).read()
ns = re.search(r"^namespace (\S+)", text, re.M).group(1)
body = text.split(f"namespace {ns}\n", 1)[1].rsplit(f"end {ns}", 1)[0]
blocks = [b.strip() for b in re.split(r"\n(?=set_option maxHeartbeats|theorem atmostone_)", body) if b.strip()]
lemmas = [b for b in blocks if re.search(r"theorem (cell|chain)_", b)]
cases = [b for b in blocks if re.search(r"theorem case_", b)]
main = [b for b in blocks if b.startswith("theorem atmostone_")]
assert len(main) == 1 and len(lemmas) + len(cases) + 1 == len(blocks)
K = int(sys.argv[4]) if len(sys.argv) > 4 else len(cases)
lname = {re.search(r"theorem ((?:cell|chain)_\S+)", b).group(1): f"{base}_l{j + 1}" for j, b in enumerate(lemmas)}
wrap = lambda imports, parts: "\n".join(imports) + f"\n\nnamespace {ns}\n\n" + "\n\n".join(parts) + f"\n\nend {ns}\n"
refs = lambda txt, own=None: sorted({lname[m] for m in re.findall(r"\b((?:cell|chain)_\S+?)\s", txt) if m in lname and lname[m] != own})
for j, b in enumerate(lemmas):
    me = f"{base}_l{j + 1}"
    open(f"{d}/{me}.lean", "w").write(wrap(["import CSTR.Field"] + [f"import CSTR.{u}" for u in refs(b, me)], [b]))
for j in range(K):
    part = cases[j::K]
    used = sorted({u for p in part for u in refs(p)})
    open(f"{d}/{base}_c{j + 1}.lean", "w").write(wrap(["import CSTR.Field"] + [f"import CSTR.{u}" for u in used], part))
open(f"{d}/{base}.lean", "w").write(wrap([f"import CSTR.{base}_c{j + 1}" for j in range(K)], main))
print(len(lemmas), "cell lemmas,", len(cases), "case theorems in", K, "modules")

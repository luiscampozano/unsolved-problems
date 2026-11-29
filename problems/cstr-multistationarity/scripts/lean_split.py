"""Split a one-network file made by lean_certs.py into several modules, so that Lean never holds all
the sign cases of a big network in memory at once. Parts <Base>_c1..cK hold the case theorems;
<Base> imports them and holds the main theorem. All in the same namespace.
Usage: lean_split.py <generated.lean> <dir> <Base> <K>"""
import re, sys
src, d, base, K = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
text = open(src).read()
ns = re.search(r"^namespace (\S+)", text, re.M).group(1)
body = text.split(f"namespace {ns}\n", 1)[1].rsplit(f"end {ns}", 1)[0]
blocks = [b.strip() for b in re.split(r"\n(?=set_option maxHeartbeats|theorem atmostone_)", body) if b.strip()]
cases = [b for b in blocks if "theorem case_" in b]
main = [b for b in blocks if b.startswith("theorem atmostone_")]
assert len(main) == 1 and len(cases) + 1 == len(blocks)
mod = lambda s: base if s is None else f"{base}_c{s}"
for j in range(K):
    part = cases[j::K]
    open(f"{d}/{mod(j + 1)}.lean", "w").write(f"import CSTR.Field\n\nnamespace {ns}\n\n" + "\n\n".join(part) + f"\n\nend {ns}\n")
imports = "\n".join(f"import CSTR.{mod(j + 1)}" for j in range(K))
open(f"{d}/{base}.lean", "w").write(imports + f"\n\nnamespace {ns}\n\n" + main[0] + f"\n\nend {ns}\n")
print(len(cases), "case theorems in", K, "parts")

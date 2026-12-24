"""Fails if some module of lean/Bistab/ is not reached from lean/Bistab.lean (it would never be compiled by `lake build`)."""
import glob, os, re, sys
seen, st = set(), ["Bistab"]
while st:
    m = st.pop()
    if m in seen or m.split(".")[0] != "Bistab": continue
    seen.add(m)
    with open("lean/" + m.replace(".", "/") + ".lean") as f: st += re.findall(r"^import (\S+)", f.read(), re.M)
lost = [f for f in sorted(glob.glob("lean/Bistab/*.lean")) if "Bistab." + os.path.basename(f)[:-5] not in seen]
print("modules reached from Bistab.lean:", len(seen), "| not reached:", lost); sys.exit(bool(lost))

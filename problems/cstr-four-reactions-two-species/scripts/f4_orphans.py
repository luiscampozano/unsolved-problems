"""Fails if some module of lean/CSTR/ is not reached from lean/CSTR.lean (it would never be compiled by `lake build`)."""
import glob, os, re, sys
seen, st = set(), ["CSTR"]
while st:
    m = st.pop()
    if m in seen or m.split(".")[0] != "CSTR": continue
    seen.add(m)
    with open("lean/" + m.replace(".", "/") + ".lean") as f: st += re.findall(r"^import (\S+)", f.read(), re.M)
lost = [f for f in sorted(glob.glob("lean/CSTR/*.lean")) if "CSTR." + os.path.basename(f)[:-5] not in seen]
print("modules reached from CSTR.lean:", len(seen), "| not reached:", lost); sys.exit(bool(lost))

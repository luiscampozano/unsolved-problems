"""Fill the sign cases that cert_driver.py left without a certificate, using tree certificates
(cert_tree.py), and write the completed certificate file.
Usage: tree_missing.py <classification.json> <certs_in.json> <certs_out.json> [timeout_s] [ids...]
Resumable: cases already filled in certs_out are skipped. Prints one line per case."""
import json, os, subprocess, sys, tempfile
sys.path.insert(0, "scripts")
import classify as C

src, cin, cout = sys.argv[1], sys.argv[2], sys.argv[3]
tmo = int(sys.argv[4]) if len(sys.argv) > 4 else 1800
only = set(sys.argv[5:])
nets = {str(e["id"]): e for e in json.load(open(src))}
certs = json.load(open(cin))
if os.path.exists(cout):
    done = json.load(open(cout))
    for i, cs in done.items():
        for p, c in cs.items():
            if c is not None and i in certs: certs[i][p] = c
for i, cs in certs.items():
    if only and i not in only: continue
    for p, c in cs.items():
        if c is not None: continue
        R = [[list(a), list(b)] for a, b in C.directed(nets[i])]
        fd, tmp = tempfile.mkstemp(suffix=".json"); os.close(fd)
        res = None
        for env in ({"QORDER": "single", "DEPTH": "3"}, {"QORDER": "pairs", "DEPTH": "2"}):
            try:
                subprocess.run([sys.executable, "-I", "scripts/cert_tree.py", tmp, repr([tuple(map(tuple, r)) for r in R]), p],
                               env={**os.environ, **env}, timeout=tmo // 2, capture_output=True)
            except subprocess.TimeoutExpired:
                pass
            try:
                t = json.load(open(tmp)); res = {"method": "tree", "Q": t["Q"], "tree": t["tree"]}; break
            except Exception:
                continue
        os.remove(tmp)
        certs[i][p] = res
        print(i, p, "tree" if res else "FAIL", flush=True)
        json.dump(certs, open(cout, "w"))
json.dump(certs, open(cout, "w"))

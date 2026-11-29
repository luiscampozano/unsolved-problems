"""Collect the certificates of the 57 sub-networks the atom search left undecided: the per-case
certificates of atoms_certify.py plus, for the cases it could not certify, the tree certificates
of cert_tree.py flattened by tree_to_grid.py. Writes a classification-style file and a
certificate file usable by lean_certs.py (ids 0..56)."""
import ast, glob, json, sys
sys.path.insert(0, "scripts")
import tree_to_grid as TG

d = json.load(open("catalog/atoms_undecided_certs_0.json"))
trees = {}
for f in glob.glob("catalog/atoms_tree_*.json"):
    t = json.load(open(f))
    trees[(json.dumps(t["directed"]), str(tuple(t["pat"])))] = t
cls, certs, missing = [], {}, []
for i, (k, v) in enumerate(d.items()):
    R = v.get("directed_order") or [list(map(list, r)) for r in ast.literal_eval(k)[1]]
    R = [[list(a), list(b)] for a, b in R]
    cls.append({"id": i, "n": 3, "directed": R, "reactions": [], "m": len(R), "status": "undecided", "inherited": False, "witness": None, "key": k})
    cs = dict(v["certificates"])
    for p, c in cs.items():
        if c is not None: continue
        t = trees.get((json.dumps(R), p))
        if t:
            net = {"n": 3, "directed": [tuple(map(tuple, r)) for r in R], "reactions": []}
            cs[p] = TG.convert(net, ast.literal_eval(p), tuple(t["Q"]), t["tree"])
        else:
            missing.append((i, p))
    certs[str(i)] = cs
json.dump(cls, open("catalog/atoms_undecided_class.json", "w"))
json.dump(certs, open("catalog/atoms_undecided_certs_all.json", "w"))
print("networks", len(cls), "missing cases", missing)

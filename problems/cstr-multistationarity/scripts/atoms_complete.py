"""Complete list of atoms: search EVERY multistationary network in the catalogs (not only the
non-inherited ones) for its minimal multistationary sub-networks.

Atom: a network (directed reactions, fully open) that is multistationary while every network
obtained by deleting one directed reaction or one species is not. Multistationarity passes to
larger networks (Joshi-Shiu), so the atoms below a network are found by: for each subset of its
directed reactions, smallest first, skip supersets of multistationary subsets already found;
a multistationary subset none of whose one-reaction deletions is multistationary is reaction-
minimal; then each species deletion is tested, and if one is multistationary the search recurses
into that smaller network. Decisions by z3_unique3.query (memoised by canonical form).
Output: catalog/atoms_complete.json"""
import itertools, json, sys, time
sys.path.insert(0, "scripts")
import classify as C
orig = C.directed
C.directed = lambda net: [tuple(map(tuple, r)) for r in net["directed"]] if "directed" in net else orig(net)
import z3_unique3 as Z
L = "ABCDEFGH"
def fmt(y): return "0" if not y else " + ".join(f"2{L[i]}" if list(y).count(i) == 2 else L[i] for i in sorted(set(y)))
def show(rx): return " ; ".join(f"{fmt(a)} → {fmt(b)}" for a, b in rx)
def used_species(rx): return sorted({i for a, b in rx for i in a + b})
def compact(rx):
    sp_ = used_species(rx); m = {s: j for j, s in enumerate(sp_)}
    return [(tuple(sorted(m[i] for i in a)), tuple(sorted(m[i] for i in b))) for a, b in rx], len(sp_)
def canon(rx):
    rx, n = compact(rx)
    return n, min(tuple(sorted((tuple(sorted(p[i] for i in a)), tuple(sorted(p[i] for i in b))) for a, b in rx)) for p in itertools.permutations(range(n)))
memo = {}; unknown = set(); stats = {"queries": 0}
def ms(rx):
    if not rx: return False
    key = canon(rx)
    if key not in memo:
        n, c = key
        stats["queries"] += 1
        v = Z.query({"n": n, "directed": list(c), "reactions": []}, 20000)[0]
        memo[key] = v
        if v not in ("multistationary", "unique"): unknown.add(key)
    return memo[key] == "multistationary"
def embed(rx, s):
    out = []
    for a, b in rx:
        a2 = tuple(sorted(i for i in a if i != s)); b2 = tuple(sorted(i for i in b if i != s))
        if a2 != b2 and (a2, b2) not in out: out.append((a2, b2))
    return out
atoms = {}; done = {}
def atoms_below(rx):
    key = canon(rx)
    if key in done: return done[key]
    found = set(); minimal = []
    for size in range(1, len(rx) + 1):
        for sub in itertools.combinations(rx, size):
            if any(set(m) <= set(sub) for m in minimal): continue
            if ms(list(sub)): minimal.append(sub)
    for sub in minimal:
        sub = list(sub)
        smaller = [embed(sub, s) for s in used_species(sub)]
        hits = [e for e in smaller if ms(e)]
        if not hits:
            k = canon(sub); atoms[k] = show(compact(sub)[0]); found.add(k)
        else:
            for e in hits: found |= atoms_below(e)
    done[key] = found
    return found
if __name__ == "__main__":
    nets = []
    for e in json.load(open("catalog/classification.json")):
        if e["status"] == "multistationary": nets.append(orig(e))
    for e in json.load(open("catalog/classification_r3_n2.json")):
        if e["status"] == "multistationary": nets.append(orig(e))
    z = json.load(open("catalog/z3_r3_n3.json"))
    for e in json.load(open("catalog/classification_r3_n3.json")):
        if e["status"] == "multistationary" or z.get(str(e["id"]), {}).get("z3") == "multistationary": nets.append(orig(e))
    print("multistationary networks to search:", len(nets), flush=True)
    import os, ast
    if os.path.exists("catalog/atoms_memo.json"):
        for k, v in json.load(open("catalog/atoms_memo.json")).items(): memo[ast.literal_eval(k)] = v
    t0 = time.time()
    for j, rx in enumerate(nets):
        atoms_below(rx)
        if j % 25 == 0 or j == len(nets) - 1:
            print(j, "atoms so far", len(atoms), "queries", stats["queries"], "unknown", len(unknown), f"{time.time()-t0:.0f}s", flush=True)
            json.dump({str(k): v for k, v in memo.items()}, open("catalog/atoms_memo.json", "w"))
            json.dump({"atoms": sorted(atoms.values(), key=lambda s: (s.count(";"), s)), "unknown": [str(u) for u in unknown]},
                      open("catalog/atoms_complete.json", "w"), indent=1, ensure_ascii=False)
    print("FINAL atoms", len(atoms), "unknown", len(unknown), flush=True)

"""Upgrade the atom candidates to Z3-decided atoms.
A core is an atom (Joshi-Shiu, fully open setting) if it is multistationary and every network
obtained by deleting one directed reaction or one species is not. Multistationarity is inherited
upward, so checking one deletion at a time suffices. Each deleted network is sent to
z3_unique3.query; 'unique' there means unsat in every case."""
import json, sys
sys.path.insert(0, "scripts")
import classify as C
orig = C.directed
C.directed = lambda net: [tuple(map(tuple, r)) for r in net["directed"]] if "directed" in net else orig(net)
import z3_unique3 as Z
IDX = {"A": 0, "B": 1, "C": 2}
def cx(s, idx):
    s = s.strip()
    if s == "0": return ()
    out = []
    for t in s.split("+"):
        t = t.strip(); out += [idx[t[1]]] * 2 if t[0] == "2" else [idx[t]]
    return tuple(sorted(out))
def embed(rx, s, n):
    keep = [i for i in range(n) if i != s]; m = {i: j for j, i in enumerate(keep)}
    out = []
    for a, b in rx:
        a2 = tuple(sorted(m[i] for i in a if i != s)); b2 = tuple(sorted(m[i] for i in b if i != s))
        if a2 != b2 and (a2, b2) not in out: out.append((a2, b2))
    return out
def q(rx, n):
    if not rx: return "unique"
    return Z.query({"n": n, "directed": rx, "reactions": []}, 20000)[0]
def main():
  cores = [(c["core"], 3) for c in json.load(open("catalog/cores_r3_n3.json"))]
  cores += [(c, 2) for c in ["A → 2A ; A → B ; A + B → 2A", "A → 2A ; A → B ; 2B → 2A", "A → 2A ; A → B ; 2B → A + B", "A → 2A ; A + B → A ; A + B → B"]]
  for v in json.load(open("catalog/z3_new_cores.json")).values():
      cores += [(c["core"], 3) for c in v]
  out = []; tally = {}
  for core, n in cores:
      rx = [tuple(cx(x, IDX) for x in r.split("→")) for r in core.split(";")]
      full = q(rx, n)
      dels = [q(rx[:i] + rx[i + 1:], n) for i in range(len(rx))]
      sps = [q(embed(rx, s, n), n - 1) for s in range(n)] if n > 1 else []
      if full != "multistationary": status = "core itself not confirmed (" + full + ")"
      elif all(v == "unique" for v in dels + sps): status = "atom (Z3)"
      elif any(v == "multistationary" for v in dels + sps): status = "NOT an atom"
      else: status = "atom candidate (some Z3 timeouts)"
      tally[status] = tally.get(status, 0) + 1
      out.append({"core": core, "n": n, "status": status, "delete_reaction": dels, "delete_species": sps})
      json.dump(out, open("catalog/z3_atoms.json", "w"), indent=1, ensure_ascii=False)
  print(tally)


if __name__ == "__main__":
    main()

"""F2b: read the 76 statements of lean/CSTR/Unique4.lean as text and compare them with the catalog.  It does not use the generator."""
import ast, json, re
t = open("lean/CSTR/Unique4.lean").read()
cat = {e["id"]: e for e in json.load(open("catalog/f0_classification.json"))}
want = {i: e for i, e in cat.items() if e["class"] != "inherited"}
vec = lambda y: (y.count(0), y.count(1)); bad = 0; got = {}
for blk in t.split("\ntheorem ")[1:]:
    i = int(re.match(r"atmostone_4_(\d+) ", blk).group(1)); F = re.findall(r"field \((!\[.*?\]\]) : Fin (\d+) → Fin 2 → ℕ\)\s+(!\[.*?\]\]) k u d ([xy]) i = 0", blk)
    assert len(F) == 2 and [f[3] for f in F] == ["x", "y"] and F[0][:3] == F[1][:3]
    assert re.search(r"\(hk : ∀ q, 0 < k q\) \(hu : ∀ i, 0 < u i\)\s+\(hd : ∀ i, 0 < d i\) \(hx : ∀ i, 0 < x i\) \(hy : ∀ i, 0 < y i\)", blk) and ": x = y :=" in blk
    A, B = (list(map(tuple, ast.literal_eval(F[0][j].replace("!", "")))) for j in (0, 2)); assert len(A) == len(B) == int(F[0][1]) == 8
    exp = {p for a, b in cat[i]["reactions"] for p in ((vec(a), vec(b)), (vec(b), vec(a)))}
    bad += set(zip(A, B)) != exp; assert i not in got; got[i] = 1
print("statements", len(got), "expected", len(want), "same ids", set(got) == set(want), "different reactions", bad)

"""Independent check (own arithmetic, no import from classify.py) of the 294 witnesses and of the class counts."""
import json
from fractions import Fraction as F
from collections import Counter
cl = json.load(open("catalog/f0_classification.json")); wi = json.load(open("catalog/f0_witnesses.json"))
def field(e, th, x):
    d = [r for a, b in e["reactions"] for r in ((a, b), (b, a))]; n = len(d); f = []; J = [[0, 0], [0, 0]]
    for i in (0, 1):
        s = th[n + i] - th[n + 2 + i] * x[i]; J[i][i] -= th[n + 2 + i]
        for k, (a, b) in zip(th, d):
            p, q = a.count(0), a.count(1); c = b.count(i) - a.count(i); s += k * c * x[0] ** p * x[1] ** q
            if p: J[i][0] += k * c * p * x[0] ** (p - 1) * x[1] ** q
            if q: J[i][1] += k * c * q * x[0] ** p * x[1] ** (q - 1)
        f.append(s)
    return f, J[0][0] * J[1][1] - J[0][1] * J[1][0]
ok = 0
for e in cl:
    if e["class"] != "inherited": continue
    w = wi[str(e["id"])]; th = [F(t) for t in w["theta"]]; x = [F(t) for t in w["x"]]; y = [F(t) for t in w["y"]]
    assert len(th) == 12 and min(th + x + y) > 0 and x != y
    for p in (x, y):
        f, d = field(e, th, p); assert f == [0, 0] and d != 0, e["id"]
    ok += 1
print("witnesses verified independently:", ok, "| classes", Counter(e["class"] for e in cl))

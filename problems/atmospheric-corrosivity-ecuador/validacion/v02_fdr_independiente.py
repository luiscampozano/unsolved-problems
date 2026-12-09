"""v02: la FDR de src/iso9223.py contra una reimplementación independiente
escrita aparte (fórmulas copiadas de nuevo de la ISO 9223:2012, ec. 1 y 2),
en una malla de condiciones dentro del rango de ajuste; más continuidad en
T = 10 °C y monotonía en Pd y Sd."""
import sys, os, itertools, math
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "src"))
from iso9223 import r_acero, r_zinc

def acero_ref(T, H, P, S):
    f = 0.15 * (T - 10.0) if T <= 10.0 else -0.054 * (T - 10.0)
    return 1.77 * math.pow(P, 0.52) * math.exp(0.02 * H + f) + 0.102 * math.pow(S, 0.62) * math.exp(0.033 * H + 0.04 * T)

def zinc_ref(T, H, P, S):
    f = 0.038 * (T - 10.0) if T <= 10.0 else -0.071 * (T - 10.0)
    return 0.0129 * math.pow(P, 0.44) * math.exp(0.046 * H + f) + 0.0175 * math.pow(S, 0.57) * math.exp(0.008 * H + 0.085 * T)

ok = True
for T, H, P, S in itertools.product([-10, 0, 10, 15, 25, 28], [40, 60, 80, 93], [0.7, 5, 50, 150], [0.4, 3, 60, 700]):
    for a, b in ((r_acero, acero_ref), (r_zinc, zinc_ref)):
        x, y = a(T, H, P, S), b(T, H, P, S)
        if abs(x - y) > 1e-12 * max(1, y):
            ok = False; print("difiere", a.__name__, T, H, P, S, x, y)
for fn in (r_acero, r_zinc):
    if abs(fn(10 - 1e-9, 80, 5, 5) - fn(10 + 1e-9, 80, 5, 5)) > 1e-6:
        ok = False; print("discontinuidad en 10 °C", fn.__name__)
    if not (fn(25, 80, 10, 5) > fn(25, 80, 5, 5) and fn(25, 80, 5, 10) > fn(25, 80, 5, 5)):
        ok = False; print("no monótona", fn.__name__)
print("ejemplo: acero(25 °C, 80 %, Pd=5, Sd=5) =", round(r_acero(25, 80, 5, 5), 3), "µm/a;",
      "zinc =", round(r_zinc(25, 80, 5, 5), 4), "µm/a")
print("v02:", "PASA" if ok else "FALLA")
sys.exit(0 if ok else 1)

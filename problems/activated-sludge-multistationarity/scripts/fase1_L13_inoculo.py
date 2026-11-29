"""L1.3 (b), lectura de planta: inóculo mínimo y frontera de la región biestable.

En el caso biestable, el equilibrio silla (X pequeño) separa: si la biomasa inicial está muy por debajo,
el reactor se lava; si está por encima, arranca. (Aproximación: la separatriz pasa por la silla; se
verifica por simulación en fase1_L13_stability.py.)
Frontera de existencia: el discriminante del cuadrático en r se anula (pliegue en X_S,in)."""
import numpy as np
from fase1_L13_scan import equilibria, P

print("Inóculo mínimo (X_BH de la silla, mg DQO/L), afluente S_S,in = 0:")
print(f"{'TRS (d)':>8} | " + " | ".join(f"Xs_in={x}, TRH={h*24:.0f} h" for x in (167, 400) for h in (0.25, 1.0)))
for SRT in (1, 2, 3, 5, 10, 20, 30):
    row = []
    for Xsin in (167, 400):
        for HRT in (0.25, 1.0):
            eq = equilibria(0.0, Xsin, SRT, HRT)
            row.append(f"{eq[0][2]:>8.1f}" if len(eq) == 2 else f"{'—':>8}")
    print(f"{SRT:>8} | " + " | ".join(f"{v:>20}" for v in row))

print("\nX_S,in mínimo para que exista el estado con biomasa (S_S,in = 0), por TRS:")
for SRT in (0.8, 1, 2, 3, 5, 10, 20, 30):
    lo, hi = 0.01, 5000.0
    if len(equilibria(0.0, hi, SRT, 0.25)) < 2:
        print(f"  TRS={SRT}: sin estado con biomasa hasta X_S,in = {hi}"); continue
    for _ in range(60):
        mid = (lo * hi) ** 0.5
        if len(equilibria(0.0, mid, SRT, 0.25)) == 2: hi = mid
        else: lo = mid
    print(f"  TRS={SRT:>4} d: X_S,in > {hi:8.2f} mg DQO/L")

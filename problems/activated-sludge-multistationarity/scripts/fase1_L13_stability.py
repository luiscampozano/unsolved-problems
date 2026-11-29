"""L1.3: estabilidad de los equilibrios y simulación desde dos condiciones iniciales (lodo sembrado / sin sembrar)."""
import numpy as np
from scipy.integrate import solve_ivp
from fase1_L13_scan import equilibria, rhs, jac

for (Sin, Xsin, SRT, HRT) in [(0, 400, 10, 0.25), (0, 400, 2, 0.25), (5, 400, 1.2, 0.25), (20, 400, 10, 0.25)]:
    args = (Sin, Xsin, SRT, HRT)
    eq = equilibria(*args)
    print(f"\nS_in={Sin} Xs_in={Xsin} TRS={SRT} TRH={HRT}: {len(eq)} equilibrio(s) con biomasa")
    wash = (Sin, Xsin * SRT / HRT, 0.0)
    ev_w = np.linalg.eigvals(jac(wash, *args))
    print(f"  lavado S={wash[0]} Xs={wash[1]:.0f}: autovalores {np.round(ev_w,3)} -> {'estable' if max(ev_w.real)<0 else 'inestable'}")
    for S, Xs, X in eq:
        ev = np.linalg.eigvals(jac((S, Xs, X), *args))
        print(f"  S={S:.2f} Xs={Xs:.1f} X={X:.1f}: autovalores {np.round(ev,3)} -> {'estable' if max(ev.real)<0 else 'silla/inestable'}")
    if len(eq) == 2:
        Xthr = eq[0][2]
        for X0 in [0.5 * Xthr, 2 * Xthr]:
            y0 = [Sin, wash[1], X0]
            sol = solve_ivp(rhs, (0, 400), y0, args=args, method='LSODA', rtol=1e-9, atol=1e-9)
            print(f"  simulación X0={X0:.1f} mg/L -> X final {sol.y[2,-1]:.1f} (400 d)")

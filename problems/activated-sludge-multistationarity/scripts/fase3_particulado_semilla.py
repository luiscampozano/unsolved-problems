"""Fase 3: ¿sobrevive la biestabilidad del afluente particulado (L1.3 b) si el afluente trae algo de
biomasa heterótrofa (X_BH,in > 0)? Afluente: S_S = 0, X_S = 400, resto BSM1. TRH = 0,25 d, kLa = 120."""
import numpy as np
from fase3_asm1_full import BSM1_IN, settle, starts, jac
for xbh_in in (0.0, 0.01, 0.1, 1.0, 5.0, 28.17):
    yin = BSM1_IN.copy(); yin[1] = 0.0; yin[3] = 400.0; yin[4] = xbh_in
    for SRT in (3, 10, 30):
        fin = [settle(v, 4.0, 1 / SRT, 120, yin)[0] for v in starts(yin).values()]
        distinct = []
        for y in fin:
            if not any(np.allclose(y, z, rtol=1e-3, atol=1e-2) for z in distinct):
                distinct.append(y)
        st = [max(np.linalg.eigvals(jac(y, 4.0, 1 / SRT, 120, yin)).real) < 0 for y in distinct]
        print(f"X_BH,in={xbh_in:6.2f} TRS={SRT:>3}: " + " | ".join(f"XBH={y[4]:.1f} {'E' if s else 'I'}" for y, s in zip(distinct, st))
              + ("  BIESTABLE" if sum(st) >= 2 else ""), flush=True)

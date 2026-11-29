"""L2.3 caso de tres coexistencias: ¿sobrevive la biestabilidad (dos coexistencias estables) si el afluente trae
heterótrofos (X_H,in > 0)? Se agrega D·X_H,in a la ecuación de X_H y se integra desde los dos estados."""
import os
import json, numpy as np, warnings
warnings.filterwarnings('ignore')
from scipy.integrate import solve_ivp
from fase2_L23_anox import rhs as rhs0
c = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'datos', 'l23_tri.json'))); p, op = c['p'], c['op']
D, d = 1 / op['HRT'], 1 / op['SRT']
A = np.array([318.837107, 133.658117, 2.389118, 10.942505, 298.228932, 0.031989])
B = np.array([158.423452, 1150.711026, 0.216087, 1.027040, 94.545126, 0.409593])
for xhin in (0.0, 1.0, 5.0, 28.0, 60.0):
    def rhs(t, y):
        f = rhs0(np.maximum(y, 0), p, D, d, op['kla'], op['Sin'], op['Nin']); f[1] += D * xhin
        return f
    out = []
    for name, y0 in (('desde A', A), ('desde B', B)):
        s = solve_ivp(rhs, (0, 4000), y0, method='LSODA', rtol=1e-10, atol=1e-10)
        z = s.y[:, -1]; out.append(z)
        print(f"X_H,in={xhin:5.1f} {name}: XH={z[1]:8.1f} XA={z[4]:7.1f} O={z[5]:.4f} S={z[0]:.1f}")
    print("   ->", "BIESTABLE (dos estados distintos)" if not np.allclose(out[0], out[1], rtol=1e-3) else "un solo estado")

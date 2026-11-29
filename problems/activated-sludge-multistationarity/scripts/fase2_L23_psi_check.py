"""Valida la reducción Ψ/G de L2.3 contra la reducción anterior (fase2_L23_reduced) y la simulación (fase2_L23_anox)."""
import numpy as np, warnings
warnings.filterwarnings('ignore')
from scipy.integrate import solve_ivp
from fase2_L23_psi import G_curve, n_roots, ASM1
from fase2_L23_anox import rhs
for (Sin, Nin, SRT, HRT, kla) in [(300, 40, 15, 0.5, 20), (400, 60, 20, 1.0, 8), (200, 30, 10, 0.3, 60)]:
    Os, G, g3 = G_curve(ASM1, 1 / SRT, kla * HRT, Sin, Nin, nO=4000)
    idx = [i for i in range(len(G) - 1) if np.isfinite(G[i]) and np.isfinite(G[i + 1]) and np.sign(G[i]) != np.sign(G[i + 1])]
    a = (ASM1, 1 / HRT, 1 / SRT, kla, Sin, Nin)
    s = solve_ivp(lambda t, y: rhs(np.maximum(y, 0), *a), (0, 3000), [Sin / 2, 2000, Nin / 2, 5, 100, 1], method='LSODA', rtol=1e-9, atol=1e-9)
    y = s.y[:, -1]
    print(f"S_in={Sin} N_in={Nin} TRS={SRT} TRH={HRT} kLa={kla}: raíces Ψ/G en O = {[round(Os[i],4) for i in idx]}; "
          f"simulación O={y[5]:.4f} NO={y[3]:.3f} XA={y[4]:.1f}")

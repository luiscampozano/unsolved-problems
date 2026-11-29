"""Pendiente 1: el caso con demanda de O no monótona. ¿Es real? ¿Da dos equilibrios con algún kLa?"""
import numpy as np, warnings
warnings.filterwarnings('ignore')
from fase6_asm3_kla import P3, demand
rng = np.random.default_rng(0)
for k in range(1500):
    p = dict(P3)
    for key in ('kH', 'KX', 'kSTO', 'KO2', 'KS', 'KSTO', 'muH', 'bH', 'bSTO', 'muA', 'KANH4', 'KAO2', 'bA'):
        p[key] = P3[key] * np.exp(rng.uniform(-0.7, 0.7))
    D = 1 / np.exp(rng.uniform(np.log(0.1), np.log(2))); d = 1 / np.exp(rng.uniform(np.log(3), np.log(50)))
    Sin, Xsin, Nin = rng.uniform(20, 400), rng.uniform(20, 400), rng.uniform(10, 80)
    Os = np.geomspace(0.01, 7.9, 400)
    vals = [demand(p, O, D, d, Sin, Xsin, Nin) for O in Os]
    ok = [(O, v) for O, v in zip(Os, vals) if v is not None]
    if len(ok) < 10: continue
    dem = np.array([v['dem'] for _, v in ok])
    if not np.all(np.diff(dem) > 0):
        i = int(np.argmin(np.diff(dem)))
        print("caso", k, {kk: round(vv, 4) for kk, vv in p.items()}, f"D={D:.3f} d={d:.4f} Sin={Sin:.1f} Xsin={Xsin:.1f} Nin={Nin:.1f}")
        Of = np.geomspace(ok[max(i - 5, 0)][0], ok[min(i + 6, len(ok) - 1)][0], 4000)
        df = np.array([demand(p, O, D, d, Sin, Xsin, Nin)['dem'] for O in Of])
        dd = np.diff(df)
        print(f"  malla fina: tramos decrecientes = {np.sum(dd < 0)} de {len(dd)}; caída máx = {-dd.min():.3e}; demanda ≈ {df.mean():.2f}")
        j = np.where(dd < 0)[0]
        if len(j):
            print(f"  decrece en O ∈ [{Of[j.min()]:.5f}, {Of[j.max()+1]:.5f}]; X_A ≈ {demand(p, Of[j[0]], D, d, Sin, Xsin, Nin)['XA']:.4f}")
            # pendiente de la oferta kLa(Osat − O): −kLa. Dos equilibrios exigen kLa < |pendiente de caída|
            slope = (df[j.max()+1] - df[j.min()]) / (Of[j.max()+1] - Of[j.min()])
            print(f"  pendiente de la demanda en el tramo: {slope:.4f} → habría ≥ 2 equilibrios solo si kLa < {max(-slope, 0):.4f} d⁻¹")

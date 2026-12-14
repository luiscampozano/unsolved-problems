"""F3h — Series de tiempo InSAR por zona (pre-registro v10, descriptivo).
Uso: python scripts/f3h_series_zonas.py   Salidas: results/f3h_series.csv, results/f3h_pendientes.csv, results/f3h_series.png
"""
import pathlib, sys
import numpy as np, pandas as pd
R = pathlib.Path(__file__).resolve().parents[1]
CACHE, OUT = R / "cache", R / "results"
sys.path.insert(0, str(pathlib.Path(__file__).parent))
from f3f_vertical import ZONAS, caja, a_malla
from f3e_sbas import CC_REF

MARCOS = ["018A_09253_131313", "040D_09102_131313", "040D_09302_131313"]


def main():
    datos = {m: np.load(CACHE / f"recortes_{m}.npz") for m in MARCOS}
    ta = datos[MARCOS[0]]["transform"]; sh = datos[MARCOS[0]]["disp_mm"].shape[1:]
    ccm = {m: a_malla(d["cc"].astype("float32").mean(0) / 255.0, d["transform"], ta, sh) for m, d in datos.items()}
    ref = (ccm[MARCOS[0]] >= CC_REF) & (np.fmax(ccm[MARCOS[1]], ccm[MARCOS[2]]) >= CC_REF)
    fz = np.load(OUT / "f3f_vertical.npz")["fiable"]
    filas, pend = [], []
    for m, d in datos.items():
        t = d["transform"]; D = d["disp_mm"].astype("float32"); pares = list(d["pares"])
        refm = a_malla(ref.astype("float32"), ta, t, D.shape[1:]) > 0.5
        fia = a_malla(fz.astype("float32"), ta, t, D.shape[1:]) > 0.5
        fechas = sorted({p[:8] for p in pares} | {p[9:] for p in pares})
        ix = {f: i for i, f in enumerate(fechas)}
        for zona, bb in ZONAS.items():
            r, c = caja(t, *bb)
            msk = np.zeros(D.shape[1:], bool); msk[r, c] = True; msk &= fia
            if msk.sum() < 20:
                continue
            obs = []
            for k, p in enumerate(pares):
                rv = D[k][refm]; rv = rv[np.isfinite(rv)]
                zv = D[k][msk]; zv = zv[np.isfinite(zv)]
                if len(rv) >= 20 and len(zv) >= 10:
                    obs.append((ix[p[:8]], ix[p[9:]], np.median(zv) - np.median(rv)))
            if len(obs) < 40:
                continue
            # componente conectada más grande de la red
            padre = list(range(len(fechas)))
            def raiz(a):
                while padre[a] != a:
                    padre[a] = padre[padre[a]]; a = padre[a]
                return a
            for i, j, _ in obs:
                padre[raiz(i)] = raiz(j)
            comp = pd.Series([raiz(i) for i, _, _ in obs]).value_counts().idxmax()
            usados = sorted({i for i, j, _ in obs if raiz(i) == comp} | {j for i, j, _ in obs if raiz(j) == comp})
            pos = {f: q for q, f in enumerate(usados)}
            A = np.zeros((len(obs), len(usados) - 1)); y = []
            filas_ok = 0
            for i, j, v in obs:
                if raiz(i) != comp:
                    continue
                if pos[i] > 0: A[filas_ok, pos[i] - 1] = -1
                if pos[j] > 0: A[filas_ok, pos[j] - 1] = 1
                y.append(v); filas_ok += 1
            A = A[:filas_ok]
            x, *_ = np.linalg.lstsq(A, np.array(y), rcond=None)
            serie = np.concatenate([[0.0], x])
            tt = pd.to_datetime([fechas[q] for q in usados])
            for f, v in zip(tt, serie):
                filas.append(dict(marco=m, zona=zona, fecha=f.date(), los_mm=round(float(v), 2)))
            anios = np.asarray((tt - tt[0]).days, float) / 365.25
            b, a0 = np.polyfit(anios, serie, 1)
            resid = serie - (a0 + b * anios)
            pend.append(dict(marco=m, zona=zona, fechas=len(usados), interferogramas=filas_ok, pendiente_los_mm_a=round(b, 2),
                             dispersion_residual_mm=round(float(resid.std()), 1), desde=str(tt[0].date()), hasta=str(tt[-1].date())))
    S = pd.DataFrame(filas); S.to_csv(OUT / "f3h_series.csv", index=False)
    P = pd.DataFrame(pend); P.to_csv(OUT / "f3h_pendientes.csv", index=False); print(P.to_string(index=False))
    import matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
    fig, axs = plt.subplots(1, 3, figsize=(14, 4), sharey=True)
    for ax, m in zip(axs, MARCOS):
        for zona in ZONAS:
            g = S[(S.marco == m) & (S.zona == zona)]
            if len(g) and not zona.startswith("Durán"):
                ax.plot(pd.to_datetime(g.fecha), g.los_mm, lw=0.8, label=zona.split(" (")[0])
        ax.set_title(m, fontsize=9); ax.grid(alpha=.3)
    axs[0].set_ylabel("desplazamiento LOS acumulado (mm)\nrespecto al núcleo urbano"); axs[0].legend(fontsize=8)
    fig.suptitle("Series de tiempo InSAR por zona (sin Durán, no confiable)", fontsize=10)
    fig.tight_layout(); fig.savefig(OUT / "f3h_series.png", dpi=130)


if __name__ == "__main__":
    main()

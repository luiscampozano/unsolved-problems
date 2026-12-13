"""F3c — Mapas de velocidad en la línea de vista (LOS) por marco, para inspección (preliminar).
Máscara de coherencia media ≥ 0,4; referencia: mediana de la escena; triángulo = antena GYEC; recuadro = caja de cerros.
Uso: python scripts/f3c_mapas_los.py   Salida: results/f3c_los_<marco>.png y results/f3c_zonas.csv
"""
import pathlib
import numpy as np, pandas as pd
import matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt

R = pathlib.Path(__file__).resolve().parents[1]; OUT = R / "results"
ZONAS = {"sur (Guasmo/Trinitaria aprox.)": (-79.92, -2.29, -79.86, -2.20),
         "centro": (-79.90, -2.20, -79.87, -2.17),
         "norte (Urdesa/Kennedy aprox.)": (-79.92, -2.17, -79.88, -2.12),
         "Durán": (-79.85, -2.20, -79.80, -2.14),
         "Samborondón (La Puntilla aprox.)": (-79.88, -2.06, -79.84, -2.00)}
def main():
    filas = []
    for f in sorted(OUT.glob("f3_*_los.npz")):
        marco = f.name[3:-8]
        z = np.load(f); t = z["transform"]; cc = z["cc_media"]; v = np.where(cc >= 0.4, z["vel_escena"], np.nan)
        ext = [t[0], t[0] + t[1] * v.shape[1], t[3] + t[5] * v.shape[0], t[3]]
        fig, ax = plt.subplots(figsize=(7, 7))
        im = ax.imshow(np.clip(v, -30, 30), extent=ext, cmap="RdBu", vmin=-30, vmax=30)
        ax.plot(-79.89186, -2.14936, "k^"); ax.add_patch(plt.Rectangle((-79.99, -2.18), 0.04, 0.05, fill=False, ec="k"))
        plt.colorbar(im, label="velocidad LOS (mm/año), + = hacia el satélite", shrink=0.8)
        ax.set_title(f"{marco}: LOS 2016–2026, coherencia ≥ 0,4\nPRELIMINAR: referencia = mediana de la escena")
        fig.tight_layout(); fig.savefig(OUT / f"f3c_los_{marco}.png", dpi=110); plt.close(fig)
        for nom, (x0, y0, x1, y1) in ZONAS.items():
            c0, c1 = int((x0 - t[0]) / t[1]), int((x1 - t[0]) / t[1]); r0, r1 = int((y1 - t[3]) / t[5]), int((y0 - t[3]) / t[5])
            w = v[max(r0, 0):r1, max(c0, 0):c1]
            filas.append(dict(marco=marco, zona=nom, pixeles=int(np.isfinite(w).sum()),
                              p50_mm_a=np.nanmedian(w) if np.isfinite(w).sum() else np.nan,
                              p10=np.nanpercentile(w, 10) if np.isfinite(w).sum() else np.nan,
                              p90=np.nanpercentile(w, 90) if np.isfinite(w).sum() else np.nan))
    Z = pd.DataFrame(filas); Z.to_csv(OUT / "f3c_zonas.csv", index=False, float_format="%.1f"); print(Z.to_string(index=False))


if __name__ == "__main__":
    main()

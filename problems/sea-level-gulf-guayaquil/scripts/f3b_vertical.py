"""F3b — Combina las velocidades LOS ascendente y descendente en vertical y este (método M7, parte 2).

Supuesto declarado: el movimiento norte–sur es despreciable (la línea de vista casi no lo ve).
Por píxel se resuelve  v_los,k = E_k·v_e + U_k·v_u  (k = asc, desc) con los vectores unitarios E, U
que LiCSAR publica para cada marco. Ambas grillas comparten la malla LiCSAR de 0,0005° (se verifica).
Uso: python scripts/f3b_vertical.py
Salidas: results/f3b_vertical.npz, results/f3b_resumen.csv, results/f3b_mapa_vertical.png
"""
import gzip, pathlib
import numpy as np, pandas as pd

R = pathlib.Path(__file__).resolve().parents[1]
OUT, RAW = R / "results", R / "data" / "raw"
A, D = "018A_09253_131313", "040D_09102_131313"


def cargar(m):
    z = np.load(OUT / f"f3_{m}_los.npz")
    return {k: z[k] for k in z.files}


def gnss():
    pts = {}
    for l in gzip.open(RAW / "sirgas" / "SIRGAS2022_NEH.CRD.gz", "rt", errors="replace"):
        p = l.split()
        if len(p) > 6 and p[1] in ("GYEC",):
            pts[p[1]] = (float(p[5]) - 360.0, float(p[3]))
    return pts


def main():
    a, d = cargar(A), cargar(D)
    ta, td = a["transform"], d["transform"]
    # alinear por coordenadas (las dos mallas son de 0,0005° x ML; pueden estar desplazadas en enteros)
    dx = round((td[0] - ta[0]) / ta[1]); dy = round((td[3] - ta[3]) / ta[5])
    resultados = {}
    for ref in ("vel_escena", "vel_cerros"):
        va, vd = a[ref], d[ref]
        h, w = va.shape
        vd_al = np.full_like(va, np.nan); Ed = np.full_like(va, np.nan); Ud = np.full_like(va, np.nan)
        ys, xs = slice(max(dy, 0), min(h, h + dy)), slice(max(dx, 0), min(w, w + dx))
        ys2, xs2 = slice(max(-dy, 0), max(-dy, 0) + (ys.stop - ys.start)), slice(max(-dx, 0), max(-dx, 0) + (xs.stop - xs.start))
        vd_al[ys, xs] = vd[ys2, xs2]; Ed[ys, xs] = d["E"][ys2, xs2]; Ud[ys, xs] = d["U"][ys2, xs2]
        Ea, Ua = a["E"], a["U"]
        det = Ea * Ud - Ed * Ua
        vu = (Ea * vd_al - Ed * va) / det
        ve = (va * Ud - vd_al * Ua) / det
        resultados[ref] = (vu, ve)
    vu, ve = resultados["vel_escena"]
    vu_c, _ = resultados["vel_cerros"]
    np.savez_compressed(OUT / "f3b_vertical.npz", vu_escena=vu.astype("float32"), ve_escena=ve.astype("float32"),
                        vu_cerros=vu_c.astype("float32"), transform=ta)
    lon0, dlon, lat0, dlat = ta[0], ta[1], ta[3], ta[5]
    filas = [dict(zona="toda la caja", p5=np.nanpercentile(vu, 5), p50=np.nanpercentile(vu, 50),
                  p95=np.nanpercentile(vu, 95), pixeles=int(np.isfinite(vu).sum()))]
    for nom, (lon, lat) in gnss().items():
        c, r = int((lon - lon0) / dlon), int((lat - lat0) / dlat)
        win = vu[max(r - 2, 0):r + 3, max(c - 2, 0):c + 3]; winc = vu_c[max(r - 2, 0):r + 3, max(c - 2, 0):c + 3]
        filas.append(dict(zona=f"{nom} (5x5 px ~550 m)", p5=np.nanpercentile(win, 5) if np.isfinite(win).any() else np.nan,
                          p50=np.nanmedian(win) if np.isfinite(win).any() else np.nan,
                          p95=np.nanpercentile(win, 95) if np.isfinite(win).any() else np.nan,
                          pixeles=int(np.isfinite(win).sum()),
                          p50_ref_cerros=np.nanmedian(winc) if np.isfinite(winc).any() else np.nan))
    S = pd.DataFrame(filas)
    S.to_csv(OUT / "f3b_resumen.csv", index=False, float_format="%.2f")
    print(S.to_string(index=False))
    import matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
    fig, ax = plt.subplots(figsize=(7, 7))
    ext = [lon0, lon0 + dlon * vu.shape[1], lat0 + dlat * vu.shape[0], lat0]
    im = ax.imshow(np.clip(vu, -20, 20), extent=ext, cmap="RdBu", vmin=-20, vmax=20)
    for nom, (lon, lat) in gnss().items():
        ax.plot(lon, lat, "k^"); ax.annotate(nom, (lon, lat), xytext=(4, 4), textcoords="offset points")
    plt.colorbar(im, label="velocidad vertical (mm/año), negativo = hundimiento", shrink=0.8)
    ax.set_title("Guayaquil: velocidad vertical InSAR 2016–2026 (LiCSAR, apilamiento)\nreferencia: mediana de la escena")
    fig.tight_layout(); fig.savefig(OUT / "f3b_mapa_vertical.png", dpi=130)


if __name__ == "__main__":
    main()

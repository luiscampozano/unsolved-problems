"""F3f — Velocidad vertical y este a partir de las velocidades LOS robustas (M7b) — pre-registro v7.

Uso:  python scripts/f3f_vertical.py
Salidas: results/f3f_vertical.npz, results/f3f_zonas.csv, results/f3f_mapa_vertical.png, results/f3f_resumen.json
Las velocidades son RELATIVAS a la referencia común (núcleo urbano coherente), no absolutas.
"""
import gzip, json, pathlib
import numpy as np, pandas as pd

R = pathlib.Path(__file__).resolve().parents[1]
OUT, RAW = R / "results", R / "data" / "raw"
ASC, DN, DS = "018A_09253_131313", "040D_09102_131313", "040D_09302_131313"
MINCC = 0.4
import os
SIN_FILTRO = os.environ.get("F3_SIN_FILTRO") == "1"   # v11: misma cadena sin filtro de saltos de fase
SUF = "_sinfiltro" if SIN_FILTRO else ""
ZONAS = {"sur (Guasmo/Trinitaria aprox.)": (-79.92, -2.29, -79.86, -2.20),
         "centro": (-79.90, -2.20, -79.87, -2.17),
         "norte (Urdesa/Kennedy aprox.)": (-79.92, -2.17, -79.88, -2.12),
         "Durán": (-79.85, -2.20, -79.80, -2.14),
         "Samborondón (La Puntilla aprox.)": (-79.88, -2.06, -79.84, -2.00)}


def a_malla(arr, t_src, t_ref, shape):
    out = np.full(shape, np.nan, dtype="float64")
    dx = int(round((t_src[0] - t_ref[0]) / t_ref[1])); dy = int(round((t_src[3] - t_ref[3]) / t_ref[5]))
    h, w = arr.shape
    for r in range(h):
        rr = r + dy
        if 0 <= rr < shape[0]:
            c0, c1 = max(dx, 0), min(w + dx, shape[1])
            if c1 > c0:
                out[rr, c0:c1] = arr[r, c0 - dx:c1 - dx]
    return out


def cargar(m, t_ref=None, sh=None):
    z = np.load(OUT / f"f3e_{m}.npz")
    d = {k: z[k].astype("float64") for k in ("vel_comun", "se_comun", "cc_media", "E", "N", "U", "vel_sin_filtro", "se_sin_filtro")}
    if SIN_FILTRO:
        d["vel_comun"] = d["vel_sin_filtro"]
        d["se_comun"] = d["se_sin_filtro"]  # v14: error propio de la versión sin filtro
    d["vel_comun"] = np.where(d["cc_media"] >= MINCC, d["vel_comun"], np.nan)
    if t_ref is not None:
        d = {k: a_malla(v, z["transform"], t_ref, sh) for k, v in d.items()}
    return d, z["transform"]


def caja(t, x0, y0, x1, y1):
    c0, c1 = int((x0 - t[0]) / t[1]), int((x1 - t[0]) / t[1]); r0, r1 = int((y1 - t[3]) / t[5]), int((y0 - t[3]) / t[5])
    return slice(max(r0, 0), r1), slice(max(c0, 0), c1)


def main():
    a, ta = cargar(ASC)
    sh = a["vel_comun"].shape
    n, _ = cargar(DN, ta, sh); s, _ = cargar(DS, ta, sh)
    sol = np.isfinite(n["vel_comun"]) & np.isfinite(s["vel_comun"])
    off = float(np.nanmedian(n["vel_comun"][sol] - s["vel_comun"][sol])) if sol.sum() > 50 else 0.0
    s_vel = s["vel_comun"] + off
    usar_n = np.isfinite(n["vel_comun"]) & (~np.isfinite(s_vel) | (n["se_comun"] <= s["se_comun"]))
    d = {k: np.where(usar_n, n[k], s[k]) for k in ("se_comun", "E", "U")}
    d["vel_comun"] = np.where(usar_n, n["vel_comun"], s_vel)
    det = a["E"] * d["U"] - d["E"] * a["U"]
    vu = (a["E"] * d["vel_comun"] - d["E"] * a["vel_comun"]) / det
    ve = (a["vel_comun"] * d["U"] - d["vel_comun"] * a["U"]) / det
    su = np.sqrt((a["E"] * d["se_comun"]) ** 2 + (d["E"] * a["se_comun"]) ** 2) / np.abs(det)
    np.savez_compressed(OUT / "f3f_vertical.npz".replace(".", SUF + ".", 1), vu=vu.astype("float32"), ve=ve.astype("float32"), su=su.astype("float32"), transform=ta)

    filas = []
    for nom, bb in ZONAS.items():
        r, c = caja(ta, *bb)
        w, ws = vu[r, c], su[r, c]
        ln, ls = n["vel_comun"][r, c], s["vel_comun"][r, c]
        comun = np.isfinite(ln) & np.isfinite(ls)
        discrep = float(np.nanmedian(ln[comun] - ls[comun])) if comun.sum() > 20 else np.nan
        filas.append(dict(zona=nom, pixeles=int(np.isfinite(w).sum()),
                          vertical_mediana_mm_a=np.nanmedian(w) if np.isfinite(w).any() else np.nan,
                          vertical_p10=np.nanpercentile(w, 10) if np.isfinite(w).any() else np.nan,
                          vertical_p90=np.nanpercentile(w, 90) if np.isfinite(w).any() else np.nan,
                          error_pixel_mediano=np.nanmedian(ws) if np.isfinite(ws).any() else np.nan,
                          discrepancia_desc_norte_menos_sur_LOS=discrep,
                          confiable=bool(not (np.isfinite(discrep) and abs(discrep) > 10))))
    Z = pd.DataFrame(filas); Z.to_csv(OUT / "f3f_zonas.csv".replace(".", SUF + ".", 1), index=False, float_format="%.2f")
    # GYEC
    gy = None
    for l in gzip.open(RAW / "sirgas" / "SIRGAS2022_NEH.CRD.gz", "rt", errors="replace"):
        p = l.split()
        if len(p) > 6 and p[1] == "GYEC":
            gy = (float(p[5]) - 360.0, float(p[3]))
    rr, cc = int((gy[1] - ta[3]) / ta[5]), int((gy[0] - ta[0]) / ta[1])
    wg = vu[max(rr - 2, 0):rr + 3, max(cc - 2, 0):cc + 3]
    res = dict(desplazamiento_solape_desc_norte_menos_sur_LOS=off, pixeles_solape=int(sol.sum()),
               pixeles_con_vertical=int(np.isfinite(vu).sum()),
               vertical_global_p10_p50_p90=[float(np.nanpercentile(vu, q)) for q in (10, 50, 90)],
               GYEC_vertical_radar_relativo_5x5=float(np.nanmedian(wg)) if np.isfinite(wg).any() else None,
               GYEC_pixeles=int(np.isfinite(wg).sum()), GYEC_gnss_2008_2014=-1.79)
    (OUT / "f3f_resumen.json".replace(".", SUF + ".", 1)).write_text(json.dumps(res, indent=1))
    print(json.dumps(res, indent=1)); print(Z.to_string(index=False))

    # focos de hundimiento (descriptivo): grupos conectados de >= 20 píxeles con vertical < -5 mm/año, fuera de zonas no confiables
    from scipy import ndimage
    malo = np.zeros(sh, bool)
    for _, f in Z[~Z.confiable].iterrows():
        r, c = caja(ta, *ZONAS[f.zona]); malo[r, c] = True
    # v7b (agregado tras ver un foco de -60 mm/año que solo veía la ascendente con error ±52): se exige error
    # vertical del píxel ≤ 5 mm/año y que ascendente y descendente tengan el mismo signo cuando |LOS| > 3 mm/año.
    signo_ok = ~((np.abs(a["vel_comun"]) > 3) & (np.abs(d["vel_comun"]) > 3) & (np.sign(a["vel_comun"]) != np.sign(d["vel_comun"])))
    fiable = (su <= 5) & signo_ok
    np.savez_compressed(OUT / "f3f_vertical.npz".replace(".", SUF + ".", 1), vu=vu.astype("float32"), ve=ve.astype("float32"), su=su.astype("float32"),
                        fiable=fiable, transform=ta)
    vz = np.where(fiable, vu, np.nan)
    filas2 = []
    for nom, bb in ZONAS.items():
        r, c = caja(ta, *bb); w = vz[r, c]
        filas2.append(dict(zona=nom, pixeles_fiables=int(np.isfinite(w).sum()),
                           vertical_mediana_fiable=np.nanmedian(w) if np.isfinite(w).any() else np.nan,
                           p10_fiable=np.nanpercentile(w, 10) if np.isfinite(w).any() else np.nan))
    Z = Z.merge(pd.DataFrame(filas2), on="zona"); Z.to_csv(OUT / "f3f_zonas.csv".replace(".", SUF + ".", 1), index=False, float_format="%.2f")
    print(Z[["zona", "vertical_mediana_mm_a", "vertical_mediana_fiable", "pixeles", "pixeles_fiables", "confiable"]].to_string(index=False))
    lab, nlab = ndimage.label((vz < -5) & ~malo)
    focos = []
    for k in range(1, nlab + 1):
        m = lab == k
        if m.sum() >= 20:
            rr_, cc_ = np.nonzero(m)
            focos.append(dict(lon=round(ta[0] + ta[1] * (cc_.mean() + 0.5), 4), lat=round(ta[3] + ta[5] * (rr_.mean() + 0.5), 4),
                              pixeles=int(m.sum()), area_km2=round(m.sum() * abs(ta[1] * ta[5]) * 111.2 ** 2, 2),
                              vertical_mediana_mm_a=round(float(np.median(vu[m])), 1), vertical_p10=round(float(np.percentile(vu[m], 10)), 1)))
    F = pd.DataFrame(focos).sort_values("area_km2", ascending=False)
    F.to_csv(OUT / "f3f_focos.csv".replace(".", SUF + ".", 1), index=False); print(F.to_string(index=False))

    import matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
    ext = [ta[0], ta[0] + ta[1] * sh[1], ta[3] + ta[5] * sh[0], ta[3]]
    fig, ax = plt.subplots(figsize=(8, 8))
    im = ax.imshow(np.clip(np.where(malo, np.nan, vz), -15, 15), extent=ext, cmap="RdBu", vmin=-15, vmax=15)
    for _, f in Z[~Z.confiable].iterrows():
        x0, y0, x1, y1 = ZONAS[f.zona]
        ax.add_patch(plt.Rectangle((x0, y0), x1 - x0, y1 - y0, fill=False, ec="gray", hatch="///", lw=0.7))
        ax.text(x0, y0 - 0.008, "no confiable (marcos desc. discrepan)", fontsize=7, color="gray")
    ax.plot(*gy, "k^", ms=8); ax.annotate("GYEC", gy, xytext=(5, 5), textcoords="offset points")
    for nom, (x0, y0, x1, y1) in ZONAS.items():
        ax.add_patch(plt.Rectangle((x0, y0), x1 - x0, y1 - y0, fill=False, ec="k", lw=0.7))
        ax.text(x0, y1 + 0.003, nom.split(" (")[0], fontsize=8)
    plt.colorbar(im, label="velocidad vertical (mm/año); negativo = baja, respecto al núcleo urbano", shrink=0.75)
    ax.set_title("Guayaquil, Durán y Samborondón: velocidad vertical InSAR 2016–2026\n"
                 "Sentinel-1 / LiCSAR, asc. + desc., coherencia ≥ 0,4, error ≤ 5 mm/año; relativa al núcleo urbano", fontsize=10)
    ax.set_xlabel("longitud"); ax.set_ylabel("latitud")
    fig.tight_layout(); fig.savefig(OUT / "f3f_mapa_vertical.png".replace(".", SUF + ".", 1), dpi=140)


if __name__ == "__main__":
    main()

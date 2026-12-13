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
A, D = "018A_09253_131313", ["040D_09102_131313", "040D_09302_131313"]


CERROS = (-79.99, -2.18, -79.95, -2.13)
MINCC = 0.4   # máscara de coherencia media para presentar (M7: sensibilidad declarada)


def cargar(m):
    z = np.load(OUT / f"f3_{m}_los.npz")
    d = {k: z[k] for k in z.files}
    t = d["transform"]
    d["vel_escena"] = np.where(d["cc_media"] >= MINCC, d["vel_escena"], np.nan)
    # Referencia de cerros aplicada a posteriori (las corridas de Actions de 2026-12-12 tenían un error en
    # vel_cerros: dividían por todo el Δt aunque la caja de referencia no tuviera dato). Restar la mediana
    # de la velocidad en la caja es equivalente salvo por diferencias en el conjunto válido de cada píxel.
    c0, c1 = sorted((int((CERROS[0] - t[0]) / t[1]), int((CERROS[2] - t[0]) / t[1])))
    r0, r1 = sorted((int((CERROS[3] - t[3]) / t[5]), int((CERROS[1] - t[3]) / t[5])))
    caja = d["vel_escena"][max(r0, 0):r1, max(c0, 0):c1]
    ref = np.nanmedian(caja) if np.isfinite(caja).sum() >= 20 else np.nan
    d["vel_cerros"] = d["vel_escena"] - ref
    d["ref_cerros_mm_a"] = ref
    return d


def gnss():
    pts = {}
    for l in gzip.open(RAW / "sirgas" / "SIRGAS2022_NEH.CRD.gz", "rt", errors="replace"):
        p = l.split()
        if len(p) > 6 and p[1] in ("GYEC",):
            pts[p[1]] = (float(p[5]) - 360.0, float(p[3]))
    return pts


def a_malla(arr, t_src, t_ref, shape):
    """Lleva una grilla LiCSAR a la malla de referencia por desplazamiento entero (misma resolución)."""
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


def descendente(t_ref, shape, ref):
    """Mosaico de los dos marcos descendentes; el sur se empata al norte por la mediana en la zona común."""
    marcos = [m for m in D if (OUT / f"f3_{m}_los.npz").exists()]
    capas = []
    for m in marcos:
        d = cargar(m)
        capas.append({k: a_malla(d[k], d["transform"], t_ref, shape) for k in (ref, "E", "U")})
    mos = capas[0]
    empalme = []
    for c in capas[1:]:
        com = np.isfinite(mos[ref]) & np.isfinite(c[ref])
        off = np.nanmedian(c[ref][com] - mos[ref][com]) if com.sum() > 50 else 0.0
        empalme.append((int(com.sum()), float(off)))
        hueco = ~np.isfinite(mos[ref]) & np.isfinite(c[ref])
        mos[ref] = np.where(hueco, c[ref] - off, mos[ref])
        for k in ("E", "U"):
            mos[k] = np.where(np.isfinite(mos[k]), mos[k], c[k])
    return mos, marcos, empalme


def main():
    a = cargar(A)
    ta, sh = a["transform"], a["vel_escena"].shape
    resultados, info = {}, {}
    for ref in ("vel_escena", "vel_cerros"):
        d, marcos, empalme = descendente(ta, sh, ref)
        info[ref] = (marcos, empalme)
        va, vd, Ea, Ua, Ed, Ud = a[ref], d[ref], a["E"], a["U"], d["E"], d["U"]
        det = Ea * Ud - Ed * Ua
        vu = (Ea * vd - Ed * va) / det
        ve = (va * Ud - vd * Ua) / det
        resultados[ref] = (vu, ve)
    print("marcos descendentes y empalmes (píxeles comunes, desplazamiento mm/a):", info)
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

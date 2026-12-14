"""F3e — Velocidad LOS robusta por marco (método M7b, pasos 2-4) a partir de los recortes de f3d.

1. Referencia común: a cada interferograma se le resta la mediana de los píxeles "estables de coherencia"
   (coherencia media ≥ 0,5 en TODAS las geometrías disponibles). Sensibilidad: caja de cerros del oeste.
2. Saltos de fase: triángulos (A-B, B-C, A-C) presentes en la red; residuo r = d_AB + d_BC − d_AC por píxel;
   |r| > λ/4 marca los tres; un interferograma se descarta en un píxel si está marcado en ≥ 50 % de sus triángulos.
3. Velocidad por píxel: mínimos cuadrados d_ij = v·Δt_ij (sin término independiente), ≥ 40 interferogramas;
   error estándar a partir de los residuos.
Uso:  python scripts/f3e_sbas.py            (procesa todos los cache/recortes_*.npz presentes)
Salidas: results/f3e_<marco>.npz, results/f3e_resumen.csv
"""
import pathlib, itertools, json
import numpy as np, pandas as pd

R = pathlib.Path(__file__).resolve().parents[1]
CACHE, OUT = R / "cache", R / "results"
LAMBDA_MM = 55.465763
UMBRAL = LAMBDA_MM / 4
import os
MINN, CC_REF = int(os.environ.get("PRUEBA_MINN", 40)), 0.5
CERROS = (-79.99, -2.18, -79.95, -2.13)


def a_malla(arr, t_src, t_ref, shape):
    out = np.full(shape, np.nan, dtype="float32")
    dx = int(round((t_src[0] - t_ref[0]) / t_ref[1])); dy = int(round((t_src[3] - t_ref[3]) / t_ref[5]))
    h, w = arr.shape
    for r in range(h):
        rr = r + dy
        if 0 <= rr < shape[0]:
            c0, c1 = max(dx, 0), min(w + dx, shape[1])
            if c1 > c0:
                out[rr, c0:c1] = arr[r, c0 - dx:c1 - dx]
    return out


def triangulos(pares):
    idx = {p: i for i, p in enumerate(pares)}
    por_inicio = {}
    for p in pares:
        a, b = p.split("_"); por_inicio.setdefault(a, []).append(b)
    tri = []
    for a, bs in por_inicio.items():
        for b in bs:
            for c in por_inicio.get(b, []):
                if f"{a}_{c}" in idx:
                    tri.append((idx[f"{a}_{b}"], idx[f"{b}_{c}"], idx[f"{a}_{c}"]))
    return tri


def main():
    archivos = sorted(CACHE.glob("recortes_*.npz"))
    datos = {f.stem.replace("recortes_", ""): dict(np.load(f)) for f in archivos}
    marcos = list(datos)
    t_ref = datos[marcos[0]]["transform"]; sh = datos[marcos[0]]["disp_mm"].shape[1:]
    # máscara de referencia: coherencia media >= 0,5 en todas las geometrías (ascendente y descendente)
    ccm = {m: a_malla(d["cc"].astype("float32").mean(0) / 255.0, d["transform"], t_ref, sh) for m, d in datos.items()}
    asc = [m for m in marcos if m[3] == "A"]; desc = [m for m in marcos if m[3] == "D"]
    cc_a = np.nanmax(np.stack([ccm[m] for m in asc]), 0) if asc else np.zeros(sh)
    cc_d = np.nanmax(np.stack([ccm[m] for m in desc]), 0) if desc else np.zeros(sh)
    ref_mask = (cc_a >= CC_REF) & (cc_d >= CC_REF)
    filas = []
    for m, d in datos.items():
        D = d["disp_mm"].astype("float32"); t = d["transform"]; dt_ = d["dt_anios"]; pares = list(d["pares"])
        refm = a_malla(ref_mask.astype("float32"), t_ref, t, D.shape[1:]) > 0.5
        c0, c1 = sorted((int((CERROS[0] - t[0]) / t[1]), int((CERROS[2] - t[0]) / t[1])))
        r0, r1 = sorted((int((CERROS[3] - t[3]) / t[5]), int((CERROS[1] - t[3]) / t[5])))
        res = {}
        tri = triangulos(pares)
        for nombre_ref in ("comun", "cerros"):
            # 1) desplazamiento de referencia por interferograma (escalar)
            off = np.full(len(D), np.nan, dtype="float32")
            for k in range(len(D)):
                vals = D[k][refm] if nombre_ref == "comun" else D[k][max(r0, 0):r1, max(c0, 0):c1].ravel()
                vals = vals[np.isfinite(vals)]
                if len(vals) >= 20:
                    off[k] = np.median(vals)
            vel = np.full(D.shape[1:], np.nan, "float32"); se = vel.copy(); n = np.zeros(D.shape[1:], "int16")
            if nombre_ref == "comun":
                vel_sin = np.full(D.shape[1:], np.nan, "float32"); se_sin = np.full_like(vel_sin, np.nan)
            n_desc = n_val = 0
            # 2-3) por bloques de filas para acotar la memoria
            for f0 in range(0, D.shape[1], 25):
                X = D[:, f0:f0 + 25, :] - off[:, None, None]
                malo = np.zeros(X.shape, "uint16"); cuenta = np.zeros(X.shape, "uint16")
                for i, j, k in tri:
                    r = X[i] + X[j] - X[k]
                    ok = np.isfinite(r); bad = ok & (np.abs(r) > UMBRAL)
                    for q in (i, j, k):
                        cuenta[q] += ok; malo[q] += bad
                quitar = (cuenta > 0) & (malo * 2 >= cuenta) & np.isfinite(X)
                if nombre_ref == "comun":  # v11: velocidad sin filtro de saltos, misma referencia
                    v0 = np.isfinite(X); n0 = v0.sum(0)
                    sxy0 = np.nansum(X * dt_[:, None, None], 0); sxx0 = np.sum(np.where(v0, dt_[:, None, None] ** 2, 0), 0)
                    with np.errstate(all="ignore"):
                        vb0 = np.where(n0 >= MINN, sxy0 / sxx0, np.nan)
                        res0 = np.where(v0, X - vb0[None] * dt_[:, None, None], 0)
                        sb0 = np.sqrt(np.sum(res0 ** 2, 0) / np.maximum(n0 - 1, 1) / sxx0)
                        vel_sin[f0:f0 + 25] = vb0
                        se_sin[f0:f0 + 25] = np.where(n0 >= MINN, sb0, np.nan)  # v14: error propio sin filtro
                n_desc += int(quitar.sum()); n_val += int(np.isfinite(X).sum())
                Xl = np.where(quitar, np.nan, X)
                v = np.isfinite(Xl); nb = v.sum(0)
                sxy = np.nansum(Xl * dt_[:, None, None], 0); sxx = np.sum(np.where(v, dt_[:, None, None] ** 2, 0), 0)
                with np.errstate(all="ignore"):
                    vb = np.where(nb >= MINN, sxy / sxx, np.nan)
                    resid = np.where(v, Xl - vb[None] * dt_[:, None, None], 0)
                    sb = np.sqrt(np.sum(resid ** 2, 0) / np.maximum(nb - 1, 1) / sxx)
                vel[f0:f0 + 25] = vb; se[f0:f0 + 25] = np.where(nb >= MINN, sb, np.nan); n[f0:f0 + 25] = nb
            res[nombre_ref] = (vel, se, n, n_desc / max(n_val, 1), len(tri))
        vel, se, n, desc_frac, ntri = res["comun"]
        np.savez_compressed(OUT / f"f3e_{m}.npz", vel_comun=vel.astype("float32"), se_comun=se.astype("float32"),
                            vel_cerros=res["cerros"][0].astype("float32"), vel_sin_filtro=vel_sin.astype("float32"), se_sin_filtro=se_sin.astype("float32"), n=n.astype("int16"),
                            cc_media=(d["cc"].astype("float32").mean(0) / 255).astype("float32"),
                            E=d["E"], N=d["N"], U=d["U"], transform=t)
        filas.append(dict(marco=m, interferogramas=len(pares), triangulos=ntri, pixeles_ref_comun=int(refm.sum()),
                          fraccion_descartada_por_saltos=round(desc_frac, 3), pixeles_con_velocidad=int(np.isfinite(vel).sum()),
                          vel_p10=np.nanpercentile(vel, 10), vel_p50=np.nanpercentile(vel, 50), vel_p90=np.nanpercentile(vel, 90),
                          se_mediana=np.nanmedian(se)))
    S = pd.DataFrame(filas); S.to_csv(OUT / "f3e_resumen.csv", index=False, float_format="%.2f")
    print(S.to_string(index=False))


if __name__ == "__main__":
    main()

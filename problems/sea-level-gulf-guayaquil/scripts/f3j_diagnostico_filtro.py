"""v12: diagnóstico descriptivo de por qué el filtro de saltos de fase sesga la velocidad.

Para cada zona y marco compara la tasa (mm/año) de las observaciones que el filtro de
cierre de triángulos descarta frente a las que conserva, y la fracción descartada por mes.
Usa exactamente la misma referencia común y la misma regla de descarte que f3e_sbas.py.
"""
import pathlib, sys
import numpy as np, pandas as pd

R = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(R / "scripts"))
import f3e_sbas as E
from f3f_vertical import ZONAS as _Z
# se agrega el foco robusto principal de f3i (caja de ±0,015° alrededor de su centro)
ZONAS = dict(_Z, **{"foco robusto suroeste": (-79.9457, -2.2277, -79.9157, -2.1977)})

def caja_idx(t, x0, y0, x1, y1, shape):
    c0, c1 = sorted((int((x0 - t[0]) / t[1]), int((x1 - t[0]) / t[1])))
    r0, r1 = sorted((int((y1 - t[3]) / t[5]), int((y0 - t[3]) / t[5])))
    return slice(max(r0, 0), min(r1, shape[0])), slice(max(c0, 0), min(c1, shape[1]))

def main():
    datos = {f.stem.replace("recortes_", ""): dict(np.load(f)) for f in sorted(E.CACHE.glob("recortes_*.npz"))}
    marcos = list(datos)
    t_ref = datos[marcos[0]]["transform"]; sh = datos[marcos[0]]["disp_mm"].shape[1:]
    ccm = {m: E.a_malla(d["cc"].astype("float32").mean(0) / 255.0, d["transform"], t_ref, sh) for m, d in datos.items()}
    cc_a = np.nanmax(np.stack([ccm[m] for m in marcos if m[3] == "A"]), 0)
    cc_d = np.nanmax(np.stack([ccm[m] for m in marcos if m[3] == "D"]), 0)
    ref_mask = (cc_a >= E.CC_REF) & (cc_d >= E.CC_REF)
    filas, meses = [], []
    for m, d in datos.items():
        D = d["disp_mm"].astype("float32"); t = d["transform"]; dt_ = d["dt_anios"]; pares = list(d["pares"])
        mes = np.array([int(p[4:6]) for p in pares])
        refm = E.a_malla(ref_mask.astype("float32"), t_ref, t, D.shape[1:]) > 0.5
        off = np.full(len(D), np.nan, "float32")
        for k in range(len(D)):
            v = D[k][refm]; v = v[np.isfinite(v)]
            if len(v) >= 20: off[k] = np.median(v)
        tri = E.triangulos(pares)
        for zona, bb in ZONAS.items():
            rs, cs = caja_idx(t, *bb, D.shape[1:])
            X = D[:, rs, cs] - off[:, None, None]
            if X.size == 0 or not np.isfinite(X).any():
                continue
            malo = np.zeros(X.shape, "uint16"); cuenta = np.zeros(X.shape, "uint16")
            for i, j, k in tri:
                r = X[i] + X[j] - X[k]; ok = np.isfinite(r); bad = ok & (np.abs(r) > E.UMBRAL)
                for q in (i, j, k):
                    cuenta[q] += ok; malo[q] += bad
            quitar = (cuenta > 0) & (malo * 2 >= cuenta) & np.isfinite(X)
            valido = np.isfinite(X)
            tasa = X / dt_[:, None, None]
            ccz = d["cc"][:, rs, cs].astype("float32").mean() / 255
            filas.append(dict(zona=zona, marco=m, coherencia_media=round(float(ccz), 3),
                              obs=int(valido.sum()), fraccion_descartada=round(float(quitar.sum() / valido.sum()), 3),
                              tasa_conservadas=round(float(np.nanmean(np.where(valido & ~quitar, tasa, np.nan))), 2),
                              tasa_descartadas=round(float(np.nanmean(np.where(quitar, tasa, np.nan))), 2) if quitar.any() else np.nan,
                              dt_medio_descartadas=round(float(np.nanmean(np.where(quitar, dt_[:, None, None], np.nan))), 3) if quitar.any() else np.nan,
                              dt_medio_conservadas=round(float(np.nanmean(np.where(valido & ~quitar, dt_[:, None, None], np.nan))), 3)))
            for mm in range(1, 13):
                sel = mes == mm
                nv = valido[sel].sum()
                if nv:
                    meses.append(dict(zona=zona, marco=m, mes=mm, obs=int(nv),
                                      fraccion_descartada=round(float(quitar[sel].sum() / nv), 3),
                                      tasa_media=round(float(np.nanmean(np.where(valido[sel], tasa[sel], np.nan))), 1)))
    F = pd.DataFrame(filas); F.to_csv(E.OUT / "f3j_diagnostico.csv", index=False)
    M = pd.DataFrame(meses); M.to_csv(E.OUT / "f3j_por_mes.csv", index=False)
    print(F.to_string(index=False))
    print(M[M.zona.str.startswith("Samborond")].pivot(index="mes", columns="marco", values="fraccion_descartada").to_string())

if __name__ == "__main__":
    main()

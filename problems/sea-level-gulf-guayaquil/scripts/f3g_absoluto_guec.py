"""F3g — Paso del InSAR vertical relativo a absoluto con la antena GNSS GUEC (pre-registro v9).
Uso: python scripts/f3g_absoluto_guec.py   Salidas: results/f3g_absoluto.json, results/f3g_zonas_absoluto.csv
"""
import gzip, json, pathlib, sys
import numpy as np, pandas as pd
R = pathlib.Path(__file__).resolve().parents[1]
OUT, RAW = R / "results", R / "data" / "raw"
sys.path.insert(0, str(pathlib.Path(__file__).parent))
from f3f_vertical import ZONAS, caja

def sirgas(est):
    pos = vel = None
    for l in gzip.open(RAW / "sirgas" / "SIRGAS2022_NEH.CRD.gz", "rt", errors="replace"):
        p = l.split()
        if len(p) > 6 and p[1] == est:
            pos = (float(p[5]) - 360.0, float(p[3]))
    for l in gzip.open(RAW / "sirgas" / "SIRGAS2022_NEH.VEL.gz", "rt", errors="replace"):
        p = l.split()
        if len(p) >= 12 and p[1] == est:
            # v14: SIRGAS2022 da la misma velocidad en todos los tramos; se toma la mayor sigma (conservador)
            v_, s_ = float(p[7]) * 1000, float(p[8]) * 1000
            vel = (v_, s_) if vel is None else (v_, max(vel[1], s_))
    return pos, vel


def ventana(lonlat, vz, t, k=2):
    c, r = int((lonlat[0] - t[0]) / t[1]), int((lonlat[1] - t[3]) / t[5])
    w = vz[max(r - k, 0):r + k + 1, max(c - k, 0):c + k + 1]
    return w[np.isfinite(w)]


def main():
    z = np.load(OUT / "f3f_vertical.npz"); t = z["transform"]
    vz = np.where(z["fiable"], z["vu"], np.nan)


    pg, (vg, sg) = sirgas("GUEC")
    w = ventana(pg, vz, t)
    if len(w) < 5:
        w = ventana(pg, vz, t, k=4)
    mad = 1.4826 * np.median(np.abs(w - np.median(w)))
    off = vg - np.median(w)
    s_off = float(np.hypot(sg, mad / np.sqrt(len(w))))
    py, (vy, sy) = sirgas("GYEC")
    wy = ventana(py, vz, t)
    res = dict(GUEC_lonlat=pg, GUEC_gnss=vg, GUEC_sigma=sg, pixeles_ventana=int(len(w)), insar_rel_mediana_GUEC=float(np.median(w)),
               desplazamiento_rel_a_abs=float(off), sigma_desplazamiento=s_off,
               GYEC_insar_absoluto=float(np.median(wy) + off) if len(wy) else None, GYEC_gnss_2008_2014=vy, GYEC_sigma=sy)
    (OUT / "f3g_absoluto.json").write_text(json.dumps(res, indent=1)); print(json.dumps(res, indent=1))
    Z = pd.read_csv(OUT / "f3f_zonas.csv")
    Z["vertical_absoluto_mm_a"] = Z.vertical_mediana_fiable + off
    Z["sigma_ancla"] = s_off
    Z[["zona", "vertical_mediana_fiable", "vertical_absoluto_mm_a", "sigma_ancla", "confiable"]].to_csv(OUT / "f3g_zonas_absoluto.csv", index=False, float_format="%.2f")
    F = pd.read_csv(OUT / "f3f_focos.csv"); F["vertical_absoluto_mm_a"] = F.vertical_mediana_mm_a + off
    F.to_csv(OUT / "f3g_focos_absoluto.csv", index=False, float_format="%.1f")
    print(Z[["zona", "vertical_mediana_fiable", "vertical_absoluto_mm_a", "confiable"]].to_string(index=False))
    print(F.head(4).to_string(index=False))


if __name__ == "__main__":
    main()

"""F13b: corrección del ciclo diario de la HR de ERA5 hora por hora, por región,
con validación dejando fuera la celda de la estación objetivo.

Para cada estación ISD de F7e (36, mismas exclusiones) y cada hora local h
(UTC-5): sesgo b_s(h) = media(HR_ERA5 - HR_ISD) en las horas con observación
(>= 30 observaciones en esa hora, 2015-2024).
Modelo regional por hora: b_R(h) = mediana de b_s(h) de las estaciones de la
región (sin las de la celda objetivo); si en una hora no hay estaciones, se usa la
mediana de todas las horas de la región.
TOW corregido = horas con HR_ERA5 - b_R(h) > 80 % y T > 0 °C (todas las horas del
período), normalizado a 8760 h.
Comparado con: (a) sin corrección; (b) corrección constante de F7e/F8b (sierra);
(c) esta corrección horaria (todas las regiones).
Validación: estaciones con TOW medido (F7d, 2015-2024, años válidos) y estaciones
MICAT 1993-1994 (TDH de la tesis; San Cristóbal excluida por ser celda de mar).
Salida: results/f13/validacion.csv, results/f13/sesgo_horario_region.csv
"""
import sys, os, glob, gzip
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "src"))
import numpy as np
import pandas as pd
from era5_ncar import LAT, LON
from iso9223 import rh_magnus, nivel_tow
from geo import celda, region

AQUI = os.path.dirname(__file__)
R = os.path.join(AQUI, "..", "results")
inv = np.load(os.path.join(AQUI, "..", "data", "era5_invariantes.npz"))

# ERA5 horario en celdas
era = {}
for f in sorted(glob.glob(os.path.join(R, "f13a", "*.npz"))):
    z = np.load(f); ym = os.path.basename(f)[:6]
    era[ym] = (z["T"].astype(float), z["RH"].astype(float))
    cs = [tuple(c) for c in z["celdas"]]
col = {c: k for k, c in enumerate(cs)}

e = pd.read_csv(os.path.join(R, "f7e", "sesgo_loo.csv"), dtype={"usaf": str, "wban": str})


def pares(usaf, wban, lat, lon, anios):
    """Pares (hora local, HR ISD, HR ERA5) en las horas con observación."""
    i, j = celda(lat, lon, LAT, LON, inv["lsm"]); k = col[(int(i), int(j))]
    out = []
    for y in anios:
        f = os.path.join(AQUI, "..", "data", "isd", f"{usaf}-{wban}-{y}.gz")
        if not os.path.exists(f):
            continue
        with gzip.open(f, "rt") as fh:
            x = pd.read_csv(fh, sep=r"\s+", header=None, usecols=range(6), names=["y", "m", "d", "h", "T", "Td"])
        x = x[(x["T"] != -9999) & (x["Td"] != -9999)]
        for m, g in x.groupby("m"):
            ym = f"{y}{m:02d}"
            if ym not in era:
                continue
            Te, He = era[ym]
            t = ((g.d.values - 1) * 24 + g.h.values).astype(int)
            ok = t < Te.shape[0]
            rh = np.minimum(rh_magnus(g["T"].values[ok] / 10 + 273.15, g["Td"].values[ok] / 10 + 273.15), 100)
            out.append(np.c_[(g.h.values[ok] - 5) % 24, rh, He[t[ok], k]])
    return np.vstack(out) if out else np.zeros((0, 3))


# sesgo horario por estación
B = {}
for _, s in e.iterrows():
    p = pares(s.usaf, s.wban, s.lat, s.lon, range(2015, 2025))
    b = np.full(24, np.nan)
    for h in range(24):
        q = p[p[:, 0] == h]
        if len(q) >= 30:
            b[h] = (q[:, 2] - q[:, 1]).mean()
    B[(s.usaf, s.wban)] = b
e["celda"] = e.era5_lat.round(2).astype(str) + "," + e.era5_lon.round(2).astype(str)


def sesgo_region(reg, excluir_celda):
    sel = e[(e.region == reg) & (e.celda != excluir_celda)]
    M = np.array([B[(u, w)] for u, w in zip(sel.usaf, sel.wban)])
    if M.size == 0:
        return np.zeros(24)
    resto = np.nanmedian(M)
    con_dato = (~np.isnan(M)).any(axis=0)  # evita la mediana de columnas vacías (aviso)
    b = np.full(24, resto)
    b[con_dato] = np.nanmedian(M[:, con_dato], axis=0)
    return b


# tabla de sesgo horario por región (con todas las estaciones)
tab = pd.DataFrame({reg: sesgo_region(reg, None) for reg in sorted(e.region.unique())})
tab.index.name = "hora_local"
os.makedirs(os.path.join(R, "f13"), exist_ok=True)
tab.to_csv(os.path.join(R, "f13", "sesgo_horario_region.csv"), float_format="%.2f")


def tow_corr(lat, lon, anios, b_h, D_const):
    i, j = celda(lat, lon, LAT, LON, inv["lsm"]); k = col[(int(i), int(j))]
    n = w0 = wc = wh = 0
    for y in anios:
        for m in range(1, 13):
            ym = f"{y}{m:02d}"
            if ym not in era:
                continue
            Te, He = era[ym]
            hl = (np.arange(Te.shape[0]) % 24 - 5) % 24
            t, h = Te[:, k], He[:, k]
            n += len(t)
            w0 += ((h > 80) & (t > 0)).sum()
            wc += ((h - D_const > 80) & (t > 0)).sum()
            wh += ((h - b_h[hl] > 80) & (t > 0)).sum()
    return w0 / n * 8760, wc / n * 8760, wh / n * 8760


filas = []
D_sierra_todos = float(e[e.region == "Sierra"].sesgo.median())
t7 = pd.read_csv(os.path.join(R, "f7", "tow_estratificado_estaciones.csv"), dtype={"usaf": str, "wban": str})
for _, s in t7.iterrows():
    if s.nombre == "GENERAL RIVADENEIRA":
        continue
    reg = region(s.lat, s.lon, s.elev)
    i, j = celda(s.lat, s.lon, LAT, LON, inv["lsm"]); cel = f"{round(LAT[i], 2)},{round(LON[j], 2)}"
    otras = e[(e.region == "Sierra") & (e.celda != cel)]
    Dc = float(otras.sesgo.median()) if reg == "Sierra" else 0.0
    t0, tc, th = tow_corr(s.lat, s.lon, range(2015, 2025), sesgo_region(reg, cel), Dc)
    filas.append(dict(conjunto="ISD 2015-2024", sitio=s.nombre, region=reg, medido=s.TOW_isd, sin_corr=t0, constante=tc, horaria=th))
mi = pd.read_csv(os.path.join(AQUI, "..", "data", "micat_ecuador_1993_94.csv"))
for _, s in mi[mi.estacion != "San Cristobal"].iterrows():
    reg = region(s.lat, s.lon, s.alt_m)
    i, j = celda(s.lat, s.lon, LAT, LON, inv["lsm"]); cel = f"{round(LAT[i], 2)},{round(LON[j], 2)}"
    otras = e[(e.region == "Sierra") & (e.celda != cel)]
    Dc = float(otras.sesgo.median()) if reg == "Sierra" else 0.0
    t0, tc, th = tow_corr(s.lat, s.lon, [1993, 1994], sesgo_region(reg, cel), Dc)
    filas.append(dict(conjunto="MICAT 1993-1994", sitio=s.estacion, region=reg, medido=s.TDH_h, sin_corr=t0, constante=tc, horaria=th))
v = pd.DataFrame(filas)
for c in ("sin_corr", "constante", "horaria"):
    v[f"nivel_{c}"] = [nivel_tow(a) for a in v[c]]
v["nivel_medido"] = [nivel_tow(a) for a in v.medido]
v.to_csv(os.path.join(R, "f13", "validacion.csv"), index=False, float_format="%.4g")
pd.set_option("display.width", 220)
print(tab.round(1).T.to_string())
print(v.round(0).to_string(index=False))
for c in ("sin_corr", "constante", "horaria"):
    err = (v[c] - v.medido).abs()
    print(f"{c}: error absoluto medio {err.mean():.0f} h (sierra {err[v.region == 'Sierra'].mean():.0f}, costa {err[v.region == 'Costa'].mean():.0f}); "
          f"nivel tau igual {int((v['nivel_' + c] == v.nivel_medido).sum())}/{len(v)}")

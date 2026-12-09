"""F3: ¿acierta la ISO 9223:2012 en las 5 estaciones ecuatorianas del MICAT?

Prueba A (FDR pura): T, HR, Pd y Sd MEDIDOS en la estación (tesis Quito Toro
1994) -> FDR ISO (ec. 1 y 2) -> pérdida estimada vs pérdida MEDIDA (1 año).
Prueba B (cadena de escritorio): T y HR de ERA5 (celda de tierra más cercana,
media 1993-1994) + Pd y Sd medidos -> lo mismo. Mide cuánto se pierde al
reemplazar la meteorología local por un reanálisis. Requiere los agregados
results/era5_mensual/1993*.npz y 1994*.npz (si faltan, se omite).
Prueba C: tiempo de humectación ERA5 vs TDH medido en la estación.

Salida: results/f3/validacion_micat.csv y resumen en pantalla.
"""
import sys, os, glob, math
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "src"))
import numpy as np
import pandas as pd
from iso9223 import (r_acero, r_zinc, categoria, nivel_tow, nivel_so2, nivel_cl,
                     fuera_de_rango, INC_EST, CATS)

AQUI = os.path.dirname(__file__)
d = pd.read_csv(os.path.join(AQUI, "..", "data", "micat_ecuador_1993_94.csv"))
for m in ("acero", "zinc"):
    d[f"{m}_med"] = (d[f"{m}_p1"] + d[f"{m}_p2"] + d[f"{m}_p3"]) / 3


def era5_periodo(anios):
    fs = sorted(f for a in anios for f in glob.glob(os.path.join(AQUI, "..", "results", "era5_mensual", f"{a}*.npz")))
    if len(fs) != 12 * len(anios):
        return None
    acc = None
    for f in fs:
        z = np.load(f)
        if acc is None:
            acc = {k: z[k].copy() for k in ("n", "tow", "sumT", "sumRH")}
            lat, lon = z["lat"], z["lon"]
        else:
            for k in acc:
                acc[k] += z[k]
    ny = len(anios)
    return dict(lat=lat, lon=lon, T=acc["sumT"] / acc["n"], RH=acc["sumRH"] / acc["n"],
                tow=acc["tow"] / ny)


inv = np.load(os.path.join(AQUI, "..", "data", "era5_invariantes.npz"))
E = era5_periodo([1993, 1994])


def celda_tierra(lat, lon, radio=0.3):
    """Celda ERA5 más cercana con lsm >= 0,5 dentro de `radio` grados; si no hay
    (islas pequeñas como San Cristóbal), la celda con más tierra dentro del radio."""
    LA, LO = np.meshgrid(inv["lat"], inv["lon"], indexing="ij")
    dist = np.hypot(LA - lat, (LO - lon) * math.cos(math.radians(lat)))
    d1 = np.where(inv["lsm"] >= 0.5, dist, np.inf)
    if d1.min() <= radio:
        return np.unravel_index(np.argmin(d1), d1.shape)
    l2 = np.where(dist <= radio, inv["lsm"], -1)
    return np.unravel_index(np.argmax(l2), l2.shape)


filas = []
for _, r in d.iterrows():
    f = dict(estacion=r.estacion, T=r.T_C, HR=r.HR_pct, Pd=r.Pd_mgm2d, Sd=r.Sd_mgm2d,
             TDH_med=r.TDH_h, tau_med=nivel_tow(r.TDH_h), P=nivel_so2(r.Pd_mgm2d), S=nivel_cl(r.Sd_mgm2d),
             fuera_rango_A=",".join(fuera_de_rango(r.T_C, r.HR_pct, r.Pd_mgm2d, r.Sd_mgm2d)) or "-")
    for m, fn in (("acero", r_acero), ("zinc", r_zinc)):
        est = fn(r.T_C, r.HR_pct, r.Pd_mgm2d, r.Sd_mgm2d)
        f[f"{m}_med"] = r[f"{m}_med"]
        f[f"{m}_A"] = est
        f[f"{m}_A_ratio"] = est / r[f"{m}_med"]
        f[f"{m}_A_dentro_banda"] = INC_EST[0] <= r[f"{m}_med"] / est <= INC_EST[1]
        f[f"cat_{m}_med"] = categoria(r[f"{m}_med"], m)
        f[f"cat_{m}_A"] = categoria(est, m)
    # Diagnóstico: ¿qué depósito de SO2 haría falta para que la FDR del acero
    # iguale lo medido (con T, HR y Sd medidos)? Bisección en escala log.
    a, b = 1e-3, 1e5
    if r_acero(r.T_C, r.HR_pct, a, r.Sd_mgm2d) < r.acero_med < r_acero(r.T_C, r.HR_pct, b, r.Sd_mgm2d):
        for _ in range(200):
            c = math.sqrt(a * b)
            if r_acero(r.T_C, r.HR_pct, c, r.Sd_mgm2d) < r.acero_med:
                a = c
            else:
                b = c
        f["Pd_necesario_acero"] = math.sqrt(a * b)
    else:
        f["Pd_necesario_acero"] = float("nan")  # ni con Pd mínimo baja hasta lo medido
    if E is not None:
        i, j = celda_tierra(r.lat, r.lon)
        # [SUPUESTO] corrección de T por altura con gradiente de la atmósfera
        # estándar, 6,5 K/km (la celda de 0,25° no tiene la altura de la estación)
        Te = E["T"][i, j] + 0.0065 * (inv["z_m"][i, j] - r.alt_m)
        RHe, towe = E["RH"][i, j], E["tow"][i, j]
        f.update(era5_lat=E["lat"][i], era5_lon=E["lon"][j], era5_z=inv["z_m"][i, j],
                 era5_lsm=inv["lsm"][i, j], T_era5_sin_corr=E["T"][i, j], T_era5=Te, HR_era5=RHe, TOW_era5=towe,
                 tau_era5=nivel_tow(towe))
        for m, fn in (("acero", r_acero), ("zinc", r_zinc)):
            est = fn(Te, RHe, r.Pd_mgm2d, r.Sd_mgm2d)
            f[f"{m}_B"] = est
            f[f"{m}_B_ratio"] = est / r[f"{m}_med"]
            f[f"cat_{m}_B"] = categoria(est, m)
    filas.append(f)

o = pd.DataFrame(filas)
os.makedirs(os.path.join(AQUI, "..", "results", "f3"), exist_ok=True)
o.to_csv(os.path.join(AQUI, "..", "results", "f3", "validacion_micat.csv"), index=False, float_format="%.4g")

pd.set_option("display.width", 220)
print("Prueba A: FDR ISO 9223 con datos ambientales MEDIDOS")
print(o[["estacion", "T", "HR", "Pd", "Sd", "fuera_rango_A", "acero_med", "acero_A", "acero_A_ratio",
         "cat_acero_med", "cat_acero_A", "zinc_med", "zinc_A", "zinc_A_ratio", "cat_zinc_med", "cat_zinc_A"]].round(3).to_string(index=False))
print("\nPd (SO2) que haría falta para que la FDR del acero dé lo medido (nan = sobreestima aun con Pd->0):")
print(o[["estacion", "Pd", "Pd_necesario_acero"]].round(2).to_string(index=False))
for m in ("acero", "zinc"):
    lr = np.log(o[f"{m}_A_ratio"])
    print(f"{m}: razón estimada/medida, media geométrica = {math.exp(lr.mean()):.3f}; "
          f"aciertos de categoría = {(o[f'cat_{m}_med'] == o[f'cat_{m}_A']).sum()}/5; "
          f"medida dentro de la banda -33/+50 % = {o[f'{m}_A_dentro_banda'].sum()}/5")
if E is not None:
    print("\nPrueba B: T (corregida por altura) y HR de ERA5 (1993-1994) + Pd, Sd medidos")
    print(o[["estacion", "era5_lat", "era5_lon", "era5_z", "era5_lsm", "T", "T_era5_sin_corr", "T_era5", "HR", "HR_era5",
             "acero_B", "acero_B_ratio", "cat_acero_B", "zinc_B", "zinc_B_ratio", "cat_zinc_B"]].round(3).to_string(index=False))
    for m in ("acero", "zinc"):
        lr = np.log(o[f"{m}_B_ratio"])
        print(f"{m}: media geométrica estimada/medida = {math.exp(lr.mean()):.3f}; "
              f"aciertos de categoría = {(o[f'cat_{m}_med'] == o[f'cat_{m}_B']).sum()}/5")
    print("\nPrueba C: tiempo de humectación")
    print(o[["estacion", "TDH_med", "tau_med", "TOW_era5", "tau_era5"]].round(0).to_string(index=False))
else:
    print("\n(ERA5 1993-1994 aún no disponible: pruebas B y C omitidas)")

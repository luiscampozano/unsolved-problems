"""F10b: FDR ISO 9223 del acero en el gradiente costero de Puerto López (2016-17).
Entradas medidas: acero (Tabla 5), cloruros por placa seca (Fig. 3, digitalizada),
T = 24 °C y HR = 92 % (medias del área, texto del artículo).
Supuestos:
  - Pd (SO2) no medido: 1,5 mg/(m²·d) (fondo MICAT); sensibilidad 0,7 y 5.
  - La ISO 9223 usa cloruros por candela húmeda (Tabla B.4, nota 1). Se prueban
    (A) el valor de placa seca tal cual y (B) convertido a candela húmeda con el
    factor 2,40 = 148,00/61,66, razón medida en el mismo litoral de Manabí por
    CENIC 2016 (Los Caras, Tabla 4: vela húmeda / vela seca).
Sensibilidad a la humedad: (C) T y HR de la celda ERA5 (dic-2016 a nov-2017,
agregados de F1) y HR que haría falta para igualar lo medido (caso A, Pd = 1,5).
Salida: results/f10/fdr_puerto_lopez.csv
"""
import sys, os, math
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "src"))
import numpy as np
import pandas as pd
from iso9223 import r_acero, categoria

AQUI = os.path.dirname(__file__)
a = pd.read_csv(os.path.join(AQUI, "..", "data", "puerto_lopez_acero_tabla5.csv"))
c = pd.read_csv(os.path.join(AQUI, "..", "data", "puerto_lopez_cl_fig3.csv"), comment="#")
d = a.merge(c, on=["oes", "distancia_m"])
d["acero_med"] = (d.acero_r1_um + d.acero_r2_um + d.acero_r3_um) / 3
T, H, F = 24.0, 92.0, 148.00 / 61.66
filas = []
for _, r in d.iterrows():
    for Pd in (0.7, 1.5, 5.0):
        for caso, Sd in (("A placa seca", r.cl_placa_seca_mgm2d), ("B candela equiv.", r.cl_placa_seca_mgm2d * F)):
            est = r_acero(T, H, Pd, Sd)
            filas.append(dict(oes=r.oes, distancia_m=r.distancia_m, Pd=Pd, caso=caso, Sd=Sd, acero_med=r.acero_med,
                              acero_FDR=est, razon=est / r.acero_med, cat_med=categoria(r.acero_med, "acero"),
                              cat_FDR=categoria(est, "acero")))
o = pd.DataFrame(filas)
os.makedirs(os.path.join(AQUI, "..", "results", "f10"), exist_ok=True)
o.to_csv(os.path.join(AQUI, "..", "results", "f10", "fdr_puerto_lopez.csv"), index=False, float_format="%.4g")
pd.set_option("display.width", 200)
print(o[o.Pd == 1.5].round(2).to_string(index=False))
# (C) ERA5 en la celda del área (1°33'32"S 80°48'38"W)
import glob
from era5_ncar import LAT, LON
from geo import celda
inv = np.load(os.path.join(AQUI, "..", "data", "era5_invariantes.npz"))
i, j = celda(-1.5589, -80.8106, LAT, LON, inv["lsm"])
n = sT = sH = 0
for ym in ["2016" + "12"] + [f"2017{m:02d}" for m in range(1, 12)]:
    z = np.load(os.path.join(AQUI, "..", "results", "era5_mensual", f"{ym}.npz")) if os.path.exists(os.path.join(AQUI, "..", "results", "era5_mensual", f"{ym}.npz")) else None
    if z is None:
        n = None; break
    n += z["n"][i, j]; sT += z["sumT"][i, j]; sH += z["sumRH"][i, j]
if n:
    Te, He = sT / n, sH / n
    print(f"(C) celda ERA5 {LAT[i]},{LON[j]}: T={Te:.1f} °C, HR={He:.1f} %")
else:
    print("(C) ERA5 dic-2016..nov-2017 no está en results/era5_mensual (F1 cubre 2015-2024: revisar)")
# HR que iguala lo medido (caso A, Pd 1,5)
for _, r in d[d.distancia_m > 0].iterrows():
    lo, hi = 30.0, 100.0
    for _ in range(100):
        mid = (lo + hi) / 2
        if r_acero(T, mid, 1.5, r.cl_placa_seca_mgm2d) < r.acero_med:
            lo = mid
        else:
            hi = mid
    print(f"  {r.oes}: HR que iguala lo medido (placa seca, Pd 1,5) = {mid:.1f} %")
for (Pd, caso), g in o.groupby(["Pd", "caso"]):
    gg = g[g.distancia_m > 0]  # tierra firme (OES-2..7)
    print(f"Pd={Pd} {caso}: tierra firme n={len(gg)}, media geom. razón {math.exp(np.log(gg.razon).mean()):.2f}, "
          f"aciertos {int((gg.cat_med == gg.cat_FDR).sum())}/{len(gg)}; OES-1 razón {g[g.distancia_m < 0].razon.iloc[0]:.2f} "
          f"({g[g.distancia_m < 0].cat_FDR.iloc[0]} vs {g[g.distancia_m < 0].cat_med.iloc[0]})")

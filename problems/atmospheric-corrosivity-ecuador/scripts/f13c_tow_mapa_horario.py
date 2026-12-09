"""F13c: TOW por celda (400 celdas del Ecuador) con la corrección elegida en F13b:
sierra, HR - b_sierra(h) por hora local (results/f13/sesgo_horario_region.csv);
costa, oriente y Galápagos sin corrección.
Banda [SUPUESTO]: desplazamiento adicional de +-MAE de F7e (sierra 3,94; costa 3,61;
oriente 3,00; Galápagos 3,60 puntos de HR).
Uso: python scripts/f13c_tow_mapa_horario.py --shard i --nshards 8
Salida: results/f13c/AAAAMM.npz (idx, n, moj0, moj, moj_bajo, moj_alto)
"""
import sys, os, argparse
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "src"))
import numpy as np
import pandas as pd
from era5_ncar import leer_mes, LAT, LON
from iso9223 import rh_magnus
from geo import mascara_ecuador, region

AQUI = os.path.dirname(__file__)
MESES = [(y, m) for y in range(2015, 2025) for m in range(1, 13)]
ap = argparse.ArgumentParser()
ap.add_argument("--shard", type=int, default=0); ap.add_argument("--nshards", type=int, default=1); ap.add_argument("--solo", default="")
a = ap.parse_args()
lista = [ym for k, ym in enumerate(MESES) if k % a.nshards == a.shard]
if a.solo:
    lista = [(int(a.solo[:4]), int(a.solo[4:]))]
inv = np.load(os.path.join(AQUI, "..", "data", "era5_invariantes.npz"))
m, _ = mascara_ecuador(LAT, LON)
idx = np.flatnonzero(m); ii, jj = np.unravel_index(idx, m.shape)
reg = np.array([region(LAT[i], LON[j], inv["z_m"][i, j]) for i, j in zip(ii, jj)])
b = pd.read_csv(os.path.join(AQUI, "..", "results", "f13", "sesgo_horario_region.csv"), index_col=0)["Sierra"].values
MAE = {"Sierra": 3.94, "Costa": 3.61, "Oriente": 3.00, "Galapagos": 3.60}
mae = np.array([MAE[r] for r in reg])
sierra = reg == "Sierra"
D = os.path.join(AQUI, "..", "results", "f13c"); os.makedirs(D, exist_ok=True)
for y, mes in lista:
    T = leer_mes("2t", y, mes); Td = leer_mes("2d", y, mes)
    RH = np.minimum(rh_magnus(T, Td), 100.0).reshape(T.shape[0], -1)[:, idx]
    Tc = (T - 273.15).reshape(T.shape[0], -1)[:, idx]
    hl = (np.arange(T.shape[0]) % 24 - 5) % 24
    shift = np.where(sierra[None, :], b[hl][:, None], 0.0)
    rc = RH - shift
    cal = Tc > 0
    np.savez_compressed(os.path.join(D, f"{y}{mes:02d}.npz"), idx=idx, n=T.shape[0],
                        moj0=((RH > 80) & cal).sum(0), moj=((rc > 80) & cal).sum(0),
                        moj_bajo=((rc - mae > 80) & cal).sum(0), moj_alto=((rc + mae > 80) & cal).sum(0))
    print(f"{y}-{mes:02d}", flush=True)

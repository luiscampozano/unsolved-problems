"""F3c — Lluvia mensual CHIRPS v2.0 (UCSB; combina satélite con pluviómetros,
mejor que ERA5 en los Andes) 1981–2025, promediada sobre una CAJA aproximada de
la cuenca alta de cada central. Fuente: IRI Data Library (Columbia), que
permite recortar la región sin bajar el archivo global.

SUPUESTO declarado: las cajas son aproximaciones rectangulares de cada cuenca
(no polígonos). Se validan SIN elegir nada con los datos: se mide la
correlación entre la lluvia de la caja (con 0–2 meses de desfase) y el
caudal observado de CENACE 2012–2025; si la correlación de anomalías es baja,
la caja no representa bien la cuenca y se marca.

Salidas: data/raw/chirps/chirps_ecuador_sur_centro.nc (crudo, recorte),
         results/chirps_cuencas_mensual.csv, results/f3c_validacion.csv
"""
from pathlib import Path
import numpy as np, pandas as pd, requests
from scipy.io import netcdf_file

BASE = Path(__file__).resolve().parents[1]
RAW = BASE / "data/raw/chirps"; RAW.mkdir(parents=True, exist_ok=True)
NC = RAW / "chirps_ecuador_sur_centro.nc"
URL = ("https://iridl.ldeo.columbia.edu/SOURCES/.UCSB/.CHIRPS/.v2p0/.monthly/.global/.precipitation/"
       "X/-80.0/-77.5/RANGEEDGES/Y/-4.4/0.2/RANGEEDGES/T/(Jan%201981)/(Dec%202025)/RANGEEDGES/data.nc")
CAJAS = {  # (lon_min, lon_max, lat_min, lat_max) — SUPUESTO
    "Paute natural": (-79.30, -78.55, -3.20, -2.50),
    "Coca Codo Sinclair": (-78.30, -77.60, -0.60, 0.10),
    "Agoyán": (-79.00, -78.30, -1.80, -0.60),
    "Delsitanisagua": (-79.30, -78.80, -4.30, -3.60),
    "Daule-Peripa": (-79.80, -79.30, -0.90, -0.10),
    "Minas San Francisco": (-79.60, -78.90, -3.50, -3.00),
}
if not NC.exists():
    r = requests.get(URL, timeout=900); r.raise_for_status(); NC.write_bytes(r.content)
f = netcdf_file(NC, "r", mmap=False)
X, Y, T = f.variables["X"][:], f.variables["Y"][:], f.variables["T"][:]
P = f.variables["precipitation"][:].astype(float)       # (T, Y, X) mm/mes
fill = getattr(f.variables["precipitation"], "missing_value", None)
if fill is not None:
    P[P == fill] = np.nan
P[P < 0] = np.nan
fechas = pd.date_range("1960-01-01", periods=int(T.max()) + 1, freq="MS")[T.astype(int)]
filas = []
for c, (x0, x1, y0, y1) in CAJAS.items():
    mx, my = (X >= x0) & (X <= x1), (Y >= y0) & (Y <= y1)
    serie = np.nanmean(P[:, my][:, :, mx], axis=(1, 2))
    filas += [(c, d.year, d.month, v) for d, v in zip(fechas, serie)]
ch = pd.DataFrame(filas, columns=["central", "anio", "mes", "lluvia_mm"])
ch.to_csv(BASE / "results/chirps_cuencas_mensual.csv", index=False, float_format="%.2f")

obs = pd.read_csv(BASE / "results/caudal_mensual_maestra.csv")
val = []
for c in CAJAS:
    o = obs[obs.central == c].set_index(["anio", "mes"]).q_m3s
    l = ch[ch.central == c].set_index(["anio", "mes"]).lluvia_mm
    for lag in range(3):
        ll = l.copy(); ll.index = [(a + (m + lag - 1) // 12, (m + lag - 1) % 12 + 1) for a, m in l.index]
        j = pd.concat([o.rename("q"), ll.rename("p")], axis=1).dropna()
        if len(j) < 24:
            continue
        an = lambda s: s - s.groupby(level=1).transform("mean")
        val.append((c, lag, len(j), np.corrcoef(j.q, j.p)[0, 1], np.corrcoef(an(j.q), an(j.p))[0, 1]))
v = pd.DataFrame(val, columns=["central", "desfase_meses", "n", "r_crudo", "r_anomalias"])
v.to_csv(BASE / "results/f3c_validacion.csv", index=False, float_format="%.3f")
print(v.round(2).to_string(index=False))

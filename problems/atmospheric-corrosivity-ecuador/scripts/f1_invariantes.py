"""F1a: máscara tierra-mar y altura del terreno de ERA5 en la caja del Ecuador.
Salida: data/era5_invariantes.npz (lat, lon, lsm [0-1], z_m [m])."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "src"))
import numpy as np
from era5_ncar import leer_invariante, LAT, LON
lsm = leer_invariante("128_172_lsm", "LSM")
z = leer_invariante("128_129_z", "Z") / 9.80665  # geopotencial -> altura (m)
out = os.path.join(os.path.dirname(__file__), "..", "data", "era5_invariantes.npz")
np.savez_compressed(out, lat=LAT, lon=LON, lsm=lsm, z_m=z)
print("celdas de tierra (lsm>=0.5):", int((lsm >= 0.5).sum()), "de", lsm.size)

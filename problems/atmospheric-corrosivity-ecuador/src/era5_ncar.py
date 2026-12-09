"""Lectura de ERA5 (0,25°, horario) desde el espejo público de NSF NCAR en AWS
(bucket nsf-ncar-era5, conjunto ds633.0; sin clave). Se leen solo los
bloques HDF5 que cubren la caja del Ecuador (continente + Galápagos).

Caja: lat 2,0 a -5,5 (índices 352..382), lon -92,0 a -75,0 (índices 1072..1140
en la malla 0..359,75 °E).
"""
import time
import numpy as np

BASE = "https://nsf-ncar-era5.s3.amazonaws.com"
I0, I1 = 352, 383   # latitudes 2.0 .. -5.5
J0, J1 = 1072, 1141  # longitudes 268.0 .. 285.0 (= -92 .. -75)
LAT = 90.0 - 0.25 * np.arange(I0, I1)
LON = 0.25 * np.arange(J0, J1) - 360.0

CODIGOS = {"2t": ("128_167_2t", "VAR_2T"), "2d": ("128_168_2d", "VAR_2D")}


def _dias_mes(y, m):
    import calendar
    return calendar.monthrange(y, m)[1]


def url_mes(var, y, m):
    cod, _ = CODIGOS[var]
    d = _dias_mes(y, m)
    return (f"{BASE}/e5.oper.an.sfc/{y}{m:02d}/e5.oper.an.sfc.{cod}.ll025sc."
            f"{y}{m:02d}0100_{y}{m:02d}{d:02d}23.nc")


def leer_mes(var, y, m, intentos=4):
    import fsspec
    import h5py
    _, nombre = CODIGOS[var]
    u = url_mes(var, y, m)
    for k in range(intentos):
        try:
            with fsspec.open(u, "rb", block_size=8 * 2**20, cache_type="none") as f:
                with h5py.File(f, "r") as h:
                    lat = h["latitude"][I0:I1]
                    lon = h["longitude"][J0:J1]
                    assert np.allclose(lat, LAT) and np.allclose(lon - 360.0, LON)
                    return h[nombre][:, I0:I1, J0:J1].astype(np.float64)
        except Exception as e:  # reintento con espera
            if k == intentos - 1:
                raise
            time.sleep(10 * (k + 1))


def leer_invariante(cod, nombre):
    import fsspec
    import h5py
    u = (f"{BASE}/e5.oper.invariant/197901/e5.oper.invariant.{cod}.ll025sc."
         "1979010100_1979010100.nc")
    with fsspec.open(u, "rb", block_size=2**20, cache_type="none") as f:
        with h5py.File(f, "r") as h:
            return h[nombre][0, I0:I1, J0:J1].astype(np.float64)

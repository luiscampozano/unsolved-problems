"""F0 — Vs30 por pendiente topográfica (Wald y Allen 2007; rangos para regiones activas de la
Tabla 2 del USGS OFR 2007-1357, DOI 10.3133/ofr20071357).

Topografía: mosaicos Terrarium públicos de AWS (s3.amazonaws.com/elevation-tiles-prod), zoom 7
(~1.2 km/píxel en el ecuador, cercano a los 30" del método).  Altura = R*256 + G + B/256 - 32768.
Pendiente = |grad h| (m/m) por diferencias centrales, en el píxel de la estación.
Salida: data/catalog/vs30_pendiente.csv
"""
import csv, io, math, os, sys, urllib.request
import numpy as np
from PIL import Image
from obspy import read_inventory

BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CAT = os.path.join(BASE, "data", "catalog")
Z = 7
RANGOS = [(1.0e-4, 165), (2.2e-3, 210), (6.3e-3, 270), (0.018, 330), (0.050, 425),
          (0.10, 555), (0.138, 690), (np.inf, 760)]


def tile_xy(lat, lon, z):
    n = 2 ** z
    x = (lon + 180) / 360 * n
    y = (1 - math.asinh(math.tan(math.radians(lat))) / math.pi) / 2 * n
    return x, y


def tile(z, x, y):
    url = f"https://s3.amazonaws.com/elevation-tiles-prod/terrarium/{z}/{x}/{y}.png"
    im = np.asarray(Image.open(io.BytesIO(urllib.request.urlopen(url, timeout=60).read())).convert("RGB"), float)
    return im[..., 0] * 256 + im[..., 1] + im[..., 2] / 256 - 32768


def pendiente(lat, lon):
    x, y = tile_xy(lat, lon, Z)
    tx, ty = int(x), int(y)
    # mosaico 3x3 de tiles para evitar bordes
    big = np.block([[tile(Z, tx + dx, ty + dy) for dx in (-1, 0, 1)] for dy in (-1, 0, 1)])
    px = int((x - tx) * 256) + 256
    py = int((y - ty) * 256) + 256
    res = 40075016.686 * math.cos(math.radians(lat)) / (256 * 2 ** Z)  # m por píxel
    gy, gx = np.gradient(big, res)
    return float(np.hypot(gx, gy)[py, px]), float(big[py, px])


def vs30_de(s):
    for lim, v in RANGOS:
        if s < lim:
            return v


def main():
    inv = read_inventory(os.path.join(CAT, "estaciones_acel.xml"))
    filas = []
    for net in inv:
        for sta in net:
            s, h = pendiente(sta.latitude, sta.longitude)
            filas.append(dict(estacion=f"{net.code}.{sta.code}", lat=sta.latitude, lon=sta.longitude,
                              elev_dem_m=round(h, 1), pendiente=round(s, 5), vs30=vs30_de(s)))
    with open(os.path.join(CAT, "vs30_pendiente.csv"), "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(filas[0])); w.writeheader(); w.writerows(filas)
    for r in filas: print(r)


if __name__ == "__main__":
    main()

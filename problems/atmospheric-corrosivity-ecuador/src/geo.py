"""Utilidades geográficas: máscara del Ecuador en la malla ERA5 de la caja y
celda ERA5 más representativa de un punto."""
import os, json, math
import numpy as np

AQUI = os.path.dirname(__file__)


def mascara_ecuador(lat, lon):
    """Celdas cuyo centro cae en el polígono del Ecuador (Natural Earth 1:50m) o
    que contienen algún vértice del polígono (islas más chicas que la celda)."""
    from matplotlib.path import Path
    geo = json.load(open(os.path.join(AQUI, "..", "data", "ecuador_ne50m.geojson")))["features"][0]["geometry"]
    anillos = [np.array(p[0]) for p in geo["coordinates"]]
    LA, LO = np.meshgrid(lat, lon, indexing="ij")
    pts = np.c_[LO.ravel(), LA.ravel()]
    m = np.zeros(LA.shape, bool)
    for an in anillos:
        m |= Path(an).contains_points(pts).reshape(LA.shape)
        ii = np.clip(np.round((lat[0] - an[:, 1]) / 0.25).astype(int), 0, lat.size - 1)
        jj = np.clip(np.round((an[:, 0] - lon[0]) / 0.25).astype(int), 0, lon.size - 1)
        m[ii, jj] = True
    return m, anillos


def celda(lat0, lon0, lat, lon, lsm, radio=0.3):
    """Celda de tierra (lsm>=0,5) más cercana dentro de `radio` grados; si no hay,
    la de más tierra dentro del radio (mismo criterio que F3 y F7b)."""
    LA, LO = np.meshgrid(lat, lon, indexing="ij")
    dist = np.hypot(LA - lat0, (LO - lon0) * math.cos(math.radians(lat0)))
    d1 = np.where(lsm >= 0.5, dist, np.inf)
    if d1.min() <= radio:
        return np.unravel_index(np.argmin(d1), d1.shape)
    l2 = np.where(dist <= radio, lsm, -1)
    return np.unravel_index(np.argmax(l2), l2.shape)


def region(lat, lon, elev):
    """Región [SUPUESTO, regla simple y reproducible]:
    Galápagos si lon < -85; sierra si elev >= 1200 m (deja Puyo, Macas y Shell en oriente y Catamayo en sierra); si no, costa u oriente según
    el lado de un eje andino aproximado lon_eje = -78,6 + 0,2*lat (grados)
    (p. ej. -78,7 en lat -0,5 y -79,3 en lat -3,5)."""
    if lon < -85:
        return "Galapagos"
    if elev >= 1200:
        return "Sierra"
    return "Costa" if lon < -78.6 + 0.2 * lat else "Oriente"

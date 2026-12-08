"""Solución a mano del pandeo distorsional de columnas C con labios (Schafer; AISI S100,
forma adoptada en la AISI DSM Design Guide CF06-1, cap. 9). Dimensiones de LÍNEA MEDIA y
esquinas rectas: ho (alma), b (ala), d (labio), t.

Las ecuaciones se escriben aquí y se VERIFICAN contra cada número intermedio del ejemplo
publicado (9CS2.5x059) en validacion/v02_mano.py; no se usan sin esa verificación.
"""
import numpy as np


def props_ala(b, d, t):
    A = (b + d) * t
    J = b * t ** 3 / 3 + d * t ** 3 / 3
    Ix = t * (t ** 2 * b ** 2 + 4 * b * d ** 3 + t ** 2 * b * d + d ** 4) / (12 * (b + d))
    Iy = t * (b ** 4 + 4 * d * b ** 3) / (12 * (b + d))
    Ixy = t * b ** 2 * d ** 2 / (4 * (b + d))
    Cw = 0.0
    xo = b ** 2 / (2 * (b + d))
    hx = -(b ** 2 + 2 * d * b) / (2 * (b + d))
    yo = -d ** 2 / (2 * (b + d))
    return dict(Af=A, Jf=J, Ixf=Ix, Iyf=Iy, Ixyf=Ixy, Cwf=Cw, xof=xo, hxf=hx, yof=yo)


def distorsional_columna(ho, b, d, t, E, nu, Lm=None):
    """Devuelve dict con Lcr, rigideces y fcrd (esfuerzo crítico distorsional)."""
    p = props_ala(b, d, t)
    G = E / (2 * (1 + nu))
    dx = p["xof"] - p["hxf"]
    term = p["Ixf"] * dx ** 2 + p["Cwf"] - p["Ixyf"] ** 2 / p["Iyf"] * dx ** 2
    Lcr = (6 * np.pi ** 4 * ho * (1 - nu ** 2) / t ** 3 * term) ** 0.25
    L = Lcr if Lm is None else min(Lcr, Lm)
    kfe = (np.pi / L) ** 4 * E * term + (np.pi / L) ** 2 * G * p["Jf"]
    r = p["Ixyf"] / p["Iyf"]
    kfg = (np.pi / L) ** 2 * (p["Af"] * (dx ** 2 * r ** 2 - 2 * p["yof"] * dx * r + p["hxf"] ** 2 + p["yof"] ** 2)
                              + p["Ixf"] + p["Iyf"])
    kwe = E * t ** 3 / (6 * ho * (1 - nu ** 2))
    kwg = (np.pi / L) ** 2 * t * ho ** 3 / 60
    fcrd = (kfe + kwe) / (kfg + kwg)
    return dict(p, Lcr=Lcr, L=L, kphife=kfe, kphifg=kfg, kphiwe=kwe, kphiwg=kwg, fcrd=fcrd)

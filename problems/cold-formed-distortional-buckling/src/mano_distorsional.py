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


def distorsional_viga(ho, b, d, t, E, nu, xi_web=2.0, beta=1.0, Lm=None):
    """Solución a mano para flexión alrededor del eje fuerte (C/G con labios; Schafer; AISI DSM
    Design Guide cap. 9). xi_web = (f1 - f2)/f1 (=2 en flexión pura de sección simétrica).
    Devuelve fcrd (esfuerzo en la fibra extrema del ala comprimida). Verificada en v06."""
    p = props_ala(b, d, t)
    G = E / (2 * (1 + nu))
    dx = p["xof"] - p["hxf"]
    term = p["Ixf"] * dx ** 2 + p["Cwf"] - p["Ixyf"] ** 2 / p["Iyf"] * dx ** 2
    Lcr = (4 * np.pi ** 4 * ho * (1 - nu ** 2) / t ** 3 * term + np.pi ** 4 * ho ** 4 / 720) ** 0.25
    L = Lcr if Lm is None else min(Lcr, Lm)
    kfe = (np.pi / L) ** 4 * E * term + (np.pi / L) ** 2 * G * p["Jf"]
    r = p["Ixyf"] / p["Iyf"]
    kfg = (np.pi / L) ** 2 * (p["Af"] * (dx ** 2 * r ** 2 - 2 * p["yof"] * dx * r + p["hxf"] ** 2 + p["yof"] ** 2)
                              + p["Ixf"] + p["Iyf"])
    kwe = E * t ** 3 / (12 * (1 - nu ** 2)) * (3 / ho + (np.pi / L) ** 2 * 19 * ho / 60 + (np.pi / L) ** 4 * ho ** 3 / 240)
    q = L / ho
    kwg = ho * t * np.pi ** 2 / 13440 * (((45360 * (1 - xi_web) + 62160) * q ** 2 + 448 * np.pi ** 2
                                          + (1 / q) ** 2 * (53 + 3 * (1 - xi_web)) * np.pi ** 4)
                                         / (np.pi ** 4 + 28 * np.pi ** 2 * q ** 2 + 420 * q ** 4))
    fcrd = beta * (kfe + kwe) / (kfg + kwg)
    return dict(p, Lcr=Lcr, L=L, kphife=kfe, kphifg=kfg, kphiwe=kwe, kphiwg=kwg, fcrd=fcrd)

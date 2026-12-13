"""Espectros de respuesta elásticos (pseudo-aceleración, 5 %) por el método exacto de
Nigam y Jennings (1969): solución exacta del oscilador lineal para una excitación lineal a tramos.

Incluye RotD50 (Boore 2010): mediana sobre ángulos 0-179° del máximo de la respuesta del oscilador
para la combinación rotada de las dos componentes horizontales (por linealidad, la respuesta a la
excitación rotada es la rotación de las respuestas).
"""
import numpy as np


def _coef(w, xi, dt):
    wd = w * np.sqrt(1 - xi ** 2)
    e = np.exp(-xi * w * dt)
    s, c = np.sin(wd * dt), np.cos(wd * dt)
    a11 = e * (xi / np.sqrt(1 - xi ** 2) * s + c)
    a12 = e / wd * s
    a21 = -w / np.sqrt(1 - xi ** 2) * e * s
    a22 = e * (c - xi / np.sqrt(1 - xi ** 2) * s)
    t1 = (2 * xi ** 2 - 1) / (w ** 2 * dt)
    t2 = 2 * xi / (w ** 3 * dt)
    b11 = e * ((t1 + xi / w) * s / wd + (t2 + 1 / w ** 2) * c) - t2
    b12 = -e * (t1 * s / wd + t2 * c) - 1 / w ** 2 + t2
    b21 = e * ((t1 + xi / w) * (c - xi / np.sqrt(1 - xi ** 2) * s) -
               (t2 + 1 / w ** 2) * (wd * s + xi * w * c)) + 1 / (w ** 2 * dt)
    b22 = -e * (t1 * (c - xi / np.sqrt(1 - xi ** 2) * s) - t2 * (wd * s + xi * w * c)) - 1 / (w ** 2 * dt)
    return a11, a12, a21, a22, b11, b12, b21, b22


def respuesta_desplazamiento(acc, dt, periodos, xi=0.05):
    """Desplazamiento relativo u(t) de osciladores (filas=periodos). acc en m/s2."""
    acc = np.asarray(acc, float)
    P = np.asarray(periodos, float)
    w = 2 * np.pi / P
    a11, a12, a21, a22, b11, b12, b21, b22 = _coef(w, xi, dt)
    n = acc.size
    u = np.zeros((P.size, n)); v = np.zeros(P.size)
    ui = np.zeros(P.size)
    for k in range(n - 1):
        p0, p1 = -acc[k], -acc[k + 1]
        un = a11 * ui + a12 * v + b11 * p0 + b12 * p1
        vn = a21 * ui + a22 * v + b21 * p0 + b22 * p1
        ui, v = un, vn
        u[:, k + 1] = ui
    return u


def _refinar(acc, dt, periodos, pts=20):
    """Interpola linealmente (exacto para la hipótesis lineal a tramos) para que dt <= Tmin/pts,
    de modo que el máximo de la respuesta no se pierda entre muestras."""
    m = int(np.ceil(pts * dt / float(np.min(periodos))))
    if m <= 1:
        return np.asarray(acc, float), dt
    t = np.arange(len(acc)) * dt
    tf = np.arange(0, t[-1] + 1e-12, dt / m)
    return np.interp(tf, t, acc), dt / m


def psa(acc, dt, periodos, xi=0.05):
    """Pseudo-aceleración espectral (mismas unidades que acc)."""
    acc, dt = _refinar(acc, dt, periodos)
    u = respuesta_desplazamiento(acc, dt, periodos, xi)
    w = 2 * np.pi / np.asarray(periodos, float)
    return w ** 2 * np.abs(u).max(axis=1)


def rotd(acc1, acc2, dt, periodos, xi=0.05, percentil=50, angulos=np.arange(0, 180, 1.0)):
    n = min(len(acc1), len(acc2))
    a1, dt1 = _refinar(acc1[:n], dt, periodos)
    a2, _ = _refinar(acc2[:n], dt, periodos)
    u1 = respuesta_desplazamiento(a1, dt1, periodos, xi)
    u2 = respuesta_desplazamiento(a2, dt1, periodos, xi)
    w2 = (2 * np.pi / np.asarray(periodos, float)) ** 2
    th = np.radians(angulos)
    mx = np.empty((len(periodos), th.size))
    for j, t in enumerate(th):
        mx[:, j] = np.abs(u1 * np.cos(t) + u2 * np.sin(t)).max(axis=1)
    return w2 * np.percentile(mx, percentil, axis=1)


def pga_rotd50(acc1, acc2, angulos=np.arange(0, 180, 1.0)):
    n = min(len(acc1), len(acc2))
    th = np.radians(angulos)
    m = [np.abs(acc1[:n] * np.cos(t) + acc2[:n] * np.sin(t)).max() for t in th]
    return float(np.percentile(m, 50))

"""Diagrama esquemático (no cuantitativo) de los tres modos de pandeo de una
sección C con labios: local, distorsional y global (flexo-torsional).

Solo ilustra la FORMA de la sección deformada; las amplitudes son arbitrarias.
Uso: python3 modos_diagrama.py  -> escribe ../figuras/modos_pandeo.svg
"""
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

H, B, D = 2.0, 1.0, 0.35  # alma, ala, labio (unidades arbitrarias)


def seccion():
    # nodos: labio sup, ala sup, alma, ala inf, labio inf
    return np.array([[B, H / 2 - D], [B, H / 2], [0, H / 2], [0, -H / 2],
                     [B, -H / 2], [B, -H / 2 + D]])


def local(p, a=0.18):
    # placas se ondulan, esquinas fijas: dibujamos el alma con onda
    s = np.linspace(-H / 2, H / 2, 40)
    alma = np.c_[a * np.sin(np.pi * (s + H / 2) / H), s]
    q = p.copy()
    return [q[:3], alma[::-1], q[3:]]


def distorsional(p, th=0.45):
    # ala superior + labio rotan alrededor de la esquina alma-ala (0, H/2)
    c = np.array([0, H / 2])
    R = np.array([[np.cos(th), -np.sin(th)], [np.sin(th), np.cos(th)]])
    sup = (p[:3] - c) @ R.T + c
    s = np.linspace(-H / 2, H / 2, 40)
    alma = np.c_[-0.08 * np.sin(np.pi * (s + H / 2) / H), s]  # alma se flexa un poco
    return [sup, alma[::-1], p[3:]]


def global_(p, dx=0.5, th=0.25):
    R = np.array([[np.cos(th), -np.sin(th)], [np.sin(th), np.cos(th)]])
    q = p @ R.T + [dx, 0]
    return [q]


fig, axs = plt.subplots(1, 3, figsize=(10, 4.2))
titulos = ["Local\n(media onda corta ≈ ancho de placa)",
           "Distorsional\n(media onda intermedia)",
           "Global flexo-torsional\n(media onda ≈ largo de la pieza)"]
for ax, f, t in zip(axs, [local, distorsional, global_], titulos):
    p = seccion()
    ax.plot(p[:, 0], p[:, 1], color="#999999", lw=1.5, ls="--", label="original")
    for tramo in f(p):
        ax.plot(tramo[:, 0], tramo[:, 1], color="#1f5fa8", lw=2.5)
    ax.set_title(t, fontsize=10)
    ax.set_aspect("equal")
    ax.set_xlim(-0.6, 2.0)
    ax.set_ylim(-1.4, 1.6)
    ax.axis("off")
axs[1].annotate("esquina alma-ala\n(eje de giro)", xy=(0, H / 2), xytext=(0.45, 0.2),
                fontsize=8, arrowprops=dict(arrowstyle="->"))
fig.suptitle("Sección C con labios: gris = original, azul = deformada (esquemático)", fontsize=11)
out = os.path.join(os.path.dirname(__file__), "..", "figuras", "modos_pandeo.svg")
os.makedirs(os.path.dirname(out), exist_ok=True)
fig.savefig(out, bbox_inches="tight")
fig.savefig(out.replace(".svg", ".png"), dpi=120, bbox_inches="tight")
print("escrito", os.path.normpath(out))

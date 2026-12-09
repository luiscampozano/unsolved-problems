"""F10a: digitaliza la Fig. 3 de Guerra-Mera et al. (2024), doi:10.1016/j.cscee.2024.100703
(depósito anual medio de cloruros vs distancia a la costa, Puerto López, Manabí).
El texto del artículo no tabula estos valores; solo la figura.
Procedimiento: descarga el PDF abierto (repositorio PUCE), renderiza la pág. 4 a
200 ppp con pdftoppm, ubica las líneas de la cuadrícula (20 y 140 mg/m²·d) y los
marcadores cuadrados negros, y convierte píxeles a valores. La distancia se
asigna por orden en x (OES-1..7: -100, 20, 100, 250, 600, 930, 1000 m, Tabla 5).
Precisión esperada: ~0,3 mg/m²·d (1 px = 0,28 mg/m²·d); el marcador mide 11 px.
Método de cloruros del artículo: placa seca (paño seco), NO candela húmeda.
Salida: data/puerto_lopez_cl_fig3.csv
Requiere pdftoppm (poppler) y scipy, pillow.
"""
import os, subprocess, tempfile, urllib.request
import numpy as np
from PIL import Image
from scipy import ndimage

URL = "https://repositorio.puce.edu.ec/bitstreams/d5c6525a-9f66-412e-92fa-9fef7ed5e14f/download"
OUT = os.path.join(os.path.dirname(__file__), "..", "data", "puerto_lopez_cl_fig3.csv")
d = tempfile.mkdtemp()
pdf = os.path.join(d, "a.pdf")
open(pdf, "wb").write(urllib.request.urlopen(URL, timeout=120).read())
subprocess.run(["pdftoppm", "-f", "4", "-l", "4", "-r", "200", "-png", pdf, os.path.join(d, "p")], check=True)
png = [f for f in os.listdir(d) if f.endswith(".png")][0]
im = np.asarray(Image.open(os.path.join(d, png)).convert("RGB")).astype(int)
g = im.mean(2)
H, W = g.shape
# cuadrícula horizontal en la zona de la Fig. 3 (mitad izquierda, tercio inferior)
y0, y1, x0, x1 = int(H * 0.66), int(H * 0.88), int(W * 0.12), int(W * 0.48)
filas = [y0 + i for i in range(y1 - y0) if (g[y0 + i, x0:x1] < 110).sum() > 0.6 * (x1 - x0)]
# agrupar filas contiguas
lineas = []
for f in filas:
    if lineas and f - lineas[-1][-1] <= 1:
        lineas[-1].append(f)
    else:
        lineas.append([f])
ys = [np.mean(l) for l in lineas]
y140, y20 = min(ys), max(ys)
px_por_unidad = (y20 - y140) / 120.0
mask = g[int(y140) - 8:int(y20) + 6, x0:x1] < 60
lab, n = ndimage.label(mask)
pts = []
for k in range(1, n + 1):
    yy, xx = np.where(lab == k)
    if 60 < len(yy) < 600 and np.ptp(yy) > 6 and np.ptp(xx) > 6 and abs(np.ptp(yy) - np.ptp(xx)) < 5:
        yc = yy.mean() + int(y140) - 8
        pts.append((xx.mean() + x0, 20 + (y20 - yc) / px_por_unidad))
pts.sort()
assert len(pts) == 7, pts
dist = [-100, 20, 100, 250, 600, 930, 1000]
with open(OUT, "w") as f:
    f.write("# Guerra-Mera et al. 2024, Fig. 3, digitalizada con scripts/f10a_digitalizar_puerto_lopez.py\n")
    f.write("# metodo_cloruros=placa_seca; px_por_unidad=%.3f\n" % px_por_unidad)
    f.write("oes,distancia_m,cl_placa_seca_mgm2d,x_px\n")
    for k, ((x, v), dd) in enumerate(zip(pts, dist)):
        f.write(f"OES-{k+1},{dd},{v:.1f},{x:.1f}\n")
print(open(OUT).read())

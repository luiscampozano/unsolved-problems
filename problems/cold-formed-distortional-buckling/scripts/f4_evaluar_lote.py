"""F4 (parte 2): evaluador para auditoría. Recibe las medidas promedio de un lote (como pide la
INEN 1623 §6.1.14: promedio de al menos 3 mediciones) y calcula, con el mismo modelo de F2, la
resistencia distorsional DSM del perfil medido frente al nominal del Anexo A.

Uso:
  python f4_evaluar_lote.py --perfil G125x50x15x2 --h 126.0 --b 49.0 --c 16.1 --e 1.94 --R 3 \
      [--ang_ala 0.5] [--ang_labio 0] [--fy 250]
Imprime Pnd nominal, Pnd medido y el cociente. No guarda nada (las medidas pueden ser privadas).
Supuestos: compresión pura, apoyos simples, E = 200 GPa, misma fy en ambos (la fy real del lote
puede pasarse con --fy_medido para ver su efecto por separado).
"""
import argparse
import csv
import os
import sys

AQUI = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, AQUI)
import f2_sensibilidad as f2  # noqa: E402

ap = argparse.ArgumentParser()
ap.add_argument("--perfil", required=True)
for k in ("h", "b", "c", "e", "R"):
    ap.add_argument(f"--{k}", type=float, required=True)
ap.add_argument("--ang_ala", type=float, default=0.0)
ap.add_argument("--ang_labio", type=float, default=0.0)
ap.add_argument("--fy_medido", type=float, default=None)
a = ap.parse_args()
cat = {r["designacion"]: r for r in csv.DictReader(open(os.path.join(AQUI, "..", "data", "catalogo_inen1623_G.csv"), encoding="utf-8"))}
n = cat[a.perfil]
nom = f2.caso(*(float(n[k]) for k in ("h_mm", "b_mm", "c_mm", "e_mm", "R_mm")))
med = f2.caso(a.h, a.b, a.c, a.e, a.R, a.ang_ala, a.ang_labio)
print(f"Perfil {a.perfil}")
print(f"  Pnd nominal  = {nom['Pnd_Lmano_N'] / 1000:.2f} kN   (Py = {nom['Py_N'] / 1000:.2f} kN)")
print(f"  Pnd medido   = {med['Pnd_Lmano_N'] / 1000:.2f} kN   (Py = {med['Py_N'] / 1000:.2f} kN)")
print(f"  cociente     = {med['Pnd_Lmano_N'] / nom['Pnd_Lmano_N']:.4f}")
if a.fy_medido:
    f2.FY = a.fy_medido
    med2 = f2.caso(a.h, a.b, a.c, a.e, a.R, a.ang_ala, a.ang_labio)
    print(f"  con fy medido = {a.fy_medido:g} MPa: Pnd = {med2['Pnd_Lmano_N'] / 1000:.2f} kN, "
          f"cociente = {med2['Pnd_Lmano_N'] / nom['Pnd_Lmano_N']:.4f}")

"""F9b: sensibilidad de la categoría base (F9) a la contaminación de fondo supuesta.
Se recorre Pd en {0,7; 1,5; 3; 5} y Sd en {1; 2; 3; 5} mg/(m²·d) (dentro de los
niveles P0 y S0-S1 bajos de la ISO 9223, Tablas B.3 y B.4) y se cuentan las
celdas continentales por categoría (acero y zinc). Usa results/f9/categoria_base.csv
(T y HR corregidas por celda).
Salida: results/f9/sensibilidad_fondo.csv
"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "src"))
import pandas as pd
from iso9223 import r_acero, r_zinc, categoria, CATS

AQUI = os.path.dirname(__file__)
c = pd.read_csv(os.path.join(AQUI, "..", "results", "f9", "categoria_base.csv"))
filas = []
for Pd in (0.7, 1.5, 3.0, 5.0):
    for Sd in (1.0, 2.0, 3.0, 5.0):
        for met, fn in (("acero", r_acero), ("zinc", r_zinc)):
            cats = [categoria(fn(t, h, Pd, Sd), met) for t, h in zip(c["T"], c.HR)]
            filas.append(dict(Pd=Pd, Sd=Sd, metal=met, **{k: cats.count(k) for k in CATS[:4]}))
o = pd.DataFrame(filas)
o.to_csv(os.path.join(AQUI, "..", "results", "f9", "sensibilidad_fondo.csv"), index=False)
pd.set_option("display.width", 200)
print(o.to_string(index=False))

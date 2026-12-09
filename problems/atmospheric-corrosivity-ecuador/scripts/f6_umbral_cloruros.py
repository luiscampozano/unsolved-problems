"""F6: ¿cuánta sal (depósito de Cl-, Sd) hace falta para pasar de una categoría
a otra según la FDR de la ISO 9223, en climas típicos del Ecuador?
Climas [SUPUESTO, redondeados de las medias medidas del MICAT 1993-94]:
  costa: T 25 °C, HR 78 %; sierra: T 13 °C, HR 71 %.
SO2: Pd = 1,5 mg/(m²·d) (el valor típico medido fuera de Esmeraldas) y Pd = 10.
Se busca, por bisección, el Sd en que r_corr cruza cada límite de la Tabla 2.
También se dan los cruces para los extremos de la banda de incertidumbre de la
Tabla A.1 (estimación x1,5 y x0,67).
Salida: results/f6/umbral_cloruros.csv
"""
import sys, os, math
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "src"))
import pandas as pd
from iso9223 import r_acero, r_zinc, LIM_ACERO, LIM_ZINC, CATS, RANGO_FDR

CLIMAS = {"costa (25 °C, 78 %)": (25, 78), "sierra (13 °C, 71 %)": (13, 71)}
filas = []
for nc, (T, H) in CLIMAS.items():
    for Pd in (1.5, 10):
        for metal, fn, lim in (("acero", r_acero, LIM_ACERO), ("zinc", r_zinc, LIM_ZINC)):
            for k, L in enumerate(lim[:-1]):
                for etiqueta, fac in (("central", 1.0), ("banda alta x1,5", 1.5), ("banda baja x0,67", 0.67)):
                    g = lambda S: fn(T, H, Pd, S) * fac - L
                    a, b = 1e-3, 1e5
                    if g(a) > 0:
                        sd = 0.0  # ya supera el límite sin sal
                    elif g(b) < 0:
                        sd = float("inf")
                    else:
                        for _ in range(200):
                            c = math.sqrt(a * b)
                            a, b = (c, b) if g(c) < 0 else (a, c)
                        sd = math.sqrt(a * b)
                    filas.append(dict(clima=nc, Pd=Pd, metal=metal, paso=f"{CATS[k]}->{CATS[k+1]}",
                                      estimacion=etiqueta, Sd_umbral=sd,
                                      fuera_rango_ajuste=sd > RANGO_FDR["Sd"][1]))
o = pd.DataFrame(filas)
os.makedirs(os.path.join(os.path.dirname(__file__), "..", "results", "f6"), exist_ok=True)
o.to_csv(os.path.join(os.path.dirname(__file__), "..", "results", "f6", "umbral_cloruros.csv"), index=False, float_format="%.4g")
c = o[(o.estimacion == "central")].pivot_table(index=["clima", "Pd", "metal"], columns="paso", values="Sd_umbral", aggfunc="first")
pd.set_option("display.width", 200)
print("Sd (mg Cl-/m²·d) en que la FDR cruza cada límite (estimación central):")
print(c.round(1).to_string())

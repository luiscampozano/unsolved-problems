"""F4: años hasta consumir el galvanizado, con la pérdida de zinc MEDIDA en las
estaciones MICAT (1993-94) y con la ESTIMADA por la FDR de la ISO 9223 (prueba A).

Espesores: espesor medio mínimo de la ISO 1461 (no centrifugado) por espesor de
acero: >6 mm 85 µm; >3-6 mm 70; 1,5-3 mm 55; <1,5 mm 45 (tabla publicada por la
Galvanizers Association del Reino Unido y otros; ver diario).
[SUPUESTO] pérdida de zinc constante año a año (años = espesor / r_corr del
primer año). Es una aproximación de orden de magnitud: la ISO 9223 advierte que
la pérdida del primer año no se extrapola simplemente al largo plazo (cláusula 7).
Salida: results/f4/vida_galvanizado.csv
"""
import os
import pandas as pd

AQUI = os.path.dirname(__file__)
v = pd.read_csv(os.path.join(AQUI, "..", "results", "f3", "validacion_micat.csv"))
ESP = {"acero >6 mm (85 µm)": 85, "acero 3-6 mm (70 µm)": 70, "acero 1,5-3 mm (55 µm)": 55, "acero <1,5 mm (45 µm)": 45}
filas = []
for _, r in v.iterrows():
    for nombre, e in ESP.items():
        filas.append(dict(estacion=r.estacion, recubrimiento=nombre, zinc_medido_um_a=r.zinc_med,
                          anios_con_medido=e / r.zinc_med, zinc_ISO_um_a=r.zinc_A,
                          anios_con_ISO=e / r.zinc_A,
                          anios_ISO_banda_baja=e / (r.zinc_A * 1.5), anios_ISO_banda_alta=e / (r.zinc_A * 0.67)))
o = pd.DataFrame(filas)
os.makedirs(os.path.join(AQUI, "..", "results", "f4"), exist_ok=True)
o.to_csv(os.path.join(AQUI, "..", "results", "f4", "vida_galvanizado.csv"), index=False, float_format="%.3g")
print(o[o.recubrimiento.str.startswith("acero >6")].round(1).to_string(index=False))

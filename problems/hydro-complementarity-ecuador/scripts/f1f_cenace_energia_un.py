"""F1f — Energía hidroeléctrica NETA MENSUAL (GWh) por Unidad de Negocio de
CELEC EP, desde la tabla "Producción hidroeléctrica neta (GWh)" de los
Informes Anuales (Parte 1) que la traen (2012–2017).

Unidades de negocio relevantes (qué centrales agrupan, según los propios informes):
  HIDROPAUTE  = Mazar + Paute-Molino (+ Sopladora desde 2016)
  COCA CODO   = Coca Codo Sinclair (desde 2016)
  HIDROAGOYÁN = Agoyán + San Francisco + Pucará
  HIDRONACIÓN = Marcel Laniado (Daule-Peripa)
Regla: dentro del bloque que empieza en el título de la tabla, cada línea con
13 números (12 meses + anual) es una fila; su nombre es el texto de las líneas
vecinas (2 arriba, 2 abajo) hasta encontrar una línea en blanco. Control:
la suma de los 12 meses debe coincidir con el anual (±0,5 %).

Salida: results/cenace_energia_un_mensual.csv (anio, unidad, mes, gwh)
"""
import re
from pathlib import Path
import pandas as pd

BASE = Path(__file__).resolve().parents[1]
TXT = BASE / "data/raw/cenace/txt"
UN = {"HIDROPAUTE": "Hidropaute", "COCA CODO": "Coca Codo Sinclair",
      "HIDROAGOY": "Hidroagoyán", "HIDRONACI": "Hidronación"}
NUM = r"\d{1,3}(?:[ .]\d{3})*,\d+"


def num(t):
    return float(t.replace(" ", "").replace(".", "").replace(",", "."))


filas, controles = [], []
for p in sorted(TXT.glob("01_Parte_1_Informe_Anual_201*.txt")):
    a = int(re.findall(r"(20\d\d)", p.name)[0])
    L = p.read_text(errors="ignore").split("\n")
    ini = next((i for i, l in enumerate(L) if re.search(r"Producci[oó]n hidroel[eé]ctrica neta", l, re.I)
                and "Tabla" in l and "...." not in l), None)
    if ini is None:
        continue
    for i in range(ini, min(ini + 120, len(L))):
        nums = re.findall(NUM, L[i])
        if len(nums) != 13:
            continue
        ctx = " ".join(L[max(0, i - 2): i + 3]).upper()
        u = next((v for k, v in UN.items() if k in ctx), None)
        if not u:
            continue
        vals = [num(x) for x in nums]
        ok = abs(sum(vals[:12]) - vals[12]) <= 0.005 * max(vals[12], 1)
        controles.append((a, u, round(sum(vals[:12]), 2), vals[12], ok))
        if ok:
            filas += [(a, u, m + 1, v) for m, v in enumerate(vals[:12])]
df = pd.DataFrame(filas, columns=["anio", "unidad", "mes", "gwh"])
# si una unidad aparece más de una vez en el mismo año (p. ej. 2013: varias tablas
# parecidas), el año es ambiguo y se descarta entero para esa unidad
n = df.groupby(["anio", "unidad"]).mes.transform("size")
df = df[n == 12]
df.to_csv(BASE / "results/cenace_energia_un_mensual.csv", index=False)
print(pd.DataFrame(controles, columns=["anio", "unidad", "suma_meses", "anual", "cuadra"]).to_string(index=False))

"""F1e — Cotas (nivel del embalse, msnm) al final de cada mes, desde los informes
anuales de CENACE. Sirven para calcular cuánta agua se sacó o se guardó en los
embalses (término de almacenamiento del gemelo F2).

Regla: se busca una línea de encabezado que contenga MAZAR y DAULE (en ese
orden de columnas se leen los nombres); las 12 líneas siguientes que empiezan
con un mes (Ene/Enero/...) y tienen tantos números como columnas son los datos.
Control físico: cada embalse debe quedar dentro de un rango plausible
(RANGO); lo que caiga fuera se descarta y se informa.

Salida: results/cenace_cotas_mensual.csv  (anio, embalse, mes, cota_msnm, archivo)
"""
import re
from collections import Counter
from pathlib import Path
import pandas as pd

BASE = Path(__file__).resolve().parents[1]
TXT = BASE / "data/raw/cenace/txt"
MESES = ["ENE", "FEB", "MAR", "ABR", "MAY", "JUN", "JUL", "AGO", "SEP", "OCT", "NOV", "DIC"]
EMB = [("MAZAR", "Mazar"), ("AMALUZA", "Amaluza"), ("PISAYAMBO", "Pisayambo"),
       ("DAULE", "Daule-Peripa"), ("COCA", "Coca Codo Sinclair")]
RANGO = {"Mazar": (2040, 2160), "Amaluza": (1940, 1995), "Pisayambo": (3500, 3570),
         "Daule-Peripa": (60, 90), "Coca Codo Sinclair": (1200, 1235)}
NUM = r"\d{1,3}(?:\.\d{3})+,\d+|\d+,\d+"


def num(s):
    return float(s.replace(".", "").replace(",", "."))


def anio_de(p):
    m = re.findall(r"(20\d\d)", p.stem.split("__")[0])
    if m:
        return int(m[-1])
    return int(Counter(re.findall(r"\b(20[12]\d)\b", p.read_text(errors="ignore"))).most_common(1)[0][0])


NUM2 = r"\d{1,3}(?:[ .,]\d{3})*[.,]\d{2}"   # admite 2 148,96 | 2.148,96 | 2,149.94 | 73,77 | 72.57


def num2(t):
    t = t.replace(" ", "")
    dec = max(t.rfind(","), t.rfind("."))
    return float(t[:dec].replace(",", "").replace(".", "") + "." + t[dec + 1:])


ORDEN = ["Mazar", "Amaluza", "Pisayambo", "Daule-Peripa", "Coca Codo Sinclair"]
filas, fuera = [], []
for p in sorted(TXT.glob("*Parte_1*.txt")):
    a = anio_de(p)
    L = p.read_text(errors="ignore").split("\n")
    for i, ln in enumerate(L):
        U = ln.upper()
        # v2: encabezado = línea con MAZAR, AMALUZA y PISAYAMBO (DAULE puede ir en otra línea);
        # el orden de columnas es el mismo en todos los años revisados (2012–2025)
        if not ("MAZAR" in U and "AMALUZA" in U and "PISAYAMBO" in U):
            continue
        datos = {}
        for ln2 in L[i + 1: i + 90]:
            s2 = ln2.strip().upper()
            mes = next((k for k, m in enumerate(MESES) if s2.startswith(m)), None)
            if mes is None:
                continue
            nums = re.findall(NUM2, s2)
            if len(nums) == 5 and mes + 1 not in datos:
                datos[mes + 1] = [num2(x) for x in nums]
            if len(datos) == 12:
                break
        if len(datos) < 12:
            continue
        vals = [(m, c, v) for m, vs in datos.items() for c, v in zip(ORDEN, vs)]
        buenos = [x for x in vals if RANGO[x[1]][0] <= x[2] <= RANGO[x[1]][1]]
        if len(buenos) < 0.9 * len(vals):
            continue
        for m, c, v in vals:
            (filas.append((a, c, m, v, p.name)) if RANGO[c][0] <= v <= RANGO[c][1] else fuera.append((a, c, m, v)))
        break
df = pd.DataFrame(filas, columns=["anio", "embalse", "mes", "cota_msnm", "archivo"]).drop_duplicates(
    ["anio", "embalse", "mes"])
df.to_csv(BASE / "results/cenace_cotas_mensual.csv", index=False)
print(df.pivot_table(index="embalse", columns="anio", values="mes", aggfunc="count").fillna(0).astype(int).to_string())
print("fuera de rango (descartados):", len(fuera), fuera[:6])

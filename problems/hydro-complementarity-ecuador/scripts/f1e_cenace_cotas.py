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


filas, fuera = [], []
for p in sorted(TXT.glob("*Parte_1*.txt")):
    a = anio_de(p)
    L = p.read_text(errors="ignore").split("\n")
    for i, ln in enumerate(L):
        U = ln.upper()
        if not ("MAZAR" in U and "DAULE" in U and ("MES" in U or "AMALUZA" in U)):
            continue
        cols = sorted([(U.find(k), n) for k, n in EMB if k in U])
        cols = [n for _, n in cols]
        datos = []
        for ln2 in L[i + 1: i + 60]:
            s = ln2.strip().upper()
            if not s:
                continue
            mes = next((k for k, m in enumerate(MESES) if s.startswith(m)), None)
            if mes is None:
                if datos:
                    break
                continue
            nums = re.findall(NUM, s)
            if len(nums) != len(cols):
                continue
            datos.append((mes + 1, [num(x) for x in nums]))
        if len(datos) == 12:
            buenos = [(mes, c, v) for mes, vals in datos for c, v in zip(cols, vals)
                      if RANGO[c][0] <= v <= RANGO[c][1]]
            if len(buenos) < 0.9 * 12 * len(cols):
                continue          # otra tabla (p. ej. reserva en GWh): seguir buscando
            for mes, vals in datos:
                for c, v in zip(cols, vals):
                    if RANGO[c][0] <= v <= RANGO[c][1]:
                        filas.append((a, c, mes, v, p.name))
                    else:
                        fuera.append((a, c, mes, v))
            break
df = pd.DataFrame(filas, columns=["anio", "embalse", "mes", "cota_msnm", "archivo"]).drop_duplicates(
    ["anio", "embalse", "mes"])
df.to_csv(BASE / "results/cenace_cotas_mensual.csv", index=False)
print(df.pivot_table(index="embalse", columns="anio", values="mes", aggfunc="count").fillna(0).astype(int).to_string())
print("fuera de rango (descartados):", len(fuera), fuera[:6])

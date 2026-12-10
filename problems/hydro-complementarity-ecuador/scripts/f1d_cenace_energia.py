"""F1d — Energía neta anual (GWh) por central hidroeléctrica grande, desde los
anexos de los informes anuales de CENACE (Parte 2 / Parte 3).

Regla de extracción:
  - líneas que contienen 'C. H.' / 'C.H.' seguido de una central de la lista
    CENTRALES (opcionalmente ' U<n>' = unidad);
  - el ÚLTIMO número de la línea es el valor anual en GWh (en los anexos
    mensuales 2018–2020 la última columna es 'ANUAL'; en los de 2022+ la tabla
    solo trae el anual);
  - las unidades (U1, U2, ...) de una misma central se suman;
  - si hay 13 números en la línea, también se guardan los 12 meses
    (results/cenace_energia_mensual.csv).
  - año = el del nombre del archivo, o el más citado en el texto.
Control: se avisa si un valor anual supera la energía física máxima
(potencia nominal × 8784 h) → error de lectura.
"""
import re
from collections import Counter
from pathlib import Path
import pandas as pd

BASE = Path(__file__).resolve().parents[1]
TXT = BASE / "data/raw/cenace/txt"
R = BASE / "results"

CENTRALES = {  # nombre normalizado: (patrón, potencia nominal MW aprox. para el control)
    "Coca Codo Sinclair": (r"COCA CODO", 1500), "Paute": (r"PAUTE|MOLINO", 1100),
    "Sopladora": (r"SOPLADORA", 487), "Mazar": (r"MAZAR\b", 170),
    "Agoyán": (r"AGOY[AÁ]N", 160), "San Francisco": (r"SAN FRANCISCO(?! *DE)", 230),
    "Minas San Francisco": (r"MINAS ?-? ?SAN FRANCISCO", 275), "Delsitanisagua": (r"DELSITANISAGUA", 180),
    "Marcel Laniado": (r"MARCEL", 213), "Toachi": (r"TOACHI|ALLURIQ", 205),
    "Sarapullo": (r"SARAPULLO", 49), "Manduriacu": (r"MANDURIACU", 65),
    "Pucará": (r"PUCAR[AÁ]", 73),
}
NUM = r"\d{1,3}(?:\.\d{3})*,\d+|\d+,\d+"


def num(s):
    return float(s.replace(".", "").replace(",", "."))


def anio_de(p):
    m = re.findall(r"(20\d\d)", p.stem.split("__")[0])
    if m:
        return int(m[-1])
    return int(Counter(re.findall(r"\b(20[12]\d)\b", p.read_text(errors="ignore"))).most_common(1)[0][0])


anual, mensual, avisos = [], [], []
for p in sorted(TXT.glob("*Parte_[23]*.txt")):
    a = anio_de(p)
    for k, ln in enumerate(p.read_text(errors="ignore").split("\n"), 1):
        m = re.search(r"C\. ?H\. ?([A-ZÁÉÍÓÚÑ][A-ZÁÉÍÓÚÑ .\-]+?)(?: U ?\d+)?\s{2,}(.*)$", ln)
        if not m:
            continue
        nombre, resto = m.group(1).upper(), m.group(2)
        c = next((c for c, (pat, _) in CENTRALES.items() if re.search(pat, nombre)), None)
        if not c or (c == "San Francisco" and "MINAS" in nombre):
            continue
        nums = re.findall(NUM, resto)
        if len(nums) not in (1, 13):
            continue
        v = num(nums[-1])
        anual.append((a, c, v, p.name, k))
        if len(nums) == 13:
            for mes, x in enumerate(nums[:12], 1):
                mensual.append((a, c, mes, num(x), p.name, k))

an = pd.DataFrame(anual, columns=["anio", "central", "gwh", "archivo", "linea"])
# una fuente por (año, central): el archivo con más líneas para esa central se suma por unidades
agr = (an.groupby(["anio", "central", "archivo"]).agg(gwh=("gwh", "sum"), n_lineas=("gwh", "size"))
         .reset_index().sort_values("n_lineas").drop_duplicates(["anio", "central"], keep="last"))
for i, r in agr.iterrows():
    tope = CENTRALES[r.central][1] * 8.784
    if r.gwh > tope and r.gwh / 1000 <= tope:
        # tabla en MWh (p. ej. tabla de factor de planta): se convierte y se anota
        agr.loc[i, "gwh"] = r.gwh / 1000
        avisos.append(f"{r.anio} {r.central}: valor en MWh convertido a GWh ({r.gwh/1000:.1f})")
    elif r.gwh > tope:
        avisos.append(f"{r.anio} {r.central}: {r.gwh:.1f} GWh > tope físico {tope:.0f}")
agr.sort_values(["central", "anio"]).to_csv(R / "cenace_energia_anual.csv", index=False)
me = pd.DataFrame(mensual, columns=["anio", "central", "mes", "gwh", "archivo", "linea"])
me = me.groupby(["anio", "central", "mes"], as_index=False)["gwh"].sum()
me.to_csv(R / "cenace_energia_mensual.csv", index=False)
print(agr.pivot(index="central", columns="anio", values="gwh").round(0).fillna(-1).astype(int)
      .replace(-1, ".").to_string())
print("meses con energía mensual:", me.groupby("anio").central.nunique().to_dict())
print("\n".join(avisos) or "sin avisos de tope físico")

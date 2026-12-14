"""F7b — Caudal medio mensual por estación desde el texto de los Anuarios
Hidrológicos del INAMHI (F7a).

Regla de extracción (fija):
  - bloque = página con "CAUDALES MEDIOS DIARIOS"; código de estación = primer
    patrón H\\d{3,4} del bloque (se normaliza a H0894); nombre = texto que lo sigue;
  - línea de meses = la que contiene DIA y ENE…DIC (sus posiciones definen las
    columnas);
  - fila "Caudal Medio": cada número se asigna al mes cuya cabecera está más
    cerca en posición horizontal (los meses sin dato quedan vacíos);
  - el año es el del archivo (los anuarios son de un año).
Formato numérico: en estos anuarios el punto es decimal (75.086).
Control: se descartan valores negativos y se marca si una estación aparece dos
veces el mismo año con valores distintos.
Salida: results/inamhi_caudal_mensual.csv (codigo, nombre, anio, mes, q_m3s, archivo)
"""
import re
from pathlib import Path
import pandas as pd

BASE = Path(__file__).resolve().parents[1]
TXT = BASE / "data/raw/inamhi/txt"
MESES = ["ENE", "FEB", "MAR", "ABR", "MAY", "JUN", "JUL", "AGO", "SEP", "OCT", "NOV", "DIC"]
NUM = re.compile(r"-?\d+(?:[.,]\d+)?")
filas = []
for f in sorted(TXT.glob("AH_*.txt")):
    if "automaticas" in f.name:
        continue
    anio = int(re.search(r"AH_(\d{4})", f.name).group(1))
    for pag in f.read_text(errors="ignore").split("\f"):
        if not re.search(r"CAUDALES\s+MEDIOS\s+DIARIOS", pag, re.I):
            continue
        L = pag.split("\n")
        cod = None
        for ln in L[:25]:
            m = re.search(r"\bH\s?(\d{3,4})\b\s+(.*\S)?", ln)
            if m:
                cod = f"H{int(m.group(1)):04d}"
                # R5: cortar el texto residual de encabezado (área de drenaje, coordenadas, etc.)
                nombre = re.split(r"\s{2,}|\b(?:Area|Área|AREA|Latitud|Longitud|Altitud|Drenaje)\b", (m.group(2) or "").strip())[0].strip()
                break
        if not cod:
            continue
        cab = next((ln for ln in L if re.search(r"\bDIA\b", ln) and sum(mm in ln.upper() for mm in MESES) >= 10), None)
        med = next((ln for ln in L if re.match(r"\s*Caudal\s+Medio", ln, re.I)), None)
        if not cab or not med:
            continue
        U = cab.upper()
        pos = []
        for mm in MESES:
            k = U.find(mm)
            pos.append(k + len(mm) / 2 if k >= 0 else None)
        cuerpo = med[re.search(r"Medio", med, re.I).end():]
        off = len(med) - len(cuerpo)
        for m in NUM.finditer(cuerpo):
            x = off + (m.start() + m.end()) / 2
            v = float(m.group().replace(",", "."))
            cand = [(abs(x - p), i) for i, p in enumerate(pos) if p is not None]
            if not cand or v < 0:
                continue
            d, i = min(cand)
            if d > 12:          # número fuera de cualquier columna: se ignora
                continue
            filas.append((cod, nombre, anio, i + 1, v, f.name))
df = pd.DataFrame(filas, columns=["codigo", "nombre", "anio", "mes", "q_m3s", "archivo"])
dup = df.groupby(["codigo", "anio", "mes"]).q_m3s.nunique()
df["duplicado"] = df.set_index(["codigo", "anio", "mes"]).index.isin(dup[dup > 1].index)
df = df.drop_duplicates(["codigo", "anio", "mes", "q_m3s"])
df.to_csv(BASE / "results/inamhi_caudal_mensual.csv", index=False)
print(df.groupby("anio").codigo.nunique().to_string())
print("estaciones:", df.codigo.nunique(), "| filas:", len(df), "| duplicados:", int(df.duplicado.sum()))

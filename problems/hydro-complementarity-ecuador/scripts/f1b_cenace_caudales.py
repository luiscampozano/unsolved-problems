"""F1b — Extrae de los informes anuales de CENACE (texto de pdftotext -layout)
las filas de caudales medios mensuales afluentes (m3/s) por embalse/central.

Regla de extracción (documentada para auditoría):
  - se buscan líneas que empiecen con el nombre de una central conocida
    (ver NOMBRES) seguido de exactamente 12 números en formato ecuatoriano
    (coma decimal, punto de miles opcional);
  - solo se aceptan si la página contiene la palabra 'caudal'
    (para no confundirlas con tablas de energía o cotas);
  - el año se toma del nombre del archivo ('..._2024__id....txt').

Salida: results/cenace_caudal_mensual.csv
  (anio, central, mes, q_m3s, archivo, linea)
Si una central aparece dos veces en el mismo informe con valores distintos,
se guardan ambas y se marca 'duplicado' para revisión manual.
"""
import re, sys
from pathlib import Path
import pandas as pd

BASE = Path(__file__).resolve().parents[1]
TXT = BASE / "data/raw/cenace/txt"
OUT = BASE / "results/cenace_caudal_mensual.csv"

NOMBRES = {
    "LATERAL AMALUZA": "Lateral Amaluza", "INGRESO AMALUZA": "Ingreso Amaluza",
    "AMALUZA": "Amaluza", "MAZAR": "Mazar", "PISAYAMBO": "Pisayambo",
    "DAULE": "Daule-Peripa", "AGOY": "Agoyán", "DELSITANISAGUA": "Delsitanisagua",
    "COCA CODO": "Coca Codo Sinclair", "MINAS SAN FRANCISCO": "Minas San Francisco",
    "MINAS": "Minas San Francisco", "SOPLADORA": "Sopladora", "PAUTE": "Paute",
    "COMPLEJO MAZAR": "Complejo Mazar-Amaluza", "TOACHI": "Toachi", "BABA": "Baba", "MANDURIACU": "Manduriacu", "SAN FRANCISCO": "San Francisco",
}
NUM = r"-?\d{1,3}(?:\.\d{3})*,\d+|-?\d+,\d+"


def num(s):
    return float(s.replace(".", "").replace(",", "."))


def anio_de(path):
    """Año del informe: del nombre del archivo; si no lo trae, el año más
    citado en el texto (p. ej. 'Informe_Anual_Parte_1' de 2025)."""
    m = re.findall(r"(20\d\d)", path.stem.split("__")[0])
    if m:
        return int(m[-1])
    from collections import Counter
    c = Counter(re.findall(r"\b(20[12]\d)\b", path.read_text(errors="ignore")))
    return int(c.most_common(1)[0][0])


def prioridad(nombre):
    """El Informe Anual (2 decimales) manda sobre el Informe Operativo (1 decimal)."""
    return 1 if "Operativo" in nombre else 0


def extraer(path):
    texto = path.read_text(errors="ignore")
    paginas = texto.split("\f")
    filas = []
    desplaz = 0   # líneas antes de esta página (corrección auditoría R5: antes se contaba +1 por página)
    for pag in paginas:
        lineas = pag.split("\n")
        es_caudal = re.search(r"caudal", pag, re.I)
        for k, ln in enumerate(lineas):
            linea_global = desplaz + k + 1
            if not es_caudal:
                continue
            s = ln.strip()
            up = s.upper()
            clave = next((c for c in NOMBRES if up.startswith(c)), None)
            if not clave:
                continue
            nums = re.findall(NUM, s[len(clave):])
            if len(nums) < 12:
                continue
            # con más de 12 números (diseño a dos columnas, p. ej. 2013) se toman
            # los 12 primeros y se marca la fila para revisión
            extra = len(nums) > 12
            for m, v in enumerate(nums[:12], 1):
                filas.append((NOMBRES[clave], m, num(v), path.name, linea_global, extra))
        desplaz += pag.count("\n")
    return filas


def main():
    regs = []
    for p in sorted(TXT.glob("*.txt")):
        a = anio_de(p)
        for c, m, q, f, l, x in extraer(p):
            regs.append((a, c, m, q, f, l, x, prioridad(f)))
    df = pd.DataFrame(regs, columns=["anio", "central", "mes", "q_m3s", "archivo", "linea",
                                     "fila_recortada", "prioridad"])
    # una sola fuente por (año, central): la de mayor prioridad (menor número)
    mejor = df.groupby(["anio", "central"])["prioridad"].transform("min")
    df["usado"] = df["prioridad"] == mejor
    if df.empty:
        print("sin filas"); return
    g = df[df.usado].groupby(["anio", "central", "mes"])["q_m3s"].nunique()
    dup = g[g > 1].reset_index()[["anio", "central"]].drop_duplicates()
    df["duplicado"] = df.set_index(["anio", "central"]).index.isin(
        dup.set_index(["anio", "central"]).index)
    df = df.drop_duplicates(["anio", "central", "mes", "q_m3s"])
    OUT.parent.mkdir(exist_ok=True)
    df.sort_values(["anio", "central", "mes"]).to_csv(OUT, index=False)
    print(df.groupby(["anio"])["central"].unique().to_string())
    if len(dup):
        print("DUPLICADOS a revisar:\n", dup.to_string())


if __name__ == "__main__":
    main()

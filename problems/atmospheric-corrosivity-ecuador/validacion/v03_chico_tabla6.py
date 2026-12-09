"""v03: coteja data/micat_chico2017_tabla6.csv (extraída con lectura automática)
contra el XML de texto completo de Europe PMC (PMC5553418), Tabla 6.
Fuente: https://www.ebi.ac.uk/europepmc/webservices/rest/PMC5553418/fullTextXML"""
import os, sys, urllib.request
import xml.etree.ElementTree as ET
import pandas as pd

URL = "https://www.ebi.ac.uk/europepmc/webservices/rest/PMC5553418/fullTextXML"
raiz = ET.fromstring(urllib.request.urlopen(URL, timeout=120).read())
tab = None
for tw in raiz.iter("table-wrap"):
    lab = tw.find("label")
    if lab is not None and lab.text and lab.text.strip() == "Table 6":
        tab = tw
assert tab is not None, "no se encontró la Tabla 6"
filas = []
for tr in tab.iter("tr"):
    celdas = ["".join(td.itertext()).strip() for td in tr if td.tag in ("td",)]
    if celdas and celdas[0].startswith("M"):
        assert len(celdas) == 8, celdas
        filas.append(celdas)
print("filas en el XML:", len(filas))
mia = pd.read_csv(os.path.join(os.path.dirname(__file__), "..", "data", "micat_chico2017_tabla6.csv"), dtype=str).fillna("-")
ok = len(filas) == len(mia)
cols = ["codigo", "acero_1a_um", "T_C", "HR_pct", "TOW_frac", "precip_mm", "SO2_mgm2d", "Cl_mgm2d"]
for k, (f, (_, r)) in enumerate(zip(filas, mia.iterrows())):
    for c, v in zip(cols, f):
        a, b = v.replace(",", "."), r[c]
        try:
            igual = (a == b) or abs(float(a) - float(b)) < 1e-9
        except ValueError:
            igual = a.strip("-") == b.strip("-")
        if not igual:
            ok = False
            print(f"fila {k+1} {c}: XML={v!r} CSV={b!r}")
print("v03:", "PASA" if ok else "FALLA")
sys.exit(0 if ok else 1)

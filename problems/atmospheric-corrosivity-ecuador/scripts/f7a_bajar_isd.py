"""F7a: observaciones horarias de superficie (NOAA ISD-Lite) de estaciones del
Ecuador, para validar la humedad de ERA5 de forma independiente.
Fuente: NOAA Integrated Surface Database, versión Lite, espejo público en AWS
(bucket noaa-isd-pds, sin clave). Lista de estaciones: isd-history.csv (NCEI).
Años: 1993, 1994 (período MICAT) y 2015-2024.
Salidas: data/isd/estaciones_ec.csv y data/isd/<USAF>-<WBAN>-<año>.gz (crudos)
"""
import os, io, csv, time, urllib.request

D = os.path.join(os.path.dirname(__file__), "..", "data", "isd")
os.makedirs(D, exist_ok=True)
ANIOS = [1993, 1994] + list(range(2015, 2025))
h = urllib.request.urlopen("https://www.ncei.noaa.gov/pub/data/noaa/isd-history.csv", timeout=120).read().decode()
filas = [r for r in csv.DictReader(io.StringIO(h)) if r["CTRY"] == "EC" and r["LAT"] and r["LON"]]
sel = []
for r in filas:
    ini, fin = int(r["BEGIN"][:4]), int(r["END"][:4])
    if fin < 1993 or ini > 2024:
        continue
    sel.append(r)
with open(os.path.join(D, "estaciones_ec.csv"), "w", newline="") as f:
    w = csv.DictWriter(f, fieldnames=["USAF", "WBAN", "STATION NAME", "LAT", "LON", "ELEV(M)", "BEGIN", "END"])
    w.writeheader()
    for r in sel:
        w.writerow({k: r[k] for k in w.fieldnames})
n = 0
for r in sel:
    for y in ANIOS:
        if not (int(r["BEGIN"][:4]) <= y <= int(r["END"][:4])):
            continue
        nombre = f"{r['USAF']}-{r['WBAN']}-{y}.gz"
        dest = os.path.join(D, nombre)
        if os.path.exists(dest):
            continue
        u = f"https://noaa-isd-pds.s3.amazonaws.com/isd-lite/data/{y}/{nombre}"
        try:
            b = urllib.request.urlopen(u, timeout=60).read()
            open(dest, "wb").write(b); n += 1
        except urllib.error.HTTPError as e:
            if e.code not in (403, 404):
                raise
print(len(sel), "estaciones en la lista;", n, "archivos nuevos")

"""F0 — Inventario de datos públicos (no calcula tendencias).

Lista los mareógrafos del PSMSL en la caja Ecuador–norte de Perú (RLR y métricos),
cuenta los meses válidos de las series RLR y busca estaciones GNSS del Nevada
Geodetic Laboratory (NGL) cerca de Guayaquil y La Libertad.

Uso:  python scripts/f0_inventario.py > results/f0_inventario.txt
"""
import datetime as dt
import urllib.request

PSMSL = "https://psmsl.org/data/obtaining"
NGL = "https://geodesy.unr.edu/NGLStationPages/DataHoldings.txt"
CAJA = dict(lat=(-6.0, 2.5), lon=(-93.0, -78.0))   # Ecuador continental + Galápagos + bordes
CAJA_GNSS = dict(lat=(-3.6, -1.0), lon=(-81.5, -79.3))  # golfo de Guayaquil y península


def get(url):
    with urllib.request.urlopen(url, timeout=120) as r:
        return r.read().decode("latin-1")


def en_caja(lat, lon, c):
    return c["lat"][0] < lat < c["lat"][1] and c["lon"][0] < lon < c["lon"][1]


def estaciones(tipo):
    out = []
    for linea in get(f"{PSMSL}/{tipo}.monthly.data/filelist.txt").splitlines():
        p = [x.strip() for x in linea.split(";")]
        if len(p) < 7:
            continue
        sid, lat, lon, nombre = int(p[0]), float(p[1]), float(p[2]), p[3]
        if en_caja(lat, lon, CAJA):
            out.append((sid, lat, lon, nombre))
    return out


def cobertura_rlr(sid):
    meses = [l.split(";") for l in get(f"{PSMSL}/rlr.monthly.data/{sid}.rlrdata").splitlines()]
    validos = [(float(m[0]), int(m[1])) for m in meses if len(m) > 2 and int(m[1]) > -90000]
    if not validos:
        return 0, None, None
    return len(validos), validos[0][0], validos[-1][0]


def main():
    print("# Inventario F0 —", dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%d %H:%M UTC"))
    rlr = estaciones("rlr")
    ids_rlr = {s[0] for s in rlr}
    print("\n## PSMSL, series RLR (aptas para tendencias)")
    print("id | nombre | lat | lon | meses válidos | primer mes | último mes")
    for sid, lat, lon, nom in rlr:
        n, a, b = cobertura_rlr(sid)
        print(f"{sid} | {nom} | {lat:.3f} | {lon:.3f} | {n} | {a} | {b}")
    print("\n## PSMSL, solo métricas (el PSMSL advierte: no aptas para tendencias)")
    for sid, lat, lon, nom in estaciones("met"):
        if sid not in ids_rlr:
            print(f"{sid} | {nom} | {lat:.3f} | {lon:.3f}")
    print("\n## NGL (GNSS) en el golfo de Guayaquil y la península")
    print("estación | lat | lon | inicio | fin | nº soluciones")
    for linea in get(NGL).splitlines()[1:]:
        p = linea.split()
        if len(p) < 11:
            continue
        lat, lon = float(p[1]), float(p[2])
        lon = lon - 360 if lon > 180 else lon
        if en_caja(lat, lon, CAJA_GNSS):
            print(f"{p[0]} | {lat:.4f} | {lon:.4f} | {p[7]} | {p[8]} | {p[10]}")
    print("(Si la tabla está vacía: el NGL no procesa ninguna estación en esa caja.)")


if __name__ == "__main__":
    main()

"""F0 — Descarga de datos públicos con registro de URL, fecha y SHA-256.

Uso:  python scripts/f0_descargar.py
Escribe en data/raw/ y añade una fila por archivo a data/raw/registro.csv.
Los archivos de más de 10 MB se guardan comprimidos (.gz); el hash es del archivo original.
"""
import csv, datetime as dt, gzip, hashlib, pathlib, urllib.request

RAIZ = pathlib.Path(__file__).resolve().parents[1] / "data" / "raw"
PSMSL = "https://psmsl.org/data/obtaining/rlr.monthly.data/{}.rlrdata"
UH = "https://uhslc.soest.hawaii.edu/data/csv"
FUENTES = [
    # (carpeta, nombre, url, descripción)
    ("psmsl", "rlr_2348_la_libertad_iii.txt", PSMSL.format(2348), "PSMSL RLR mensual La Libertad III"),
    ("psmsl", "rlr_544_la_libertad_ii.txt", PSMSL.format(544), "PSMSL RLR mensual La Libertad II (control de escalones)"),
    ("psmsl", "rlr_1645_baltra_b.txt", PSMSL.format(1645), "PSMSL RLR mensual Baltra-B"),
    ("psmsl", "rlr_1472_santa_cruz.txt", PSMSL.format(1472), "PSMSL RLR mensual Santa Cruz (Galápagos)"),
    ("psmsl", "rlr_1277_puerto_bolivar.txt", PSMSL.format(1277), "PSMSL RLR mensual Puerto Bolívar (vecino para escalones)"),
    ("psmsl", "rlr_475_talara.txt", PSMSL.format(475), "PSMSL RLR mensual Talara, Perú (vecino para escalones)"),
    ("psmsl", "rlr_2186_talara_b.txt", PSMSL.format(2186), "PSMSL RLR mensual Talara B, Perú (vecino para escalones)"),
    ("uhslc", "h091a_rq.csv", f"{UH}/rqds/pacific/hourly/h091a.csv", "UHSLC calidad investigación horario La Libertad"),
    ("uhslc", "d091a_rq.csv", f"{UH}/rqds/pacific/daily/d091a.csv", "UHSLC calidad investigación diario La Libertad"),
    ("uhslc", "h091_fast.csv", f"{UH}/fast/hourly/h091.csv", "UHSLC entrega rápida horario La Libertad (incluye 2025-2026)"),
    ("uhslc", "d091_fast.csv", f"{UH}/fast/daily/d091.csv", "UHSLC entrega rápida diario La Libertad"),
    ("sirgas", "SIRGAS2022_NEH.VEL.gz", "https://www.sirgas.org/archive/gps/SIRGAS/SIRGAS2022/SIRGAS2022_NEH.VEL.gz", "SIRGAS2022 velocidades N/E/Up por tramo (DGFI-TUM), IGb14"),
    ("sirgas", "SIRGAS2022_NEH.CRD.gz", "https://www.sirgas.org/archive/gps/SIRGAS/SIRGAS2022/SIRGAS2022_NEH.CRD.gz", "SIRGAS2022 coordenadas lat/lon/h por tramo"),
    ("noaa", "sstoi.indices", "https://www.cpc.ncep.noaa.gov/data/indices/sstoi.indices", "NOAA CPC anomalías TSM Niño 1+2, 3, 4, 3.4"),
    ("noaa", "nina12_ersstv6_psl.data", "https://psl.noaa.gov/data/correlation/nina1.data", "NOAA PSL Niño 1+2 absoluto, ERSST v6, desde 1948 (CPC empieza en 1982)"),
    ("noaa", "oni.ascii.txt", "https://www.cpc.ncep.noaa.gov/data/indices/oni.ascii.txt", "NOAA CPC ONI"),
]


def main(solo=None):
    RAIZ.mkdir(parents=True, exist_ok=True)
    reg = RAIZ / "registro.csv"
    nuevo = not reg.exists()
    with reg.open("a", newline="") as f:
        w = csv.writer(f)
        if nuevo:
            w.writerow(["archivo", "url", "fecha_utc", "sha256", "bytes", "descripcion"])
        for carpeta, nombre, url, desc in FUENTES:
            if solo and nombre not in solo:
                continue
            with urllib.request.urlopen(url, timeout=300) as r:
                datos = r.read()
            sha = hashlib.sha256(datos).hexdigest()
            destino = RAIZ / carpeta / nombre
            destino.parent.mkdir(parents=True, exist_ok=True)
            if len(datos) > 10_000_000:
                destino = destino.with_name(nombre + ".gz")
                destino.write_bytes(gzip.compress(datos, mtime=0))
            else:
                destino.write_bytes(datos)
            fecha = dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%d %H:%M")
            w.writerow([str(destino.relative_to(RAIZ)), url, fecha, sha, len(datos), desc])
            print(f"{destino.relative_to(RAIZ)}  {len(datos):>10} B  {sha[:16]}")


if __name__ == "__main__":
    import sys
    main(sys.argv[1:] or None)

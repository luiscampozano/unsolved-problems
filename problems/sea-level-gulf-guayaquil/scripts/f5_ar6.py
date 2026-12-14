"""F5 — Proyecciones IPCC AR6 en los mareógrafos ecuatorianos (método M6).

Lee del zip oficial en Zenodo (doi:10.5281/zenodo.6382554, versión 20210809) solo los archivos
necesarios, sin bajar los 9 GB:
  - total_<ssp>_medium_confidence_values.nc  (SSP1-2.6, SSP2-4.5, SSP5-8.5)
  - verticallandmotion_ssp245_medium_confidence_values.nc  (término de suelo que usa el AR6)
Variante M6: total − suelo AR6 + suelo medido con GNSS (SIRGAS2022), con su incertidumbre
sumada en cuadratura a la mitad del rango 17–83 % (supuesto declarado: distribución ~normal).
Uso:  python scripts/f5_ar6.py
Salidas: results/f5_ar6_proyecciones.csv, results/f5_ar6_variante_suelo.csv
Los .nc NO se guardan en el repo (pesan ~370 MB); su SHA-256 queda en data/raw/registro.csv.
"""
import csv, datetime as dt, gzip, hashlib, io, pathlib
import numpy as np, pandas as pd, xarray as xr
from remotezip import RemoteZip

R = pathlib.Path(__file__).resolve().parents[1]
OUT, RAW = R / "results", R / "data" / "raw"
URL = "https://zenodo.org/api/records/6382554/files/ar6-regional-confidence.zip/content"
BASE = "ar6-regional-confidence/regional/confidence_output_files/medium_confidence/"
ARCH = {f"total_{s}": f"{s}/total_{s}_medium_confidence_values.nc" for s in ("ssp126", "ssp245", "ssp585")}
ARCH["vlm"] = "ssp245/verticallandmotion_ssp245_medium_confidence_values.nc"
PSMSL = {2348: "La Libertad III", 544: "La Libertad II", 1645: "Baltra-B", 1472: "Santa Cruz"}
ANIOS = [2020, 2030, 2050, 2100]
Q = [0.17, 0.5, 0.83]


def suelo_sirgas():
    """Velocidad vertical (mm/a) y sigma por tramo, de SIRGAS2022_NEH.VEL."""
    filas = {}
    for l in gzip.open(RAW / "sirgas" / "SIRGAS2022_NEH.VEL.gz", "rt", errors="replace"):
        p = l.split()
        if len(p) >= 12 and p[1] in ("SEEC", "GYEC", "GLPS"):
            filas.setdefault(p[1], []).append((float(p[7]) * 1000, float(p[8]) * 1000, p[-2], p[-1]))
    return filas


def main():
    datos, reg = {}, []
    cache = R / "cache"            # ignorado por git
    cache.mkdir(exist_ok=True)
    with RemoteZip(URL) as z:
        for k, rel in ARCH.items():
            f = cache / pathlib.Path(rel).name
            if not f.exists():
                f.write_bytes(z.read(BASE + rel))
                b = f.read_bytes()
                reg.append([f"(no guardado) {rel}", URL, dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%d %H:%M"),
                            hashlib.sha256(b).hexdigest(), len(b), "AR6 confianza media, extraído del zip de Zenodo"])
            datos[k] = xr.open_dataset(f, engine="netcdf4").load()
    with open(RAW / "registro.csv", "a", newline="") as f:
        csv.writer(f).writerows(reg)

    ids = datos["total_ssp245"]["locations"].values
    filas = []
    for sid, nom in PSMSL.items():
        if sid not in ids:
            print(f"aviso: {sid} {nom} no está en el AR6")
            continue
        for k in list(ARCH):
            v = datos[k]["sea_level_change"].sel(locations=sid)
            for a in ANIOS:
                for q in Q:
                    val = float(v.sel(years=a).sel(quantiles=q, method="nearest"))
                    filas.append(dict(psmsl=sid, estacion=nom, variable=k, anio=a, cuantil=q, mm=round(val, 1)))
    P = pd.DataFrame(filas)
    P.to_csv(OUT / "f5_ar6_proyecciones.csv", index=False)

    # variante: cambiar el suelo AR6 por el medido (velocidad constante desde 2005, punto medio de 1995-2014)
    s = suelo_sirgas()
    # El AR6 usa la lista PSMSL de 2021: La Libertad es la 544 (misma ubicación que la 2348);
    # Santa Cruz (1472) no está, se usa Baltra-B (1645), a ~35 km.
    casos = [("La Libertad", 544, "SEEC 2012-2016", s["SEEC"][0]),
             ("La Libertad", 544, "SEEC 2016-2022", s["SEEC"][1]),
             ("Guayaquil (GYEC, sin mareógrafo; base La Libertad)", 544, "GYEC 2008-2014", (s["GYEC"][0][0], max(t[1] for t in s["GYEC"]), s["GYEC"][0][2], s["GYEC"][-1][3])),  # v14: misma velocidad en ambos tramos; mayor sigma
             ("Galápagos (Baltra)", 1645, "GLPS 2012-2022", s["GLPS"][-1])]
    var = []
    for nom, sid, etiqueta, (vh, sig, ini, fin) in casos:
        for ssp in ("ssp126", "ssp245", "ssp585"):
            for a in ANIOS:
                g = P[(P.psmsl == sid) & (P.anio == a)]
                tot = g[g.variable == f"total_{ssp}"].set_index("cuantil").mm
                vlm = g[g.variable == "vlm"].set_index("cuantil").mm
                dtaños = a - 2005
                suelo_rel = -vh * dtaños          # suelo que baja => mar relativo sube
                med = tot[0.5] - vlm[0.5] + suelo_rel
                semi = np.sqrt(((tot[0.83] - tot[0.17]) / 2) ** 2 + (sig * dtaños) ** 2)
                var.append(dict(lugar=nom, suelo=etiqueta, vh_mm_a=round(vh, 2), sigma_mm_a=round(sig, 2), ssp=ssp, anio=a,
                                ar6_mediana_mm=tot[0.5], ar6_suelo_mediana_mm=vlm[0.5],
                                variante_mediana_mm=round(med, 0), variante_17_mm=round(med - semi, 0),
                                variante_83_mm=round(med + semi, 0)))
    V = pd.DataFrame(var)
    V.to_csv(OUT / "f5_ar6_variante_suelo.csv", index=False)
    pd.set_option("display.width", 220)
    print(P[(P.cuantil == 0.5)].pivot_table(index=["estacion", "variable"], columns="anio", values="mm").to_string())
    print(V[V.anio.isin([2050, 2100])].to_string(index=False))


if __name__ == "__main__":
    main()

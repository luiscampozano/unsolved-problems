"""F2 — Altimetría CMEMS y prueba de cierre mareógrafo = satélite − suelo (método M3).

Necesita las credenciales de Copernicus Marine en variables de entorno
(COPERNICUSMARINE_SERVICE_USERNAME / COPERNICUSMARINE_SERVICE_PASSWORD), que el workflow toma de los
secrets del repo. Producto: SEALEVEL_GLO_PHY_L4_MY_008_047 (DUACS, multimisión), mensual.
M3 (pre-registro v1): promedio de celdas oceánicas a ≤ 30 km del mareógrafo, mismos meses válidos;
VLM estimado = tendencia(altimetría − mareógrafo); cierre si |VLM_est − VLM_GNSS| ≤ 2·sqrt(σ1² + σ2²).
Uso:  python scripts/f2_altimetria.py descargar   (guarda data/raw/cmems/*.nc y el hash)
      python scripts/f2_altimetria.py cierre
"""
import csv, datetime as dt, gzip, hashlib, pathlib, sys
import numpy as np, pandas as pd, xarray as xr

R = pathlib.Path(__file__).resolve().parents[1]
RAW, OUT = R / "data" / "raw", R / "results"
sys.path.insert(0, str(pathlib.Path(__file__).parent))
SITIOS = {"La Libertad": dict(psmsl=2348, lon=-80.917, lat=-2.200, caja=(-81.6, -80.2, -2.9, -1.5), gnss="SEEC"),
          "Santa Cruz": dict(psmsl=1472, lon=-90.311, lat=-0.753, caja=(-91.0, -89.6, -1.45, -0.05), gnss="GLPS")}
DATASETS = ["cmems_obs-sl_glo_phy-ssh_my_allsat-l4-duacs-0.125deg_P1M-m",
            "cmems_obs-sl_glo_phy-ssh_my_allsat-l4-duacs-0.25deg_P1M-m"]


def descargar():
    import copernicusmarine as cm
    (RAW / "cmems").mkdir(parents=True, exist_ok=True)
    for nom, s in SITIOS.items():
        x0, x1, y0, y1 = s["caja"]
        destino = RAW / "cmems" / f"sla_{s['psmsl']}.nc"
        for ds in DATASETS:
            try:
                cm.subset(dataset_id=ds, variables=["sla"], minimum_longitude=x0, maximum_longitude=x1,
                          minimum_latitude=y0, maximum_latitude=y1, start_datetime="1993-01-01",
                          end_datetime="2026-12-31", output_directory=str(destino.parent),
                          output_filename=destino.name, overwrite=True)
                break
            except Exception as e:
                print(f"{ds}: {e}")
        b = destino.read_bytes()
        with open(RAW / "registro.csv", "a", newline="") as f:
            csv.writer(f).writerow([f"cmems/{destino.name}", f"copernicusmarine:{ds}",
                                    dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%d %H:%M"),
                                    hashlib.sha256(b).hexdigest(), len(b), f"CMEMS SLA mensual, caja {nom}"])


def serie_alt(s):
    d = xr.open_dataset(RAW / "cmems" / f"sla_{s['psmsl']}.nc")["sla"]
    lon, lat = np.meshgrid(d.longitude.values, d.latitude.values)
    km = 111.2 * np.hypot((lon - s["lon"]) * np.cos(np.radians(s["lat"])), lat - s["lat"])
    m = xr.DataArray(km <= 30, dims=("latitude", "longitude"))
    serie = d.where(m).mean(("latitude", "longitude")).to_series() * 1000.0  # mm
    serie.index = pd.PeriodIndex(serie.index, freq="M")
    return serie


def gnss(nombre):
    out = []
    for l in gzip.open(RAW / "sirgas" / "SIRGAS2022_NEH.VEL.gz", "rt", errors="replace"):
        p = l.split()
        if len(p) >= 12 and p[1] == nombre:
            out.append((float(p[7]) * 1000, float(p[8]) * 1000, p[-2], p[-1]))
    return out


def cierre():
    from f1_tendencias import psmsl, completitud, ajustar
    filas = []
    for nom, s in SITIOS.items():
        alt = serie_alt(s)
        tg = completitud(psmsl(s["psmsl"]))
        comun = alt.index.intersection(tg.dropna().index)
        comun = comun[comun <= pd.Period("2024-12", "M")]
        a, t = alt[comun], tg[comun]
        pa, sa, _, _ = ajustar(a.reindex(pd.period_range(comun.min(), comun.max(), freq="M")))
        pt, st, _, _ = ajustar(t.reindex(pd.period_range(comun.min(), comun.max(), freq="M")))
        dif = (a - t).reindex(pd.period_range(comun.min(), comun.max(), freq="M"))
        pdif, sdif, _, _ = ajustar(dif)
        vlm_est, sig_est = pdif["t"], sdif["t"]          # altimetría − mareógrafo = movimiento del suelo
        for vh, sig, ini, fin in gnss(s["gnss"]):
            lim = 2 * np.hypot(sig_est, sig)
            filas.append(dict(sitio=nom, meses=len(comun), alt_mm_a=pa["t"], alt_ic95=1.96 * sa["t"],
                              tg_mm_a=pt["t"], tg_ic95=1.96 * st["t"], vlm_estimado=vlm_est, vlm_est_sigma=sig_est,
                              gnss=f"{s['gnss']} {ini}..{fin}", vlm_gnss=vh, vlm_gnss_sigma=sig,
                              diferencia=vlm_est - vh, limite_2sigma=lim, cierra=abs(vlm_est - vh) <= lim))
    T = pd.DataFrame(filas)
    T.to_csv(OUT / "f2_cierre.csv", index=False, float_format="%.2f")
    print(T.to_string(index=False))


if __name__ == "__main__":
    {"descargar": descargar, "cierre": cierre}[sys.argv[1]]()

"""F3 — Velocidad del suelo en la línea de vista (LOS) sobre Guayaquil con interferogramas LiCSAR (método M7).

Pre-registro M7 (diario, sesión 2, escrito antes de correr):
  - Marcos LiCSAR que cubren Guayaquil: 018A_09253_131313 (ascendente) y 040D_09102_131313 (descendente).
  - Recorte: lon −80.10 a −79.70, lat −2.35 a −1.95 (Guayaquil, Durán, Samborondón). Multilook 2×2 (~110 m).
  - Interferogramas con fechas entre 2016-01-01 y 2026-11-30 y separación ≤ 48 días.
  - Fase desenvuelta (rad) → mm con −λ/(4π), λ = 55,465763 mm (positivo = hacia el satélite).
  - Píxel válido en un interferograma: coherencia ≥ 0,30 y fase finita y distinta de 0.
  - Referencia principal: a cada interferograma se le resta la mediana de sus píxeles válidos (toda la escena).
    Sensibilidad: mediana de la caja de cerros del oeste (lon −79.99 a −79.95, lat −2.18 a −2.13).
  - Velocidad por apilamiento: v = Σ desplazamiento / Σ Δt sobre interferogramas válidos del píxel;
    se exige ≥ 40 interferogramas válidos. Sin corrección atmosférica (limitación declarada).
Uso:  python scripts/f3_insar.py 040D_09102_131313 [hilos]
Salida: results/f3_<marco>_los.npz (velocidades, conteos, coherencia media, vectores E/N/U) y un resumen.
"""
import concurrent.futures as cf, datetime as dt, json, os, pathlib, re, sys, time, urllib.request
import numpy as np
import rasterio
from rasterio.windows import from_bounds

R = pathlib.Path(__file__).resolve().parents[1]
OUT = R / "results"
WEB = "https://gws-access.jasmin.ac.uk/public/nceo_geohazards/LiCSAR_products"
PUB = "https://gws-access.jasmin.ac.uk/public/nceo_geohazards/LiCSAR_products.public"
CAJA = (-80.10, -2.35, -79.70, -1.95)
CERROS = (-79.99, -2.18, -79.95, -2.13)
LAMBDA_MM = 55.465763
ERRORES = []
DESDE, HASTA, MAXDT, MINCC, MINN, ML = "20160101", "20261130", 48, 0.30, 40, 2


def multilook(a, k=ML):
    h, w = (a.shape[0] // k) * k, (a.shape[1] // k) * k
    return np.nanmean(a[:h, :w].reshape(h // k, k, w // k, k), axis=(1, 3))


def leer(url):
    for intento in range(4):
        try:
            with rasterio.open("/vsicurl/" + url) as r:
                win = from_bounds(*CAJA, r.transform)
                a = r.read(1, window=win).astype("float32")
                tr = r.window_transform(win)
            return a, tr
        except Exception as e:
            ERRORES.append(f"{url.rsplit('/', 1)[-1]}: {str(e)[:100]}")
            time.sleep(3 * (intento + 1))
    return None, None


def caja_idx(tr, shape, caja):
    inv = ~tr
    c0, r0 = inv * (caja[0], caja[3]); c1, r1 = inv * (caja[2], caja[1])
    r0, r1 = sorted((int(r0 // ML), int(r1 // ML))); c0, c1 = sorted((int(c0 // ML), int(c1 // ML)))
    return slice(max(r0, 0), min(r1, shape[0])), slice(max(c0, 0), min(c1, shape[1]))


def main():
    marco = sys.argv[1]
    hilos = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    pista = str(int(marco[:3]))
    html = urllib.request.urlopen(f"{WEB}/{pista}/{marco}/interferograms/", timeout=120).read().decode()
    pares = sorted(set(re.findall(r'href="(\d{8}_\d{8})/?"', html)))
    sel = []
    for p in pares:
        a, b = p.split("_")
        dias = (dt.date(int(b[:4]), int(b[4:6]), int(b[6:])) - dt.date(int(a[:4]), int(a[4:6]), int(a[6:]))).days
        if DESDE <= a and b <= HASTA and 0 < dias <= MAXDT:
            sel.append((p, dias / 365.25))
    if os.environ.get("PRUEBA"):  # solo para prueba de humo; no se usa en resultados
        sel = sel[-int(os.environ["PRUEBA"]):]
        globals()["MINN"] = 1
    print(f"{marco}: {len(pares)} interferogramas en el portal, {len(sel)} seleccionados", flush=True)

    def tarea(item):
        p, dty = item
        base = f"{PUB}/{pista}/{marco}/interferograms/{p}/{p}"
        unw, tr = leer(base + ".geo.unw.tif")
        cc, _ = leer(base + ".geo.cc.tif")
        if unw is None or cc is None or unw.shape != cc.shape:
            return p, None
        cc = cc / 255.0 if cc.max() > 1.5 else cc
        ok = np.isfinite(unw) & (unw != 0) & (cc >= MINCC)
        d = np.where(ok, -unw * LAMBDA_MM / (4 * np.pi), np.nan)
        return p, (multilook(d), multilook(np.where(np.isfinite(cc), cc, np.nan)), dty, tr)

    sum_g = sum_c = sum_dt = sum_dtc = n = sum_cc = None
    usados, fallidos, t0 = 0, [], time.time()
    with cf.ThreadPoolExecutor(hilos) as ex:
        for i, (p, res) in enumerate(ex.map(tarea, sel)):
            if res is None:
                fallidos.append(p); continue
            d, cc, dty, tr = res
            if sum_g is None:
                sh = d.shape
                sum_g, sum_c, sum_dt, sum_dtc, n, sum_cc = (np.zeros(sh) for _ in range(6))
                tr0 = tr
                ic = caja_idx(tr0, sh, CERROS)
            if d.shape != sh:
                fallidos.append(p); continue
            if (i + 1) % 50 == 0:
                print(f"  procesados {i+1}/{len(sel)}, usados {usados}, errores {len(ERRORES)}, {time.time()-t0:.0f} s", flush=True)
            v = np.isfinite(d)
            if v.sum() < 0.05 * d.size:
                continue
            dg = d - np.nanmedian(d)
            dc = d - (np.nanmedian(d[ic]) if np.isfinite(d[ic]).sum() > 20 else np.nan)
            sum_g += np.where(v, dg, 0); sum_c += np.where(v & np.isfinite(dc), dc, 0)
            sum_dt += np.where(v, dty, 0); sum_dtc += np.where(v & np.isfinite(dc), dty, 0)
            n += v; sum_cc += np.nan_to_num(cc)
            usados += 1
            if usados % 100 == 0:
                print(f"  {i}/{len(sel)}  {time.time()-t0:.0f} s", flush=True)

    with np.errstate(invalid="ignore", divide="ignore"):
        vel_g = np.where(n >= MINN, sum_g / sum_dt, np.nan)
        vel_c = np.where((n >= MINN) & (sum_dtc > 0), sum_c / sum_dtc, np.nan)  # corregido: antes dividía por sum_dt
        cc_m = sum_cc / max(usados, 1)
    # vectores unitarios de la línea de vista (metadata del marco)
    enu = {}
    for comp in ("E", "N", "U"):
        a, _ = leer(f"{WEB}/{pista}/{marco}/metadata/{marco}.geo.{comp}.tif")
        enu[comp] = multilook(a) if a is not None else np.full(sh, np.nan)
    OUT.mkdir(exist_ok=True)
    np.savez_compressed(OUT / f"f3_{marco}_los.npz", vel_escena=vel_g.astype("float32"), vel_cerros=vel_c.astype("float32"),
                        n=n.astype("int16"), cc_media=cc_m.astype("float32"), E=enu["E"], N=enu["N"], U=enu["U"],
                        transform=np.array(tr0.to_gdal()) * np.array([1, ML, 1, 1, 1, ML]))
    resumen = dict(marco=marco, portal=len(pares), seleccionados=len(sel), usados=usados, fallidos=len(fallidos),
                   pixeles_validos=int(np.isfinite(vel_g).sum()), pixeles=int(vel_g.size),
                   vel_escena_p5_p50_p95=[float(np.nanpercentile(vel_g, q)) for q in (5, 50, 95)],
                   minutos=round((time.time() - t0) / 60, 1))
    resumen["errores_ejemplo"] = ERRORES[:10]
    (OUT / f"f3_{marco}_resumen.json").write_text(json.dumps(resumen, indent=1))
    print(json.dumps(resumen, indent=1))


if __name__ == "__main__":
    main()

"""F3d — Descarga y guarda recortes de interferogramas LiCSAR sobre Guayaquil (método M7b, paso 1).

Reglas de selección idénticas a M7 (f3_insar.py). Guarda, por marco, un .npz con:
  pares (str), dt_anios, disp_mm (float16, NaN donde coherencia < 0,30), cc (uint8, 0-255), transform, E, N, U.
Uso:  python scripts/f3d_recortes.py <marco> [hilos]
Salida: cache/recortes_<marco>.npz  (va a un Release, no al git) + results/f3d_<marco>_resumen.json
"""
import concurrent.futures as cf, datetime as dt, json, os, pathlib, re, sys, time, urllib.request
import numpy as np
import rasterio
from rasterio.windows import from_bounds

R = pathlib.Path(__file__).resolve().parents[1]
OUT, CACHE = R / "results", R / "cache"
WEB = "https://gws-access.jasmin.ac.uk/public/nceo_geohazards/LiCSAR_products"
PUB = "https://gws-access.jasmin.ac.uk/public/nceo_geohazards/LiCSAR_products.public"
CAJA = (-80.10, -2.35, -79.70, -1.95)
LAMBDA_MM = 55.465763
DESDE, HASTA, MAXDT, MINCC, ML = "20160101", "20261130", 48, 0.30, 2
ERRORES = []


def multilook(a, k=ML):
    h, w = (a.shape[0] // k) * k, (a.shape[1] // k) * k
    with np.errstate(all="ignore"):
        return np.nanmean(a[:h, :w].reshape(h // k, k, w // k, k), axis=(1, 3))


def leer(url, intentos=6):
    for i in range(intentos):
        try:
            with rasterio.open("/vsicurl/" + url) as r:
                win = from_bounds(*CAJA, r.transform)
                return r.read(1, window=win).astype("float32"), r.window_transform(win)
        except Exception as e:
            if i == intentos - 1:
                ERRORES.append(f"{url.rsplit('/', 1)[-1]}: {str(e)[:90]}")
            time.sleep(min(60, 5 * 2 ** i))
    return None, None


def seleccion(marco):
    pista = str(int(marco[:3]))
    html = urllib.request.urlopen(f"{WEB}/{pista}/{marco}/interferograms/", timeout=120).read().decode()
    sel = []
    for p in sorted(set(re.findall(r'href="(\d{8}_\d{8})/?"', html))):
        a, b = p.split("_")
        dias = (dt.date(int(b[:4]), int(b[4:6]), int(b[6:])) - dt.date(int(a[:4]), int(a[4:6]), int(a[6:]))).days
        if DESDE <= a and b <= HASTA and 0 < dias <= MAXDT:
            sel.append((p, dias / 365.25))
    return pista, sel


def main():
    marco = sys.argv[1]; hilos = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    pista, sel = seleccion(marco)
    if os.environ.get("PRUEBA"):  # solo prueba de humo
        sel = sel[:int(os.environ["PRUEBA"])]
    print(f"{marco}: {len(sel)} seleccionados", flush=True)

    def urls(p):
        """Desde 2025 cada interferograma está en LiCSAR_products.public o en el archivo CEDA;
        la página de la carpeta dice dónde (mismo criterio que LiCSBAS extract_url_licsar)."""
        for i in range(4):
            try:
                html = urllib.request.urlopen(f"{WEB}/{pista}/{marco}/interferograms/{p}", timeout=60).read().decode()
                u = re.findall(r"href='([^']+\.geo\.unw\.tif)'", html); c = re.findall(r"href='([^']+\.geo\.cc\.tif)'", html)
                if u and c:
                    return u[0], c[0]
                break
            except Exception:
                time.sleep(5 * (i + 1))
        base = f"{PUB}/{pista}/{marco}/interferograms/{p}/{p}"
        return base + ".geo.unw.tif", base + ".geo.cc.tif"

    def tarea(item):
        p, dty = item
        u_unw, u_cc = urls(p)
        unw, tr = leer(u_unw)
        if unw is None:
            return p, None
        cc, _ = leer(u_cc)
        if cc is None or cc.shape != unw.shape:
            return p, None
        cc = cc / 255.0 if np.nanmax(cc) > 1.5 else cc
        ok = np.isfinite(unw) & (unw != 0) & (cc >= MINCC)
        d = multilook(np.where(ok, -unw * LAMBDA_MM / (4 * np.pi), np.nan))
        c = multilook(np.where(np.isfinite(cc), cc, np.nan))
        return p, (d.astype("float16"), np.nan_to_num(c * 255).astype("uint8"), tr)

    res, t0 = {}, time.time()
    pendientes = sel
    for pasada in (1, 2):
        fallidos = []
        with cf.ThreadPoolExecutor(hilos) as ex:
            for i, (p, r) in enumerate(ex.map(tarea, pendientes)):
                if r is None:
                    fallidos.append(p)
                else:
                    res[p] = r
                if (i + 1) % 100 == 0:
                    print(f"  pasada {pasada}: {i+1}/{len(pendientes)}  ok={len(res)}  {time.time()-t0:.0f} s", flush=True)
        dts = dict(sel)
        pendientes = [(p, dts[p]) for p in fallidos]
        if not pendientes:
            break
        time.sleep(60)
    pares = sorted(res)
    sh = res[pares[0]][0].shape
    pares = [p for p in pares if res[p][0].shape == sh]
    tr = res[pares[0]][2]
    enu = {}
    for comp in ("E", "N", "U"):
        a, _ = leer(f"{WEB}/{pista}/{marco}/metadata/{marco}.geo.{comp}.tif")
        enu[comp] = multilook(a).astype("float32") if a is not None else np.full(sh, np.nan, "float32")
    CACHE.mkdir(exist_ok=True); OUT.mkdir(exist_ok=True)
    dts = dict(sel)
    np.savez_compressed(CACHE / f"recortes_{marco}.npz", pares=np.array(pares), dt_anios=np.array([dts[p] for p in pares]),
                        disp_mm=np.stack([res[p][0] for p in pares]), cc=np.stack([res[p][1] for p in pares]),
                        transform=np.array(tr.to_gdal()) * np.array([1, ML, 1, 1, 1, ML]), **enu)
    resumen = dict(marco=marco, seleccionados=len(sel), guardados=len(pares), sin_descargar=len(pendientes),
                   errores_ejemplo=ERRORES[:8], minutos=round((time.time() - t0) / 60, 1))
    (OUT / f"f3d_{marco}_resumen.json").write_text(json.dumps(resumen, indent=1))
    print(json.dumps(resumen, indent=1))


if __name__ == "__main__":
    main()

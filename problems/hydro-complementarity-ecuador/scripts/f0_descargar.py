"""F0 — Descarga de datos crudos públicos.

Fuentes (todas públicas):
  - CENACE: informes anuales (PDF) listados en https://www.cenace.gob.ec/biblioteca/
  - Zenodo 10.5281/zenodo.18268875: insumos REVUB de Sterl et al. (2026), CC-BY 4.0
  - NOAA CPC: ONI y Niño 1+2 (ERSSTv5 / OISST)

Uso:
  python scripts/f0_descargar.py --que cenace|zenodo|noaa|todo

Cada archivo queda en data/raw/<fuente>/ y se registra en data/raw/registro.csv
(URL, fecha UTC, bytes, sha256, nota). Nada se modifica: son crudos.
"""
import argparse, csv, datetime as dt, hashlib, re, sys, time
from pathlib import Path
from urllib.parse import urljoin, unquote
import requests

BASE = Path(__file__).resolve().parents[1]
RAW = BASE / "data" / "raw"
REG = RAW / "registro.csv"
UA = {"User-Agent": "Mozilla/5.0 (unsolved-problems; investigación abierta; github.com/luiscampozano)"}


def sha256(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def registrar(url, dest, nota=""):
    nuevo = not REG.exists()
    REG.parent.mkdir(parents=True, exist_ok=True)
    with open(REG, "a", newline="") as f:
        w = csv.writer(f)
        if nuevo:
            w.writerow(["archivo", "url", "fecha_utc", "bytes", "sha256", "nota"])
        w.writerow([str(dest.relative_to(BASE)), url,
                    dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%MZ"),
                    dest.stat().st_size, sha256(dest), nota])


def get(url, **kw):
    """GET con verificación TLS; si el servidor tiene la cadena de certificados
    incompleta (frecuente en .gob.ec), reintenta sin verificar y lo anota."""
    nota = ""
    for intento in range(3):
        try:
            r = requests.get(url, headers=UA, timeout=120, **kw)
            r.raise_for_status()
            return r, nota
        except requests.exceptions.SSLError:
            nota = "TLS sin verificar (cadena incompleta del servidor)"
            r = requests.get(url, headers=UA, timeout=120, verify=False, **kw)
            r.raise_for_status()
            return r, nota
        except Exception as e:
            print("  reintento", intento, url, e, file=sys.stderr)
            time.sleep(5 * (intento + 1))
    raise RuntimeError(url)


def bajar(url, dest, nota=""):
    if dest.exists() and dest.stat().st_size > 0:
        print("  ya existe", dest.name)
        return
    r, n2 = get(url)
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_bytes(r.content)
    registrar(url, dest, "; ".join(x for x in (nota, n2) if x))
    print("  ok", dest.name, len(r.content))


def cenace():
    import urllib3
    urllib3.disable_warnings()
    d = RAW / "cenace"
    d.mkdir(parents=True, exist_ok=True)
    paginas = ["https://www.cenace.gob.ec/biblioteca/",
               "https://www.cenace.gob.ec/informe-anual/",
               "https://www.cenace.gob.ec/informes-anuales/"]
    enlaces = set()
    for p in paginas:
        try:
            r, _ = get(p)
        except Exception as e:
            print("sin acceso", p, e)
            continue
        (d / ("pagina_" + re.sub(r"\W+", "_", p)[-40:] + ".html")).write_bytes(r.content)
        for h in re.findall(r'href=["\']([^"\']+)["\']', r.text, flags=re.I):
            u = urljoin(p, h)
            if u.lower().endswith(".pdf"):
                enlaces.add(u)
    (d / "enlaces_pdf.txt").write_text("\n".join(sorted(enlaces)))
    anuales = sorted(u for u in enlaces if re.search(r"informe[-_ ]?anual", unquote(u), re.I))
    # el de 2024 lo cita Sterl et al. (2026), ref. 51
    anuales.append("https://www.cenace.gob.ec/wp-content/uploads/downloads/2025/04/"
                   "Informe-Anual-CENACE-2024-vf-1-88_c.pdf")
    print(len(enlaces), "PDF en las páginas;", len(set(anuales)), "parecen informes anuales")
    for u in sorted(set(anuales)):
        try:
            bajar(u, d / Path(unquote(u)).name.replace(" ", "_"))
        except Exception as e:
            print("FALLÓ", u, e)


def zenodo():
    rec = "18268875"
    r, _ = get(f"https://zenodo.org/api/records/{rec}")
    for f in r.json()["files"]:
        u = f"https://zenodo.org/records/{rec}/files/{f['key']}?download=1"
        bajar(u, RAW / "zenodo_revub" / f["key"], "Sterl 2026, CC-BY 4.0")


def noaa():
    for u, n in [("https://www.cpc.ncep.noaa.gov/data/indices/oni.ascii.txt", "oni.ascii.txt"),
                 ("https://www.cpc.ncep.noaa.gov/data/indices/sstoi.indices", "sstoi.indices")]:
        bajar(u, RAW / "noaa" / n, "NOAA CPC; dominio público")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--que", default="todo")
    a = ap.parse_args()
    for nombre, fn in [("zenodo", zenodo), ("noaa", noaa), ("cenace", cenace)]:
        if a.que in (nombre, "todo"):
            print("==", nombre)
            fn()

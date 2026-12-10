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
    """Informes anuales e informes operativos anuales de CENACE.
    La página /biblioteca/ lista los documentos con un gestor de descargas
    (download.php?id=N); se toman los títulos 'Informe Anual' e
    'Informe Operativo Anual'. Los PDF van a data/raw/cenace/pdf/ (fuera de git,
    se publican como Release); el texto extraído (pdftotext -layout) va a
    data/raw/cenace/txt/ (en git)."""
    import html, subprocess, urllib3
    urllib3.disable_warnings()
    d = RAW / "cenace"
    (d / "pdf").mkdir(parents=True, exist_ok=True)
    (d / "txt").mkdir(parents=True, exist_ok=True)
    p = "https://www.cenace.gob.ec/biblioteca/"
    r, _ = get(p)
    lista = [(int(i), html.unescape(x).strip()) for i, x in
             re.findall(r'download\.php\?id=(\d+)&(?:amp;)?force=0" title="Ver ([^"]+)"', r.text)]
    sel = [(i, x) for i, x in lista
           if re.search(r"informe (operativo )?anual", x, re.I)
           and not re.search(r"LOTAIP|cuentas|certificado", x, re.I)]
    with open(d / "catalogo_biblioteca.csv", "w", newline="") as f:
        w = csv.writer(f); w.writerow(["id", "titulo"]); w.writerows(sel)
    print(len(lista), "documentos en la biblioteca;", len(sel), "informes anuales/operativos")
    for i, x in sel:
        nombre = re.sub(r"[^0-9A-Za-z]+", "_", x).strip("_") + f"__id{i}.pdf"
        dest = d / "pdf" / nombre
        u = f"https://www.cenace.gob.ec/wp-content/plugins/download-monitor/download.php?id={i}&force=1"
        try:
            bajar(u, dest, x)
        except Exception as e:
            print("FALLÓ", i, x, e); continue
        if dest.read_bytes()[:4] != b"%PDF":
            print("NO ES PDF", dest.name); continue
        t = d / "txt" / (dest.stem + ".txt")
        if not t.exists():
            subprocess.run(["pdftotext", "-layout", str(dest), str(t)], check=False)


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

"""F7a — Anuarios Hidrológicos oficiales del INAMHI (1963–2013), publicados en
https://www.inamhi.gob.ec/biblioteca/ (sección Publicaciones Hidrológicas).
Cada enlace del gestor de descargas redirige a un archivo PÚBLICO de Google
Drive del INAMHI; aquí se sigue ese enlace y se baja el PDF.

Salidas:
  data/raw/inamhi/pdf/AH_<año>.pdf      (fuera de git → Release `datos-inamhi`)
  data/raw/inamhi/txt/AH_<año>.txt      (pdftotext -layout; fuera de git, también al Release)
  data/raw/inamhi/catalogo.csv           (id, título, id de Drive, bytes, sha256, páginas, ¿tiene texto?)
Uso: python scripts/f7a_inamhi_anuarios.py [año_desde año_hasta]
"""
import csv, hashlib, html, re, subprocess, sys, time
from pathlib import Path
import requests

BASE = Path(__file__).resolve().parents[1]
D = BASE / "data/raw/inamhi"
(D / "pdf").mkdir(parents=True, exist_ok=True); (D / "txt").mkdir(parents=True, exist_ok=True)
UA = {"User-Agent": "Mozilla/5.0 (investigación abierta unsolved-problems)"}
a0, a1 = (int(sys.argv[1]), int(sys.argv[2])) if len(sys.argv) > 2 else (1963, 2016)

r = requests.get("https://www.inamhi.gob.ec/biblioteca/", headers=UA, timeout=120); r.raise_for_status()
L = [(int(i), html.unescape(x)) for i, x in re.findall(r'download\.php\?id=(\d+)&(?:amp;)?force=0" title="Ver ([^"]+)"', r.text)]
AH = [(i, t) for i, t in L if t.startswith("Hidrológico")]
cat = []
for i, t in AH:
    m = re.search(r"(\d{4})(?:-(\d{4}))?", t)
    anio = int(m.group(1))
    if not (a0 <= anio <= a1):
        continue
    nombre = f"AH_{m.group(0)}{'_automaticas' if 'Autom' in t else ''}"
    pdf = D / "pdf" / f"{nombre}.pdf"
    drive = ""
    if not pdf.exists():
        p = requests.get(f"https://www.inamhi.gob.ec/wp-content/plugins/download-monitor/download.php?id={i}&force=1",
                         headers=UA, timeout=120, allow_redirects=True)
        if p.content[:4] == b"%PDF":
            pdf.write_bytes(p.content)
        else:
            g = re.search(r"drive\.google\.com/file/d/([A-Za-z0-9_-]{20,})", p.text + p.url)
            if not g:
                print("sin enlace de Drive:", i, t); continue
            drive = g.group(1)
            for k in range(3):
                q = requests.get(f"https://drive.usercontent.google.com/download?id={drive}&export=download&confirm=t",
                                 headers=UA, timeout=900)
                if q.content[:4] == b"%PDF":
                    pdf.write_bytes(q.content); break
                time.sleep(10)
            else:
                print("no se pudo bajar", i, t, drive); continue
    txt = D / "txt" / f"{nombre}.txt"
    if not txt.exists():
        subprocess.run(["pdftotext", "-layout", str(pdf), str(txt)], check=False)
    info = subprocess.run(["pdfinfo", str(pdf)], capture_output=True, text=True).stdout
    pags = int(re.search(r"Pages:\s+(\d+)", info).group(1)) if "Pages" in info else -1
    con_texto = txt.exists() and txt.stat().st_size > 20000
    cat.append((i, t, drive, pdf.stat().st_size, hashlib.sha256(pdf.read_bytes()).hexdigest(), pags, con_texto))
    print(nombre, pags, "páginas;", "con texto" if con_texto else "ESCANEADO (sin texto)")
with open(D / "catalogo.csv", "a", newline="") as f:
    w = csv.writer(f)
    if f.tell() == 0:
        w.writerow(["id_inamhi", "titulo", "id_drive", "bytes", "sha256", "paginas", "con_texto"])
    w.writerows(cat)

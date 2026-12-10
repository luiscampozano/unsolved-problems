"""F6e — Datos públicos de la página "Gráficas de Producción CELEC"
(https://generacioncsr.celec.gob.ec/graficasproduccionCELEC/index.html, la versión
de toda la corporación de la página usada en F6a). Es la página que cita Ecuador
Chequea para revisar la producción de Coca Codo Sinclair.

Los identificadores 'mrid' y el nombre de cada gráfica salen del propio código
público de la página (main-es2015.f8ede885ce37ec017b01.js, leído el 2026-12-10):
  Coca Codo Sinclair: unidades 100503, caudal 100037, cota 100540
  Agoyán:             unidades 140503, caudal 140537, cota 140031
  Manduriacu:         unidades 110503, caudal 110537, cota 110031
Energía diaria: sardomccs/ccsEnerMes, sardomago/agoEnerMes, sardomman/manEnerMes.
Consultas iguales a F6a (pointValuesMesAvg = promedios diarios del mes; se pide mes a mes).
Corre en GitHub Actions (puerto 8443 inaccesible desde el entorno de Claude).
Nada de esto viene de DataLab Ec ni de sus simuladores.
Salida: data/raw/celec/*.json (crudo, tal cual)
"""
import json, sys, time
from pathlib import Path
import requests

BASE = Path(__file__).resolve().parents[1]
OUT = BASE / "data/raw/celec"; OUT.mkdir(parents=True, exist_ok=True)
H = "https://generacioncsr.celec.gob.ec:8443/ords/csr"
UA = {"User-Agent": "Mozilla/5.0 (investigación abierta unsolved-problems)",
      "Referer": "https://generacioncsr.celec.gob.ec/graficasproduccionCELEC/index.html"}
PUNTOS = [100037, 100540, 140537, 140031, 110537, 110031]
ENER = [("ccs", "sardomccs/ccsEnerMes"), ("ago", "sardomago/agoEnerMes"), ("man", "sardomman/manEnerMes")]
A0, A1 = 2013, 2026


def get(url, params):
    for k in range(4):
        try:
            r = requests.get(url, params=params, headers=UA, timeout=180)
            if r.status_code == 200:
                return r.json()
            print("HTTP", r.status_code, url, params, r.text[:200], file=sys.stderr)
        except Exception as e:
            print("error", e, url, file=sys.stderr)
        time.sleep(5 * (k + 1))
    return None


def guardar(nombre, data):
    (OUT / nombre).write_text(json.dumps(data, ensure_ascii=False))


resumen = {}
# 1) una semana cruda de cada punto (estructura y unidades)
for m in PUNTOS + [100503, 140503, 110503]:
    if (OUT / f"crudo_semana_{m}.json").exists():
        continue
    d = get(f"{H}/sardomcsr/pointValues", {"mrid": m, "fechaInicio": "2024-11-01T05:00:00.000Z",
                                            "fechaFin": "2024-11-08T05:00:00.000Z", "fecha": "01/11/2024 00:00:00"})
    guardar(f"crudo_semana_{m}.json", d)
    resumen[f"crudo_{m}"] = None if d is None else len(d.get("items", []))
# 2) promedios diarios, mes a mes
for m in PUNTOS:
    for y in range(A0, A1 + 1):
        for mes in range(1, 13):
            nombre = f"dia_{m}_{y}_{mes:02d}.json"
            if (OUT / nombre).exists():
                continue
            ini = f"{y}-{mes:02d}-01T05:00:00.000Z"
            fin = f"{y + (mes == 12)}-{mes % 12 + 1:02d}-01T05:00:00.000Z"
            d = get(f"{H}/sardomcsr/pointValuesMesAvg", {"mrid": m, "fechaInicio": ini, "fechaFin": fin,
                                                          "fecha": f"01/{mes:02d}/{y} 00:00:00"})
            if d and d.get("items"):
                guardar(nombre, d); resumen[nombre] = len(d["items"])
            time.sleep(0.2)
# 3) energía diaria por central (cada consulta devuelve los días del mes)
for cen, ruta in ENER:
    for y in range(A0, A1 + 1):
        for mes in range(1, 13):
            nombre = f"ener_{cen}_{y}_{mes:02d}.json"
            if (OUT / nombre).exists():
                continue
            d = get(f"{H}/{ruta}", {"fecha": f"01/{mes:02d}/{y} 00:00:00"})
            if d and d.get("items"):
                guardar(nombre, d); resumen[nombre] = len(d["items"])
            time.sleep(0.2)
(OUT / "resumen_descarga.json").write_text(json.dumps(resumen, indent=1))
print(len(resumen), "archivos nuevos")
print(json.dumps(resumen)[:3000])

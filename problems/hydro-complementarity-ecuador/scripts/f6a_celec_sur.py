"""F6a — Datos públicos de CELEC Sur (página "Gráficas de Producción CELEC SUR",
https://generacioncsr.celec.gob.ec/graficasproduccion/, citada como ref. 52 por
Sterl et al. 2026). La página consulta un servicio ORDS público (puerto 8443)
con los mismos parámetros que usa el navegador; aquí se repiten esas consultas.
Autorizado por Luis (2026-12-10). No se usa nada de DataLab Ec.

Puntos (identificadores 'mrid' que la propia página usa; la central de cada uno
se deduce de los valores y queda documentada en data/raw/celec_sur/LEEME.md):
  caudal: 30538, 24811, 90537, 650538, 24812   cota: 30031, 24019, 90919, 650919
  unidades/potencia: 30503, 44822, 90503, 650503
Consultas: pointValuesMesAvg = promedios DIARIOS del mes consultado (se pide mes a mes), 2010–2026;
           tipo 1 = valores crudos de una semana (para ver la estructura);
           cuenca: csrCaudCuenMesAvg; energía diaria/mensual por central (mes a mes).
Corre en GitHub Actions (el puerto 8443 no es accesible desde el entorno de Claude).
Salida: data/raw/celec_sur/*.json  (crudo, tal cual)
"""
import json, sys, time
from pathlib import Path
import requests

BASE = Path(__file__).resolve().parents[1]
OUT = BASE / "data/raw/celec_sur"; OUT.mkdir(parents=True, exist_ok=True)
H = "https://generacioncsr.celec.gob.ec:8443/ords/csr"
UA = {"User-Agent": "Mozilla/5.0 (investigación abierta unsolved-problems)",
      "Referer": "https://generacioncsr.celec.gob.ec/graficasproduccion/"}
CAUD = [30538, 24811, 90537, 650538, 24812]
COTA = [30031, 24019, 90919, 650919]
UNID = [30503, 44822, 90503, 650503]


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


def fecha_dmy(iso):
    y, m, d = iso[:10].split("-")
    return f"{d}/{m}/{y} 00:00:00"


resumen = {}
# 1) estructura: una semana cruda de cada punto
for m in ([] if (OUT / "crudo_semana_30538.json").exists() else CAUD + COTA + UNID):
    p = {"mrid": m, "fechaInicio": "2024-11-01T05:00:00.000Z", "fechaFin": "2024-11-08T05:00:00.000Z",
         "fecha": "01/11/2024 00:00:00"}
    d = get(f"{H}/sardomcsr/pointValues", p)
    guardar(f"crudo_semana_{m}.json", d)
    resumen[f"crudo_{m}"] = None if d is None else len(d.get("items", []))
# 2) promedios DIARIOS de cada mes (pointValuesMesAvg devuelve los días del mes
#    que contiene 'fechaInicio'; por eso se consulta mes por mes)
for m in CAUD + COTA:
    for y in range(2010, 2027):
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
# 3) caudal por cuenca (endpoint propio de la página), mes por mes
for y in range(2010, 2027):
    for mes in range(1, 13):
        nombre = f"cuenca_dia_{y}_{mes:02d}.json"
        if (OUT / nombre).exists():
            continue
        ini = f"{y}-{mes:02d}-01T05:00:00.000Z"
        fin = f"{y + (mes == 12)}-{mes % 12 + 1:02d}-01T05:00:00.000Z"
        d = get(f"{H}/sardomcsr/csrCaudCuenMesAvg", {"fechaInicio": ini, "fechaFin": fin, "fecha": f"01/{mes:02d}/{y} 00:00:00"})
        if d and d.get("items"):
            guardar(nombre, d); resumen[nombre] = len(d["items"])
        time.sleep(0.2)
# 4) energía mensual por central (el servicio recibe una fecha)
for cen, ruta in [("maz", "sardommaz/mazEnerMes"), ("mol", "sardommol/molEnerMes"),
                  ("sop", "sardomsop/sopEnerMes"), ("msf", "sardommsf/msfEnerMes"), ("csr", "sardomcsr/csrEnerMes")]:
    for y in range(2010, 2027):
        for mes in range(1, 13):
            if (OUT / f"ener_{cen}_{y}_{mes:02d}.json").exists():
                continue
            d = get(f"{H}/{ruta}", {"fecha": f"01/{mes:02d}/{y} 00:00:00"})
            if d and d.get("items"):
                guardar(f"ener_{cen}_{y}_{mes:02d}.json", d); resumen[f"ener_{cen}_{y}_{mes:02d}"] = len(d["items"])
            time.sleep(0.2)
(OUT / "resumen_descarga.json").write_text(json.dumps(resumen, indent=1))
print(json.dumps(resumen)[:3000])

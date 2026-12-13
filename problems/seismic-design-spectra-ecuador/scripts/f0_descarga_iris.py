"""F0 — Descarga de acelerogramas públicos (IRIS/EarthScope FDSN) para sismos Mw>=5 en Ecuador.

Fuente de eventos: USGS ComCat (CSV), región lat [-5.5, 2.5], lon [-82, -75], 2012-01-01 a 2026-12-12, M>=5.
Fuente de registros: IRIS FDSN dataselect, canales de acelerómetro (HN?, HL?, EN?) de las estaciones
que IRIS lista en la región (EC.*, IU.OTAV, CM.TUM, CM.FLO2).  Ventana: 30 s antes de la llegada P
estimada (distancia/7 km/s) hasta 240 s después del origen + distancia/3 km/s.
Distancia epicentral máxima: 450 km.  Se guarda miniSEED + StationXML (respuesta completa).

Uso: python scripts/f0_descarga_iris.py            (idempotente: salta lo ya descargado)
"""
import csv, io, json, os, sys, urllib.request
from concurrent.futures import ThreadPoolExecutor
from obspy import UTCDateTime, read_inventory
from obspy.clients.fdsn import Client
from obspy.geodetics import gps2dist_azimuth

AQUI = os.path.dirname(os.path.abspath(__file__))
BASE = os.path.dirname(AQUI)
RAW = os.path.join(BASE, "data", "raw")
CAT = os.path.join(BASE, "data", "catalog")
os.makedirs(RAW, exist_ok=True); os.makedirs(CAT, exist_ok=True)

URL_EV = ("https://earthquake.usgs.gov/fdsnws/event/1/query?format=csv&starttime=2012-01-01"
          "&endtime=2026-12-12&minlatitude=-5.5&maxlatitude=2.5&minlongitude=-82&maxlongitude=-75"
          "&minmagnitude=5.0&orderby=time-asc")
DMAX_KM = 450.0
CANALES = "HN?,HL?,EN?"

def eventos():
    f = os.path.join(CAT, "usgs_m5_2012_2026.csv")
    if not os.path.exists(f):
        txt = urllib.request.urlopen(URL_EV, timeout=120).read().decode()
        open(f, "w").write(txt)
    return list(csv.DictReader(open(f)))

def inventario(cli):
    f = os.path.join(CAT, "estaciones_acel.xml")
    if not os.path.exists(f):
        inv = cli.get_stations(minlatitude=-6, maxlatitude=3, minlongitude=-82, maxlongitude=-75,
                               channel=CANALES, level="response")
        inv.write(f, format="STATIONXML")
    return read_inventory(f)

def tarea(args):
    cli, ev, net, sta, lat, lon = args
    t0 = UTCDateTime(ev["time"])
    d_m, _, _ = gps2dist_azimuth(float(ev["latitude"]), float(ev["longitude"]), lat, lon)
    dkm = d_m / 1000.0
    if dkm > DMAX_KM:
        return None
    out = os.path.join(RAW, f"{ev['id']}.{net}.{sta}.mseed")
    nod = out + ".nodata"
    if os.path.exists(out) or os.path.exists(nod):
        return (ev["id"], net, sta, dkm, os.path.exists(out))
    ini = t0 + dkm / 7.0 - 30
    fin = t0 + 240 + dkm / 3.0
    try:
        st = cli.get_waveforms(net, sta, "*", CANALES, ini, fin)
        st.write(out, format="MSEED")
        return (ev["id"], net, sta, dkm, True)
    except Exception:
        open(nod, "w").write("204")
        return (ev["id"], net, sta, dkm, False)

def main():
    cli = Client("IRIS", timeout=120)
    evs = eventos()
    inv = inventario(cli)
    estaciones = sorted({(n.code, s.code, s.latitude, s.longitude) for n in inv for s in n})
    tareas = []
    for ev in evs:
        if ev.get("type", "earthquake") != "earthquake":
            continue
        for (net, sta, lat, lon) in estaciones:
            t1 = UTCDateTime(ev["time"])
            s_obj = inv.select(network=net, station=sta, time=t1)
            if len(s_obj) == 0:
                continue
            tareas.append((cli, ev, net, sta, lat, lon))
    with ThreadPoolExecutor(4) as ex:
        res = [r for r in ex.map(tarea, tareas) if r]
    ok = [r for r in res if r[4]]
    json.dump({"intentos": len(res), "con_datos": len(ok)}, open(os.path.join(CAT, "descarga_resumen.json"), "w"))
    print(f"eventos={len(evs)} estaciones={len(estaciones)} intentos={len(res)} con_datos={len(ok)}")

if __name__ == "__main__":
    main()

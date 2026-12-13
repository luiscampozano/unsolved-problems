"""F1 — Procesamiento de los acelerogramas públicos y espectros RotD50 (criterios del pre-registro,
diario sección 9.2).  Salida: results/f1_im.csv (una fila por registro) y results/f1_descartes.csv.
"""
import csv, glob, os, sys
import numpy as np
from obspy import read, read_inventory, UTCDateTime
from obspy.geodetics import gps2dist_azimuth
from obspy.signal.konnoohmachismoothing import konno_ohmachi_smoothing

BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(BASE, "src"))
import espectros as es

PERIODOS = np.array([0.05, 0.1, 0.2, 0.3, 0.5, 0.75, 1.0, 1.5, 2.0, 3.0])
G = 9.80665


def fpa(m):
    return 0.10 if m >= 6.5 else (0.20 if m >= 5.5 else 0.30)


def ko(spec, f):
    return konno_ohmachi_smoothing(spec, f, bandwidth=40, normalize=True)


def main():
    evs = {r["id"]: r for r in csv.DictReader(open(os.path.join(BASE, "data/catalog/usgs_m5_2012_2026.csv")))}
    inv = read_inventory(os.path.join(BASE, "data/catalog/estaciones_acel.xml"))
    filas, desc = [], []
    for fn in sorted(glob.glob(os.path.join(BASE, "data/raw/*.mseed"))):
        evid, net, sta = os.path.basename(fn).split(".")[:3]
        ev = evs[evid]; m = float(ev["mag"]); t0 = UTCDateTime(ev["time"])
        st = read(fn)
        st.merge(fill_value=None)
        # escoger un código de banda (HN preferido)
        horiz = {}
        for tr in st:
            c = tr.stats.channel
            if c[2] in "Z": continue
            horiz.setdefault(c[:2], []).append(tr)
        banda = next((b for b in ("HN", "HL", "EN") if len(horiz.get(b, [])) >= 2), None)
        if banda is None:
            desc.append((evid, net, sta, "sin dos horizontales")); continue
        trs = sorted(horiz[banda], key=lambda t: t.stats.channel)[:2]
        if any(np.ma.isMaskedArray(t.data) for t in trs):
            desc.append((evid, net, sta, "huecos")); continue
        if any(np.abs(t.data).max() >= 0.95 * 2 ** 23 for t in trs):
            desc.append((evid, net, sta, "recortado")); continue
        coords = inv.get_coordinates(trs[0].id, t0)
        d_m, _, _ = gps2dist_azimuth(float(ev["latitude"]), float(ev["longitude"]), coords["latitude"], coords["longitude"])
        dkm = d_m / 1000; zh = float(ev["depth"]); rh = np.hypot(dkm, zh)
        tp = t0 + rh / 7.0
        ini = max(t.stats.starttime for t in trs); fin = min(t.stats.endtime for t in trs)
        if tp - ini < 15:
            desc.append((evid, net, sta, "ruido previo < 15 s")); continue
        f1 = fpa(m); tmax = 1 / (1.25 * f1)
        acc = []; snr_ok = np.ones(PERIODOS.size, bool); pga_ok = False
        for tr in trs:
            tr = tr.copy().trim(ini, fin)
            tr.remove_sensitivity(inv)
            tr.detrend("demean"); tr.detrend("linear"); tr.taper(0.05)
            tr.filter("bandpass", freqmin=f1, freqmax=25.0, corners=4, zerophase=True)
            ruido = tr.slice(ini, tp - 1).data; sen = tr.slice(tp, tp + max(len(ruido) * tr.stats.delta, 20)).data
            n = max(len(ruido), len(sen)); dt = tr.stats.delta
            f = np.fft.rfftfreq(n, dt)
            Sn = np.abs(np.fft.rfft(ruido, n)) * dt; Ss = np.abs(np.fft.rfft(sen, n)) * dt
            ok = (f > 0.05) & (f < 30)
            fo = f[ok]; r = ko(Ss[ok].astype(float), fo) / np.maximum(ko(Sn[ok].astype(float), fo), 1e-30)
            rT = np.interp(1 / PERIODOS, fo, r)
            snr_ok &= rT >= 3
            sel = (fo >= 1) & (fo <= 20)
            pga_ok |= bool(np.any(r[sel] >= 3))
            acc.append(tr.data.astype(float)); dt0 = dt
        if not pga_ok:
            desc.append((evid, net, sta, "SNR<3 en 1-20 Hz")); continue
        valido = snr_ok & (PERIODOS <= tmax)
        sa = es.rotd(acc[0], acc[1], dt0, PERIODOS) / G
        # por componente (para la forma espectral, invariante a la ganancia de cada canal)
        sa1 = es.psa(acc[0], dt0, PERIODOS) / G; sa2 = es.psa(acc[1], dt0, PERIODOS) / G
        p1 = np.abs(acc[0]).max() / G; p2 = np.abs(acc[1]).max() / G
        pga = es.pga_rotd50(acc[0], acc[1]) / G
        fila = dict(evento=evid, fecha=ev["time"][:19], mag=m, prof_km=zh, lat_ev=ev["latitude"], lon_ev=ev["longitude"],
                    estacion=f"{net}.{sta}", banda=banda, lat_st=coords["latitude"], lon_st=coords["longitude"],
                    repi_km=round(dkm, 1), rhypo_km=round(rh, 1), f_pasaalto=f1, pga_g=pga)
        for T, v, ok_ in zip(PERIODOS, sa, valido):
            fila[f"sa_{T:g}"] = float(v) if ok_ else ""
        for T, v1, v2, ok_ in zip(PERIODOS, sa1, sa2, valido):
            fila[f"forma_{T:g}"] = float(np.sqrt((v1 / p1) * (v2 / p2))) if ok_ else ""
        filas.append(fila)
    os.makedirs(os.path.join(BASE, "results"), exist_ok=True)
    with open(os.path.join(BASE, "results/f1_im.csv"), "w", newline="") as fo_:
        w = csv.DictWriter(fo_, fieldnames=list(filas[0])); w.writeheader(); w.writerows(filas)
    with open(os.path.join(BASE, "results/f1_descartes.csv"), "w", newline="") as fo_:
        w = csv.writer(fo_); w.writerow(["evento", "red", "estacion", "motivo"]); w.writerows(desc)
    print(f"registros aceptados={len(filas)} descartados={len(desc)}")
    from collections import Counter
    print(Counter(d[3] for d in desc))


if __name__ == "__main__":
    main()

"""F1b — Control de metadatos instrumentales (añadido tras F1, ANTES de calcular S1/S3; ver diario 9.3).

Para cada registro aceptado en F1, se descarga el sensor de banda ancha co-ubicado (HH? o BH?,
ubicación preferida 00) y se comparan amplitudes pico en aceleración, ambas señales en la misma banda
(0.5-5 Hz, Butterworth acausal) y escaladas solo por su sensibilidad total del StationXML (la velocidad
de banda ancha se deriva).  Regla: el registro es "absoluto verificable" si la razón HN/HH está en
[0.8, 1.25] en ambas componentes horizontales.  Si el banda ancha no existe o está recortado
(>0.95*2^23 cuentas), el registro queda "no verificable".
Salida: results/f1b_control.csv
"""
import csv, os
import numpy as np
import pandas as pd
from concurrent.futures import ThreadPoolExecutor
from obspy import UTCDateTime
from obspy.clients.fdsn import Client

BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def pico(st, deriv):
    out = {}
    for tr in st:
        if np.abs(tr.data).max() >= 0.95 * 2 ** 23:
            return None
        comp = tr.stats.channel[-1]
        comp = {"1": "N", "2": "E"}.get(comp, comp)
        tr = tr.copy(); tr.data = tr.data.astype(float) / tr.stats.response.instrument_sensitivity.value
        if deriv: tr.differentiate()
        tr.detrend("demean"); tr.taper(0.05); tr.filter("bandpass", freqmin=0.5, freqmax=5, zerophase=True)
        out[comp] = float(np.abs(tr.data).max())
    return out


def uno(r, intentos=4):
    import time
    for k in range(intentos):
        out = _uno(r)
        if not any(x in out.get("nota", "") for x in ("502", "503", "504", "timed out", "Timeout")):
            return out
        time.sleep(10 * (k + 1))
    return out


def _uno(r):
    c = Client("EARTHSCOPE", timeout=120)
    net, sta = r.estacion.split(".")
    t0 = UTCDateTime(r.fecha); s = t0 + r.rhypo_km / 7 - 30; e = t0 + 200 + r.rhypo_km / 3
    try:
        a = c.get_waveforms(net, sta, "*", r.banda + "?", s, e, attach_response=True).select(component="[EN12]")
        a.merge()
        locs = sorted({tr.stats.location for tr in a}); a = a.select(location=locs[0])
        pa = pico(a, False)
        pb = None
        for ch, loc in (("HH?", "00"), ("BH?", "00"), ("HH?", "*"), ("BH?", "*")):
            try:
                b = c.get_waveforms(net, sta, loc, ch, s, e, attach_response=True).select(component="[EN12]")
                b.merge()
                if len(b) >= 2:
                    lb = sorted({tr.stats.location for tr in b})[0]; b = b.select(location=lb)
                    pb = pico(b, True); break
            except Exception:
                continue
        if pa is None or pb is None or not set(pa) & set(pb):
            return dict(evento=r.evento, estacion=r.estacion, razon_N="", razon_E="", verificable=False, nota="sin banda ancha o recortado")
        rn = pa.get("N", np.nan) / pb.get("N", np.nan); re_ = pa.get("E", np.nan) / pb.get("E", np.nan)
        ok = bool(0.8 <= rn <= 1.25 and 0.8 <= re_ <= 1.25)
        return dict(evento=r.evento, estacion=r.estacion, razon_N=round(rn, 3), razon_E=round(re_, 3), verificable=ok, nota="")
    except Exception as ex:
        return dict(evento=r.evento, estacion=r.estacion, razon_N="", razon_E="", verificable=False, nota=str(ex)[:60])


def main():
    d = pd.read_csv(os.path.join(BASE, "results/f1_im.csv"))
    with ThreadPoolExecutor(4) as ex:
        filas = list(ex.map(uno, [r for _, r in d.iterrows()]))
    pd.DataFrame(filas).to_csv(os.path.join(BASE, "results/f1b_control.csv"), index=False)
    df = pd.DataFrame(filas)
    print(df.groupby("estacion").verificable.agg(["sum", "count"]))


if __name__ == "__main__":
    main()

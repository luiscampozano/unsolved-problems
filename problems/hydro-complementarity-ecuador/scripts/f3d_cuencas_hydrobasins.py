"""F3d — Cuencas REALES aguas arriba de cada toma (HydroBASINS nivel 10,
Lehner & Grill 2013; HydroSHEDS, uso libre con atribución) y lluvia CHIRPS
promediada sobre ellas (reemplaza las cajas rectangulares de F3c).

Reglas fijas:
  1. Subcuenca de la toma: entre las subcuencas nivel 10 a ≤ 5 km del punto
     aproximado de la toma, la de mayor UP_AREA (el cauce principal en la presa).
     Coordenadas: aproximadas de mapas públicos (SUPUESTO).
  2. Cuenca = esa subcuenca + todas las que drenan hacia ella (NEXT_DOWN).
  3. Control físico: coeficiente de escorrentía = caudal medio observado
     (2012–2025) convertido a mm/año ÷ lluvia CHIRPS media de la cuenca.
     Plausible entre 0,2 y 1,3 (en los Andes orientales puede haber
     subestimación de CHIRPS); fuera de ese rango → cuenca o toma sospechosa.
  4. Validación: correlación lluvia–caudal (cruda y de anomalías, desfase 0–2)
     con el caudal observado 2012–2025. Nada se ajusta con esto.
Salidas: data/cuencas_hydrobasins.geojson (polígonos usados, pequeño),
         results/chirps_cuencas_hb_mensual.csv, results/f3d_validacion.csv
"""
import json, sys
from pathlib import Path
import numpy as np, pandas as pd, shapefile
from shapely.geometry import shape, Point, mapping
from shapely.ops import unary_union
from shapely import prepared
from scipy.io import netcdf_file

BASE = Path(__file__).resolve().parents[1]
SHP = sys.argv[1] if len(sys.argv) > 1 else "/tmp/hb/hybas_sa_lev10_v1c.shp"   # descarga: data.hydrosheds.org
TOMAS = {"Paute natural": (-2.586, -78.553), "Mazar": (-2.589, -78.616), "Coca Codo Sinclair": (-0.137, -77.683),
         "Agoyán": (-1.396, -78.384), "Delsitanisagua": (-3.980, -78.860), "Daule-Peripa": (-1.019, -79.717),
         "Minas San Francisco": (-3.290, -79.470)}

r = shapefile.Reader(SHP)
recs, geoms = [], []
for sr in r.iterShapeRecords():
    x0, y0, x1, y1 = sr.shape.bbox
    if x1 < -81.5 or x0 > -75 or y1 < -5.5 or y0 > 1.8:
        continue
    recs.append(sr.record.as_dict()); geoms.append(shape(sr.shape.__geo_interface__))
df = pd.DataFrame(recs); df["geom"] = geoms
arriba = df.groupby("NEXT_DOWN").HYBAS_ID.apply(list).to_dict()

f = netcdf_file(BASE / "data/raw/chirps/chirps_ecuador_sur_centro.nc", "r", mmap=False)
X, Y, T = f.variables["X"][:], f.variables["Y"][:], f.variables["T"][:]
P = f.variables["precipitation"][:].astype(float); P[P < 0] = np.nan
fechas = pd.date_range("1960-01-01", periods=int(T.max()) + 1, freq="MS")[T.astype(int)]
XX, YY = np.meshgrid(X, Y)
obs = pd.read_csv(BASE / "results/caudal_mensual_maestra.csv")

feats, filas, val = [], [], []
for c, (la, lo) in TOMAS.items():
    p = Point(lo, la)
    cerca = df[[g.distance(p) <= 0.045 for g in df.geom]]
    if cerca.empty:
        print("sin subcuenca cerca de", c); continue
    sal = cerca.loc[cerca.UP_AREA.idxmax()]
    ids, pila = set(), [sal.HYBAS_ID]
    while pila:
        h = pila.pop(); ids.add(h); pila += arriba.get(h, [])
    poly = unary_union(list(df[df.HYBAS_ID.isin(ids)].geom))
    feats.append({"type": "Feature", "properties": {"central": c, "hybas_salida": int(sal.HYBAS_ID),
                  "up_area_km2": float(sal.UP_AREA), "n_subcuencas": len(ids)}, "geometry": mapping(poly)})
    pp = prepared.prep(poly)
    dentro = np.array([pp.contains(Point(x, y)) for x, y in zip(XX.ravel(), YY.ravel())]).reshape(XX.shape)
    cubre = poly.bounds[0] >= X.min() - 0.03 and poly.bounds[2] <= X.max() + 0.03 and \
        poly.bounds[1] >= Y.min() - 0.03 and poly.bounds[3] <= Y.max() + 0.03
    if dentro.sum() == 0 or not cubre:
        print(c, "la cuenca se sale del recorte CHIRPS:", poly.bounds); continue
    serie = np.nanmean(P[:, dentro], axis=1)
    filas += [(c, d.year, d.month, v) for d, v in zip(fechas, serie)]
    o = obs[obs.central == c].set_index(["anio", "mes"]).q_m3s
    l = pd.Series(serie, index=pd.MultiIndex.from_arrays([fechas.year, fechas.month]))
    lluvia_anual = l.groupby(level=0).sum().loc[2012:2024].mean()
    escorrentia = o.groupby(level=0).mean().mean() * 365.25 * 86400 / (sal.UP_AREA * 1e6) * 1000
    for lag in range(3):
        ll = l.copy(); ll.index = pd.MultiIndex.from_tuples([(a + (m + lag - 1) // 12, (m + lag - 1) % 12 + 1) for a, m in l.index])
        j = pd.concat([o.rename("q"), ll.rename("p")], axis=1).dropna()
        an = lambda s: s - s.groupby(level=1).transform("mean")
        val.append((c, float(sal.UP_AREA), int(dentro.sum()), round(escorrentia), round(lluvia_anual),
                    round(escorrentia / lluvia_anual, 2), lag, len(j),
                    np.corrcoef(j.q, j.p)[0, 1], np.corrcoef(an(j.q), an(j.p))[0, 1]))
(BASE / "data/cuencas_hydrobasins.geojson").write_text(json.dumps({"type": "FeatureCollection", "features": feats}))
pd.DataFrame(filas, columns=["central", "anio", "mes", "lluvia_mm"]).to_csv(
    BASE / "results/chirps_cuencas_hb_mensual.csv", index=False, float_format="%.2f")
v = pd.DataFrame(val, columns=["central", "area_km2", "celdas_chirps", "escorrentia_mm", "lluvia_mm",
                               "coef_escorrentia", "desfase", "n", "r_crudo", "r_anomalias"])
v.to_csv(BASE / "results/f3d_validacion.csv", index=False, float_format="%.3f")
print(v.round(2).to_string(index=False))

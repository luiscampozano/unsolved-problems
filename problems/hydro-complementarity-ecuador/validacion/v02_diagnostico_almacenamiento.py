"""V02 — Diagnóstico: ¿el error del gemelo F2 en el Complejo Paute y en Marcel
Laniado se explica por el agua que se sacó (o guardó) en los embalses?

Idea (balance de agua de un tanque): energía ≈ c · (agua que entró − agua que
se quedó guardada). Si el embalse bajó en el año, se turbinó más agua de la
que entró, y el modelo solo-caudal se queda corto.

    ΔV = V(cota a fin de diciembre del año) − V(cota a fin de diciembre del año anterior)
    E_almacen = −c · ΔV / 3600      [c del F2, en GWh por (m3/s·h)]

SUPUESTOS (marcados como tales, no calculados):
  S1. Curvas volumen–nivel: insumos públicos de Sterl et al. 2026
      (data_bathymetry.xlsx), que dan V en función de la altura sobre su base.
  S2. Cota del nivel máximo (para pasar msnm a altura de la curva):
      Mazar 2.153 msnm (nivel máximo de operación citado en prensa),
      Daule-Peripa 85 msnm. Ambos por verificar con fuente oficial.
  S3. En el complejo se usa un solo c (el del agua de Mazar, que pasa por las
      3 centrales); Amaluza no se incluye (embalse pequeño, ~120 hm3).
Solo se evalúan años con cota de diciembre del año y del anterior.
"""
from pathlib import Path
import numpy as np, pandas as pd

BASE = Path(__file__).resolve().parents[1]
R = BASE / "results"
f2 = pd.read_csv(R / "f2_gemelo_anual.csv")
cot = pd.read_csv(R / "cenace_cotas_mensual.csv")
bat = BASE / "data/raw/zenodo_revub/data_bathymetry.xlsx"

CASOS = {  # central F2: (embalse en cotas, hoja batimetría, cota máxima msnm [S2])
    "Complejo Paute": ("Mazar", "Mazar", 2153.0),
    "Marcel Laniado": ("Daule-Peripa", "DaulePeripa", 85.0),
}
filas = []
for central, (emb, hoja, cmax) in CASOS.items():
    b = pd.read_excel(bat, sheet_name=hoja, header=None).to_numpy(float)
    V, h = b[:, 0], b[:, 2]
    base = cmax - h.max()
    orden = np.argsort(h)
    vol = lambda cota: np.interp(cota - base, h[orden], V[orden])
    dic = cot[(cot.embalse == emb) & (cot.mes == 12)].set_index("anio").cota_msnm
    g = f2[f2.central == central].set_index("anio")
    # c implícito del F2: gwh_modelo / (suma Q·h) no se guardó; se recupera de un año de calibración
    for a, r in g.iterrows():
        if a not in dic.index or (a - 1) not in dic.index:
            continue
        dV = vol(dic[a]) - vol(dic[a - 1])
        # c = gwh_modelo / X ; X = suma(Q·h). Como E_almacen = -c·dV/3600, usamos la razón
        # gwh_modelo/X a través del propio modelo: se recalcula X desde la serie maestra.
        filas.append((central, a, r.uso, r.gwh_cenace, r.gwh_modelo, dic[a - 1], dic[a], dV / 1e6))
out = pd.DataFrame(filas, columns=["central", "anio", "uso", "gwh_cenace", "gwh_modelo_solo_caudal",
                                   "cota_dic_anterior", "cota_dic", "dV_hm3"])

# recuperar c por central desde la calibración del F2 (cociente de sumas, igual que en F2)
import calendar
q = pd.read_csv(R / "caudal_mensual_maestra.csv")
serie = {"Complejo Paute": "Paute natural", "Marcel Laniado": "Daule-Peripa"}
cs = {}
for central, s in serie.items():
    x = q[q.central == s].copy()
    x["h"] = [24 * calendar.monthrange(int(a), int(m))[1] for a, m in zip(x.anio, x.mes)]
    X = (x.q_m3s * x.h).groupby(x.anio).sum()
    g = f2[(f2.central == central) & (f2.uso == "cal")].set_index("anio")
    cs[central] = g.gwh_cenace.sum() / X[g.index].sum()
out["c_gwh_por_m3s_h"] = out.central.map(cs)
out["gwh_almacen"] = -out.c_gwh_por_m3s_h * out.dV_hm3 * 1e6 / 3600
out["gwh_modelo_con_almacen"] = out.gwh_modelo_solo_caudal + out.gwh_almacen
out["err_solo_caudal_pct"] = 100 * (out.gwh_modelo_solo_caudal / out.gwh_cenace - 1)
out["err_con_almacen_pct"] = 100 * (out.gwh_modelo_con_almacen / out.gwh_cenace - 1)
out.to_csv(BASE / "validacion/v02_resultado.csv", index=False, float_format="%.2f")
pd.set_option("display.width", 220)
print(out.drop(columns=["c_gwh_por_m3s_h"]).round(1).to_string(index=False))

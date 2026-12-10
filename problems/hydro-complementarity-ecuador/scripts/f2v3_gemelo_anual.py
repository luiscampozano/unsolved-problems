"""F2 v3 (pre-registrado en el diario): v2 + años de calibración 2016–2017 desde la tabla por Unidad de Negocio (f1f).
F2 v2 (pre-registrado en el diario 2026-12-10). Base: F2 piloto.

F2 (piloto) — ¿Se puede reproducir la energía anual publicada por CENACE a
partir del caudal publicado? Primera "puerta de calidad" del proyecto.

Modelo (deliberadamente simple, un solo parámetro por central):
    E_mes = c · min(Q_mes, Q_turb) · horas_mes          [central de pasada]
    E_mes = c · Q_mes · horas_mes                       [con embalse: Paute, Marcel Laniado]
    E_anual = suma de los 12 meses
  c (GWh por m3/s·h) = ρ·g·H·η efectivo; se calibra con los años de
  CALIBRACIÓN (cociente de sumas) y se evalúa SIN TOCARLO en los de VALIDACIÓN.
  Q_turb = caudal de diseño de las turbinas, tomado de los insumos públicos de
  Sterl et al. 2026 (parameters_simulation.xlsx). No se usa su eficiencia.

Años: calibración ≤ 2022; validación 2023, 2024 (año seco) y 2025.
Criterio de 'hecho' (hoja de ruta): error anual < 5 % en validación.

Salida: results/f2_gemelo_anual.csv
"""
from pathlib import Path
import calendar
import numpy as np, pandas as pd

BASE = Path(__file__).resolve().parents[1]
R = BASE / "results"
q = pd.read_csv(R / "caudal_mensual_maestra.csv")
e = pd.read_csv(R / "cenace_energia_anual.csv")
# v2: solo energía neta de anexos; se descartan valores convertidos desde MWh (tabla bruta)
e = e[e.gwh <= e.central.map({"Delsitanisagua": 180}).fillna(1e9) * 8.784]
e = e[~((e.central == "Delsitanisagua") & (e.anio == 2023))]

# central de energía -> (serie de caudal, Q_turb m3/s o None si tiene embalse estacional)
MODELO = {
    "Agoyán": ("Agoyán", 116.2),
    "San Francisco": ("Agoyán", 116.0),          # misma agua, aguas abajo de Agoyán
    "Coca Codo Sinclair": ("Coca Codo Sinclair", 222.0),
    "Delsitanisagua": ("Delsitanisagua", 42.45),
    "Marcel Laniado": ("Daule-Peripa", 408.0),    # v2: tope de turbinas también con embalse
    "Complejo Paute": ("Paute natural", 200.0),   # v2: tope = caudal de diseño de Paute-Molino
}
e = e.copy()
pa = e[e.central.isin(["Mazar", "Paute", "Sopladora"])].groupby("anio")
ok = pa.central.nunique() == 3
cp = pa.gwh.sum()[ok].rename("gwh").reset_index().assign(central="Complejo Paute")
e = pd.concat([e[["anio", "central", "gwh"]], cp])
# v3: energía anual por Unidad de Negocio 2016–2017 (solo años no cubiertos por los anexos)
un = pd.read_csv(R / "cenace_energia_un_mensual.csv").groupby(["anio", "unidad"], as_index=False).gwh.sum()
un["central"] = un.unidad.map({"Hidropaute": "Complejo Paute", "Hidronación": "Marcel Laniado",
                               "Coca Codo Sinclair": "Coca Codo Sinclair"})
un = un.dropna(subset=["central"])
ya = set(zip(e.anio, e.central))
un = un[[(a, c) not in ya for a, c in zip(un.anio, un.central)]]
un = un[~((un.central == "Coca Codo Sinclair") & (un.anio == 2016))]   # 2016: entró en operación a mitad de año
# FE DE ERRATAS (ver diario): Sopladora entró en operación a mitad de 2016 y antes de
# 2016 el complejo era solo Mazar + Molino → solo años con las 3 centrales completas
un = un[~((un.central == "Complejo Paute") & (un.anio <= 2016))]
e = pd.concat([e, un[["anio", "central", "gwh"]]])

CAL_MAX = 2022
filas = []
for c, (serie, qt) in MODELO.items():
    s = q[q.central == serie].copy()
    s["h"] = [24 * calendar.monthrange(int(a), int(m))[1] for a, m in zip(s.anio, s.mes)]
    s["qe"] = s.q_m3s.clip(upper=qt) if qt else s.q_m3s
    s["x"] = s.qe * s.h                                   # m3/s·h
    completos = s.groupby("anio").mes.count() == 12
    X = s.groupby("anio").x.sum()[completos]
    E = e[e.central == c].set_index("anio").gwh
    comun = X.index.intersection(E.index)
    cal = [a for a in comun if a <= CAL_MAX]
    if len(cal) == 0:
        filas.append((c, None, None, None, None, "sin años de calibración")); continue
    coef = E[cal].sum() / X[cal].sum()
    for a in comun:
        pred = coef * X[a]
        filas.append((c, int(a), "cal" if a <= CAL_MAX else "val", E[a], pred, ""))
out = pd.DataFrame(filas, columns=["central", "anio", "uso", "gwh_cenace", "gwh_modelo", "nota"])
out["error_pct"] = 100 * (out.gwh_modelo - out.gwh_cenace) / out.gwh_cenace
out.to_csv(R / "f2v3_gemelo_anual.csv", index=False, float_format="%.2f")
pd.set_option("display.width", 200)
print(out.round(1).to_string(index=False))
v = out[out.uso == "val"]
print("\nValidación: n =", len(v), "| error absoluto mediano =", round(v.error_pct.abs().median(), 1), "%",
      "| máx =", round(v.error_pct.abs().max(), 1), "%")
